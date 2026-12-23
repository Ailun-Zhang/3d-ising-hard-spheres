"""Two dimensions: the Hamiltonian of a scalar field with a cubic potential on a circle, in a space of finitely many states.

The false vacuum of  V = m^2 phi^2/2 + G phi^3  with real G decays, and its energy is complex.  If space is turned into the complex plane by the angle a, the equation of motion of a real field contains
e^(2ia) V in the place of V, and for a = pi/4 the false vacuum is the ground state of an equilibrium theory.  With real fields on the circle 0 < x < R

    H' = int dx [ (pi^2 + phi'^2)/2 + c_3 phi^3 + c_2 phi^2 + c_1 phi + c_0 ],      normal ordering at the mass M_0 in infinite volume, complex coefficients.

    false vacuum, m = 1, b = G^2/m^4:     c_3 = b^(1/2) e^(2ia),  c_2 = e^(2ia)/2,  c_1 = 0,  M_0 = e^(ia);      energy density e = E'/(R e^(2ia)),  masses m_1 = (E'_1 - E')/e^(ia)
    imaginary coupling, potential i (phi^3 + l phi), mass 1:     c_3 = i,  c_2 = 0,  c_1 = i l,  M_0 = 1

Basis.  Zero mode: the lowest eigenfunctions of its own Hamiltonian, from a hundred oscillator functions with complex frequency and center, chosen such that the contour of the field stays where the wave
function decays.  Other modes: Fock space of a free field with the complex mass M_b, zero momentum, even under reflection, energies up to the cutoff.  All matrices are complex symmetric, and the bilinear
form x^T y takes the place of the scalar product.

States above the cutoff enter in second order.  Their sums over pairs and triples of particles on the circle are exact; the energy of the spectators is kept in the threshold.
"""
import math
import os

os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import scipy.linalg as sl
import scipy.sparse as sp
from scipy.special import kv

pi = np.pi


def windings(x, order):
    """sum_j K_0(j x) or sum_j K_1(j x)/j: free particles that go around the circle"""
    j = np.arange(1, 300)
    return np.sum(kv(order, j * x) / (j if order else 1))


def occupations(cutoff, energy):
    """occupation numbers of the modes 1 ... n, -1 ... -n for all states of zero momentum with an energy up to the cutoff, ordered by it"""
    rate = np.minimum.accumulate(np.append(np.inf, energy[1:] / np.arange(1, len(energy))))                                                       # lowest energy per unit of momentum
    modes = max(n for n in range(1, len(energy)) if energy[n] + min(energy[n], rate[n] * n) <= cutoff)
    momentum, E, states, order = np.zeros(1, int), np.zeros(1), np.zeros((1, 0), np.int8), []
    for n in range(modes, 0, -1):
        for sign in (1, -1):
            parts = []
            for k in range(int(cutoff / energy[n]) + 1):
                p, e = momentum + sign * k * n, E + k * energy[n]
                keep = e + rate[n] * abs(p) <= cutoff + 1e-9
                if n == 1 and sign == -1:
                    keep &= p == 0
                if not keep.any():
                    continue
                parts.append((p[keep], e[keep], np.hstack([states[keep], np.full((keep.sum(), 1), k, np.int8)])))
            momentum, E, states = (np.concatenate(q) for q in zip(*parts))
            order.append(sign * n)
    columns = [order.index(sign * n) for sign in (1, -1) for n in range(1, modes + 1)]
    index = np.lexsort((np.arange(len(E)), np.round(E, 9)))
    return states[index][:, columns], E[index], modes


class FockSpace:
    """Even states of zero momentum of the modes n != 0 on the circle, and the patterns of the operators int :phi^2: and int :phi^3: of these modes.  The states are chosen with a real reference mass; the
    matrix elements for any complex mass M_b follow from `operators`"""

    def __init__(self, R, cutoff, reference=0.7):
        self.R, self.cutoff, self.unit, self.reference = R, cutoff, 2 * pi / R, reference
        self.energy = np.sqrt((self.unit * np.arange(600))**2 + reference**2)
        states, E, n = occupations(cutoff, self.energy)
        self.modes = n
        number = np.random.default_rng(7).integers(1, 2**62, size=2 * n, dtype=np.int64).astype(np.uint64)                                         # a random label for each mode identifies a state by a sum
        label = lambda numbers: (states.astype(np.uint64) * numbers).sum(1, dtype=np.uint64)
        labels = label(number)
        order = np.argsort(labels)
        ordered = labels[order]
        mirror = order[np.searchsorted(ordered, label(np.roll(number, n)))]
        chosen = np.arange(len(E)) <= mirror                                        # one state of each pair related by reflection
        index = np.full(len(E), -1)
        index[chosen] = np.arange(chosen.sum())
        index = np.where(chosen, index, index[mirror])
        norm = np.where(mirror == np.arange(len(E)), 2., np.sqrt(2.))
        first = np.flatnonzero(chosen)
        self.size, self.E, occupied = len(first), E[first], states[first]
        self.number = (occupied[:, :n] + occupied[:, n:]).astype(float)             # particles in the modes +-k
        momentum = np.append(np.arange(1, n + 1), -np.arange(1, n + 1))
        position, w = {int(q): i for i, q in enumerate(momentum)}, self.energy[abs(momentum)]
        triples, found, entries = [], {}, {2: [], 3: []}

        def add(removed, created):
            """all matrix elements that remove and create these modes"""
            i = np.flatnonzero(np.all([occupied[:, a] >= removed.count(a) for a in set(removed)], 0))
            if not len(i):
                return
            amplitude, target, ways = np.ones(len(i)), labels[first[i]].copy(), math.factorial(len(removed) + len(created))
            for a in set(removed):
                k = removed.count(a)
                for q in range(k):
                    amplitude *= np.sqrt(occupied[i, a].astype(float) - q)
                ways /= math.factorial(k)
                target = target - number[a] * np.uint64(k)
            for a in created:
                amplitude *= np.sqrt(occupied[i, a].astype(float) + 1)
                target = target + number[a]
            t = order[np.searchsorted(ordered, target)]
            key = tuple(sorted(int(abs(momentum[a])) for a in removed + created))
            if key not in found:
                found[key] = len(triples)
                triples.append(key)
            entries[len(key)].append((index[t], i, amplitude * ways * norm[t] / norm[first[i]], np.full(len(i), found[key])))
        for a in range(n):                                                          # a pair k, -k is annihilated; the transposed matrix adds the creation
            if 2 * w[a] <= cutoff + 1e-9:
                add((a, n + a), ())
        for a in range(2 * n):
            for b in range(a, 2 * n):
                if w[a] + w[b] > cutoff + 1e-9:
                    continue
                q = int(momentum[a] + momentum[b])
                if q and q in position:
                    add((a, b), (position[q],))                                     # two particles become one
                if q and position.get(-q, -1) >= b and w[a] + w[b] + w[position[-q]] <= cutoff + 1e-9:
                    add((a, b, position[-q]), ())
        self.triples = triples
        self.patterns = {}
        for j in (2, 3):
            row, column, value, which = map(np.concatenate, zip(*entries[j]))
            code, inverse = np.unique(row.astype(np.int64) * self.size + column, return_inverse=True)
            start = np.append(0, np.cumsum(np.bincount(code // self.size, minlength=self.size)))
            self.patterns[j] = start, code % self.size, inverse.ravel(), value, which, row

    def matrix(self, j, values, diagonal=None):
        """symmetric matrix from the values of the elements of a pattern"""
        start, column, inverse = self.patterns[j][:3]
        data = np.bincount(inverse, values.real, len(column)) + 1j * np.bincount(inverse, values.imag, len(column))
        half = sp.csr_matrix((data, column, start), shape=(self.size, self.size))
        return (half + half.T + (sp.diags(diagonal) if diagonal is not None else 0 * sp.eye(self.size))).tocsr()

    def operators(self, M):
        """int :phi^2:, int :phi^3:, energies of the states for the mass M"""
        w = np.sqrt((self.unit * np.arange(self.modes + 1))**2 + M * M + 0j)
        c = 1 / np.sqrt(2 * self.R * w)
        element = np.array([self.R * np.prod(c[list(t)]) for t in self.triples])
        square, cube = (self.matrix(j, self.patterns[j][3] * element[self.patterns[j][4]], self.number @ (1 / w[1:]) if j == 2 else None) for j in (2, 3))
        return square, cube, self.number @ w[1:]

    def beyond(self, M):
        """second-order sums over the states above the cutoff: pairs and triples with the threshold cutoff - E of the spectators, and the matrix of the pairs with one line of momentum k left over"""
        R, unit, n = self.R, self.unit, np.arange(1, 4001)
        w, om = np.sqrt((unit * n)**2 + self.reference**2), np.sqrt((unit * n)**2 + M * M + 0j)
        E = np.unique(np.round(self.E, 6))
        E = E if len(E) < 400 else np.linspace(0, E[-1], 400)
        tail = (R / (2 * pi))**3 / (4 * 4000.5**2)
        pairs = np.array([np.sum((1 / (2 * om**3))[2 * w > self.cutoff - e + 1e-9]) + tail for e in E]) / R
        # all triples: 6 int dtau int dx G(x, tau)^3 in polar coordinates, minus those below the threshold
        x, weight = np.polynomial.legendre.leggauss(64)
        total = 0
        for angle, wa in zip((x + 1) * pi / 4, weight * pi / 4):
            far = min(R / 2 / np.cos(angle), 60 / np.sqrt(M * M + 0j).real)
            r = far * ((x + 1) / 2)**2
            G = sum(kv(0, M * np.sqrt((r * np.cos(angle) + q * R)**2 + (r * np.sin(angle))**2)) for q in range(-6, 7)) / (2 * pi)
            total += wa * np.sum(weight * far * (x + 1) / 2 * r * G**3) * 2
        k = int(self.cutoff / unit) + 2
        m = np.arange(-k, k + 1)
        i, j = (q.ravel() for q in np.meshgrid(m, m))
        q = -(i + j)
        i, j, q = (v[abs(q) <= k] for v in (i, j, q))
        e = sum(np.sqrt((unit * v)**2 + self.reference**2) * (v != 0) for v in (i, j, q))
        a, b, c = (np.sqrt((unit * v)**2 + M * M + 0j) for v in (i, j, q))
        term = 1 / (8 * a * b * c * (a + b + c))
        triples = 6 * (total - np.array([term[e <= self.cutoff - x + 1e-9].sum() for x in E]) / R**2)
        on_states = lambda y: np.interp(self.E, E, y.real) + 1j * np.interp(self.E, E, y.imag)
        # pairs with total momentum k: (2/R) sum 1/(4 om_1 om_2) (1/2) [1/(om_1 + om_2 - om_k) + 1/(om_1 + om_2 + om_k)]
        n = np.arange(-3000, 3001)
        w, om = np.sqrt((unit * n)**2 + self.reference**2), np.sqrt((unit * n)**2 + M * M + 0j)
        tail = (R / (2 * pi))**3 / (4 * R * 3000.5**2)
        diagonal, value = np.zeros(self.size, complex), np.zeros(len(self.patterns[2][3]), complex)
        moved = np.array([t[0] for t in self.triples])[self.patterns[2][4]]
        for k in range(1, self.modes + 1):
            i = n[(n != 0) & (n != k) & (abs(k - n) <= 3000)]
            s, o1, o2, ok = w[i + 3000] + w[k - i + 3000], om[i + 3000], om[k - i + 3000], om[k + 3000]
            order = np.argsort(s)
            s, o1, o2 = s[order], o1[order], o2[order]
            minus, plus = (np.append(np.cumsum((1 / (2 * R * o1 * o2 * (o1 + o2 + sign * ok)))[::-1])[::-1], 0) + tail for sign in (-1, 1))
            above = lambda y, threshold: y[np.searchsorted(s, threshold + 1e-9, side='right')]
            i = np.flatnonzero(self.number[:, k - 1])
            diagonal[i] += self.number[i, k - 1] / (2 * ok) * (above(minus, self.cutoff - self.E[i] + self.energy[k]) + above(plus, self.cutoff - self.E[i] - self.energy[k]))
            i = np.flatnonzero(moved == k)
            t = self.cutoff - self.E[self.patterns[2][5][i]] - self.energy[k]
            value[i] = self.patterns[2][3][i] / (4 * ok) * (above(minus, t) + above(plus, t))
        return on_states(pairs), on_states(triples), self.matrix(2, value, diagonal)


class Hamiltonian:
    def __init__(self, space, coefficients, M0, Mb, frequency, center, zero_modes=16, oscillators=110, operators=None, beyond=None):
        R = space.R
        c3, c2, c1, c0 = map(complex, coefficients)
        square, cube, energies = operators or space.operators(Mb)
        pairs, triples, moved = beyond or space.beyond(Mb)
        # from the normal ordering at M_0 in infinite volume to that of the basis
        wrapped = windings(R * Mb, 0) / pi
        Z = -np.log(Mb * Mb / (M0 * M0)) / (4 * pi) + wrapped
        d2, d1 = c2 - Mb * Mb / 2, c1 + 3 * c3 * Z
        d0 = c0 + c2 * Z + (Mb * Mb - M0 * M0) / (8 * pi) - Mb * Mb * wrapped / 2 - Mb / pi * windings(R * Mb, 1) / R
        # zero mode
        N, n = oscillators, np.arange(oscillators - 1)
        a = np.zeros((N, N))
        a[n, n + 1] = np.sqrt(n + 1)
        I, x = np.eye(N), (a + a.T) / np.sqrt(2 * R * frequency) + center * np.eye(N)
        p2, x2, half = -(a.T - a) @ (a.T - a) * R * frequency / 2, x @ x, 1 / (2 * R * Mb)
        h = p2 / (2 * R) + R * Mb * Mb / 2 * x2 - Mb / 2 * I + R * (c3 * (x2 @ x - 3 * half * x) + d2 * (x2 - half * I) + d1 * x + d0 * I)
        cut = N - 6
        e, v = np.linalg.eig(h[:cut, :cut])
        good = np.flatnonzero(np.linalg.norm(v[2 * cut // 3:], axis=0) < 1e-3 * np.linalg.norm(v, axis=0))                                       # converged in the number of oscillator functions
        good = good[np.argsort(e[good].real)][:zero_modes]
        if len(good) < zero_modes:
            raise RuntimeError('only %d functions of the zero mode have converged' % len(good))
        v = v[:, good] / np.sqrt(np.sum(v[:, good]**2, 0))
        X, X2, one = v.T @ x[:cut, :cut] @ v, v.T @ x2[:cut, :cut] @ v, np.eye(zero_modes)
        self.shape, self.zero = (space.size, zero_modes), e[good]
        self.square, self.linear = square, 3 * c3 * X + d2 * one
        self.rest = (c3 * cube - 9 * c3**2 * moved).tocsr()
        self.pairs, self.pair_factor = pairs, -R * (9 * c3**2 * (X2 - half * one) + 6 * c3 * d2 * X + d2**2 * one)
        self.diagonal = energies[:, None] + self.zero - R * c3**2 * triples[:, None]
        self.order = (space.E[:, None] + np.maximum((self.zero - self.zero[0]).real, 0)).ravel()

    def __matmul__(self, Y):
        Y = Y.reshape(self.shape)
        return (Y * self.diagonal + (self.square @ Y) @ self.linear.T + self.rest @ Y + (self.pairs[:, None] * Y) @ self.pair_factor.T).ravel()

    def block(self, size):
        """matrix between the states of lowest energy, and their numbers"""
        chosen = np.argsort(self.order, kind='stable')[:size]
        i, k = np.divmod(chosen, self.shape[1])
        states, place = np.unique(i, return_inverse=True)
        small = lambda A: A[states][:, states].toarray()[np.ix_(place, place)]
        same, equal = i[:, None] == i, k[:, None] == k
        H = small(self.square) * self.linear[np.ix_(k, k)] + small(self.rest) * equal + same * self.pairs[i][:, None] * self.pair_factor[np.ix_(k, k)]
        H[np.arange(len(i)), np.arange(len(i))] += self.diagonal[i, k]
        return H, chosen

    def levels(self, size=900, excited=1, tolerance=1e-9, ground=None):
        """The level that contains most of the state without particles and the level that contains most of the state with one particle at rest, and the number of levels with a smaller real part than the
        first.  Eigenvectors of the block are improved in the whole space (Davidson iteration with the bilinear form)"""
        H, chosen = self.block(min(size, self.shape[0] * self.shape[1]))
        e, V = np.linalg.eig(H)
        V, out = V / np.linalg.norm(V, axis=0), []
        first = int(np.argmax(abs(V[np.flatnonzero(chosen == 0)[0]])))
        numbers = [first]
        if excited:
            w = abs(V[np.flatnonzero(chosen == 1)[0]]) * (abs(e - e[first]) < 3)
            w[first] = 0
            candidates = np.flatnonzero(w > 0.25 * w.max())                         # the state around the top of the potential is higher
            numbers.append(int(candidates[np.argmin(e[candidates].real)]))
        for i in numbers:
            x = np.zeros(self.shape[0] * self.shape[1], complex)
            x[chosen] = V[:, i]
            out.append(self.improve(H, chosen, x, e[i], tolerance))
        return out, int((e.real < e[first].real - 1e-12).sum())

    def improve(self, H, chosen, x, e, tolerance, steps=60, largest=14):
        shift = e + 1e-3 * (1 + 1j)
        lu = sl.lu_factor(H - shift * np.eye(len(H)))

        def approximate_inverse(r):
            d = self.diagonal.ravel() - shift
            y = r / np.where(abs(d) < 0.3, 0.3 * d / np.maximum(abs(d), 1e-12), d)
            y[chosen] = sl.lu_solve(lu, r[chosen])
            return y
        V, W, t = [], [], x / np.linalg.norm(x)
        reference = t
        for _ in range(steps):
            for _ in range(2):
                for q in V:
                    t = t - q * np.vdot(q, t)
            V.append(t / np.linalg.norm(t))
            W.append(self @ V[-1])
            A, B = np.array(V), np.array(W)
            values, c = sl.eig(A @ B.T, A @ A.T)
            overlap = abs(np.conj(reference) @ (A.T @ c)) / np.linalg.norm(A.T @ c, axis=0)
            i = np.argmax(overlap) if len(V) < 4 else np.argmin(abs(values - e))
            e, x, Hx = values[i], A.T @ c[:, i], B.T @ c[:, i]
            size = np.linalg.norm(x)
            x, r = x / size, (Hx - e * x) / size
            if np.linalg.norm(r) < tolerance:
                break
            if len(V) >= largest:
                V, W = [x], [Hx / size]
            y = approximate_inverse(x)
            r = approximate_inverse(r)
            t = -r + y * (x @ r) / (x @ y)
        return e


def false_vacuum(b, angle, R, cutoff, space=None, excited=1, tolerance=1e-9):
    """Energy density of the false vacuum in units m^2, without the leading effect of the finite circle, the mass of a particle in it, the difference of the two levels in the direction `angle` (degrees), and
    the number of levels below the first one.  b = G^2/m^4"""
    a = np.radians(angle)
    space = space or FockSpace(R, cutoff)
    turn = (pi - 4 * a) / 10                                                        # contour of the zero mode: between the directions in which its wave function decays
    H = Hamiltonian(space, (np.sqrt(b) * np.exp(2j * a), np.exp(2j * a) / 2, 0, 0), np.exp(1j * a), np.exp(1j * a), max(1, 1.5 * b**0.25 if b > 0.7 else 1) * np.exp(-2j * turn), -0.3j * np.sin(2 * a))
    levels, below = H.levels(excited=excited, tolerance=tolerance)
    if not excited:
        return levels[0] / (R * np.exp(2j * a)), None, None, below
    gap = levels[1] - levels[0]
    e = (levels[0] + gap / pi * windings(gap * R, 1)) / (R * np.exp(2j * a))        # one particle that goes around the circle
    return e, gap / np.exp(1j * a), gap, below


if __name__ == '__main__':
    import time
    for angle, R, cutoff in ((30, 8, 18), (45, 9, 18), (22.5, 8, 20)):
        start = time.time()
        e, M, gap, below = false_vacuum(0.2, angle, R, cutoff)
        print('angle %4.1f degrees, m R = %g, cutoff %g m: e = %.8f %+.8f i, particle %.5f %+.5f i, gap %.3f %+.3f i, levels below: %d   (%.0f s)' % (angle, R, cutoff, e.real, e.imag, M.real, M.imag, gap.real, gap.imag, below, time.time() - start), flush=True)
