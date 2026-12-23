"""Truncated Hamiltonian of the phi^4 theory in 1 + 1 dimensions with a spontaneously broken symmetry, on a circle whose circumference may be complex.

    H = int_0^L dx : pi^2/2 + phi'^2/2 - phi^2/4 + g phi^4 + h phi :,          normal ordering at the mass 1 (S. Rychkov and L. G. Vitale, Phys. Rev. D 93, 065014 (2016))

L = L' exp(i a) with real L'.  In the coordinate x' = x exp(-i a) the operator H' = exp(i a) H contains the potential with the factor exp(2 i a), and all matrices are complex
symmetric.  Energies are E = exp(-i a) E'.

Basis: the zero mode is diagonalized in a large space of oscillator states, and its 16 lowest states are kept.  The other modes are oscillators with the mass m exp(i a).  All of
their states with total momentum zero, even under reflection, with an energy up to a cutoff are kept.  States above the cutoff are included to second order of the potential, in the
form of local terms with exact sums on the circle.  This module prints nothing; run with --test it compares a free field with the exact result.
"""
import math
import os
import sys

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')
import numpy as np
import scipy.linalg as sl
import scipy.sparse as sp
from scipy.sparse.linalg import LinearOperator, eigs, eigsh
from scipy.special import kv

pi = np.pi
KEPT, OSCILLATOR = 16, 90                                                           # states of the zero mode: kept, and used for its diagonalization


class FockSpace:
    """states of the modes with momenta +-2 pi n/L', and the integrals of phi^2, phi^3, phi^4 over the circle.  The matrix elements are stored as numbers without the factors
    (2 L' omega)^(-1/2) of the modes, so that they can be used for every mass and every similar circumference"""

    def __init__(self, L, cutoff):
        self.L, self.cutoff = L, cutoff
        self.reference = np.sqrt((2 * pi * np.arange(401) / L) ** 2 + 0.3**2)       # energies that define the cutoff
        numbers, energy = self._states()
        n = self.modes = numbers.shape[1] // 2                                      # modes 1 ... n and -1 ... -n
        size, momentum = len(energy), np.concatenate([np.arange(1, n + 1), -np.arange(1, n + 1)])
        self.w = self.reference[np.abs(momentum)]
        self.key = np.random.default_rng(7).integers(1, 2**62, size=2 * n, dtype=np.int64).astype(np.uint64)            # random numbers identify the states
        keys = (numbers.astype(np.uint64) * self.key).sum(1, dtype=np.uint64)
        mirrored = (np.hstack([numbers[:, n:], numbers[:, :n]]).astype(np.uint64) * self.key).sum(1, dtype=np.uint64)
        self.order = np.argsort(keys)
        self.sorted = keys[self.order]
        mirror = self.order[np.searchsorted(self.sorted, mirrored)]
        kept = np.arange(size) <= mirror                                            # one of each pair of mirror images
        index = np.full(size, -1)
        index[kept] = np.arange(kept.sum())
        self.index = np.where(kept, index, index[mirror])
        self.norm = np.where(mirror == np.arange(size), 2.0, np.sqrt(2.0))
        chosen = np.where(kept)[0]
        self.numbers, self.keys, self.own, self.energy, self.size = numbers[chosen], keys[chosen], self.norm[chosen], energy[chosen], len(chosen)
        self.count, self.momentum = self.numbers[:, :n] + self.numbers[:, n:], momentum
        self._matrix_elements()

    def _states(self):
        w, cutoff = self.reference, self.cutoff
        slope = np.minimum.accumulate(w[1:] / np.arange(1, len(w)))                 # least energy per unit of momentum with the modes 1 ... n
        highest = max(n for n in range(1, len(w)) if w[n] + min(w[n], slope[n - 1] * n) <= cutoff)
        P, E, numbers, order = np.zeros(1, int), np.zeros(1), np.zeros((1, 0), np.int8), []
        for n in range(highest, 0, -1):
            for sign in (1, -1):
                parts = []
                for k in range(int(cutoff / w[n]) + 1):
                    p, e = P + sign * k * n, E + k * w[n]
                    ok = e + slope[n - 1] * np.abs(p) <= cutoff + 1e-9
                    if n == 1 and sign == -1:
                        ok &= p == 0
                    parts.append((p[ok], e[ok], np.hstack([numbers[ok], np.full((ok.sum(), 1), k, np.int8)])))
                P, E, numbers = (np.concatenate(x) for x in zip(*parts))
                order.append(sign * n)
        columns = [order.index(s * n) for s in (1, -1) for n in range(1, highest + 1)]
        by_energy = np.lexsort((np.arange(len(E)), np.round(E, 9)))
        return numbers[by_energy][:, columns], E[by_energy]

    def _matrix_elements(self):
        """annihilation of 1 to 4 particles followed by the creation of the same number or fewer; the rest follows by symmetry"""
        w, momentum, M, cutoff = self.w, self.momentum, 2 * self.modes, self.cutoff
        self.products, names = [], {}                                               # momenta of the operators in a product, each with one number
        occupied, creators = [np.where(self.numbers[:, m] >= 1)[0] for m in range(M)], {(0, 0): [()]}
        for a in range(M):
            creators.setdefault((1, momentum[a]), []).append((a,))
            for b in range(a, M):
                if w[a] + w[b] <= cutoff:
                    creators.setdefault((2, momentum[a] + momentum[b]), []).append((a, b))
        found = {(j, part): ([], [], [], []) for j in (2, 3, 4) for part in ('fewer', 'same')}

        def name(operators):
            key = tuple(sorted(np.abs(momentum[list(operators)])))
            if key not in names:
                names[key] = len(self.products)
                self.products.append(key)
            return names[key]

        def annihilate(A):
            times = {a: A.count(a) for a in A}
            i = occupied[A[0]]
            for a, k in times.items():
                i = i[self.numbers[i, a] >= k]
            if not len(i):
                return
            left, amplitude, symmetry, removed = self.numbers[i].astype(float), np.ones(len(i)), 1.0, np.uint64(0)
            for a, k in times.items():
                for q in range(k):
                    amplitude *= np.sqrt(left[:, a] - q)
                left[:, a] -= k
                symmetry *= math.factorial(k)
                removed = removed + self.key[a] * np.uint64(k)
            energy, base = self.energy[i] - sum(w[a] for a in A), self.keys[i] - removed
            for c in range(max(0, 2 - len(A)), min(len(A), 4 - len(A)) + 1):
                sets = creators.get((c, sum(momentum[a] for a in A)), [])
                if not sets:
                    continue
                C = np.array(sets, int).reshape(len(sets), c)
                added = w[C].sum(1) if c else np.zeros(1)
                key = self.key[C].sum(1, dtype=np.uint64) if c else np.zeros(1, np.uint64)
                s, k = np.where(energy[None, :] + added[:, None] <= cutoff + 1e-9)
                if not len(s):
                    continue
                target = self.order[np.searchsorted(self.sorted, base[k] + key[s])]
                factor, value = np.full(len(sets), math.factorial(c + len(A)) / symmetry), amplitude[k].copy()
                if c == 1:
                    value *= np.sqrt(left[k, C[s, 0]] + 1)
                if c == 2:
                    equal = C[s, 0] == C[s, 1]
                    value *= np.sqrt(left[k, C[s, 0]] + 1) * np.sqrt(left[k, C[s, 1]] + 1 + equal)
                    factor = factor / np.where(C[:, 0] == C[:, 1], 2.0, 1.0)
                lists = found[c + len(A), 'same' if c == len(A) else 'fewer']
                for entry, x in zip(lists, (self.index[target], i[k], value * factor[s] * self.norm[target] / self.own[i[k]], np.array([name(A + x) for x in sets])[s])):
                    entry.append(x)
        for a in range(M):
            annihilate((a,))
            for b in range(a, M):
                if w[a] + w[b] > cutoff:
                    continue
                annihilate((a, b))
                for c in range(b, M):
                    energy = w[a] + w[b] + w[c]
                    if energy > cutoff:
                        continue
                    annihilate((a, b, c))
                    p = -(momentum[a] + momentum[b] + momentum[c])
                    d = p - 1 if p > 0 else self.modes - p - 1
                    if p and abs(p) <= self.modes and d >= c and energy + w[d] <= cutoff:
                        annihilate((a, b, c, d))
        self.patterns = {}
        for key, lists in found.items():
            if lists[0]:
                row, column, value, product = (np.concatenate(x) for x in lists)
                code, place = np.unique(row.astype(np.int64) * self.size + column, return_inverse=True)
                start = np.concatenate([[0], np.cumsum(np.bincount(code // self.size, minlength=self.size))])
                self.patterns[key] = (start, code % self.size, place, value, product)

    def powers(self, L, m):
        """matrices of the integrals of phi^2, phi^3, phi^4 for the circumference L and the mass m; energies of the modes"""
        energy = np.sqrt((2 * pi * np.arange(self.modes + 1) / L) ** 2 + m * m + 0j)
        factor, out = 1 / np.sqrt(2 * L * energy), {}
        for j in (2, 3, 4):
            weights = np.array([L * np.prod(factor[list(p)]) if len(p) == j else 0 for p in self.products])
            total = sp.csr_matrix((self.size, self.size), dtype=complex)
            for part in ('fewer', 'same'):
                if (j, part) in self.patterns:
                    start, column, place, value, product = self.patterns[j, part]
                    x = weights[product] * value
                    data = np.bincount(place, x.real, len(column)) + 1j * np.bincount(place, x.imag, len(column))
                    A = sp.csr_matrix((data, column, start), shape=total.shape)
                    total = total + (A + A.T.tocsr() if part == 'fewer' else A)
            out[j] = total
        return out, energy

    def above_cutoff(self, L, m):
        """second order of the potential c_2 phi^2 + c_4 phi^4, states above the cutoff:  energy per length -A (c_2 + 6 c_4 phi^2)^2 - B c_4^2 phi^2 - C c_4^2.  Returns A, B, C"""
        n = np.arange(1, 200001)
        reference, energy = np.concatenate([self.reference[1:], 2 * pi / self.L * n[400:]]), np.sqrt((2 * pi * n / L) ** 2 + m * m + 0j)
        A = 4 / L * (np.sum(1 / (8 * energy[2 * reference > self.cutoff + 1e-9] ** 3)) + (L / (2 * pi)) ** 3 / 16 / (n[-1] + 0.5) ** 2)
        # three and four particles: all states from the integral of a power of the propagator, minus those below the cutoff
        x, weight = np.polynomial.legendre.leggauss(60)
        all3 = all4 = 0
        for angle, wa in zip((x + 1) * pi / 4, weight * pi / 4):
            R = min(L / 2 / np.cos(angle), 45 / complex(m).real)
            r = R * ((x + 1) / 2) ** 2
            G = sum(kv(0, m * np.sqrt((r * np.cos(angle) + q * L) ** 2 + (r * np.sin(angle)) ** 2)) for q in range(-6, 7)) / (2 * pi)
            area = wa * weight / 2 * R * (x + 1) * r
            all3, all4 = all3 + 2 * np.sum(area * G**3), all4 + 2 * np.sum(area * G**4)
        top = int(self.cutoff * self.L / (2 * pi)) + 1
        k = np.arange(-top, top + 1)
        e, energy, below3, below4 = self.reference[np.abs(k)] * (k != 0), np.sqrt((2 * pi * k / L) ** 2 + m * m + 0j), 0, 0
        for i in range(len(k)):
            for j in range(len(k)):
                rest, sum2 = self.cutoff + 1e-9 - e[i] - e[j], energy[i] + energy[j]
                if rest < 0:
                    continue
                p = -(k[i] + k[j])
                if abs(p) <= top and e[p + top] <= rest:
                    below3 += 1 / (8 * energy[i] * energy[j] * energy[p + top] * (sum2 + energy[p + top]))
                a = np.arange(max(0, p), min(len(k), len(k) + p))                   # third particle; the fourth has the momentum p - k[a]
                b = p - k[a] + top
                a, b = a[e[a] + e[b] <= rest], b[e[a] + e[b] <= rest]
                below4 += np.sum(1 / (16 * energy[i] * energy[j] * energy[a] * energy[b] * (sum2 + energy[a] + energy[b])))
        return A, 96 * (all3 - below3 / L**2), 24 * (all4 - below4 / L**3)


def windings(x, order):
    """sum over j >= 1 of K_0(j x), or of K_1(j x)/j"""
    j = np.arange(1, 400)
    return np.sum(kv(order, j * x) / (j if order else 1))


class Hamiltonian:
    """H' for the coupling g and the field h.  A state is an array (oscillator states, states of the zero mode)"""

    def __init__(self, space, L, g, h, angle=0.0, mass=0.9, quadratic=-0.25, shared=None):
        turn = np.exp(1j * angle)
        m, square = mass * turn, turn**2
        self.space, self.L, self.angle = space, L, angle
        self.powers, energy = shared[0] if shared else space.powers(L, m)
        A, B, C = shared[1] if shared else space.above_cutoff(L, m)
        self.shared = ((self.powers, energy), (A, B, C))
        # from normal ordering at the mass 1 in infinite space to the ordering of the basis on the circle
        Z = -np.log(mass * mass) / (4 * pi) + windings(L * m, 0) / pi
        kinetic = ((mass * mass - 1) / (8 * pi) - mass * mass / 2 * np.log(mass * mass) / (4 * pi)) * square
        c4, c2 = g * square, (6 * g * Z + quadratic - mass * mass / 2) * square
        c0 = (3 * g * Z * Z + (quadratic - mass * mass / 2) * Z) * square + kinetic - A * c2 * c2 - C * c4 * c4
        c4, c2 = c4 - 36 * A * c4 * c4, c2 - 12 * A * c2 * c4 - B * c4 * c4
        # zero mode
        n, a = np.arange(OSCILLATOR - 1), np.zeros((OSCILLATOR, OSCILLATOR))
        a[n, n + 1] = np.sqrt(n + 1)
        x, momentum, Z0, one = (a + a.T) / np.sqrt(2 * L * m), a.T - a, 1 / (2 * L * m), np.eye(OSCILLATOR)
        x2 = x @ x
        zero = -momentum @ momentum * m / 4 + L * m * m * x2 / 2 - m / 2 * one + L * (c4 * (x2 @ x2 - 6 * Z0 * x2 + 3 * Z0**2 * one) + c2 * (x2 - Z0 * one) + h * square * x)
        top = OSCILLATOR - 6
        e, v = np.linalg.eig(zero[:top, :top])
        keep = np.argsort(e.real)[:KEPT]
        self.zero, v = e[keep], v[:, keep] / np.sqrt(np.sum(v[:, keep] ** 2, axis=0))
        self.phi, phi2 = v.T @ x[:top, :top] @ v, v.T @ x2[:top, :top] @ v
        self.constant = L * c0 - m / pi * windings(L * m, 1)
        self.two, self.three, self.four = 6 * c4 * (phi2 - Z0 * np.eye(KEPT)) + c2 * np.eye(KEPT), 4 * c4 * self.phi, c4
        self.diagonal = (space.count @ energy[1:])[:, None] + self.zero[None, :] + self.constant
        self.shape = self.diagonal.shape
        self.parity = (-1.0) ** space.count.sum(1)[:, None] * np.rint(np.sum(v * ((-1.0) ** np.arange(top)[:, None] * v), axis=0).real)[None, :]      # under phi -> -phi, for h = 0

    def __call__(self, X):
        return X * self.diagonal + (self.powers[2] @ X) @ self.two.T + (self.powers[3] @ X) @ self.three.T + self.four * (self.powers[4] @ X)

    def mean_field(self, X):
        """<phi>, with the bilinear form"""
        return np.sum(X * (X @ self.phi.T)) / np.sum(X * X)

    def lowest(self, number, parity=None):
        """lowest energies and vectors for real parameters; parity +1 or -1 selects one sector at h = 0"""
        P, two, three, four, diagonal = {j: A.real for j, A in self.powers.items()}, self.two.real.T, self.three.real.T, self.four.real, self.diagonal.real
        mask = 1.0 if parity is None else (self.parity == parity).astype(float)

        def apply(x):
            X = x.reshape(self.shape) * mask
            Y = (X * diagonal + (P[2] @ X) @ two + (P[3] @ X) @ three + four * (P[4] @ X)) * mask
            return (Y if parity is None else Y + 1e3 * x.reshape(self.shape) * (1 - mask)).ravel()
        size = self.diagonal.size
        start = np.random.default_rng(1).normal(size=self.shape) * 1e-3
        start[0] += 1
        e, v = eigsh(LinearOperator((size, size), matvec=apply, dtype=float), k=number, which='SA', tol=1e-11, v0=(start * mask).ravel(), ncv=max(40, 3 * number))
        order = np.argsort(e)
        return e[order], [v[:, i].reshape(self.shape) for i in order]

    def near(self, target, number=3, block=1500, tolerance=3e-6, start=8, most=70):
        """complex levels next to the target: block Davidson method, with the exact inverse in the space of the lowest product states as preconditioner"""
        order = np.argsort((self.space.energy[:, None] + (self.zero - self.zero[0]).real[None, :]).ravel(), kind='stable')[:block]
        i, k = order // KEPT, order % KEPT
        states, inside = np.unique(i, return_inverse=True)
        P = {j: A[states][:, states].toarray()[np.ix_(inside, inside)] for j, A in self.powers.items()}
        low = P[2] * self.two[np.ix_(k, k)] + P[3] * self.three[np.ix_(k, k)] + self.four * P[4] * (k[:, None] == k[None, :])
        low[np.arange(len(i)), np.arange(len(i))] += self.diagonal[i, k]
        inverse = sl.lu_factor(low - target * np.eye(len(i)))
        rest = self.diagonal - target
        rest = np.where(np.abs(rest) < 0.3, 0.3 * rest / np.maximum(np.abs(rest), 1e-12), rest)

        def improve(R):
            Y = R.reshape(self.shape) / rest
            Y[i, k] = sl.lu_solve(inverse, R.reshape(self.shape)[i, k])
            return Y.ravel()
        V, HV = [], []

        def add(t):
            for _ in range(2):
                if V:
                    B = np.array(V)
                    t = t - (B.conj() @ t) @ B
            size = np.linalg.norm(t)
            if size > 1e-10:
                V.append(t / size)
                HV.append(self(V[-1].reshape(self.shape)).ravel())
        for v in eigs(LinearOperator(low.shape, matvec=lambda x: sl.lu_solve(inverse, x), dtype=complex), k=start, which='LM', tol=1e-10, v0=np.ones(len(i), complex))[1].T:
            X = np.zeros(self.shape, complex)
            X[i, k] = v
            add(X.ravel())
        for _ in range(40):
            B, H = np.array(V), np.array(HV)
            G, S = B @ H.T, B @ B.T
            e, c = sl.eig((G + G.T) / 2, (S + S.T) / 2)
            order = np.argsort(np.abs(e - target))
            e, c, X, R = e[order], c[:, order], [], []
            for j in range(min(number, len(e))):
                x = c[:, j] @ B
                size = np.linalg.norm(x)
                X.append(x / size)
                R.append((c[:, j] @ H - e[j] * x) / size)
            open_ = [j for j, r in enumerate(R) if np.linalg.norm(r) > tolerance]
            if not open_:
                break
            if len(V) + 3 > most:
                keep = [c[:, j] @ B for j in range(min(2 * number + 4, len(e)))]
                V.clear()
                HV.clear()
                for x in keep:
                    add(x)
            for j in open_[:3]:
                t, p = improve(R[j]), improve(X[j])
                overlap = X[j] @ p
                add(-t + (p * (X[j] @ t) / overlap if abs(overlap) > 1e-8 else 0))
        return e[:number], [x.reshape(self.shape) for x in X], [np.linalg.norm(r) for r in R]


if __name__ == '__main__' and '--test' in sys.argv:
    space = FockSpace(6.0, 14.0)
    for quadratic, h in ((0.5, 0.0), (0.9, 0.0), (0.9, 0.3), (0.3, 0.1)):           # free field of mass^2 = 2 x quadratic in a field h
        for angle in (0.0, 0.5):
            H = Hamiltonian(space, 6.0, 0.0, h, angle, 1.0, quadratic)
            L, M2 = 6.0 * np.exp(1j * angle), 2 * quadratic
            exact = ((M2 - 1 - M2 * np.log(M2)) / (8 * pi) - h * h / (2 * M2)) * L - np.sqrt(M2) / pi * windings(L * np.sqrt(M2), 1)
            E, X, _ = H.near(H.constant + H.zero[0] - 0.02 - 0.01j, 1)
            E = E[0] * np.exp(-1j * angle)
            print('mass^2 = %.1f, h = %.1f, angle %.1f:  E_0 = %.8f %+.8f i, exact %.8f %+.8f i;  <phi> = %.6f, exact %.6f' % (M2, h, angle, E.real, E.imag, exact.real, exact.imag, H.mean_field(X[0]).real, -h / M2))
