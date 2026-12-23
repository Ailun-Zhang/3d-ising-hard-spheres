"""Test of the graphs of three-loop order in one dimension, where the field theory is quantum mechanics and the answer is known exactly.

Bounce in the cubic potential V = q^2/2 - q^3/2:  decay rate of the lowest level.  H = p^2/2 + x^2/2 + g^(1/2) x^3 has the energy sum_n E_n g^n, and

    Im E = -(pi g)^(-1/2) exp[-2/(15 g)] (1 + b_1 g + b_2 g^2 + ...)

determines the growth of the E_n.  The rational numbers b_1 = -169/16 and b_2 = -44507/512 follow from E_1 ... E_100.
Kink in the double well V = (q^2 - 1)^2/8:  splitting of the two lowest levels, (2/sqrt(pi g)) exp[-1/(6 g)] (1 - 71 g/12 - 6299 g^2/288 + ...) (J. Zinn-Justin and U. D. Jentschura, Ann. Phys. 313, 197 (2004)).
With hbar = 4 g the logarithm of the bracket is hbar X_2 + hbar^2 X_3 + ...:

    cubic potential  X_2 = -169/64,  X_3 = -18267/2048,         double well  X_2 = -71/48,  X_3 = -315/128.

On a line the propagator is a sum of two products of functions of one variable.  A graph is then a sum of nested integrals, one for each order of its points.

    python calculations/droplets/three_loop/one_dimension.py          10 s: exact numbers, the graphs, and the program for droplets (graphs.py) with d = 1
"""
import itertools
import sys
from pathlib import Path

import mpmath as mp
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.three_loop.graphs import three_loop
from calculations.droplets.two_loop.waves import CubicBounce1d, Grid

EXACT = {'cubic': (-169 / 64, -18267 / 2048), 'kink': (-71 / 48, -315 / 128)}


def exact_cubic(orders=100, unknowns=34, bits=1500):
    """X_2 and X_3 of the cubic potential from the perturbation series of the lowest level (numbers with a fixed number of binary digits after the point)"""
    # psi = exp(-x^2/2) sum_k g^(k/2) sum_j P[k][j] x^j;  E_n = energy[2 n], the odd orders vanish
    P, energy = [np.array([1 << bits], object)], [1 << (bits - 1)]
    for k in range(1, 2 * orders + 1):
        right, new = np.array([0] * (3 * k + 3), object), np.array([0] * (3 * k + 3), object)
        for m in range(2, k, 2):
            right[: 3 * (k - m) + 1] += energy[m] * P[k - m]
        right = right >> bits
        right[3:3 * k + 1] -= P[k - 1]
        for j in range(3 * k, 0, -2):
            new[j] = (right[j] + ((j + 2) * (j + 1) * new[j + 2] >> 1)) // j
        energy.append(-new[2])
        P.append(new[: 3 * k + 1])
    # dispersion relation: E_n = -pi^(-3/2) (15/2)^(n + 1/2) sum_k b_k (2/15)^k Gamma(n + 1/2 - k)
    with mp.workdps(200):
        A, right = mp.matrix(unknowns, unknowns), mp.matrix(unknowns, 1)
        for i in range(unknowns):
            n = orders - i
            right[i] = -mp.ldexp(energy[2 * n], -bits) * mp.pi**1.5 / mp.mpf(7.5) ** (n + mp.mpf(1) / 2) / mp.gamma(n + mp.mpf(1) / 2)
            for k in range(unknowns):
                A[i, k] = (mp.mpf(2) / 15) ** k * mp.gamma(n + mp.mpf(1) / 2 - k) / mp.gamma(n + mp.mpf(1) / 2)
        _, b1, b2 = mp.lu_solve(A, right)[:3]
        return float(b1 / 4), float((b2 - b1**2 / 2) / 16)


class Line:
    """fluctuations around the kink or the bounce on the whole line: G(x, y) = psi(x_<) p(x_>) + psi(x_>) q(x_<), orthogonal to the translation psi"""

    def __init__(self, kind, length=52.0, panel=1.0, p=16):
        n = 2 * int(np.ceil(length / panel))
        self.g = g = Grid(np.linspace(-length, length, n + 1), p)
        x, self.kind = g.r, kind
        t, c, self.x, middle = np.tanh(x / 2), 1 / np.cosh(x / 2) ** 2, x, n // 2
        if kind == 'kink':
            f, self.slope, curvature, self.S = t, c / 2, -t * c / 2, 2 / 3
            self.V3, self.V4, W, self.v3, self.v4 = 3 * f, 3 + 0 * f, (3 * f * f - 1) / 2, 3.0, 3.0
        else:
            f, self.slope, curvature, self.S = c, -c * t, -c * (1 - 3 * t * t) / 2, 8 / 15
            self.V3, self.V4, W, self.v3, self.v4 = -3 + 0 * f, 0 * f, 1 - 3 * f, -3.0, 0.0
        self.J = -curvature / self.S
        psi, even = self.slope / np.sqrt(self.S), kind == 'kink'
        # second solution of the fluctuation equation, from the middle outwards
        y, z = (0.0, -1 / psi[middle, 0]) if even else (np.sqrt(self.S) / curvature[middle, 0], 0.0)
        phi = np.zeros_like(x)
        for k in range(middle, n):
            I = g.h[k] * g.P.J
            phi[k] = np.linalg.solve(np.eye(p) - I @ I * W[k][None, :], y + I.sum(1) * z)
            y, z = phi[k, -1], (z + I @ (W[k] * phi[k]))[-1]
        phi[:middle] = (-1 if even else 1) * phi[middle:][::-1, ::-1]
        left, right, C = g.cumL(psi**2), g.cumR(psi**2), g.cumL(psi * phi)
        C = C - C[middle, 0]
        self.psi, self.q, pp = psi, psi * C - phi * left, phi * right + psi * C
        self.p = pp
        k = (middle + 2, 3)
        self.p = pp - self.apply(psi)[k] / psi[k] * psi
        self.low, self.high, self.D = [self.psi, self.q], [self.p, self.psi], psi * (self.p + self.q)

    def apply(self, f):
        """int G(x, y) f(y) dy"""
        g = self.g
        return self.p * g.cumL(self.psi * f) + self.psi * g.cumL(self.q * f) + self.psi * g.cumR(self.p * f) + self.q * g.cumR(self.psi * f)

    def graph(self, weights, lines, margin=24.0):
        """integral of the graph with a weight at every point, minus its value in the homogeneous phase"""
        n, g, out = len(weights), self.g, np.zeros_like(self.x)
        for order in itertools.permutations(range(n)):
            place = {v: i for i, v in enumerate(order)}
            oriented = [(i, j) if place[i] < place[j] else (j, i) for i, j in lines]
            for ranks in itertools.product((0, 1), repeat=len(lines)):
                h = list(weights)
                for (i, j), r in zip(oriented, ranks):
                    h[i], h[j] = h[i] * self.low[r], h[j] * self.high[r]
                L = R = 1.0
                for i in range(place[0]):
                    L = g.cumL(h[order[i]] * L)
                for i in range(n - 1, place[0], -1):
                    R = g.cumR(h[order[i]] * R)
                out = out + h[0] * L * R
        inside = np.abs(g.mid) < self.x[-1, -1] - margin
        return ((out - out[np.nonzero(inside)[0][-1], 8]) * g.w)[inside].sum()

    def three_loop(self):
        """X_2, and the graphs of X_3 as in graphs.py"""
        g, x, V3, V4, D, G0, v3, v4, S = self.g, self.x, self.V3, self.V4, self.D, 0.5, self.v3, self.v4, self.S
        inside = np.abs(g.mid) < x[-1, -1] - 24.0
        I = lambda f: (f * g.w)[inside].sum()
        A, tau = x * self.slope / (2 * S), self.apply(V3 * D)
        shift, far = -tau / 2 + A, -0.5 * v3 * G0 * (np.sign(x) if self.kind == 'kink' else 1.0)
        alpha, g0, local = I(self.J * shift), I(self.J * A), V4 * D / 2 + V3 * shift
        x2 = -I(V4 * D * D - v4 * G0**2) / 8 + I(V3 * D * tau - (v3 * G0) ** 2) / 8 + self.graph([V3, V3], [(0, 1)] * 3) / 12 - I(x * self.slope * V3 * D) / (4 * S)
        pair = [(0, 1), (0, 1)]
        return x2, {
            'self-energies': (self.graph([local, local], pair) / 4 - self.graph([local, V3, V3], [(0, 1), (1, 2), (1, 2), (2, 0)]) / 4 + self.graph([V3] * 4, pair + [(1, 2), (2, 3), (2, 3), (3, 0)]) / 16
                              + I(local * A**2) / 2 - self.graph([V3 * A, V3 * A], pair) / 4 + g0**2 / 4),
            'shift squared': -I(V4 * D * shift**2 - v4 * G0 * far**2) / 4,
            'shift cubed': -I(V3 * shift**3 - v3 * (np.sign(x) if self.kind == 'kink' else 1.0) * far**3) / 6,
            'shift, three lines': self.graph([V4 * shift, V3], pair + [(0, 1)]) / 6,
            'four lines': self.graph([V4, V4], pair + pair) / 48,
            'two pairs of lines': -self.graph([V4, V3, V3], pair + [(0, 2), (0, 2), (1, 2)]) / 8,
            'tetrahedron': self.graph([V3] * 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) / 24,
            'translations': -0.5 * alpha**2 + alpha * g0 - 0.75 * g0**2 - I(V3 * A**3) / 3}


if __name__ == '__main__':
    x2, x3 = exact_cubic()
    print('cubic potential, perturbation series of the lowest level:  X_2 = %.12f (-169/64 = %.12f),  X_3 = %.12f (-18267/2048 = %.12f)' % (x2, EXACT['cubic'][0], x3, EXACT['cubic'][1]))
    for kind, name in (('cubic', 'cubic potential'), ('kink', 'double well')):
        x2, graphs = Line(kind, 56.0, 0.8, 18).three_loop()
        x3 = sum(graphs.values())
        print('\n%s, graphs' % name)
        for k, v in graphs.items():
            print('   %-22s %+.9f' % (k, v))
        print('   X_2 = %.9f, exact %.9f;   X_3 = %.9f, exact %.9f, difference %.0e' % (x2, EXACT[kind][0], x3, EXACT[kind][1], abs(x3 - EXACT[kind][1])))
        if kind == 'cubic':
            radial, two, _ = three_loop(CubicBounce1d(Lw=44.0, plen=1.0), 1, n_out=16)
            print('   program for droplets: X_2 = %.6f, X_3 without the tetrahedron %.6f, difference to the graphs above %.0e' % (two, sum(radial.values()), abs(sum(radial.values()) - x3 + graphs['tetrahedron'])))
