"""Path of the Yang-Lee edge in the plane of the complex field when the temperature is turned from t > 0 to t < 0, from exact diagonalization.

For t > 0 the edge lies on the imaginary axis.  In a finite system it is the exceptional point at which the ground state coalesces with the first excited state,

    (H - E) v = 0,   v^T v = 0,

for a complex symmetric H.  The Newton iteration for (v, E, h) starts at real t and follows the point along t = |t| e^(i chi).

    python calculations/complex_temperature/exceptional_points.py sphere 10 24       fuzzy sphere with N = 10 electrons, |t| N^(1/2nu) = 24 (10 s; N = 11: 25 s); stored: N = 11 ... 15
    python calculations/complex_temperature/exceptional_points.py chain 10 9         Ising chain with L = 10 sites, |t| L = 9 (1 s); stored: L = 10 ... 18

The positions are compared with data/complex_temperature; N <= 13 and L <= 14 are quick, N = 15 has 16760 states.
"""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.inputs import DATA
from calculations.complex_temperature import fuzzy_sphere, ising_chain


class Problem:
    """H = H0 - t X - h Z in the eigenbasis of H at the critical point, sector of the ground state"""

    def __init__(self, H, X, Z, critical, keep=700):
        w, V = np.linalg.eigh(H - critical * X)
        w, V = w[:keep], V[:, :keep]
        X, Z = V.T @ X @ V, V.T @ (Z[:, None] * V)
        connected = np.zeros(len(w), bool)
        connected[0] = True
        while True:
            new = connected | (np.abs(X[:, connected]).max(1) > 1e-6) | (np.abs(Z[:, connected]).max(1) > 1e-6)
            if (new == connected).all():
                break
            connected = new
        self.w, self.X, self.Z = w[connected], X[np.ix_(connected, connected)], Z[np.ix_(connected, connected)]

    def H(self, t, h, K=None):
        return np.diag(self.w[:K]) - t * self.X[:K, :K] - h * self.Z[:K, :K]

    def first(self, t, step, K=90):
        """real t: smallest imaginary field at which the two lowest levels coalesce, with starting values for the iteration"""
        def paired(y):
            e = np.linalg.eigvals(self.H(t, 1j * y, K))
            e = e[np.argsort(e.real)]
            return abs((e[0] - e[1]).imag) > 1e-6 * (1 + abs(e[0]))
        low, high = 0., step
        while not paired(high):
            low, high = high, high + step
        while high - low > 1e-4 * high:
            middle = (low + high) / 2
            low, high = (low, middle) if paired(middle) else (middle, high)
        e, V = np.linalg.eig(self.H(t, 1j * low, K))
        a, b = np.argsort(e.real)[:2]
        va, vb = V[:, a], V[:, b] * np.exp(-1j * np.angle(np.vdot(V[:, a], V[:, b])))
        v = np.zeros(len(self.w), complex)
        v[:len(va)] = va + vb
        return self.solve(t, 1j * low, (e[a] + e[b]) / 2, v)

    def solve(self, t, h, E, v):
        n = len(self.w)
        v = v / np.linalg.norm(v)
        c = v.conj()
        for _ in range(40):
            H = self.H(t, h)
            J = np.zeros((n + 2, n + 2), complex)
            J[:n, :n], J[:n, n], J[:n, n + 1] = H - E * np.eye(n), -v, -(self.Z @ v)
            J[n, :n], J[n + 1, :n] = 2 * v, c
            d = np.linalg.solve(J, -np.concatenate([H @ v - E * v, [v @ v, c @ v - 1]]))
            v, E, h = v + d[:n], E + d[n], h + d[n + 1]
            if abs(d[n + 1]) < 1e-12 * max(1e-3, abs(h)) and np.linalg.norm(d[:n]) < 1e-8 * np.linalg.norm(v):
                return h, E, v
        raise RuntimeError('no convergence at t = %s' % t)

    def path(self, ts, step):
        out = [self.first(ts[0].real, step)]
        for k in range(1, len(ts)):
            h, E, v = out[-1]
            if k > 1:                                                               # extrapolation of ln h and E in ln t
                f = np.log(ts[k] / ts[k - 1]) / np.log(ts[k - 1] / ts[k - 2])
                h, E = h * np.exp(f * np.log(h / out[-2][0])), E + f * (E - out[-2][1])
            out.append(self.solve(ts[k], h, E, v))
        return [q[0] for q in out]


if __name__ == '__main__':
    kind, size, x = sys.argv[1] if len(sys.argv) > 1 else 'sphere', int(sys.argv[2]) if len(sys.argv) > 2 else 10, float(sys.argv[3]) if len(sys.argv) > 3 else 24.
    if kind == 'sphere':
        stored = json.loads((DATA / 'complex_temperature' / 'fuzzy_sphere.json').read_text())['rotated']
        same = [r for r in stored if r['s'] == x]
        run = next((r for r in same if r['N'] == size), None)
        scale = 1 if run else (same[0]['N'] / size)**(1 / (2 * 0.62997097))         # another size: t from the stored run with the same t N^(1/2nu)
        run = run or same[0]
        ts, angle = [scale * complex(*t) for t in run['t']], run['chi']
        P = Problem(*fuzzy_sphere.operators(size), fuzzy_sphere.H_CRITICAL)
        h = P.path(ts, 0.05 * abs(complex(*run['h'][0])))
        reference = [complex(*v) for v in run['h']] if scale == 1 else None
    else:
        run = next((r for r in json.loads((DATA / 'complex_temperature' / 'ising_chain.json').read_text()) if r['L'] == size and r['x'] == x), None)
        angle = np.arange(0, 181, 5.)
        th = x / size * np.exp(1j * np.radians(angle))
        g = ising_chain.transverse_field(th)
        P = Problem(*ising_chain.operators(size), 1.)
        guess = ising_chain.EDGE * abs(th[0])**1.875 / abs(ising_chain.scaled_field(1., g[0]))
        h = P.path(list(g - 1), 0.05 * guess)
        h = [ising_chain.scaled_field(a, b) / (1j * ising_chain.EDGE * abs(c)**1.875 * np.exp(1.875j * np.radians(chi))) for a, b, c, chi in zip(h, g, th, angle)]      # divided by the law of the infinite system
        reference = [complex(*v) for v in run['q']] if run else None
    print('%d states;  arg t, %s%s' % (len(P.w), 'field at the edge' if kind == 'sphere' else 'field at the edge divided by its value in the infinite system', ', stored value' if reference else ''))
    for k in range(0, len(angle), 4):
        print('   %3.0f   %+.6f %+.6f i' % (angle[k], h[k].real, h[k].imag) + ('     %+.6f %+.6f i' % (reference[k].real, reference[k].imag) if reference else ''))
    if reference:
        print('largest relative difference from the stored positions: %.0e' % max(abs(a / b - 1) for a, b in zip(h, reference)))
