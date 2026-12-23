"""Test of the graphs of three-loop order in two dimensions: a straight wall that winds once around a circle of length l.

Such a wall is a relativistic particle of mass M, which propagates for the imaginary time l.  Up to terms of the order exp(-3^(1/2) l/2) its partition function is

    Z_1/Z_0 = (M L/pi) K_1(M l),        L: length of the other direction.

With M = (1/hbar)(2/3 + hbar M_1 + hbar^2 M_2 + hbar^3 M_3) the logarithm has the terms

    X_2 = -l M_2 + (3/4) M_1 + 9/(16 l),        X_3 = -l M_3 + (3/4) M_2 - (9/16) M_1^2 - (27/32) M_1/l - 27/(64 l^2).

The formula for X_3 is the one for droplets (graphs.py), with one translation.  The profile tanh(z/2) and the waves on it are known in closed form.  Everything in X_3 except M_3 is a test, above all the constant,
(3/4) M_2 - (9/16) M_1^2 = -0.05769.

    python calculations/droplets/three_loop/wall_on_circle.py               1 s: fit to the stored lengths l = 8 ... 24
    python calculations/droplets/three_loop/wall_on_circle.py 8             30 s: one length again
    python calculations/droplets/three_loop/wall_on_circle.py --run         8 min: all lengths again, written to build/three_loop
"""
import json
import sys
import time
from pathlib import Path

import numpy as np
from scipy.special import k0

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.three_loop.graphs import GaussPanel, cumulated, points
from calculations.droplets.three_loop.one_dimension import Line
from calculations.droplets.three_loop.tetrahedron import NEAR, REACH, WIDE, Mesh, trace
from critical_droplets.solver.inputs import DATA, low_priority, output

STORED, pi = DATA / 'three_loop' / 'circle.jsonl', np.pi
M1, M2 = 1 / (4 * np.sqrt(3)) - 3 / (2 * pi), 0.006313889                           # mass of the wall to one and two loops (calculations/droplets/two_loop)
EXACT = 3 / 4 * M2 - 9 / 16 * M1**2, -27 / 32 * M1, -27 / 64                        # coefficients of 1, 1/l, 1/l^2 in X_3
V3 = lambda z: 3 * np.tanh(z / 2)


class Wall:
    """waves on a flat wall:  G = sum_n deg_n/A P_n g_n(z, z'), transverse wave numbers k_n, kappa_n = (1 + k_n^2)^(1/2);  A: area of the wall"""

    def __init__(self, k, deg, area, last, Z=17.0, out_len=2.0, n_out=8, reach=15.0):
        self.k, self.kappa, self.deg, self.area, self.last, self.reach = k, np.sqrt(1 + k**2), deg, area, last, reach
        self.line, self.S = Line('kink', 44.0), area * 2 / 3
        self.panel, self.outer = GaussPanel(8), GaussPanel(n_out)
        self.outer_edges = np.linspace(-Z, Z, 2 * int(np.ceil(Z / out_len)) + 1)
        self.X, self.wX = points(self.outer_edges, self.outer)

    def factors(self, z, kappa):
        """g_n = exp(-kappa |z - z'|) a(z_<) b(z_>)/w"""
        q, t = 2 * kappa[:, None], np.tanh(z / 2)[None]
        return (3 * t * t - 3 * q * t + q * q - 1) / ((q + 1) * (q + 2)), (3 * t * t + 3 * q * t + q * q - 1) / ((q + 1) * (q + 2))

    def wronskian(self, kappa):
        q = 2 * kappa
        return np.where(q > 2, q * (q - 1) * (q - 2) / ((q + 1) * (q + 2)), 1.0)

    def translation(self, z):
        g, line = self.line.g, self.line
        return g.ev(line.psi, z), g.ev(line.p, z), g.ev(line.q, z)

    def waves(self, z1, z2, n, vacuum=False):
        """g_0 ... g_n at pairs of points;  g_0 without the translation of the wall"""
        low, high, kappa = np.minimum(z1, z2), np.maximum(z1, z2), self.kappa[: n + 1]
        out = np.exp(-kappa[:, None] * (high - low)[None])
        if vacuum:
            return out / (2 * kappa[:, None])
        out = out * self.factors(low, kappa)[0] * self.factors(high, kappa)[1] / self.wronskian(kappa)[:, None]
        (psi, _, q), (psi2, p, _) = self.translation(low), self.translation(high)
        out[0] = psi * p + psi2 * q
        return out

    def difference(self, z1, z2, n):
        """g_n on the wall minus g_n in the vacuum, without cancellation"""
        low, high, kappa = np.minimum(z1, z2), np.maximum(z1, z2), self.kappa[: n + 1][:, None]
        q, s, t = 2 * kappa, np.tanh(low / 2)[None], np.tanh(high / 2)[None]
        free = np.exp(-kappa * (high - low)[None]) / (2 * kappa)
        c2, c1, c0 = 3 * (s * s + t * t) - 2 - 9 * s * t, 3 * t * (3 * s * s - 1) - 3 * s * (3 * t * t - 1), (3 * s * s - 1) * (3 * t * t - 1)
        with np.errstate(all='ignore'):
            out = free * (3 * (t - s) * q**3 + (c2 + 5) * q * q + c1 * q + (c0 - 4)) / ((q * q - 1) * (q * q - 4))
        out[0] = self.waves(z1, z2, 0)[0] - free[0]
        return out

    def edges(self, X):
        """panels around X, matched to the largest wave number"""
        k, s, q = self.k[self.last], [0.0], 2e-4
        while q < 1.5 / k:
            s.append(q)
            q *= 4
        q = s[-1]
        while q < 14 / k:
            q += 4 / k
            s.append(q)
        while q < self.reach:
            q = min(q * 1.35, q + 2.0)
            s.append(q)
        s = np.array(s)
        e = np.unique(np.concatenate([X - s, X + s, self.outer_edges[(self.outer_edges > X - s[-1]) & (self.outer_edges < X + s[-1])]]))
        return e[np.append(True, np.diff(e) > 1e-10)]

    def solve(self, source, half, z, X, vacuum):
        """int g_n(z, z') source_n(z') dz'"""
        kappa = self.kappa[: source.shape[0]]
        E = np.exp(np.clip(kappa[:, None] * (z - X)[None], -600, 600))
        a, b = (1.0, 1.0) if vacuum else self.factors(z, kappa)
        w = 2 * kappa if vacuum else self.wronskian(kappa)
        out = (b / E * cumulated(self.panel, a * E * source, half) + a * E * cumulated(self.panel, b / E * source, half, True)) / w[:, None]
        if not vacuum:
            (psi, p, q), f = self.translation(z), source[:1]
            out[0] = (p * cumulated(self.panel, psi * f, half) + psi * cumulated(self.panel, q * f, half) + psi * cumulated(self.panel, p * f, half, True) + q * cumulated(self.panel, psi * f, half, True))[0]
        out[kappa[:, None] * np.abs(z - X)[None] > 14] = 0
        return out

    def graphs(self):
        """all graphs of X_3 except the tetrahedron, and X_2.  The geometry enters through the methods coincident, squares, sums, few_lines, and square of the classes for the circle and the sphere"""
        line, g, z, A = self.line, self.line.g, self.line.x, self.area
        integral = lambda f: A * (f * g.w)[np.abs(g.mid) < 24].sum()
        W3, D, Dv = V3(z), self.coincident(z.ravel()).reshape(z.shape), self.vacuum
        J, shape = line.J * line.S / self.S, z * line.slope / (2 * self.S)
        tau = line.apply(W3 * D)
        shift = -tau / 2 + shape
        local = 1.5 * D + W3 * shift
        shift_v, local_v, alpha, g0 = -1.5 * Dv, -3 * Dv, integral(J * shift), 1 / (4 * self.S)
        n, X = self.last + 1, self.X
        rows, density = {k: np.zeros((n, X.size, X.size)) for k in ('G', 'K', 'G0', 'K0')}, {k: np.zeros(X.size) for k in ('pairs', 'mixed', 'local', 'four', 'three', 'shifted')}
        for i in np.nonzero(X > 0)[0]:                                              # the other half follows by reflection
            x, at = X[i], np.array([X[i]])
            edges = self.edges(x)
            half, (y, dy) = 0.5 * np.diff(edges), points(edges, self.panel)
            B, B0, lines = self.squares(x, y)
            far = self.kappa[:n, None] * np.abs(y - x)[None] > 20
            v, vx, here = V3(y), V3(x), lambda f: g.ev(f, y)
            b, b0 = np.where(far, 0, v * B), np.where(far, 0, 3 * B0)
            G, G0 = self.waves(y, np.full_like(y, x), self.last), self.waves(y, np.full_like(y, x), self.last, True)
            u, u0 = self.solve(b, half, y, x, False), self.solve(b0, half, y, x, True)
            C, C0 = -0.5 * vx * u, -1.5 * u0
            C[0] += A * g.ev(J, at)[0] * here(shape)
            density['pairs'][i], density['mixed'][i] = self.sums(vx, 3 * (b * u) @ dy, 3 * (b0 * u0) @ dy, (G * here(local) * C) @ dy - (G0 * local_v * C0) @ dy)
            density['local'][i] = g.ev(local, at)[0] * ((B[0] * here(local)) @ dy) - local_v**2 * (B0[0] @ dy)
            density['three'][i], density['shifted'][i], density['four'][i] = self.few_lines(x, v, lines, dy, g.ev(shift, at)[0], shift_v)
            L, m = np.zeros((y.size, X.size)), self.outer.n
            panel, inside = np.clip(np.searchsorted(self.outer_edges, y, side='right') - 1, 0, self.outer_edges.size - 2), (y > self.outer_edges[0]) & (y < self.outer_edges[-1])
            for p in np.unique(panel[inside]):
                q, (e0, e1) = inside & (panel == p), self.outer_edges[p:p + 2]
                L[np.ix_(q, np.arange(p * m, (p + 1) * m))] = self.outer.interp((y[q] - 0.5 * (e0 + e1)) / (0.5 * (e1 - e0)))
            K = -0.5 * vx * b
            K[0] += A * g.ev(J, at)[0] * here(J)
            for name, M in (('G', G), ('K', K), ('G0', G0), ('K0', -1.5 * b0)):
                rows[name][:, i] = M @ (dy[:, None] * L)
                rows[name][:, X.size - 1 - i] = rows[name][:, i][:, ::-1]
        P, P0, deg = rows['G'] @ rows['K'], rows['G0'] @ rows['K0'], self.deg[:n]
        two = lambda k: 2 * A * (self.wX[X > 0] @ density[k][X > 0])
        square = self.square(deg @ np.einsum('nij,nji->ni', P, P), deg @ np.einsum('nij,nji->ni', P0, P0))
        out = {'self-energies': two('local') / 4 + two('mixed') / 2 + square / 4, 'shift squared': -0.75 * integral(D * shift**2 - Dv * shift_v**2), 'shift cubed': -integral(W3 * shift**3 - 3 * shift_v**3) / 6,
               'shift, three lines': two('shifted') / 6, 'four lines': two('four') / 48, 'two pairs of lines': -two('pairs') / 8,
               'translations': -0.5 * alpha**2 + alpha * g0 - 0.75 * g0**2 - integral(W3 * shape**3) / 3}
        return out, -3 / 8 * integral(D * D - Dv**2) + integral(W3 * D * tau - 9 * Dv**2) / 8 + two('three') / 12 - integral(z * line.slope * W3 * D) / (4 * self.S)


class Circle(Wall):
    def __init__(self, length):
        n = np.arange(int(200 * length / (2 * pi)) + 1)
        super().__init__(2 * pi * n / length, np.where(n == 0, 1.0, 2.0), length, int(np.ceil(11 * length / (2 * pi))))
        self.vacuum = 2 * sum(k0(j * length) for j in range(1, 30)) / (2 * pi)       # normal ordering on the infinite line

    def coincident(self, z):
        return self.vacuum + (self.deg / self.area) @ self.difference(z, z, self.k.size - 1)

    def squares(self, X, z):
        n, h, k_last = self.last + 1, self.area / 2, self.k[self.last]
        out, out0, lines, step = np.empty((n, z.size)), np.empty((n, z.size)), np.empty((4, z.size)), min(5.0 / k_last, h / 2)
        for i, q in enumerate(z):
            d, e, s = abs(q - X), [0.0], max(abs(q - X), 1e-6)
            while s < step:
                e.append(s)
                s *= 3
            y, w = points(np.concatenate([e, np.linspace(e[-1], h, int(np.ceil((h - e[-1]) / step)) + 1)[1:]]), self.panel)
            w = 2 * w
            c = (self.deg / self.area)[:, None] * self.difference(np.array([q]), np.array([X]), self.k.size - 1)
            top = min(max(int(np.searchsorted(self.kappa * d, 38.0)) if d > 0 else self.k.size - 1, 5), self.k.size - 1)
            G0 = sum(k0(np.sqrt(d**2 + (y + j * self.area) ** 2)) for j in range(-4, 5)) / (2 * pi)
            G = G0 + c[: top + 1, 0] @ np.cos(np.outer(self.k[: top + 1], y))
            waves = np.cos(np.outer(self.k[:n], y))
            out[:, i], out0[:, i] = waves @ (w * G**2), waves @ (w * G0**2)
            lines[:, i] = w @ G**3, w @ G0**3, w @ G**4, w @ G0**4
        return out, out0, lines

    def sums(self, vx, pairs, pairs0, mixed):
        deg = self.deg[: self.last + 1] / self.area
        return deg @ (pairs - pairs0), deg @ mixed

    def few_lines(self, x, v, lines, dy, shift, shift_v):
        three, three0 = (v * lines[0]) @ dy, 3 * lines[1] @ dy
        return V3(x) * three - 3 * three0, 3 * (shift * three - shift_v * three0), 9 * (lines[2] - lines[3]) @ dy

    def square(self, wall, vacuum):
        return (wall - vacuum).sum()

    def tetrahedron(self, cutoffs=(3.0, 4.0, 5.5)):
        """extrapolated with the powers 4 and 6 of the largest wave number"""
        X, wX = points(np.linspace(0, 12.0, 6), GaussPanel(8))
        steps = np.array([0.0, *NEAR, *(NEAR[-1] + WIDE * np.arange(1, int(np.ceil((REACH - NEAR[-1]) / WIDE)) + 1))])
        values, k = [], []
        for cutoff in cutoffs:
            L, density = int(np.ceil(cutoff * self.area / (2 * pi))), []
            for x in X:
                mesh = Mesh(np.concatenate([x - steps[:0:-1], x + steps]))
                N, z, traces = mesh.r.size, mesh.all, []
                for vacuum in (False, True):
                    vertex, at_x = (3.0, 3.0) if vacuum else (V3(mesh.r), V3(x))
                    line = self.waves(mesh.r, np.full(N, x), 2 * L, vacuum) * vertex * 2 * pi / self.area
                    traces.append(at_x * trace(2, line, mesh.matrix(lambda i, j: self.waves(z[i], z[j], L, vacuum))))
                density.append(traces[0] - traces[1])
            values.append(2 * self.area * (wX @ np.array(density)) / 24)
            k.append((L + 1) * 2 * pi / self.area)
        k = np.array(k)
        return np.linalg.lstsq(np.stack([np.ones(len(k)), k**-4, k**-6], 1), np.array(values), rcond=None)[0][0]


def one_length(length):
    """X_2 and X_3"""
    circle = Circle(length)
    graphs, x2 = circle.graphs()
    graphs['tetrahedron'] = circle.tetrahedron()
    return dict(length=length, X2=float(x2), X3=float(sum(graphs.values())), graphs={k: float('%.8g' % v) for k, v in graphs.items()})


if __name__ == '__main__':
    rows = [json.loads(line) for line in open(STORED, encoding='utf-8')]
    lengths = [r['length'] for r in rows] if '--run' in sys.argv else [float(a) for a in sys.argv[1:]]
    if lengths:
        low_priority()
        with open(output('three_loop/circle.jsonl'), 'w', encoding='utf-8', newline='\n') as f:
            for length in lengths:
                start, r = time.time(), one_length(length)
                f.write(json.dumps(r) + '\n')
                old = [q for q in rows if q['length'] == length]
                print('l = %4g   X_2 = %.6f, exact %.6f;   X_3 = %.6f, exact without -l M_3 %.6f;   difference to the stored X_3 %s   (%.0f s)' % (
                    length, r['X2'], -length * M2 + 3 / 4 * M1 + 9 / (16 * length), r['X3'], EXACT[0] + EXACT[1] / length + EXACT[2] / length**2, '%.0e' % abs(r['X3'] - old[0]['X3']) if old else '-', time.time() - start), flush=True)
        sys.exit()
    l, X = np.array([(r['length'], r['X3']) for r in rows]).T
    for r in rows:
        print('l = %4g   X_2 = %.6f, exact %.6f;   X_3 = %.6f' % (r['length'], r['X2'], -r['length'] * M2 + 3 / 4 * M1 + 9 / (16 * r['length']), r['X3']))
    m = l >= 10
    c = np.linalg.lstsq(np.stack([-l, 1 + 0 * l], 1)[m], (X - EXACT[1] / l - EXACT[2] / l**2)[m], rcond=None)[0]
    print('constant in X_3 from l >= 10: %.5f, exact %.5f;   mass of the wall, M_3 = %.6f' % (c[1], EXACT[0], c[0]))
    c = np.linalg.lstsq(np.stack([-l, 1 + 0 * l, 1 / l], 1)[m], (X - EXACT[2] / l**2)[m], rcond=None)[0]
    print('with the coefficient of 1/l left free as well: %.4f, %.3f, exact %.4f, %.3f' % (c[1], c[2], EXACT[0], EXACT[1]))
