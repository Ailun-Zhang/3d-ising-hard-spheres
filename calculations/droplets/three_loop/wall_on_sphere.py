"""Interface tension of the phi^4 theory in three dimensions to three loops, from a flat wall that covers a sphere: the space S^2(rho) x R.

    Sigma = (2/3 hbar)(1 + 1.9120 a + 1.8118 a^2 - 2.460(1) a^3),        a = 3 hbar/(8 pi)

In this space the profile tanh(z/2) is exact, there is one translation and no unstable mode, and the waves are products of spherical harmonics and known functions of z.  For a wall of the area A = 4 pi rho^2

    X_2 = -(2/3) A (3/8 pi)^2 T_2 + O(1),        X_3 = -(2/3) A (3/8 pi)^3 T_3 + O(1)

with corrections in powers of 1/rho^2.  T_2 is known (calculations/droplets/two_loop/flat_wall.py) and serves as a test.  The graphs are those of a droplet (graphs.py, tetrahedron.py).  The free propagator on the sphere is a
sum over the geodesics between two points.  With T_3 and the expansions of homogeneous_phase.py the tension is a function of the renormalized coupling u_R = 3 chi/(M_0^2 xi^3).

    python calculations/droplets/three_loop/wall_on_sphere.py                1 s: T_2 and T_3 from the stored walls, rho = 3.5 ... 10
    python calculations/droplets/three_loop/wall_on_sphere.py 4              4 min: one wall again
    python calculations/droplets/three_loop/wall_on_sphere.py --vacuum       3 min: the graph with six lines in the vacuum of S^2(rho) x R
"""
import json
import sys
import time
from pathlib import Path

import numpy as np
from scipy.special import k0, k1

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.three_loop.conversion import B3, MAGNETIZATION, T3, inverse, logarithm, product, series
from calculations.droplets.three_loop.graphs import GaussPanel, I4_hom, points, tail_of_waves
from calculations.droplets.three_loop.tetrahedron import HOMOGENEOUS, NEAR, REACH, WIDE, Mesh, limits, trace
from calculations.droplets.three_loop.wall_on_circle import V3, Wall
from calculations.droplets.two_loop.weight import M1 as B1, M2 as B2, T1, T2
from critical_droplets.solver.inputs import DATA, low_priority, output

STORED, pi = DATA / 'three_loop' / 'sphere.jsonl', np.pi
INVERSE_SUSCEPTIBILITY = 1.0, 0.5, 0.75, -2.3051965
VACUUM = 0.5168606756, 0.4359331898                                                 # graph with six lines in the vacuum relative to flat space: 1 + c_1/rho^2 + c_2/rho^4 (option --vacuum)


class Vacuum:
    """free propagator G of mass 1 on S^2(rho) x R, and H = -dG/dm^2.  With mu^2 = 1 - 1/(4 rho^2) and s_n^2 = z^2 + rho^2 (phi + 2 pi n)^2

    G(z, theta) = 2^(1/2)/(4 pi^2 rho) int_theta^pi dphi (cos theta - cos phi)^(-1/2) sum_n (-1)^n mu rho^2 (phi + 2 pi n) K_1(mu s_n)/s_n"""

    def __init__(self, rho):
        self.rho, self.mu = rho, np.sqrt(1 - 1 / (4 * rho**2))
        m, self.b = self.mu, ((1 / 12) / rho**2, (7 / 480) / rho**4)
        self.G0 = -m / (4 * pi) + (1 / (4 * pi * rho**2 * m)) * (1 / 24 + 7 / (1920 * (rho * m) ** 2) + 31 / (21504 * (rho * m) ** 4))     # dimensional regularization at coincident points
        self.H0 = 1 / (8 * pi * m) + self.b[0] / (16 * pi * m**3) + 3 * self.b[1] / (32 * pi * m**5)

    def __call__(self, z, theta):
        z, theta, rho, m, (b1, b2) = np.abs(z), np.asarray(theta, float), self.rho, self.mu, self.b
        s = np.sqrt(z * z + (rho * theta) ** 2)
        G, H, close = np.empty_like(s), np.empty_like(s), s < 0.05
        x, t = s[close], theta[close]
        front = np.sqrt(np.where(t > 1e-9, t / np.maximum(np.sin(t), 1e-300), 1.0)) * np.exp(-m * x)
        G[close] = front * (1 / (4 * pi * x) + b1 / (8 * pi * m) + b2 * (1 + m * x) / (16 * pi * m**3))
        H[close] = front * (1 / (8 * pi * m) + b1 * (1 + m * x) / (16 * pi * m**3) + b2 * ((m * x) ** 2 + 3 * (1 + m * x)) / (32 * pi * m**5))
        far = np.nonzero(~close)[0]
        far = far[np.argsort(s[far])]
        for part in np.array_split(far, max(1, far.size // 4000)):
            if part.size == 0:
                continue
            a, t, zz = s[part][:, None], theta[part][:, None], z[part][:, None]
            top = np.arcsinh(np.minimum(np.sqrt(np.maximum(pi**2 - t * t, 1e-30)), 34 / (m * rho)) * rho / a)
            n = int(np.ceil(top.max() / 0.12)) + 1
            k = np.arange(n + 1)[None]
            weight = top / n * np.where((k == 0) | (k == n), 0.5, 1.0) * a / rho * np.cosh(top * k / n)
            v = a / rho * np.sinh(top * k / n)                                      # phi^2 = theta^2 + v^2
            phi = np.sqrt(t * t + v * v)
            with np.errstate(all='ignore'):
                root = np.where(v > 1e-12, v / np.sqrt(2 * np.sin((phi + t) / 2) * np.sin(v * v / (2 * (phi + t)))), np.sqrt(2 * np.where(t > 1e-9, t / np.sin(t), 1.0)))
            g = h = 0.0
            for j, sign in ((0, 1.0), (-1, -1.0)):
                p = phi + 2 * pi * j
                q = np.sqrt(zz * zz + (rho * p) ** 2)
                g, h = g + sign * m * rho**2 * p / q * k1(m * q), h + sign * 0.5 * rho**2 * p * k0(m * q)
            factor = np.sqrt(2) / (4 * pi**2 * rho) * weight * root / phi
            G[part], H[part] = (factor * g).sum(1), (factor * h).sum(1)
        return G, H

    def integrals(self):
        """int G^3 and int G^4;  int G^3 in flat space is set to zero, as everywhere for the mass 1"""
        panel, rho, three, four, d0 = GaussPanel(16), self.rho, 0.0, 0.0, self.G0 + 1 / (4 * pi)
        for z, dz in zip(*points(np.concatenate([[0], np.geomspace(1e-6, 1, 22), np.arange(2, 21, 1.5)]), panel)):
            step, e, t = min(0.25, 1.2 / rho), [0.0], z / rho
            while t < step:
                e.append(t)
                t *= 2.2
            theta, w = points(np.array(e + list(np.arange(step, pi, step)) + [pi]), panel)
            G, r = self(np.full(theta.size, z), theta)[0], np.sqrt(z * z + (rho * theta) ** 2)
            flat, sine = np.exp(-r) / (4 * pi * r), np.sin(theta)
            three += 4 * pi * rho**2 * dz * (w @ (sine * G**3 - theta * flat**3))
            four += 4 * pi * rho**2 * dz * (w @ (sine * G**4 - theta * flat**4 - 4 * d0 * theta * flat**3))
        return three, four + I4_hom(3, 1.0)


class Sphere(Wall):
    def __init__(self, rho, largest=18.0, sums=40.0):
        """largest, sums: last wave number of G^2, and of the sums for G, in units of the mass"""
        last = int(np.ceil(largest * rho))
        self.rho, self.top = rho, max(int(np.ceil(sums * rho)), last)
        l = np.arange(max(self.top, 200) + 1.0)
        super().__init__((l + 0.5) / rho, 2 * l + 1, 4 * pi * rho**2, last)
        self.kappa, self.nu, self.free = np.sqrt(1 + l * (l + 1) / rho**2), l + 0.5, Vacuum(rho)
        self.vacuum, (self.three, self.four) = self.free.G0, self.free.integrals()

    potential = staticmethod(lambda z: -1.5 / np.cosh(z / 2) ** 2)                  # V'' - 1

    def leading(self, dz, n):
        """waves of H"""
        k = self.kappa[: n + 1, None]
        return (1 + k * dz[None]) * np.exp(-k * dz[None]) / (4 * k**3)

    def excess(self, z):
        """G on the wall minus G in the vacuum at coincident points"""
        n, v = self.top, self.potential(z)
        return -v * self.free.H0 + (self.deg[: n + 1] / self.area) @ (self.difference(z, z, n) + v[None] * self.leading(0 * z, n))

    def coincident(self, z):
        return self.vacuum + self.excess(z)

    def angles(self, dz):
        theta, weight, first, n = [], [], [], 0
        for d in dz:
            step, e, t = min(5.0 / max(min(self.last, 22 * self.rho / max(d, 1e-9)), 1), 0.5), [0.0], max(d / self.rho, 1e-7)
            while t < step:
                e.append(t)
                t *= 3.0
            x, w = points(np.concatenate([e, np.linspace(e[-1], pi, int(np.ceil((pi - e[-1]) / step)) + 1)[1:]]), self.panel)
            theta.append(x)
            weight.append(w * 2 * pi * self.rho**2 * np.sin(x))
            first.append(n)
            n += x.size
        return np.concatenate(theta), np.concatenate(weight), np.array(first)

    def squares(self, X, z, wall=True):
        n, dz = self.last + 1, np.abs(z - X)
        theta, w, first = self.angles(dz)
        row, c = np.repeat(np.arange(z.size), np.diff(np.append(first, theta.size))), np.cos(theta)
        G0, H = self.free(dz[row], theta)
        dG = np.zeros_like(G0)
        if wall:                                                                    # leading term of G - G_0 in closed form, the rest as a sum over the waves
            v, top = self.potential(0.5 * (z + X)), self.top
            f = (self.deg[: top + 1] / self.area)[:, None] * (self.difference(z, np.full_like(z, X), top) + v[None] * self.leading(dz, top))
            needed = np.array([min(top, np.searchsorted(self.kappa[: top + 1] * d, 38.0)) if d > 0 else top for d in dz])
            order = np.argsort(-needed[row], kind='stable')
            cs, rs, last = c[order], row[order], needed[row[order]]
            total, before, P = np.zeros_like(c), np.ones_like(cs), cs.copy()
            for l in range(top + 1):
                m = int(np.searchsorted(-last, -l, side='right'))
                if m == 0:
                    break
                total[:m] += f[l][rs[:m]] * (before if l == 0 else P)[:m]
                if l:
                    before, P = P[:m], ((2 * l + 1) * cs[:m] * P[:m] - l * before[:m]) / (l + 1)
            dG[order] = total
            dG = dG - v[row] * H
        G, out, out0, before, P = G0 + dG, np.empty((n, z.size)), np.empty((n, z.size)), np.ones_like(c), c.copy()
        for l in range(n):
            Y = before if l == 0 else P
            out[l], out0[l] = np.add.reduceat(w * G**2 * Y, first), np.add.reduceat(w * G0**2 * Y, first)
            if l:
                before, P = P, ((2 * l + 1) * c * P - l * before) / (l + 1)
        self.sample = row, w, G, G0, np.sqrt(dz[row] ** 2 + (self.rho * theta) ** 2)
        sum_ = lambda f: np.add.reduceat(w * f, first)
        d0 = self.excess(np.array([X]))[0] if wall else 0.0
        return out, out0, (sum_(G**3 - G0**3), sum_(G0**3), sum_(4 * G0**3 * (dG - d0) + 6 * G0**2 * dG**2 + 4 * G0 * dG**3 + dG**4))

    def tail(self, t, first):
        n = t.shape[0]
        return tail_of_waves(t, self.nu[:n], first, 0.45 * self.nu[n - 1])[0]

    def vacuum_pairs(self):
        """densities int B^2 G and int B^2 G^2 in the vacuum, from many waves"""
        big = Sphere.__new__(Sphere)
        big.__dict__.update(self.__dict__)
        big.last = int(60.0 * self.rho)
        l = np.arange(big.last + 1.0)
        big.kappa, big.deg, big.nu, big.k, big.outer_edges = np.sqrt(1 + l * (l + 1) / self.rho**2), 2 * l + 1, l + 0.5, (l + 0.5) / self.rho, np.array([-30.0, 30.0])
        edges = big.edges(0.0)
        z, dz = points(edges, self.panel)
        B = np.where(big.kappa[:, None] * np.abs(z)[None] > 20, 0, big.squares(0.0, z, wall=False)[1])
        y = big.solve(B, 0.5 * np.diff(edges), z, 0.0, True)
        return big.tail(big.deg / self.area * ((B * y) @ dz), 2), big.tail(big.deg / self.area * ((y * y) @ dz), 4)

    def graphs(self):
        pairs, squares_ = self.vacuum_pairs()
        self.pairs_v, self.square_v = 27 * pairs, 81 / 4 * squares_
        return super().graphs()

    def sums(self, vx, pairs, pairs0, mixed):
        deg, ratio = self.deg[: self.last + 1] / self.area, (vx / 3) ** 2
        return self.tail(deg * pairs - ratio * deg * pairs0, 3) + (ratio - 1) * self.pairs_v, self.tail(deg * mixed, 3)

    def few_lines(self, x, v, lines, dy, shift, shift_v):
        three = (v * lines[0] + (v - V3(x)) * lines[1]) @ dy + V3(x) * self.three
        return V3(x) * three - 9 * self.three, 3 * (shift * three - 3 * shift_v * self.three), 9 * (lines[2] @ dy + 4 * self.excess(np.array([x]))[0] * self.three)

    def square(self, wall, vacuum):
        inner = np.abs(self.X) < self.outer_edges[-1] - 6
        return (wall - vacuum).sum() + (((V3(self.X) / 3) ** 4 - 1) * (self.area * self.wX * self.square_v - vacuum))[inner].sum()


class SixLines:
    """tetrahedron on the wall, by the method of tetrahedron.py"""

    def __init__(self, rho, wall=True):
        self.rho, self.area = rho, 4 * pi * rho**2
        self.wall = Sphere(rho, 7.0, 20.0) if wall else None
        self.steps = np.array([0.0, *NEAR, *(NEAR[-1] + WIDE * np.arange(1, int(np.ceil((REACH - NEAR[-1]) / WIDE)) + 1))])
        self.X, self.wX = points(np.concatenate([np.linspace(0, 7.5, 5), [13.0]]), GaussPanel(6))

    def traces(self, x, L, masses):
        """V_3(x) Tr (M G)^3 on the wall (mass None) and in homogeneous phases with the given masses"""
        mesh = Mesh(np.concatenate([x - self.steps[:0:-1], x + self.steps]))
        N, z, l, out = mesh.r.size, mesh.all, np.arange(2 * L + 1.0), []
        for mass in masses:
            def waves(a, b, n):
                if mass is None:
                    return self.wall.waves(a, b, n)
                k = np.sqrt(mass**2 + l[: n + 1] * (l[: n + 1] + 1) / self.rho**2)[:, None]
                return np.exp(-k * np.abs(a - b)[None]) / (2 * k)
            line = waves(mesh.r, np.full(N, x), 2 * L) * (V3(mesh.r) if mass is None else 3.0) / self.rho**2
            out.append((V3(x) if mass is None else 3.0) * trace(3, line, mesh.matrix(lambda i, j: waves(z[i], z[j], L))))
        return out

    def triangle(self, x, kappa):
        """leading correction for the missing wave numbers, one value for every kappa"""
        w = self.wall
        z, dz = points(w.edges(x), w.panel)
        w.squares(x, z)
        row, weight, G, G0, d = w.sample
        f, v = weight * dz[row], V3(z)[row]
        cuts = [1 - np.exp(-((k * d) ** 4)) for k in kappa]
        return [V3(x) * (f @ (c * v**3 * G**3)) / (81 * (f @ (c * G0**3))) for c in cuts]

    def run(self, cutoffs):
        complete = lambda rho: 81 * HOMOGENEOUS[3] * (1 + VACUUM[0] / rho**2 + VACUUM[1] / rho**4)
        L = [int(np.ceil(c * self.rho)) for c in cutoffs]
        kappa, X, values = (np.array(L) + 1) / self.rho, self.X, np.zeros((2, len(L), self.X.size))
        triangle, ratio, masses = np.array([self.triangle(x, kappa) for x in X]), (V3(X) / 3) ** 4, np.sqrt(np.maximum((3 * np.tanh(X / 2) ** 2 - 1) / 2, 0.4))
        for q in range(len(L)):
            for k, x in enumerate(X):
                a, b, c = self.traces(x, L[q], (None, 1.0, masses[k]))
                values[0, q, k] = a - b + (triangle[k, q] - 1) * (complete(self.rho) - b)
                values[1, q, k] = a - ratio[k] * c + ratio[k] * complete(self.rho * masses[k]) / masses[k] ** 3 - complete(self.rho)
        return limits(values, np.repeat(kappa[:, None], X.size, 1), 2 * self.area * self.wX / 24)


def vacuum():
    """the graph in the vacuum of S^2(rho) x R relative to flat space"""
    radii, ratio, L = np.array([1.8, 2.2, 2.8, 3.6]), [], np.array([12, 16, 21, 27, 34, 42])
    for rho in radii:
        six = SixLines(rho, wall=False)
        y, k = np.array([six.traces(0.0, n, (1.0,))[0] for n in L]), (L + 1) / rho
        ratio.append(np.linalg.lstsq(np.stack([np.ones(len(k)), k**-3, k**-4, k**-5], 1), y, rcond=None)[0][0] / (81 * HOMOGENEOUS[3]))
        print('rho = %.1f: %.6f times the value in flat space' % (rho, ratio[-1]), flush=True)
    return np.linalg.lstsq(np.stack([radii**-2, radii**-4], 1), np.array(ratio) - 1, rcond=None)[0]


def one_wall(rho, cutoffs):
    graphs, x2 = Sphere(rho).graphs()
    six = SixLines(rho).run(cutoffs)
    return dict(rho=rho, X2=float(x2), graphs={k: float('%.8g' % v) for k, v in graphs.items()}, sum=float(sum(graphs.values())), cutoffs=list(cutoffs), tetrahedron={','.join(map(str, k)): float(v) for k, v in six.items()})


def coefficients(rho, y, n, error):
    """T_n from fits to the walls with rho >= 3.5, 4, 5, with a constant and one or two powers of 1/rho^2"""
    out = []
    for low in (rho.min(), 4.0, 5.0):
        for powers in ((0, -2), (0, -2, -4)):
            m = rho >= low
            if m.sum() > len(powers):
                M = np.stack([-8 * pi / 3 * rho**2 * (3 / (8 * pi)) ** n] + [rho ** float(p) for p in powers], 1)[m] / error[m, None]
                out.append(np.linalg.lstsq(M, y[m] / error[m], rcond=None)[0][0])
    return np.array(out)


def coupling():
    """c_1, c_2, c_3 in s = Sigma xi^2 = (2/u_R)(1 + c_1 u + c_2 u^2 + c_3 u^3), u = u_R/(4 pi)"""
    ln_T, ln_B, ln_M, ln_chi = (logarithm(np.array(c, complex)) for c in ((1, T1, T2, T3[0]), (1, B1, B2, B3), MAGNETIZATION, INVERSE_SUSCEPTIBILITY))
    exponential, half = [1, 1, 1 / 2, 1 / 6], np.eye(1, 4, 1)[0]
    g = series(exponential, 1.5 * ln_B - ln_chi - 2 * ln_M)                         # u = 2 a g(a)
    ratio = series(exponential, ln_T + 0.5 * ln_B - ln_chi - 2 * ln_M)              # s u_R/2
    a = half
    for _ in range(4):
        a = product(half, inverse(series(g, a)))
    return (series(ratio, a) / 2.0 ** np.arange(4))[1:].real


if __name__ == '__main__':
    rows = sorted((json.loads(line) for line in open(STORED, encoding='utf-8')), key=lambda r: r['rho'])
    if '--vacuum' in sys.argv:
        low_priority()
        print('1 + %.4f/rho^2 + %.4f/rho^4;  stored %.4f, %.4f' % (*vacuum(), *VACUUM))
        sys.exit()
    if len(sys.argv) > 1:
        low_priority()
        with open(output('three_loop/sphere.jsonl'), 'w', encoding='utf-8', newline='\n') as f:
            for rho in [float(a) for a in sys.argv[1:]]:
                start, old = time.time(), next((r for r in rows if r['rho'] == rho), None)
                r = one_wall(rho, old['cutoffs'] if old and 'cutoffs' in old else (2.4, 3.2, 4.2))
                f.write(json.dumps(r) + '\n')
                print('rho = %g:  X_2 = %.6f,  X_3 = %.6f + %.6f (tetrahedron);   stored %s   (%.0f s)' % (
                    rho, r['X2'], r['sum'], r['tetrahedron']['4,5'], '%.6f, %.6f + %.6f' % (old['X2'], old['sum'], old['tetrahedron']['4,5']) if old and 'tetrahedron' in old else '-', time.time() - start), flush=True)
        sys.exit()
    rho, x2 = np.array([(r['rho'], r['X2']) for r in rows]).T
    t = coefficients(rho, x2, 2, np.full(len(rho), 1e-6))
    print('two loops:   T_2 = %.6f ... %.6f from %d fits to %d walls, rho = %g ... %g;   flat wall %.7f' % (t.min(), t.max(), len(t), len(rho), rho[0], rho[-1], T2))
    rows = [r for r in rows if 'tetrahedron' in r]
    rho, x3 = np.array([(r['rho'], r['sum'] + r['tetrahedron']['4,5']) for r in rows]).T
    t = coefficients(rho, x3, 3, np.array([max(abs(r['tetrahedron']['4,5'] - r['tetrahedron']['3,4']), 2e-5) for r in rows]))
    c = coupling()
    print('three loops: T_3 = %.4f ... %.4f from %d fits to %d walls, rho = %g ... %g;   used %.4f(%.0f)' % (t.min(), t.max(), len(t), len(rho), rho[0], rho[-1], T3[0], 1e4 * T3[1]))
    print('tension and coupling: Sigma xi^2 = (2/u_R)(1 %+.4f u %+.4f u^2 %+.4f u^3), u = u_R/(4 pi)' % tuple(c))
    fixed = json.loads((DATA / 'exponents' / 'inputs.json').read_text(encoding='utf-8'))['coupling_d3'][0]
    print('at the zero of the beta function, u_R = %.1f: Sigma xi^2 = %.3f' % (fixed, 2 / fixed * (1 + sum(x * (fixed / (4 * np.pi))**k for k, x in enumerate(c, 1)))))
