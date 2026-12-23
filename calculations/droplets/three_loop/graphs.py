"""Graphs of three-loop order for the weight of a critical droplet, all of them except the tetrahedron (tetrahedron.py).

The weight of a droplet is (S/2 pi hbar)^(d/2) |det'|^(-1/2) exp(-S/hbar) [1 + ...], and the logarithm of the bracket is hbar X_2 + hbar^2 X_3 + ...  With the profile f, the propagator G of the waves on it
(two_loop/waves.py), G_x = G(x,x), and J_ij = -d_i d_j f/S from the collective coordinates of the translations (repeated indices are summed), let

    f_1(x) = int G [J_ii - (3/2) f G_y]                                                      shift of the profile at one loop
    K(x,y) = 3 [G_x/2 + f f_1] delta(x-y) - (9/2) f G^2 f + J_ij J_ij                        self-energy at one loop

    X_3 = (1/4) Tr(G K G K)                                    self-energies
          - (3/4) int G_x f_1^2                                shift squared
          - (1/2) int f f_1^3                                  shift cubed
          + (3/2) int int f_1 G^3 f                            shift, three lines
          + (3/16) int int G^4                                 four lines
          - (27/8) int int int G_xy^2 f G_yz f G_zx^2          two pairs of lines
          + (27/8) int f^4 G^6                                 tetrahedron
          + products with more than one J                      translations
          - the same graphs in the metastable phase.

Method.  For every distance X of one vertex from the center the partial waves B_l(r, X) of G^2 are calculated on radial panels that become finer towards r = X.  From them follow the functions
psi_l(r) = int G_l(r, r') V_3(r') B_l(r', X) r'^(d-1) dr', the graph with two pairs of lines, and the kernel G K.  Everything is formed twice with the same points, on the droplet and in the metastable phase, and
subtracted.  The graphs with three and four lines between two points are integrated in the distance of the two points.  The only divergence in three dimensions is the logarithm of int G^3; as at two loops it is
set to -ln(M)/(16 pi^2) for a homogeneous phase of mass M.  The program allows any potential:  V_3 = 3 f, V_4 = 3 for the phi^4 theory.  This module is used by the other programs in this folder; it prints nothing.
"""
import sys
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss, legvander
from scipy.special import exp1, j0, zeta

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.two_loop.graphs import KAPPA_3, KAPPA_W, G_free, G_hom0, I3_hom, Sunset, _wq, _x, local_graphs, window
from calculations.droplets.two_loop.waves import Waves, num

C4 = 7 * 1.2020569031595942854 / 8                                                  # int x K_0(x)^4 dx
# homogeneous phase of mass 1:  int B^2 G and int B^2 G^2 over the momenta, B = Fourier transform of G^2, each with the power of 1/M
PAIRS = {2: (0.00074036454102792498, 4, 0.000332111970857903753, 6), 3: (0.000258734864511380853, 1, 0.0000327196378234737307, 3)}


def I4_hom(d, M):
    """int d^dx G^4 in a homogeneous phase of mass M, with int G^3 as in the header"""
    return {1: 1 / (32 * M**5), 2: C4 / (8 * np.pi**3 * M**2), 3: M / (16 * np.pi**3) * (np.log(4 * M / 3) - 1)}[d]


class GaussPanel:
    """panel [-1, 1] with n Gauss-Legendre points: integration J, JR from both ends, interpolation"""

    def __init__(self, n):
        self.n = n
        self.x, self.w = leggauss(n)
        self.inverse = np.linalg.inv(legvander(self.x, n - 1))
        P, I = legvander(self.x, n), np.zeros((n, n))
        I[:, 0] = self.x + 1
        for k in range(1, n):
            I[:, k] = (P[:, k + 1] - P[:, k - 1]) / (2 * k + 1)
        self.J = I @ self.inverse
        self.JR = self.w[None, :] - self.J

    def interp(self, x):
        return legvander(np.atleast_1d(x), self.n - 1) @ self.inverse


def points(edges, panel):
    """Gauss points and weights on the panels between the edges"""
    half = 0.5 * np.diff(edges)
    return (0.5 * (edges[1:] + edges[:-1])[:, None] + half[:, None] * panel.x).ravel(), (half[:, None] * panel.w).ravel()


def tail_of_waves(t, nu, first, scale):
    """sum over l of t_l, and the part beyond the last l, from a fit c nu^-first + c' nu^-(first+1) + ... to the waves with nu > scale"""
    m, powers = nu > scale, np.arange(first, first + 5)
    c = np.linalg.lstsq((nu[m, None] / scale) ** (-powers.astype(float)), t[m], rcond=None)[0]
    beyond = np.array([zeta(p, nu[-1] + 1) * scale**p for p in powers]) @ c
    return t.sum(0) + beyond, beyond


def cumulated(panel, h, half, right=False):
    """integral of h from the left (or right) end to every point;  h: (waves, points), half: half lengths of the panels"""
    q = h.reshape(h.shape[0], -1, panel.n)
    local, total = (q @ (panel.JR if right else panel.J).T) * half[None, :, None], (q @ panel.w) * half[None, :]
    zero = np.zeros((h.shape[0], 1), total.dtype)
    before = np.concatenate([np.cumsum(total[:, ::-1], 1)[:, ::-1][:, 1:], zero], 1) if right else np.concatenate([zero, np.cumsum(total, 1)[:, :-1]], 1)
    return (local + before[:, :, None]).reshape(h.shape)


class Graphs:
    def __init__(self, waves, D, tau, largest=None, nr=8, ng=8, n_out=8, out_len=2.5, Lout=20.0, reach=14.0, cL=50.0, phase=5.0, condition=None):
        """waves: two_loop/waves.py;  D = G(x,x), tau = int G V_3 D;  largest: last partial wave of G^2;  nr, ng, n_out: points per radial, angular, and outer panel;  Lout: last outer point beyond the wall;
        reach: range of the inner variable;  condition: chi and its derivative if the translations are fixed by int phi d_i r chi = 0 (change_condition) and not by the orthogonality to d_i f"""
        self.waves, self.bg, self.g, self.D = waves, waves.bg, waves.g, D
        bg, g, d = self.bg, self.g, self.bg.d
        r = g.r
        rd = r ** (d - 1)
        self.d, self.Om, self.S = d, bg.Om, bg.S
        assert g.edges[0] == 0
        self.integral = lambda f: self.Om * g.quad(rd * f)
        # J_ij = delta_ij a/d + (n_i n_j - delta_ij/d) b,  A = G a, B = G b
        if condition is None:
            self.a, self.b = -bg.lap / bg.S, -bg.hh / bg.S
            self.A = r * bg.fp / (2 * bg.S)
            g0 = -(d - 2) * d / (4 * bg.S)
        else:
            chi, slope = condition
            safe = np.where(r > 0, r, 1.0)
            norm = self.Om / d * g.quad(rd * chi * bg.fp)
            self.a, self.b = -(slope + (d - 1) * chi / safe) / norm, -(slope - chi / safe) / norm
            self.a[0, 0], self.b[0, 0] = -d * slope[0, 0] / norm, 0.0
            self.A = self.wave_integral(0, self.a)
            g0 = self.integral(self.a * self.A)
        self.B = self.wave_integral(2, self.b) if d > 1 else 0 * r
        g2 = 2 * self.integral(self.b * self.B) / (d * (d + 2))
        self.shift = -tau / 2 + self.A
        self.local = bg.V4 * D / 2 + bg.V3 * self.shift                             # local part of K
        self.v3, self.v4 = num(bg.V3fun(bg.f_out)), num(bg.V4fun(bg.f_out))         # metastable phase
        self.D_out = G_hom0(d, bg.M)
        self.shift_out = -0.5 * self.v3 * self.D_out / bg.M2
        self.local_out = self.v4 * self.D_out / 2 + self.v3 * self.shift_out
        self.translations = self.products(g0, g2, self.integral(self.a * self.shift))
        self.largest = 1 if d == 1 else (largest or int(max(60, 10 * bg.Rr)))
        self.l = np.arange(self.largest + 1, dtype=float)
        self.deg, self.beta = waves.deg[: self.largest + 1], waves.beta[: self.largest + 1]
        self.reach, self.cL, self.phase = reach, cL, phase
        self.radial, self.angular, self.outer = GaussPanel(nr), GaussPanel(ng), GaussPanel(n_out)
        self.end = min(bg.Rr + Lout, g.edges[-1] - 8.0)
        self.outer_edges = np.linspace(0, self.end, int(np.ceil(self.end / out_len)) + 1)
        self.X, self.wX = points(self.outer_edges, self.outer)
        self.pair = Sunset(waves)                                                   # G(x,y) at any two points
        self.pair.D = D

    def wave_integral(self, l, source):
        """int G_l(r, r') source(r') r'^(d-1) dr'"""
        w, g, d, r = self.waves, self.g, self.d, self.g.r
        U = (r**2 if l == 2 else 1.0) * w.eAT[l]
        with np.errstate(all='ignore'):
            V = w.eBS[l] * (r ** (-w.beta[l]) if d > 1 else 1.0)
            outside = np.nan_to_num(r ** (d - 1) * V * source)
            if l == 2:
                outside[0, 0] = 0.0
            right = g.cumR(outside)
            out = (V * g.cumL(r ** (d - 1) * U * source) + U * right) / w.w[l]
        if d > 1:
            out[0, 0] = right[0, 0] * U[0, 0] / w.w[l] if l == 0 else 0.0
        return out

    def products(self, g0, g2, alpha):
        """the terms with more than one J:  -J_ij J_ij/2 + J_ij J_jk,ki - int f G_ij G_jk G_ki - (2 J_ij,jk J_kl,li + J_ij,kl J_jk,li)/4"""
        d, a, b = self.d, self.A / self.d, self.B / self.d
        kappa = g0 / d**2 + g2 * (d - 1) * (d + 2) / (2 * d)
        A, B = g0 / d**2 - g2 / d, g2 / 2
        return (-0.5 * alpha**2 / d + alpha * kappa - 0.25 * (2 * d * kappa**2 + A * A * d + 2 * A * B * d * (d + 1) + B * B * d * (d + 3))
                - (1 / 3) * self.integral(self.bg.V3 * ((a + (d - 1) * b) ** 3 + (d - 1) * (a - b) ** 3)))

    # ------------------------------------------------------------------------------------------------ partial waves of G^2
    def angles(self, r, X):
        """angles and weights for every r, graded towards the angle 0 if r is close to X;  first index of every r"""
        G, W, first, n = [], [], [], 0
        step = min(self.phase / max(self.largest, 1), 0.5)
        for q in r:
            e, z = [0.0], max(abs(q - X) / np.sqrt(q * X), 1e-7)
            while z < step:
                e.append(z)
                z *= 3.0
            e = np.concatenate([e, np.linspace(e[-1], np.pi, int(np.ceil((np.pi - e[-1]) / step)) + 1)[1:]])
            x, w = points(e, self.angular)
            G.append(x)
            W.append(w * (2 * np.pi * np.sin(x) if self.d == 3 else 2.0))
            first.append(n)
            n += x.size
        return np.concatenate(G), np.concatenate(W), np.array(first)

    def waves_of_square(self, X, r):
        """partial waves of G(x,y)^2 on the droplet and in the metastable phase, |x| = X, |y| = r"""
        d, waves, M, row = self.d, self.waves, self.bg.M, self.pair.row(X)
        if d == 1:
            c, rp, n = np.repeat([1.0, -1.0], r.size), np.concatenate([r, r]), r.size
            G0 = G_free(1, M, np.where(c > 0, np.abs(rp - X), rp + X))
            F, F0 = (G0 + self.pair.deltaG(row, rp, c, 1)[0]) ** 2, G0**2
            return np.stack([F[:n] + F[n:], F[:n] - F[n:]]), np.stack([F0[:n] + F0[n:], F0[:n] - F0[n:]])
        out, out0 = np.empty((self.largest + 1, r.size), waves.w.dtype), np.empty((self.largest + 1, r.size), np.result_type(M, float))
        shells = np.array([0, 0.03, 0.12, 0.35, 0.8, 1.6, 3.2, 6.5, 13, 1e9])
        for start in range(0, r.size, 2 * self.radial.n):
            part = r[start:start + 2 * self.radial.n]
            angle, weight, first = self.angles(part, X)
            rp, c = np.repeat(part, np.diff(np.append(first, angle.size))), np.cos(angle)
            rho = np.sqrt((rp - X) ** 2 + 4 * rp * X * np.sin(angle / 2) ** 2)
            dG, shell = np.zeros(rp.size, waves.w.dtype), np.searchsorted(shells, rho, side='right') - 1
            for j in np.unique(shell):
                L = int(max(self.pair.Lmin, min(waves.L, self.cL * max(X, 1.0) / max(shells[j], 1e-3))))
                dG[shell == j] = self.pair.deltaG(row, rp[shell == j], c[shell == j], L)[0]
            G0 = G_free(d, M, rho)
            F, F0, last, P = weight * (G0 + dG) ** 2, weight * G0**2, np.ones(rp.size), c.copy()
            for l in range(self.largest + 1):
                Y = last if l == 0 else P
                out[l, start:start + part.size], out0[l, start:start + part.size] = np.add.reduceat(F * Y, first), np.add.reduceat(F0 * Y, first)
                if l:
                    last, P = P, (((2 * l + 1) * c * P - l * last) / (l + 1) if d == 3 else 2 * c * P - last)
        return out, out0

    # ------------------------------------------------------------------------------------------------ inner radial integrals
    def edges(self, X):
        """panels around X:  at the distance t = |ln(r/X)| only the waves l < 14/t matter, and l times the width of a panel stays below about 5"""
        top, reach = self.g.edges[-1] - 1e-9, self.reach
        if self.d == 1:
            s = np.array([0, 0.0002, 0.001, 0.005, 0.02, 0.08, 0.25, 0.7, 1.6, 3.0, 5.0, 7.5, 10.5, reach])
            e = np.concatenate([np.maximum(X - s[::-1], 0.0), np.minimum(X + s[1:], top)])
        else:
            k, s, q = self.largest / X, [0.0], 2e-4
            while q < 1.5 / k:
                s.append(q)
                q *= 4
            q = s[-1]
            while q < 14 / k:
                q += 4 / k
                s.append(q)
            while q < reach:
                q = min(q * 1.35, q + 2.2)
                s.append(q)
            s = np.array(s[1:])
            up, last = X + s, min(X + reach, top)
            up = np.append(up[up < last - 0.02], last)
            down = X * np.exp(-s / X)
            end = 0.0 if X < reach + 0.5 else X - reach
            down = np.append(down[(down > X / 6) & (X - down < reach) & (down > end + 1e-3)], end)
            while end == 0.0 and down.size > 1 and down[-2] > 1.5:
                down = np.insert(down, -1, down[-2] / 1.6)
            e = np.concatenate([down, [X], up])
        inside = self.outer_edges[(self.outer_edges > e.min()) & (self.outer_edges < e.max())]
        e = np.unique(np.concatenate([e, inside]))
        return e[np.append(True, np.diff(e) > 1e-10)]

    def shell(self, X):
        """contributions of the vertex at the distance X from the center"""
        d, g, w, bg, l, n = self.d, self.g, self.waves, self.bg, self.l, self.largest + 1
        edges = self.edges(X)
        half = 0.5 * np.diff(edges)
        r, dr = points(edges, self.radial)
        rd, left, at_X = r ** (d - 1), r < X, np.array([X])
        B, B0 = self.waves_of_square(X, r)
        ratio = np.log(r / X)
        here, there = lambda q: g.ev(q, r), lambda q: num(g.ev(q, at_X)[0])
        eAT, eBS, eA, eB = (here(q[:n]) for q in (w.eAT, w.eBS, w.eA, w.eB))
        XAT, XBS, XA, XB = (g.ev(q[:n], at_X)[:, 0] for q in (w.eAT, w.eBS, w.eA, w.eB))
        far = np.abs(l[:, None] * ratio[None]) if d > 1 else np.zeros((n, r.size))
        B[far > 20.0], B0[far > 20.0] = 0.0, 0.0
        pU = np.exp(np.clip(l[:, None] * ratio[None], -600, 600)) if d > 1 else 1.0
        pV = np.exp(np.clip(-self.beta[:, None] * ratio[None], -600, 600)) if d > 1 else 1.0
        pre = X ** (2.0 - d) if d > 1 else 1.0
        psi, pz, qz = (here(q) for q in (w.psi, w.pz, w.qz))
        psi_X, pz_X, qz_X = (there(q) for q in (w.psi, w.pz, w.qz))
        if d > 1:
            pz, pz_X = pz * r ** (-self.beta[1]), pz_X * X ** (-self.beta[1])
        V3, local = here(bg.V3), here(self.local)
        V3_X, V4_X, local_X, a_X, b_X = (there(q) for q in (bg.V3, bg.V4, self.local, self.a, self.b))
        U, V, U0, V0, W, W0 = eAT * pU, eBS * pV, eA * pU, eB * pV, w.w[:n], w.w0[:n]

        def solve(U, V, W, source, droplet):
            """int G_l(r, r') source_l(r') r'^(d-1) dr'"""
            f = source * rd
            y = (V * cumulated(self.radial, U * f, half) + U * cumulated(self.radial, V * f, half, True)) * (pre / W)[:, None]
            if droplet:                                                             # l = 1: without the translations
                f = f[1:2]
                y[1] = (pz * cumulated(self.radial, psi * f, half) + psi * cumulated(self.radial, qz * f, half)
                        + psi * cumulated(self.radial, pz * f, half, True) + qz * cumulated(self.radial, psi * f, half, True))[0]
            y[far > 14.0] = 0.0
            return y
        b, b0 = V3 * B, self.v3 * B0
        y, y0 = solve(U, V, W, b, True), solve(U0, V0, W0, b0, False)
        out = {'pairs 0': self.v4 * ((b0 * y0) @ (dr * rd))}
        out['pairs'] = V4_X * ((b * y) @ (dr * rd)) - out['pairs 0']
        # G K:  the local part of K separately
        C, C0 = -0.5 * V3_X * y, -0.5 * self.v3 * y0
        C[0] = C[0] + self.Om / d * here(self.A) * a_X
        K = -0.5 * V3_X * b
        K[0] = K[0] + self.Om / d * a_X * here(self.a)
        if d > 1:
            C[2] = C[2] + (d - 1) / d * self.Om / self.deg[2] * here(self.B) * b_X
            K[2] = K[2] + (d - 1) / d * self.Om / self.deg[2] * b_X * here(self.b)
        G = np.where(left, U * XBS[:, None], V * XAT[:, None]) * (pre / W)[:, None]
        G[1] = np.where(left, psi * pz_X + psi_X * qz, psi_X * pz + psi * qz_X)
        G0 = np.where(left, U0 * XB[:, None], V0 * XA[:, None]) * (pre / W0)[:, None]
        out['mixed 0'] = self.local_out * ((G0 * C0) @ (dr * rd))
        out['mixed'] = (G * local * C) @ (dr * rd) - out['mixed 0']
        out['local'] = local_X * ((B[0] * local) @ (dr * rd)) - self.local_out**2 * (B0[0] @ (dr * rd))
        # matrices between the outer points:  int G_l(X, r) l_j(r) r^(d-1) dr, and the same for the other part of K
        L, m = np.zeros((r.size, self.X.size)), self.outer.n
        panel = np.clip(np.searchsorted(self.outer_edges, r, side='right') - 1, 0, self.outer_edges.size - 2)
        for p in np.unique(panel[r < self.end]):
            q, (e0, e1) = (r < self.end) & (panel == p), self.outer_edges[p:p + 2]
            L[np.ix_(q, np.arange(p * m, (p + 1) * m))] = self.outer.interp((r[q] - 0.5 * (e0 + e1)) / (0.5 * (e1 - e0)))
        L = (dr * rd)[:, None] * L
        out.update({'G': G @ L, 'K': K @ L, 'G 0': G0 @ L, 'K 0': (-0.5 * self.v3 * b0) @ L})
        return out

    def run(self, n_out=8, out_len=2.5):
        """all graphs, and the graph of two-loop order with three lines;  n_out, out_len: outer points of the graphs with three and four lines"""
        d, Om, X, nu, M, v3, v4 = self.d, self.Om, self.X, self.waves.nu[: self.largest + 1], self.bg.M, self.v3, self.v4
        rows, measure, deg = [self.shell(x) for x in X], self.wX * X ** (d - 1), self.deg / Om
        stack = lambda name: np.stack([q[name] for q in rows], 1)
        tail = (lambda t, first: tail_of_waves(t, nu, first, 0.45 * self.largest)[0]) if d > 1 else (lambda t, first: t.sum(0))
        # what the waves beyond the last one contribute is local, proportional to V_3(X)^2 and V_3(X)^4:  taken from the metastable phase, where the complete value is known
        ratio = self.g.ev(self.bg.V3, X) / v3
        pairs, pairs0 = deg[:, None] * stack('pairs'), deg[:, None] * stack('pairs 0')
        pairs = tail(pairs + (1 - ratio**2) * pairs0, 3 if d == 3 else 4) + (ratio**2 - 1) * v4 * v3**2 * PAIRS[d][0] / M ** PAIRS[d][1] if d > 1 else pairs.sum(0)
        P, P0 = stack('G') @ stack('K'), stack('G 0') @ stack('K 0')
        square0 = np.einsum('lij,lji->li', P0, P0)
        square = (self.deg @ (np.einsum('lij,lji->li', P, P) - square0)).sum()
        if d > 1:
            square += ((ratio**4 - 1) * (Om * measure * v3**4 / 4 * PAIRS[d][2] / M ** PAIRS[d][3] - self.deg @ square0))[X < self.end - 6.0].sum()
        I, bg, u, uo = self.integral, self.bg, self.shift, self.shift_out
        three, shifted, four = self.lines(n_out, out_len)
        out = {'self-energies': 0.25 * Om * (measure @ np.array([q['local'] for q in rows])) + 0.5 * Om * (measure @ tail(deg[:, None] * stack('mixed'), 3)) + 0.25 * square,
               'shift squared': -0.25 * I(bg.V4 * self.D * u**2 - v4 * self.D_out * uo**2), 'shift cubed': -(1 / 6) * I(bg.V3 * u**3 - v3 * uo**3), 'shift, three lines': shifted,
               'four lines': four, 'two pairs of lines': -(1 / 8) * Om * (measure @ pairs), 'translations': self.translations}
        return out, three

    # ------------------------------------------------------------------------------------------------ three and four lines between two points
    def lines(self, n_out, out_len):
        """int V_3 G^3 V_3/12, int V_4 f_1 G^3 V_3/6, int V_4 G^4 V_4/48"""
        d, bg, g, w, M = self.d, self.bg, self.g, self.waves, self.bg.M
        s = Sunset(w, n_out=n_out, out_len=out_len, Lout=20.0, n_rho=12)
        # G(x,x) without and with the smooth cut-off of the waves that is used at small distances
        r, cut = g.r, window(w.l / w.L) if d > 1 else np.ones(2)
        with np.errstate(all='ignore'):
            pre = r ** (2.0 - d) if d > 1 else np.ones_like(r)
            terms = (w.eAT * w.eBS / w.w[:, None, None] - w.eA * w.eB / w.w0[:, None, None]) * pre
            terms[1] = w.psi * (w.pz / w.rb1 + w.qz) - w.eA[1] * w.eB[1] / w.w0[1] * pre
        with_cut = np.tensordot(w.deg / bg.Om * cut, terms, 1)
        if d > 1:
            with_cut[0, 0] = with_cut[0, 1]
        I3, I4, three, four = I3_hom(d, M), I4_hom(d, M), [], []
        for X in s.ro:
            row, ev = s.row(X), lambda q: g.ev(q, np.array([X]))[0]
            V3_X, dW_X, dG_X, dG_cut = num(ev(bg.V3)), num(ev(bg.dW)), ev(self.D - self.D_out), ev(with_cut)
            last, far = X + bg.Rr + s.Lc, abs(X - bg.Rr) > s.Lc and d > 1
            edges, a, b, inner = s.rho_edges(X, last), 0.0, 0.0, None
            for e0, e1 in zip(edges[:-1], edges[1:]):
                if e0 >= last or (far and e0 >= 10.0):
                    break
                e1 = min(e1, last) if d > 1 else e1
                rho, dr = 0.5 * (e0 + e1) + 0.5 * (e1 - e0) * s.xg, 0.5 * (e1 - e0) * s.wg
                P = [(q, dq, s.points(X, q)) for q, dq in zip(rho, dr)]
                P = [p for p in P if p[2] is not None]
                if not P:
                    continue
                rp, c, weight = np.concatenate([p[2][0] for p in P]), np.concatenate([p[2][1] for p in P]), np.concatenate([p[1] * p[2][2] for p in P])
                wanted = s.cL * max(X, 1.0) / max(e0, 1e-3)
                dG, inside = s.deltaG(row, rp, c, int(max(s.Lmin, min(w.L, wanted))))
                G0 = G_free(d, M, np.concatenate([np.full(p[2][0].size, p[0]) for p in P]))
                V3 = np.where(inside, bg.V3fun(g.ev(bg.f, np.clip(rp, g.edges[0], g.edges[-1]))), V3_X)
                a += weight @ (V3 * (G0 + dG) ** 3 - V3_X * G0**3)
                if d < 3:
                    b += weight @ ((G0 + dG) ** 4 - G0**4)
                else:                                                               # 4 dG(x,x) int G_M^3 is separated
                    truncated = wanted > w.L
                    inner = e1 if truncated else inner
                    b += weight @ (4 * G0**3 * (dG - (dG_cut if truncated else dG_X)) + 6 * G0**2 * dG**2 + 4 * G0 * dG**3 + dG**4)
            if d == 3:                                                              # waves beyond the last one
                k = w.L / X
                a -= V3_X * dW_X / (8 * np.pi**2) * KAPPA_W / k**2 + 9 / (16 * np.pi) * V3_X * dW_X * ev(self.D) * KAPPA_3 / k**3
                b += 4 * dG_X * I3
                if inner is not None:
                    b += four_lines_beyond(dW_X, k, inner, M) - 12 * dG_X * dW_X * (16 * np.pi / 3) / (16 * np.pi**2 * 8 * np.pi) * KAPPA_W / k**2
            three.append(a + V3_X * I3)
            four.append(b + I4)
        three, four, measure, ev = np.array(three), np.array(four), bg.Om * s.wo * s.ro ** (d - 1), lambda q: g.ev(q, s.ro)
        return (measure @ (ev(bg.V3) * three - self.v3**2 * I3) / 12, measure @ (ev(bg.V4 * self.shift) * three - self.v4 * self.shift_out * self.v3 * I3) / 6,
                measure @ (ev(bg.V4) ** 2 * four - self.v4**2 * I4) / 48)


# ---------------------------------------------------------------------------------------------------- d = 3: waves beyond the last one in the graph with four lines
def _bessel_constant():
    """c in int_0^S ds/s [1 - j(s)] = ln S + c,  j = angular average of J_0(s sin) exp(-s cos) (1 + s cos)"""
    x, w = leggauss(200)
    c = 0.5 * (x + 1)
    average = lambda s: 0.5 * w @ (j0(s * np.sqrt(1 - c * c)) * np.exp(-s * c) * (1 + s * c))
    s, ds = points(np.concatenate([[0], np.geomspace(0.05, 400, 60)]), GaussPanel(20))
    return ds @ np.array([(1 - average(q)) / q for q in s]) - np.log(400.0)


BESSEL = _bessel_constant()
KAPPA_2 = (0.25 * _wq * (1 - window(_x)) / _x**2).sum() + 1.0                       # int (1 - window(x))/x^2 dx
KAPPA_2L = (0.25 * _wq * (1 - window(_x)) * np.log(_x) / _x**2).sum() + 1.0         # int (1 - window(x)) ln(x)/x^2 dx


def four_lines_beyond(dW, k, rho, M):
    """4 int G_M^3 [t(y) - t(x)] over distances below rho;  t: leading form of the part of G with momenta above k"""
    z = 3 * M * rho
    return 4 * dW / (16 * np.pi**2 * 8 * np.pi * k) * (KAPPA_2 * (np.log(k * rho) + BESSEL - np.log(z) - 0.57721566490153286 - exp1(z)) + KAPPA_2L)


def change_condition(waves, chi):
    """changes the propagator for l = 1:  fluctuations phi with int phi d_i r chi = 0 instead of those orthogonal to d_i f"""
    g, r, w = waves.g, waves.g.r, waves.g.r ** (waves.bg.d - 1)
    with np.errstate(all='ignore'):
        p = waves.pz / waves.rb1
        eta = p * g.cumL(w * waves.psi * chi) + waves.psi * g.cumL(w * waves.qz * chi) + waves.psi * g.cumR(np.nan_to_num(w * p * chi)) + waves.qz * g.cumR(w * waves.psi * chi)
    if r[0, 0] == 0:
        eta[0, 0] = 0.0
    norm, zeta_ = g.quad(w * waves.psi * chi), g.quad(w * eta * chi)
    waves.pz = waves.pz + (-eta / norm + waves.psi * zeta_ / norm**2) * waves.rb1
    waves.qz = waves.qz - eta / norm


def three_loop(droplet, waves, chi=None, lines=None, **options):
    """all graphs except the tetrahedron, the sum of the two-loop graphs, and the partial waves;  waves: their number;  chi: function and derivative for another condition on the translations;
    options of Graphs, and of Graphs.run in the dictionary lines"""
    waves = Waves(droplet, waves)
    if chi is not None:
        change_condition(waves, chi[0])
    D, _ = waves.coincident()
    o = local_graphs(waves, D)
    out, three = Graphs(waves, D, o['tau'], condition=chi, **options).run(**(lines or {}))
    return out, o['x8'] + o['xd'] + three + o['j1'] + o['j2'], waves
