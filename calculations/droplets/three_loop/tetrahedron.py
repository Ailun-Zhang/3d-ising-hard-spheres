"""The graph of three-loop order in which every two of four points are joined by a line: int V_3^4 G^6/24, in two and three dimensions, without random numbers.

With one point x held fixed the graph is a trace over the other three,

    int d^dx V_3(x) Tr (M G)^3,        M = multiplication by V_3(y) G(x, y).

In angular harmonics G is diagonal, and M couples l and l' at the same azimuthal number.  The radial direction is discretized by Gauss points on panels that become finer towards |y| = |x|; the kink of G_l(r, r') at
r = r' is integrated exactly on the panels next to it.  The same trace is formed for a homogeneous phase, whose complete value is known, and subtracted.

The harmonics end at the momentum kappa = (L + 1)/|x|.  Two forms of the leading correction approach the limit from opposite sides in d = 3.  In the first the triangle of the other three points shrinks to a point; in the
second the homogeneous phase has the mass at the point x.  A joint fit with powers of 1/kappa gives the limit.  This module is used by the other programs in this folder; it prints nothing.
"""
import sys
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.three_loop.graphs import GaussPanel, points
from calculations.droplets.two_loop.graphs import G_free, Sunset
from calculations.droplets.two_loop.waves import num

# int G^6 in a homogeneous phase of mass 1;  d = 3: C. Gutsfeld, J. Kuester, G. Muenster, Nucl. Phys. B 479, 654 (1996)
HOMOGENEOUS = {2: 2.0191750e-4, 3: np.pi**6 * 0.1739006 / (2 * np.pi) ** 9}
NEAR, WIDE, REACH = (0.12, 0.4, 1.0, 2.0, 3.4), 2.4, 9.0                            # distances of the edges of the panels from |x|, width of the others, range


class Mesh:
    """radial panels, and matrices of integral operators whose kernel has a kink on the diagonal"""

    def __init__(self, edges, n=5, fine=14):
        self.panel, (x, w) = GaussPanel(n), leggauss(fine)
        self.r, self.dr = points(edges, self.panel)
        half, mid = 0.5 * np.diff(edges), 0.5 * (edges[1:] + edges[:-1])
        nodes, self.weights, self.basis, self.blocks, self.n, self.fine = [], [], [], [], n, fine
        for i, r in enumerate(self.r):
            for q in range(max(i // n - 1, 0), min(i // n + 2, half.size)):
                cuts = [edges[q], r, edges[q + 1]] if q == i // n else [edges[q], edges[q + 1]]
                for a, b in zip(cuts[:-1], cuts[1:]):
                    nodes.append(0.5 * (a + b) + 0.5 * (b - a) * x)
                    self.weights.append(0.5 * (b - a) * w)
                    self.basis.append(self.panel.interp((nodes[-1] - mid[q]) / half[q]))
                    self.blocks.append((i, q))
        self.nodes = np.concatenate(nodes)
        self.all = np.concatenate([self.r, self.nodes])

    def matrix(self, kernel, measure=lambda r: 1.0 + 0 * r):
        """M_l[i, j] with sum_j M_l[i, j] f(r_j) = int kernel_l(r_i, r) f(r) measure(r) dr;  kernel(a, b): values at pairs of the points in `all`, given by their numbers"""
        N, n, m = self.r.size, self.n, self.fine
        i, j = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
        M = kernel(i.ravel(), j.ravel()).reshape(-1, N, N) * (self.dr * measure(self.r))[None, None]
        near, done = kernel(np.repeat([b[0] for b in self.blocks], m), N + np.arange(self.nodes.size)), set()
        for k, (i, q) in enumerate(self.blocks):
            part = slice(k * m, (k + 1) * m)
            block = (near[:, part] * (self.weights[k] * measure(self.nodes[part]))[None]) @ self.basis[k]
            if (i, q) in done:
                M[:, i, q * n:(q + 1) * n] += block
            else:
                M[:, i, q * n:(q + 1) * n] = block
                done.add((i, q))
        return M


def trace_cubed(D, G):
    """Tr A^3 for A[(l, i), (l', j)] = D[l, l', i] G[l', i, j]"""
    n, N = D.shape[0], G.shape[1]
    A = (D.transpose(0, 2, 1)[:, :, :, None] * G.transpose(1, 0, 2)[None]).reshape(n * N, n * N)
    return np.einsum('ij,ji->', A @ A, A)


def trace(d, line, G):
    """Tr (M G)^3;  line[l, i]: partial waves l = 0 ... 2L of the line from x to the point r_i times the vertex there,  G[l]: matrices for l = 0 ... L"""
    L = G.shape[0] - 1
    if d == 2:                                                                      # functions of the angle that are even and odd
        m = np.arange(L + 1)
        difference, total = line[np.abs(m[:, None] - m[None])] / (2 * np.pi), line[m[:, None] + m[None]] / (2 * np.pi)
        even = difference + total
        even[0] /= np.sqrt(2)
        even[:, 0] /= np.sqrt(2)
        return trace_cubed(even, G) + trace_cubed((difference - total)[1:, 1:], G[1:])
    c, w = leggauss(2 * L + 2)
    P = np.empty((2 * L + 1, c.size))
    P[0], P[1] = 1, c
    for l in range(1, 2 * L):
        P[l + 1] = ((2 * l + 1) * c * P[l] - l * P[l - 1]) / (l + 1)
    f, out, sine, first = ((2 * np.arange(2 * L + 1) + 1) / (4 * np.pi) * line.T) @ P, 0.0, np.sqrt(1 - c * c), np.full(c.size, np.sqrt(0.5))
    for m in range(L + 1):                                                          # normalized associated Legendre functions
        if m > 0:
            first = -np.sqrt((2 * m + 1) / (2.0 * m)) * sine * first
        Q = np.empty((L + 1 - m, c.size))
        Q[0] = first
        if L > m:
            Q[1] = np.sqrt(2 * m + 3) * c * first
        for l in range(m + 2, L + 1):
            Q[l - m] = (np.sqrt((4.0 * l * l - 1) / (l * l - m * m)) * c * Q[l - m - 1]
                        - np.sqrt((2 * l + 1.0) * ((l - 1) ** 2 - m * m) / ((2 * l - 3.0) * (l * l - m * m))) * Q[l - m - 2])
        out = out + (1 if m == 0 else 2) * trace_cubed(np.einsum('ak,ik,bk->abi', Q * w, f, Q, optimize=True), G[m:])
    return out


def limits(values, kappa, measure, choices=((4, 5), (4,), (3, 4))):
    """integrals over x of the limits kappa -> infinity:  values[form, cutoff, x], kappa[cutoff, x];  common limit of the two forms, separate coefficients of the powers of 1/kappa"""
    out, n = {}, len(kappa)
    for powers in choices:
        limit = np.zeros(values.shape[2], values.dtype)
        for k in range(limit.size):
            A = np.zeros((2 * n, 1 + 2 * len(powers)))
            A[:, 0] = 1
            for j, p in enumerate(powers):
                A[:n, 1 + j] = A[n:, 1 + len(powers) + j] = kappa[:, k] ** -float(p)
            limit[k] = np.linalg.lstsq(A, values[:, :, k].ravel(), rcond=None)[0][0]
        out[powers] = measure @ limit
    return out


class Tetrahedron:
    """the graph on a droplet with the given waves"""

    def __init__(self, waves, n_out=6, out_len=2.5, Lout=15.0, largest=60):
        self.waves, self.bg, self.g, self.d, self.largest = waves, waves.bg, waves.g, waves.bg.d, largest
        end = self.bg.Rr + Lout
        self.X, self.wX = points(np.linspace(0, end, int(np.ceil(end / out_len)) + 1), GaussPanel(n_out))
        self.v3 = num(self.bg.V3fun(self.bg.f_out))
        self.complete = self.v3**4 * HOMOGENEOUS[self.d] / self.bg.M ** (6 if self.d == 2 else 3)
        self.pair = Sunset(waves, n_rho=8, n_ang=12, n_rp=8, cL=30.0)

    def edges(self, X):
        top, end = min(X + REACH, self.bg.Rr + 14.0), max(0.0, X - REACH)
        up, down, step = [X], [X], lambda i, last: NEAR[i] if i < len(NEAR) else last + WIDE
        while up[-1] < top - 0.05:
            up.append(min(X + step(len(up) - 1, up[-1] - X), top))
        while down[-1] > end + 1e-9:
            s = step(len(down) - 1, X - down[-1])
            down.append(X - s if X - s > end + 0.35 * (s - (X - down[-1])) else end)
        return np.array(down[:0:-1] + up)

    def tables(self, r, L):
        g, w = self.g, self.waves
        F = {n: g.ev(getattr(w, n)[: L + 1], r) for n in ('eAT', 'eBS', 'eA', 'eB')}
        return {**F, 'r': r, 'l': np.arange(L + 1.0), 'psi': g.ev(w.psi, r), 'q': g.ev(w.qz, r), 'p': g.ev(w.pz, r) * r ** (-w.beta[1])}

    def waves_between(self, F, L, i, j, homogeneous):
        """G_l at pairs of the radii of the tables, l = 0 ... L"""
        a, b, n = np.where(F['r'][i] > F['r'][j], j, i), np.where(F['r'][i] > F['r'][j], i, j), slice(L + 1)
        t = np.exp(np.maximum(F['l'][n, None] * np.log(np.maximum(F['r'][a], 1e-300) / F['r'][b])[None], -700)) * F['r'][b] ** (2.0 - self.d)
        if homogeneous:
            return t * F['eA'][n][:, a] * F['eB'][n][:, b] / self.waves.w0[n, None]
        G = t * F['eAT'][n][:, a] * F['eBS'][n][:, b] / self.waves.w[n, None]
        G[1] = F['psi'][a] * F['p'][b] + F['psi'][b] * F['q'][a]
        return G

    def traces(self, X, cutoff, mass=None):
        """V_3(x) Tr (M G)^3 on the droplet and in the metastable phase, or only in a homogeneous phase whose mass is larger by the factor `mass`;  also the momentum (L + 1)/X"""
        d, g, L = self.d, self.g, int(np.clip(np.ceil(cutoff * (self.bg.Rr + 1.5)), 12, self.largest))
        mesh, factor = Mesh(self.edges(X)), mass or 1.0
        F = self.tables(np.minimum(np.append(mesh.all, X) * factor, g.edges[-1] - 1e-9) if mass else np.append(mesh.all, X), 2 * L)
        N, V3, out = mesh.r.size, g.ev(self.bg.V3, mesh.r), []
        for homogeneous in ((True,) if mass else (False, True)):
            scale, vertex, at_X = factor ** (d - 2), (self.v3 if homogeneous else V3[None]), (self.v3 if homogeneous else num(g.ev(self.bg.V3, np.array([X]))[0]))
            G = mesh.matrix(lambda i, j: scale * self.waves_between(F, L, i, j, homogeneous), lambda r: r ** (d - 1))
            line = scale * self.waves_between(F, 2 * L, np.arange(N), np.full(N, mesh.all.size), homogeneous) * vertex
            out.append(at_X * trace(d, line, G))
        return out, (L + 1) / X

    def triangle(self, X, kappa):
        """leading correction for the missing momenta: V_3(x) int V_3(y)^3 G(x,y)^3 (|y|/|x|)^p relative to the metastable phase;  d = 3: distances larger than 1/kappa"""
        d, bg, g, s = self.d, self.bg, self.g, self.pair
        row, V3_X, p = s.row(X), num(g.ev(bg.V3, np.array([X]))[0]), 4.0 if d == 2 else 3.0
        edges, far, a, b = s.rho_edges(X, X + bg.Rr + s.Lc), abs(X - bg.Rr) > s.Lc, 0.0, 0.0
        if d == 3:
            edges = np.concatenate([[1.0 / kappa], edges[edges > 1.05 / kappa]])
        for e0, e1 in zip(edges[:-1], edges[1:]):
            if far and e0 >= 10:
                break
            rho, dr = 0.5 * (e0 + e1) + 0.5 * (e1 - e0) * s.xg, 0.5 * (e1 - e0) * s.wg
            P = [q for q in ((x, dx, s.points(X, x)) for x, dx in zip(rho, dr)) if q[2] is not None]
            if not P:
                continue
            rp, c = np.concatenate([q[2][0] for q in P]), np.concatenate([q[2][1] for q in P])
            weight = np.concatenate([q[1] * q[2][2] for q in P]) * (rp / X) ** p
            dG, inside = s.deltaG(row, rp, c, int(max(s.Lmin, min(self.waves.L, s.cL * max(X, 1.0) / max(e0, 1e-3)))))
            G0 = G_free(d, bg.M, np.concatenate([np.full(q[2][0].size, q[0]) for q in P]))
            V3 = np.where(inside, bg.V3fun(g.ev(bg.f, np.clip(rp, g.edges[0], g.edges[-1]))), V3_X)
            a += weight @ (V3**3 * (G0 + dG) ** 3)
            b += weight @ G0**3
        return V3_X * a / (self.v3**4 * b)

    def pieces(self, cutoffs):
        """the two forms of the graph for the momenta `cutoffs` at the wall, d = 3:  values[form, cutoff, x], kappa[cutoff, x], measure of the integral over x"""
        g, bg, X, measure = self.g, self.bg, self.X, self.bg.Om * self.wX * self.X**2 / 24
        ratio = (g.ev(bg.V3, X) / self.v3) ** 4
        masses = np.sqrt(np.maximum(np.real(g.ev(bg.W, X) / bg.M2), 0.4))
        values, kappa = np.zeros((2, len(cutoffs), X.size), complex if np.iscomplexobj(bg.f) else float), np.zeros((len(cutoffs), X.size))
        for q, cutoff in enumerate(cutoffs):
            for k, x in enumerate(X):
                (a, b), kappa[q, k] = self.traces(x, cutoff)
                values[0, q, k] = a - b + (self.triangle(x, kappa[q, k]) - 1) * (self.complete - b)
                values[1, q, k] = a - ratio[k] * self.traces(x, cutoff, masses[k])[0][0] + ratio[k] * self.complete / masses[k] ** 3 - self.complete
        return values, kappa / np.real(bg.M), measure

    def run(self, cutoffs):
        """limits for the powers (4, 5), (4,), (3, 4) of 1/kappa, and the two forms for every cut-off"""
        values, kappa, measure = self.pieces(cutoffs)
        return limits(values, kappa, measure), [tuple(measure @ v for v in values[:, q]) for q in range(len(cutoffs))]

    def run_one_form(self, cutoffs):
        """the graph in two or three dimensions from the first form alone, extrapolated with the powers 4 and 6 (d = 2) or 3 and 4 (d = 3) of 1/kappa"""
        X, values, kappa, powers = self.X, np.zeros((len(cutoffs), self.X.size)), np.zeros((len(cutoffs), self.X.size)), (4, 6) if self.d == 2 else (3, 4)
        factor = np.ones(X.size)
        for q, cutoff in enumerate(cutoffs):
            for k, x in enumerate(X):
                (a, b), kappa[q, k] = self.traces(x, cutoff)
                if x >= self.bg.Rr + 0.3 and (self.d == 3 or q == 0):
                    factor[k] = self.triangle(x, kappa[q, k])
                values[q, k] = a - b + (factor[k] - 1) * (self.complete - b)
        limit = []
        for k in range(X.size):
            x, first = np.unique(np.round(kappa[:, k], 9), return_index=True)
            limit.append(np.linalg.lstsq(np.stack([np.ones(len(x))] + [x ** -float(p) for p in powers[: len(x) - 1]], 1), values[first, k], rcond=None)[0][0])
        return self.bg.Om * self.wX * X ** (self.d - 1) / 24 @ np.array(limit)
