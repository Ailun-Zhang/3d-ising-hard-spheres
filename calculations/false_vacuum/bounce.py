"""Two dimensions, weak coupling: the decay rate of the false vacuum of phi^3 theory from its bounce, to two loops.

    Gamma = (C m^2/b) e^(-c/b) (1 + a b + ...),        b = G^2/m^4,        potential m^2 phi^2/2 + G phi^3, normal ordered at the mass m.

Bounce: phi = (m^2/G) f(m r) with f'' + f'/r = f + 3 f^2.  Its action is c/b, and it has two zero modes, the translations.
Fluctuations: C = c |D|^(-1/2)/(2 pi), where D is the ratio of the determinants of -Laplace + 1 + 6 f and of -Laplace + 1 without the zero modes.  With the regular solutions of the partial waves

    ln|D| = sum_l [ln|T_l| - first order],      T_l: solution with the bounce divided by the one without it, at large distance;  l = +-1: derivative with respect to the eigenvalue.

The normal ordering cancels the first order in 6 f.
Two loops: the graphs of calculations/droplets/two_loop with V''' = 6, V'''' = 0.  They are tested in one dimension, where the coefficient is known.

    python calculations/false_vacuum/bounce.py            10 s
"""
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import ive, kve

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.droplets.two_loop import graphs
from calculations.droplets.two_loop.waves import Background, Grid, cheb


class CubicBounce(Background):
    """V = f^2/2 + f^3 in two dimensions"""
    V4fun, V3fun, Wfun, dVfun = (staticmethod(q) for q in (lambda f: 0 * f, lambda f: 6. + 0 * f, lambda f: 1 + 6 * f, lambda f: f + 3 * f * f))

    def __init__(self, length=32., nodes=300, panel=1.5, points=16):
        self.d, self.R0, self.eta, self.f_out, self.f_in = 2, 1.5, 0., 0., np.nan
        D, x = cheb(nodes)
        r, D = length * (1 + x) / 2, 2 * D / length
        decay, over_r = kve(1, length) / kve(0, length), 1 / np.where(r == 0, 1, r)
        f = -0.8 * np.exp(-r**2 / 3) - 0.4 / np.cosh(r) * (1 - np.exp(-r**2 / 3))   # start
        for _ in range(60):
            F, J = D @ D @ f + over_r * (D @ f) - f - 3 * f * f, D @ D + over_r[:, None] * D - np.diag(1 + 6 * f)
            F[0], J[0], F[-1], J[-1] = D[0] @ f + decay * f[0], D[0], D[-1] @ f, D[-1]
            J[0, 0] += decay
            step = np.linalg.solve(J, -F)
            f = f + step * min(1, 0.2 / abs(step).max())
            if abs(step).max() < 1e-13:
                break
        w = (-1.)**np.arange(nodes + 1)
        w[[0, -1]] /= 2
        self.nodes, self.weights, self.values, self.length = x, w, f, length

        def interpolate(y, r):
            q = (2 * r / length - 1)[..., None] - x
            hit = q == 0
            t = w / np.where(hit, 1, q)
            out = (t @ y) / t.sum(-1)
            i = np.nonzero(hit)
            out[i[:-1]] = y[i[-1]]
            return out
        self.profile = lambda r: interpolate(f, np.asarray(r, float))
        edges = np.concatenate([np.linspace(0, 1.5, max(1, int(np.ceil(1.5 / panel))) + 1), np.linspace(1.5, length, int(np.ceil((length - 1.5) / panel)) + 1)[1:]])
        self.g = Grid(np.concatenate([[0.], edges[1] * np.array([0.002, 0.02, 0.1, 0.35]), edges[1:]]), points)                                   # the propagator has a logarithm at the origin
        self.f, self.fp = self.profile(self.g.r), interpolate(D @ f, self.g.r)
        self.fp[0, 0] = 0
        self.finish()


def ln_determinant(bounce, waves=45, end=0.95):
    """ln|D|"""
    x, w, y, L = bounce.nodes, bounce.weights, bounce.values, bounce.length

    def U(r):                                                                       # 6 f at one point
        q = 2 * r / L - 1 - x
        k = np.argmin(abs(q))
        t = w / q if q[k] else None
        return 6 * (y[k] if t is None else (t @ y) / t.sum())
    slope = lambda l, r: 1 / r + 2 * (ive(l + 1, r) / ive(l, r) + l / r)            # 1/r + 2 I_l'/I_l
    options, r0 = dict(method='DOP853', rtol=1e-12, atol=1e-15), 1e-3
    low = []
    for l in (0, 1):                                                                # T and its derivative with respect to the eigenvalue
        def equation(r, v):
            c, u = slope(l, r), U(r)
            return [v[1], u * v[0] - c * v[1], v[3], u * v[2] + v[0] - c * v[3]]
        k = 4 * (l + 1)
        v = solve_ivp(equation, (r0, end * L), [1 + U(0) * r0**2 / k, 2 * U(0) * r0 / k, r0**2 / k, 2 * r0 / k], **options).y[:, -1]
        low.append(np.log(abs(v[2 * l])))
    l, r0 = np.arange(2., waves + 1), 0.02                                          # higher waves: t = (ln T)', t' = 6 f - t^2 - slope t
    ln_T = solve_ivp(lambda r, v: np.concatenate([U(r) - v[:len(l)]**2 - slope(l, r) * v[:len(l)], v[:len(l)]]), (r0, end * L), np.concatenate([U(0) * r0 / (2 * (l + 1)), U(0) * r0**2 / (4 * (l + 1))]), **options).y[len(l):, -1]
    q, v = np.polynomial.legendre.leggauss(400)
    r, v = L * (1 + q) / 2, L * v / 2
    u = 6 * bounce.profile(r)
    def first(n):                                                                   # int r dr 6 f I_n K_n, with the power series of I_n K_n at small r
        near = r < (0.05 * n if n > 5 else 0)
        product = np.empty(len(r))
        product[~near] = ive(n, r[~near]) * kve(n, r[~near])
        z = r[near]**2
        product[near] = (1 - z / (2 * (n * n - 1)) + 3 * z**2 / (8 * (n * n - 1) * (n * n - 4))) / (2 * n or 1)
        return np.sum(v * r * u * product)
    second = lambda n: -np.sum(v * r**3 * u**2 / (8 * (n * n + r * r)**1.5))        # leading term of the second order at large l
    rest = ln_T - np.array([first(n) + second(n) for n in l])
    n = np.arange(2, 20001)
    tail = sum(second(k) for k in n[:2000]) - np.sum(v * r**3 * u**2 * np.array([np.sum((n[2000:]**2. + x * x)**-1.5) for x in r])) / 8 - np.sum(v * r**3 * u**2) / 16 / 20000.5**2
    # the rest falls off like l^(-5): extrapolation of its sum
    total, k = np.cumsum(rest), l > 0.4 * waves
    rest = np.linalg.lstsq(np.stack([np.ones(k.sum())] + [(l[k] + 0.5)**-p for p in (4, 6, 8)], 1), total[k], rcond=None)[0][0]
    return low[0] - first(0) + 2 * (low[1] - first(1)) + 2 * (rest + tail)


if __name__ == '__main__':
    from calculations.droplets.two_loop.waves import CubicBounce1d
    print('one dimension, two loops: %.7f, exact -169/64 = %.7f' % (graphs.two_loop(CubicBounce1d(plen=1.5), 1, n_rho=12, Lout=22.0)['X'], -169 / 64))
    B = CubicBounce()
    D = ln_determinant(B)
    a = graphs.two_loop(B, 600)['X']
    print('action c = %.8f,  ln|D| = %.7f,  C = c |D|^(-1/2)/(2 pi) = %.7f,  two loops a = %.5f' % (B.S, D, B.S * np.exp(-D / 2) / (2 * np.pi), a))
