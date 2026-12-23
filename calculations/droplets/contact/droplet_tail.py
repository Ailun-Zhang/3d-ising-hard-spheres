"""One-loop correction to the tail of a critical droplet of finite radius in phi^4 theory, d = 3 (units: mass 1).

Outside a droplet the magnetization approaches its metastable value like B e^(-kappa r)/r.  Fluctuations add omega P(R) to ln B, omega = 1/(4 pi Sigma),

    P = -0.4055 + kappa^2 (ln R + gamma_E - 7/6) + x(R).

The logarithm is the effect of capillary waves on a sphere.  x(R) contains all other effects of the finite size and vanishes for large R.  The mean profile f_1 obeys

    [-Laplace + (3 f^2 - 1)/2] f_1 = -(3/2) f G(r, r) - Laplace f/N_0,      N_0 = (1/3) Int (grad f)^2,

G: propagator of the fluctuations without the three translations, from partial waves, dimensional regularization.

    python calculations/droplets/contact/droplet_tail.py 7 10 14        radii of the zero of f; 10 s.  Stored values: data/contact/one_loop_tail.csv
"""
import sys
from math import log, pi
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.special import ive, kve

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.contact.excluded_volume import classical_tail, one_loop_tail
from calculations.droplets.one_loop.determinant import Profile


def logarithmic_derivatives(grid, W, l, shift=0.):
    """y'/y of the regular and of the decaying solution of y'' = [l(l+1)/r^2 + W + shift] y at the even points of the grid (Runge-Kutta, odd points: midpoints)"""
    l = np.atleast_1d(np.asarray(l, float))
    V = lambda i: l * (l + 1) / grid[i]**2 + W[i] + shift

    def integrate(x, y, points):
        out = [y / x]
        for i, m, j in points:
            h, a, b, c = grid[j] - grid[i], V(i), V(m), V(j)
            k1, q1 = y, a * x
            k2, q2 = y + h / 2 * q1, b * (x + h / 2 * k1)
            k3, q3 = y + h / 2 * q2, b * (x + h / 2 * k2)
            k4, q4 = y + h * q3, c * (x + h * k3)
            x, y = x + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4), y + h / 6 * (q1 + 2 * q2 + 2 * q3 + q4)
            s = np.hypot(x, y)
            x, y = x / s, y / s
            out.append(y / x)
        return np.array(out)
    n, one = (len(grid) - 1) // 2, np.ones(len(l))
    inner = integrate(one, (l + 1) / grid[0], [(2 * j, 2 * j + 1, 2 * j + 2) for j in range(n)])
    return inner, integrate(one, -np.sqrt(V(2 * n)), [(2 * j, 2 * j - 1, 2 * j - 2) for j in range(n, 0, -1)])[::-1]


def coincident_propagator(p, h=0.01, waves=9, lam=3e-3):
    r0, n1 = 0.02, 500
    n2 = int(np.ceil((p.b - 1) / h))
    grid = np.concatenate([r0 * np.exp(np.log(1 / r0) * np.arange(2 * n1 + 1) / (2 * n1)), 1 + (p.b - 1) * np.arange(1, 2 * n2 + 1) / (2 * n2)])
    W = 1.5 * p.fv(grid)**2 - .5
    r, Wr, lmax, mu = grid[::2], W[::2], int(waves * (p.R0 + 4)), np.sqrt(p.m2)

    def free(nu, x):
        """I_nu K_nu, leading uniform form where the functions underflow"""
        with np.errstate(all='ignore'):
            v = ive(nu, x) * kve(nu, x)
        return np.where(np.isfinite(v) & (x > 1e-3 * nu), v, 1 / (2 * np.sqrt(nu * nu + x * x)))
    G = np.zeros(len(r))
    for l0 in range(2, lmax + 1, 40):
        l = np.arange(l0, min(l0 + 40, lmax + 1))
        inner, outer = logarithmic_derivatives(grid, W, l)
        G += ((2 * l + 1) / (4 * pi) * (1 / (r[:, None]**2 * (inner - outer)) - free(l + .5, mu * r[:, None]) / r[:, None])).sum(1)
    inner, outer = logarithmic_derivatives(grid, W, [0])
    G += 1 / (4 * pi) * (1 / (r**2 * (inner - outer)[:, 0]) - free(.5, mu * r) / r)
    reduced = []                                                                    # l = 1 without the translations: their pole is odd in the shift of the mass
    for s in (lam, 2 * lam):
        inner, outer = logarithmic_derivatives(grid, W, [1, 1], np.array([s, -s]))
        reduced.append((1 / (r[:, None]**2 * (inner - outer))).mean(1))
    G += 3 / (4 * pi) * ((4 * reduced[0] - reduced[1]) / 3 - free(1.5, mu * r) / r)
    N = lmax + 1.                                                                   # partial waves beyond lmax, leading uniform form
    G += 1 / (4 * pi * r) * (np.sqrt(N * N + mu**2 * r * r) - np.sqrt(np.maximum(N * N + Wr * r * r, 1e-9)))
    return r, G - mu / (4 * pi)


def tail(R0):
    """R, kappa, ln(B/2R) - kappa R, and the one-loop changes of ln B and kappa per u/3 (u: coupling)"""
    p = Profile(R0, N=400)
    r, G = coincident_propagator(p)
    x, f, N, D1 = p.r, p.f, p.N, p.D1
    D2, rs, W = D1 @ D1, np.where(x == 0, 1., x), 1.5 * f * f - .5
    km, kp = np.sqrt(p.m2), np.sqrt(p.m2p)
    laplace = D2 @ f + 2 / rs * (D1 @ f)
    if x[-1] == 0:
        laplace[-1] = 3 * (D2 @ f)[-1]
    N0 = 4 * pi / 3 * p.quad_ab(lambda q: q**2 * p._interp(p.fpr, q)**2)
    s = -1.5 * f * CubicSpline(r, G)(np.clip(x, r[0], r[-1])) - laplace / N0
    A = -(D2 + np.diag(2 / rs) @ D1) + np.diag(W)
    outside, inside = 1.5 * p.fm / (4 * pi) / km, 1.5 * p.fp / (4 * pi) / kp
    A[0], A[0, 0], s[0], A[N] = 0, 1, outside, 0
    if p.a > 0:
        A[N, N], s[N] = 1, inside
    else:
        A[N], s[N] = D1[N], 0
    f1 = np.linalg.solve(A, s)
    R = (2 / 3) / p.eta
    far = (x > R0 + 6) & (x < R0 + 15)
    z = x[far]
    e = np.exp(-km * (z - R0))
    B0 = np.linalg.lstsq(np.stack([1 + 0 * e, e, e * e], 1), (f[far] - p.fm) * z * np.exp(km * (z - R)), rcond=None)[0][0]
    c = np.linalg.lstsq(np.stack([1 + 0 * e, z, e, z * e, e * e], 1), (f1[far] - outside) * z * np.exp(km * (z - R)), rcond=None)[0]
    return R, km, np.log(B0 / (2 * R)), c[0] / B0, -c[1] / B0


if __name__ == '__main__':
    print('    R      kappa   ln(B/2R) - kappa R      P(R)       x(R)      fit of the stored values')
    mass, radius = 1 - .75 * log(3), 2 * (.25 + 3 / 16 * log(3))                    # one-loop changes of the mass at h = 0 and of R/R_0, per omega
    for R0 in map(float, sys.argv[1:] or ('7', '10')):
        R, km, beta, dB, dk = tail(R0)
        derivative = (classical_tail(1.001 * R) - classical_tail(R / 1.001)).real / (2 * log(1.001))                      # R d/dR of the classical value
        P = 8 * pi / 3 * dB + mass - 1 - (8 * pi / 3 * dk * R + km * R * radius) - (1 + derivative) * (mass + radius)
        print('%7.3f  %.4f      %.4f          %.4f    %.4f     %.4f' % (R, km, beta, P, P + .40547 - km**2 * (log(R) + np.euler_gamma - 7 / 6), one_loop_tail(R)))
