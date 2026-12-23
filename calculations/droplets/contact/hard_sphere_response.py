"""Response of the critical activity of hard disks (d = 2) and hard spheres (d = 3) to fluctuations of the contact distances, to second order.

Let the contact distances rho_ij fluctuate with variance V, and let two contacts of one sphere at the angle theta have the covariance W(theta) = sum_l W_l P_l.
The activity coefficients change by  b_k -> b_k (1 + S_k V + sum_l X_kl W_l).  For large k both responses grow linearly, S_k ~ C_v k, X_kl ~ c_l k, which changes
the critical activity by the factor  exp[-(C_v V + sum_l c_l W_l)].  The rest of the responses changes the critical pressure.  If d_c is defined by the critical activity, then

    p d_c^d/p_c = 1 - c_d V/d_c^2 + ...,      c_d = -[C_v + sum_k (S_k - C_v k) b_k Y_c^k/p_c],

and the same for W_l.  With the hard-sphere functions H_k(theta) of a sphere j that touches i and l (k - 3 further spheres),

    H_3 = 1,  H_4 = -U,  H_5 = U^2 + 2 v U - I2,  H_6 = -[U^3 - 3 U I2 + 3 Iff - Ifff] + 3 [-2 v U^2 + Io + 2 v I2 - Ifo] - 18 b_3 U,

v: volume of the unit ball,  U: volume of the union of the three unit balls around i, j, l,  I2, Iff, Ifff, Io, Ifo: integrals of overlap functions over U.
Translation invariance gives 2 S_k + X_k[cos theta] = d (d-1)(k-1).

    python calculations/droplets/contact/hard_sphere_response.py 2      20 s: C_v = 2.080(6), used for two dimensions (critical_droplets/solver/gas.py);  c_2 = 0.79
    python calculations/droplets/contact/hard_sphere_response.py 3      30 s: C_v = 4.63, c_l, used in excluded_volume.py;  c_3 = 0.99
"""
import sys
from math import factorial, pi
from pathlib import Path

import numpy as np
import scipy.fft as sf
from numpy.polynomial.legendre import leggauss, legval

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.yang_lee_edge.hard_spheres import cluster_coefficients, pressure
from critical_droplets.solver.inputs import NUMBERS


def overlap(r, d):
    """volume common to two unit balls at the distance r"""
    r = np.minimum(r, 2.)
    return 2 * np.arccos(np.clip(r / 2, 0, 1)) - r / 2 * np.sqrt(np.maximum(4 - r * r, 0)) if d == 2 else pi * (4 + r) * (2 - r)**2 / 12


def centers(angle, d):
    return np.array([[1., 0, 0], [0, 0, 0], [np.cos(angle), np.sin(angle), 0]])[:, :d]


def grid_integrals(angle, d, h):
    """U, I2, Iff, Io, Ifo by fast Fourier transform on a grid of spacing h"""
    lo = [min(-1, np.cos(angle) - 1) - 2 * h, -1 - 2 * h, -1 - 2 * h][:d]
    hi = [2 + 2 * h, 1 + np.sin(angle) + 2 * h, 1 + 2 * h][:d]
    grid = np.meshgrid(*[a + h * (np.arange(int(np.ceil((b - a) / h))) + .5) for a, b in zip(lo, hi)], indexing='ij')
    distance = np.min([np.sqrt(sum((g - c)**2 for g, c in zip(grid, center))) for center in centers(angle, d)], axis=0)
    inside = np.clip((1 - distance) / h + .5, 0, 1)
    size = [sf.next_fast_len(2 * k, real=True) for k in inside.shape]
    F = sf.rfftn(inside, size)
    r = np.sqrt(sum(q**2 for q in np.meshgrid(*[h * np.minimum(np.arange(n), n - np.arange(n)) for n in size], indexing='ij')))
    near, common = np.clip((1 - r) / h + .5, 0, 1), overlap(r, d) * (r < 2)
    convolve = lambda kernel: sf.irfftn(F * sf.rfftn(kernel, size), size)[tuple(slice(0, k) for k in inside.shape)] * h**d
    total = lambda f: (f * inside).sum() * h**d
    p = convolve(near)
    return total(1.), total(p), total(p * p), total(convolve(common)), total(convolve(near * common))


def triple(angle, d, rng, n=6000000):
    """integral over three mutually overlapping points in U, by sampling"""
    C = centers(angle, d)
    lo, hi = np.array([min(-1, np.cos(angle) - 1), -1, -1.])[:d], np.array([2., 1 + np.sin(angle), 1.])[:d]
    in_union = lambda q: ((q[:, None, :] - C[None])**2).sum(-1).min(1) < 1

    def ball(k):
        x = rng.normal(size=(k, d))
        return x / np.sqrt((x**2).sum(1))[:, None] * rng.random(k)[:, None]**(1 / d)
    out = 0
    for _ in range(4):
        p = lo + (hi - lo) * rng.random((n // 4, d))
        k = in_union(p)
        p = p[k]
        q, s = p + ball(len(p)), p + ball(len(p))
        g = ((q - s)**2).sum(1) < 1
        g[g] = in_union(q[g]) & in_union(s[g])
        out += np.prod(hi - lo) * k.mean() * UNIT[d]**2 * g.mean() / 4
    return out


UNIT = {2: pi, 3: 4 * pi / 3}


def response(d, h, nodes=10, lmax=6):
    b, v, rng = [None, *map(float, cluster_coefficients(d))], UNIT[d], np.random.default_rng(5)
    x, w = leggauss(nodes)
    if d == 3:                                                                      # contacts exclude each other for theta < pi/3
        c, w, measure = -1 + (x + 1) / 2 * 1.5, w * .75, 8 * pi**2
        angles = np.arccos(c)
    else:
        angles, w, measure = pi / 3 + (x + 1) / 2 * (2 * pi / 3), w * pi / 3, 4 * pi
        c = np.cos(angles)
    H = {3: np.ones(nodes), 4: np.zeros(nodes), 5: np.zeros(nodes), 6: np.zeros(nodes)}
    for i, a in enumerate(angles):
        U, I2, Iff, Io, Ifo = grid_integrals(a, d, h)
        H[4][i], H[5][i] = -U, U * U + 2 * v * U - I2
        H[6][i] = -(U**3 - 3 * U * I2 + 3 * Iff - triple(a, d, rng)) + 3 * (-2 * v * U * U + Io + 2 * v * I2 - Ifo) - 18 * b[3] * U
    X = {k: [k * (k - 1) * (k - 2) / (2 * factorial(k) * b[k]) * measure * np.sum(w * legval(c, np.eye(lmax + 1)[l]) * H[k]) for l in range(lmax + 1)] for k in H}
    S = {2: d * (d - 1) / 2, **{k: d * (d - 1) * (k - 1) / 2 - X[k][1] / 2 for k in H}}
    return S, X


def slope(values):
    """limit of the increments, corrections 1/k^2, from k = 5, 6; and its change from the previous order"""
    k = sorted(values)
    step = {n: values[n] - values[n - 1] for n in k[1:]}
    limit = [step[n] + (step[n] - step[n - 1]) * (1 / n**2) / (1 / (n - 1)**2 - 1 / n**2) for n in (5, 6)]
    return limit[1], abs(limit[1] - limit[0])


def pressure_change(values, linear, Y, d):
    """sum_k (S_k - C k) b_k Y^k: change of the pressure by a unit variance at fixed Y exp(C V).  values: S_1 ... S_6, linear: C;  beyond k = 6, S_k - C k = c + e/k through k = 5 and 6"""
    b, k = cluster_coefficients(d), np.arange(1, 11)
    r5, r6 = values[4] - 5 * linear, values[5] - 6 * linear
    e = (r5 - r6) / (1 / 5 - 1 / 6)
    c, terms = r6 - e / 6, b * Y**k
    r = np.array([values[n - 1] - linear * n if n <= 6 else c + e / n for n in k])
    return (r * terms).sum() + (c + e / 14) * (complex(pressure(Y, d=d)) - terms.sum())


def second_order(values, linear, d):
    """-c_d: coefficient of V/d_c^2 in p d_c^d/p_c, d_c defined by the critical activity"""
    Yc, pc = (NUMBERS['hard_spheres']['%s_d%d' % (q, d)][0] for q in ('Yc', 'pc'))
    return linear + pressure_change(values, linear, Yc, d).real / pc


if __name__ == '__main__':
    d = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    S, X = response(d, 0.010 if d == 2 else 0.035)
    print('S_2 ... S_6 = ' + ', '.join('%.4f' % S[k] for k in sorted(S)))
    limit, change = slope(S)
    print('C_v = %.3f(%.0f)%s' % (limit, 1e3 * change, ';  continued with the trend of the last orders: %.3f' % (limit + (S[6] - S[5] > S[5] - S[4]) * -0.7 * change) if d == 2 else ''))
    if d == 3:
        for l in range(7):
            c, e = slope({2: 0., **{k: X[k][l] for k in X}})
            print('c_%d = %.3f(%.0f);  change of the critical pressure by W_%d/d_c^2: %+.2f' % (l, c, 1e3 * e, l, second_order([0, 0] + [X[k][l] for k in sorted(X)], c, d)))
    print('change of the critical pressure by V/d_c^2: %+.3f;  rods on a line, exact: -1/2' % second_order([0] + [S[k] for k in sorted(S)], NUMBERS['ising2d']['Cv'] if d == 2 else limit, d))
