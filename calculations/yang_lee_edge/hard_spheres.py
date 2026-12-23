"""Critical point of hard spheres at negative activity, from ten virial coefficients: activity Y_c, pressure p_c, amplitude A_p of the singular part.

The pressure p(Y) = sum b_k Y^k of hard spheres (unit diameter) has its nearest singularity on the negative axis, in the class of the Yang-Lee edge:

    p = regular + sum_a A_a (1 - Y/Y_c)^(1 + sigma + t_a),      t = 0, theta, 1, 2 theta, 1 + theta.

A_p is the amplitude of the first term, theta the exponent of the leading correction at the edge.  A term (1 - Y/Y_c)^e contributes c_k(e) Y_c^(-k) to b_k, with
c_k(e) = Gamma(k - e)/[Gamma(-e) k!], and sum_(k >= 1) c_k(e) = -1.  Y_c and the A_a follow from a least-squares fit of b_k, k = first ... 10, and

    p_c = -sum_a A_a + sum_(k <= 10) (b_k Y_c^k - fit).

Test: rods on a line, p e^p = Y, have Y_c = -1/e, p_c = -1, A_p = 2^(1/2) exactly.

    python calculations/yang_lee_edge/hard_spheres.py            1 s
"""
import math
import sys
from pathlib import Path

import numpy as np
from scipy.interpolate import pade
from scipy.optimize import minimize_scalar

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.inputs import NUMBERS

SIGMA = {1: -1 / 2, 2: -1 / 6, 3: NUMBERS['edge']['sigma'][0], 4: NUMBERS['edge']['sigma_d4'][0]}
THETA = {2: 5 / 6, 3: NUMBERS['edge']['next_power'] - NUMBERS['edge']['sigma'][0], 4: NUMBERS['edge']['theta_d4']}
VOLUME = {d: math.pi**(d / 2) / math.gamma(1 + d / 2) for d in range(2, 7)}        # unit ball; B_2 = VOLUME/2


def cluster_coefficients(d, terms=10):
    """b_1 ... b_terms by inversion of Y dp/dY = rho, p = sum B_k rho^k"""
    if d == 1:
        return np.array([(-k)**(k - 1) / math.factorial(k) for k in range(1, terms + 1)])
    c, B2 = NUMBERS['hard_spheres']['virial_d%d' % d], VOLUME[d] / 2
    B, b = [c[k - 1] * B2**(k - 1) for k in range(1, terms + 1)], np.zeros(terms + 1)
    b[1] = 1
    for n in range(2, terms + 1):
        rho = np.arange(terms + 1) * b
        power, total = rho.copy(), 0.
        for k in range(2, n + 1):
            power = np.convolve(power, rho)[:terms + 1]
            total += B[k - 1] * power[n]
        b[n] = -total / (n - 1)
    return b[1:]


def critical_point(d, corrections, first):
    """Y_c, p_c, A_p from a fit with the given corrections t_a to b_k, k >= first; the last number is the rms relative deviation of the fit"""
    b, k = cluster_coefficients(d), np.arange(1, 11)
    c = np.array([[math.gamma(n - e) / (math.gamma(-e) * math.gamma(n + 1)) for n in k] for e in 1 + SIGMA[d] + np.array([0., *corrections])]).T
    use = k >= first

    def fit(Yc):
        relative = c / (b * Yc**k)[:, None]
        A = np.linalg.lstsq(relative[use], np.ones(use.sum()), rcond=None)[0]
        return A, np.sqrt(np.mean((relative[use] @ A - 1)**2))
    start = {1: -math.exp(-1), 2: -0.1945, 3: -0.1288}[d]
    x = np.linspace(0.97, 1.03, 601)
    x = x[np.argmin([fit(start * v)[1] for v in x])]
    Yc = start * minimize_scalar(lambda v: fit(start * v)[1], bounds=(x - 2e-4, x + 2e-4), method='bounded', options=dict(xatol=1e-12)).x
    A, rms = fit(Yc)
    return Yc, (b * Yc**k - c @ A).sum() - A.sum(), A[0], rms


def estimates(d):
    """fits with none to four corrections to the high orders"""
    t = THETA[d]
    return {(c, first): critical_point(d, c, first) for c, first in (((), 6), ((t,), 6), ((t, 1.), 6), ((t, 1., 2 * t), 5), ((t, 1., 1 + t), 5), ((t, 1., 2 * t, 1 + t), 4))}


def pressure(Y, terms=3, d=2):
    """p(Y) for complex activity on the first sheet: ten activity coefficients, continued by the singular terms (1 - Y/Y_c)^e, e = 1 + sigma + (0, theta, 1), whose amplitudes
    reproduce the last three coefficients.  Hard disks at |Y| > 0.45, away from the negative axis: dense_pressure"""
    Y = np.asarray(Y, complex)
    if Y.ndim:
        return np.array([pressure(y, terms, d) for y in Y])
    if d == 2 and abs(Y) > 0.45:
        return dense_pressure(complex(Y))
    b, Yc, e = np.concatenate([[0], cluster_coefficients(d)]), NUMBERS['hard_spheres']['Yc_d%d' % d][0], [1 + SIGMA[d], 1 + SIGMA[d] + THETA[d], 2 + SIGMA[d]][:terms]
    c = np.array([[1.] + [0.] * 10 for _ in e])
    for j, x in enumerate(e):
        for n in range(1, 11):
            c[j, n] = c[j, n - 1] * (n - 1 - x) / n / Yc
    A = np.linalg.solve(c[:, 11 - terms:].T, b[11 - terms:])
    return complex(sum(a * (1 - Y / Yc)**x for a, x in zip(A, e)) + sum((b[n] - A @ c[:, n]) * Y**n for n in range(11 - terms)))


def dense_pressure(Y):
    """p/rho = Z(rho), Pade approximant [4/5] of the ten virial coefficients;  ln Y = ln rho + Z - 1 + int_0^rho (Z - 1)/r dr  is solved for the density along the ray of Y"""
    P, Q = pade([c * (VOLUME[2] / 2)**k for k, c in enumerate(NUMBERS['hard_spheres']['virial_d2'][:10])], 5, 4)
    x, w = np.polynomial.legendre.leggauss(40)
    x, w = (x + 1) / 2, w / 2
    Z = lambda r: P(r) / Q(r)
    slope = lambda r: (P.deriv()(r) - Z(r) * Q.deriv()(r)) / Q(r)
    rho = 0.02 * Y / abs(Y)
    for size in np.geomspace(0.02, abs(Y), 24):
        for _ in range(12):
            step = (np.log(rho) + Z(rho) - 1 + np.sum(w * (Z(rho * x) - 1) / x) - np.log(size * Y / abs(Y))) * rho / (Z(rho) + rho * slope(rho))
            rho -= step
            if abs(step) < 1e-13:
                break
    return complex(rho * Z(rho))


if __name__ == '__main__':
    Yc, pc, Ap, _ = critical_point(1, (1., 2., 3.), 5)
    print('d = 1: Y_c = %.5f  p_c = %.4f  A_p = %.3f;  exact %.5f, -1, %.3f' % (Yc, pc, Ap, -math.exp(-1), 2**0.5))
    for d in (2, 3):
        print('d = %d: b_k = %s ...' % (d, ' '.join('%.5g' % v for v in cluster_coefficients(d)[:5])))
        for (c, first), v in estimates(d).items():
            print('   corrections %-28s k >= %d:  Y_c = %.5f  p_c = %.5f  A_p = %6.3f   (rms %.0e)' % (', '.join('%.3f' % x for x in c) or 'none', first, *v))
        q = NUMBERS['hard_spheres']
        print('   forty coefficients%33s Y_c = %.5f(%.5f)  p_c = %.4f(%.4f)  A_p = %.3f(%.3f)' % ('', *(v for n in ('Yc', 'pc', 'Ap') for v in q['%s_d%d' % (n, d)])))
