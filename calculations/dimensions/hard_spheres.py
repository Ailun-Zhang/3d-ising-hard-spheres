"""Critical point of hard spheres at negative activity in real dimension d, 1 < d < 5.

The pressure p(Y) = sum_n b_n Y^n of hard spheres of diameter one is defined for real d by interpolation: for every n <= 40 the number ln|b_n/B_2^(n-1)|, B_2 = V_d/2, is a polynomial in d through its
values in d = 0 ... 6.  In zero and one dimension p = ln(1 + Y) and p e^p = Y.  In 2 to 6 dimensions the first ten coefficients follow from the virial coefficients and the others from the Monte Carlo
calculation of calculations/yang_lee_edge/cluster_series.py.  Near the critical activity

    b_n Y_c^n = sum_i A_i Gamma(n - e_i)/n!,      e_i = 1 + sigma + (0, theta, 1, 2 theta),

with the exponents of the Yang-Lee edge: sigma = D/(d - D), where the dimension D of its field is a polynomial through the known values for d = 1 ... 6, and theta = omega (1 + sigma)/d.  A_0 p_c^(-1) is the
strength A_p/[Gamma(-1-sigma) p_c] of the singularity, which stays finite where sigma = 0.  p_c is the sum of the series at Y_c.  kappa = p_1/[(1 + sigma) A_p] contains the linear term p_1 (1 - Y/Y_c).

    python calculations/dimensions/hard_spheres.py              2 s: d = 2, 2.25, ..., 3.5, compared with the inputs of the exponents (data/exponents/inputs.json)
    python calculations/dimensions/hard_spheres.py 3.5          any other dimension
"""
import json
import sys
from math import factorial, gamma, pi
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import gammaln, gammasgn

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.yang_lee_edge.cluster_series import CONDITIONS, STORED
from calculations.yang_lee_edge.hard_spheres import cluster_coefficients
from critical_droplets.solver.inputs import DATA, NUMBERS

NODES, n = range(7), np.arange(1, 41)
FITS = [((0, 1, 2), 8), ((0, 1, 2), 10), ((0, 1, 2), 12), ((0, 1, 2, 3), 6), ((0, 1, 2, 3), 8)]                                                       # terms of (0, theta, 1, 2 theta), first n


def ball(d):
    return pi**(d / 2) / gamma(1 + d / 2)


def edge_exponents(d, sigma=None):
    """sigma and theta; omega is quadratic through 2 (d = 2), 1.613 (d = 3), and 0 (d = 6)"""
    D = np.polyval(np.polyfit(np.arange(1, 7) - 3, NUMBERS['edge']['dimension'], 5), d - 3)
    sigma = sigma or (NUMBERS['edge']['sigma'][0] if d == 3 else D / (d - D))
    return sigma, (2 - 0.387 * (d - 2) - 0.113 / 3 * (d - 2) * (d - 3)) * (1 + sigma) / d


def without_three_dimensions():
    """sigma in d = 3 from the other dimensions: exact for d = 1, 2, 6, loop expansions for d = 4, 5"""
    d, D = zip(*((k, D) for k, D in enumerate(NUMBERS['edge']['dimension'], 1) if k != 3))
    D = np.polyval(np.polyfit(np.array(d) - 3, D, 4), 0)
    return D / (3 - D)


def node(d):
    """ln|b_n/B_2^(n-1)| and the covariance of its errors in an integer dimension"""
    if d < 2:
        b, C = np.array([1 / k if d == 0 else k**(k - 1) / factorial(k) for k in range(1, 41)]), np.zeros((40, 40))
        return np.log(b) - (n - 1) * np.log(ball(d) / 2), C
    q = json.loads(STORED.read_text(encoding='utf-8'))[str(d)]
    C = np.array([row + [0.] * (40 - len(row)) for row in q['covariance']])
    C, x, known, i = C + np.tril(C, -1).T, np.log(q['b']), np.log(np.abs(cluster_coefficients(d))), np.array(CONDITIONS) - 1
    K = C[:, i] @ np.linalg.inv(C[np.ix_(i, i)])                                    # the known coefficients also improve the others
    x, C = x - K @ (x[i] - known[i]), C - K @ C[i]
    x[:10], C[:10], C[:, :10] = known, 0, 0
    return x - (n - 1) * np.log(ball(d) / 2), C


def coefficients(d, _nodes={}):
    """ln|b_n| and the covariance"""
    if not _nodes:
        _nodes.update({k: node(k) for k in NODES})
    weights = [np.prod([(d - b) / (a - b) for b in NODES if b != a]) for a in NODES]
    return sum(w * _nodes[k][0] for w, k in zip(weights, NODES)) + (n - 1) * np.log(ball(d) / 2), sum(w * w * _nodes[k][1] for w, k in zip(weights, NODES))


def power(k, e):
    """Gamma(k - e)/k!, the coefficient of z^k in Gamma(-e) (1 - z)^e"""
    return gammasgn(k - e) * np.exp(gammaln(k - e) - gammaln(k + 1))


def critical_point(d, sigma=None):
    """Y_c, p_c, strength, kappa: means over five fits, and errors;  sigma: another exponent of the edge"""
    sigma, theta = edge_exponents(d, sigma)
    x, C, out, statistical = *coefficients(d), [], []
    for terms, first in FITS:
        e, i = [1 + sigma + (0, theta, 1, 2 * theta)[k] for k in terms], n >= first
        neglected = 1e-6 * (n[i] / 10)**-max(1., e[-1] - e[0])
        W = np.linalg.cholesky(np.linalg.inv(C[np.ix_(i, i)] + np.diag(neglected**2))).T
        c = np.stack([power(n, q) for q in e], 1)

        def fit(l):
            M = W @ (c[i] / np.exp(x[i] + l * n[i])[:, None])
            A = np.linalg.lstsq(M, W @ np.ones(i.sum()), rcond=None)[0]
            return A, np.sum((M @ A - W @ np.ones(i.sum()))**2)
        start = -(x[19] - x[14]) / 5 - (2 + sigma) / 17.5                           # growth of the coefficients
        grid = start + np.linspace(-0.02, 0.02, 81)
        best = grid[np.argmin([fit(l)[1] for l in grid])]
        l = minimize_scalar(lambda l: fit(l)[1], bounds=(best - 5e-4, best + 5e-4), method='bounded', options=dict(xatol=1e-14)).x
        A, T = fit(l)[0], np.exp(x + l * n)
        k = np.arange(41.)
        pc = -T.sum() + sum(a * power(k, q).sum() for a, q in zip(A, e))            # the sum of every power over all n vanishes at z = 1
        density = -(n * T).sum() + sum(a * (n * power(n * 1., q)).sum() for a, q in zip(A, e))
        J = np.column_stack([n[i] * 1.] + [-c[i, j] / T[i] for j in range(len(e))])
        errors = np.sqrt(np.diag(np.linalg.inv((W @ J).T @ (W @ J))))
        out.append((-np.exp(l), pc, -A[0] / pc, -density / ((1 + sigma) * gamma(-1 - sigma) * -A[0])))
        statistical.append((np.exp(l) * errors[0], 0., errors[1] / abs(pc), 0.))
    return np.mean(out, 0), np.hypot(np.std(out, 0), np.mean(statistical, 0)), sigma, theta


if __name__ == '__main__':
    dimensions = [float(v) for v in sys.argv[1:]] or [2, 2.25, 2.5, 2.75, 3, 3.25, 3.5]
    stored, worst = json.loads((DATA / 'exponents' / 'inputs.json').read_text(encoding='utf-8'))['hard_spheres'], 0
    print('   d      Y_c             p_c            p_c/Y_c    strength      kappa          sigma     sigma + theta')
    for d in dimensions:
        (Yc, pc, strength, kappa), e, sigma, theta = critical_point(d)
        print('  %-5g  %.5f(%.0f)   %.5f(%.0f)   %.4f     %.4f(%.0f)    %.4f(%.0f)    %+.4f    %.4f' % (d, Yc, 1e5 * e[0], pc, 1e5 * e[1], pc / Yc, strength, 1e4 * e[2], kappa, 1e4 * e[3], sigma, sigma + theta))
        if '%g' % d in stored:
            q = stored['%g' % d]
            worst = max(worst, *(abs(a / q[k][0] - 1) for a, k in zip((Yc, pc, strength, kappa), ('Yc', 'pc', 'strength', 'kappa'))))
    print('largest relative difference to the inputs of the exponents %.0e' % worst)
    print('sigma in d = 3 from the exact values and the loop expansions in the other dimensions: %.4f' % without_three_dimensions())
