"""Critical point and pressure of hard spheres in 2, 3, and 4 dimensions at negative activity, from forty coefficients of p(Y) = sum_n b_n Y^n.

The coefficients up to n = 10 follow from the known virial coefficients (hard_spheres.py), and those up to n = 40 from a Monte Carlo calculation (cluster_series.c,
data/hard_spheres/cluster_series.json).  The errors for different n are strongly correlated, so that the known coefficients also improve the others.  For large n

    b_n Y_c^n = sum_i A_i c_n(e_i),      c_n(e): coefficient of z^n in (1 - z)^e,      e_i = 1 + sigma + (0, theta, 1, 2 theta),

with the exponents sigma and theta of the Yang-Lee edge.  Y_c and the A_i follow from a fit.  The first amplitude is A_p, and the sum of the series at Y_c is p_c.  The result, rounded, is the function
pressure(Y, d) of the package (critical_droplets/hard_spheres.py).

    python calculations/yang_lee_edge/cluster_series.py                    1 s: Y_c, p_c, A_p for hard disks, hard spheres, and four dimensions
    python calculations/yang_lee_edge/cluster_series.py --run 3 600        600 s: new coefficients for d = 3, compared with the stored ones.  First compile the program:
                                                              gcc -std=gnu99 -O3 -ffast-math calculations/yang_lee_edge/cluster_series.c -o build/cluster_series -lm
"""
import json
import subprocess
import sys
import time
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import gammaln, gammasgn

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets import hard_spheres
from critical_droplets.solver.inputs import BUILD, DATA, low_priority, output
from calculations.yang_lee_edge.hard_spheres import SIGMA, THETA, cluster_coefficients

STORED, n = DATA / 'hard_spheres' / 'cluster_series.json', np.arange(1, 41)
CONDITIONS = [4, 6, 8, 10]                                                          # known coefficients to which the Monte Carlo is adjusted
FITS = [((0, 1, 2), 10), ((0, 1, 2), 12), ((0, 1, 2, 3), 8)]                        # terms of (0, theta, 1, 2 theta), first n


def growth(k, e):
    """coefficient of z^k in (1 - z)^e"""
    k = np.asarray(k, float)
    return gammasgn(k - e) * gammasgn(-e) * np.exp(gammaln(k - e) - gammaln(k + 1) - gammaln(-e))


def exponents(d, terms):
    return [1 + SIGMA[d] + (0, THETA[d], 1, 2 * THETA[d])[i] for i in terms]


@lru_cache
def coefficients(d):
    """ln|b_n| and the covariance of the errors"""
    q = json.loads(STORED.read_text(encoding='utf-8'))[str(d)]
    C = np.array([row + [0.0] * (40 - len(row)) for row in q['covariance']])
    C, x, known, i = C + np.tril(C, -1).T, np.log(q['b']), np.log(np.abs(cluster_coefficients(d))), np.array(CONDITIONS) - 1
    K = C[:, i] @ np.linalg.inv(C[np.ix_(i, i)])
    deviation = x[1:10] - known[1:]
    chi2 = deviation @ np.linalg.solve(C[1:10, 1:10], deviation)                    # Monte Carlo against the known coefficients, nine numbers
    x, C = x - K @ (x[i] - known[i]), C - K @ C[i]
    x[:10], C[:10], C[:, :10] = known, 0, 0
    return x, C, chi2


@lru_cache
def critical_point(d, terms=FITS[0][0], first=FITS[0][1]):
    """Y_c, p_c, amplitudes A_i, chi^2, degrees of freedom"""
    x, C, _ = coefficients(d)
    e, i = exponents(d, terms), n >= first
    theory = 1e-6 * (n[i] / 10) ** -max(1.0, e[-1] - e[0])                          # neglected terms of the asymptotic form
    W = np.linalg.cholesky(np.linalg.inv(C[np.ix_(i, i)] + np.diag(theory**2))).T
    c = np.stack([growth(n, p) for p in e], 1)

    def fit(l):
        M = W @ (c[i] / np.exp(x[i] + l * n[i])[:, None])
        A = np.linalg.lstsq(M, W @ np.ones(i.sum()), rcond=None)[0]
        return A, np.sum((M @ A - W @ np.ones(i.sum())) ** 2)
    grid = np.log({2: 0.19457, 3: 0.12879, 4: 0.1}[d]) + np.linspace(-0.01, 0.01, 81)
    best = grid[np.argmin([fit(l)[1] for l in grid])]
    l = minimize_scalar(lambda l: fit(l)[1], bounds=(best - 3e-4, best + 3e-4), method='bounded', options=dict(xatol=1e-13)).x
    A, chi2 = fit(l)
    A = -A                                                                          # b_n Y_c^n is negative for all n
    return -np.exp(l), np.sum(-np.exp(x + l * n) - c @ A) - A.sum(), A, chi2, i.sum() - len(e) - 1


def pressure(Y, d):
    """p(Y) for complex activity with |Y| < |Y_c|, or on the circle itself: forty terms, and the rest from the asymptotic form"""
    Yc, _, A, *_ = critical_point(d)
    z, x, e = np.asarray(Y, complex) / Yc, coefficients(d)[0], exponents(d, FITS[0][0])
    c = np.stack([growth(n, p) for p in e], 1)
    head = -np.exp(x + n * np.log(-Yc)) - c @ A
    return (head * z[..., None] ** n).sum(-1) + sum(a * ((1 - z) ** p - 1) for a, p in zip(A, e))


def run(d, seconds):
    """new Monte Carlo estimates; relative difference to the stored ones in units of the error"""
    program = next((p for p in (BUILD / 'cluster_series', BUILD / 'cluster_series.exe') if p.exists()), None)
    if program is None:
        sys.exit('compile the program first:  gcc -std=gnu99 -O3 -ffast-math calculations/yang_lee_edge/cluster_series.c -o build/cluster_series -lm')
    blocks, start = [], time.time()
    while time.time() - start < seconds or len(blocks) < 60:
        text = subprocess.run([str(program), str(d), '40', '5000', '1', '100', str(1000003 * d + len(blocks))], capture_output=True, text=True, check=True).stdout
        blocks.append(np.array(text.split(), float).reshape(100, 40).mean(0))
    b = np.array(blocks)
    q, m, error = json.loads(STORED.read_text(encoding='utf-8'))[str(d)], b.mean(0), b.std(0, ddof=1) / len(b) ** 0.5
    with open(output('hard_spheres/cluster_series_%dd.csv' % d), 'w', encoding='utf-8', newline='\n') as f:
        f.write('n,|b_n|,error\n')
        f.writelines('%d,%.8e,%.1e\n' % row for row in zip(n, m, error))
    z = (m / np.array(q['b']) - 1)[1:] / np.hypot(error[1:] / m[1:], np.sqrt([row[-1] for row in q['covariance']])[1:])
    print('d = %d, %d blocks: difference to the stored coefficients in units of the error, n = 5, 10, 20, 30, 40: %s;  largest %.1f' % (d, len(b), '  '.join('%+.1f' % z[k - 2] for k in (5, 10, 20, 30, 40)), np.abs(z).max()))


if __name__ == '__main__':
    if '--run' in sys.argv:
        low_priority()
        run(*(int(v) for v in sys.argv[sys.argv.index('--run') + 1:][:2]))
        sys.exit()
    for d, name in ((2, 'disks'), (3, 'spheres'), (4, 'spheres in four dimensions')):
        x, C, chi2 = coefficients(d)
        print('hard %s: Monte Carlo against the known coefficients n = 2 ... 10, chi^2 = %.1f/9;  relative error of b_20, b_40: %.0e, %.0e' % (name, chi2, C[19, 19]**0.5, C[39, 39]**0.5))
        found = []
        for terms, first in FITS:
            Yc, pc, A, chi2, dof = critical_point(d, terms, first)
            found.append((Yc, pc, A[0]))
            print('   %d terms, n >= %2d:  Y_c = %.6f  p_c = %.5f  A_p = %.3f   chi^2 = %.0f/%d' % (len(terms), first, Yc, pc, A[0], chi2, dof))
        m = np.mean(found, 0)
        print('   mean                Y_c = %.6f  p_c = %.5f  A_p = %.3f   p_c/Y_c = %.4f   A_p/p_c = %.2f' % (*m, m[1] / m[0], m[2] / m[1]))
    z = np.outer(np.append(np.linspace(0, 0.99, 34), 1 - 1e-9), np.exp(1j * np.pi * np.linspace(-1, 1, 72))).ravel()
    print('function of the package, largest difference in the circle |Y| < |Y_c|: %.0e (disks), %.0e (spheres)' % tuple(np.abs(hard_spheres.pressure(v := z * hard_spheres.Yc[d][0], d) - pressure(v, d)).max() for d in (2, 3)))
    print('test of the sum of the series: p(Y_c)/p_c - 1 = %.0e (disks), %.0e (spheres)' % tuple(abs(pressure(critical_point(d)[0] * (1 - 1e-13), d) / critical_point(d)[1] - 1) for d in (2, 3)))
