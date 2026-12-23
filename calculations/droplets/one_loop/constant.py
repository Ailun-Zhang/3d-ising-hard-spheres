"""One-loop constant of the density of critical droplets in d = 3.

The determinants (data/one_loop/determinants.jsonl) follow

    ln |det'/det_0| = a/eps^2 - (2/3) ln eps^2 + K + O(eps^2),      a = 20/3 + 3 ln 3,

and K gives, with the barrier expressed by the interface tension s = Sigma xi^2 (xi: second-moment correlation length),

    C(s) = 64 (2 pi)^(-3/2) [3/(16 pi s)]^(7/6) exp[-K/2 - (16 pi/3) c2 s + c2 (3 + ln 3)/2],      c2 = 1/9 - pi^2/4.

    python calculations/droplets/one_loop/constant.py
"""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets.solver.inputs import DATA, NUMBERS

A, C2 = 20 / 3 + 3 * np.log(3), 1 / 9 - np.pi**2 / 4


def load():
    rows = sorted((json.loads(l) for l in open(DATA / 'one_loop' / 'determinants.jsonl')), key=lambda d: d['eps'])
    return tuple(np.array([d[k] for d in rows]) for k in ('eps', 'lndet', 'Sv', 'Stw'))


def fit(eps, y, basis):
    M = np.stack([b(eps) for b in basis], 1)
    return np.linalg.lstsq(M, y, rcond=None)[0]


one, e2, e2l, e3, e4 = (lambda e: 0 * e + 1), (lambda e: e**2), (lambda e: e**2 * np.log(e)), (lambda e: e**3), (lambda e: e**4)


def constant():
    """K: mean and spread over ranges of eps and forms of the remainder"""
    eps, D, _, _ = load()
    y = D - A / eps**2 + (2 / 3) * np.log(eps**2)
    values = []
    for lo, hi in ((0.03, 0.2), (0.03, 0.3), (0.045, 0.3), (0.06, 0.4), (0.03, 0.4)):
        m = (eps >= lo) & (eps <= hi)
        for basis in ((one, e2, e4), (one, e2, e2l, e4), (one, e2, e3, e4)):
            if m.sum() > len(basis) + 1:
                values.append(fit(eps[m], y[m], basis)[0])
    return np.mean(values), np.std(values)


def density(s, K):
    return 64 * (2 * np.pi)**-1.5 * (3 / (16 * np.pi * s))**(7 / 6) * np.exp(-K / 2 - 16 * np.pi / 3 * C2 * s + C2 * (3 + np.log(3)) / 2)


if __name__ == '__main__':
    eps, D, Sv, Stw = load()
    K, dK = constant()
    m = eps <= 0.3
    free = fit(eps[m], D[m], (lambda e: e**-2, lambda e: np.log(e**2), one, e2, e4))
    print('%d radii, eps = %.3f ... %.3f' % (len(eps), eps[0], eps[-1]))
    print('K = %.4f(%.0f);  leading coefficients left free: a = %.5f (exact %.5f), logarithm %.5f (exact %.5f)' % (K, dK * 1e4, free[0], A, free[1], -2 / 3))
    m = eps <= 0.2
    print('action of the droplet: S = S_0 [1 + c2 eps^2 + ...], c2 = %.5f (exact %.5f)' % (fit(eps[m], (Sv[m] / Stw[m] - 1) / eps[m]**2, (one, e2, e4))[0], C2))
    s = NUMBERS['barrier']['Sigma_xi2'][0]
    print('density at one loop: C(%.4f) = %.2f,  C(0.1024) = %.3f' % (s, density(s, K), density(0.1024, K)))
