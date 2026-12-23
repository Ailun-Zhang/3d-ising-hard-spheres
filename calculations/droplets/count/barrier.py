"""Direct measurement of the barrier of the critical droplet in the three-dimensional Ising model.

    a = (4 pi/3) Sigma^3 chi^2/m^4

at twelve couplings (data/droplet_count/barrier.csv: published tension of the (001) plane; m and chi from the distribution of the magnetization in the ordered
phase), extrapolated to the critical point with the powers of Sigma that the renormalization group allows:

    ln a(Sigma) = ln a + c1 Sigma^(omega/2) + c2 Sigma^omega + c3 Sigma^0.982 + c4 Sigma^(3 omega/2),      priors c2 0(2), c3 0(3), c4 0(5).

    python calculations/droplets/count/barrier.py
"""
import csv
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets.solver.inputs import DATA, barrier

BETA_C = 0.22165463
POWERS, WIDTHS = (.416, .832, .982, 1.248), (None, 2, 3, 5)


def fit(rows, powers=POWERS, widths=WIDTHS, variable='tension', lo=0., hi=1.):
    """a, relative error, chi^2"""
    rows = [r for r in rows if lo <= r['beta'] <= hi]
    b, s, ds, a, da = (np.array([r[k] for r in rows]) for k in ('beta', 'Sigma', 'error_Sigma', 'a', 'statistical_error_a'))
    x = s if variable == 'tension' else 1.27 * (1 - BETA_C / b if variable == 't' else b / BETA_C - 1)**1.2599
    e = np.hypot(da / a, 3 * ds / s)
    X = np.stack([1 + 0 * x] + [x**p for p in powers], 1)
    prior = np.diag([0.] + [0. if v is None else v**-2. for v in widths])
    cov = np.linalg.inv(X.T @ (X / e[:, None]**2) + prior)
    p = cov @ X.T @ (np.log(a) / e**2)
    r = (np.log(a) - X @ p) / e
    return np.exp(p[0]), np.sqrt(cov[0, 0]), r @ r + p @ prior @ p, p


def result():
    rows = [{k: float(v) for k, v in r.items()} for r in csv.DictReader(open(DATA / 'droplet_count' / 'barrier.csv'))]
    central = fit(rows)
    classes = {
        'form of the corrections': [fit(rows, POWERS[:3], WIDTHS[:3]), fit(rows, variable='t'), fit(rows, variable='beta'), fit(rows, (*POWERS, 1.95), (*WIDTHS, 10))],
        'width of the priors': [fit(rows, widths=(None, 4, 6, 10)), fit(rows, widths=(None, 1, 1.5, 2.5))],
        'range of couplings': [fit(rows, hi=h) for h in (.2401, .2361, .2331)] + [fit(rows, lo=l) for l in (.2233, .2239)],
        'exponent omega': [fit(rows, (.410, .820, .982, 1.230)), fit(rows, (.420, .840, .982, 1.260))],
    }
    shifts = {k: max(abs(np.log(v[0] / central[0])) for v in fits) for k, fits in classes.items()}
    return rows, central, shifts, central[0] * np.sqrt(central[1]**2 + sum(v * v for v in shifts.values()))


if __name__ == '__main__':
    rows, (a, e, chi2, p), shifts, total = result()
    print('  beta      Sigma      a(Sigma)')
    for r in rows:
        print('%.6f  %.7f  %.5f(%.0f)' % (r['beta'], r['Sigma'], r['a'], 1e5 * r['a'] * np.hypot(r['statistical_error_a'] / r['a'], 3 * r['error_Sigma'] / r['Sigma'])))
    print('extrapolation: a = %.5f(%.0f), chi^2 = %.1f for %d degrees of freedom' % (a, 1e5 * a * e, chi2, len(rows) - 2))
    for k, v in shifts.items():
        print('   largest shift, %-26s %.2f per cent' % (k + ':', 100 * v))
    print('a = %.4f(%.0f);   from the published ratios: %.4f(%.0f)' % (a, 1e4 * total, barrier()[0], 1e4 * barrier()[1]))
