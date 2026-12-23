"""The constant C in the density of large droplets, and its dependence on w, from the count in the Ising model.

    ln C(beta, w) = ln C + a1/w + a2/w^2 + e1 x^(omega/2) + e2 x^omega - 3w [Sigma (d0 + d1 x^(omega/2)) + eps_beta] + s,

x = Sigma/0.01 (corrections to scaling), d0, d1: curvature corrections of the tension on the lattice, eps_beta: errors of the published tensions, s: offset
of the boxes with L Sigma^(1/2) = 8.2.  Gaussian priors of natural size: a2 0(50), e2 0(0.1), d1 0(0.02), s 0(0.03).

The three fits with free, with vanishing a2, and with a2 = e2 = d1 = 0 are the densities used in the calculations at the Yang-Lee edge; their
coefficients are entered in data/numbers.toml, section [droplet_density].

    python calculations/droplets/count/fit.py [points.json]
"""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets.solver.inputs import DATA, NUMBERS
from critical_droplets.solver.ising_lattice import SIGMA

PRIORS = dict(a2=50.0, e2=0.1, d1=0.02, s=0.03)
NAMES = ['lnC', 'a1', 'a2', 'e1', 'e2', 'd0', 'd1', 's', 'cross']
HALVES = 0.024                                                                     # difference of ln C between the first and second halves of the runs


def tension_covariance(betas, mode):
    """relative errors of the published tensions: independent, or fully correlated"""
    e = np.array([SIGMA[b][1] / SIGMA[b][0] for b in betas])
    return np.diag(e**2) if mode == 'independent' else 0.98 * np.outer(e, e) + 0.02 * np.diag(e**2)


def fit(points, without=(), priors=None, omega=0.832, mode='independent', logarithm=0.):
    """generalised least squares; logarithm: fixed coefficient of ln(w)/w"""
    priors = PRIORS if priors is None else priors
    names = [n for n in NAMES if n not in without and (n != 'cross' or 'cross' in priors)]
    if not any(p['small'] for p in points):
        names = [n for n in names if n != 's']
    betas, k = sorted({p['beta'] for p in points}), len(names)
    X, Y, W = [], [], []
    for p in points:
        w, sigma = np.array(p['w']), SIGMA[p['beta']][0]
        x, u = sigma / 0.01, 1 / w
        column = dict(lnC=1 + 0 * w, a1=u, a2=u * u, e1=x**(omega / 2) + 0 * w, e2=x**omega + 0 * w, d0=-3 * w * sigma, d1=-3 * w * sigma * x**(omega / 2), s=float(p['small']) + 0 * w, cross=u * x**(omega / 2))
        X.append(np.column_stack([column[n] for n in names] + [-3 * w * (b == p['beta']) for b in betas]))
        Y.append(np.array(p['ln_Ceff']) - logarithm * np.log(w) / w)
        W.append(np.linalg.inv(np.array(p['covariance'])))
    A = sum(x.T @ v @ x for x, v in zip(X, W))
    prior = np.zeros_like(A)
    for n in names:
        if n in priors:
            prior[names.index(n), names.index(n)] = 1 / priors[n]**2
    tension = np.zeros_like(A)
    tension[k:, k:] = np.linalg.inv(tension_covariance(betas, mode))
    cov = np.linalg.inv(A + prior + tension)
    q = cov @ sum(x.T @ v @ y for x, v, y in zip(X, W, Y))
    r = [y - x @ q for x, y in zip(X, Y)]
    chi2 = sum(v @ m @ v for v, m in zip(r, W)) + q @ (prior + tension) @ q
    part = lambda M: float(np.sqrt((cov @ M @ cov)[0, 0]))
    return dict(value=dict(zip(names, q)), error=dict(zip(names, np.sqrt(np.diag(cov)))), chi2=float(chi2), ndf=sum(map(len, Y)) - k + sum(n in priors for n in names),
                parts=(part(A), part(tension), part(prior)), cov=cov[:k, :k], names=names, omega=omega)


def error_budget(sets):
    """statistical error, error of the tensions, truncation, and the largest shift in each class of variations"""
    P = sets['standard']
    f = fit(P)
    c = f['value']['lnC']
    shift = lambda *fits: max(abs(g['value']['lnC'] - c) for g in fits)
    double = lambda n: fit(P, priors={**PRIORS, n: 2 * PRIORS[n]})
    classes = {
        'selection of bins': shift(*(fit(sets[k]) for k in ('tighter cuts', 'looser cuts', 'R/L < 0.28', '3 points', '8 points'))),
        'degree of the bulk polynomial': shift(fit(sets['degree 7']), fit(sets['degree 9'])),
        'correlated errors of the tensions': shift(fit(P, mode='correlated')),
        'exponent of the corrections': shift(fit(P, omega=0.80), fit(P, omega=0.86)),
        'width of the priors': shift(*map(double, ('a2', 'e2', 'd1'))),
        'correction to scaling of a1': shift(fit(P, priors={**PRIORS, 'cross': 1.5})),
        'first and second halves of the runs': HALVES,
    }
    stat, tension, truncation = f['parts']
    return f, stat, tension, truncation, classes, np.sqrt(stat**2 + tension**2 + truncation**2 + sum(v * v for v in classes.values()))


def continuum(f, w):
    """C(w) for Sigma -> 0 and its error (fit only)"""
    v = np.array([{'lnC': 1, 'a1': 1 / w, 'a2': 1 / w**2}.get(n, 0) for n in f['names']])
    y = v @ [f['value'][n] for n in f['names']]
    return np.exp(y), np.exp(y) * np.sqrt(v @ f['cov'] @ v)


def two_dimensions_fit():
    """counted/exact constant and a2 for the square lattice, where C = 2/pi^2 and the coefficient a1 = 15/16 + kappa pi of 1/w are known"""
    a1, A, b = 15 / 16 + NUMBERS['ising2d']['kappa'] * np.pi, np.zeros((2, 2)), np.zeros(2)
    for q in json.loads((DATA / 'droplet_count' / 'two_dimensions.json').read_text())['boxes']:
        w, W = np.array(q['w']), np.linalg.inv(q['covariance'])
        X = np.stack([1 + 0 * w, w**-2], 1)
        A, b = A + X.T @ W @ X, b + X.T @ W @ (np.array(q['ln_ratio']) - a1 / w)
    c, a2 = np.linalg.solve(A, b)
    return np.exp(c), a2, np.exp(c) * np.sqrt(np.linalg.inv(A)[0, 0])


def two_dimensions():
    c, _, e = two_dimensions_fit()
    return c, e


def three_fits(P):
    return fit(P), fit(P, ('a2',)), fit(P, ('a2', 'e2', 'd1'))


if __name__ == '__main__':
    file = Path(sys.argv[1]) if len(sys.argv) > 1 else DATA / 'droplet_count' / 'points.json'
    sets = json.loads(file.read_text())
    P = sets['standard']
    f, stat, tension, truncation, classes, total = error_budget(sets)
    print('%d boxes, %d points, chi^2 = %.1f for %d degrees of freedom' % (len(P), sum(len(p['w']) for p in P), f['chi2'], f['ndf']))
    print('ln C = %.4f: statistical %.3f, tensions %.3f, truncation of the expansions %.3f' % (f['value']['lnC'], stat, tension, truncation))
    for k, v in classes.items():
        print('   %-40s %.4f' % (k, v))
    C = np.exp(f['value']['lnC'])
    print('C = %.2f(%.2f)' % (C, C * total))
    print('three forms of the fit (data/numbers.toml: %s)' % NUMBERS['droplet_density']['fits'])
    for name, g in zip(('all terms', 'a2 = 0', 'a2 = e2 = d1 = 0'), three_fits(P)):
        v = g['value']
        print('   %-18s ln C = %.4f, a1 = %.4f, a2 = %.4f, chi^2 = %.1f/%d;  C(13) = %.2f(%.2f)' % (name, v['lnC'], v['a1'], v.get('a2', 0), g['chi2'], g['ndf'], *continuum(g, 13.)))
    print('continuum limit: ' + ',  '.join('w = %d: C(w) = %.1f(%.1f)' % (w, *(lambda y, e: (y, np.hypot(e, y * total * 0.5)))(*continuum(f, w))) for w in (25, 30, 40, 60)))
    g = fit(P, logarithm=NUMBERS['droplet_density']['log'])
    print('with -(1/3) ln(w)/w from the theory: ln C = %.3f(%.3f), a1 = %.1f(%.1f)' % (g['value']['lnC'], g['error']['lnC'], g['value']['a1'], g['error']['a1']))
    c, dc = two_dimensions()
    print('the same method in two dimensions: counted/exact constant = %.3f(%.0f)' % (c, 1e3 * dc))
