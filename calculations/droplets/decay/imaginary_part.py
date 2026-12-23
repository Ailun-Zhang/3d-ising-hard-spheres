"""Number of critical droplets in the metastable state: the imaginary part of the equation of state against the direct simulation.

Equation of state.  In the metastable direction M is complex.  Its integral over the field gives the number of critical droplets per volume,

    n = 2 |Im F| = 2 |int_0^h Im M dh'| = A(w) w^(8/3) e^(-w)/(2R)^3.

The function is solved for the known exponents and the barrier a = 0.1002(3), with the leading law of the droplets and a free amplitude; no number of droplets is put in.

Simulation.  The same amplitude was measured in the simple cubic Ising model in a reversed field, at four temperatures and w = 10 ... 24 (calculations/droplets/count/small.py).  Here one
common factor kappa is fitted together with the corrections of the lattice,

    ln A_measured = ln kappa + ln A(w) + corrections.

    python calculations/droplets/decay/imaginary_part.py          30 s; writes build/decay/amplitude.csv and build/decay/measured.csv (corrections of the lattice removed)
"""
import csv
import sys
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicSpline

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets.solver.edge import follow
from critical_droplets.solver.function import EquationOfState
from critical_droplets.solver.gas import LN_C
from critical_droplets.solver.inputs import NUMBERS, barrier, output
from critical_droplets.solver.linear_system import set_precision
from calculations.droplets.count import small
from calculations.equation_of_state.ratios_3d import solve, system

W = np.array([9., 10., 11., 12., 13., 14.5, 16., 18., 20.])
ORDERS, DENSITIES = (18, 20, 22, 24), ('count, fit 1', 'count, fit 2', 'count, fit 3')


def amplitude(E, a, w=W):
    """A(w) on the metastable axis"""
    k, y = E.solution['Cm'] / E.solution['B'], (a / np.linspace(60, 8, 1500))**0.5  # y = chi |h|/M_0
    theta = follow(np.log(y / k) - 1j * np.pi, E.Delta)
    decay = np.abs((E.m(theta) * (theta**2 - 1)**-E.beta).imag) / E.solution['B']
    integral = np.append(0, np.cumsum((decay[1:] + decay[:-1]) / 2 * np.diff(y)))
    v = a / y**2
    return CubicSpline(y, 2 * integral / y * 6 * v / np.pi * v**(-8 / 3) * np.exp(v))((a / np.asarray(w, float))**0.5)        # M_0 |h| (2R)^3 = 6 w/pi


def computed():
    """A(w) for four orders and four laws of the droplets, and the change with the barrier"""
    set_precision(80)
    (a, da), S = barrier(), system(max(ORDERS))
    A = {'free amplitude, order %d' % J: amplitude(EquationOfState(S, solve(S, a, J)), a) for J in ORDERS}
    for f in DENSITIES:
        A['density: ' + f] = amplitude(EquationOfState(S, solve(S, a, 22, (np.exp(LN_C[f]), f))), a)
    return A, amplitude(EquationOfState(S, solve(S, a + da, 22)), a + da) - A['free amplitude, order 22']


def average(A, change):
    """mean without the lowest order, half the spread of all functions, and total error"""
    values = np.array(list(A.values()))
    spread = np.ptp(values, 0) / 2
    return values[1:].mean(0), spread, np.hypot(spread, change)


def logarithm(A):
    """ln A as a function of w; above w = 18 with the slope of the theory, -ln(w)/(3w) + a1/w"""
    s, a1 = CubicSpline(W[W <= 18], np.log(A[W <= 18])), NUMBERS['droplet_density']['a1'][0]
    theory = lambda w: -np.log(w) / (3 * w) + a1 / w
    return lambda w: np.where(w <= 18, s(np.clip(w, 9, 18)), s(18.) + theory(np.maximum(w, 18)) - theory(18.))


def between(points, lowest, highest):
    out = []
    for p in points:
        s = (p['w'] > lowest - 0.1) & (p['w'] < highest + 0.1)
        if s.any():
            out.append({**p, 'w': p['w'][s], 'y': p['y'][s], 'covariance': p['covariance'][np.ix_(s, s)]})
    return out


def compare(points, ln_A, **options):
    """kappa, its error, chi^2, number of points, and every point after the corrections of the lattice divided by A(w)"""
    small.FORMS['equation of state'] = (lambda w, t: t[0] + ln_A(w), [0.])
    g = small.fit(points, 'equation of state', **options)
    ratio, chi2 = [], 0.
    for p in points:
        r = p['y'] - ln_A(p['w']) - p['X'] @ g['q'][1:] - g['t'][0]
        chi2 += r @ p['W'] @ r
        ratio.append(np.exp(g['t'][0] + r))
    return np.exp(g['t'][0]), np.exp(g['t'][0]) * g['error'][0], chi2, sum(len(p['w']) for p in points), ratio


if __name__ == '__main__':
    A, change = computed()
    line = lambda name, v, form='%8.2f': print('   %-34s' % name + ''.join(form % x for x in v))
    print('amplitude A(w) from the equation of state')
    line('w', W, '%8g')
    for name, v in A.items():
        line(name, v)
    mean, spread, total = average(A, change)
    line('mean without order 18', mean)
    line('error: order, law of the droplets', spread)
    line('error: barrier', np.abs(change))
    line('total error', total)
    with open(output('decay/amplitude.csv'), 'w', newline='\n') as f:
        f.write('w,A,error\n' + ''.join('%g,%.4f,%.4f\n' % q for q in zip(W, mean, total)))
    N, ln_A = small.points(), logarithm(A['free amplitude, order 22'])
    print('measured number of droplets divided by the calculated one')
    kappa, error, chi2, n, _ = compare(between(N, 11, 18), ln_A)
    print('   w = 11 ... 18:       kappa = %.2f(%.0f)     chi^2 = %.1f for %d points' % (kappa, 100 * error, chi2, n))
    for lo, hi in ((10, 24), (12, 18), (12, 14.5), (14.5, 18)):
        print('   w = %-4g ... %-4g      kappa = %.2f(%.0f)' % (lo, hi, *(np.array(compare(between(N, lo, hi), ln_A)[:2]) * (1, 100))))
    for beta in sorted({p['beta'] for p in N}, reverse=True):
        print('   without %.6f:    kappa = %.2f(%.0f)' % (beta, *(np.array(compare([p for p in between(N, 11, 18) if p['beta'] != beta], ln_A)[:2]) * (1, 100))))
    for name, v in A.items():
        print('   %-34s kappa = %.2f' % (name, compare(between(N, 11, 18), logarithm(v))[0]))
    for name, options in (('form of the distribution, window', dict(lo=0.68)), ('polynomial of degree 4', dict(degree=4, lo=0.80, hi=1.22)), ('bound of the other clusters 0.4', dict(bound=0.4)), ('bound of the other clusters 0.65', dict(bound=0.65))):
        print('   %-34s kappa = %.2f' % (name, compare(between(small.points(**options), 11, 18), ln_A)[0]))
    points = between(N, 10, 18)
    ratios = compare(points, ln_A)[4]
    with open(output('decay/measured.csv'), 'w', newline='\n') as f:
        rows = csv.writer(f, lineterminator='\n')
        rows.writerow(['beta', 'set', 'w', 'measured/calculated', 'error'])
        for p, r in zip(points, ratios):
            rows.writerows([p['beta'], p['name'], '%g' % w, '%.4f' % x, '%.4f' % e] for w, x, e in zip(p['w'], r, np.sqrt(np.diag(p['covariance']))))
    print('single points at w = 11 ... 18: ratio between %.2f and %.2f' % (min(x for p, r in zip(points, ratios) for w, x in zip(p['w'], r) if w > 10.5), max(x for p, r in zip(points, ratios) for w, x in zip(p['w'], r) if w > 10.5)))
