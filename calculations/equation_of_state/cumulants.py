"""Higher cumulants of the magnetization near the critical point as functions of z = t h^(-1/Delta) at fixed field.

    kappa_n = d^(n-1) M/dh^(n-1) = h^(1/delta-n+1) f_n(z)

On a ray, t = c rho (1 - theta^2), h = rho^Delta H(theta), the derivative of rho^p g(theta) with respect to h at fixed t is
rho^(p-Delta) [(1-theta^2) g' + 2 p theta g]/[(1-theta^2) H' + 2 Delta theta H].  The Taylor coefficients of g follow from its values on a circle around theta.

The equation of state of this work is compared with the simulation (data/simulation/cumulants.json), with the parametric form used for the critical point of quantum
chromodynamics (beta = 0.326, delta = 4.80), and with the linear model (beta = 1/3, delta = 5).  Positions: extrema and zero in z.  The polynomial form with the present
exponents and three fitted coefficients reproduces the cumulants up to the sixth.

    python calculations/equation_of_state/cumulants.py          5 s; writes build/equation_of_state/cumulants.csv
    python calculations/equation_of_state/cumulants.py --fit    fits the three coefficients again (5 s)
"""
import csv
import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, least_squares, minimize_scalar

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.function import EquationOfState
from critical_droplets.solver.inputs import DATA, PAPER, barrier, output
from critical_droplets.solver.linear_system import set_precision
from calculations.equation_of_state.ratios_3d import solve, system


class Form:
    """M = rho^beta m(theta), h = rho^(beta delta) H(theta); coexistence at the zero theta0 of H or at theta -> infinity"""

    def __init__(self, beta, delta, m, H, theta0=None):
        self.beta, self.delta, self.gap, self.m, self.H = beta, delta, beta * delta, m, H
        self.a = 1 / (m(1.0) * H(1.0)**(-1 / delta))
        self.top = theta0 * (1 - 1e-13) if theta0 else 1e6
        limit = (self.a * m(theta0))**(1 / beta) / (theta0**2 - 1) if theta0 else (self.a * m(1e7) * 1e7**(-2 * beta))**(1 / beta)
        self.scale = limit

    def theta(self, z):
        f = lambda u: self.scale * (1 - np.exp(2 * u)) * self.H(np.exp(u))**(-1 / self.gap) - z
        return np.exp(brentq(f, np.log(1e-9), np.log(self.top), xtol=1e-14, rtol=1e-14))

    def f(self, z, orders=6, N=64, K=12):
        """f_1 ... f_orders at z"""
        x = self.theta(z)
        r, w = 0.35 * np.hypot(x, 0.6), np.exp(2j * np.pi * np.arange(N) / N)
        series = lambda F: (np.fft.fft(F(x + r * w)) / N)[:K].real / r**np.arange(K)
        product, derivative = lambda p, q: np.convolve(p, q)[:K], lambda c: np.append(c[1:] * np.arange(1, K), 0.)
        g, H = series(self.m), series(self.H)
        one, theta = np.array([1 - x * x, -2 * x, -1.]), np.array([x, 1.])
        bottom = product(one, derivative(H)) + 2 * self.gap * product(theta, H)
        p, out = self.beta, [g[0]]
        for _ in range(1, orders):
            top, q = product(one, derivative(g)) + 2 * p * product(theta, g), np.zeros(K)
            for k in range(K):
                q[k] = (top[k] - q[:k] @ bottom[k:0:-1]) / bottom[0]
            g, p = q, p - self.gap
            out.append(g[0])
        return self.a * np.array([v * self.H(x)**(n - 1 / self.delta) for n, v in enumerate(out)])


UPDATED = (-0.71728, 0.00956, 0.00142)                                             # coefficients of theta^3, theta^5, theta^7 for the present exponents


def polynomial(beta, delta, *h):
    """M = rho^beta theta, h = rho^(beta delta) (theta + h3 theta^3 + h5 theta^5 + ...)"""
    c = [1., *h]
    roots = np.roots(c[::-1])
    return Form(beta, delta, lambda u: u, lambda u: sum(a * u**(2 * k + 1) for k, a in enumerate(c)), np.sqrt(min(v.real for v in roots if abs(v.imag) < 1e-9 and v.real > 1)))


GRID = np.concatenate([np.linspace(-10, -1.5, 18), np.linspace(-1.4, 8, 95), np.linspace(9, 20, 12)])


def deviations(form, reference):
    """largest deviation of f_1 ... f_6 on lines of fixed field, in per cent of the maximum of |f_n|"""
    f, g = (np.array([F.f(z) for z in GRID]) for F in (form, reference))
    return 100 * np.abs(f - g).max(0) / np.abs(g).max(0)


def fit(reference):
    g = np.array([reference.f(z) for z in GRID])
    top = np.abs(g).max(0)
    residual = lambda c: ((np.array([polynomial(reference.beta, reference.delta, *c).f(z) for z in GRID]) - g) / top)[:, 1:].ravel()
    start = np.array(UPDATED)
    return least_squares(residual, start + 0.002, bounds=(start - 0.02, start + 0.02), x_scale=0.01, diff_step=1e-3).x


def forms():
    set_precision(70)
    S = system()
    E = EquationOfState(S, solve(S, barrier()[0]))
    return {'this work': Form(E.beta, E.Delta / E.beta, E.m, lambda u: u), 'standard form': polynomial(0.326, 4.80, -0.76201, 0.00804), 'linear model': polynomial(1 / 3, 5., -2 / 3)}


def positions(F):
    def extremum(n, a, b, sign):
        r = minimize_scalar(lambda z: sign * F.f(z)[n - 1], bounds=(a, b), method='bounded', options=dict(xatol=1e-9))
        return r.x, sign * r.fun
    zero = lambda n, a, b: brentq(lambda z: F.f(z)[n - 1], a, b)
    (z4, top), (z5, low), (_, top6), (_, low6) = extremum(4, .5, 2, -1), extremum(4, 3.6, 5.5, 1), extremum(6, .4, 1.4, -1), extremum(6, 1.9, 3.2, 1)
    return {'minimum of kappa_3': extremum(3, .8, 2.2, 1)[0], 'maximum of kappa_4': z4, 'zero of kappa_4': zero(4, 2.2, 3.9), 'minimum of kappa_4': z5, 'maximum/minimum of kappa_4': top / low,
            'first zero of kappa_6': zero(6, 1.4, 2.25), 'second zero of kappa_6': zero(6, 4, 6), 'maximum/minimum of kappa_6': top6 / low6}


if __name__ == '__main__':
    F, data = forms(), json.loads((DATA / 'simulation' / 'cumulants.json').read_text())
    this = F['this work']
    if '--fit' in sys.argv:
        sys.exit(print('coefficients of theta^3, theta^5, theta^7: %.5f, %.5f, %.5f' % tuple(fit(this))))
    P = {k: positions(v) for k, v in F.items()}
    print('%-28s %10s  %-18s %10s %10s' % ('position z', 'this work', 'simulation', 'standard', 'linear'))
    for k, v in P['this work'].items():
        s = '%.4f(%.4f)' % tuple(data['positions'][k]) if k in data['positions'] else ''
        print('%-28s %10.4f  %-18s %10.4f %10.4f' % (k, v, s, P['standard form'][k], P['linear model'][k]))
    for name, form in F.items():
        c = [sum(((q[a] - form.f(q['z'])[n]) / q['err_' + a])**2 for q in data['lines']) for a, n in (('f3', 2), ('f4', 3))]
        print('chi^2 of %d lines: kappa_3 %.0f, kappa_4 %.0f   (%s)' % (len(data['lines']), *c, name))
    print('largest deviation from this work on a line of fixed field, per cent of the maximum: kappa_2 ... kappa_6')
    for name, form in (('standard form', F['standard form']), ('three coefficients', polynomial(this.beta, this.delta, *UPDATED))):
        print('   %-20s ' % name + ' '.join('%6.3f' % v for v in deviations(form, this)[1:]))
    z = P['this work']
    print('t > 0: kappa_4 < 0 for |h|/t^Delta < %.4f, kappa_6 < 0 for %.4f < |h|/t^Delta < %.4f' % tuple(z[k]**-this.gap for k in ('zero of kappa_4', 'second zero of kappa_6', 'first zero of kappa_6')))
    r = PAPER['ratios']
    print('kappa_4 kappa_2/kappa_3^2: %.3f at coexistence, %.3f at t = 0' % (r['R4m'][0] / r['v3'][0]**2, (2 * this.delta - 1) / (this.delta - 1)))
    with open(output('equation_of_state/cumulants.csv'), 'w', newline='') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(['z'] + ['%s, f_%d' % (k, n) for k in F for n in (3, 4, 6)])
        for z in np.round(np.arange(-3, 8.01, 0.05), 2):
            w.writerow(['%g' % z] + ['%.6e' % v for form in F.values() for v in form.f(z)[[2, 3, 5]]])
