"""Attraction of two rough walls in the ordered phase of the three-dimensional Ising model.

Two flat walls of area L x L at the distance l attract each other by the exchange of one particle.  With capillary waves the potential is

    U(l) = -A_1 e^(-l/xi),     A_1 = 12 Sigma L^2 K_0 (L/4.164 xi)^(2 omega),     omega = 1/(4 pi Sigma xi^2),

xi: exponential correlation length.  12 Sigma L^2 is the mean-field amplitude.  Data (data/walls/amplitudes.csv): A_1 = 12 Sigma L^2 R in 17 periodic boxes at
three couplings, from slabs simulated with wall.c.  The tail of the magnetization profile of one wall, a_1 m e^(-d/xi) at the distance d, and the amplitude
B e^(-r/xi) of the correlations of slices in the ordered phase give A_1 = (a_1 m)^2 L^4/B.  In a finite box the exchanged particle lives in the field h* at
which both states are degenerate; kappa_ratio is 1/xi at h* divided by its value at h = 0.

    python calculations/droplets/walls/attraction.py
"""
import csv
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import quad

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets.solver.inputs import DATA


def torus_constant(Lx, Ly):
    """c in  <h^2> = [ln(cutoff sqrt(area)) + c]/(2 pi Sigma)  for the periods (Lx, -1), (0, Ly) of the lattice (Kronecker's limit formula)"""
    tau = complex(0, Ly) / complex(Lx, -1)
    q = np.exp(2j * np.pi * tau)
    eta = np.exp(1j * np.pi * tau / 12) * np.prod([1 - q**n for n in range(1, 60)])
    return np.euler_gamma - np.log(4 * np.pi) - np.log(np.sqrt(tau.imag) * abs(eta)**2)


def load(shift=0):
    """x = L/xi, s = Sigma L^2, 2 omega, ln R, its error and the capillary term N; shift: change of 1/xi in standard deviations"""
    rows = [{k: float(v) for k, v in r.items()} for r in csv.DictReader(open(DATA / 'walls' / 'amplitudes.csv'))]
    c = {k: np.array([r[k] for r in rows]) for k in rows[0]}
    kappa, area = c['kappa'] + shift * c['error_kappa'], c['Lx'] * c['Ly']
    x, s, two_omega = kappa * np.sqrt(area), c['Sigma'] * area, kappa**2 / (2 * np.pi * c['Sigma'])
    x0 = two_omega * (np.log(x) + [torus_constant(a, b) for a, b in zip(c['Lx'], c['Ly'])])
    N = x0 * (c['kappa_ratio']**2 - (1 + two_omega / 2) / s)                         # one loop; the second factor contains the logarithms of two loops
    return dict(beta=c['beta'], x=x, s=s, two_omega=two_omega, y=np.log(c['R']) + shift * c['dlnR_dkappa'], N=N, R=c['R'],
                e=np.hypot(c['statistical_error_R'] / c['R'], c['relative_form_error']))


def fit(smallest, free_power=False):
    """ln R = ln K_0 + N [+ (p/2 omega - 1) N]; one nuisance parameter per coupling for the error of xi"""
    a, b = load(), load(1)
    s = a['x'] > smallest
    shift = (b['y'] - b['N']) - (a['y'] - a['N'])
    X = [np.ones(s.sum())] + ([a['N'][s] / a['two_omega'][s]] if free_power else [])
    n = len(X)
    X += [-shift[s] * (a['beta'][s] == v) for v in np.unique(a['beta'][s])]
    X = np.array(X).T / a['e'][s, None]
    prior = np.diag([0.] * n + [1.] * (X.shape[1] - n))
    y = (a['y'] - a['N'])[s] / a['e'][s]
    cov = np.linalg.inv(X.T @ X + prior)
    p = cov @ X.T @ y
    r = y - X @ p
    return p[:n], np.sqrt(np.diag(cov))[:n], r @ r + p @ prior @ p, s.sum() - n


def one_loop():
    """ln K_0 = c omega in phi^4 theory: 4 Int k dk [r(k) - theta(k < 1)/(2 k^2)], r(k) from the kink with transverse momentum k"""
    def r(k):
        q = 2 * np.sqrt(1 + k * k)
        return (-1.5 / q - 1.5 / (q * (q * q - 1)) + 3 / (k * k * q * (q * q - 1)) + 3 / (q * (q * q - 1)**2) - .25 * (np.log((q - 1) / (q + 1)) + np.log(4 * k * k / (q + 2)**2)))
    return 4 * (quad(lambda k: k * (r(k) - .5 / k**2), 1e-6, 1, limit=400)[0] + quad(lambda k: k * r(k), 1, 60, limit=400)[0] + quad(lambda k: k * r(k), 60, 3000, limit=400)[0])


if __name__ == '__main__':
    a = load()
    print('  beta     L/xi   A_1/(Sigma L^2)   mean field   with K_0 = 0.64')
    for i in range(len(a['x'])):
        print('%.6f %6.2f   %6.1f(%.1f)          12           %6.1f' % (a['beta'][i], a['x'][i], 12 * a['R'][i], 12 * a['R'][i] * a['e'][i], 12 * 0.64 * np.exp(a['N'][i])))
    for smallest in (10, 12):
        p, e, c2, n = fit(smallest)
        print('L > %d xi: ln K_0 = %.3f(%.0f), K_0 = %.2f;  chi^2 = %.1f for %d degrees of freedom' % (smallest, p[0], 1e3 * e[0], np.exp(p[0]), c2, n))
    p, e, c2, n = fit(10, True)
    print('power of L left free: 2 omega %+.3f(%.0f);  chi^2 = %.1f for %d degrees of freedom' % (p[1], 1e3 * e[1], c2, n))
    print('one loop: ln K_0 = %.4f omega, K_0 = %.2f at omega = 0.73' % (one_loop(), np.exp(0.733 * one_loop())))
