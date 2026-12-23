"""The equation of state in two dimensions against the known function of the Ising field theory.

Reference: data/equation_of_state/reference_2d.json.  Exponents 1/8 and 15/8 and the interface tension are exact, the density of critical droplets is known.

(a) The solution of order J with the leading droplet law, and with the gas of droplets with fluctuating walls: largest error of M over all real t and h.
(b) Sum rule: the decay D(x) of the metastable state alone gives the spontaneous magnetization,  B = (1/pi) int [a_0 sin(pi/delta) x^(1/delta) - D(x)] dx/x.
(c) Formula with five coefficients:  m = zeta (1-w)^(-1/4) [A(w) - (1+w)^(-2/3) B(w)],  w = zeta^2,  zeta = theta/[theta_c + (theta_c^2 + theta^2)^(1/2)].

    python calculations/equation_of_state/function_2d.py          20 s
"""
import json
import sys
from pathlib import Path

import numpy as np
from mpmath import mpf

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.gas import Gas2D, single_droplets
from critical_droplets.solver.inputs import DATA, NUMBERS
from critical_droplets.solver.linear_system import Geometry, System, set_precision

BETA, DELTA = 1 / 8, 15 / 8
THETA_C, B_EXACT = (2 * DELTA - 1)**-0.5, 1.357838341706595
CHI = 2 * 0.0489532897203                                                          # susceptibility at coexistence for Sigma = |t| = 1, arXiv:1002.4234


class Reference:
    def __init__(self):
        d = json.loads((DATA / 'equation_of_state' / 'reference_2d.json').read_text())
        self.c, self.s2 = float(d['c']), np.array([x * x for x in d['s']])
        self.r = np.array([x * y for x, y in zip(d['w'], d['r'])])
        self.nodes = np.array(d['s']), np.array(d['r'])

    def density(self):
        """s and r(s) on the cut"""
        return self.nodes

    def m(self, theta):
        theta = np.asarray(theta)
        return 2 * theta / np.pi * (self.r / (self.s2 + theta[..., None]**2)).sum(-1)


def theta_of(z, c):
    """solves z = c (1 - theta^2) theta^(-1/Delta)"""
    z = np.asarray(z, float)
    lo, hi = np.full(z.shape, -60.), np.full(z.shape, 60.)
    for _ in range(200):
        mid = (lo + hi) / 2
        up = c * (1 - np.exp(2 * mid)) * np.exp(-mid / DELTA) > z
        lo, hi = np.where(up, mid, lo), np.where(up, hi, mid)
    return np.exp((lo + hi) / 2)


def largest_error(m, c, units=1.):
    """of M(t, h) relative to the reference; units: M -> M/units, z = t h^(-1/Delta) in the units of the reference"""
    ref, u = Reference(), 10.**np.linspace(-3, 4, 281)
    z = c * (1 - u * u) * u**(-1 / DELTA)
    v = theta_of(z, ref.c)
    return np.abs(m(u) * u**(-BETA / DELTA) * units / (ref.m(v) * v**(-BETA / DELTA)) - 1).max()


def solution(S, J, free=False):
    """m(theta) of order J; c follows from the spontaneous magnetization, the unit of M from the critical isotherm"""
    r = S.solve(J, free=free)
    s2, w = (np.array([complex(v) for v in q]) for q in S.measure(r))
    unit = float(Reference().m(np.array(1.)))
    return lambda u: (2 * u / np.pi * (w / (s2 + u[..., None]**2)).sum(-1)).real, (r['B'] * unit / B_EXACT)**(1 / BETA), unit


def formula(theta):
    zeta = theta / (THETA_C + np.sqrt(THETA_C**2 + theta**2))
    w = zeta**2
    return zeta * (1 - w)**-0.25 * (16.521802 + 3.636899 * w - 0.382362 * w * w - (13.924188 + 15.121428 * w) * (1 + w)**(-2 / 3))


def decay(x):
    """D(x) = Im f_-(x e^(i pi)), f_- = M/|t|^beta for t < 0: theta is continued from h > 0 to the metastable axis at fixed |h|"""
    ref = Reference()
    theta = theta_of(-x**(-1 / DELTA), ref.c).astype(complex)
    for a in np.linspace(0, 1, 41)[1:]:
        for _ in range(8):                                                          # Newton iteration for ln h = ln theta - Delta ln[c (theta^2 - 1)]
            f = np.log(theta) - DELTA * np.log(ref.c * (theta**2 - 1)) - np.log(x) - 1j * np.pi * a
            theta = theta - f / (1 / theta - 2 * DELTA * theta / (theta**2 - 1))
    return (ref.m(theta) * (ref.c * (theta**2 - 1))**-BETA).imag


def sum_rule():
    power = float(Reference().m(np.array(1.))) * np.sin(np.pi / 15)                 # a_0 sin(pi/delta)
    edges = np.linspace(np.log(0.01), np.log(1e8), 61)
    x, w = np.polynomial.legendre.leggauss(12)
    u = (edges[:-1, None] + edges[1:, None]) / 2 + (edges[1] - edges[0]) / 2 * x[None]
    value = (w * (power * np.exp(u / 15) - decay(np.exp(u.ravel())).reshape(u.shape))).sum() * (edges[1] - edges[0]) / 2
    low = 15 * power * np.exp(edges[0] / 15)                                        # x < 0.01: D is negligible
    rest = power * np.exp(edges[-1] / 15) - decay(np.exp(edges[-1:]))[0]            # large x: the difference falls as x^((beta-1)/Delta)
    return (low + value + rest * DELTA / (1 - BETA)) / np.pi


if __name__ == '__main__':
    set_precision(80)
    S = System(mpf(1) / 8, Geometry(mpf(15) / 8 + mpf('1e-20'), panels=5, S1=9), (-mpf(1) / 6, mpf(2) / 3), order_max=24)
    A = NUMBERS['ising2d']['barrier']
    for name, F, free, orders in (('leading law of one droplet, amplitude fitted', single_droplets(A, 2), True, (13, 14, 15, 16, 17)), ('gas of droplets with fluctuating walls', Gas2D().bind(), False, (13, 14, 15, 16, 17, 18))):
        S.set_droplets(F)
        print('%s: largest relative error of M at order ' % name + ', '.join('%d: %.0e' % (J, largest_error(*solution(S, J, free))) for J in orders))
    print('barrier in natural units: w = a_2/y, a_2 = pi Sigma^2 chi/(2 M_0^2) = %.5f' % (np.pi * CHI / (2 * B_EXACT**2)))
    print('sum rule: B = %.7f, exact %.7f' % (sum_rule(), B_EXACT))
    print('formula with five coefficients: largest relative error of M %.0e' % largest_error(formula, 1.360315))
