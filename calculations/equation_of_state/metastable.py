"""The metastable branch and the Yang-Lee edge of the equation of state in three dimensions.

In the metastable direction, t < 0 and h < 0, the magnetization M = |t|^beta f_-(x) is complex.  With y = C- |h|/(B |t|^Delta) the field in its natural unit, the table gives
Im M/M_0.  The edge lies at h = i x_e t^Delta for t > 0, and at the same distance |y_e| behind the metastable direction for t < 0.

The polynomial forms in use have a real metastable branch, which ends at a spinodal, dh/dM = 0.

    python calculations/equation_of_state/metastable.py          5 s
"""
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.function import EquationOfState
from critical_droplets.solver.inputs import NUMBERS, barrier
from critical_droplets.solver.linear_system import set_precision
from calculations.equation_of_state.comparison import earlier_forms
from calculations.equation_of_state.ratios_3d import solve, system


def branch(E, y):
    """f_-(x e^(i pi))/B at the fields y; theta is continued from h > 0 at fixed |h| (units c = m(1) = 1)"""
    x, D, b = np.asarray(y, float) * E.solution['B'] / E.solution['Cm'], E.Delta, E.beta
    theta = E.theta(-x**(-1 / D) * E.c).astype(complex)
    for a in np.linspace(0, 1, 41)[1:]:
        for _ in range(8):
            f = np.log(theta) - D * np.log(theta**2 - 1) - np.log(x) - 1j * np.pi * a
            theta = theta - f / (1 / theta - 2 * D * theta / (theta**2 - 1))
    return E.m(theta) * (theta**2 - 1)**-b / E.solution['B']


def spinodal(form):
    """field y at which dh/dM = 0 on the continuation through h = 0"""
    t0, gap = form.edge, form.gap
    slope = lambda q: (form.h(q + 1e-6) - form.h(q - 1e-6)) / 2e-6
    end = brentq(lambda q: (1 - q * q) * slope(q) + 2 * gap * q * form.h(q), t0 * (1 + 1e-9), 3 * t0)                    # M grows with theta, |h| has its maximum
    M = lambda q: q * (q * q - 1)**-form.beta
    x = lambda q: form.h(q) * (q * q - 1)**-gap
    chi = (M(t0 * (1 + 1e-5)) - M(t0 * (1 - 1e-5))) / (x(t0 * (1 + 1e-5)) - x(t0 * (1 - 1e-5)))
    return -x(end) * chi / M(t0)


if __name__ == '__main__':
    set_precision(70)
    S, y = system(), (0.05, 0.08, 0.09, 0.10, 0.15)
    print('Im M/M_0 in the metastable direction at y = ' + ', '.join('%.2f' % v for v in y))
    for J in (18, 20):
        E = EquationOfState(S, solve(S, barrier()[0], J))
        print('   order %d:  ' % J + '  '.join('%.4f' % v.imag for v in branch(E, y)))
    Xc, s = float(S.g.Xc), E.solution
    print('edge: C+ x_e/B = %.4f, |y_e| = C- x_e/B = %.4f, %.1f degrees behind the metastable direction;  |z_e| = %.3f, x_e = %.4f in the units B = D_c = 1' % (
        s['Cp'] * Xc / s['B'], s['Cm'] * Xc / s['B'], 180 * (NUMBERS['ising3d']['Delta'] - 1.5), E.edge_position(), E.edge_position()**-E.Delta))
    print('spinodal of the earlier forms: ' + ', '.join('%s y = %.3f' % (k, spinodal(v)) for k, v in earlier_forms().items()))
    k = lambda z: E.f(np.array([z]))[0]
    peak, z = E.susceptibility_maximum()
    print('maximum of chi at fixed field: chi_max/chi_c = %.4f at z = %.4f, where M/M(T_c) = %.3f' % (peak, z, k(z)))
