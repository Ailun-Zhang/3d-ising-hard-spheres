"""Coefficients of the closed formula (critical_droplets/equation_of_state.py) and its error against the numerical equation of state.

Reference: the solution of order 22 with the known exponents and the barrier a = 0.1002 (ratios_3d.py).  The ansatz

    m = zeta u^(-2 beta) [ A (1 + a1 u + a2 u^2) + C u^k + sum_i x_i u^(e_i) ],      k = 2 Delta - 1,   e = 3, 4, k + 1, k + 2,

is regular at coexistence (u -> 0) for these a1 and a2: M = B |t|^beta + C- |t|^(-gamma) h + ...  A and C are fixed by the amplitudes B and C- of the solution.  Two linear
conditions on the x_i give m(1) = 1 and the amplitude C+ above T_c.  The other two coefficients make the largest relative error as small as possible, the larger one of the error
of M and a tenth of the error of the susceptibility, for all real t and h.

    python calculations/equation_of_state/formula_fit.py            10 s: the coefficients, and the errors of the rounded formula
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets import equation_of_state as formula
from critical_droplets.equation_of_state import A1, A2, BETA, K, REGULAR, SINGULAR, THETA_C
from critical_droplets.solver.function import EquationOfState
from critical_droplets.solver.inputs import barrier
from critical_droplets.solver.linear_system import set_precision
from calculations.equation_of_state.ratios_3d import solve, system

EXPONENTS = (3, 4, K + 1, K + 2)
THETA = np.exp(np.linspace(-7, 6.5, 541))
ROOT = THETA_C + np.sqrt(THETA_C**2 + THETA**2)
U = 2 * THETA_C / ROOT
D_U = -U * THETA / (ROOT * (ROOT - THETA_C))                                       # du/dtheta


def susceptibility(m, slope):
    """proportional to dM/dh at fixed t"""
    return (1 - THETA**2) * slope + 2 * BETA * THETA * m


def column(f, df):
    """m and the susceptibility for the bracket f(u)"""
    m = THETA / ROOT * U**(-2 * BETA) * f(U)
    slope = m * (1 / THETA - THETA / (ROOT * (ROOT - THETA_C)) + (df(U) / f(U) - 2 * BETA / U) * D_U)
    return m, susceptibility(m, slope)


def power(e):
    return lambda u: u**e, lambda u: e * u**(e - 1)


def fit(E):
    """A, C, x_i for the solution E"""
    B, Cm, Cp = E.c**BETA, E.solution['Cm'], E.solution['Cp']                       # units c = 1
    A, C = B * (2 * THETA_C)**(2 * BETA), Cm * (2 * THETA_C)**(2 * BETA - K)
    regular = (lambda u: 1 + A1 * u + A2 * u**2, lambda u: A1 + 2 * A2 * u)
    known, unknown = [column(*regular), column(*power(K))], [column(*power(e)) for e in EXPONENTS]
    M, chi = E.m(THETA), susceptibility(E.m(THETA), E.slope(THETA))
    weight = np.concatenate([1 / M, 0.1 / chi])                                     # relative errors, those of chi with the weight 1/10
    X = np.stack([np.concatenate(c) for c in unknown], 1) * weight[:, None]
    y = np.repeat([1., 0.1], len(THETA)) - (A * np.concatenate(known[0]) + C * np.concatenate(known[1])) * weight
    root = THETA_C + np.sqrt(THETA_C**2 + 1)
    u1 = 2 * THETA_C / root                                                         # theta = 1
    at_1 = lambda f: u1**(-2 * BETA) / root * f(u1)
    conditions = np.array([[at_1(power(e)[0]) for e in EXPONENTS], np.ones(4)])
    values = np.array([1 - A * at_1(regular[0]) - C * at_1(power(K)[0]), 2 * THETA_C * Cp - A * (1 + A1 + A2) - C])
    w, best = np.ones(len(y)), (np.inf, None)
    for _ in range(400):                                                            # weighted least squares with the conditions; the weights grow where the error is large
        N = (X * w[:, None]**2).T @ X
        x = np.linalg.solve(np.block([[N, conditions.T], [conditions, np.zeros((2, 2))]]), np.concatenate([(X * w[:, None]**2).T @ y, values]))[:4]
        error = np.abs(X @ x - y)
        best = min(best, (error.max(), tuple(x)))
        w = w * np.sqrt(error + 1e-12)
        w /= w.max()
    x = best[1]
    return (A, x[0], x[1]), (C, x[2], x[3])


if __name__ == '__main__':
    set_precision(80)
    a = barrier()[0]
    S = system(22)
    E = EquationOfState(S, solve(S, a, 22))
    print('solution of order 22, a = %.4f: C+/C- = %.4f, c = %.5f' % (a, E.solution['U2'], E.c))
    first, second = fit(E)
    print('coefficients, fitted: %s | %s' % (' '.join('%.5f' % v for v in first), ' '.join('%.5f' % v for v in second)))
    print('   in the package:    %s | %s' % (' '.join('%.5f' % v for v in REGULAR), ' '.join('%.5f' % v for v in SINGULAR)))
    M = E.m(THETA)
    error = formula.m(THETA) / M - 1, susceptibility(formula.m(THETA), formula.slope(THETA)) / susceptibility(M, E.slope(THETA)) - 1
    print('largest relative error of the formula: M %.1e, chi %.1e' % tuple(np.abs(e).max() for e in error))
