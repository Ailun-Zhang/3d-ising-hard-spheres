"""Free energy of the two-dimensional Ising field theory at every complex field, from published expansion coefficients.

Units: mass m = 1 of a wall at zero field, T < T_c.  With xi = h/m^(15/8) and eta = xi^(-8/15) the free energy per area is

    F(xi) = xi^(16/15) sum_k Phi_k eta^k + (2/15 pi) ln xi,        |arg xi| < 11 pi/8.

For arg xi = 0 this is the stable phase, the true vacuum.  For arg xi = +-pi it is the metastable phase, the false vacuum: the energy difference of the two is eps = Re F(-xi) - F(xi),
and the decay rate is 2 |Im F(-xi)|.  For small fields eps = 2 M_0 xi = lambda.

Phi_0 ... Phi_11:  V. V. Mangazeev, M. Yu. Dudalev, V. V. Bazhanov, M. T. Batchelor, Phys. Rev. E 81, 060103 (2010).  The series converges for |xi| > XI, where XI is the field of the
Yang-Lee edge:  V. V. Mangazeev, B. Hagan, V. V. Bazhanov, Phys. Rev. E 108, 064136 (2023).  On the circle of convergence lie two edges, eta_e = XI^(-8/15) exp(+-11 pi i/15), where F has
terms (1 - eta/eta_e)^e with e = 5/6, 5/3, 11/6, 5/2, 8/3.  Their phases are known, because the free energy above T_c is real for imaginary fields up to the edge.  Their real
amplitudes follow from the last coefficients.  With these terms the series is summed on the circle and, away from the edges, somewhat inside.

    python calculations/bubbles_and_mesons/field_theory/scaling_function.py            1 s: comparison with the expansion for small fields and with the function of calculations/equation_of_state/function_2d.py
"""
import sys
from functools import lru_cache
from math import pi
from pathlib import Path

import numpy as np
from scipy.special import gamma, gammaln, gammasgn

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))

PHI = np.array([-1.1977333837979934, -0.31881012489061, 0.1108861966832, 0.01642689465, -2.6399783e-4, -5.140526e-4, 2.08866e-4, -4.481969e-5, 3.194e-7, 4.313e-6, -1.987e-6, 4.32e-7])
SMALL_FIELD = (-1.357838341706595, -0.0489532897203, 0.0388639290, -0.068362121, 0.18388371, -0.6591714)                 # F = sum_n G_n xi^n for small fields, same authors
M0, XI = -SMALL_FIELD[0], 0.18935060551
ETA = XI ** (-8 / 15) * np.exp(11j * pi / 15)
POWERS, K = ((5 / 6, 5 / 6), (5 / 3, 5 / 3), (11 / 6, 5 / 6), (5 / 2, 5 / 2), (8 / 3, 5 / 3)), np.arange(12)                 # exponent, and the one of its family, which gives the phase


def coefficient(k, e):
    """of z^k in (1 - z)^e"""
    k = np.asarray(k, float)
    return gammasgn(k - e) * np.exp(gammaln(k - e) - gammaln(k + 1)) / gamma(-e)


@lru_cache
def amplitudes(first=5):
    """amplitudes of the singular terms, from Phi_first ... Phi_11 and the reality of F at the edge above T_c, Im F = -1/4"""
    phases, k = [np.exp(1j * pi * (22 / 15 + family)) for _, family in POWERS], np.arange(first, 12)
    M = np.stack([2 * (p * coefficient(k, e) * (abs(ETA) / ETA) ** k).real for p, (e, _) in zip(phases, POWERS)], 1)
    scale = np.abs(coefficient(k, POWERS[-1][0]))                                   # size of the first term that is left out
    logarithm = np.log(XI) - 11j * pi / 8                                           # ln xi at the edge
    front, head, row = np.exp(16 / 15 * logarithm), np.sum(PHI * ETA**K), []
    for p, (e, _) in zip(phases, POWERS):
        c, q = coefficient(K, e), ETA / np.conj(ETA)
        row.append((front * (-p * c.sum() + np.conj(p) * ((1 - q) ** e - np.sum(c * q**K)))).imag)
    M = np.vstack([M / scale[:, None], np.array(row) / (0.1 * scale[-1] * XI ** (16 / 15))])
    y = np.append(PHI[k] * abs(ETA) ** k / scale, (-0.25 - (front * head + 2 / (15 * pi) * logarithm).imag) / (0.1 * scale[-1] * XI ** (16 / 15)))
    return np.linalg.lstsq(M, y, rcond=None)[0] * np.array(phases)


def free_energy(xi, turn=0.0, first=5):
    """F at |xi| exp(i turn); turn in radians, up to 11 pi/8 in both directions"""
    x = np.log(np.asarray(xi, float)) + 1j * np.asarray(turn, float)
    eta = np.exp(-8 / 15 * x)
    total = sum(PHI[k] * eta**k for k in K)
    for a, (e, _) in zip(amplitudes(first), POWERS):
        c = coefficient(K, e)
        for edge, b in ((ETA, a), (np.conj(ETA), np.conj(a))):
            total = total + b * ((1 - eta / edge) ** e - sum(c[k] * (eta / edge) ** k for k in K))
    return np.exp(16 / 15 * x) * total + 2 / (15 * pi) * x


def vacua(lam, **options):
    """energy difference of the two vacua and decay rate at the real field lambda = 2 M_0 xi"""
    xi = np.asarray(lam, float) / (2 * M0)
    true, false = free_energy(xi, **options).real, free_energy(xi, pi, **options)
    return false.real - true, 2 * np.abs(false.imag)


if __name__ == '__main__':
    print('edge above T_c: Im F = %.7f, exact -1/4;  ' % free_energy(XI, -11 * pi / 8 * (1 - 1e-15)).imag, end='')
    print('change of eps and of the rate at lambda = 0.6, 0.7, 1.2, if one coefficient less is used for the amplitudes: %s' % ', '.join('%.0e, %.0e' % tuple(abs(a - b) for a, b in zip(vacua(x), vacua(x, first=6))) for x in (0.6, 0.7, 1.2)))
    print('\nlambda    energy difference       series to h^5    decay rate')
    for lam in (0.6, 0.7, 0.9, 1.2):
        eps, rate = vacua(lam)
        print(' %.2f     %.6f                %.6f         %.6e' % (lam, eps, 2 * sum(-g * (lam / 2 / M0) ** n for n, g in ((1, SMALL_FIELD[0]), (3, SMALL_FIELD[2]), (5, SMALL_FIELD[4]))), rate))
    from calculations.equation_of_state.function_2d import DELTA, Reference, theta_of
    reference, worst = Reference(), 0
    for xi in (0.2, 0.3, 0.5, 1.0, 3.0):                                            # magnetization M = -dF/dh of the stable phase below T_c
        theta = theta_of(-xi ** (-1 / DELTA), reference.c)
        M, step = reference.m(theta) * (reference.c * (theta**2 - 1)) ** -0.125, 1e-4 * xi
        worst = max(worst, abs(-(free_energy(xi + step) - free_energy(xi - step)).real / (2 * step) / M - 1))
    print('\nmagnetization against the representation as an integral over the cut, xi = 0.2 ... 3: largest relative difference %.0e' % worst)
