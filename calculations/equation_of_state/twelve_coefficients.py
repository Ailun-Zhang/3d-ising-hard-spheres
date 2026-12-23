"""Two dimensions: which singular points of the equation of state are closest to the critical temperature at a given field?

At a real field h > 0 the free energy is a power series in t,  F = |h|^(16/15) sum_n P_n z^n,  z = t |h|^(-8/15),  up to an elementary term.  Twelve coefficients are known (V. V. Mangazeev, M. Yu. Dudalev,
V. V. Bazhanov, M. T. Batchelor, Phys. Rev. E 81, 060103 (2010), Table I).  If the closest singular points are z_e and its complex conjugate, with the exponents 1 + sigma = 5/6 and 2 (1 + sigma) = 5/3 of the
Yang-Lee edge, then for large n

    P_n = 2 Re{[A c_n(5/6) + B c_n(5/3)] z_e^(-n)},        c_n(p): coefficient of x^n in (1 - x)^p.

The last six coefficients determine A, B, and z_e.  The Yang-Lee edge lies at |z_e| = 2.4293 in the direction pi/(2 Delta) = 48 degrees.

    python calculations/equation_of_state/twelve_coefficients.py          1 s
"""
import numpy as np
from scipy.optimize import least_squares
from scipy.special import binom

# coefficients for t in the direction of the ordered phase; the sign of the odd ones changes with the sign of t
P = np.array([-1.197733383797993, -0.3188101248906, 0.1108861966832, 0.01642689465, -2.6399783e-4, -5.140526e-4, 2.08866e-4, -4.481969e-5, 3.194e-7, 4.313e-6, -1.987e-6, 4.32e-7]) * (-1.)**np.arange(12)


def closest(first, powers=(5 / 6, 5 / 3)):
    """modulus and direction of z_e from the coefficients n = first ... 11"""
    n = np.arange(first, 12)

    def residual(v):
        z = 2.43 / v[0] * np.exp(-1j * v[1])
        columns = [part(2 * binom(p, n) * (-1.)**n * z**n) for p in powers for part in (np.real, lambda q: -np.imag(q))]
        A, y = np.stack(columns, 1), P[n] * 2.43**n
        return (A @ np.linalg.lstsq(A, y, rcond=None)[0] - y) * 1e3
    v = least_squares(residual, (2.4, 0.84), x_scale=0.01, xtol=1e-14, ftol=1e-14, gtol=1e-14).x
    return v[0], np.degrees(v[1])


if __name__ == '__main__':
    print('closest singular points from the coefficients n = 6 ... 11: |z| = %.3f, %.2f degrees' % closest(6))
    print('                              n = 5 ... 11: |z| = %.3f, %.2f degrees' % closest(5))
    print('                 one power,   n = 8 ... 11: |z| = %.3f, %.2f degrees' % closest(8, (5 / 6,)))
    print('Yang-Lee edge: |z| = 2.429, 48 degrees')
