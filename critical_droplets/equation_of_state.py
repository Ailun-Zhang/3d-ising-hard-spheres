#!/usr/bin/env python3
"""Equation of state of the three-dimensional Ising class: magnetization and susceptibility at every temperature and field near the critical point.

    >>> from critical_droplets import magnetization, susceptibility
    >>> magnetization(t=-0.5, h=0.02)
    0.8130854...

Units.  t is the reduced temperature, t < 0 in the ordered phase, and h the field.  The scales are fixed by

    M(t, h -> 0+) = (-t)^beta  for t < 0,          M(0, h) = h^(1/delta).

A magnet, a fluid, or a mixture brings two constants of its own: if M = B (-t)^beta at coexistence and h = D M^delta at the critical temperature, then

    M = magnetization(B**(1/BETA)*t, h/D),         dM/dh = susceptibility(B**(1/BETA)*t, h/D)/D.

Range.  All real t and h in the critical region.   Error.  1e-5 of M and 1e-4 of dM/dh, the same for all t and h.

The formula, with the exponents beta and Delta = beta delta of the conformal bootstrap:

    t = c rho (1 - theta^2),     h = rho^Delta theta,     M = rho^beta m(theta),     0 <= theta < infinity,

    m = zeta u^(-2 beta) [ 1.33820 (1 + a1 u + a2 u^2) - 0.17361 u^3 - 0.12787 u^4 + u^(2 Delta - 1) (0.15923 + 0.19511 u + 0.11180 u^2) ],

    zeta = theta/[theta_c + (theta_c^2 + theta^2)^(1/2)],     u = 1 - zeta^2,     theta_c = (2 Delta - 1)^(-1/2),     c = 1.29809,
    a1 = (1 - 2 beta)/2,     a2 = [(1 - 2 beta)(3 - 2 beta) - 2 beta (2 Delta - 1)]/8.

theta = 0 is zero field above T_c, theta = 1 the critical isotherm, theta -> infinity coexistence.  a1 and a2 keep dM/dh finite at coexistence.

This file needs NumPy only and works alone: copy it into your project.

    python equation_of_state.py                 a table of the scaling function and three universal ratios
    python equation_of_state.py -0.5 0.02       M and dM/dh at one point t, h
"""
import sys

import numpy as np

BETA, GAP = 0.326418701, 1.563494194                                               # exponents beta and Delta (gap exponent)
GAMMA, DELTA = GAP - BETA, GAP / BETA                                              # exponents gamma and delta
SCALE = 1.29809                                                                    # the constant c
REGULAR, SINGULAR = (1.33820, -0.17361, -0.12787), (0.15923, 0.19511, 0.11180)     # the six coefficients
K = 2 * GAP - 1
THETA_C = K**-0.5
A1, A2 = (1 - 2 * BETA) / 2, ((1 - 2 * BETA) * (3 - 2 * BETA) - 2 * BETA * K) / 8


def magnetization(t, h):
    """Order parameter M(t, h) of the three-dimensional Ising class.

    t, h    numbers or arrays: reduced temperature (t < 0: ordered phase) and field, in the units M(t < 0, h -> 0+) = (-t)^beta and M(0, h) = h^(1/delta)
    returns M; M(t, -h) = -M(t, h), and at h = 0 the limit h -> 0+

    Relative error 1e-5 for all real t and h.
    """
    t, h = np.broadcast_arrays(np.asarray(t, float), np.asarray(h, float))
    theta, rho = coordinates(t, np.where(h == 0, 1., np.abs(h)))
    out = np.where(h == 0, np.maximum(-t, 0)**BETA, np.where(h < 0, -1, 1) * rho**BETA * m(theta))
    return out if out.ndim else float(out)


def susceptibility(t, h):
    """Susceptibility dM/dh at fixed temperature, in the units of magnetization(t, h).

    At h = 0 the limit h -> 0+: C+ t^(-gamma) for t > 0 and C- (-t)^(-gamma) for t < 0.  Relative error 1e-4 for all real t and h.
    """
    t, h = np.broadcast_arrays(np.asarray(t, float), np.asarray(h, float))
    theta, rho = coordinates(t, np.where(h == 0, 1., np.abs(h)))
    out = rho**-GAMMA * ((1 - theta**2) * slope(theta) + 2 * BETA * theta * m(theta)) / (1 + K * theta**2)
    if np.any(h == 0):
        B, above, below = amplitudes()
        above, below = above * SCALE**GAMMA, below * SCALE**GAMMA
        with np.errstate(divide='ignore'):
            out = np.where(h == 0, np.where(t > 0, above, below) * np.abs(t)**-GAMMA, out)
    return out if out.ndim else float(out)


# ------------------------------------------------------------------------------------------------------------------ the formula
def _bracket(u):
    a, b = REGULAR, SINGULAR
    return a[0] * (1 + A1 * u + A2 * u**2) + a[1] * u**3 + a[2] * u**4 + u**K * (b[0] + b[1] * u + b[2] * u**2)


def _slope_of_bracket(u):
    a, b = REGULAR, SINGULAR
    return a[0] * (A1 + 2 * A2 * u) + 3 * a[1] * u**2 + 4 * a[2] * u**3 + u**(K - 1) * (K * b[0] + (K + 1) * b[1] * u + (K + 2) * b[2] * u**2)


def m(theta):
    """for real theta, and for complex theta off the cuts, which start at +- i theta_c on the imaginary axis"""
    root = THETA_C + np.sqrt(THETA_C**2 + theta**2)
    u = 2 * THETA_C / root
    return theta / root * u**(-2 * BETA) * _bracket(u)


def slope(theta):
    """dm/dtheta, from theta = 2 theta_c zeta/u"""
    root = THETA_C + np.sqrt(THETA_C**2 + theta**2)
    u, w = 2 * THETA_C / root, (theta / root)**2                                    # w = zeta^2
    return u**(2 - 2 * BETA) / (2 * THETA_C * (1 + w)) * ((1 + 4 * BETA * w / u) * _bracket(u) - 2 * w * _slope_of_bracket(u))


def coordinates(t, h):
    """theta and rho for h > 0, by bisection in ln(theta)"""
    z = t / (SCALE * h**(1 / GAP))                                                  # = (1 - theta^2) theta^(-1/Delta), decreasing in theta
    size = np.log(1 + np.abs(z))
    lo, hi = -GAP * size - 5, size / (2 - 1 / GAP) + 5
    for _ in range(60):
        mid = (lo + hi) / 2
        up = (1 - np.exp(2 * mid)) * np.exp(-mid / GAP) > z
        lo, hi = np.where(up, mid, lo), np.where(up, hi, mid)
    theta = np.exp((lo + hi) / 2)
    return theta, np.where(theta > 2, t / (SCALE * (1 - np.maximum(theta, 2)**2)), (h / theta)**(1 / GAP))


def amplitudes():
    """B, C+, C- in the units t = rho (1 - theta^2), h = rho^Delta theta:  M = B (-t)^beta and dM/dh = C+- |t|^(-gamma) at h = 0"""
    return REGULAR[0] * (2 * THETA_C)**(-2 * BETA), _bracket(1.) / (2 * THETA_C), SINGULAR[0] * (2 * THETA_C)**(K - 2 * BETA)


if __name__ == '__main__':
    if len(sys.argv) == 3:
        t, h = float(sys.argv[1]), float(sys.argv[2])
        print('t = %g, h = %g:   M = %.6f   dM/dh = %.6f' % (t, h, magnetization(t, h), susceptibility(t, h)))
        sys.exit()
    print('  z = t/h^(1/Delta)    M/h^(1/delta)')
    for z in (-10, -5, -2, -1, -0.5, 0, 0.5, 1, 2, 3, 5, 10):
        print('%12.2f %19.6f' % (z, magnetization(z, 1.)))
    B, Cp, Cm = amplitudes()
    z = np.linspace(1.9, 2.05, 151)
    print('C+/C- = %.4f,  C+ B^(delta-1)/B_c^delta = %.5f,  maximum of chi(t)/chi(0) at fixed field = %.4f' % (Cp / Cm, Cp * B**(DELTA - 1), susceptibility(z, 1.).max() / susceptibility(0., 1.)))
