"""From a droplet with given coupling and field to a droplet with given interface tension and barrier, to three loops.

The graphs belong to a coupling, a = 3 hbar/(8 pi), and to a field, e = 3 eta, which is 2/R for a large radius R.  The weight of a droplet in the magnet contains instead s = Sigma xi^2 and the barrier w.  With

    Sigma = (2/3 hbar) T(a),   T = 1 + T1 a + T2 a^2 + T3 a^3         interface tension,
    M_0 = 1 + a + M2 a^2 + M3 a^3                                     magnetization,
    1/xi^2 = B(a) = 1 + B1 a + B2 a^2 + B3 a^3                        second-moment correlation length,

    4 pi s = T(a)/[a B(a)],        e^2 = x T^2/(xi^2 M_0^2) = x T^2 B/M_0^2,        x = 16 pi s/(3 w).

Let h = S/(32 pi/9) be the energy of the droplet, L = ln|det'|, and X_2, X_3 the graphs, all as functions of e^2.  The logarithm of the density of droplets is then expanded in l = 1/(4 pi s) at fixed x.  The terms
proportional to 1/e^2 add up to -w at every order.  What remains is

    ln C(w) = T_0(x)/l + T_1(x) + (7/6) ln l + T_2(x) l + T_3(x) l^2 + ...

This module does the expansion with truncated power series in l.  It is used by weight.py and prints nothing.
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.two_loop.weight import M1 as B1, M2 as B2, T1, T2, pi

T3 = (-2.4602, 0.0010)                                                              # wall_on_sphere.py
MAGNETIZATION = (1.0, 1.0, 0.0, -0.8870550624)                                      # homogeneous_phase.py
B3 = -2.284551883                                                                   # the same, from the expansion of C. Gutsfeld, J. Kuester, G. Muenster, Nucl. Phys. B 479, 654 (1996)
N = 4                                                                               # powers l^0 ... l^3


def product(*factors):
    out = np.eye(1, N)[0].astype(complex)
    for f in factors:
        out = np.convolve(out, f)[:N]
    return out


def series(coefficients, z):
    """sum_k coefficients[k] z^k for a power series z without constant term"""
    out = np.zeros(N, complex)
    for c in coefficients[::-1]:
        out = product(out, z)
        out[0] += c
    return out


def inverse(f):
    z = -np.append(0, f[1:]) / f[0]
    return series(np.ones(N), z) / f[0]


def logarithm(f):
    """ln(f/f_0)"""
    return series([0] + [(-1) ** (k + 1) / k for k in range(1, N)], np.append(0, f[1:]) / f[0])


def higher_orders(x, h, L, X2, X3, t3=T3[0]):
    """T_2(x) and T_3(x);  h: value and three derivatives with respect to e^2, L: first two derivatives, X2: value and first derivative"""
    tension, length, l = (1, T1, T2, t3), (1, B1, B2, B3), np.eye(1, N, 1)[0]
    a = l
    for _ in range(N):                                                              # l = a B(a)/T(a)
        a = product(l, series(tension, a), inverse(series(length, a)))
    T, B, M = (series(c, a) for c in (tension, length, MAGNETIZATION))
    square = product(T, T, B, inverse(product(M, M)))                               # e^2/x
    z = x * np.append(0, square[1:])
    energy = series([h[0], h[1], h[2] / 2, h[3] / 6], z)
    one_over_a = product(B, inverse(T))                                             # l/a
    # density of droplets:  exp(-S/hbar) (S/2 pi hbar)^(3/2) |det'|^(-1/2) exp(hbar X_2 + hbar^2 X_3), times (2R)^3 w^(-8/3) with R^2 = 3 w/(4 pi Sigma)
    classical = -4 / 3 * product(one_over_a, energy)
    rest = -series([0, L[0], L[1] / 2], z) / 2 + 1.5 * logarithm(product(one_over_a, energy)) - 1.5 * logarithm(square) + 3 * (logarithm(T) - logarithm(M))
    rest = rest + 8 * pi / 3 * product(a, series(X2, z)) + (8 * pi / 3) ** 2 * X3 * product(a, a)
    out = classical[1:] + rest[:-1]                                                 # the first one is divided by l
    return (out[1], out[2]) if np.iscomplexobj(x) else (out[1].real, out[2].real)
