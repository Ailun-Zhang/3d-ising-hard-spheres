"""Below two dimensions: is the Yang-Lee edge still the first critical point of the gas of critical droplets?

For sharp contact, d_c = 2R, and droplets with the fluctuations of their shape to one loop the gas is critical at the solutions w_1, w_2, ... of

    i C(d) w^(d/2) e^(-w) = Y_c(d),      ln Y = ln(-Y_c) - (2n-1) i pi,

and w_n lies arg(w_n)/(d-1) behind the metastable direction.  The edge lies pi (Delta - 3/2) behind it.

The modes l of the shape contribute, with their number D_l, sum_l D_l z^l = (1 + z)(1 - z)^(1-d), and in dimensional regularization (sum_l D_l = 0),

    ln C(d) = d ln 2 + (1/2) ln S + (d/2) ln(S/d) - [(1+d)/2] ln(2 pi V) + (1/2) ln{2 pi/[d (d-1)]} - G/2,      G = sum_(l>=2) D_l ln[(l-1)(l+d-1)],

S and V: surface and volume of the unit ball.  In d = 2 this is the exact constant 2/pi^2.

Two things happen.  Below d = 1.8 the second solution lies closer to the metastable direction than the first one.  Below d = 1.7 the known exponents, interpolated between their expansion about one
dimension and the exact values in two, exceed the bound Delta <= 3/2 + 1/[2(d-1)], which follows from a single droplet if no singular point precedes the edge.

    python calculations/dimensions/below_two.py                  1 s
"""
import sys
from functools import reduce
from math import factorial, gamma, log, pi
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.dimensions.gap_exponent import ball, critical_activity


def modes(d):
    """G(d) from ln x = int dt/t (e^(-t) - e^(-xt)); the singular part t^(1-d) (4 + 4t + c t^2) e^(-t) at small t is integrated analytically"""
    k, l = d - 1, np.arange(1, 400)
    a = np.cumprod(np.append(1., (l - 2 + d) / l))                                   # (1 - z)^(1-d) = sum_l a_l z^l
    l, D = l[1:], a[2:] + a[1:-1]
    parts = [2, 1 - k, (1 + k * k) / 2], [2, -1, .5], [1, k / 2, (3 * k * k - k) / 24], [1, 1, .5]
    c = reduce(np.convolve, parts)[2]
    x, w = np.polynomial.legendre.leggauss(16)
    ends = np.linspace(np.log(1e-7), np.log(40), 25)
    t = np.exp((ends[:-1] + np.diff(ends) * (x[:, None] + 1) / 2).ravel())
    z = np.exp(-t)[:, None]
    total = np.where(t > 0.5, np.sum(D * (z**(l - 1) + z**(l + d - 1)), 1), ((1 / z + z**k) * ((1 + z) * (-np.expm1(-t)[:, None])**-k - 1 - d * z))[:, 0])               # sum_(l>=2) D_l [e^(-(l-1)t) + e^(-(l+d-1)t)]
    f = -2 * (1 + d) * np.exp(-t) - total + t**-k * (4 + 4 * t + c * t * t) * np.exp(-t)
    return np.sum(f * (np.diff(ends) * w[:, None] / 2).ravel()) - (4 * gamma(3 - d) / (1 - d) + c * gamma(3 - d))


def ln_constant(d):
    V = ball(d)
    S = d * V
    return d * np.log(2) + np.log(S) / 2 + d / 2 * np.log(S / d) - (1 + d) / 2 * np.log(2 * pi * V) + np.log(2 * pi / (d * (d - 1))) / 2 - modes(d) / 2


def critical_point(d, n=1):
    """w_n:  w - (d/2) ln w = ln C - ln(-Y_c) + (2n - 1/2) i pi"""
    target, w = ln_constant(d) - np.log(-critical_activity(d)) + (2 * n - 0.5) * 1j * pi, -2 / (d - 1) + 4 + 2j * pi * n
    for _ in range(100):
        step = (w - d / 2 * np.log(w) - target) / (1 - d / (2 * w))
        w -= step / max(1, abs(step))
        if abs(step) < 1e-13:
            return w


def known(d):
    """arg w/pi = (d - 1)(Delta - 3/2) at the edge for 1 < d < 2: 1/nu and beta/nu are polynomials through the exact values at d = 1 (1/nu = e + e^2/2, beta/nu = [4/(pi e)] exp(-1 - 2 gamma_E - 2/e), e = d - 1;
    D. J. Wallace, R. K. P. Zia, Phys. Rev. Lett. 43, 808 (1979)), d = 2 and 4, and those of the conformal bootstrap at d = 3"""
    conditions = [(1, 0, 0), (1, 1, 1), (1, 2, 1), (2, 0, 1), (3, 0, 1.5873745), (4, 0, 2), (4, 1, 1 / 3)]                                             # d, order of the derivative, value of 1/nu
    rows = [[factorial(n) / factorial(n - k) * (x - 1.)**(n - k) if n >= k else 0. for n in range(7)] for x, k, _ in conditions]
    y = np.linalg.solve(rows, [v for *_, v in conditions]) @ (d - 1.)**np.arange(7)
    values = [log(4 / pi) - 1 - 2 * np.euler_gamma] + [log(v) + 2 / (x - 1) + log(x - 1) for x, v in ((2, 1 / 8), (3, 0.5181489), (4, 1))]              # ln(beta/nu) + 2/e + ln(e)
    b = np.exp(np.polyval(np.polyfit([1, 2, 3, 4], values, 3), d) - 2 / (d - 1)) / (d - 1)
    return (d - 1) * ((d - b) / y - 1.5)


if __name__ == '__main__':
    print('constant in d = 2: C = %.6f, exact 2/pi^2 = %.6f' % (np.exp(ln_constant(2)), 2 / pi**2))
    print('angles behind the metastable direction in degrees\n    d      w_1      w_2      w_3    known edge   bound')
    angle = lambda d, n: np.degrees(np.angle(critical_point(d, n))) / (d - 1)
    for d in (2., 1.9, 1.8, 1.7, 1.6, 1.5):
        print('  %.1f   %6.1f   %6.1f   %6.1f    %6.1f     %6.1f' % (d, *(angle(d, n) for n in (1, 2, 3)), 180 * known(d) / (d - 1), 90 / (d - 1)))
    print('the first two solutions lie in the same direction at d = %.2f' % brentq(lambda d: angle(d, 1) - angle(d, 2), 1.5, 2))
    print('the known edge reaches the bound at d = %.2f' % brentq(lambda d: known(d) - 0.5, 1.4, 1.95))
