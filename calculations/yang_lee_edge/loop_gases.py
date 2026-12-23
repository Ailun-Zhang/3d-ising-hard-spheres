"""Which gas of closed walls has a critical point that is that of hard disks?

Closed walls in the plane that neither cross nor touch, each with the weight n = 2 cos[pi/(k + 1)], 0 < n < 2: the Ising model is n = 1, self-avoiding polygons are n -> 0.  The gap exponent is known,
Delta = 3 (k + 3)/8 (B. Nienhuis, Phys. Rev. Lett. 49, 1062 (1982)).  The critical droplets are disks for all n.  Their weight has the factor n, and their contact follows from the scattering of
two walls (A. B. Zamolodchikov, Mod. Phys. Lett. A 6, 1807 (1991)).  With the scattering lengths, in units of the inverse mass of a wall,

    a_1 = -int_0^oo sinh(pi k x/2)/{sinh[pi (k + 1) x/2] cosh(pi x/2)} dx      (n^2 - 1 pairs of colors),      a_0 = a_1 + 2 cot[pi/(k + 1)]/(k + 1)      (one pair),

the mean contact distance is d_c/2R = 1 + mu1 l^(2/3) + mu3 l^(4/3) + [a_1 + (a_0 - a_1)/n^2] l/2 with l = pi/w, and the difference of the two lengths adds to its variance.

The critical activity of hard disks, together with an edge at imaginary field above T_c as Lee and Yang proved it for n = 1, gives nearly the same exponent for all n.  The exact one rises.  They agree
at the Ising model only.

    python calculations/yang_lee_edge/loop_gases.py            1 s
"""
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.inputs import NUMBERS

Q, YC = NUMBERS['ising2d'], -0.19457
KAPPA_0 = -5 / (18 * np.pi)                                                         # next order of the weight of a droplet for n = 0 (polygons.py); for n = 1 it is Q['kappa'], linear between

weight = lambda k: 2 * np.cos(np.pi / (k + 1))
exact = lambda k: 3 * (k + 3) / 8


def lengths(k):
    """a_1 and a_0 - a_1"""
    f = lambda x: 2 * np.exp(-np.pi * x / 2) * np.expm1(-np.pi * k * x) / np.expm1(-np.pi * (k + 1) * x) / (np.exp(np.pi * x / 2) + np.exp(-np.pi * x / 2))
    return -quad(f, 0, 40, epsabs=1e-13, epsrel=1e-13)[0], 2 / (k + 1) / np.tan(np.pi / (k + 1))


def from_hard_disks(k):
    """Delta = 3/2 + arg(w)/pi at the first solution of Y(w) = Y_c"""
    n, (a1, d) = weight(k), lengths(k)

    def ln_Y(w):
        l = np.pi / w
        mu = Q['mu1'] * l**(2 / 3) + Q['mu3'] * l**(4 / 3) + (a1 + d / n**2) * l / 2
        variance = Q['v3'] * l**(4 / 3) + (1 - 1 / n**2) / n**2 * (d * l / 2)**2
        return np.log(2j * n / np.pi**2 * w) - w + (KAPPA_0 + (Q['kappa'] - KAPPA_0) * n) * l + 2 * np.log(1 + mu) + Q['Cv'] * variance / (1 + mu)**2
    w = 2.33 + 5.6j
    for _ in range(100):
        step = (ln_Y(w) - np.log(-YC) + 1j * np.pi) / (ln_Y(w + 1e-6) - ln_Y(w - 1e-6)) * 2e-6
        w -= step * min(1, 0.5 / abs(step))
        if abs(step) < 1e-13:
            return 1.5 + np.angle(w) / np.pi


if __name__ == '__main__':
    print('weight n of a wall   Delta from hard disks   exact')
    for n in (0.7, 0.85, 1., 1.15, 1.3):
        k = np.pi / np.arccos(n / 2) - 1
        print('      %.2f                 %.3f             %.3f' % (n, from_hard_disks(k), exact(k)))
    k = brentq(lambda k: from_hard_disks(k) - exact(k), 1.8, 2.2)
    print('agreement at n = %.3f, Delta = %.4f' % (weight(k), exact(k)))
