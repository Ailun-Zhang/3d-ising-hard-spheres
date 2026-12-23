#!/usr/bin/env python3
"""One critical droplet: its barrier, its weight, and the decay rate of the metastable state of a two-dimensional quantum magnet.

    >>> from critical_droplets import decay_rate, droplet
    >>> decay_rate(h=0.08, M0=1, chi=1)                 # hbar = 1
    6.91...e-06
    >>> droplet.barrier(h=0.08, M0=1, chi=1)            # in units of k_B T
    15.65...

Below its critical temperature a magnet in a reversed field stays metastable until a droplet of critical size forms.  The free-energy barrier of this droplet depends only on the
field in its natural unit,

    y = chi |h|/M0,          w = 0.1002/y^2  in three dimensions,          w = 0.08341/y  in two dimensions,

where M0 is the spontaneous magnetization and chi the susceptibility, both at the same temperature and for h -> 0+.

Quantum magnets.  In imaginary time the ground state of a two-dimensional quantum magnet close to its critical point is the classical magnet in three dimensions.  Its critical droplet is the
bubble by which the false vacuum decays.  M0 and chi are then the magnetization and the static susceptibility per area, h is the field after its reversal, and the rate per area is

    Gamma/A = (pi/6) 0.1002^(5/3) A(w) (M0^2/chi) y^(-7/3) exp(-w)          (hbar = 1).

A(w) counts the droplets, n (2R)^3 = A(w) w^(8/3) exp(-w).  For weak field it tends to 14.9(1.9), and Gamma/A to 0.17(2) (M0^2/chi) y^(-7/3) exp(-0.1002/y^2).

Range.  y < 0.1, and a correlation length much larger than the lattice spacing.   Error.  4 per cent at y = 0.1, 10 per cent at y = 0.08, 15 per cent at y = 0.06.

This file needs NumPy only and works alone: copy it into your project.

One droplet in field theory.  The activity of a single droplet is i C(w) w^(8/3) exp(-w).  ln_C(w, s) is the result of phi^4 theory to one, two, or three loops, with s = 0.1028 for the Ising class.

    python droplet.py                          tables of w, A(w), and the rate, and of C(w)
"""
import numpy as np

BARRIER = {2: 0.08341, 3: 0.1002}                                                  # w = BARRIER/y^(d-1);  d = 2: exact,  d = 3: 0.1002(3)
AMPLITUDE = {2: 2 / np.pi**2, 3: 17.0}                                              # weight of one droplet;  d = 2: exact,  d = 3: field theory to two loops
# ln C = Y T_0 + T_1 - (7/6) ln Y + T_2/Y + T_3/Y^2,  Y = 4 pi s,  x = 4Y/(3w):  coefficients of 1, x, x^2, ... in T_n, then of x ln x and x^2 ln x (calculations/droplets/two_loop/finite_size.py, three_loop/weight.py)
LOOPS = (((3.14171999, 0.9495737, 1.716449, 4.909966, 19.4919, -159.7732, 357.2805), 0, 0), ((-0.7921486, -1.905437, -2.219608, 28.08672, -146.7896, 248.3258), 0, 0),
         ((-0.17706967, -0.983014, -1.13733, 0.783654, -46.95685), 0.25, 0.9422741), ((0.13475719, -13.01928633, -55.38640814), 0, -60.84475565))
COUNT = (14.9, -3.4, 146.5, -3343, 12608)                                          # A(w) = COUNT[0] exp[-ln(w)/(3w) + sum_k COUNT[k] w^(-k)]


def _plain(x):
    return x if np.ndim(x) else np.asarray(x).item()


def barrier(h, M0, chi, d=3):
    """Free-energy barrier w of the critical droplet, in units of k_B T (quantum magnet in d - 1 dimensions: its action divided by hbar).

    h       reversed field (its sign does not matter; a complex field is allowed)
    M0, chi spontaneous magnetization and susceptibility for h -> 0+, in any units in which chi h/M0 is a number
    """
    h = np.asarray(h)
    return _plain(BARRIER[d] / (chi * (h if np.iscomplexobj(h) else np.abs(h)) / M0)**(d - 1))


def weight(w, d=3):
    """Weight of one critical droplet of radius R at the barrier w, as the activity z (2R)^d.  Imaginary for real w, because the droplet has one unstable mode.

    d = 3:  i 17 w^(8/3) exp(-w); the constant from field theory to two loops, 16(3) to three; a count of droplets in the Ising model gives 15(2).  Leading order for large w
    d = 2:  (2i/pi^2) w exp(-w); exact for large w
    w may be complex.  Droplets form a gas of hard spheres with this activity.  It becomes critical where the weight is hard_spheres.Yc[d]
    """
    w = np.asarray(w)
    return _plain(1j * AMPLITUDE[d] * w**{2: 1, 3: 8 / 3}[d] * np.exp(-w))


def ln_C(w, s=0.1028, loops=3):
    """ln C(w) of phi^4 theory in three dimensions, for the activity i C(w) w^(8/3) exp(-w) of one critical droplet.

    w       barrier in units of k_B T, 9 < w < 40;  it may be complex, w = |w| exp(i phi) with |phi| < 0.45.  nan outside of 0.04 < 16 pi s/(3 |w|) < 0.20
    s       interface tension times the squared second-moment correlation length: 0.1028(1) for the Ising class
    loops   1, 2, or 3

    Error for three loops, estimated size of the omitted orders: 0.27, 0.17, 0.07 for w = 10, 13, 40
    """
    Y, w = 4 * np.pi * s, np.asarray(w)
    x = 4 * Y / (3 * w)
    x = np.where((np.abs(x) > 0.039) & (np.abs(x) < 0.20), x, np.nan)
    T = [sum(c * x**k for k, c in enumerate(powers)) + (a * x + b * x**2) * np.log(x) for powers, a, b in LOOPS]
    return _plain(-7 / 6 * np.log(Y) + sum(T[n] * Y**(1 - n) for n in range(loops + 1)))


def number(w):
    """Mean number of critical droplets in the volume (2R)^3 of a metastable state of the three-dimensional Ising class, A(w) w^(8/3) exp(-w), for w > 9.

    A(w) is the imaginary part of the equation of state (calculations/droplets/decay/imaginary_part.py).  Error: 2 to 9 per cent for w = 10 ... 16, 13 per cent for large w
    """
    w = np.where(np.asarray(w) > 9, w, np.nan)
    return _plain(COUNT[0] * np.exp(-np.log(w) / (3 * w) + sum(c * w**-k for k, c in enumerate(COUNT) if k)) * w**(8 / 3) * np.exp(-w))


def decay_rate(h, M0, chi):
    """Decay rate per area and time of the metastable state of a two-dimensional quantum magnet close to its critical point, for hbar = 1.

    h       longitudinal field after its reversal, coupled to the magnetization as -h M; number or array, the sign does not matter
    M0      magnetization per area for h -> 0+
    chi     static susceptibility dM/dh per area for h -> 0+
    returns Gamma/A in the units of M0^2/chi (energy per area; divide by hbar for a rate); nan for chi |h|/M0 > 0.105, where the metastable state ends

    Relative error about 10 per cent.
    """
    y = chi * np.abs(np.asarray(h, float)) / M0
    w = BARRIER[3] / y**2
    return _plain(np.pi / 6 * BARRIER[3]**(5 / 3) * M0**2 / chi * y**(-7 / 3) * number(w) * w**(-8 / 3))


if __name__ == '__main__':
    print('     y        w      A(w)    Gamma chi/(A M0^2)')
    for y in (0.10, 0.09, 0.08, 0.07, 0.06, 0.05):
        w = barrier(y, 1, 1)
        print('%8.3f %8.2f %8.2f %14.2e' % (y, w, number(w) / (w**(8 / 3) * np.exp(-w)), decay_rate(y, 1, 1)))
    print('\n     w     C(w): one loop    two loops    three loops')
    for w in (10, 13, 16, 20, 25, 40):
        print('%6g %15.1f %12.1f %14.1f' % (w, *(np.exp(ln_C(w, loops=n)) for n in (1, 2, 3))))
