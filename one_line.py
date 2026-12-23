#!/usr/bin/env python3
"""The gap exponent of the Ising class from one line.  Python 3 without any package, less than a second.

Below its critical temperature a magnet in a reversed field stays metastable until a droplet of critical size forms.  At complex field these droplets are a gas of hard spheres.
A droplet of radius R has the barrier w = (4 pi/3) Sigma R^2 (three dimensions, interface tension Sigma), and the activity of the gas is

    Y = i C w^(8/3) e^(-w) (d_c/2R)^3      in three dimensions,          Y = (2i/pi^2) w e^(-w) (d_c/2R)^2      in two dimensions.

In the metastable state w is real and Y imaginary.  When the field is turned further, w becomes complex and Y turns towards the negative axis.  Hard spheres have a critical point
there, at Y_c = -0.1288, and hard disks at Y_c = -0.1946.  The gas reaches it at the Yang-Lee edge of the magnet, where the barrier has the phase (d - 1) pi (Delta - 3/2).
The equation Y = Y_c therefore gives the gap exponent Delta = beta + gamma,

    Delta = 3/2 + arg(w)/[(d - 1) pi].

Sharp walls.  Large droplets exclude each other at the distance d_c = 2R.  Field theory gives C as an expansion in the inverse of s = Sigma xi^2 (classical droplet, Gaussian fluctuations, two loops),

    ln C = 39.480 s - (7/6) ln s - 3.745 - 0.01409/s,      s = 0.103:  C = 17         [paper 2, Eq. (44)].

Finite droplets.  They have a smaller weight, and their walls fluctuate and attract each other.  In three dimensions, with r = R/xi = (3w/4 pi s)^(1/2),

    ln C(w) = 2.933 - ln(w)/(3w) - 17.19/w + (119.80 ln w - 171.37)/w^2               three loops at s = 0.103    [paper 2, Eqs. (45), (D10) to (D12)]
    d_c/2R = 1 + [c_0/r + c_1/r^2 + c_2/r^3 + c_3/r^4]/2                              attraction of rough walls   [paper 2, Eqs. (65), (E7)]

(two short fits with errors below 2 per cent for 11 < |w| < 40 and phases of w up to 0.45).  In two dimensions, with l = pi/w,

    Y gets the factor exp(-0.739/w)                                                   next order of the weight    [paper 2, Eq. (42)]
    (d_c/2R)^2 = 1 + 1.2551 l^(2/3) + 0.2129 l^(4/3) - 0.1291 l^2                     masses of the mesons, which are strips between two walls   [paper 3].

In three dimensions all constants are those of phi^4 theory.  The tension s follows from the barrier of the complete solution (calculations/exponents).  If the constants of the contact distance that have been
measured in the Ising model are used instead, the exponent is 1.563 (option --more).

    python one_line.py              the exponents
    python one_line.py --more       the barrier w at the edge, other values of C, one effect after the other, and the errors for finite droplets
"""
import sys
from cmath import log, phase, sqrt
from math import exp, pi
from math import log as ln

CRITICAL_ACTIVITY = {2: -0.19457, 3: -0.12879}                                      # of hard disks and hard spheres (critical_droplets/hard_spheres.py)
KNOWN = {2: '1.875', 3: '1.5635'}                                                   # exact; conformal bootstrap
TENSION = 0.103                                                                     # s = Sigma xi^2
C = exp(39.480 * TENSION - 7 / 6 * ln(TENSION) - 3.745 - 0.01409 / TENSION)
CONTACT = 8.02 - 2.82j, -34.79 - 8.17j, 88.20 + 27.91j, -180.94 - 56.12j            # c_0 ... c_3 (calculations/droplets/contact/excluded_volume.py)
MEASURED = 8.00 - 3.00j, -34.09 - 7.08j, 93.95 + 7.97j, -221.36 - 34.46j            # the same with constants measured in the Ising model


def ln_C(w):
    """weight of a finite droplet to three loops"""
    return 2.933 - log(w) / (3 * w) - 17.19 / w + (119.80 * log(w) - 171.37) / w**2


def ln_volume(w, contact):
    """ln (d_c/2R)^3 in three dimensions"""
    r = sqrt(3 * w / (4 * pi * TENSION))
    return 3 * log(1 + sum(c / r**(k + 1) for k, c in enumerate(contact)) / 2)


def three_dimensions(w, finite=False, C=C, contact=CONTACT):
    """ln Y;  contact = (): finite weight, but d_c = 2R"""
    return 0.5j * pi + 8 / 3 * log(w) - w + (ln_C(w) + ln_volume(w, contact) if finite else ln(C))


def two_dimensions(w, finite=False, contact=True):
    """ln Y"""
    l = pi / w
    ln_Y = 0.5j * pi + ln(2 / pi**2) + log(w) - w - (0.739 / w if finite else 0)
    return ln_Y + (log(1 + 1.2551 * l**(2 / 3) + 0.2129 * l**(4 / 3) - 0.1291 * l**2) if finite and contact else 0)


def barrier_at_edge(ln_Y, d, w):
    """solves ln Y(w) = ln|Y_c| - i pi by Newton steps from w"""
    f = lambda w: ln_Y(w) - ln(-CRITICAL_ACTIVITY[d]) + 1j * pi
    for _ in range(50):
        step = f(w) / ((f(w + 1e-6) - f(w - 1e-6)) / 2e-6)
        w -= step
        if abs(step) < 1e-13:
            return w


def gap_exponent(d, change=0, **options):
    """Delta and the barrier at the edge;  change: added to ln Y"""
    ln_Y, start = (two_dimensions, 3 + 5j) if d == 2 else (three_dimensions, 12 + 5.5j)
    w = barrier_at_edge(lambda w: ln_Y(w, **options) + change, d, start)
    return 1.5 + phase(w) / ((d - 1) * pi), w


if __name__ == '__main__':
    print('gap exponent                      sharp walls   finite droplets   known')
    for d, name in ((2, 'two dimensions,   hard disks'), (3, 'three dimensions, hard spheres')):
        print('%-36s %.3f          %.3f          %s' % (name, gap_exponent(d)[0], gap_exponent(d, finite=True)[0], KNOWN[d]))
    if '--more' in sys.argv:
        print('\n                                        gap exponent    barrier w at the edge')
        for text, d, options in (('two dimensions, sharp walls', 2, {}), ('   finite weight', 2, dict(finite=True, contact=False)), ('   finite weight and contact distance', 2, dict(finite=True)),
                                 ('three dimensions, C = %.0f' % C, 3, {}), ('   C = 10', 3, dict(C=10)), ('   C = 30', 3, dict(C=30)), ('   finite weight', 3, dict(finite=True, contact=())),
                                 ('   finite weight and contact distance', 3, dict(finite=True)), ('   ... with constants measured in magnets', 3, dict(finite=True, contact=MEASURED))):
            Delta, w = gap_exponent(d, **options)
            print('%-42s %.4f       %6.3f %+.3f i' % (text, Delta, w.real, w.imag))
        errors = [gap_exponent(3, change=x, finite=True)[0] - gap_exponent(3, finite=True)[0] for x in (0.2, 0.05j, ln(1.3), 0.2j)]
        print('\nfinite droplets in three dimensions, changes of the exponent:  20 per cent more droplets %+.4f, phase of their number +0.05 %+.4f,\n'
              '   contact volume (d_c/2R)^3 30 per cent larger %+.4f, its phase +0.2 %+.4f;  total error %.3f' % (*errors, sum(x * x for x in errors)**0.5))
