#!/usr/bin/env python3
"""Hard disks and hard spheres at negative activity: the pressure up to the critical point.

    >>> from critical_droplets import hard_spheres
    >>> hard_spheres.pressure(-0.10)                  # three dimensions
    -0.13543...
    >>> hard_spheres.Yc[3], hard_spheres.pc[3]        # critical activity and pressure, each with its error
    ((-0.12879, 2e-05), (-0.2198, 0.0001))

Units.  The spheres have the diameter one, Y is the activity (fugacity) per unit volume, and p the pressure divided by k_B T.  For the diameter D and the activity z the
pressure is p(z D^d)/D^d.

The series p(Y) = sum_n b_n Y^n converges for |Y| < |Y_c|.  On this circle p has a single singularity, at the negative activity Y_c.  It belongs to the class of the Yang-Lee edge,

    p = regular part + A_p (1 - Y/Y_c)^(1 + sigma) + ...,          sigma = -1/6 in two dimensions, 0.0772 in three.

b_1 ... b_10 follow from the known virial coefficients, b_11 ... b_40 from a Monte Carlo calculation with relative errors of 1e-4 (calculations/yang_lee_edge/cluster_series.py).  The terms
beyond n = 40 are summed in the form of the singularity.

Range.  Real or complex Y with |Y| <= |Y_c|.   Error.  1e-4 at Y_c, less inside the circle.

This file needs NumPy only and works alone: copy it into your project.

    python hard_spheres.py                     a table of the pressure
"""
import numpy as np

Yc = {2: (-0.19457, 0.00002), 3: (-0.12879, 0.00002)}                              # critical activity in d = 2 and 3: value, standard error
pc = {2: (-0.3803, 0.0002), 3: (-0.2198, 0.0001)}                                  # pressure at the critical point
Ap = {2: (1.627, 0.015), 3: (-2.48, 0.04)}                                         # amplitude of the singular part

COEFFICIENTS = {                                                                   # |b_n|, n = 1 ... 40; b_n has the sign (-1)^(n-1)
    2: (1, 1.5708, 3.97004, 12.2658, 42.3758, 157.223, 612.949, 2478.3, 10304.1, 43798.3, 189534, 832491, 3.70198e6, 1.66391e7, 7.54805e7, 3.45123e8, 1.58916e9, 7.36474e9, 3.43144e10,
        1.60684e11, 7.558e11, 3.56979e12, 1.6924e13, 8.05121e13, 3.84253e14, 1.83909e15, 8.82493e15, 4.24611e16, 2.04736e17, 9.89304e17, 4.78938e18, 2.32338e19, 1.12905e20, 5.49624e20,
        2.67967e21, 1.30845e22, 6.39808e22, 3.13296e23, 1.53599e24, 7.53881e24),
    3: (1, 2.0944, 7.4022, 32.6506, 162.95, 880.051, 5021.17, 29830.1, 182798, 1.14802e6, 7.35536e6, 4.79085e7, 3.1637e8, 2.11426e9, 1.4275e10, 9.72388e10, 6.67643e11, 4.61575e12, 3.21079e13,
        2.24612e14, 1.5793e15, 1.11552e16, 7.91243e16, 5.63359e17, 4.02497e18, 2.88508e19, 2.07424e20, 1.49549e21, 1.08099e22, 7.83268e22, 5.68814e23, 4.13944e24, 3.01832e25, 2.20504e26,
        1.61372e27, 1.18286e28, 8.6847e28, 6.38624e29, 4.70194e30, 3.46676e31)}
SINGULAR = {2: ((5 / 6, 1.6283), (5 / 3, 0.7662), (11 / 6, -0.7486)), 3: ((1.0772, -2.4905), (1.6564, 0.3912), (2.0772, 0.2201))}       # exponents e and amplitudes of (1 - Y/Y_c)^e


def pressure(Y, d=3):
    """Pressure p of hard spheres (d = 3) or hard disks (d = 2) of unit diameter at the activity Y, divided by k_B T.

    Y       number or array, real or complex, |Y| <= |Y_c|; outside this circle the result is nan
    Error   1e-4 at the critical activity Y_c, less for smaller |Y|
    """
    z = np.asarray(Y) / Yc[d][0]
    z = np.where(np.abs(z) <= 1 + 1e-12, z, np.nan)
    e, a = np.array(SINGULAR[d]).T
    c = np.ones((41, len(e)))                                                       # c[n]: coefficient of z^n in (1 - z)^e
    for n in range(1, 41):
        c[n] = c[n - 1] * (n - 1 - e) / n
    b = np.append(0, -np.array(COEFFICIENTS[d]) * abs(Yc[d][0])**np.arange(1, 41))   # b_n Y_c^n
    with np.errstate(invalid='ignore'):
        p = np.polynomial.polynomial.polyval(z, b - c @ a) + sum(A * (np.maximum(1 - z, 0) if np.isrealobj(z) else 1 - z)**x for x, A in zip(e, a))
    return p if p.ndim else p[()].item()


if __name__ == '__main__':
    for d, name in ((2, 'hard disks'), (3, 'hard spheres')):
        print('%-13s Y_c = %.5f(%.0f)   p_c = %.4f(%.0f)   A_p = %.3f(%.0f)' % (name, Yc[d][0], Yc[d][1] * 1e5, pc[d][0], pc[d][1] * 1e4, Ap[d][0], Ap[d][1] * 1e3))
    print('\n  Y/Y_c    p/p_c, disks    p/p_c, spheres')
    for x in (0.1, 0.2, 0.4, 0.6, 0.8, 0.9, 0.95, 0.99, 1):
        print('%7.2f %14.4f %16.4f' % (x, *(pressure(x * Yc[d][0], d) / pc[d][0] for d in (2, 3))))
