"""Inputs of the calculation of the exponents for 2 <= d <= 3.5: weight of one droplet, contact of two droplets, critical point of hard spheres.  None of them is measured in a magnet.

Numbers: data/exponents/inputs.json, for d = 2, 2.25, 2.5, 2.75, 3, 3.25, 3.5.

Hard spheres.  Critical activity and pressure, strength of the singularity: calculations/dimensions/hard_spheres.py.
Yang-Lee edge.  Exponents sigma and sigma' (next power): exact in d = 2, conformal methods in d = 3, interpolated in between.

Weight of a droplet.  ln g = i pi/2 + p ln w - w + ..., with the power p = d/2, but 8/3 for d = 3.
    d = 2          exact to order 1/w
    d = 3          three loops, for droplets of finite size (calculations/droplets/two_loop/finite_size.py, three_loop/weight.py)
    other d        one loop of phi^4 theory for droplets of finite size: series in R/xi fitted to the determinants of calculations/dimensions/gap_exponent.py, with the exact constant for large
                   droplets;  2 < d < 3: the terms of two-loop order that are known, undulations of the surface and their coupling to its rigidity;  d > 3: an estimate, the two-loop order of d = 3
Tension.  The weight contains s = Sigma xi^(d-1).  It follows from the barrier a of the solution by the identity a = V_d s^d [(d-1) u/6]^(d-1) with the renormalized coupling u = 3 chi/(M_0^2 xi^d):
exact in d = 2, zero of the beta function in d = 3 (C. Gutsfeld, J. Kuester, G. Muenster, Nucl. Phys. B 479, 654 (1996)), first order in 4 - d; ln[u/(4-d)] is interpolated.
Contact.  d_c/2R as a function of R/xi: fluctuating walls in d = 2; phi^4 theory with rough walls in d = 3 (calculations/droplets/contact/excluded_volume.py); ln v/d is interpolated;  d > 3: attraction of
the solved droplet.  The equations at the edge do not contain it, only the pressure of the gas on the way to the edge does.
Soft contact.  Factors c_R and c_Q of the two ratios at the edge, second order of the fluctuations of the contact distance: exact in d = 2, one in d = 3 and above, ln c interpolated in between.

With measured=True the contact distance contains constants measured in magnets of the Ising class (amplitude of two walls, range of the exchange, tension, ratio of two correlation lengths), and the
factors c_R and c_Q in d = 3 the measured variance of the contact distance.  This is one of the errors of the exponents (errors.py), and the input of the tests at the known exponents.

    python calculations/exponents/inputs.py          1 min: prints the inputs and compares the one-loop weight with new determinants
"""
import json
import sys
from functools import lru_cache
from math import log, pi
from pathlib import Path

import numpy as np
from scipy.special import betainc

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.exponents.solve import Gas, arithmetic, ball
from critical_droplets.solver.inputs import DATA, NUMBERS

INPUTS = json.loads((DATA / 'exponents' / 'inputs.json').read_text(encoding='utf-8'))
THIRD = json.loads((DATA / 'three_loop' / 'function.json').read_text(encoding='utf-8'))
DIMENSIONS = (2, 2.25, 2.5, 2.75, 3, 3.25, 3.5)
TENSION_2D = INPUTS['tension_d2']


def spheres(d):
    """constants of hard spheres at their critical point; d = 1: rods.  Pairs are value and error"""
    return INPUTS['hard_spheres']['%g' % d]


def values(q):
    return {k: v[0] if isinstance(v, list) else v for k, v in q.items() if k != 'b'}


def coefficients(d, order=3):
    """b_1, b_2, ... of the pressure of hard spheres; exact up to the third"""
    if order > 3 or d == 1:
        return spheres(d)['b'][:order]
    B = ball(d) / 2
    return [1., -B, B * B * (2 - betainc((d + 1) / 2, 0.5, 0.75))][:order]


def soft_contact(d, measured=False):
    """c_R and c_Q"""
    x, ln = min(d, 3) - 2, lambda c: np.log(c[0]) + 1j * c[1]
    return tuple(np.exp(ln(INPUTS['soft_contact'][k]) * (1 - x) + (ln(INPUTS['measured']['soft_contact'][k]) * x if measured else 0)) for k in 'RQ')


# ---------------------------------------------------------------------------------------------------------------- tension and weight
def coupling(d, u3=INPUTS['coupling_d3'][0]):
    """renormalized coupling u = 3 chi/(M_0^2 xi^d) of the ordered phase"""
    points = [log(16 * pi**2 / 3), log(u3), log(6 * NUMBERS['ising2d']['a'] / (pi * TENSION_2D**2) / 2)]                                       # ln[u/(4-d)] at d = 4, 3, 2
    return (4 - d) * np.exp(np.polyval(np.polyfit([0., 1., 2.], points, 2), 4 - d))


def tension(d, a, **change):
    return TENSION_2D if d == 2 else (a / (ball(d) * ((d - 1) * coupling(d, **change) / 6)**(d - 1)))**(1 / d)


@lru_cache
def two_loop_series():
    from calculations.droplets.two_loop.finite_size import C2, constant_3d, fitted, stored, two_loop_term
    return -4 / 3 * C2, 4 * pi * two_loop_term(constant_3d(stored(3))[0]), [q.c for q in fitted()]


def two_loops_3d(s):
    """terms of two-loop order in d = 3"""
    t2, T2, Y = two_loop_series()[1], two_loop_series()[2][2], 4 * pi * s
    t = [(t2 / Y, 0, 0)] + [(c * 4**k / Y, -2. * k, 0) for k, c in enumerate(T2[:4], 1)]
    return t + [(c * 4**k / Y * f, -2. * k, n) for k, c in ((1, 0.25), (2, T2[4])) for f, n in ((log(4), 0), (-2, 1))]                         # x^k ln x, x = 4/r^2


def three_loops_3d(s, form=None):
    """term of three-loop order in d = 3: T_3(x)/(4 pi s)^2, x = 4/r^2;  form: other coefficients of T_3"""
    c0, c1, c2, c3 = form or THIRD['c']
    Y2 = (4 * pi * s)**2
    return [(c0 / Y2, 0, 0), (4 * c1 / Y2, -2., 0), (16 * (c2 + c3 * log(4)) / Y2, -4., 0), (-32 * c3 / Y2, -4., 1)]


def highest(d):
    """number of loops to which the weight is calculated, and which is used if nothing else is said"""
    return 3 if d == 3 else 2


def weight(d, s, loops=None, form=None):
    """power p and terms (a, q, n) of ln g = i pi/2 + p ln w - w + sum a r^q (ln r)^n, r = R/xi, for the tension s"""
    loops = loops or highest(d)
    if d == 2:
        return 1., [(log(2 / pi**2), 0, 0), (NUMBERS['ising2d']['kappa'] * pi / (pi * s), -1., 0)]
    if d == 3:                                                                  # ln C(w) = Y T_0 + T_1 - (7/6) ln Y + T_2/Y,  Y = 4 pi s,  x = 4/r^2
        t0, _, (T0, T1, _) = two_loop_series()
        Y, t = 4 * pi * s, [(4 * pi * s * t0 + T1[0] - 7 / 6 * log(4 * pi * s), 0, 0)]
        t += [(Y * c * 4**k, -2. * k, 0) for k, c in enumerate(T0, 1)] + [(c * 4**k, -2. * k, 0) for k, c in enumerate(T1[1:], 1)]
        return 8 / 3, t + two_loops_3d(s) * (loops > 1) + three_loops_3d(s, form) * (loops > 2)
    q = INPUTS['weight']['%g' % d]
    t = [(q['ln_C'], 0, 0)] + [(-ball(d) * s * c, d - 1 + p, 0) for p, c in q['energy']] + [(c, p, 0) for p, c in q['one_loop']]
    return d / 2, t + (two_loops_3d(s) if d > 3 else [(c * s**-n, p, 0) for p, c, n in q['two_loops']]) * (loops > 1)


def counted(fit, s):
    """number of droplets counted in the Ising model in d = 3 (calculations/droplets/count/fit.py), three fits: ln C(w) = ln C + a_1/w + a_2/w^2"""
    return 8 / 3, [(c / (ball(3) * s)**k, -2. * k, 0) for k, c in enumerate(NUMBERS['droplet_density']['fits'][fit - 1])]


# ---------------------------------------------------------------------------------------------------------------- contact of two droplets
def walls(ln_r):
    """d = 2, walls that fluctuate: ln v and d ln v/d ln r,  v = u^2 exp(C_v v_3 lambda^(4/3)/u^2),  u = 1 + mu_1 lambda^(2/3) + mu_3 lambda^(4/3),  lambda = pi/w = 1/(s r)"""
    q, (ln, exp, number) = NUMBERS['ising2d'], arithmetic(ln_r)
    t = exp(-number(2 / 3) * (ln_r + number(log(TENSION_2D))))
    a, b, c = number(q['mu1']) * t, number(q['mu3']) * t * t, number(q['v3'] * q['Cv']) * t * t
    u, du = 1 + a + b, 2 * a + 4 * b
    return 2 * ln(u) + c / u**2, -(2 * du / u + 4 * c / u**2 - 2 * c * du / u**3) / 3


def droplets(ln_r, d=3, conjugate=False, measured=False):
    """d >= 3: d_c/2R = 1 + sum_k c_k r^(-k)/2, for d > 3 with the roughness of the walls as an additional factor"""
    ln, exp, number = arithmetic(ln_r)
    q = INPUTS['measured'] if measured else INPUTS
    ratio, slope, rough = 1, 0, complex(*q['roughness']) * d * (4 - d) / 3 if d > 3 else 0j
    for k, (x, y) in enumerate(NUMBERS['contact']['series'] if measured and d == 3 else q['contact']['%g' % d], 1):
        t = number(complex(x, -y if conjugate else y)) * exp(-k * ln_r) / 2
        ratio, slope = ratio + t, slope - k * t
    return number(d) * ln(ratio) + number(rough.conjugate() if conjugate else rough), number(d) * slope / ratio


def contact(d, conjugate=False, measured=False, sharp=False):
    """function ln(R/xi) -> ln v, d ln v/d ln(R/xi);  sharp: contact at the distance 2R, v = 1"""
    if sharp:
        return lambda ln_r: (0 * ln_r, 0 * ln_r)
    def mean(ln_r):
        number = arithmetic(ln_r)[2]
        (a, da), (b, db), x, y = walls(ln_r), droplets(ln_r, 3, conjugate, measured), number(d * (3 - d) / 2), number(d * (d - 2) / 3)
        return x * a + y * b, x * da + y * db
    return walls if d == 2 else (lambda ln_r: droplets(ln_r, d, conjugate, measured)) if d >= 3 else mean


# ---------------------------------------------------------------------------------------------------------------- the gas
def make_gas(d, a, b=None, order=3, loops=None, count=None, shift=0., ln_volume=0., terms=(), kind=Gas, form=None, measured=False, sharp=False, **change):
    """gas of droplets for the barrier a.  b: coefficients of the pressure, default hard spheres;  count: number of droplets counted in the Ising model, fit 1, 2, or 3;  shift: added to ln g;
    ln_volume: added to ln v;  terms: further terms of ln g;  form: another function for the third loop;  measured: contact distance with constants measured in magnets;  sharp: contact at 2R"""
    s = tension(d, a, **change)
    power, series = counted(count, s) if count else weight(d, s, loops, form)
    return kind(d, s, power, series + list(terms), contact(d, measured=measured, sharp=sharp), b or coefficients(d, order), shift, ln_volume)


if __name__ == '__main__':
    from calculations.dimensions import gap_exponent
    print('hard spheres of diameter one, and exponents of the edge\n   d       Y_c             p_c          p_c/Y_c   A_p/[Gamma(-1-sigma) p_c]    sigma    next power')
    for d in (1, *DIMENSIONS):
        q = spheres(d)
        print('  %-5s %.5f(%.0f)   %.5f(%2.0f)   %.4f       %.4f(%.0f)             %+.4f    %.4f%s' % (('%g' % d), q['Yc'][0], 1e5 * q['Yc'][1], q['pc'][0], 1e5 * q['pc'][1], q['pc'][0] / q['Yc'][0], q['strength'][0], 1e4 * q['strength'][1], q['sigma'], q['next_power'], '   rods, exact' if d == 1 else ''))
    print('\nweight of one droplet: ln g to one loop from the series and from the determinant of a droplet with the complex radius R, at the tension of the solution')
    worst = 0
    for d, s, turns in ((2.25, 0.217, (0, 0.75)), (2.5, 0.168, (0, 0.48)), (2.75, 0.132, (0, 0.30)), (3.25, 0.0983, (0, 0.10)), (3.5, 0.1071, (0, 0.05))):
        for R in (5.8, 7., 10.):
            for turn in turns:
                z = R * np.exp(1j * turn)
                gas = Gas(d, s, *weight(d, s, 1), contact(d), [1.])
                series, exactly = complex(gas.logarithms(complex(ball(d) * s * z**(d - 1)))[0]), complex(gap_exponent.ln_activity(d, z, s, attraction=False))
                difference = series - exactly - 2j * pi * round((series - exactly).imag / (2 * pi))
                worst = max(worst, abs(difference))
                print('   d = %.2f   R/xi = %5.1f exp(%.2f i)   %8.4f %+8.4f i   difference %.1e' % (d, R, turn, exactly.real, exactly.imag, abs(difference)))
    print('largest difference %.1e' % worst)
