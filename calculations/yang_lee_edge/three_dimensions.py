"""Three dimensions: the counted droplets have the critical activity of hard spheres at the Yang-Lee edge.

    Y = i C(w) w^(8/3) e^(-w) (d_c/2R)^3,        critical at Y = Y_c = -0.1288.

The density of single droplets comes from two counts in the simple cubic Ising model: large droplets at zero field, w = 22 ... 96, and droplets of metastable states in a reversed
field, w = 12 ... 24 (calculations/droplets/count).  The second count gives the number of all droplets, A(w).  The gas of hard spheres converts it into the number of single droplets q:

    i A(w) w^(8/3) e^(-w) = p(Y)/v,      q = Im(Y/v),      v = (d_c/2R)^3.

After the conversion all data follow one law, ln C(w) = ln C - ln(w)/(3w) + c_1/w.  It is continued to the complex barrier of the edge, arg w = 2 pi (Delta - 3/2).  Its modulus
follows from the equation of state, |w| = a/|y_e|^2.  The solution of Y = Y_c with the phase -3 pi is the next critical point.

A test without the contact distance: the ratio of F_0 - F to the density z of single droplets is p_c/Y_c for hard spheres at their critical point.  Both quantities can be taken from the same
solution of the equation of state, z from its imaginary part in the metastable direction (calculations/droplets/decay).

    python calculations/yang_lee_edge/three_dimensions.py        10 s
"""
import sys
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicSpline

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mpmath import mp, mpc

from calculations.droplets.contact.excluded_volume import TENSION
from calculations.exponents.inputs import contact
from calculations.yang_lee_edge.hard_spheres import pressure
from critical_droplets.droplet import ln_C
from critical_droplets.solver.edge import KNOWN, Edge
from critical_droplets.solver.gas import Gas3D
from critical_droplets.solver.inputs import NUMBERS
from critical_droplets.solver.linear_system import set_precision
from calculations.droplets.count import small
from calculations.droplets.decay.imaginary_part import between

GAS, YC = Gas3D(), NUMBERS['hard_spheres']['Yc_d3'][0]
LAW, NEXT_ORDER = '-(1/3) ln(w)/w + a1/w', '-(1/3) ln(w)/w + a1/w + a2/w^2'
small.FORMS[NEXT_ORDER] = (lambda w, t: t[0] - np.log(w) / (3 * w) + t[1] / w + t[2] / w**2, [2.7, -4., 0.])


def activity(p):
    """Y for a given pressure of hard spheres (Newton steps from Y = p)"""
    Y = p
    for _ in range(50):
        f, slope = pressure(Y, d=3) - p, (pressure(Y * (1 + 1e-5), d=3) - pressure(Y * (1 - 1e-5), d=3)) / (2e-5 * Y)
        Y = Y - f / slope
        if abs(f) < 1e-13:
            break
    return complex(Y)


def conversion():
    """ln of the number of single droplets divided by the number of all droplets, as a function of w"""
    q, out = NUMBERS['droplet_number'], []
    for w, A in zip(q['w'][1:], q['A'][1:]):
        v, weight = complex(GAS.volume(w)), w**(8 / 3) * np.exp(-w)
        out.append(np.log((activity(1j * v * A * weight) / v).imag / (A * weight)))
    ln = CubicSpline(q['w'][1:] + [24], out + [0.])
    return lambda w: ln(np.clip(w, 10, 24))


def continued(g, w):
    """ln [C(w) w^(8/3) e^(-w) v] + i pi/2 at complex w for the fit g, and its error (real and imaginary part)"""
    f, k = small.FORMS[g['form']][0], len(g['t'])
    value = lambda t: f(w, t) + 8 / 3 * np.log(w) - w + np.log(complex(GAS.volume(w))) + 0.5j * np.pi
    e = 0.01 * g['error'][:k]
    D = np.array([(value(g['t'] + h) - value(g['t'] - h)) / (2 * s) for h, s in zip(np.diag(e), e)])
    return value(g['t']), np.sqrt([D.real @ g['cov'] @ D.real, D.imag @ g['cov'] @ D.imag])


def from_the_function(lowest=12, terms=2):
    """ln [z (2R)^3] at complex w from the imaginary part of the equation of state: same law, fitted to A(w) after the conversion to single droplets"""
    q, ln = NUMBERS['droplet_number'], conversion()
    w, A = (np.array(q[k], float) for k in ('w', 'A'))
    s = w >= lowest
    y = np.log(A[s]) + ln(w[s]) + np.log(w[s]) / (3 * w[s])
    c = np.linalg.lstsq(np.stack([w[s]**-k for k in range(terms)], 1), y, rcond=None)[0]
    return lambda v: sum(x * v**-k for k, x in enumerate(c)) - np.log(v) / (3 * v) + 8 / 3 * np.log(v) - v + 0.5j * np.pi


def normalized(variation, rare=(14.5, 16)):
    """ln [z (2R)^3] at complex w: number of single droplets of the function where they are rare, continued with ln C(w) = variation(w) + constant"""
    q, ln = NUMBERS['droplet_number'], conversion()
    constant = np.mean([np.log(A) + ln(w) - variation(w + 0j).real for w, A in zip(q['w'], q['A']) if rare[0] <= w <= rare[1]])
    return lambda w: constant + variation(w) + 8 / 3 * np.log(w) - w + 0.5j * np.pi


def gap_exponent(ln_number, measured, w=12.1 + 5.1j):
    """Delta from Y = Y_c alone;  ln_number: ln [z (2R)^3] as a function of w;  measured: contact distance with constants measured in magnets, or with those of field theory"""
    unit = np.log(4 * np.pi / 3 * (NUMBERS['barrier']['Sigma_xi2'][0] if measured else TENSION))                                               # w = (4 pi/3) s (R/xi)^2
    f = lambda w: complex(ln_number(w)) + complex(contact(3, measured=measured)((np.log(w) - unit) / 2)[0]) - np.log(-YC) + 1j * np.pi
    for _ in range(50):
        step = f(w) / ((f(w * (1 + 1e-5)) - f(w * (1 - 1e-5))) / (2e-5 * w))
        w -= step
        if abs(step) < 1e-10:
            return 1.5 + np.angle(w) / (2 * np.pi)
    raise RuntimeError('no convergence')


def one_law():
    """the main fit: all large droplets, and w >= 12 in the metastable state; returns it and the points"""
    points = converted(12) + small.large()
    return small.fit(points, LAW), points


def converted(lowest, factor=1.):
    ln = conversion()
    return [{**p, 'y': p['y'] + factor * ln(p['w'])} for p in between(small.points(), lowest, 24)]


if __name__ == '__main__':
    set_precision(80)
    ln = conversion()
    print('number of single droplets/number of all droplets: ' + ', '.join('%.2f at w = %g' % (np.exp(ln(w)), w) for w in (10, 11, 12, 13, 14.5, 16)))
    E = Edge(3, 22)
    z = E.evaluate(*KNOWN[3])
    we, large = z['w'], small.large()
    leading = complex(Gas3D(contact='asymptotic').volume(we))
    print('barrier at the edge: |w| = %.2f, arg w = %.4f;  contact volume %.2f exp(%.2f i), from the leading terms of the contact distance alone %.2f exp(%.2f i)' % (
        abs(we), np.angle(we), abs(z['v']), np.angle(z['v']), abs(leading), np.angle(leading)))
    fits = {'one law, w >= 12': one_law()[0], 'with a term 1/w^2': small.fit(converted(12) + large, NEXT_ORDER), 'large droplets only': small.fit(large, LAW),
            'w >= 11': small.fit(converted(11) + large, LAW), 'w >= 13': small.fit(converted(13) + large, LAW), 'without the logarithm': small.fit(converted(12) + large, 'a1/w'),
            'without the conversion': small.fit(between(small.points(), 12, 24) + large, LAW)}
    print('activity at the edge divided by Y_c\n%-26s modulus        phase            C            c_1        chi^2' % '')
    for name, g in fits.items():
        y, e = continued(g, we)
        ratio = np.exp(y) / YC
        print('   %-22s %.2f(%.2f)    %+.2f(%.2f)    %5.1f(%.1f)    %5.1f(%.1f)    %.0f/%d' % (
            name, abs(ratio), abs(ratio) * e[0], np.angle(ratio), e[1], np.exp(g['t'][0]), np.exp(g['t'][0]) * g['error'][0], g['t'][1], g['error'][1], g['chi2'], g['ndf']))
    print('   further error from the contact distance: %.2f and %.2f' % (NUMBERS['contact']['error_modulus'], NUMBERS['contact']['error_phase']))
    g = fits['one law, w >= 12']
    print('   C(w) of the counted droplets: ' + ',  '.join('%.1f at w = %g' % (np.exp(g['t'][0] - np.log(w) / (3 * w) + g['t'][1] / w), w) for w in (12, 13, 14.5, 16, 24, 40)))
    Y = np.exp(continued(g, we)[0])
    polar = lambda q: '%.2f exp(%+.2f i)' % (abs(q), np.angle(q))
    print('(F_0 - F)/z at the edge, free of the contact distance, divided by p_c/Y_c = %.2f of hard spheres' % (E.pc / E.Yc))
    for name, options in (('z from the equation of state', {}), ('   w >= 11', dict(lowest=11)), ('   w >= 13', dict(lowest=13)), ('   with a term 1/w^2', dict(terms=3))):
        print('   %-32s %s' % (name, polar(z['Phi'] / np.exp(from_the_function(**options)(we)) / (E.pc / E.Yc))))
    print('   %-32s %s' % ('z from the counted droplets', polar(z['pressure'] / (Y / E.Yc))))
    weight = lambda f: lambda w: f(w) + 8 / 3 * np.log(w) - w + 0.5j * np.pi
    print('   %-32s %s' % ('z calculated to three loops', polar(z['Phi'] / np.exp(weight(ln_C)(we)) / (E.pc / E.Yc))))
    counted = lambda w: g['t'][0] - np.log(w) / (3 * w) + g['t'][1] / w
    print('gap exponent from Y = Y_c alone, number of droplets to one, two, three loops, and counted')
    for name, measured, s in (('constants of field theory', False, TENSION), ('constants measured in magnets', True, NUMBERS['barrier']['Sigma_xi2'][0])):
        print('   %-32s %s' % (name, ', '.join('%.4f' % gap_exponent(weight(f), measured) for f in (*(lambda w, n=n: ln_C(w, s=s, loops=n) for n in (1, 2, 3)), counted))))
    print('(F_0 - F)/z again, z of the equation of state at w = 14.5 and 16, continued to the edge with the variation of C(w)')
    for name, variation in (('of the counted droplets', lambda w: -np.log(w) / (3 * w) + g['t'][1] / w), ('of two loops', lambda w: ln_C(w, loops=2)), ('of three loops', ln_C), ('C(w) constant', lambda w: 0 * w)):
        print('      %-29s %s' % (name, polar(z['Phi'] / np.exp(normalized(variation)(we)) / (E.pc / E.Yc))))
    print('metastable direction at the same field: |Y| = %.3f' % abs(np.exp(continued(g, abs(we))[0])))
    second = []
    for g in (fits['one law, w >= 12'], fits['large droplets only']):                # Y = Y_c with the phases -pi and -3 pi
        w = [complex(mp.findroot(lambda w: mpc(continued(g, complex(w))[0]) - mp.log(-YC) + 1j * mp.pi * n, start, tol=1e-14)) for n, start in ((1, mpc(12, 5)), (3, mpc(13, 13)))]
        second.append((np.degrees(np.angle(w[1])) / 2, abs(w[0] / w[1])**0.5))
    print('next critical point: %s degrees behind the metastable direction, |h_2/h_edge| = %s' % tuple(', '.join('%.*f' % (k, q[i]) for q in second) for i, k in ((0, 1), (1, 3))))
