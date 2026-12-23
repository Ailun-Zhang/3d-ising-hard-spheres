"""The pressure of the droplets at the Yang-Lee edge for the known exponents, p = d_c^d (F_0 - F), divided by the critical pressure p_c of hard spheres.

(a) Solutions of the equation of state of successive orders with four laws of the droplets (critical_droplets/solver/edge.py), d = 3 and d = 2.
(b) Two dimensions, known function of the Ising field theory: pressure at the edge, with one correction of the contact after the other; free energy in the metastable
    direction against the weight of one droplet; strength of the singularity.  The contact distance of fluctuating walls has the variance v lambda^(4/3), lambda = pi/w, in units
    of R^2.  To first order it changes the coefficients of the pressure, b_k -> b_k (1 + S_k V), V = v lambda^(4/3)/(1 + mu)^2.  Smooth deformations of the droplets change the
    pressure by the factor 1 - lambda p/[4 (1 + mu)^2].
(c) Three dimensions: volume (d_c/2R)^3 that one droplet denies to another, as required by the pressure and by the strength of the singularity;  the quotient of both, which does not contain it.

    python calculations/yang_lee_edge/edge_pressure.py              orders 18 ... 22 (d = 3) and 12 ... 16 (d = 2), and the known function in d = 2 (1 min)
    python calculations/yang_lee_edge/edge_pressure.py --table      orders 14 ... 26 and 8 ... 20 (2 min) -> build/yang_lee_edge/by_order.csv
"""
import sys
from pathlib import Path
from types import SimpleNamespace

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mpmath import mp

from calculations.yang_lee_edge.hard_spheres import pressure
from critical_droplets.solver.edge import KNOWN, UNIT, Edge, free_energy
from critical_droplets.solver.gas import Gas2D
from critical_droplets.solver.inputs import NUMBERS, output
from critical_droplets.solver.linear_system import set_precision
from calculations.droplets.contact.hard_sphere_response import pressure_change
from calculations.equation_of_state.function_2d import B_EXACT, CHI, Reference

polar = lambda z: '%.3f exp(%+.3f i)' % (abs(z), np.angle(z))


def by_order(complete=False):
    table = []
    for d, orders, laws in ((3, range(14, 27, 2) if complete else (18, 20, 22), ('one droplet', 'gas', 'counted', 'none')), (2, range(8, 21, 2) if complete else (12, 14, 16), ('one droplet', 'exact', 'none'))):
        print('d = %d, p/p_c at the edge (C+/C-)\n order  ' % d + ''.join('%-34s' % n for n in laws))
        E = {n: Edge(d, n_max, law=n) for n in laws for n_max in [max(orders)]}
        system = E[laws[0]].system(*KNOWN[d][:2])
        for e in E.values():                                                        # the linear system does not depend on the law
            e.systems = {k: system for k in E[laws[0]].systems}
        volumes = []
        for J in orders:
            row = []
            for n in laws:
                try:
                    z = E[n].evaluate(*KNOWN[d], order=J)
                    row.append('%s  (%.4f)' % (polar(z['pressure']), z['solution']['U2']))
                    table.append((d, J, n, z['solution']['U2'], z['pressure'].real, z['pressure'].imag, z['strength'].real, z['strength'].imag))
                    if d == 3 and n != 'none' and 18 <= J <= 24:
                        volumes.append((E[n].pc / z['Phi'], z['v'] / z['strength'], z['v'], z['strength'] / z['pressure'], -z['Phi'], z['G']))
                except (RuntimeError, ArithmeticError):
                    row.append('no convergence')
            print('  %2d    ' % J + ''.join('%-34s' % r for r in row), flush=True)
        if volumes:
            mean, spread = np.mean(volumes, 0), np.ptp(np.abs(volumes), 0) / 2
            print('volume (d_c/2R)^3 at the edge, orders %d ... %d:  from the pressure %s,  from the strength of the singularity %s,  two droplets in contact %s' % (18, min(24, max(orders)), *map(polar, mean[:3])))
            print('strength/pressure, free of the contact distance: %s;  (2R)^3 (F - F_0) = %.4f(%.0f) exp(%+.3f i),  |G| = %.3f(%.0f)' % (polar(mean[3]), abs(mean[4]), 1e4 * spread[4], np.angle(mean[4]), abs(mean[5]), 1e3 * spread[5]))
    if complete:
        with open(output('yang_lee_edge/by_order.csv'), 'w', newline='\n') as f:
            f.write('d,order,law,C+/C-,Re p/p_c,Im p/p_c,Re strength,Im strength\n')
            f.writelines('%d,%d,%s,%.6f,%.5f,%.5f,%.5f,%.5f\n' % r for r in table)


def exact():
    """the known function in d = 2 in the form of a solution (function.EquationOfState), units c = 1"""
    q = Reference()
    beta, Delta = 1 / 8, 15 / 8
    s2 = 1 / (2 * Delta - 1)
    return SimpleNamespace(beta=beta, Delta=Delta, m=q.m, solution=dict(B=B_EXACT * q.c**beta, Cm=CHI * q.c**(beta - Delta)), system=SimpleNamespace(g=SimpleNamespace(Xc=s2**0.5 * (1 + s2)**-Delta)), reference=q)


def walls(w):
    """1 + mu, variance V of the contact distance divided by (1 + mu)^2, lambda"""
    q = NUMBERS['ising2d']
    lam = np.pi / w
    u = 1 + q['mu1'] * lam**(2 / 3) + q['mu3'] * lam**(4 / 3)
    return u, q['v3'] * lam**(4 / 3) / u**2, lam


def disks(Y, w, u=None):
    """pressure of hard disks with fluctuating contact at the activity Y = z (mean contact distance)^2: without and with the variance, and with smooth deformations.
    u: mean contact distance divided by 2R, default: the theory"""
    q, (theory, V, lam) = NUMBERS['ising2d'], walls(w)
    if u is None:
        u = theory
    V *= (theory / u)**2
    shifted = Y * np.exp(q['Cv'] * V)                                               # part of the response that is linear in k
    p = complex(pressure(shifted)) + V * pressure_change(q['response'], q['Cv'], shifted, 2)
    return complex(pressure(Y)), p, p * (1 - lam * p / (4 * u**2))


def two_dimensions():
    E, a, pc = exact(), NUMBERS['ising2d']['a'], NUMBERS['hard_spheres']['pc_d2'][0]
    Phi, w = free_energy(E, a, 2)
    edge_phi, edge_barrier = Phi, w
    u, V, lam = walls(w)
    print('d = 2, known function: (2R)^2 (F_0 - F) = %.4f exp(%.3f i) at the edge, w = %.3f%+.3f i, (1 + mu)^2 = %s' % (abs(Phi), np.angle(Phi), w.real, w.imag, polar(u**2)))
    Yc = NUMBERS['hard_spheres']['Yc_d2'][0]
    _, variance, all_ = disks(Yc * np.exp(-NUMBERS['ising2d']['Cv'] * V), w)        # the disks are critical at Y exp(C_v V) = Y_c
    for name, v, p in (('sharp contact', 1, pc), ('mean contact distance', u**2, pc), ('and its variance', u**2, variance), ('and smooth deformations', u**2, all_)):
        print('   %-26s p/p_c = %s' % (name, polar(Phi * v / p)))
    print('   %-26s p/p_c = %s' % ('volume v of the gas law', polar(Phi * complex(Gas2D().volume(w)) / pc)))
    Cv, z = NUMBERS['ising2d']['Cv'], complex(mp.exp(Gas2D().ln_weight(mp.mpc(w))))                                                                    # z: weight of one droplet in the area (2R)^2
    print('   fluctuations of the contact at second order change the critical pressure by the factor %s, if d_c is defined by the critical activity' % polar(all_ / pc * np.exp(Cv * V)))
    print('   free of the contact distance: (F_0 - F)/z = %s, disks %s (without fluctuations %.3f), ratio %s' % (*map(polar, (Phi / z, all_ / Yc * np.exp(Cv * V))), pc / Yc, polar(Phi / z * Yc / all_ * np.exp(-Cv * V))))
    Phi, w = free_energy(E, a, 2, turn=0.)
    print('   metastable direction, w = %.2f: free energy divided by the weight of one droplet %.3f' % (w.real, abs(Phi) / abs(complex(mp.exp(Gas2D().ln_weight(mp.mpc(w)))))))
    # strength of the singularity: density on the cut r = (1 + s^2)^(1/8) (1 - x)^(-1/6) [r_0 + r_1 (1 - x)^(5/6) + r_2 (1 - x) + ...], x = |h|/|h_edge|;  |G| = r_0/(B sin(pi/3))
    s, r = E.reference.density()
    x = s * (1 + s * s)**-E.Delta / E.system.g.Xc
    k = (s > (2 * E.Delta - 1)**-0.5 * (1 + 1e-6)) & (1 - x > 1e-7) & (1 - x < 0.03)
    A = np.stack([(1 - x[k])**e for e in (0, 5 / 6, 1, 5 / 3, 11 / 6)], 1)
    r0 = np.linalg.lstsq(A, r[k] * (1 + s[k]**2)**-E.beta * (1 - x[k])**(1 / 6), rcond=None)[0][0]
    gas = Edge(2)
    G = 1j * np.exp(-1j * np.pi * (1 / 3 + E.beta)) * r0 / (E.solution['B'] * np.sin(np.pi / 3))                                                      # edge.strength with sigma = -1/6
    hard = np.pi * 5 / 6 * gas.Ap * gas.steepness(edge_barrier)**(5 / 6) / (UNIT[2] * edge_barrier)                                                    # G v for hard disks
    print('   strength of the singularity |G| = %.3f;  gas of droplets %.3f' % (abs(G), abs(hard / complex(gas.gas.volume(edge_barrier)))))
    print('   strength/pressure, free of the contact distance: %s' % polar(G / hard * pc / edge_phi))


if __name__ == '__main__':
    set_precision(80)
    if '--table' in sys.argv:
        by_order(complete=True)
    else:
        by_order()
        two_dimensions()
