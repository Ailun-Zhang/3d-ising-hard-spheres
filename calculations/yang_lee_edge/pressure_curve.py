"""Pressure of the droplets against their activity, from the dilute gas to the Yang-Lee edge, in the units of the critical point of hard disks and hard spheres.  Nothing is adjusted.

    activity   Y = n d_c^d,              n: number of droplets per volume, d_c: contact distance of two droplets
    pressure   p = d_c^d (F_0 - F),      F_0 - F: difference of the free energy on the two routes to the same field

The path in the plane of the field is the one on which Y is a real multiple of its value at the edge.

d = 2: the known function of the Ising field theory (calculations/equation_of_state/function_2d.py), the exact number, and the mean contact distance of two fluctuating walls.
d = 3: the equation of state of calculations/exponents (as many coefficients as conditions, no smoothness assumed) for the exponents of the conformal bootstrap and the barrier a = 0.1002.  The number of droplets is
calculated to three loops, the contact distance from the attraction of two walls (calculations/droplets/contact/excluded_volume.py, with the constants measured in magnets).  Neither the pressure nor the activity nor the strength of the singularity at the edge is put in.  Mean over the orders 14 to 26.

    python calculations/yang_lee_edge/pressure_curve.py            1 min: d = 2, and d = 3 at three of the orders;  compared with the stored curves
    python calculations/yang_lee_edge/pressure_curve.py --all      3 min: all orders;  writes build/yang_lee_edge/pressure_curve.csv
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mpmath import mp

from calculations.exponents.direct import orders, solver
from calculations.exponents.inputs import make_gas
from calculations.yang_lee_edge.edge_pressure import exact, walls
from critical_droplets import hard_spheres
from critical_droplets.solver.edge import KNOWN, free_energy
from critical_droplets.solver.gas import Gas2D
from critical_droplets.solver.inputs import DATA, NUMBERS, low_priority, output

HEAD = 'd,Y/Y_edge,|Y/Y_c|,phase,|p/p_c|,phase\n'


def field_of(ln_activity, x, w):
    """barrier w at which the activity is x times that at the edge; start: w"""
    for _ in range(60):
        step = (ln_activity(w) - np.log(x)) / ((ln_activity(w * (1 + 1e-6)) - ln_activity(w * (1 - 1e-6))) / (2e-6 * w))
        w = w - step
        if abs(step) < 1e-11:
            return w
    raise RuntimeError('no convergence')


def two_dimensions(multiples):
    """Y/Y_c and p/p_c for the multiples of the activity at the edge"""
    E, a = exact(), NUMBERS['ising2d']['a']
    activity = lambda w: complex(Gas2D().ln_weight(mp.mpc(w))) + 2 * np.log(walls(w)[0])
    Phi, edge = free_energy(E, a, 2)
    w, out = edge, []
    for x in multiples:
        w = field_of(lambda w: activity(w) - activity(edge), x, w)
        out.append((np.exp(activity(w)) / hard_spheres.Yc[2][0], (Phi if x == 1 else free_energy(E, a, 2, w=w)[0]) * walls(w)[0]**2 / hard_spheres.pc[2][0]))
    return np.array(out)


def three_dimensions(multiples, J, s, W=13.0):
    """the same for d = 3, order J;  s: solver of calculations/exponents;  also the barrier |w_e| at the edge, and the contact volume p_c/[(2R)^3 (F_0 - F)] that hard spheres require there"""
    Delta, beta, a = KNOWN[3]
    for _ in range(12):                                                             # |w_e| for the known barrier a
        z = s.at(Delta, beta, W, J)
        W *= a / z['a']
        if abs(z['a'] / a - 1) < 1e-7:
            break
    F, gas = s.frame(Delta, beta), make_gas(3, z['a'], measured=True)
    number, volume = lambda w: complex(gas.logarithms(complex(w))[0]), lambda w: complex(gas.logarithms(complex(w))[2])
    activity, edge = lambda w: number(w) + volume(w), complex(z['w'])
    w, out = edge, []
    for x in multiples:
        w = field_of(lambda w: activity(w) - activity(edge), x, w)
        Phi = z['Phi'] if x == 1 else w * F.free_energy(z['density'], np.log(edge / w) / 2)                                                     # h/h_edge = (w_e/w)^(1/2)
        out.append((np.exp(activity(w)) / hard_spheres.Yc[3][0], Phi * np.exp(volume(w)) / hard_spheres.pc[3][0]))
    return np.array(out), W, z['volume']


if __name__ == '__main__':
    low_priority()
    stored = np.loadtxt(DATA / 'yang_lee_edge' / 'pressure_curve.csv', delimiter=',', skiprows=1)
    known = {d: stored[stored[:, 0] == d][::-1] for d in (2, 3)}
    multiples = known[2][:, 1]
    polar = lambda t, k: t[:, k] * np.exp(1j * t[:, k + 1])
    chosen = orders(3) if '--all' in sys.argv else (18, 21, 24)
    W, s = 13.0, solver(3, measured=True, largest=max(chosen))
    curves, required = {2: two_dimensions(multiples), 3: []}, []
    for J in chosen:
        y, W, volume = three_dimensions(multiples, J, s, W)
        curves[3].append(y)
        required.append(volume)
        print('d = 3, order %d:  at the edge  Y/Y_c = %.4f exp(%+.4f i),  p/p_c = %.4f exp(%+.4f i)' % (J, abs(y[0, 0]), np.angle(y[0, 0]), abs(y[0, 1]), np.angle(y[0, 1])), flush=True)
    curves[3] = np.mean(curves[3], 0)
    print('d = 3: contact volume (d_c/2R)^3 = p_c/[(2R)^3 (F_0 - F)] at the edge: %.2f exp(%+.2f i), modulus %.2f to %.2f, phase %+.2f to %+.2f' % (
        abs(np.mean(required)), np.angle(np.mean(required)), *np.sort(np.abs(required))[[0, -1]], *np.sort(np.angle(required))[[0, -1]]))
    print('  d  Y/Y_edge   Y/Y_c                   p/p_c                   hard spheres at |Y|, p/p_c    no exclusion')
    rows = []
    for d, name in ((2, 'disks'), (3, 'spheres')):
        slope, above = hard_spheres.Yc[d][0] / hard_spheres.pc[d][0], []
        for x, (Y, p) in zip(multiples, curves[d]):
            hard = hard_spheres.pressure(-min(abs(Y), 1) * abs(hard_spheres.Yc[d][0]), d) / hard_spheres.pc[d][0]
            above.append(abs(p) / hard - 1 if abs(Y) < 1 else 0)
            rows.append((d, x, abs(Y), np.angle(Y), abs(p), np.angle(p)))
            print('  %d   %.2f      %.4f exp(%+.4f i)    %.4f exp(%+.4f i)    %.4f                        %.4f' % (*rows[-1], hard, slope * abs(Y)))
        Y, p = curves[d][0]
        print('d = %d, edge:  Y/Y_c = %.3f exp(%+.3f i),  p/p_c = %.3f exp(%+.3f i);  largest difference to hard %s before the edge %.1f per cent;  no exclusion at Y = Y_c: %.3f' % (
            d, abs(Y), np.angle(Y), abs(p), np.angle(p), name, 100 * max(above, key=abs), slope))
    rows = np.array(rows)
    if '--all' in sys.argv:
        with open(output('yang_lee_edge/pressure_curve.csv'), 'w', encoding='utf-8', newline='\n') as f:
            f.write(HEAD + ''.join('%d,%g,%.5f,%.4f,%.5f,%.4f\n' % tuple(r) for r in rows[::-1]))
    print('largest difference to the stored curves: d = 2 %.0e, d = 3 %.0e' % tuple(max(abs(polar(rows[rows[:, 0] == d], k) - polar(known[d], k)).max() for k in (2, 4)) for d in (2, 3)))
