"""Universal amplitude ratios of the three-dimensional Ising class from the known exponents and the barrier of the critical droplet.

The equation of state is solved for the known beta and Delta with the leading decay law  Im F ~ S X^(-7/3) exp(-A/X^2)  on the metastable side.
The barrier A = a (B/C-)^2 is put in, the amplitude S of the law is an unknown of the linear system.  No amplitude ratio is used.

    U2 = C+/C-;   Rchi = C+ B^(delta-1)/B_c^delta;   chi_max = max_t chi(t, h)/chi(0, h);   v3 = -C3- B/(C-)^2;   R4m = C4- B^2/(C-)^3;   A_ratio = A+/A-;   z_edge: position |z_c| of the Yang-Lee edge
    R4p = -C4+ B^2/(C+)^3;   r6 = 10 - C6+ C+/(C4+)^2;   Rc = alpha A+ C+/B^2;   f(z) = 1 + q1 z + q2 z^2 + ...;   z_max: position of chi_max;   z_hat = |z_c| Rchi^(-1/gamma)

    python calculations/equation_of_state/ratios_3d.py          20 s: table, errors by origin, comparison with the simulation
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mpmath import mpf

from critical_droplets.solver.function import EquationOfState
from critical_droplets.solver.gas import Gas3D, num, single_droplets
from critical_droplets.solver.inputs import NUMBERS, PAPER, barrier
from critical_droplets.solver.linear_system import Geometry, System, set_precision

ORDER = 20


def edge_powers(sigma=None, omega='1.613'):
    s = num(NUMBERS['edge']['sigma'][0]) if sigma is None else mpf(sigma)
    return s, s + mpf(omega) * (1 + s) / 3


def system(order=ORDER, powers=None):
    e = NUMBERS['ising3d']
    return System(num(e['beta']), Geometry(num(e['Delta'])), powers or edge_powers(), order_max=order)


def solve(S, a, order=ORDER, density=None):
    """density = (C, shape): full law of the gas with this density; None: leading law with free amplitude.  A = a (B/C-)^2 by iteration."""
    ratio = mpf('4.29')
    for _ in range(12):
        A = mpf(repr(a)) * ratio**2
        S.set_droplets(single_droplets(A) if density is None else Gas3D(*density).bind(A))
        r = S.solve(order, free=density is None)
        new = mpf(r['B']) / mpf(r['Cm'])
        if abs(new / ratio - 1) < 1e-11:
            return r
        ratio = new
    raise RuntimeError('no convergence of the barrier')


def table(a, da):
    """central values and the changes under variations of the input"""
    set_precision(70)
    S = system()
    full = lambda S, r: EquationOfState(S, r).ratios()
    center = full(S, solve(S, a))
    d = NUMBERS['droplet_density']
    C, shape = np.exp(d['fits'][1][0]), 'count, fit 2'
    changes = {'barrier': full(S, solve(S, a + da)), 'order 18': full(S, solve(S, a, 18)), 'counted density, full law of the gas': full(S, solve(S, a, density=(C, shape)))}
    S = system(powers=edge_powers(sigma=num(NUMBERS['edge']['sigma'][0]) + num(NUMBERS['edge']['sigma'][1])))
    changes['exponent of the edge'] = full(S, solve(S, a))
    S = system(powers=edge_powers(omega='2.0'))
    changes['next power at the edge'] = full(S, solve(S, a))
    return center, {k: {q: v[q] - center[q] for q in center} for k, v in changes.items()}


NAMES = (('U2', 'Rchi', 'chi_max', 'v3', 'R4m', 'A_ratio', 'z_edge'), ('R4p', 'r6', 'Rc', 'q1', 'q2', 'z_max', 'z_hat'))

if __name__ == '__main__':
    a, da = barrier()
    center, changes = table(a, da)
    for names in NAMES:
        line = lambda text, values, form='%10.5f': print('%-44s' % text + ' '.join(form % v for v in values))
        print('%-44s' % '' + ' '.join('%10s' % n for n in names))
        line('computed, a = %.4f(%.0f)' % (a, da * 1e4), [center[n] for n in names])
        for k, v in changes.items():
            line('   change: ' + k, [v[n] for n in names], '%+10.5f')
        line('   all changes in quadrature', [np.sqrt(sum(v[n]**2 for v in changes.values())) for n in names])
        line('printed in the paper', [PAPER['ratios'][n][0] for n in names], '%10.6g')
        line('   its error', [PAPER['ratios'][n][1] for n in names], '%10.2g')
        simulation = PAPER['ratios_simulation']
        line('simulation', [simulation[n][0] if n in simulation else np.nan for n in names], '%10.6g')
        line('   its error', [simulation[n][1] if n in simulation else np.nan for n in names], '%10.2g')
