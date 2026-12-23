"""How accurate is the direct solution?  A test in two dimensions, where the equation of state is known.

The exact exponents and the exact barrier are put in, and the function of direct.py is compared with the known one at the Yang-Lee edge: the difference F_0 - F of the free energies on the two routes, and the
strength |G| of the singularity.  The four equations are stiff, so that these errors move the solution for the exponents by 0.0004 only (direct.py 2).

    python calculations/exponents/exact_exponents.py            10 s
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.exponents.direct import RANGE, solver
from calculations.yang_lee_edge.edge_pressure import exact
from critical_droplets.solver.edge import free_energy
from critical_droplets.solver.inputs import NUMBERS

G = 0.9356                                                                          # strength of the singularity in the field theory (calculations/yang_lee_edge/edge_pressure.py)

if __name__ == '__main__':
    a, s = NUMBERS['ising2d']['a'], solver(2)
    Phi, edge = free_energy(exact(), a, 2)
    print('exact:     |w_e| = %.4f,  (2R)^2 |F_0 - F| = %.4f,  |G| = %.4f' % (abs(edge), abs(Phi), G))
    for J in range(RANGE[2][0], RANGE[2][1] + 1):
        W = abs(edge)
        for _ in range(6):                                                          # |w_e| for the exact barrier
            z = s.at(1.875, 0.125, W, J)
            W *= a / z['a']
        q, strength = z['Phi'] / Phi, abs(z['amplitude'] / np.sin(2 * np.pi * s.spheres['sigma']))
        print('order %d:  |w_e| = %.4f,  (2R)^2 |F_0 - F| = %.4f (%+.1f %%, phase %+.3f),  |G| = %.4f (%+.1f %%),  C+/C- = %.3f, exact 37.694' % (J, z['W'], abs(z['Phi']), 100 * (abs(q) - 1), np.angle(q), strength, 100 * (strength / G - 1), z['ratio']))
