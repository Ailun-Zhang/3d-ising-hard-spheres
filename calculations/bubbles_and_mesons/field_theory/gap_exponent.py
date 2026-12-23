"""Gap exponent of the two-dimensional Ising model from the critical point of hard disks, in one line.

If the phase of the energy difference eps of the two vacua grows, the bubbles become dense.  Their gas is critical when its activity is that of hard disks at their critical point,

    z(eps) A(eps)/pi = Y_c = -0.1946,        z = -(i eps/2 pi) exp(-pi m_q^2/eps),

with the weight z of a bubble and the area A that two bubbles exclude (gas_of_bubbles.py).  This is the Yang-Lee edge of the magnet.  The phase of the magnetic field there is
pi (Delta - 3/2), because the free energy is real on the imaginary axis of the field above T_c.  Exact: Delta = 15/8.

    python calculations/bubbles_and_mesons/field_theory/gap_exponent.py            1 s
"""
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import root

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.bubbles_and_mesons.field_theory.gas_of_bubbles import critical_point, one_bubble, size
from calculations.bubbles_and_mesons.field_theory.mesons import energy_difference, pi

YC = critical_point(2)[0]


def edge(mesons, walls=True):
    """lambda = 2 M_0 h/m^2 at the edge; walls: with the effect of the field on the mass of a wall and with the series of eps in the field, otherwise eps = lambda, m_q = m"""
    def condition(x):
        lam = complex(*x)
        eps = energy_difference(lam) if walls else lam
        y = one_bubble(eps, walls) * size(eps, mesons) / YC
        return [y.real - 1, y.imag]
    return complex(*root(condition, [0.197, 0.475], tol=1e-12).x)


if __name__ == '__main__':
    print('hard disks: Y_c = %.4f\n\nexcluded area                         |lambda| at the edge    Delta' % YC)
    for name, mesons, walls in (('size of a bubble', False, True), ('distances of the bubbles from mesons', True, True), ('size of a bubble, m_q = m', False, False)):
        lam = edge(mesons, walls)
        print('%-37s %.4f                  %.4f' % (name, abs(lam), 1.5 + np.angle(lam) / pi))
    print('exact                                 0.5142                  1.8750')
