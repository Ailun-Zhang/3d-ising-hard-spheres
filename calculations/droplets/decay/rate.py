"""Decay rate of the false vacuum near the quantum critical point of the Ising class in 2 + 1 dimensions.

In imaginary time the ground state of a two-dimensional quantum magnet is the classical system in three dimensions; its critical droplet is the bounce of the false
vacuum.  With 2 |Im F| = A(w) w^(8/3) e^(-w)/(2R)^3 (imaginary_part.py) the velocity of the excitations and the correlation length drop out, and the rate per area is

    Gamma/A = (pi/6) A(w) a^(5/3) (M_0^2/chi) y^(-7/3) exp(-a/y^2),      w = a/y^2,   y = chi h/M_0      (hbar = 1),

M_0, chi: magnetization and static susceptibility per area in the ordered phase, h: field after the reversal.  In weak field A(w) tends to C = 14.9(1.9), and

    Gamma/A = K (M_0^2/chi) y^(-7/3) exp(-a/y^2),      K = (pi/6) C a^(5/3) = 0.17(2).

At stronger fields the rate is lower by the factor A(w)/C.  Part of it is the exclusion: single droplets have the amplitude C(w) = C exp[-ln(w)/(3w) - 6.0/w], C = 15.5, one law for all counted droplets
(calculations/yang_lee_edge/three_dimensions.py).  Range: y < 0.1; there the radius of the droplet is larger than 4.8 xi.  The function decay_rate(h, M0, chi) of the package (critical_droplets/droplet.py)
contains A(w) in closed form.  The rate on the square lattice: calculations/droplets/quantum_lattice/amplitudes.py.

Check in 1 + 1 dimensions: the same steps with the exact density give (epsilon/2 pi) exp(-pi m_k^2/epsilon), epsilon = 2 m h.  On the lattice of the quantum Ising chain
the exponent is an integral over the spectrum of two domain walls (S. B. Rutkevich, Phys. Rev. B 60, 14525 (1999)); it tends to pi m_k^2/epsilon at the critical point.

    python calculations/droplets/decay/rate.py
"""
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import quad

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets import decay_rate
from critical_droplets.solver.inputs import NUMBERS, barrier


def rate(w, A, a):
    """Gamma chi/(A M_0^2) at the barrier w"""
    return np.pi / 6 * A * a**(5 / 3) * (a / w)**(-7 / 6) * np.exp(-w)


def chain_exponent(hx):
    """lattice exponent of the quantum Ising chain divided by its continuum form pi m_k^2/(v epsilon), transverse field hx < 1"""
    top = abs(np.log(hx))
    area = 2 * quad(lambda k: 2 * np.sqrt(max((1 - hx)**2 - 4 * hx * np.sinh(k / 2)**2, 0)), 0, top)[0]
    return area / (np.pi * (2 * (1 - hx))**2 / (2 * 2 * np.sqrt(hx)))


if __name__ == '__main__':
    (a, da), (C, dC), q, law = barrier(), NUMBERS['droplet_density']['C'], NUMBERS['droplet_number'], NUMBERS['paper']['one_law']
    K = np.pi / 6 * C * a**(5 / 3)
    print('weak field: Gamma/A = %.2f(%.0f) (M_0^2/chi) y^(-7/3) exp(-%.4f/y^2)' % (K, 100 * K * np.hypot(dC / C, 5 / 3 * da / a), a))
    print('   w      y     R/xi   A(w)/C   Gamma chi/(A M_0^2)')
    worst = 0
    k = NUMBERS['barrier']['Sigma_xi2'][0] * NUMBERS['barrier']['chi_ratio'][0]
    for w, A in zip(q['w'][1:], q['A'][1:]):
        y = np.sqrt(a / w)
        print('%5g   %.4f   %.1f    %.2f       %.2e' % (w, y, k / y, A / law['C'][0], rate(w, A, a)))
        worst = max(worst, abs(decay_rate(y, 1, 1) / rate(w, A, a) - 1))
    print('exclusion at w = 10: %.2f' % (q['A'][q['w'].index(10)] / law['C'][0] * np.exp(np.log(10) / 30 - law['c1'][0] / 10)))
    print('function of the package, largest difference in per cent: %.1f' % (100 * worst))
    print('1 + 1 dimensions, lattice exponent/continuum exponent at transverse field 0.5, 0.8, 0.95, 0.99: ' + ', '.join('%.5f' % chain_exponent(h) for h in (.5, .8, .95, .99)))
