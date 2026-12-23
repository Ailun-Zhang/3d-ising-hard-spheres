#!/usr/bin/env python3
"""Does the equation of state of the three-dimensional Ising class know the critical pressure of hard spheres?  A quick test with NumPy only.

Input: the closed formula for the magnetization (critical_droplets/equation_of_state.py), which was fitted at real temperature and field; the barrier of a critical droplet,
w = 0.1002/y^2, where y is the reversed field in its natural unit; the contact distance d_c of two droplets.

Turn the field from the stable direction through the metastable states to the Yang-Lee edge h_e.  There the magnetization is M.  On the other route to h_e, with no metastable
states in between, it is M'.  The difference of the free energies is the pressure of the droplets:

    p = d_c^3 (F_0 - F) = d_c^3 int_0^(h_e) (M - M') dh.

Hard spheres of unit diameter have a critical point at a negative activity, with the pressure p_c = -0.2198(1).

The accuracy of a formula at real fields does not bound its error at complex ones.  edge_pressure.py in calculations/yang_lee_edge does the same with the numerical equation of state.

    python calculations/equation_of_state/hard_sphere_test.py          1 s
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets import hard_spheres
from critical_droplets.droplet import BARRIER
from critical_droplets.equation_of_state import BETA, GAP as DELTA, THETA_C, amplitudes, m

BARRIER, TENSION = BARRIER[3], 0.1028                                               # w = BARRIER/y^2;  TENSION = Sigma xi^2
CONTACT = (8.00 - 3.00j, -34.09 - 7.08j, 93.95 + 7.97j, -221.36 - 34.46j)           # d_c = 2R + c_0 + c_1/R + c_2/R^2 + c_3/R^3, lengths in units of xi

B, _, C_MINUS = amplitudes()                                                        # t = -1, c = 1:  M = B + C_MINUS h + ...
PHI = np.pi * (DELTA - 1.5)                                                         # the edge lies by this angle beyond the metastable direction
EDGE = THETA_C * (1 + THETA_C**2)**-DELTA                                           # modulus of h_e at t = -1


def magnetization(ln_h):
    """M/B at t = -1 along a path of complex fields that starts near h = 0:  h = theta/(theta^2 - 1)^Delta is solved by Newton steps from point to point"""
    theta, out = np.exp(-ln_h[0] / (2 * DELTA - 1)), []
    for target in ln_h:
        for _ in range(60):
            step = (np.log(theta) - DELTA * np.log(theta**2 - 1) - target) / (1 / theta - 2 * DELTA * theta / (theta**2 - 1))
            theta -= step * min(1, 0.1 * abs(theta) / max(abs(step), 1e-300))
        out.append(theta)
    theta = np.array(out)
    return m(theta) * (theta**2 - 1)**-BETA / B


def path(far, fraction):
    """ln h - ln(-1) from zero field to the edge: outward at the angle fraction*PHI beyond the metastable direction, on an arc to PHI, and back to the edge, away from the cut"""
    x, w = np.polynomial.legendre.leggauss(24)
    a, b = np.log(1e-5 * EDGE), np.log(far * EDGE)
    corners = np.concatenate([np.linspace(a, b, 49) - 1j * fraction * PHI, b - 1j * PHI * np.linspace(fraction, 1, 7)[1:],
                              np.log(EDGE) - 1j * PHI + np.log(far) * np.append(2.**-np.arange(1, 22), 0)])
    size = np.diff(corners)[:, None]
    return (corners[:-1, None] + size * (x + 1) / 2).ravel(), (size * w / 2).ravel()


def pressure(far=1.35, fraction=0.45):
    z, weight = path(far, fraction)
    y_edge = C_MINUS / B * EDGE * np.exp(-1j * PHI)                                 # reversed field in its natural unit, y = chi |h|/M_0
    w = BARRIER / y_edge**2
    long_way, short_way = magnetization(z - 1j * np.pi), magnetization(z + 1j * np.pi)
    integral = ((long_way - short_way) * C_MINUS / B * np.exp(z) * weight).sum()    # int (M - M')/M_0 dy
    R = np.sqrt(3 * w / (4 * np.pi * TENSION))                                      # radius of the critical droplet, w = (4 pi/3) TENSION R^2
    d_c = 2 * R + sum(c * R**-k for k, c in enumerate(CONTACT))
    return -6 * w / (np.pi * y_edge) * integral * (d_c / (2 * R))**3, w, d_c        # M_0 |h| (2R)^3 = 6 w/pi


if __name__ == '__main__':
    p, w, d_c = pressure()
    print('Yang-Lee edge: barrier w = %.2f exp(%.3f i), contact distance d_c = %.2f%+.2f i correlation lengths' % (abs(w), np.angle(w), d_c.real, d_c.imag))
    print('pressure of the droplets   p   = %.3f %+.3f i' % (p.real, p.imag))
    print('critical pressure of hard spheres %.4f' % hard_spheres.pc[3][0])
    others = [pressure(*q)[0] for q in ((1.7, 0.3), (1.2, 0.65))]
    print('two other paths: %s' % ',  '.join('%.4f %+.4f i' % (q.real, q.imag) for q in others))
