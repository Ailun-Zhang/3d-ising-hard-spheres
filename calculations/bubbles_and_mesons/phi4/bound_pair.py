"""Two bubbles joined by a bound pair of walls: level crossing in the phi^4 theory on a circle.

On a circle a bubble and its own image have the distance L.  If L is the distance of two bubbles with the strip in the n-th meson state, L = M_n/eps, the false vacuum can decay, and
its energy crosses that of the true vacuum with the meson.  In the phi^4 theory at g = 0.10 two walls bind, and the lightest meson is the bound pair, with the mass 1.51 M without a
field.  The first crossing therefore lies below the diameter 2M/eps of a bubble.

The program follows the lowest levels at a fixed field as functions of L.  The false vacuum is the excited state with the largest mean field.  Its slope is the energy difference eps
of the two vacua.  At a crossing the square of the gap is a parabola in L; its minimum is the crossing, and the mean energy of the two levels above the ground state there is the mass M_n.

    python calculations/bubbles_and_mesons/phi4/bound_pair.py              15 s: first crossing at the field for which 2 phi_0 h = 0.40 M^2
    python calculations/bubbles_and_mesons/phi4/bound_pair.py 0.30 0.50    1 min: at other fields
"""
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.bubbles_and_mesons.phi4.hamiltonian import FockSpace, Hamiltonian
from calculations.bubbles_and_mesons.phi4.walls import low_priority, stored, wall_mass

G, COARSE, FINE = 0.10, 10.0, 11.5                                                  # coupling; cutoffs for the scan and at the crossing


def levels(space, L, h, number):
    """lowest energies and mean fields"""
    H = Hamiltonian(space, L, G, h)
    e, X = H.lowest(number)
    return e, np.array([H.mean_field(x).real for x in X])


def first_crossing(strength):
    """energy difference, circumference, and mass at the first crossing; strength = 2 phi_0 h/M^2"""
    spectrum = stored()[G]
    M, h = wall_mass(spectrum), 0.0
    h = strength * M * M / (2 * spectrum[max(spectrum)]['field'])
    scan = []
    for L in np.arange(max(4.0, 1.2 / (strength * M)), min(4.2 / (strength * M), 15.5), 0.35):
        e, field = levels(FockSpace(L, COARSE), L, h, 8)
        k = int(np.argmax(field[1:])) + 1                                           # the false vacuum
        scan.append((L, k, e[k] - e[0]))
    eps = float(np.median(np.diff([x[2] for x in scan]) / np.diff([x[0] for x in scan])))
    a, b = next((a, b) for a, b in zip(scan, scan[1:]) if b[1] == a[1] + 1)
    lower, space = a[1], FockSpace((a[0] + b[0]) / 2, FINE)                         # a fixed set of states around the crossing

    def gap(L):
        e, _ = levels(space, L, h, lower + 4)
        return e[lower + 1] - e[lower], (e[lower] + e[lower + 1]) / 2 - e[0]
    s = minimize_scalar(lambda L: gap(L)[0], bounds=(a[0] - 0.35, b[0] + 0.35), method='bounded', options=dict(xatol=2e-3, maxiter=14))
    x = np.clip(1.2 * s.fun / eps, 0.01, 0.6) * np.array([-1, -0.5, 0, 0.5, 1])
    c = np.polyfit(x, [gap(s.x + y)[0] ** 2 for y in x], 2)
    L = s.x - c[1] / (2 * c[0])
    return M, eps, L, gap(L)[1]


if __name__ == '__main__':
    low_priority()
    print('phi^4 theory, g = %.2f:  2 phi_0 h/M^2   eps/M^2   mass of the bound pair M_0/M   crossing at L/(2M/eps)   eps L/M_0' % G)
    for strength in [float(x) for x in sys.argv[1:]] or [0.40]:
        M, eps, L, mass = first_crossing(strength)
        print('                            %.2f           %.4f    %.4f                         %.3f                     %.4f' % (strength, eps / M**2, mass / M, L * eps / (2 * M), eps * L / mass), flush=True)
