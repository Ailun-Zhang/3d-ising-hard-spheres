"""Two dimensions, imaginary coupling: the Yang-Lee edge of the phi^3 theory, and the Borel sum of the power series.

Edge.  The potential i (phi^3 + l phi), normal ordered at the mass one, has a gap for real l > l_0.  On a circle of the length R two levels approach each other near l_0, and at the critical point their distance
is (E_1 - E_0) R = 4 pi/5, because the operators of the Yang-Lee theory have the scaling dimensions 0 and -2/5.  The solution l_0(R) of this equation approaches l_0 like R^(-22/5): the leading irrelevant
operator has the dimension 4, and l scales with the power 12/5.

    l = 1/(12 b) - (3/8 pi) ln b  gives the coupling b = g^2/m^4 of the theory with the mass m at the edge.

Borel sum.  The energy density of the false vacuum has a real power series in b.  Its Borel function has a branch point at the action c of the bounce and grows like the square root at large argument.  With both
properties built in, a few coefficients give the complex energy: four published ones, and six more from perturbation theory in the truncated space (decay_rate.py).

    python calculations/false_vacuum/edge_2d.py            30 s
"""
import sys
from math import gamma
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.false_vacuum.decay_rate import ACTION, KNOWN, table
from calculations.false_vacuum.hamiltonian import FockSpace, Hamiltonian
from critical_droplets.solver.inputs import low_priority

MORE = (-4.4884, -33.287, -283.91, -2734.1, -29344., -347540.)                         # coefficients of b^5 ... b^10


def two_levels(space, l, operators, beyond):
    """the two levels with the smallest real part"""
    H = Hamiltonian(space, (1j, 0, 1j * l, 0), 1., 1.4, 1.4, -0.33j, operators=operators, beyond=beyond)
    A, chosen = H.block(900)
    e, V = np.linalg.eig(A)
    out = []
    for i in np.argsort(e.real)[:2]:
        x = np.zeros(H.shape[0] * H.shape[1], complex)
        x[chosen] = V[:, i] / np.linalg.norm(V[:, i])
        out.append(H.improve(A, chosen, x, e[i], 1e-9))
    return np.array(out)


def edge(R, cutoff):
    space = FockSpace(R, cutoff, reference=1.)
    given = space.operators(1.4), space.beyond(1.4)
    return brentq(lambda l: np.diff(two_levels(space, l, *given))[0].real * R - 4 * np.pi / 5, -0.29, -0.25, xtol=1e-6)


def borel(c, b, s=0., angle=0.7):
    """int dt e^(-t) t^s B(t b) along a ray beside the cut,  B(x) = sum c_n x^n/Gamma(n+1+s) = (1-w)^(-2(1+s)) (1+w)^(-1) sum d_k w^k,  x = 4 c w/(1+w)^2"""
    n, p = np.arange(len(c)), 2 * (1 + s)
    a = np.array([v / gamma(k + 1 + s) for k, v in enumerate(c)])
    w = 0.35 * np.exp(2j * np.pi * np.arange(512) / 512)
    f = np.polyval(a[::-1], 4 * ACTION * w / (1 + w)**2) * (1 - w)**p * (1 + w)
    d = np.array([np.mean(f * w**-k) for k in n])
    x, v = np.polynomial.legendre.leggauss(40)
    ends = np.concatenate([[0, .02, .1, .3], np.arange(.75, 40, .75)])
    t, v = (ends[:-1, None] + np.diff(ends)[:, None] * (x + 1) / 2).ravel() * np.exp(1j * angle), (np.diff(ends)[:, None] * v / 2).ravel() * np.exp(1j * angle)
    root = np.sqrt(1 - t * b / ACTION)
    w = (1 - root) / (1 + root)
    return np.sum(v * np.exp(-t) * t**s * np.polyval(d[::-1], w) * (1 - w)**-p / (1 + w))


if __name__ == '__main__':
    low_priority()
    R = np.array([5., 6., 7.])
    l = np.array([edge(r, cutoff) for r, cutoff in zip(R, (24, 22, 20))])
    print('Yang-Lee edge on a circle: ' + ', '.join('l_0(%g) = %.5f' % q for q in zip(R, l)))
    slope, limit = np.polyfit(R**-4.4, l, 1)
    b = brentq(lambda b: 1 / (12 * b) - 3 / (8 * np.pi) * np.log(b) - limit, 5, 20)
    print('extrapolated: l_0 = %.4f,  b = %.2f' % (limit, b))
    T = table()
    for b in (0.1, 0.2):
        values = np.array([borel((KNOWN + MORE)[:n + 1], b, s) for n in (9, 10) for s in (-0.25, 0., 0.25)])
        old = T[abs(T[:, 0] - b) < 1e-9][0]
        spread = max(np.ptp(values.real), np.ptp(values.imag)) / 2
        print('Borel sum at b = %.1f: e = %.6f %+.6f i, spread %.0e;  ground state %.6f %+.6f i' % (b, values.mean().real, values.mean().imag, spread, old[1], old[3]))
