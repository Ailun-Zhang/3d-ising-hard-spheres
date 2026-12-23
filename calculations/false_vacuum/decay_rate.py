"""Decay rate of the false vacuum of phi^3 theory in two dimensions, per unit length and time, at weak and strong coupling.

    V = m^2 phi^2/2 + G phi^3,  normal ordered at m,      b = G^2/m^4,      Gamma = 2 m^2 |Im e(b)|,      e: energy density in units m^2.

In the direction pi/4 of complex space the false vacuum is the ground state of an equilibrium theory (hamiltonian.py).  Its energy density does not depend on the direction, on the size of the circle, or on the
cutoff.  All results: data/false_vacuum/rate.csv.  The errors are the spread over these choices.

Two couplings with the same value of  l(b) = -1/(12 b) - (3/8 pi) ln b  belong to one theory with two different normal orderings, and Gamma/G is the same for both.  l has its maximum at b = 2 pi/9.  So the
rate at all stronger couplings follows from that at weaker ones, and Gamma/G is stationary at 2 pi/9.

At weak coupling Im e is smaller than the errors that the cutoff causes in the coefficients of the power series of e.  The coefficients are real, and those of the truncated theory follow from perturbation
theory in the same space (`series`).  Without their sum the imaginary part remains.

    python calculations/false_vacuum/decay_rate.py                      40 s: the false vacuum at b = 0.1 and 0.2 in three directions, the table, the test at 2 pi/9
    python calculations/false_vacuum/decay_rate.py --run 0.5 1.5        these couplings with a higher cutoff (1 min each)
    python calculations/false_vacuum/decay_rate.py --weak 0.05 0.08     weak coupling (2 min)
"""
import sys
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq, minimize_scalar

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.false_vacuum.hamiltonian import FockSpace, false_vacuum, windings
from critical_droplets.solver.inputs import DATA, low_priority

ACTION, PREFACTOR, TWO_LOOPS = 0.86119924, 0.1245841, -0.3636                       # bounce.py
KNOWN = (0., -0.0445288980, -0.037804619, -0.14168986, -0.7158909)                  # coefficients of e(b): M. Serone, G. Spada, G. Villadoro, JHEP 05 (2019) 047, Table 6
TOP = 2 * np.pi / 9


def table():
    """b, Re e, error, Im e, error, mass of a particle in the false vacuum (real and imaginary part, error)"""
    return np.loadtxt(DATA / 'false_vacuum' / 'rate.csv', delimiter=',', skiprows=1)


def semiclassical(b):
    """rate of independent bubbles to one loop, in units m^2"""
    return PREFACTOR / b * np.exp(-ACTION / b)


def logarithm(b):
    return -1 / (12 * b) - 3 / (8 * np.pi) * np.log(b)


def other(b):
    """the weaker coupling that describes the same theory"""
    return b if b <= TOP else brentq(lambda x: logarithm(x) - logarithm(b), 0.03, TOP)


def rate(T=None):
    """Gamma/G as a function of b, from the table for b <= 2 pi/9 and the relation between two couplings"""
    T = table() if T is None else T
    b, im = T[T[:, 0] < 0.6982][:, [0, 3]].T
    spline = CubicSpline(np.log(b), np.log(-2 * im * b) + ACTION / b)
    weak = lambda b: np.exp(spline(np.log(b)) - ACTION / b) / b**1.5
    return lambda b: weak(other(b))


def series(space, angle, order):
    """Coefficients of b^n in the energy density in the truncated space: Rayleigh-Schroedinger perturbation theory in G around the free field of mass one, with the same terms for the states above the cutoff,
    without the effect of a particle that goes around the circle"""
    a, R = np.radians(angle), space.R
    turn, m, size = np.exp(2j * a), np.exp(1j * a), 3 * order + 2
    square, cube, energies = space.operators(m)
    pairs, triples, moved = space.beyond(m)
    n = np.arange(size + 3)
    lower = np.zeros((size + 4, size + 4), complex)
    lower[n, n + 1] = np.sqrt((n + 1) / (2 * R * m))
    x, half, I = lower + lower.T, 1 / (2 * R * m), np.eye(size + 4)                 # zero mode
    cut = lambda A: A[:size, :size]
    X, first = cut(x), turn * R * cut(x @ x @ x - 3 * half * x + 3 * windings(R * m, 0) / np.pi * x)
    second = -9 * turn**2 * R * cut(x @ x - half * I)
    V1 = lambda Y: turn * (3 * (square @ Y) @ X.T + cube @ Y) + Y @ first.T
    V2 = lambda Y: (pairs[:, None] * Y) @ second.T - turn**2 * R * triples[:, None] * Y - 9 * turn**2 * (moved @ Y)
    free = energies[:, None] + m * np.arange(size)

    def levels(k):
        """expansion of the energy of the state with k particles at rest"""
        gap = free[0, k] - free
        gap[0, k] = 1
        states, E = [np.zeros((space.size, size), complex)], [free[0, k]]
        states[0][0, k] = 1
        for n in range(1, 2 * order + 1):
            v = V1(states[-1]) + (V2(states[-2]) if n > 1 else 0)
            E.append(v[0, k])
            for j in range(1, n):
                v = v - E[j] * states[n - j]
            v = v / gap
            v[0, k] = 0
            states.append(v)
        return np.array(E)[::2]
    vacuum, one = levels(0), levels(1)
    vacuum[0] = -m / np.pi * windings(R * m, 1)
    points = 0.02 * np.exp(2j * np.pi * np.arange(128) / 128)                       # contribution of the circling particle, expanded in b
    mass = np.polyval((one - vacuum - (free[0, 0] - vacuum[0]) * (np.arange(order + 1) == 0))[::-1], points)
    circling = np.array([M / np.pi * windings(M * R, 1) for M in mass])
    return (vacuum + np.array([np.mean(circling * points**-n) for n in range(order + 1)])) / (R * turn)


def weak_coupling(couplings, angle=22.5, R=10, cutoff=20, order=16):
    space = FockSpace(R, cutoff)
    c = series(space, angle, order)
    print('coefficients of b, b^2, ... in the truncated space: ' + ', '.join('%.5g' % q.real for q in c[1:9]) + '\n                                    known values:   ' + ', '.join('%.5g' % q for q in KNOWN[1:]))
    T = table()
    for b in couplings:
        e = false_vacuum(b, angle, R, cutoff, space, tolerance=1e-11)[0]
        powers = b**np.arange(order + 1)
        last = 3 + int(np.argmin(abs(c.imag[3:min(int(round(ACTION / b)), order) + 1]) * powers[3:min(int(round(ACTION / b)), order) + 1]))      # where the spurious imaginary part of the terms is smallest
        im = (e - np.sum((c * powers)[:last + 1])).imag
        old = T[abs(T[:, 0] - b) < 1e-9]
        print('b = %g:  Im e = %.4e%s,  rate/semiclassical rate %.4f, to two loops %.4f' % (b, im, ', stored %.4e(%.0e)' % (old[0][3], old[0][4]) if len(old) else '', -2 * im / semiclassical(b), 1 + TWO_LOOPS * b), flush=True)


if __name__ == '__main__':
    low_priority()
    T = table()
    if '--weak' in sys.argv:
        weak_coupling([float(x) for x in sys.argv[sys.argv.index('--weak') + 1:]])
        sys.exit()
    run = [float(x) for x in sys.argv[sys.argv.index('--run') + 1:]] if '--run' in sys.argv else [0.1, 0.2]
    settings = [(30, 8, 24), (45, 9, 22)] if '--run' in sys.argv else [(45, 9, 18), (30, 8, 20), (0, 8, 20)]                                    # direction in degrees, m R, cutoff/m
    if any(b > 0.99 for b in run):
        settings = [(30, 6, 30), (45, 6, 30)]                                       # shorter correlation length
    worst = 0
    print('  b     direction   m R  cutoff/m   energy density e          next level   levels below   difference to the table')
    for angle, R, cutoff in settings:
        space = FockSpace(R, cutoff)
        for b in run:
            e, M, gap, below = false_vacuum(b, angle, R, cutoff, space)
            old = T[abs(T[:, 0] - b) < 1e-5]
            difference = abs(e - complex(old[0][1], old[0][3])) if len(old) else np.nan
            worst = max(worst, difference if len(old) else 0)
            print('  %-5g %4.1f deg    %g    %-6g    %.7f %+.7f i   %+.2f m         %d           %.0e' % (b, angle, R, cutoff, e.real, e.imag, gap.real, below, difference), flush=True)
    print('largest difference to the table %.0e' % worst)
    print('\n   b        Im e           Gamma/G      Gamma/semiclassical   to two loops')
    for b, _, _, im, *_ in T:
        print('  %.4f   %.5e   %.5f       %s' % (b, im, -2 * im / np.sqrt(b), '%.4f                %.4f' % (-2 * im / semiclassical(b), 1 + TWO_LOOPS * b) if b < 0.7 else '(stronger coupling than 2 pi/9)'))
    gap = (T[:, 5] - T[:, 6]) / 2**0.5                                              # Re m_1 e^(i pi/4)
    print('direction pi/4: the next level lies at least %.2f m higher, at b = %.3g' % (gap.min(), T[gap.argmin(), 0]))
    R = rate(T)
    print('largest rate: Gamma = %.4f G at b = 2 pi/9 = %.4f' % (R(TOP), TOP))
    k = (T[:, 0] > 0.29) & (T[:, 0] < 3.1)                                          # without the relation: polynomial in ln b through the calculated values on both sides
    p = np.polyfit(np.log(T[k, 0]), -2 * T[k, 3] / np.sqrt(T[k, 0]), 7)
    print('maximum of the calculated values, without the relation: b = %.3f' % np.exp(minimize_scalar(lambda x: -np.polyval(p, x), bounds=(-0.8, 0.2), method='bounded').x))
    strong = T[T[:, 0] > 0.7]
    print('stronger couplings, calculated rate/rate at the corresponding weaker coupling - 1: ' + ', '.join('%+.4f at b = %.3g' % (-2 * q[3] / np.sqrt(q[0]) / R(q[0]) - 1, q[0]) for q in strong))
