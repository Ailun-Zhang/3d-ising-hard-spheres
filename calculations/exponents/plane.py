"""Which exponents belong to the gas?  The four equations at the Yang-Lee edge over the plane of trial exponents in three dimensions (figure 3 of paper 1).

For every pair Delta, beta the equation of state is constructed with the barrier a = 0.1016 of the solution (direct.py) and with the number of droplets to three loops.  At the edge it implies four numbers that vanish if
the droplets have the critical point of hard spheres (solve.py):

    ln|R|, arg R      pressure of the droplets divided by their number
    ln|Q|, arg Q      strength of the singularity divided by the pressure

Each of them vanishes on a line.  The four lines meet at the solution.

    python calculations/exponents/plane.py             1 s: the points where the lines cross, from the stored grid (data/exponents/plane.csv)
    python calculations/exponents/plane.py --check     1 min: five points of the grid again
    python calculations/exponents/plane.py --run       30 min: the whole grid, written to build/exponents/plane.csv
"""
import csv
import sys
from pathlib import Path

import numpy as np
from scipy.interpolate import RectBivariateSpline
from scipy.optimize import fsolve

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.exponents.direct import CENTRAL, known, result, solver, stored
from critical_droplets.solver.inputs import DATA, low_priority, output

BARRIER, DELTA, BETA = 0.1016, np.linspace(1.549, 1.577, 15).round(3), np.linspace(0.304, 0.344, 11).round(3)
CHECK = ((1.563, 0.328), (1.557, 0.32), (1.569, 0.32), (1.557, 0.336), (1.569, 0.336))
NAMES = ('ln|R|', 'arg R', 'ln|Q|', 'arg Q')


def equations(s, Delta, beta, W=13.):
    """the four numbers and |w_e| for the barrier BARRIER;  s: solver of direct.py, W: start"""
    x, miss = [np.log(W)], []
    for _ in range(20):
        s.a = BARRIER
        z = s.at(Delta, beta, np.exp(x[-1]), CENTRAL[3])
        miss.append(np.log(z['a'] / BARRIER))
        if abs(miss[-1]) < 1e-8:
            return z['equations'], z['W']
        x.append(x[-1] - miss[-1] * (1 if len(x) == 1 else (x[-1] - x[-2]) / (miss[-1] - miss[-2])))
    raise RuntimeError('no convergence')


def read(file=DATA / 'exponents' / 'plane.csv'):
    """(Delta, beta) -> four numbers;  nan where the barrier is not reached"""
    return {(float(r['Delta']), float(r['beta'])): np.array([float(r[k] or 'nan') for k in NAMES]) for r in csv.DictReader(open(file, encoding='utf-8'))}


def grid(rows=None):
    """the four numbers on the grid [Delta, beta, number];  the phases are continued from the solution outward, missing points at the rim interpolated in beta"""
    rows = rows or read()
    F, i, j = np.array([[rows[x, y] for y in BETA] for x in DELTA]), np.argmin(abs(DELTA - 1.563)), np.argmin(abs(BETA - 0.328))

    def continued(line):
        there = np.isfinite(line)
        line[there] = np.unwrap(line[there])
    for k in (1, 3):
        for line in (F[i, j:, k], F[i, j::-1, k], *(F[part, n, k] for n in range(len(BETA)) for part in (slice(i, None), slice(i, None, -1)))):
            continued(line)
    for k in range(4):
        for line in F[:, :, k]:
            there = np.isfinite(line)
            line[~there] = np.interp(BETA[~there], BETA[there], line[there])
    return F


def surfaces(rows=None):
    """the four numbers as functions of Delta and beta"""
    return [RectBivariateSpline(DELTA, BETA, f) for f in np.moveaxis(grid(rows), 2, 0)]


if __name__ == '__main__':
    if '--run' in sys.argv or '--check' in sys.argv:
        low_priority()
        s, points = solver(3, largest=CENTRAL[3]), CHECK if '--check' in sys.argv else [(x, y) for x in DELTA for y in BETA]
        old, rows, worst = read() if (DATA / 'exponents' / 'plane.csv').exists() else {}, [], 0
        for x, y in points:
            try:
                f, W = equations(s, x, y)
            except (RuntimeError, ArithmeticError):                                 # far from the solution
                f, W = np.full(4, np.nan), np.nan
            rows.append((x, y, *f, W))
            change = np.array(f) - old.get((x, y), f)
            change[[1, 3]] = np.angle(np.exp(1j * change[[1, 3]]))
            worst = np.nanmax([worst, *abs(change)])
            print('Delta = %.3f, beta = %.3f:  %s   |w_e| = %.2f' % (x, y, '  '.join('%s = %+.3f' % q for q in zip(NAMES, f)), W), flush=True)
            if '--run' in sys.argv:
                with open(output('exponents/plane.csv'), 'w', encoding='utf-8', newline='\n') as file:
                    file.write('Delta,beta,%s,|w_e|\n' % ','.join(NAMES) + ''.join('%.3f,%.3f,%.6f,%.6f,%.6f,%.6f,%.4f\n' % r for r in rows).replace('nan', ''))
        print('largest difference to the stored grid %.0e' % worst)
        sys.exit()
    F, x = surfaces(), result(stored(), 3)[0][:2]
    print('solution of all four equations (direct.py)       Delta = %.4f, beta = %.4f;   conformal bootstrap %.4f, %.4f' % (*x, *known(3)[:2]))
    for name, pair in (('pressure: modulus and phase', (0, 1)), ('strength: modulus and phase', (2, 3)), ('moduli of pressure and strength', (0, 2)), ('phases of pressure and strength', (1, 3))):
        print('%-48s Delta = %.4f, beta = %.4f' % (name, *fsolve(lambda q: [float(F[k](*q)[0, 0]) for k in pair], x)))
