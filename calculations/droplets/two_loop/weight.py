"""Weight of a critical droplet to two loops in field theory.

In three dimensions the activity of the critical droplets is Y = i C(w) w^(8/3) e^(-w).  Field theory gives the constant C = C(infinity) as a series in 1/s, s = Sigma xi^2:

    ln C = 39.480 s - (7/6) ln s - 3.745 - 0.01409/s,        C(0.1028) = 17.

The first term is the energy of the droplet, the next two are its Gaussian fluctuations (calculations/droplets/one_loop), and the last is the two-loop term calculated here.  The graphs X of
graphs.py are evaluated for droplets of 19 radii.  With the field eta and e = 3 eta, which is 2/R for a large radius R,

    X = A/e^2 + b + (3/16 pi) e^2 ln e + O(e^2).

A follows from the interface tension to two loops (flat_wall.py), so that the first term cancels when the barrier is expressed by the tension.  What remains is the constant b.

Tests with exactly known values:  tunneling through a cubic barrier and through the double well in one dimension, X = -169/64 and -71/48;  two dimensions, where the exact weight
(lambda/2 pi) exp(-pi m^2/lambda) has no such constant, b = 0.  The graphs themselves are larger than their sum by up to a factor of 10^4.

    python calculations/droplets/two_loop/weight.py                 15 s: one dimension; a droplet of radius 4 in d = 3 and one of radius 8 in d = 2 again; b from the stored droplets
    python calculations/droplets/two_loop/weight.py --run 3         5 min: all droplets in d = 3 again (or 2: 3 min), written to build/two_loop
"""
import json
import os
import sys
from pathlib import Path

os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')                              # the matrices are small
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.two_loop import flat_wall
from calculations.droplets.two_loop import graphs
from calculations.droplets.two_loop.waves import CubicBounce1d, Phi4Droplet
from critical_droplets.solver.inputs import DATA, NUMBERS, low_priority, output

pi, STORED = np.pi, DATA / 'two_loop' / 'droplets.jsonl'
T1, T2 = 3 / 8 * (4 + np.log(3)), 1.8117983                                         # interface tension Sigma = (2/3 hbar)(1 + T1 a + T2 a^2), a = 3 hbar/8 pi
M1, M2 = 3 / 8, 3973 / 5184                                                         # inverse second-moment correlation length 1/xi^2 = 1 + M1 a + M2 a^2: Gutsfeld, Kuester, Muenster (1996)
C2 = 1 / 9 - pi**2 / 4                                                              # energy of a droplet: w [1 + C2 e^2 + ...]


def droplet(R, d):
    """field, radius, and graphs of the droplet of radius R"""
    bg = Phi4Droplet(float(R), d=d, plen=1.5)
    out = graphs.two_loop(bg, int(min(max(500, 120 * R), 6000)), n_rho=12)
    return dict(d=d, R=float(R), eta=float(bg.eta), X=float(out['X']), **{name: float(out[key]) for name, key in (('figure-eight', 'x8'), ('dumbbell', 'xd'), ('sunset', 'xs'))}, translations=float(out['j1'] + out['j2']))


def stored(d):
    rows = [json.loads(line) for line in open(STORED, encoding='utf-8')]
    return sorted((r for r in rows if r['d'] == d), key=lambda r: r['R'])


def fit(x, y, functions, weight=None):
    M, weight = np.stack([f(x) for f in functions], 1), np.ones(len(x)) if weight is None else weight
    return np.linalg.lstsq(M * weight[:, None], y * weight, rcond=None)[0]


def constant_3d(rows):
    """b and its spread over ranges of e and forms of the remainder"""
    e, X = np.array([3 * r['eta'] for r in rows]), np.array([r['X'] for r in rows])
    A = -(3 * T2 + 3 * T1**2 - 6 * T1 + 3) / (2 * pi)
    y, values = X - A / e**2 - 3 / (16 * pi) * e**2 * np.log(e), []
    for high in (0.20, 0.25, 0.32):
        for last in (lambda e: e**6, lambda e: e**4 * np.log(e)):
            m = (e > 0.04) & (e < high)
            values.append(fit(e[m], y[m], [lambda e: e**0, lambda e: e**2, lambda e: e**4, last], 1 / np.maximum(2e-7 / e[m]**2, 3e-6))[0])
    return np.mean(values), np.std(values), A


def constant_2d(rows):
    """the same for d = 2, where X = A/eta + b + O(eta)"""
    eta, X = np.array([r['eta'] for r in rows]), np.array([r['X'] for r in rows])
    first, second, mass = 1 / (4 * np.sqrt(3)) - 3 / (2 * pi), 0.006313889, -3 * graphs.C3 / (16 * pi**2)          # mass of a wall to one and two loops, magnetization to two loops
    A = -pi / 2 * (first**2 + 4 / 3 * second - 4 / 9 * mass)
    values = [fit(eta[m], (X - A / eta)[m], [lambda e, k=k: e**k for k in (0, 1, 3, 5)])[0] for m in (np.array([r['R'] >= low for r in rows]) for low in (7, 8, 10, 12))]
    return np.mean(values), np.std(values)


def two_loop_term(b):
    """c in ln C = ... + c/s"""
    s1 = T1 - M1
    s2 = T2 - M2 - M1 * s1
    return (4 / 3 * C2 * s2 + 7 / 6 * s1 - 5 * T1 + 7 / 3 + 8 * pi / 3 * b) / (4 * pi)


if __name__ == '__main__':
    low_priority()
    if '--run' in sys.argv:
        d = int(sys.argv[sys.argv.index('--run') + 1])
        with open(output('two_loop/droplets_%dd.jsonl' % d), 'w', encoding='utf-8', newline='\n') as f:
            for r in stored(d):
                new = droplet(r['R'], d)
                f.write(json.dumps(new) + '\n')
                print('d = %d, R = %4.1f:  X = %.6f, difference to the stored value %.0e' % (d, r['R'], new['X'], abs(new['X'] - r['X'])), flush=True)
        sys.exit()
    print('one dimension, cubic barrier: X = %.7f, exact -169/64 = %.7f' % (graphs.two_loop(CubicBounce1d(plen=1.5), 1, n_rho=12, Lout=22.0)['X'], -169 / 64))
    print('one dimension, double well:   X = %.7f, exact  -71/48 = %.7f' % (flat_wall.double_well(), -71 / 48))
    for d, R in ((2, 8.0), (3, 4.0)):
        new, old = droplet(R, d), next(r for r in stored(d) if r['R'] == R)
        print('d = %d, droplet of radius %g:    X = %.7f, stored %.7f, difference %.0e' % (d, R, new['X'], old['X'], abs(new['X'] - old['X'])))
    rows = stored(2)
    b, error = constant_2d(rows)
    print('d = 2, %d droplets, R = %g ... %g:  b = %.4f(%d), exact 0;  largest single graph %.0f' % (len(rows), rows[0]['R'], rows[-1]['R'], b, max(1, round(1e4 * error)), max(abs(r['figure-eight']) for r in rows)))
    rows = stored(3)
    b, error, A = constant_3d(rows)
    e, X = np.array([(3 * r['eta'], r['X']) for r in rows if 3 * r['eta'] < 0.25]).T
    free = fit(e, X - 3 / (16 * pi) * e**2 * np.log(e), [lambda e, k=k: e**k for k in (-2., 0., 2., 4.)])
    print('d = 3, %d droplets, R = %g ... %g:  b = %.4f(%d);  A left free: %.5f, from the interface tension %.5f' % (len(rows), rows[0]['R'], rows[-1]['R'], b, max(1, round(1e4 * error)), free[0], A))
    c, s = two_loop_term(b), NUMBERS['barrier']['Sigma_xi2'][0]
    first = 39.480 * s - 7 / 6 * np.log(s) - 3.745
    print('two-loop term of ln C: %.5f/s;  s = %.4f: %.3f + %.3f, C = %.1f to one loop, %.1f to two loops' % (c, s, first, c / s, np.exp(first), np.exp(first + c / s)))
