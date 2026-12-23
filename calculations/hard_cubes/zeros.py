"""Zeros of the partition function of the metastable state in the complex field, compared with the zeros of hard squares in the same box (square lattice).

Isolated reversed spins (l = 1) are hard squares of side one at the activity z_1 = exp(-8K - 2h), at every temperature.  For clusters of at most four sites (l = 2) the partition
function is a polynomial in tau = exp(-2h - 4K), and a square of side two has the weight z_2 = tau^4 (restricted_ensemble.py).  The metastable state should end at the fields with
z_l(h) = -R_l, the critical activity of the squares (hard_squares.py).

All coefficients are exact.  The zeros are calculated with 80 digits by the method of Ehrlich and Aberth, which improves all zeros at the same time.

    python calculations/hard_cubes/zeros.py                 10 s: boxes of 6 x 6 and 8 x 8 sites again, test of the stored zeros of larger boxes, values printed in the paper
    python calculations/hard_cubes/zeros.py --compute       5 min: all zeros again, written to build/hard_cubes/zeros.json
"""
import json
import sys
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.inputs import DATA, PAPER, output
from calculations.hard_cubes import restricted_ensemble
from calculations.hard_cubes.hard_squares import squares_in_box

STORED = DATA / 'hard_cubes' / 'zeros.json'
R1, R2 = PAPER['hard_cubes']['R1'], PAPER['hard_cubes']['R2']
COUPLINGS = ('1', '1.5', '2', '3')


def at_coupling(counts, K):
    """coefficients of the polynomial in tau at the coupling K"""
    u = mp.exp(-4 * mp.mpf(K))
    return [mp.fsum(v * u**e for e, v in enumerate(row)) for row in counts]


def zeros(c):
    """all zeros of c_0 + c_1 x + ..., in the order of their modulus"""
    n, hull = len(c) - 1, []
    for point in ((k, mp.log(abs(x))) for k, x in enumerate(c) if x):               # Newton polygon: moduli of the starting values
        while len(hull) > 1 and (hull[-1][1] - hull[-2][1]) * (point[0] - hull[-2][0]) <= (point[1] - hull[-2][1]) * (hull[-1][0] - hull[-2][0]):
            hull.pop()
        hull.append(point)
    x = []
    for (k, a), (m, b) in zip(hull, hull[1:]):
        x += [mp.exp((a - b) / (m - k)) * mp.expjpi((2 * i + mp.mpf('0.7')) / (m - k)) for i in range(m - k)]
    p, last = [mp.mpf(v) for v in c][::-1], mp.inf
    d = [(n - i) * v for i, v in enumerate(p[:-1])]
    for _ in range(300):
        largest = 0
        for i in range(n):
            f = mp.polyval(p, x[i]) / mp.polyval(d, x[i])
            step = f / (1 - f * mp.fsum(1 / (x[i] - x[j]) for j in range(n) if j != i))
            x[i] -= step
            largest = max(largest, abs(step / x[i]))
        if largest < mp.mpf(10) ** -40 or (largest < mp.mpf(10) ** -25 and largest > last / 2):
            break
        last = largest
    assert abs(mp.fprod(x) * (-1) ** n * c[-1] / c[0] - 1) < mp.mpf(10) ** -20      # product of all zeros
    return sorted(x, key=abs)


def error(c, x):
    """largest relative distance between the numbers x and the zeros of the polynomial next to them, if they are as many as its degree and all different"""
    if len(x) != len(c) - 1 or min(abs(a - b) / abs(a) for i, a in enumerate(x) for b in x[:i]) < 1e-9:
        return float('inf')
    p = [mp.mpf(v) for v in c][::-1]
    d = [(len(x) - i) * v for i, v in enumerate(p[:-1])]
    return max(float(abs(mp.polyval(p, z) / mp.polyval(d, z) / z)) for z in map(mp.mpc, x))


def stored():
    with open(STORED, encoding='utf-8') as f:
        return {name: [complex(*z) for z in values] for name, values in json.load(f).items()}


if __name__ == '__main__':
    mp.mp.dps = 80
    known, counts, everything = stored(), restricted_ensemble.stored(), '--compute' in sys.argv
    problems = {'single spins, L = 16': lambda: squares_in_box(16, 1)}
    for L in counts:
        problems['hard squares, L = %d' % L] = lambda L=L: squares_in_box(L, 2)
        for K in COUPLINGS:
            problems['L = %d, K = %s' % (L, K)] = lambda L=L, K=K: at_coupling(counts[L], K)
    result = {}
    for name, polynomial in problems.items():
        c, small = polynomial(), 'L = 6' in name or 'L = 8' in name
        if small or everything:
            result[name] = [complex(z) for z in zeros(c)]
            x = known[name]
            difference = max(min(abs(a - b) for b in x) / abs(a) for a in result[name])
            print('%-22s %3d zeros, computed again;  largest relative difference to the stored ones: %.0e' % (name, len(x), difference), flush=True)
        else:
            print('%-22s %3d zeros, stored;          largest relative error: %.0e' % (name, len(known[name]), error(c, known[name])), flush=True)
    if everything:
        with open(output('hard_cubes/zeros.json'), 'w', encoding='utf-8', newline='\n') as f:
            json.dump({name: [[z.real, z.imag] for z in x] for name, x in result.items()}, f)

    print('\nsmallest |z_2(h)|/R_2    ' + ''.join('K = %-8s' % K for K in COUPLINGS) + 'hard squares')
    for L in counts:
        print('%2d x %-2d sites            ' % (L, L) + ''.join('%-12.3f' % (min(abs(t) for t in known['L = %d, K = %s' % (L, K)]) ** 4 / R2) for K in COUPLINGS)
              + '%.3f' % (min(abs(z) for z in known['hard squares, L = %d' % L]) / R2))
    inside = {K: sum(abs(t) ** 4 < R2 for t in known['L = 10, K = %s' % K]) for K in COUPLINGS}
    print('10 x 10 sites: zeros with |z_2(h)| < R_2:  %s' % ',  '.join('K = %s: %d' % item for item in inside.items()))
    x = known['single spins, L = 16']
    print('isolated reversed spins, 16 x 16 sites: %d zeros, smallest |z_1(h)|/R_1 = %.4f, with |z_1(h)| < R_1: %d' % (len(x), min(map(abs, x)) / R1, sum(abs(z) < R1 for z in x)))
