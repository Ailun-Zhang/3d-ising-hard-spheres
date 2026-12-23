"""Is there a second solution?  The misfit of the four equations at the Yang-Lee edge over the plane of the two exponents.

    S = (ln|R|/0.02)^2 + (arg R/0.02)^2 + (ln|Q|/0.03)^2 + (arg Q/0.02)^2          (solve.py)

The number of droplets is the one to two loops.  For every pair Delta, beta the barrier |w_e| runs from 4 to 120, or until its imaginary part has passed the second critical point of the gas, and the smallest S is kept.  Between two values of |w_e| the
equations are interpolated.  A second solution would show itself as a second valley.

    python calculations/exponents/scan.py                 1 s: the stored maps for d = 2, 2.5, and 3 (data/exponents/scan.csv)
    python calculations/exponents/scan.py --run 2         the map for d = 2 again (10 min; 2.5: 20 min, 3: 45 min) -> build/exponents/scan.csv
"""
import csv
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.exponents.inputs import make_gas, soft_contact, spheres, values
from calculations.exponents.solve import WEIGHTS, Frame, edge_equations
from critical_droplets.solver.inputs import DATA, low_priority, output

GRID = {2: (np.linspace(1.78, 1.98, 9), np.linspace(0.08, 0.18, 6), 13), 2.5: (np.linspace(1.58, 1.74, 9), np.linspace(0.17, 0.29, 7), 14), 3: (np.linspace(1.505, 1.625, 13), np.linspace(0.28, 0.37, 10), 16)}      # order J


def equations(F, d, J, W, a, c, soft):
    """the four numbers at |w_e| = W; the tension in the weight of a droplet follows from the barrier a by iteration"""
    for _ in range(3):
        used = a if 0.03 < a < 0.6 else 0.1
        gas = make_gas(d, used, loops=2)
        z = F.solve(J, F.droplets(W, gas))
        a = z['a']
        if d == 2 or not 0.03 < a < 0.6 or abs(np.log(a / used)) < 0.03:
            break
    return edge_equations(z, gas, c, soft)['equations'] if a > 0 else np.full(4, np.nan), a


def smallest(d, Delta, beta, J, number=26):
    """smallest S over |w_e|, and the barrier at which it is reached"""
    c, soft = values(spheres(d)), soft_contact(d)
    F, a, f = Frame(d, Delta, beta, c['sigma'], c['next_power'], largest=J, digits=40), 0.1, []
    W = np.geomspace(4, min(120., 13 / np.sin((d - 1) * F.phi)), number)
    for x in W:
        q, a = equations(F, d, J, x, a if a > 0 else 0.1, c, soft)
        f.append(q)
    best, wrap = (np.inf, np.nan), lambda x: (x + np.pi) % (2 * np.pi) - np.pi
    for k in range(number - 1):                                                     # interpolation, phases along the shorter way
        step, t = f[k + 1] - f[k], np.linspace(0, 1, 41)[:, None]
        step[[1, 3]] = wrap(step[[1, 3]])
        q = f[k] + t * step
        q[:, [1, 3]] = wrap(q[:, [1, 3]])
        S = np.sum((q * WEIGHTS)**2, 1)
        i = np.argmin(np.where(np.isfinite(S), S, np.inf))
        if S[i] < best[0]:
            best = S[i], W[k] * (W[k + 1] / W[k])**t[i, 0]
    return best


def show(rows):
    for d in sorted({r[0] for r in rows}):
        q = np.array([r for r in rows if r[0] == d])
        Delta, beta = np.unique(q[:, 1]), np.unique(q[:, 2])
        S = np.full((len(Delta), len(beta)), np.nan)
        S[np.searchsorted(Delta, q[:, 1]), np.searchsorted(beta, q[:, 2])] = np.log10(q[:, 3])
        print('d = %g, %d pairs: lg S, rows Delta, columns beta\n         ' % (d, len(q)) + ' '.join('%5.3f' % b for b in beta))
        for x, row in zip(Delta, S):
            print('  %.4f ' % x + ' '.join('%5.1f' % v for v in row))
        k = [(S[i, j], Delta[i], beta[j]) for i in range(len(Delta)) for j in range(len(beta)) if S[i, j] <= np.nanmin(S[max(i - 1, 0):i + 2, max(j - 1, 0):j + 2])]
        print('   local minima of the map: ' + ';  '.join('lg S = %.1f at %.3f, %.3f' % m for m in sorted(k)[:5]))
        print('   minima below 100: %d' % sum(m[0] < 2 for m in k))


if __name__ == '__main__':
    if '--run' in sys.argv:
        low_priority()
        rows = []
        for d in [float(x) for x in sys.argv[sys.argv.index('--run') + 1:]] or list(GRID):
            Delta, beta, J = GRID[d]
            for x in Delta:
                for b in beta:
                    rows.append((d, x, b, *smallest(int(d) if d == int(d) else d, x, b, J)))
                    with open(output('exponents/scan.csv'), 'w', encoding='utf-8', newline='\n') as f:
                        f.write('d,Delta,beta,misfit,|w_e|\n' + ''.join('%g,%.4f,%.4f,%.4g,%.4g\n' % r for r in rows))
        show(rows)
    show([tuple(map(float, r.values())) for r in csv.DictReader(open(DATA / 'exponents' / 'scan.csv', encoding='utf-8'))])
