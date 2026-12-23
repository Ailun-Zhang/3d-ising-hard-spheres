"""From lattice data to the closed formula: two measurements fix the two constants of a system, and all other temperatures and fields follow.

Blume-Capel model on the simple cubic lattice, D = 0.655 (calculations/simulation/README.md), t = beta_c - beta, correlation length of about ten lattice spacings.  The magnetization M_0 at
one temperature below T_c for h -> 0+, and the magnetization M_1 in one field at T_c give

    B = M_0 (-t)^(-beta),      D = h M_1^(-delta),      M(t, h) = magnetization(B^(1/beta) t, h/D),      dM/dh = susceptibility(B^(1/beta) t, h/D)/D.

The remaining differences are corrections to scaling.  They become smaller with growing correlation length.

    python calculations/equation_of_state/metric_factors.py           10 s
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / 'calculations' / 'simulation' / 'analysis')]
import collect
import pool
from critical_droplets import BETA, DELTA, magnetization, susceptibility

BETA_C = 0.387721735

if __name__ == '__main__':
    points, blocks = {}, pool.merge([collect.load(name) for name in collect.FILES])
    for tag, p in pool.pool(blocks, lambda tag: tag.startswith('z') and '_x10_' in tag).items():
        v, covariance, _ = p.table(['m', 'chi'])
        points[tag.split('_')[0]] = BETA_C - p.beta, p.h, v[0], covariance[0, 0]**0.5, v[1], covariance[1, 1]**0.5
    (t0, _, M0, *_), (_, h1, M1, *_) = points['zminf'], points['z+00.00']
    B, D = M0 * (-t0)**-BETA, h1 * M1**-DELTA
    print('M_0 = %.6f at t = %.6f:   B = %.4f' % (M0, t0, B))
    print('M_1 = %.6f at h = %.4e:   D = %.4f' % (M1, h1, D))
    print('      t            h          M, simulation     formula     dM/dh, simulation   formula')
    worst = [0, 0]
    for t, h, M, dM, chi, dchi in sorted(points.values()):
        if h == 0:
            continue
        f, g = magnetization(B**(1 / BETA) * t, h / D), susceptibility(B**(1 / BETA) * t, h / D) / D
        worst = [max(worst[0], abs(f / M - 1)), max(worst[1], abs(g / chi - 1))]
        print('%+.6f   %.4e   %.6f(%-2.0f)     %.6f      %.1f(%.1f)          %.1f' % (t, h, M, 1e6 * dM, f, chi, dchi, g))
    print('largest difference in per cent: M %.2f   dM/dh %.2f' % (100 * worst[0], 100 * worst[1]))
