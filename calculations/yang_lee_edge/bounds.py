"""Bounds on the gap exponent from the gas law at fields where the droplets are rare.

The pressure of the droplets, Pi = d_c^d (F_0 - F), is compared with the pressure p(Y) of hard spheres.  Coordinate: L = ln(Y_c/Y), which vanishes at the first solution of Y = Y_c; the droplets are rare
for Re L > 0.  Suppose that Pi is analytic in a disk D, that |Pi| <= K = 3 |p_c| there, and that |Pi - p(Y_i)| <= eta at points L_i of D.  Cauchy's formula gives for all complex numbers n_i

    |sum_i n_i p(Y_i)| <= eta sum_i |n_i| + (K/2 pi) int_(boundary) |sum_i n_i/(L - L_i)| |dL|.

A linear program finds the numbers n_i that violate this inequality for the smallest disk around a given center.  Pi then has a singular point in this disk, or it exceeds K.  With extended analyticity the
Yang-Lee edge is the first singular point, so that it lies at most as far behind the metastable direction as the farthest point of the disk.  This is an upper bound on Delta.

d = 2, lower bound: if the gas is analytic wherever |Y| < |Y_c| and |w| >= 4.2, the edge does not lie there.

Points: d = 2, known function, 265 fields with |h| between 1 and 1.6 times that of the edge;  d = 3, solutions for the exponents of the conformal bootstrap with three laws of the droplets, ten fields, and the
number of droplets counted in the Ising model.

    python calculations/yang_lee_edge/bounds.py              2 min;  also with K = 10 |p_c|
    python calculations/yang_lee_edge/bounds.py --coarse     20 s: d = 2 with a quarter of the points, one of the laws in d = 3
"""
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, linprog, minimize_scalar
from scipy.sparse import csr_matrix, diags, hstack, vstack

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mpmath import mp

from calculations.yang_lee_edge.cluster_series import pressure
from calculations.yang_lee_edge.edge_pressure import disks, exact, walls
from critical_droplets.solver.edge import KNOWN, Edge, free_energy
from critical_droplets.solver.gas import Gas2D, Gas3D
from critical_droplets.solver.inputs import NUMBERS, low_priority
from critical_droplets.solver.linear_system import set_precision


def smallest_cost(L, p, eta, K, center, radius, nodes=240, sides=12):
    """minimum of the right side of the inequality for Re sum n_i p_i = 1.  Moduli are bounded from above by polygons, so that the minimum is an upper bound"""
    M, angle = len(L), 2 * np.pi * np.arange(sides) / sides
    z = center + radius * np.exp(2j * np.pi * (np.arange(nodes) + 0.5) / nodes)
    kernel, turn = 1 / (z[:, None] - L), np.exp(-1j * angle)
    size = -np.cos(np.pi / sides)
    points = [hstack([diags(np.full(M, t.real)), diags(np.full(M, -t.imag)), diags(np.full(M, size)), csr_matrix((M, nodes))]) for t in turn]                          # |n_i| for n_i = x_i + i y_i
    circle = [hstack([csr_matrix((t * kernel).real), csr_matrix((1j * t * kernel).real), csr_matrix((nodes, M)), diags(np.full(nodes, size))]) for t in turn]
    A, cost = vstack(points + circle).tocsr(), np.concatenate([np.zeros(2 * M), np.full(M, eta), np.full(nodes, K * radius / nodes)])
    r = linprog(cost, A_ub=A, b_ub=np.zeros(A.shape[0]), A_eq=np.concatenate([p.real, -p.imag, np.zeros(M + nodes)])[None], b_eq=[1.], bounds=[(None, None)] * (2 * M) + [(0, None)] * (M + nodes), method='highs')
    return r.fun if r.status == 0 else np.inf


def reach(L, p, eta, K, center, longest=6.):
    """how far the smallest disk that contains a singular point extends beyond L = 0"""
    def certain(m):
        k = abs(L - center) <= 0.93 * (abs(center) + m)
        return k.sum() >= 4 and smallest_cost(L[k], p[k], eta, K, center, abs(center) + m) < 1
    low, high = 0.05, longest
    if not certain(high):
        return np.inf
    while high / low > 1.04:
        m = np.sqrt(low * high)
        low, high = (low, m) if certain(m) else (m, high)
    return high


def farthest(coordinate, center, radius, near, d):
    """largest Delta = 3/2 + arg w/[pi (d-1)] at which the disk contains a field; near: |w| at the center of the search"""
    distance = lambda angle: minimize_scalar(lambda x: abs(coordinate(np.exp(x + 1j * angle)) - center), bounds=(np.log(near) - 1.2, np.log(near) + 1.2), method='bounded').fun - radius
    grid = np.linspace(0.02, 3., 150)
    inside = [x for x in grid if distance(x) < 0]
    return 1.5 + brentq(distance, inside[-1], inside[-1] + grid[1] - grid[0]) / (np.pi * (d - 1))


def two_dimensions(coarse=False, factors=(3, 10)):
    E, a, Yc, Cv = exact(), NUMBERS['ising2d']['a'], NUMBERS['hard_spheres']['Yc_d2'][0], NUMBERS['ising2d']['Cv']
    pc = abs(NUMBERS['hard_spheres']['pc_d2'][0])

    def coordinate(w):
        u, V, _ = walls(w)
        return np.log(-Yc) - 1j * np.pi - (complex(Gas2D().ln_weight(mp.mpc(w))) + 2 * np.log(u) + Cv * V)
    edge = free_energy(E, a, 2)[1]
    strength, turn = np.append(np.linspace(1, 1.06, 7), np.linspace(1.08, 1.6, 14)), np.append(np.linspace(0.70, 0.94, 9), np.linspace(0.95, 0.999, 12))
    L, exactly, gas = [], [], []
    for x in strength[::2 if coarse else 1]:
        for q in turn[::2 if coarse else 1]:
            w = abs(edge) / x * np.exp(3j * np.pi / 8 * q)
            l = coordinate(w)
            if l.real > 0.005:
                u, V, _ = walls(w)
                L.append(l), exactly.append(free_energy(E, a, 2, w=w)[0] * u**2), gas.append(disks(Yc * np.exp(-l - Cv * V), w)[2])
    L, exactly, gas = map(np.array, (L, exactly, gas))
    factor, k = np.mean(exactly / gas), abs(L) >= 0.05
    eta = abs(exactly - factor * gas)[k].max()
    print('d = 2: %d fields; magnet/gas = %.4f on average, deviation from the gas law, up to this factor, at most %.2f %% of |p_c|' % (len(L), abs(factor), 100 * eta / pc))
    center = 0.5 * np.exp(-1j * np.radians(53))
    for K in factors:
        m = reach(L[k], factor * gas[k], eta, K * pc, center)
        print('   K = %2d |p_c|:  singular point at most %.2f beyond the first solution:  Delta <= %.3f' % (K, m, farthest(coordinate, center, abs(center) + m, 6., 2)))
    print('   gas analytic for |Y| < |Y_c|, |w| >= 4.2:               Delta >= %.3f' % (1.5 + brentq(lambda t: coordinate(4.2 * np.exp(1j * t)).real, 0.5, 1.3) / np.pi), flush=True)


def three_dimensions(laws, factors=(3, 10)):
    q = NUMBERS['hard_spheres']
    Yc, pc = q['Yc_d3'][0], abs(q['pc_d3'][0])
    droplets = Gas3D(NUMBERS['droplet_density']['C'][0])                               # ln C(w) = ln C - ln(w)/(3w) - 3.4/w,  C = 14.9 counted in the Ising model
    coordinate = lambda w: np.log(-Yc) - 1j * np.pi - complex(droplets.ln_activity(mp.mpc(w)))
    fields = [abs(w) * np.exp(2j * np.pi * (KNOWN[3][0] - 1.5) * x) for w in (13.10, 14.50) for x in (0, 0.25, 0.5, 0.75, 0.9)]
    L = np.array([coordinate(w) for w in fields])
    gas = np.array([complex(pressure(Yc * np.exp(-l), 3)) for l in L])
    for name in laws:
        E = Edge(3, 20, law=name).solve(*KNOWN[3])[0]
        magnet = np.array([free_energy(E, KNOWN[3][2], 3, w=w)[0] * complex(droplets.volume(w)) for w in fields])
        eta, best = abs(magnet - gas).max(), {K: np.inf for K in factors}
        for size in (1.5, 2.):
            center = size * np.exp(-1j * np.radians(55))
            for K in factors:
                m = reach(L, gas, eta, K * pc, center)
                best[K] = min(best[K], farthest(coordinate, center, size + m, 12.6, 3) if m < np.inf else np.inf)
        print('d = 3, solution with the law %-14s deviation from the gas law at ten fields at most %.1f %% of |p_c|:  %s' % (
            "'%s':" % name, 100 * eta / pc, ',  '.join('Delta <= %.3f for K = %d |p_c|' % (x, K) for K, x in best.items())), flush=True)


if __name__ == '__main__':
    low_priority()
    set_precision(80)
    coarse = '--coarse' in sys.argv
    two_dimensions(coarse, (3,) if coarse else (3, 10))
    three_dimensions(('counted',) if coarse else ('one droplet', 'gas', 'counted'), (3,) if coarse else (3, 10))
