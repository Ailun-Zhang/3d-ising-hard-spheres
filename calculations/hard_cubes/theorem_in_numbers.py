"""The theorem on hard cubes in numbers, for clusters of at most four sites on the square lattice (l = 2).

1.  Error of the gas law.  In a box of 8 x 8 sites the difference |ln Xi(h) - ln Xi_squares(z_2(h))| is compared with exp(-4K)|V| on the circle |z_2(h)| = 0.9 R_2.  The theorem says
    that it vanishes at least as fast as exp(-4K).
2.  How low the temperature has to be in the proof.  The other clusters enter through three numbers: the smallest excess kappa of boundary bonds, the number N of these clusters that
    contain a given site, and their number N' up to translations.  With g(v) = -p_2(-R_2 e^(-v)), its Taylor coefficients a_j at v_0 = min(1, 2 delta), and an index j such that
    |a_j| v_0^j >= 4 (7 + |g(v_0)|) 2^(-j), the proof requires

        N exp(-2 kappa K/4) <= b,    2 N' b^(-4) exp(-2 kappa K) <= eps = min[1/3, |a_j| (v_0/2)^j/25],    N' exp(3/2 - 2 kappa K) <= 1,        b = R_2 [1 - exp(-v_0/4)]/4.

3.  Clusters of exactly four sites.  The weight of a square at the critical point of this gas is at most R_2 and tends to R_2 at low temperature.  In a finite box the zero closest
    to zero shows the same.

    python calculations/hard_cubes/theorem_in_numbers.py               3 s
"""
import sys
from math import exp, lgamma, log
from pathlib import Path

import mpmath as mp
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.inputs import PAPER
from calculations.hard_cubes.hard_squares import least_zero, squares_in_box, stored
from calculations.hard_cubes.restricted_ensemble import stored as polynomials
from calculations.hard_cubes.zeros import at_coupling

mp.mp.dps = 40
PRINTED = PAPER['hard_cubes']
R2 = mp.mpf(PRINTED['R2'])


def error_of_gas_law(K, L=8, points=200):
    """largest |ln Xi - ln Xi_squares|/(exp(-4K) L^2) for |z_2| = 0.9 R_2"""
    magnet, squares, largest = at_coupling(polynomials()[L], K)[::-1], squares_in_box(L, 2)[::-1], 0              # highest power first
    for k in range(points):
        tau = (mp.mpf('0.9') * R2) ** mp.mpf('0.25') * mp.expjpi(mp.mpf(2 * k) / points)
        largest = max(largest, abs(mp.log(mp.polyval(magnet, tau)) - mp.log(mp.polyval(squares, tau**4))))
    return largest / L**2 / mp.exp(-4 * mp.mpf(K))


def shapes(largest):
    """connected sets with at most `largest` sites up to translations"""
    found, everything = {((0, 0),)}, []
    for _ in range(largest):
        everything += found
        larger = set()
        for A in found:
            for x, y in A:
                for site in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
                    if site not in A:
                        first = min(A + (site,))
                        larger.add(tuple(sorted((a - first[0], b - first[1]) for a, b in A + (site,))))
        found = larger
    return everything


def other_clusters():
    """kappa, N, N' for l = 2"""
    square = ((0, 0), (0, 1), (1, 0), (1, 1))
    A = [s for s in shapes(4) if s != square]
    boundary = lambda s: sum((x + i, y + j) not in s for x, y in s for i, j in ((1, 0), (-1, 0), (0, 1), (0, -1)))
    return min(boundary(s) - 2 * len(s) for s in A), sum(map(len, A)), len(A)


def smallest_coupling(delta):
    """largest of the three lower bounds on K"""
    b, R, v0 = [abs(float(x)) for x in stored()[2]], float(R2), min(1, 2 * delta)
    n, last, e = np.arange(1, 1500), len(b) - 1, 5 / 6
    x = np.array([c * R**k for k, c in enumerate(b)][1:])                           # |b_n| R^n; beyond the known coefficients the asymptotic form n^(-11/6) (A + A' n^(-5/6) + A''/n)
    form = np.column_stack([np.ones(len(n)), n**-e, 1 / n]) * n[:, None] ** (-11 / 6)
    x = np.append(x, form[last:] @ np.linalg.solve(form[last - 3:last], x[-3:]))
    g, j, a = np.sum(x * np.exp(-n * v0)), 0, 0
    while a < 4 * (7 + g) * 2.0**-j:
        j += 1
        a = np.sum(x * np.exp(j * np.log(n * v0) - n * v0 - lgamma(j + 1)))         # |a_j| v_0^j
    eps, room, (kappa, N, N1) = min(1 / 3, a * 2.0**-j / 25), R * (1 - exp(-v0 / 4)) / 4, other_clusters()
    return max(4 * log(N / room), log(2 * N1 * room**-4 / eps), log(N1) + 1.5) / (2 * kappa)


def four_site_clusters(L):
    """numbers of arrangements of k clusters with exactly four sites, of which m are not squares, in a box of L x L sites"""
    n, count = L * L, {}
    neighbors = [sum(1 << j for j, inside in ((k + 1, k % L < L - 1), (k - 1, k % L > 0), (k + L, k + L < n), (k - L, k >= L)) if inside) for k in range(n)]
    clusters = [[] for _ in range(n)]                                               # sorted by the first site: sites, 1 if not a square, sites with their neighbors
    for i in range(n):
        sets = {1 << i}
        for _ in range(3):
            sets = {c | 1 << j for c in sets for j in range(i + 1, n) if not c >> j & 1 and neighbors[j] & c}
        for c in sets:
            sites = [k for k in range(n) if c >> k & 1]
            around = c
            for k in sites:
                around |= neighbors[k]
            clusters[i].append((c, int(sum((neighbors[k] & c).bit_count() for k in sites) != 8), around))

    def add(free, k, m):
        count[k, m] = count.get((k, m), 0) + 1
        while free:
            first = free & -free
            free ^= first
            for c, other, around in clusters[first.bit_length() - 1]:
                if not c & ~(free | first):
                    add(free & ~around, k + 1, m + other)
    add((1 << n) - 1, 0, 0)
    return count


if __name__ == '__main__':
    K = ('1.5', '1.75', '2', '3', '5', '8')
    print('error of the gas law / [exp(-4K)|V|], 8 x 8 sites, |z_2| = 0.9 R_2')
    errors = [error_of_gas_law(x) for x in K]
    print('   ' + ''.join('K = %-8s' % x for x in K) + '\n   ' + ''.join('%-12s' % mp.nstr(x, 5) for x in errors) + '\n   largest: %.3f' % max(errors))
    print('\nother clusters: smallest excess kappa = %d, N = %d contain a given site, N\' = %d up to translations' % other_clusters())
    for delta, printed in zip((0.5, 0.25, 0.125), PRINTED['smallest_K']):
        print('   zeros within delta = %-5s of the critical activity: proof valid for K >= %.2f   (printed %s)' % (delta, smallest_coupling(delta), printed))
    print('\nclusters of exactly four sites: weight of a square at the zero closest to zero, divided by its value for hard squares alone')
    print('   K = ' + ''.join('%-10s' % x for x in ('0', '0.5', '1', '2', '3', '5')))
    for L in (4, 5, 6):
        count = four_site_clusters(L)
        most = max(k for k, _ in count)
        alone = least_zero(squares_in_box(L, 2))
        row = [least_zero([mp.fsum(v * mp.exp(-4 * mp.mpf(x) * m) for (j, m), v in count.items() if j == k) for k in range(most + 1)]) / alone for x in ('0', '0.5', '1', '2', '3', '5')]
        print('   %d x %d ' % (L, L) + ''.join('%-10s' % mp.nstr(r, 5) for r in row))
