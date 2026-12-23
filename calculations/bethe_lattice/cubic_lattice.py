"""High-field polynomials L_n(u) of the Ising model on the simple cubic lattice, n = 1 ... 34, from a published table, and their signs at and below the critical temperature.

The table b_nk, k = 0 ... 2n, accompanies the preprint arXiv:2612.31314 of J. Li, Y. Li, Y. Qi, and H.-Y. Sun and is not repeated here.  With B_n(u) = (1 - u)^n sum_k b_nk u^k

    -n L_n(u) = (-1)^n + sum_(j=1)^n (-1)^(n-j) (n/j) C(n+j-1, n-j) B_j(u).

    python calculations/bethe_lattice/cubic_lattice.py FILE     5 s; FILE: rows  n, k, b_nk  separated by commas.  No zero in 0 < u <= 0.41205, u_c = 0.412047
"""
import csv
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.bethe_lattice.polynomials import add, evaluate, multiply, trim, zeros_between


def table(path):
    b = {}
    with open(path, newline='') as f:
        for row in csv.reader(f):
            if row and row[0].strip().isdigit():
                n, k, value = (int(x) for x in row[:3])
                b.setdefault(n, {})[k] = value
    assert all(sorted(v) == list(range(2 * n + 1)) for n, v in b.items()), 'every order n needs k = 0 ... 2n'
    return {n: [v[k] for k in range(2 * n + 1)] for n, v in b.items()}


def polynomials(b):
    B, power, L = {}, [F(1)], {}
    for n in range(1, len(b) + 1):
        power = multiply(power, [F(1), F(-1)])
        B[n] = multiply(power, [F(c) for c in b[n]])
        s = [F((-1)**n)]
        for j in range(1, n + 1):
            s = add(s, [F((-1)**(n - j) * n * comb(n + j - 1, n - j), j) * c for c in B[j]])
        L[n] = trim([-c / n for c in s])
    return L


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    L, limit = polynomials(table(sys.argv[1])), F(41205, 100000)
    for n in (1, 2, 3):
        print('L_%d = %s' % (n, ' '.join('%s u^%d' % (c, k) for k, c in enumerate(L[n]) if c)))
    bad = [n for n, p in L.items() if zeros_between(p[next(k for k, c in enumerate(p) if c):], F(0), limit) or evaluate(p, limit) <= 0]
    print('orders n = 1 ... %d with a zero in 0 < u <= %.5f: %s' % (len(L), limit, bad or 'none'))
