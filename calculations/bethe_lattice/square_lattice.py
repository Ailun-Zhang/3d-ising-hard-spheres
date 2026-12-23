"""High-field polynomials L_n(u) of the Ising model on the square lattice, n = 1 ... 28 (data/bethe_lattice/square_lattice_polynomials.json).

    python calculations/bethe_lattice/square_lattice.py                 checks: L_n(1) = (-1)^(n+1)/n (free spins), lowest power u^m with m = ceil(2 n^(1/2)) (smallest perimeter),
                                                           spontaneous magnetization, no zero in 0 < u <= 0.1716 (u_c = 3 - 2 2^(1/2) = 0.17157): 5 s
    python calculations/bethe_lattice/square_lattice.py --compute 12    computes n = 1 ... 12 again with the finite-lattice method (1 s; 20: 15 s; 28: 20 min)

Finite-lattice method: the partition functions of w x n rectangles with a frame of + spins (transfer matrix, one site at a time) are combined with the weights
1, -3, 3, -1 for w + n = k, k-1, k-2, k-3, which is exact up to the order t^(k-1).  Integer arithmetic modulo primes at u = i^2, interpolation, and
reconstruction of the rational coefficients; one prime is kept for a check.
"""
import json
import sys
from fractions import Fraction as F
from math import isqrt, lcm
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.bethe_lattice.polynomials import evaluate, trim, zeros_between
from critical_droplets.solver.inputs import DATA

PRIMES = [2147483647, 2147483629, 2147483587, 2147483579, 2147483563, 2147483549]


def load():
    L = json.loads((DATA / 'bethe_lattice' / 'square_lattice_polynomials.json').read_text())['L']
    return {int(n): [F(c) for c in v] for n, v in L.items()}


def rectangles(w, heights, v, M, p):
    """partition functions of w x n, n = 1 ... heights, as power series in t up to t^M at the points v (weight v per broken bond), modulo p.
    State: the last w spins; array [state, point, power of t]"""
    points = len(v)
    Z = np.zeros((2**w, points, M + 1), dtype=np.int64)
    Z[0, :, 0] = 1
    minus = np.array([bin(s).count('1') for s in range(2**w)])
    power = np.ones((w + 1, points), dtype=np.int64)
    for i in range(1, w + 1):
        power[i] = power[i - 1] * v % p
    out = []
    for _ in range(heights):
        for j in range(w):
            A = Z.reshape(2**(w - 1 - j), 2, 2**j, points, M + 1)
            up_plus, up_minus = A[:, 0].copy(), A[:, 1].copy()
            x = v[None, None, :, None]
            plus, new = (up_plus + up_minus * x) % p, (up_plus * x + up_minus) % p    # bond to the spin above
            if j == 0:
                new = new * x % p                                                   # left neighbor is the frame
            else:
                left = (np.arange(2**j) >> (j - 1)) & 1                              # spin to the left
                plus[:, left == 1] = plus[:, left == 1] * x % p
                new[:, left == 0] = new[:, left == 0] * x % p
            if j == w - 1:
                new = new * x % p
            new[..., 1:] = new[..., :-1].copy()                                      # one more minus spin
            new[..., 0] = 0
            A[:, 0], A[:, 1] = plus, new
        out.append(sum((Z[minus == c] % p).sum(0) % p * power[c][:, None] % p for c in range(w + 1)) % p)            # lower frame
    return out


def logarithm(c, p):
    l = np.zeros_like(c)
    for s in range(1, c.shape[1]):
        a = s * c[:, s] % p
        for j in range(1, s):
            a = (a - j * l[:, j] % p * c[:, s - j]) % p
        l[:, s] = a * pow(s, p - 2, p) % p
    return l


def modular(M, p):
    """coefficients of L_1 ... L_M modulo p"""
    k, points = M + 1, 2 * M + 1
    v = np.arange(1, points + 1, dtype=np.int64)
    f = np.zeros((points, M + 1), dtype=np.int64)
    for w in range(1, k // 2 + 1):
        Z = rectangles(w, k - w, v, M, p)
        for n in range(w, k - w + 1):
            r = k - w - n
            if r <= 3:
                f = (f + (1, -3, 3, -1)[r] * (1 if n == w else 2) % p * logarithm(Z[n - 1], p)) % p
    x, out = [i * i for i in range(1, points + 1)], []
    for s in range(1, M + 1):                                                       # Newton interpolation in u
        d = [int(c) for c in f[:, s]]
        for j in range(1, points):
            for i in range(points - 1, j - 1, -1):
                d[i] = (d[i] - d[i - 1]) * pow(x[i] - x[i - j], -1, p) % p
        c = [0] * points
        for i in range(points - 1, -1, -1):
            c = [((c[e - 1] if e else 0) - c[e] * x[i]) % p for e in range(points)]
            c[0] = (c[0] + d[i]) % p
        out.append(c)
    return out


def compute(M):
    """exact polynomials: primes are added until the next prime confirms the result"""
    D, residues, previous = lcm(*range(1, M + 1)), [], None
    for i, p in enumerate(PRIMES):
        residues.append(modular(M, p))
        modulus, L = 1, [[0] * (2 * M + 1) for _ in range(M)]
        for q, r in zip(PRIMES, residues):
            for s in range(M):
                L[s] = [a + modulus * ((b * D - a) * pow(modulus, -1, q) % q) for a, b in zip(L[s], r[s])]
            modulus *= q
        L = [[a - modulus if a > modulus // 2 else a for a in row] for row in L]
        if L == previous:
            return {s + 1: trim([F(a, D) for a in L[s]]) for s in range(M)}
        previous = L
    raise ValueError('more primes are needed')


if __name__ == '__main__':
    L = load()
    if '--compute' in sys.argv:
        M = int(sys.argv[sys.argv.index('--compute') + 1])
        new = compute(M)
        for n in range(1, min(M, 4) + 1):
            print('L_%d = %s' % (n, ' '.join('%s u^%d' % (c, e) for e, c in enumerate(new[n]) if c)))
        print('n = 1 ... %d: %s' % (M, 'equal to the stored polynomials' if all(new[n] == trim(L[n]) for n in new) else 'DIFFERENT'))
        sys.exit()
    print('free spins, L_n(1) = (-1)^(n+1)/n: %s' % all(sum(p) == F((-1)**(n + 1), n) for n, p in L.items()))
    print('lowest power ceil(2 n^(1/2)): %s' % all(next(e for e, c in enumerate(p) if c) == isqrt(4 * n - 1) + 1 for n, p in L.items()))
    u = 0.01
    exact = (1 - ((u**-.5 - u**.5) / 2)**-4)**.125                                   # sinh(2J/kT) = (u^(-1/2) - u^(1/2))/2
    print('magnetization at u = %.2f from the polynomials: %.15f, exact %.15f' % (u, 1 - 2 * sum(n * float(evaluate(p, F(1, 100))) for n, p in L.items()), exact))
    limit = F(1716, 10000)
    bad = [n for n, p in L.items() if zeros_between(p[next(e for e, c in enumerate(p) if c):], F(0), limit) or evaluate(p, limit) <= 0]
    print('orders n = 1 ... %d with a zero in 0 < u <= %.4f: %s' % (len(L), limit, bad or 'none'))
