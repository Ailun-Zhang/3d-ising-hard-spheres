"""Ising model on the fuzzy sphere: W. Zhu, C. Han, E. Huffman, J. S. Hofmann, Y.-C. He, Phys. Rev. X 13, 021009 (2023).

N electrons with two flavours in the lowest Landau level of a sphere with N orbitals per flavour, s = (N-1)/2:

    H = 2 sum_l V_l P_l(up, down) - h_x sum_m (c+_{m up} c_{m down} + h.c.) - h_z sum_m (n_{m up} - n_{m down}),      V_0 = 4.75, V_1 = 1.

The states with total angular momentum L = 0 are |(n_up, a, L_1) (n_down, b, L_1); L = 0>.  Reduced matrix elements follow from the highest-weight states of each flavour.
Angular momenta are stored doubled.  critical point: h_x = 3.16, h_z = 0.

    python calculations/complex_temperature/fuzzy_sphere.py          comparison with a diagonalization in Fock space for N = 4, 5 (5 s)
"""
import functools
import itertools
import math
from fractions import Fraction
from math import factorial

import numpy as np

V = (4.75, 1.0)
H_CRITICAL = 3.16


@functools.lru_cache(None)
def clebsch(j1, m1, j2, m2, J, M):
    """<j1 m1 j2 m2|J M>, doubled arguments"""
    if m1 + m2 != M or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J or J > j1 + j2 or J < abs(j1 - j2) or (j1 + j2 + J) & 1:
        return 0.0
    f, s = lambda x: factorial(x // 2), Fraction(0)
    for k in range((j1 + j2 - J) // 2 + 1):
        a = [k, (j1 + j2 - J) // 2 - k, (j1 - m1) // 2 - k, (j2 + m2) // 2 - k, (J - j2 + m1) // 2 + k, (J - j1 - m2) // 2 + k]
        if min(a) >= 0:
            s += Fraction((-1)**k, math.prod(map(factorial, a)))
    norm = Fraction((J + 1) * f(j1 + j2 - J) * f(j1 - j2 + J) * f(-j1 + j2 + J) * f(J + M) * f(J - M) * f(j1 - m1) * f(j1 + m1) * f(j2 - m2) * f(j2 + m2), factorial((j1 + j2 + J) // 2 + 1))
    return math.copysign(math.sqrt(norm * s * s), s) if s else 0.0


@functools.lru_cache(None)
def three_j(a, al, b, be, c, ga):
    v = clebsch(a, al, b, be, c, -ga)
    return (-1)**((a - b - ga) // 2) * v / math.sqrt(c + 1) if v else 0.0


class Flavour:
    """n fermions in N orbitals: highest-weight states and reduced matrix elements"""

    def __init__(self, N):
        self.N, self.s2, self.m2 = N, N - 1, [2 * i - (N - 1) for i in range(N)]
        every = np.arange(1 << N)
        self.count = np.array([bin(u).count('1') for u in every])
        M = sum(((every >> i) & 1) * self.m2[i] for i in range(N))
        self.states, self.position, self.highest = {}, np.full(1 << N, -1), {}
        for n, m in sorted(set(zip(self.count.tolist(), M.tolist()))):
            g = every[(self.count == n) & (M == m)]
            self.states[n, m] = g
            self.position[g] = np.arange(len(g))
        s = self.s2 / 2
        for (n, m), g in self.states.items():
            if m < 0:
                continue
            up = self.states.get((n, m + 2))
            if up is None:
                self.highest[n, m] = np.eye(len(g))
                continue
            raising = np.zeros((len(up), len(g)))
            for i in range(N - 1):
                mi = self.m2[i] / 2
                ok = ((g >> i) & 1 == 1) & ((g >> (i + 1)) & 1 == 0)
                raising[self.position[g[ok] ^ (1 << i) ^ (1 << (i + 1))], np.flatnonzero(ok)] += math.sqrt(s * (s + 1) - mi * (mi + 1))
            if len(g) > len(up):
                self.highest[n, m] = np.linalg.eigh(raising.T @ raising)[1][:, :len(g) - len(up)]          # null space
        self.momenta = {n: sorted(L for k, L in self.highest if k == n) for n in range(N + 1)}

    def below(self, u, i):
        return self.count[u & ((1 << i) - 1)]

    def density(self, n, Lp, L):
        """k -> <Lp||rho_k||L>"""
        q, g, A, B = Lp - L, self.states[n, L], self.highest[n, L], self.highest[n, Lp]
        out = {k: np.zeros((B.shape[1], A.shape[1])) for k in range(abs(q), 2 * self.s2 + 1, 2) if k <= L + Lp}
        for i in range(self.N):
            j = i + q // 2
            if not 0 <= j < self.N:
                continue
            ok = (((g >> i) & 1) == 1) & ((((g >> j) & 1) == 0) | (i == j))
            if not ok.any():
                continue
            u = g[ok] ^ (1 << i)
            sign = 1. - 2. * ((self.below(g[ok], i) + self.below(u, j)) % 2)
            T = B[self.position[u ^ (1 << j)]].T @ (sign[:, None] * A[ok])
            for k in out:
                out[k] += clebsch(self.s2, self.m2[j], self.s2, -self.m2[i], k, q) * (-1)**((self.s2 - self.m2[i]) // 2) * T
        return {k: v / three_j(Lp, -Lp, k, q, L, L) for k, v in out.items()}

    def ladder(self, n, Lp, L, create):
        """<n+1, Lp||c+||n, L> or <n-1, Lp||c~||n, L> with c~_m = (-1)^(s+m) c_(-m)"""
        m, target = Lp - L, n + (1 if create else -1)
        if abs(m) > self.s2 or Lp + L < self.s2 or (target, Lp) not in self.highest or (n, L) not in self.highest:
            return None
        i, g = ((m if create else -m) + self.s2) // 2, self.states[n, L]
        ok = ((g >> i) & 1) == (0 if create else 1)
        T = self.highest[target, Lp][self.position[g[ok] ^ (1 << i)]].T @ ((1. - 2. * (self.below(g[ok], i) % 2))[:, None] * self.highest[n, L][ok])
        return (1 if create else (-1)**((self.s2 + m) // 2)) * T / three_j(Lp, -Lp, self.s2, m, L, L)


def multipoles(N):
    """U_k in H_int = sum_k U_k sum_q (-1)^q rho_kq(up) rho_k,-q(down)"""
    s2, ms, out = N - 1, [2 * i - (N - 1) for i in range(N)], {}
    pair = lambda a, b, c, d: 2 * sum(v * clebsch(s2, a, s2, b, 2 * s2 - 2 * l, a + b) * clebsch(s2, d, s2, c, 2 * s2 - 2 * l, a + b) for l, v in enumerate(V))
    for k in range(0, 2 * s2 + 1, 2):
        out[k] = sum(pair(a, b, b, a) * clebsch(s2, a, s2, -a, k, 0) * (-1)**((s2 - a) // 2) * clebsch(s2, b, s2, -b, k, 0) * (-1)**((s2 - b) // 2) for a in ms for b in ms)
    return out


def operators(N):
    """H_int, X, Z in the sector L = 0:  H = H_int - h_x X - h_z diag(Z)"""
    one, U = Flavour(N), multipoles(N)
    basis, size = {}, {}
    for n in range(N + 1):
        basis[n], size[n] = [], 0
        for L in one.momenta[n]:
            if L in one.momenta[N - n]:
                d = one.highest[n, L].shape[1] * one.highest[N - n, L].shape[1]
                basis[n].append((L, size[n], d))
                size[n] += d
    start = np.cumsum([0] + [size[n] for n in range(N + 1)])
    H, X, Z = np.zeros((start[-1],) * 2), np.zeros((start[-1],) * 2), np.zeros(start[-1])
    density = functools.lru_cache(None)(one.density)
    for n in range(N + 1):
        block = H[start[n]:start[n + 1], start[n]:start[n + 1]]
        Z[start[n]:start[n + 1]] = 2 * n - N
        for La, oa, da in basis[n]:
            for Lb, ob, db in basis[n]:
                if ob < oa or abs(La - Lb) > 2 * one.s2:
                    continue
                A, B = density(n, La, Lb), density(N - n, La, Lb)
                t = sum((-1)**(k // 2) * U[k] * np.kron(A[k], B[k]) for k in A if k in B) / math.sqrt((La + 1) * (Lb + 1))
                block[oa:oa + da, ob:ob + db] = t
                block[ob:ob + db, oa:oa + da] = np.transpose(t)
        if n < N:
            block = X[start[n + 1]:start[n + 2], start[n]:start[n + 1]]
            for La, oa, da in basis[n + 1]:
                for Lb, ob, db in basis[n]:
                    A, B = one.ladder(n, La, Lb, True), one.ladder(N - n, La, Lb, False)
                    if A is not None and B is not None:
                        block[oa:oa + da, ob:ob + db] = (-1)**n / math.sqrt((La + 1) * (Lb + 1)) * np.kron(A, B)
    return H, X + X.T, Z


def fock_space(N, hx, hz):
    """energies of the states with L = 0 from the full space L_z = 0"""
    s2, ms, orbitals = N - 1, [2 * i - (N - 1) for i in range(N)], range(N)
    states = [(u, d) for u in range(1 << N) for d in range(1 << N) if bin(u).count('1') + bin(d).count('1') == N and sum(ms[i] for i in orbitals if u >> i & 1) + sum(ms[i] for i in orbitals if d >> i & 1) == 0]
    index, H = {x: i for i, x in enumerate(states)}, np.zeros((len(states),) * 2)
    parity = lambda x, i: bin(x & ((1 << i) - 1)).count('1')

    def hop(x, a, b):
        y = x ^ (1 << b)
        return (y | (1 << a), (-1)**(parity(x, b) + parity(y, a))) if (x >> b) & 1 and not (y >> a) & 1 else None
    U = {(a, b, c): 2 * sum(v * clebsch(s2, ms[a], s2, ms[b], 2 * s2 - 2 * l, ms[a] + ms[b]) * clebsch(s2, ms[a + b - c], s2, ms[c], 2 * s2 - 2 * l, ms[a] + ms[b]) for l, v in enumerate(V))
         for a, b, c in itertools.product(orbitals, repeat=3) if 0 <= a + b - c < N}
    raised, rows, s = {}, [], s2 / 2
    for (u, d), j in index.items():
        for (a, b, c), v in U.items():
            p, q = hop(u, a, a + b - c), hop(d, b, c)
            if p and q:
                H[index[p[0], q[0]], j] += v * p[1] * q[1]
        n = bin(u).count('1')
        for i in orbitals:
            if (d >> i) & 1 and not (u >> i) & 1:
                k, sign = index[u | 1 << i, d ^ 1 << i], (-1)**(n + parity(d, i) + parity(u, i))
                H[k, j] -= hx * sign
                H[j, k] -= hx * sign
        H[j, j] -= hz * (n - bin(d).count('1'))
        for i in range(N - 1):
            for flavour in (0, 1):
                p = hop((u, d)[flavour], i + 1, i)
                if p:
                    y = (p[0], d) if flavour == 0 else (u, p[0])
                    rows.append((raised.setdefault(y, len(raised)), j, math.sqrt(s * (s + 1) - ms[i] / 2 * (ms[i] / 2 + 1)) * p[1]))
    up = np.zeros((len(raised), len(states)))
    for k, j, v in rows:
        up[k, j] += v
    L2 = up.T @ up
    w, W = np.linalg.eigh(H + 1e-5 * L2)
    l2 = np.einsum('ij,ij->j', W, L2 @ W)
    return np.sort((w - 1e-5 * l2)[l2 < 1e-3])


if __name__ == '__main__':
    for N in (4, 5):
        H, X, Z = operators(N)
        e, reference = np.linalg.eigvalsh(H - 3.16 * X - 0.3 * np.diag(Z)), fock_space(N, 3.16, 0.3)
        print('N = %d: %d states with L = 0, lowest energy %.8f, largest difference from the diagonalization in Fock space %.0e' % (N, len(e), e[0], np.abs(e - reference).max()))
