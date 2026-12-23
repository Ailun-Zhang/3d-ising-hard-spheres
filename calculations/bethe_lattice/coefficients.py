"""High-field coefficients of the Ising model on the Bethe lattice with coordination number q, any q > 2.

    n L_n(u) = u^(n(q-2)/2) u S_(n-1)(q, u),    S_(n-1) = (1/n) [x^(n-1)] (1 + 2x + u x^2)/(1 + 2ux + u x^2)^2 [(1 + x)/(1 + ux)]^(n(q-1)),

t = exp(-2h/kT), u = exp(-4J/kT), critical value u_c = [(q-2)/q]^2.  The program computes the polynomials exactly, compares them with the series solution of the
recursion relation of the lattice, and checks the theorem proved in lean/CriticalDroplets/BetheLattice.lean: all S_(n-1) are positive for 0 < u <= u_c, and
for each u > u_c infinitely many are negative.

    python calculations/bethe_lattice/coefficients.py [n]              orders up to n (default 30: 3 s)
    python calculations/bethe_lattice/coefficients.py --print 4 8      L_1 ... L_8 for the coordination number 4;  q may be a fraction such as 5/2
"""
import sys
from fractions import Fraction as F
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.bethe_lattice.polynomials import add, evaluate, multiply, trim, zeros_between


def binomial(N, k):
    r = F(1)
    for i in range(k):
        r = r * (N - i) / (i + 1)
    return r


def prefactor(M):
    """coefficients of x^0 ... x^M of (1 + 2x + u x^2)/(1 + 2ux + u x^2)^2, polynomials in u"""
    d = [[F(1)], [F(0), F(-2)]]
    for k in range(2, M + 1):
        d.append(add(multiply([F(0), F(-2)], d[k - 1]), multiply([F(0), F(-1)], d[k - 2])))
    out, square = [], []
    for k in range(M + 1):
        s = [F(0)]
        for i in range(k + 1):
            s = add(s, multiply(d[i], d[k - i]))
        square.append(s)
        s = add(s, multiply([F(2)], square[k - 1])) if k >= 1 else s
        out.append(trim(add(s, multiply([F(0), F(1)], square[k - 2])) if k >= 2 else s))
    return out


def polynomial(q, n, G):
    """S_(n-1)(q, u)"""
    N = n * (q - 1)
    a, b = [binomial(N, k) for k in range(n)], [binomial(-N, k) for k in range(n)]
    s = [F(0)]
    for k in range(n):
        s = add(s, multiply([a[k - i] * b[i] for i in range(k + 1)], G[n - 1 - k]))
    return trim([c / n for c in s])


def from_recursion(q, u, M):
    """n L_n u^(-n(q-2)/2), n = 0 ... M, at a rational u: density rho = x (u + ...) from the series solution x(y) of x = y [(1 + x)/(1 + ux)]^(q-1)"""
    def product(a, b):
        return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(M + 1)]

    def power(a, p):                                                                # a[0] = 1
        r = [F(1)] + [F(0)] * M
        for m in range(1, M + 1):
            r[m] = sum((p * k - (m - k)) * a[k] * r[m - k] for k in range(1, m + 1)) / m
        return r
    x = [F(0)] * (M + 1)
    for _ in range(M):
        ratio = product(power([1 + x[0]] + x[1:], q - 1), power([1 + u * x[0]] + [u * c for c in x[1:]], 1 - q))
        x = [F(0)] + ratio[:M]
    top = product(x, [u * (c + (k == 0)) for k, c in enumerate(x)])                   # u x (1 + x)/(1 + 2ux + u x^2)
    bottom = [(k == 0) + 2 * u * c for k, c in enumerate(x)]
    return product(top, power(add(bottom, [u * c for c in product(x, x)]), -1))


def show(q, n, G):
    """L_n(u) as text"""
    terms = ['%s%s' % (c / n, ' u^%d' % k if k > 1 else ' u' if k else '') for k, c in enumerate(polynomial(q, n, G))]
    power, factor = n * (q - 2) / 2 + 1, ' + '.join(terms).replace('+ -', '- ')
    return 'L_%d = u^%s%s' % (n, power if power.denominator == 1 else '(%s)' % power, ' (%s)' % factor if len(terms) > 1 else '')


if __name__ == '__main__':
    if '--print' in sys.argv:
        q, n = sys.argv[sys.argv.index('--print') + 1:][:2]
        G = prefactor(int(n))
        print('\n'.join(show(F(q), k, G) for k in range(1, int(n) + 1)))
        sys.exit()
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    G = prefactor(n_max)
    for q in (3, 4):
        uc = F(q - 2, q)**2
        print('q = %d, u_c = %s' % (q, uc))
        for n in range(1, 7):
            p = polynomial(F(q), n, G)
            zeros = [z.real for z in mp.polyroots([mp.mpf(int(c)) for c in p[::-1]], maxsteps=200, extraprec=200) if abs(z.imag) < 1e-10 and z.real > 0] if n > 1 else []
            print('   S_%d = %s%s' % (n - 1, ' '.join('%+d u^%d' % (c, k) for k, c in enumerate(p)), ';  smallest zero/u_c = %.3f' % (min(zeros) / float(uc)) if zeros else ''))
    wrong = 0
    for q in (F(3), F(4), F(5), F(6), F(12), F(5, 2), F(21, 10)):
        uc = ((q - 2) / q)**2
        P = [polynomial(q, n, G) for n in range(1, n_max + 1)]
        u = uc / 2
        series = from_recursion(q, u, min(n_max, 12))
        wrong += any(series[n] != u * evaluate(P[n - 1], u) for n in range(1, len(series)))
        inside = [n for n, p in enumerate(P, 1) if zeros_between(p, F(0), uc) or evaluate(p, uc) <= 0]
        outside = [n - 1 for n, p in enumerate(P, 1) if zeros_between(p, uc, F(1)) == n - 1]
        print('q = %-5s n <= %d: orders with a zero in (0, u_c]: %s;  all n - 1 zeros in (u_c, 1): %s' % (q, n_max, inside or 'none', len(outside) == n_max))
    print('comparison with the recursion relation: %s' % ('all coefficients equal' if not wrong else 'DIFFERENT'))
