"""Exact polynomials with rational coefficients, given as lists [c_0, c_1, ...], and Sturm sequences."""
from fractions import Fraction
from math import gcd, lcm


def add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def multiply(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def evaluate(p, x):
    r = Fraction(0)
    for c in reversed(p):
        r = r * x + c
    return r


def _primitive(p):
    """integer coefficients without common factor, same signs"""
    m = lcm(*(Fraction(c).denominator for c in p))
    z = [int(c * m) for c in p]
    g = gcd(*z)
    return [c // g for c in z] if g else z


def zeros_between(p, a, b):
    """number of distinct real zeros in (a, b]"""
    p = trim(p)
    if len(p) == 1:
        return 0
    s = [_primitive(p), _primitive([i * p[i] for i in range(1, len(p))])]
    while len(s[-1]) > 1:
        x, y = s[-2][:], s[-1]
        while len(x) >= len(y) and any(x):
            shift, f = len(x) - len(y), x[-1] * (1 if y[-1] > 0 else -1)
            x = [c * abs(y[-1]) for c in x]
            for i, c in enumerate(y):
                x[i + shift] -= f * c
            x = trim(x[:-1])
        if not any(x):
            break
        s.append([-c for c in _primitive(x)])

    def changes(t):
        v = [w for w in (evaluate(q, t) for q in s) if w != 0]
        return sum(x * y < 0 for x, y in zip(v, v[1:]))
    return changes(a) - changes(b)
