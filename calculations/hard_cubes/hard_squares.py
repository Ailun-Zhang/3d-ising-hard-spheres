"""Hard squares on the square lattice: coefficients of the pressure and critical activity.

A square of side l covers l x l sites.  Two squares exclude each other if they overlap or contain neighboring sites.  With the activity z of a square the pressure is

    p_l(z) = sum_n b_n z^n,        b_n: coefficient of ln Xi per site in the limit of a large box.

The signs of the coefficients alternate.  The first singular point of p_l is therefore the negative activity -R_l, where R_l is the radius of convergence.

The partition functions of rectangles are exact.  A transfer matrix adds one position of a square at a time, and a polynomial in z is stored as one integer whose digits are its
coefficients.  A connected cluster of n squares fits into a rectangle of a x b positions with (a - 1) + (b - 1) <= (2l - 1)(n - 1), so that finitely many rectangles determine b_n.
Close to the singular point |b_n| R^n is proportional to n^(-11/6), as for every Yang-Lee edge in two dimensions.  This gives R_l from the last coefficients.

    python calculations/hard_cubes/hard_squares.py                 5 s: tests, the critical activities from the stored coefficients, the zero closest to it in finite boxes
    python calculations/hard_cubes/hard_squares.py --compute       1 min: all coefficients again, compared with data/hard_cubes/pressure_coefficients.json
"""
import json
import sys
from fractions import Fraction
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.inputs import DATA, PAPER, output

mp.mp.dps = 50
STORED = DATA / 'hard_cubes' / 'pressure_coefficients.json'
ORDERS = {1: 20, 2: 11, 3: 7}                                                       # side of the squares: number of coefficients


def arrangements(width, height, l, order=None):
    """number of ways to place 0, 1, 2, ... squares of side l with width x h positions, a list for each h = 1 ... height.
    State of the transfer matrix: for every column the number of rows since the last square, l + 1 for "more than l"."""
    order = width * height if order is None else order
    base = width * height + 1                                                       # bits for one coefficient; their sum is at most 2^(width*height)
    mask, free, states, result = (1 << base * (order + 1)) - 1, l + 1, {(l + 1,) * width: 1}, []
    for _ in range(height):
        old, states = states, {}
        for ages, count in old.items():
            ages = tuple(min(a + 1, free) for a in ages)
            states[ages] = states.get(ages, 0) + count
        for j in range(width):
            new = {}
            for ages, count in states.items():
                if j >= l and ages[j - l] == l:                                     # this square has no influence any more
                    ages = ages[:j - l] + (free,) + ages[j - l + 1:]
                new[ages] = new.get(ages, 0) + count
                near = ((ages[i], abs(i - j)) for i in range(max(0, j - l), min(width, j + l + 1)))
                if all(dy > l or dx == dy == l for dy, dx in near):                 # two squares that touch only across a corner are allowed
                    ages = ages[:j] + (0,) + ages[j + 1:]
                    new[ages] = new.get(ages, 0) + (count << base & mask)
            states = new
        total, digits = sum(states.values()), []
        while total:
            digits.append(total & (1 << base) - 1)
            total >>= base
        result.append(digits)
    return result


def squares_in_box(L, l):
    """the same for a box of L x L sites"""
    return arrangements(L - l + 1, L - l + 1, l)[-1]


def by_enumeration(width, height, l):
    """the same number, from the definition: distance of two squares at least two"""
    positions = [(i, j) for i in range(height) for j in range(width)]
    count = {}

    def distance(p, q):
        return min(abs(p[0] + a - q[0] - c) + abs(p[1] + b - q[1] - d) for a in range(l) for b in range(l) for c in range(l) for d in range(l))

    def add(k, chosen):
        if k == len(positions):
            count[len(chosen)] = count.get(len(chosen), 0) + 1
            return
        add(k + 1, chosen)
        if all(distance(positions[k], q) > 1 for q in chosen):
            add(k + 1, chosen + [positions[k]])
    add(0, [])
    return [count[k] for k in sorted(count)]


def logarithm(c, n):
    """coefficients of ln(c_0 + c_1 z + ...), c_0 = 1, up to z^n"""
    c, a = [Fraction(x) for x in c] + [Fraction(0)] * (n + 1), [Fraction(0)] * (n + 1)
    for m in range(1, n + 1):
        a[m] = c[m] - sum((k * a[k] * c[m - k] for k in range(1, m)), Fraction(0)) / m
    return a


def pressure(l, n):
    """b_0 ... b_n.  ln Xi of a rectangle is the sum of the contributions phi(a, b) of all rectangles a x b in it, and b_n is the sum of phi(a, b) over a and b."""
    S, zero, L = (2 * l - 1) * (n - 1) + 2, [Fraction(0)] * (n + 1), {}
    for width in range(1, S // 2 + 1):
        for height, c in enumerate(arrangements(width, S - width, l, n), 1):
            L[width, height] = L[height, width] = logarithm(c, n)
    b = list(zero)
    for a in range(1, S):
        for c in range(1, S - a + 1):
            for i, x in enumerate((1, -2, 1)):
                for j, y in enumerate((1, -2, 1)):
                    part = L[a - i, c - j] if a > i and c > j else zero
                    b = [u + x * y * v for u, v in zip(b, part)]
    return b


def stored():
    with open(STORED, encoding='utf-8') as f:
        return {int(l): [Fraction(x) for x in b] for l, b in json.load(f).items()}


def number(x):
    return mp.mpf(x.numerator) / x.denominator


def radius(b, start, powers=(0, mp.mpf(5) / 6, 1)):
    """R from the last coefficients: |b_k| R^k k^(11/6) = A (1 + c k^(-5/6) + c'/k)"""
    k = range(len(b) - len(powers) - 1, len(b))
    f = lambda R: mp.det(mp.matrix([[mp.mpf(j) ** -p for p in powers] + [abs(number(b[j])) * R**j * mp.mpf(j) ** (mp.mpf(11) / 6)] for j in k]))
    return mp.findroot(f, start)


def least_zero(c):
    """smallest s > 0 with sum c_k (-s)^k = 0, by Newton steps from s = 0"""
    a = [mp.mpf((-1) ** k * x) for k, x in enumerate(c)][::-1]
    d = [x * (len(a) - 1 - i) for i, x in enumerate(a[:-1])]
    s = mp.mpf(0)
    for _ in range(5000):
        step = mp.polyval(a, s) / mp.polyval(d, s)
        s -= step
        if abs(step) < mp.mpf(10) ** -15:
            return s


if __name__ == '__main__':
    for width, height, l in ((4, 4, 1), (3, 5, 1), (5, 5, 2), (6, 4, 2), (6, 6, 3)):
        assert arrangements(width, height, l)[-1] == by_enumeration(width, height, l)
    print('transfer matrix against the enumeration of all arrangements in five boxes: equal')
    b, paper = stored(), PAPER['hard_cubes']
    orders = ORDERS if '--compute' in sys.argv else {1: 12, 2: 6, 3: 4}
    new = {l: pressure(l, n) for l, n in orders.items()}
    print('coefficients of the pressure, new and stored: %s' % ', '.join('l = %d up to order %d %s' % (l, n, 'equal' if new[l] == b[l][:n + 1] else 'DIFFERENT') for l, n in orders.items()))
    if '--compute' in sys.argv:
        with open(output('hard_cubes/pressure_coefficients.json'), 'w', encoding='utf-8', newline='\n') as f:
            json.dump({l: [str(x) for x in c] for l, c in new.items()}, f, indent=1)
    for l in b:
        print('\nl = %d:  p = %s ...' % (l, ' '.join('%+s z^%d' % (x, k) if k > 1 else 'z' for k, x in enumerate(b[l][:6]) if k)))
        assert all((-1) ** (k - 1) * x > 0 for k, x in enumerate(b[l]) if k)
        R = radius(b[l], {1: 0.1193, 2: 0.0294, 3: 0.0136}[l])
        print('   signs alternate;  R_%d = %s from the last coefficients%s' % (l, mp.nstr(R, 7), '' if l == 3 else ',  printed %s' % paper['R%d' % l]))
        print('   bounds 1/[e (2l + 1)^2] = %s < R < 1/l^2 = %s' % (mp.nstr(1 / (mp.e * (2 * l + 1) ** 2), 4), mp.nstr(mp.mpf(1) / l**2, 4)))
        boxes = (6, 8, 10, 12) if l == 1 else (6, 8, 10, 12, 16)
        print('   zero closest to z = 0 in a box of L x L sites, divided by R: %s' % ',  '.join('L = %d %s' % (L, mp.nstr(-least_zero(squares_in_box(L, l)) / -mp.mpf(paper['R%d' % l] if l < 3 else R), 5)) for L in boxes))
