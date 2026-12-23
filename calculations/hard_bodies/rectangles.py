"""Rectangles whose two sides fluctuate independently around the critical square.

In units in which the critical droplet is the unit square a rectangle with the sides 1 + a, 1 + b has the energy w (1 - a b), surface minus volume, and the weight f(a, b) = exp(-w + w a b).  It is a saddle
point with one unstable direction.  Sides with |a|, |b| <= eps are admitted, and Re w = 2.5 ln|w|.

(a) Assumption (C2) of the general theorem for boxes: the integral of f over any box [a1, a2] x [b1, b2] is bounded by a multiple of |Y|, Y = int f, although int |f|/|Y| grows without bound.
    int int exp(w a b) = [E(w a2 b2) - E(w a1 b2) - E(w a2 b1) + E(w a1 b1)]/w with E(z) = int_0^z (e^t - 1)/t dt.
(b) Two, three, and four rectangles with their lower left corners in a square of side 1.4.  The sum over the sides of the bodies, restricted to those that do not overlap, divided by Y^N is compared
    with the same quantity for unit squares.  The difference decreases with |w|, although (int |f|/|Y|)^N grows to 10^6.

    python calculations/hard_bodies/rectangles.py            30 s
"""
from itertools import combinations

import numpy as np
from scipy.special import exp1

EPS = 0.25
rng = np.random.default_rng(11)


def E(z):
    z = np.asarray(z, complex)
    small = np.abs(z) < 0.5
    out, term, total = np.empty_like(z), np.ones_like(z[small]), np.zeros_like(z[small])
    for k in range(1, 25):
        term = term * z[small] / k
        total = total + term / k
    out[small] = total
    out[~small] = -exp1(-z[~small]) - np.log(-z[~small]) - np.euler_gamma
    return out


def box(w, a1, a2, b1, b2):
    """integral of exp(w a b) over the box; zero if it is empty"""
    a1, a2, b1, b2 = np.broadcast_arrays(a1, a2, b1, b2)
    return np.where((a2 > a1) & (b2 > b1), (E(w * a2 * b2) - E(w * a1 * b2) - E(w * a2 * b1) + E(w * a1 * b1)) / w, 0)


def barrier(size):
    w = 2.5 * np.log(size)
    return w - 1j * np.sqrt(size**2 - w * w)


def moduli(w, eps, n=800):
    """int |f|/|Y|"""
    x = ((np.arange(n) + 0.5) / n * 2 - 1) * eps
    return np.exp(w.real * np.outer(x, x)).sum() * (2 * eps / n)**2 / abs(complex(box(w, -eps, eps, -eps, eps)))


def largest_box(w, eps, n=200000):
    """largest modulus of the integral over 200000 random boxes, divided by |Y|"""
    x = np.sort((rng.uniform(-1, 1, (4, n)) * eps * rng.choice([1.0, 0.3, 0.1], (4, n))).reshape(2, 2, n), axis=1)
    x[:, 1] = np.where(rng.random((2, n)) < 0.3, eps, x[:, 1])                      # part of the boxes extends to the end of the window
    return np.abs(box(w, x[0, 0], x[0, 1], x[1, 0], x[1, 1])).max() / abs(complex(box(w, -eps, eps, -eps, eps)))


def without_overlap(w, corners):
    """sum over the sides of N rectangles that do not overlap, divided by Y^N, and 1 or 0 for unit squares; corners: array (samples, N, 2).  The product over the pairs of (1 - overlap) is expanded;
    each overlap restricts the sides from below, so that every term is a product of integrals over boxes"""
    samples, N, _ = corners.shape
    pairs = list(combinations(range(N), 2))
    gap = {p: corners[:, p[1]] - corners[:, p[0]] for p in pairs}
    Y, total = complex(box(w, -EPS, EPS, -EPS, EPS)), np.zeros(samples, complex)
    for r in range(len(pairs) + 1):
        for overlapping in combinations(pairs, r):
            low = np.full((samples, N, 2), -EPS)
            for i, j in overlapping:
                for axis in range(2):
                    first, needed = gap[i, j][:, axis] > 0, np.abs(gap[i, j][:, axis]) - 1        # the body with the smaller coordinate must be longer than the distance
                    low[:, i, axis] = np.where(first, np.maximum(low[:, i, axis], needed), low[:, i, axis])
                    low[:, j, axis] = np.where(~first, np.maximum(low[:, j, axis], needed), low[:, j, axis])
            possible = (low < EPS).all((1, 2))
            product = np.ones(possible.sum(), complex)
            for i in range(N):
                product = product * box(w, low[possible, i, 0], EPS, low[possible, i, 1], EPS) / Y
            total[possible] += (-1)**r * product
    return total, np.prod([1 - (np.abs(g) < 1).all(1) for g in gap.values()], axis=0)


if __name__ == '__main__':
    print('(a)  |w|    eps    int |f|/|Y|    largest integral over a box/|Y|')
    for size in (50, 200, 800, 3200):
        for eps in (EPS, size**(-1 / 3)):
            print('   %5d   %.3f   %8.2f       %.2f' % (size, eps, moduli(barrier(size), eps), largest_box(barrier(size), eps)), flush=True)
    print('(b)  |w|    N    ratio to unit squares      |ratio - 1|   (error)    (int |f|/|Y|)^N')
    for N, samples in ((2, 100000), (3, 40000), (4, 20000)):
        corners = rng.uniform(0, 1.4, (samples, N, 2))
        if N == 4:                                                                  # four unit squares fit in only with one corner in each quadrant
            corners = rng.uniform(0, 0.4, (samples, 4, 2)) + np.array([[0, 0], [1, 0], [0, 1], [1, 1]])
        for size in (50, 200, 800):
            w = barrier(size)
            total, squares = without_overlap(w, corners)
            ratio = total.mean() / squares.mean()
            print('   %5d    %d    %8.4f %+.4f i          %.4f      (%.4f)      %.0e' % (
                size, N, ratio.real, ratio.imag, abs(ratio - 1), np.std(total - ratio * squares) / samples**0.5 / squares.mean(), moduli(w, EPS)**N), flush=True)
