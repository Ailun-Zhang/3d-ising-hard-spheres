"""Rods whose lengths fluctuate around the critical length, at fixed fugacity: the theorem on droplets of fluctuating size in one dimension, where the partition function can be computed exactly.

A rod of the length l has the weight f(l) = zeta (2w)^2 exp[-w + w (l - 1)^2], and lengths with |l - 1| <= eps are admitted.  The critical length l = 1 is a saddle point.  For Re w > 0 the modulus of
f grows away from it, so that int |f| exceeds |Y|, Y = int f, by an arbitrarily large factor.  The partition function of rods with their left ends in [0, L] obeys

    Xi'(s) = int f(l) Xi(s - l) dl,      Xi(s) = 1 for s <= 0,

and is integrated on a grid.

(a) Gas law.  Re w = 1.5 ln|w|, and f is scaled such that Y = -0.8/e.  The free energy per length differs from that of rods of length one with the activity Y by an amount that decreases with |w|
    at fixed eps, although int |f|/|Y| grows.
(b) Zeros.  Near two solutions w_n of Y(w) = -1/e the number of zeros of Xi within a fixed distance grows in proportion to L (winding of the phase around a circle).

    python calculations/hard_bodies/rods.py            30 s
"""
from math import lgamma

import numpy as np


def partition_function(f, first, step, L):
    """f: weights of the lengths first*step, (first + 1)*step, ... with the factors of the trapezoid rule"""
    n, longest = round(L / step), first + len(f) - 1
    X, g = np.ones(longest + n + 1, complex), f[::-1]                               # X[longest + i] = Xi(i step)
    slope = lambda i: g @ X[longest + i - first - len(f) + 1: longest + i - first + 1]
    old = slope(0)
    for i in range(1, n + 1):
        new = slope(i)
        X[longest + i] = X[longest + i - 1] + step / 2 * (old + new)
        old = new
    return X[-1]


def grid(eps, step):
    first, last = round((1 - eps) / step), round((1 + eps) / step)
    l, t = np.arange(first, last + 1) * step, np.full(last - first + 1, step)
    t[[0, -1]] /= 2
    return first, l, t


def equal_rods(z, L):
    return 1 + sum(np.exp(n * np.log(z + 0j) + n * np.log(L - n + 1) - lgamma(n + 1)) for n in range(1, int(L) + 2) if L - n + 1 > 0)


def gas_law(size, eps, L=12., Y=-0.8 / np.e):
    """int |f|/|Y| and |ln Xi - ln Xi(equal rods)|/L"""
    w = 1.5 * np.log(size)
    w = w - 1j * np.sqrt(size**2 - w * w)
    step = 1 / np.ceil(max(400, 12 * size * eps))
    first, l, t = grid(eps, step)
    f = np.exp(w * (l - 1)**2) * t
    f *= Y / f.sum()
    d = np.log(partition_function(f, first, step, L)) - np.log(equal_rods(Y, L))
    return np.abs(f).sum() / abs(Y), abs(complex(d.real, (d.imag + np.pi) % (2 * np.pi) - np.pi)) / L


def solution(start, zeta):
    """w with Y(w) = zeta (2w)^2 e^(-w) (pi/(-w))^(1/2) = -1/e next to the start"""
    w = start
    for _ in range(100):
        F = np.log(4 * zeta) + 2 * np.log(w) - w + np.log(np.pi) / 2 - (np.log(abs(w)) + 1j * np.angle(-w)) / 2 + 1
        w -= (F - 1j * np.pi * (2 * np.round((F.imag / np.pi - 1) / 2) + 1)) / (1.5 / w - 1)
    return w


def zeros(center, distance, L, zeta, eps=0.25, points=96):
    """number of zeros of w -> Xi within the distance from the center"""
    step = 1 / np.ceil(max(300, 3 * abs(center)))
    first, l, t = grid(eps, step)
    circle = center + distance * np.exp(2j * np.pi * np.arange(points) / points)
    X = np.array([partition_function(zeta * (2 * w)**2 * np.exp(-w + w * (l - 1)**2) * t, first, step, L) for w in circle])
    return round(np.angle(np.roll(X, -1) / X).sum() / (2 * np.pi))


if __name__ == '__main__':
    print('(a)  |w|   eps    int |f|/|Y|    difference of the free energies per length')
    for size in (50, 200, 800):
        for eps in (0.30, 0.15):
            print('   %5d   %.2f   %8.2f       %.6f' % (size, eps, *gas_law(size, eps)), flush=True)
    zeta = 0.05
    print('(b) fugacity %.2f, lengths within 0.25 of the critical one: number of zeros' % zeta)
    for start in (5 - 40j, 5 - 160j):
        w = solution(start, zeta)
        for distance in (1.0, 0.5):
            print('   |w - w_n| < %.1f,  w_n = %.2f%+.2f i:   L = 6: %d,  L = 12: %d,  L = 24: %d' % (distance, w.real, w.imag, *(zeros(w, distance, L, zeta) for L in (6., 12., 24.))), flush=True)
