"""Ellipses whose three shape parameters fluctuate around the critical disk: the assumptions of the theorem on droplets of fluctuating shape, and the sum over the shapes of two droplets.

K is the disk of diameter one and K(p) = (1 + p)K with a symmetric 2 x 2 matrix p = [[a, c], [c, b]], |p|^2 = tr p^2.  The energy is w e(p), e(p) = 2 S(p)/S(0) - V(p)/V(0) with the perimeter S and the
area V.  Shapes with |p| <= eps are admitted, with a smooth cutoff, and Re w = 2 ln|w|.

(a) e(p) = 1 - l^2 + (3/4) |p_0|^2 + O(|p|^3) with p = l + p_0, tr p_0 = 0: a saddle point with one unstable direction.
(b) Two ellipses at the distance y overlap if their contact function (minimum over the direction n of |(1 + p)n|/2 + |(1 + p')n|/2 - n.y) is positive.  It differs from the linear function
    1 - |y| + (y.p y + y.p' y)/(2 |y|^2) by less than eps^2.  Test: a different criterion for the overlap of ellipses (Perram and Wertheim).
(c) Sum over the shapes of two overlapping ellipses, divided by Y^2, Y = int f.  The part in which overlap is given by the linear function is computed by quadrature.  It stays bounded and tends to
    erfc[(|y| - 1)(-6 w)^(1/2)]/2, although int |f|/|Y| grows.  The remainder is computed by Monte Carlo sampling in the thin region where the two conditions differ.

    python calculations/hard_bodies/ellipses.py            30 s for (a), (b), and |w| = 200, 800
    python calculations/hard_bodies/ellipses.py --all      5 min: also |w| = 3200, 12800
"""
import sys

import numpy as np
from scipy.special import ellipe, erfc

rng = np.random.default_rng(11)


def energy(a, b, c):
    mean, r = 1 + (a + b) / 2, np.hypot((a - b) / 2, c)
    long, short = mean + r, mean - r                                                # twice the half axes
    return 4 * long * ellipe(1 - (short / long)**2) / np.pi - long * short


def contact(p, q, y, steps=40):
    """minimum over the direction by Newton steps, from the direction of y"""
    t, h = np.full_like(p[0], np.arctan2(y[1], y[0])), 1e-4

    def F(t):
        x, z = np.cos(t), np.sin(t)
        return sum(np.hypot((1 + a) * x + c * z, c * x + (1 + b) * z) for a, b, c in (p, q)) / 2 - x * y[0] - z * y[1]
    for _ in range(steps):
        low, middle, high = F(t - h), F(t), F(t + h)
        slope, curvature = (high - low) / (2 * h), (high - 2 * middle + low) / h**2
        t = t - np.clip(slope / np.maximum(curvature, 0.2), -0.2, 0.2)
        if np.abs(slope).max() < 1e-9:
            break
    return F(t)


def overlap_function(p, q, y):
    """Perram and Wertheim: the ellipses with the matrices A = (1 + p)^2/4, B = (1 + q)^2/4 overlap if max over 0 < x < 1 of x (1 - x) y [(1 - x) A + x B]^(-1) y is smaller than one"""
    A, B = ((((1 + a)**2 + c * c) / 4, ((1 + b)**2 + c * c) / 4, c * (2 + a + b) / 4) for a, b, c in (p, q))
    largest = np.zeros_like(p[0])
    for x in np.linspace(0.02, 0.98, 193):
        m = [(1 - x) * A[i] + x * B[i] for i in range(3)]
        largest = np.maximum(largest, x * (1 - x) * (m[1] * y[0]**2 - 2 * m[2] * y[0] * y[1] + m[0] * y[1]**2) / (m[0] * m[1] - m[2]**2))
    return largest


def shapes(n, eps):
    """a, b, c, uniform in |p| < eps"""
    g = rng.normal(size=(3, n))
    g *= eps * rng.random(n)**(1 / 3) / np.sqrt((g**2).sum(0))
    return g[0], g[1], g[2] / 2**0.5


def cutoff(u2):
    """smooth, 1 for |p|/eps < 1/2 and 0 for |p|/eps > 1"""
    x = np.clip(2 * np.sqrt(u2) - 1, 1e-9, 1 - 1e-9)
    s = np.exp(-1 / (1 - x))
    return np.where(u2 <= 0.25, 1., np.where(u2 >= 1, 0., s / (s + np.exp(-1 / x))))


def weight(w, eps, a, b, c):
    return np.exp(-w * (energy(a, b, c) - 1)) * cutoff(np.minimum((a * a + b * b + 2 * c * c) / eps**2, 1.))


def two_droplets(size, eps, runs=40, samples=200000):
    w = 2 * np.log(size)
    w = w - 1j * np.sqrt(size**2 - w * w)
    x, g = np.polynomial.legendre.leggauss(int(max(300, 12 * size * eps**2)))
    u, h = np.polynomial.legendre.leggauss(int(max(120, 5 * size * eps**2)))
    a, density, modulus = eps * x, np.zeros(len(x), complex), np.zeros(len(x))
    for i in range(len(x)):                                                         # integral over b and c at fixed a
        R = np.sqrt(eps**2 - a[i]**2)
        top = np.sqrt((R**2 - (R * u)**2) / 2)
        c, area = top[:, None] * u, R * h[:, None] * top[:, None] * h
        f = weight(w, eps, a[i], np.broadcast_to(R * u[:, None], c.shape), c) * area
        density[i], modulus[i] = f.sum(), np.abs(f).sum()
    Y, fine = (density * g).sum() * eps, np.linspace(-eps, eps, 40001)
    f, step = np.interp(fine, a, density.real) + 1j * np.interp(fine, a, density.imag), fine[1] - fine[0]
    F = np.append(0, np.cumsum((f[1:] + f[:-1]) * step / 2))
    rows, slab = [], 0.9 * eps**2
    for gap in np.array([0., 0.5, 1.5, -1.]) / np.sqrt(6 * size):                    # |y| - 1; y along the first axis
        rest = F[-1] - np.interp(2 * gap - fine, fine, F.real) - 1j * np.interp(2 * gap - fine, fine, F.imag)                                         # partners with a + a' > 2 gap
        linear = (((f * rest)[1:] + (f * rest)[:-1]) * step / 2).sum() / F[-1]**2
        values = []
        for _ in range(runs):
            p, second = shapes(samples, eps), 2 * slab * (2 * rng.random(samples) - 1)
            second = second + 2 * gap - p[0]                                        # a' in the region where linear and exact condition can differ
            inside = np.abs(second) < eps
            p, second, R = [v[inside] for v in p], second[inside], np.sqrt(eps**2 - second[inside]**2)
            t, r = 2 * np.pi * rng.random(len(R)), np.sqrt(rng.random(len(R)))
            q = second, R * r * np.cos(t), R * r * np.sin(t) / 2**0.5
            difference = (contact(p, q, (1 + gap, 0.), 6) > 0).astype(float) - (p[0] + q[0] > 2 * gap)
            k = difference != 0
            value = weight(w, eps, *(v[k] for v in p)) * weight(w, eps, *(v[k] for v in q)) * difference[k] * np.pi * R[k]**2 / 2**0.5
            values.append(value.sum() / samples * 4 * slab * 4 * np.pi / 3 * eps**3 / 2**0.5 / Y**2)
        rows.append((gap, linear, erfc(gap * np.exp(np.log(-6 * w) / 2)) / 2, np.mean(values), np.std(values) / (runs - 1)**0.5))
    return modulus @ g * eps / abs(Y), rows


if __name__ == '__main__':
    print('(a) largest |e - quadratic form|/|p|^3: ', end='')
    for eps in (0.1, 0.05, 0.02):
        a, b, c = shapes(200000, eps)
        l, r = (a + b) / 2, np.sqrt(a * a + b * b + 2 * c * c)
        k = r > 0.3 * eps
        print(' %.3f (eps = %.2f)' % ((np.abs(energy(a, b, c) - (1 - l * l + 0.75 * ((a - l)**2 + (b - l)**2 + 2 * c * c))) / r**3)[k].max(), eps), end='')
    print('\n(b) contact function minus linear function, largest value/eps^2; disagreements with the other criterion')
    for eps in (0.1, 0.05, 0.02):
        largest, wrong, total = 0, 0, 0
        for _ in range(20):
            t, distance = 2 * np.pi * rng.random(), 1 + eps * (2 * rng.random() - 1)
            y, p, q = (distance * np.cos(t), distance * np.sin(t)), shapes(20000, eps), shapes(20000, eps)
            s = [(u + v) / 2 for u, v in zip(p, q)]
            exact = contact(p, q, y)
            largest = max(largest, np.abs(exact - (1 - distance + s[0] * np.cos(t)**2 + s[1] * np.sin(t)**2 + 2 * s[2] * np.sin(t) * np.cos(t))).max() / eps**2)
            k = np.abs(exact) > 3e-4                                                # resolution of the other criterion
            wrong, total = wrong + ((exact > 0) != (overlap_function(p, q, y) < 1))[k].sum(), total + k.sum()
        print('    eps = %.2f:  %.3f;  %d of %d' % (eps, largest, wrong, total), flush=True)
    print('(c)  |w|    eps    int |f|/|Y|    |y| - 1    linear condition    error function     remainder (error)')
    for size, eps in ((200, 0.20), (800, 0.15), (3200, 0.11), (12800, 0.075))[:4 if '--all' in sys.argv else 2]:
        moduli, rows = two_droplets(size, eps, 40 if '--all' in sys.argv else 12)
        for gap, linear, law, remainder, error in rows:
            print('   %5d   %.3f   %7.2f       %+.4f     %+.3f%+.3f i      %+.3f%+.3f i      %+.3f%+.3f i (%.3f)' % (
                size, eps, moduli, gap, linear.real, linear.imag, law.real, law.imag, remainder.real, remainder.imag, error), flush=True)
