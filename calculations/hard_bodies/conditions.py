"""The conditions (C1) to (C4) of the general theorem and the lemmas of its proof in numbers.

(a) Theorems 1 and 2, size of the barrier at which their windows open, from the packing number M = 4^d + 1:  ln|w| = 3 (M + 1) ln ln|w|  and  ln|w| = (2M + 3) ln ln|w|.
(b) Lemma 6, insertion of overlap functions under the integrals over the labels, in 3000 random models with 3 to 7 labels.  Test functions are the characters of the cyclic group.  The overlap function is a
    finite sum of their products up to a remainder that obeys (C3), and the integrals of a random function J of the labels, with each label fixed or integrated with a test function, are compared before
    and after the insertion.  The lemma allows the factor B = [2 (1 + G)]^a kappa_0^(a+1) for a inserted factors.
(c) Lemma 10, (C3) for balls: step function of a sum of two sizes, smoothed over the width eta, as a Fourier series that is cut off where the remainder is
    eta/4.  Total weight G of the terms, and the remainder in the mean for a saddle point with a purely imaginary barrier.
(d) (C2) at a point where the second derivative of the exponent vanishes: exp(i s v^3).
(e) (C4) fails for boxes with independent sides: where two boxes meet at a corner, one minus the overlap function is not the indicator function of a product of intervals.  Theorem 3 does not need it.
(f) Lemma 9: the factors b_i are at least 1/12.

    python calculations/hard_bodies/conditions.py            30 s
"""
from itertools import product

import numpy as np
from scipy.optimize import brentq

rng = np.random.default_rng(11)


def windows(d):
    M, solve = 4**d + 1, lambda c: brentq(lambda x: x - c * np.log(x), 10, 1e6)
    return solve(3 * (M + 1)), solve(2 * M + 3)


def insertion():
    """one random model: kappa, kappa_0, G, omega, and the change of J divided by the bound of Lemma 6; None if the weights nearly cancel"""
    n, a = int(rng.integers(3, 8)), int(rng.integers(1, 3))                     # number of labels, number of inserted factors
    k, N = np.arange(n), a + 1
    test = np.exp(2j * np.pi * np.outer(k, k) / n)
    f = np.exp(1j * rng.uniform(0.3, 3) * (k - n / 2)**2) if rng.random() < 0.5 else np.exp(2j * np.pi * rng.uniform(0, 1, n)) * rng.uniform(0.2, 1, n)
    Y = f.sum()
    if abs(Y) < 0.05:
        return None
    kappa, kappa0, factors, G, omega = np.abs(f).sum() / abs(Y), max(1., np.abs(test @ f).max() / abs(Y)), [], 1., 0.
    for _ in range(a):
        overlap = (np.add.outer(k, k) + rng.normal(0, 0.3, (n, n)) > rng.uniform(0.3, 1.7) * n).astype(float)
        F = np.fft.fft2(overlap).ravel() / n**2                                 # overlap = sum of F_ab test_a test_b
        order = np.argsort(-np.abs(F))
        for m in range(int(rng.integers(1, n * n + 1)), n * n + 1):             # number of terms for which the remainder obeys (C3)
            kept = np.zeros_like(F)
            kept[order[:m]] = F[order[:m]]
            r = np.abs(overlap - test.T @ kept.reshape(n, n) @ test)
            mean = max((r @ np.abs(f)).max(), (r.T @ np.abs(f)).max()) / abs(Y)
            if mean <= 1 and kappa * mean <= 1:
                break
        G, omega = max(G, np.abs(kept).sum()), max(omega, mean)
        factors.append(overlap)
    J = rng.normal(size=(n,) * N) + 1j * rng.normal(size=(n,) * N)
    if rng.random() < 0.5:                                                      # product of functions of one label, some with phases that undo the cancellation in f
        v = [np.conj(f) / np.abs(f) * rng.uniform(0.2, 1, n) if rng.random() < 0.3 else rng.normal(size=n) for _ in range(N)]
        J = v[0].astype(complex)
        for x in v[1:]:
            J = np.multiply.outer(J, x)
    q = rng.choice([1.0, 0.3, 3.0])                                             # allowed size of J for a fixed label, for the test function 1, and for the others
    t = q * abs(Y) * rng.choice([1.0, 1.7])
    one = size = np.concatenate([np.full(n, q), [t], np.full(n - 1, kappa0 * t)])
    for _ in range(N - 1):
        size = np.multiply.outer(size, one)

    def largest(T):
        states = np.vstack([np.eye(n), test * f])
        for axis in range(N):
            T = np.moveaxis(np.tensordot(states, T, axes=(1, axis)), 0, axis)
        return (np.abs(T) / size).max()
    before = largest(J)
    for i, overlap in enumerate(factors):
        shape = [1] * N
        shape[i], shape[N - 1] = n, n
        J = J * (overlap if rng.random() < 0.5 else 1 - rng.uniform(0, 1) * overlap).reshape(shape)
    return kappa, kappa0, G, omega, largest(J) / ((2 * (1 + G))**a * kappa0**(a + 1) * before)


def smooth_step(eta):
    """number of terms, their total weight, and the largest remainder of the Fourier series of a function of period 8 that rises from 0 to 1 in |x| < eta"""
    n = np.arange(1, int(40 / eta**2) + 1)
    k, corners = 2 * np.pi * n / 8, [(-eta, 1 / (2 * eta)), (eta, -1 / (2 * eta)), (2, -1.), (3, 1.)]                                          # positions and changes of the slope
    c, c0 = -sum(j * np.exp(-1j * k * x) for x, j in corners) / (8 * k**2), (eta + 2 - eta + 0.5) / 8
    beyond = np.concatenate([np.cumsum(2 * np.abs(c)[::-1])[::-1][1:], [0]]) + 2 * (1 / eta + 2) / (8 * (np.pi / 4)**2) / len(n)
    m = int(np.argmax(beyond <= eta / 4)) + 1
    x = np.concatenate([np.linspace(-1, 1, 1601), np.linspace(-2 * eta, 2 * eta, 401)])
    total = c0 + sum(2 * np.real(np.exp(1j * np.outer(x, k[i:min(m, i + 20000)])) @ c[i:min(m, i + 20000)]) for i in range(0, m, 20000))
    return 2 * m + 1, c0 + 2 * np.abs(c[:m]).sum(), np.abs(total - np.clip((x + eta) / (2 * eta), 0, 1)).max()


def oscillating_window(size):
    """balls in three dimensions with the barrier i |w| and sizes within |w|^(-1/3) of the critical one: kappa, eta, and the remainder of (C3) in the mean, omega and kappa omega"""
    eps = size**(-1 / 3)
    v = np.linspace(-eps, eps, 400001 if size < 1e5 else 4000001)
    f = np.exp(1j * size * v**2 * (2 * v + 3)) * (v[1] - v[0])
    Y = abs(f.sum())
    kappa, eta = np.abs(f).sum() / Y, 0.1 * Y**2 / eps
    omega = 4 * eta / Y + eta * kappa                                           # |r| <= 2 for |sum of the sizes| < eta, and <= eta elsewhere
    return kappa, eta, omega, kappa * omega


def cubic_phase(s):
    """int |f|/|Y|, and the largest integral of f times a plane wave over an interval, divided by |Y|"""
    eps = s**-0.25
    v = np.linspace(-eps, eps, 400001)
    f = np.exp(1j * s * v**3) * (v[1] - v[0])
    largest = 0
    for k in np.concatenate([[0], np.linspace(-6, 6, 41) * s**(1 / 3), -3 * s * np.linspace(0, eps, 12)**2]):
        F = np.concatenate([[0], np.cumsum(f * np.exp(1j * k * v))])[::200]
        largest = max(largest, np.abs(F[:, None] - F).max())
    return 2 * eps / abs(f.sum()), largest / abs(f.sum())


if __name__ == '__main__':
    for d in (2, 3):
        print('(a) d = %d: the window of Theorem 1 opens at ln|w| = %.0f, that of Theorem 2 at ln|w| = %.0f' % (d, *windows(d)))
    models = []
    while len(models) < 3000:
        model = insertion()
        if model:
            models.append(model)
    m = np.array(models).max(0)
    print('(b) %d models, kappa up to %.0f, kappa_0 up to %.0f, G up to %.1f, omega up to %.2f: largest change %.2f of the bound of Lemma 6' % (len(models), *m))
    print('(c)  eta     terms     total weight    /ln(1/eta)    largest remainder/eta')
    for eta in (0.2, 0.05, 0.02, 0.01):
        terms, weight, remainder = smooth_step(eta)
        print('    %.2f   %6d       %.2f           %.2f          %.2f' % (eta, terms, weight, weight / np.log(1 / eta), remainder / eta))
    for size in (1e3, 1e4, 1e6):
        print('    |w| = %.0e: kappa = %.1f, eta = %.1e, omega = %.3f, kappa omega = %.2f' % (size, *oscillating_window(size)))
    for s in (1e4, 1e5, 1e6):
        print('(d) s = %.0e: int |f|/|Y| = %.1f, integrals with plane waves over intervals at most %.2f |Y|' % (s, *cubic_phase(s)))
    apart = [g for g in product((-0.05, 0.05), repeat=2) if not all(max(a, b) < min(a + 1 + u, b + 1) for a, b, u in zip((0., 0.), (1., 1.), g))]
    sides = [sorted({g[j] for g in apart}) for j in range(2)]
    print('(e) boxes that meet at a corner: the set of sides without overlap is a product of intervals: %s' % (sorted(product(*sides)) == sorted(apart)))
    disk = lambda r, n: r * np.sqrt(rng.uniform(0, 1, n)) * np.exp(2j * np.pi * rng.uniform(0, 1, n))
    v, z = disk(0.5, 2000000), disk(2.5, 2000000)                               # v_0 = 1, center of the disk at the origin
    v, z = v[z.real < -0.75], z[z.real < -0.75]
    print('(f) smallest |b_i| in %d samples: %.3f, bound 1/12 = %.3f' % (len(v), np.abs(2.5 * (v - z) / (6.25 - v * np.conj(z))).min(), 1 / 12))
