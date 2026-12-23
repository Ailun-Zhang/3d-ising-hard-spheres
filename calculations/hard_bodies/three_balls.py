"""Three balls of fluctuating size that touch one another: the sum over the sizes stays bounded, although the sum of the moduli grows.

Near the critical size the weight of a droplet in three dimensions is f(v) = exp[w (3 v^2 + 2 v^3)] with the size 1 + v, |v| <= eps.  Here eps = |w|^(-1/3) and Re w = 2 ln|w|, so that |f| is largest at
the ends of the window.  Two balls of diameters 1 + v_i, 1 + v_j overlap if (v_i + v_j)/2 exceeds their distance minus one.

    Phi      largest modulus of the Fourier transform of f, divided by |Y|, Y = int f.  It stays bounded: assumption (C2) of the general theorem for plane waves
    triple   largest modulus of int f f f dv_1 dv_2 dv_3/Y^3, restricted for each of the three pairs to sizes at which the two balls overlap, or do not overlap, over 60 choices of the distances
    moduli   (int |f|/|Y|)^3, the bound that follows from absolute values

    python calculations/hard_bodies/three_balls.py            1 min
"""
import numpy as np

rng = np.random.default_rng(5)


def triple(distances, signs, v, middle, f, F):
    """integral over the sizes with sign (v_i + v_j - u_ij) > 0 for the pairs 12, 13, 23; F: integral of f, for the inner integration"""
    (u12, u13, u23), (s12, s13, s23), total = distances, signs, 0j

    def inner(t):
        x = (np.clip(t, v[0], v[-1]) - v[0]) / (v[1] - v[0])
        k = np.minimum(x.astype(int), len(v) - 2)
        return F[k] * (1 - x + k) + F[k + 1] * (x - k)
    for v1, f1 in zip(middle, f):
        m = s12 * (v1 + middle - u12) > 0
        low, high = np.full(m.sum(), v[0]), np.full(m.sum(), v[-1])
        for sign, bound in ((s13, u13 - v1), (s23, u23 - middle[m])):
            low, high = (np.maximum(low, bound), high) if sign > 0 else (low, np.minimum(high, bound))
        k = high > low
        total += f1 * (f[m][k] * (inner(high[k]) - inner(low[k]))).sum()
    return total


if __name__ == '__main__':
    print('   |w|    eps    int |f|/|Y|    Phi     triple    moduli')
    for size in (300, 1000, 3000, 10000):
        w = 2 * np.log(size)
        w, eps = w - 1j * np.sqrt(size**2 - w * w), size**(-1 / 3)
        n = int(max(1000, 60 * eps**2 * size))
        v = np.linspace(-eps, eps, n + 1)
        middle = (v[1:] + v[:-1]) / 2
        f = np.exp(w * (3 * middle**2 + 2 * middle**3)) * (v[1] - v[0])
        F = np.append(0, np.cumsum(f))
        Y = F[-1]
        ratio = np.abs(f).sum() / abs(Y)
        xi = np.linspace(-9 * size * eps, 9 * size * eps, 4001)
        phi = max(np.abs(np.exp(1j * np.outer(x, middle)) @ f).max() for x in np.array_split(xi, 40)) / abs(Y)
        largest = 0
        for _ in range(60):
            distances = rng.normal(size=3) * rng.choice([1., 3., 8.]) / np.sqrt(6 * size)
            largest = max(largest, abs(triple(distances, rng.choice([-1, 1], size=3), v, middle, f, F) / Y**3))
        print(' %5d   %.3f   %6.2f        %.2f    %.2f      %.0f' % (size, eps, ratio, phi, largest, ratio**3), flush=True)
