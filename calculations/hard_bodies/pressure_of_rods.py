"""Exact pressure of rods whose lengths fluctuate: the integral equation p = int f(l) e^(-p l) dl in one dimension.

(a) Lengths in a narrow window |l - 1| <= eps, with an oscillating weight whose moduli add up to 6.6.  The pressure differs from that of rods of length one with the same activity Y = int f by a fraction of
    kappa eps, where kappa bounds the integrals of f over intervals, on the whole circle |Y| = 0.9/e.
(b) All lengths l > 0, f(l) = zeta (2w)^a l^(-alpha) exp[-w + w (l - 1)^2].  The pressure, as a function of w, has a branch point close to every solution w_1 of Y(w_1) = Y_c = -1/e.  There

        ln Y - ln Y_c = (1 - alpha + alpha^2)/(4 w) + ...,

    so that the branch point lies at a distance of the order 1/|w| from w_1.

    python calculations/hard_bodies/pressure_of_rods.py            10 s
"""
import numpy as np
import sympy as sp


def narrow_window(eps):
    """int |f|, kappa, and the largest difference of the pressures"""
    v = np.linspace(-eps, eps, 8001)
    f = np.exp(40j * (v / eps)**2)
    f /= f.sum()
    F = np.cumsum(f)[::50]
    kappa, largest = np.abs(F[:, None] - F).max(), 0
    for Y in 0.9 / np.e * np.exp(1j * np.linspace(0, 2 * np.pi, 25)):
        p = q = 0j                                                              # fluctuating and equal rods
        for k in range(1, 61):                                                  # continuation in the activity
            y = Y * k / 60
            for _ in range(4):
                h = f * np.exp(-p * v)
                p -= (p - y * np.exp(-p) * h.sum()) / (1 + y * np.exp(-p) * (h.sum() + (h * v).sum()))
                q -= (q - y * np.exp(-q)) / (1 + y * np.exp(-q))
        largest = max(largest, abs(p - q))
    return np.abs(f).sum(), kappa, largest


def shift():
    """coefficient of 1/w in ln Y - ln Y_c at the branch point, from the first correction to the saddle point: ln int = ln(Gaussian) + [p^2/4 + alpha p/2 + alpha (alpha+1)/4]/w"""
    p, alpha = sp.symbols('p alpha')
    return sp.factor((p**2 / 4 + alpha * p / 2 + alpha * (alpha + 1) / 4).subs(p, -1))


def integral(p, w, alpha):
    """int_0^infinity l^(-alpha) exp[w (l-1)^2 - p (l-1)] dl for Re w < 0"""
    x, g = np.polynomial.legendre.leggauss(400)
    ends, total = np.concatenate([[0], np.linspace(0.02, 1 + 12 / np.sqrt(-w.real), 60)]), 0
    for a, b in zip(ends[:-1], ends[1:]):
        if a == 0:                                                              # l = b s^8 removes the singularity at l = 0
            s = (x + 1) / 2
            l, weight = b * s**8, g / 2 * b * 8 * s**7
        else:
            l, weight = ((b - a) * x + a + b) / 2, g * (b - a) / 2
        total += np.sum(weight * l**-alpha * np.exp(w * (l - 1)**2 - p * (l - 1)))
    return total


def branch_point(w, alpha):
    """w (ln Y - ln Y_c) at the point where d ln Y/dp = 0"""
    gauss = np.sqrt(np.pi) * np.exp(-(np.log(abs(w)) + 1j * np.angle(-w)) / 2)
    ln_Y, p, h = lambda p: np.log(-p) + p - np.log(integral(p, w, alpha) / gauss), -1 + 0j, 1e-4
    for _ in range(30):
        low, middle, high = ln_Y(p - h), ln_Y(p), ln_Y(p + h)
        p -= (high - low) / 2 * h / (high - 2 * middle + low)
    return w * (ln_Y(p) + 1)


if __name__ == '__main__':
    print('(a)  eps    int |f|   kappa    largest difference of the pressures     divided by kappa eps')
    for eps in (0.1, 0.05, 0.02):
        moduli, kappa, largest = narrow_window(eps)
        print('    %.2f    %.1f      %.2f     %.1e                                 %.4f' % (eps, moduli, kappa, largest, largest / (kappa * eps)))
    print('(b) w (ln Y - ln Y_c) at the branch point: %s' % shift())
    for alpha in (0., 0.5, -1.):
        for size in (60, 240):
            value = branch_point(size * np.exp(-1j * (np.pi / 2 + 0.35)), alpha)
            print('    alpha = %+.1f, |w| = %3d:  %.4f %+.4f i     expected %.4f' % (alpha, size, value.real, value.imag, (1 - alpha + alpha**2) / 4))
