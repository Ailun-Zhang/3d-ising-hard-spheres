"""One dimension: a theory with a barrier, critical droplets, and walls that attract each other, in which the pressure of the droplets at the Yang-Lee edge is known exactly.

    H = p^2/2 + x^2/2 + g^(1/2) x^3,      barrier w = 2/(15 g).

The metastable ground state is continued to complex g on two routes.  They differ in the direction in which the wave function decays at negative x.  Droplets (bounces) appear on the long
route only.  Two bounces at the distance T attract each other with the energy -(8/g) e^(-T).  The continuation from a repulsion, 8/g -> (8/g) e^(-i pi), gives rods with the mean contact distance

    d_c = ln(60 w) + gamma_E - i pi

and the variance pi^2/6.  Hard rods have the critical pressure p_c = -1, so that the equation of the Letter reads E_0 - E = -1/d_c.  The first singular point of the long route, where two levels
cross, is the Yang-Lee edge of the theory.  The solution of the gas with this distribution of the contact distance is p = z Gamma(1 + p) (60 w e^(-i pi))^(-p), z = i (30 w/pi)^(1/2) e^(-w).

At the edge two ratios are compared with hard rods, for which p_c/Y_c = e and p = p_c [1 - 2^(1/2) (1 - Y/Y_c)^(1/2) + ...]:

    (E_0 - E)/z,  with the weight z of one bounce;        A/(E_0 - E),  with the amplitude A of (1 - w/w_e)^(1/2) in E_0 - E.

z = i (30 w/pi)^(1/2) e^(-w) (1 - 169 g/16 - 44507 g^2/512 - ...) is known to fourth order in g (U. D. Jentschura, J. Zinn-Justin, arXiv:1001.4313, Eq. (56a)).

    python calculations/yang_lee_edge/cubic_oscillator.py        1 s: the first five singular points, and the two ratios at the edge
"""
import numpy as np
from scipy.special import gamma, psi


def levels(w, route, size=160):
    """eigenvalues in oscillator functions of s, x = e^(i a) s: a = (arg w + pi)/10 on the long route, (arg w - pi)/10 on the short one"""
    g, a = 2 / (15 * w), (np.angle(w) + route * np.pi) / 10
    n = np.arange(size + 6)
    x = np.diag(np.sqrt(n[1:] / 2), 1)
    x = x + x.T
    x2 = x @ x
    H = (np.diag(2 * n + 1.) - x2) / 2 * np.exp(-2j * a) + x2 / 2 * np.exp(2j * a) + np.sqrt(abs(g)) * np.exp(-0.5j * np.angle(w) + 3j * a) * (x2 @ x)
    return np.linalg.eigvals(H[:size, :size])


def gas(n):
    """w and p at the n-th critical point of the gas"""
    w, p = 2j * np.pi * n - 1j * np.pi / 2 + np.log(100 * n), -0.15
    for _ in range(300):
        L = np.log(60 * w) - 1j * np.pi
        for _ in range(100):                                                        # critical: d ln z/dp = 0
            p = -1 / (L - psi(1 + p))
        ln_z = np.log(-p) - 1j * np.pi * (2 * n - 1) - np.log(gamma(1 + p)) + p * L
        w = 0.5j * np.pi + 0.5 * np.log(30 * w / np.pi) - ln_z
    return w, p


def crossing(w, E):
    """point near w at which two levels near E coincide: root of the square of their difference"""
    def square(w, E):
        v = levels(w, 1)
        a, b = v[np.argsort(abs(v - E))[:2]]
        return (a - b)**2, (a + b) / 2
    old, (f0, E), new = w, square(w, E), w * (1 + 1e-3j)
    for _ in range(60):
        f1, E = square(new, E)
        step = -f1 * (new - old) / (f1 - f0)
        old, f0, new = new, f1, new + step * min(1, 0.3 / abs(step))
        if abs(new - old) < 1e-10:
            break
    return new, E


def contact(w):
    return np.log(60 * w) + np.euler_gamma - 1j * np.pi


def weight(w, order):
    """weight z of one bounce"""
    c, g = (1, -169 / 16, -44507 / 512, -86071851 / 40960, -189244716209 / 2621440), 2 / (15 * w)
    return 1j * np.sqrt(30 * w / np.pi) * np.exp(-w) * sum(c[k] * g**k for k in range(order + 1))


def ratios(w, E, E0):
    """(E_0 - E)/z with three and with four corrections, and A/(E_0 - E), divided by the values of hard rods whose contact distance fluctuates"""
    square, h = [], 1e-5
    for turn in np.arange(8) * np.pi / 4:                                           # (E_a - E_b)^2 = 4 A^2 (1 - w/w_e)
        e = 1e-3 * np.exp(1j * turn)
        v = levels(w * (1 - e), 1)
        a, b = v[np.argsort(abs(v - E))[:2]]
        square.append((a - b)**2 / (4 * e))
    ln_Y = lambda w: np.log(weight(w, 3) * contact(w))
    strength = np.sqrt(np.mean(square)) / (E0 - E) / np.sqrt(2 * (ln_Y(w * (1 + h)) - ln_Y(w * (1 - h))) / (2 * h))                              # A_p/p_c = -2^(1/2);  d ln Y/d ln w
    second_order = 1 - np.pi**2 / 12 / contact(w)**2
    return [(E0 - E) / weight(w, order) / np.e / second_order for order in (3, 4)] + [(strength if strength.real > 0 else -strength) / second_order]


if __name__ == '__main__':
    polar = lambda z: '%.3f exp(%+.3f i)' % (abs(z), np.angle(z))
    print(' n     w                     |w|     arg w      d_c                    (E_0 - E) d_c/p_c      gas: spread of the contact distance')
    for n in range(1, 6):
        w0, p = gas(n)
        w, E = crossing(w0, 0.5 - p)
        short = levels(w, -1)
        E0 = short[np.argmin(abs(short - 0.5))]
        d = contact(w)
        if n == 1:
            edge = w, E, E0
        for _ in range(100):
            p = -1 / (d - np.euler_gamma - psi(1 + p))
        print(' %d   %.4f %+.4f i    %6.3f   %.2f      %-20s   %-20s   %s' % (n, w.real, w.imag, abs(w), np.degrees(np.angle(w)), polar(d), polar(-(E0 - E) * d), polar(-p * d)))
    print('at the edge, divided by hard rods\n   (E_0 - E)/z:  %s and %s with three and four corrections in z\n   A/(E_0 - E):  %s' % tuple(map(polar, ratios(*edge))))
