"""Magnetization and correlation length of the phi^4 theory in three dimensions to three loops.

In a field the field expectation value f is the parameter of the homogeneous phase, with the mass M^2 = V''(f) and the vertices V_3 = 3 f, V_4 = 3.  The density of the free energy to three loops consists of the same graphs as
the weight of a droplet (graphs.py), here with free propagators.  Its derivatives with respect to the external field at zero field are the magnetization and the susceptibility.  With a = 3 hbar/(8 pi)

    M_0 = 1 + a - 0.8871 a^3,        1/chi = 1 + a/2 + 3 a^2/4 - 2.3052 a^3.

The correlation length and the renormalized coupling follow from the expansions of C. Gutsfeld, J. Kuester, and G. Muenster, Nucl. Phys. B 479, 654 (1996), Eqs. (28), (29), and (33),

    1/xi^2 = 1 + 3 a/8 + 3973 a^2/5184 - 2.2846 a^3.

The logarithmic divergence of int G^3 is removed there in a different way than here.  This changes the coefficients of a^3 by -1/2 and -2/3.  (One of the constants in the paper, 25/56, has to be 2/7.)  A relation between
the four quantities, g_R = 3 chi/(M_0^2 xi^4), tests both calculations:  2 ln M_0 - ln chi = -2 ln xi^2 - ln(g_R/g) holds at order a^3 to seven digits.

    python calculations/droplets/three_loop/homogeneous_phase.py          2 s
"""
import mpmath as mp

TETRAHEDRON = mp.mpf('0.1739006')                                                   # int G^6 = pi^6/(2 pi)^9 times this number for M = 1, from the same paper
STEP = mp.mpf('0.02')


def density(x):
    """three-loop term of the density for M^2 = x, f^2 = (2 x + 1)/3, without hbar^2;  int G^3 = -ln(M)/(16 pi^2)"""
    pi, M, V33, V4 = mp.pi, mp.sqrt(x), 3 * (2 * x + 1), mp.mpf(3)                  # V33: square of V_3
    D, G3, G4 = -M / (4 * pi), -mp.log(M) / (16 * pi**2), M / (16 * pi**3) * (mp.log(4 * M / 3) - 1)
    G, pair = lambda k: 1 / (k * k + x), lambda k: mp.atan(k / (2 * M)) / (4 * pi * k)              # Fourier transforms of G and G^2
    integral = lambda F: mp.quad(lambda k: k * k * F(k), [0, 1, 3, 10, 40, 200, mp.inf]) / (2 * pi**2)
    V3_shift, shift2 = -V33 * D / (2 * x), V33 * D * D / (4 * x * x)                # V_3 times the shift of the field at one loop, and the square of the shift
    local = V4 * D / 2 + V3_shift
    return (integral(lambda k: G(k) ** 2 * (local - V33 / 2 * pair(k)) ** 2) / 4 - V4 * D * shift2 / 4 - V3_shift * shift2 / 6 + V4 * V3_shift * G3 / 6 + V4**2 * G4 / 48
            - V4 * V33 * integral(lambda k: pair(k) ** 2 * G(k)) / 8 + V33**2 * pi**6 * TETRAHEDRON / (2 * pi) ** 9 / M**3 / 24)


def derivatives(F):
    """first and second derivative with respect to the external field at zero field:  dx/d(field) = 3 f/x"""
    v, slope = {k: F(1 + k * STEP) for k in range(-3, 4)}, lambda x: 3 * mp.sqrt((2 * x + 1) / 3) / x
    first = (v[3] - 9 * v[2] + 45 * v[1] - 45 * v[-1] + 9 * v[-2] - v[-3]) / (60 * STEP)
    second = (2 * v[3] - 27 * v[2] + 270 * v[1] - 490 * v[0] + 270 * v[-1] - 27 * v[-2] + 2 * v[-3]) / (180 * STEP**2)
    return slope(1) * first, slope(1) ** 2 * second + slope(1) * mp.diff(slope, 1) * first


def logarithm(c):
    """coefficients of ln(1 + c_1 a + c_2 a^2 + c_3 a^3)"""
    return c[0], c[1] - c[0] ** 2 / 2, c[2] - c[0] * c[1] + c[0] ** 3 / 3


if __name__ == '__main__':
    mp.mp.dps = 25
    pi, unit = mp.pi, 8 * mp.pi / 3
    one = derivatives(lambda x: x ** mp.mpf(1.5) / (12 * pi))
    two = derivatives(lambda x: (mp.mpf(3) / 8 * x + mp.mpf(3) / 8 - (2 * x + 1) * mp.log(x) / 8) / (16 * pi**2))
    three = derivatives(density)
    M0, chi = [[v[k] * unit**n for n, v in ((1, one), (2, two), (3, three))] for k in (0, 1)]
    inverse = -chi[0], chi[0] ** 2 - chi[1], -(chi[0] ** 3) + 2 * chi[0] * chi[1] - chi[2]
    print('magnetization  M_0    = 1 + %.6f a %+.6f a^2 %+.7f a^3' % tuple(map(float, M0)))
    print('susceptibility 1/chi  = 1 + %.6f a %+.6f a^2 %+.7f a^3' % tuple(map(float, inverse)))
    q = [mp.mpf(1) / 4, mp.mpf(4) / 3]
    ln, constant = mp.log(q[1]), pi**2 / 48 - mp.log(q[1]) ** 2 / 8 - mp.log(q[1]) / 3 - mp.polylog(2, q[0]) / 4
    f = lambda a, b: mp.mpf(a) / b
    length = f(3, 8), f(3973, 5184), -f(101245, 41472) + f(21535, 2592) * ln - f(1723, 48) * constant - f(3345, 1024) * TETRAHEDRON - f(1, 2)
    coupling = -f(7, 4), f(17099, 5184), -f(4051, 576) + f(21319, 1296) * ln - f(1045, 24) * constant - f(2849, 512) * TETRAHEDRON - f(2, 3)
    print('correlation length 1/xi^2 = 1 + %.6f a %+.6f a^2 %+.7f a^3' % tuple(map(float, length)))
    left, right = [2 * a + b for a, b in zip(logarithm(M0), logarithm(inverse))], [2 * a - b for a, b in zip(logarithm(length), logarithm(coupling))]
    print('test at order a^3:  2 ln M_0 - ln chi = %.7f,   -2 ln xi^2 - ln(g_R/g) = %.7f' % (left[2], right[2]))
