"""The steps of the proof for the Bethe lattice, evaluated numerically.  Names as in the paper: xi cavity variable, t = exp(-2h/kT) = f(xi)/kappa, rho = R(xi) density of reversed spins,

    f(xi) = xi [(1 + u xi)/(1 + xi)]^(q-1),   R(xi) = u xi (1 + xi)/(1 + 2u xi + u xi^2),   kappa = u^((q-2)/2),   u <= u_c = [(q-2)/q]^2.

contour      on the arc xi = r(theta) e^(i theta), u r^2 - A r + 1 = 0, the variable t is real and positive and increases with theta (Lemma 2)
integral     n L_n = (1/pi) int_0^pi Im R tau^(-n) d ln tau, and the integral with n = 0 vanishes (Lemma 3)
sign         Im R changes its sign once, at theta_0 = pi - pi/q, where t = t_0 (Lemma 4)
bounds       u^(q/2) t_0^(1-n) <= n L_n <= R(x_-) t_sp^(-n) (Theorem 1 and its consequence for large droplets)
Stieltjes    Hankel determinants of n L_n become negative, those of the cavity variable stay positive (Section 4)
derivative   third derivative of the magnetization at zero field above the critical temperature (Corollary 8)

    python calculations/bethe_lattice/proof_steps.py            10 s
"""
import random
import sys
from fractions import Fraction as F
from pathlib import Path

from mpmath import mp, mpf

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.bethe_lattice.coefficients import binomial, polynomial, prefactor
from calculations.bethe_lattice.polynomials import evaluate

mp.dps, ORDERS = 40, 30
G = prefactor(ORDERS)
real = lambda x: mpf(x.numerator) / x.denominator if isinstance(x, F) else mpf(x)
critical = lambda q: ((q - 2) / q)**2


def arc(q, u, theta):
    """A(theta) and the point xi(theta)"""
    phi = theta / (q - 1)
    A = (mp.sin(theta - phi) - u * mp.sin(theta + phi)) / mp.sin(phi)
    return A, 2 / (A + mp.sqrt(max(A * A - 4 * u, 0))) * mp.expj(theta)


def ln_f(q, u, xi):
    return mp.log(xi) + (q - 1) * (mp.log(1 + u * xi) - mp.log(1 + xi))


def density(u, xi):
    return u * xi * (1 + xi) / (1 + 2 * u * xi + u * xi * xi)


def slope(q, u, theta):
    """d ln f/d theta on the arc"""
    xi = arc(q, u, theta)[1]
    r = abs(xi)
    return abs(u * xi * xi - (q - 2 - q * u) * xi + 1)**2 / ((q - 1) * (1 - u) * (1 - u * r * r) * r * mp.sin(theta))


def change_of_sign(q, u):
    """t_0"""
    c = mp.cos(mp.pi / q)
    return ((c + mp.sqrt(c * c - u)) / mp.sqrt(u))**(q - 2)


def coefficients(q, u):
    """n L_n, n = 1 ... 30, for rational q and u"""
    return [real(u)**(n * (real(q) - 2) / 2 + 1) * real(evaluate(polynomial(q, n, G), u)) for n in range(1, ORDERS + 1)]


def check(name, value, limit):
    print('%-100s %s' % (name, mp.nstr(value, 3)))
    assert value < limit, name


def contour_and_sign(cases=300):
    random.seed(1)
    real_t, derivative, formula, wrong = 0, 0, 0, 0
    for i in range(cases):
        q = 2 + mpf(10)**random.uniform(-2, 1.5)
        u = critical(q) * (mpf(10)**random.uniform(-4, 0) if i % 5 else 1)
        theta = mp.pi * random.uniform(0.01, 0.99)
        A, xi = arc(q, u, theta)
        wrong += not A > 2 * mp.sqrt(u) or not abs(xi) < u**-mpf(.5)
        real_t = max(real_t, abs(mp.im(ln_f(q, u, xi))))
        derivative = max(derivative, abs(mp.diff(lambda x: mp.re(ln_f(q, u, arc(q, u, x)[1])), theta) / slope(q, u, theta) - 1))
        r, phi = abs(xi), theta / (q - 1)
        closed = u * (1 - u) * r * r * mp.sin(theta) * mp.sin(theta + phi) / (mp.sin(phi) * abs(1 + 2 * u * xi + u * xi * xi)**2)
        formula = max(formula, abs(mp.im(density(u, xi)) - closed) / abs(density(u, xi)))
        turn = mp.pi - mp.pi / q
        wrong += (closed > 0) != (theta < turn) or slope(q, u, theta) <= 0
        formula = max(formula, abs(mp.exp(mp.re(ln_f(q, u, arc(q, u, turn)[1]))) / u**((q - 2) / 2) / change_of_sign(q, u) - 1))
    check('contour: |arg t| at %d random points' % cases, real_t, 1e-30)
    check('contour: closed form of d ln t/d theta against the numerical derivative', derivative, 1e-15)
    check('sign: closed form of Im R, and t_0', formula, 1e-30)
    check('inequalities A > 2 u^(1/2), r < u^(-1/2), growth of t, one change of sign: violations', wrong, 1)


def integral_representation():
    error, zero = 0, 0
    for q, ratio in ((F(3), F(1, 2)), (F(3), F(1)), (F(4), F(9, 10)), (F(5, 2), F(1))):
        u = ratio * critical(q)
        L, x, v = coefficients(q, u), real(q), real(u)
        tau = lambda theta: mp.exp(mp.re(ln_f(x, v, arc(x, v, theta)[1]))) / v**((x - 2) / 2)
        weight = lambda theta: mp.im(density(v, arc(x, v, theta)[1])) * slope(x, v, theta)
        ends = [mpf(10)**-18, mp.pi / 8, mp.pi / 2, mp.pi - mp.pi / x, mpf('0.97') * mp.pi, mp.pi - mpf(10)**-18]
        for n in (1, 2, 5):
            error = max(error, abs(mp.quad(lambda s: weight(s) * tau(s)**-n, ends) / mp.pi / L[n - 1] - 1))
        zero = max(zero, abs(mp.quad(weight, ends)))
    check('integral: n L_n against the exact coefficients, n = 1, 2, 5', error, 1e-15)
    check('integral: the one with n = 0', zero, 1e-15)


def bounds():
    violations, closest = 0, mp.inf
    for q in map(F, ('3', '4', '6', '12', '5/2', '21/10')):
        for ratio in map(F, ('1/100', '1/2', '9/10', '1')):
            u, x = ratio * critical(q), real(q)
            v = real(u)
            b = x - 2 - x * v
            spinodal = 2 / (b + mp.sqrt(max(b * b - 4 * v, 0)))                      # x_-, smaller zero of Q
            t_sp = mp.exp(mp.re(ln_f(x, v, spinodal))) / v**((x - 2) / 2)
            for n, c in enumerate(coefficients(q, u), 1):
                low, high = v**(x / 2) * change_of_sign(x, v)**(1 - n), density(v, spinodal) * t_sp**-n
                violations += not low * (1 - mpf(10)**-30) <= c <= high * (1 + mpf(10)**-30)
                closest = min(closest, c / low)
    check('bounds: violations for n <= %d, 24 pairs of q and u' % ORDERS, violations, 1)
    return closest


def determinant(M):
    M, d = [list(r) for r in M], F(1)
    for i in range(len(M)):
        p = next((k for k in range(i, len(M)) if M[k][i]), None)
        if p is None:
            return F(0)
        if p != i:
            M[i], M[p], d = M[p], M[i], -d
        d *= M[i][i]
        for k in range(i + 1, len(M)):
            c = M[k][i] / M[i][i]
            M[k] = [x - c * y for x, y in zip(M[k], M[i])]
    return d


def stieltjes():
    hankel = lambda s, N, k=0: determinant([[s[i + j + k] for j in range(N)] for i in range(N)])
    u = F(1, 17)
    assert hankel([evaluate(polynomial(F(3), n, G), u) for n in (1, 2, 3)], 2) == -3 * u * (1 - u)                                                    # q = 3, order 2: -3 u^5 (1 - u)
    out = []
    for q in (F(4), F(6)):
        for ratio in (F(1, 2), F(1)):
            u = ratio * critical(q)
            S = [evaluate(polynomial(q, n, G), u) for n in range(1, ORDERS + 1)]
            out.append(next(N for N in range(1, 15) if hankel(S, N) <= 0))
            cavity = [sum(binomial(n * (q - 1), n - 1 - i) * binomial(-n * (q - 1), i) * u**i for i in range(n)) / n for n in range(1, 21)]
            assert all(hankel(cavity, N, k) > 0 for N in range(1, 11) for k in (0, 1))
    print('Stieltjes: smallest order of a Hankel determinant of n L_n that is not positive, q = 4 at u_c/2, u_c and q = 6 at u_c/2, u_c: %d, %d, %d, %d; cavity variable: all positive' % tuple(out))


def third_derivative():
    worst = 0
    for q in map(mpf, ('2.1', '3', '4', '12')):
        for x in (0, mpf('0.5'), mpf('0.95')):
            v, s = x / (q - 1), q - 1                                               # v = tanh(J/kT) < 1/(q-1) above the critical temperature

            def m(h):
                eta = mp.findroot(lambda e: e - h - s * mp.atanh(v * mp.tanh(e)), h / (1 - s * v))
                return mp.tanh(h + q * mp.atanh(v * mp.tanh(eta)))
            formula = -2 * (q * v * (1 - v * v) + (1 - s * v) * (1 + v)**3) / (1 - s * v)**4
            e = mpf(10)**-7
            a = [m(k * e) / (k * e) for k in (1, 2, 3)]
            c = mp.lu_solve(mp.matrix([[1, k**2, k**4] for k in (1, 2, 3)]), mp.matrix(a))
            worst = max(worst, abs(6 * c[1] / e**2 / formula - 1))
    check('derivative: third derivative of the magnetization against the closed form', worst, 1e-15)


if __name__ == '__main__':
    contour_and_sign()
    integral_representation()
    closest = bounds()
    print('   smallest ratio of n L_n to the lower bound %s' % mp.nstr(closest, 8))
    stieltjes()
    third_derivative()
    print('all steps confirmed')
