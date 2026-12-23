"""Contact of two critical droplets in d = 2: mean and variance of the contact distance of two fluctuating walls.

Near the contact the distance of the walls is a Brownian path minus a parabola.  In units (Sigma f)^(-1/3), f the driving force, the contact distance
exceeds 2R by the maximum M of the path.  With lambda = pi/w = f/Sigma^2 (mass of the wall 1, R = 1/f) and

    d_c/2R - 1 = mu,    mu = mu1 lambda^(2/3) + mu3 lambda^(4/3),       relative variance  v = v3 lambda^(4/3),

    mu1 = <M>/2,    mu3 = (1/2) d<M>/d eps (relativistic kinetic energy, eps = lambda^(2/3)),    v3 = [<M^2> - <M>^2 - 2 <|t*|>]/4,

t* = position of the maximum.  P(M < s) = S(s)^2 with S from the resolvent of the Airy operator on the half line (one side of the maximum):

    S(s) = 1 - Int dz/(2 pi i) B(z) Ai(z+s)/Ai(z),      B(z) = Int_0^infinity exp(z tau - tau^3/3) dtau.

    python calculations/droplets/walls_2d/contact_distance.py       25 s; the last lines check <M> and <M^2> with a finite-difference solution
"""
import numpy as np
from scipy.integrate import simpson
from scipy.interpolate import CubicSpline
from scipy.linalg import solve_banded
from scipy.special import airye

U, POINTS, STRETCH, LINE = 11.5, 24001, 0.25, -0.61370123                          # contour z = LINE + i y, y = q|q|, q = STRETCH sinh(u)
u = np.linspace(-U, U, POINTS)
q = STRETCH * np.sinh(u)
jacobian = 2 * np.abs(q) * STRETCH * np.cosh(u)
z = LINE + 1j * q * np.abs(q)


def airy_parts(z):
    """Ai(z) = exp(-(2/3) z^(3/2)) P(z); returns P and Ai'/Ai, by the asymptotic series for |z| > 60"""
    P, L = np.empty(z.shape, complex), np.empty(z.shape, complex)
    far = np.abs(z) > 60
    a, da, _, _ = airye(z[~far])
    P[~far], L[~far] = a, da / a
    w = z[far]
    x = (2 / 3) * w * np.sqrt(w)
    c, su, sv = 1., 0, 0
    for k in range(12):
        c = c * (6 * k - 5) * (6 * k - 3) * (6 * k - 1) / (216 * k * (2 * k - 1)) if k else 1.
        su, sv = su + (-1)**k * c * x**-k, sv + (-1)**k * (-(6 * k + 1) / (6 * k - 1) * c if k else 1.) * x**-k
    P[far], L[far] = su / (2 * np.sqrt(np.pi) * w**0.25), -np.sqrt(w) * sv / su
    return P, L


def inhomogeneous():
    """B(z), B'(z) and the fifth derivative on the contour; asymptotic series where |Im z| > 50"""
    tau = np.linspace(0, 9, 24001)
    weight = np.ones(tau.size)
    weight[1:-1:2], weight[2:-1:2] = 4, 2
    weight *= np.exp(-tau**3 / 3 + LINE * tau) * (tau[1] - tau[0]) / 3
    B, dB, B5 = (np.empty(POINTS, complex) for _ in range(3))
    big = np.abs(z.imag) > 50
    near = np.where(~big)[0]
    for part in np.array_split(near, near.size // 400):
        wave = np.exp(1j * np.outer(z.imag[part], tau)) * weight
        B[part], dB[part] = wave.sum(1), (wave * tau).sum(1)
    B5[near] = 4 * z[near] * B[near] + z[near]**2 * dB[near] + 3                     # B'' = z B + 1
    x, term = z[big], -1 / z[big]
    s, s5 = 0, 0
    for k in range(9):
        n = 3 * k + 1
        s, s5 = s + term, s5 - term * n * (n + 1) * (n + 2) * (n + 3) * (n + 4) / x**5
        term = term * (3 * k + 1) * (3 * k + 2) * (3 * k + 3) / ((k + 1) * 3) / x**3
    B[big], B5[big] = s, s5
    return B, B5


B, B5 = inhomogeneous()
A0, L0 = airy_parts(z)


def survival(s):
    """S(s), its derivative with respect to eps, and its response to an additional drift"""
    a, L = airy_parts(z + s)
    ratio = a / A0 * np.exp(-(2 / 3) * z * np.sqrt(z) * np.expm1(1.5 * np.log1p(s / z)))
    integral = lambda g: (simpson(g * jacobian, x=u) / (2 * np.pi)).real
    change = ((z + s)**2 * L - z * z * L0) / 20 + s / 5
    return 1 - integral(B * ratio), integral((B5 / 20 + B * change) * ratio), integral((s * B + z * B + 1) * ratio)


def moments():
    s = np.concatenate([np.geomspace(0.01, 0.1, 15)[:-1], np.linspace(0.1, 1, 46), np.linspace(1.04, 10, 225)])
    S, S1, Sa = np.vstack([[0, 0, 0], [survival(v) for v in s]]).T
    s = np.concatenate([[0], s])
    integral = lambda f: float(CubicSpline(s, f).integrate(0, s[-1]))
    return integral(1 - S**2), integral(2 * s * (1 - S**2)), integral(S * Sa), -2 * integral(S * S1)


def finite_differences(nx, nt, X=9.0, T=6.0):
    """<M>, <M^2> from the backward diffusion equation dQ/dt + t dQ/dx + (1/2) d^2Q/dx^2 = 0, Q(0) = 0 (units of W(t) - t^2/2)"""
    x, h, dt = np.linspace(0, X, nx + 1), X / nx, T / nt
    Q = np.ones(nx + 1)
    Q[0] = 0
    for i in range(nt):
        drift, a, implicit = (T - (i + 0.5) * dt) / (2 * h), 0.5 / h**2, 1.0 if i < 4 else 0.5
        lo, mid, up = a - drift, -2 * a, a + drift
        rhs = Q[1:-1] + (1 - implicit) * dt * (lo * Q[:-2] + mid * Q[1:-1] + up * Q[2:])
        rhs[-1] += implicit * dt * up
        band = np.zeros((3, nx - 1))
        band[0, 1:], band[1], band[2, :-1] = -implicit * dt * up, 1 - implicit * dt * mid, -implicit * dt * lo
        Q[1:-1] = solve_banded((1, 1), band, rhs)
    return np.array([simpson(1 - Q**2, x=x), simpson(2 * x * (1 - Q**2), x=x)])


if __name__ == '__main__':
    m, m2, position, slope = moments()
    print('<M> = %.7f, <M^2> = %.7f, <|t*|> = %.7f' % (m, m2, position))
    print('mu1 = %.7f,   mu3 = %.7f,   v3 = %.7f' % (m / 2, slope / 2, (m2 - m * m - 2 * position) / 4))
    a, b = finite_differences(1000, 2000), finite_differences(2000, 4000)
    r = (b + (b - a) / 3) * np.array([2**(1 / 3), 2**(2 / 3)])
    print('finite differences: <M> = %.6f, <M^2> = %.6f' % tuple(r))
