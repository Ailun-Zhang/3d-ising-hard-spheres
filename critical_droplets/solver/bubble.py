"""The critical droplet of phi^4 theory in d dimensions at real or complex field, and the contact of two droplets.

Units: lengths in 1/m (m: mass of the stable phase at zero field), phi in units of its value at zero field.  The profile solves

    f'' + (d-1) f'/X = f (f^2 - 1)/2 + j,      f -> f_meta (near +1) for X -> infinity,  f near -1 inside,       R = (d-1)/(3j).

For complex field j = |j| e^(-i phase) the equation is solved on the ray X = e^(i phase) x, x > 0, which avoids the poles of the wall.  Chebyshev
collocation; the solution at real j is continued in the phase.

Contact.  f_meta - f -> B g(X) far outside, g(X) = (2 m'/pi)^(1/2) X^(1-d/2) K_(d/2-1)(m' X), m'^2 = (3 f_meta^2 - 1)/2.  Two droplets attract with
a potential V(X) = -M g(X), M = (3 Sigma/2) c_d B^2.  On the metastable side the excluded volume d_c^d = int_0^infinity e^(-mu) X(mu)^d dmu, with
M e^(-i pi) g(X) = mu, is complex (Barker-Henderson diameter of the repulsion, continued to attraction).
"""
import math

import numpy as np
from scipy.special import kve


def chebyshev(N, L):
    """nodes on [0, L] ascending, differentiation matrix, Clenshaw-Curtis weights"""
    k = np.arange(N + 1)
    x, c = -np.cos(np.pi * k / N), np.ones(N + 1)
    c[[0, -1]] = 2
    c = c * (-1.)**k
    X = np.tile(x, (N + 1, 1)).T
    D = np.outer(c, 1 / c) / (X - X.T + np.eye(N + 1))
    D -= np.diag(D.sum(axis=1))
    w, angle, v = np.zeros(N + 1), np.pi * k / N, np.ones(N - 1)
    even = N % 2 == 0
    w[[0, -1]] = 1 / (N**2 - 1) if even else 1 / N**2
    for m in range(1, N // 2 if even else (N - 1) // 2 + 1):
        v -= 2 * np.cos(2 * m * angle[1:-1]) / (4 * m**2 - 1)
    if even:
        v -= np.cos(N * angle[1:-1]) / (N**2 - 1)
    w[1:-1] = 2 * v / N
    return (x + 1) * L / 2, D * 2 / L, w * L / 2


def phases(j):
    """uniform solutions of f (f^2 - 1)/2 + j = 0: metastable (near +1), stable (near -1)"""
    r = np.roots([0.5, 0, -0.5, j])
    return r[np.argmin(abs(r - 1 + j))], r[np.argmin(abs(r + 1 + j))]


class Bubble:
    def __init__(self, d, R):
        """R: radius (d-1)/(3j) in units of xi; complex for complex field"""
        self.d, self.R = d, R = float(d), complex(R)
        phase, L = np.angle(R), abs(R) + 46
        self.x, self.D, self.W = x, D, W = chebyshev(int(250 + 1.2 * abs(R)), L)
        with np.errstate(divide='ignore'):
            inverse = np.where(x > 0, 1 / x, 0)
        laplace = D @ D + (d - 1) * (inverse[:, None] * D)
        laplace[0] = d * (D @ D)[0]                                                # limit X -> 0
        self.laplace, self.L = laplace, L
        f = self._real(abs(R)).astype(complex)
        steps = max(1, math.ceil(abs(phase) / 0.08))
        for k in range(1, steps + 1):
            turn = np.exp(1j * phase * k / steps)
            f, change = self._newton(f, (d - 1) / (3 * abs(R)) / turn, turn)
        self.turn, self.j = turn, (d - 1) / (3 * R)
        self.meta, self.f, self.X = phases(self.j)[0], f, x * turn
        self.converged = change < 1e-8 and abs(f[0] - self.meta) > 0.05
        self.mass = np.sqrt((3 * self.meta**2 - 1) / 2 + 0j)
        # amplitude B of the tail, on the branch that is continuous with real fields
        s = (x > abs(R) + 8) & (x < abs(R) + 13)
        ln_B = np.log(((self.meta - f)[s] / self.g(self.X[s])).mean())
        expected = (R + (d - 1) / 2 * np.log(R)).imag
        self.ln_B = ln_B + 2j * np.pi * np.round((expected - ln_B.imag) / (2 * np.pi))

    def _newton(self, f, j, turn):
        """Newton iteration at field j on the ray X = turn x"""
        x, D, d = self.x, self.D, self.d
        meta = phases(j)[0]
        robin = np.sqrt((3 * meta**2 - 1) / 2 + 0j) * turn + (d - 1) / 2 / x[-1]    # f - f_meta ~ e^(-m'X) X^((1-d)/2) at the outer end
        for _ in range(60):
            residual = self.laplace @ f - turn**2 * (f * (f * f - 1) / 2 + j)
            J = self.laplace - np.diag(turn**2 * (3 * f * f - 1) / 2)
            residual[0], J[0] = D[0] @ f, D[0]
            residual[-1], J[-1] = D[-1] @ f + robin * (f[-1] - meta), D[-1]
            J[-1, -1] += robin
            step = np.linalg.solve(J, -residual)
            size = np.abs(step).max()
            f = f + min(1., 0.5 / size) * step
            if size < 1e-12:
                break
        return f, size

    def _real(self, R):
        """real field: the wall is first held at a given radius, with the field as an unknown; then the radius is adjusted"""
        x, D, d, n = self.x, self.D, self.d, len(self.x)
        target = (d - 1) / (3 * R)
        w = (-1.)**np.arange(n)
        w[[0, -1]] *= 0.5

        def held(radius, f, j):
            row = w / (radius - x + 1e-13)
            row = row / row.sum()                                                   # f(radius) by barycentric interpolation
            for _ in range(80):
                meta = phases(j)[0].real
                a = np.sqrt((3 * meta**2 - 1) / 2) + (d - 1) / 2 / x[-1]
                F, J = np.zeros(n + 1), np.zeros((n + 1, n + 1))
                F[:n], J[:n, :n], J[:n, n] = self.laplace @ f - (f * (f * f - 1) / 2 + j), self.laplace - np.diag((3 * f * f - 1) / 2), -1
                F[0], J[0, :n], J[0, n] = D[0] @ f, D[0], 0
                F[n - 1], J[n - 1, :n], J[n - 1, n] = D[-1] @ f + a * (f[-1] - meta), D[-1], 2 * a / (3 * meta**2 - 1)
                J[n - 1, n - 1] += a
                F[n], J[n, :n] = row @ f, row
                step = np.linalg.solve(J, -F)
                scale = min(1., 0.4 / np.abs(step).max())
                f, j = f + scale * step[:n], j + scale * step[n]
                if np.abs(step).max() < 1e-11:
                    break
            return f, j
        start = R - (3 * np.pi**2 - 2) / 6 * target * (2 / (d - 1)) if d == 3 else R
        f, j0 = held(start, np.tanh((x - start) / 2) - target, target)
        r0, r1 = start, start * j0 / target
        for _ in range(12):
            f, j1 = held(r1, f, j0)
            if abs(j1 / target - 1) < 1e-9 or abs(r1 - r0) < 1e-10 or j1 == j0:
                break
            r0, r1, j0 = r1, r1 + (target - j1) * (r1 - r0) / (j1 - j0), j1
        return self._newton(f.astype(complex), target, 1.)[0].real

    def g(self, X):
        n = self.d / 2 - 1
        return np.sqrt(2 * self.mass / np.pi) * X**(-n) * kve(n, self.mass * X) * np.exp(-self.mass * X)

    def action(self):
        """s(j) = int [f'^2/2 + (f^2-1)^2/8 + j f - (metastable phase)] d^dX,  the virial value (1/d) int f'^2 d^dX,  and j ds/dj"""
        d, X, W, f = self.d, self.X, self.W * self.turn, self.f
        area = 2 * np.pi**(d / 2) / math.gamma(d / 2)
        slope = (self.D @ f) / self.turn

        def potential(q):
            return (q * q - 1)**2 / 8 + self.j * q
        s = area * np.sum(W * X**(d - 1) * (slope**2 / 2 + potential(f) - potential(self.meta)))
        return s, area * np.sum(W * X**(d - 1) * slope**2) / d, self.j * area * np.sum(W * X**(d - 1) * (f - self.meta))

    def excluded_volume(self, Sigma, sign=-1, ln_amplitude=0.):
        """d_c^d for the tension Sigma (in units of xi).  sign = -1: attraction seen from the metastable side; 0: repulsion of the same strength"""
        d, m, n = self.d, self.mass, self.d / 2 - 1
        c = np.sqrt(2 * m / np.pi) * (2 * np.pi)**(d / 2) * m**(1 - d / 2)
        ln_M = np.log(1.5 * Sigma * c) + 2 * self.ln_B + ln_amplitude + 1j * sign * np.pi
        t = np.arange(-5.2, 3.2, 0.04)
        mu = np.exp(t - np.exp(-t))
        weight = mu * (1 + np.exp(-t)) * 0.04 * np.exp(-mu)
        X = np.full(len(mu), 2 * self.R + 3.0 + 1j * sign * np.pi / m, complex)
        for _ in range(80):
            k0, k1 = kve(n, m * X), kve(n + 1, m * X)
            F = ln_M + 0.5 * np.log(2 * m / np.pi) - n * np.log(X) + np.log(k0) - m * X - np.log(mu)
            step = F / (m * k1 / k0)
            size = np.abs(step)
            X = X + np.where(size > 1, step / np.maximum(size, 1e-30), step)
            if size.max() < 1e-12:
                break
        return np.sum(weight * X**d)

    def contact_distance(self, Sigma, **k):
        """d_c on the branch next to 2R (d = 3)"""
        d_c = self.excluded_volume(Sigma, **k)**(1 / self.d)
        roots = [d_c * np.exp(2j * np.pi * q / self.d) for q in (-1, 0, 1)]
        guess = 2 * self.R + np.log(12 * np.pi * Sigma * self.R) + np.euler_gamma - 1j * np.pi
        return min(roots, key=lambda z: abs(z - guess))


_cache = {}


def bubble(d, R):
    key = (d, complex(np.round(R, 11)))
    if key not in _cache:
        _cache[key] = Bubble(d, R)
    return _cache[key]
