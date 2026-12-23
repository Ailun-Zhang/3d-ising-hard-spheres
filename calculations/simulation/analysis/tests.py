"""Three tests of the scaling fit: energy and specific heat, free scaling dimensions, and the calculated equation of state in the place of the free polynomial.

1. The free energy per site is W = W_s(u_t, u_h) + corrections + analytic background, with M = dW/dh, energy e = -dW/dt, and specific heat C = d^2W/dt^2.  The singular part follows from the magnetization
   alone, because it is homogeneous.  New are four constants of the background per model.
2. The dimensions Delta_sigma and Delta_epsilon are free parameters, besides all others (linearized at the solution; omega = 0.82968 is kept).
3. The function of calculations/equation_of_state/comparison.py takes the place of the polynomial with ten coefficients.  Two metric factors and all corrections are fitted again, which leaves eight degrees of
   freedom.

    python calculations/simulation/analysis/tests.py            1 min
"""
import sys

import numpy as np

import collect as C
import eosfit as F
import finite_size as FZ
import jointfit as JF
import pool as PO
import scaling_fit as FI
from eosfit import POS, jconst, jinvert, jmul, jpoly, jpow

sys.path.insert(0, str(C.ROOT))
from calculations.equation_of_state.comparison import calculated

P = np.polynomial.polynomial
BACKGROUND = 4


def energy_coefficients(px, beta):
    """dW/du_t = R^(Delta+beta-1) sum_k e_k theta^(2k) for M = m0 R^beta theta sum_k px_k theta^(2k)"""
    n = len(px)
    m, l = np.zeros(2 * n + 6), np.zeros(2 * n + 6)
    m[1:2 * n:2] = F.m0 * np.asarray(px)
    l[1], l[3] = 1, -1
    right = F.ah * P.polysub(beta * P.polymul(m, P.polyder(l)), F.GAP * P.polymul(P.polyder(m), l))
    e = np.zeros(n + 2)
    for k in range(n, -1, -1):
        e[k] = ((right[2 * k + 1] if 2 * k + 1 < len(right) else 0.) - (2 * k + 2) * e[k + 1]) / (2 * F.b2 * (beta + F.GAP - 1 - k))
    return e[:n + 1]


def dW_dt(t, h, r, c, s, g, g2):
    """Taylor series of dW/dt, with the scaling fields and corrections of jointfit.model"""
    q = lambda k: c.get(k, 0.)
    T, H = jconst(np.asarray(t, float) + q('bc')), jconst(np.asarray(h, float))
    T[POS[(1, 0)]] = 1
    H[POS[(0, 1)]] = 1
    T2, H2, lt, lh = jmul(T, T), jmul(H, H), 1 + q('lt'), 1 + q('lh')
    T3 = jmul(T2, T)
    factor = q('c1') * T + q('c2') * T2 + q('c3') * T3
    factor[0] += 1
    ut = lt * (T + q('a1') * T2 + q('a2') * T3 + q('a3') * jmul(T2, T2) + q('b1') * H2)
    uh = lh * (jmul(H, factor) + q('e1') * jmul(H2, H))
    ut_t = lt * (2 * q('a1') * T + 3 * q('a2') * T2 + 4 * q('a3') * T3)
    ut_t[0] += lt
    uh_t = 2 * q('c2') * T + 3 * q('c3') * T2
    uh_t[0] += q('c1')
    uh_t = lh * jmul(H, uh_t)
    R, theta = jinvert(ut, uh)
    x, px, terms = jmul(theta, theta), F.power_coef(r), []
    terms.append((px, F.BETA, None))
    if s:
        w, amplitude = F.OMEGA * F.NU, jconst(np.ones(np.shape(T[0]))) + q('eg') * T
        terms += [(s * P.polymul(px, F.cheb_to_x(g)), F.BETA + w, amplitude), (s * s * P.polymul(px, F.cheb_to_x(g2)), F.BETA + 2 * w, None)]
    out = q('x1') / 2 * H2 + q('x2') * jmul(T, H2)
    for p, b, amplitude in terms:
        M, E = F.m0 * jmul(jmul(jpow(R, b), theta), jpoly(p, x)), jmul(jpow(R, b + F.GAP - 1), jpoly(energy_coefficients(p, b), x))
        d = jmul(ut_t, E) + jmul(uh_t, M)
        if amplitude is not None:                                                  # W_1 = (u_t E + Delta u_h M)/(b + Delta)
            d = jmul(amplitude, d) + q('eg') / (b + F.GAP) * (jmul(ut, E) + F.GAP * jmul(uh, M))
        out = out + d
    return out


class Fit:
    """fit of M and its derivatives, and with energy=True of e and C, for all models together"""

    def __init__(self, points, sets, tags, J, p, energy):
        self.J, self.names, self.energy, self.nb, self.data = J, J.names, energy, BACKGROUND * energy, {}
        for n in self.names:
            rows = []
            for row, tag in zip(sets[n].rows, tags[n]):
                k = len(row[3])
                names = list(row[3]) + ['e', 'cee'] * energy
                v, c, m = points[tag].table(names)
                f = np.append(v[:k] / row[4], np.ones(len(names) - k))              # effect of the finite size, as in the main fit
                c = c / np.outer(f, f) * (m - 1) / (m - len(names) - 2)
                s = np.sqrt(np.diag(c))
                rows.append((names, v / f, np.linalg.inv(np.linalg.cholesky(c / np.outer(s, s))) / s))
            self.data[n] = rows, sets[n].t, sets[n].h
        self.n0 = len(J.par)
        self.p = np.append(p, np.zeros(self.nb * len(self.names)))
        self.steps = np.append(J.steps, np.full(self.nb * len(self.names), 1e-3))
        self.owner = [q[0] if q[0] in self.names else None for q in J.par] + [n for n in self.names for _ in range(self.nb)]
        self.count = sum(len(row[0]) for rows, *_ in self.data.values() for row in rows)

    def of_model(self, p, n):
        r, g, g2, out = self.J.split(p[:self.n0])
        (c, s), (rows, t, h), i = out[n], self.data[n], self.n0 + self.nb * self.names.index(n)
        M = JF.model(t, h, r, c, s, g, g2, n3=0)
        value = {k: F.predict(M, k) for k in F.OBS}
        if self.energy:
            d, b = dW_dt(t, h, r, c, s, g, g2), p[i:i + self.nb]
            value['e'] = -d[POS[(0, 0)]] + P.polyval(t, b)
            value['cee'] = d[POS[(1, 0)]] - P.polyval(t, P.polyder(b))
        return np.concatenate([W @ (v - np.array([value[k][j] for k in names])) for j, (names, v, W) in enumerate(rows)])

    def residuals(self, p):
        prior = [(p[self.J.ix[k]] - m) / e for k, (m, e) in self.J.priors.items() if k in self.J.ix]
        return np.concatenate([self.of_model(p, n) for n in self.names] + [prior])

    def jacobian(self, p):
        blocks = []
        for k, (step, owner) in enumerate(zip(self.steps, self.owner)):
            a, b = p.copy(), p.copy()
            a[k] += step
            b[k] -= step
            zero = lambda n: np.zeros(sum(len(row[0]) for row in self.data[n][0]))
            models = [(self.of_model(a, n) - self.of_model(b, n)) / (2 * step) if owner in (None, n) else zero(n) for n in self.names]
            prior = [(q == self.J.par[k] if k < self.n0 else False) / e for q, (_, e) in self.J.priors.items() if q in self.J.ix]
            blocks.append(np.concatenate(models + [prior]))
        return np.array(blocks).T

    def solve(self, coefficients=None):
        """least squares;  coefficients(x): the ten coefficients of the scaling function as a function of two metric factors, instead of free ones"""
        p, nr = self.p.copy(), self.J.nr
        x = None if coefficients is None else coefficients(None)
        if x is not None:
            p[:nr] = coefficients(x)
        z = self.residuals(p)
        for _ in range(20):
            A = self.jacobian(p)
            if x is not None:
                turn = np.array([(coefficients(x + h) - coefficients(x - h)) / 2e-5 for h in 1e-5 * np.eye(2)]).T
                A = np.hstack([A[:, :nr] @ turn, A[:, nr:]])
            size = np.sqrt((A**2).sum(0))
            step, f = np.linalg.lstsq(A / size, -z, rcond=1e-13)[0] / size, 1.
            while True:
                q, y = p.copy(), None if x is None else x + f * step[:2]
                if x is None:
                    q = p + f * step
                else:
                    q[:nr], q[nr:] = coefficients(y), p[nr:] + f * step[2:]
                with np.errstate(all='ignore'):
                    new = self.residuals(q)
                if np.isfinite(new).all() and new @ new < z @ z + 1e-6 or f < 1e-3:
                    break
                f /= 2
            gain = z @ z - new @ new
            p, x, z = q, y, new
            if abs(gain) < 1e-3:
                break
        self.p, self.z, self.A, self.chi2 = p, z, A, z @ z
        return self

    def dimensions(self):
        """changes of the two scaling dimensions preferred by the data, and their covariance"""
        B = []
        for h in ((2e-5, 0), (0, 1e-4)):
            values = []
            for sign in (1, -1):
                set_exponents(sign * h[0], sign * h[1])
                values.append(self.residuals(self.p))
            B.append((values[0] - values[1]) / (2 * sum(h)))
        set_exponents(0, 0)
        Q = np.linalg.qr(self.A / np.sqrt((self.A**2).sum(0)))[0]
        B, z = (v - Q @ (Q.T @ v) for v in (np.array(B).T, self.z))
        covariance = np.linalg.inv(B.T @ B)
        return -covariance @ (B.T @ z), covariance


def set_exponents(sigma, epsilon, start=(F.DSIG, F.DEPS)):
    F.DSIG, F.DEPS = start[0] + sigma, start[1] + epsilon
    F.NU = 1 / (3 - F.DEPS)
    F.BETA, F.DEL = F.DSIG * F.NU, (3 - F.DSIG) / F.DSIG
    F.GAP, F.ALF = F.BETA * F.DEL, 2 - 3 * F.NU
    F.GAM = F.GAP - F.BETA


def inserted(E, r):
    """x -> coefficients of the polynomial for the calculated function with the metric factors x; None -> start values from the fitted coefficients r"""
    n, y = F.norms(r), np.cos(np.pi * (np.arange(60) + 0.5) / 60)
    theta = np.sqrt((1 + y) / 2)
    t, h = 1 - F.b2 * theta**2, F.ah * theta * (1 - theta**2)

    def coefficients(x):
        if x is None:
            b = n['Bc']**(1 / (1 + 1 / F.DEL))
            return np.array([(n['B'] / b)**(1 / F.BETA), b])
        a, b = x
        M = b * (b * h)**(1 / F.DEL) * E.f(a * t * (b * h)**(-1 / F.GAP))
        return np.polynomial.chebyshev.chebfit(y, M / (F.m0 * theta), len(r) - 1)
    return coefficients


if __name__ == '__main__':
    data = PO.merge([C.load(f) for f in C.FILES])
    points = PO.pool(data)
    FI.FSE['factors'] = FZ.factors(points, FZ.calibrate(data)[0])
    sets, tags = FI.build(points)
    J, f = FI.joint(sets)
    free = {energy: Fit(points, sets, tags, J, f['p'], energy).solve() for energy in (False, True)}
    M, both = free[False], free[True]
    print('magnetization and its derivatives: %d numbers, chi^2 = %.1f for %d degrees of freedom' % (M.count, M.chi2, f['ndof']))
    new = both.count - M.count
    print('with energy and specific heat:     %d more numbers, chi^2 rises by %.1f for %d degrees of freedom' % (new, both.chi2 - M.chi2, new - BACKGROUND * len(J.names)))
    for name, fit in (('magnetization', M), ('all data', both)):
        d, c = fit.dimensions()
        e = np.sqrt(np.diag(c))
        print('free scaling dimensions, %-14s Delta_sigma = %.5f(%.0f), Delta_epsilon = %.5f(%.0f);  put in: %.6f, %.6f' % (name + ':', F.DSIG + d[0], 1e5 * e[0], F.DEPS + d[1], 1e5 * e[1], F.DSIG, F.DEPS))
    E = calculated()
    for name, fit in (('magnetization', M), ('all data', both)):
        fixed = Fit(points, sets, tags, J, f['p'], fit.energy)
        fixed.p = fit.p.copy()
        fixed.solve(inserted(E, fit.p[:J.nr]))
        print('calculated function inserted, %-14s chi^2 = %.1f, higher by %.1f for %d degrees of freedom' % (name + ':', fixed.chi2, fixed.chi2 - fit.chi2, J.nr - 2))
