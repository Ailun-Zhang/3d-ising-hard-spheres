"""The equation of state for given exponents in d dimensions, and the four equations that hold at the Yang-Lee edge if the critical droplets are a gas of hard spheres.

Equation of state (critical_droplets/solver/linear_system.py).  t = rho (1 - theta^2), h = rho^Delta theta, M = rho^beta m(theta).  On the cut, y = |h|/|h_edge| runs from 1 at the edge to 0 at
coexistence, and the density of the magnetization is

    r(s) = (1 + s^2)^beta { (1-y)^sigma P(y) + (1-y)^sigma' Q(y) + (1-y)^sigma T(y) Re[e^(i pi beta) F(w)] },        w = |w_e| y^(-(d-1)) e^(i (d-1) pi (Delta - 3/2)).

F(w) is the part of the droplets with the barrier w (class Gas), T the Taylor polynomial of (1-y)^(-sigma).  P and Q together have J + 2 coefficients, and there are J + 2 exact linear conditions:

    the spontaneous magnetization is |t|^beta;      J finite parts of int s^(2k) r ds vanish (M is analytic in h at coexistence);      no term (h - h_edge)^(1/2) at the edge.

As many coefficients as conditions: nothing is fitted, and no smoothness is assumed.  The solution exists for every Delta, beta, and |w_e|.

Edge.  The route through the metastable states and the short route end at the same field.  In the volume (2R)^d of a droplet the free energies differ by Phi = (2R)^d (F_0 - F), and the magnetization has
the singular part G M_0 (1 - h/h_edge)^sigma.  Let g be the number of droplets in this volume, calculated from the weight of a single one, and v = (d_c/2R)^d the contact volume.  Hard spheres at their
critical point have Phi = p_c/v and g = Y_c/v.  The contact volume drops out of the two complex ratios

    R = (Phi/g)/(c_R p_c/Y_c),        Q = (c_d w_e G/Phi)/[c_Q (1 + sigma) (A_p/p_c) L^(1+sigma)],        L = d ln Y/d ln h,

A_p: amplitude of (1 - Y/Y_c)^(1+sigma) in the pressure; c_R, c_Q: effect of the fluctuations of the contact distance in second order; M_0 |h| (2R)^d = c_d w.  R = Q = 1 are four real equations,

    ln|R| = arg R = ln|Q| = arg Q = 0,

for three unknowns, Delta, beta, and |w_e|.  They are solved by least squares.
"""
import os
import sys
from decimal import Decimal
from math import gamma, pi
from pathlib import Path

os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')                              # the matrices are small
import numpy as np
from mpmath import mp, mpc, mpf

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.edge import follow, path
from critical_droplets.solver.linear_system import Geometry, System, dec, dec_array, set_precision

WEIGHTS = 1 / np.array([0.02, 0.02, 0.03, 0.02])                                # of ln|R|, arg R, ln|Q|, arg Q in the least squares


def ball(d):
    """volume of the unit ball"""
    return pi**(d / 2) / gamma(1 + d / 2)


def field_unit(d):
    """c_d in M_0 |h| (2R)^d = c_d w"""
    return 2**(d - 1) * (d - 1) / ball(d)


# ------------------------------------------------------------------------------------------------------------------------- gas of droplets
_exact = {}


def exact(x):
    """double -> mpmath number with the same decimal digits, in the working precision"""
    x = complex(x)
    key = x, mp.prec
    if key not in _exact:
        if len(_exact) > 200000:
            _exact.clear()
        _exact[key] = mpc(mpf(repr(x.real)), mpf(repr(x.imag))) if x.imag else mpf(repr(x.real))
    return _exact[key]


def arithmetic(w):
    """logarithm, exponential function, and conversion of constants for the type of w: numpy numbers or mpmath numbers"""
    return (mp.log, mp.exp, exact) if isinstance(w, (mpf, mpc)) else (np.log, np.exp, complex)


class Gas:
    """Critical droplets with the barrier w at a real or complex field.  In the volume (2R)^d

        Phi = sum_k b_k g^k v^(k-1),        b_k: coefficients of the pressure of hard spheres of diameter one,

    g: number of droplets, ln g = i pi/2 + p ln w - w + sum_j a_j r^(q_j) (ln r)^(n_j) + shift,   r = R/xi = [w/(V_d s)]^(1/(d-1)),  s = Sigma xi^(d-1): tension;
    v: contact volume (d_c/2R)^d, a function of r."""

    def __init__(self, d, tension, power, terms, contact, b, shift=0., ln_volume=0.):
        """terms: list of (a_j, q_j, n_j);  contact: function (ln r) -> ln v, d ln v/d ln r;  shift, ln_volume: added to ln g and to ln v"""
        self.d, self.tension, self.power, self.terms, self.contact, self.b, self.shift, self.ln_volume = float(d), float(tension), power, terms, contact, b, complex(shift), complex(ln_volume)
        self.ln_unit = np.log(ball(d) * self.tension)

    def logarithms(self, w):
        """ln g, d ln g/d ln w, ln v, d ln v/d ln w"""
        log, exp, number = arithmetic(w)
        ln_w, e = log(w), number(self.d - 1)
        ln_r = (ln_w - number(self.ln_unit)) / e
        ln_g, slope = number(0.5j * pi + self.shift) + number(self.power) * ln_w - w, number(self.power) - w
        for a, q, n in self.terms:
            t = number(a) * exp(number(q) * ln_r) if q else number(a)
            ln_g = ln_g + (t * ln_r if n else t)
            slope = slope + t * (number(q) * ln_r + 1 if n else number(q)) / e
        ln_v, slope_v = self.contact(ln_r)
        return ln_g, slope, ln_v + number(self.ln_volume), slope_v / e

    def magnetization(self, w):
        """F(w) = -(1/c_d) d(X Phi/w)/dX with X = |h|, the part of the droplets in M/M_0"""
        _, exp, number = arithmetic(w)
        ln_g, slope, ln_v, slope_v = self.logarithms(w)
        g = exp(ln_g)
        factor, power, total = g * exp(ln_v), g, 0
        for k, b in enumerate(self.b, 1):
            total = total + number(b) * power * (number(self.d) - number(self.d - 1) * (k * slope + (k - 1) * slope_v))
            power = power * factor
        return -total / (number(field_unit(self.d)) * w)

    def at_edge(self, w):
        """ln g, ln Y, d ln Y/d ln h, d ln v/d ln h"""
        ln_g, slope, ln_v, slope_v = map(complex, self.logarithms(complex(w)))
        return ln_g, ln_g + ln_v, -(self.d - 1) * (slope + slope_v), -(self.d - 1) * slope_v


# ------------------------------------------------------------------------------------------------------------------------- equation of state
def panels(n, *corners):
    """Gauss-Legendre nodes and weights on consecutive intervals"""
    x, w = np.polynomial.legendre.leggauss(n)
    a, size = np.array(corners[:-1], float), np.diff(np.array(corners, float))
    return (a[:, None] + size[:, None] * (x + 1) / 2).ravel(), (size[:, None] * w / 2).ravel()


def inverse(A):
    """inverse in decimal arithmetic: row scaling, partial pivoting"""
    n, scale = len(A), np.array([1 / max(abs(v) for v in row) for row in A], dtype=object)
    A, B = A * scale[:, None], np.full((n, n), Decimal(0), dtype=object)
    for i in range(n):
        B[i, i] = Decimal(1)
    for i in range(n):
        p = i + max(range(n - i), key=lambda k: abs(A[i + k, i]))
        if p != i:
            A[[i, p]], B[[i, p]] = A[[p, i]], B[[p, i]]
        f = 1 / A[i, i]
        A[i], B[i] = A[i] * f, B[i] * f
        q = A[:, i].copy()
        q[i] = Decimal(0)
        A, B = A - np.outer(q, A[i]), B - np.outer(q, B[i])
    return B * scale


def horner(coefficients, x):
    """value of a polynomial, constant term first, for numbers of any type"""
    value = coefficients[-1]
    for c in coefficients[-2::-1]:
        value = value * x + c
    return value


class Frame:
    """Everything that depends on d, Delta, beta, and the exponents of the edge.  The droplets enter the solution linearly, so that one frame serves for all barriers, weights, and orders."""

    def __init__(self, d, Delta, beta, sigma, next_power, largest=20, digits=80, taylor=6):
        set_precision(digits)
        self.d, self.Delta, self.beta, self.phi = float(d), float(Delta), float(beta), pi * (Delta - 1.5)
        coarse = d > 2.6                                                        # panels of the quadrature
        g = self.geometry = Geometry(exact(Delta) + mpf('1e-20'), panels=4 if coarse else 5, S1=5 if coarse else 9)                             # the small shifts avoid resonances of rational exponents
        S = self.system = System(exact(beta) + mpf('1e-22'), g, (exact(sigma), exact(next_power)), order_max=largest, taylor=taylor)
        self.T = S._taylor()
        self.value = dec(mp.cos(mp.pi * S.beta))                                # density at coexistence for the spontaneous magnetization |t|^beta
        self.slope = dec(1 / (g.Xc * mp.cos(mp.pi * S.beta - mp.pi * (g.Delta - mpf(1) / 2))))                                                  # slope of the density -> susceptibility C-
        self.no_root = dec((g.Delta - S.beta) / (2 * g.Delta))                  # G_1 - this G_0 = 0: no square root at the edge
        self._nodes()
        z, weight = path(min(0.3, 60.**(-1 / (d - 1))), 1, self.phi)            # ln y and weights of a path from weak field to the edge
        self.edge = self._difference(z, weight * np.exp(z + 1j * self.phi))
        self.short = self.functional(follow(z + np.log(float(g.Xc)) + 1j * pi, self.Delta)[-1:], np.ones(1))
        self.orders = {}

    def _nodes(self):
        """Nodes s_j^2 for m(theta) = (2 theta/pi) sum_j r_j/(s_j^2 + theta^2), and what is needed for the r_j: weights and (1-y)^sigma in double precision, y and (1-y)^(sigma'-sigma) with more digits,
        because the terms of P and Q are large and cancel each other.  arc: the edge is bypassed on a half circle; axis: nodes on the cut up to the edge, for theta near the edge"""
        S, g, sc2, mu, Delta, beta = self.system, self.geometry, 1 / (2 * self.Delta - 1), 1 / (2 * self.Delta), self.Delta, self.beta
        sigma, X_c, S1 = float(S.powers[0]), float(g.Xc), float(g.S1)
        ln_s, w = panels(60, *np.linspace(np.log(S1), 45 * np.log(10), 33))     # beyond s = S_1
        ln_1s2 = np.where(ln_s < 18, np.log1p(np.minimum(np.exp(np.minimum(ln_s, 300)), 1e8)**2), 2 * ln_s)
        y_far = np.exp(ln_s - Delta * ln_1s2) / X_c
        far = 1 - y_far, np.exp(2 * ln_s), w * np.exp(ln_s + beta * ln_1s2 + sigma * np.log1p(-y_far))

        def cut(u, w):                                                          # s^2 = s_c^2 (1 + u)
            ln_y, small, k = np.log1p(u) / 2 - Delta * np.log1p(mu * u), u < 0.02, np.arange(2, 40)[:, None]
            ln_y[small] = ((-1.)**(k + 1) * u[small]**k / k * (0.5 - Delta * mu**k)).sum(0)
            t = -np.expm1(ln_y)                                                 # 1 - y
            return t, sc2 * (1 + u), w * np.sqrt(sc2) / (2 * np.sqrt(1 + u)) * ((1 + sc2) * (1 + mu * u))**beta * t**sigma
        ln_u, w = panels(200, *np.linspace(np.log(0.5), np.log(S1**2 / sc2 - 1), 5))
        middle = cut(np.exp(ln_u), w * np.exp(ln_u))
        v, w = (np.concatenate(q) for q in zip(panels(200, *range(5)), panels(24, *range(4, 49, 4))))
        near = cut(np.exp(-v) / 2, w * np.exp(-v) / 2)
        self.split = np.cumsum([len(middle[0]), len(near[0])])
        t = np.concatenate([middle[0], near[0], far[0]])
        self.y_far, self.y_axis = y_far, np.concatenate([1 - middle[0], 1 - near[0], y_far])
        self.weight = np.concatenate([middle[2], near[2], far[2]])
        self.y = np.array([1 - Decimal(x) for x in t[:self.split[1]]] + [Decimal(x) for x in y_far], dtype=object)
        with mp.workdps(45):
            power = S.powers[1] - S.powers[0]
            self.ratio = np.array([dec(mp.exp(power * mp.log(mpf(x)))) for x in t[:self.split[1]]] + [dec(mp.exp(power * mp.log1p(-mpf(x)))) if x > 1e-45 else Decimal(1) for x in y_far], dtype=object)
        self.y_arc, self.ratio_arc = np.array(g.y_edge, dtype=object), np.array([b / a for a, b in zip(S.envelope[0][0], S.envelope[1][0])], dtype=object)
        self.weight_arc = np.array([complex(x) for x in S.envelope[0][0]]) / 2
        s2 = np.array([complex(x) for x in g.s2_edge])
        self.s2_arc, self.s2_axis = np.concatenate([s2, s2.conj(), middle[1], far[1]]), np.concatenate([middle[1], near[1], far[1]])

    def _at_nodes(self, arc, axis):
        """values on the half circle and on the axis -> values at s2_arc and at s2_axis"""
        middle, _, far = np.split(axis, self.split)
        return np.concatenate([arc, arc.conj(), middle, far]), axis

    def density(self, x, term):
        """density r_j of the magnetization at the nodes for the coefficients x of P and Q and the droplets `term`"""
        n = (len(x) + 1) // 2
        real = (horner(x[:n], self.y) + self.ratio * horner(x[n:], self.y)).astype(float) * self.weight
        P, Q = ([mpf(str(v)) for v in c] for c in (x[:n], x[n:]))
        polynomials = self._at_nodes((horner(P, self.y_arc) + self.ratio_arc * horner(Q, self.y_arc)).astype(complex) * self.weight_arc, real)
        return [a + b for a, b in zip(polynomials, term['nodes'])]

    def functional(self, theta, weight):
        """vectors k with sum_i weight_i M(theta_i)/|t|^beta = k_arc r_arc + k_axis r_axis"""
        factor, near = weight * 2 * theta / pi * (theta**2 - 1)**-self.beta, abs(theta**2 * (2 * self.Delta - 1) + 1) < 0.6
        return [factor[chosen] @ (1 / (s2 + theta[chosen, None]**2)) for chosen, s2 in ((~near, self.s2_arc), (near, self.s2_axis))]

    def _difference(self, z, weight):
        """functional for Phi/w: integral of the difference of the magnetization on the two routes over the field"""
        ln_x = z + np.log(float(self.geometry.Xc))
        long, short = (self.functional(follow(ln_x + turn, self.Delta), weight) for turn in (-1j * pi, 1j * pi))
        return [-field_unit(self.d) * (a - b) for a, b in zip(long, short)]

    def free_energy(self, density, end=None):
        """Phi/w at the edge or at the field h = h_edge e^end closer to coexistence"""
        if end is None:
            k = self.edge
        else:                                                                   # outward at half the angle, and on an arc whose pieces shrink towards the end
            end = complex(end) - 1j * self.phi
            corners = np.concatenate([np.linspace(end.real - 60 / (self.d - 1), end.real, 80) + 0.5j * end.imag, end.real + 1j * end.imag * (1 - np.append(0.5**np.arange(2, 22), 0))])
            x, w = np.polynomial.legendre.leggauss(24)
            size = np.diff(corners)[:, None]
            z = (corners[:-1, None] + size * (x + 1) / 2).ravel()
            k = self._difference(z, (size * w / 2).ravel() * np.exp(z - end))
        return k[0] @ density[0] + k[1] @ density[1]

    def order(self, J):
        """The J + 2 conditions for the coefficients of P and Q: inverse of their matrix, and the columns of the linear system that belong to the coefficients"""
        if J not in self.orders:
            S, n = self.system, J + 2
            columns = list(range(n - n // 2)) + [S.nb + k for k in range(n // 2)]
            M, one = S.matrix[:, columns], np.array([Decimal(int(k in (0, S.nb))) for k in columns], dtype=object)                               # one: density at coexistence
            self.orders[J] = inverse(np.array([one] + [M[S.index['moment', k]] for k in range(J)] + [M[S.index['G1']] - self.no_root * M[S.index['G0']]], dtype=object)), columns
        return self.orders[J]

    def droplets(self, W, gas):
        """The term of the droplets for |w_e| = W"""
        g, S, e, turn, phase = self.geometry, self.system, self.d - 1, 1j * (self.d - 1) * self.phi, mp.expj(mp.pi * self.system.beta)
        ln_W, i_phi = mp.log(exact(W)), mpc(0, 1) * exact(e) * mp.pi * (g.Delta - mpf(3) / 2)

        def term(y):
            w = mp.exp(ln_W - exact(e) * mp.log(y) + i_phi)
            return phase * gas.magnetization(w) if w.real < 420 else mpc(0)

        def density(y):                                                         # Re[e^(i pi beta) F], continued to complex y
            return term(y).real if isinstance(y, mpf) else (term(y) + mp.conj(term(mp.conj(y)))) / 2
        edge, middle = ([q * mp.polyval(self.T, y) * density(y) for q, y in zip(weights, nodes)] for weights, nodes in zip(S.envelope[0], (g.y_edge, g.y_mid)))
        column = S.kernels.dot(np.concatenate([dec_array([z.real for z in edge]), dec_array([z.imag for z in edge]), dec_array(middle)]))
        # the same in double precision for the quantities at the edge
        T = [float(x) for x in self.T]

        def term_double(y):
            w, out = np.exp(np.log(W) - e * np.log(y) + turn), np.zeros(len(y), complex)
            rare = w.real < 420
            out[rare] = gas.magnetization(w[rare])
            return np.exp(1j * pi * self.beta) * out
        arc, axis = (w * np.polyval(T, y) * (term_double(y) + term_double(y.conj()).conj()) / 2 for y, w in ((self.y_arc.astype(complex), self.weight_arc), (self.y_axis.astype(complex), self.weight)))
        return dict(W=W, w=W * np.exp(turn), column=column, nodes=self._at_nodes(arc, axis.real), edge=term_double(np.ones(1))[0].real * sum(T))

    def solve(self, J, term):
        """The solution of order J with the droplets `term`.  a: universal barrier, w = a/(chi |h|/M_0)^(d-1);  density: r_j;  amplitude: of (1-y)^sigma at the edge;
        M_edge: regular part of M/M_0 at the edge, M_short: M/M_0 there on the short route"""
        S, C, ix, sc2 = self.system, term['column'], self.system.index, float(self.geometry.sc2)
        A, columns = self.order(J)
        x = A.dot(np.array([self.value] + [-C[ix['moment', k]] for k in range(J)] + [self.no_root * C[ix['G0']] - C[ix['G1']]], dtype=object))
        n, value = (J + 3) // 2, lambda name: float(S.matrix[ix[name], columns].dot(x) + C[ix[name]])
        density, W, e = self.density(x, term), term['W'], self.d - 1
        Cm = float(self.slope * (x[1] + x[n + 1] - dec(S.powers[0]) * x[0] - dec(S.powers[1]) * x[n]))
        return dict(d=self.d, Delta=self.Delta, beta=self.beta, order=J, W=W, w=term['w'], density=density, Phi=term['w'] * self.free_energy(density), amplitude=float(sum(x[:n])) + term['edge'], Cm=Cm,
                    ratio=value('m1') / Cm, a=np.sign(Cm) * W * (float(self.geometry.Xc) * abs(Cm))**e, M_short=self.short[0] @ density[0] + self.short[1] @ density[1],
                    M_edge=1j * np.sqrt(sc2) * value('G0') * (1 + sc2)**-self.beta * np.exp(-1j * pi * self.beta))


# ------------------------------------------------------------------------------------------------------------------------- equations at the edge
def edge_equations(z, gas, spheres, soft=(1., 1.)):
    """The four numbers ln|R|, arg R, ln|Q|, arg Q for a solution z of Frame.solve.  spheres: Yc, pc, strength = A_p/[Gamma(-1-sigma) p_c], kappa = p_1/[(1+sigma) A_p], sigma;  soft: c_R, c_Q.
    Results besides:  activity: Y/Y_c with the calculated contact volume;  volume: contact volume that the pressure requires;  third: (1+U)/(1+U_gas), where U = (M_edge - M_short)/(G M_0) is a third
    ratio of quantities at the edge without contact volume, which the equations do not use.  The factor sin(2 pi sigma) is taken out of G, because sigma changes its sign between d = 2 and 3"""
    d, w, Phi, s = z['d'], z['w'], z['Phi'], spheres['sigma']
    ln_g, ln_Y, L, L_v = gas.at_edge(w)
    G = -1j * np.exp(1j * pi * (2 * s - z['beta'])) * z['amplitude']              # G sin(2 pi sigma)
    R = Phi / np.exp(ln_g) * spheres['Yc'] / spheres['pc'] / soft[0]
    Q = field_unit(d) * w * G / Phi / (2 * pi * np.sinc(2 * s) * gamma(1 - s) * spheres['strength'] * L**(1 + s)) / soft[1]                     # -sin(2 pi sigma) Gamma(-sigma) = 2 pi sinc(2 sigma) Gamma(1-sigma)
    U = (z['M_edge'] - z['M_short']) * np.sin(2 * pi * s) / G
    U_gas = (spheres['kappa'] + (L_v - d) / (L * (1 + s) * spheres['strength'] * gamma(-1 - s))) / L**s
    return dict(z, equations=np.array([np.log(abs(R)), np.angle(R), np.log(abs(Q)), np.angle(Q)]), activity=np.exp(ln_Y) / spheres['Yc'], volume=spheres['pc'] / Phi, volume_calculated=np.exp(ln_Y - ln_g),
                third=(1 + U) / (1 + U_gas), tension=gas.tension)


class Solver:
    """Solves the four equations for Delta, beta, and |w_e|.  make_gas(a): the gas for the universal barrier a, which fixes the tension in the weight of a droplet"""

    def __init__(self, d, make_gas, spheres, soft=(1., 1.), powers=None, largest=20, digits=80, taylor=6, a=None):
        self.d, self.make_gas, self.spheres, self.soft = d, make_gas, spheres, soft
        self.powers, self.options, self.frames, self.a = powers or (spheres['sigma'], spheres['next_power']), dict(largest=largest, digits=digits, taylor=taylor), {}, a or 0.09

    def frame(self, Delta, beta):
        key = round(Delta, 9), round(beta, 9)
        if key not in self.frames:
            self.frames = {**dict(list(self.frames.items())[-7:]), key: Frame(self.d, *key, *self.powers, **self.options)}
        return self.frames[key]

    def at(self, Delta, beta, W, J):
        """equation of state and edge equations for given exponents and |w_e| = W; the barrier a and the tension follow by iteration"""
        F = self.frame(Delta, beta)
        for _ in range(12):
            gas = self.make_gas(self.a)
            z = F.solve(J, F.droplets(W, gas))
            if not z['a'] > 0:
                raise RuntimeError('negative susceptibility')
            change, self.a = abs(np.log(z['a'] / self.a)), z['a']
            if change < 1e-7 or self.make_gas(self.a).tension == gas.tension:
                break
        return edge_equations(z, gas, self.spheres, self.soft)

    def solve(self, J, start, jacobian=None, tolerance=3e-6, steps=(2e-5, 3e-5, 3e-4)):
        """Least-squares solution of order J from start = (Delta, beta, W) by Newton's method.  Returns the solution with x = (Delta, beta, ln W), the matrix of the derivatives of the equations, and the
        gradient of ln a.  jacobian: matrix and gradient of a neighboring problem; it is used as long as the steps shrink by a factor of three.  At the solution the matrix must belong to this point, the
        more precisely the larger the residuals are, because then the solution depends on it"""
        value = lambda x: self.at(x[0], x[1], np.exp(x[2]), J)
        x, (M, slope), last, origin = np.array([start[0], start[1], np.log(start[2])]), jacobian or (None, None), None, None
        z = value(x)
        for count in range(60):
            if M is None:
                moved = [value(x + step) for step in np.diag(steps)]
                M, slope = np.stack([(q['equations'] - z['equations']) / h for q, h in zip(moved, steps)], 1), np.array([np.log(q['a'] / z['a']) / h for q, h in zip(moved, steps)])
                last, origin = None, x
            dx = np.linalg.lstsq(M * WEIGHTS[:, None], -z['equations'] * WEIGHTS, rcond=None)[0]
            size = max(abs(dx[0]), abs(dx[1]), 0.05 * abs(dx[2]))
            if size < tolerance and origin is not None and max(abs(x - origin)[:2]) < 1e-3 / (1 + 10 * np.sum((z['equations'] * WEIGHTS)**2)):
                return dict(z, x=x, jacobian=M, slope=slope, steps=count)
            if size < tolerance or last is not None and size > last / 3:
                M = None
                continue
            x, last = x + dx * min(1, 0.010 / max(abs(dx[:2]).max(), 1e-12), 0.15 / max(abs(dx[2]), 1e-12)), size
            z = value(x)
            if size > 1e-3:
                M = None
        raise RuntimeError('no convergence')
