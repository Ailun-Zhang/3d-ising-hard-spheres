"""The equation of state of an Ising-type critical point from its exponents and the decay of its metastable phase, order by order.

Coordinates, in units with c = 1 and m(1) = 1:

    t = rho (1 - theta^2),      h = rho^Delta theta,      M = rho^beta m(theta).

The magnetization is an integral over the cuts that start at the Yang-Lee edges theta = +- i s_c,  s_c = (2 Delta - 1)^(-1/2):

    m(theta) = (2 theta/pi) int_{s_c}^infinity r(s) ds / (s^2 + theta^2).

On the cut  X = s (1 + s^2)^(-Delta) = |h|/|t|^Delta  runs from X_c at the edge to 0 at coexistence.  With y = X/X_c

    r(s) = (1 + s^2)^beta { (1-y)^sigma P(y) + (1-y)^sigma' Q(y) + B Re[e^(i pi beta) F(X e^(-i pi (Delta - 3/2)))] (1-y)^sigma T(y) }.

F(X) is the contribution of the droplets to M/(B |t|^beta) beyond the metastable direction, a given function (see gas.py).  B is the amplitude
of the spontaneous magnetization, T the Taylor polynomial of (1-y)^(-sigma).  P and Q are polynomials.  Order J means J + 2 linear conditions:

    m(1) = 1;
    finite part of int s^(2k) r ds = 0 for k = 0 ... J-1        (at coexistence M is a series in integer powers of h);
    G'(0)/G(0) = 1/2 - beta/(2 Delta) at the edge               (G: regular part of m/theta as a function of 1 + theta^2/s_c^2).

The unknowns are the J + 2 coefficients of P and Q.  With a free droplet amplitude S, F -> S F, P and Q have J + 1 coefficients.

Quadrature.  s^2 = s_c^2 (1 + w).  Near the edge every integrand is w^(2a) times an analytic function, and the finite part is a loop integral on
|w| = w_1.  Gauss-Legendre panels in ln w follow up to s = S_1.  Beyond S_1 the polynomial part is integrated term by term.  All sums are done
in decimal arithmetic, because the coefficients grow like 10^J.
"""
import math
from decimal import Decimal, getcontext

import mpmath as mp
import numpy as np
from mpmath import mpf

DIGITS = 80
ONE, ZERO = Decimal(1), Decimal(0)


def set_precision(digits):
    global DIGITS
    DIGITS = digits
    mp.mp.dps = digits + 6
    getcontext().prec = digits + 4


set_precision(DIGITS)
_powers_of_two = {}


def dec(x):
    """mpf -> Decimal"""
    sign, mantissa, exponent, _ = mpf(x)._mpf_
    key = (exponent, DIGITS)
    if key not in _powers_of_two:
        _powers_of_two[key] = Decimal(2)**exponent
    return Decimal(-int(mantissa) if sign else int(mantissa)) * _powers_of_two[key]


def dec_array(values):
    return np.array([dec(x) for x in values], dtype=object)


_nodes = {}


def gauss_legendre(n):
    """nodes and weights on [0, 1]"""
    if (n, DIGITS) in _nodes:
        return _nodes[n, DIGITS]
    xs, ws = [], []

    def legendre(x):
        p0, p1 = mpf(1), x
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        return p1, n * (x * p1 - p0) / (x * x - 1)
    for i in range(n):
        x = mpf(math.cos(math.pi * (i + .75) / (n + .5)))
        for _ in range(12):
            p, slope = legendre(x)
            step = p / slope
            x -= step
            if abs(step) < mpf(10)**(-DIGITS // 2 - 4):
                break
        p, slope = legendre(x)
        x -= p / slope
        xs.append((1 + x) / 2)
        ws.append(1 / ((1 - x * x) * slope * slope))
    _nodes[n, DIGITS] = xs, ws
    return xs, ws


class Geometry:
    """Nodes on the cut and all functions of them that depend on the gap exponent only."""

    def __init__(g, Delta, n_edge=120, n_panel=60, panels=4, w1='0.5', S1=5):
        g.Delta = Delta = mpf(Delta)
        g.sc2 = sc2 = 1 / (2 * Delta - 1)
        g.sc = sc = mp.sqrt(sc2)
        g.mu = mu = 1 / (2 * Delta)
        g.Xc = sc * (1 + sc2)**(-Delta)
        g.S1 = S1
        w1 = mpf(w1)
        x, weight = gauss_legendre(n_edge)
        g.w_edge = [w1 * mp.expj(mp.pi * u) for u in x]
        g.weight_edge = [mp.pi * v for v in weight]
        g.w_mid, g.weight_mid = [], []
        xp, wp = gauss_legendre(n_panel)
        step = mp.log((S1 * S1 / sc2 - 1) / w1) / panels
        for p in range(panels):
            for u, v in zip(xp, wp):
                w = w1 * mp.exp(step * (p + u))
                g.w_mid.append(w)
                g.weight_mid.append(v * step * w)

        def ratio(w):                                                        # y = X/X_c
            return mp.exp(mp.log(1 + w) / 2 - Delta * mp.log(1 + mu * w))
        g.y_edge, g.y_mid = [ratio(w) for w in g.w_edge], [ratio(w) for w in g.w_mid]
        # ln(1 - y), ln(1 + s^2), ds/dw, s^2
        g.log1y_edge = [mp.log((1 - y) / w**2) + 2 * (mp.log(w1) + 1j * mp.pi * u) for y, w, u in zip(g.y_edge, g.w_edge, x)]
        g.log1y_mid = [mp.log(1 - y) for y in g.y_mid]
        g.log1s_edge = [mp.log((1 + sc2) * (1 + mu * w)) for w in g.w_edge]
        g.log1s_mid = [mp.log((1 + sc2) * (1 + mu * w)) for w in g.w_mid]
        g.jac_edge = [sc / (2 * mp.sqrt(1 + w)) for w in g.w_edge]
        g.jac_mid = [sc / (2 * mp.sqrt(1 + w)) for w in g.w_mid]
        g.s2_edge, g.s2_mid = [sc2 * (1 + w) for w in g.w_edge], [sc2 * (1 + w) for w in g.w_mid]


class System:
    """The linear conditions for given exponents beta, Delta and edge powers (sigma, sigma')."""

    def __init__(self, beta, geometry, powers, droplets=None, order_max=20, taylor=6):
        g, beta = geometry, mpf(beta)
        self.g, self.beta, self.powers, self.taylor = g, beta, [mpf(a) for a in powers], taylor
        J, nb = order_max, (order_max + 3) // 2
        self.nb = nb
        two_over_pi = 2 / mp.pi
        self.names = [('moment', k) for k in range(J)] + ['norm', 'm1', 'm3', 'G0', 'G1']
        self.index = {name: i for i, name in enumerate(self.names)}
        # ---- kernels of the functionals at the nodes; a complex node gives two real columns (Re K, -Im K)
        re, im, mid = dec_array([z.real for z in g.s2_edge]), dec_array([z.imag for z in g.s2_edge]), dec_array(g.s2_mid)
        a, b, c = np.full(len(re), ONE, dtype=object), np.full(len(re), ZERO, dtype=object), np.full(len(mid), ONE, dtype=object)
        k_re, k_im, k_mid = [], [], []
        for _ in range(J):
            k_re.append(a), k_im.append(b), k_mid.append(c)
            a, b, c = a * re - b * im, a * im + b * re, c * mid
        for kernel in (lambda s2, w: two_over_pi / (1 + s2), lambda s2, w: two_over_pi / s2, lambda s2, w: -two_over_pi / s2**2,
                       lambda s2, w: two_over_pi / (g.sc2 * w), lambda s2, w: -two_over_pi / (g.sc2 * w * w)):
            v = [kernel(s2, w) for s2, w in zip(g.s2_edge, g.w_edge)]
            k_re.append(dec_array([z.real for z in v])), k_im.append(dec_array([z.imag for z in v]))
            k_mid.append(dec_array([kernel(s2, w) for s2, w in zip(g.s2_mid, g.w_mid)]))
        self.kernels = np.hstack([np.array(k_re, dtype=object), -np.array(k_im, dtype=object), np.array(k_mid, dtype=object)])
        # ---- basis functions (1-y)^a y^n times the measure
        y_re, y_im, y_mid = dec_array([z.real for z in g.y_edge]), dec_array([z.imag for z in g.y_edge]), dec_array(g.y_mid)
        edge = [mp.exp(beta * l) * j for l, j in zip(g.log1s_edge, g.jac_edge)]
        middle = [mp.exp(beta * l) * j * v for l, j, v in zip(g.log1s_mid, g.jac_mid, g.weight_mid)]
        columns, self.envelope = [], []
        for a in self.powers:
            loop = mp.expj(-2 * mp.pi * a) / mp.sin(2 * mp.pi * a)
            v = [loop * w * gw * e * mp.exp(a * l) for w, gw, e, l in zip(g.w_edge, g.weight_edge, edge, g.log1y_edge)]
            vm = [e * mp.exp(a * l) for e, l in zip(middle, g.log1y_mid)]
            self.envelope.append((v, vm))
            r, i, m = dec_array([z.real for z in v]), dec_array([z.imag for z in v]), dec_array(vm)
            for _ in range(nb):
                columns.append(np.concatenate([r, i, m]))
                r, i, m = r * y_re - i * y_im, r * y_im + i * y_re, m * y_mid
        self.matrix = self.kernels.dot(np.array(columns, dtype=object).T) + self._tail(J)
        self.column = None
        if droplets is not None:
            self.set_droplets(droplets)

    def _tail(self, J):
        """the part s > S_1 of the functionals of (1-y)^a y^n, term by term (finite parts)"""
        g, beta, nb = self.g, self.beta, self.nb
        S1, tw = mpf(g.S1), 2 * g.Delta - 1
        c = (1 + g.sc2)**g.Delta / g.sc
        y1 = c * S1**(1 - 2 * g.Delta)
        digits = DIGITS * 2.3026
        terms = nb + int(digits / -math.log(float(y1))) + 6
        inner = int(digits / (2 * math.log(float(S1)))) + 10
        edge = int(digits / -math.log(float(g.sc2 / S1**2))) + 6
        k_min, k_max = -edge - 3, J - 1
        q, d_tw, d_y1 = dec(1 / S1**2), dec(tw), dec(y1)

        def series(b0):
            """f.p. int_{S_1}^infinity s^(2k) (1+s^2)^b0 y^m ds for k = k_min ... k_max and m < terms"""
            db, index = dec(b0), range(-k_max, inner - k_min + 1)
            out = np.empty((k_max - k_min + 1, terms), dtype=object)
            power, factor = [dec(S1 * S1)**k for k in range(k_min, k_max + 1)], dec(S1**(1 + 2 * b0))
            for m in range(terms):
                al, binomial = db - m * dec(g.Delta), [ONE]
                for j in range(1, inner):
                    binomial.append(binomial[-1] * (al - j + 1) / j * q)
                binomial, base = np.array(binomial, dtype=object), -1 - 2 * db + m * d_tw
                inverse = np.array([ONE / (2 * i + base) if 2 * i + base != 0 else ZERO for i in index], dtype=object)
                for k in range(k_min, k_max + 1):
                    out[k - k_min, m] = power[k - k_min] * factor * binomial.dot(inverse[k_max - k:k_max - k + inner])
                factor = factor * d_y1
            return out
        T, Tv, tp, sc2 = series(beta), series(beta - 1), dec(2 / mp.pi), dec(g.sc2)
        rows = [T[k - k_min] for k in range(J)] + [Tv[-k_min] * tp, T[-1 - k_min] * tp, -T[-2 - k_min] * tp]
        rows.append(sum(T[-1 - l - k_min] * sc2**l for l in range(edge)) * tp)
        rows.append(-sum(T[-2 - l - k_min] * (sc2**l * (l + 1)) for l in range(edge)) * tp * sc2)
        rows, out = np.array(rows, dtype=object), []
        for a in self.powers:
            taylor, da = [ONE], dec(a)
            for k in range(1, terms):
                taylor.append(taylor[-1] * (k - 1 - da) / k)
            taylor = np.array(taylor, dtype=object)
            out += [rows[:, n:].dot(taylor[:terms - n]) for n in range(nb)]
        return np.array(out, dtype=object).T

    def _taylor(self):
        """coefficients of the Taylor polynomial of (1-y)^(-sigma), highest power first"""
        T = [mpf(1)]
        for k in range(1, self.taylor + 1):
            T.append(T[-1] * (k - 1 + self.powers[0]) / k)
        return T[::-1]

    def droplet_density(self, F, y):
        """Re[e^(i pi beta) F(X_c y e^(-i pi (Delta - 3/2)))], continued to complex y"""
        turn, phase = mp.expj(-mp.pi * (self.g.Delta - mpf(3) / 2)), mp.expj(mp.pi * self.beta)
        if isinstance(y, mpf):
            return (phase * F(self.g.Xc * y * turn)).real
        return (phase * F(self.g.Xc * y * turn) + mp.conj(phase * F(self.g.Xc * mp.conj(y) * turn))) / 2

    def set_droplets(self, F):
        """the column of the droplet term for amplitude B = 1"""
        g, T, (edge, middle) = self.g, self._taylor(), self.envelope[0]
        v = [e * self.droplet_density(F, y) * mp.polyval(T, y) for e, y in zip(edge, g.y_edge)]
        vm = [e * self.droplet_density(F, y) * mp.polyval(T, y) for e, y in zip(middle, g.y_mid)]
        self.F = F
        self.column = self.kernels.dot(np.concatenate([dec_array([z.real for z in v]), dec_array([z.imag for z in v]), dec_array(vm)]))
        return self

    def solve(self, J, amplitude=1, free=False):
        """Solution of order J.  amplitude multiplies the droplet term (0: no droplets); free=True: the amplitude is an unknown.

        The dictionary holds the amplitudes B, C+ = Cp, C- = Cm in units c = m(1) = 1, the universal ratios U2 = C+/C-, Rchi = C+ B^(delta-1),
        v3 = -C3- B/(C-)^2, R4m = C4- B^2/(C-)^3, R4p = -C4+ B^2/(C+)^3, and the coefficients P, Q."""
        g, beta, Delta, nb = self.g, self.beta, self.g.Delta, self.nb
        n = J + 1 if free else J + 2
        n_p, n_q = n - n // 2, n // 2
        select = list(range(n_p)) + [nb + k for k in range(n_q)]
        R, cos_b = self.matrix[:, select].copy(), mp.cos(mp.pi * beta)
        if self.column is not None and free:
            R = np.hstack([R, self.column[:, None]])
        elif self.column is not None and amplitude:
            tied = self.column * dec(mpf(amplitude) / cos_b)                    # the amplitude is B = [P(0) + Q(0)]/cos(pi beta)
            R[:, 0], R[:, n_p] = R[:, 0] + tied, R[:, n_p] + tied
        ix, slope = self.index, dec((Delta - beta) / (2 * Delta))
        A = np.array([R[ix['norm']]] + [R[ix['moment', k]] for k in range(J)] + [R[ix['G1']] - slope * R[ix['G0']]], dtype=object)
        x = solve_linear(A, np.array([ONE] + [ZERO] * (J + 1), dtype=object))
        P, Q = x[:n_p], x[n_p:n_p + n_q]
        # Taylor coefficients of (1-y)^sigma P + (1-y)^sigma' Q at coexistence; the droplet term vanishes there faster than any power
        T = [ZERO] * 4
        for a, poly in zip(self.powers, (P, Q)):
            binomial = [dec((-1)**k * mp.binomial(a, k)) for k in range(4)]
            for k in range(4):
                T[k] += sum(poly[i] * binomial[k - i] for i in range(min(k, len(poly) - 1) + 1))
        E = [T[k] / dec(g.Xc**k * mp.cos(mp.pi * beta - k * mp.pi * (Delta - mpf(1) / 2))) for k in range(4)]     # M/|t|^beta = sum E_k (h/|t|^Delta)^k
        m1, m3 = R[ix['m1']].dot(x), R[ix['m3']].dot(x)
        B, Cm, Cp, C4 = E[0], E[1], m1, 6 * (m3 + dec(beta - Delta) * m1)
        delta = float(Delta / beta)
        return dict(J=J, U2=float(Cp / Cm), Rchi=float(Cp) * float(B)**(delta - 1) if B > 0 else float('nan'), v3=float(-2 * E[2] * B / Cm**2),
                    R4m=float(6 * E[3] * B * B / Cm**3), R4p=float(-C4 * B * B / Cp**3), B=float(B), Cp=float(Cp), Cm=float(Cm), P=P, Q=Q,
                    S=x[-1] if free else dec(mpf(amplitude)) * B if self.column is not None else ZERO)

    # ------------------------------------------------------------------ the solution as a function
    def edge_amplitude(self, solution):
        """amplitude of (1-y)^sigma in the density r at the Yang-Lee edge, divided by B sin(2 pi sigma); its modulus is |G|, M_sing = G M_0 (1-y)^sigma (see edge.py)"""
        value = sum(solution['P'])
        if self.column is not None:
            value += solution['S'] * dec(self.droplet_density(self.F, mpf(1)) * sum(self._taylor()))
        return float(value) / solution['B'] / math.sin(2 * math.pi * float(self.powers[0]))

    def measure(self, solution, decades=45, nodes=60, panels=32, arc=True):
        """nodes s_j^2 and weights r_j with  m(theta) = (2 theta/pi) sum_j r_j/(s_j^2 + theta^2);  s < 10^decades, r ~ s^(2 beta).

        The singularity at the edge is bypassed on a half circle in w = s^2/theta_c^2 - 1, |w| = 1/2; the result holds for -theta^2/theta_c^2 - 1 outside
        this circle.  arc=False: nodes on the real axis up to the edge, for theta inside the circle but away from the cut."""
        g, T = self.g, self._taylor()
        poly = [[mpf(str(v)) for v in solution[k]][::-1] for k in 'PQ']
        amplitude = mpf(str(solution['S']))

        def value(y, k):
            v = mp.polyval(poly[k], y)
            return v + amplitude * self.droplet_density(self.F, y) * mp.polyval(T, y) if k == 0 and self.column is not None else v
        s2, r = [], []
        for k in (0, 1):
            edge, middle = self.envelope[k]
            if arc:
                for z, e, y in zip(g.s2_edge, edge, g.y_edge):
                    v = e * value(y, k)
                    s2 += [z, mp.conj(z)]
                    r += [v / 2, mp.conj(v) / 2]
            s2 += g.s2_mid
            r += [e * value(y, k) for e, y in zip(middle, g.y_mid)]
        if not arc:
            for p in range(12):                                                     # w = e^(-v)/2, v = 0 ... 48
                for u, v in zip(*gauss_legendre(24)):
                    w = mp.exp(-4 * (p + u)) / 2
                    y = mp.exp(mp.log(1 + w) / 2 - g.Delta * mp.log(1 + g.mu * w))
                    density = sum(mp.exp(a * mp.log(1 - y)) * value(y, k) for k, a in enumerate(self.powers))
                    s2.append(g.sc2 * (1 + w))
                    r.append(4 * v * w * g.sc / (2 * mp.sqrt(1 + w)) * mp.exp(self.beta * mp.log((1 + g.sc2) * (1 + g.mu * w))) * density)
        x, w = gauss_legendre(nodes)
        lo = mp.log(mpf(g.S1))
        step = (decades * mp.log(10) - lo) / panels
        for p in range(panels):
            for u, v in zip(x, w):
                s = mp.exp(lo + step * (p + u))
                y = s * mp.exp(-g.Delta * mp.log(1 + s * s)) / g.Xc
                density = sum(mp.exp(a * mp.log(1 - y)) * value(y, k) for k, a in enumerate(self.powers))
                s2.append(s * s)
                r.append(v * step * s * mp.exp(self.beta * mp.log(1 + s * s)) * density)
        return s2, r


def solve_linear(A, y):
    """Gaussian elimination with row scaling and partial pivoting in decimal arithmetic"""
    A, y, n = A.copy(), y.copy(), len(y)
    for i in range(n):
        scale = max(abs(v) for v in A[i])
        A[i], y[i] = A[i] / scale, y[i] / scale
    for i in range(n):
        p = i + max(range(n - i), key=lambda k: abs(A[i + k, i]))
        if p != i:
            A[[i, p]], y[[i, p]] = A[[p, i]], y[[p, i]]
        f = A[i + 1:, i] / A[i, i]
        if len(f):
            A[i + 1:, i:] = A[i + 1:, i:] - np.outer(f, A[i, i:])
            y[i + 1:] = y[i + 1:] - f * y[i]
    x = np.array([ZERO] * n, dtype=object)
    for i in range(n - 1, -1, -1):
        x[i] = (y[i] - (A[i, i + 1:].dot(x[i + 1:]) if i < n - 1 else 0)) / A[i, i]
    return x


def magnetization(measure, theta):
    """m(theta) from the nodes and weights of System.measure, for complex theta off the cuts"""
    q = mp.mpmathify(theta)**2
    value = 2 * theta / mp.pi * mp.fsum(r / (s2 + q) for s2, r in zip(*measure))
    return value if isinstance(theta, mp.mpc) else mp.re(value)
