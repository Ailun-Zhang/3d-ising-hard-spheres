"""Three dimensions: one equation of state that obeys the gas law of hard spheres from the dilute gas to the critical point.

The exponents of the conformal bootstrap and the barrier a = 0.1002 are put in.  In the plane of the field, between the metastable direction and that of the edge, the magnetization has two values, one for each
route.  Their difference is the derivative of F_0 - F = p(Y)/d_c^3 with respect to the field.  It is compared with the full pressure p of hard spheres (cluster_series.py) at 60 fields, from the dilute gas to
|Y| = 0.9 |Y_c|, and at the critical point itself.

Function.  The density on the cut is (1-y)^sigma P(y) + (1-y)^sigma' Q(y), y = |h|/|h_edge|, with Chebyshev polynomials T_n(1-2y) up to n = 69 in P and in Q.  57 exact conditions fix part of the coefficients:
the spontaneous magnetization is |t|^beta;  55 moments vanish, without which the difference would contain powers of the field at coexistence;  there is no square root at the edge.  Among all functions that
fulfill them, smooth ones are preferred: the sum of (c_n/d_n)^2 with d_n = 0.3 exp(-n^0.8/2) is added to the sum of squares.

Droplets.  Free are the number of single droplets and the contact volume, relative to the count in the Ising model and to the calculated volume,

    n (2R)^3 = i 14.9 w^(8/3) e^(-w - 3.4/w - ln(w)/(3w)) (1 + a_0 + a_1/w + a_2/w^2),        (d_c/2R)^3 = v_calc(w) e^b (w/w_e)^k,        b and k complex.

v_calc and the factors of the soft contact at the edge contain the constants measured in magnets (calculations/droplets/contact/excluded_volume.py).

Near the metastable direction the second-order term of the gas is switched on gradually (Stokes phenomenon).  In this direction its real part is compensated by the divergent series of a single droplet.

    python calculations/yang_lee_edge/one_function.py            1 min
"""
import sys
from decimal import Decimal
from math import gamma, pi
from pathlib import Path

import numpy as np
from scipy.special import erf

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.exponents.inputs import coefficients, contact, soft_contact, spheres, tension, values
from calculations.exponents.solve import Frame, ball, field_unit
from calculations.yang_lee_edge.cluster_series import pressure
from critical_droplets.solver.edge import KNOWN
from critical_droplets.solver.inputs import low_priority

DEGREES, MOMENTS, SIZE = 70, 55, 0.3
DIRECTIONS, BARRIERS = (0., 0.25, 0.5, 0.7, 0.9), (30, 26, 22, 19, 17, 16, 15, 14.5, 14, 13.7, 13.4, 13.2)                                      # directions in units of that of the edge, and |w|
C, (Delta, beta, a), B2 = values(spheres(3)), KNOWN[3], coefficients(3)[1]
EXPECTED = np.array([0.7, 10., 60., 0.5, 0.5, 0.5, 0.5])                            # size of a_0, a_1, a_2, Re b, Im b, Re k, Im k: a weak condition


class Droplets:
    """gas of droplets with the seven numbers x = a_0, a_1, a_2, b, k;  edge: the barrier w_e"""

    def __init__(self, x, edge):
        self.x, self.b, self.k, self.edge = x, x[3] + 1j * x[4], x[5] + 1j * x[6], edge
        self.ln_unit = np.log(ball(3) * tension(3, a))                              # R/xi = [w/(V_3 s)]^(1/2)

    def number(self, w):
        return 14.9j * np.exp(8 / 3 * np.log(w) - w - 3.4 / w - np.log(w) / (3 * w)) * (1 + self.x[0] + self.x[1] / w + self.x[2] / w**2)

    def volume(self, w):
        return np.exp(contact(3, measured=True)((np.log(w) - self.ln_unit) / 2)[0] + self.b + self.k * np.log(w / self.edge))

    def activity(self, w, switch=None):
        """Y with the compensating term;  switch: 0 in the metastable direction, 1 far from it"""
        switch = erf(w.imag / np.sqrt(2 * w.real)) if switch is None else switch
        g, v = self.number(w), self.volume(w)
        return g * v * (1 - B2 * g * (v + self.volume(np.conj(w)).conj()) / 2 * (1 - switch))

    def difference(self, w):
        """difference of the magnetization on the two routes in units of M_0:  -(1/c_3) d(X Phi/w)/dX,  Phi = p(Y)/v,  X = |h|, w ~ X^(-2)"""
        switch, h = erf(w.imag / np.sqrt(2 * w.real)), 1e-3
        value = lambda w: pressure(self.activity(w, switch), 3) / self.volume(w) / w
        slope = (8 * (value(w * np.exp(h)) - value(w * np.exp(-h))) - value(w * np.exp(2 * h)) + value(w * np.exp(-2 * h))) / (12 * h)
        return -(value(w) - 2 * slope) / field_unit(3)

    def at_edge(self):
        """Y/Y_c, contact volume, and d ln Y/d ln h"""
        w, h = self.edge, 1e-4
        return self.activity(w) / C['Yc'], self.volume(w), -np.log(self.activity(w * np.exp(h), 1.) / self.activity(w * np.exp(-h), 1.)) / h


class Function:
    """All functionals of the density as vectors for the scaled coefficients c = x0 + Z u, u free"""

    def __init__(self):
        N, F = DEGREES, Frame(3, Delta, beta, C['sigma'], C['next_power'], largest=2 * DEGREES - 3, digits=120)
        S, n, self.F = F.system, np.arange(N), F
        scale = self.scale = np.tile(SIZE * np.exp(-0.5 * n**0.8), 2)
        T = np.full((N, N), Decimal(0), dtype=object)                               # T_n(1 - 2y) as polynomials in y
        T[0, 0], T[1, 0], T[1, 1] = Decimal(1), Decimal(1), Decimal(-2)
        for k in range(2, N):
            T[k] = 2 * T[k - 1] - T[k - 2]
            T[k, 1:] -= 4 * T[k - 1, :-1]
        row = lambda name: np.concatenate([T.dot(S.matrix[S.index[name], :N]), T.dot(S.matrix[S.index[name], N:])])
        conditions = [(np.full(2 * N, Decimal(1), dtype=object), F.value)] + [(row(('moment', k)), Decimal(0)) for k in range(MOMENTS)] + [(row('G1') - F.no_root * row('G0'), Decimal(0))]
        exact, right, d = [], [], np.array([Decimal(repr(float(s))) for s in scale], dtype=object)
        for r, e in conditions:                                                     # orthonormal rows
            r = r * d
            for _ in range(3):
                for q, f in zip(exact, right):
                    s = q.dot(r)
                    r, e = r - s * q, e - s * f
                size = r.dot(r).sqrt()
                r, e = r / size, e / size
            exact.append(r)
            right.append(e)
        exact = np.array(exact, dtype=object)
        self.x0, self.Z = exact.T.dot(np.array(right, dtype=object)).astype(float), np.linalg.svd(exact.astype(float))[2][len(exact):].T
        polynomials = lambda y: np.cos(n[:, None] * np.arccos(1 - 2 * y + 0j))
        arc, axis = polynomials(F.y_arc.astype(complex)), polynomials(F.y_axis).real
        self.basis = [F._at_nodes(p * r * F.weight_arc, q * s * F.weight) for r, s in ((1., 1.), (F.ratio_arc.astype(complex), F.ratio.astype(float))) for p, q in zip(arc, axis)]
        self.pressure, self.amplitude = self.vector(F.edge), np.concatenate([(-1.)**n, 0. * n]) * scale                                         # Phi/w at the edge;  amplitude of (1-y)^sigma
        self.slope = float(F.slope) * np.concatenate([-2. * n**2 - C['sigma'], -2. * n**2 - C['next_power']]) * scale                           # susceptibility C^-
        self.direction, self.barriers = (q.ravel() for q in np.meshgrid(DIRECTIONS, BARRIERS, indexing='ij'))

    def vector(self, k):
        return np.array([k[0] @ b[0] + k[1] @ b[1] for b in self.basis]) * self.scale

    def fit(self, W=13.1):
        """Least squares by Newton's method for u, the seven numbers of the droplets, and the given |w_e| = W, which determines the barrier a"""
        F, Z, turn, t = self.F, self.Z, np.exp(2j * self.F.phi), self.direction
        z, w = -np.log(self.barriers / W) / 2 - 1j * F.phi * t, self.barriers * np.exp(2j * F.phi * t)
        A = np.array([self.vector(F._difference(z[i:i + 1], np.ones(1))) for i in range(len(z))]) / -field_unit(3)
        (cR, cQ), s, Cm = soft_contact(3, measured=True), C['sigma'], np.sqrt(a / W) / float(F.geometry.Xc)
        strength = -1j * np.exp(1j * pi * (2 * s - beta)) * field_unit(3) / (2 * pi * np.sinc(2 * s) * gamma(1 - s) * C['strength']) / cQ       # as in calculations/exponents/solve.py
        stack = lambda v: np.concatenate([v.real, v.imag])

        def droplets(x):
            """what depends on the droplets: law at the fields, and Y/Y_c, factor of the pressure, factor of the strength at the edge"""
            D = Droplets(x, W * turn)
            Y, v, L = D.at_edge()
            return D.difference(w), np.array([Y, W * turn * v / C['pc'] / cR, strength / L**(1 + s)])
        c, x, m = self.x0, np.zeros(7), Z.shape[1]
        for count in range(40):
            if count < 5:                                                           # fields: |Y| < 0.9 |Y_c|, near the metastable direction 0.5 |Y_c|;  there the difference is imaginary
                y = abs(Droplets(x, W * turn).activity(w, 1.) / C['Yc'])
                use, error = (y < 0.9) & ((t > 0.4) | (y < 0.5)), np.where(y < 0.4, 0.02, 0.03)
                use = np.concatenate([use & (t > 0), use])
            law, edge = droplets(x)
            size = np.tile(abs(law) * error, 2)
            p, G = self.pressure @ c, self.amplitude @ c
            e = np.log(edge * np.array([1, p, G / p])) / [0.01, 0.015, 0.025]
            f = np.concatenate([(stack(A @ c - law) / size)[use], stack(e), [np.log(self.slope @ c / Cm) / 1e-4], c, x / EXPECTED])
            to_edge = np.array([0 * self.pressure, self.pressure / p, self.amplitude / G - self.pressure / p]) / np.array([0.01, 0.015, 0.025])[:, None]
            rows = np.concatenate([(np.concatenate([A.real, A.imag]) / size[:, None])[use], to_edge.real, to_edge.imag, self.slope[None] / (self.slope @ c) / 1e-4, np.eye(len(c)), np.zeros((7, len(c)))]) @ Z
            columns = []
            for h in np.diag([1e-4, 1e-3, 1e-2, 1e-4, 1e-4, 1e-4, 1e-4]):
                (l1, e1), (l2, e2) = droplets(x + h), droplets(x - h)
                columns.append(np.concatenate([(stack(l2 - l1) / size)[use], stack(np.log(e1 / e2) / [0.01, 0.015, 0.025]), [0.], 0 * c, 2 * h / EXPECTED]) / (2 * h.sum()))
            step = np.linalg.lstsq(np.hstack([rows, np.array(columns).T]), -f, rcond=None)[0]
            change = abs(step[m:] / EXPECTED).max()
            damping = min(1, 0.3 / change)
            c, x = c + damping * Z @ step[:m], x + damping * step[m:]
            if change < 1e-3 and count > 5:
                break
        else:
            raise RuntimeError('no convergence')
        D = Droplets(x, W * turn)
        deviation = A @ c / D.difference(w) - 1
        Y, v, _ = D.at_edge()
        Phi = self.pressure @ c * W * turn                                          # (2R)^3 (F_0 - F)
        self.density = [sum(q * b[k] for q, b in zip(c * self.scale, self.basis)) for k in (0, 1)]
        return dict(droplets=D, squares=f @ f, y=y, deviation=np.where(t == 0, 1j * deviation.imag, deviation), use=use[len(y):], activity=Y, pressure=Phi * v / C['pc'], volume=v, Phi=Phi,
                    strength=abs(self.amplitude @ c / np.sin(2 * pi * s)))

    def pressure_at(self, D, w):
        """p(Y)/p_c of the droplets D at a complex field with the barrier w, from the free energies on the two routes"""
        return w * self.F.free_energy(self.density, -np.log(w / D.edge) / 2) * D.volume(w) / C['pc']                                            # ln(h/h_edge) = -ln(w/w_e)/2


if __name__ == '__main__':
    low_priority()
    f = Function()
    print('function: %d coefficients, %d exact conditions' % (len(f.x0), len(f.x0) - f.Z.shape[1]), flush=True)
    r = f.fit()
    D, y = r['droplets'], r['y']
    print('deviation from the law of the gas, root mean square')
    for lo, hi in ((0, 0.05), (0.05, 0.9), (0.05, 0.2), (0.2, 0.5), (0.5, 0.9)):
        k = r['use'] & (y >= lo) & (y < hi)
        print('   %.2f < |Y/Y_c| < %.2f: %.2f %%   (%d fields)' % (lo, hi, 100 * np.sqrt(np.mean(abs(r['deviation'][k])**2)), k.sum()))
    polar = lambda v: '%.3f exp(%+.3f i)' % (abs(v), np.angle(v))
    print('at the edge: Y/Y_c = %s,  p/p_c = %s,  contact volume %s' % tuple(map(polar, (r['activity'], r['pressure'], r['volume']))))
    print('             (2R)^3 (F - F_0) = %s,  strength of the singularity |G| = %.3f' % (polar(-r['Phi']), r['strength']))
    print('single droplets, function/count: ' + ', '.join('%.2f at w = %g' % (abs(D.number(w + 0j)) / abs(Droplets(np.zeros(7), D.edge).number(w + 0j)), w) for w in (14., 18., 24., 40.)))
    print('sum of squares %.2f' % r['squares'])
