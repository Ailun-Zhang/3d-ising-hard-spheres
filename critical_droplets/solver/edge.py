"""The Yang-Lee edge below T_c, reached on two routes: free energy of the droplets there, and strength of the singularity.

Turn the field from the stable to the metastable direction and beyond it, by the angle phi = pi (Delta - 3/2), to the edge h_e.  On this long route the magnetization
is M.  The same field can be reached on the short route, without droplets; there the magnetization is M'.  The free energies per volume differ by

    F_0 - F = int_0^(h_e) (M - M') dh

on any path from coexistence to the edge that does not touch the cut.  With y = chi |h|/M_0, the reversed field in its natural unit, w = a/y^(d-1), and
M_0 |h| (2R)^d = c w/pi, c = 6 (d = 3) or 2 (d = 2), the free energy in the volume (2R)^d is

    Phi = (2R)^d (F_0 - F) = -(c w/(pi y_e)) int_0^(y_e) (M - M')/M_0 dy,        y_e = |y_e| e^(-i phi),   w = a/y_e^(d-1).

Hard spheres of diameter d_c with the pressure p contribute F_0 - F = p/d_c^d.  At their critical point

    Phi v = p_c,      v = (d_c/2R)^d,                                                                                       (pressure)

and the singular part of the magnetization G M_0 (1 - h/h_e)^sigma has the amplitude

    G = pi (1 + sigma) A_p L^(1+sigma)/(c w v),      L = d ln Y/d ln h.                                                      (strength)

p_c, A_p, sigma: critical pressure, amplitude of the singular part A_p (1 - Y/Y_c)^(1+sigma), exponent of the edge.  Both conditions are complex.
"""
import numpy as np
from mpmath import mp, mpf
from numpy.polynomial.legendre import leggauss
from scipy.optimize import brentq

from .function import EquationOfState
from .gas import Gas2D, Gas3D, num, single_droplets
from .inputs import NUMBERS, barrier
from .linear_system import Geometry, System

UNIT = {2: 2, 3: 6}                                                                                              # c in M_0 |h| (2R)^d = c w/pi
_x, _w = leggauss(24)


def follow(ln_x, Delta):
    """theta(x) for x = h/|t|^Delta along a path that starts at weak field:  ln x = ln theta - Delta ln(theta^2 - 1)"""
    theta, out = np.exp(-ln_x[0] / (2 * Delta - 1)), []
    for target in ln_x:
        for _ in range(80):
            step = (np.log(theta) - Delta * np.log(theta**2 - 1) - target) / (1 / theta - 2 * Delta * theta / (theta**2 - 1))
            step *= min(1, 0.1 * abs(theta) / max(abs(step), 1e-300))
            theta = theta - step
            if abs(step) < 1e-14 * abs(theta):
                break
        out.append(theta)
    return np.array(out)


def path(start, edge, phi, far=1.35, fraction=0.45):
    """nodes z = ln y and weights: outward on the ray at the angle fraction*phi from |y| = start to far*edge, on an arc to the angle phi, inward to the edge.
    The pieces of the last part shrink towards the edge, where the integrand behaves like a power"""
    a, b = np.log(start), np.log(far * edge)
    corners = [a + (b - a) * k / 24 - 1j * fraction * phi for k in range(25)]
    corners += [b - 1j * phi * (fraction + (1 - fraction) * k / 6) for k in range(1, 7)]
    corners += [np.log(edge) + np.log(far) * s - 1j * phi for s in [2.**-k for k in range(1, 22)] + [0.]]
    c = np.array(corners)
    size = np.diff(c)[:, None]
    return (c[:-1, None] + size * (_x + 1) / 2).ravel(), (size * _w / 2).ravel()


def free_energy(E, a, d=3, turn=1., w=None, **options):
    """Phi and w at the edge from the solution E (function.EquationOfState) and the barrier a, w = a/y^(d-1).
    turn < 1: the same at the modulus of the edge, with the field turned beyond the metastable direction by this fraction of phi only;  w: at the field with this barrier, |y| < |y_e|"""
    phi, k = np.pi * (E.Delta - 1.5), E.solution['Cm'] / E.solution['B']                                         # y = k x
    modulus = float(E.system.g.Xc) * k
    start = (a / (a / modulus**(d - 1) + 45))**(1 / (d - 1))                                                     # weaker fields: droplets rarer than at the edge by e^(-45)
    if w is not None:                                                                                            # ray and arc, pieces that shrink towards the end
        modulus, phi = abs(a / w)**(1 / (d - 1)), np.angle(w) / (d - 1)
        start = (a / (abs(w) + 45))**(1 / (d - 1))
        c = np.concatenate([np.linspace(np.log(start), np.log(modulus), 50) - 0.5j * phi, np.log(modulus) - 1j * phi * (1 - np.append(2.**-np.arange(2, 22), 0))])
        size = np.diff(c)[:, None]
        z, weight = (c[:-1, None] + size * (_x + 1) / 2).ravel(), (size * _w / 2).ravel()
    elif turn == 1:
        z, weight = path(start, modulus, phi, **options)
    else:                                                                                                        # no singularity at the end: ray and arc
        ray, phi = min(turn, 0.5) * phi, turn * phi
        c = np.concatenate([np.linspace(np.log(start), np.log(modulus), 50) - 1j * ray, np.log(modulus) - 1j * np.linspace(ray, phi, 13)[1:]])
        size = np.diff(c)[:, None]
        z, weight = (c[:-1, None] + size * (_x + 1) / 2).ravel(), (size * _w / 2).ravel()

    def M(ln_x):                                                                                                 # magnetization in units of M_0
        theta = follow(ln_x, E.Delta)
        return E.m(theta) * (theta**2 - 1)**-E.beta / E.solution['B']
    y = modulus * np.exp(-1j * phi)
    w = a / y**(d - 1)
    jump = (M(z - np.log(k) - 1j * np.pi) - M(z - np.log(k) + 1j * np.pi)) * np.exp(z)
    return -UNIT[d] * w / (np.pi * y) * (jump * weight).sum(), w


def strength(E):
    """G: the magnetization on the long route has the singular part G M_0 (1 - h/h_e)^sigma"""
    sigma = float(E.system.powers[0])
    return -1j * np.exp(1j * np.pi * (2 * sigma - E.beta)) * E.system.edge_amplitude(E.solution)


class Edge:
    """Both conditions for trial values of Delta, beta, and the barrier a.

    Laws of the droplets on the cut of the equation of state:
    'gas'          pressure of the gas to third order in Y, density from |Y| = |Y_c| at the edge, so that no density is put in
    'one droplet'  single droplets with a free amplitude
    'counted'      single droplets with the density counted in the Ising model (d = 3)
    'exact'        pressure of the gas with the exact density of droplets (d = 2)
    'none'         no droplet term"""

    def __init__(self, d=3, order=20, law='gas', powers=None, order_max=None):
        self.d, self.order, self.order_max, self.law, self.systems = d, order, order_max or order, law, {}
        if powers is None:
            s = num(NUMBERS['edge']['sigma'][0]) if d == 3 else -mpf(1) / 6
            powers = (s, num(NUMBERS['edge']['next_power']) if d == 3 else mpf(2) / 3)
        self.powers, self.sigma = powers, float(powers[0])
        q = NUMBERS['hard_spheres']
        self.Yc, self.pc, self.Ap = (q['%s_d%d' % (n, d)][0] for n in ('Yc', 'pc', 'Ap'))
        self.gas = self.droplets(1)
        self.ratio = 4.29 if d == 3 else 24.7                                                                    # B/C-, start of the iteration

    def droplets(self, C):
        if self.law == 'counted':
            gas = Gas3D(num(NUMBERS['droplet_density']['C'][0]))
            gas.B2 = gas.B3 = mpf(0)
            return gas
        return Gas3D(C) if self.d == 3 else Gas2D(1 if self.law == 'exact' else C)

    def system(self, Delta, beta):
        key = round(float(Delta), 8), round(float(beta), 8)
        if key not in self.systems:
            geometry = Geometry(num(key[0])) if self.d == 3 else Geometry(num(key[0]) + mpf('1e-20'), panels=5, S1=9)
            self.systems = {**dict(list(self.systems.items())[-30:]), key: System(num(key[1]), geometry, self.powers, order_max=self.order_max)}
        return self.systems[key]

    def solve(self, Delta, beta, a, order=None):
        """equation of state with the barrier a: A = a (B/C-)^(d-1) by iteration.  Returns the solution and ln C"""
        S, e, free = self.system(Delta, beta), self.d - 1, self.law == 'one droplet'
        if self.law == 'none':
            S.column = None
            return EquationOfState(S, S.solve(order or self.order)), float('nan')

        def step(q):
            A = a * q**e
            w = mp.mpc(A / float(S.g.Xc)**e * np.exp(1j * e * np.pi * (float(S.g.Delta) - 1.5)))
            ln_C = float(np.log(-self.Yc) - mp.re(self.gas.ln_activity(w)))
            S.set_droplets(single_droplets(A, self.d) if free else self.droplets(np.exp(ln_C)).bind(A))
            r = S.solve(order or self.order, free=free)
            return r['B'] / r['Cm'], r, ln_C
        def finish(q):
            _, r, ln_C = step(q)
            self.ratio = q
            return EquationOfState(S, r), ln_C
        q0 = self.ratio
        f0 = step(q0)[0]
        q1 = f0 if 1e-4 < abs(f0 / q0 - 1) < 0.03 else q0 * 1.0002
        for _ in range(15):                                                                                      # secant steps
            f1 = step(q1)[0]
            if abs(f1 / q1 - 1) < 1e-9:
                return finish(q1)
            g0, g1 = f0 - q0, f1 - q1
            q0, f0, q1 = q1, f1, q1 * min(max(1 - g1 * (1 - q0 / q1) / (g1 - g0), 0.9), 1.1)
        g = lambda q: step(q)[0] - q                                                                             # f(q) has poles: bracket the root next to the start
        for width in (0.004, 0.01, 0.02, 0.04, 0.08):
            q = self.ratio * np.exp(np.linspace(-width, width, 9))
            v = [g(x) for x in q]
            roots = [k for k in range(8) if v[k] * v[k + 1] < 0 and max(abs(v[k]), abs(v[k + 1])) < 0.5]
            for k in sorted(roots, key=lambda k: abs(np.log(q[k] / self.ratio))):
                root = brentq(g, q[k], q[k + 1], xtol=1e-10, rtol=1e-12)
                if abs(g(root)) < 1e-6:                                                                          # not a pole
                    return finish(root)
        raise RuntimeError('no convergence of the barrier')

    def evaluate(self, Delta, beta, a, order=None, volume=None):
        """pressure: p/p_c;  strength: G divided by that of hard spheres;  Phi, G, w, v, L;  C: density of the droplets.  volume: function v(w), default: the fit in data/numbers.toml"""
        E, ln_C = self.solve(Delta, beta, a, order)
        Phi, w = free_energy(E, a, self.d)
        G, volume = strength(E), volume or self.gas.volume
        v, L, s = complex(volume(w)), self.steepness(w, volume), self.sigma
        return dict(d=self.d, pressure=Phi * v / self.pc, strength=G * UNIT[self.d] * w * v / (np.pi * (1 + s) * self.Ap * L**(1 + s)), Phi=Phi, G=G, w=w, v=v, L=L, C=np.exp(ln_C), solution=E.solution)

    def steepness(self, w, volume=None):
        """L = d ln Y/d ln h at the edge"""
        volume, e = volume or self.gas.volume, 1e-4

        def ln_Y(w):                                                                                             # without constant factors
            return complex(self.gas.ln_activity(mp.mpc(w))) + np.log(complex(volume(w)) / complex(self.gas.volume(w)))
        return -(self.d - 1) * (ln_Y(w * np.exp(e)) - ln_Y(w * np.exp(-e))) / (2 * e)


KNOWN = {3: (NUMBERS['ising3d']['Delta'], NUMBERS['ising3d']['beta'], barrier()[0]), 2: (15 / 8, 1 / 8, NUMBERS['ising2d']['a'])}
