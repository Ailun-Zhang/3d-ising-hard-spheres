"""Mesons of the two-dimensional Ising field theory, and the area that two bubbles exclude.

Units: mass m = 1 of a wall at zero field.  lambda = 2 M_0 h/m^2 is the energy difference eps of the two vacua to leading order in the field h.  Two more terms of the series are used
here; their error is 1e-4 at lambda = 0.7 and 1e-3 at 0.9 (exact values: scaling_function.py).  A wall between the two vacua has the mass m_q, m_q^2 = m^2 (1 + 0.0710 lambda^2)
(Fonseca and Zamolodchikov, hep-th/0612304).  The masses of the mesons follow from the zeros -a_n of the Airy function,

    M_n^2/(4 m_q^2) = Y(u) + L^2 G(u) + rest(u, L),          u = a_n L^(2/3),      L = eps/m_q^2,
    Y = cosh^2 t,  sinh 2t - 2t = (4/3) u^(3/2).

Y describes two relativistic walls in a linear potential, and G is the first quantum correction.  The rest is of the third order in L.  Its five coefficients are fitted to
28 masses at 20 real and complex fields, calculated by diagonalization of the field theory on a circle.

Two bubbles have the distance r_n = M_n/eps.  Averages over this distance are integrals over the smooth function r(s) that takes the values r_n at s = a_n,

    <f(r)> = int ds/(2 pi i) f(r(s))/Ai(-s)^2,

along a contour that crosses the real axis to the left of a_1.  The bubbles exclude the area A = pi <r^2> = pi (2m/eps)^2 [1 + 1.2551 lambda^(2/3) + 0.2129 lambda^(4/3) + ...].

    python calculations/bubbles_and_mesons/field_theory/mesons.py                  1 s: averages, excluded area, masses against the field theory
    python calculations/bubbles_and_mesons/field_theory/mesons.py --run            1 min: the masses again, compared with data/bubbles_and_mesons/meson_masses.json
"""
import json
import sys
from math import pi
from pathlib import Path

import numpy as np
from scipy.special import ai_zeros, airye

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets.solver.inputs import DATA, low_priority, output

M0, WALL = 1.357838341706595, 0.071010809                                           # spontaneous magnetization for m = 1; response of the mass of a wall to the field
CUBIC, QUINTIC = 0.0388639290, 0.18388371                                           # coefficients of h^3 and h^5 in the free energy
AIRY = -ai_zeros(6)[0]
STORED = DATA / 'bubbles_and_mesons' / 'meson_masses.json'
REST = (-0.1789, 0.2120, -0.0611, -0.2634, 0.1074)                                  # L^3 (c_0 + c_1 u + c_2 u^2) + L^4 (c_3 + c_4 u), output of this program


def energy_difference(lam):
    """eps, first three terms of the series in the field; lambda may be complex"""
    x = lam / (2 * M0)
    return lam - 2 * CUBIC * x**3 - 2 * QUINTIC * x**5


def wall(lam):
    """square of the mass of a wall"""
    return 1 + WALL * lam**2


def angle(u):
    """t(u) along a path of values u; the path to its first point is a straight line from zero"""
    u = np.atleast_1d(np.asarray(u, complex))
    root, t, out = np.sqrt(u[0]) * 0.05, None, []
    points = [np.sqrt(u[0]) * x for x in np.sqrt(np.linspace(0.05, 1, 20))]
    for k, value in enumerate(u):
        end = np.sqrt(value)
        if k:
            end = end if abs(end - root) < abs(end + root) else -end
            points = root + (end - root) * np.arange(1, max(1, int(np.ceil(abs(end - root) / 0.05))) + 1) / max(1, int(np.ceil(abs(end - root) / 0.05)))
        for s in points:
            t = s * (1 - s * s / 10) if t is None else t * s / root
            root = s
            for _ in range(60):
                step = (np.sinh(2 * t) - 2 * t - 4 / 3 * s**3) / (2 * (np.cosh(2 * t) - 1))
                step *= min(1, 0.3 / max(abs(step), 1e-300))
                t -= step
                if abs(step) < 1e-15 * abs(t):
                    break
        out.append(t)
    return np.array(out)


def correction(u, t):
    """G(u); by its Taylor series for small u, where the closed form is a difference of large numbers"""
    small, G = np.abs(u) < 0.5, np.empty(len(u), complex)
    G[small] = np.polyval(TAYLOR[::-1], u[small]) if small.any() else 0
    t = t[~small]
    S = -(5 / (24 * np.sinh(t) ** 2) + 1 / (4 * np.cosh(t) ** 2) - 1 / 12 - np.sinh(t) ** 2 / 6) / np.sinh(2 * t)
    G[~small] = -0.5 / np.tanh(t) * (2 * S + 5 / 24 / ((np.sinh(2 * t) - 2 * t) * 3 / 4))
    return G


_circle = 0.9 * np.exp(2j * pi * np.arange(64) / 64)
TAYLOR = (np.fft.fft([correction(np.array([1.0]), angle(x))[0] for x in _circle]) / 64 / 0.9 ** np.arange(64))[:24]


def reduced_mass(s, lam, rest=REST, first=True):
    """M^2/(4 m_q^2) at the points s of a path"""
    L = energy_difference(lam) / wall(lam)
    u = np.asarray(s) * L ** (2 / 3)
    t = angle(u)
    value = np.cosh(t) ** 2
    if first:
        value = value + L**2 * correction(u, t)
    if rest is not None:
        value = value + L**3 * (rest[0] + rest[1] * u + rest[2] * u**2) + L**4 * (rest[3] + rest[4] * u)
    return value


def mass(n, lam, rest=REST):
    """mass of the n-th meson"""
    return 2 * np.sqrt(wall(lam) * reduced_mass([AIRY[n - 1]], lam, rest)[0])


# ------------------------------------------------------------------------------------------------------- averages over the distance
NODES, WEIGHTS = np.polynomial.legendre.leggauss(44)
RAYS = []
for _sign in (1, -1):                                                               # two straight lines from s = 1.2 at the angles +-62 degrees
    _direction = _sign * np.exp(1j * _sign * np.radians(62))
    _s = 1.2 + (NODES + 1) / 2 * 6.5 * np.exp(1j * _sign * np.radians(62))
    RAYS.append((_s, WEIGHTS / 2 * 6.5 * _direction / (2j * pi * (airye(-_s)[0] * np.exp(2 / 3 * _s * np.sqrt(-_s))) ** 2)))


def average(f):
    """<f(s)> with a function of an array along each half of the contour"""
    return sum(np.sum(w * f(s)) for s, w in RAYS)


class Distance:
    """distance of two bubbles at the field lambda, in units of the inverse mass"""

    def __init__(self, lam, rest=REST, first=True):
        self.eps, self.diameter = energy_difference(lam), 2 * np.sqrt(wall(lam) + 0j) / energy_difference(lam)
        roots = [np.sqrt(reduced_mass(s, lam, rest, first)) for s, _ in RAYS]
        self.r = self.diameter * np.concatenate([np.where(x.real < 0, -x, x) for x in roots])
        self.w = np.concatenate([w for _, w in RAYS])
        self.mean, self.square = np.sum(self.w * self.r), np.sum(self.w * self.r**2)
        self.variance, self.third = np.sum(self.w * (self.r - self.mean) ** 2), np.sum(self.w * (self.r - self.mean) ** 3)
        self.area = pi * self.square                                                # excluded by a pair


# ------------------------------------------------------------------------------------------------------- field theory on a circle
def on_circle(lam, circumference, level=16):
    """masses of the four lightest mesons: levels of the true vacuum on a circle, extrapolated in the truncation level"""
    from calculations.yang_lee_edge.field_theory_2d import eigenstates as S
    from calculations.bubbles_and_mesons.field_theory.circle_levels import extrapolated
    ax, phi, frame = abs(lam) / (2 * M0), np.degrees(np.angle(lam)), S.Frame(0.0, circumference, 10)
    x = lam / (2 * M0)
    vacuum, _, _, U = frame.nearest(ax, phi, -M0 * x - 0.0489532897203 * x**2 + CUBIC * x**3 - 0.068362121 * x**4, nv=6)
    full, levels = S.model(level, 1).set(frame.m, circumference), list(range(4, level + 1))
    follow = lambda v: extrapolated(levels, S.nested(full, frame.h(ax, phi), v, 10, levels, L0=9, tol=1e-13)[0])
    (ground, error), out = follow(U[:, 0]), []
    for n in range(1, 5):
        found, _, _, U = frame.nearest(ax, phi, vacuum[0] + mass(n, lam, None) / circumference, nv=8, it=6)
        E, e = follow(U[:, 0])
        out.append((E - ground, e + error))
    return tuple(np.array(x) for x in zip(*out))


def stored():
    """list of (lambda, {circumference: (masses, truncation errors)})"""
    with open(STORED, encoding='utf-8') as f:
        return [(complex(*x['lambda']), {float(R): (np.array([complex(*y[:2]) for y in M]), np.array([y[2] for y in M])) for R, M in x['masses'].items()}) for x in json.load(f)]


def fit_rest(table):
    """five coefficients from the masses of the two lightest mesons, and the number of masses"""
    rows = []
    for lam, masses in table:
        L, small, large = energy_difference(lam) / wall(lam), min(masses), max(masses)
        for n in (1, 2):
            u = AIRY[n - 1] * L ** (2 / 3)
            rest = {R: M[n - 1] ** 2 / 4 / wall(lam) - reduced_mass([AIRY[n - 1]], lam, None)[0] for R, (M, _) in masses.items()}
            if n == 1:                                                              # finite size against truncation
                R = small if abs(lam) > 0.36 else large
                error = max(abs(rest[small] - rest[large]) / 3 + 3 * masses[R][1][0], 5e-6)
            else:
                R, truncation = large, masses[large][1][1]
                if truncation > 2e-4:
                    continue
                error = 3 * truncation + (3e-5 if abs(lam) > 0.29 and np.angle(lam) < 0.7 else 2e-5) + (4e-5 if large < 11.5 else 0)
            rows.append((np.array([L**3, L**3 * u, L**3 * u * u, L**4, L**4 * u]) / error, rest[R] / error))
    A, y = np.array([a for a, _ in rows]), np.array([b for _, b in rows])
    return np.linalg.lstsq(np.vstack([A.real, A.imag]), np.concatenate([y.real, y.imag]), rcond=None)[0], len(rows)


if __name__ == '__main__':
    low_priority()
    print('averages over the zeros of the Airy function: <1> = %.8f, <s> = %.7f, <s^2> = %.7f' % tuple(average(lambda s: s**k).real for k in range(3)))
    square = average(lambda s: s).real, average(lambda s: s**2 / 5).real
    print('excluded area: A = pi (2m/eps)^2 [1 + %.4f lambda^(2/3) + %.4f lambda^(4/3) + ...]' % square)
    for lam in (0.1, 0.5, 1.0):
        print('   lambda = %.1f: excluded area/area for disks of radius m/eps = %.3f;  two terms %.3f' % (lam, (Distance(lam, REST if lam < 0.75 else None).square * energy_difference(lam) ** 2 / 4).real,
                                                                                                     1 + square[0] * lam ** (2 / 3) + square[1] * lam ** (4 / 3)))
    table = stored()
    if '--run' in sys.argv:
        new, worst = [], 0
        for lam, masses in table:
            found = {R: on_circle(lam, R) for R in masses}
            worst = max(worst, *(np.abs(found[R][0][:2] - masses[R][0][:2]).max() for R in masses))
            new.append({'lambda': [lam.real, lam.imag], 'masses': {R: [[y.real, y.imag, e] for y, e in zip(*M)] for R, M in found.items()}})
        with open(output('bubbles_and_mesons/meson_masses.json'), 'w', encoding='utf-8', newline='\n') as f:
            json.dump(new, f)
        print('two lightest mesons at %d fields: largest difference to the stored masses %.1e' % (len(new), worst))
    fit, number = fit_rest(table)
    print('\ncoefficients of the rest, fitted to %d masses at %d fields: %s;  used: %s' % (number, len(table), '  '.join('%.4f' % c for c in fit), REST))
    print('masses of the two lightest mesons            field theory           formula')
    for lam, masses in table:
        if lam in (0.3, 0.6) or abs(lam - 0.5142 * np.exp(1j * np.radians(67.5))) < 1e-3:
            for n, R in ((1, min(masses)), (2, max(masses))):
                a, b = masses[R][0][n - 1], mass(n, lam)
                print('   lambda = %.4f exp(%.1f deg i), n = %d       %.5f %+.5f i     %.5f %+.5f i' % (abs(lam), np.degrees(np.angle(lam)), n, a.real, a.imag, b.real, b.imag))
