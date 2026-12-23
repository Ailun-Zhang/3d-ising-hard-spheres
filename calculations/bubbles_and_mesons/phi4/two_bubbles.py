"""Two different bubbles in the phi^4 theory: levels of the false vacuum at complex energy difference, against the gas of bubbles.

At complex eps bubbles are frequent.  On a circle with the circumference L = 5 or 5.5 (in units of 1/M) and an axis turned by -60 degrees they form a chain in the direction of time.  A
level of the false vacuum has the energy E = E_0 - p, where E_0 belongs to the vacuum without bubbles.  With the position (s, t) of the next bubble, |s| < L/2, p solves

    p = z w(p) I(p),        I(p) = p int ds dt exp(-p t) S(r),  r^2 = s^2 + t^2,        z = -i (eps/2 pi) exp(-pi/eps + kappa eps)        (units M = 1).

z is the weight of one bubble, with one number kappa for each coupling, and S(r) = sum_n delta(N(eps r) - n) is the pair correlation with the counting function N of the mesons.  The
factor w = 1/(1 - exp[-2 pi i N(eps L - p)]) belongs to a bubble and its own image.  For two walls with the scattering amplitude S(p) in a linear potential

    cot(pi N) = [Bi'(-e) - k Bi(-e)]/[Ai'(-e) - k Ai(-e)],        (4/3) e^(3/2) = (sinh 2x - 2x)/eps,  E = 2 cosh x,  p = sinh x,  k = i e^(1/2) (S - 1)/(S + 1),

and Bi/Ai for the walls of the Ising theory, S = -1.  Nothing is adjusted.  The two lowest levels of the false vacuum are compared with the solutions for the mesons of the phi^4 theory
and with those for the mesons of the Ising theory between different bubbles.

    python calculations/bubbles_and_mesons/phi4/two_bubbles.py             30 s: g = 0.13 and 0.12, eight fields
    python calculations/bubbles_and_mesons/phi4/two_bubbles.py --run 3     3 min: the levels at the third field again
"""
import json
import sys
from pathlib import Path

import numpy as np
from scipy.special import airy

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.bubbles_and_mesons.phi4.walls import DATA, amplitude, bound_pair, low_priority, scattering, stored, wall_mass

pi, STORED = np.pi, DATA / 'bubbles_and_mesons' / 'phi4_complex_field.json'
KAPPA = {0.13: 0.41, 0.12: 0.66}                                                    # weight of one bubble, from the decay rate at real field
NODES, WEIGHTS = np.polynomial.legendre.leggauss(64)
RADIAL, RADIAL_WEIGHTS = np.polynomial.legendre.leggauss(90)


class Mesons:
    """counting function N(E) of the mesons at the energy difference eps; a: numbers of the scattering amplitude, None for the Ising theory"""

    def __init__(self, eps, a=None, kappa=None):
        self.eps, self.a, self.ends = complex(eps), a, []
        # contour for averages over the distance: two rays in the plane of e
        self.E, self.weight = [], []
        for sign in (1, -1):
            u, w = ((RADIAL + 1) / 2) ** 2 * 8, RADIAL_WEIGHTS * (RADIAL + 1) / 2 * 8
            turn = np.exp(1.3j * sign)
            cot, x, p = self.cotangent(u * turn)
            self.E.append(2 * np.cosh(x) - 2)
            self.weight.append(sign * w * turn * np.sqrt(u * turn) * self.eps / p * (cot + 1j * sign) / 2j)
        self.E, self.weight = np.concatenate(self.E), np.concatenate(self.weight)
        if kappa is not None:
            e, E, c = self.bound(kappa)
            if abs(np.angle(e)) > 1.3:                                              # outside the contour: the bound pair is a separate term
                self.ends.append((E, c))

    def cotangent(self, e):
        """cot(pi N), the rapidity x, and the momentum of a wall at the variable e of the Airy functions"""
        e = np.asarray(e, complex)
        x = self.eps ** (1 / 3) * np.sqrt(e)
        right = 2 / 3 * x**3
        for _ in range(60):
            step = np.where(np.abs(x) > 0.05, ((np.sinh(2 * x) - 2 * x) / 2 - right) / (np.cosh(2 * x) - 1), (2 / 3 * x**3 * (1 + x * x / 5 + 2 * x**4 / 105) - right) / (2 * x * x * (1 + x * x / 3 + 2 * x**4 / 45)))
            x = x - step
            if np.max(np.abs(step)) < 1e-13:
                break
        return self._cotangent(e, np.sinh(x)), x, np.sinh(x)

    def _cotangent(self, e, p):
        a, a1, b, b1 = airy(-e)
        if self.a is None:
            return b / a
        S = amplitude(p, self.a)
        k = 1j * np.sqrt(e) * (S - 1) / (S + 1)
        return (b1 - k * b) / (a1 - k * a)

    def at_energy(self, E):
        """cot(pi N) at the energy E above two walls"""
        x = np.arccosh(1 + E / 2 + 0j)
        x = x if x.real >= 0 else -x
        e = (3 * (np.sinh(2 * x) - 2 * x) / (4 * self.eps)) ** (2 / 3)
        e = min((e * np.exp(2j * pi * q / 3) for q in range(3)), key=lambda y: abs(y - E / self.eps ** (2 / 3)))
        p, root = np.sinh(x), np.sqrt(e)
        p = p if abs(root / p - self.eps ** (-1 / 3)) < abs(root / p + self.eps ** (-1 / 3)) else -p
        return self._cotangent(e, p)

    def bound(self, kappa):
        """pole of cot(pi N) that belongs to the bound pair p = i kappa: position e, energy, and weight 1/N'(E)"""
        t = np.arcsin(kappa)
        e = -abs(1.5 * (np.sin(2 * t) - 2 * t) / (2 * self.eps)) ** (2 / 3) * np.exp(-2j * np.angle(self.eps) / 3)
        inverse = lambda e: 1 / (pi * self.cotangent(np.array([e]))[0][0])
        slope = lambda e, h: (inverse(e + h) - inverse(e - h)) / (2 * h)
        for _ in range(80):
            step = inverse(e) / slope(e, 1e-6 * max(abs(e), 1))
            step *= min(1, 0.2 * max(abs(e), 0.3) / abs(step))
            e -= step
            if abs(step) < 1e-12 * max(1, abs(e)):
                break
        _, x, p = self.cotangent(np.array([e]))
        return e, 2 * np.cosh(x[0]) - 2, np.sqrt(e) * self.eps / p[0] / slope(e, 1e-6 * max(abs(e), 1))

    def distances(self, p, L):
        """I(p): integral over the positions of the next bubble"""
        R2, s = 2 / self.eps, NODES * L / 2
        total = np.sum(WEIGHTS * L / 2 * np.exp(-p * np.sqrt(R2**2 - s * s)))       # contact at the distance of two radii

        def ring(r, top):
            angle = top[..., None] * (NODES + 1) / 2
            return r * top * np.sum(WEIGHTS * np.exp(-p * r[..., None] * np.cos(angle)), axis=-1)
        r = R2 + self.E / self.eps
        J = np.sum(self.weight * ring(r, np.arcsin(L / 2 / r)))
        for E, c in self.ends:
            r = R2 + E / self.eps
            sine = (L * L + r * r - R2**2) / (2 * L) / r
            J -= c * ring(np.array(r), np.array(pi / 2 if sine.real > 1 else np.arcsin(sine), complex))
        return total - p / self.eps * J

    def image(self, p, L):
        """w(p)"""
        return (1 - 1j * self.at_energy(self.eps * L - 2 - p)) / 2


def solutions(f, L):
    """all zeros of f(p) with |Re pL| < 8 and |Im pL| < 7.5: cells of a grid around which the phase of f winds, then Newton steps"""
    x, y, found = np.linspace(-8, 4.5, 27), np.linspace(-7.5, 7.5, 31), []
    value = np.array([[f((a + 1j * b) / L) for b in y] for a in x])
    turn = lambda a, b: np.angle(b / a)
    winding = turn(value[:-1, :-1], value[1:, :-1]) + turn(value[1:, :-1], value[1:, 1:]) + turn(value[1:, 1:], value[:-1, 1:]) + turn(value[:-1, 1:], value[:-1, :-1])
    for i, j in zip(*np.where(np.abs(winding) > pi)):
        for u, v in ((0.5, 0.5), (0.1, 0.1), (0.9, 0.1), (0.1, 0.9), (0.9, 0.9)):
            p = (x[i] + u * (x[1] - x[0]) + 1j * (y[j] + v * (y[1] - y[0]))) / L
            for _ in range(60):
                h = 1e-6 * (abs(p) + 1e-3)
                step = f(p) / ((f(p + h) - f(p - h)) / (2 * h))
                step *= min(1, 0.1 / abs(L) / max(abs(step), 1e-300))
                p -= step
                if abs(step) < 1e-11:
                    if np.isfinite(p) and abs(p * L) < 11 and all(abs(p - q) * abs(L) > 1e-5 for q in found):
                        found.append(p)
                    break
    return np.array(found) * L


def levels_again(entry, table):
    """the two levels of the false vacuum from the Hamiltonian"""
    from calculations.bubbles_and_mesons.phi4.hamiltonian import FockSpace, Hamiltonian
    g, turn = entry['g'], np.radians(-60)
    M, field = wall_mass(table[g]), table[g][max(table[g])]['field']
    size = lambda angle: entry['lambda'] * M * M / (2 * field) * np.exp(1j * np.radians(angle))
    # vacuum without bubbles: from the stable direction h < 0 to the field, while the axis is turned by 25 degrees
    space, path, E = FockSpace(13.0, 11.0), np.linspace(180, entry['angle'], max(4, int((180 - entry['angle']) / 9) + 2)), None
    for k, angle in enumerate(path):
        axis = np.radians(25 * k / (len(path) - 1))
        H = Hamiltonian(space, 13.0, g, size(angle), axis)
        guess = H.lowest(1)[0][0] if E is None else E * np.exp(2j * axis)
        found, vectors, _ = H.near(guess + 1e-3j, 2)
        k = int(np.argmax([H.mean_field(x).real for x in vectors]))
        E = found[k] * np.exp(-2j * axis)
    L = entry['circumference'] / M
    H, start = Hamiltonian(FockSpace(L, entry['cutoff']), L, g, size(entry['angle']), turn, 0.9 * np.exp(-0.25j * turn)), E / 13.0 * np.exp(2j * turn) * L
    out = []
    for p in entry['false vacuum']:
        found, _, _ = H.near(start - complex(*p) / L, 2)
        out.append(min(((start - e) * L for e in found), key=lambda q: abs(q - complex(*p))))
    return out


if __name__ == '__main__':
    low_priority()
    with open(STORED, encoding='utf-8') as f:
        fields = json.load(f)
    table, text = stored(), lambda z: '%+.2f %+.2f i' % (z.real, z.imag)
    if '--run' in sys.argv:
        for n in [int(x) for x in sys.argv[sys.argv.index('--run') + 1:]] or range(1, len(fields) + 1):
            print('field %d: levels pL calculated again %s;  stored %s' % (n, '  '.join(map(text, levels_again(fields[n - 1], table))), '  '.join(text(complex(*p)) for p in fields[n - 1]['false vacuum'])), flush=True)
        sys.exit()
    print('levels pL of the false vacuum, and distance of the next solution for the gas of bubbles')
    print('  g     eps/M^2                  lowest level       phi^4   Ising         second level       phi^4   Ising')
    summary = {'phi^4': [[], []], 'Ising': [[], []]}
    for entry in fields:
        g, eps, L = entry['g'], entry['lambda'] * np.exp(1j * np.radians(entry['angle'])), entry['circumference'] * np.exp(-1j * pi / 3)
        a, _, _ = scattering(table[g], wall_mass(table[g]))
        own, line = Mesons(eps, a, bound_pair(a)[1]), []
        z = -1j * eps / (2 * pi) * np.exp(-pi / eps + KAPPA[g] * eps)
        for name, between in (('phi^4', own), ('Ising', Mesons(eps))):
            roots = solutions(lambda p: p - z * own.image(p, L) * between.distances(p, L), L)
            for n, p in enumerate(entry['false vacuum']):
                summary[name][n].append(np.min(np.abs(roots - complex(*p))))
        for n, p in enumerate(entry['false vacuum']):
            line.append('%-16s   %.2f    %.2f' % (text(complex(*p)), summary['phi^4'][n][-1], summary['Ising'][n][-1]))
        print(' %.2f   %.3f exp(%.1f deg i)     %s' % (g, entry['lambda'], entry['angle'], '      '.join(line)), flush=True)
    print('rms distance: lowest level %.2f and %.2f, second level %.2f with the mesons of the phi^4 theory and %.2f with those of the Ising theory'
          % tuple(np.sqrt(np.mean(np.square(summary[name][n]))) for n in (0, 1) for name in ('phi^4', 'Ising')))
