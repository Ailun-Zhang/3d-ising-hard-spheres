"""Walls of the phi^4 theory without a field: mass, bound pair, and scattering of two walls.

The two vacua have the same energy.  On a circle of circumference L their levels are split by (2M/pi) K_1(ML), where M is the mass of a wall.  The next levels are the lightest
particle, which is a bound pair of walls if its mass m is below 2M, and scattering states of two walls.  Two walls with the momenta +-p have the scattering amplitude

    S = (-1)^(n+1) prod_j (sinh t + i a_j)/(sinh t - i a_j),        sinh t = 2 p (1 + p^2)^(1/2),        p in units of M,

and exp(ipL) S = +1 or -1 for states that are even or odd under phi -> -phi.  Two or three numbers a_j describe all levels below the threshold of two particles.

    python calculations/bubbles_and_mesons/phi4/walls.py                   3 s: stored spectra for the couplings g = 0.10, 0.12, 0.13
    python calculations/bubbles_and_mesons/phi4/walls.py --run             2 min: the spectra again, compared with data/bubbles_and_mesons/phi4_spectrum.json
"""
import json
import sys
from itertools import product
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, least_squares
from scipy.special import k1

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets.solver.inputs import DATA, low_priority, output

STORED = DATA / 'bubbles_and_mesons' / 'phi4_spectrum.json'


def spectrum(g, L, cutoff=12.0):
    """lowest levels for h = 0, and the expectation value of the field in the vacuum"""
    from calculations.bubbles_and_mesons.phi4.hamiltonian import FockSpace, Hamiltonian
    H = Hamiltonian(FockSpace(L, cutoff), L, g, 0.0, mass=1.0)
    (even, x), (odd, y) = H.lowest(6, 1), H.lowest(6, -1)
    return {'even': list(even), 'odd': list(odd), 'field': float(abs(np.sum(x[0] * (y[0] @ H.phi.real.T))))}


def stored():
    with open(STORED, encoding='utf-8') as f:
        return {float(g): {float(L): v for L, v in t.items()} for g, t in json.load(f).items()}


def wall_mass(levels):
    """from the splitting of the vacua, mean over the circumferences 11 ... 14"""
    return np.mean([brentq(lambda M: np.log(2 * M / np.pi * k1(M * L) / (v['odd'][0] - v['even'][0])), 0.05, 3) for L, v in levels.items() if L >= 11])


def amplitude(p, a):
    s, S = 2 * p * np.sqrt(1 + p * p + 0j), (-1.0) ** (len(a) + 1) + 0j
    for x in a:
        S = S * (s + 1j * x) / (s - 1j * x)
    return S


def scattering(levels, M, number=2):
    """the numbers a_j, from all levels between the vacuum and the threshold of two particles, circumferences 10 ... 14"""
    last = levels[max(levels)]
    vacuum = (last['even'][0] + last['odd'][0]) / 2
    particle = (last['even'][1] + last['odd'][1]) / 2 - vacuum
    rows = []
    for L, v in levels.items():
        for sign, states in ((1, v['even']), (-1, v['odd'])):
            for E in states[1:5]:
                q = ((E - (v['even'][0] + v['odd'][0]) / 2) / (2 * M)) ** 2 - 1
                if L >= 10 and q <= min(0.9 * max((particle / M) ** 2 - 1, 0), 1.3):
                    rows.append((q, L * M, sign, L / 14))

    def errors(a):
        out = []
        for q, length, sign, weight in rows:
            if q > 0:
                out.append(weight * 10 / length * np.angle(sign * amplitude(np.sqrt(q), a) * np.exp(1j * np.sqrt(q) * length)))
            else:                                                                   # bound state: exp(-k L) S = +-1
                S = amplitude(1j * np.sqrt(-q), a)
                out.append(weight * 10 / length * (np.log(abs(S) + 1e-300) - np.sqrt(-q) * length + (0 if (S * sign).real > 0 else 3)))
        return np.array(out)
    starts = product((0.3, 0.7, 0.99), *[(-1.5, -5, -9)] * (number - 1))
    best = min((least_squares(errors, x, max_nfev=400) for x in starts), key=lambda s: s.cost)
    return sorted(best.x, reverse=True), len(rows), np.sqrt(2 * best.cost / len(rows))


def bound_pair(a):
    """mass of the bound pair in units of M, and kappa with p = i kappa at the pole with the right sign; None if the walls do not bind"""
    if not 0 < a[0] <= 1:
        return 2.0, None
    u = np.arcsin(a[0])
    kappa = max((np.sin(v / 2) for v in (u, np.pi - u)), key=lambda k: (amplitude(1j * (k + 1e-6), a) * 1e-6).real)
    return 2 * np.sqrt(1 - kappa**2), kappa


if __name__ == '__main__':
    low_priority()
    table = stored()
    if '--run' in sys.argv:
        new = {g: {L: spectrum(g, L) for L in t} for g, t in table.items()}
        worst = max(abs(a - b) for g in table for L in table[g] for s in ('even', 'odd') for a, b in zip(new[g][L][s][:4], table[g][L][s]))
        print('spectra calculated again: largest difference to the stored levels %.1e' % worst)
        with open(output('bubbles_and_mesons/phi4_spectrum.json'), 'w', encoding='utf-8', newline='\n') as f:
            json.dump(new, f)
    print('  g      wall mass M   vacuum field   bound pair m/M: from the level    from the scattering   a_1, a_2, ... (number of levels, rms error)')
    for g, levels in table.items():
        M, last = wall_mass(levels), levels[max(levels)]
        a, number, rms = scattering(levels, M, 3 if g <= 0.1 else 2)
        direct = (last['even'][1] + last['odd'][1] - last['even'][0] - last['odd'][0]) / (2 * M)
        print(' %.2f    %.4f        %.4f         %.3f                             %.3f                 %s  (%d, %.2f)' % (g, M, last['field'], direct, bound_pair(a)[0], '  '.join('%+.3f' % x for x in a), number, rms))
