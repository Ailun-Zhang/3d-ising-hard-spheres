"""Levels of the two-dimensional Ising field theory on a circle against the gas of disks on a cylinder: the two lowest metastable levels E_1, E_2 at the Yang-Lee edge and at a field
inside, for seven circumferences L each.

In the gas the products (E_0 - E_j) L are functions of L that contain no adjustable parameter (circle.py): the weight of a droplet is the exact law of one droplet, the contact distance follows
from the fluctuations of the walls.  In the field theory the levels come from the Hamiltonian in a truncated space, extrapolated in the truncation.  E_0 is the level of the short route.

    python calculations/yang_lee_edge/field_theory_2d/levels.py           1 min; writes build/field_theory_2d/circle_levels.csv and compares it with data/field_theory_2d/circle_levels.csv
"""
import csv
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.yang_lee_edge.field_theory_2d import eigenstates as S
from calculations.yang_lee_edge.field_theory_2d.circle import LEVELS, POINTS, START, Droplets, followed, without_droplets
from critical_droplets.solver.inputs import DATA, output

FIELDS = {'edge': (*POINTS[1][:2], np.arange(6.6, 9.7, 0.5)), 'inside': (0.17, 240., np.arange(7.4, 11.1, 0.6))}       # |xi|, arg xi in degrees, circumferences in units of the inverse mass
PHIM, LINES = -60., np.linspace(1.15, 1.725, 24)


def rows():
    """field, 'theory' or 'gas', L/|d_c|, (E_0 - E_j) L/2 pi for j = 1, 2 in the orientation arg w > 0"""
    turn = np.exp(1j * np.radians(PHIM))
    for name, (ax, phi, circumferences) in FIELDS.items():
        gas, G0 = Droplets(ax, phi), without_droplets(ax, phi)
        for x in LINES:
            L = x * abs(gas.d) * turn
            yield (name, 'gas', x, *(np.conj(p * L / (2 * np.pi)) for p in gas.pressures(L)))
        for r in circumferences:
            L = r * turn
            frame = S.Frame(PHIM, r, START)
            full = S.model(LEVELS[-1], 1).set(frame.m, r)
            near = gas.pressures(min(r, 1.725 * abs(gas.d)) * turn)                  # start of the search; the gas is one-dimensional for L < sqrt(3) |d_c|
            near = [p * min(r, 1.725 * abs(gas.d)) / r for p in near]
            yield (name, 'theory', r / abs(gas.d), *(np.conj(L * L * (G0 - followed(frame, full, ax, phi, G0 - p / L)) / (2 * np.pi)) for p in near))


def stored():
    """{(field, kind): array with the columns L/|d_c|, Re, Im of the first and of the second product}"""
    out = {}
    with open(DATA / 'field_theory_2d' / 'circle_levels.csv', encoding='utf-8') as f:
        for r in csv.DictReader(f):
            out.setdefault((r['field'], r['kind']), []).append([float(v) for v in list(r.values())[2:]])
    return {k: np.array(v) for k, v in out.items()}


if __name__ == '__main__':
    new = {}
    with open(output('field_theory_2d/circle_levels.csv'), 'w', encoding='utf-8', newline='\n') as f:
        f.write('field,kind,L/|d_c|,Re (E_0-E_1)L/2pi,Im (E_0-E_1)L/2pi,Re (E_0-E_2)L/2pi,Im (E_0-E_2)L/2pi\n')
        for name, kind, x, a, b in rows():
            new.setdefault((name, kind), []).append([x, a.real, a.imag, b.real, b.imag])
            f.write('%s,%s,%s\n' % (name, kind, ','.join('%.6f' % v for v in new[name, kind][-1])))
    new = {k: np.array(v) for k, v in new.items()}
    for name in FIELDS:
        gas, theory = new[name, 'gas'], new[name, 'theory']
        theory = theory[theory[:, 0] < 1.725]
        difference = [np.abs(theory[:, k] + 1j * theory[:, k + 1] - np.interp(theory[:, 0], gas[:, 0], gas[:, k]) - 1j * np.interp(theory[:, 0], gas[:, 0], gas[:, k + 1])).max() for k in (1, 3)]
        print('%-7s %d circumferences: largest difference of the levels to the gas of disks, in units of 2 pi/L: %.3f (first level), %.3f (second level)' % (name, len(theory), *difference))
    if (DATA / 'field_theory_2d' / 'circle_levels.csv').exists():
        print('largest difference to the stored values %.1e' % max(np.abs(new[k] - v).max() for k, v in stored().items()))
