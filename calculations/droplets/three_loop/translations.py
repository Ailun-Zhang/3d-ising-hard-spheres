"""The graphs of three-loop order do not depend on how the translations of a droplet are separated from its other fluctuations.

The fluctuations phi are restricted by a condition for every direction i.  The usual one is int phi d_i f = 0, orthogonality to the translations of the profile f.  Here it is replaced by int phi n_i chi(r) = 0, n = x/r, with
a Gaussian chi: centered at the wall with the width 1, or 0.8 outside of it with the width 1.5.  The propagator for l = 1 and the Jacobian of the collective coordinates change, and with them single graphs, but not their sum.

    python calculations/droplets/three_loop/translations.py                       1 s: stored values for a droplet of radius 5 in two dimensions and one of radius 4.5 in three
    python calculations/droplets/three_loop/translations.py --run 3 narrow        8 min: one of them again (dimension; orthogonal, narrow, or wide)
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.three_loop.graphs import three_loop
from calculations.droplets.three_loop.tetrahedron import Tetrahedron
from calculations.droplets.two_loop.waves import Phi4Droplet
from critical_droplets.solver.inputs import DATA, low_priority

CONDITIONS = {'orthogonal': None, 'narrow': (0.0, 1.0), 'wide': (0.8, 1.5)}         # center relative to the wall, and width of chi


def all_graphs(d, R, condition, cutoffs):
    droplet, chi = Phi4Droplet(R, d=d, plen=1.5, Lw=36.0), None
    if CONDITIONS[condition]:
        center, width = CONDITIONS[condition]
        z = droplet.g.r - R - center
        chi = -np.exp(-(z**2) / (2 * width**2))
        chi = chi, -z / width**2 * chi
    graphs, _, waves = three_loop(droplet, int(max(600, 120 * R)), chi, largest=int(max(90, 12 * R)), reach=17.0, Lout=17.0)
    graphs['tetrahedron'] = Tetrahedron(waves, n_out=8, Lout=16.0).run_one_form(cutoffs)
    return graphs


if __name__ == '__main__':
    rows = [json.loads(line) for line in open(DATA / 'three_loop' / 'translations.jsonl', encoding='utf-8')]
    if '--run' in sys.argv:
        low_priority()
        i, start = sys.argv.index('--run'), time.time()
        r = next(r for r in rows if (r['d'], r['condition']) == (int(sys.argv[i + 1]), sys.argv[i + 2]))
        new = all_graphs(r['d'], r['R'], r['condition'], r['cutoffs'])
        worst = max(abs(new[k] - v) for k, v in r['graphs'].items())
        print('d = %d, R = %g, %s:  X_3 = %.6f, stored %.6f;  largest difference of a graph %.0e   (%.0f s)' % (r['d'], r['R'], r['condition'], sum(new.values()), r['X3'], worst, time.time() - start))
        sys.exit()
    for d in (2, 3):
        three = [r for r in rows if r['d'] == d]
        print('d = %d, droplet of radius %g     %s' % (d, three[0]['R'], ''.join('%14s' % r['condition'] for r in three)))
        for k in three[0]['graphs']:
            print('   %-28s %s' % (k, ''.join('%14.5f' % r['graphs'][k] for r in three)))
        changes = [max(abs(r['graphs'][k] - three[0]['graphs'][k]) for r in three for k in r['graphs']), max(abs(r['X3'] - three[0]['X3']) for r in three)]
        print('   %-28s %s\n   largest change of a graph %.2f, of the sum %.0e' % ('X_3', ''.join('%14.6f' % r['X3'] for r in three), *changes))
