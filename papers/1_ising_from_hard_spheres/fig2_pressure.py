"""Pressure of the critical droplets against their activity, from the dilute gas to the Yang-Lee edge, in units of the critical values of hard disks and hard spheres; nothing is adjusted.
Circles: (a) Ising field theory in two dimensions, (b) magnet in three dimensions;  lines: hard disks and hard spheres;  green: their critical point;  dotted: droplets that ignore each other;  bar: error of the
calculated activity near the edge, 20 per cent.
Data: data/yang_lee_edge/pressure_curve.csv (calculations/yang_lee_edge/pressure_curve.py)."""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, COLUMN, DATA, GREEN, GREY, ORANGE, label, plt, save
from critical_droplets import hard_spheres

table = np.loadtxt(DATA / 'yang_lee_edge' / 'pressure_curve.csv', delimiter=',', skiprows=1)
fig, fine = plt.figure(figsize=(COLUMN, 4.6 * CM)), np.linspace(0, 1, 401)
for d, left, name in ((2, .112, 'hard disks'), (3, .602, 'hard spheres')):
    a, (x, Y, _, p, _) = fig.add_axes([left, .197, .385, .783]), table[table[:, 0] == d, 1:].T
    Yc, pc = hard_spheres.Yc[d][0], hard_spheres.pc[d][0]
    a.plot(fine, hard_spheres.pressure(fine * Yc, d) / pc, color=ORANGE, lw=1.5, zorder=2)
    a.plot([0, 1], [0, Yc / pc], ':', color=GREY, lw=1.3, zorder=1)
    a.plot(1, 1, 'o', color=GREEN, ms=6.2, mew=0, zorder=3)
    k = [np.argmin(abs(x - v)) for v in (.1, .2, .3, .4, .5, .6, .7, .8, .9, .95, 1)]
    a.plot(Y[k], p[k], 'o', color=BLUE, mfc='none', ms=4.2, mew=1.1, zorder=4)
    if d == 3:
        a.errorbar(.86, .335, xerr=.17, color=BLUE, lw=1.0, capsize=2.2, capthick=1.0, zorder=4)
    a.set(xlim=(0, 1.09), ylim=(0, 1.14), xticks=[0, .5, 1], yticks=[0, .5, 1])
    a.set_xlabel(r'activity $|Y/Y_{\rm c}|$', labelpad=1)
    label(a, '(%s) $d=%d$' % ('ab'[d - 2], d), .05)
    a.text(.60, .74, name, color=ORANGE, fontsize=8, ha='right', va='center')
    a.text(1.04, .19, 'no exclusion', color=GREY, fontsize=8, ha='right', va='center')
    if d == 2:
        a.set_ylabel(r'pressure $|p/p_{\rm c}|$', labelpad=1)
    else:
        a.set_yticklabels([])
save(fig)
