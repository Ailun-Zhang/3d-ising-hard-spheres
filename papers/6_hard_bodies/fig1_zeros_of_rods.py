"""Zeros of the partition function of rods in the plane of the activity z.  Dots: lengths in a window of the width 0.09 with a purely oscillating weight, whose moduli add up to 161.  Circles: rods of
length one.  Cross: critical activity -1/e.  Inset: vicinity of the critical activity.  Data: data/hard_bodies/zeros_of_rods.json, program calculations/hard_bodies/zeros_of_rods.py."""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, DATA, GREY, INK, LIGHT, ORANGE, plt, save

z = {k: np.array(v).T for k, v in json.loads((DATA / 'hard_bodies' / 'zeros_of_rods.json').read_text(encoding='utf-8')).items()}
plt.rcParams.update({'font.size': 8.5, 'axes.labelsize': 9, 'xtick.labelsize': 8.5, 'ytick.labelsize': 8.5})
fig = plt.figure(figsize=(11.9 * CM, 4.1 * CM))                                     # text width of the journal
a = fig.add_axes([.105, .235, .880, .735])


def zeros(axes, large, small):
    axes.axhline(0, color=LIGHT, lw=.6, zorder=0)
    axes.plot(*z['equal'], 'o', ms=large, mfc='none', mec=INK, mew=.7, zorder=4)
    axes.plot(*z['fluctuating'], 'o', ms=small, mfc=ORANGE, mec='none', zorder=5)
    axes.plot([-1 / np.e], [0], 'x', color=BLUE, ms=6., mew=1.2, zorder=6)


zeros(a, 6., 3.)
a.plot([0], [0], 'o', ms=1.6, color=INK, zorder=5)
a.set(xlim=(-1.80, .17), ylim=(-.44, 1.16), xticks=[-1.5, -1., -.5, 0], yticks=[0, .5, 1.])
a.set_xlabel(r'$\mathrm{Re}\,z$', labelpad=1.5)
a.set_ylabel(r'$\mathrm{Im}\,z$', labelpad=4)
b = a.inset_axes([.175, .590, .555, .355])
zeros(b, 7., 3.5)
b.set(xlim=(-.531, -.352), ylim=(-.016, .016), xticks=[-.5, -.45, -.4], yticks=[-.01, 0, .01])
b.set_yticklabels(['$-0.01$', '0', '0.01'])
b.tick_params(labelsize=8, pad=2)
a.add_patch(plt.Rectangle((-.531, -.085), .179, .17, fc='none', ec=GREY, lw=.6, zorder=3))
b.text(-.3655, .0032, r'$Y_c$', color=BLUE, ha='left', va='bottom', fontsize=9)
a.text(-1.636, -.13, 'equal rods', color=INK, ha='center', va='top', fontsize=9)
a.text(-.980, -.13, 'fluctuating rods', color=ORANGE, ha='center', va='top', fontsize=9)
a.text(.0, -.11, r'$|z|<\frac{y_c}{161}$', color=INK, ha='center', va='top', fontsize=9)
save(fig)
