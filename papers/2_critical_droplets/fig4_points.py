"""Critical points of the gas of droplets in two dimensions in the plane of the complex barrier w: the first six singular points of the Ising field theory, and the solutions of Y = Y_c for
hard disks with sharp contact and with fluctuating walls.  Lines: |Y| = |Y_c|."""
import sys
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, COLUMN, INK, ORANGE, plt, save
from calculations.yang_lee_edge.two_dimensions import points
from critical_droplets.solver.gas import Gas2D

fig = plt.figure(figsize=(COLUMN, 4.3 * CM))
a = fig.add_axes([0.100, 0.215, 0.885, 0.765])
y = np.linspace(4.4, 41, 60)
for walls, color, style in ((False, ORANGE, (0, (3.2, 1.6))), (True, BLUE, '-')):
    gas = Gas2D(walls=walls)
    ln = lambda x, v: float(mp.re(gas.ln_activity(mp.mpc(x, v))) - mp.log(-gas.Yc))
    a.plot(y, [brentq(ln, 0.5, 6, args=(v,)) for v in y], color=color, lw=0.8, ls=style, zorder=1)
for n, (w, e, hard, walls) in points().items():
    a.plot(hard.imag, hard.real, 'x', color=ORANGE, ms=4.6, mew=1.2, zorder=3)
    a.errorbar(w.imag, w.real, xerr=e * abs(w), yerr=e * abs(w), fmt='o', color=INK, mfc='white', ms=5.6, mew=0.9, elinewidth=0.8, zorder=4)
    a.plot(walls.imag, walls.real, '+', color=BLUE, ms=6.2, mew=1.2, zorder=5)
    a.text(w.imag, w.real + 0.16, '$%d$' % n, fontsize=8, ha='center', va='bottom')
a.text(24, 2.62, 'sharp contact', fontsize=8, color=ORANGE, va='center')
a.text(17.5, 3.86, 'fluctuating walls', fontsize=8, color=BLUE, ha='center', va='center')
a.set(xlim=(0, 41), ylim=(1.5, 4.35), xticks=[0, 10, 20, 30, 40], yticks=[2, 3, 4], ylabel=r'${\rm Re}\,w$')
a.set_xlabel(r'${\rm Im}\,w$', labelpad=1.0)
save(fig)
