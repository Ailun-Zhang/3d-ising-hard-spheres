"""Solutions of the four equations at the edge in the plane of the two exponents, relative to the known exponents (crosses), in seven dimensions.  Lines: solutions for a free number of droplets, from a third to three
times the calculated one.  Circles: calculated number, with the error (pale ellipse, one standard error).  d = 3: also the number to one and two loops (open circles), and the number counted in the Ising model, mean of
three fits (diamond).
Data: data/exponents/solutions.jsonl, data/exponents/errors.json, program calculations/exponents/direct.py."""
import sys
from pathlib import Path

import numpy as np
from matplotlib.patches import Ellipse

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, INK, LIGHT, ORANGE, PAGE, plt, save
from calculations.exponents.direct import CENTRAL, DIMENSIONS, ENDS, SHIFTS, covariance, exponents, known, result, select, single_orders, stored

WIDTH, HEIGHT, LEFT, PANEL, GAP = PAGE / CM, 4.35, 1.42, 2.19, 0.155                 # cm
table, fig = stored(), plt.figure(figsize=(PAGE, HEIGHT * CM))
for i, d in enumerate(DIMENSIONS):
    a, origin = fig.add_axes([(LEFT + i * (PANEL + GAP)) / WIDTH, 0.92 / HEIGHT, PANEL / WIDTH, 3.34 / HEIGHT]), np.array(known(d)[:2])
    a.axhline(0, color=LIGHT, lw=.6, zorder=0)
    a.axvline(0, color=LIGHT, lw=.6, zorder=0)
    shifts = np.array([0., *SHIFTS[d], *ENDS[d]])
    points = np.array([exponents(select(table, d, shift=s)[CENTRAL[d]], d)[:2] for s in shifts]) - origin
    x, y = (np.polyval(np.polyfit(shifts, p, 2), np.linspace(-np.log(3), np.log(3), 1200)) for p in points.T)
    seen = (x > -.0172) & (x < .0098) & (y > -.0106) & (y < .0178)
    a.plot(x[seen], y[seen], color=BLUE, lw=0.9, zorder=3)
    solution = result(table, d)[0][:2] - origin
    size, axes = np.linalg.eigh(covariance(table, d))
    a.add_patch(Ellipse(solution, 2 * np.sqrt(size[1]), 2 * np.sqrt(size[0]), angle=np.degrees(np.arctan2(axes[1, 1], axes[0, 1])), fc='#c3d6ee', ec='none', zorder=1))
    if d == 3:
        for loops in (1, 2):
            a.plot(*single_orders(table, 3, loops)[:, :2].mean(0) - origin, 'o', ms=4.2, mfc='white', mec=BLUE, mew=1.0, zorder=5)
        a.plot(*np.mean([exponents(q, 3)[:2] for n in (1, 2, 3) for q in select(table, 3, count=n).values()], 0) - origin, 'D', ms=3.8, color=ORANGE, zorder=6)
    a.plot(*solution, 'o', ms=4.6, color=BLUE, zorder=5)
    a.plot(0, 0, 'x', ms=6.5, mew=1.3, color=INK, zorder=7)
    a.set(xlim=(-.0152, .0078), ylim=(-.0086, .0158), xticks=(-.01, 0), xticklabels=('$-$0.01', '0'), yticks=(0, .01), yticklabels=() if i else ('0', '0.01'))
    a.set_xticks((-.015, -.005, .005), minor=True)
    a.set_yticks((-.005, .005, .015), minor=True)
    a.text(.07, .05, '$d=%g$' % d, transform=a.transAxes, ha='left', va='bottom')
fig.axes[0].set_ylabel(r'$\beta-\beta_{\rm known}$', labelpad=1)
fig.text((LEFT + 3.5 * PANEL + 3 * GAP) / WIDTH, .03, r'$\Delta-\Delta_{\rm known}$', ha='center', va='bottom', fontsize=8.5)
save(fig)
