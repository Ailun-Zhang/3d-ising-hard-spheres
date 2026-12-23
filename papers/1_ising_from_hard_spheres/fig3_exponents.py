"""Plane of trial exponents in three dimensions, for the barrier of the solution.  On each line one quantity at the Yang-Lee edge equals that of critical hard spheres: the pressure of the droplets (blue) or the amplitude of
the singularity (orange), in modulus (solid) or phase (dashed).  Bands: errors.  Gray: solutions of all four conditions for other numbers of droplets, thick within the error of the calculated number;  the barrier varies along
this line.  Dot: solution.  Cross: conformal bootstrap.
Data: data/exponents/plane.csv (calculations/exponents/plane.py) and data/exponents/solutions.jsonl (calculations/exponents/direct.py)."""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, COLUMN, INK, ORANGE, plt, save
from calculations.exponents.direct import CENTRAL, ENDS, SHIFTS, known, result, select, stored
from calculations.exponents.plane import BETA, DELTA, surfaces

ERRORS = 0.20, 0.07, 0.03, 0.02                                                     # of ln|R|, arg R (number of droplets to three loops), ln|Q|, arg Q (constants, contact, order)
SOLID, DASHED, table = '-', (0, (4, 1.7)), stored()
solution, error = result(table, 3)
x, y = np.linspace(*DELTA[[0, -1]], 700), np.linspace(*BETA[[0, -1]], 700)
fig = plt.figure(figsize=(COLUMN, 5.4 * CM))
a = fig.add_axes([.128, .166, .857, .82])
shifts = (0., *SHIFTS[3], *ENDS[3])                                                 # changes of the logarithm of the number of droplets
points = np.array([select(table, 3, shift=s)[CENTRAL[3]]['x'][:2] for s in shifts])
Delta, beta = (np.polyval(np.polyfit(shifts, p, 3), np.linspace(-1.1, .8, 800)) for p in points.T)
near = abs(Delta - solution[0]) < error[0]
a.plot(Delta[near], beta[near], color='#c4c4c4', lw=6, solid_capstyle='butt', zorder=1)
a.plot(Delta, beta, color='#8a8a8a', lw=.9, zorder=2)
for f, limit, color, line in zip(surfaces(), ERRORS, (BLUE, BLUE, ORANGE, ORANGE), (SOLID, DASHED, SOLID, DASHED)):
    f = f(x, y).T
    a.contourf(x, y, abs(f) / limit, levels=[0, 1], colors=[color], alpha=.17, zorder=2)
    a.contour(x, y, f, levels=[0], colors=[color], linewidths=1.4, linestyles=[line], zorder=3)
a.plot(*solution[:2], 'o', ms=4.6, mfc='white', mec=INK, mew=1.1, zorder=6)
a.plot(*known(3)[:2], marker='x', ms=8, mew=1.7, color=INK, ls='none', zorder=7)
a.plot([1.56385, 1.56498], [.32668, .32775], color=INK, lw=.6, zorder=6)
a.text(1.56505, .32790, 'bootstrap', color=INK, ha='left', va='center', fontsize=8)
a.text(1.5660, .33215, 'pressure', color=BLUE, ha='right', va='center', fontsize=8)
a.text(1.5647, .3179, 'amplitude', color=ORANGE, ha='right', va='center', fontsize=8)
a.set(xlim=(1.5572, 1.5698), ylim=(.3165, .3332), xticks=(1.558, 1.56, 1.562, 1.564, 1.566, 1.568), yticks=(.32, .325, .33))
a.set_xlabel(r'$\Delta$', labelpad=1)
a.set_ylabel(r'$\beta$', labelpad=2)
save(fig)
