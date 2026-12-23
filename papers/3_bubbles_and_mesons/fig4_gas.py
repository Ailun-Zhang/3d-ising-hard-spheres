"""Pressure of the gas of bubbles in the Ising field theory, divided by the weight of a single bubble, when the energy difference is turned into the
complex plane at fixed modulus.  Circles: exact.  Lines: hard disks that exclude the area given by the mesons, and hard disks of the size of a bubble; nothing is adjusted.
Program: calculations/bubbles_and_mesons/field_theory/gas_of_bubbles.py."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import *
from calculations.bubbles_and_mesons.field_theory.gas_of_bubbles import EDGE, table

curves = np.abs(table(np.concatenate([np.arange(0, 60, 0.5), np.arange(60, 67, 0.1), [67.1, 67.2, 67.3, 67.4, 67.45, 67.499]])))
points = np.abs(table([0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 54, 57.5, 60, 62, 63.5, 65, 66, 66.8, 67.3]))
fig = plt.figure(figsize=(COLUMN, 4.65 * CM))
a = fig.add_axes([0.125, 0.21, 0.855, 0.77])
a.axhline(1, color=GREY, lw=1.1, ls=(0, (1.2, 1.4)), zorder=1)
disks, = a.plot(curves[:, 0], curves[:, 2], color=ORANGE, lw=1.3, ls=(0, (4, 1.8)), zorder=2)
mesons, = a.plot(curves[:, 0], curves[:, 3], color=BLUE, lw=1.5, zorder=3)
exact, = a.plot(points[:, 0], points[:, 1], 'o', color=INK, mfc='white', ms=3.9, mew=1.0, zorder=4)
a.axvline(EDGE, color=LIGHT, lw=0.8, zorder=0)
a.text(66.6, 2.08, 'Yang\u2013Lee edge', ha='right', va='center', fontsize=7.5, color=GREY)
a.legend([exact, mesons, disks], ['exact', 'exclusion by mesons', 'size of a bubble'], loc='upper left', frameon=False, handlelength=2.0, labelspacing=0.3, borderaxespad=0.6)
a.set_xlim(-1.5, 70)
a.set_ylim(0.9, 2.2)
a.set_xticks([0, 15, 30, 45, 60])
a.set_xlabel(r'angle of $\varepsilon$ (degrees)', labelpad=2)
a.set_ylabel('pressure / single bubble', labelpad=3)
save(fig)
