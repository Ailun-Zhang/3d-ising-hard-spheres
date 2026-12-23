"""Correlation of two bubbles in the exact state of the Ising chain (g = 0.75, h = 0.06) at time 40.
(a) against the distance of their births in space and in time, with the energies E_n(P)/eps of the mesons; (b) for births separated by the time 2, with the prediction.
Data: data/bubbles_and_mesons/pair_correlation.csv, written by calculations/bubbles_and_mesons/spin_chain/distances.py --map."""
import sys
from pathlib import Path

from matplotlib.colors import LinearSegmentedColormap
from scipy.interpolate import CubicSpline

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import *
from calculations.bubbles_and_mesons.spin_chain.distances import Pair, meson_distances
from calculations.bubbles_and_mesons.spin_chain.false_vacuum import load

table = np.loadtxt(DATA / 'bubbles_and_mesons' / 'pair_correlation.csv', delimiter=',', skiprows=1)
r, Dt = np.unique(table[:, 0]), np.unique(table[:, 1])
S, bond, switching, prediction = (table[:, c].reshape(len(Dt), len(r)) for c in (2, 3, 4, 5))
pair, times = Pair(load('two_bubbles')), np.linspace(0, 13, 27)
curves = np.array([meson_distances(pair, t, 8) for t in times])

blues = LinearSegmentedColormap.from_list('blues', ['#ffffff', '#dfe9f4', '#a9c4e2', '#5f93c9', '#1f5fa8', '#0d2f5c'])
fig = plt.figure(figsize=(COLUMN, 8.0 * CM))
a, bar, b = fig.add_axes([0.118, 0.432, 0.742, 0.555]), fig.add_axes([0.880, 0.432, 0.026, 0.555]), fig.add_axes([0.118, 0.100, 0.742, 0.300])
mesh = a.pcolormesh(r, Dt, S, cmap=blues, vmin=0, vmax=2.4, shading='nearest', rasterized=True)
scale = fig.colorbar(mesh, cax=bar, ticks=[0, 1, 2])
scale.outline.set_linewidth(0.6)
bar.tick_params(length=2, labelsize=7.5)
a.plot(curves, times, color=ORANGE, lw=0.85, ls=(0, (3, 1.7)), zorder=4)
a.set_xlim(8, 40)
a.set_ylim(0, 13)
a.set_ylabel('distance in time', labelpad=2)
a.tick_params(top=False, right=False, labelbottom=False)
a.text(10.2, 10.6, 'no second\nbubble', color=GREY, ha='left', va='center', linespacing=1.05)
for n in range(4):
    a.text(np.interp(11.5, times, curves[:, n]) - 0.35, 11.5, '$M_%d$' % (n + 1), color=ORANGE, ha='right', va='center', bbox=dict(fc='w', ec='none', pad=0.3, alpha=0.8))
label(a, '(a)', 0.018)
k = int(np.argmin(abs(Dt - 2)))
x = np.linspace(8, 40, 700)
b.axhline(1, color=GREY, lw=0.8, ls=(0, (1.2, 1.4)), zorder=1)
b.plot(x, CubicSpline(r, prediction[k])(x), color=BLUE, lw=1.2, zorder=2)
b.errorbar(r, S[k], np.maximum(abs(bond[k]), abs(switching[k])), fmt='o', color=INK, ms=2.8, mec='white', mew=0.3, lw=0.7, zorder=3)
b.plot(np.tile(meson_distances(pair, 2.0, 8), (2, 1)), [[3.02], [3.25]], color=ORANGE, lw=1.1, zorder=2)
b.set_xlim(8, 40)
b.set_ylim(0, 3.25)
b.set_xlabel('distance in space')
b.set_ylabel('correlation', labelpad=6)
b.tick_params(top=False)
label(b, '(b)', 0.018, 0.94)
save(fig)
