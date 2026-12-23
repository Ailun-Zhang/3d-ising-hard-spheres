"""Zeros of the partition function of the metastable state on the square lattice in one period of the complex field.
(a) isolated reversed spins, 16 x 16 sites; (b) clusters of at most four sites, 10 x 10 sites, K = 1 and 2, and hard squares of side two in the same box.
Crosses: fields at which the weight of a square is the critical activity of the squares.  Gray: smaller weight."""
import sys
from cmath import phase
from math import log, pi
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import *
from calculations.hard_cubes.zeros import R1, R2, stored

zeros = stored()


def fields(z, l):
    """Re h + 4K/l and Im h for all h in one period with z_l(h) = z on the square lattice"""
    n = 2 * l * l
    return [(-log(abs(z)) / n, -(phase(z) + 2 * pi * q) / n % pi) for q in range(l * l)]


plt.rcParams.update({'font.size': 8.5, 'axes.labelsize': 9, 'xtick.labelsize': 8.5, 'ytick.labelsize': 8.5})
fig = plt.figure(figsize=(11.9 * CM, 5.6 * CM))                                     # text width of the journal
a, b = fig.add_axes([0.085, 0.165, 0.405, 0.800]), fig.add_axes([0.582, 0.165, 0.405, 0.800])
for ax, l, R, right in ((a, 1, R1, 1.75), (b, 2, R2, 0.92)):
    edge = fields(-R, l)
    ax.axvspan(edge[0][0], right, color='#ececec', lw=0, zorder=0)
    ax.plot(*zip(*edge), 'x', color=INK, ms=6, mew=1.3, zorder=5)
    for x, y in edge:
        ax.text(x + 0.06 * right, y, r'$h_{\!\ast}$', va='center', ha='left', fontsize=9)
    ax.set_ylim(0, pi)
    ax.set_xlabel(r'$\mathrm{Re}\,h+%dK$' % (4 // l), labelpad=2)
    ax.text(0.03, 0.965, '(%s)  $\\ell=%d$' % ('ab'[l - 1], l), transform=ax.transAxes, ha='left', va='top', fontsize=9)
a.plot(*zip(*[h for z in zeros['single spins, L = 16'] for h in fields(z, 1)]), 'o', ms=1.9, mfc=BLUE, mec='none', zorder=3)
b.plot(*zip(*[h for z in zeros['hard squares, L = 10'] for h in fields(z, 2)]), 'o', ms=5.0, mfc='none', mec=GREY, mew=0.55, zorder=2)
for K, marker, size, color, y in (('1', '^', 3.0, ORANGE, 0.215), ('2', 'o', 2.3, BLUE, -0.19)):
    b.plot(*zip(*[(-log(abs(t)) / 2, -phase(t) / 2 % pi) for t in zeros['L = 10, K = ' + K]]), marker, ms=size, mfc=color, mec='none', zorder=3)      # t = exp(-2h - 4K)
    b.text(-0.42, pi / 8 + y, '$K=%s$' % K, color=color, ha='center', va='center', fontsize=9)
a.set_xlim(-1.35, 1.75)
b.set_xlim(-0.92, 0.92)
a.set_xticks([-1, 0, 1])
b.set_xticks([-0.8, -0.4, 0, 0.4, 0.8])
a.set_yticks([0, pi / 2, pi], ['0', r'$\pi/2$', r'$\pi$'])
b.set_yticks([0, pi / 8, 3 * pi / 8, 5 * pi / 8, 7 * pi / 8, pi], ['0', r'$\pi/8$', r'$3\pi/8$', r'$5\pi/8$', r'$7\pi/8$', r'$\pi$'])
a.set_ylabel(r'$\mathrm{Im}\,h$', labelpad=1)
save(fig)
