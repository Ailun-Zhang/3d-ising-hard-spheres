"""(a) Relative deviation of the magnetization from the simulation of three lattice models, against z = t h^(-1/Delta): this work (blue), the linear parametric model of 1969 (orange), and
published forms of 2002 (green) and 2023 (purple).  (b) The same, enlarged; gray: error of the simulation.  Program: calculations/equation_of_state/comparison.py."""
import sys
from pathlib import Path

import numpy as np
from scipy.interpolate import PchipInterpolator

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, COLUMN, GREEN, GREY, LIGHT, ORANGE, PURPLE, label, plt, save
from calculations.equation_of_state.comparison import calculated, earlier_forms, simulation

z, f, error = simulation()
forms = {'this work': calculated().f(z), **{name: form.f(z) for name, form in earlier_forms().items()}}
low, high = 1.95, 2.55                                                              # heights of the panels in cm
H = 0.86 + low + 0.12 + high + 0.10
fig = plt.figure(figsize=(COLUMN, H * CM))
b, a = fig.add_axes([0.150, 0.86 / H, 0.835, low / H]), fig.add_axes([0.150, (0.98 + low) / H, 0.835, high / H])
x, fine, ticks = np.arcsinh(z), np.linspace(np.arcsinh(-30), np.arcsinh(30), 3001), (-30, -10, -3, -1, 0, 1, 3, 10, 30)
for ax in (a, b):
    ax.axvline(0, color=LIGHT, lw=.6, zorder=0)
    ax.axhline(0, color=GREY, lw=.5, zorder=1)
    ax.set(xlim=np.arcsinh([-38, 38]), xticks=np.arcsinh(ticks))
width = 1e4 * np.interp(np.sinh(fine), z, error / f)
b.fill_between(fine, -width, width, color='#dddddd', lw=0, zorder=0)
for name, color, marker, size in (('simulation fit, 2023', PURPLE, 'D', 1.9), ('linear model', ORANGE, 's', 2.2), ('polynomial, 2002', GREEN, '^', 2.4), ('this work', BLUE, 'o', 2.2)):
    deviation = forms[name] / f - 1
    for ax, unit, ms in ((a, 100, size), (b, 1e4, .9 * size)):
        ax.plot(fine, unit * PchipInterpolator(x, deviation)(fine), color=color, lw=1.1, zorder=4 if color == BLUE else 3)
        ax.plot(x, unit * deviation, marker, color=color, ms=ms, zorder=4 if color == BLUE else 3)
a.set(xticklabels=[], ylim=(-1.5, 1.95), yticks=[-1, 0, 1], ylabel=r'$\delta M/M$ (%)')
b.set(xticklabels=['$%d$' % k for k in ticks], ylim=(-5.6, 5.6), yticks=[-4, -2, 0, 2, 4], ylabel=r'$\delta M/M$ ($10^{-4}$)')
b.set_xlabel('$z$', labelpad=1)
for text, at, y, color, ha, va in (('1969', 17, 1.45, ORANGE, 'center', 'top'), ('2002', 17, 0.62, GREEN, 'center', 'bottom'), ('2023', 6.2, -0.93, PURPLE, 'right', 'top'), ('this work', 17, 0.08, BLUE, 'center', 'bottom')):
    a.text(np.arcsinh(at), y, text, fontsize=7.5, color=color, ha=ha, va=va)
label(a, '(a)', .012, .955)
b.text(.965, .955, '(b)', transform=b.transAxes, va='top', ha='right', fontsize=8.5)
for ax in (a, b):
    ax.yaxis.set_label_coords(-0.112, 0.5)
save(fig)
