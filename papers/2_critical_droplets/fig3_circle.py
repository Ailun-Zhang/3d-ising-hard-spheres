"""Two-dimensional Ising field theory on a circle of circumference L.  (a) Two lowest metastable levels at the Yang-Lee edge and at another field, relative to the level E_0 without droplets: circles,
field theory; lines, disks on a cylinder without adjustable parameter.  (b) Contact distance of two droplets: circles, from pairs of levels; crosses, theory of the fluctuating walls; numbers: critical
points of the gas.  Data: data/field_theory_2d, programs calculations/yang_lee_edge/field_theory_2d/levels.py and circle.py --table."""
import csv
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, COLUMN, DATA, GREEN, INK, ORANGE, label, plt, save
from calculations.yang_lee_edge.field_theory_2d.levels import stored

fig = plt.figure(figsize=(COLUMN, 5.9 * CM))
a, b = fig.add_axes([0.105, 0.155, 0.375, 0.825]), fig.add_axes([0.612, 0.155, 0.375, 0.825])
levels = stored()
for field, color in (('edge', BLUE), ('inside', ORANGE)):
    gas, theory = levels[field, 'gas'], levels[field, 'theory']
    gas, theory = gas[gas[:, 0] >= 1.25], theory[theory[:, 0] <= 1.74]
    for k in (1, 3):
        a.plot(gas[:, 0], -gas[:, k], color=color, lw=1.3, zorder=2)
        a.plot(theory[:, 0], -theory[:, k], 'o', color=color, mfc='white', ms=4.2, mew=0.9, zorder=3)
a.set(xlim=(1.23, 1.76), xticks=[1.3, 1.5, 1.7], ylim=(-0.03, 1.2))
a.set_xlabel(r'$L/|d_{\rm c}|$', labelpad=1)
a.set_ylabel(r'${\rm Re}\,(E_j-E_0)\,L/2\pi$', labelpad=2)
a.text(1.74, 0.62, 'edge', color=BLUE, fontsize=8, ha='right', va='bottom')
a.text(1.74, 0.86, 'other field', color=ORANGE, fontsize=8, ha='right', va='top')
for name, size, _, theory, _, measured, *_ in list(csv.reader(open(DATA / 'field_theory_2d' / 'contact_distance.csv', encoding='utf-8')))[1:]:
    size, theory, measured, n = float(size), float(theory), float(measured), name.removeprefix('critical point ')
    color = ORANGE if n == name else BLUE if n == '1' else GREEN
    b.plot(size, theory, '+', color=INK, ms=6.5, mew=0.8, zorder=2)
    b.plot(size, measured, 'o', color=color, mfc='none', ms=5.0, mew=1.0, zorder=3)
    if n != name:
        b.text(size + 0.018, measured - 0.010, n, color=color, fontsize=8, va='top')
b.set(xlim=(0.08, 0.62), ylim=(1.07, 1.39), xticks=[0.1, 0.3, 0.5])
b.set_xlabel(r'$|\lambda|$', labelpad=1)
b.set_ylabel(r'$|d_{\rm c}/2R|$', labelpad=2)
label(a, '(a)', 0.04, 0.97)
label(b, '(b)', 0.04, 0.97)
save(fig)
