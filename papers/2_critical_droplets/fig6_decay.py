"""Decay of the metastable state in three dimensions, and single droplets.  (a) Against the inverse barrier: blue, number of all droplets from the equation of state; squares, the same from the
simulation of metastable magnets, extrapolated to T_c; open circles, single droplets counted at zero field, extrapolated to T_c; dashed, law of the single droplets
(calculations/yang_lee_edge/three_dimensions.py); star, its limit C.  (b) Measured number of droplets divided by the calculated one at four temperatures; band: common error.
Program: calculations/droplets/decay/imaginary_part.py."""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, COLUMN, DATA, INK, NUMBERS, PAPER, plt, save
from calculations.droplets.count import fit, small
from calculations.droplets.decay.imaginary_part import W, average, between, compare, computed, logarithm
from calculations.yang_lee_edge.three_dimensions import LAW, one_law

A, change = computed()
(mean, _, error), ln_A = average(A, change), logarithm(A['free amplitude, order 22'])
fig = plt.figure(figsize=(COLUMN, 7.0 * CM))
a, b = fig.add_axes([0.120, 0.470, 0.866, 0.518]), fig.add_axes([0.120, 0.112, 0.866, 0.258])
k = W <= 18
a.fill_between(1 / W[k], (mean - error)[k], (mean + error)[k], color='#cfe0f2', lw=0, zorder=1)
a.plot(1 / W[k], mean[k], color=BLUE, lw=1.5, zorder=3)
measured, N = PAPER['small_droplets'], small.points()                               # extrapolation to T_c, total errors
a.errorbar(1 / np.array(measured['w'], float), measured['A'], measured['error'], fmt='s', ms=3.6, color=INK, mec='white', mew=0.4, elinewidth=0.8, zorder=5)
g = fit.fit(json.loads((DATA / 'droplet_count' / 'points.json').read_text())['standard'])
for w in (25, 30, 40, 60):
    y, e = fit.continuum(g, w)
    a.errorbar([1 / w], [y], [e], fmt='o', ms=3.8, color=INK, mfc='white', mew=0.8, elinewidth=0.8, zorder=5)
law, _ = one_law()
u = np.linspace(1e-5, 0.103, 300)
y, (c0, c1) = np.exp(small.FORMS[LAW][0](1 / u, law['t'])), law['cov'][:2, :2]
e = np.sqrt(c0[0] + 2 * c0[1] * u + c1[1] * u * u)
a.fill_between(u, y * np.exp(-e), y * np.exp(e), color='#e6e6e6', lw=0, zorder=0.5)
a.plot(u, y, color=INK, lw=1.0, ls=(0, (4, 2)), zorder=2)
C, dC = NUMBERS['droplet_density']['C']
a.errorbar([0], [C], [dC], fmt='*', color=INK, ms=7, elinewidth=0.9, capsize=2, zorder=8, clip_on=False)
a.set(xlim=(-0.0022, 0.1125), ylim=(2.8, 17.4), yticks=[4, 6, 8, 10, 12, 14, 16], xticks=[0, 0.02, 0.04, 0.06, 0.08, 0.1])
a.set_xlabel('$1/w$', labelpad=1)
a.set_ylabel('amplitude', labelpad=2)
a.text(0.104, 9.2, 'single', fontsize=8, ha='center')
a.text(0.106, 5.3, 'all', color=BLUE, fontsize=8, ha='center')
kappa, dk, _, _, ratios = compare(points := between(N, 10, 18), ln_A)
b.axhspan(0.9, 1.1, color='#e2e2e2', lw=0, zorder=0)
b.axhline(1, color=INK, lw=0.8, zorder=1)
for j, (beta, marker) in enumerate(zip(sorted({p['beta'] for p in points}, reverse=True), 'os^D')):
    for p, r in zip(points, ratios):
        if p['beta'] == beta:
            b.errorbar(p['w'] + 0.1 * (j - 1.5), r, r * np.sqrt(np.diag(p['covariance'])), fmt=marker, color=INK, mfc='white', mew=0.7, ms=3.0, elinewidth=0.6, zorder=4)
b.set(xlim=(9.5, 18.6), ylim=(0.82, 1.2), yticks=[0.9, 1.0, 1.1], xticks=range(10, 19, 2))
b.set_xlabel('$w$', labelpad=1)
b.set_ylabel('ratio', labelpad=4)
for ax, text, x, y in ((a, '(a)', 0.985, 0.970), (b, '(b)', 0.935, 0.94)):
    ax.text(x, y, text, transform=ax.transAxes, ha='right', va='top', fontsize=8.5)
print('measured/calculated: %.2f(%.0f)' % (kappa, 100 * dk))
save(fig)
