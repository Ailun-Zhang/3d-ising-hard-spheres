"""Density of critical droplets counted at zero field, normalized with the leading law, against the inverse barrier.  (a) d = 3; colors: temperature; gray: extrapolation to T_c; black lines:
field theory to one, two, and three loops without adjustable parameter; star: limit C.  (b) The same count in d = 2, where the density is known exactly (dashed).  Programs: calculations/droplets/count,
calculations/droplets/two_loop, calculations/droplets/three_loop."""
import json
import sys
from pathlib import Path

import matplotlib
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, COLUMN, DATA, GREEN, GREY, INK, NUMBERS, ORANGE, plt, save
from calculations.droplets.count import fit
from calculations.droplets.two_loop.finite_size import fitted, ln_C_eff
from critical_droplets.droplet import ln_C

fig = plt.figure(figsize=(COLUMN, 7.0 * CM))
a, b = fig.add_axes([0.120, 0.480, 0.866, 0.508]), fig.add_axes([0.120, 0.110, 0.866, 0.275])
betas = [0.223952, 0.226102, 0.227202, 0.230002, 0.236025, 0.24]
color = {k: matplotlib.colormaps['viridis'](v) for k, v in zip(betas, (0.02, 0.20, 0.36, 0.52, 0.66, 0.79))}
P = json.loads((DATA / 'droplet_count' / 'points.json').read_text())['standard']
for p in P:                                                                         # open symbols: boxes with an offset
    y = np.exp(p['ln_Ceff'])
    a.errorbar(1 / np.array(p['w']), y, y * np.sqrt(np.diag(p['covariance'])), fmt='o', ms=2.9, color=color[p['beta']], mfc='white' if p['small'] else color[p['beta']], mew=0.7, elinewidth=0.6, zorder=5)
g, u = fit.fit(P), np.linspace(1e-6, 0.0465, 120)
band = np.array([fit.continuum(g, 1 / x) for x in u])
a.fill_between(u, band[:, 0] * np.exp(-band[:, 1] / band[:, 0]), band[:, 0] * np.exp(band[:, 1] / band[:, 0]), fc='#dcdcdc', ec='none', zorder=1)
orders = ln_C_eff(1 / u, NUMBERS['barrier']['Sigma_xi2'][0], fitted()).real
for y, style, width in ((orders[:2].sum(0), (0, (1.2, 1.6)), 1.1), (orders.sum(0), (0, (5, 2)), 0.9), (ln_C(1 / u), '-', 1.2)):
    a.plot(u, np.exp(y), color=INK, lw=width, ls=style, zorder=2)
C, dC = NUMBERS['droplet_density']['C']
a.errorbar([0], [C], [dC], fmt='*', color=INK, ms=7, elinewidth=0.9, capsize=2, zorder=8, clip_on=False)
a.text(0.0010, 13.0, '$C$', fontsize=9, va='bottom')
a.text(0.0300, 19.05, 'one loop', fontsize=8, va='bottom')
a.text(0.0300, 15.25, 'two loops', fontsize=8, va='bottom')
a.text(0.0222, 13.55, 'three loops', fontsize=8, ha='right', va='center')
a.set(xlim=(-0.0012, 0.0472), ylim=(5.2, 21.6), yticks=[6, 8, 10, 12, 14, 16, 18, 20], xticks=[0, 0.01, 0.02, 0.03, 0.04])
a.set_ylabel('$C(w)$', labelpad=2)
count = {}
for p in json.loads((DATA / 'droplet_count' / 'two_dimensions.json').read_text())['boxes']:
    k = count[p['beta']] = count.get(p['beta'], -1) + 1
    y, c = np.exp(p['ln_ratio']), {0.5: ORANGE, 0.48: GREEN, 0.46: BLUE}[p['beta']]
    b.errorbar(1 / np.array(p['w']), y, y * np.sqrt(np.diag(p['covariance'])), fmt='osD^v<'[k], ms=2.9, color=c, mfc='white' if k == 0 else c, mew=0.7, elinewidth=0.7, zorder=4)
u, (ratio, a2, _) = np.linspace(1e-4, 0.17, 100), fit.two_dimensions_fit()
b.axhline(1, color=INK, lw=0.8, ls=(0, (4, 2)), zorder=2)
b.plot(u, ratio * np.exp((15 / 16 + NUMBERS['ising2d']['kappa'] * np.pi) * u + a2 * u * u), color=GREY, lw=1.0, zorder=3)
b.set(xlim=(-0.0036, 0.1705), ylim=(0.955, 1.045), yticks=[0.96, 1.0, 1.04])
b.set_xlabel('$1/w$', labelpad=1)
b.set_ylabel(r'$C(w)/(2/\pi^2)$', labelpad=1)
for ax, text, y in ((a, '(a) $d=3$', 0.972), (b, '(b) $d=2$', 0.94)):
    ax.text(0.982, y, text, transform=ax.transAxes, ha='right', va='top', fontsize=8.5)
save(fig)
