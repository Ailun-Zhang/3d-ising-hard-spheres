"""The cubic oscillator.  (a) Plane of lambda: the energy of the lowest level is analytic outside the cut, which ends at the Yang-Lee edge lambda_0.  Dashed: direction of real coupling.  Blue: region in
which analyticity was known at all couplings.  Squares: points at which two excited levels meet.  (b) Zeros of the partition function for lengths T.  Dashed: zeros of the Airy function, the limit of
short lengths.  Data: data/false_vacuum/zeros.json, program calculations/false_vacuum/cubic_oscillator.py."""
import json
import sys
from pathlib import Path

import numpy as np
from matplotlib.patches import Wedge
from scipy.special import ai_zeros

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, DATA, GREEN, GREY, INK, ORANGE, plt, save

EDGE, REAL = -2.6118094, np.radians(144)                                            # lambda_0; direction of real coupling, 4 pi/5
MEETING = ((-4.0264, 1.1368), (-5.3049, 2.1311), (-6.6112, 1.0008), (-6.5019, 3.0477), (-7.7759, 1.9251), (-7.6416, 3.9122))
fig, (a, b) = plt.subplots(1, 2, figsize=(15.1 * CM, 7.1 * CM), gridspec_kw={'width_ratios': [1, 1.08]})
a.add_patch(Wedge((0, 0), 40, -144, 144, fc=BLUE, alpha=.13, lw=0))
a.add_patch(Wedge((0, 0), 40, 144, 216, fc=GREEN, alpha=.24, lw=0))
a.plot([-40, EDGE], [0, 0], color=INK, lw=2.2, solid_capstyle='butt')
a.plot(EDGE, 0, 'o', ms=6.5, color=INK, mec='white', mew=.9, zorder=5)
for s in (1, -1):
    a.plot([0, 40 * np.cos(REAL)], [0, s * 40 * np.sin(REAL)], color=ORANGE, lw=1.5, ls=(0, (5, 3)))
    for x, y in MEETING:
        a.plot(x, s * y, 's', ms=4.2, mfc='white', mec=GREY, mew=.9)
a.set(xlim=(-8.9, 4.9), ylim=(-6.4, 6.4), aspect='equal', xticks=[-8, -4, 0, 4], yticks=[-4, 0, 4])
a.set_xlabel(r'$\mathrm{Re}\,\lambda$')
a.set_ylabel(r'$\mathrm{Im}\,\lambda$', labelpad=-1)
a.text(.89, .05, '(a)', transform=a.transAxes)
a.text(-3.25, .42, r'$\lambda_0$', color=INK)
for T, z in json.loads((DATA / 'false_vacuum' / 'zeros.json').read_text(encoding='utf-8')).items():
    b.plot(z, [float(T)] * len(z), 'o', ms=2.3, color=BLUE, mew=0)
T = np.geomspace(.35, 12, 200)
for q in ai_zeros(4)[0]:
    b.plot(3**(1 / 3) * q * T**(-2 / 3), T, color=ORANGE, lw=1.1, ls=(0, (5, 3)), zorder=1)
b.axvline(EDGE, color=INK, lw=.9)
b.set_yscale('log')
b.set(xlim=(-10, 0), ylim=(.35, 12), yticks=[.5, 1, 2, 5, 10], yticklabels=['0.5', '1', '2', '5', '10'])
b.minorticks_off()
b.set_xlabel(r'$\lambda$')
b.set_ylabel(r'$T$', labelpad=1)
b.text(.90, .05, '(b)', transform=b.transAxes)
b.text(EDGE + .15, .42, r'$\lambda_0$', color=INK)
fig.tight_layout(w_pad=1.6)
save(fig)
