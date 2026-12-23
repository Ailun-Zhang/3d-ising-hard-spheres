"""Decay rate of the false vacuum in two dimensions per unit length and time.  (a) In units of the coupling G.  Dots: calculation.  Line beyond 2 pi/9: from the values at weaker coupling, because two
couplings describe one theory.  Dashed: semiclassical rate, on the right for the second description.  (b) Ratio to the semiclassical rate; dashed: two loops.
Data: data/false_vacuum/rate.csv, program calculations/false_vacuum/decay_rate.py."""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, GREY, ORANGE, plt, save
from calculations.false_vacuum.decay_rate import TOP, TWO_LOOPS, other, rate, semiclassical, table

b, im = table()[:, [0, 3]].T
line, dashed = rate(), lambda x: semiclassical(other(x)) / other(x)**0.5
fig, (p, q) = plt.subplots(1, 2, figsize=(15.1 * CM, 6.7 * CM), gridspec_kw={'width_ratios': [1.35, 1]})
p.axvline(TOP, color=GREY, lw=0.7, zorder=0)
for low, high in ((.05, TOP), (TOP, 12)):
    x = np.geomspace(low, high, 200)
    p.plot(x, [100 * dashed(v) for v in x], color=ORANGE, lw=1.2, ls=(0, (5, 3)))
    p.plot(x, [100 * line(v) for v in x], color=BLUE, lw=1.6)
p.plot(b, -200 * im / b**0.5, 'o', ms=4.3, color=BLUE, mec='white', mew=0.6, zorder=4)
p.set_xscale('log')
p.set(xlim=(.05, 12), ylim=(0, 6.9), xticks=[.1, 1, 10], xticklabels=['0.1', '1', '10'])
p.set_xlabel('$G^2/m^4$')
p.set_ylabel(r'$100\,\Gamma/G$')
p.text(.03, .91, '(a)', transform=p.transAxes)
p.text(TOP * 1.09, .25, r'$2\pi/9$', color=GREY)
x, k, t = np.linspace(b.min(), TOP, 200), b < 0.6982, np.linspace(0, .7, 50)
q.plot(x, [line(v) * v**0.5 / semiclassical(v) for v in x], color=BLUE, lw=1.6)
q.plot(b[k], -2 * im[k] / semiclassical(b[k]), 'o', ms=4.3, color=BLUE, mec='white', mew=0.6, zorder=4)
q.plot(t, 1 + TWO_LOOPS * t, color=ORANGE, lw=1.2, ls=(0, (5, 3)))
q.axhline(1, color=GREY, lw=0.6)
q.set(xlim=(0, .72), ylim=(.4, 1.06), xticks=[0, .2, .4, .6], yticks=[.4, .6, .8, 1])
q.set_xlabel('$G^2/m^4$')
q.set_ylabel(r'$\Gamma/\Gamma_{\rm sc}$')
q.text(.04, .06, '(b)', transform=q.transAxes)
fig.tight_layout(w_pad=1.6)
save(fig)
