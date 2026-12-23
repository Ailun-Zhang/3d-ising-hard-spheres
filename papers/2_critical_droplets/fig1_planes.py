"""Path from the stable states through the metastable direction to the Yang-Lee edge: (a) plane of z = t h^(-1/Delta), (b) plane of theta, t = c rho (1 - theta^2),
h = rho^Delta theta; exponents of the three-dimensional Ising class."""
import sys
from pathlib import Path

import numpy as np
from matplotlib.patches import Wedge
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, GREEN, INK, LIGHT, NUMBERS, ORANGE, PAGE, PAPER, label, plt, save

Delta, z_edge = NUMBERS['ising3d']['Delta'], PAPER['ratios']['z_edge'][0]
theta_c, mu = (2 * Delta - 1)**-0.5, 1 / (2 * Delta)
c = z_edge * mu**mu * (1 - mu)**(1 - mu)
edge, meta = np.pi / (2 * Delta), np.pi - np.pi / Delta                             # directions of the edge and of the metastable states
z_of = lambda th: c * (1 - th**2) * np.exp(-np.log(th) / Delta)


def theta_of(z, th):
    for _ in range(60):
        th -= (z_of(th) - z) / ((z_of(th + 1e-6) - z_of(th - 1e-6)) / 2e-6)
    return th


def arrow(ax, p, q, color, size=8, lw=1.1, z=6):
    ax.annotate('', (q.real, q.imag), (p.real, p.imag), arrowprops=dict(arrowstyle='-|>', lw=lw, color=color, mutation_scale=size, shrinkA=0, shrinkB=0), zorder=z)


H, wide, high = 5.9, 17.8 * 0.44, 5.9 * 0.855
fig = plt.figure(figsize=(PAGE, H * CM))
a, b = fig.add_axes([0.045, 0.125, 0.44, 0.855]), fig.add_axes([0.552, 0.125, 0.44, 0.855])
far, turn = 9., lambda t: np.exp(1j * t)
line = lambda ax, p, q, **k: ax.plot([p.real, q.real], [p.imag, q.imag], **k)
for s in (0, 180):
    a.add_patch(Wedge((0, 0), far, s - np.degrees(edge), s + np.degrees(edge), fc='#f1f1f1', ec='none', zorder=0))
line(a, -far + 0j, 0j, color=BLUE, lw=1.9, zorder=3)
line(a, 0j, far + 0j, color=INK, lw=1.0, zorder=3)
for s in (1, -1):
    line(a, 0j, far * turn(s * meta), color=ORANGE, ls=(0, (3.4, 2)), zorder=3)
    line(a, z_edge * turn(s * edge), far * turn(s * edge), color=GREEN, lw=2.4, zorder=4)
    a.plot(z_edge * np.cos(edge), s * z_edge * np.sin(edge), 'o', color=GREEN, ms=5.4, mec='white', mew=0.6, zorder=8)
p = np.linspace(-np.pi, -edge - 0.055, 300)
a.plot(z_edge * np.cos(p), z_edge * np.sin(p), color=INK, lw=1.1, zorder=5)
arrow(a, z_edge * turn(-edge - 0.075), z_edge * turn(-edge - 0.030), INK)
a.plot([-z_edge], [0], 'o', color=BLUE, ms=3.6, zorder=8)
a.text(-4.55, 0.13, 'ordered', color=BLUE, fontsize=8, va='bottom')
a.text(4.45, 0.13, 'disordered', fontsize=8, ha='right', va='bottom')
a.text(0.62, 2.42, 'metastable', color=ORANGE, fontsize=8, ha='right', va='center')
a.text(1.62, 2.02, 'Yang–Lee edge', color=GREEN, fontsize=8, va='center')
a.set(xlim=(-4.75, 4.75), ylim=(-4.75 * high / wide, 4.75 * high / wide), xticks=[-4, -2, 0, 2, 4], yticks=[-2, 0, 2])
a.set_xlabel(r'$\mathrm{Re}\,z$', labelpad=1)
a.set_ylabel(r'$\mathrm{Im}\,z$', labelpad=0)
b.plot([1, 9], [0, 0], color=BLUE, lw=1.9, zorder=3)
b.plot([0, 1], [0, 0], color=INK, lw=1.0, zorder=3)
b.plot([0, 0], [-theta_c, theta_c], color=LIGHT, lw=0.6, zorder=1)
for s in (1, -1):
    b.plot([0, 0], [s * theta_c, s * 9], color=GREEN, lw=2.4, zorder=4)
    b.plot([0], [s * theta_c], 'o', color=GREEN, ms=5.4, mec='white', mew=0.6, zorder=8, clip_on=False)
th, M = 1.0 + 1e-4j, []
for r in np.logspace(-3, 1.3, 260):                                                 # metastable states
    th = theta_of(r * turn(-meta), th)
    M.append(th)
for s in (1, -1):
    b.plot(np.r_[1, np.real(M)], s * np.r_[0, np.imag(M)], color=ORANGE, ls=(0, (3.4, 2)), zorder=3)
start = brentq(lambda x: c * (1 - x * x) * x**(-1 / Delta) + z_edge, 1, 9)
th, Q = start + 0j, [start + 0j]
for q in np.linspace(-np.pi, -edge - 0.004, 500)[1:]:                               # the arc of (a)
    th = theta_of(z_edge * turn(q), th)
    Q.append(th)
Q = np.array(Q)
k = int(np.argmax(np.abs(Q - 1j * theta_c) < 0.085))
b.plot(Q.real[:k], Q.imag[:k], color=INK, lw=1.1, zorder=5)
arrow(b, Q[k - 6], Q[k], INK)
b.plot([start], [0], 'o', color=BLUE, ms=3.6, zorder=8)
b.plot([1], [0], '|', color=INK, ms=6, mew=0.8, zorder=6)
b.plot([0], [0], 'o', color=INK, ms=2.6, zorder=6)
arrow(b, -0.06 + 0.80j, -0.06 + 1.06j, GREEN, 6, 0.8, 7)
b.text(0.055, -0.06, '$h=0$', fontsize=8, va='top')
b.text(1.04, -0.06, '$t=0$', fontsize=8, va='top')
b.text(-0.06, theta_c, r'$\mathrm{i}\theta_{\rm c}$', fontsize=8.5, color=GREEN, ha='right', va='center')
b.text(-0.06, -theta_c, r'$-\mathrm{i}\theta_{\rm c}$', fontsize=8.5, color=GREEN, ha='right', va='center')
b.text(-0.10, 0.93, r'$\vartheta$', fontsize=9, color=GREEN, ha='right', va='center')
b.set(xlim=(-0.47, 2.95), ylim=(-1.71 * high / wide, 1.71 * high / wide), xticks=[0, 1, 2], yticks=[-1, 0, 1])
b.set_xlabel(r'$\mathrm{Re}\,\theta$', labelpad=1)
b.set_ylabel(r'$\mathrm{Im}\,\theta$', labelpad=0)
label(a, '(a)', 0.012, 0.975)
label(b, '(b)', 0.945, 0.975)
save(fig)
