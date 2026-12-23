"""(a) Critical droplets of the stable phase in the metastable phase; a droplet of radius R keeps the centers of the others at the distance d_c.
(b) Plane of the complex field at fixed T < T_c: the long route to the Yang-Lee edge passes the metastable states, the short one does not (directions and further
critical points of the gas: d = 2).
(c) Activity Y of the droplets along the arrow of (b), from the metastable state to the critical point Y_c < 0 of hard spheres; logarithmic distance from the center."""
import sys
from pathlib import Path

import numpy as np
from matplotlib.patches import Circle, Polygon
from scipy.special import lambertw

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, COLUMN, GREEN, GREY, INK, NUMBERS, ORANGE, ball, label, plt, save
from calculations.yang_lee_edge.two_dimensions import points

W, H, G = 8.6, 7.75, 0.10
fig = plt.figure(figsize=(COLUMN, H * CM))


def arrow(ax, p, q, color, size=5, lw=0.7, z=6):
    ax.annotate('', q, p, arrowprops=dict(arrowstyle='-|>', lw=lw, color=color, mutation_scale=size, shrinkA=0, shrinkB=0), zorder=z)


# ---------------------------------------------------------------------------------------------------------------------------------- (a) droplets
high, wide, R = 2.95, W - 2 * G, 0.56
a = fig.add_axes([G / W, 1 - (high + 0.06) / H, wide / W, high / H])
a.set(xlim=(0, wide), ylim=(0, high), xticks=[], yticks=[], facecolor='#fbe3d5')
for i, (x, y) in enumerate(((1.42, 1.42), (3.95, 0.80), (4.93, 1.46), (7.32, 1.44))):
    if i == 0:
        a.add_patch(Circle((x, y), 2 * R, fc='#f6cdb6', ec=ORANGE, lw=0.8, ls=(0, (3, 2)), zorder=1))
    rng, p = np.random.default_rng(11 + i), np.linspace(0, 2 * np.pi, 361)
    r = R + sum(0.016 / m**0.7 * (rng.normal() * np.cos(m * p) + rng.normal() * np.sin(m * p)) for m in range(3, 13))
    wall = Polygon(np.c_[x + r * np.cos(p), y + r * np.sin(p)], closed=True, fc='none', ec='none', zorder=3)
    a.add_patch(wall)
    a.imshow(ball(), extent=(x - 1.16 * R, x + 1.16 * R, y - 1.16 * R, y + 1.16 * R), zorder=3, interpolation='lanczos').set_clip_path(wall)
    a.set(xlim=(0, wide), ylim=(0, high))
    if i < 3:
        a.plot([x], [y], 'o', color='white', ms=1.8, zorder=5)
x, y = 1.42, 1.42
u, v = np.deg2rad(20), np.deg2rad(-50)
arrow(a, (x, y), (x + R * np.cos(u), y + R * np.sin(u)), 'white')
a.text(x - 0.02, y + 0.13, '$R$', color='white', fontsize=8, ha='center', va='bottom', zorder=6)
arrow(a, (x, y), (x + 2 * R * np.cos(v), y + 2 * R * np.sin(v)), ORANGE)
a.text(x + 1.24 * np.cos(v) + 0.08, y + 1.24 * np.sin(v) + 0.02, r'$d_{\rm c}$', color=ORANGE, fontsize=8, va='center', zorder=6)
# -------------------------------------------------------------------------------------------------------------------------------------- (b) field
w = np.array([p[0] for p in points().values()])
h = -0.80 * abs(w[0]) / w                                                           # field at the critical points, h ~ 1/w
high, side = H - high - 0.06 - 0.16 - G, 0.5 * (wide - 0.14)
b = fig.add_axes([G / W, G / H, side / W, high / H])
bottom = -0.62
b.set(xlim=(-1.02, 0.64), ylim=(bottom, bottom + 1.66 / side * high), xticks=[], yticks=[])
b.plot([0, 1], [0, 0], color=BLUE, lw=1.8, zorder=3)
b.plot([-1.02, 0], [0, 0], color=ORANGE, lw=1.6, ls=(0, (3.2, 1.6)), zorder=3)
b.plot([0, 0], [-1, 2], color=GREY, lw=0.5, zorder=1)
b.plot([0], [0], 'o', color=INK, ms=2.4, zorder=6)
e = h[0]
b.plot([e.real, 2 * e.real], [e.imag, 2 * e.imag], color=GREEN, lw=2.4, solid_capstyle='butt', zorder=3)
b.plot([0, e.real], [0, e.imag], color='#8a8a8a', lw=0.7, ls=(0, (1, 2)), zorder=2)
b.plot(h[1:].real, h[1:].imag, 'o', color=GREEN, ms=2.6, zorder=6)
b.plot([e.real], [e.imag], 'o', color=GREEN, ms=5.0, zorder=7)
p = -np.linspace(0.06, np.pi + np.angle(w[0]) - 0.03, 200)
before, beyond = p > -np.pi, np.where(p <= -np.pi)[0][:-3]
b.plot(0.4 * np.cos(p[before]), 0.4 * np.sin(p[before]), color=GREY, lw=0.8, zorder=2)
b.plot(0.4 * np.cos(p[beyond]), 0.4 * np.sin(p[beyond]), color=INK, lw=1.1, zorder=4)
arrow(b, (0.4 * np.cos(p[-7]), 0.4 * np.sin(p[-7])), (0.4 * np.cos(p[-1]), 0.4 * np.sin(p[-1])), INK, 7, 1.0, 4)
p = np.linspace(0.05, np.angle(e) - 0.05, 200)                                      # the short route
b.plot(0.5 * np.cos(p[:-6]), 0.5 * np.sin(p[:-6]), color=BLUE, lw=0.8, zorder=2)
arrow(b, (0.5 * np.cos(p[-12]), 0.5 * np.sin(p[-12])), (0.5 * np.cos(p[-1]), 0.5 * np.sin(p[-1])), BLUE, 6, 0.8, 5)
b.text(-0.99, 0.26, r'$\pi(\Delta-\frac{3}{2})$', fontsize=8, va='center')
b.text(0.60, bottom + 0.05, '$h$', fontsize=9, ha='right', va='bottom')
b.text(0.20, -0.05, 'stable', fontsize=7.5, color=BLUE, ha='center', va='top')
b.text(-0.99, -0.05, 'metastable', fontsize=7.5, color=ORANGE, va='top')
b.text(e.real - 0.09, e.imag + 0.02, 'Yang–Lee\nedge', fontsize=7.5, color=GREEN, ha='right', va='center', linespacing=1.05)
# ----------------------------------------------------------------------------------------------------------------------------------- (c) activity
c = fig.add_axes([(G + side + 0.14) / W, G / H, side / W, high / H])
Yc, center = -NUMBERS['hard_spheres']['Yc_d2'][0], 0.0009
w1 = complex(-lambertw(-1j * np.pi**2 * Yc / 2, -1))                                # (2i/pi^2) w e^(-w) = -Yc
path = abs(w1) * np.exp(1j * np.linspace(0, np.angle(w1), 600))
Y = 2j / np.pi**2 * path * np.exp(-path)
Z = np.log(abs(Y) / center) / np.log(Yc / center) * np.exp(1j * np.angle(Y))
bottom = -1.28
c.set(xlim=(-1.62, 1.0), ylim=(bottom, bottom + 2.62 / side * high), xticks=[], yticks=[])
c.axhline(0, color=GREY, lw=0.5, zorder=1)
c.axvline(0, color=GREY, lw=0.5, zorder=1)
c.plot([-3, -1], [0, 0], color=GREEN, lw=2.4, solid_capstyle='butt', zorder=3)
c.plot(Z.real[:-9], Z.imag[:-9], color=INK, lw=1.0, zorder=4)
arrow(c, (Z.real[-26], Z.imag[-26]), (Z.real[-8], Z.imag[-8]), INK, 7, 1.0, 5)
c.plot([-1], [0], 'o', color=GREEN, ms=5.0, zorder=7)
c.plot([Z[0].real], [Z[0].imag], 'o', color=ORANGE, ms=3.4, zorder=7)
c.text(-1.0, 0.13, r'$Y_{\rm c}$', fontsize=9, color=GREEN, ha='center', va='bottom')
c.text(0.93, bottom + 0.10, '$Y$', fontsize=9, ha='right', va='bottom')
label(a, '(a)')
label(b, '(b)', 0.022, 0.975)
label(c, '(c)', 0.022, 0.975)
save(fig)
