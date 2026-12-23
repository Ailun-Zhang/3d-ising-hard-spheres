"""Picture of the front page: one critical droplet in a magnet; many droplets, a gas of hard spheres; its critical point.  Right: pressure of the droplets of the three-dimensional magnet
(circles) and of hard spheres (line) against the activity, data/yang_lee_edge/pressure_curve.csv.

    python papers/1_ising_from_hard_spheres/guide.py          1 min; writes build/papers/1_ising_from_hard_spheres/guide.png
"""
import sys
from pathlib import Path

import numpy as np
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Polygon

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, DATA, GREEN, INK, LIGHT_FROM, ORANGE, ball, plt, rgb, save
from critical_droplets import hard_spheres

W, H, WASH = 7.0, 2.50, '#fbe3d5'                                                   # inches
BOTTOM, HIGH, WIDE, LEFT = .16, 1.98, 2.06, (.08, 2.68)                             # the two pictures


def spheres(width, height, depth, n, seed, contacts=9):
    """centers of equal spheres of radius 1 that do not overlap; some of them touch"""
    g, c = np.random.default_rng(seed), []
    free = lambda p: all(np.linalg.norm(p - q) >= 2 - 1e-9 for q in c)
    for _ in range(20000):
        if len(c) >= n - contacts:
            break
        p = np.array([g.uniform(-.6, width + .6), g.uniform(-.6, height + .6), -g.uniform(0, depth)])
        if free(p):
            c.append(p)
    for _ in range(20000):
        if len(c) >= n:
            break
        q = c[g.integers(len(c))]
        v = g.normal(size=3) * [1, 1, .5]
        p = q + 2 * v / np.linalg.norm(v)
        if free(p) and -.6 < p[0] < width + .6 and -.6 < p[1] < height + .6 and -depth < p[2] < .5:
            c.append(p)
    return np.array(c)


def render(c, width, height, pixels, sampling=3, fog=5.5):
    """orthographic view of the spheres with soft shadows; distant spheres fade into the medium"""
    nx, ny = int(pixels * width) * sampling, int(pixels * height) * sampling
    X, Y = np.meshgrid((np.arange(nx) + .5) / (pixels * sampling), height - (np.arange(ny) + .5) / (pixels * sampling))
    Z, front = np.full(X.shape, -np.inf), np.full(X.shape, -1)
    for i, q in enumerate(c):
        r2 = (X - q[0])**2 + (Y - q[1])**2
        inside = r2 < 1
        z = np.where(inside, q[2] + np.sqrt(np.where(inside, 1 - r2, 0)), -np.inf)
        nearer = z > Z
        Z[nearer], front[nearer] = z[nearer], i
    seen = front >= 0
    P = np.stack([X[seen], Y[seen], Z[seen]], 1)
    N, half = P - c[front[seen]], LIGHT_FROM + np.array([0, 0, 1.])
    half = half / np.linalg.norm(half)
    ambient, light = np.ones(len(P)), np.ones(len(P))
    for j, q in enumerate(c):
        v = q - P
        d, other = np.linalg.norm(v, axis=1), front[seen] != j
        ambient -= np.where(other & (d < 5), .55 * np.clip((N * v).sum(1) / d, 0, 1) / d**2, 0)
        along = v @ LIGHT_FROM                                                      # shadow of sphere j
        s = np.clip((np.sqrt(np.maximum(d * d - along * along, 0)) - .72) / .55, 0, 1)
        light = np.where(other & (along > 0) & (d < 7), np.minimum(light, .45 + .55 * s * s * (3 - 2 * s)), light)
    ambient, diffuse = np.clip(ambient, .25, 1), np.clip(N @ LIGHT_FROM, 0, 1) * light
    gloss, rim = np.clip(N @ half, 0, 1)**38 * light, (1 - np.clip(N[:, 2], 0, 1))**2.5
    color = rgb(BLUE) * (.50 * ambient + .62 * diffuse)[:, None] + rgb('#c4d9f0') * (.24 * diffuse * ambient)[:, None] + (.30 * gloss)[:, None] + rgb(WASH) * (.34 * rim * ambient)[:, None]
    near = np.exp(np.minimum(P[:, 2] - c[:, 2].max() + 1, 0) / fog)[:, None]
    out = np.ones(X.shape + (3,)) * rgb(WASH)
    out[seen] = np.clip(color, 0, 1) * near + rgb(WASH) * (1 - near)
    return out.reshape(ny // sampling, sampling, nx // sampling, sampling, 3).mean((1, 3)).clip(0, 1)


def picture(left):
    a = fig.add_axes([left / W, BOTTOM / H, WIDE / W, HIGH / H])
    a.set(xlim=(0, WIDE), ylim=(0, HIGH))
    a.axis('off')
    frame = FancyBboxPatch((0, 0), WIDE, HIGH, boxstyle='round,pad=0,rounding_size=0.09', fc=WASH, ec='none', transform=a.transData, clip_on=False)
    a.add_patch(frame)
    return a, frame


fig = plt.figure(figsize=(W, H))
page = fig.add_axes([0, 0, 1, 1])
page.set(xlim=(0, W), ylim=(0, H))
page.axis('off')
# ------------------------------------------------------------------------------------------- one droplet: spins of a magnet whose field has been reversed
a, _ = picture(LEFT[0])
center, R = np.array([WIDE / 2, HIGH / 2]), .60
waves = list(zip(range(2, 11), *np.random.default_rng(12).normal(size=(2, 9))))
radius = lambda angle: R * (1 + sum(.016 / m**.55 * (u * np.cos(m * angle) + v * np.sin(m * angle)) for m, u, v in waves))
angle = np.linspace(0, 2 * np.pi, 400)
wall = Polygon(np.c_[center[0] + radius(angle) * np.cos(angle), center[1] + radius(angle) * np.sin(angle)], closed=True, fc='none', ec='none', zorder=2)
a.add_patch(wall)
image = a.imshow(ball(1.12, 900, gloss=.18), extent=(center[0] - 1.12 * R, center[0] + 1.12 * R, center[1] - 1.12 * R, center[1] + 1.12 * R), zorder=2, interpolation='lanczos')
image.set_clip_path(wall)
a.set(xlim=(0, WIDE), ylim=(0, HIGH))
g, side = np.random.default_rng(4), WIDE / 12
for i in range(12):
    for j in range(11):
        x, y = (i + .5) * side, HIGH / 2 + (j - 5) * side
        dx, dy = x - center[0], y - center[1]
        outside = np.hypot(dx, dy) - radius(np.arctan2(dy, dx))
        if y > HIGH - .06 or y < .06 or abs(outside) < .055:
            continue
        up, tilt = outside > 0, g.normal() * .16
        v = np.array([np.sin(tilt), np.cos(tilt)]) * (1 if up else -1) * .60 * side / 2
        a.add_patch(FancyArrowPatch((x - v[0], y - v[1]), (x + v[0], y + v[1]), arrowstyle='-|>,head_length=2.1,head_width=1.15', lw=.8, color=ORANGE if up else 'white', alpha=.85 if up else .95, shrinkA=0, shrinkB=0, zorder=3))
# ----------------------------------------------------------------------------------------------------------------------------------------- many droplets
b, frame = picture(LEFT[1])
unit = 7.4 / WIDE
b.imshow(render(spheres(7.4, HIGH * unit, 7.0, 36, 33), 7.4, HIGH * unit, 600 / unit), extent=(0, WIDE, 0, HIGH), interpolation='lanczos', zorder=2).set_clip_path(frame)
b.set(xlim=(0, WIDE), ylim=(0, HIGH))
# ------------------------------------------------------------------------------------------------------------------------------------ the critical point
table = np.loadtxt(DATA / 'yang_lee_edge' / 'pressure_curve.csv', delimiter=',', skiprows=1)
_, x, _, magnet, _ = table[table[:, 0] == 3, 1:].T                                  # |Y/Y_c| and |p/p_c|
c, fine = fig.add_axes([5.40 / W, (BOTTOM + .22) / H, 1.50 / W, (HIGH - .22) / H]), np.linspace(0, 1, 400)
c.plot(fine, hard_spheres.pressure(fine * hard_spheres.Yc[3][0], 3) / hard_spheres.pc[3][0], color=ORANGE, lw=2.0, zorder=2)
k = [np.argmin(abs(x - v)) for v in (.1, .2, .3, .4, .5, .6, .7, .8, .9)]
c.plot(x[k], magnet[k], 'o', color=BLUE, mfc='white', ms=5.4, mew=1.4, zorder=4)
c.plot([1], [1], 'o', color=GREEN, ms=9.5, zorder=6, clip_on=False)
c.set(xlim=(0, 1.06), ylim=(0, 1.09), xticks=[], yticks=[])
for name, spine in c.spines.items():
    spine.set_visible(name in ('left', 'bottom'))
    spine.set_linewidth(.9)
c.text(.53, -.045, 'activity', ha='center', va='top', fontsize=9)
c.text(-.045, .54, 'pressure', ha='right', va='center', rotation=90, fontsize=9)
c.text(1.05, .22, 'hard spheres', color=ORANGE, fontsize=9.5, ha='right', va='center')
c.text(.40, .60, 'magnet', color=BLUE, fontsize=9.5, ha='right', va='center')
# ------------------------------------------------------------------------------------------------------------------------------------ headings and arrows
for at, text in ((LEFT[0] + WIDE / 2, 'one droplet'), (LEFT[1] + WIDE / 2, 'a gas of hard spheres'), (6.15, 'its critical point')):
    page.text(at, BOTTOM + HIGH + .09, text, ha='center', va='bottom', fontsize=11.5)
page.text(2.41, BOTTOM + HIGH / 2 - .11, 'complex\nfield', ha='center', va='top', fontsize=8, linespacing=1.0)
for at in (2.41, 4.99):
    page.add_patch(FancyArrowPatch((at - .12, BOTTOM + HIGH / 2), (at + .13, BOTTOM + HIGH / 2), arrowstyle='-|>,head_length=5.5,head_width=3.2', lw=2.2, color=INK, shrinkA=0, shrinkB=0, zorder=9))
save(fig)
