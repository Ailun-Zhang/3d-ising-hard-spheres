"""Space-time picture with classical walls (speed of light 1, lengths in units of m/eps).
(a) two bubbles of the true vacuum appear at rest in the false vacuum; the walls that face each other meet, bounce, and enclose false vacuum again and again.
(b) the same strip inside the true vacuum: a meson, two walls held together by the energy difference of the two vacua."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import *

TRUE, FALSE = '#dce7f4', WASH_ORANGE
distance, start, end = 3.3, -1.0, 5.2                                               # of the two centers; range of time
centers, meeting = (-distance / 2, distance / 2), np.sqrt(distance**2 / 4 - 1)
W, H, gap, wide = 8.6, 5.35, 0.10, 6.02                                             # cm: figure, margins, width of (a)
scale = (end - start) / (H - 2 * gap)                                               # units per cm, the same on both axes


def strip(t):
    """half width of the false vacuum between the walls"""
    k = np.round(t / (2 * meeting))
    return np.clip(distance / 2 - np.sqrt(1 + (t - 2 * meeting * k) ** 2), 0, None)


def arrow(ax, a, b, style, color):
    ax.annotate('', b, a, arrowprops=dict(arrowstyle=style, lw=0.7, color=color, mutation_scale=5, shrinkA=0, shrinkB=0), zorder=6)


fig = plt.figure(figsize=(W * CM, H * CM))
a = fig.add_axes([gap / W, gap / H, wide / W, (H - 2 * gap) / H])
b = fig.add_axes([(gap + wide + 0.16) / W, gap / H, (W - wide - 2 * gap - 0.16) / W, (H - 2 * gap) / H])
for ax, width, color, name in ((a, wide, FALSE, '(a)'), (b, W - wide - 2 * gap - 0.16, TRUE, '(b)')):
    ax.set_xlim(-width * scale / 2, width * scale / 2)
    ax.set_ylim(start, end)
    ax.set_facecolor(color)
    ax.set_xticks([])
    ax.set_yticks([])
    ax.text(-width * scale / 2 + 0.12, end - 0.12, name, fontsize=8.5, ha='left', va='top')
t = np.linspace(0, end, 1600)
outer = -distance / 2 - np.sqrt(1 + t**2)
a.fill_betweenx(t, outer, -outer, color=TRUE, lw=0, zorder=1)
a.fill_betweenx(t, -strip(t), strip(t), color=FALSE, lw=0, zorder=2)
for x in (outer, -outer, strip(t), -strip(t)):
    a.plot(x, t, color=BLUE, zorder=4)
for c in centers:
    a.plot([c - 1, c + 1], [0, 0], color=BLUE, lw=0.9, ls=(0, (2.2, 1.6)), zorder=4)
    a.plot([c], [0], 'o', color=INK, ms=2.6, zorder=6)
    a.plot([c, c], [-0.49, -0.10], color=INK, lw=0.4, zorder=5)
arrow(a, (centers[0], -0.36), (centers[1], -0.36), '<|-|>', INK)
a.text(0, -0.40, '$r$', ha='center', va='top', fontsize=9)
left, right = a.get_xlim()
a.text(left + 0.14, start + 0.08, 'false vacuum', color=ORANGE, ha='left', va='bottom')
a.text(-2.05, 2.62, 'true vacuum', color=BLUE, ha='center', va='center')
arrow(a, (right - 0.22, end - 1.35), (right - 0.22, end - 0.35), '-|>', GREY)
a.text(right - 0.34, end - 0.85, 'time', color=GREY, fontsize=7.5, ha='right', va='center')
t = np.linspace(start, end, 1600)
b.fill_betweenx(t, -strip(t), strip(t), color=FALSE, lw=0, zorder=2)
for sign in (-1, 1):
    b.plot(sign * strip(t), t, color=BLUE, zorder=4)
b.text(0, 2.62, 'meson', color=ORANGE, ha='center', va='center', rotation=90)
save(fig)
