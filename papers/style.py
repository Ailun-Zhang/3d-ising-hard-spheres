"""Common style of the figures: American Physical Society two-column layout, widths 8.6 cm (column) and 17.8 cm (page), fonts 7 to 9 pt at printed size.

Every figure program writes build/papers/<paper>/<program>.pdf and .png.
"""
import sys
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from critical_droplets.solver.inputs import DATA, NUMBERS, PAPER, output

CM = 1 / 2.54
COLUMN, PAGE = 8.6 * CM, 17.8 * CM
BLUE, ORANGE, GREEN, PURPLE = '#1f5fa8', '#d9601a', '#1e8a6e', '#7a4fa3'
INK, GREY, LIGHT = '#1a1a1a', '#6b6b6b', '#c9c9c9'
WASH_ORANGE = '#fbe9df'

plt.rcParams.update({
    'font.family': 'serif', 'font.serif': ['STIXGeneral', 'Times New Roman', 'DejaVu Serif'], 'mathtext.fontset': 'stix',
    'font.size': 8, 'axes.labelsize': 8.5, 'xtick.labelsize': 7.5, 'ytick.labelsize': 7.5, 'legend.fontsize': 7.5,
    'axes.linewidth': 0.6, 'lines.linewidth': 1.3, 'lines.solid_capstyle': 'round', 'axes.edgecolor': INK, 'axes.labelcolor': INK, 'xtick.color': INK, 'ytick.color': INK, 'text.color': INK,
    'xtick.major.width': 0.6, 'ytick.major.width': 0.6, 'xtick.minor.width': 0.4, 'ytick.minor.width': 0.4, 'xtick.major.size': 3.0, 'ytick.major.size': 3.0,
    'xtick.minor.size': 1.7, 'ytick.minor.size': 1.7, 'xtick.direction': 'in', 'ytick.direction': 'in', 'xtick.top': True, 'ytick.right': True, 'hatch.linewidth': 0.35, 'pdf.fonttype': 42, 'ps.fonttype': 42,
})


LIGHT_FROM = np.array([-.55, .75, .85]) / np.linalg.norm([-.55, .75, .85])          # direction of the light in the drawings of droplets


def rgb(color):
    return np.array([int(color[i:i + 2], 16) for i in (1, 3, 5)]) / 255.


def ball(size=1.16, n=700, gloss=.22):
    """picture of a blue ball of radius one on the square |x|, |y| < size, lit from the upper left; gloss: brightness of the reflection"""
    h = LIGHT_FROM + [0, 0, 1]
    h = h / np.linalg.norm(h)
    x, y = np.meshgrid(np.linspace(-size, size, n), np.linspace(size, -size, n))
    r2 = np.clip(x**2 + y**2, 0, .995)
    z = np.sqrt(1 - r2)
    d, s = np.clip(x * LIGHT_FROM[0] + y * LIGHT_FROM[1] + z * LIGHT_FROM[2], 0, 1), np.clip(x * h[0] + y * h[1] + z * h[2], 0, 1)**38
    return np.clip(rgb(BLUE) * (.50 + .62 * d)[..., None] + rgb('#c4d9f0') * (.24 * d)[..., None] + (gloss * s)[..., None] + rgb('#fbe3d5') * (.30 * (1 - z)**2.5)[..., None], 0, 1)


def label(ax, text, x=0.012, y=0.965):
    return ax.text(x, y, text, transform=ax.transAxes, va='top', ha='left', fontsize=8.5)


class Box:
    """frame of a text in pixels, also if the text is rotated about its anchor"""

    def __init__(self, text, renderer):
        angle = text.get_rotation() if text.get_rotation_mode() == 'anchor' else 0.
        if angle:
            text.set_rotation(0)
        box = text.get_window_extent(renderer)
        if angle:
            text.set_rotation(angle)
        self.text, self.anchor, self.low, self.high = text.get_text(), text.get_transform().transform(text.get_position()), np.array([box.x0, box.y0]), np.array([box.x1, box.y1])
        c, s = np.cos(np.radians(angle)), np.sin(np.radians(angle))
        self.turn = np.array([[c, -s], [s, c]])
        self.corners = (np.array([(x, y) for x in (box.x0, box.x1) for y in (box.y0, box.y1)]) - self.anchor) @ self.turn.T + self.anchor

    def frame(self, points):
        """pixels -> coordinates in which the text is horizontal"""
        return (points - self.anchor) @ self.turn + self.anchor

    def contains(self, points):
        q, margin = self.frame(points), 0.12 * (self.high[1] - self.low[1])
        return ((q > self.low + margin) & (q < self.high - margin)).all(1).any()

    def apart(self, other):
        q = self.frame(other.corners)
        return ((q.max(0) <= self.low) | (q.min(0) >= self.high)).any()


def on_curves(fig):
    """texts that lie on a line or a marker of their axes, except labels with a background of their own; call it after the figure has been drawn"""
    renderer, found = fig.canvas.get_renderer(), []
    for ax in fig.axes:
        frame, curves = ax.get_window_extent(renderer), []
        for line in ax.lines:
            p = line.get_transform().transform(np.column_stack([np.asarray(line.get_xdata(), float), np.asarray(line.get_ydata(), float)]))
            p = p[np.isfinite(p).all(1)]
            if len(p) > 1 and line.get_linestyle() not in ('None', ' ', ''):       # fill the segments with points
                p = np.vstack([np.linspace(a, b, 2 + int(min(np.hypot(*(b - a)), 4000))) for a, b in zip(p[:-1], p[1:])])
            if line.get_visible() and len(p):
                curves.append(p[(p[:, 0] >= frame.x0) & (p[:, 0] <= frame.x1) & (p[:, 1] >= frame.y0) & (p[:, 1] <= frame.y1)])
        for text in ax.texts:
            if text.get_visible() and text.get_text().strip() and text.get_bbox_patch() is None:
                box = Box(text, renderer)
                if any(box.contains(p) for p in curves if len(p)):
                    found.append(text.get_text())
    return found


def report(fig):
    """texts that lie on a curve, overlap, or leave the figure"""
    fig.canvas.draw()
    boxes = [Box(t, fig.canvas.get_renderer()) for ax in fig.axes for t in ax.texts if t.get_text().strip()]
    problems = [b.text for b in boxes if (b.corners < 0).any() or (b.corners > fig.canvas.get_width_height()).any()]
    problems += [(a.text, b.text) for i, a in enumerate(boxes) for b in boxes[i + 1:] if not (a.apart(b) or b.apart(a))]
    return 'text on curves: %s   overlapping or cut text: %s' % (on_curves(fig), problems)


def save(fig):
    """writes the figure of the running program"""
    program = Path(sys.argv[0]).resolve()
    name = 'papers/%s/%s' % (program.parent.name, program.stem)
    fig.savefig(output(name + '.pdf'))
    fig.savefig(output(name + '.png'), dpi=300)
    print('build/%s.pdf   %s' % (name, report(fig)))
