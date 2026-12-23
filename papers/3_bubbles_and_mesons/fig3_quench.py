"""Magnetization of the Ising chain (g = 0.75) after the field h = 0.06 is switched on suddenly.
Solid: exact (data/bubbles_and_mesons/sudden_field.csv).  Dashed: independent bubbles.  Circles: gas of bubbles with the correlation of the mesons (gas_with_mesons.csv).
Program: calculations/bubbles_and_mesons/spin_chain/magnetization.py."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import *
from calculations.bubbles_and_mesons.spin_chain.magnetization import EPS0, FOLDER, Bubble

exact, gas = (np.loadtxt(FOLDER / name, delimiter=',', skiprows=1) for name in ('sudden_field.csv', 'gas_with_mesons.csv'))
time, bubbles = np.linspace(0, 30, 121), Bubble(EPS0)
fig = plt.figure(figsize=(COLUMN, 4.15 * CM))
a = fig.add_axes([0.125, 0.22, 0.855, 0.76])
a.plot(time, [bubbles.magnetization(t) for t in time], color=GREY, lw=1.2, ls=(0, (4, 1.8)), zorder=1)
a.plot(exact[:, 0], exact[:, 1], color=INK, lw=1.5, zorder=2)
a.plot(gas[:, 0], gas[:, 1], 'o', color=BLUE, mfc='white', ms=4.8, mew=1.2, zorder=3)
a.text(23.5, 0.60, 'exact', ha='left', va='bottom', fontsize=8)
a.text(15.6, 0.50, 'independent\nbubbles', ha='right', va='center', fontsize=8, color=GREY, linespacing=1.1)
a.text(11.0, 0.815, 'bubbles and mesons', ha='left', va='bottom', fontsize=8, color=BLUE)
a.set_xlim(0, 30)
a.set_ylim(0.2, 0.95)
a.set_xticks([0, 10, 20, 30])
a.set_yticks([0.2, 0.4, 0.6, 0.8])
a.set_xlabel('time', labelpad=2)
a.set_ylabel('magnetization', labelpad=3)
save(fig)
