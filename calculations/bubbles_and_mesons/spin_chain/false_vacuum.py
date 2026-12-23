"""Decay of the false vacuum of the Ising chain: amplitudes of one and of two bubbles in the exact state.

The infinite chain starts in its ground state at h = 0, magnetized against the field, which is then switched on.  After the time t the field is set to zero and the transverse field is
lowered slowly.  This removes the fluctuations of the vacuum and leaves the walls, whose free motion during this step is known and is undone in the analysis.  The amplitude of two
bubbles is the overlap of the state with configurations of four walls, for all sizes and distances up to 100 sites.

    python calculations/bubbles_and_mesons/spin_chain/false_vacuum.py              20 s: a stronger field, g = 0.6, h = 0.15, time 16; distances of the bubbles in this state
    python calculations/bubbles_and_mesons/spin_chain/false_vacuum.py --all        30 min: the three states of data/bubbles_and_mesons (g = 0.75, h = 0.06), written to build/bubbles_and_mesons
"""
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.bubbles_and_mesons.spin_chain.chain import State, survival, switched_on, vacuum
from critical_droplets.solver.inputs import DATA, low_priority, output

FOLDER = 'bubbles_and_mesons'
STATES = {'two_bubbles': (0.75, 0.06, 15, 40, 600, 1e-10, 650, 1e-11),              # name: g, h, time of the switching, t, bond dimension and cut during the decay, and afterwards
          'two_bubbles_smaller_bond': (0.75, 0.06, 15, 40, 250, 1e-9, 400, 1e-10),
          'two_bubbles_slower_switching': (0.75, 0.06, 20, 45, 500, 1e-10, 650, 1e-11)}
EXAMPLE = (0.6, 0.15, 7, 16, 200, 1e-10, 250, 1e-11)


def decay(g, h, switching, t, bond, cut, bond_after, cut_after, freeze=12.0):
    """evolves the false vacuum; returns the amplitudes and everything needed for their analysis"""
    start = time.time()
    before = vacuum(g)
    state = State(bond, cut)
    state.B, state.S = [b.copy() for b in before.B], [s.copy() for s in before.S]
    state.evolve(lambda t: g, switched_on(h, switching), t, 0.05)
    decayed, bonds = (survival(before, state), -state.order_parameter()), len(state.S[0])
    state.bond, state.cut = bond_after, cut_after
    fields, dt = state.without_field(g, freeze, 0.1)
    one, two, alone = state.amplitudes()
    print('g = %.2f, h = %.2f, switched on in %g, t = %g:  magnetization %.5f, ln(probability of the false vacuum) per site %.6f, bond dimension %d and %d, lost weight %.0e, %.0f s'
          % (g, h, switching, t, decayed[1], decayed[0], bonds, len(state.S[0]), state.lost, time.time() - start), flush=True)
    return dict(g=g, h=h, switching=switching, time=t, one=one, two=two, fields=fields, dt=dt, vacuum=alone)


def store(path, r):
    """the amplitude of two bubbles is symmetric; 16 bits for its real and imaginary part"""
    i, j = np.triu_indices(r['two'].shape[0])
    half = r['two'].transpose(1, 0, 2)[:, i, j]
    unit = np.abs(np.stack([half.real, half.imag])).max() / 32767
    np.savez_compressed(path, **{k: v for k, v in r.items() if k != 'two'}, two=np.round(np.stack([half.real, half.imag]) / unit).astype(np.int16), unit=unit)


def load(name):
    d = dict(np.load(name if str(name).endswith('.npz') else DATA / FOLDER / (name + '.npz')))
    half = (d['two'][0] + 1j * d['two'][1]) * d['unit']
    n = int(np.sqrt(2 * half.shape[1]))
    i, j = np.triu_indices(n)
    two = np.zeros((n, half.shape[0], n), complex)
    two[i, :, j] = two[j, :, i] = half.T
    return {**{k: (float(v) if v.ndim == 0 else v) for k, v in d.items() if k not in ('two', 'unit')}, 'two': two}


if __name__ == '__main__':
    low_priority()
    from calculations.bubbles_and_mesons.spin_chain.distances import Pair, comparison
    if '--all' in sys.argv:
        for name, parameters in STATES.items():
            state, known = decay(*parameters), load(name)
            store(output('%s/%s.npz' % (FOLDER, name)), state)
            new, old = Pair(state).distances(0.0), Pair(known).distances(0.0)
            print('   amplitude of two bubbles: largest difference to the stored one, relative to its maximum: %.1e;  distances of the bubbles: largest change %.3f sites'
                  % (np.abs(state['two'] - known['two']).max() / np.abs(known['two']).max(), np.abs(new - old).max()), flush=True)
    else:
        state = decay(*EXAMPLE, freeze=10.0)
        store(output('%s/example.npz' % FOLDER), state)
        comparison(Pair(state, smallest=5), number=3)
