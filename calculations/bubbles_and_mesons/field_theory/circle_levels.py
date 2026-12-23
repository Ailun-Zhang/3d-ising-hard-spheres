"""Extrapolation of the levels of the field theory on a circle in the truncation level.  Used by mesons.py and decay_rate.py.

The levels above the cut contribute with powers -7/4 - n of the truncation level in second order, from the product of two spin fields, and with the powers -7/2 - n in the next
order.  A small part alternates in sign from level to level.  The error is the largest change among four choices of the powers.
"""
import numpy as np

VARIANTS = (([1.75, 2.75, 3.75, 4.75, 3.5, 4.5], [5.75, 6.75], 4), ([1.75, 2.75, 3.75, 4.75, 3.5, 4.5], [5.75], 5), ([1.75, 2.75, 3.75, 4.75, 5.75, 3.5], [5.75, 6.75], 4), ([1.75, 2.75, 3.75, 4.75, 3.5, 4.5], [5.75], 6))


def extrapolated(levels, values):
    """value and error at infinite truncation level"""
    levels, values, out = np.asarray(levels, float), np.asarray(values), []
    for powers, alternating, lowest in VARIANTS:
        i = levels >= lowest
        if i.sum() < len(powers) + len(alternating) + 2:
            continue
        x = levels[i] + 0.375
        A = np.column_stack([np.ones(len(x))] + [x**-p for p in powers] + [(-1.0) ** levels[i] * x**-p for p in alternating])
        scale = np.abs(A).max(axis=0)
        out.append(np.linalg.lstsq(A / scale * x[:, None] ** 4, values[i] * x**4, rcond=None)[0][0])
    return out[0], max(abs(y - out[0]) for y in out)
