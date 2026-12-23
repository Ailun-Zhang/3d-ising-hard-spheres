"""Critical droplets of the Ising class.  The functions need NumPy only; units, ranges, and errors are in their docstrings and in README.md.

    magnetization(t, h), susceptibility(t, h)     equation of state of the three-dimensional Ising class
    decay_rate(h, M0, chi)                        decay rate of the metastable state of a two-dimensional quantum magnet
    hard_spheres.pressure(Y, d=3)                 hard spheres and hard disks at negative activity; critical point hard_spheres.Yc, .pc, .Ap
    droplet.barrier, .weight, .ln_C, .number      one critical droplet

    BETA, GAMMA, DELTA, GAP                       exponents beta, gamma, delta, and Delta = beta delta of the three-dimensional class (conformal bootstrap)

critical_droplets.solver contains the calculation of the equation of state from the critical droplets.  It needs mpmath and SciPy.
"""
from . import droplet, hard_spheres
from .droplet import decay_rate
from .equation_of_state import BETA, DELTA, GAMMA, GAP, magnetization, susceptibility

__version__ = '1.0.0'
__all__ = ['magnetization', 'susceptibility', 'decay_rate', 'hard_spheres', 'droplet', 'BETA', 'GAMMA', 'DELTA', 'GAP']
