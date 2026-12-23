"""Inputs and printed values, read from data/numbers.toml, and the folders of the repository."""
import math
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA, BUILD = ROOT / 'data', ROOT / 'build'                      # stored results; output of the programs (not part of the repository)

_file = DATA / 'numbers.toml'
if not _file.exists():                                           # package installed with pip: it contains a copy of this file
    _file = Path(__file__).resolve().parents[1] / 'data' / 'numbers.toml'
with open(_file, 'rb') as _f:
    NUMBERS = tomllib.load(_f)
PAPER = NUMBERS['paper']


def barrier(digits=4):
    """a and its error from the two published ratios, rounded as printed: 0.1002(3)"""
    (s, ds), (q, dq) = NUMBERS['barrier']['Sigma_xi2'], NUMBERS['barrier']['chi_ratio']
    a = 4 * math.pi / 3 * s**3 * q**2
    return round(a, digits), round(a * math.hypot(3 * ds / s, 2 * dq / q), digits)


def output(name):
    """path of an output file in build/, folders created"""
    path = BUILD / name
    path.parent.mkdir(parents=True, exist_ok=True)
    return path


def low_priority():
    """let long calculations give way to interactive work (Windows and POSIX)"""
    import os
    if os.name == 'nt':
        import ctypes
        kernel = ctypes.windll.kernel32
        kernel.GetCurrentProcess.restype = ctypes.c_void_p
        kernel.SetPriorityClass.argtypes = (ctypes.c_void_p, ctypes.c_uint)
        kernel.SetPriorityClass(kernel.GetCurrentProcess(), 0x4000)
    else:
        os.nice(10)
