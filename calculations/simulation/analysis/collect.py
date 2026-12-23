"""Reads the binned simulation data and converts sums of moments into cumulants.

A data file (data/simulation/blocks_*.npz) holds  hdr: one JSON header per run (couplings, lattice, seed, reference values M0, E0, N0);
rec: one row of 36 numbers per block, four blocks per run, the record layout is documented in ../bcmc.c;  idx: run number of each row.
"""
import json
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "data" / "simulation"
FILES = ["blocks_1.npz", "blocks_2.npz", "blocks_3.npz"]


def load(name):
    """name: file in data/simulation, or a path"""
    p = Path(name) if Path(name).is_file() else DATA / name
    z = np.load(p, allow_pickle=False)
    return dict(hdr=[json.loads(str(h)) for h in z["hdr"]], rec=z["rec"], idx=z["idx"], bad=int(z["bad"]))


# ---------------------------------------------------------------- moments -> cumulants
def shift_local(s, a, b, c):
    """raw sums s[..., 0:21] of moments about (M0,E0,N0) -> sums about (M0-a', ...): m -> m+a, e -> e+b, q -> q+c"""
    n, m, e, q, mm, me, ee, mq, eq, qq, mmm, mme, mee, eee, mmq, meq, m4, m3e, m2e2, me3, e4 = [s[..., i] for i in range(21)]
    o = np.empty(s.shape[:-1] + (21,))
    o[..., 0] = n
    o[..., 1] = m + a * n
    o[..., 2] = e + b * n
    o[..., 3] = q + c * n
    o[..., 4] = mm + 2 * a * m + a * a * n
    o[..., 5] = me + a * e + b * m + a * b * n
    o[..., 6] = ee + 2 * b * e + b * b * n
    o[..., 7] = mq + a * q + c * m + a * c * n
    o[..., 8] = eq + b * q + c * e + b * c * n
    o[..., 9] = qq + 2 * c * q + c * c * n
    o[..., 10] = mmm + 3 * a * mm + 3 * a * a * m + a ** 3 * n
    o[..., 11] = mme + 2 * a * me + a * a * e + b * (mm + 2 * a * m + a * a * n)
    o[..., 12] = mee + 2 * b * me + b * b * m + a * (ee + 2 * b * e + b * b * n)
    o[..., 13] = eee + 3 * b * ee + 3 * b * b * e + b ** 3 * n
    o[..., 14] = mmq + 2 * a * mq + a * a * q + c * (mm + 2 * a * m + a * a * n)
    o[..., 15] = meq + a * eq + b * mq + c * me + a * b * q + a * c * e + b * c * m + a * b * c * n
    o[..., 16] = m4 + 4 * a * mmm + 6 * a * a * mm + 4 * a ** 3 * m + a ** 4 * n
    o[..., 17] = m3e + 3 * a * mme + 3 * a * a * me + a ** 3 * e + b * o[..., 10]
    o[..., 18] = (m2e2 + 2 * a * mee + a * a * ee) + 2 * b * (mme + 2 * a * me + a * a * e) + b * b * o[..., 4]
    o[..., 19] = (me3 + a * eee) + 3 * b * (mee + a * ee) + 3 * b * b * (me + a * e) + b ** 3 * o[..., 1]
    o[..., 20] = e4 + 4 * b * eee + 6 * b * b * ee + 4 * b ** 3 * e + b ** 4 * n
    return o


def shift_sw(s, a):
    """raw sums [n_sw, k, k2, k3, k4, K2, K2k, K2k2, K2K2, K3, K3k, K4] with k -> k + a"""
    n, k, k2, k3, k4, K2, K2k, K2k2, K2K2, K3, K3k, K4 = [s[..., i] for i in range(12)]
    o = np.empty(s.shape[:-1] + (12,))
    o[..., 0] = n
    o[..., 1] = k + a * n
    o[..., 2] = k2 + 2 * a * k + a * a * n
    o[..., 3] = k3 + 3 * a * k2 + 3 * a * a * k + a ** 3 * n
    o[..., 4] = k4 + 4 * a * k3 + 6 * a * a * k2 + 4 * a ** 3 * k + a ** 4 * n
    o[..., 5] = K2
    o[..., 6] = K2k + a * K2
    o[..., 7] = K2k2 + 2 * a * K2k + a * a * K2
    o[..., 8] = K2K2
    o[..., 9] = K3
    o[..., 10] = K3k + a * K3
    o[..., 11] = K4
    return o


def cum_local(s, M0, E0, N0, V):
    """intensive cumulants from sums (last axis 21): m, chi, chi3, chi4, e, C, me, mme, mee, n, mn, ..."""
    n = s[..., 0]
    m, e, q, mm, me, ee, mq, eq, qq, mmm, mme, mee, eee, mmq, meq, m4 = [s[..., i] / n for i in range(1, 17)]
    r = {}
    r["m"] = (m + M0) / V
    r["e"] = (e + E0) / V
    r["n"] = (q + N0) / V
    r["chi"] = (mm - m * m) / V
    r["cee"] = (ee - e * e) / V
    r["me"] = (me - m * e) / V
    r["mn"] = (mq - m * q) / V
    r["en"] = (eq - e * q) / V
    r["chi3"] = (mmm - 3 * m * mm + 2 * m ** 3) / V
    r["mme"] = (mme - 2 * m * me - e * mm + 2 * m * m * e) / V
    r["mee"] = (mee - 2 * e * me - m * ee + 2 * e * e * m) / V
    r["mmn"] = (mmq - 2 * m * mq - q * mm + 2 * m * m * q) / V
    r["men"] = (meq - m * eq - e * mq - q * me + 2 * m * e * q) / V
    r["chi4"] = (m4 - 4 * m * mmm - 3 * mm * mm + 12 * m * m * mm - 6 * m ** 4) / V
    return r


def cum_sw(s, M0, V):
    n = s[..., 0]
    k, k2, k3, k4, K2, K2k, K2k2, K2K2, K3, K3k, K4 = [s[..., i] / n for i in range(1, 12)]
    m1 = k
    m2 = K2 + k2
    m3 = K3 + 3 * K2k + k3
    m4 = K4 + 4 * K3k + 3 * K2K2 + 6 * K2k2 + k4
    r = {}
    r["m"] = (m1 + M0) / V
    r["chi"] = (m2 - m1 * m1) / V
    r["chi3"] = (m3 - 3 * m1 * m2 + 2 * m1 ** 3) / V
    r["chi4"] = (m4 - 4 * m1 * m3 - 3 * m2 * m2 + 12 * m1 * m1 * m2 - 6 * m1 ** 4) / V
    return r
