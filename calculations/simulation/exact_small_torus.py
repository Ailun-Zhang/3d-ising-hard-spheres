"""Test of the simulation program on a torus of 64 sites, where all cumulants are known exactly.

The lattice of bcmc.c is a ring of V sites with neighbors at the distances 1, a, b.  For a = 3, b = 5 the partition function is Z = Tr T^V with a transfer matrix T that
acts on the last b spins (3^5 states).  The cumulants of M, E and N = sum s^2 follow from ln Z(beta, h, D) by central differences.

    python calculations/simulation/exact_small_torus.py                      exact cumulants at five couplings
    python calculations/simulation/exact_small_torus.py build/bcmc           runs the compiled program at the same couplings (1 min) and compares
"""
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent / 'analysis'))
import collect as C

COUPLINGS = [(0.3877, 0.655, 0.0), (0.3877, 0.655, 0.02), (0.30, 0.655, 0.05), (0.42, 0.2, 0.01), (0.25, -0.5, 0.1)]
A, B, SITES = 3, 5, 64
EB, EH, ED = 0.01, 0.003, 0.01      # finite-difference steps in beta, h, D


def logZ(beta, D, h, a, b, V):
    n = 3 ** b
    s = np.array([-1, 0, 1])
    idx = np.arange(n)
    dig = (idx[:, None] // 3 ** np.arange(b)[None, :]) % 3        # digit k = spin at distance k+1
    sp = s[dig]
    loc = sp[:, 0] + sp[:, a - 1] + sp[:, b - 1]
    T = np.zeros((n, n))
    for k, sn in enumerate(s):
        new = (idx * 3) % n + k                                     # shift: new spin becomes digit 0
        T[new, idx] += np.exp(beta * sn * loc - D * sn * sn + h * sn)
    w = np.linalg.eigvals(T)
    lam = np.abs(w).max()
    tr = np.sum((w / lam) ** V)
    return V * np.log(lam) + np.log(tr.real)


def cumulants(beta, D, h, a, b, V):
    """first cumulants per lattice: M, chi, k3(M), E, C=<EE>c, <ME>c, <MME>c, <MEE>c, N2, <M N2>c"""
    f = lambda db=0.0, dh=0.0, dD=0.0: logZ(beta + db, D + dD, h + dh, a, b, V)
    e = 1.0
    c1 = {-2: 1 / 12, -1: -8 / 12, 1: 8 / 12, 2: -1 / 12}
    c2 = {-2: -1 / 12, -1: 16 / 12, 0: -30 / 12, 1: 16 / 12, 2: -1 / 12}
    c3 = {-3: 1 / 8, -2: -1.0, -1: 13 / 8, 1: -13 / 8, 2: 1.0, 3: -1 / 8}
    cache = {}

    def g(i, j, k):
        if (i, j, k) not in cache:
            cache[(i, j, k)] = f(i * EB, j * EH, k * ED)
        return cache[(i, j, k)]
    out = {}
    out['M'] = sum(c * g(0, j, 0) for j, c in c1.items()) / e
    out['MM'] = sum(c * g(0, j, 0) for j, c in c2.items()) / e ** 2
    out['MMM'] = sum(c * g(0, j, 0) for j, c in c3.items()) / e ** 3
    out['E'] = sum(c * g(i, 0, 0) for i, c in c1.items()) / e
    out['EE'] = sum(c * g(i, 0, 0) for i, c in c2.items()) / e ** 2
    out['ME'] = sum(c * d * g(i, j, 0) for i, c in c1.items() for j, d in c1.items()) / e ** 2
    out['MME'] = sum(c * d * g(i, j, 0) for i, c in c1.items() for j, d in c2.items()) / e ** 3
    out['MEE'] = sum(c * d * g(i, j, 0) for i, c in c2.items() for j, d in c1.items()) / e ** 3
    out['N'] = -sum(c * g(0, 0, k) for k, c in c1.items()) / e
    out['MN'] = -sum(c * d * g(0, j, k) for k, c in c1.items() for j, d in c1.items()) / e ** 2
    scale = dict(M=EH, MM=EH**2, MMM=EH**3, E=EB, EE=EB**2, ME=EB*EH, MME=EB*EH**2, MEE=EB**2*EH, N=ED, MN=ED*EH)
    return {k: v / scale[k] for k, v in out.items()}


def simulate(program, beta, D, h, seed, seconds=10):
    """cumulants per lattice and their jackknife errors"""
    with tempfile.TemporaryDirectory() as folder:
        out = str(Path(folder) / 'test')
        subprocess.run([str(Path(program).resolve()), out] + [str(v) for v in (beta, D, h, 4, 2, 5, 1000, 0.25, seconds, 0, seed, 0, 'test', A, B, SITES)], check=True, stderr=subprocess.DEVNULL)
        raw = Path(out + '.bin').read_bytes()
    import json
    head, S = json.loads(raw[:2048].decode()), np.frombuffer(raw[2048:], '<f8').reshape(-1, 36)
    f = lambda s: C.cum_local(s[..., :21], head['M0'], head['E0'], head['N0'], SITES)
    total, blocks = f(S.sum(0)), f(S.sum(0) - S)
    names = dict(M='m', MM='chi', MMM='chi3', E='e', EE='cee', ME='me', MME='mme', MEE='mee', N='n', MN='mn')
    n = len(S)
    return {k: (SITES * total[v], SITES * np.sqrt((n - 1) * blocks[v].var())) for k, v in names.items()}


if __name__ == '__main__':
    pulls = []
    for k, (beta, D, h) in enumerate(COUPLINGS):
        exact = cumulants(beta, D, h, A, B, SITES)
        print('beta = %g, D = %g, h = %g: ' % (beta, D, h) + ', '.join('%s %.6g' % v for v in exact.items()))
        if len(sys.argv) > 1:
            for name, (value, error) in simulate(sys.argv[1], beta, D, h, 1000 + k).items():
                if h or name not in ('M', 'MMM', 'ME', 'MEE', 'MN'):                 # odd cumulants vanish at h = 0
                    pulls.append((value - exact[name]) / error)
    if pulls:
        print('%d cumulants: rms deviation %.2f standard errors, largest %.1f' % (len(pulls), np.sqrt(np.mean(np.square(pulls))), np.abs(pulls).max()))
