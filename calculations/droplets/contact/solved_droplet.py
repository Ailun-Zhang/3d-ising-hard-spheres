"""Contact distance of two critical droplets with smooth walls in d = 3, from the droplet of phi^4 theory solved at complex field.

    d_c = 2R + ln(12 pi Sigma R) + gamma_E - i pi + delta(R)            (lengths in units of xi)

The first terms follow from the asymptotic attraction of two walls, -12 pi Sigma R e^(-distance).  delta(R) corrects for the finite radius: the tail of the solved
droplet replaces the asymptotic one.  It is fitted by delta = sum_(k<5) c_k R^(-k) for |R| = 4.3 ... 8.6 and arg R = 0.14 ... 0.25, the region of the Yang-Lee
edge.  This law (contact='solved' in critical_droplets/solver/gas.py) shows the size of the effect of the fluctuating walls, which excluded_volume.py includes.

    python calculations/droplets/contact/solved_droplet.py      5 s; output build/contact/solved_droplet.json, compared with data/contact/solved_droplet.json
"""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets.solver.bubble import bubble
from critical_droplets.solver.inputs import DATA, NUMBERS, output

SIGMA = NUMBERS['barrier']['Sigma_xi2'][0]


def asymptotic(R):
    return 2 * R + np.log(12 * np.pi * SIGMA * R) + np.euler_gamma - 1j * np.pi


def fit(terms=5):
    R = np.array([m * np.exp(1j * a) for m in (4.3, 4.7, 5.1, 5.5, 6.0, 6.6, 7.4, 8.6) for a in (.14, .19, .25)])
    delta = np.array([bubble(3, r).contact_distance(SIGMA) for r in R]) - asymptotic(R)
    M = np.array([R**-k for k in range(terms)]).T
    c = np.linalg.lstsq(M, delta, rcond=None)[0]
    return R, delta, c, np.abs(M @ c - delta).max()


if __name__ == '__main__':
    R, delta, c, worst = fit()
    print('%d droplets solved; largest residual of the fit %.4f xi' % (len(R), worst))
    with open(output('contact/solved_droplet.json'), 'w', newline='\n') as f:
        json.dump(dict(Sigma=SIGMA, re=[float(v.real) for v in c], im=[float(v.imag) for v in c], largest_residual=float(worst)), f, indent=1)
    s = json.loads((DATA / 'contact' / 'solved_droplet.json').read_text())
    stored = sum(complex(a, b) * R**-k for k, (a, b) in enumerate(zip(s['re'], s['im'])))
    print('largest difference to the stored fit in this region: %.4f xi' % np.abs(sum(v * R**-k for k, v in enumerate(c)) - stored).max())
    edge = np.sqrt(3 * 13.1 / (4 * np.pi * SIGMA)) * np.exp(1j * np.pi * (NUMBERS['ising3d']['Delta'] - 1.5))
    for name, d in (('asymptotic attraction', asymptotic(edge)), ('solved droplet', bubble(3, edge).contact_distance(SIGMA))):
        V = (d / (2 * edge))**3
        print('(d_c/2R)^3 at the Yang-Lee edge, %-24s %.2f exp(%.2f i)' % (name + ':', abs(V), np.angle(V)))
