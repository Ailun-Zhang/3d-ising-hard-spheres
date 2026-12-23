# The false vacuum of φ³ theory is an equilibrium state

Alan Zhang, 2026 · [PDF](Zhang_false_vacuum_of_phi3_theory.pdf) (CC BY 4.0) · [doi:10.5281/zenodo.25540701](https://doi.org/10.5281/zenodo.25540701) · [all papers](../../README.md#the-papers)

*A theorem behind [paper 1](../1_ising_from_hard_spheres/README.md): that no singularity comes before the edge, which paper 1 assumes, holds in φ³ theory.*

In one and two dimensions the energy of the false vacuum of a cubic potential is the free energy of a magnet at a complex field. By the theorem of Lee and Yang it is analytic at every coupling, and in the plane of the field it has a single cut, the limit of the zeros of the partition function. In two dimensions this gives the decay rate at all couplings.

```bibtex
@misc{Zhang2026FalseVacuum,
  author = {Zhang, Alan},
  title  = {The false vacuum of {$\varphi^3$} theory is an equilibrium state},
  year   = {2026},
  doi    = {10.5281/zenodo.25540701}
}
```

## Start here

In the root of the repository:

```sh
pip install -r requirements.txt
python calculations/false_vacuum/decay_rate.py
```

```text
  b     direction   m R  cutoff/m   energy density e          next level   levels below   difference to the table
  0.1   45.0 deg    9    18        -0.0051540 -0.0001078 i   +0.64 m         0           4e-06
  0.2   45.0 deg    9    18        -0.0109816 -0.0028234 i   +0.77 m         0           1e-06
  0.1   30.0 deg    8    20        -0.0051523 -0.0001021 i   +0.75 m         0           2e-06
  0.2   30.0 deg    8    20        -0.0109817 -0.0028228 i   +0.85 m         0           7e-07
  0.1    0.0 deg    8    20        -0.0051517 -0.0001037 i   +0.84 m         0           5e-07
  0.2    0.0 deg    8    20        -0.0109806 -0.0028220 i   +0.84 m         1           7e-07
...
largest rate: Gamma = 0.0341 G at b = 2 pi/9 = 0.6981
maximum of the calculated values, without the relation: b = 0.698
```

The potential is $\frac12m^2\varphi^2+G\varphi^3$ in two dimensions, with $b=G^2/m^4$. Its false vacuum decays, and the imaginary part of its energy density $e$ gives the rate. The program turns space into the complex plane. In the direction of 45 degrees the false vacuum is the ground state, and its energy density is the same as in real space. The last lines test a prediction: in units of $G$ the rate is largest at $b=2\pi/9$.

## From the paper to the proofs

All numbered theorems are proved in Lean 4. Theorem 5 starts from the facts (i) to (iii) of the text. All others start from the definitions of the spin systems, of the functional integral, and of the cubic oscillator as a differential operator, without further premises. How to check the proofs, and what they do not contain: [lean/README.md](../../lean/README.md).

| In the paper | Lean theorem |
|---|---|
| Theorem 1, the theorem of Lee and Yang for cubic and quartic potentials | `LeeYangCubic.theorem_one`, `LeeYangCubic.theorem_one_zeros` |
| Theorem 2, one dimension | `KernelOp.theorem_two_trace` |
| Eq. (3.9), the partition function is the trace; Eq. (3.7), correlation functions of a long system | `KernelOp.trace_formula`, `KernelOp.long_system` |
| Theorem 3, two dimensions | `ClusterExpansion.theorem_three` |
| Theorem 3(b), the cut is the limit of the zeros on a large torus | `TorusField.zeros_on_torus` |
| Proposition 4, weak coupling; (c) for all sources in one square of side $L/2$ | `ClusterExpansion.weak_coupling_abc`, `ClusterExpansion.sources_decay` |
| Eqs. (4.7), (4.20), (4.21), the direction of real coupling | `FalseVacuum.im_lam_pos`, `FalseVacuum.cut_iff`, `FalseVacuum.ell_two_solutions` |
| Eq. (4.22), weak and strong coupling, and the critical coupling | `FalseVacuum.exists_weak_description`, `FalseVacuum.two_dim_critical_coupling` |
| Theorem 5, direction of the Yang–Lee edge of the Ising class; Theorem 6, what the general facts leave open | `YangLeeEdge.position`, `YangLeeEdge.counter` |

## From the paper to the programs

Run all commands from the root of the repository. The programs are in [calculations/false_vacuum](../../calculations/false_vacuum/).

| In the paper | Program | Value to expect | Time |
|---|---|---|---|
| **One dimension** | | | |
| Eq. (3.4), Yang–Lee edge | [cubic_oscillator.py](../../calculations/false_vacuum/cubic_oscillator.py) | $\lambda_0=-2.6118094$, $\lvert b\rvert=0.0763$ | 30 s |
| Fig. 1, plane of $\lambda$ and zeros | [fig1_plane.py](fig1_plane.py) | zeros of the partition function for 60 lengths, from the same program | 3 s |
| Eq. (3.15), two excited levels meet | [cubic_oscillator.py](../../calculations/false_vacuum/cubic_oscillator.py) | $\lambda=-4.026401\pm1.136769\mathrm i$ | 30 s |
| **Two dimensions** | | | |
| Eqs. (4.20), (4.21) | [cubic_oscillator.py](../../calculations/false_vacuum/cubic_oscillator.py) | $\lvert b\rvert=0.152$, $\ell=-0.0765$ | 30 s |
| Eq. (5.2), semiclassical rate to two loops | [bounce.py](../../calculations/false_vacuum/bounce.py) | 0.86120, 0.12458, $-0.3636$; one dimension $-169/64$ | 10 s |
| Fig. 2, decay rate | [fig2_rate.py](fig2_rate.py), [decay_rate.py](../../calculations/false_vacuum/decay_rate.py); a point again: `--run 0.5`; weak coupling: `--weak 0.05` | [table](../../data/false_vacuum/rate.csv) | 2 s, 40 s; 1 min; 2 min |
| Eq. (5.3), fastest decay | [decay_rate.py](../../calculations/false_vacuum/decay_rate.py) | $0.0341G$ at $2\pi/9$ | 40 s |
| Gap in the direction of the theorem | [decay_rate.py](../../calculations/false_vacuum/decay_rate.py) | $0.63m$ at $b=0.09$ | 40 s |
| Two couplings, one theory, Eq. (4.22) | [decay_rate.py](../../calculations/false_vacuum/decay_rate.py) | rates agree within 0.05 % for $b\le3$ | 40 s |
| Eq. (5.4), Yang–Lee edge, and Borel sum | [edge_2d.py](../../calculations/false_vacuum/edge_2d.py) | $\lambda_0=-0.2699$, $g^2/m^4=10.27$; $\mathrm{Im}\ e=-1.04\times10^{-4}$ and $-2.8\times10^{-3}$ at $b=0.1$ and 0.2 | 1 min |

`python reproduce.py --paper 7` runs these programs and compares the results, in about 2 minutes.
