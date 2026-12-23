# Mesons Set the Distance between Vacuum Bubbles

Alan Zhang, 2026 · [PDF](Zhang_mesons_and_vacuum_bubbles.pdf) (CC BY 4.0) · [doi:10.5281/zenodo.25534764](https://doi.org/10.5281/zenodo.25534764) · [all papers](../../README.md#the-papers)

*What follows from [paper 1](../1_ising_from_hard_spheres/README.md) for the decay of a vacuum.*

In one space dimension the strip of false vacuum between two bubbles is a meson of the true vacuum, and its mass divided by the energy difference of the two vacua is the distance of the bubbles.

```bibtex
@misc{Zhang2026BubblesMesons,
  author = {Zhang, Alan},
  title  = {Mesons Set the Distance between Vacuum Bubbles},
  year   = {2026},
  doi    = {10.5281/zenodo.25534764}
}
```

## Start here

In the root of the repository:

```sh
pip install -r requirements.txt
python calculations/bubbles_and_mesons/spin_chain/distances.py
```

```text
   n                                         1        2        3        4        5
   distance of two bubbles r_n           17.43    23.02    27.26    30.81    33.92
   energy of the meson E_n/eps           17.44    23.01    27.25    30.80    33.92
```

The first line comes from a decaying false vacuum: the exact state of the Ising chain in a transverse and a longitudinal field, in which two bubbles appear at these distances only. The second line comes from the other side of the transition: the energies of the mesons in the true vacuum, divided by the energy difference of the two vacua. Distances are in lattice sites.

For a chain with other fields the option `--chain 0.8 0.05` prints the predicted distances. The two numbers are $g\lt1$ and $h$ in $\mathcal H=-\sum_j(\sigma^x_j\sigma^x_{j+1}+g\sigma^z_j+h\sigma^x_j)$.

## From the paper to the programs

Run all commands from the root of the repository. The programs are in [calculations/bubbles_and_mesons](../../calculations/bubbles_and_mesons/). The figure programs write to `build/papers/3_bubbles_and_mesons/`.

| In the paper | Program | Value to expect | Time |
|---|---|---|---|
| Fig. 1, the strip | [fig1_strip.py](fig1_strip.py) | drawing | 1 s |
| Fig. 2, correlation of two bubbles | [fig2_map.py](fig2_map.py); data: [distances.py](../../calculations/bubbles_and_mesons/spin_chain/distances.py) `--map` | 25 distances agree with $E_n(P)/\varepsilon$ within 0.014 sites | 3 s; 25 s |
| Table I, bubbles | [distances.py](../../calculations/bubbles_and_mesons/spin_chain/distances.py) | $r_n=17.43$, 23.02, 27.26, 30.81, 33.93; a bubble at its birth is 9.3 sites wide | 5 s |
| Table I, mesons | [true_vacuum.py](../../calculations/bubbles_and_mesons/spin_chain/true_vacuum.py); `--run` for the time evolution | $E_n=1.8834$, 2.4848, 2.9419, 3.3257, 3.6625 and $\varepsilon=0.10797(7)$ | 10 s; 1 min |
| ... the state of the chain | [false_vacuum.py](../../calculations/bubbles_and_mesons/spin_chain/false_vacuum.py): complete calculation in a stronger field; `--all`: the states behind Fig. 2 and Table I | $g=0.6$, $h=0.15$: $r_n=10.40$, 13.52, 15.85 against $E_n/\varepsilon=10.35$, 13.51, 15.87 | 20 s; 30 min |
| Fig. 3, magnetization | [fig3_quench.py](fig3_quench.py), [magnetization.py](../../calculations/bubbles_and_mesons/spin_chain/magnetization.py) | at time 20 the exact value exceeds that of independent bubbles by 0.069, of which 0.050 is due to the interaction | 2 s, 20 s |
| Eq. (11), excluded area | [mesons.py](../../calculations/bubbles_and_mesons/field_theory/mesons.py) | 1.2551 and 0.2129 | 1 s |
| Eqs. (1), (12), decay rate of the field theory | [decay_rate.py](../../calculations/bubbles_and_mesons/field_theory/decay_rate.py) | deviation from Eq. (1) below 2.6 % for $\varepsilon\lt m^2$; $\Gamma/\Gamma_1=0.9773$, 0.9749, 0.9918 at $2M_0h/m^2=0.7$, 0.9, 1.2 | 1 s; `--run` 4 min |
| Fig. 4, dense gas at complex $\varepsilon$ | [fig4_gas.py](fig4_gas.py), [gas_of_bubbles.py](../../calculations/bubbles_and_mesons/field_theory/gas_of_bubbles.py) | pressure of one bubble at $65^\circ$: exact 1.460, exclusion by mesons 1.435, size of a bubble 1.154 | 2 s, 2 s |
| Eqs. (13), (14), its critical point | [gap_exponent.py](../../calculations/bubbles_and_mesons/field_theory/gap_exponent.py) | $\Delta=1.874$; for the size of a bubble 1.906 | 1 s |
| Eq. (15), two walls that bind | [bound_pair.py](../../calculations/bubbles_and_mesons/phi4/bound_pair.py), [walls.py](../../calculations/bubbles_and_mesons/phi4/walls.py) | $M_0=1.51m$; first crossing at 0.87 diameters, $\varepsilon L/M_0=1.0006$ | 15 s, 3 s |
| ... two bubbles joined by the bound pair | [two_bubbles.py](../../calculations/bubbles_and_mesons/phi4/two_bubbles.py) | levels at complex $\varepsilon$: distance 0.7 from the gas with the mesons of the $\varphi^4$ theory, 3.1 with those of the Ising theory | 25 s |
| Eq. (16), one pulse | [one_pulse.py](../../calculations/bubbles_and_mesons/spin_chain/one_pulse.py) | $r_1=6.12(13)$, $r_2=7.98(14)$; mesons 6.00, 7.87; random positions 7.59, 8.59 | 2 s |
| Test of the matrix product states | [exact_ring.py](../../calculations/bubbles_and_mesons/spin_chain/exact_ring.py) | ring of 16 spins and infinite chain: equal within $10^{-7}$ | 5 s |

`python reproduce.py --paper 3` runs these programs and compares the results, in about 2 minutes. The stored states, spectra, and correlations are described in [data](../../data/README.md).
