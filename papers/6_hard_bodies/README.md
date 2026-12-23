# Hard bodies of fluctuating size and shape near their critical point

Alan Zhang, 2026 · [PDF](Zhang_hard_bodies_of_fluctuating_size_and_shape.pdf) (CC BY 4.0) · [doi:10.5281/zenodo.25535526](https://doi.org/10.5281/zenodo.25535526) · [all papers](../../README.md#the-papers)

*A theorem behind [paper 1](../1_ising_from_hard_spheres/README.md): droplets of fluctuating size and shape still have the critical point of hard bodies.*

Hard bodies of fluctuating size and shape, even with complex weights, have the pressure of equal bodies below the critical activity, and near it their partition function has zeros. A theorem for distributions that satisfy four conditions, among them critical droplets in a model of surface and volume.

```bibtex
@misc{Zhang2026HardBodies,
  author = {Zhang, Alan},
  title  = {Hard bodies of fluctuating size and shape near their critical point},
  year   = {2026},
  doi    = {10.5281/zenodo.25535526}
}
```

## Start here

In the root of the repository:

```sh
pip install -r requirements.txt
python calculations/hard_bodies/zeros_of_rods.py
```

```text
sum of the moduli int |f| = 161.2;  critical activity of equal rods -1/e = -0.36788
   zero of equal rods     displacement for fluctuating lengths
         -0.381127         -1.2e-06 -9.2e-08 i
         -0.424502         -4.7e-07 -3.4e-08 i
         -0.511019         +1.1e-06 +8.2e-08 i
```

Rods on a line, whose lengths deviate from one by up to 4.5 %. Their weights oscillate, and the moduli add up to 161 times the modulus of the sum. The zeros of the partition function are those of equal rods nevertheless. In one dimension everything can be calculated exactly.

## From the paper to the proofs

| In the paper | Lean theorem |
|---|---|
| Theorem 1, sizes near the critical one | `Droplets.droplets_gas_law`, `Droplets.droplets_zeros`, `Droplets.droplets_zeros_boxes` |
| Theorem 2, all sizes | `Droplets.all_sizes_gas_law`, `Droplets.pressure_continuation`, `Droplets.all_sizes_zeros` |
| Theorem 3, boxes and ellipsoids | `Droplets.boxes_gas_law`, `Droplets.boxes_zeros`, `Droplets.ellipsoids_gas_law`, `Droplets.ellipsoids_zeros` |
| Theorem 4, bodies with fluctuating labels | `Droplets.general_gas_law`, `Droplets.general_zeros` |
| Lemma 5, equal bodies at negative activity; Eqs. (3.1), (3.2) | `Droplets.refZ_hard_le`, `Droplets.cluster_series` |
| Lemma 6, insertion of overlap factors | `Droplets.insert_le` |
| Proposition 7, one bound for all lists | `Droplets.bnd_all` |
| Lemma 8, bound beyond the radius of convergence | `Droplets.ZZ_upper` |
| Lemma 9, zeros near a singular point | `LatticeTheorem.many_zeros` |
| Lemma 10, linear inequalities | `Droplets.linear_inequalities` |
| Lemma 11, sizes near a saddle point | `Droplets.sizes_near_saddle` |
| Lemma 12, several parameters | `Droplets.several_parameters` |
| Lemma 13, boxes and ellipsoids | `Droplets.box_product`, `Droplets.ell_overlap`, `Droplets.ell_C3` |

All theorems and lemmas are proved in Lean 4 as they are printed, without further premises. The files and the way to check them: [lean/README.md](../../lean/README.md).

## From the paper to the programs

Run all commands from the root of the repository. The programs are in [calculations/hard_bodies](../../calculations/hard_bodies/).

| In the paper | Program | Value to expect | Time |
|---|---|---|---|
| Fig. 1, zeros of rods | [fig1_zeros_of_rods.py](fig1_zeros_of_rods.py), [zeros_of_rods.py](../../calculations/hard_bodies/zeros_of_rods.py) | $\int\lvert f\rvert=161$; the four zeros closest to $Y_{\rm c}$ are displaced by at most $4\times10^{-6}$ | 1 s, 1 s |
| Eq. (6.1), pressure of rods | [pressure_of_rods.py](../../calculations/hard_bodies/pressure_of_rods.py) | error proportional to $\kappa_0\varepsilon$; the branch point lies at a distance $O(1/\lvert w_{\ast}\rvert)$ from $w_{\ast}$ | 10 s |
| Theorem 1 in one dimension, Eq. (2.9) | [rods.py](../../calculations/hard_bodies/rods.py) | the difference of the free energies falls from 0.0037 to 0.0009 between $\lvert w\rvert=50$ and 800, while $\int\lvert f\rvert/\lvert Y\rvert$ grows from 3.3 to 11.7; 3, 6, 12 zeros for the lengths 6, 12, 24 | 15 s |
| Windows of Theorems 1 and 2, after Theorem 4 | [conditions.py](../../calculations/hard_bodies/conditions.py) | $\ln\lvert w\rvert=310$ and 195 for $d=2$, 1440 and 906 for $d=3$ | 10 s |
| Condition (C3), Lemmas 6 and 10 | [conditions.py](../../calculations/hard_bodies/conditions.py) | at most 0.25 of the bound in 3000 random models; remainder at most $0.19\eta$ | 10 s |
| Lemma 11, balls in three dimensions | [three_balls.py](../../calculations/hard_bodies/three_balls.py) | Fourier transform at most $2.1\lvert Y\rvert$; three touching balls at most 1.5, where moduli give up to 922 | 20 s |
| Theorem 3, boxes, Eq. (2.12) | [rectangles.py](../../calculations/hard_bodies/rectangles.py) | integrals over boxes at most $1.3\lvert Y\rvert$; two, three, four rectangles approach unit squares | 40 s |
| Theorem 3, ellipsoids, Eqs. (4.10), (4.11) | [energies.py](../../calculations/hard_bodies/energies.py), [ellipses.py](../../calculations/hard_bodies/ellipses.py); `--all` for narrower distributions | energy and contact to second order; the sum over the shapes of two ellipses stays bounded | 5 s, 40 s; 5 min |

`python reproduce.py --paper 6` runs these programs and compares the results, in about 3 minutes.
