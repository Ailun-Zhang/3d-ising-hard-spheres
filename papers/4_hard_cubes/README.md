# Hard cubes and the end of the metastable state in the Ising model

Alan Zhang, 2026 · [PDF](Zhang_hard_cubes_and_the_metastable_state.pdf) (CC BY 4.0) · [doi:10.5281/zenodo.25534805](https://doi.org/10.5281/zenodo.25534805) · [all papers](../../README.md#the-papers)

*A theorem behind [paper 1](../1_ising_from_hard_spheres/README.md): its mechanism in the Ising model at low temperature.*

At low enough temperature the metastable state of the Ising model, defined by a bound on the size of the clusters, is a gas of hard cubes as long as the weight of a cube stays below the critical activity by a fixed factor, and its partition function has zeros close to this activity. A theorem.

```bibtex
@misc{Zhang2026HardCubes,
  author = {Zhang, Alan},
  title  = {Hard cubes and the end of the metastable state in the {Ising} model},
  year   = {2026},
  doi    = {10.5281/zenodo.25534805}
}
```

## Start here

In the root of the repository:

```sh
pip install -r requirements.txt
python calculations/hard_cubes/zeros.py
```

```text
smallest |z_2(h)|/R_2    K = 1       K = 1.5     K = 2       K = 3       hard squares
10 x 10 sites            0.909       1.238       1.301       1.311       1.311
```

The program computes the zeros of the partition function on the square lattice in the complex field $h$, if each cluster of reversed spins has at most four sites. The number is the weight $z_2(h)$ of a square at the zero closest to the critical activity $-R_2$ of hard squares. When the temperature falls, the zeros of the magnet become those of the hard squares.

## From the paper to the proofs

Both theorems and all lemmas are proved in Lean 4 in one file, [LatticeTheorem.lean](../../lean/CriticalDroplets/LatticeTheorem.lean), along the proofs of the paper, from the definition of the Ising model by its spins and without further hypotheses. How to check the proof: [lean/README.md](../../lean/README.md).

| In the paper | Lean theorem |
|---|---|
| Theorem 1(a), gas law | `LatticeTheorem.gas_law_in_field` |
| Theorem 1(b), zeros | `LatticeTheorem.zeros_in_field` |
| Theorem 2(a), isolated spins | `LatticeTheorem.isolated_spins_in_field` |
| Theorem 2(b), clusters of equal size | `LatticeTheorem.fixedVolume_in_field` |
| Theorem 2(c), Eq. (2.8) | `LatticeTheorem.Rfixed_bounds` |
| Eq. (2.4), bounds on $R_\ell$ | `LatticeTheorem.le_Rcube`, `LatticeTheorem.Rcube_le` |
| Secs. 2.1 and 3, Ising model as a gas of clusters | `LatticeTheorem.restricted_from_spins`, `LatticeTheorem.ising_eq_gas` |
| Lemma 3, cubes have the fewest bonds | `LatticeTheorem.boundary_ge` |
| Lemma 4, finite gases at negative activity | `LatticeTheorem.finite_gas` |
| Lemma 5, large systems | `LatticeTheorem.Particles.volume` |
| Lemma 6, critical activity; for cubes | `LatticeTheorem.Particles.critical_activity`; `LatticeTheorem.hard_cubes` |
| Lemma 7, removal of a cluster | `LatticeTheorem.load_lemma` |
| Lemma 8, many zeros | `LatticeTheorem.many_zeros` |

## From the paper to the programs

Run all commands from the root of the repository.

| In the paper | Program | Value to expect | Time |
|---|---|---|---|
| Eq. (2.9), critical activities | [hard_squares.py](../../calculations/hard_cubes/hard_squares.py); `--compute` for all coefficients of the pressure | $R_1=0.119339$, $R_2=0.029375$ | 10 s; 1 min |
| Fig. 1, zeros in the complex field | [fig1_zeros.py](fig1_zeros.py) | `build/papers/4_hard_cubes/fig1_zeros.pdf` | 2 s |
| Eq. (2.10), zero closest to the critical activity | [zeros.py](../../calculations/hard_cubes/zeros.py); `--compute` for all zeros | 0.909, 1.238, 1.301, 1.311; hard squares 1.311, in $16\times16$ sites 1.112 | 15 s; 5 min |
| Restricted partition functions | [restricted_ensemble.py](../../calculations/hard_cubes/restricted_ensemble.py); `8 10` for the larger boxes | integer polynomials in $\mathrm e^{-2h}$ and $\mathrm e^{-4K}$, [stored](../../data/hard_cubes/restricted_partition_functions.json) | 5 s; 5 min |
| Sec. 2.3, temperature and error | [theorem_in_numbers.py](../../calculations/hard_cubes/theorem_in_numbers.py) | $K\ge13.5$, 14.5, 15.3; error of the gas law at most $1.5\mathrm e^{-4K}\lvert V\rvert$ | 5 s |

`python reproduce.py --paper 4` runs these programs and compares the results, in less than a minute.
