# Positivity of the high-field expansion of the Ising model on the Bethe lattice

Alan Zhang, 2026 · [PDF](Zhang_positivity_on_the_Bethe_lattice.pdf) (CC BY 4.0) · [doi:10.5281/zenodo.25534818](https://doi.org/10.5281/zenodo.25534818) · [all papers](../../README.md#the-papers)

*A solvable counterpart to [paper 1](../1_ising_from_hard_spheres/README.md): here the metastable state ends at a real field.*

On the Bethe lattice all coefficients of the high-field expansion are positive at and below the critical temperature, and above it infinitely many are negative.

```bibtex
@misc{Zhang2026BetheLattice,
  author = {Zhang, Alan},
  title  = {Positivity of the high-field expansion of the {Ising} model on the {Bethe} lattice},
  year   = {2026},
  doi    = {10.5281/zenodo.25534818}
}
```

## Start here

In the root of the repository:

```sh
pip install -r requirements.txt
python calculations/bethe_lattice/coefficients.py
```

```text
q = 4     n <= 30: orders with a zero in (0, u_c]: none;  all n - 1 zeros in (u_c, 1): True
```

The coefficient of order $n$ is a polynomial $L_n(u)$ in $u=\mathrm e^{-4K}$ for each coordination number $q$. The program calculates these polynomials with exact arithmetic for seven values of $q$ and counts their zeros. None lies at or below the critical value $u_{\rm c}=[(q-2)/q]^2$, so that no coefficient changes its sign there. The option `--print 4 8` prints $L_1,\dots,L_8$ for $q=4$.

## From the paper to the proofs

The theorem, the lemmas, the proposition, and the corollaries are proved in Lean 4, including the derivation of the coefficients from the recursion relation of the lattice: [BetheLattice.lean](../../lean/CriticalDroplets/BetheLattice.lean) and [BetheLattice2.lean](../../lean/CriticalDroplets/BetheLattice2.lean). How to check the proofs, and what they do not contain: [lean/README.md](../../lean/README.md). The statement of Theorem 1 for real numbers `q` and `u`, where `L q u n` is $L_n(u)$ of Eqs. (2.7), (2.8) and `t0 q u` is $t_0$ of Eq. (2.10):

```lean
theorem theorem_1 (hq : 2 < q) (hu0 : 0 < u) (hu1 : u < 1) :
    (u ≤ ((q - 2) / q) ^ 2 → ∀ n : ℕ, 1 ≤ n →
      0 < L q u n ∧ u ^ (q / 2) * t0 q u ^ (-((n : ℤ) - 1)) ≤ n * L q u n) ∧
    (((q - 2) / q) ^ 2 < u → {n : ℕ | L q u n < 0}.Infinite)
```

| In the paper | Lean theorem |
|---|---|
| Theorem 1 | `Bethe.theorem_1` |
| Sec. 2, solution of the recursion relation and its expansion | `Bethe.exists_recursion_solution`, `Bethe.density_series_recursion` |
| Lemma 2, contour | `Bethe.lemma_2` |
| Lemma 3, integral representation | `Bethe.lemma_3` |
| Lemma 4, one change of sign | `Bethe.lemma_4` |
| Eqs. (4.5), (4.6), first coefficients and their Hankel determinant for every $q$ | `Bethe.first_coefficients`, `Bethe.hankel_two` |
| Proposition 6: the cavity variable is a Stieltjes function, the density is not | `Bethe.proposition_6` |
| Corollary 7, signs of the derivatives of the magnetization; reversal symmetry, Eq. (5.2) | `Bethe.corollary_7`, `Bethe.reversal` |
| Corollary 8, smallest zeros | `Bethe.corollary_8` |

## From the paper to the programs

Run all commands from the root of the repository. The programs are in [calculations/bethe_lattice](../../calculations/bethe_lattice/).

| In the paper | Program | Value to expect | Time |
|---|---|---|---|
| Table 1, polynomials for $q=3$ and 4 | [coefficients.py](../../calculations/bethe_lattice/coefficients.py) | smallest zeros from $6.750u_{\rm c}$ to $1.838u_{\rm c}$ | 3 s |
| Fig. 1, contours and signs | [fig1_contours.py](fig1_contours.py) | `build/papers/5_bethe_lattice/fig1_contours.pdf` | 6 s |
| Sec. 3, every step of the proof in numbers | [proof_steps.py](../../calculations/bethe_lattice/proof_steps.py) | all steps confirmed | 10 s |
| Eq. (4.7), Hankel determinants | [proof_steps.py](../../calculations/bethe_lattice/proof_steps.py) | first one that is not positive at order 4 and 3 for $q=4$, 8 and 5 for $q=6$ | 10 s |
| Sec. 5.4, all $n-1$ zeros in $(u_{\rm c},1)$ | [coefficients.py](../../calculations/bethe_lattice/coefficients.py) | true for $n\le30$ and seven values of $q$ | 3 s |
| Sec. 5.4, square lattice | [square_lattice.py](../../calculations/bethe_lattice/square_lattice.py); `--compute 28` for the polynomials | no zero in $0\lt u\le0.1716$ for $n\le28$; exact [polynomials](../../data/bethe_lattice/square_lattice_polynomials.json) $L_1,\dots,L_{28}$ | 5 s; 20 min |
| Sec. 5.4, simple cubic lattice | [cubic_lattice.py](../../calculations/bethe_lattice/cubic_lattice.py) `FILE` with the table that accompanies [arXiv:2612.31314](https://arxiv.org/abs/2612.31314) | no zero in $0\lt u\le0.41205$ for $n\le34$ | 3 s |

`python reproduce.py --paper 5` runs these programs and compares the results, in less than a minute.
