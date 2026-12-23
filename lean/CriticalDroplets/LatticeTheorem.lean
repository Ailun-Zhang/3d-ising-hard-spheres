import Mathlib

set_option linter.unusedSectionVars false

/-!
# The Ising model with clusters of bounded size: hard cubes and the end of the metastable state

The Ising model on `Z^d` with coupling `K` and complex field `h`, in a finite set `V` with all spins up
outside. A configuration is the set `A` of the reversed spins. Its weight, relative to the configuration
with all spins up, is `exp (-2K |∂A| - 2h |A|)`, where `|∂A|` is the number of nearest-neighbour bonds with one
end in `A`. The clusters of the configuration are the connected components of `A`. For `Re h < 0` the state
with most spins up is metastable. It is described by the ensemble in which no cluster has more than a
given number of sites, here `l^d`. Among these clusters the cube of side `l` has the fewest boundary bonds
per site. Its weight is

  `z_l(h) = exp (-4dK l^(d-1) - 2h l^d)`.

At low temperature the free energy of this ensemble is that of a gas of hard cubes with the activity
`z_l(h)`, and it ends as an analytic function where the gas of cubes becomes critical, at `z_l(h) = -R_l`.
This file contains a complete proof. **Nothing is assumed** apart from the ranges of the parameters.

## The theorems

`R_l` and `p_l` are the critical activity and the pressure of the gas of hard `l`-cubes, no two of which
overlap or contain neighbouring sites; `Ξ_V^{≤ n}` and `Ξ_V^{= n}` are the partition functions in which every
cluster has at most, or exactly, `n` sites.

**Theorem 1.** Let `d ≥ 1`, `l ≥ 1`, `0 < ρ < R_l` and `δ > 0`. For all `K ≥ K₀`, with `ε = C e^(-4K/l)`:

* (a) `gas_law_in_field`. If `|z_l(h)| ≤ ρ`, then `Ξ_V^{≤ l^d}(h) ≠ 0` and
  `|ln Ξ_V^{≤ l^d}(h) - ln Ξ_V^cubes(z_l(h))| ≤ ε |V|` for every finite `V`. The free energies per site for the
  maximal sizes `l^d` and `l^d - 1` exist and are analytic; `|F(h) + p_l(z_l(h))| ≤ ε` and `|F'(h)| ≤ ε`.
* (b) `zeros_in_field`. For every solution `h₁` of `z_l(h) = -R_l` and every large cubic box `V`, `Ξ_V^{≤ l^d}` has
  more than `κ₀ |V|` zeros with `|h - h₁| < δ`. Neither `κ₀` nor the size of the box depends on `K`.

**Theorem 2.** For every `K`:

* (a) `isolated_spins_in_field`. `Ξ_V^{≤ 1}(h) = Ξ_V^cubes(z₁(h))`: isolated reversed spins are exactly the lattice
  gas with nearest-neighbour exclusion, with the consequences of Theorem 1 at every temperature.
* (b) `fixedVolume_in_field`. For every `n ≥ 1` there is `𝓡_n(K) > 0` such that `Ξ_V^{= n}(h) ≠ 0` for every finite
  `V` if `|e^(-2hn)| < 𝓡_n(K)`; the free energy per site is analytic there and singular at every point with
  `e^(-2hn) = -𝓡_n(K)`, near which `Ξ_V^{= n}` has more than `κ₀ |V|` zeros. Here `κ₀` depends on `K`.
* (c) `Rfixed_bounds`. `R_l - N e^(-4K/l^(d+1)) ≤ e^(-4dK l^(d-1)) 𝓡_{l^d}(K) ≤ R_l`.

In Theorem 1 the numbers `l`, `ρ` and `δ` are fixed first, and `K₀` depends on them.

## The lemmas

* `boundary_ge`: `|∂A| ≥ 2d |A|^((d-1)/d)` for every finite nonempty `A ⊂ Z^d`, with equality only for the translates of cubes.
* `finite_gas`: hard-core gases with finitely many particles. If `Ξ_{S'}(-r) > 0` for all `S' ⊆ S`, there are no zeros for `|w| ≤ r`, ratios of partition
  functions are controlled by those at `-r`, and the expansion of `ln Ξ_S(w)` in all activities converges absolutely. Its coefficients have the signs
  `(-1)^(|m|-1)`, and `∑ |c_m| r^m = -ln Ξ_S(-r)`.
* `Particles.volume`: if `-ln Ξ_V(-r) ≤ c |V|` for all cubic boxes, the limit of `|V|⁻¹ ln Ξ_V(w)` exists uniformly for `|w| ≤ r`. It is the sum of
  `c_m w^m` over the collections `m` whose first site is the origin.
* `Particles.critical_activity`: for a set of particles with invariant weights, the threshold of positivity `R`, its bounds, the pressure for `|y| < R`, and its
  singular point `y = -R`. `Shapes.critical_activity` is the same for all translates of finitely many given shapes.
* `load_lemma`: a cluster that is not a cube can be replaced by cubes at its sites, each with the activity per site of the cluster. The other clusters
  do no harm as long as the load of every site, the activity of the cube plus the sum of these activities, stays below `R_l`.
* `many_zeros`: an analytic function that is close to `e^(-Ω g)` near `v₀`, not too large, and without zeros for `Re v ≥ v₀/4`, has more than `ε Ω / 3` zeros
  near a singular point `v = 0` of `g`. Otherwise one could divide out the zeros and continue `g` beyond this point.

## Further results

Sections 1 to 15 work with `t = e^(-2h)` and `u = e^(-2K)`, in which the partition functions are polynomials.

* `restricted_from_spins`: `Ξ_V^{≤ n}` and `Ξ_V^{= n}` are the sums of the Boltzmann factors of the spins over
  the configurations with a restriction on the clusters, divided by the factor of all spins up.
* `ising_eq_gas`: the Ising model, defined by its spins, is a gas of clusters. `isoperimetry`: the cube has
  the fewest boundary bonds per site among the sets with at most `l^d` sites, and only the cube.
* `gas_law`, `restricted_gas_law`, `restricted_free_energy`: Theorem 1 (a) with explicit constants, and with the error `C e^(-2Kγ)` for any lower bound
  `γ` of `|∂A| - 2d |A| / l` over the other clusters (`IsGap`; `γ = 2/l` is always admissible, `isGap_two`).
  `restricted_difference`: the clusters with `l^d` sites multiply the partition function by that of the cubes.
* `restricted_zeros_total`: more than `l^d κ |V|` zeros near the `l^d` solutions together. `critical_field_iff`,
  `card_solutions`: where the solutions lie, and that there are `l^d` of them.
* `hard_cubes`, `le_Rcube`, `Rcube_le`: the gas of hard cubes, with `1/(e (2l+1)^d) ≤ R_l ≤ 1/l^d`.
  `fixedVolume_pressure`, `tendsto_Rvolume`, `Rfixed_le_shapes`: the gas of clusters of fixed volume.
* `LatticeGas.pressure_series`, `LatticeGas.singular`, `LatticeGas.zeros`: the same for any translation-invariant
  gas of hard bodies with finitely many shapes.
* `pringsheim`, `caratheodory`: Pringsheim's theorem, and Carathéodory's inequality for Taylor coefficients.
* `Rcube_one_dim`: a check on a known answer, `R_l = l^l / (l+1)^(l+1)` in one dimension.

## Dictionary

| here | meaning |
|---|---|
| `Site d`, `Adj`, `bdry A` | `Z^d`, nearest neighbours, `|∂A|` |
| `Conn A`, `clusters A` | `A` is connected (and nonempty), the connected components of `A` |
| `inc A B` | `A` and `B` overlap or contain neighbouring sites |
| `Xi inc w L` | partition function of the hard-core gas of the polymers in `L` with the activities `w` |
| `Pos inc r L` | `L` is positive at `r`: `Ξ_{L'}(-r) > 0` for all `L' ⊆ L` |
| `logCoeff inc S m`, `mon w m`, `lnXi inc S w` | the coefficient `c_m`, the monomial `w^m`, `ln Ξ_S(w)` by its expansion |
| `firstSite A`, `𝒢.toGas.M0`, `𝒢.toGas.coef m` | the first site in lexicographic order, the collections with the first site `0`, their coefficients `c_m` |
| `ising V K h` | partition function of the Ising model, plus spins outside `V` |
| `weight K h A`, `XiLe V n K h`, `XiEq V n K h` | `exp (-2K |∂A| - 2h |A|)`, `Ξ_V^{≤ n}(h)`, `Ξ_V^{= n}(h)` |
| `cubeWeight d l K h` | `z_l(h)` |
| `cube l x`, `hardCubes l V z` | the cube `x + {0,…,l-1}^d`, `Ξ_V^cubes(z)` |
| `Rcube d l`, `(cubeGas d hl).pressure` | `R_l`, `p_l` |
| `𝒢.R lam`, `𝒢.pressure lam` | critical activity and pressure of the particles `𝒢` with the weights `lam` |
| `clusterLoad l r x` | the load of the site `x` |
| `Rfixed d n K` | `𝓡_n(K)` |
| `boxSites d n`, `cubicBox a n` | the boxes `{0,…,n-1}^d` and `a + {0,…,n-1}^d` |
| `IsLogBranch U f L` | `L` is the branch of `ln f` on `U` that vanishes for `Re h → ∞` |
| `IsFreeEnergyPerSite d Ξ U F` | `F = -lim ln Ξ_V / |V|` along the boxes, uniformly on `U` |
| `MoreZerosThan f U N`, `ManyZeros f W U N` | `f` has more than `N` zeros in `U`, with multiplicity (`f` entire, `f` analytic in `W ⊇ U`) |
| `SingularPoint p U y` | `p`, given on `U`, has no analytic continuation to a neighbourhood of `y` |
| `ensemble V p t u`, `restricted V X t u`, `zCube d l t u` | the partition functions and `z_l` in terms of `t`, `u` |
| `LatticeGas`, `G.R`, `G.pressure` | gas of hard bodies, its threshold and its pressure |
-/

open Finset
open Filter Topology

namespace LatticeTheorem

/-! ## 1. Hard-core gases

Polymers are the elements of a type `P` with a relation `inc` ("incompatible"), reflexive and
symmetric. -/

section Polymer

variable {P : Type*} (inc : P → P → Prop)

/-- A family of pairwise compatible polymers. -/
def Compat (S : Finset P) : Prop := ∀ g ∈ S, ∀ h ∈ S, g ≠ h → ¬ inc g h

open Classical in
/-- **Partition function of a hard-core gas**: the sum over the families of pairwise compatible
polymers in the finite set `L` of the product of their activities `w`. -/
noncomputable def Xi {R : Type*} [CommSemiring R] (w : P → R) (L : Finset P) : R :=
  ∑ S ∈ L.powerset with Compat inc S, ∏ g ∈ S, w g

open Classical in
/-- The polymers of `L` that are compatible with `g`. -/
noncomputable def far (g : P) (L : Finset P) : Finset P := L.filter fun h => ¬ inc g h

variable {inc}

lemma mem_far {g h : P} {L : Finset P} : h ∈ far inc g L ↔ h ∈ L ∧ ¬ inc g h := by
  simp [far]

lemma far_subset (g : P) (L : Finset P) : far inc g L ⊆ L := by
  intro h hh; exact (mem_far.1 hh).1

lemma far_mono (g : P) {L L' : Finset P} (h : L ⊆ L') : far inc g L ⊆ far inc g L' := by
  intro x hx; rw [mem_far] at hx ⊢; exact ⟨h hx.1, hx.2⟩

lemma Xi_empty {R : Type*} [CommSemiring R] (w : P → R) : Xi inc w ∅ = 1 := by
  classical
  rw [Xi, Finset.powerset_empty, Finset.filter_singleton]
  have h : Compat inc (∅ : Finset P) := by intro g hg; simp at hg
  simp [h]

lemma Xi_congr {R : Type*} [CommSemiring R] {w w' : P → R} {L : Finset P} (h : ∀ g ∈ L, w g = w' g) :
    Xi inc w L = Xi inc w' L := by
  classical
  refine Finset.sum_congr rfl fun S hS => Finset.prod_congr rfl fun g hg => ?_
  exact h g ((Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1) hg)

lemma map_Xi {R R' : Type*} [CommSemiring R] [CommSemiring R'] (f : R →+* R') (w : P → R)
    (L : Finset P) : f (Xi inc w L) = Xi inc (fun g => f (w g)) L := by
  rw [Xi, Xi, map_sum]
  exact Finset.sum_congr rfl fun S _ => map_prod f _ _

variable (hrefl : ∀ g, inc g g) (hsymm : ∀ g h, inc g h → inc h g)
include hrefl hsymm

/-- **The recursion** (F): a polymer `g` is either absent, or present and then all polymers
incompatible with it are absent. -/
lemma Xi_insert {R : Type*} [CommSemiring R] [DecidableEq P] (w : P → R) {g : P} {L : Finset P} (hg : g ∉ L) :
    Xi inc w (insert g L) = Xi inc w L + w g * Xi inc w (far inc g L) := by
  classical
  simp only [Xi, Finset.sum_filter]
  rw [Finset.sum_powerset_insert hg]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.powerset_mono.2 (far_subset (inc := inc) g L))]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hSL := Finset.mem_powerset.1 hS
    have hgS : g ∉ S := fun h => hg (far_subset g L (hSL h))
    have h1 : Compat inc (insert g S) ↔ Compat inc S := by
      constructor
      · exact fun h a ha b hb hab => h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
      · intro h a ha b hb hab
        rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · exact (mem_far.1 (hSL hb')).2
        · exact fun hi => (mem_far.1 (hSL ha')).2 (hsymm _ _ hi)
        · exact h a ha' b hb' hab
    by_cases hc : Compat inc S
    · rw [ite_eq_left (h1.2 hc), ite_eq_left hc, Finset.prod_insert hgS]
    · rw [ite_eq_right fun h => hc (h1.1 h), ite_eq_right hc, mul_zero]
  · intro S hS hS'
    rw [ite_eq_right]
    intro hc
    refine hS' (Finset.mem_powerset.2 fun x hx => mem_far.2 ⟨Finset.mem_powerset.1 hS hx, ?_⟩)
    have hxg : g ≠ x := fun h => hg (h ▸ Finset.mem_powerset.1 hS hx)
    exact hc g (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx) hxg

/-- A polymer of activity zero can be left out. -/
lemma Xi_insert_of_zero {R : Type*} [CommSemiring R] [DecidableEq P] {w : P → R} {g : P}
    (h : w g = 0) (L : Finset P) : Xi inc w (insert g L) = Xi inc w L := by
  classical
  by_cases hg : g ∈ L
  · rw [Finset.insert_eq_of_mem hg]
  · have h1 := Xi_insert hrefl hsymm w hg
    rw [h, zero_mul, add_zero] at h1
    convert h1

/-- If all activities vanish, the partition function is one. -/
lemma Xi_eq_one_of_zero {R : Type*} [CommSemiring R] {w : P → R} {L : Finset P} (h : ∀ g ∈ L, w g = 0) :
    Xi inc w L = 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => exact Xi_empty w
  | insert g L _ ih =>
    rw [Xi_insert_of_zero hrefl hsymm (h g (Finset.mem_insert_self _ _)),
      ih fun g' hg' => h g' (Finset.mem_insert_of_mem hg')]

/-- `L` is **`r`-positive** if the partition function at the activities `-r` is positive for `L` and all
its subsets. -/
def Pos (inc : P → P → Prop) (r : P → ℝ) (L : Finset P) : Prop :=
  ∀ L' ⊆ L, 0 < Xi inc (fun g => -r g) L'

omit hrefl hsymm in
lemma Pos.subset {r : P → ℝ} {L L' : Finset P} (h : Pos inc r L) (hL : L' ⊆ L) : Pos inc r L' :=
  fun _ h' => h _ (h'.trans hL)

/-- Adding one polymer lowers the partition function at the activities `-r`. -/
lemma Pos.insert_le {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) [DecidableEq P] {g : P} {M : Finset P}
    (hM : Pos inc r M) : Xi inc (fun g => -r g) (insert g M) ≤ Xi inc (fun g => -r g) M := by
  classical
  by_cases hg : g ∈ M
  · rw [Finset.insert_eq_of_mem hg]
  · have h1 := Xi_insert hrefl hsymm (fun g => -r g) hg
    have h2 := (hM _ (far_subset (inc := inc) g M)).le
    have h3 : Xi inc (fun g => -r g) (insert g M) = Xi inc (fun g => -r g) M +
        -r g * Xi inc (fun g => -r g) (far inc g M) := by convert h1
    rw [h3]
    nlinarith [hr g]

/-- **Positivity, (a)**: at the activities `-r` the partition function decreases when polymers are added. -/
lemma Pos.anti {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {L : Finset P} (hL : Pos inc r L) {L' L'' : Finset P}
    (h : L' ⊆ L'') (h'' : L'' ⊆ L) :
    Xi inc (fun g => -r g) L'' ≤ Xi inc (fun g => -r g) L' := by
  classical
  have key : ∀ T : Finset P, L' ∪ T ⊆ L →
      Xi inc (fun g => -r g) (L' ∪ T) ≤ Xi inc (fun g => -r g) L' := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; rw [Finset.union_empty]
    | insert g T _ ih =>
      intro hT
      rw [Finset.union_insert] at hT ⊢
      have hT' : L' ∪ T ⊆ L := (Finset.subset_insert _ _).trans hT
      exact (Pos.insert_le hrefl hsymm hr (hL.subset hT')).trans (ih hT')
  have h1 : L' ∪ L'' = L'' := Finset.union_eq_right.2 h
  have h2 := key L'' (by rw [h1]; exact h'')
  rwa [h1] at h2

/-- **Positivity, (b)**: ratios of partition functions at complex activities with `|w| ≤ r` are controlled by
those at `-r`. In the form without quotients. -/
lemma Pos.norm_mul_le {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {L : Finset P} (hL : Pos inc r L) {w : P → ℂ}
    (hw : ∀ g ∈ L, ‖w g‖ ≤ r g) : ∀ L'' ⊆ L, ∀ L' ⊆ L'',
    ‖Xi inc w L'‖ * Xi inc (fun g => -r g) L'' ≤ ‖Xi inc w L''‖ * Xi inc (fun g => -r g) L' := by
  classical
  intro L''
  induction L'' using Finset.strongInduction with
  | H L'' ih =>
    intro hL'' L' hL'
    by_cases hne : L' = L''
    · rw [hne]
    obtain ⟨g, hg, hgL'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hL', hne⟩)
    set M := L''.erase g with hM
    have hMs : M ⊂ L'' := Finset.erase_ssubset hg
    have hML : M ⊆ L := hMs.1.trans hL''
    have hgM : g ∉ M := Finset.notMem_erase g L''
    have hins : L'' = insert g M := (Finset.insert_erase hg).symm
    have hL'M : L' ⊆ M := fun x hx => Finset.mem_erase.2 ⟨fun h => hgL' (h ▸ hx), hL' hx⟩
    have hfar : far inc g M ⊆ M := far_subset g M
    set X : Finset P → ℝ := Xi inc fun g => -r g with hX
    have hXM : 0 < X M := hL _ hML
    have h1 := ih M hMs hML L' hL'M
    have h2 := ih M hMs hML (far inc g M) hfar
    have e1 : X L'' = X M - r g * X (far inc g M) := by
      rw [hX, hins, Xi_insert hrefl hsymm _ hgM]; ring
    have e2 : ‖Xi inc w M‖ - r g * ‖Xi inc w (far inc g M)‖ ≤ ‖Xi inc w L''‖ := by
      rw [hins, Xi_insert hrefl hsymm _ hgM]
      have h3 := norm_sub_norm_le (Xi inc w M) (-(w g * Xi inc w (far inc g M)))
      rw [sub_neg_eq_add, norm_neg, norm_mul] at h3
      have h4 : ‖w g‖ * ‖Xi inc w (far inc g M)‖ ≤ r g * ‖Xi inc w (far inc g M)‖ :=
        mul_le_mul_of_nonneg_right (hw g (hL'' hg)) (norm_nonneg _)
      linarith
    -- the step from `M` to `L''`
    have h5 : ‖Xi inc w M‖ * X L'' ≤ ‖Xi inc w L''‖ * X M := by
      rw [e1]
      calc ‖Xi inc w M‖ * (X M - r g * X (far inc g M))
          = ‖Xi inc w M‖ * X M - r g * (‖Xi inc w M‖ * X (far inc g M)) := by ring
        _ ≤ ‖Xi inc w M‖ * X M - r g * (‖Xi inc w (far inc g M)‖ * X M) := by
            have := mul_le_mul_of_nonneg_left h2 (hr g)
            linarith
        _ = (‖Xi inc w M‖ - r g * ‖Xi inc w (far inc g M)‖) * X M := by ring
        _ ≤ ‖Xi inc w L''‖ * X M := mul_le_mul_of_nonneg_right e2 hXM.le
    have hXL' : 0 < X L' := hL _ (hL'M.trans hML)
    have hXL'' : 0 < X L'' := hL _ hL''
    refine le_of_mul_le_mul_right ?_ hXM
    calc ‖Xi inc w L'‖ * X L'' * X M = (‖Xi inc w L'‖ * X M) * X L'' := by ring
      _ ≤ (‖Xi inc w M‖ * X L') * X L'' := mul_le_mul_of_nonneg_right h1 hXL''.le
      _ = (‖Xi inc w M‖ * X L'') * X L' := by ring
      _ ≤ (‖Xi inc w L''‖ * X M) * X L' := mul_le_mul_of_nonneg_right h5 hXL'.le
      _ = ‖Xi inc w L''‖ * X L' * X M := by ring

/-- **No zeros in the polydisc**: if `L` is `r`-positive, then `|Ξ_L(w)| ≥ Ξ_L(-r) > 0` for all complex
activities with `|w| ≤ r`. -/
lemma Pos.le_norm {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {L : Finset P} (hL : Pos inc r L) {w : P → ℂ}
    (hw : ∀ g ∈ L, ‖w g‖ ≤ r g) : Xi inc (fun g => -r g) L ≤ ‖Xi inc w L‖ := by
  have h := hL.norm_mul_le hrefl hsymm hr hw L Finset.Subset.rfl ∅ (Finset.empty_subset _)
  rwa [Xi_empty, Xi_empty, norm_one, one_mul, mul_one] at h

lemma Pos.ne_zero {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {L : Finset P} (hL : Pos inc r L) {w : P → ℂ}
    (hw : ∀ g ∈ L, ‖w g‖ ≤ r g) : Xi inc w L ≠ 0 := by
  rw [← norm_pos_iff]
  exact (hL L Finset.Subset.rfl).trans_le (hL.le_norm hrefl hsymm hr hw)

/-- **Positivity at smaller activities**: if `L` is positive at `r` and `0 ≤ r' ≤ r`, then `L` is positive at `r'`. For `0 ≤ τ ≤ 1` the
function `Ξ(-τ r')` is real and continuous, equal to one at `τ = 0`, and never zero. -/
lemma Pos.mono {r r' : P → ℝ} {L : Finset P} (hL : Pos inc r L)
    (h0 : ∀ g ∈ L, 0 ≤ r' g) (h : ∀ g ∈ L, r' g ≤ r g) : Pos inc r' L := by
  classical
  -- activities outside `L` play no role
  set ρ : P → ℝ := fun g => if g ∈ L then r g else 0 with hρ
  have hρL : ∀ g ∈ L, ρ g = r g := fun g hg => by rw [hρ]; simp only [hg, ite_true]
  have hρ0 : ∀ g, 0 ≤ ρ g := fun g => by
    by_cases hg : g ∈ L
    · rw [hρL g hg]; exact (h0 g hg).trans (h g hg)
    · rw [hρ]; simp only [hg, ite_false]; exact le_rfl
  have hLρ : Pos inc ρ L := fun M hM => by
    rw [Xi_congr (w' := fun g => -r g) fun g hg => by rw [hρL g (hM hg)]]; exact hL M hM
  intro M hM
  set f : ℝ → ℝ := fun τ => Xi inc (fun g => -(τ * r' g)) M with hf
  have hfc : Continuous f := by
    rw [hf]; unfold Xi
    exact continuous_finsetSum _ fun S _ => continuous_finsetProd _ fun g _ => (continuous_id.mul continuous_const).neg
  have hf0 : f 0 = 1 := Xi_eq_one_of_zero hrefl hsymm fun g _ => by rw [zero_mul, neg_zero]
  have hf1 : f 1 = Xi inc (fun g => -r' g) M := by simp only [hf, one_mul]
  have hne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, f τ ≠ 0 := fun τ hτ h1 => by
    refine (hLρ.subset hM).ne_zero hrefl hsymm hρ0 (w := fun g => ((-(τ * r' g) : ℝ) : ℂ)) (fun g hg => ?_) ?_
    · have h2 := h0 g (hM hg)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hτ.1 h2), hρL g (hM hg)]
      exact (mul_le_of_le_one_left h2 hτ.2).trans (h g (hM hg))
    · have h2 := map_Xi (inc := inc) Complex.ofRealHom (fun g => -(τ * r' g)) M
      simp only [Complex.ofRealHom_eq_coe] at h2
      rw [← h2]
      have h3 : Xi inc (fun g => -(τ * r' g)) M = 0 := h1
      rw [h3, Complex.ofReal_zero]
  rw [← hf1]
  by_contra hcon
  obtain ⟨τ, hτ, h1⟩ := intermediate_value_Icc' zero_le_one hfc.continuousOn ⟨not_lt.1 hcon, by rw [hf0]; exact zero_le_one⟩
  exact hne τ hτ h1

/-- Polymers of activity zero can be left out. -/
lemma Xi_union_of_zero {R : Type*} [CommSemiring R] [DecidableEq P] {w : P → R} (L : Finset P)
    (Z : Finset P) (h : ∀ g ∈ Z, w g = 0) : Xi inc w (L ∪ Z) = Xi inc w L := by
  induction Z using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert g Z _ ih =>
    rw [Finset.union_insert, Xi_insert_of_zero hrefl hsymm (h g (Finset.mem_insert_self _ _)),
      ih fun g' hg' => h g' (Finset.mem_insert_of_mem hg')]

/-- If all polymers in `M` exclude each other, at most one of them can be present. -/
lemma Xi_clique {R : Type*} [CommSemiring R] {w : P → R} {M : Finset P}
    (h : ∀ g ∈ M, ∀ g' ∈ M, inc g g') : Xi inc w M = 1 + ∑ g ∈ M, w g := by
  classical
  induction M using Finset.induction_on with
  | empty => simp [Xi_empty]
  | insert g M hg ih =>
    have h1 : far inc g M = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨h2, h3⟩ := mem_far.1 hx
      exact h3 (h g (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem h2))
    rw [Xi_insert hrefl hsymm w hg, h1, Xi_empty, ih fun x hx y hy =>
      h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy), Finset.sum_insert hg]
    ring

end Polymer

section PolymerMap

variable {P Q : Type*} {inc : P → P → Prop} {inc' : Q → Q → Prop}

/-- Another name for the polymers does not change the partition function. -/
lemma Xi_map {R : Type*} [CommSemiring R] (f : P ↪ Q) (h : ∀ a b, inc' (f a) (f b) ↔ inc a b) (w : Q → R)
    (L : Finset P) : Xi inc' w (L.map f) = Xi inc (fun g => w (f g)) L := by
  classical
  rw [Xi, Xi, Finset.sum_filter, Finset.sum_filter]
  have h1 : (L.map f).powerset = L.powerset.map ⟨Finset.map f, Finset.map_injective f⟩ := by
    ext S
    rw [Finset.mem_powerset, Finset.mem_map]
    constructor
    · intro hS
      obtain ⟨T, hT, rfl⟩ := Finset.subset_map_iff.1 hS
      exact ⟨T, Finset.mem_powerset.2 hT, rfl⟩
    · rintro ⟨T, hT, rfl⟩
      exact Finset.map_subset_map.2 (Finset.mem_powerset.1 hT)
  rw [h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h2 : Compat inc' (S.map f) ↔ Compat inc S := by
    constructor
    · intro hc a ha b hb hab hi
      exact hc (f a) (Finset.mem_map_of_mem f ha) (f b) (Finset.mem_map_of_mem f hb)
        (fun h3 => hab (f.injective h3)) ((h a b).2 hi)
    · intro hc a ha b hb hab hi
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
      exact hc a' ha' b' hb' (fun h3 => hab (by rw [h3])) ((h a' b').1 hi)
  show (if Compat inc' (S.map f) then ∏ g ∈ S.map f, w g else 0) = _
  rw [Finset.prod_map]
  by_cases hc : Compat inc S
  · rw [ite_eq_left (h2.2 hc), ite_eq_left hc]
  · rw [ite_eq_right fun h3 => hc (h2.1 h3), ite_eq_right hc]

end PolymerMap

/-! ## 2. The Ising model is a hard-core gas of clusters -/

section Ising

variable {d : ℕ}

/-- The lattice `Z^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Unit vector in direction `i`. -/
def e (i : Fin d) : Site d := Pi.single i 1

/-- Nearest neighbours. -/
def Adj (x y : Site d) : Prop := ∃ i, y = x + e i ∨ y = x - e i

lemma Adj.symm {x y : Site d} (h : Adj x y) : Adj y x := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inr (by rw [h, add_sub_cancel_right])⟩
  · exact ⟨i, Or.inl (by rw [h, sub_add_cancel])⟩

/-- `|∂A|`, the number of nearest-neighbour bonds of `Z^d` with exactly one end in `A`. -/
def bdry (A : Finset (Site d)) : ℕ :=
  ∑ x ∈ A, ∑ i, ((if x + e i ∈ A then 0 else 1) + (if x - e i ∈ A then 0 else 1))

/-- `y` can be reached from `x` by steps to nearest neighbours inside `A`. -/
def Reach (A : Finset (Site d)) : Site d → Site d → Prop :=
  Relation.ReflTransGen fun x y => x ∈ A ∧ y ∈ A ∧ Adj x y

/-- Connected finite sets (nonempty). -/
def Conn (A : Finset (Site d)) : Prop := A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A, Reach A x y

/-- Two sets are **incompatible** if they intersect or contain neighbouring sites (or are equal). -/
def inc (A B : Finset (Site d)) : Prop := A = B ∨ ∃ x ∈ A, ∃ y ∈ B, x = y ∨ Adj x y

lemma inc_refl (A : Finset (Site d)) : inc A A := Or.inl rfl

lemma inc_symm (A B : Finset (Site d)) (h : inc A B) : inc B A := by
  rcases h with h | ⟨x, hx, y, hy, h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨y, hy, x, hx, h.imp Eq.symm Adj.symm⟩

open Classical in
/-- The cluster of `x` in `A`. -/
noncomputable def clusterOf (A : Finset (Site d)) (x : Site d) : Finset (Site d) :=
  A.filter fun y => Reach A x y

open Classical in
/-- The clusters of `A`: its maximal connected subsets. -/
noncomputable def clusters (A : Finset (Site d)) : Finset (Finset (Site d)) := A.image (clusterOf A)

open Classical in
/-- The sum of `t^|A| u^|∂A|` over the sets `A ⊆ V` of reversed spins all of whose clusters have the
property `p`. -/
noncomputable def ensemble {R : Type*} [CommSemiring R] (V : Finset (Site d)) (p : Finset (Site d) → Prop)
    (t u : R) : R := ∑ A ∈ V.powerset with ∀ B ∈ clusters A, p B, t ^ A.card * u ^ bdry A

open Classical in
/-- The connected subsets of `V` with the property `p`. -/
noncomputable def clusWith (V : Finset (Site d)) (p : Finset (Site d) → Prop) :
    Finset (Finset (Site d)) := V.powerset.filter fun B => Conn B ∧ p B

lemma mem_clusWith {V : Finset (Site d)} {p : Finset (Site d) → Prop} {B : Finset (Site d)} :
    B ∈ clusWith V p ↔ B ⊆ V ∧ Conn B ∧ p B := by
  classical
  rw [clusWith, Finset.mem_filter, Finset.mem_powerset]

/-- The connected subsets of `V` with at most `X` sites. -/
noncomputable def clus (V : Finset (Site d)) (X : ℕ) : Finset (Finset (Site d)) :=
  clusWith V fun B => B.card ≤ X

/-- **The restricted ensemble**: the sum of `t^|A| u^|∂A|` over the sets `A ⊆ V` of reversed spins all of
whose clusters have at most `X` sites. -/
noncomputable def restricted {R : Type*} [CommSemiring R] (V : Finset (Site d)) (X : ℕ) (t u : R) : R :=
  ensemble V (fun B => B.card ≤ X) t u

/-- Activity of a cluster, `t^|B| u^|∂B|`. -/
def zeta {R : Type*} [CommSemiring R] (t u : R) (B : Finset (Site d)) : R := t ^ B.card * u ^ bdry B

lemma Reach.symm {A : Finset (Site d)} {x y : Site d} (h : Reach A x y) : Reach A y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

lemma Reach.mono {A B : Finset (Site d)} (hAB : A ⊆ B) {x y : Site d} (h : Reach A x y) :
    Reach B x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hAB hbc.1, hAB hbc.2.1, hbc.2.2⟩

lemma mem_clusterOf {A : Finset (Site d)} {x y : Site d} : y ∈ clusterOf A x ↔ y ∈ A ∧ Reach A x y := by
  classical
  simp [clusterOf]

lemma clusterOf_eq {A : Finset (Site d)} {x y : Site d} (h : Reach A x y) :
    clusterOf A x = clusterOf A y := by
  ext z
  rw [mem_clusterOf, mem_clusterOf]
  exact and_congr_right fun _ => ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

/-- A path inside `A` stays in the cluster. -/
lemma reach_clusterOf {A : Finset (Site d)} {x y : Site d} (h : Reach A x y) :
    Reach (clusterOf A x) x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
    refine ih.tail ⟨mem_clusterOf.2 ⟨hbc.1, hab⟩, mem_clusterOf.2 ⟨hbc.2.1, hab.tail hbc⟩, hbc.2.2⟩

lemma conn_clusterOf {A : Finset (Site d)} {x : Site d} (hx : x ∈ A) : Conn (clusterOf A x) := by
  refine ⟨⟨x, mem_clusterOf.2 ⟨hx, Relation.ReflTransGen.refl⟩⟩, fun y hy z hz => ?_⟩
  have h1 := reach_clusterOf (mem_clusterOf.1 hy).2
  have h2 := reach_clusterOf (mem_clusterOf.1 hz).2
  exact h1.symm.trans h2

lemma compat_clusters (A : Finset (Site d)) : Compat inc (clusters A) := by
  classical
  intro B hB B' hB' hne hi
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hB
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hB'
  rcases hi with h | ⟨a, ha, b, hb, h⟩
  · exact hne h
  · rw [mem_clusterOf] at ha hb
    refine hne (clusterOf_eq (ha.2.trans (Relation.ReflTransGen.trans ?_ hb.2.symm)))
    rcases h with rfl | h
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨ha.1, hb.1, h⟩

lemma biUnion_clusters (A : Finset (Site d)) : (clusters A).biUnion id = A := by
  classical
  ext x
  simp only [clusters, Finset.mem_biUnion, Finset.mem_image, id]
  constructor
  · rintro ⟨_, ⟨y, _, rfl⟩, hx⟩; exact (mem_clusterOf.1 hx).1
  · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, mem_clusterOf.2 ⟨hx, Relation.ReflTransGen.refl⟩⟩

/-- In a union of compatible sets a neighbour of a site belongs to the same set. -/
lemma mem_of_adj {S : Finset (Finset (Site d))} (hS : Compat inc S) {B : Finset (Site d)} (hB : B ∈ S)
    {x y : Site d} (hx : x ∈ B) (hxy : x = y ∨ Adj x y) (hy : y ∈ S.biUnion id) : y ∈ B := by
  obtain ⟨B', hB', hy'⟩ := Finset.mem_biUnion.1 hy
  by_cases h : B = B'
  · rw [h]; exact hy'
  · exact absurd (Or.inr ⟨x, hx, y, hy', hxy⟩) (hS B hB B' hB' h)

lemma clusterOf_biUnion {S : Finset (Finset (Site d))} (hS : Compat inc S) (hc : ∀ B ∈ S, Conn B)
    {B : Finset (Site d)} (hB : B ∈ S) {x : Site d} (hx : x ∈ B) :
    clusterOf (S.biUnion id) x = B := by
  have hsub : B ⊆ S.biUnion id := fun y hy => Finset.mem_biUnion.2 ⟨B, hB, hy⟩
  ext y
  rw [mem_clusterOf]
  constructor
  · rintro ⟨-, h⟩
    induction h with
    | refl => exact hx
    | tail _ hbc ih => exact mem_of_adj hS hB ih (Or.inr hbc.2.2) hbc.2.1
  · intro hy
    refine ⟨hsub hy, ?_⟩
    exact ((hc B hB).2 x hx y hy).mono hsub

lemma clusters_biUnion {S : Finset (Finset (Site d))} (hS : Compat inc S) (hc : ∀ B ∈ S, Conn B) :
    clusters (S.biUnion id) = S := by
  classical
  ext B
  simp only [clusters, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.1 hx
    rw [clusterOf_biUnion hS hc hB hxB]; exact hB
  · intro hB
    obtain ⟨x, hx⟩ := (hc B hB).1
    exact ⟨x, Finset.mem_biUnion.2 ⟨B, hB, hx⟩, clusterOf_biUnion hS hc hB hx⟩

/-- Sites and boundary bonds of compatible sets add up: `∂A` is the disjoint union of the `∂A_i`. -/
lemma zeta_biUnion {R : Type*} [CommSemiring R] (t u : R) {S : Finset (Finset (Site d))}
    (hS : Compat inc S) : zeta t u (S.biUnion id) = ∏ B ∈ S, zeta t u B := by
  classical
  have hdisj : (S : Set (Finset (Site d))).PairwiseDisjoint id := by
    intro B hB B' hB' hne
    rw [Function.onFun, id, id, Finset.disjoint_left]
    exact fun x hx hx' => hS B hB B' hB' hne (Or.inr ⟨x, hx, x, hx', Or.inl rfl⟩)
  have h1 : (S.biUnion id).card = ∑ B ∈ S, B.card := by
    rw [Finset.card_biUnion fun B hB B' hB' hne => hdisj hB hB' hne]; rfl
  have h2 : bdry (S.biUnion id) = ∑ B ∈ S, bdry B := by
    rw [bdry, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [bdry]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
    have h3 : ∀ y, Adj x y → (y ∈ S.biUnion id ↔ y ∈ B) := fun y hy =>
      ⟨mem_of_adj hS hB hx (Or.inr hy), fun h => Finset.mem_biUnion.2 ⟨B, hB, h⟩⟩
    simp only [h3 _ ⟨i, Or.inl rfl⟩, h3 _ ⟨i, Or.inr rfl⟩]
  rw [zeta, h1, h2, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  rfl

/-- **The Ising ensembles are hard-core gases**, whatever the restriction on the clusters. The
polymers are the clusters of reversed spins, with the activities `t^|B| u^|∂B|`, and the only
interaction is that two clusters may neither overlap nor touch. -/
theorem ensemble_eq_Xi {R : Type*} [CommSemiring R] (V : Finset (Site d))
    (p : Finset (Site d) → Prop) (t u : R) : ensemble V p t u = Xi inc (zeta t u) (clusWith V p) := by
  classical
  rw [ensemble, Xi]
  refine Finset.sum_bij' (fun A _ => clusters A) (fun S _ => S.biUnion id) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAV, hAX⟩ := Finset.mem_filter.1 hA
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun B hB => ?_, compat_clusters A⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hB
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun y hy => ?_, conn_clusterOf hx, hAX _ hB⟩
    exact Finset.mem_powerset.1 hAV (mem_clusterOf.1 hy).1
  · intro S hS
    obtain ⟨hSc, hS⟩ := Finset.mem_filter.1 hS
    have hSc' := Finset.mem_powerset.1 hSc
    have hc : ∀ B ∈ S, B ⊆ V ∧ Conn B ∧ p B := fun B hB => by
      have h := Finset.mem_filter.1 (hSc' hB)
      exact ⟨Finset.mem_powerset.1 h.1, h.2⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun x hx => ?_, fun B hB => ?_⟩
    · obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.1 hx
      exact (hc B hB).1 hxB
    · rw [clusters_biUnion hS fun B hB => (hc B hB).2.1] at hB
      exact (hc B hB).2.2
  · exact fun A _ => biUnion_clusters A
  · intro S hS
    obtain ⟨hSc, hS⟩ := Finset.mem_filter.1 hS
    exact clusters_biUnion hS fun B hB => (Finset.mem_filter.1 (Finset.mem_powerset.1 hSc hB)).2.1
  · intro A _
    conv_lhs => rw [← biUnion_clusters A]
    exact zeta_biUnion t u (compat_clusters A)

/-- The restricted ensemble as a gas of clusters. -/
theorem restricted_eq_Xi {R : Type*} [CommSemiring R] (V : Finset (Site d)) (X : ℕ) (t u : R) :
    restricted V X t u = Xi inc (zeta t u) (clus V X) := ensemble_eq_Xi V (fun B => B.card ≤ X) t u

/-! ### The Ising model itself -/

open Classical in
/-- The spin configuration with the minus spins at the sites of `A`. -/
noncomputable def spin (A : Finset (Site d)) (x : Site d) : ℂ := if x ∈ A then -1 else 1

open Classical in
/-- Sum of `s(x) s(y)` over the nearest-neighbour bonds of `Z^d` with at least one end in `V`. A bond
with both ends in `V` is met twice and therefore counted with the weight `1/2`. -/
noncomputable def bondSum (V : Finset (Site d)) (s : Site d → ℂ) : ℂ :=
  ∑ x ∈ V, ∑ i, ((if x + e i ∈ V then 1 / 2 else 1) * (s x * s (x + e i)) +
    (if x - e i ∈ V then 1 / 2 else 1) * (s x * s (x - e i)))

/-- **Partition function of the Ising model** in `V` with the coupling `K` and the complex field `h`;
the spins outside `V` are `+1`. A configuration is given by the set `A ⊆ V` of the minus spins. -/
noncomputable def ising (V : Finset (Site d)) (K h : ℂ) : ℂ :=
  ∑ A ∈ V.powerset, Complex.exp (K * bondSum V (spin A) + h * ∑ x ∈ V, spin A x)

/-- The bond energy of a configuration: `B_V - 2 |∂A|`. -/
lemma bondSum_spin {V A : Finset (Site d)} (hA : A ⊆ V) :
    bondSum V (spin A) = bondSum V (fun _ => 1) - 2 * (bdry A : ℂ) := by
  classical
  -- one direction `v` and its opposite together
  have key : ∀ v : Site d,
      ∑ x ∈ V, ((if x + v ∈ V then (1 / 2 : ℂ) else 1) * (spin A x * spin A (x + v)) +
        (if x - v ∈ V then (1 / 2 : ℂ) else 1) * (spin A x * spin A (x - v))) =
      ∑ x ∈ V, ((if x + v ∈ V then (1 / 2 : ℂ) else 1) + (if x - v ∈ V then (1 / 2 : ℂ) else 1)) -
        2 * ∑ x ∈ A, ((if x + v ∈ A then (0 : ℂ) else 1) + (if x - v ∈ A then 0 else 1)) := by
    intro v
    -- a bond with the ends `x`, `x + w`
    have hterm : ∀ w x : Site d, x ∈ V →
        (if x + w ∈ V then (1 / 2 : ℂ) else 1) * (spin A x * spin A (x + w)) =
          (if x + w ∈ V then (1 / 2 : ℂ) else 1) -
            2 * (if x ∈ A then (if x + w ∈ A then 0 else if x + w ∈ V then 1 / 2 else 1) else 0) -
            2 * (if x + w ∈ A then (if x ∈ A then 0 else 1 / 2) else 0) := by
      intro w x _
      by_cases h1 : x ∈ A <;> by_cases h2 : x + w ∈ A
      · simp [spin, h1, h2, hA h2]
      · by_cases h3 : x + w ∈ V <;> simp [spin, h1, h2, h3] <;> norm_num
      · simp [spin, h1, h2, hA h2]; norm_num
      · simp [spin, h1, h2]
    -- count the bonds from the other end
    have hswap : ∀ w : Site d,
        ∑ x ∈ V, (if x + w ∈ A then (if x ∈ A then (0 : ℂ) else 1 / 2) else 0) =
          ∑ x ∈ A, (if x - w ∈ V then (if x - w ∈ A then (0 : ℂ) else 1 / 2) else 0) := by
      intro w
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij' (fun x _ => x + w) (fun x _ => x - w) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        rw [add_sub_cancel_right]; exact ⟨hx.2, hx.1⟩
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        rw [sub_add_cancel]; exact ⟨hx.2, hx.1⟩
      · intro x _; exact add_sub_cancel_right x w
      · intro x _; exact sub_add_cancel x w
      · intro x _; rw [add_sub_cancel_right]
    have hone : ∀ w : Site d,
        ∑ x ∈ V, (if x + w ∈ V then (1 / 2 : ℂ) else 1) * (spin A x * spin A (x + w)) =
          ∑ x ∈ V, (if x + w ∈ V then (1 / 2 : ℂ) else 1) -
            2 * ∑ x ∈ A, (if x + w ∈ A then (0 : ℂ) else if x + w ∈ V then 1 / 2 else 1) -
            2 * ∑ x ∈ A, (if x - w ∈ V then (if x - w ∈ A then (0 : ℂ) else 1 / 2) else 0) := by
      intro w
      rw [Finset.sum_congr rfl fun x hx => hterm w x hx, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hswap w]
      congr 2
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hA]
    rw [Finset.sum_add_distrib, hone v]
    have h1 := hone (-v)
    simp only [← sub_eq_add_neg, sub_neg_eq_add] at h1
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h2 : ∀ w : Site d, ∑ x ∈ A, (if x + w ∈ A then (0 : ℂ) else if x + w ∈ V then 1 / 2 else 1) +
        ∑ x ∈ A, (if x + w ∈ V then (if x + w ∈ A then (0 : ℂ) else 1 / 2) else 0) =
          ∑ x ∈ A, (if x + w ∈ A then (0 : ℂ) else 1) := by
      intro w
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h3 : x + w ∈ A
      · simp [h3]
      · by_cases h4 : x + w ∈ V <;> simp [h3, h4]; norm_num
    have h3 := h2 v
    have h4 := h2 (-v)
    simp only [← sub_eq_add_neg] at h4
    linear_combination (-2 : ℂ) * h3 - 2 * h4
  have h1 : bondSum V (spin A) = ∑ i, (∑ x ∈ V, ((if x + e i ∈ V then (1 / 2 : ℂ) else 1) +
      (if x - e i ∈ V then (1 / 2 : ℂ) else 1)) -
        2 * ∑ x ∈ A, ((if x + e i ∈ A then (0 : ℂ) else 1) + (if x - e i ∈ A then 0 else 1))) := by
    rw [bondSum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => key (e i)
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, bondSum, Finset.sum_comm (s := V), bdry]
  push_cast
  rw [Finset.sum_comm (s := A)]
  simp only [mul_one]

lemma sum_spin {V A : Finset (Site d)} (hA : A ⊆ V) :
    ∑ x ∈ V, spin A x = (V.card : ℂ) - 2 * (A.card : ℂ) := by
  classical
  have h1 : ∀ x ∈ V, spin A x = 1 - 2 * (if x ∈ A then (1 : ℂ) else 0) := fun x _ => by
    by_cases h : x ∈ A <;> simp [spin, h]; norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hA]
  simp

/-- **The Ising model with plus boundary condition is a gas of clusters**, at every temperature and every
complex field: with `t = e^(-2h)`, `u = e^(-2K)`,
`Z = e^(K B_V + h |V|) ∑ ∏ t^|A_i| u^|∂A_i|`, the sum over all families of compatible clusters. -/
theorem ising_eq_gas (V : Finset (Site d)) (K h : ℂ) :
    ising V K h = Complex.exp (K * bondSum V (fun _ => 1) + h * V.card) *
      Xi inc (zeta (Complex.exp (-2 * h)) (Complex.exp (-2 * K))) (clus V V.card) := by
  classical
  rw [← restricted_eq_Xi, restricted, ensemble, ising, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun A hA => ?_
  · ext A
    simp only [Finset.mem_filter]
    refine ⟨fun hA => ⟨hA, fun B hB => ?_⟩, fun hA => hA.1⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hB
    exact Finset.card_le_card fun y hy => Finset.mem_powerset.1 hA (mem_clusterOf.1 hy).1
  · have hAV : A ⊆ V := by
      simp only [Finset.mem_filter] at hA; exact Finset.mem_powerset.1 hA.1
    rw [bondSum_spin hAV, sum_spin hAV, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring

end Ising

/-! ## 3. Isoperimetry: the cube has the smallest boundary per site -/

section Iso

/-- Projection of `A` along the direction `i` (the coordinate `i` is set to `0`). -/
def proj {n : ℕ} (i : Fin n) (A : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  A.image fun x => Function.update x i 0

/-- The layer `{y : (k, y) ∈ A}`. -/
def layer {n : ℕ} (A : Finset (Fin (n + 1) → ℤ)) (k : ℤ) : Finset (Fin n → ℤ) :=
  (A.filter fun x => x 0 = k).image Fin.tail

lemma mem_layer {n : ℕ} {A : Finset (Fin (n + 1) → ℤ)} {k : ℤ} {y : Fin n → ℤ} :
    y ∈ layer A k ↔ Fin.cons k y ∈ A := by
  simp only [layer, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩; rwa [Fin.cons_self_tail]
  · intro h; exact ⟨_, ⟨h, Fin.cons_zero _ _⟩, Fin.tail_cons _ _⟩

lemma card_layer {n : ℕ} (A : Finset (Fin (n + 1) → ℤ)) (k : ℤ) :
    (layer A k).card = (A.filter fun x => x 0 = k).card := by
  refine Finset.card_image_of_injOn fun x hx y hy h => ?_
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h, hx.2, hy.2]

/-- The heights of the nonempty layers. -/
def heights {n : ℕ} (A : Finset (Fin (n + 1) → ℤ)) : Finset ℤ := A.image fun x => x 0

lemma card_eq_sum_layer {n : ℕ} (A : Finset (Fin (n + 1) → ℤ)) :
    A.card = ∑ k ∈ heights A, (layer A k).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := heights A)
    fun x hx => Finset.mem_image_of_mem _ hx]
  exact Finset.sum_congr rfl fun k _ => (card_layer A k).symm

lemma layer_nonempty {n : ℕ} {A : Finset (Fin (n + 1) → ℤ)} {k : ℤ} (hk : k ∈ heights A) :
    (layer A k).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
  exact ⟨Fin.tail x, mem_layer.2 (by rwa [Fin.cons_self_tail])⟩

lemma card_proj_succ {n : ℕ} (A : Finset (Fin (n + 1) → ℤ)) (j : Fin n) :
    (proj j.succ A).card = ∑ k ∈ heights A, (proj j (layer A k)).card := by
  have h1 : ∀ x ∈ proj j.succ A, x 0 ∈ heights A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
    exact Finset.mem_image_of_mem _ hy
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := heights A)
    fun x hx => h1 x (Finset.mem_coe.1 hx)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← card_layer]
  congr 1
  ext y
  rw [mem_layer, proj, proj, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨Fin.tail x, mem_layer.2 ?_, ?_⟩
    · have h0 : x 0 = k := by
        have := congrFun h 0
        rwa [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero] at this
      rw [← h0, Fin.cons_self_tail]; exact hx
    · have := congrArg Fin.tail h
      rwa [Fin.tail_update_succ, Fin.tail_cons] at this
  · rintro ⟨y', hy', rfl⟩
    exact ⟨_, mem_layer.1 hy', by rw [Fin.cons_update]⟩

/-- The projection along the first direction is the union of the layers. -/
lemma card_proj_zero {n : ℕ} (A : Finset (Fin (n + 1) → ℤ)) :
    (proj 0 A).card = (A.image Fin.tail).card := by
  have h1 : proj 0 A = (A.image Fin.tail).image (Fin.cons 0) := by
    rw [proj, Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.tail]
  rw [h1, Finset.card_image_of_injective _ (Fin.cons_right_injective (α := fun _ => ℤ) 0)]

lemma layer_subset_tail {n : ℕ} (A : Finset (Fin (n + 1) → ℤ)) (k : ℤ) :
    layer A k ⊆ A.image Fin.tail := fun _ hy =>
  Finset.mem_image.2 ⟨_, mem_layer.1 hy, Fin.tail_cons _ _⟩

/-- Bernoulli's inequality in the form used below, with the case of equality. -/
lemma bernoulli {n : ℕ} {L L' : ℝ} (hL : 0 < L) (hL' : 0 < L') :
    (n + 1) * L' * L ^ n - n * L ^ (n + 1) ≤ L' ^ (n + 1) ∧
      ((n + 1) * L' * L ^ n - n * L ^ (n + 1) = L' ^ (n + 1) → n = 0 ∨ L' = L) := by
  have h1 : L' ^ (n + 1) = L ^ (n + 1) * (1 + (L' / L - 1)) ^ (n + 1) := by
    rw [add_sub_cancel, ← mul_pow, mul_div_cancel₀ _ hL.ne']
  have h2 : (n + 1) * L' * L ^ n - n * L ^ (n + 1) =
      L ^ (n + 1) * (1 + ((n : ℝ) + 1) * (L' / L - 1)) := by
    rw [pow_succ]; field_simp; ring
  have h3 : (-1 : ℝ) ≤ L' / L - 1 := by have := div_pos hL' hL; linarith
  have hp : 0 < L ^ (n + 1) := pow_pos hL _
  constructor
  · rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ L' / L - 1 by linarith) (n + 1)
    push_cast at this; exact this
  · intro h
    by_contra hcon
    push Not at hcon
    have h4 : L' / L - 1 ≠ 0 := by
      intro h0
      exact hcon.2 ((div_eq_one_iff_eq hL.ne').1 (by linarith))
    have h5 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      have := Nat.pos_of_ne_zero hcon.1
      exact_mod_cast Nat.lt_add_of_pos_left this
    have h6 := one_add_mul_self_lt_rpow_one_add h3 h4 h5
    rw [Real.rpow_natCast] at h6
    push_cast at h6
    have h7 := mul_lt_mul_of_pos_left h6 hp
    rw [← h1, ← h2] at h7
    exact h7.ne h

/-- **Isoperimetric inequality for the projections**, with the case of equality: if `|A| ≤ L^n`, then
`n |A| ≤ L ∑_i |π_i A|`, and equality holds only for products of `n` sets with `L` elements. -/
theorem card_le_sum_proj (n : ℕ) : ∀ (A : Finset (Fin n → ℤ)), A.Nonempty → ∀ L : ℝ, 0 < L →
    (A.card : ℝ) ≤ L ^ n →
    (n : ℝ) * A.card ≤ L * ∑ i, ((proj i A).card : ℝ) ∧
      ((n : ℝ) * A.card = L * ∑ i, ((proj i A).card : ℝ) →
        ∃ B : Fin n → Finset ℤ, (∀ i, ((B i).card : ℝ) = L) ∧ A = Fintype.piFinset B) := by
  induction n with
  | zero =>
    intro A hA L _ _
    refine ⟨by simp, fun _ => ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩⟩
    obtain ⟨x, hx⟩ := hA
    ext y
    simp only [Fintype.mem_piFinset]
    exact ⟨fun _ i => i.elim0, fun _ => by rwa [Subsingleton.elim y x]⟩
  | succ n ih =>
    intro A hA L hL hcard
    -- the largest layer
    have hK : (heights A).Nonempty := hA.image _
    obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (heights A) (fun k => (layer A k).card) hK
    set M : ℝ := ((layer A k₀).card : ℝ) with hM
    have hM1 : 1 ≤ M := by
      rw [hM]; exact_mod_cast Finset.card_pos.2 (layer_nonempty hk₀)
    set a : ℝ := (A.card : ℝ) with ha
    have ha0 : 0 < a := by rw [ha]; exact_mod_cast Finset.card_pos.2 hA
    have hasum : a = ∑ k ∈ heights A, ((layer A k).card : ℝ) := by
      rw [ha, card_eq_sum_layer A]; push_cast; rfl
    set P₀ : ℝ := ((proj 0 A).card : ℝ) with hP₀
    have hMP : M ≤ P₀ := by
      rw [hP₀, card_proj_zero, hM]; exact_mod_cast Finset.card_le_card (layer_subset_tail A k₀)
    set T : ℝ := ∑ j : Fin n, ((proj j.succ A).card : ℝ) with hT
    have hTsum : T = ∑ k ∈ heights A, ∑ j : Fin n, ((proj j (layer A k)).card : ℝ) := by
      rw [hT, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [card_proj_succ]; push_cast; rfl
    rw [Fin.sum_univ_succ, ← hP₀, ← hT]
    -- the side `L'` of a cube with `M` points in dimension `n`
    obtain ⟨L', hL', hL'M⟩ : ∃ L' : ℝ, 0 < L' ∧ L' ^ n = M := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        refine ⟨1, one_pos, ?_⟩
        have : (layer A k₀).card ≤ 1 := by
          exact Finset.card_le_one_of_subsingleton _
        rw [pow_zero]
        exact le_antisymm hM1 (by rw [hM]; exact_mod_cast this)
      · exact ⟨M ^ ((n : ℝ)⁻¹), Real.rpow_pos_of_pos (by linarith) _,
          Real.rpow_inv_natCast_pow (by linarith) h0.ne'⟩
    have hlay : ∀ k ∈ heights A, ((layer A k).card : ℝ) ≤ L' ^ n := fun k hk => by
      rw [hL'M, hM]; exact_mod_cast hmax k hk
    have hIH := fun k hk => ih (layer A k) (layer_nonempty hk) L' hL' (hlay k hk)
    have hTn : (n : ℝ) * a ≤ L' * T := by
      rw [hasum, hTsum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => (hIH k hk).1
    obtain ⟨hB1, hB2⟩ := bernoulli (n := n) hL hL'
    -- the inequality
    have hLL : a * ((n + 1) * L' - n * L) ≤ L * M * L' := by
      rcases le_or_gt ((n + 1) * L' - n * L) 0 with h0 | h0
      · exact (mul_nonpos_of_nonneg_of_nonpos ha0.le h0).trans (by positivity)
      · calc a * ((n + 1) * L' - n * L) ≤ L ^ (n + 1) * ((n + 1) * L' - n * L) := by gcongr
          _ = L * ((n + 1) * L' * L ^ n - n * L ^ (n + 1)) := by ring
          _ ≤ L * L' ^ (n + 1) := by gcongr
          _ = L * M * L' := by rw [← hL'M]; ring
    have hmain : (n + 1) * a * L' ≤ L * (P₀ + T) * L' := by
      have h1 : L * M * L' ≤ L * P₀ * L' := by gcongr
      have h2 : L * (n * a) ≤ L * (L' * T) := by gcongr
      nlinarith
    push_cast
    refine ⟨le_of_mul_le_mul_right hmain hL', fun heq => ?_⟩
    -- equality everywhere
    have h1 : L * M * L' ≤ L * P₀ * L' := by gcongr
    have h2 : L * (n * a) ≤ L * (L' * T) := by gcongr
    have heq' : (n + 1) * a * L' = L * (P₀ + T) * L' := by rw [heq]
    have e1 : L * M * L' = L * P₀ * L' := by nlinarith
    have e2 : L * (n * a) = L * (L' * T) := by nlinarith
    have e3 : a * ((n + 1) * L' - n * L) = L * M * L' := by nlinarith
    have hP₀M : P₀ = M := by
      have : L * L' * M = L * L' * P₀ := by linarith
      exact (mul_left_cancel₀ (mul_pos hL hL').ne' this).symm
    have hTeq : (n : ℝ) * a = L' * T := mul_left_cancel₀ hL.ne' e2
    have hc : 0 < (n + 1) * L' - n * L := by
      by_contra h0
      have h3 := mul_nonpos_of_nonneg_of_nonpos ha0.le (not_lt.1 h0)
      have h4 : 0 < L * M * L' := by positivity
      linarith
    have haL : a = L ^ (n + 1) ∧ (n = 0 ∨ L' = L) := by
      have h3 : a * ((n + 1) * L' - n * L) ≤ L ^ (n + 1) * ((n + 1) * L' - n * L) := by gcongr
      have h4 : L ^ (n + 1) * ((n + 1) * L' - n * L) =
          L * ((n + 1) * L' * L ^ n - n * L ^ (n + 1)) := by ring
      have h5 : L * ((n + 1) * L' * L ^ n - n * L ^ (n + 1)) ≤ L * L' ^ (n + 1) := by gcongr
      have h6 : L * L' ^ (n + 1) = L * M * L' := by rw [← hL'M]; ring
      constructor
      · have h7 : a * ((n + 1) * L' - n * L) = L ^ (n + 1) * ((n + 1) * L' - n * L) := by linarith
        exact mul_right_cancel₀ hc.ne' h7
      · refine hB2 ?_
        have h7 : L * ((n + 1) * L' * L ^ n - n * L ^ (n + 1)) = L * L' ^ (n + 1) := by linarith
        exact mul_left_cancel₀ hL.ne' h7
    obtain ⟨haL, hL'L⟩ := haL
    -- every layer is a product of sets with `L` elements and equal to the union of all layers
    have hML : M = L ^ n := by
      rcases hL'L with h | h
      · rw [← hL'M, h, pow_zero, pow_zero]
      · rw [← hL'M, h]
    have hlayeq : ∀ k ∈ heights A, (n : ℝ) * ((layer A k).card : ℝ) =
        L' * ∑ j : Fin n, ((proj j (layer A k)).card : ℝ) := by
      rw [hasum, hTsum, Finset.mul_sum, Finset.mul_sum] at hTeq
      exact (Finset.sum_eq_sum_iff_of_le fun k hk => (hIH k hk).1).1 hTeq
    have hprod : ∀ k ∈ heights A, ∃ B : Fin n → Finset ℤ, (∀ i, ((B i).card : ℝ) = L) ∧
        layer A k = Fintype.piFinset B := by
      intro k hk
      obtain ⟨B, hB, hBA⟩ := (hIH k hk).2 (hlayeq k hk)
      refine ⟨B, fun i => ?_, hBA⟩
      rcases hL'L with h | h
      · subst h; exact i.elim0
      · rw [hB i, h]
    have hcardlay : ∀ k ∈ heights A, ((layer A k).card : ℝ) = L ^ n := by
      intro k hk
      obtain ⟨B, hB, hBA⟩ := hprod k hk
      rw [hBA, Fintype.card_piFinset]; push_cast
      rw [Finset.prod_congr rfl fun i _ => hB i]; simp
    have hlayU : ∀ k ∈ heights A, layer A k = A.image Fin.tail := by
      intro k hk
      refine Finset.eq_of_subset_of_card_le (layer_subset_tail A k) ?_
      have h3 : ((A.image Fin.tail).card : ℝ) = (layer A k).card := by
        rw [← card_proj_zero, ← hP₀, hP₀M, hML, hcardlay k hk]
      exact_mod_cast h3.le
    obtain ⟨B, hB, hBA⟩ := hprod k₀ hk₀
    refine ⟨Fin.cons (heights A) B, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero]
        have h3 : ((heights A).card : ℝ) * L ^ n = L * L ^ n := by
          rw [← pow_succ', ← haL, hasum, Finset.sum_congr rfl hcardlay]; simp
        exact mul_right_cancel₀ (pow_pos hL n).ne' h3
      · rw [Fin.cons_succ]; exact hB j
    · ext x
      rw [Fintype.mem_piFinset]
      constructor
      · intro hx i
        have hx0 : x 0 ∈ heights A := Finset.mem_image_of_mem _ hx
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [Fin.cons_zero]; exact hx0
        · rw [Fin.cons_succ]
          have h3 : Fin.tail x ∈ layer A k₀ := by
            rw [hlayU k₀ hk₀]; exact Finset.mem_image_of_mem _ hx
          rw [hBA, Fintype.mem_piFinset] at h3
          exact h3 j
      · intro hx
        have hx0 : x 0 ∈ heights A := by have := hx 0; rwa [Fin.cons_zero] at this
        have h3 : Fin.tail x ∈ layer A (x 0) := by
          rw [hlayU _ hx0, ← hlayU k₀ hk₀, hBA, Fintype.mem_piFinset]
          intro j
          have := hx j.succ
          rwa [Fin.cons_succ] at this
        rw [mem_layer, Fin.cons_self_tail] at h3
        exact h3

/-- The cube `x + {0, …, l-1}^d`. -/
def cube {d : ℕ} (l : ℕ) (x : Site d) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Ico (x i) (x i + l)

lemma mem_cube {d l : ℕ} {x y : Site d} : y ∈ cube l x ↔ ∀ i, x i ≤ y i ∧ y i < x i + l := by
  simp [cube, Fintype.mem_piFinset]

lemma card_cube {d : ℕ} (l : ℕ) (x : Site d) : (cube l x).card = l ^ d := by
  rw [cube, Fintype.card_piFinset]; simp

/-- The sites of `A` whose neighbour in the direction `v` is not in `A`. -/
def ends {d : ℕ} (v : Site d) (A : Finset (Site d)) : Finset (Site d) := A.filter fun x => x + v ∉ A

lemma bdry_eq_sum_ends {d : ℕ} (A : Finset (Site d)) :
    bdry A = ∑ i, ((ends (e i) A).card + (ends (-e i) A).card) := by
  rw [bdry, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, ends, ends, Finset.card_filter, Finset.card_filter]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => by by_cases h : x + e i ∈ A <;> simp [h]
  · exact Finset.sum_congr rfl fun x _ => by
      rw [← sub_eq_add_neg]; by_cases h : x - e i ∈ A <;> simp [h]

lemma update_add_smul {d : ℕ} (x : Site d) (i : Fin d) (c : ℤ) :
    Function.update (x + c • e i) i 0 = Function.update x i 0 := by
  ext j
  by_cases h : j = i
  · rw [h, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    simp [e, Pi.single_eq_of_ne h]

/-- Every line that meets `A` has an end in each of its two directions. -/
lemma image_ends {d : ℕ} (A : Finset (Site d)) (i : Fin d) {c : ℤ} (hc : c = 1 ∨ c = -1) :
    (ends (c • e i) A).image (fun x => Function.update x i 0) = proj i A := by
  refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.filter_subset _ _)) fun y hy => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image
    (A.filter fun x => Function.update x i 0 = Function.update x₀ i 0) (fun x => c * x i)
    ⟨x₀, Finset.mem_filter.2 ⟨hx₀, rfl⟩⟩
  rw [Finset.mem_filter] at hx
  refine Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx.1, fun h => ?_⟩, hx.2⟩
  have h1 := hmax (x + c • e i) (Finset.mem_filter.2 ⟨h, by rw [update_add_smul]; exact hx.2⟩)
  have h2 : (x + c • e i) i = x i + c := by simp [e]
  rw [h2] at h1
  rcases hc with rfl | rfl <;> linarith

lemma card_proj_le_ends {d : ℕ} (A : Finset (Site d)) (i : Fin d) :
    (proj i A).card ≤ (ends (e i) A).card ∧ (proj i A).card ≤ (ends (-e i) A).card := by
  constructor
  · rw [← image_ends A i (Or.inl rfl), one_smul]; exact Finset.card_image_le
  · rw [← image_ends A i (Or.inr rfl), neg_one_smul]; exact Finset.card_image_le

/-- The inequality for a real number `L > 0` with `|A| ≤ L^d`: `L |∂A| ≥ 2d |A|`, with equality only for the cubes of side `L`. -/
theorem isoperimetry_side {d : ℕ} (hd : 0 < d) {A : Finset (Site d)} (hA : A.Nonempty) {L : ℝ} (hL : 0 < L)
    (hcard : (A.card : ℝ) ≤ L ^ d) :
    2 * d * (A.card : ℝ) ≤ L * bdry A ∧
      (2 * d * (A.card : ℝ) = L * bdry A → ∃ l : ℕ, (l : ℝ) = L ∧ ∃ x, A = cube l x) := by
  obtain ⟨h1, h2⟩ := card_le_sum_proj d A hA L hL hcard
  have h3 : 2 * ∑ i, (proj i A).card ≤ bdry A := by
    rw [bdry_eq_sum_ends, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := card_proj_le_ends A i
    omega
  have h3' : 2 * ∑ i, ((proj i A).card : ℝ) ≤ bdry A := by exact_mod_cast h3
  have h4 : L * (2 * ∑ i, ((proj i A).card : ℝ)) ≤ L * bdry A := mul_le_mul_of_nonneg_left h3' hL.le
  refine ⟨by linarith, fun heq => ?_⟩
  have e1 : d * (A.card : ℝ) = L * ∑ i, ((proj i A).card : ℝ) := by linarith
  have e2 : 2 * ∑ i, (proj i A).card = bdry A := by
    have h5 : 2 * ∑ i, ((proj i A).card : ℝ) = bdry A := mul_left_cancel₀ hL.ne' (by linarith)
    exact_mod_cast h5
  obtain ⟨B, hB, hAB⟩ := h2 e1
  -- the side is an integer
  set l : ℕ := (B ⟨0, hd⟩).card with hldef
  have hlL : (l : ℝ) = L := hB _
  have hBl : ∀ i, (B i).card = l := fun i => by
    have h5 : ((B i).card : ℝ) = l := (hB i).trans hlL.symm
    exact_mod_cast h5
  refine ⟨l, hlL, ?_⟩
  -- every line has exactly one upper end
  have e3 : ∀ i, (proj i A).card = (ends (e i) A).card := by
    rw [bdry_eq_sum_ends, Finset.mul_sum] at e2
    have h5 := (Finset.sum_eq_sum_iff_of_le fun i _ => (by
      have := card_proj_le_ends A i; omega :
        2 * (proj i A).card ≤ (ends (e i) A).card + (ends (-e i) A).card)).1 e2
    intro i
    have h6 := h5 i (Finset.mem_univ i)
    have := card_proj_le_ends A i
    omega
  have hinj : ∀ i, ∀ x ∈ ends (e i) A, ∀ x' ∈ ends (e i) A,
      Function.update x i 0 = Function.update x' i 0 → x = x' := by
    intro i
    have h4 := image_ends A i (Or.inl rfl)
    rw [one_smul] at h4
    have h5 : ((ends (e i) A).image fun x => Function.update x i 0).card = (ends (e i) A).card := by
      rw [h4, e3]
    have h6 := Finset.card_image_iff.1 h5
    exact fun x hx x' hx' h => h6 (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hx') h
  obtain ⟨y, hy⟩ := hA
  have hyB : ∀ i, y i ∈ B i := by rw [hAB, Fintype.mem_piFinset] at hy; exact hy
  -- hence every factor is an interval
  have hint : ∀ i, ∃ m : ℤ, B i = Finset.Ico m (m + l) := by
    intro i
    have hne : (B i).Nonempty := ⟨y i, hyB i⟩
    set m := (B i).min' hne with hm
    set t := (B i).max' hne with ht
    have hupd : ∀ b ∈ B i, Function.update y i b ∈ A := fun b hb => by
      rw [hAB, Fintype.mem_piFinset]
      intro j
      by_cases h : j = i
      · subst h; rw [Function.update_self]; exact hb
      · rw [Function.update_of_ne h]; exact hyB j
    have hstep : ∀ b ∈ B i, b ≠ t → b + 1 ∈ B i := by
      intro b hb hbt
      by_contra hcon
      have hend : ∀ b' ∈ B i, b' + 1 ∉ B i → Function.update y i b' ∈ ends (e i) A := by
        intro b' hb' hb'1
        refine Finset.mem_filter.2 ⟨hupd b' hb', fun h => hb'1 ?_⟩
        rw [hAB, Fintype.mem_piFinset] at h
        have := h i
        simpa [e] using this
      have h4 := hinj i _ (hend b hb hcon) _ (hend t ((B i).max'_mem hne) fun h => by
        have := (B i).le_max' _ h; omega) (by
        rw [Function.update_idem, Function.update_idem])
      have h5 := congrFun h4 i
      rw [Function.update_self, Function.update_self] at h5
      exact hbt h5
    have hall : ∀ b, m ≤ b → b ≤ t → b ∈ B i := by
      have h5 : ∀ n : ℕ, m + n ≤ t → m + n ∈ B i := by
        intro n
        induction n with
        | zero => intro _; simpa using (B i).min'_mem hne
        | succ n ih =>
          intro hb
          push_cast at hb ⊢
          rw [← add_assoc]
          exact hstep _ (ih (by omega)) (by omega)
      intro b hmb hbt
      have h6 := h5 (b - m).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
      rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h6
    have hIcc : B i = Finset.Icc m t := by
      ext b
      rw [Finset.mem_Icc]
      exact ⟨fun hb => ⟨(B i).min'_le _ hb, (B i).le_max' _ hb⟩, fun hb => hall b hb.1 hb.2⟩
    refine ⟨m, ?_⟩
    have h6 : ((B i).card : ℤ) = l := by exact_mod_cast hBl i
    have hmt : m ≤ t := (B i).min'_le _ ((B i).max'_mem hne)
    rw [hIcc, Int.card_Icc] at h6
    rw [hIcc]
    ext b
    rw [Finset.mem_Icc, Finset.mem_Ico]
    omega
  choose m hm using hint
  exact ⟨m, by rw [hAB, cube]; congr 1; funext i; exact hm i⟩

/-- **The isoperimetric inequality.** Every finite nonempty set `A ⊂ Z^d`, `d ≥ 1`, satisfies `|∂A| ≥ 2d |A|^((d-1)/d)`, and equality
holds only if `A` is a translate of a cube `{0, …, m-1}^d`. -/
theorem boundary_ge {d : ℕ} (hd : 0 < d) {A : Finset (Site d)} (hA : A.Nonempty) :
    2 * d * (A.card : ℝ) ^ (((d : ℝ) - 1) / d) ≤ bdry A ∧
      ((bdry A : ℝ) = 2 * d * (A.card : ℝ) ^ (((d : ℝ) - 1) / d) → ∃ (m : ℕ) (x : Site d), A = cube m x) := by
  have ha : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 hA
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  set L : ℝ := (A.card : ℝ) ^ ((d : ℝ)⁻¹) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos ha _
  have hLd : L ^ d = A.card := Real.rpow_inv_natCast_pow ha.le hd.ne'
  have hLp : L * (A.card : ℝ) ^ (((d : ℝ) - 1) / d) = A.card := by
    rw [hLdef, ← Real.rpow_add ha]
    have : (d : ℝ)⁻¹ + ((d : ℝ) - 1) / d = 1 := by field_simp; ring
    rw [this, Real.rpow_one]
  obtain ⟨h1, h2⟩ := isoperimetry_side hd hA hL hLd.ge
  constructor
  · refine le_of_mul_le_mul_left ?_ hL
    calc L * (2 * d * (A.card : ℝ) ^ (((d : ℝ) - 1) / d)) = 2 * d * (L * (A.card : ℝ) ^ (((d : ℝ) - 1) / d)) := by ring
      _ = 2 * d * A.card := by rw [hLp]
      _ ≤ _ := h1
  · intro heq
    obtain ⟨m, -, x, hx⟩ := h2 (by rw [heq]; linear_combination (-(2 * d : ℝ)) * hLp)
    exact ⟨m, x, hx⟩

/-- Sets with at most `l^d` sites have `l |∂A| ≥ 2d |A|`, with equality only for the cubes of side `l`, because
`|A|^((d-1)/d) ≥ |A| / l` with equality only for `|A| = l^d`. -/
theorem isoperimetry {d : ℕ} {A : Finset (Site d)} (hA : A.Nonempty) {l : ℕ} (hl : 0 < l)
    (hcard : A.card ≤ l ^ d) :
    2 * d * A.card ≤ l * bdry A ∧ (2 * d * A.card = l * bdry A → ∃ x, A = cube l x) := by
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · subst h0
    refine ⟨by simp, fun _ => ?_⟩
    obtain ⟨x, hx⟩ := hA
    refine ⟨x, ?_⟩
    ext y
    rw [mem_cube, Subsingleton.elim y x]
    exact ⟨fun _ i => i.elim0, fun _ => hx⟩
  have ha : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 hA
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨h1, h2⟩ := boundary_ge hd hA
  set s : ℝ := (A.card : ℝ) ^ (((d : ℝ) - 1) / d) with hs
  set L : ℝ := (A.card : ℝ) ^ ((d : ℝ)⁻¹) with hLdef
  have hs0 : 0 < s := Real.rpow_pos_of_pos ha _
  have hLd : L ^ d = A.card := Real.rpow_inv_natCast_pow ha.le hd.ne'
  have hLs : L * s = A.card := by
    rw [hLdef, hs, ← Real.rpow_add ha]
    have : (d : ℝ)⁻¹ + ((d : ℝ) - 1) / d = 1 := by field_simp; ring
    rw [this, Real.rpow_one]
  have hLl : L ≤ l := by
    refine le_of_pow_le_pow_left₀ hd.ne' hl'.le ?_
    rw [hLd]; exact_mod_cast hcard
  have h3 : (A.card : ℝ) ≤ l * s := by rw [← hLs]; exact mul_le_mul_of_nonneg_right hLl hs0.le
  have h4 : l * (2 * d * s) ≤ l * (bdry A : ℝ) := mul_le_mul_of_nonneg_left h1 hl'.le
  have h5 : 2 * d * (A.card : ℝ) ≤ 2 * d * (l * s) := by gcongr
  constructor
  · have h6 : 2 * d * (A.card : ℝ) ≤ l * (bdry A : ℝ) := by linarith
    exact_mod_cast h6
  · intro heq
    have heq' : 2 * d * (A.card : ℝ) = l * (bdry A : ℝ) := by exact_mod_cast heq
    have h6 : (bdry A : ℝ) = 2 * d * s := mul_left_cancel₀ hl'.ne' (by linarith)
    have h7 : (A.card : ℝ) = l * s := by
      have h8 : 2 * d * (A.card : ℝ) = 2 * d * (l * s) := by linarith
      exact mul_left_cancel₀ (by positivity : (2 * d : ℝ) ≠ 0) h8
    obtain ⟨m, x, hx⟩ := h2 h6
    have h8 : L = l := mul_right_cancel₀ hs0.ne' (hLs.trans h7)
    have h9 : m ^ d = l ^ d := by
      have h10 : ((A.card : ℕ) : ℝ) = (l : ℝ) ^ d := by rw [← hLd, h8]
      rw [hx, card_cube] at h10
      exact_mod_cast h10
    exact ⟨x, by rw [hx, Nat.pow_left_injective hd.ne' h9]⟩

/-- The boundary of a cube, `|∂C| = 2d l^(d-1)`, in the form `l |∂C| = 2d l^d`. -/
lemma bdry_cube {d l : ℕ} (hl : 0 < l) (x : Site d) : l * bdry (cube l x) = 2 * d * l ^ d := by
  have h1 : ∀ (i : Fin d) (c : ℤ), c = 1 ∨ c = -1 → l * (ends (c • e i) (cube l x)).card = l ^ d := by
    intro i c hc
    -- the ends form a layer of the cube
    have h2 : ends (c • e i) (cube l x) = Fintype.piFinset fun j =>
        if j = i then {if c = 1 then x i + l - 1 else x i} else Finset.Ico (x j) (x j + l) := by
      ext y
      rw [ends, Finset.mem_filter, mem_cube, mem_cube, Fintype.mem_piFinset]
      have h3 : ∀ j, (y + c • e i) j = y j + if j = i then c else 0 := fun j => by
        by_cases h : j = i
        · subst h; simp [e]
        · simp [e, h]
      simp only [h3]
      constructor
      · rintro ⟨hy, hn⟩ j
        by_cases h : j = i
        · subst h
          simp only [ite_true, Finset.mem_singleton]
          by_contra hcon
          refine hn fun k => ?_
          by_cases hk : k = j
          · subst hk
            have := hy k
            simp only [ite_true]
            rcases hc with rfl | rfl
            · simp only [ite_true] at hcon; omega
            · simp at hcon; omega
          · simp only [hk, ite_false, add_zero]; exact hy k
        · simp only [h, ite_false, Finset.mem_Ico]; exact hy j
      · intro hy
        have hyi := hy i
        simp only [ite_true, Finset.mem_singleton] at hyi
        refine ⟨fun j => ?_, fun hn => ?_⟩
        · by_cases h : j = i
          · subst h
            rcases hc with rfl | rfl
            · simp only [ite_true] at hyi; omega
            · simp at hyi; omega
          · have := hy j
            simp only [h, ite_false, Finset.mem_Ico] at this; exact this
        · have := hn i
          simp only [ite_true] at this
          rcases hc with rfl | rfl
          · simp only [ite_true] at hyi; omega
          · simp at hyi; omega
    rw [h2, Fintype.card_piFinset]
    have h3 : ∀ j : Fin d, (if j = i then ({if c = 1 then x i + l - 1 else x i} : Finset ℤ)
        else Finset.Ico (x j) (x j + l)).card = if j = i then 1 else l := fun j => by
      by_cases h : j = i <;> simp [h]
    simp only [h3]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, ← pow_succ', Nat.sub_add_cancel (Fin.pos i)]
  rw [bdry_eq_sum_ends, Finset.mul_sum]
  have h4 : ∀ i : Fin d, l * ((ends (e i) (cube l x)).card + (ends (-e i) (cube l x)).card) =
      2 * l ^ d := fun i => by
    have h5 := h1 i 1 (Or.inl rfl)
    have h6 := h1 i (-1) (Or.inr rfl)
    rw [one_smul] at h5
    rw [neg_one_smul] at h6
    rw [mul_add, h5, h6]; ring
  rw [Finset.sum_congr rfl fun i _ => h4 i]
  simp; ring

end Iso

/-! ### Translations and connected sets -/

section Translate

variable {d : ℕ}

lemma mem_cube_self {l : ℕ} (hl : 0 < l) (x : Site d) : x ∈ cube l x :=
  mem_cube.2 fun i => ⟨le_rfl, by have : (0 : ℤ) < l := by exact_mod_cast hl
                                  linarith⟩

lemma cube_injective {l : ℕ} (hl : 0 < l) : Function.Injective (cube (d := d) l) := by
  intro x y h
  have h1 : x ∈ cube l y := h ▸ mem_cube_self hl x
  have h2 : y ∈ cube l x := h.symm ▸ mem_cube_self hl y
  rw [mem_cube] at h1 h2
  funext i
  exact le_antisymm (h2 i).1 (h1 i).1

/-- Translation of a set of sites. -/
def tr (a : Site d) (A : Finset (Site d)) : Finset (Site d) := A.map (Equiv.addRight a).toEmbedding

lemma mem_tr {a y : Site d} {A : Finset (Site d)} : y ∈ tr a A ↔ y - a ∈ A := by
  rw [tr, Finset.mem_map_equiv]; rfl

lemma add_mem_tr {a y : Site d} {A : Finset (Site d)} : y + a ∈ tr a A ↔ y ∈ A := by
  rw [mem_tr, add_sub_cancel_right]

lemma card_tr (a : Site d) (A : Finset (Site d)) : (tr a A).card = A.card := Finset.card_map _

lemma tr_tr (a b : Site d) (A : Finset (Site d)) : tr a (tr b A) = tr (b + a) A := by
  ext y; rw [mem_tr, mem_tr, mem_tr, sub_sub, add_comm]

lemma tr_zero (A : Finset (Site d)) : tr 0 A = A := by ext y; rw [mem_tr, sub_zero]

lemma tr_injective (a : Site d) : Function.Injective (tr a) := by
  intro A B h
  have := congrArg (tr (-a)) h
  rwa [tr_tr, tr_tr, add_neg_cancel, tr_zero, tr_zero] at this

lemma tr_subset {a : Site d} {A B : Finset (Site d)} : tr a A ⊆ tr a B ↔ A ⊆ B :=
  Finset.map_subset_map

lemma adj_add {x y : Site d} (a : Site d) : Adj (x + a) (y + a) ↔ Adj x y := by
  constructor
  · rintro ⟨i, h | h⟩
    · have h1 : y + a = (x + e i) + a := by rw [h]; abel
      exact ⟨i, Or.inl (add_right_cancel h1)⟩
    · have h1 : y + a = (x - e i) + a := by rw [h]; abel
      exact ⟨i, Or.inr (add_right_cancel h1)⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inl (by abel)⟩
    · exact ⟨i, Or.inr (by abel)⟩

lemma inc_tr (a : Site d) (A B : Finset (Site d)) : inc (tr a A) (tr a B) ↔ inc A B := by
  constructor
  · rintro (h | ⟨x, hx, y, hy, h⟩)
    · exact Or.inl (tr_injective a h)
    · refine Or.inr ⟨x - a, mem_tr.1 hx, y - a, mem_tr.1 hy, h.imp (fun h => by rw [h]) fun h => ?_⟩
      rwa [← adj_add a, sub_add_cancel, sub_add_cancel]
  · rintro (h | ⟨x, hx, y, hy, h⟩)
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨x + a, add_mem_tr.2 hx, y + a, add_mem_tr.2 hy,
        h.imp (fun h => by rw [h]) (adj_add a).2⟩

lemma bdry_tr (a : Site d) (A : Finset (Site d)) : bdry (tr a A) = bdry A := by
  rw [bdry, tr, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ v, (Equiv.addRight a).toEmbedding x + v ∈ tr a A ↔ x + v ∈ A := fun v => by
    rw [mem_tr]
    have : (Equiv.addRight a).toEmbedding x + v - a = x + v := by
      show x + a + v - a = x + v; abel
    rw [this]
  have h2 : (Equiv.addRight a).toEmbedding x - e i ∈ tr a A ↔ x - e i ∈ A := by
    rw [sub_eq_add_neg, sub_eq_add_neg]; exact h1 _
  have h3 := h1 (e i)
  rw [tr] at h2 h3
  simp only [h2, h3]

lemma reach_tr {a : Site d} {A : Finset (Site d)} {x y : Site d} (h : Reach A x y) :
    Reach (tr a A) (x + a) (y + a) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact ih.tail ⟨add_mem_tr.2 hbc.1, add_mem_tr.2 hbc.2.1, (adj_add a).2 hbc.2.2⟩

lemma conn_tr {a : Site d} {A : Finset (Site d)} (h : Conn A) : Conn (tr a A) := by
  refine ⟨h.1.map, fun x hx y hy => ?_⟩
  have := reach_tr (a := a) (h.2 _ (mem_tr.1 hx) _ (mem_tr.1 hy))
  rwa [sub_add_cancel, sub_add_cancel] at this

lemma cube_tr (l : ℕ) (a x : Site d) : tr a (cube l x) = cube l (x + a) := by
  ext y
  rw [mem_tr, mem_cube, mem_cube]
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply, Pi.add_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A path of nearest neighbours takes all intermediate values in every coordinate. -/
lemma Reach.exists_coord {A : Finset (Site d)} {x y : Site d} (hx : x ∈ A) (h : Reach A x y)
    (i : Fin d) (c : ℤ) (hc : (x i ≤ c ∧ c ≤ y i) ∨ (y i ≤ c ∧ c ≤ x i)) : ∃ z ∈ A, z i = c := by
  induction h with
  | refl => exact ⟨x, hx, by omega⟩
  | @tail b y' _ hbc ih =>
    have h1 : b i ≤ y' i + 1 ∧ y' i ≤ b i + 1 := by
      obtain ⟨-, -, j, h | h⟩ := hbc <;> rw [h] <;> by_cases hj : i = j
      · subst hj; simp only [e, Pi.add_apply, Pi.single_eq_same]; omega
      · simp [e, Pi.single_eq_of_ne hj]
      · subst hj; simp only [e, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [e, Pi.single_eq_of_ne hj]
    by_cases h2 : c = y' i
    · exact ⟨y', hbc.2.1, h2.symm⟩
    · exact ih (by omega)

/-- A connected set of `n` sites extends over fewer than `n` lattice spacings in every direction. -/
lemma Conn.coord_le {A : Finset (Site d)} (hA : Conn A) {x y : Site d} (hx : x ∈ A) (hy : y ∈ A)
    (i : Fin d) : y i - x i < A.card := by
  by_contra hcon
  have h1 : Finset.Icc (x i) (y i) ⊆ A.image fun z => z i := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    obtain ⟨z, hz, hzc⟩ := (hA.2 x hx y hy).exists_coord hx i c (Or.inl hc)
    exact Finset.mem_image.2 ⟨z, hz, hzc⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [Int.card_Icc] at h2
  omega

/-- The box `{-n, …, n}^d`. -/
def siteBall (d n : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

lemma Conn.subset_siteBall {A : Finset (Site d)} (hA : Conn A) (h0 : (0 : Site d) ∈ A) {n : ℕ}
    (hn : A.card ≤ n) : A ⊆ siteBall d n := by
  intro y hy
  rw [siteBall, Fintype.mem_piFinset]
  intro i
  have h1 := hA.coord_le h0 hy i
  have h2 := hA.coord_le hy h0 i
  rw [Pi.zero_apply] at h1 h2
  rw [Finset.mem_Icc]
  omega
lemma mem_clus {V : Finset (Site d)} {X : ℕ} {B : Finset (Site d)} :
    B ∈ clus V X ↔ B ⊆ V ∧ Conn B ∧ B.card ≤ X := mem_clusWith

/-- Cubes are connected. -/
lemma conn_cube {l : ℕ} (hl : 0 < l) (x : Site d) : Conn (cube l x) := by
  have hx := mem_cube_self hl x
  -- every site is connected with the corner
  have key : ∀ (n : ℕ) (y : Site d), y ∈ cube l x → ∑ i, (y i - x i).toNat = n → Reach (cube l x) x y := by
    intro n
    induction n with
    | zero =>
      intro y hy hsum
      have h1 : y = x := by
        funext i
        have h2 := (Finset.sum_eq_zero_iff.1 hsum) i (Finset.mem_univ i)
        have h3 := (mem_cube.1 hy i).1
        omega
      rw [h1]; exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro y hy hsum
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact n.succ_ne_zero)
      have hyi : x i < y i := by
        by_contra h
        exact hi (Int.toNat_of_nonpos (by omega))
      have hy' : y - e i ∈ cube l x := by
        rw [mem_cube] at hy ⊢
        intro j
        have h1 := hy j
        by_cases hj : j = i
        · subst hj; simp only [e, Pi.sub_apply, Pi.single_eq_same]; omega
        · simpa [e, Pi.single_eq_of_ne hj] using h1
      have hsum' : ∑ j, ((y - e i) j - x j).toNat = n := by
        have h2 : ∑ j, (y j - x j).toNat = ∑ j, (((y - e i) j - x j).toNat + if j = i then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = i
          · subst hj; simp only [e, Pi.sub_apply, Pi.single_eq_same, ite_true]; omega
          · simp [e, hj]
        rw [h2, Finset.sum_add_distrib] at hsum
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
        omega
      exact (ih _ hy' hsum').tail ⟨hy', hy, i, Or.inl (by abel)⟩
  exact ⟨⟨x, hx⟩, fun y hy z hz => (key _ y hy rfl).symm.trans (key _ z hz rfl)⟩

end Translate

/-! ## 4. The logarithm of the partition function as a power series in all activities

Power series in the variables `X_g`, one for each particle `g`. -/

section FormalLog

variable {P : Type*}

open MvPowerSeries

/-- **The logarithm of a power series** with the constant term one, from `ln (1 + x) = x - x²/2 + x³/3 - …`. A coefficient
of the order `n` gets contributions from the first `n` terms only. -/
noncomputable def plog (F : MvPowerSeries P ℝ) : MvPowerSeries P ℝ := fun m =>
  ∑ k ∈ Finset.range m.degree, (-1) ^ k / ((k : ℝ) + 1) * coeff m ((F - 1) ^ (k + 1))

/-- **The exponential of a power series** without constant term. -/
noncomputable def pexp (A : MvPowerSeries P ℝ) : MvPowerSeries P ℝ := fun m =>
  ∑ k ∈ Finset.range (m.degree + 1), ((k.factorial : ℝ))⁻¹ * coeff m (A ^ k)

lemma coeff_plog (F : MvPowerSeries P ℝ) (m : P →₀ ℕ) :
    coeff m (plog F) = ∑ k ∈ Finset.range m.degree, (-1) ^ k / ((k : ℝ) + 1) * coeff m ((F - 1) ^ (k + 1)) := rfl

lemma coeff_pexp (A : MvPowerSeries P ℝ) (m : P →₀ ℕ) :
    coeff m (pexp A) = ∑ k ∈ Finset.range (m.degree + 1), ((k.factorial : ℝ))⁻¹ * coeff m (A ^ k) := rfl

/-- Powers of a series without constant term start late. -/
lemma coeff_pow_mul_eq_zero {G : MvPowerSeries P ℝ} (hG : constantCoeff G = 0) (A : MvPowerSeries P ℝ) {m : P →₀ ℕ} {n : ℕ}
    (h : m.degree < n) : coeff m (G ^ n * A) = 0 := by
  refine coeff_of_lt_order (lt_of_lt_of_le ?_ ((le_order_pow_of_constantCoeff_eq_zero n hG).trans
    (le_self_add.trans le_order_mul)))
  exact_mod_cast h

lemma coeff_pow_eq_zero {G : MvPowerSeries P ℝ} (hG : constantCoeff G = 0) {m : P →₀ ℕ} {n : ℕ} (h : m.degree < n) :
    coeff m (G ^ n) = 0 := by
  rw [← mul_one (G ^ n)]; exact coeff_pow_mul_eq_zero hG 1 h

lemma degree_add_single (m : P →₀ ℕ) (i : P) : (m + Finsupp.single i 1).degree = m.degree + 1 := by
  rw [map_add, Finsupp.degree_single]

lemma coeff_zero_plog (F : MvPowerSeries P ℝ) : constantCoeff (plog F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_plog, map_zero, Finset.range_zero, Finset.sum_empty]

lemma coeff_zero_pexp (A : MvPowerSeries P ℝ) : constantCoeff (pexp A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pexp, map_zero, zero_add, Finset.sum_range_one, pow_zero, coeff_zero_one]
  simp

/-- **The derivative of the logarithm.** -/
lemma pderiv_plog {F : MvPowerSeries P ℝ} (hF : constantCoeff F = 1) (i : P) :
    pderiv i (plog F) = pderiv i F * F⁻¹ := by
  have hG : constantCoeff (1 - F) = 0 := by rw [map_sub, map_one, hF, sub_self]
  have hF0 : constantCoeff F ≠ 0 := by rw [hF]; exact one_ne_zero
  ext m
  -- the terms of the series
  have h1 : coeff m (pderiv i (plog F)) = ∑ k ∈ Finset.range (m.degree + 1), coeff m ((1 - F) ^ k * pderiv i F) := by
    rw [coeff_pderiv, coeff_plog, degree_add_single, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : (-1) ^ k / ((k : ℝ) + 1) * coeff (m + Finsupp.single i 1) ((F - 1) ^ (k + 1)) * ((m i : ℝ) + 1) =
        (-1) ^ k / ((k : ℝ) + 1) * coeff m (pderiv i ((F - 1) ^ (k + 1))) := by rw [coeff_pderiv]; ring
    have h3 : pderiv i ((F - 1) ^ (k + 1)) = C ((k : ℝ) + 1) * ((F - 1) ^ k * pderiv i F) := by
      rw [pderiv_pow, map_sub, pderiv_one, sub_zero, Nat.add_sub_cancel, map_add, map_natCast, map_one]; push_cast; ring
    have h4 : (1 - F) ^ k = C ((-1 : ℝ) ^ k) * (F - 1) ^ k := by
      rw [map_pow, map_neg, map_one, ← mul_pow]; congr 1; ring
    rw [h2, h3, coeff_C_mul, h4, mul_assoc, coeff_C_mul, ← mul_assoc]
    congr 1; field_simp
  -- the geometric series
  have h2 : pderiv i F * F⁻¹ = (∑ k ∈ Finset.range (m.degree + 1), (1 - F) ^ k) * pderiv i F +
      (1 - F) ^ (m.degree + 1) * (pderiv i F * F⁻¹) := by
    have h3 : (∑ k ∈ Finset.range (m.degree + 1), (1 - F) ^ k) * F = 1 - (1 - F) ^ (m.degree + 1) := by
      have := geom_sum_mul_neg (1 - F) (m.degree + 1)
      rwa [sub_sub_cancel] at this
    have h4 : F * F⁻¹ = 1 := MvPowerSeries.mul_inv_cancel F hF0
    calc pderiv i F * F⁻¹ = (1 - (1 - F) ^ (m.degree + 1)) * (pderiv i F * F⁻¹) +
          (1 - F) ^ (m.degree + 1) * (pderiv i F * F⁻¹) := by ring
      _ = (∑ k ∈ Finset.range (m.degree + 1), (1 - F) ^ k) * pderiv i F * (F * F⁻¹) +
          (1 - F) ^ (m.degree + 1) * (pderiv i F * F⁻¹) := by rw [← h3]; ring
      _ = _ := by rw [h4, mul_one]
  rw [h1, h2, map_add, coeff_pow_mul_eq_zero hG _ (Nat.lt_succ_self _), add_zero, Finset.sum_mul, map_sum]

/-- **The derivative of the exponential.** -/
lemma pderiv_pexp {A : MvPowerSeries P ℝ} (hA : constantCoeff A = 0) (i : P) :
    pderiv i (pexp A) = pderiv i A * pexp A := by
  classical
  ext m
  have h1 : coeff m (pderiv i (pexp A)) =
      ∑ k ∈ Finset.range (m.degree + 1), ((k.factorial : ℝ))⁻¹ * coeff m (A ^ k * pderiv i A) := by
    rw [coeff_pderiv, coeff_pexp, degree_add_single, Finset.sum_mul, Finset.sum_range_succ']
    have h2 : ((Nat.factorial 0 : ℝ))⁻¹ * coeff (m + Finsupp.single i 1) (A ^ 0) * ((m i : ℝ) + 1) = 0 := by
      have h3 : m + Finsupp.single i 1 ≠ 0 := fun h => by
        have := degree_add_single m i
        rw [h, map_zero] at this; omega
      rw [pow_zero, coeff_one, ite_eq_right h3, mul_zero, zero_mul]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : pderiv i (A ^ (k + 1)) = C ((k : ℝ) + 1) * (A ^ k * pderiv i A) := by
      rw [pderiv_pow, Nat.add_sub_cancel, map_add, map_natCast, map_one]; push_cast; ring
    have h4 : (((k + 1).factorial : ℝ))⁻¹ * coeff (m + Finsupp.single i 1) (A ^ (k + 1)) * ((m i : ℝ) + 1) =
        (((k + 1).factorial : ℝ))⁻¹ * coeff m (pderiv i (A ^ (k + 1))) := by rw [coeff_pderiv]; ring
    rw [h4, h3, coeff_C_mul, ← mul_assoc]
    congr 1
    rw [Nat.factorial_succ]; push_cast; field_simp
  have h2 : coeff m (pderiv i A * pexp A) =
      ∑ k ∈ Finset.range (m.degree + 1), ((k.factorial : ℝ))⁻¹ * coeff m (A ^ k * pderiv i A) := by
    -- the sum up to a common order
    have h3 : ∀ b : P →₀ ℕ, b.degree ≤ m.degree → coeff b (pexp A) =
        ∑ k ∈ Finset.range (m.degree + 1), ((k.factorial : ℝ))⁻¹ * coeff b (A ^ k) := fun b hb => by
      rw [coeff_pexp]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      rw [coeff_pow_eq_zero hA (by rw [Finset.mem_range] at hk; omega), mul_zero]
    rw [coeff_mul]
    have h4 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, coeff p.1 (pderiv i A) * coeff p.2 (pexp A) =
        ∑ k ∈ Finset.range (m.degree + 1), ((k.factorial : ℝ))⁻¹ * (coeff p.1 (pderiv i A) * coeff p.2 (A ^ k)) := by
      intro p hp
      have h5 : p.2.degree ≤ m.degree := by
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_add]; omega
      rw [h3 p.2 h5, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl h4, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (A ^ k), coeff_mul, Finset.mul_sum]
  rw [h1, h2]

/-- **The exponential of the logarithm.** -/
lemma pexp_plog {F : MvPowerSeries P ℝ} (hF : constantCoeff F = 1) : pexp (plog F) = F := by
  have hF0 : constantCoeff F ≠ 0 := by rw [hF]; exact one_ne_zero
  have h1 : F * F⁻¹ = 1 := MvPowerSeries.mul_inv_cancel F hF0
  have h2 : pexp (plog F) * F⁻¹ = 1 := by
    refine pderiv.ext (fun i => ?_) ?_
    · rw [Derivation.leibniz, pderiv_pexp (coeff_zero_plog F), pderiv_plog hF, pderiv_inv', pderiv_one, smul_eq_mul, smul_eq_mul]
      ring
    · rw [map_mul, coeff_zero_pexp, constantCoeff_inv, hF, map_one]; norm_num
  calc pexp (plog F) = pexp (plog F) * (F * F⁻¹) := by rw [h1, mul_one]
    _ = pexp (plog F) * F⁻¹ * F := by ring
    _ = F := by rw [h2, one_mul]

/-- **The logarithm of a product.** -/
lemma plog_mul {F G : MvPowerSeries P ℝ} (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    plog (F * G) = plog F + plog G := by
  have hFG : constantCoeff (F * G) = 1 := by rw [map_mul, hF, hG, one_mul]
  have hF0 : constantCoeff F ≠ 0 := by rw [hF]; exact one_ne_zero
  have hG0 : constantCoeff G ≠ 0 := by rw [hG]; exact one_ne_zero
  have h1 : F * F⁻¹ = 1 := MvPowerSeries.mul_inv_cancel F hF0
  have h2 : G * G⁻¹ = 1 := MvPowerSeries.mul_inv_cancel G hG0
  refine pderiv.ext (fun i => ?_) (by rw [map_add, coeff_zero_plog, coeff_zero_plog, coeff_zero_plog, add_zero])
  · rw [map_add, pderiv_plog hFG, pderiv_plog hF, pderiv_plog hG, Derivation.leibniz, MvPowerSeries.mul_inv_rev, smul_eq_mul,
      smul_eq_mul]
    calc (F * pderiv i G + G * pderiv i F) * (G⁻¹ * F⁻¹) =
          pderiv i G * G⁻¹ * (F * F⁻¹) + pderiv i F * F⁻¹ * (G * G⁻¹) := by ring
      _ = _ := by rw [h1, h2]; ring

lemma plog_one : plog (1 : MvPowerSeries P ℝ) = 0 := by
  ext m
  rw [coeff_plog]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [sub_self, zero_pow (Nat.succ_ne_zero k), map_zero, mul_zero]

/-! ### Series without negative coefficients -/

/-- The series has no negative coefficients. -/
def Nn (F : MvPowerSeries P ℝ) : Prop := ∀ m, 0 ≤ coeff m F

lemma Nn.add {F G : MvPowerSeries P ℝ} (hF : Nn F) (hG : Nn G) : Nn (F + G) := fun m => by
  rw [map_add]; exact add_nonneg (hF m) (hG m)

lemma Nn.mul {F G : MvPowerSeries P ℝ} (hF : Nn F) (hG : Nn G) : Nn (F * G) := fun m => by
  classical
  rw [coeff_mul]; exact Finset.sum_nonneg fun p _ => mul_nonneg (hF _) (hG _)

lemma nn_one : Nn (1 : MvPowerSeries P ℝ) := fun m => by
  classical
  rw [coeff_one]; split_ifs <;> norm_num

lemma nn_X (g : P) : Nn (X g : MvPowerSeries P ℝ) := fun m => by
  classical
  rw [coeff_X]; split_ifs <;> norm_num

lemma Nn.pow {F : MvPowerSeries P ℝ} (hF : Nn F) (n : ℕ) : Nn (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact nn_one
  | succ n ih => rw [pow_succ]; exact ih.mul hF

/-- `-ln (1 - U) = U + U²/2 + U³/3 + …` has no negative coefficients if `U` has none. -/
lemma nn_neg_plog {U : MvPowerSeries P ℝ} (hU : Nn U) : Nn (-plog (1 - U)) := fun m => by
  rw [map_neg, coeff_plog, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun k _ => ?_
  have h1 : (1 - U - 1) ^ (k + 1) = C ((-1 : ℝ) ^ (k + 1)) * U ^ (k + 1) := by
    rw [map_pow, map_neg, map_one, ← mul_pow]; congr 1; ring
  have h2 : ((-1 : ℝ)) ^ k * (-1) ^ (k + 1) = -1 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  rw [h1, coeff_C_mul]
  have h3 : -((-1) ^ k / ((k : ℝ) + 1) * ((-1) ^ (k + 1) * coeff m (U ^ (k + 1)))) =
      -((-1 : ℝ) ^ k * (-1) ^ (k + 1)) * (coeff m (U ^ (k + 1)) / ((k : ℝ) + 1)) := by ring
  rw [h3, h2, neg_neg, one_mul]
  exact div_nonneg (hU.pow _ m) (by positivity)

/-- A series whose logarithm has no negative coefficients has none itself. -/
lemma nn_of_plog {Q : MvPowerSeries P ℝ} (hQ : constantCoeff Q = 1) (h : Nn (plog Q)) : Nn Q := by
  rw [← pexp_plog hQ]
  intro m
  rw [coeff_pexp]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (h.pow k m)

end FormalLog

section Evaluation

variable {P : Type*}

open MvPowerSeries

/-! ### Values of power series -/

/-- The monomial `w^m`, the product of the powers `w_g^{m_g}`. -/
noncomputable def mon {R : Type*} [CommMonoid R] (w : P → R) (m : P →₀ ℕ) : R := m.prod fun g k => w g ^ k

lemma mon_zero {R : Type*} [CommMonoid R] (w : P → R) : mon w 0 = 1 := Finsupp.prod_zero_index

lemma mon_add {R : Type*} [CommMonoid R] (w : P → R) (m n : P →₀ ℕ) : mon w (m + n) = mon w m * mon w n := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

lemma mon_single {R : Type*} [CommMonoid R] (w : P → R) (g : P) : mon w (Finsupp.single g 1) = w g := by
  rw [mon, Finsupp.prod_single_index (h := fun g k => w g ^ k) (pow_zero _), pow_one]

lemma mon_nonneg {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) (m : P →₀ ℕ) : 0 ≤ mon r m :=
  Finset.prod_nonneg fun g _ => pow_nonneg (hr g) _

lemma mon_ofReal (r : P → ℝ) (m : P →₀ ℕ) : mon (fun g => (r g : ℂ)) m = ((mon r m : ℝ) : ℂ) := by
  rw [mon, mon, Finsupp.prod, Finsupp.prod]; push_cast; rfl

lemma norm_mon_le {r : P → ℝ} {w : P → ℂ} (hw : ∀ g, ‖w g‖ ≤ r g) (m : P →₀ ℕ) : ‖mon w m‖ ≤ mon r m := by
  rw [mon, mon, Finsupp.prod, Finsupp.prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun g _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hw g) _

/-- The modulus of a term. -/
noncomputable def trm (F : MvPowerSeries P ℝ) (r : P → ℝ) (m : P →₀ ℕ) : ℝ := |coeff m F| * mon r m

/-- The series converges absolutely for all activities with `|w_g| ≤ r_g`. -/
def AbsConv (F : MvPowerSeries P ℝ) (r : P → ℝ) : Prop := Summable (trm F r)

/-- The sum of the moduli. -/
noncomputable def size (F : MvPowerSeries P ℝ) (r : P → ℝ) : ℝ := ∑' m, trm F r m

/-- The value of the series. -/
noncomputable def ev (F : MvPowerSeries P ℝ) (w : P → ℂ) : ℂ := ∑' m, ((coeff m F : ℝ) : ℂ) * mon w m

variable {F G : MvPowerSeries P ℝ} {r : P → ℝ} {w : P → ℂ}

lemma trm_nonneg (hr : ∀ g, 0 ≤ r g) (F : MvPowerSeries P ℝ) (m : P →₀ ℕ) : 0 ≤ trm F r m :=
  mul_nonneg (abs_nonneg _) (mon_nonneg hr m)

lemma norm_term_le (F : MvPowerSeries P ℝ) (hw : ∀ g, ‖w g‖ ≤ r g) (m : P →₀ ℕ) :
    ‖((coeff m F : ℝ) : ℂ) * mon w m‖ ≤ trm F r m := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, trm]
  exact mul_le_mul_of_nonneg_left (norm_mon_le hw m) (abs_nonneg _)

lemma AbsConv.summable_norm (h : AbsConv F r) (hw : ∀ g, ‖w g‖ ≤ r g) : Summable fun m => ‖((coeff m F : ℝ) : ℂ) * mon w m‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le F hw) h

lemma AbsConv.hasSum (h : AbsConv F r) (hw : ∀ g, ‖w g‖ ≤ r g) : HasSum (fun m => ((coeff m F : ℝ) : ℂ) * mon w m) (ev F w) :=
  (h.summable_norm hw).of_norm.hasSum

lemma size_nonneg (hr : ∀ g, 0 ≤ r g) (F : MvPowerSeries P ℝ) : 0 ≤ size F r :=
  tsum_nonneg (trm_nonneg hr F)

lemma AbsConv.norm_ev_le (h : AbsConv F r) (hw : ∀ g, ‖w g‖ ≤ r g) : ‖ev F w‖ ≤ size F r :=
  tsum_of_norm_bounded (Summable.hasSum h) (norm_term_le F hw)

/-- A series with a comparison series. -/
lemma AbsConv.of_le {F : MvPowerSeries P ℝ} (hr : ∀ g, 0 ≤ r g) {c : (P →₀ ℕ) → ℝ} (hc : Summable c)
    (h : ∀ m, trm F r m ≤ c m) : AbsConv F r :=
  Summable.of_nonneg_of_le (trm_nonneg hr F) h hc

lemma AbsConv.add (hr : ∀ g, 0 ≤ r g) (hF : AbsConv F r) (hG : AbsConv G r) : AbsConv (F + G) r :=
  AbsConv.of_le hr (Summable.add hF hG) fun m => by
    rw [trm, trm, trm, map_add, ← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (mon_nonneg hr m)

lemma trm_neg (F : MvPowerSeries P ℝ) (r : P → ℝ) : trm (-F) r = trm F r := by
  funext m; rw [trm, trm, map_neg, abs_neg]

lemma AbsConv.neg (hF : AbsConv F r) : AbsConv (-F) r := by rw [AbsConv, trm_neg]; exact hF

lemma AbsConv.sub (hr : ∀ g, 0 ≤ r g) (hF : AbsConv F r) (hG : AbsConv G r) : AbsConv (F - G) r := by
  rw [sub_eq_add_neg]; exact hF.add hr hG.neg

lemma ev_add (hF : AbsConv F r) (hG : AbsConv G r) (hw : ∀ g, ‖w g‖ ≤ r g) : ev (F + G) w = ev F w + ev G w := by
  refine (((hF.hasSum hw).add (hG.hasSum hw)).congr_fun fun m => ?_).tsum_eq
  rw [map_add]; push_cast; ring

lemma ev_neg (F : MvPowerSeries P ℝ) (w : P → ℂ) : ev (-F) w = -ev F w := by
  rw [ev, ev, ← tsum_neg]
  exact tsum_congr fun m => by rw [map_neg]; push_cast; ring

lemma ev_sub (hF : AbsConv F r) (hG : AbsConv G r) (hw : ∀ g, ‖w g‖ ≤ r g) : ev (F - G) w = ev F w - ev G w := by
  rw [sub_eq_add_neg, ev_add hF hG.neg hw, ev_neg, ← sub_eq_add_neg]

lemma absConv_one (r : P → ℝ) : AbsConv (1 : MvPowerSeries P ℝ) r := by
  classical
  refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
  rw [trm, coeff_one, ite_eq_right (by simpa using hm), abs_zero, zero_mul]

lemma ev_one (w : P → ℂ) : ev (1 : MvPowerSeries P ℝ) w = 1 := by
  classical
  rw [ev, tsum_eq_single 0 fun m hm => by rw [coeff_one, ite_eq_right hm, Complex.ofReal_zero, zero_mul], coeff_zero_one, mon_zero]
  simp

lemma absConv_X (g : P) (r : P → ℝ) : AbsConv (X g : MvPowerSeries P ℝ) r := by
  classical
  refine summable_of_ne_finset_zero (s := {Finsupp.single g 1}) fun m hm => ?_
  rw [trm, coeff_X, ite_eq_right (by simpa using hm), abs_zero, zero_mul]

lemma ev_X (g : P) (w : P → ℂ) : ev (X g : MvPowerSeries P ℝ) w = w g := by
  classical
  rw [ev, tsum_eq_single (Finsupp.single g 1) fun m hm => by rw [coeff_X, ite_eq_right hm, Complex.ofReal_zero, zero_mul],
    coeff_X, ite_eq_left rfl, mon_single]
  simp

lemma trm_mul_le [DecidableEq P] (hr : ∀ g, 0 ≤ r g) (F G : MvPowerSeries P ℝ) (m : P →₀ ℕ) :
    trm (F * G) r m ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, trm F r p.1 * trm G r p.2 := by
  rw [trm, coeff_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (mon_nonneg hr m)).trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [abs_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, mon_add, trm, trm]; ring

lemma summable_trm_mul (hr : ∀ g, 0 ≤ r g) (hF : AbsConv F r) (hG : AbsConv G r) :
    Summable fun p : (P →₀ ℕ) × (P →₀ ℕ) => trm F r p.1 * trm G r p.2 :=
  Summable.mul_of_nonneg hF hG (trm_nonneg hr F) (trm_nonneg hr G)

/-- **Products**: the sums of the moduli are submultiplicative. -/
lemma AbsConv.mul_size (hr : ∀ g, 0 ≤ r g) (hF : AbsConv F r) (hG : AbsConv G r) :
    AbsConv (F * G) r ∧ size (F * G) r ≤ size F r * size G r := by
  classical
  have h1 := summable_trm_mul hr hF hG
  have h2 := summable_sum_mul_antidiagonal_of_summable_mul h1
  have h5 : AbsConv (F * G) r := AbsConv.of_le hr h2 (trm_mul_le hr F G)
  refine ⟨h5, ?_⟩
  rw [size, size, size, Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hF hG h1]
  exact Summable.tsum_le_tsum (trm_mul_le hr F G) h5 h2

/-- The value of a product. -/
lemma ev_mul (hr : ∀ g, 0 ≤ r g) (hF : AbsConv F r) (hG : AbsConv G r) (hw : ∀ g, ‖w g‖ ≤ r g) :
    ev (F * G) w = ev F w * ev G w := by
  classical
  have h6 : Summable fun p : (P →₀ ℕ) × (P →₀ ℕ) => ((coeff p.1 F : ℝ) : ℂ) * mon w p.1 * (((coeff p.2 G : ℝ) : ℂ) * mon w p.2) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (summable_trm_mul hr hF hG))
    rw [norm_mul]
    exact mul_le_mul (norm_term_le F hw _) (norm_term_le G hw _) (norm_nonneg _) (trm_nonneg hr F _)
  rw [ev, ev, ev, (hF.hasSum hw).summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal (hG.hasSum hw).summable h6]
  refine tsum_congr fun m => ?_
  rw [coeff_mul, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, mon_add]; push_cast; ring

lemma AbsConv.mul (hr : ∀ g, 0 ≤ r g) (hF : AbsConv F r) (hG : AbsConv G r) : AbsConv (F * G) r := (hF.mul_size hr hG).1

lemma size_one (r : P → ℝ) : size (1 : MvPowerSeries P ℝ) r = 1 := by
  classical
  rw [size, tsum_eq_single 0 fun m hm => by rw [trm, coeff_one, ite_eq_right hm, abs_zero, zero_mul], trm, coeff_zero_one, mon_zero]
  simp

/-- Powers. -/
lemma AbsConv.pow_aux (hr : ∀ g, 0 ≤ r g) (hF : AbsConv F r) (n : ℕ) : AbsConv (F ^ n) r ∧ size (F ^ n) r ≤ size F r ^ n ∧
    ∀ w : P → ℂ, (∀ g, ‖w g‖ ≤ r g) → ev (F ^ n) w = ev F w ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact ⟨absConv_one r, (size_one r).le, fun w _ => ev_one w⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨h4, h5⟩ := h1.mul_size hr hF
    refine ⟨by rw [pow_succ]; exact h4, ?_, fun w hw => by rw [pow_succ, ev_mul hr h1 hF hw, h3 w hw, pow_succ]⟩
    rw [pow_succ, pow_succ]
    exact h5.trans (mul_le_mul_of_nonneg_right h2 (size_nonneg hr F))

/-- A double series without negative terms. -/
lemma summable_double_aux {M : Type*} {t : ℕ → M → ℝ} (h0 : ∀ k m, 0 ≤ t k m) (h1 : ∀ k, Summable (t k)) {c b : ℕ → ℝ}
    (hc : ∀ k, 0 ≤ c k) (hb : ∀ k, ∑' m, t k m ≤ b k) (hs : Summable fun k => c k * b k) :
    Summable fun p : ℕ × M => c p.1 * t p.1 p.2 := by
  have h2 := summable_prod_of_nonneg (f := fun p : ℕ × M => c p.1 * t p.1 p.2) fun p => mul_nonneg (hc p.1) (h0 p.1 p.2)
  have h3 : Summable fun k => ∑' m, c k * t k m := by
    refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun m => mul_nonneg (hc k) (h0 k m)) (fun k => ?_) hs
    rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hb k) (hc k)
  exact h2.2 ⟨fun k => (h1 k).mul_left (c k), h3⟩

/-- The double series behind the exponential and the logarithm. -/
lemma summable_double (hr : ∀ g, 0 ≤ r g) {F : ℕ → MvPowerSeries P ℝ} (hF : ∀ k, AbsConv (F k) r) {c b : ℕ → ℝ}
    (hc : ∀ k, 0 ≤ c k) (hb : ∀ k, size (F k) r ≤ b k) (hs : Summable fun k => c k * b k) :
    Summable fun p : ℕ × (P →₀ ℕ) => c p.1 * trm (F p.1) r p.2 :=
  summable_double_aux (t := fun k => trm (F k) r) (fun k => trm_nonneg hr (F k)) hF hc hb hs

/-- **The value of the exponential** of an absolutely convergent series. -/
lemma pexp_value {A : MvPowerSeries P ℝ} (hr : ∀ g, 0 ≤ r g) (hA0 : constantCoeff A = 0) (hA : AbsConv A r) :
    AbsConv (pexp A) r ∧ ∀ w : P → ℂ, (∀ g, ‖w g‖ ≤ r g) → ev (pexp A) w = Complex.exp (ev A w) := by
  have h1 := summable_double hr (F := fun k => A ^ k) (c := fun k => ((k.factorial : ℝ))⁻¹) (b := fun k => size A r ^ k)
    (fun k => (hA.pow_aux hr k).1) (fun k => by positivity) (fun k => (hA.pow_aux hr k).2.1)
    ((Real.summable_pow_div_factorial (size A r)).congr fun k => by rw [div_eq_inv_mul])
  have h2 : Summable fun p : (P →₀ ℕ) × ℕ => ((p.2.factorial : ℝ))⁻¹ * trm (A ^ p.2) r p.1 := h1.prod_symm
  have hle : ∀ m, trm (pexp A) r m ≤ ∑' k : ℕ, ((k.factorial : ℝ))⁻¹ * trm (A ^ k) r m := fun m => by
    have h3 : ∑ k ∈ Finset.range (m.degree + 1), ((k.factorial : ℝ))⁻¹ * trm (A ^ k) r m ≤
        ∑' k : ℕ, ((k.factorial : ℝ))⁻¹ * trm (A ^ k) r m :=
      (h2.prod_factor m).sum_le_tsum _ fun k _ => mul_nonneg (by positivity) (trm_nonneg hr _ _)
    refine le_trans ?_ h3
    rw [trm, coeff_pexp]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (mon_nonneg hr m)).trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [abs_mul, abs_of_nonneg (by positivity), trm]; ring
  refine ⟨AbsConv.of_le hr h2.prod hle, fun w hw => ?_⟩
  -- the order of summation
  have h4 : Summable (Function.uncurry fun (k : ℕ) (m : P →₀ ℕ) => ((k.factorial : ℂ))⁻¹ * (((coeff m (A ^ k) : ℝ) : ℂ) * mon w m)) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) h1)
    show ‖((p.1.factorial : ℂ))⁻¹ * (((coeff p.2 (A ^ p.1) : ℝ) : ℂ) * mon w p.2)‖ ≤ _
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_term_le _ hw _) (by positivity)
  have h5 : Complex.exp (ev A w) = ∑' k : ℕ, ((k.factorial : ℂ))⁻¹ * ev A w ^ k := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    exact tsum_congr fun k => by rw [smul_eq_mul]
  rw [h5]
  calc ev (pexp A) w = ∑' m, ∑' k : ℕ, ((k.factorial : ℂ))⁻¹ * (((coeff m (A ^ k) : ℝ) : ℂ) * mon w m) := by
        refine tsum_congr fun m => ?_
        rw [tsum_eq_sum (s := Finset.range (m.degree + 1)) fun k hk => ?_, coeff_pexp, Complex.ofReal_sum, Finset.sum_mul]
        · refine Finset.sum_congr rfl fun k _ => ?_
          push_cast; ring
        · rw [coeff_pow_eq_zero hA0 (by rw [Finset.mem_range] at hk; omega), Complex.ofReal_zero, zero_mul, mul_zero]
    _ = ∑' k : ℕ, ∑' m, ((k.factorial : ℂ))⁻¹ * (((coeff m (A ^ k) : ℝ) : ℂ) * mon w m) := h4.tsum_comm
    _ = _ := by
        refine tsum_congr fun k => ?_
        rw [tsum_mul_left, ← (hA.pow_aux hr k).2.2 w hw, ev]

/-- **The logarithm `ln (1 - U)` converges** if the sum of the moduli of `U` is less than one. -/
lemma absConv_plog {U : MvPowerSeries P ℝ} (hr : ∀ g, 0 ≤ r g) (hU : AbsConv U r) (h1 : size U r < 1) :
    AbsConv (plog (1 - U)) r := by
  have h0 := size_nonneg hr U
  have h2 := summable_double hr (F := fun k => U ^ (k + 1)) (c := fun _ => 1) (b := fun k => size U r ^ (k + 1))
    (fun k => (hU.pow_aux hr (k + 1)).1) (fun k => zero_le_one) (fun k => (hU.pow_aux hr (k + 1)).2.1)
    (by simpa only [one_mul, pow_succ] using (summable_geometric_of_lt_one h0 h1).mul_right (size U r))
  have h3 : Summable fun p : (P →₀ ℕ) × ℕ => 1 * trm (U ^ (p.2 + 1)) r p.1 := h2.prod_symm
  refine AbsConv.of_le hr h3.prod fun m => ?_
  have h4 : ∑ k ∈ Finset.range m.degree, 1 * trm (U ^ (k + 1)) r m ≤ ∑' k : ℕ, 1 * trm (U ^ (k + 1)) r m :=
    (h3.prod_factor m).sum_le_tsum _ fun k _ => mul_nonneg zero_le_one (trm_nonneg hr _ _)
  refine le_trans ?_ h4
  rw [trm, coeff_plog]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (mon_nonneg hr m)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h5 : (1 - U - 1) ^ (k + 1) = C ((-1 : ℝ) ^ (k + 1)) * U ^ (k + 1) := by
    rw [map_pow, map_neg, map_one, ← mul_pow]; congr 1; ring
  have h6 : |(-1 : ℝ) ^ k / ((k : ℝ) + 1)| ≤ 1 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
      div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [h5, coeff_C_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul, trm]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) h6) (mon_nonneg hr m)

end Evaluation

section FiniteGas

variable {P : Type*} {inc : P → P → Prop}

open MvPowerSeries

/-! ### Finite gases -/

/-- The partition function at the activities `-r` as a power series in the variables `r_g`. -/
noncomputable def serM (inc : P → P → Prop) (L : Finset P) : MvPowerSeries P ℝ := Xi inc (fun g => -(X g : MvPowerSeries P ℝ)) L

/-- **The coefficients `c_m`** of the expansion `ln Ξ_S(w) = ∑_m c_m w^m`. They are defined for the formal power series. -/
noncomputable def logCoeff (inc : P → P → Prop) (S : Finset P) (m : P →₀ ℕ) : ℝ := coeff m (plog (Xi inc X S))

/-- A formal power series contains only the variables of `S`. -/
def SuppIn (S : Finset P) (F : MvPowerSeries P ℝ) : Prop := ∀ m, ¬ m.support ⊆ S → coeff m F = 0

lemma SuppIn.mul {S : Finset P} {F G : MvPowerSeries P ℝ} (hF : SuppIn S F) (hG : SuppIn S G) : SuppIn S (F * G) := fun m hm => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  by_cases h1 : p.1.support ⊆ S
  · have h2 : ¬ p.2.support ⊆ S := fun h2 => hm (by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
      exact Finsupp.support_add.trans (Finset.union_subset h1 h2))
    rw [hG _ h2, mul_zero]
  · rw [hF _ h1, zero_mul]

lemma suppIn_one (S : Finset P) : SuppIn S (1 : MvPowerSeries P ℝ) := fun m hm => by
  classical
  rw [coeff_one, ite_eq_right]
  rintro rfl
  exact hm (by simp)

lemma suppIn_X {S : Finset P} {g : P} (hg : g ∈ S) : SuppIn S (X g : MvPowerSeries P ℝ) := fun m hm => by
  classical
  rw [coeff_X, ite_eq_right]
  rintro rfl
  exact hm (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hg))

lemma SuppIn.pow {S : Finset P} {F : MvPowerSeries P ℝ} (hF : SuppIn S F) (n : ℕ) : SuppIn S (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact suppIn_one S
  | succ n ih => rw [pow_succ]; exact ih.mul hF

lemma suppIn_Xi (S : Finset P) : SuppIn S (Xi inc (X : P → MvPowerSeries P ℝ) S) := fun m hm => by
  classical
  rw [Xi, map_sum]
  refine Finset.sum_eq_zero fun G hG => ?_
  have h1 := Finset.mem_powerset.1 (Finset.mem_filter.1 hG).1
  have h2 : ∀ T ⊆ S, SuppIn S (∏ g ∈ T, (X g : MvPowerSeries P ℝ)) := fun T => by
    induction T using Finset.induction_on with
    | empty => intro _; rw [Finset.prod_empty]; exact suppIn_one S
    | insert g T hg ih =>
      intro hT
      rw [Finset.prod_insert hg]
      exact (suppIn_X (hT (Finset.mem_insert_self _ _))).mul (ih ((Finset.subset_insert _ _).trans hT))
  exact h2 G h1 m hm

/-- **`c_m` vanishes** unless the particles of `m` belong to `S`. -/
lemma logCoeff_eq_zero {S : Finset P} {m : P →₀ ℕ} (hm : ¬ m.support ⊆ S) : logCoeff inc S m = 0 := by
  rw [logCoeff, coeff_plog]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 : SuppIn S (Xi inc (X : P → MvPowerSeries P ℝ) S - 1) := fun a ha => by
    rw [map_sub, suppIn_Xi S a ha, suppIn_one S a ha, sub_zero]
  rw [h1.pow _ m hm, mul_zero]

/-- Coefficients up to a given one determine the coefficient of the logarithm. -/
lemma coeff_plog_congr {F G : MvPowerSeries P ℝ} {m : P →₀ ℕ} (h : ∀ a ≤ m, coeff a F = coeff a G) :
    coeff m (plog F) = coeff m (plog G) := by
  classical
  have h1 : ∀ k : ℕ, ∀ a ≤ m, coeff a ((F - 1) ^ k) = coeff a ((G - 1) ^ k) := fun k => by
    induction k with
    | zero => intro a _; rw [pow_zero, pow_zero]
    | succ k ih =>
      intro a ha
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have h3 : p.1 ≤ m := le_trans (h2 ▸ le_self_add) ha
      have h4 : p.2 ≤ m := le_trans (h2 ▸ le_add_self) ha
      rw [ih _ h3, map_sub, map_sub, h _ h4]
  rw [coeff_plog, coeff_plog]
  exact Finset.sum_congr rfl fun k _ => by rw [h1 _ m le_rfl]

/-- Renaming the particles. -/
lemma logCoeff_map {Q : Type*} {inc' : Q → Q → Prop} (e : P ↪ Q) (h : ∀ a b, inc' (e a) (e b) ↔ inc a b) (S : Finset P)
    (m : P →₀ ℕ) : logCoeff inc' (S.map e) (m.embDomain e) = logCoeff inc S m := by
  classical
  have h1 : Xi inc' (X : Q → MvPowerSeries Q ℝ) (S.map e) = rename e (Xi inc (X : P → MvPowerSeries P ℝ) S) := by
    have h2 := map_Xi (inc := inc) (rename (R := ℝ) e : MvPowerSeries P ℝ →ₐ[ℝ] MvPowerSeries Q ℝ).toRingHom X S
    have h3 : ∀ F, (rename (R := ℝ) e : MvPowerSeries P ℝ →ₐ[ℝ] MvPowerSeries Q ℝ).toRingHom F = rename e F := fun _ => rfl
    rw [h3] at h2
    rw [h2, Xi_map e h]
    simp only [h3, rename_X]
  have h2 : (m.embDomain e).degree = m.degree := by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain]
  rw [logCoeff, logCoeff, coeff_plog, coeff_plog, h2, h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h3 : (rename e (Xi inc (X : P → MvPowerSeries P ℝ) S) - 1) ^ (k + 1) =
      rename (R := ℝ) e ((Xi inc (X : P → MvPowerSeries P ℝ) S - 1) ^ (k + 1)) := by rw [map_pow, map_sub, map_one]
  rw [h3, coeff_embDomain_rename]

variable (hrefl : ∀ g, inc g g) (hsymm : ∀ g h, inc g h → inc h g)
include hrefl hsymm

lemma Xi_zero {R : Type*} [CommSemiring R] (L : Finset P) : Xi inc (fun _ => (0 : R)) L = 1 := by
  classical
  have h := Xi_union_of_zero (inc := inc) (w := fun _ => (0 : R)) hrefl hsymm ∅ L fun _ _ => rfl
  rwa [Finset.empty_union, Xi_empty] at h

/-- `c_m` depends only on the particles of `m`, because all other activities can be set equal to zero. -/
lemma logCoeff_congr {S T : Finset P} {m : P →₀ ℕ} (hS : m.support ⊆ S) (hT : m.support ⊆ T) :
    logCoeff inc S m = logCoeff inc T m := by
  classical
  -- additional particles
  have key : ∀ U : Finset P, logCoeff inc (m.support ∪ U) m = logCoeff inc m.support m := fun U => by
    induction U using Finset.induction_on with
    | empty => rw [Finset.union_empty]
    | insert g U _ ih =>
      rw [Finset.union_insert]
      by_cases hg : g ∈ m.support ∪ U
      · rw [Finset.insert_eq_of_mem hg, ih]
      · rw [← ih]
        refine coeff_plog_congr fun a ha => ?_
        have h1 := Xi_insert hrefl hsymm (X : P → MvPowerSeries P ℝ) hg
        have h2 : Xi inc (X : P → MvPowerSeries P ℝ) (insert g (m.support ∪ U)) = Xi inc X (m.support ∪ U) +
            X g * Xi inc X (far inc g (m.support ∪ U)) := by convert h1
        have h3 : ¬ Finsupp.single g 1 ≤ a := fun h3 => by
          have h4 : m g = 0 := by
            by_contra h5
            exact hg (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h5))
          have h5 := h3 g
          have h6 := ha g
          rw [Finsupp.single_eq_same] at h5
          omega
        rw [h2, map_add, X_def, coeff_monomial_mul, ite_eq_right h3, add_zero]
  have h1 := key S
  have h2 := key T
  rw [Finset.union_eq_right.2 hS] at h1
  rw [Finset.union_eq_right.2 hT] at h2
  rw [h1, h2]

lemma constantCoeff_serM (L : Finset P) : constantCoeff (serM inc L) = 1 := by
  rw [serM, map_Xi]
  simp only [map_neg, constantCoeff_X, neg_zero]
  exact Xi_zero hrefl hsymm L

lemma serM_ne (L : Finset P) : constantCoeff (serM inc L) ≠ 0 := by
  rw [constantCoeff_serM hrefl hsymm]; exact one_ne_zero

/-- The series of the ratio `Ξ_{S''∖[g]} / Ξ_{S'}`. -/
noncomputable def quo (inc : P → P → Prop) (L' L : Finset P) : MvPowerSeries P ℝ := serM inc L' * (serM inc L)⁻¹

lemma quo_mul (L' L : Finset P) : quo inc L' L * serM inc L = serM inc L' := by
  rw [quo, mul_assoc, MvPowerSeries.inv_mul_cancel _ (serM_ne hrefl hsymm L), mul_one]

lemma constantCoeff_quo (L' L : Finset P) : constantCoeff (quo inc L' L) = 1 := by
  rw [quo, map_mul, constantCoeff_inv, constantCoeff_serM hrefl hsymm, constantCoeff_serM hrefl hsymm]; norm_num

lemma plog_quo (L' L : Finset P) : plog (quo inc L' L) = plog (serM inc L') - plog (serM inc L) := by
  have h := plog_mul (constantCoeff_quo hrefl hsymm L' L) (constantCoeff_serM hrefl hsymm L)
  rw [quo_mul hrefl hsymm] at h
  rw [h, add_sub_cancel_right]

/-- One more particle `g` changes the series by the factor `1 - r_g q`. -/
lemma serM_insert [DecidableEq P] {g : P} {L : Finset P} (hg : g ∉ L) :
    serM inc (insert g L) = serM inc L * (1 - X g * quo inc (far inc g L) L) := by
  have h1 := Xi_insert hrefl hsymm (fun g => -(X g : MvPowerSeries P ℝ)) hg
  calc serM inc (insert g L) = serM inc L + -X g * serM inc (far inc g L) := h1
    _ = serM inc L - X g * (quo inc (far inc g L) L * serM inc L) := by rw [quo_mul hrefl hsymm]; ring
    _ = _ := by ring

lemma constantCoeff_U (g : P) (L' L : Finset P) : constantCoeff (1 - X g * quo inc L' L : MvPowerSeries P ℝ) = 1 := by
  rw [map_sub, map_mul, map_one, constantCoeff_X, zero_mul, sub_zero]

/-- **Lemma on finite gases, (c)**: the power series of `ln Ξ_{S'}(-r) - ln Ξ_{S''}(-r)`, `S' ⊆ S''`, in the variables `r_g` has
no negative coefficients. -/
theorem nn_plog_sub (S'' : Finset P) : ∀ S' ⊆ S'', Nn (plog (serM inc S') - plog (serM inc S'')) := by
  classical
  induction S'' using Finset.strongInduction with
  | H S'' ih =>
    intro S' hS'
    by_cases hne : S' = S''
    · rw [hne, sub_self]; exact fun m => by rw [map_zero]
    obtain ⟨g, hg, hgS'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hS', hne⟩)
    set M := S''.erase g with hM
    have hMs : M ⊂ S'' := Finset.erase_ssubset hg
    have hgM : g ∉ M := Finset.notMem_erase g S''
    have hins : S'' = insert g M := (Finset.insert_erase hg).symm
    have hS'M : S' ⊆ M := fun x hx => Finset.mem_erase.2 ⟨fun h => hgS' (h ▸ hx), hS' hx⟩
    -- the ratio `q` has no negative coefficients
    have h1 : Nn (quo inc (far inc g M) M) := by
      refine nn_of_plog (constantCoeff_quo hrefl hsymm _ _) ?_
      rw [plog_quo hrefl hsymm]; exact ih M hMs _ (far_subset _ _)
    have h2 : plog (serM inc S'') = plog (serM inc M) + plog (1 - X g * quo inc (far inc g M) M) := by
      rw [hins, serM_insert hrefl hsymm hgM, plog_mul (constantCoeff_serM hrefl hsymm M) (constantCoeff_U hrefl hsymm g _ M)]
    have h3 : plog (serM inc S') - plog (serM inc S'') = (plog (serM inc S') - plog (serM inc M)) +
        -plog (1 - X g * quo inc (far inc g M) M) := by rw [h2]; ring
    rw [h3]
    exact (ih M hMs S' hS'M).add (nn_neg_plog ((nn_X g).mul h1))

/-- The case `S' = ∅`: the signs of the coefficients of `ln Ξ_S(-r)`. -/
lemma nn_neg_plog_serM (S : Finset P) : Nn (-plog (serM inc S)) := by
  have h := nn_plog_sub hrefl hsymm S ∅ (Finset.empty_subset S)
  have h1 : serM inc (∅ : Finset P) = 1 := by rw [serM, Xi_empty]
  rwa [h1, plog_one, zero_sub] at h

/-- The values of the polynomial `Ξ_L`. -/
lemma ev_serM {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) (L : Finset P) : AbsConv (serM inc L) r ∧
    ∀ w : P → ℂ, (∀ g, ‖w g‖ ≤ r g) → ev (serM inc L) w = Xi inc (fun g => -w g) L := by
  classical
  induction L using Finset.strongInduction with
  | H L ih =>
    rcases L.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · have h1 : serM inc (∅ : Finset P) = 1 := by rw [serM, Xi_empty]
      rw [h1]
      exact ⟨absConv_one r, fun w _ => by rw [ev_one, Xi_empty]⟩
    set M := L.erase g with hM
    have hMs : M ⊂ L := Finset.erase_ssubset hg
    have hgM : g ∉ M := Finset.notMem_erase g L
    have hins : L = insert g M := (Finset.insert_erase hg).symm
    have hF : far inc g M ⊂ L := Finset.ssubset_of_subset_of_ssubset (far_subset _ _) hMs
    obtain ⟨a1, a2⟩ := ih M hMs
    obtain ⟨b1, b2⟩ := ih _ hF
    have h1 : serM inc L = serM inc M - X g * serM inc (far inc g M) := by
      rw [hins]
      have h2 := Xi_insert hrefl hsymm (fun g => -(X g : MvPowerSeries P ℝ)) hgM
      calc serM inc (insert g M) = serM inc M + -X g * serM inc (far inc g M) := h2
        _ = _ := by ring
    have hX := (absConv_X g r).mul hr b1
    rw [h1]
    refine ⟨a1.sub hr hX, fun w hw => ?_⟩
    rw [ev_sub a1 hX hw, ev_mul hr (absConv_X g r) b1 hw, ev_X, a2 w hw, b2 w hw, hins, Xi_insert hrefl hsymm _ hgM]
    ring

/-- **The exponential of the expansion**, where it converges absolutely. Positivity is not needed. -/
lemma exp_ev_plog {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {L : Finset P} (h : AbsConv (plog (serM inc L)) r) {w : P → ℂ}
    (hw : ∀ g, ‖w g‖ ≤ r g) : Complex.exp (ev (plog (serM inc L)) w) = Xi inc (fun g => -w g) L := by
  have h1 := (pexp_value hr (coeff_zero_plog _) h).2 w hw
  rw [pexp_plog (constantCoeff_serM hrefl hsymm L), (ev_serM hrefl hsymm hr L).2 w hw] at h1
  exact h1.symm

omit hrefl hsymm in
/-- Without negative coefficients the value at `r` is the sum of the moduli. -/
lemma ev_of_nn {F : MvPowerSeries P ℝ} (hF : Nn F) (r : P → ℝ) : ev F (fun g => (r g : ℂ)) = ((size F r : ℝ) : ℂ) := by
  rw [ev, size, Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  rw [mon_ofReal, trm, abs_of_nonneg (hF m)]; push_cast; ring

omit hrefl hsymm in
lemma norm_ofReal_le {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) (g : P) : ‖((r g : ℝ) : ℂ)‖ ≤ r g := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr g)]

omit hrefl hsymm in
lemma Xi_ofReal (r : P → ℝ) (L : Finset P) : Xi inc (fun g => -((r g : ℝ) : ℂ)) L = ((Xi inc (fun g => -r g) L : ℝ) : ℂ) := by
  have h := map_Xi (inc := inc) Complex.ofRealHom (fun g => -r g) L
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_neg] at h
  exact h.symm

/-- Where the expansion converges absolutely, `Ξ_S(-r)` is positive. -/
lemma Xi_eq_exp {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {L : Finset P} (h : AbsConv (plog (serM inc L)) r) :
    Xi inc (fun g => -r g) L = Real.exp (-size (plog (serM inc L)) r) := by
  have h1 := exp_ev_plog hrefl hsymm hr h (norm_ofReal_le hr)
  have h2 := ev_of_nn (nn_neg_plog_serM hrefl hsymm L) r
  have h3 : size (-plog (serM inc L)) r = size (plog (serM inc L)) r := by rw [size, trm_neg, size]
  rw [ev_neg, h3] at h2
  have h4 : ev (plog (serM inc L)) (fun g => (r g : ℂ)) = ((-size (plog (serM inc L)) r : ℝ) : ℂ) := by
    push_cast; rw [← h2, neg_neg]
  rw [h4, Xi_ofReal, ← Complex.ofReal_exp, Complex.ofReal_inj] at h1
  exact h1.symm

/-- `∑ |c_m| r^m = -ln Ξ_S(-r)`. -/
lemma size_plog {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {L : Finset P} (h : AbsConv (plog (serM inc L)) r) :
    size (plog (serM inc L)) r = -Real.log (Xi inc (fun g => -r g) L) := by
  rw [Xi_eq_exp hrefl hsymm hr h, Real.log_exp, neg_neg]

/-- **Lemma on finite gases, the convergence in (d)**: if `S` is positive at `r`, the expansion of `ln Ξ_S` converges absolutely for
`|w_g| ≤ r_g`. The step from `S'` to `S' ∪ {g}` adds `ln (1 - r_g q)`, and `r_g q < 1` because `Ξ_{S' ∪ {g}}(-r) > 0`. -/
theorem absConv_plog_serM {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) (S : Finset P) (hS : Pos inc r S) : AbsConv (plog (serM inc S)) r := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · have h1 : serM inc (∅ : Finset P) = 1 := by rw [serM, Xi_empty]
      rw [h1, plog_one]
      have h2 : trm (0 : MvPowerSeries P ℝ) r = fun _ => 0 := by funext m; rw [trm, map_zero, abs_zero, zero_mul]
      rw [AbsConv, h2]; exact summable_zero
    set M := S.erase g with hM
    have hMs : M ⊂ S := Finset.erase_ssubset hg
    have hgM : g ∉ M := Finset.notMem_erase g S
    have hins : S = insert g M := (Finset.insert_erase hg).symm
    have hFM : far inc g M ⊆ M := far_subset _ _
    have hF : far inc g M ⊂ S := Finset.ssubset_of_subset_of_ssubset hFM hMs
    have a1 := ih M hMs (hS.subset hMs.1)
    have b1 := ih _ hF (hS.subset hF.1)
    -- the ratio
    have hq0 := constantCoeff_quo hrefl hsymm (far inc g M) M
    have hq1 : AbsConv (plog (quo inc (far inc g M) M)) r := by rw [plog_quo hrefl hsymm]; exact b1.sub hr a1
    have hqnn : Nn (quo inc (far inc g M) M) := nn_of_plog hq0 (by
      rw [plog_quo hrefl hsymm]; exact nn_plog_sub hrefl hsymm M _ hFM)
    obtain ⟨hq2, hq3⟩ := pexp_value hr (coeff_zero_plog _) hq1
    rw [pexp_plog hq0] at hq2 hq3
    set x := Xi inc (fun g => -r g) M with hx
    set y := Xi inc (fun g => -r g) (far inc g M) with hy
    have hx0 : 0 < x := hS M hMs.1
    have hval : ev (quo inc (far inc g M) M) (fun g => (r g : ℂ)) = ((y / x : ℝ) : ℂ) := by
      have e1 := (ev_mul hr hq2 (ev_serM hrefl hsymm hr M).1 (norm_ofReal_le hr))
      rw [quo_mul hrefl hsymm, (ev_serM hrefl hsymm hr _).2 _ (norm_ofReal_le hr),
        (ev_serM hrefl hsymm hr _).2 _ (norm_ofReal_le hr), Xi_ofReal, Xi_ofReal, ← hx, ← hy] at e1
      have hx' : ((x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
      push_cast
      rw [eq_div_iff hx', e1]
    -- `U = r_g q` is less than one
    have hU := (absConv_X g r).mul hr hq2
    have hUs : size (X g * quo inc (far inc g M) M) r = r g * (y / x) := by
      have e1 := ev_of_nn ((nn_X g).mul hqnn) r
      rw [ev_mul hr (absConv_X g r) hq2 (norm_ofReal_le hr), ev_X, hval, ← Complex.ofReal_mul, Complex.ofReal_inj] at e1
      exact e1.symm
    have hU1 : size (X g * quo inc (far inc g M) M) r < 1 := by
      have e1 : 0 < x - r g * y := by
        have e2 := hS S Finset.Subset.rfl
        rw [hins, Xi_insert hrefl hsymm _ hgM] at e2
        have e3 : x + -r g * y = x - r g * y := by ring
        rw [← e3]; exact e2
      rw [hUs, ← mul_div_assoc, div_lt_one hx0]; linarith
    rw [hins, serM_insert hrefl hsymm hgM, plog_mul (constantCoeff_serM hrefl hsymm M) (constantCoeff_U hrefl hsymm g _ M)]
    exact a1.add hr (absConv_plog hr hU hU1)

omit hrefl hsymm in
/-- The coefficients at the activities `w` and at `-r`. -/
lemma logCoeff_eq (S : Finset P) (m : P →₀ ℕ) : logCoeff inc S m = (-1) ^ m.degree * coeff m (plog (serM inc S)) := by
  have h1 : serM inc S = rescale (fun _ => (-1 : ℝ)) (Xi inc (X : P → MvPowerSeries P ℝ) S) := by
    rw [map_Xi, serM]
    refine Xi_congr fun g _ => ?_
    classical
    ext n
    rw [coeff_rescale, map_neg, coeff_X]
    split_ifs with h
    · rw [h, Finsupp.prod_single_index (h := fun _ k => (-1 : ℝ) ^ k) (pow_zero _)]; norm_num
    · rw [neg_zero, mul_zero]
  have h2 : ∀ n : P →₀ ℕ, (n.prod fun _ k => (-1 : ℝ) ^ k) = (-1) ^ n.degree := fun n => by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  have h3 : ((-1 : ℝ) ^ m.degree) * (-1) ^ m.degree = 1 := by rw [← mul_pow]; norm_num
  rw [logCoeff, coeff_plog, coeff_plog, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h4 : (serM inc S - 1) ^ (k + 1) =
      rescale (fun _ => (-1 : ℝ)) ((Xi inc (X : P → MvPowerSeries P ℝ) S - 1) ^ (k + 1)) := by
    rw [map_pow, map_sub, map_one, h1]
  rw [h4, coeff_rescale, h2]
  linear_combination (-(-1 : ℝ) ^ k / ((k : ℝ) + 1) * coeff m ((Xi inc (X : P → MvPowerSeries P ℝ) S - 1) ^ (k + 1))) * h3

end FiniteGas

/-- **`ln Ξ_S(w)`**, the branch that vanishes at `w = 0`, by its expansion. -/
noncomputable def lnXi {P : Type*} (inc : P → P → Prop) (S : Finset P) (w : P → ℂ) : ℂ := ∑' m, (logCoeff inc S m : ℂ) * mon w m

section FiniteStatement

variable {P : Type*} {inc : P → P → Prop} (hrefl : ∀ g, inc g g) (hsymm : ∀ g h, inc g h → inc h g)
include hrefl hsymm

lemma abs_logCoeff (S : Finset P) (m : P →₀ ℕ) : |logCoeff inc S m| = |MvPowerSeries.coeff m (plog (serM inc S))| := by
  rw [logCoeff_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The signs in (d). -/
lemma logCoeff_sign (S : Finset P) (m : P →₀ ℕ) : 0 ≤ (-1) ^ (m.degree + 1) * logCoeff inc S m := by
  have h1 := nn_neg_plog_serM hrefl hsymm S m
  rw [map_neg] at h1
  have h2 : ((-1 : ℝ) ^ m.degree) * (-1) ^ m.degree = 1 := by rw [← mul_pow]; norm_num
  have h3 : (-1 : ℝ) ^ (m.degree + 1) * ((-1) ^ m.degree * MvPowerSeries.coeff m (plog (serM inc S))) =
      -MvPowerSeries.coeff m (plog (serM inc S)) := by
    rw [pow_succ]; linear_combination (-MvPowerSeries.coeff m (plog (serM inc S))) * h2
  rw [logCoeff_eq, h3]; exact h1

omit hrefl hsymm in
lemma mon_neg {R : Type*} [CommRing R] (w : P → R) (m : P →₀ ℕ) : mon (fun g => -w g) m = (-1) ^ m.degree * mon w m := by
  rw [mon, mon, Finsupp.prod, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun g _ => neg_pow _ _

/-- **`Ξ_S(w) = exp (ln Ξ_S(w))`** where the expansion converges absolutely. -/
lemma exp_lnXi_of_absConv {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {S : Finset P} (h : AbsConv (plog (serM inc S)) r) {w : P → ℂ}
    (hw : ∀ g, ‖w g‖ ≤ r g) : Complex.exp (lnXi inc S w) = Xi inc w S := by
  have h1 := exp_ev_plog hrefl hsymm hr h (w := fun g => -w g) fun g => by rw [norm_neg]; exact hw g
  simp only [neg_neg] at h1
  have h2 : ∀ m, (logCoeff inc S m : ℂ) * mon w m =
      ((MvPowerSeries.coeff m (plog (serM inc S)) : ℝ) : ℂ) * mon (fun g => -w g) m := fun m => by
    rw [logCoeff_eq, mon_neg]; push_cast; ring
  have h3 : lnXi inc S w = ev (plog (serM inc S)) (fun g => -w g) := tsum_congr h2
  rw [h3]; exact h1

lemma hasSum_abs_logCoeff {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {S : Finset P} (hS : Pos inc r S) :
    HasSum (fun m => |logCoeff inc S m| * mon r m) (-Real.log (Xi inc (fun g => -r g) S)) := by
  have h1 := absConv_plog_serM hrefl hsymm hr S hS
  rw [← size_plog hrefl hsymm hr h1]
  have h2 : (fun m => |logCoeff inc S m| * mon r m) = trm (plog (serM inc S)) r := by
    funext m; rw [abs_logCoeff hrefl hsymm, trm]
  rw [h2]; exact Summable.hasSum h1

omit hrefl hsymm in
/-- Only the activities of the particles in `S` matter. -/
lemma mon_congr_of_subset {R : Type*} [CommMonoid R] {w w' : P → R} {S : Finset P} (h : ∀ g ∈ S, w g = w' g) {m : P →₀ ℕ}
    (hm : m.support ⊆ S) : mon w m = mon w' m :=
  Finsupp.prod_congr fun g hg => by rw [h g (hm hg)]

/-- **Finite gases at negative activity.** Let `r_g ≥ 0` and `S' ⊆ S'' ⊆ S`. In parts (a), (b) and (d) let `S` be positive at `r`.

* (a) `Ξ_{S''}(-r) ≤ Ξ_{S'}(-r)`.
* (b) If `|w_g| ≤ r_g` for all `g`, then `|Ξ_{S''}(w) / Ξ_{S'}(w)| ≥ Ξ_{S''}(-r) / Ξ_{S'}(-r)`. In particular `Ξ_S(w) ≠ 0`, and `S` is
  positive at every `r'` with `0 ≤ r'_g ≤ r_g`.
* (c) The power series of `ln Ξ_{S'}(-r) - ln Ξ_{S''}(-r)` in the variables `r_g` has no negative coefficients.
* (d) In the expansion `ln Ξ_S(w) = ∑_m c_m w^m` the signs are `(-1)^(|m|-1) c_m ≥ 0`. The series converges absolutely for
  `|w_g| ≤ r_g`, its exponential is `Ξ_S(w)`, and `∑_m |c_m| r^m = -ln Ξ_S(-r)`. -/
theorem finite_gas {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {S S' S'' : Finset P} (h1 : S' ⊆ S'') (h2 : S'' ⊆ S) :
    (Pos inc r S → Xi inc (fun g => -r g) S'' ≤ Xi inc (fun g => -r g) S') ∧
    (Pos inc r S → (∀ w : P → ℂ, (∀ g ∈ S, ‖w g‖ ≤ r g) →
        Xi inc (fun g => -r g) S'' / Xi inc (fun g => -r g) S' ≤ ‖Xi inc w S'' / Xi inc w S'‖ ∧ Xi inc w S ≠ 0) ∧
      ∀ r' : P → ℝ, (∀ g ∈ S, 0 ≤ r' g ∧ r' g ≤ r g) → Pos inc r' S) ∧
    (∀ m, 0 ≤ (-1) ^ m.degree * (logCoeff inc S' m - logCoeff inc S'' m)) ∧
    (Pos inc r S → (∀ m, 0 ≤ (-1) ^ (m.degree + 1) * logCoeff inc S m) ∧
      HasSum (fun m => |logCoeff inc S m| * mon r m) (-Real.log (Xi inc (fun g => -r g) S)) ∧
      ∀ w : P → ℂ, (∀ g ∈ S, ‖w g‖ ≤ r g) → (Summable fun m => ‖(logCoeff inc S m : ℂ) * mon w m‖) ∧
        Complex.exp (∑' m, (logCoeff inc S m : ℂ) * mon w m) = Xi inc w S) := by
  classical
  refine ⟨fun hS => hS.anti hrefl hsymm hr h1 h2, fun hS => ⟨fun w hw => ⟨?_, hS.ne_zero hrefl hsymm hr hw⟩, fun r' hr' =>
    hS.mono hrefl hsymm (fun g hg => (hr' g hg).1) fun g hg => (hr' g hg).2⟩, fun m => ?_, fun hS =>
    ⟨logCoeff_sign hrefl hsymm S, hasSum_abs_logCoeff hrefl hsymm hr hS, fun w hw => ?_⟩⟩
  · have a1 : 0 < Xi inc (fun g => -r g) S' := hS _ (h1.trans h2)
    have a2 : Xi inc w S' ≠ 0 := (hS.subset (h1.trans h2)).ne_zero hrefl hsymm hr fun g hg => hw g ((h1.trans h2) hg)
    rw [norm_div, div_le_div_iff₀ a1 (norm_pos_iff.2 a2), mul_comm]
    exact hS.norm_mul_le hrefl hsymm hr hw S'' h2 S' h1
  · have a1 := nn_plog_sub hrefl hsymm S'' S' h1 m
    have a2 : ((-1 : ℝ) ^ m.degree) * (-1) ^ m.degree = 1 := by rw [← mul_pow]; norm_num
    rw [map_sub] at a1
    rw [logCoeff_eq, logCoeff_eq]
    calc (0 : ℝ) ≤ _ := a1
      _ = _ := by linear_combination (-(MvPowerSeries.coeff m (plog (serM inc S')) - MvPowerSeries.coeff m (plog (serM inc S'')))) * a2
  · -- activities outside `S` are set equal to zero
    set w' : P → ℂ := fun g => if g ∈ S then w g else 0 with hw'
    have b1 : ∀ g, ‖w' g‖ ≤ r g := fun g => by
      rw [hw']; beta_reduce
      split_ifs with hg
      · exact hw g hg
      · rw [norm_zero]; exact hr g
    have b2 : ∀ g ∈ S, w g = w' g := fun g hg => by rw [hw']; simp only [hg, ite_true]
    have b3 : ∀ m, (logCoeff inc S m : ℂ) * mon w m = (logCoeff inc S m : ℂ) * mon w' m := fun m => by
      by_cases hm : m.support ⊆ S
      · rw [mon_congr_of_subset b2 hm]
      · rw [logCoeff_eq_zero hm, Complex.ofReal_zero, zero_mul, zero_mul]
    simp only [b3]
    refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hasSum_abs_logCoeff hrefl hsymm hr hS).summable, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_mon_le b1 m) (abs_nonneg _)
    · rw [Xi_congr b2]
      exact exp_lnXi_of_absConv hrefl hsymm hr (absConv_plog_serM hrefl hsymm hr S hS) b1

omit hrefl hsymm in
/-- Only the activities of the particles in `S` matter. -/
lemma lnXi_congr {S : Finset P} {w w' : P → ℂ} (h : ∀ g ∈ S, w g = w' g) : lnXi inc S w = lnXi inc S w' := by
  refine tsum_congr fun m => ?_
  by_cases hm : m.support ⊆ S
  · rw [mon_congr_of_subset h hm]
  · rw [logCoeff_eq_zero hm, Complex.ofReal_zero, zero_mul, zero_mul]

omit hrefl hsymm in
/-- Another name for the particles does not change the logarithm. -/
lemma lnXi_map {Q : Type*} {inc' : Q → Q → Prop} (e : P ↪ Q) (h : ∀ a b, inc' (e a) (e b) ↔ inc a b) (S : Finset P) (w : Q → ℂ) :
    lnXi inc' (S.map e) w = lnXi inc S fun g => w (e g) := by
  classical
  have hsup : Function.support (fun m : Q →₀ ℕ => (logCoeff inc' (S.map e) m : ℂ) * mon w m) ⊆ Set.range (Finsupp.embDomain e) := by
    intro m hm
    have h1 : m.support ⊆ S.map e := by
      by_contra h2
      exact hm (by show (logCoeff inc' (S.map e) m : ℂ) * mon w m = 0; rw [logCoeff_eq_zero h2, Complex.ofReal_zero, zero_mul])
    refine ⟨m.comapDomain e e.injective.injOn, Finsupp.embDomain_comapDomain fun g hg => ?_⟩
    obtain ⟨g', -, rfl⟩ := Finset.mem_map.1 (h1 hg)
    exact ⟨g', rfl⟩
  rw [lnXi, ← (Finsupp.embDomain_injective e).tsum_eq hsup, lnXi]
  refine tsum_congr fun m => ?_
  rw [logCoeff_map e h, mon, Finsupp.prod_embDomain]; rfl

omit hrefl hsymm in
/-- If all activities vanish, the logarithm is zero. -/
lemma lnXi_eq_zero {S : Finset P} {w : P → ℂ} (h : ∀ g ∈ S, w g = 0) : lnXi inc S w = 0 := by
  refine (tsum_congr fun m => ?_).trans tsum_zero
  by_cases hm : m.support ⊆ S
  · by_cases h0 : m = 0
    · rw [h0, logCoeff, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_plog, Complex.ofReal_zero, zero_mul]
    · obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.2 h0
      have h1 : mon w m = 0 := by
        rw [mon, Finsupp.prod]
        refine Finset.prod_eq_zero hg ?_
        rw [h g (hm hg), zero_pow (Finsupp.mem_support_iff.1 hg)]
      rw [h1, mul_zero]
  · rw [logCoeff_eq_zero hm, Complex.ofReal_zero, zero_mul]

/-- **Removing particles**: for `S' ⊆ S` and `|w_g| ≤ r_g` the terms of `ln Ξ_S(w)` that contain only particles of `S'` add up to `ln Ξ_{S'}(w)`. The
other terms are bounded by their absolute values at `r`, so that `|ln Ξ_S(w) - ln Ξ_{S'}(w)| ≤ ln (Ξ_{S'}(-r) / Ξ_S(-r))`. -/
lemma norm_lnXi_sub_le {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {S' S : Finset P} (h : S' ⊆ S) (hS : Pos inc r S) {w : P → ℂ}
    (hw : ∀ g, ‖w g‖ ≤ r g) :
    ‖lnXi inc S w - lnXi inc S' w‖ ≤ Real.log (Xi inc (fun g => -r g) S' / Xi inc (fun g => -r g) S) := by
  classical
  have h1 := hasSum_abs_logCoeff hrefl hsymm hr hS
  have h2 := hasSum_abs_logCoeff hrefl hsymm hr (hS.subset h)
  have hw1 : ∀ T : Finset P, Pos inc r T → Summable fun m => (logCoeff inc T m : ℂ) * mon w m := fun T hT =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_mon_le hw m) (abs_nonneg _)) (hasSum_abs_logCoeff hrefl hsymm hr hT).summable)
  rw [lnXi, lnXi, ← (hw1 S hS).tsum_sub (hw1 S' (hS.subset h)), Real.log_div (hS _ h).ne' (hS _ Finset.Subset.rfl).ne']
  have h3 : HasSum (fun m => |logCoeff inc S m| * mon r m - |logCoeff inc S' m| * mon r m)
      (Real.log (Xi inc (fun g => -r g) S') - Real.log (Xi inc (fun g => -r g) S)) := by
    have := h1.sub h2
    rwa [neg_sub_neg] at this
  refine tsum_of_norm_bounded h3 fun m => ?_
  by_cases hm : m.support ⊆ S'
  · rw [logCoeff_congr hrefl hsymm (hm.trans h) hm, sub_self, sub_self, norm_zero]
  · rw [logCoeff_eq_zero hm, Complex.ofReal_zero, zero_mul, sub_zero, abs_zero, zero_mul, sub_zero, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_mon_le hw m) (abs_nonneg _)

/-- The logarithm is analytic where the activities are analytic and bounded by `r`. -/
lemma lnXi_differentiableOn {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {S : Finset P} (hS : Pos inc r S) {U : Set ℂ} (hU : IsOpen U) {w : ℂ → P → ℂ}
    (hd : ∀ g, DifferentiableOn ℂ (fun t => w t g) U) (hw : ∀ t ∈ U, ∀ g, ‖w t g‖ ≤ r g) :
    DifferentiableOn ℂ (fun t => lnXi inc S (w t)) U := by
  refine Complex.differentiableOn_tsum_of_summable_norm (hasSum_abs_logCoeff hrefl hsymm hr hS).summable (fun m => ?_) hU
    fun m t ht => ?_
  · refine DifferentiableOn.const_mul ?_ _
    have h1 : (fun t => mon (w t) m) = fun t => ∏ g ∈ m.support, w t g ^ m g := by funext t; rfl
    rw [h1]
    exact DifferentiableOn.fun_finsetProd fun g _ => (hd g).pow _
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_mon_le (hw t ht) m) (abs_nonneg _)

end FiniteStatement

/-! ## 5. Large systems: the existence of the pressure

Collections of particles are ordered by their first site. -/

section FirstSite

variable {d : ℕ}

/-- **The first site** of a finite set of sites is the smallest one in lexicographic order (`0` for the empty set). -/
noncomputable def firstSite (s : Finset (Site d)) : Site d :=
  if h : s.Nonempty then ofLex ((s.image toLex).min' (h.image _)) else 0

lemma firstSite_mem {s : Finset (Site d)} (h : s.Nonempty) : firstSite s ∈ s := by
  rw [firstSite, dite_eq_left h]
  obtain ⟨x, hx, h1⟩ := Finset.mem_image.1 ((s.image toLex).min'_mem (h.image _))
  rw [← h1, ofLex_toLex]; exact hx

lemma firstSite_le {s : Finset (Site d)} {x : Site d} (hx : x ∈ s) : toLex (firstSite s) ≤ toLex x := by
  rw [firstSite, dite_eq_left ⟨x, hx⟩, toLex_ofLex]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)

lemma firstSite_eq {s : Finset (Site d)} {x : Site d} (hx : x ∈ s) (h : ∀ y ∈ s, toLex x ≤ toLex y) : firstSite s = x :=
  toLex.injective (le_antisymm (firstSite_le hx) (h _ (firstSite_mem ⟨x, hx⟩)))

lemma firstSite_image_add {s : Finset (Site d)} (h : s.Nonempty) (a : Site d) :
    firstSite (s.image fun x => x + a) = firstSite s + a := by
  refine firstSite_eq (Finset.mem_image_of_mem _ (firstSite_mem h)) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  rw [toLex_add, toLex_add]
  exact add_le_add (firstSite_le hx) le_rfl

end FirstSite

/-- **Particles that can be translated on the lattice.** The incompatibility is invariant under translations, and every particle
has a site that is translated with it. -/
structure TransGas (d : ℕ) (P : Type*) where
  inc : P → P → Prop
  refl : ∀ g, inc g g
  symm : ∀ g h, inc g h → inc h g
  shift : Site d → P ↪ P
  shift_shift : ∀ a b g, shift a (shift b g) = shift (a + b) g
  shift_zero : ∀ g, shift 0 g = g
  inc_shift : ∀ a g h, inc (shift a g) (shift a h) ↔ inc g h
  site : P → Site d
  site_shift : ∀ a g, site (shift a g) = site g + a

namespace TransGas

variable {d : ℕ} {P : Type*} (G : TransGas d P)

/-- The first site of a collection `m`: the smallest site of its particles. -/
noncomputable def first (m : P →₀ ℕ) : Site d := firstSite (m.support.image G.site)

/-- Translation of a collection. -/
noncomputable def shiftM (a : Site d) (m : P →₀ ℕ) : P →₀ ℕ := m.embDomain (G.shift a)

/-- **The coefficient `c_m`** depends only on the particles of `m`. -/
noncomputable def coef (m : P →₀ ℕ) : ℝ := logCoeff G.inc m.support m

/-- The collections whose first site is the origin. -/
def M0 : Set (P →₀ ℕ) := {m | m ≠ 0 ∧ G.first m = 0}

lemma support_shiftM (a : Site d) (m : P →₀ ℕ) : (G.shiftM a m).support = m.support.map (G.shift a) :=
  Finsupp.support_embDomain _ _

lemma shiftM_shiftM (a b : Site d) (m : P →₀ ℕ) : G.shiftM a (G.shiftM b m) = G.shiftM (a + b) m := by
  rw [shiftM, shiftM, shiftM, Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
    ← Finsupp.mapDomain_comp]
  congr 1
  funext g; exact G.shift_shift a b g

lemma shiftM_zero (m : P →₀ ℕ) : G.shiftM 0 m = m := by
  rw [shiftM, Finsupp.embDomain_eq_mapDomain]
  have h : (⇑(G.shift 0) : P → P) = id := by funext g; exact G.shift_zero g
  rw [h, Finsupp.mapDomain_id]

lemma shiftM_injective (a : Site d) : Function.Injective (G.shiftM a) := Finsupp.embDomain_injective _

lemma shiftM_ne_zero (a : Site d) {m : P →₀ ℕ} (hm : m ≠ 0) : G.shiftM a m ≠ 0 := fun h => hm (by
  have h1 := congrArg (G.shiftM (-a)) h
  rw [shiftM_shiftM, neg_add_cancel, shiftM_zero] at h1
  rw [h1, shiftM, Finsupp.embDomain_zero])

lemma first_shiftM (a : Site d) {m : P →₀ ℕ} (hm : m ≠ 0) : G.first (G.shiftM a m) = G.first m + a := by
  classical
  have h1 : (m.support.image G.site).Nonempty := (Finsupp.support_nonempty_iff.2 hm).image _
  rw [first, first, support_shiftM, ← firstSite_image_add h1]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨G.site g, ⟨g, hg, rfl⟩, (G.site_shift a g).symm⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨G.shift a g, ⟨g, hg, rfl⟩, G.site_shift a g⟩

lemma first_mem {m : P →₀ ℕ} (hm : m ≠ 0) : ∃ g ∈ m.support, G.site g = G.first m := by
  classical
  obtain ⟨g, hg, h⟩ := Finset.mem_image.1 (firstSite_mem ((Finsupp.support_nonempty_iff.2 hm).image G.site))
  exact ⟨g, hg, h⟩

/-- The part of a collection that is translated to the origin. -/
lemma shiftM_neg_first_mem {m : P →₀ ℕ} (hm : m ≠ 0) : G.shiftM (-G.first m) m ∈ G.M0 :=
  ⟨G.shiftM_ne_zero _ hm, by rw [first_shiftM _ _ hm, add_neg_cancel]⟩

lemma shiftM_first (m : P →₀ ℕ) : G.shiftM (G.first m) (G.shiftM (-G.first m) m) = m := by
  rw [shiftM_shiftM, add_neg_cancel, shiftM_zero]

/-- **The coefficients do not change under translations.** -/
lemma coef_shiftM (a : Site d) (m : P →₀ ℕ) : G.coef (G.shiftM a m) = G.coef m := by
  rw [coef, coef, support_shiftM]
  exact logCoeff_map (G.shift a) (G.inc_shift a) m.support m

lemma mon_shiftM {R : Type*} [CommMonoid R] {w : P → R} (hw : ∀ a g, w (G.shift a g) = w g) (a : Site d) (m : P →₀ ℕ) :
    mon w (G.shiftM a m) = mon w m := by
  rw [mon, shiftM, Finsupp.prod_embDomain, mon]
  exact Finsupp.prod_congr fun g _ => by rw [hw]

lemma logCoeff_eq_coef {S : Finset P} {m : P →₀ ℕ} (h : m.support ⊆ S) : logCoeff G.inc S m = G.coef m :=
  logCoeff_congr G.refl G.symm h Finset.Subset.rfl

/-- A collection is determined by its first site and its translate with the first site `0`. -/
lemma shiftM_pair_injective : Function.Injective fun p : Site d × G.M0 => G.shiftM p.1 p.2 := by
  rintro ⟨x, m⟩ ⟨x', m'⟩ h
  have h1 : G.shiftM x m = G.shiftM x' m' := h
  have h2 := congrArg G.first h1
  rw [first_shiftM _ _ m.2.1, first_shiftM _ _ m'.2.1, m.2.2, m'.2.2, zero_add, zero_add] at h2
  subst h2
  rw [Subtype.ext (G.shiftM_injective _ h1)]

lemma shiftM_sub_injective (B : Finset (Site d)) : Function.Injective fun p : B × G.M0 => G.shiftM p.1 p.2 :=
  fun p q h => by
    have h1 : ((p.1 : Site d), p.2) = ((q.1 : Site d), q.2) := G.shiftM_pair_injective h
    exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2

/-- The collections in a finite system have their first site in a finite set. -/
lemma mem_range_shiftM {S : Finset P} {B : Finset (Site d)} (hB : ∀ g ∈ S, G.site g ∈ B) {m : P →₀ ℕ} (hm : m ≠ 0)
    (hmS : m.support ⊆ S) : m ∈ Set.range fun p : B × G.M0 => G.shiftM p.1 p.2 := by
  obtain ⟨g, hg, h2⟩ := G.first_mem hm
  exact ⟨(⟨G.first m, h2 ▸ hB g (hmS hg)⟩, ⟨_, G.shiftM_neg_first_mem hm⟩), G.shiftM_first m⟩

/-- **The sum over all collections in a finite system, ordered by the first site.** -/
lemma tsum_eq_sum_first {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : (P →₀ ℕ) → E} (hF : Summable F) {S : Finset P}
    (hFS : ∀ m, ¬ (m ≠ 0 ∧ m.support ⊆ S) → F m = 0) {B : Finset (Site d)} (hB : ∀ g ∈ S, G.site g ∈ B) :
    ∑' m, F m = ∑ x ∈ B, ∑' m : G.M0, F (G.shiftM x m) := by
  have hinj := G.shiftM_sub_injective B
  have hrange : Function.support F ⊆ Set.range fun p : B × G.M0 => G.shiftM p.1 p.2 := fun m hm => by
    have h1 : m ≠ 0 ∧ m.support ⊆ S := by
      by_contra h; exact hm (hFS m h)
    exact G.mem_range_shiftM hB h1.1 h1.2
  rw [← hinj.tsum_eq hrange]
  refine (Summable.tsum_prod (hF.comp_injective hinj)).trans ?_
  rw [tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach B fun x => ∑' m : G.M0, F (G.shiftM x m)

/-- **Finite systems in cubes**: the particles of `S n` belong to sites of the cube `{0, …, n-1}^d`, and every finite set of
particles lies in `S n` after a translation that brings it deep into the cube. -/
structure Cubes (S : ℕ → Finset P) : Prop where
  site_mem : ∀ n, ∀ g ∈ S n, ∀ i, 0 ≤ G.site g i ∧ G.site g i < n
  inner : ∀ F : Finset P, ∃ k : ℕ, ∀ (n : ℕ) (x : Site d), (∀ i, (k : ℤ) ≤ x i ∧ x i + k < n) → ∀ g ∈ F, G.shift x g ∈ S n

end TransGas

section BoxLimit

/-- The fraction of the sites of a large cube that are far from its boundary tends to one. -/
lemma tendsto_inner_fraction (d k : ℕ) : Tendsto (fun n : ℕ => (((n : ℝ) - 2 * k) / n) ^ d) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 - (2 * k : ℝ) / (n : ℝ)) ^ d) atTop (𝓝 ((1 - 0) ^ d)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow d
  rw [sub_zero, one_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sub_div, div_self hn']

/-- The inner sites of the cube `{0, …, n-1}^d`. -/
def innerSites (d k n : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Ico (k : ℤ) (n - k)

lemma mem_innerSites {d k n : ℕ} {x : Site d} : x ∈ innerSites d k n ↔ ∀ i, (k : ℤ) ≤ x i ∧ x i + k < n := by
  simp only [innerSites, Fintype.mem_piFinset, Finset.mem_Ico, lt_sub_iff_add_lt]

lemma card_innerSites {d k n : ℕ} (h : 2 * k ≤ n) : ((innerSites d k n).card : ℝ) = ((n : ℝ) - 2 * k) ^ d := by
  rw [innerSites, Fintype.card_piFinset]
  simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ((n : ℤ) - k - k).toNat = n - 2 * k := by omega
  rw [h2, Nat.cast_pow, Nat.cast_sub h]; push_cast; ring

/-- The box `{0, …, n-1}^d`. -/
def boxSites (d n : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Ico 0 (n : ℤ)

lemma mem_boxSites {d n : ℕ} {x : Site d} : x ∈ boxSites d n ↔ ∀ i, 0 ≤ x i ∧ x i < n := by
  simp [boxSites, Fintype.mem_piFinset]

lemma card_boxSites (d n : ℕ) : (boxSites d n).card = n ^ d := by
  rw [boxSites, Fintype.card_piFinset]; simp

lemma cast_card_boxSites (d n : ℕ) : ((boxSites d n).card : ℝ) = (n : ℝ) ^ d := by rw [card_boxSites, Nat.cast_pow]

lemma innerSites_subset (d k n : ℕ) : innerSites d k n ⊆ boxSites d n := fun x hx => by
  rw [mem_innerSites] at hx
  rw [mem_boxSites]
  exact fun i => ⟨by have := (hx i).1; omega, by have := (hx i).2; omega⟩

end BoxLimit

namespace TransGas

variable {d : ℕ} {P : Type*} (G : TransGas d P) {S : ℕ → Finset P} {r : P → ℝ}

/-- **The first claim of the lemma**: all translates of a finite set of collections lie in large cubes. -/
lemma sum_M0_le (hS : G.Cubes S) (hr : ∀ g, 0 ≤ r g) (hinv : ∀ a g, r (G.shift a g) = r g) (hpos : ∀ L, Pos G.inc r L) {c : ℝ}
    (hc : ∀ n, -Real.log (Xi G.inc (fun g => -r g) (S n)) ≤ c * (n : ℝ) ^ d) (F : Finset G.M0) :
    ∑ m ∈ F, |G.coef m| * mon r m ≤ c := by
  classical
  obtain ⟨k, hk⟩ := hS.inner (F.biUnion fun m => (m : P →₀ ℕ).support)
  set X := ∑ m ∈ F, |G.coef m| * mon r m with hX
  have key : ∀ n : ℕ, 2 * k ≤ n → ((n : ℝ) - 2 * k) ^ d * X ≤ c * (n : ℝ) ^ d := fun n hn => by
    have hinj := G.shiftM_pair_injective
    have h1 := hasSum_abs_logCoeff G.refl G.symm hr (hpos (S n))
    have h2 : ∑ q ∈ (innerSites d k n ×ˢ F).map ⟨_, hinj⟩, |logCoeff G.inc (S n) q| * mon r q ≤
        -Real.log (Xi G.inc (fun g => -r g) (S n)) :=
      sum_le_hasSum _ (fun q _ => mul_nonneg (abs_nonneg _) (mon_nonneg hr q)) h1
    have h3 : ∑ q ∈ (innerSites d k n ×ˢ F).map ⟨_, hinj⟩, |logCoeff G.inc (S n) q| * mon r q =
        ((n : ℝ) - 2 * k) ^ d * X := by
      rw [Finset.sum_map, Finset.sum_product, ← card_innerSites hn, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun m hm => ?_
      show |logCoeff G.inc (S n) (G.shiftM x m)| * mon r (G.shiftM x m) = _
      have h4 : (G.shiftM x m).support ⊆ S n := by
        rw [support_shiftM]
        intro g hg
        obtain ⟨g', hg', rfl⟩ := Finset.mem_map.1 hg
        exact hk n x (mem_innerSites.1 hx) g' (Finset.mem_biUnion.2 ⟨m, hm, hg'⟩)
      rw [G.logCoeff_eq_coef h4, coef_shiftM, G.mon_shiftM hinv]
    rw [← h3]; exact h2.trans (hc n)
  -- large cubes
  have h1 : Tendsto (fun n : ℕ => (((n : ℝ) - 2 * k) / n) ^ d * X) atTop (𝓝 (1 * X)) := (tendsto_inner_fraction d k).mul_const X
  rw [one_mul] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop (2 * k), eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hn']
  exact key n hn

/-- **Existence of the pressure.** Let the activities `r_g ≥ 0` be invariant, let every finite set of particles be positive at `r`,
and let `-ln Ξ_V(-r) ≤ c |V|` for the cubes `V`. Then `∑ |c_m| r^m ≤ c`, where the sum runs over the collections `m` whose first
site is the origin, and for invariant activities with `|w_g| ≤ r_g` the logarithm `|V|⁻¹ ln Ξ_V(w)` converges to `∑ c_m w^m`,
uniformly in `w`. -/
theorem volume (hS : G.Cubes S) (hr : ∀ g, 0 ≤ r g) (hinv : ∀ a g, r (G.shift a g) = r g) (hpos : ∀ L, Pos G.inc r L) {c : ℝ}
    (hc : ∀ n, -Real.log (Xi G.inc (fun g => -r g) (S n)) ≤ c * (n : ℝ) ^ d) :
    (Summable fun m : G.M0 => |G.coef m| * mon r m) ∧ ∑' m : G.M0, |G.coef m| * mon r m ≤ c ∧
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ w : P → ℂ, (∀ a g, w (G.shift a g) = w g) → (∀ g, ‖w g‖ ≤ r g) →
        ‖lnXi G.inc (S n) w / (n : ℂ) ^ d - ∑' m : G.M0, (G.coef m : ℂ) * mon w m‖ ≤ δ := by
  classical
  have h0 : ∀ m : G.M0, 0 ≤ |G.coef m| * mon r m := fun m => mul_nonneg (abs_nonneg _) (mon_nonneg hr _)
  have hsum : Summable fun m : G.M0 => |G.coef m| * mon r m :=
    summable_of_sum_le h0 (G.sum_M0_le hS hr hinv hpos hc)
  set T := ∑' m : G.M0, |G.coef m| * mon r m with hT
  have hT0 : 0 ≤ T := tsum_nonneg h0
  refine ⟨hsum, hsum.tsum_le_of_sum_le (G.sum_M0_le hS hr hinv hpos hc), fun δ hδ => ?_⟩
  -- finitely many collections carry almost the whole sum
  obtain ⟨F, hF⟩ : ∃ F : Finset G.M0, T - δ / 2 < ∑ m ∈ F, |G.coef m| * mon r m := by
    have h1 := hsum.hasSum
    exact ((tendsto_order.1 h1).1 (T - δ / 2) (by linarith)).exists
  obtain ⟨k, hk⟩ := hS.inner (F.biUnion fun m => (m : P →₀ ℕ).support)
  have hfrac : ∀ᶠ n : ℕ in atTop, T * (1 - (((n : ℝ) - 2 * k) / n) ^ d) < δ / 2 := by
    have h1 : Tendsto (fun n : ℕ => T * (1 - (((n : ℝ) - 2 * k) / n) ^ d)) atTop (𝓝 (T * (1 - 1))) :=
      (tendsto_const_nhds.sub (tendsto_inner_fraction d k)).const_mul T
    rw [sub_self, mul_zero] at h1
    exact h1.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hfrac, eventually_ge_atTop (2 * k), eventually_gt_atTop 0] with n hn1 hn2 hn0 w hw hwr
  have hn' : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  -- the terms
  set u : G.M0 → ℂ := fun m => (G.coef m : ℂ) * mon w m with hu
  have hun : ∀ m, ‖u m‖ ≤ |G.coef m| * mon r m := fun m => by
    rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_mon_le hwr m) (abs_nonneg _)
  have hus : Summable u := Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hun hsum)
  set f : (P →₀ ℕ) → ℂ := fun q => (logCoeff G.inc (S n) q : ℂ) * mon w q with hf
  have hfs : Summable f := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      (hasSum_abs_logCoeff G.refl G.symm hr (hpos (S n))).summable)
    rw [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_mon_le hwr q) (abs_nonneg _)
  have hfu : ∀ x (m : G.M0), f (G.shiftM x m) = if (G.shiftM x m).support ⊆ S n then u m else 0 := fun x m => by
    rw [hf]; beta_reduce
    split_ifs with h
    · rw [G.logCoeff_eq_coef h, coef_shiftM, G.mon_shiftM hw]
    · rw [logCoeff_eq_zero h, Complex.ofReal_zero, zero_mul]
  -- the sum over the first site
  have hdec : lnXi G.inc (S n) w = ∑ x ∈ boxSites d n, ∑' m : G.M0, f (G.shiftM x m) := by
    refine G.tsum_eq_sum_first hfs (S := S n) (fun m hm => ?_) fun g hg => mem_boxSites.2 (hS.site_mem n g hg)
    by_cases h1 : m.support ⊆ S n
    · have h2 : m = 0 := by
        by_contra h2; exact hm ⟨h2, h1⟩
      rw [hf, h2]; beta_reduce
      have h3 : logCoeff G.inc (S n) (0 : P →₀ ℕ) = 0 := by
        rw [logCoeff, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_plog]
      rw [h3, Complex.ofReal_zero, zero_mul]
    · rw [hf]; beta_reduce; rw [logCoeff_eq_zero h1, Complex.ofReal_zero, zero_mul]
  -- the contribution of one site to the difference
  have hsite : ∀ x, ‖(∑' m, u m) - ∑' m : G.M0, f (G.shiftM x m)‖ ≤
      ∑' m : G.M0, if (G.shiftM x m).support ⊆ S n then 0 else |G.coef m| * mon r m := fun x => by
    have h1 : Summable fun m : G.M0 => f (G.shiftM x m) := hfs.comp_injective fun m m' h =>
      Subtype.ext (G.shiftM_injective x h)
    have h2 : Summable fun m : G.M0 => if (G.shiftM x m).support ⊆ S n then 0 else |G.coef m| * mon r m :=
      Summable.of_nonneg_of_le (fun m => by split_ifs <;> first | exact le_rfl | exact h0 m)
        (fun m => by split_ifs <;> first | exact h0 m | exact le_rfl) hsum
    rw [← hus.tsum_sub h1]
    refine tsum_of_norm_bounded h2.hasSum fun m => ?_
    rw [hfu]
    split_ifs
    · rw [sub_self, norm_zero]
    · rw [sub_zero]; exact hun m
  have hall : ∀ x, ‖(∑' m, u m) - ∑' m : G.M0, f (G.shiftM x m)‖ ≤ T := fun x => by
    refine (hsite x).trans (Summable.tsum_le_tsum (fun m => ?_) ?_ hsum)
    · split_ifs
      · exact h0 m
      · exact le_rfl
    · exact Summable.of_nonneg_of_le (fun m => by split_ifs <;> first | exact le_rfl | exact h0 m)
        (fun m => by split_ifs <;> first | exact h0 m | exact le_rfl) hsum
  have hdeep : ∀ x ∈ innerSites d k n, ‖(∑' m, u m) - ∑' m : G.M0, f (G.shiftM x m)‖ ≤ δ / 2 := fun x hx => by
    refine (hsite x).trans ?_
    have h1 : HasSum (fun m : G.M0 => if m ∈ F then |G.coef m| * mon r m else 0) (∑ m ∈ F, |G.coef m| * mon r m) := by
      have h2 : HasSum (fun m : G.M0 => if m ∈ F then |G.coef m| * mon r m else 0)
          (∑ m ∈ F, if m ∈ F then |G.coef m| * mon r m else 0) :=
        hasSum_sum_of_ne_finset_zero fun m hm => ite_eq_right hm
      have h3 : ∑ m ∈ F, (if m ∈ F then |G.coef m| * mon r m else 0) = ∑ m ∈ F, |G.coef m| * mon r m :=
        Finset.sum_congr rfl fun m hm => by simp only [hm, ite_true]
      rwa [h3] at h2
    have h2 := hsum.hasSum.sub h1
    have h3 : ∑' m : G.M0, (if (G.shiftM x m).support ⊆ S n then 0 else |G.coef m| * mon r m) ≤
        T - ∑ m ∈ F, |G.coef m| * mon r m := by
      refine hasSum_le (fun m => ?_) (Summable.hasSum (Summable.of_nonneg_of_le
        (fun m => by split_ifs <;> first | exact le_rfl | exact h0 m)
        (fun m => by split_ifs <;> first | exact h0 m | exact le_rfl) hsum)) h2
      by_cases hm : m ∈ F
      · have h4 : (G.shiftM x m).support ⊆ S n := by
          rw [support_shiftM]
          intro g hg
          obtain ⟨g', hg', rfl⟩ := Finset.mem_map.1 hg
          exact hk n x (mem_innerSites.1 hx) g' (Finset.mem_biUnion.2 ⟨m, hm, hg'⟩)
        simp only [h4, hm, ite_true, sub_self, le_refl]
      · simp only [hm, ite_false, sub_zero]
        split_ifs
        · exact h0 m
        · exact le_rfl
    linarith
  -- all sites together
  have hdiff : (n : ℂ) ^ d * (∑' m, u m) - lnXi G.inc (S n) w =
      ∑ x ∈ boxSites d n, ((∑' m, u m) - ∑' m : G.M0, f (G.shiftM x m)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hdec]
    congr 2
    have h1 := cast_card_boxSites d n
    exact_mod_cast h1.symm
  have hbound : ‖(n : ℂ) ^ d * (∑' m, u m) - lnXi G.inc (S n) w‖ ≤ (n : ℝ) ^ d * δ := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_sdiff (innerSites_subset d k n)]
    have h1 : ∑ x ∈ innerSites d k n, ‖(∑' m, u m) - ∑' m : G.M0, f (G.shiftM x m)‖ ≤ ((n : ℝ) - 2 * k) ^ d * (δ / 2) := by
      refine (Finset.sum_le_sum hdeep).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, card_innerSites hn2]
    have h2 : ∑ x ∈ boxSites d n \ innerSites d k n, ‖(∑' m, u m) - ∑' m : G.M0, f (G.shiftM x m)‖ ≤
        ((n : ℝ) ^ d - ((n : ℝ) - 2 * k) ^ d) * T := by
      refine (Finset.sum_le_sum fun x _ => hall x).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (innerSites_subset d k n),
        Nat.cast_sub (Finset.card_le_card (innerSites_subset d k n)), cast_card_boxSites, card_innerSites hn2]
    have h3 : ((n : ℝ) - 2 * k) ^ d ≤ (n : ℝ) ^ d := by
      have h4 : (2 * k : ℝ) ≤ n := by exact_mod_cast hn2
      exact pow_le_pow_left₀ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]) d
    have h4 : ((n : ℝ) ^ d - ((n : ℝ) - 2 * k) ^ d) * T = (n : ℝ) ^ d * (T * (1 - (((n : ℝ) - 2 * k) / n) ^ d)) := by
      rw [div_pow]; field_simp
    calc _ ≤ ((n : ℝ) ^ d - ((n : ℝ) - 2 * k) ^ d) * T + ((n : ℝ) - 2 * k) ^ d * (δ / 2) := add_le_add h2 h1
      _ ≤ (n : ℝ) ^ d * (δ / 2) + (n : ℝ) ^ d * (δ / 2) := by
          rw [h4]
          exact add_le_add (mul_le_mul_of_nonneg_left hn1.le hn'.le) (mul_le_mul_of_nonneg_right h3 (by linarith))
      _ = (n : ℝ) ^ d * δ := by ring
  have hnc : (n : ℂ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn0.ne')
  have h5 : lnXi G.inc (S n) w / (n : ℂ) ^ d - ∑' m, u m = -(((n : ℂ) ^ d * (∑' m, u m) - lnXi G.inc (S n) w) / (n : ℂ) ^ d) := by
    field_simp; ring
  rw [h5, norm_neg, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ hn', mul_comm δ]
  exact hbound

/-- **The expansion in every finite system** converges absolutely if the sum over the collections with the first site `0` does: the
first site of a collection in `S` is one of finitely many sites. -/
lemma absConv_of_M0 (hr : ∀ g, 0 ≤ r g) (hinv : ∀ a g, r (G.shift a g) = r g)
    (h : Summable fun m : G.M0 => |G.coef m| * mon r m) (L : Finset P) : AbsConv (plog (serM G.inc L)) r := by
  classical
  have h0 : ∀ m : G.M0, 0 ≤ |G.coef m| * mon r m := fun m => mul_nonneg (abs_nonneg _) (mon_nonneg hr _)
  set B : Finset (Site d) := L.image G.site with hB
  have hterm : ∀ m, trm (plog (serM G.inc L)) r m = |logCoeff G.inc L m| * mon r m := fun m => by
    rw [abs_logCoeff G.refl G.symm, trm]
  refine ((G.shiftM_sub_injective B).summable_iff (f := trm (plog (serM G.inc L)) r) fun m hm => ?_).1 ?_
  · rw [hterm]
    by_cases h1 : m.support ⊆ L
    · by_cases h2 : m = 0
      · rw [h2, logCoeff, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_plog, abs_zero, zero_mul]
      · exact absurd (G.mem_range_shiftM (fun g hg => Finset.mem_image_of_mem _ hg) h2 h1) hm
    · rw [logCoeff_eq_zero h1, abs_zero, zero_mul]
  · have h1 : Summable fun p : B × G.M0 => |G.coef p.2| * mon r p.2 := by
      rw [summable_prod_of_nonneg fun p => h0 p.2]
      exact ⟨fun _ => h, (hasSum_fintype _).summable⟩
    refine Summable.of_nonneg_of_le (fun p => trm_nonneg hr _ _) (fun p => ?_) h1
    show trm (plog (serM G.inc L)) r (G.shiftM p.1 p.2) ≤ _
    rw [hterm]
    by_cases h2 : (G.shiftM p.1 p.2).support ⊆ L
    · rw [G.logCoeff_eq_coef h2, coef_shiftM, G.mon_shiftM hinv]
    · rw [logCoeff_eq_zero h2, abs_zero, zero_mul]; exact h0 p.2

/-- **The expansion of a finite system compared with the sum over `M₀`.** Each collection of particles of `L` is a translate of a collection with the first
site `0`, and its first site belongs to the set `B` of the sites of the particles. Hence `∑ |c_m| r^m`, the sum over the collections in `L`, is at most
`|B|` times the sum over the collections with the first site `0`. -/
lemma sum_finite_le (hr : ∀ g, 0 ≤ r g) (hinv : ∀ a g, r (G.shift a g) = r g)
    (h : Summable fun m : G.M0 => |G.coef m| * mon r m) (L : Finset P) {B : Finset (Site d)} (hB : ∀ g ∈ L, G.site g ∈ B) :
    AbsConv (plog (serM G.inc L)) r ∧
      ∑' m, |logCoeff G.inc L m| * mon r m ≤ B.card * ∑' m : G.M0, |G.coef m| * mon r m := by
  have h0 : ∀ m : G.M0, 0 ≤ |G.coef m| * mon r m := fun m => mul_nonneg (abs_nonneg _) (mon_nonneg hr _)
  have hA := G.absConv_of_M0 hr hinv h L
  have hs : Summable fun m => |logCoeff G.inc L m| * mon r m := by
    refine Summable.congr hA fun m => ?_
    rw [abs_logCoeff G.refl G.symm, trm]
  refine ⟨hA, ?_⟩
  have h1 : ∀ m : P →₀ ℕ, ¬ (m ≠ 0 ∧ m.support ⊆ L) → |logCoeff G.inc L m| * mon r m = 0 := fun m hm => by
    by_cases h2 : m.support ⊆ L
    · have h3 : m = 0 := by
        by_contra h3; exact hm ⟨h3, h2⟩
      rw [h3, logCoeff, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_plog, abs_zero, zero_mul]
    · rw [logCoeff_eq_zero h2, abs_zero, zero_mul]
  rw [G.tsum_eq_sum_first hs h1 hB, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  refine Summable.tsum_le_tsum (fun m => ?_) (hs.comp_injective fun m m' h2 => Subtype.ext (G.shiftM_injective x h2)) h
  by_cases h2 : (G.shiftM x m).support ⊆ L
  · rw [G.logCoeff_eq_coef h2, coef_shiftM, G.mon_shiftM hinv]
  · rw [logCoeff_eq_zero h2, abs_zero, zero_mul]; exact h0 m

/-- Translations of the finite system do not change the logarithm. -/
lemma lnXi_shift {w : P → ℂ} (hw : ∀ a g, w (G.shift a g) = w g) (S : Finset P) (a : Site d) :
    lnXi G.inc (S.map (G.shift a)) w = lnXi G.inc S w := by
  have e : (P →₀ ℕ) ≃ (P →₀ ℕ) := ⟨G.shiftM a, G.shiftM (-a), fun m => by rw [shiftM_shiftM, neg_add_cancel, shiftM_zero],
    fun m => by rw [shiftM_shiftM, add_neg_cancel, shiftM_zero]⟩
  have hbij : Function.Bijective (G.shiftM a) := ⟨G.shiftM_injective a, fun m => ⟨G.shiftM (-a) m, by
    rw [shiftM_shiftM, add_neg_cancel, shiftM_zero]⟩⟩
  rw [lnXi, lnXi, ← (Equiv.ofBijective _ hbij).tsum_eq]
  refine tsum_congr fun m => ?_
  show (logCoeff G.inc (S.map (G.shift a)) (G.shiftM a m) : ℂ) * mon w (G.shiftM a m) = _
  rw [G.mon_shiftM hw, shiftM, logCoeff_map (G.shift a) (G.inc_shift a)]

end TransGas

/-! ### Connected sets of sites as particles -/

section SetGas

variable {d : ℕ}

/-- **Particles**: a set of connected sets of sites with a bounded number of sites, invariant under translations. -/
structure Particles (d : ℕ) where
  carrier : Set (Finset (Site d))
  conn : ∀ A ∈ carrier, Conn A
  bounded : ∃ N, ∀ A ∈ carrier, A.card ≤ N
  invariant : ∀ A ∈ carrier, ∀ a, tr a A ∈ carrier

variable (𝒢 : Particles d)

lemma firstSite_tr {A : Finset (Site d)} (hA : A.Nonempty) (a : Site d) : firstSite (tr a A) = firstSite A + a := by
  have h : tr a A = A.image fun x => x + a := by
    ext y
    rw [mem_tr, Finset.mem_image]
    constructor
    · exact fun hy => ⟨y - a, hy, sub_add_cancel y a⟩
    · rintro ⟨x, hx, rfl⟩; rwa [add_sub_cancel_right]
  rw [h, firstSite_image_add hA]

/-- The particles with their translations. The site of a particle is its first site. -/
noncomputable def Particles.toGas : TransGas d 𝒢.carrier where
  inc A B := inc A.1 B.1
  refl A := inc_refl _
  symm A B h := inc_symm _ _ h
  shift a := ⟨fun A => ⟨tr a A.1, 𝒢.invariant A.1 A.2 a⟩, fun A B h => Subtype.ext (tr_injective a (congrArg Subtype.val h))⟩
  shift_shift a b A := Subtype.ext (by show tr a (tr b A.1) = tr (a + b) A.1; rw [tr_tr, add_comm])
  shift_zero A := Subtype.ext (tr_zero A.1)
  inc_shift a A B := inc_tr a A.1 B.1
  site A := firstSite A.1
  site_shift a A := firstSite_tr (𝒢.conn A.1 A.2).1 a

open Classical in
/-- The particles that are contained in the box `V`. -/
noncomputable def Particles.inBox (V : Finset (Site d)) : Finset 𝒢.carrier := V.powerset.subtype fun A => A ∈ 𝒢.carrier

lemma Particles.mem_inBox {V : Finset (Site d)} {A : 𝒢.carrier} : A ∈ 𝒢.inBox V ↔ A.1 ⊆ V := by
  classical
  rw [Particles.inBox, Finset.mem_subtype, Finset.mem_powerset]

/-- The cubic box of side `n` with the corner `a`. -/
def cubicBox (a : Site d) (n : ℕ) : Finset (Site d) := tr a (boxSites d n)

lemma mem_cubicBox {a x : Site d} {n : ℕ} : x ∈ cubicBox a n ↔ ∀ i, a i ≤ x i ∧ x i < a i + n := by
  rw [cubicBox, mem_tr, mem_boxSites]
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma Particles.cubes : 𝒢.toGas.Cubes fun n => 𝒢.inBox (cubicBox 0 n) := by
  classical
  refine ⟨fun n A hA i => ?_, fun F => ?_⟩
  · have h1 := (𝒢.mem_inBox.1 hA) (firstSite_mem (𝒢.conn A.1 A.2).1)
    have h2 := mem_cubicBox.1 h1 i
    rw [Pi.zero_apply, zero_add] at h2
    exact h2
  · -- a bound for the coordinates of the finitely many particles
    set B : Finset (Site d) := F.biUnion fun A => A.1 with hB
    refine ⟨∑ x ∈ B, ∑ i, (x i).natAbs, fun n x hx A hA => 𝒢.mem_inBox.2 fun y hy => mem_cubicBox.2 fun i => ?_⟩
    have h1 : y - x ∈ B := Finset.mem_biUnion.2 ⟨A, hA, mem_tr.1 hy⟩
    have h2 : ((y - x) i).natAbs ≤ ∑ x ∈ B, ∑ i, (x i).natAbs :=
      (Finset.single_le_sum (f := fun i => ((y - x) i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun x : Site d => ∑ i, (x i).natAbs) (fun _ _ => Nat.zero_le _) h1)
    have h3 := hx i
    rw [Pi.sub_apply] at h2
    rw [Pi.zero_apply, zero_add]
    omega

/-- The particles as sets of sites. -/
def Particles.sets : 𝒢.carrier ↪ Finset (Site d) := ⟨Subtype.val, Subtype.val_injective⟩

lemma Particles.inc_sets (A B : 𝒢.carrier) : inc (𝒢.sets A) (𝒢.sets B) ↔ 𝒢.toGas.inc A B := Iff.rfl

/-- The partition function of the particles in a box as a sum over sets of sites. -/
lemma Particles.Xi_inBox {R : Type*} [CommSemiring R] (w : Finset (Site d) → R) (V : Finset (Site d)) :
    Xi 𝒢.toGas.inc (fun A : 𝒢.carrier => w A.1) (𝒢.inBox V) = Xi inc w ((𝒢.inBox V).map 𝒢.sets) := by
  have h := Xi_map (inc := 𝒢.toGas.inc) (inc' := inc) 𝒢.sets 𝒢.inc_sets w (𝒢.inBox V)
  rw [h]; rfl

/-- The logarithm of the partition function of the particles in a box in terms of sets of sites. -/
lemma Particles.lnXi_inBox (w : Finset (Site d) → ℂ) (V : Finset (Site d)) :
    lnXi 𝒢.toGas.inc (𝒢.inBox V) (fun A : 𝒢.carrier => w A.1) = lnXi inc ((𝒢.inBox V).map 𝒢.sets) w := by
  have h := lnXi_map (inc := 𝒢.toGas.inc) (inc' := inc) 𝒢.sets 𝒢.inc_sets (𝒢.inBox V) w
  rw [h]; rfl

/-- The first site of a collection of sets is the first site of their union. -/
lemma Particles.first_eq (m : 𝒢.carrier →₀ ℕ) (hm : m ≠ 0) :
    𝒢.toGas.first m = firstSite (m.support.biUnion fun A => A.1) := by
  obtain ⟨A, hA, h1⟩ := 𝒢.toGas.first_mem hm
  symm
  refine firstSite_eq ?_ fun y hy => ?_
  · refine Finset.mem_biUnion.2 ⟨A, hA, ?_⟩
    rw [← h1]; exact firstSite_mem (𝒢.conn A.1 A.2).1
  · obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.1 hy
    refine le_trans ?_ (firstSite_le hyB)
    exact firstSite_le (Finset.mem_image_of_mem 𝒢.toGas.site hB)

/-- **Existence of the pressure.** Let `r_A ≥ 0` be invariant activities such that every finite set of particles is positive at `r`, and let
`-ln Ξ_V(-r) ≤ c |V|` for all cubic boxes `V`. Then `∑ |c_m| r^m ≤ c`, where the sum runs over all collections `m` with the first site `0`. For
invariant activities with `|w_A| ≤ r_A` the logarithm `|V|⁻¹ ln Ξ_V(w)` converges to `∑ c_m w^m` along cubic boxes, uniformly in `w`. -/
theorem Particles.volume {r : Finset (Site d) → ℝ} (hr : ∀ A, 0 ≤ r A) (hinv : ∀ a A, r (tr a A) = r A)
    (hpos : ∀ L, Pos 𝒢.toGas.inc (fun A : 𝒢.carrier => r A.1) L) {c : ℝ}
    (hc : ∀ a n, -Real.log (Xi 𝒢.toGas.inc (fun A : 𝒢.carrier => -r A.1) (𝒢.inBox (cubicBox a n))) ≤ c * ((cubicBox a n).card : ℝ)) :
    (Summable fun m : 𝒢.toGas.M0 => |𝒢.toGas.coef m| * mon (fun A : 𝒢.carrier => r A.1) m) ∧
      ∑' m : 𝒢.toGas.M0, |𝒢.toGas.coef m| * mon (fun A : 𝒢.carrier => r A.1) m ≤ c ∧
      ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (a : Site d) (w : Finset (Site d) → ℂ), (∀ a A, w (tr a A) = w A) → (∀ A, ‖w A‖ ≤ r A) →
        ‖lnXi 𝒢.toGas.inc (𝒢.inBox (cubicBox a n)) (fun A : 𝒢.carrier => w A.1) / ((cubicBox a n).card : ℂ) -
          ∑' m : 𝒢.toGas.M0, (𝒢.toGas.coef m : ℂ) * mon (fun A : 𝒢.carrier => w A.1) m‖ ≤ δ := by
  classical
  have hcard : ∀ (a : Site d) (n : ℕ), (cubicBox a n).card = n ^ d := fun a n => by rw [cubicBox, card_tr, card_boxSites]
  obtain ⟨h1, h2, h3⟩ := 𝒢.toGas.volume 𝒢.cubes (r := fun A : 𝒢.carrier => r A.1) (fun A => hr A.1) (fun a A => hinv a A.1) hpos (c := c)
    fun n => by have := hc 0 n; rw [hcard] at this; push_cast at this; exact this
  refine ⟨h1, h2, fun δ hδ => ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h3 δ hδ)
  refine ⟨n₀, fun n hn a w hw hwr => ?_⟩
  have h4 : 𝒢.inBox (cubicBox a n) = (𝒢.inBox (cubicBox 0 n)).map (𝒢.toGas.shift a) := by
    ext A
    rw [Finset.mem_map, 𝒢.mem_inBox]
    constructor
    · intro hA
      refine ⟨𝒢.toGas.shift (-a) A, 𝒢.mem_inBox.2 fun x hx => ?_, by rw [𝒢.toGas.shift_shift, add_neg_cancel, 𝒢.toGas.shift_zero]⟩
      have h5 : x + a ∈ A.1 := by have := mem_tr.1 hx; rwa [sub_neg_eq_add] at this
      have h6 := mem_cubicBox.1 (hA h5)
      refine mem_cubicBox.2 fun i => ?_
      have := h6 i
      rw [Pi.add_apply] at this; rw [Pi.zero_apply]; omega
    · rintro ⟨B, hB, rfl⟩
      intro x hx
      have h5 := mem_cubicBox.1 ((𝒢.mem_inBox.1 hB) (mem_tr.1 hx))
      refine mem_cubicBox.2 fun i => ?_
      have := h5 i
      rw [Pi.sub_apply, Pi.zero_apply] at this; omega
  have h5 := hn₀ n hn (fun A : 𝒢.carrier => w A.1) (fun a A => hw a A.1) fun A => hwr A.1
  rw [h4, 𝒢.toGas.lnXi_shift fun a A => hw a A.1, hcard]
  push_cast; exact h5

end SetGas

/-! ## 6. Analysis: power series, singular points, Pringsheim's theorem -/

section Analysis

open Metric Set
open scoped ENNReal

/-- Term by term integration of a power series: the derivative of `∑ c_m z^(m+1) / (m+1)` is
`∑ c_m z^m`. -/
lemma hasDerivAt_series {c : ℕ → ℂ} {r : ℝ} (hc : Summable fun m => ‖c m‖ * r ^ m) {z : ℂ}
    (hz : ‖z‖ < r) :
    HasDerivAt (fun z : ℂ => ∑' m : ℕ, c m / (m + 1) * z ^ (m + 1)) (∑' m : ℕ, c m * z ^ m) z := by
  have hr : 0 < r := (norm_nonneg z).trans_lt hz
  refine hasDerivAt_tsum_of_isPreconnected (g := fun (m : ℕ) (y : ℂ) => c m / (m + 1) * y ^ (m + 1))
    (g' := fun (m : ℕ) (y : ℂ) => c m * y ^ m) (t := ball (0 : ℂ) r) (y₀ := 0) hc isOpen_ball
    (convex_ball _ _).isPreconnected (fun m y _ => ?_) (fun m y hy => ?_) (mem_ball_self hr) ?_
    (mem_ball_zero_iff.2 hz)
  · have h1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have h2 := (hasDerivAt_pow (m + 1) y).const_mul (c m / (m + 1))
    refine h2.congr_deriv ?_
    push_cast
    field_simp
  · rw [norm_mul, norm_pow]
    have := (mem_ball_zero_iff.1 hy).le
    gcongr
  · exact summable_zero.congr fun m => by simp

lemma hasFPowerSeriesOnBall_of_series {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : Summable fun n => ‖a n‖ * r ^ n) {f : ℂ → ℂ}
    (hf : ∀ z, ‖z‖ < r → HasSum (fun n => a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal r) := by
  refine ⟨?_, ENNReal.ofReal_pos.2 hr, fun {y} hy => ?_⟩
  · rw [ENNReal.ofReal]
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    refine ha.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hr.le]
  · have hy' : ‖y‖ < r := by
      rw [eball_ofReal, mem_ball_zero_iff] at hy
      exact hy
    rw [zero_add]
    refine (hf y hy').congr_fun fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- The derivatives at `0` of a function given by a power series. -/
lemma iteratedDeriv_of_series {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : Summable fun n => ‖a n‖ * r ^ n) {f : ℂ → ℂ}
    (hf : ∀ z, ‖z‖ < r → HasSum (fun n => a n * z ^ n) (f z)) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℂ) * a n := by
  have h := (hasFPowerSeriesOnBall_of_series hr ha hf).factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq] at h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [← h]; simp

/-- The coefficients of the integrated series. -/
noncomputable def shiftCoeff (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | m + 1 => c m / (m + 1)

lemma hasSum_shiftCoeff {c : ℕ → ℂ} {z s : ℂ}
    (h : HasSum (fun m : ℕ => c m / (m + 1) * z ^ (m + 1)) s) :
    HasSum (fun n => shiftCoeff c n * z ^ n) s := by
  have h1 := (hasSum_nat_add_iff (f := fun n => shiftCoeff c n * z ^ n) 1 (g := s)).1 h
  simpa [shiftCoeff] using h1

lemma norm_shiftCoeff_le (c : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ‖shiftCoeff c (m + 1)‖ * r ^ (m + 1) ≤ r * (‖c m‖ * r ^ m) := by
  have h1 : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
    have : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]; push_cast; ring
  rw [shiftCoeff, norm_div, h1, pow_succ]
  have h2 : ‖c m‖ / ((m : ℝ) + 1) ≤ ‖c m‖ :=
    div_le_self (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  calc ‖c m‖ / ((m : ℝ) + 1) * (r ^ m * r) ≤ ‖c m‖ * (r ^ m * r) := by gcongr
    _ = r * (‖c m‖ * r ^ m) := by ring

lemma summable_shiftCoeff {c : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hc : Summable fun m => ‖c m‖ * r ^ m) :
    Summable fun n => ‖shiftCoeff c n‖ * r ^ n := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun m => by positivity) (norm_shiftCoeff_le c hr) (hc.mul_left r)

/-! ### Singular points -/

/-- `p`, given on the set `U`, has **no analytic continuation to a neighbourhood of `y₀`**: no
function that is analytic at `y₀` coincides with `p` near points of `U` arbitrarily close to
`y₀`. -/
def SingularPoint (p : ℂ → ℂ) (U : Set ℂ) (y₀ : ℂ) : Prop :=
  ¬ ∃ q : ℂ → ℂ, AnalyticAt ℂ q y₀ ∧ ∃ᶠ y in 𝓝[U] y₀, p =ᶠ[𝓝 y] q

lemma SingularPoint.notMem {p : ℂ → ℂ} {U : Set ℂ} {y₀ : ℂ}
    (hp : AnalyticOnNhd ℂ p U) (hs : SingularPoint p U y₀) : y₀ ∉ U := by
  intro h
  have hne : (𝓝[U] y₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure h)
  exact hs ⟨p, hp y₀ h, Eventually.frequently (Eventually.of_forall fun y => EventuallyEq.rfl)⟩

lemma tendsto_route (c x₀ : ℝ) (hc : c ≠ 0) :
    Tendsto (fun t : ℝ => (c : ℂ) * (t : ℂ)) (𝓝[<] x₀) (𝓝[≠] ((c : ℂ) * (x₀ : ℂ))) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (((continuous_const.mul Complex.continuous_ofReal)).tendsto x₀).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_compl_iff, mem_singleton_iff, mul_eq_mul_left_iff, Complex.ofReal_inj,
      Complex.ofReal_eq_zero, hc, or_false]
    exact ne_of_lt ht

/-! ### Pringsheim's theorem -/

open scoped ComplexOrder in
/-- A power series with nonnegative coefficients has nonnegative derivatives on `[0, R)`. -/
lemma iteratedDeriv_nonneg_of_series {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R : ℝ}
    (hconv : ∀ r, 0 ≤ r → r < R → Summable fun n => a n * r ^ n) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => (a n : ℂ) * z ^ n) (f z)) {x : ℝ} (hx : 0 ≤ x)
    (hxR : x < R) (k : ℕ) : 0 ≤ iteratedDeriv k f (x : ℂ) := by
  obtain ⟨r, hxr, hrR⟩ := exists_between hxR
  have hr : 0 < r := hx.trans_lt hxr
  have ha' : Summable fun n => ‖(a n : ℂ)‖ * r ^ n :=
    (hconv r hr.le hrR).congr fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha n)]
  have hf' : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n => (a n : ℂ) * z ^ n) (f z) :=
    fun z hz => hf z (hz.trans hrR)
  have hfa : AnalyticOnNhd ℂ f (ball 0 r) := by
    have h := (hasFPowerSeriesOnBall_of_series hr ha' hf').analyticOnNhd
    rwa [eball_ofReal] at h
  have hd : DifferentiableOn ℂ (iteratedDeriv k f) (ball 0 r) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hfa.iterated_deriv k).differentiableOn
  refine hd.nonneg_of_iteratedDeriv_nonneg (c := 0) (fun n => ?_) ?_ ?_
  · have h1 : iteratedDeriv n (iteratedDeriv k f) 0 = iteratedDeriv (n + k) f 0 := by
      simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
    rw [h1, iteratedDeriv_of_series hr ha' hf']
    have h2 : ((n + k).factorial : ℂ) * (a (n + k) : ℂ) =
        (((n + k).factorial * a (n + k) : ℝ) : ℂ) := by push_cast; ring
    rw [h2]
    exact_mod_cast mul_nonneg (Nat.cast_nonneg _) (ha _)
  · exact_mod_cast hx
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    exact hxr

open scoped ComplexOrder in
/-- **Pringsheim's theorem.** A power series with nonnegative coefficients and radius of convergence
`R` has no analytic continuation to a neighbourhood of the point `R`. -/
theorem pringsheim {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R : ℝ} (hR : 0 < R)
    (hconv : ∀ r, 0 ≤ r → r < R → Summable fun n => a n * r ^ n)
    (hdiv : ∀ r, R < r → ¬ Summable fun n => a n * r ^ n) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => (a n : ℂ) * z ^ n) (f z)) :
    SingularPoint f (ball 0 R) (R : ℂ) := by
  rintro ⟨q, hq, hfreq⟩
  -- a disc around `R` in which `q` is analytic
  obtain ⟨ε, hε, hqε⟩ : ∃ ε > 0, AnalyticOnNhd ℂ q (ball (R : ℂ) ε) := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 hq.eventually_analyticAt
    exact ⟨ε, hε, fun z hz => h z hz⟩
  have hfan : AnalyticOnNhd ℂ f (ball 0 R) := by
    intro z hz
    obtain ⟨r, hzr, hrR⟩ := exists_between (mem_ball_zero_iff.1 hz)
    have hr : 0 < r := (norm_nonneg z).trans_lt hzr
    have h := (hasFPowerSeriesOnBall_of_series hr
      ((hconv r hr.le hrR).congr fun n => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha n)])
      fun z hz => hf z (hz.trans hrR)).analyticOnNhd
    rw [eball_ofReal] at h
    exact h z (mem_ball_zero_iff.2 hzr)
  -- `q = f` in the intersection of the two discs
  have hW : IsPreconnected (ball (0 : ℂ) R ∩ ball (R : ℂ) ε) :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  obtain ⟨y₀, hy₀, hy₀U, hy₀ε⟩ : ∃ y₀, f =ᶠ[𝓝 y₀] q ∧ y₀ ∈ ball (0 : ℂ) R ∧ y₀ ∈ ball (R : ℂ) ε := by
    have h1 : ∀ᶠ y in 𝓝[ball (0 : ℂ) R] (R : ℂ), y ∈ ball (0 : ℂ) R ∧ y ∈ ball (R : ℂ) ε :=
      (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds (ball_mem_nhds _ hε))
    obtain ⟨y, h2, h3⟩ := (hfreq.and_eventually h1).exists
    exact ⟨y, h2, h3⟩
  have heq : EqOn f q (ball (0 : ℂ) R ∩ ball (R : ℂ) ε) :=
    (hfan.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (hqε.mono inter_subset_right) hW ⟨hy₀U, hy₀ε⟩ hy₀
  -- expand around `x₀ = R - δ` and evaluate at `x₁ > R`
  set δ : ℝ := min (ε / 4) (R / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ ε / 4 := min_le_left _ _
  have hδ2 : δ ≤ R / 2 := min_le_right _ _
  set x₀ : ℝ := R - δ with hx₀
  have hx₀0 : 0 ≤ x₀ := by rw [hx₀]; linarith
  have hx₀R : x₀ < R := by rw [hx₀]; linarith
  set x₁ : ℝ := x₀ + 3 * ε / 8 with hx₁
  have hx₁R : R < x₁ := by rw [hx₁, hx₀]; linarith
  have hx₀W : (x₀ : ℂ) ∈ ball (0 : ℂ) R ∩ ball (R : ℂ) ε := by
    constructor
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx₀0]; exact hx₀R
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hx₀,
        abs_lt]
      constructor <;> linarith
  have hsub : ball (x₀ : ℂ) (ε / 2) ⊆ ball (R : ℂ) ε := by
    refine ball_subset_ball' ?_
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hx₀]
    have : |R - δ - R| = δ := by rw [show R - δ - R = -δ by ring, abs_neg, abs_of_pos hδ0]
    rw [this]; linarith
  have hx₁mem : (x₁ : ℂ) ∈ ball (x₀ : ℂ) (ε / 2) := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hx₁,
      add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  refine hdiv x₁ hx₁R ?_
  refine summable_of_sum_range_le (c := (q x₁).re)
    (fun n => mul_nonneg (ha n) (pow_nonneg (hR.le.trans hx₁R.le) n)) fun N => ?_
  -- the function minus a partial sum still has nonnegative derivatives at `x₀`
  set S : ℂ → ℂ := fun z => ∑ n ∈ Finset.range N, (a n : ℂ) * z ^ n with hS
  have hSd : Differentiable ℂ S := by
    rw [hS]; fun_prop
  set a' : ℕ → ℝ := fun n => if n < N then 0 else a n with ha'def
  have ha' : ∀ n, 0 ≤ a' n := fun n => by
    rw [ha'def]; beta_reduce; split_ifs
    · exact le_rfl
    · exact ha n
  have hconv' : ∀ r, 0 ≤ r → r < R → Summable fun n => a' n * r ^ n := fun r hr hrR => by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (ha' n) (pow_nonneg hr n)) (fun n => ?_)
      (hconv r hr hrR)
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr n)
    rw [ha'def]; beta_reduce; split_ifs
    · exact ha n
    · exact le_rfl
  have hf' : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => (a' n : ℂ) * z ^ n) (f z - S z) := by
    intro z hz
    have h1 : HasSum (fun n => if n ∈ Finset.range N then (a n : ℂ) * z ^ n else 0) (S z) := by
      have h2 : HasSum (fun n => if n ∈ Finset.range N then (a n : ℂ) * z ^ n else 0)
          (∑ n ∈ Finset.range N, if n ∈ Finset.range N then (a n : ℂ) * z ^ n else 0) :=
        hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
      have h3 : ∑ n ∈ Finset.range N, (if n ∈ Finset.range N then (a n : ℂ) * z ^ n else 0) =
          S z := Finset.sum_congr rfl fun n hn => ite_eq_left hn
      rwa [h3] at h2
    refine ((hf z hz).sub h1).congr_fun fun n => ?_
    rw [ha'def]
    by_cases hn : n < N <;> simp [hn]
  have hder : ∀ k, 0 ≤ iteratedDeriv k (fun z => q z - S z) (x₀ : ℂ) := by
    intro k
    have h1 : (fun z => q z - S z) =ᶠ[𝓝 (x₀ : ℂ)] fun z => f z - S z := by
      filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds hx₀W] with z hz
      rw [heq hz]
    rw [h1.iteratedDeriv_eq k]
    exact iteratedDeriv_nonneg_of_series ha' hconv' hf' hx₀0 hx₀R k
  have hpos : (0 : ℂ) ≤ q x₁ - S x₁ := by
    refine DifferentiableOn.nonneg_of_iteratedDeriv_nonneg (f := fun z => q z - S z)
      (c := (x₀ : ℂ)) (r := ε / 2) ?_ hder ?_ hx₁mem
    · exact ((hqε.mono hsub).differentiableOn).sub hSd.differentiableOn
    · have : x₀ ≤ x₁ := by rw [hx₁]; linarith
      exact_mod_cast this
  have h1 : S x₁ = ((∑ n ∈ Finset.range N, a n * x₁ ^ n : ℝ) : ℂ) := by
    rw [hS]; push_cast; rfl
  have h2 := (Complex.le_def.1 hpos).1
  rw [h1, Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at h2
  linarith

end Analysis

section Clique

variable {P : Type*} {inc : P → P → Prop} (hrefl : ∀ g, inc g g) (hsymm : ∀ g h, inc g h → inc h g)
include hrefl hsymm

/-- At most one of the particles in `M` can be present if they exclude each other. -/
lemma Xi_union_clique {R : Type*} [CommSemiring R] [DecidableEq P] {w : P → R} {L M : Finset P}
    (hM : ∀ g ∈ M, ∀ h ∈ M, inc g h) (hd : Disjoint L M) :
    Xi inc w (L ∪ M) = Xi inc w L + ∑ g ∈ M, w g * Xi inc w (far inc g L) := by
  classical
  induction M using Finset.induction_on with
  | empty => rw [Finset.union_empty, Finset.sum_empty, add_zero]
  | insert g M hg ih =>
    have h1 : g ∉ L ∪ M := by
      rw [Finset.mem_union, not_or]
      exact ⟨fun h => Finset.disjoint_left.1 hd h (Finset.mem_insert_self _ _), hg⟩
    have h2 : far inc g (L ∪ M) = far inc g L := by
      ext x
      rw [mem_far, mem_far, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, h3⟩
        · exact ⟨hx, h3⟩
        · exact absurd (hM g (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx)) h3
      · exact fun h3 => ⟨Or.inl h3.1, h3.2⟩
    rw [Finset.union_insert, Xi_insert hrefl hsymm w h1, h2, ih (fun a ha b hb => hM a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb)) (Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hd), Finset.sum_insert hg]
    ring

/-- **The ratio `Ξ_{S'}(-r) / Ξ_{S''}(-r)` as a power series**, `S' ⊆ S''`: by the lemma on finite gases, (c) and (d), it converges and
has no negative coefficients. -/
lemma quo_series {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {S' S'' : Finset P} (h : S' ⊆ S'') (hS : Pos inc r S'') :
    Nn (quo inc S' S'') ∧ AbsConv (quo inc S' S'') r ∧
      size (quo inc S' S'') r = Xi inc (fun g => -r g) S' / Xi inc (fun g => -r g) S'' := by
  have hq0 := constantCoeff_quo hrefl hsymm S' S''
  have h1 : Nn (quo inc S' S'') := nn_of_plog hq0 (by rw [plog_quo hrefl hsymm]; exact nn_plog_sub hrefl hsymm S'' S' h)
  have h2 : AbsConv (plog (quo inc S' S'')) r := by
    rw [plog_quo hrefl hsymm]
    exact (absConv_plog_serM hrefl hsymm hr S' (hS.subset h)).sub hr (absConv_plog_serM hrefl hsymm hr S'' hS)
  have h3 : AbsConv (quo inc S' S'') r := by
    have := (pexp_value hr (coeff_zero_plog _) h2).1
    rwa [pexp_plog hq0] at this
  refine ⟨h1, h3, ?_⟩
  have h4 := ev_mul hr h3 (ev_serM hrefl hsymm hr S'').1 (norm_ofReal_le hr)
  rw [quo_mul hrefl hsymm, (ev_serM hrefl hsymm hr _).2 _ (norm_ofReal_le hr), (ev_serM hrefl hsymm hr _).2 _ (norm_ofReal_le hr),
    Xi_ofReal, Xi_ofReal, ev_of_nn h1, ← Complex.ofReal_mul, Complex.ofReal_inj] at h4
  rw [h4, mul_div_cancel_right₀ _ (hS S'' Finset.Subset.rfl).ne']

/-- A convergent power series without negative coefficients does not decrease with the activities. -/
lemma ratio_mono {r r' : P → ℝ} (hr : ∀ g, 0 ≤ r g) (hrr : ∀ g, r g ≤ r' g) {S' S'' : Finset P} (h : S' ⊆ S'') (hS : Pos inc r' S'') :
    Xi inc (fun g => -r g) S' / Xi inc (fun g => -r g) S'' ≤ Xi inc (fun g => -r' g) S' / Xi inc (fun g => -r' g) S'' := by
  have hr' : ∀ g, 0 ≤ r' g := fun g => (hr g).trans (hrr g)
  obtain ⟨-, a2, a3⟩ := quo_series hrefl hsymm hr h (hS.mono hrefl hsymm (fun g _ => hr g) fun g _ => hrr g)
  obtain ⟨-, b2, b3⟩ := quo_series hrefl hsymm hr' h hS
  rw [← a3, ← b3]
  refine Summable.tsum_le_tsum (fun m => ?_) a2 b2
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact Finset.prod_le_prod₀ (fun g _ => pow_nonneg (hr g) _) fun g _ => pow_le_pow_left₀ (hr g) (hrr g) _

omit hrefl hsymm in
/-- `1 / (e q) ≤ (1 - 1/q)^(q-1) / q`, because `(1 - 1/q)^(-(q-1)) < e`. -/
lemma small_activity {q : ℕ} (hq : 2 ≤ q) : 1 / (Real.exp 1 * q) ≤ (1 - 1 / (q : ℝ)) ^ (q - 1) * (1 / q) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (1 - 1 / ((n + 2 : ℕ) : ℝ)) * (1 + 1 / ((n : ℝ) + 1)) = 1 := by push_cast; field_simp; ring
  have h2 : (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) ≤ Real.exp 1 := by
    calc (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) ≤ Real.exp (1 / ((n : ℝ) + 1)) ^ (n + 1) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [add_comm]; exact Real.add_one_le_exp _
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have h3 : 0 ≤ (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (n + 1) := by
    refine pow_nonneg ?_ _
    rw [sub_nonneg, div_le_one (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h4 : 1 ≤ (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (n + 1) * Real.exp 1 := by
    calc (1 : ℝ) = ((1 - 1 / ((n + 2 : ℕ) : ℝ)) * (1 + 1 / ((n : ℝ) + 1))) ^ (n + 1) := by rw [h1, one_pow]
      _ = (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (n + 1) * (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h3
  have hq' : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have he := Real.exp_pos 1
  show 1 / (Real.exp 1 * ((n + 2 : ℕ) : ℝ)) ≤ (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (n + 1) * (1 / ((n + 2 : ℕ) : ℝ))
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (n + 1) * Real.exp 1 := h4
    _ = _ := by field_simp

/-- **Positivity at small activities.** If every polymer is incompatible with at most `q - 1` others in the system and all activities are
at most `1 / (e q)`, then `Ξ_S(-r) ≥ (1 - 1/q) Ξ_{S \ {g}}(-r) > 0` for every `g ∈ S`. -/
lemma lower_step [DecidableEq P] {𝓕 : Set P} {q : ℕ} (hq : 2 ≤ q) {r : P → ℝ}
    (hr : ∀ g ∈ 𝓕, 0 ≤ r g ∧ r g ≤ 1 / (Real.exp 1 * q))
    (hn : ∀ g ∈ 𝓕, ∀ L : Finset P, ↑L ⊆ 𝓕 → g ∉ L → (L \ far inc g L).card ≤ q - 1) :
    ∀ L : Finset P, ↑L ⊆ 𝓕 → 0 < Xi inc (fun g => -r g) L ∧
      ∀ g ∈ L, (1 - 1 / (q : ℝ)) * Xi inc (fun g => -r g) (L.erase g) ≤ Xi inc (fun g => -r g) L := by
  classical
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set c : ℝ := 1 - 1 / (q : ℝ) with hc
  have hq1 : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hq'
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc1 : c ≤ 1 := by rw [hc]; have : 0 ≤ 1 / (q : ℝ) := by positivity
                         linarith
  set X : Finset P → ℝ := Xi inc fun g => -r g with hX
  have key : ∀ (m : ℕ) (L : Finset P), L.card = m → ↑L ⊆ 𝓕 → 0 < X L ∧ (∀ g ∈ L, c * X (L.erase g) ≤ X L) ∧
      ∀ L' ⊆ L, c ^ (L \ L').card * X L' ≤ X L := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro L hLm hL
      rcases L.eq_empty_or_nonempty with rfl | hne
      · refine ⟨by rw [hX, Xi_empty]; exact one_pos, fun g hg => absurd hg (Finset.notMem_empty g), fun L' hL' => ?_⟩
        rw [Finset.subset_empty.1 hL']; simp
      -- one step
      have step : ∀ g ∈ L, 0 < X (L.erase g) ∧ c * X (L.erase g) ≤ X L := by
        intro g hg
        have hgE : g ∉ L.erase g := Finset.notMem_erase g L
        have hsub : (↑(L.erase g) : Set P) ⊆ 𝓕 := fun x hx => hL (Finset.mem_of_mem_erase hx)
        have hlt : (L.erase g).card < m := by rw [← hLm]; exact Finset.card_erase_lt_of_mem hg
        obtain ⟨h1, -, h2⟩ := ih _ hlt _ rfl hsub
        have hF : 0 < X (far inc g (L.erase g)) := by
          refine (ih _ ((Finset.card_le_card (far_subset _ _)).trans_lt hlt) _ rfl fun x hx => ?_).1
          exact hsub (far_subset _ _ hx)
        have h3 := h2 (far inc g (L.erase g)) (far_subset _ _)
        have h4 : c ^ (q - 1) ≤ c ^ (L.erase g \ far inc g (L.erase g)).card :=
          pow_le_pow_of_le_one hc0.le hc1 (hn g (hL hg) _ hsub hgE)
        have h5 : X L = X (L.erase g) - r g * X (far inc g (L.erase g)) := by
          conv_lhs => rw [hX, ← Finset.insert_erase hg, Xi_insert hrefl hsymm _ hgE]
          ring
        have h6 : r g * X (far inc g (L.erase g)) ≤ 1 / q * X (L.erase g) := by
          calc r g * X (far inc g (L.erase g)) ≤ c ^ (q - 1) * (1 / q) * X (far inc g (L.erase g)) :=
                mul_le_mul_of_nonneg_right ((hr g (hL hg)).2.trans (small_activity hq)) hF.le
            _ = 1 / q * (c ^ (q - 1) * X (far inc g (L.erase g))) := by ring
            _ ≤ 1 / q * (c ^ (L.erase g \ far inc g (L.erase g)).card * X (far inc g (L.erase g))) := by gcongr
            _ ≤ 1 / q * X (L.erase g) := mul_le_mul_of_nonneg_left h3 (by positivity)
        refine ⟨h1, ?_⟩
        rw [h5, hc]; linarith
      obtain ⟨g₀, hg₀⟩ := hne
      have hpos : 0 < X L := (mul_pos hc0 (step g₀ hg₀).1).trans_le (step g₀ hg₀).2
      refine ⟨hpos, fun g hg => (step g hg).2, fun L' hL' => ?_⟩
      by_cases heq : L' = L
      · rw [heq]; simp
      obtain ⟨g, hg, hgL'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hL', heq⟩)
      obtain ⟨h1, h2⟩ := step g hg
      have hlt : (L.erase g).card < m := by rw [← hLm]; exact Finset.card_erase_lt_of_mem hg
      have hL'E : L' ⊆ L.erase g := fun x hx => Finset.mem_erase.2 ⟨fun h => hgL' (h ▸ hx), hL' hx⟩
      have h3 := (ih _ hlt _ rfl fun x hx => hL (Finset.mem_of_mem_erase hx)).2.2 L' hL'E
      have h4 : (L \ L').card = (L.erase g \ L').card + 1 := by
        have h5 : L \ L' = insert g (L.erase g \ L') := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hx, hx'⟩
            by_cases hxg : x = g
            · exact Or.inl hxg
            · exact Or.inr ⟨⟨hxg, hx⟩, hx'⟩
          · rintro (rfl | ⟨⟨_, hx⟩, hx'⟩)
            · exact ⟨hg, hgL'⟩
            · exact ⟨hx, hx'⟩
        rw [h5, Finset.card_insert_of_notMem]
        simp
      calc c ^ (L \ L').card * X L' = c * (c ^ (L.erase g \ L').card * X L') := by rw [h4, pow_succ]; ring
        _ ≤ c * X (L.erase g) := mul_le_mul_of_nonneg_left h3 hc0.le
        _ ≤ X L := h2
  exact fun L hL => ⟨(key _ L rfl hL).1, (key _ L rfl hL).2.1⟩

end Clique

/-! ## 7. The critical activity

A particle is given by its shape and its first site. -/

/-- **A translation-invariant hard-core gas on `Z^d`** with finitely many kinds (shapes) of polymers. The polymer
of kind `i` at the site `x` and the one of kind `j` at `y` are incompatible if `y - x ∈ bad i j`. Polymers at the same site
exclude each other. -/
structure LatticeGas (d : ℕ) (ι : Type*) where
  bad : ι → ι → Finset (Site d)
  weight : ι → ℝ
  weight_pos : ∀ i, 0 < weight i
  zero_mem : ∀ i j, 0 ∈ bad i j
  neg_mem : ∀ i j z, z ∈ bad i j → -z ∈ bad j i

namespace LatticeGas

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (G : LatticeGas d ι)

/-- Incompatibility of two polymers. -/
def inc (g h : ι × Site d) : Prop := h.2 - g.2 ∈ G.bad g.1 h.1

/-- Weight of a polymer. -/
def lam (g : ι × Site d) : ℝ := G.weight g.1

/-- The polymers incompatible with `g`. -/
def nb (g : ι × Site d) : Finset (ι × Site d) :=
  Finset.univ.biUnion fun j => (G.bad g.1 j).image fun z => (j, g.2 + z)

lemma inc_refl (g : ι × Site d) : G.inc g g := by
  rw [inc, sub_self]; exact G.zero_mem g.1 g.1

lemma inc_symm (g h : ι × Site d) (hi : G.inc g h) : G.inc h g := by
  have := G.neg_mem _ _ _ hi
  rwa [neg_sub] at this

/-- Polymers at the same site exclude each other. -/
lemma inc_of_site_eq {g h : ι × Site d} (hgh : g.2 = h.2) : G.inc g h := by
  rw [inc, hgh, sub_self]; exact G.zero_mem g.1 h.1

lemma lam_nonneg (g : ι × Site d) : 0 ≤ G.lam g := (G.weight_pos g.1).le

lemma mem_nb (g h : ι × Site d) : h ∈ G.nb g ↔ G.inc g h := by
  simp only [nb, inc, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨j, z, hz, rfl⟩; simpa using hz
  · intro hi; exact ⟨h.1, h.2 - g.2, hi, by simp⟩

/-- The activities `s` at which all finite sets of polymers are positive. -/
def posSet : Set ℝ := {s | 0 ≤ s ∧ ∀ L : Finset (ι × Site d), 0 < Xi G.inc (fun g => -(s * G.lam g)) L}

/-- **The threshold of positivity.** It is identified below with the radius of convergence of the
pressure. -/
noncomputable def R : ℝ := sSup G.posSet

/-- Translation by `a`. -/
def shift (a : Site d) : ι × Site d ↪ ι × Site d :=
  ((Equiv.refl ι).prodCongr (Equiv.addRight a)).toEmbedding

lemma shift_apply (a : Site d) (g : ι × Site d) : shift a g = (g.1, g.2 + a) := rfl

lemma inc_shift (a : Site d) (g h : ι × Site d) : G.inc (shift a g) (shift a h) ↔ G.inc g h := by
  simp only [inc, shift_apply, add_sub_add_right_eq_sub]

lemma nb_shift (a : Site d) (g : ι × Site d) : G.nb (shift a g) = (G.nb g).map (shift a) := by
  ext h
  rw [mem_nb, Finset.mem_map]
  constructor
  · intro hi
    refine ⟨(h.1, h.2 - a), ?_, by rw [shift_apply]; simp⟩
    rw [mem_nb, ← G.inc_shift a, shift_apply a (h.1, h.2 - a)]
    simpa using hi
  · rintro ⟨h', hh', rfl⟩
    rw [inc_shift]; exact (G.mem_nb g h').1 hh'

variable [Nonempty ι]

lemma bddAbove_posSet : BddAbove G.posSet := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨1 / G.weight i, fun s hs => ?_⟩
  have h := hs.2 (insert (i, 0) ∅)
  rw [Xi_insert G.inc_refl G.inc_symm _ (Finset.notMem_empty _)] at h
  have h1 : far G.inc (i, 0) (∅ : Finset (ι × Site d)) = ∅ := by simp [far]
  rw [h1, Xi_empty] at h
  rw [le_div_iff₀ (G.weight_pos i)]
  have h2 : G.lam (i, 0) = G.weight i := rfl
  rw [h2] at h
  linarith

/-- At `s = 1 / (e q λ_max)` every finite set is positive. Here `λ_max` is the largest weight, and `q ≥ 2` is the largest number of
polymers that are incompatible with a given one, itself included. -/
lemma lower_mem_posSet {q : ℕ} (hq2 : 2 ≤ q) (hq : ∀ i, (G.nb (i, 0)).card ≤ q) {lmax : ℝ} (hl : ∀ i, G.weight i ≤ lmax) :
    1 / (Real.exp 1 * q * lmax) ∈ G.posSet ∧ 0 < 1 / (Real.exp 1 * q * lmax) := by
  classical
  have hlm : 0 < lmax := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (G.weight_pos i).trans_le (hl i)
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have he := Real.exp_pos 1
  refine ⟨⟨by positivity, fun L => ?_⟩, by positivity⟩
  refine (lower_step G.inc_refl G.inc_symm (𝓕 := Set.univ) hq2 (r := fun g => 1 / (Real.exp 1 * q * lmax) * G.lam g)
    (fun g _ => ⟨mul_nonneg (by positivity) (G.lam_nonneg g), ?_⟩) ?_ L (Set.subset_univ _)).1
  · have h4 : G.lam g ≤ lmax := hl g.1
    calc 1 / (Real.exp 1 * q * lmax) * G.lam g ≤ 1 / (Real.exp 1 * q * lmax) * lmax := by gcongr
      _ = 1 / (Real.exp 1 * q) := by field_simp
  · intro g _ L' _ hgL
    have h2 : L' \ far G.inc g L' ⊆ (G.nb g).erase g := by
      intro x hx
      rw [Finset.mem_sdiff, mem_far, not_and, not_not] at hx
      exact Finset.mem_erase.2 ⟨fun h => hgL (h ▸ hx.1), (G.mem_nb g x).2 (hx.2 hx.1)⟩
    refine (Finset.card_le_card h2).trans ?_
    rw [Finset.card_erase_of_mem ((G.mem_nb g g).2 (G.inc_refl g))]
    have h3 : g = shift g.2 (g.1, 0) := by rw [shift_apply]; simp
    rw [h3, nb_shift, Finset.card_map]
    exact Nat.sub_le_sub_right (hq g.1) 1

lemma exists_pos_mem_posSet : ∃ s ∈ G.posSet, 0 < s := by
  classical
  obtain ⟨h1, h2⟩ := G.lower_mem_posSet (q := 2 + ∑ i, (G.nb (i, 0)).card) (by omega)
    (fun i => (Finset.single_le_sum (f := fun i => (G.nb (i, 0)).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _))
    (lmax := ∑ i, G.weight i) fun i => Finset.single_le_sum (fun i _ => (G.weight_pos i).le) (Finset.mem_univ i)
  exact ⟨_, h1, h2⟩

/-- **The lower bound for the threshold**: `1 / (e q λ_max) ≤ R`, where `λ_max` is the largest weight and `q ≥ 2` is the largest number of
polymers that are incompatible with a given one, itself included. -/
theorem le_R {q : ℕ} (hq2 : 2 ≤ q) (hq : ∀ i, (G.nb (i, 0)).card ≤ q) {lmax : ℝ} (hl : ∀ i, G.weight i ≤ lmax) :
    1 / (Real.exp 1 * q * lmax) ≤ G.R := le_csSup G.bddAbove_posSet (G.lower_mem_posSet hq2 hq hl).1

lemma R_pos : 0 < G.R := by
  obtain ⟨s, hs, hs0⟩ := G.exists_pos_mem_posSet
  exact hs0.trans_le (le_csSup G.bddAbove_posSet hs)

/-- Below the threshold everything is positive. -/
lemma mem_posSet_of_lt {s : ℝ} (hs0 : 0 ≤ s) (hs : s < G.R) : s ∈ G.posSet := by
  obtain ⟨s', hs', h⟩ := exists_lt_of_lt_csSup (Set.nonempty_iff_ne_empty.2 fun h => by
    obtain ⟨s, hs, _⟩ := G.exists_pos_mem_posSet; rw [h] at hs; exact hs) hs
  refine ⟨hs0, fun L => ?_⟩
  have h2 : Pos G.inc (fun g => s' * G.lam g) L := fun L' _ => hs'.2 L'
  exact h2.mono G.inc_refl G.inc_symm (r' := fun g => s * G.lam g)
    (fun g _ => mul_nonneg hs0 (G.lam_nonneg g))
    (fun g _ => mul_le_mul_of_nonneg_right h.le (G.lam_nonneg g)) L Finset.Subset.rfl

/-- **The step for one site `x`.** The polymers at `x` exclude each other, so that the ratio of the partition functions with and
without them is `1 - s f(s)`. The function `f` is a convergent power series without negative coefficients. It does not decrease
with `s`, and `s' f(s') < 1`. -/
lemma site_step {s s' : ℝ} (hs0 : 0 ≤ s) (hss' : s < s') (hs' : s' ∈ G.posSet) (L : Finset (ι × Site d)) (x : Site d) :
    (1 - s / s') * Xi G.inc (fun g => -(s * G.lam g)) (L.filter fun g => g.2 ≠ x) ≤ Xi G.inc (fun g => -(s * G.lam g)) L := by
  classical
  have hs'0 : 0 < s' := hs0.trans_lt hss'
  set L' := L.filter fun g => g.2 ≠ x with hL'
  set M := L.filter fun g => ¬ g.2 ≠ x with hM
  have hU : L = L' ∪ M := (Finset.filter_union_filter_not_eq _ L).symm
  have hd : Disjoint L' M := Finset.disjoint_filter_filter_not _ _ _
  have hMc : ∀ g ∈ M, ∀ h ∈ M, G.inc g h := fun g hg h hh => by
    have h1 := not_not.1 (Finset.mem_filter.1 hg).2
    have h2 := not_not.1 (Finset.mem_filter.1 hh).2
    exact G.inc_of_site_eq (h1.trans h2.symm)
  have hP : Pos G.inc (fun g => s' * G.lam g) L' := fun K _ => hs'.2 K
  have hle : ∀ g, s * G.lam g ≤ s' * G.lam g := fun g => mul_le_mul_of_nonneg_right hss'.le (G.lam_nonneg g)
  have h0 : ∀ g, 0 ≤ s * G.lam g := fun g => mul_nonneg hs0 (G.lam_nonneg g)
  -- the function `f`
  set f : ℝ → ℝ := fun σ => ∑ g ∈ M, G.lam g * (Xi G.inc (fun g => -(σ * G.lam g)) (far G.inc g L') /
    Xi G.inc (fun g => -(σ * G.lam g)) L') with hf
  have hstep : ∀ σ, 0 < Xi G.inc (fun g => -(σ * G.lam g)) L' → Xi G.inc (fun g => -(σ * G.lam g)) L =
      (1 - σ * f σ) * Xi G.inc (fun g => -(σ * G.lam g)) L' := fun σ hσ => by
    conv_lhs => rw [hU]
    rw [Xi_union_clique G.inc_refl G.inc_symm hMc hd, sub_mul, one_mul, sub_eq_add_neg, hf]
    congr 1
    beta_reduce
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    have := hσ.ne'
    field_simp
  have hY0 : 0 < Xi G.inc (fun g => -(s * G.lam g)) L' :=
    (hP.mono G.inc_refl G.inc_symm (fun g _ => h0 g) fun g _ => hle g) L' Finset.Subset.rfl
  have hmono : f s ≤ f s' := Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
    (ratio_mono G.inc_refl G.inc_symm h0 hle (far_subset g L') hP) (G.lam_nonneg g)
  have hlt : s' * f s' < 1 := by
    have h1 : 0 < Xi G.inc (fun g => -(s' * G.lam g)) L := hs'.2 L
    rw [hstep s' (hs'.2 L')] at h1
    have h2 := pos_of_mul_pos_left h1 (hs'.2 L').le
    linarith
  rw [hstep s hY0]
  refine mul_le_mul_of_nonneg_right ?_ hY0.le
  have h3 : s * f s ≤ s / s' := by
    rw [le_div_iff₀ hs'0]
    calc s * f s * s' ≤ s * f s' * s' := by gcongr
      _ = s * (s' * f s') := by ring
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left hlt.le hs0
      _ = s := mul_one s
  linarith

/-- The product over the sites. -/
lemma pow_le_Xi {s s' : ℝ} (hs0 : 0 ≤ s) (hss' : s < s') (hs' : s' ∈ G.posSet) (B : Finset (Site d)) :
    ∀ L : Finset (ι × Site d), (∀ g ∈ L, g.2 ∈ B) → (1 - s / s') ^ B.card ≤ Xi G.inc (fun g => -(s * G.lam g)) L := by
  classical
  have hs'0 : 0 < s' := hs0.trans_lt hss'
  have hq : 0 < 1 - s / s' := by have := (div_lt_one hs'0).2 hss'; linarith
  induction B using Finset.induction_on with
  | empty =>
    intro L hL
    have h1 : L = ∅ := Finset.eq_empty_of_forall_notMem fun g hg => Finset.notMem_empty _ (hL g hg)
    rw [h1, Xi_empty, Finset.card_empty, pow_zero]
  | insert x B hx ih =>
    intro L hL
    have h1 := ih (L.filter fun g => g.2 ≠ x) fun g hg => by
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hg
      exact (Finset.mem_insert.1 (hL g h2)).resolve_left h3
    rw [Finset.card_insert_of_notMem hx, pow_succ, mul_comm]
    exact (mul_le_mul_of_nonneg_left h1 hq.le).trans (G.site_step hs0 hss' hs' L x)

/-- **The bound for finite systems**: `-ln Ξ_V(-s λ) ≤ |V| ln (1 / (1 - s/R))` for `0 ≤ s < R` and every finite set `V` that contains the sites of the
polymers. -/
theorem neg_log_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s < G.R) (L : Finset (ι × Site d)) (B : Finset (Site d)) (hB : ∀ g ∈ L, g.2 ∈ B) :
    -Real.log (Xi G.inc (fun g => -(s * G.lam g)) L) ≤ B.card * Real.log (1 / (1 - s / G.R)) := by
  have hR := G.R_pos
  have hq : 0 < 1 - s / G.R := by have := (div_lt_one hR).2 hs; linarith
  -- the limit `s' → R`
  have h1 : (1 - s / G.R) ^ B.card ≤ Xi G.inc (fun g => -(s * G.lam g)) L := by
    have h2 : Tendsto (fun s' : ℝ => (1 - s / s') ^ B.card) (𝓝[<] G.R) (𝓝 ((1 - s / G.R) ^ B.card)) := by
      refine Tendsto.pow (tendsto_const_nhds.sub (tendsto_const_nhds.div ?_ hR.ne')) _
      exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine le_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsLT hs] with s' hs'
    exact G.pow_le_Xi hs0 hs'.1 (G.mem_posSet_of_lt (hs0.trans hs'.1.le) hs'.2) B L hB
  have h3 := Real.log_le_log (pow_pos hq _) h1
  rw [Real.log_pow] at h3
  rw [one_div, Real.log_inv]; linarith

end LatticeGas

section Values

variable {P : Type*} {inc : P → P → Prop} (hrefl : ∀ g, inc g g) (hsymm : ∀ g h, inc g h → inc h g)
include hrefl hsymm

/-- `|ln Ξ_S(w)| ≤ -ln Ξ_S(-r)` for `|w_g| ≤ r_g`. -/
lemma norm_lnXi_le {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {S : Finset P} (hS : Pos inc r S) {w : P → ℂ} (hw : ∀ g, ‖w g‖ ≤ r g) :
    ‖lnXi inc S w‖ ≤ -Real.log (Xi inc (fun g => -r g) S) := by
  refine tsum_of_norm_bounded (hasSum_abs_logCoeff hrefl hsymm hr hS) fun m => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_mon_le hw m) (abs_nonneg _)

lemma exp_lnXi {r : P → ℝ} (hr : ∀ g, 0 ≤ r g) {S : Finset P} (hS : Pos inc r S) {w : P → ℂ} (hw : ∀ g, ‖w g‖ ≤ r g) :
    Complex.exp (lnXi inc S w) = Xi inc w S :=
  exp_lnXi_of_absConv hrefl hsymm hr (absConv_plog_serM hrefl hsymm hr S hS) hw

omit hrefl hsymm in
/-- Sums over collections, ordered by the number of particles. -/
lemma hasSum_fiber {E M : Type*} [NormedAddCommGroup E] [CompleteSpace E] (deg : M → ℕ) {f : M → E} (hf : Summable fun m => ‖f m‖) :
    HasSum (fun n => ∑' m, if deg m = n then f m else 0) (∑' m, f m) := by
  classical
  have h := hf.of_norm.hasSum.tsum_fiberwise deg
  refine h.congr_fun fun n => ?_
  rw [tsum_subtype (deg ⁻¹' {n}) f]
  refine tsum_congr fun m => ?_
  by_cases hm : deg m = n
  · rw [ite_eq_left hm, Set.indicator_of_mem (show m ∈ deg ⁻¹' {n} from hm)]
  · rw [ite_eq_right hm, Set.indicator_of_notMem (show m ∉ deg ⁻¹' {n} from hm)]

omit hrefl hsymm in
/-- Common factors of the activities. -/
lemma mon_smul {R : Type*} [CommMonoid R] (z : R) (w : P → R) (m : P →₀ ℕ) : mon (fun g => z * w g) m = z ^ m.degree * mon w m := by
  rw [mon, mon, Finsupp.prod, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun g _ => mul_pow _ _ _

end Values

namespace LatticeGas

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (G : LatticeGas d ι)

/-- The polymers with their translations. -/
def tg : TransGas d (ι × Site d) where
  inc := G.inc
  refl := G.inc_refl
  symm := G.inc_symm
  shift := shift
  shift_shift a b g := by
    rw [shift_apply, shift_apply, shift_apply]
    exact Prod.ext rfl (by show g.2 + b + a = g.2 + (a + b); rw [add_assoc, add_comm b a])
  shift_zero g := by rw [shift_apply]; exact Prod.ext rfl (add_zero _)
  inc_shift := G.inc_shift
  site := Prod.snd
  site_shift _ _ := rfl

/-- A sequence of finite systems that fills the boxes `{0, …, n-1}^d` up to a layer of thickness `c` at
the boundary. -/
structure Fills (S : ℕ → Finset (ι × Site d)) (c : ℕ) : Prop where
  inner : ∀ (n : ℕ) i (x : Site d), (∀ k, (c : ℤ) ≤ x k ∧ x k + c < n) → (i, x) ∈ S n
  outer : ∀ n g, g ∈ S n → g.2 ∈ boxSites d n

lemma Fills.cubes {S : ℕ → Finset (ι × Site d)} {c : ℕ} (hS : Fills S c) : G.tg.Cubes S := by
  classical
  refine ⟨fun n g hg => mem_boxSites.1 (hS.outer n g hg), fun F => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ g ∈ F, ∀ i, (g.2 i).natAbs ≤ K := by
    refine ⟨∑ x ∈ F.image Prod.snd, ∑ i, (x i).natAbs, fun g hg i => ?_⟩
    exact (Finset.single_le_sum (f := fun i => (g.2 i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun x : Site d => ∑ i, (x i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_image_of_mem _ hg))
  refine ⟨c + K, fun n x hx g hg => ?_⟩
  have h3 : ∀ i, (c : ℤ) ≤ (g.2 + x) i ∧ (g.2 + x) i + c < n := fun i => by
    have h4 := hx i
    have h5 := hK g hg i
    rw [Pi.add_apply]
    push_cast at h4
    omega
  exact hS.inner n g.1 (g.2 + x) h3

variable [Nonempty ι]

/-- The partition function of a finite system at the activity `z`. -/
noncomputable def Z (L : Finset (ι × Site d)) (z : ℂ) : ℂ := Xi G.inc (fun g => z * (G.lam g : ℂ)) L

/-- Its logarithm. -/
noncomputable def logZ (L : Finset (ι × Site d)) (z : ℂ) : ℂ := lnXi G.inc L fun g => z * (G.lam g : ℂ)

/-- **The pressure** of the infinite system: the sum of `c_m w^m` over the collections `m` with the first site `0`. -/
noncomputable def pressure (z : ℂ) : ℂ := ∑' m : G.tg.M0, (G.tg.coef m : ℂ) * mon (fun g => z * (G.lam g : ℂ)) m

/-- **The coefficients of the pressure**: `|b_k|` is the sum of `|c_m| λ^m` over the collections of `k` particles with the
first site `0`. -/
noncomputable def pCoeff (k : ℕ) : ℝ := ∑' m : G.tg.M0, if (m : ι × Site d →₀ ℕ).degree = k then |G.tg.coef m| * mon G.lam m else 0

lemma pos_of_lt {s : ℝ} (hs0 : 0 ≤ s) (hs : s < G.R) (L : Finset (ι × Site d)) : Pos G.inc (fun g => s * G.lam g) L :=
  fun L' _ => (G.mem_posSet_of_lt hs0 hs).2 L'

lemma act_nonneg {s : ℝ} (hs0 : 0 ≤ s) (g : ι × Site d) : 0 ≤ s * G.lam g := mul_nonneg hs0 (G.lam_nonneg g)

lemma norm_act_le {s : ℝ} {z : ℂ} (hz : ‖z‖ ≤ s) (g : ι × Site d) : ‖z * (G.lam g : ℂ)‖ ≤ s * G.lam g := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (G.lam_nonneg g)]
  exact mul_le_mul_of_nonneg_right hz (G.lam_nonneg g)

/-- **No zeros for `|z| < R`**, in every finite system. -/
lemma exp_logZ (L : Finset (ι × Site d)) {z : ℂ} (hz : ‖z‖ < G.R) : Complex.exp (G.logZ L z) = G.Z L z :=
  exp_lnXi G.inc_refl G.inc_symm (G.act_nonneg (norm_nonneg z)) (G.pos_of_lt (norm_nonneg z) hz L) (G.norm_act_le le_rfl)

/-- The same from the lemma on finite gases, part (b). -/
lemma Z_ne_zero (L : Finset (ι × Site d)) {z : ℂ} (hz : ‖z‖ < G.R) : G.Z L z ≠ 0 :=
  (G.pos_of_lt (norm_nonneg z) hz L).ne_zero G.inc_refl G.inc_symm (G.act_nonneg (norm_nonneg z)) fun g _ => G.norm_act_le le_rfl g

lemma logZ_zero (L : Finset (ι × Site d)) : G.logZ L 0 = 0 := by
  rw [logZ, lnXi]
  refine (tsum_congr fun m => ?_).trans tsum_zero
  by_cases hm : m = 0
  · rw [hm, logCoeff, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_plog, Complex.ofReal_zero, zero_mul]
  · have h1 : m.degree ≠ 0 := fun h => hm ((Finsupp.degree_eq_zero_iff m).1 h)
    rw [mon_smul, zero_pow h1, zero_mul, mul_zero]

/-- The logarithm of the partition function is bounded by a constant times the volume. -/
lemma norm_logZ_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < G.R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Finset (ι × Site d)) (B : Finset (Site d)), (∀ g ∈ L, g.2 ∈ B) →
      ∀ z : ℂ, ‖z‖ ≤ ρ → ‖G.logZ L z‖ ≤ C * B.card := by
  have hR := G.R_pos
  have h1 : 0 ≤ ρ / G.R := div_nonneg hρ0 hR.le
  have h2 : ρ / G.R < 1 := (div_lt_one hR).2 hρ
  refine ⟨Real.log (1 / (1 - ρ / G.R)), Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith), fun L B hB z hz => ?_⟩
  rw [mul_comm]
  exact (norm_lnXi_le G.inc_refl G.inc_symm (G.act_nonneg hρ0) (G.pos_of_lt hρ0 hρ L) (G.norm_act_le hz)).trans
    (G.neg_log_le hρ0 hρ L B hB)

/-! ### The pressure from the lemma on large systems -/

/-- The cubes `{0, …, n-1}^d` with all polymers whose site lies in the cube. -/
def full (n : ℕ) : Finset (ι × Site d) := Finset.univ ×ˢ boxSites d n

lemma fills_full : Fills (full (d := d) (ι := ι)) 0 := by
  refine ⟨fun n i x hx => Finset.mem_product.2 ⟨Finset.mem_univ _, mem_boxSites.2 fun k => ?_⟩, fun n g hg => (Finset.mem_product.1 hg).2⟩
  have h := hx k
  show 0 ≤ x k ∧ x k < n
  push_cast at h; omega

/-- The lemma on large systems, for the activities `s λ` with `s < R`. -/
lemma volume_lemma {S : ℕ → Finset (ι × Site d)} {c : ℕ} (hS : Fills S c) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < G.R) :
    (Summable fun m : G.tg.M0 => |G.tg.coef m| * mon (fun g => s * G.lam g) m) ∧
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ s → ‖G.logZ (S n) z / (n : ℂ) ^ d - G.pressure z‖ ≤ δ := by
  have h := G.tg.volume (Fills.cubes G hS) (r := fun g => s * G.lam g) (G.act_nonneg hs0) (fun _ _ => rfl) (G.pos_of_lt hs0 hs)
    (c := Real.log (1 / (1 - s / G.R))) fun n => by
      have h1 := G.neg_log_le hs0 hs (S n) (boxSites d n) (hS.outer n)
      rw [cast_card_boxSites] at h1
      rw [mul_comm]; exact h1
  refine ⟨h.1, fun δ hδ => ?_⟩
  filter_upwards [h.2.2 δ hδ] with n hn z hz
  exact hn (fun g => z * (G.lam g : ℂ)) (fun _ _ => rfl) (G.norm_act_le hz)

/-- **The logarithm per site converges to the pressure, uniformly** for `|z| ≤ ρ < R`. -/
theorem tendsto_logZ {S : ℕ → Finset (ι × Site d)} {c : ℕ} (hS : Fills S c) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < G.R) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ ρ →
      ‖G.logZ (S n) z / (n : ℂ) ^ d - G.pressure z‖ ≤ ε := (G.volume_lemma hS hρ0 hρ).2 ε hε

lemma summable_M0 {s : ℝ} (hs0 : 0 ≤ s) (hs : s < G.R) :
    Summable fun m : G.tg.M0 => |G.tg.coef m| * (s ^ (m : ι × Site d →₀ ℕ).degree * mon G.lam m) :=
  (G.volume_lemma (fills_full (d := d) (ι := ι)) hs0 hs).1.congr fun m => by rw [mon_smul]

lemma term_nonneg {s : ℝ} (hs0 : 0 ≤ s) (m : ι × Site d →₀ ℕ) : 0 ≤ |G.tg.coef m| * (s ^ m.degree * mon G.lam m) :=
  mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg hs0 _) (mon_nonneg G.lam_nonneg m))

lemma pCoeff_nonneg (n : ℕ) : 0 ≤ G.pCoeff n :=
  tsum_nonneg fun m => by
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (mon_nonneg G.lam_nonneg _)
    · exact le_rfl

/-- The sign of `c_m`. -/
lemma coef_eq (m : ι × Site d →₀ ℕ) : G.tg.coef m = -((-1) ^ m.degree * |G.tg.coef m|) := by
  have h1 := logCoeff_sign G.inc_refl G.inc_symm m.support m
  have h2 : ((-1 : ℝ) ^ m.degree) * (-1) ^ m.degree = 1 := by rw [← mul_pow]; norm_num
  have h3 : |G.tg.coef m| = (-1) ^ (m.degree + 1) * G.tg.coef m := by
    have h4 : |(-1 : ℝ) ^ (m.degree + 1) * G.tg.coef m| = |G.tg.coef m| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h4]; exact abs_of_nonneg h1
  rw [h3, pow_succ]; linear_combination (-G.tg.coef m) * h2

/-- `-p(-z) = ∑ |b_k| z^k`: the signs of the coefficients of `p` alternate. -/
lemma hasSum_neg_pressure {z : ℂ} (hz : ‖z‖ < G.R) : HasSum (fun n => (G.pCoeff n : ℂ) * z ^ n) (-G.pressure (-z)) := by
  have h1 : Summable fun m : G.tg.M0 => ‖((|G.tg.coef m| : ℝ) : ℂ) * (z ^ (m : ι × Site d →₀ ℕ).degree * ((mon G.lam m : ℝ) : ℂ))‖ := by
    refine (G.summable_M0 (norm_nonneg z) hz).congr fun m => ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
      abs_of_nonneg (mon_nonneg G.lam_nonneg _)]
  have h2 := hasSum_fiber (fun m : G.tg.M0 => (m : ι × Site d →₀ ℕ).degree) h1
  have h3 : ∑' m : G.tg.M0, ((|G.tg.coef m| : ℝ) : ℂ) * (z ^ (m : ι × Site d →₀ ℕ).degree * ((mon G.lam m : ℝ) : ℂ)) =
      -G.pressure (-z) := by
    rw [pressure, ← tsum_neg]
    refine tsum_congr fun m => ?_
    have h4 : (((-1 : ℝ) ^ (m : ι × Site d →₀ ℕ).degree : ℝ) : ℂ) * (((-1 : ℝ) ^ (m : ι × Site d →₀ ℕ).degree : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← mul_pow]; norm_num
    conv_rhs => rw [G.coef_eq m, mon_smul, mon_ofReal, neg_pow]
    push_cast at h4 ⊢
    linear_combination (-(((|G.tg.coef m| : ℝ) : ℂ) * (z ^ (m : ι × Site d →₀ ℕ).degree * ((mon G.lam m : ℝ) : ℂ)))) * h4
  rw [h3] at h2
  refine h2.congr_fun fun n => ?_
  rw [pCoeff, Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun m => ?_
  split_ifs with h
  · rw [h]; push_cast; ring
  · rw [Complex.ofReal_zero, zero_mul]

lemma summable_pCoeff {s : ℝ} (hs0 : 0 ≤ s) (hs : s < G.R) : Summable fun n => G.pCoeff n * s ^ n := by
  have h1 := (G.hasSum_neg_pressure (z := (s : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0])).summable
  have h2 : Summable fun n => ((G.pCoeff n * s ^ n : ℝ) : ℂ) := h1.congr fun n => by push_cast; rfl
  exact Complex.summable_ofReal.1 h2

/-- The sum over the collections of `n` particles is finite. -/
lemma summable_pCoeff_fiber (n : ℕ) : Summable fun m : G.tg.M0 =>
    if (m : ι × Site d →₀ ℕ).degree = n then |G.tg.coef m| * mon G.lam m else 0 := by
  have hR := G.R_pos
  have hs : (0 : ℝ) < G.R / 2 := by linarith
  have h1 := (G.summable_M0 hs.le (by linarith)).mul_left ((G.R / 2) ^ n)⁻¹
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) h1
  · split_ifs
    · exact mul_nonneg (abs_nonneg _) (mon_nonneg G.lam_nonneg _)
    · exact le_rfl
  · split_ifs with h
    · rw [h]
      have h2 : ((G.R / 2) ^ n)⁻¹ * (|G.tg.coef m| * ((G.R / 2) ^ n * mon G.lam m)) = |G.tg.coef m| * mon G.lam m := by
        have : (G.R / 2) ^ n ≠ 0 := by positivity
        field_simp
      rw [h2]
    · exact mul_nonneg (by positivity) (G.term_nonneg hs.le m)

/-- If the series of the pressure converges at `s`, the sum over the collections converges, too. -/
lemma summable_M0_of_pCoeff {s : ℝ} (hs0 : 0 ≤ s) (h : Summable fun n => G.pCoeff n * s ^ n) :
    Summable fun m : G.tg.M0 => |G.tg.coef m| * (s ^ (m : ι × Site d →₀ ℕ).degree * mon G.lam m) := by
  refine summable_of_sum_le (c := ∑' n, G.pCoeff n * s ^ n) (fun m => G.term_nonneg hs0 m) fun F => ?_
  -- the numbers of particles in a finite set of collections
  classical
  set D : Finset ℕ := F.image fun m : G.tg.M0 => (m : ι × Site d →₀ ℕ).degree with hD
  have h1 : ∑ m ∈ F, |G.tg.coef m| * (s ^ (m : ι × Site d →₀ ℕ).degree * mon G.lam m) =
      ∑ n ∈ D, ∑ m ∈ F.filter fun m : G.tg.M0 => (m : ι × Site d →₀ ℕ).degree = n, |G.tg.coef m| * (s ^ (m : ι × Site d →₀ ℕ).degree * mon G.lam m) :=
    (Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm) _).symm
  rw [h1]
  refine (Finset.sum_le_sum fun n _ => ?_).trans (h.sum_le_tsum D fun n _ => mul_nonneg (G.pCoeff_nonneg n) (pow_nonneg hs0 n))
  have h2 : ∑ m ∈ F.filter fun m : G.tg.M0 => (m : ι × Site d →₀ ℕ).degree = n, |G.tg.coef m| * mon G.lam m ≤ G.pCoeff n := by
    rw [Finset.sum_filter]
    exact (G.summable_pCoeff_fiber n).sum_le_tsum F fun m _ => by
      split_ifs
      · exact mul_nonneg (abs_nonneg _) (mon_nonneg G.lam_nonneg _)
      · exact le_rfl
  calc ∑ m ∈ F.filter fun m : G.tg.M0 => (m : ι × Site d →₀ ℕ).degree = n, |G.tg.coef m| * (s ^ (m : ι × Site d →₀ ℕ).degree * mon G.lam m) =
        (∑ m ∈ F.filter fun m : G.tg.M0 => (m : ι × Site d →₀ ℕ).degree = n, |G.tg.coef m| * mon G.lam m) * s ^ n := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (pow_nonneg hs0 n)

end LatticeGas

open Metric Set
open scoped ENNReal ComplexConjugate

namespace LatticeGas

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (G : LatticeGas d ι) [Nonempty ι]

/-- **The threshold is the radius of convergence**: above `R` the series of the pressure diverges. If it converged at `s > R`, the
expansion of `ln Ξ_L` would converge at `s λ` for every finite `L`, and `Ξ_L(-s λ)` would be positive. -/
lemma not_summable_pCoeff {s : ℝ} (hs : G.R < s) : ¬ Summable fun n => G.pCoeff n * s ^ n := by
  intro h
  have hs0 : 0 ≤ s := (G.R_pos.trans hs).le
  have h1 : Summable fun m : G.tg.M0 => |G.tg.coef m| * mon (fun g => s * G.lam g) m :=
    (G.summable_M0_of_pCoeff hs0 h).congr fun m => by rw [mon_smul]
  have h2 : s ∈ G.posSet := by
    refine ⟨hs0, fun L => ?_⟩
    have h3 := (G.tg.sum_finite_le (r := fun g => s * G.lam g) (G.act_nonneg hs0) (fun _ _ => rfl) h1 L
      fun g hg => Finset.mem_image_of_mem Prod.snd hg).1
    have h4 := Xi_eq_exp G.inc_refl G.inc_symm (G.act_nonneg hs0) h3
    rw [h4]; exact Real.exp_pos _
  exact absurd (le_csSup G.bddAbove_posSet h2) (not_le.2 hs)

/-- **The first singularity of the pressure lies at `z = -R`**, in terms of `-p(-t)`: this
function has no analytic continuation to a neighbourhood of `t = R`. -/
theorem singular : SingularPoint (fun z => -G.pressure (-z)) (Metric.ball 0 G.R) (G.R : ℂ) :=
  pringsheim G.pCoeff_nonneg G.R_pos (fun _ h0 h => G.summable_pCoeff h0 h)
    (fun _ h => G.not_summable_pCoeff h) fun _ hz => G.hasSum_neg_pressure hz

lemma pCoeff_zero : G.pCoeff 0 = 0 := by
  rw [pCoeff]
  refine (tsum_congr fun m => ?_).trans tsum_zero
  exact ite_eq_right fun h => m.2.1 ((Finsupp.degree_eq_zero_iff _).1 h)

/-- One particle: `c_m = 1`. -/
lemma coef_single (g : ι × Site d) : G.tg.coef (Finsupp.single g 1) = 1 := by
  classical
  have h1 : (Finsupp.single g 1 : ι × Site d →₀ ℕ).support = {g} := Finsupp.support_single g one_ne_zero
  have h2 : (Finsupp.single g 1 : ι × Site d →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have h3 : Xi G.tg.inc (MvPowerSeries.X : ι × Site d → MvPowerSeries (ι × Site d) ℝ) {g} = 1 + MvPowerSeries.X g := by
    rw [Xi_clique G.tg.refl G.tg.symm fun a ha b hb => by
      rw [Finset.mem_singleton] at ha hb; rw [ha, hb]; exact G.tg.refl g, Finset.sum_singleton]
  rw [TransGas.coef, h1, logCoeff, coeff_plog, Finsupp.degree_single, Finset.sum_range_one, h3, zero_add, pow_one,
    add_sub_cancel_left, MvPowerSeries.coeff_X, ite_eq_left rfl]
  norm_num

/-- The first coefficient of the pressure is the sum of the weights. -/
lemma pCoeff_one : G.pCoeff 1 = ∑ i, G.weight i := by
  classical
  have hmem : ∀ i, (Finsupp.single ((i, 0) : ι × Site d) 1 : ι × Site d →₀ ℕ) ∈ G.tg.M0 := fun i => by
    refine ⟨Finsupp.single_ne_zero.2 one_ne_zero, ?_⟩
    rw [TransGas.first, Finsupp.support_single _ one_ne_zero, Finset.image_singleton]
    exact firstSite_eq (x := (0 : Site d)) (Finset.mem_singleton_self _) fun y hy => by rw [Finset.mem_singleton.1 hy]; exact le_rfl
  set e : ι → G.tg.M0 := fun i => ⟨_, hmem i⟩ with he
  have hinj : Function.Injective e := fun i j h => by
    have h1 := congrArg Subtype.val h
    have h2 := Finsupp.single_left_injective one_ne_zero h1
    exact (Prod.ext_iff.1 h2).1
  have hsup : Function.support (fun m : G.tg.M0 => if (m : ι × Site d →₀ ℕ).degree = 1 then |G.tg.coef m| * mon G.lam m else 0) ⊆
      Set.range e := fun m hm => by
    have h1 : (m : ι × Site d →₀ ℕ).degree = 1 := by
      by_contra h; exact hm (ite_eq_right h)
    obtain ⟨g, hg⟩ : ∃ g, (m : ι × Site d →₀ ℕ) = Finsupp.single g 1 := by
      have h3 : (m : ι × Site d →₀ ℕ) ∈ Set.range fun a : ι × Site d => Finsupp.single a 1 := by
        rw [Finsupp.range_single_one]; exact h1
      obtain ⟨g, hg⟩ := h3
      exact ⟨g, hg.symm⟩
    have h2 := m.2.2
    rw [hg, TransGas.first, Finsupp.support_single _ one_ne_zero, Finset.image_singleton] at h2
    have h3 : g.2 = 0 := by
      rw [← h2]
      exact (firstSite_eq (Finset.mem_singleton_self _) fun y hy => by rw [Finset.mem_singleton.1 hy]).symm
    refine ⟨g.1, Subtype.ext ?_⟩
    rw [hg]
    show Finsupp.single ((g.1, 0) : ι × Site d) 1 = _
    rw [← h3]
  rw [pCoeff, ← hinj.tsum_eq hsup, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if (Finsupp.single ((i, 0) : ι × Site d) 1 : ι × Site d →₀ ℕ).degree = 1 then
    |G.tg.coef (Finsupp.single ((i, 0) : ι × Site d) 1)| * mon G.lam (Finsupp.single ((i, 0) : ι × Site d) 1) else 0) = _
  rw [Finsupp.degree_single, ite_eq_left rfl, G.coef_single, abs_one, one_mul, mon_single]; rfl

/-- The logarithm of the partition function is an analytic function of the activity. -/
lemma logZ_differentiableOn (L : Finset (ι × Site d)) : DifferentiableOn ℂ (G.logZ L) (ball 0 G.R) := by
  intro z hz
  obtain ⟨s, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hz)
  have hs0 : 0 ≤ s := (norm_nonneg z).trans h1.le
  have h3 := hasSum_abs_logCoeff G.inc_refl G.inc_symm (G.act_nonneg hs0) (G.pos_of_lt hs0 h2 L)
  have h4 : DifferentiableOn ℂ (G.logZ L) (ball 0 s) := by
    refine Complex.differentiableOn_tsum_of_summable_norm h3.summable (fun m => ?_) isOpen_ball fun m w hw => ?_
    · simp only [mon_smul]
      exact ((differentiable_id.pow _).mul_const _).const_mul _ |>.differentiableOn
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_mon_le (G.norm_act_le (mem_ball_zero_iff.1 hw).le) m) (abs_nonneg _)
  exact (h4.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1))).differentiableWithinAt

end LatticeGas

/-! ## 8. Clusters and cubes -/

section Cubes

variable {d : ℕ}

/-- The activities at which every finite set of `l`-cubes is positive. -/
def posSet (d l : ℕ) : Set ℝ :=
  {s | 0 ≤ s ∧ ∀ L : Finset (Site d), 0 < Xi inc (fun _ => -s) (L.image (cube l))}

/-- **The threshold `R_l` of the gas of hard `l`-cubes**: the largest `s` such that all partition functions
of finite sets of cubes are positive at the activities above `-s`. It will be identified with the
modulus of the critical activity, the radius of convergence of the pressure. -/
noncomputable def Rcube (d l : ℕ) : ℝ := sSup (posSet d l)

lemma posSet_le_one {l : ℕ} {s : ℝ} (hs : s ∈ posSet d l) : s ≤ 1 := by
  have h := hs.2 {0}
  rw [Finset.image_singleton, show ({cube l 0} : Finset (Finset (Site d))) = insert (cube l 0) ∅ from rfl,
    Xi_insert inc_refl inc_symm _ (Finset.notMem_empty _)] at h
  have h1 : far inc (cube l 0) (∅ : Finset (Finset (Site d))) = ∅ := by simp [far]
  rw [h1, Xi_empty] at h
  linarith

lemma bddAbove_posSet (d l : ℕ) : BddAbove (posSet d l) := ⟨1, fun _ hs => posSet_le_one hs⟩

lemma zero_mem_posSet (d l : ℕ) : (0 : ℝ) ∈ posSet d l := by
  refine ⟨le_rfl, fun L => ?_⟩
  have h := Xi_union_of_zero (inc := inc) (w := fun _ => (-0 : ℝ)) inc_refl inc_symm ∅ (L.image (cube l))
    (fun _ _ => neg_zero)
  rw [Finset.empty_union, Xi_empty] at h
  rw [h]; exact one_pos

lemma Rcube_le_one (d l : ℕ) : Rcube d l ≤ 1 :=
  csSup_le ⟨0, zero_mem_posSet d l⟩ fun _ hs => posSet_le_one hs

open Classical in
/-- Cubes with any activities below the threshold: the hypothesis of the merging lemma. -/
lemma cubes_pos {l : ℕ} (r : Finset (Site d) → ℝ) (hr0 : ∀ g, 0 ≤ r g)
    (hr : ∀ x, r (cube l x) < Rcube d l) (hr' : ∀ g, (∀ x, g ≠ cube l x) → r g = 0)
    (L : Finset (Finset (Site d))) : 0 < Xi inc (fun g => -r g) L := by
  -- only the cubes count
  set Lc := L.filter fun g => ∃ x, g = cube l x with hLc
  have h1 : L = Lc ∪ L.filter fun g => ¬ ∃ x, g = cube l x := (Finset.filter_union_filter_not_eq _ L).symm
  have h2 : Xi inc (fun g => -r g) L = Xi inc (fun g => -r g) Lc := by
    conv_lhs => rw [h1]
    refine Xi_union_of_zero inc_refl inc_symm _ _ fun g hg => ?_
    rw [hr' g (by have := (Finset.mem_filter.1 hg).2; push Not at this; exact this), neg_zero]
  rw [h2]
  -- a common bound below the threshold
  obtain ⟨s, hs, hrs⟩ : ∃ s ∈ posSet d l, ∀ g ∈ Lc, r g ≤ s := by
    rcases Lc.eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, zero_mem_posSet d l, fun g hg => by rw [h0] at hg; simp at hg⟩
    · obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image Lc r h0
      obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hg).2
      obtain ⟨s, hs, h3⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_posSet d l⟩ (hr x)
      exact ⟨s, hs, fun g' hg' => (hmax g' hg').trans (by rw [hx]; exact h3.le)⟩
  have hpos : Pos inc (fun _ => s) Lc := by
    intro L' hL'
    have h4 : ∃ C : Finset (Site d), C.image (cube l) = L' := by
      refine ⟨L'.attach.image fun g => ((Finset.mem_filter.1 (hL' g.2)).2).choose, ?_⟩
      ext g
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨g', hg', rfl⟩, rfl⟩
        rw [← ((Finset.mem_filter.1 (hL' hg')).2).choose_spec]; exact hg'
      · intro hg
        exact ⟨_, ⟨g, hg, rfl⟩, ((Finset.mem_filter.1 (hL' hg)).2).choose_spec.symm⟩
    obtain ⟨C, rfl⟩ := h4
    exact hs.2 C
  exact hpos.mono inc_refl inc_symm (fun g _ => hr0 g) hrs Lc Finset.Subset.rfl

end Cubes

section Others

variable {d : ℕ}

open Classical in
/-- The `l`-cubes contained in `V`. -/
noncomputable def cubesIn (l : ℕ) (V : Finset (Site d)) : Finset (Finset (Site d)) :=
  (clus V (l ^ d)).filter fun A => ∃ x, A = cube l x

open Classical in
/-- The other clusters: connected sets in `V` with at most `l^d` sites that are not `l`-cubes. -/
noncomputable def others (l : ℕ) (V : Finset (Site d)) : Finset (Finset (Site d)) :=
  (clus V (l ^ d)).filter fun A => ¬ ∃ x, A = cube l x

lemma cubesIn_union_others (l : ℕ) (V : Finset (Site d)) [DecidableEq (Finset (Site d))] :
    cubesIn l V ∪ others l V = clus V (l ^ d) := by
  classical
  ext A
  rw [Finset.mem_union, cubesIn, others, Finset.mem_filter, Finset.mem_filter]
  tauto

lemma mem_cubesIn {l : ℕ} (hl : 0 < l) {V A : Finset (Site d)} :
    A ∈ cubesIn l V ↔ A ⊆ V ∧ ∃ x, A = cube l x := by
  classical
  rw [cubesIn, Finset.mem_filter, mem_clus]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨h1, x, rfl⟩
    exact ⟨⟨h1, conn_cube hl x, (card_cube l x).le⟩, x, rfl⟩

lemma mem_others {l : ℕ} {V A : Finset (Site d)} :
    A ∈ others l V ↔ (A ⊆ V ∧ Conn A ∧ A.card ≤ l ^ d) ∧ ¬ ∃ x, A = cube l x := by
  classical
  rw [others, Finset.mem_filter, mem_clus]

open Classical in
/-- `N`: the number of clusters with at most `l^d` sites through a given site that are not cubes. -/
noncomputable def numOthers (d l : ℕ) : ℕ := ((others l (siteBall d (l ^ d))).filter fun A => (0 : Site d) ∈ A).card

open Classical in
lemma card_others_through_le (l : ℕ) (V : Finset (Site d)) (x : Site d) :
    ((others l V).filter fun A => x ∈ A).card ≤ numOthers d l := by
  rw [numOthers, ← Finset.card_image_of_injective _ (tr_injective (-x))]
  refine Finset.card_le_card fun B hB => ?_
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
  rw [Finset.mem_filter, mem_others] at hA
  obtain ⟨⟨⟨-, hc, hcard⟩, hncube⟩, hx⟩ := hA
  have h0 : (0 : Site d) ∈ tr (-x) A := by rw [mem_tr]; simpa using hx
  have hc' : Conn (tr (-x) A) := conn_tr hc
  rw [Finset.mem_filter, mem_others]
  refine ⟨⟨⟨hc'.subset_siteBall h0 (by rw [card_tr]; exact hcard), hc', by rw [card_tr]; exact hcard⟩, ?_⟩, h0⟩
  rintro ⟨y, hy⟩
  refine hncube ⟨y + x, ?_⟩
  have := congrArg (tr x) hy
  rwa [tr_tr, neg_add_cancel, tr_zero, cube_tr] at this

/-- Together: the number of other clusters in `V` is at most `N |V|`. -/
lemma card_others_le (l : ℕ) (V : Finset (Site d)) : (others l V).card ≤ numOthers d l * V.card := by
  classical
  have h1 : others l V ⊆ V.biUnion fun x => (others l V).filter fun A => x ∈ A := by
    intro A hA
    have h2 := mem_others.1 hA
    obtain ⟨x, hx⟩ := h2.1.2.1.1
    exact Finset.mem_biUnion.2 ⟨x, h2.1.1 hx, Finset.mem_filter.2 ⟨hA, hx⟩⟩
  calc (others l V).card ≤ _ := Finset.card_le_card h1
    _ ≤ ∑ x ∈ V, ((others l V).filter fun A => x ∈ A).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ V, numOthers d l := Finset.sum_le_sum fun x _ => card_others_through_le l V x
    _ = numOthers d l * V.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
open Classical in
/-- The number of clusters with at most `l^d` sites that are not cubes, up to translations. -/
noncomputable def numShapes (d l : ℕ) : ℕ := ((others l (siteBall d (l ^ d))).filter fun A => firstSite A = 0).card

/-- A cluster is given by its shape and its first site: the number of other clusters in `V` is at most the number of shapes times `|V|`. -/
lemma card_others_le_shapes (l : ℕ) (V : Finset (Site d)) : (others l V).card ≤ numShapes d l * V.card := by
  classical
  rw [numShapes, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun A => (tr (-firstSite A) A, firstSite A)) (fun A hA => ?_) fun A _ B _ h => ?_
  · obtain ⟨⟨hAV, hc, hcard⟩, hncube⟩ := mem_others.1 (Finset.mem_coe.1 hA)
    have hf : firstSite (tr (-firstSite A) A) = 0 := by rw [firstSite_tr hc.1, add_neg_cancel]
    have hc' : Conn (tr (-firstSite A) A) := conn_tr hc
    have h0 : (0 : Site d) ∈ tr (-firstSite A) A := by have := firstSite_mem hc'.1; rwa [hf] at this
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨mem_others.2 ⟨⟨hc'.subset_siteBall h0 (by rw [card_tr]; exact hcard), hc',
      by rw [card_tr]; exact hcard⟩, ?_⟩, hf⟩, hAV (firstSite_mem hc.1)⟩)
    rintro ⟨y, hy⟩
    refine hncube ⟨y + firstSite A, ?_⟩
    have := congrArg (tr (firstSite A)) hy
    rwa [tr_tr, neg_add_cancel, tr_zero, cube_tr] at this
  · have h1 : tr (-firstSite A) A = tr (-firstSite B) B := congrArg Prod.fst h
    have h2 : firstSite A = firstSite B := congrArg Prod.snd h
    rw [h2] at h1
    exact tr_injective _ h1

/-- For `d ≥ 2` and `l ≥ 2` at least two other clusters contain a given site: the single site and a pair of neighbours. -/
lemma two_le_numOthers {l : ℕ} (hd : 2 ≤ d) (hl : 2 ≤ l) : 2 ≤ numOthers d l := by
  classical
  set i₀ : Fin d := ⟨0, by omega⟩ with hi₀
  have hX : 4 ≤ l ^ d := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ l ^ 2 := Nat.pow_le_pow_left hl 2
      _ ≤ l ^ d := Nat.pow_le_pow_right (by omega) hd
  have hne : (0 : Site d) ≠ e i₀ := fun h => by
    have := congrFun h i₀; simp [e] at this
  -- the two clusters
  have hA : Conn ({0} : Finset (Site d)) := by
    have := conn_cube (d := d) one_pos 0
    have h1 : cube 1 (0 : Site d) = {0} := by
      ext y
      rw [mem_cube, Finset.mem_singleton]
      constructor
      · intro h; funext i; have := h i; push_cast at this; rw [Pi.zero_apply] at this ⊢; omega
      · intro h i; rw [h]; exact ⟨le_rfl, by rw [Pi.zero_apply]; norm_num⟩
    rwa [h1] at this
  have hB : Conn ({0, e i₀} : Finset (Site d)) := by
    have h1 : Reach ({0, e i₀} : Finset (Site d)) 0 (e i₀) :=
      Relation.ReflTransGen.single ⟨by simp, by simp, i₀, Or.inl (by rw [zero_add])⟩
    refine ⟨⟨0, by simp⟩, fun x hx y hy => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact h1
    · exact h1.symm
    · exact Relation.ReflTransGen.refl
  have hcA : ({0} : Finset (Site d)).card = 1 := Finset.card_singleton 0
  have hcB : ({0, e i₀} : Finset (Site d)).card = 2 := Finset.card_pair hne
  have hnot : ∀ C : Finset (Site d), C.card ≤ 2 → ¬ ∃ x, C = cube l x := fun C hC ⟨x, hx⟩ => by
    rw [hx, card_cube] at hC; omega
  have hsub : ({{0}, {0, e i₀}} : Finset (Finset (Site d))) ⊆
      (others l (siteBall d (l ^ d))).filter fun A => (0 : Site d) ∈ A := by
    intro C hC
    rw [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact Finset.mem_filter.2 ⟨mem_others.2 ⟨⟨hA.subset_siteBall (by simp) (by omega), hA, by omega⟩, hnot _ (by omega)⟩, by simp⟩
    · exact Finset.mem_filter.2 ⟨mem_others.2 ⟨⟨hB.subset_siteBall (by simp) (by omega), hB, by omega⟩, hnot _ (by omega)⟩, by simp⟩
  have hpair : ({{0}, {0, e i₀}} : Finset (Finset (Site d))).card = 2 := Finset.card_pair fun h => by
    have := congrArg Finset.card h; omega
  rw [numOthers, ← hpair]
  exact Finset.card_le_card hsub

/-- For `l = 1` there are no other clusters. -/
lemma numOthers_one (d : ℕ) : numOthers d 1 = 0 := by
  classical
  rw [numOthers, Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun A hA => ?_
  obtain ⟨⟨⟨-, hc, hcard⟩, hn⟩, -⟩ := (Finset.mem_filter.1 hA).imp mem_others.1 id
  rw [one_pow] at hcard
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hcard (Finset.card_pos.2 hc.1))
  refine hn ⟨x, ?_⟩
  ext y
  rw [Finset.mem_singleton, mem_cube]
  constructor
  · rintro rfl i; push_cast; omega
  · intro h; funext i; have := h i; push_cast at this; omega

end Others

section GasLaw

variable {d : ℕ}

/-- **Activity of the `l`-cube**, `z = t^(l^d) u^(2d l^(d-1))`. -/
def zCube {R : Type*} [CommSemiring R] (d l : ℕ) (t u : R) : R := zeta t u (cube l (0 : Site d))

lemma bdry_cube_eq (l : ℕ) (x : Site d) : bdry (cube l x) = bdry (cube l (0 : Site d)) := by
  rw [← bdry_tr x (cube l 0), cube_tr, zero_add]

lemma zeta_cube {R : Type*} [CommSemiring R] (l : ℕ) (t u : R) (x : Site d) :
    zeta t u (cube l x) = zCube d l t u := by
  rw [zCube, zeta, zeta, card_cube, card_cube, bdry_cube_eq]

/-- **The gas of hard cubes** in `V` at the activity `z`. -/
noncomputable def hardCubes (l : ℕ) (V : Finset (Site d)) (z : ℂ) : ℂ :=
  Xi inc (fun _ => z) (cubesIn l V)

lemma Xi_cubesIn {l : ℕ} (hl : 0 < l) (V : Finset (Site d)) (t u : ℂ) :
    Xi inc (zeta t u) (cubesIn l V) = hardCubes l V (zCube d l t u) := by
  refine Xi_congr fun g hg => ?_
  obtain ⟨-, x, rfl⟩ := (mem_cubesIn hl).1 hg
  exact zeta_cube l t u x

lemma cast_zeta (t u : ℝ) (A : Finset (Site d)) :
    zeta (t : ℂ) (u : ℂ) A = ((zeta t u A : ℝ) : ℂ) := by
  rw [zeta, zeta]; push_cast; rfl

/-- `|∂A| - 2d |A| / l ≥ 1 / l` for every cluster that is not a cube: isoperimetry and
integrality. -/
lemma other_boundary {l : ℕ} (hl : 0 < l) {V A : Finset (Site d)} (hA : A ∈ others l V) :
    2 * d * A.card + 1 ≤ l * bdry A := by
  obtain ⟨⟨-, hc, hcard⟩, hncube⟩ := mem_others.1 hA
  obtain ⟨h1, h2⟩ := isoperimetry hc.1 hl hcard
  exact Nat.lt_of_le_of_ne h1 fun h => hncube (h2 h)

/-- **An energy gap.** Every cluster with at most `l^d` sites that is not an `l`-cube satisfies
`|∂A| - 2d |A| / l ≥ j / l`. The best value of `j / l` is the minimum of the left side; `j = 2` is always
admissible (`isGap_two`). -/
def IsGap (d l j : ℕ) : Prop := ∀ A : Finset (Site d), Conn A → A.card ≤ l ^ d → (¬ ∃ x, A = cube l x) →
  2 * d * A.card + j ≤ l * bdry A

/-- In every direction as many sites of `A` have no neighbour in front as behind. -/
lemma card_ends_neg (A : Finset (Site d)) (i : Fin d) :
    (ends (-e i) A).card = (ends (e i) A).card := by
  classical
  have h1 : ∀ v : Site d, (A.filter fun x => x + v ∈ A).card + (ends v A).card = A.card := fun v =>
    Finset.card_filter_add_card_filter_not fun x => x + v ∈ A
  have h2 : (A.filter fun x => x + -e i ∈ A).card = (A.filter fun x => x + e i ∈ A).card := by
    refine Finset.card_bij' (fun x _ => x + -e i) (fun x _ => x + e i) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      rw [neg_add_cancel_right]; exact ⟨hx.2, hx.1⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      rw [add_neg_cancel_right]; exact ⟨hx.2, hx.1⟩
    · intro x _; exact neg_add_cancel_right x (e i)
    · intro x _; exact add_neg_cancel_right x (e i)
  have h3 := h1 (e i)
  have h4 := h1 (-e i)
  omega

/-- The boundary of a finite set is an even number of bonds. -/
lemma even_bdry (A : Finset (Site d)) : Even (bdry A) := by
  rw [bdry_eq_sum_ends]
  refine Finset.even_sum _ fun i _ => ?_
  rw [card_ends_neg]; exact ⟨_, rfl⟩

/-- **The gap is at least `2 / l`**: isoperimetry, with equality only for the cube, and parity. -/
lemma isGap_two (d : ℕ) {l : ℕ} (hl : 0 < l) : IsGap d l 2 := by
  intro A h1 h2 h3
  obtain ⟨h4, h5⟩ := isoperimetry h1.1 hl h2
  obtain ⟨m, hm⟩ := even_bdry A
  have h6 : 2 * d * A.card ≠ l * bdry A := fun h => h3 (h5 h)
  have h7 : l * bdry A = 2 * (l * m) := by rw [hm]; ring
  have h8 : 2 * d * A.card = 2 * (d * A.card) := by ring
  omega

lemma IsGap.others {l j : ℕ} (h : IsGap d l j) (V : Finset (Site d)) :
    ∀ A ∈ others l V, 2 * d * A.card + j ≤ l * bdry A := fun A hA =>
  h A (mem_others.1 hA).1.2.1 (mem_others.1 hA).1.2.2 (mem_others.1 hA).2

/-- Activity of the other clusters where the cube has the activity `ρ ≤ 1`: `ζ_A ≤ v^(l^d)`, where
`v^(l · l^d) = u^j` and `j / l` is the energy gap. -/
lemma zeta_other_le {l : ℕ} (hl : 0 < l) {A : Finset (Site d)} {j : ℕ}
    (hj : 2 * d * A.card + j ≤ l * bdry A) {t₀ u v ρ : ℝ} (ht₀ : 0 ≤ t₀) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (huv : v ^ (l * l ^ d) = u ^ j) (hz : zCube d l t₀ u = ρ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) : zeta t₀ u A ≤ v ^ (l ^ d) := by
  set X := l ^ d with hX
  have hX0 : 0 < X := pow_pos hl d
  set n := A.card with hn
  set b := bdry A with hb
  set B := bdry (cube l (0 : Site d)) with hB
  have hlB : l * B = 2 * d * X := bdry_cube hl 0
  have hz' : t₀ ^ X * u ^ B = ρ := by rw [← hz, zCube, zeta, card_cube]
  have hζ0 : 0 ≤ zeta t₀ u A := by rw [zeta]; positivity
  -- `b X = n B + m` with `l m ≥ j X`
  have h1 : n * B ≤ b * X := by
    have : l * (n * B) ≤ l * (b * X) := by
      calc l * (n * B) = n * (l * B) := by ring
        _ = (2 * d * n) * X := by rw [hlB]; ring
        _ ≤ (l * b) * X := Nat.mul_le_mul_right X (by omega)
        _ = l * (b * X) := by ring
    exact Nat.le_of_mul_le_mul_left this hl
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
  have hlm : j * X ≤ l * m := by
    have h2 : l * (b * X) = l * (n * B) + l * m := by rw [hm]; ring
    have h3 : l * (n * B) = (2 * d * n) * X := by
      calc l * (n * B) = n * (l * B) := by ring
        _ = (2 * d * n) * X := by rw [hlB]; ring
    have h4 : (2 * d * n + j) * X ≤ (l * b) * X := Nat.mul_le_mul_right X hj
    have h5 : (l * b) * X = l * (b * X) := by ring
    nlinarith
  have h2 : (zeta t₀ u A) ^ X = ρ ^ n * u ^ m := by
    rw [zeta, mul_pow, ← pow_mul, ← pow_mul, ← hn, ← hb, hm, pow_add, ← hz', mul_pow, ← pow_mul,
      ← pow_mul]
    ring_nf
  have h3 : ((zeta t₀ u A) ^ X) ^ l ≤ ((v ^ X) ^ X) ^ l := by
    calc ((zeta t₀ u A) ^ X) ^ l = (ρ ^ n) ^ l * u ^ (l * m) := by rw [h2, mul_pow, ← pow_mul u, mul_comm m l]
      _ ≤ 1 * u ^ (l * m) := by
          refine mul_le_mul_of_nonneg_right (pow_le_one₀ (pow_nonneg hρ0 n) (pow_le_one₀ hρ0 hρ1)) ?_
          positivity
      _ ≤ u ^ (j * X) := by rw [one_mul]; exact pow_le_pow_of_le_one hu0.le hu1 hlm
      _ = ((v ^ X) ^ X) ^ l := by
          rw [pow_mul, ← huv, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
  have h4 : (zeta t₀ u A) ^ X ≤ (v ^ X) ^ X :=
    le_of_pow_le_pow_left₀ hl.ne' (by positivity) h3
  exact le_of_pow_le_pow_left₀ hX0.ne' (by positivity) h4

lemma differentiable_zeta (u : ℂ) (A : Finset (Site d)) : Differentiable ℂ fun t : ℂ => zeta t u A := by
  unfold zeta; fun_prop

lemma differentiable_Xi_zeta (u : ℂ) (L : Finset (Finset (Site d))) :
    Differentiable ℂ fun t : ℂ => Xi inc (zeta t u) L := by
  classical
  unfold Xi
  refine Differentiable.fun_sum fun S _ => ?_
  have h := fun B => differentiable_zeta (d := d) u B
  fun_prop
end GasLaw

/-! ### Gases of clusters with given shapes -/

section Shapes

variable {d : ℕ}

/-- The sites of `A` and their nearest neighbours. -/
def halo (A : Finset (Site d)) : Finset (Site d) :=
  A ∪ (Finset.univ ×ˢ A).image (fun p => p.2 + e p.1) ∪ (Finset.univ ×ˢ A).image fun p => p.2 - e p.1

lemma mem_halo {A : Finset (Site d)} {y : Site d} : y ∈ halo A ↔ ∃ x ∈ A, x = y ∨ Adj x y := by
  simp only [halo, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Prod.exists, Adj]
  constructor
  · rintro ((h | ⟨i, x, hx, rfl⟩) | ⟨i, x, hx, rfl⟩)
    · exact ⟨y, h, Or.inl rfl⟩
    · exact ⟨x, hx, Or.inr ⟨i, Or.inl rfl⟩⟩
    · exact ⟨x, hx, Or.inr ⟨i, Or.inr rfl⟩⟩
  · rintro ⟨x, hx, rfl | ⟨i, rfl | rfl⟩⟩
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr ⟨i, x, hx, rfl⟩)
    · exact Or.inr ⟨i, x, hx, rfl⟩

/-- The displacements `z` for which `A` and `B + z` are incompatible. -/
def badSet (A B : Finset (Site d)) : Finset (Site d) := (halo A ×ˢ B).image fun p => p.1 - p.2

lemma mem_badSet {A B : Finset (Site d)} (hA : A.Nonempty) {z : Site d} :
    z ∈ badSet A B ↔ inc A (tr z B) := by
  simp only [badSet, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨y, b, ⟨hy, hb⟩, rfl⟩
    obtain ⟨x, hx, h⟩ := mem_halo.1 hy
    exact Or.inr ⟨x, hx, y, by rw [mem_tr, sub_sub_cancel]; exact hb, h⟩
  · rintro (h | ⟨x, hx, y, hy, h⟩)
    · obtain ⟨x, hx⟩ := hA
      have h1 : x ∈ tr z B := h ▸ hx
      exact ⟨x, x - z, ⟨mem_halo.2 ⟨x, hx, Or.inl rfl⟩, mem_tr.1 h1⟩, sub_sub_cancel x z⟩
    · exact ⟨y, y - z, ⟨mem_halo.2 ⟨x, hx, h⟩, mem_tr.1 hy⟩, sub_sub_cancel y z⟩

/-- **Finitely many shapes**, each in its normal position: its first site is the origin. -/
structure Shapes (d : ℕ) (ι : Type*) where
  shape : ι → Finset (Site d)
  nonempty : ∀ i, (shape i).Nonempty
  first : ∀ i, firstSite (shape i) = 0
  inj : Function.Injective shape

namespace Shapes

variable {ι : Type*} (S : Shapes d ι)

lemma zero_mem (i : ι) : (0 : Site d) ∈ S.shape i := by
  have h := firstSite_mem (S.nonempty i); rwa [S.first i] at h

/-- The gas of all translates of the shapes. The position of a polymer is its first site. Two polymers are incompatible if they overlap or
touch, in particular if they have the same first site. -/
def gas (weight : ι → ℝ) (hw : ∀ i, 0 < weight i) : LatticeGas d ι where
  bad i j := badSet (S.shape i) (S.shape j)
  weight := weight
  weight_pos := hw
  zero_mem i j := (mem_badSet (S.nonempty i)).2 (by
    rw [tr_zero]; exact Or.inr ⟨0, S.zero_mem i, 0, S.zero_mem j, Or.inl rfl⟩)
  neg_mem i j z hz := by
    rw [mem_badSet (S.nonempty i)] at hz
    rw [mem_badSet (S.nonempty j)]
    have h := inc_symm _ _ hz
    rw [← inc_tr (-z), tr_tr, add_neg_cancel, tr_zero] at h
    exact h

/-- The polymer of shape `i` at the site `x` as a set of sites. -/
def poly (g : ι × Site d) : Finset (Site d) := tr g.2 (S.shape g.1)

/-- The position of a polymer is its first site. -/
lemma firstSite_poly (g : ι × Site d) : firstSite (S.poly g) = g.2 := by
  rw [poly, firstSite_tr (S.nonempty g.1), S.first, zero_add]

lemma mem_poly (g : ι × Site d) : g.2 ∈ S.poly g := by
  rw [poly, mem_tr, sub_self]; exact S.zero_mem g.1

lemma poly_injective : Function.Injective S.poly := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hxy : x = y := by
    have h1 := congrArg firstSite h
    rwa [S.firstSite_poly, S.firstSite_poly] at h1
  subst hxy
  have h2 : i = j := S.inj (tr_injective x h)
  rw [h2]

/-- The polymers as sets of sites. -/
def emb : ι × Site d ↪ Finset (Site d) := ⟨S.poly, S.poly_injective⟩

lemma inc_emb (weight : ι → ℝ) (hw : ∀ i, 0 < weight i) (g h : ι × Site d) :
    inc (S.emb g) (S.emb h) ↔ (S.gas weight hw).inc g h := by
  show inc (tr g.2 (S.shape g.1)) (tr h.2 (S.shape h.1)) ↔ h.2 - g.2 ∈ badSet (S.shape g.1) (S.shape h.1)
  rw [mem_badSet (S.nonempty g.1), ← inc_tr g.2 (S.shape g.1), tr_tr, sub_add_cancel]

variable [Fintype ι] [DecidableEq ι]

/-- The polymers that lie in `V`. -/
def inside (V : Finset (Site d)) (B : Finset (Site d)) : Finset (ι × Site d) :=
  (Finset.univ ×ˢ B).filter fun g => S.poly g ⊆ V

/-- The systems in the boxes `{0, …, n-1}^d`. -/
def boxes (n : ℕ) : Finset (ι × Site d) := S.inside (boxSites d n) (boxSites d n)

lemma mem_boxes {n : ℕ} {g : ι × Site d} : g ∈ S.boxes n ↔ S.poly g ⊆ boxSites d n := by
  rw [boxes, inside, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, h (S.mem_poly g)⟩, h⟩⟩

/-- All polymers in the box, as sets of sites. -/
lemma mem_map_boxes {n : ℕ} {A : Finset (Site d)} :
    A ∈ (S.boxes n).map S.emb ↔ A ⊆ boxSites d n ∧ ∃ i x, A = tr x (S.shape i) := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨S.mem_boxes.1 hg, g.1, g.2, rfl⟩
  · rintro ⟨h, i, x, rfl⟩
    exact ⟨(i, x), S.mem_boxes.2 h, rfl⟩

lemma fills : ∃ c, LatticeGas.Fills S.boxes c := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ i, ∀ a ∈ S.shape i, ∀ k, (a k).natAbs ≤ c := by
    refine ⟨∑ i, ∑ a ∈ S.shape i, ∑ k, (a k).natAbs, fun i a ha k => ?_⟩
    have h1 : (a k).natAbs ≤ ∑ k, (a k).natAbs :=
      Finset.single_le_sum (f := fun k => (a k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h2 : ∑ k, (a k).natAbs ≤ ∑ a ∈ S.shape i, ∑ k, (a k).natAbs :=
      Finset.single_le_sum (f := fun a : Site d => ∑ k, (a k).natAbs) (fun _ _ => Nat.zero_le _) ha
    have h3 : ∑ a ∈ S.shape i, ∑ k, (a k).natAbs ≤ ∑ i, ∑ a ∈ S.shape i, ∑ k, (a k).natAbs :=
      Finset.single_le_sum (f := fun i => ∑ a ∈ S.shape i, ∑ k, (a k).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact h1.trans (h2.trans h3)
  refine ⟨c, ⟨fun n i x hx => S.mem_boxes.2 fun y hy => mem_boxSites.2 fun k => ?_, fun n g hg => S.mem_boxes.1 hg (S.mem_poly g)⟩⟩
  have h2 : ((y - x) k).natAbs ≤ c := hc i _ (mem_tr.1 hy) k
  have h3 := hx k
  rw [Pi.sub_apply] at h2
  omega

/-- The partition function of a finite set of polymers in terms of sets of sites. -/
lemma Z_eq (weight : ι → ℝ) (hw : ∀ i, 0 < weight i) (L : Finset (ι × Site d)) (z : ℂ)
    {w : Finset (Site d) → ℂ} (h : ∀ g ∈ L, w (S.poly g) = z * (weight g.1 : ℂ)) :
    (S.gas weight hw).Z L z = Xi inc w (L.map S.emb) := by
  rw [Xi_map S.emb (S.inc_emb weight hw), LatticeGas.Z]
  exact Xi_congr fun g hg => (h g hg).symm

/-- The logarithm of the partition function in terms of sets of sites. -/
lemma logZ_eq (weight : ι → ℝ) (hw : ∀ i, 0 < weight i) (L : Finset (ι × Site d)) (z : ℂ)
    {w : Finset (Site d) → ℂ} (h : ∀ g ∈ L, w (S.poly g) = z * (weight g.1 : ℂ)) :
    (S.gas weight hw).logZ L z = lnXi inc (L.map S.emb) w := by
  rw [lnXi_map S.emb (S.inc_emb weight hw), LatticeGas.logZ]
  exact lnXi_congr fun g hg => (h g hg).symm

end Shapes

/-- **Upper bound for the threshold of a gas of bodies.** All bodies that contain a given site exclude each
other; hence `R ∑ |A| λ_A ≤ 1`, the sum over the shapes. -/
theorem Shapes.R_mul_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : Shapes d ι)
    (weight : ι → ℝ) (hw : ∀ i, 0 < weight i) :
    (S.gas weight hw).R * ∑ i, ((S.shape i).card : ℝ) * weight i ≤ 1 := by
  classical
  set G := S.gas weight hw with hG
  set W₀ : ℝ := ∑ i, ((S.shape i).card : ℝ) * weight i with hW
  have hW0 : 0 < W₀ := Finset.sum_pos (fun i _ => mul_pos
    (by exact_mod_cast Finset.card_pos.2 (S.nonempty i)) (hw i)) Finset.univ_nonempty
  rw [← le_div_iff₀ hW0]
  obtain ⟨s₀, hs₀, -⟩ := G.exists_pos_mem_posSet
  refine csSup_le ⟨s₀, hs₀⟩ fun s hs => ?_
  rw [le_div_iff₀ hW0]
  -- the bodies that contain the origin
  set M : Finset (ι × Site d) := Finset.univ.biUnion fun i => (S.shape i).image fun a => (i, -a) with hM
  have hM0 : ∀ g ∈ M, (0 : Site d) ∈ S.poly g := by
    intro g hg
    obtain ⟨i, -, h1⟩ := Finset.mem_biUnion.1 hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
    show (0 : Site d) ∈ tr (-a) (S.shape i)
    rw [mem_tr, zero_sub, neg_neg]; exact ha
  have h1 := hs.2 M
  rw [Xi_clique G.inc_refl G.inc_symm fun g hg g' hg' => (S.inc_emb weight hw g g').1
    (Or.inr ⟨0, hM0 g hg, 0, hM0 g' hg', Or.inl rfl⟩)] at h1
  have h2 : ∑ g ∈ M, -(s * G.lam g) = -(s * W₀) := by
    rw [hM, Finset.sum_biUnion]
    · rw [hW, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_image fun a _ b _ h => neg_injective (Prod.ext_iff.1 h).2]
      show ∑ _a ∈ S.shape i, -(s * weight i) = _
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro g hg hg'
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨b, -, h3⟩ := Finset.mem_image.1 hg'
      exact hij (Prod.ext_iff.1 h3).1.symm
  rw [h2] at h1
  linarith

/-! ### The gas of hard cubes -/

/-- The first site of the cube `x + {0, …, l-1}^d` is `x`. -/
lemma firstSite_cube {l : ℕ} (hl : 0 < l) (x : Site d) : firstSite (cube l x) = x :=
  firstSite_eq (mem_cube_self hl x) fun _ hy => Pi.toLex_monotone fun i => (mem_cube.1 hy i).1

/-- The single shape `{0, …, l-1}^d`. -/
def cubeShape (d : ℕ) {l : ℕ} (hl : 0 < l) : Shapes d Unit where
  shape _ := cube l 0
  nonempty _ := ⟨0, mem_cube_self hl 0⟩
  first _ := firstSite_cube hl 0
  inj _ _ _ := rfl

/-- The lattice gas of hard `l`-cubes. -/
noncomputable def cubeGas (d : ℕ) {l : ℕ} (hl : 0 < l) : LatticeGas d Unit :=
  (cubeShape d hl).gas (fun _ => 1) fun _ => one_pos

lemma poly_cube {l : ℕ} (hl : 0 < l) (g : Unit × Site d) : (cubeShape d hl).poly g = cube l g.2 := by
  show tr g.2 (cube l 0) = _
  rw [cube_tr, zero_add]

lemma map_emb_cube {l : ℕ} (hl : 0 < l) (L : Finset (Unit × Site d)) :
    L.map (cubeShape d hl).emb = (L.image Prod.snd).image (cube l) := by
  rw [Finset.map_eq_image, Finset.image_image]
  exact Finset.image_congr fun g _ => poly_cube hl g

lemma Xi_cubeGas {l : ℕ} (hl : 0 < l) (s : ℝ) (L : Finset (Unit × Site d)) :
    Xi (cubeGas d hl).inc (fun g => -(s * (cubeGas d hl).lam g)) L =
      Xi inc (fun _ => -s) ((L.image Prod.snd).image (cube l)) := by
  rw [← map_emb_cube hl, Xi_map (cubeShape d hl).emb
    ((cubeShape d hl).inc_emb (fun _ => 1) fun _ => one_pos)]
  refine Xi_congr fun g _ => ?_
  show -(s * 1) = -s
  rw [mul_one]

/-- The threshold defined with sets of cubes is the one of the lattice gas. -/
lemma cubeGas_R {l : ℕ} (hl : 0 < l) : (cubeGas d hl).R = Rcube d l := by
  have h1 : (cubeGas d hl).posSet = posSet d l := by
    ext s
    refine and_congr_right fun _ => ⟨fun h L => ?_, fun h L => ?_⟩
    · have h3 := h (L.image fun x => ((), x))
      rw [Xi_cubeGas] at h3
      have h4 : (L.image fun x => ((), x)).image Prod.snd = L := by
        rw [Finset.image_image]; exact Finset.image_id
      rwa [h4] at h3
    · rw [Xi_cubeGas]; exact h _
  rw [LatticeGas.R, Rcube, h1]

/-- Incompatible cubes have positions that differ at most by `l` in every coordinate. -/
lemma inc_cube_bound {l : ℕ} (hl : 0 < l) {x y : Site d} (h : inc (cube l x) (cube l y)) (i : Fin d) : x i - l ≤ y i ∧ y i ≤ x i + l := by
  rcases h with h | ⟨a, ha, b, hb, h⟩
  · rw [cube_injective hl h]; omega
  · rw [mem_cube] at ha hb
    have h1 := ha i
    have h2 := hb i
    have h3 : b i ≤ a i + 1 ∧ a i ≤ b i + 1 := by
      rcases h with rfl | ⟨j, h | h⟩
      · omega
      · rw [h]; by_cases hj : i = j
        · subst hj; simp only [e, Pi.add_apply, Pi.single_eq_same]; omega
        · simp [e, Pi.single_eq_of_ne hj]
      · rw [h]; by_cases hj : i = j
        · subst hj; simp only [e, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp [e, Pi.single_eq_of_ne hj]
    omega

/-- **Lower bound for the threshold of the cubes**: `R_l ≥ 1 / (e (2l+1)^d)`, because a cube is incompatible with at most `(2l+1)^d` cubes,
itself included. -/
theorem le_Rcube (d : ℕ) {l : ℕ} (hl : 0 < l) : 1 / (Real.exp 1 * (2 * l + 1) ^ d) ≤ Rcube d l := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- one site, one cube
    have he : 1 / Real.exp 1 < 1 := by
      rw [div_lt_one (Real.exp_pos 1)]; have := Real.add_one_le_exp 1; linarith
    rw [pow_zero, mul_one]
    refine le_csSup (bddAbove_posSet 0 l) ⟨by positivity, fun L => ?_⟩
    rw [Xi_clique inc_refl inc_symm fun g hg g' hg' => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hg'
      rw [Subsingleton.elim x y]; exact inc_refl _]
    have h1 : (L.image (cube l)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
      rw [Subsingleton.elim x y]
    have h2 : ((L.image (cube l)).card : ℝ) ≤ 1 := by exact_mod_cast h1
    have h3 : 0 < 1 / Real.exp 1 := by positivity
    rw [Finset.sum_const, nsmul_eq_mul]; nlinarith
  · set q : ℕ := (2 * l + 1) ^ d with hq
    have hq2 : 2 ≤ q := by
      calc 2 ≤ (2 * l + 1) ^ 1 := by rw [pow_one]; omega
        _ ≤ (2 * l + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
    have h1 := (cubeGas d hl).le_R hq2 (fun i => ?_) (lmax := 1) fun _ => le_rfl
    · rw [cubeGas_R hl, mul_one] at h1
      have h2 : ((2 * l + 1) ^ d : ℝ) = (q : ℝ) := by rw [hq]; push_cast; rfl
      rw [h2]; exact h1
    · -- the cubes that are incompatible with the one at the origin
      set B : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-(l : ℤ)) l with hB
      have hBc : B.card = q := by
        rw [hB, Fintype.card_piFinset]
        have : (Finset.Icc (-(l : ℤ)) l).card = 2 * l + 1 := by rw [Int.card_Icc]; omega
        simp [this, hq]
      rw [← hBc]
      refine Finset.card_le_card_of_injOn Prod.snd (fun g hg => ?_) fun g _ g' _ h => Prod.ext (Subsingleton.elim _ _) h
      have h2 := ((cubeShape d hl).inc_emb (fun _ => 1) (fun _ => one_pos) (i, 0) g).2 (((cubeGas d hl).mem_nb _ _).1 (Finset.mem_coe.1 hg))
      have h3 : inc (cube l (0 : Site d)) (cube l g.2) := by
        have e1 : (cubeShape d hl).emb (i, 0) = cube l 0 := poly_cube hl _
        have e2 : (cubeShape d hl).emb g = cube l g.2 := poly_cube hl _
        rwa [e1, e2] at h2
      rw [Finset.mem_coe, hB, Fintype.mem_piFinset]
      intro k
      have h4 := inc_cube_bound hl h3 k
      rw [Pi.zero_apply] at h4
      rw [Finset.mem_Icc]; omega

/-- The threshold is positive. -/
lemma Rcube_pos (d : ℕ) {l : ℕ} (hl : 0 < l) : 0 < Rcube d l :=
  lt_of_lt_of_le (by positivity) (le_Rcube d hl)

/-- **Upper bound for the threshold of the cubes**: `R_l ≤ 1 / l^d`. -/
theorem Rcube_le (d : ℕ) {l : ℕ} (hl : 0 < l) : Rcube d l ≤ 1 / (l : ℝ) ^ d := by
  have h1 := (cubeShape d hl).R_mul_sum_le (fun _ => 1) fun _ => one_pos
  have h2 : ∑ i : Unit, (((cubeShape d hl).shape i).card : ℝ) * 1 = (l : ℝ) ^ d := by
    have h3 : ∀ i, ((cubeShape d hl).shape i).card = l ^ d := fun _ => card_cube l 0
    simp [h3]
  rw [h2] at h1
  rw [← cubeGas_R hl, le_div_iff₀ (by positivity)]
  exact h1

/-- The cubes in the box `{0, …, n-1}^d` as polymers of the lattice gas. -/
lemma cubesIn_box {l : ℕ} (hl : 0 < l) (n : ℕ) : ((cubeShape d hl).boxes n).map (cubeShape d hl).emb = cubesIn l (boxSites d n) := by
  ext A
  rw [mem_cubesIn hl, (cubeShape d hl).mem_map_boxes]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, x, rfl⟩
    exact ⟨x, by show tr x (cube l 0) = cube l x; rw [cube_tr, zero_add]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(), x, by show cube l x = tr x (cube l 0); rw [cube_tr, zero_add]⟩

/-- The hard cubes in the box `{0, …, n-1}^d`. -/
lemma hardCubes_box {l : ℕ} (hl : 0 < l) (n : ℕ) (z : ℂ) :
    hardCubes l (boxSites d n) z = (cubeGas d hl).Z ((cubeShape d hl).boxes n) z := by
  rw [hardCubes, cubeGas, (cubeShape d hl).Z_eq (fun _ => 1) (fun _ => one_pos) _ z (w := fun _ => z)
    fun g _ => by push_cast; rw [mul_one], cubesIn_box]

/-! ### Clusters of a fixed volume -/

/-- The connected sets with exactly `X` sites in normal position. -/
noncomputable def normalShapes (d X : ℕ) : Finset (Finset (Site d)) := by
  classical
  exact (clusWith (siteBall d X) fun B => B.card = X).filter fun B => firstSite B = 0

lemma mem_normalShapes {X : ℕ} {B : Finset (Site d)} : B ∈ normalShapes d X ↔ (Conn B ∧ B.card = X) ∧ firstSite B = 0 := by
  classical
  rw [normalShapes, Finset.mem_filter, mem_clusWith]
  constructor
  · exact fun h => ⟨h.1.2, h.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h0 : (0 : Site d) ∈ B := by have := firstSite_mem h1.1; rwa [h3] at this
    exact ⟨⟨h1.subset_siteBall h0 h2.le, h1, h2⟩, h3⟩

/-- The shapes of the connected sets with exactly `X` sites. -/
noncomputable def volumeShapes (d X : ℕ) : Shapes d (normalShapes d X) where
  shape i := i.1
  nonempty i := (mem_normalShapes.1 i.2).1.1.1
  first i := (mem_normalShapes.1 i.2).2
  inj _ _ h := Subtype.ext h

/-- Every connected set is a translate of a set in normal position. -/
lemma exists_normal {X : ℕ} {A : Finset (Site d)} (hA : Conn A) (hX : A.card = X) :
    ∃ B ∈ normalShapes d X, ∃ x, A = tr x B := by
  refine ⟨tr (-firstSite A) A, mem_normalShapes.2 ⟨⟨conn_tr hA, by rw [card_tr, hX]⟩, ?_⟩, firstSite A, ?_⟩
  · rw [firstSite_tr hA.1, add_neg_cancel]
  · rw [tr_tr, neg_add_cancel, tr_zero]

/-- **The gas of clusters with exactly `X` sites**: hard bodies of volume `X` with fluctuating shape, each
with the weight `u^|∂A|` of its boundary. -/
noncomputable def volumeGas (d X : ℕ) {u : ℝ} (hu : 0 < u) : LatticeGas d (normalShapes d X) :=
  (volumeShapes d X).gas (fun i => u ^ bdry i.1) fun _ => pow_pos hu _

/-- A finite family of sets of sites, all of them translates of the shapes, comes from a finite set of
polymers. -/
lemma Shapes.exists_preimage {ι : Type*} (S : Shapes d ι) {M : Finset (Finset (Site d))}
    (hM : ∀ A ∈ M, ∃ i x, A = tr x (S.shape i)) : ∃ L : Finset (ι × Site d), L.map S.emb = M := by
  classical
  refine ⟨M.preimage S.emb S.emb.injective.injOn, ?_⟩
  rw [Finset.map_eq_image, Finset.image_preimage]
  refine Finset.filter_true_of_mem fun A hA => ?_
  obtain ⟨i, x, h⟩ := hM A hA
  exact ⟨(i, x), h.symm⟩

lemma volume_activity {X : ℕ} {u : ℝ} (t : ℂ) (g : normalShapes d X × Site d) :
    zeta t (u : ℂ) ((volumeShapes d X).poly g) = t ^ X * ((u ^ bdry g.1.1 : ℝ) : ℂ) := by
  have hi := (mem_normalShapes.1 g.1.2).1
  show zeta t (u : ℂ) (tr g.2 g.1.1) = _
  rw [zeta, card_tr, bdry_tr, hi.2]
  push_cast; rfl

/-- **The ensemble of clusters with exactly `X` sites is a gas of hard bodies, at every temperature**, for
every finite `V`: it is the partition function of finitely many polymers of `volumeGas` at the activity
`t^X`. -/
theorem fixedVolume_eq_gas {X : ℕ} {u : ℝ} (hu : 0 < u) (V : Finset (Site d)) :
    ∃ L : Finset (normalShapes d X × Site d), ∀ t : ℂ,
      ensemble V (fun B => B.card = X) t (u : ℂ) = (volumeGas d X hu).Z L (t ^ X) := by
  obtain ⟨L, hL⟩ := (volumeShapes d X).exists_preimage (M := clusWith V fun B => B.card = X)
    fun A hA => by
      obtain ⟨-, hc, hX⟩ := mem_clusWith.1 hA
      obtain ⟨B, hB, x, hx⟩ := exists_normal hc hX
      exact ⟨⟨B, hB⟩, x, hx⟩
  refine ⟨L, fun t => ?_⟩
  rw [ensemble_eq_Xi, volumeGas, (volumeShapes d X).Z_eq _ _ _ (t ^ X) (w := zeta t (u : ℂ)), hL]
  exact fun g _ => volume_activity t g

/-- The same in the box `{0, …, n-1}^d`, where the polymers are all translates of the shapes inside the
box. -/
theorem fixedVolume_eq_Z {X : ℕ} {u : ℝ} (hu : 0 < u) (n : ℕ) (t : ℂ) :
    ensemble (boxSites d n) (fun B => B.card = X) t (u : ℂ) =
      (volumeGas d X hu).Z ((volumeShapes d X).boxes n) (t ^ X) := by
  rw [ensemble_eq_Xi, volumeGas, (volumeShapes d X).Z_eq _ _ _ (t ^ X) (w := zeta t (u : ℂ))]
  · congr 1
    ext A
    rw [mem_clusWith, (volumeShapes d X).mem_map_boxes]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨hc, hX⟩
      obtain ⟨B, hB, x, hx⟩ := exists_normal hc hX
      exact ⟨⟨B, hB⟩, x, hx⟩
    · rintro ⟨i, x, rfl⟩
      have hi := (mem_normalShapes.1 i.2).1
      exact ⟨conn_tr hi.1, by rw [card_tr]; exact hi.2⟩
  · exact fun g _ => volume_activity t g

end Shapes

/-! ## 9. The load: a large polymer is replaced by a chain of cubes -/

section Merge

variable {P : Type*} {inc : P → P → Prop} (hrefl : ∀ g, inc g g) (hsymm : ∀ g h, inc g h → inc h g)
include hrefl hsymm

/-- One link of the chain: if the polymer `c` could carry the additional activity `a`, then removing
everything incompatible with `c` costs at least the factor `a`. -/
lemma chain_step {r : P → ℝ} [DecidableEq P] {a : ℝ} {c : P} {M : Finset P}
    (h0 : 0 ≤ r c) (hfar : 0 ≤ Xi inc (fun g => -r g) (far inc c M))
    (hpos : 0 < Xi inc (fun g => -Function.update r c (r c + a) g) (insert c M)) :
    a * Xi inc (fun g => -r g) (far inc c M) < Xi inc (fun g => -r g) M := by
  classical
  set M₀ := M.erase c with hM₀
  have hc : c ∉ M₀ := Finset.notMem_erase c M
  have h1 : insert c M = insert c M₀ := by rw [hM₀, Finset.insert_erase_eq_insert]
  have h2 : far inc c M₀ = far inc c M := by
    ext x
    rw [mem_far, mem_far, hM₀, Finset.mem_erase]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · exact fun h => ⟨⟨fun hx => h.2 (hx ▸ hrefl c), h.1⟩, h.2⟩
  have h3 : ∀ L : Finset P, c ∉ L → Xi inc (fun g => -Function.update r c (r c + a) g) L =
      Xi inc (fun g => -r g) L := fun L hL => Xi_congr fun g hg => by
    have hgc : g ≠ c := by rintro rfl; exact hL hg
    rw [Function.update_of_ne hgc]
  have hcf : c ∉ far inc c M := fun h => (mem_far.1 h).2 (hrefl c)
  have h4 := Xi_insert hrefl hsymm (fun g => -Function.update r c (r c + a) g) hc
  rw [h2, h3 _ hc, h3 _ hcf, Function.update_self] at h4
  have h5 : Xi inc (fun g => -r g) M₀ - r c * Xi inc (fun g => -r g) (far inc c M) ≤
      Xi inc (fun g => -r g) M := by
    by_cases hcM : c ∈ M
    · have h6 : M = insert c M₀ := (Finset.insert_erase hcM).symm
      have h7 := Xi_insert hrefl hsymm (fun g => -r g) hc
      rw [h2] at h7
      have h8 : Xi inc (fun g => -r g) M = Xi inc (fun g => -r g) M₀ +
          -r c * Xi inc (fun g => -r g) (far inc c M) := by
        conv_lhs => rw [h6]
        convert h7
      rw [h8]; linarith
    · rw [hM₀, Finset.erase_eq_of_notMem hcM]
      nlinarith
  have h9 : Xi inc (fun g => -Function.update r c (r c + a) g) (insert c M) =
      Xi inc (fun g => -r g) M₀ + -(r c + a) * Xi inc (fun g => -r g) (far inc c M) := by
    rw [h1]; convert h4
  rw [h9] at hpos
  nlinarith

/-- The chain: everything incompatible with one of the polymers `C x`, `x ∈ T`, is removed. -/
lemma chain {Site : Type*} [DecidableEq P] {C : Site → P} {r : P → ℝ} {a : ℝ} (ha : 0 ≤ a)
    {L₀ : Finset P} (T : Finset Site) (hC : ∀ x ∈ T, 0 ≤ r (C x))
    (hM : ∀ M ⊆ L₀, 0 < Xi inc (fun g => -r g) M)
    (hpos : ∀ x ∈ T, ∀ M ⊆ L₀,
      0 < Xi inc (fun g => -Function.update r (C x) (r (C x) + a) g) (insert (C x) M)) :
    ∃ M ⊆ L₀, (∀ g ∈ M, ∀ x ∈ T, ¬ inc (C x) g) ∧ (∀ g ∈ L₀, (∀ x ∈ T, ¬ inc (C x) g) → g ∈ M) ∧
      a ^ T.card * Xi inc (fun g => -r g) M ≤ Xi inc (fun g => -r g) L₀ ∧
      (T.Nonempty → a ^ T.card * Xi inc (fun g => -r g) M < Xi inc (fun g => -r g) L₀) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨L₀, Finset.Subset.rfl, by simp, by simp, by simp, by simp⟩
  | insert x T hx ih =>
    obtain ⟨M, hML, h1, h2, h3, -⟩ := ih (fun y hy => hC y (Finset.mem_insert_of_mem hy))
      (fun y hy => hpos y (Finset.mem_insert_of_mem hy))
    have hfM : far inc (C x) M ⊆ L₀ := (far_subset _ _).trans hML
    have h4 := chain_step hrefl hsymm (hC x (Finset.mem_insert_self _ _)) (hM _ hfM).le
      (hpos x (Finset.mem_insert_self _ _) M hML)
    have h5 : a ^ (insert x T).card * Xi inc (fun g => -r g) (far inc (C x) M) <
        Xi inc (fun g => -r g) L₀ := by
      rw [Finset.card_insert_of_notMem hx, pow_succ, mul_assoc]
      rcases ha.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, mul_zero]; exact hM _ Finset.Subset.rfl
      · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h4 (pow_pos h0 _)) h3
    refine ⟨far inc (C x) M, hfM, fun g hg y hy => ?_, fun g hg hgy => ?_, h5.le, fun _ => h5⟩
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact (mem_far.1 hg).2
      · exact h1 g (mem_far.1 hg).1 y hy
    · exact mem_far.2 ⟨h2 g hg fun y hy => hgy y (Finset.mem_insert_of_mem hy),
        hgy x (Finset.mem_insert_self _ _)⟩

/-- What a set of large polymers `E` must fulfil with respect to the cubes `C x`: no element is a cube,
each occupies a nonempty finite set `sites A`, and everything incompatible with `A` is incompatible
with the cube at one of these sites. -/
structure Covered {Site : Type*} (inc : P → P → Prop) (C : Site → P) (sites : P → Finset Site)
    (A : P) : Prop where
  notCube : ∀ x, A ≠ C x
  nonempty : (sites A).Nonempty
  cover : ∀ g, inc A g → ∃ x ∈ sites A, inc (C x) g

open Classical in
/-- **The load** of the site `x`: the activity of the cube at `x` plus, for every large polymer that
occupies `x`, its activity per site. -/
noncomputable def load {Site : Type*} (C : Site → P) (sites : P → Finset Site) (E : Finset P)
    (r : P → ℝ) (x : Site) : ℝ :=
  r (C x) + ∑ A ∈ E with x ∈ sites A, r A ^ (((sites A).card : ℝ)⁻¹)

/-- **Merging, (a).** If the gas of cubes is positive at all activities below `R`, then the gas of
cubes and large polymers is positive whenever the load of every site is below `R`. -/
theorem merge_pos {Site : Type*} {C : Site → P} (hCinj : Function.Injective C)
    {sites : P → Finset Site} {R : ℝ}
    (hcubes : ∀ r : P → ℝ, (∀ g, 0 ≤ r g) → (∀ x, r (C x) < R) → (∀ g, (∀ x, g ≠ C x) → r g = 0) →
      ∀ L, 0 < Xi inc (fun g => -r g) L) (n : ℕ) :
    ∀ E : Finset P, E.card = n → (∀ A ∈ E, Covered inc C sites A) → ∀ r : P → ℝ, (∀ g, 0 ≤ r g) →
      (∀ g, (∀ x, g ≠ C x) → g ∉ E → r g = 0) → (∀ x, load C sites E r x < R) →
      ∀ L, 0 < Xi inc (fun g => -r g) L := by
  classical
  induction n with
  | zero =>
    intro E hE _ r hr0 hr hload L
    rw [Finset.card_eq_zero] at hE
    subst hE
    refine hcubes r hr0 (fun x => ?_) (fun g hg => hr g hg (Finset.notMem_empty g)) L
    simpa [load] using hload x
  | succ n ih =>
    intro E hE hcov r hr0 hr hload L
    obtain ⟨A, hA⟩ : E.Nonempty := Finset.card_pos.1 (by omega)
    have hAc := hcov A hA
    set E' := E.erase A with hE'
    have hE'c : E'.card = n := by rw [hE', Finset.card_erase_of_mem hA, hE]; rfl
    have hE'cov : ∀ B ∈ E', Covered inc C sites B := fun B hB => hcov B (Finset.mem_of_mem_erase hB)
    set N := (sites A).card with hN
    have hN0 : N ≠ 0 := (Finset.card_pos.2 hAc.nonempty).ne'
    set a : ℝ := r A ^ ((N : ℝ)⁻¹) with ha
    have ha0 : 0 ≤ a := Real.rpow_nonneg (hr0 A) _
    have haN : a ^ N = r A := Real.rpow_inv_natCast_pow (hr0 A) hN0
    set r₀ : P → ℝ := Function.update r A 0 with hr₀
    have hr₀0 : ∀ g, 0 ≤ r₀ g := fun g => by
      by_cases hg : g = A
      · rw [hg, hr₀, Function.update_self]
      · rw [hr₀, Function.update_of_ne hg]; exact hr0 g
    have hr₀C : ∀ x, r₀ (C x) = r (C x) := fun x => by
      rw [hr₀, Function.update_of_ne (hAc.notCube x).symm]
    -- the sum over the remaining large polymers
    have hsum : ∀ x, ∑ B ∈ E' with x ∈ sites B, r₀ B ^ (((sites B).card : ℝ)⁻¹) +
        (if x ∈ sites A then a else 0) = ∑ B ∈ E with x ∈ sites B, r B ^ (((sites B).card : ℝ)⁻¹) := by
      intro x
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.add_sum_erase E _ hA, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [hr₀, Function.update_of_ne (Finset.ne_of_mem_erase hB)]
    -- positivity without `A`, also with the additional activity `a` on one cube
    have hpos₀ : ∀ L, 0 < Xi inc (fun g => -r₀ g) L := by
      refine ih E' hE'c hE'cov r₀ hr₀0 (fun g hg hgE => ?_) fun x => ?_
      · by_cases hgA : g = A
        · rw [hgA, hr₀, Function.update_self]
        · rw [hr₀, Function.update_of_ne hgA]
          exact hr g hg fun h => hgE (Finset.mem_erase.2 ⟨hgA, h⟩)
      · refine lt_of_le_of_lt ?_ (hload x)
        rw [load, load, hr₀C, ← hsum x]
        have : (0 : ℝ) ≤ if x ∈ sites A then a else 0 := by split_ifs <;> simp [ha0]
        linarith
    have hposx : ∀ x ∈ sites A, ∀ L,
        0 < Xi inc (fun g => -Function.update r₀ (C x) (r₀ (C x) + a) g) L := by
      intro x hx
      refine ih E' hE'c hE'cov _ (fun g => ?_) (fun g hg hgE => ?_) fun y => ?_
      · by_cases hg : g = C x
        · rw [hg, Function.update_self]; exact add_nonneg (hr₀0 _) ha0
        · rw [Function.update_of_ne hg]; exact hr₀0 g
      · rw [Function.update_of_ne (hg x)]
        by_cases hgA : g = A
        · rw [hgA, hr₀, Function.update_self]
        · rw [hr₀, Function.update_of_ne hgA]
          exact hr g hg fun h => hgE (Finset.mem_erase.2 ⟨hgA, h⟩)
      · have h1 : ∑ B ∈ E' with y ∈ sites B, Function.update r₀ (C x) (r₀ (C x) + a) B ^
            (((sites B).card : ℝ)⁻¹) = ∑ B ∈ E' with y ∈ sites B, r₀ B ^ (((sites B).card : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl fun B hB => ?_
          rw [Function.update_of_ne ((hE'cov B (Finset.mem_filter.1 hB).1).notCube x)]
        refine lt_of_le_of_lt ?_ (hload y)
        rw [load, load, h1, ← hsum y]
        by_cases hyx : y = x
        · rw [hyx, Function.update_self, hr₀C, ite_eq_left hx]; linarith
        · rw [Function.update_of_ne fun h => hyx (hCinj h), hr₀C]
          have : (0 : ℝ) ≤ if y ∈ sites A then a else 0 := by split_ifs <;> simp [ha0]
          linarith
    have hcongr : ∀ L, A ∉ L → Xi inc (fun g => -r g) L = Xi inc (fun g => -r₀ g) L := fun L hL =>
      Xi_congr fun g hg => by
        have hgA : g ≠ A := by rintro rfl; exact hL hg
        rw [hr₀, Function.update_of_ne hgA]
    by_cases hAL : A ∈ L
    · set L₀ := L.erase A with hL₀
      have hAL₀ : A ∉ L₀ := Finset.notMem_erase A L
      obtain ⟨M, hM, h1, -, -, h3⟩ := chain hrefl hsymm (L₀ := L₀) (r := r₀) ha0 (sites A)
        (fun x _ => hr₀0 _) (fun M _ => hpos₀ M) (fun x hx M _ => hposx x hx _)
      have h4 := h3 hAc.nonempty
      rw [← hN, haN] at h4
      have h5 : M ⊆ far inc A L₀ := fun g hg => mem_far.2 ⟨hM hg, fun hi => by
        obtain ⟨x, hx, hxg⟩ := hAc.cover g hi
        exact h1 g hg x hx hxg⟩
      have hfL : far inc A L₀ ⊆ L₀ := far_subset A L₀
      have h6 : Xi inc (fun g => -r₀ g) (far inc A L₀) ≤ Xi inc (fun g => -r₀ g) M :=
        Pos.anti hrefl hsymm hr₀0 (L := far inc A L₀) (fun L' _ => hpos₀ L') h5 Finset.Subset.rfl
      have h7 : Xi inc (fun g => -r g) L = Xi inc (fun g => -r₀ g) L₀ +
          -r A * Xi inc (fun g => -r₀ g) (far inc A L₀) := by
        rw [← hcongr L₀ hAL₀, ← hcongr _ fun h => hAL₀ (hfL h), ← Xi_insert hrefl hsymm _ hAL₀, hL₀]
        congr 1
        convert (Finset.insert_erase hAL).symm
      rw [h7]
      nlinarith [hr0 A]
    · rw [hcongr L hAL]; exact hpos₀ L

/-- **Merging, (b)**: if each site of `A` could carry the additional load `β`, then everything incompatible
with `A` can be removed at the cost of a factor `β^|A|`. -/
theorem merge_ratio {Site : Type*} {C : Site → P} (hCinj : Function.Injective C)
    {sites : P → Finset Site} {R : ℝ}
    (hcubes : ∀ r : P → ℝ, (∀ g, 0 ≤ r g) → (∀ x, r (C x) < R) → (∀ g, (∀ x, g ≠ C x) → r g = 0) →
      ∀ L, 0 < Xi inc (fun g => -r g) L) {E : Finset P} (hcov : ∀ A ∈ E, Covered inc C sites A)
    {r : P → ℝ} (hr0 : ∀ g, 0 ≤ r g) (hr : ∀ g, (∀ x, g ≠ C x) → g ∉ E → r g = 0) {β : ℝ} (hβ : 0 ≤ β)
    (hload : ∀ x, load C sites E r x < R) {A : P} (hA : Covered inc C sites A)
    (hspare : ∀ x ∈ sites A, load C sites E r x + β < R) (L₀ : Finset P) :
    β ^ (sites A).card * Xi inc (fun g => -r g) (far inc A L₀) ≤ Xi inc (fun g => -r g) L₀ := by
  classical
  have hpos : ∀ L, 0 < Xi inc (fun g => -r g) L :=
    merge_pos hrefl hsymm hCinj hcubes _ E rfl hcov r hr0 hr hload
  have hposx : ∀ x ∈ sites A, ∀ L, 0 < Xi inc (fun g => -Function.update r (C x) (r (C x) + β) g) L := by
    intro x hx
    refine merge_pos hrefl hsymm hCinj hcubes _ E rfl hcov _ (fun g => ?_) (fun g hg hgE => ?_)
      fun y => ?_
    · by_cases hg : g = C x
      · rw [hg, Function.update_self]; exact add_nonneg (hr0 _) hβ
      · rw [Function.update_of_ne hg]; exact hr0 g
    · rw [Function.update_of_ne (hg x)]; exact hr g hg hgE
    · have h1 : ∑ B ∈ E with y ∈ sites B, Function.update r (C x) (r (C x) + β) B ^
          (((sites B).card : ℝ)⁻¹) = ∑ B ∈ E with y ∈ sites B, r B ^ (((sites B).card : ℝ)⁻¹) := by
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [Function.update_of_ne ((hcov B (Finset.mem_filter.1 hB).1).notCube x)]
      rw [load, h1]
      by_cases hyx : y = x
      · have h2 := hspare x hx
        rw [load] at h2
        rw [hyx, Function.update_self]; linarith
      · have h2 := hload y
        rw [load] at h2
        rw [Function.update_of_ne fun h => hyx (hCinj h)]; exact h2
  obtain ⟨M, hM, h1, -, h2, -⟩ := chain hrefl hsymm (L₀ := L₀) (r := r) hβ (sites A)
    (fun x _ => hr0 _) (fun M _ => hpos M) (fun x hx M _ => hposx x hx _)
  have h5 : M ⊆ far inc A L₀ := fun g hg => mem_far.2 ⟨hM hg, fun hi => by
    obtain ⟨x, hx, hxg⟩ := hA.cover g hi
    exact h1 g hg x hx hxg⟩
  have h6 : Xi inc (fun g => -r g) (far inc A L₀) ≤ Xi inc (fun g => -r g) M :=
    Pos.anti hrefl hsymm hr0 (L := far inc A L₀) (fun L' _ => hpos L') h5 Finset.Subset.rfl
  exact (mul_le_mul_of_nonneg_left h6 (pow_nonneg hβ _)).trans h2

end Merge

section Load

variable {d : ℕ}

lemma covered_of_mem_others {l : ℕ} (hl : 0 < l) {V A : Finset (Site d)} (hA : A ∈ others l V) :
    Covered inc (cube l) id A := by
  obtain ⟨⟨-, hc, -⟩, hncube⟩ := mem_others.1 hA
  refine ⟨fun x h => hncube ⟨x, h⟩, hc.1, fun g hg => ?_⟩
  rcases hg with rfl | ⟨x, hx, y, hy, h⟩
  · obtain ⟨x, hx⟩ := hc.1
    exact ⟨x, hx, Or.inr ⟨x, mem_cube_self hl x, x, hx, Or.inl rfl⟩⟩
  · exact ⟨x, hx, Or.inr ⟨x, mem_cube_self hl x, y, hy, h⟩⟩

/-- Membership in a filtered set, for every way to decide the predicate. -/
lemma mem_of_mem_filter' {α : Type*} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {a : α} (h : a ∈ @Finset.filter α p i s) :
    a ∈ s ∧ p a := Finset.mem_filter.1 h

open Classical in
/-- The clusters with at most `l^d` sites that are not cubes and contain the site `x`. -/
noncomputable def othersAt (l : ℕ) (x : Site d) : Finset (Finset (Site d)) :=
  (others l (tr x (siteBall d (l ^ d)))).filter fun A => x ∈ A

lemma mem_othersAt {l : ℕ} {x : Site d} {A : Finset (Site d)} :
    A ∈ othersAt l x ↔ (Conn A ∧ A.card ≤ l ^ d) ∧ (¬ ∃ y, A = cube l y) ∧ x ∈ A := by
  classical
  rw [othersAt, Finset.mem_filter, mem_others]
  constructor
  · exact fun h => ⟨h.1.1.2, h.1.2, h.2⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨⟨fun y hy => ?_, h1, h2⟩, h3⟩, h4⟩
    have h5 : (0 : Site d) ∈ tr (-x) A := by rw [mem_tr]; simpa using h4
    have h6 : Conn (tr (-x) A) := conn_tr h1
    have h7 : tr (-x) A ⊆ siteBall d (l ^ d) := h6.subset_siteBall h5 (by rw [card_tr]; exact h2)
    refine mem_tr.2 (h7 ?_)
    rw [mem_tr, sub_neg_eq_add, sub_add_cancel]; exact hy

lemma card_othersAt_le (l : ℕ) (x : Site d) : (othersAt l x).card ≤ numOthers d l := card_others_through_le l _ x

/-- **The load of the site `x`**: the activity of the cube with the first site `x`, plus `r_A^(1/|A|)` for every other cluster `A` that contains
`x`. -/
noncomputable def clusterLoad (l : ℕ) (r : Finset (Site d) → ℝ) (x : Site d) : ℝ :=
  r (cube l x) + ∑ A ∈ othersAt l x, r A ^ ((A.card : ℝ)⁻¹)

open Classical in
/-- The activities of the clusters in a finite set `S` and of the cubes; the other activities are set equal to zero. -/
lemma load_finite {l : ℕ} (hl : 0 < l) {r : Finset (Site d) → ℝ} (hr : ∀ A, 0 ≤ r A) {S : Finset (Finset (Site d))}
    (hS : ∀ A ∈ S, Conn A ∧ A.card ≤ l ^ d) : ∃ (E : Finset (Finset (Site d))) (r' : Finset (Site d) → ℝ),
      (∀ A ∈ E, Covered inc (cube l) id A) ∧ (∀ A, 0 ≤ r' A) ∧ (∀ g, (∀ x, g ≠ cube l x) → g ∉ E → r' g = 0) ∧
      (∀ A ∈ S, r' A = r A) ∧ ∀ x, load (cube l) id E r' x ≤ clusterLoad l r x := by
  set E := S.filter fun A => ¬ ∃ x, A = cube l x with hE
  set r' : Finset (Site d) → ℝ := fun A => if A ∈ S ∨ ∃ x, A = cube l x then r A else 0 with hr'
  have h1 : ∀ A, (A ∈ S ∨ ∃ x, A = cube l x) → r' A = r A := fun A hA => ite_eq_left hA
  have h2 : ∀ A ∈ E, A ∈ othersAt l (firstSite A) := fun A hA => by
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hA
    exact mem_othersAt.2 ⟨hS A h3, h4, firstSite_mem (hS A h3).1.1⟩
  refine ⟨E, r', fun A hA => ?_, fun A => ?_, fun g hg hgE => ?_, fun A hA => h1 A (Or.inl hA), fun x => ?_⟩
  · have h3 := h2 A hA
    rw [othersAt, Finset.mem_filter] at h3
    exact covered_of_mem_others hl h3.1
  · rw [hr']; beta_reduce
    split_ifs
    · exact hr A
    · exact le_rfl
  · refine ite_eq_right ?_
    rintro (h3 | ⟨x, h3⟩)
    · exact hgE (Finset.mem_filter.2 ⟨h3, fun ⟨x, hx⟩ => hg x hx⟩)
    · exact hg x h3
  · rw [load, clusterLoad, h1 _ (Or.inr ⟨x, rfl⟩)]
    refine add_le_add le_rfl ?_
    refine le_trans (Finset.sum_le_sum (g := fun A => r A ^ ((A.card : ℝ)⁻¹)) fun A hA => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun A _ _ => Real.rpow_nonneg (hr A) _)
    · rw [h1 A (Or.inl (Finset.mem_filter.1 (mem_of_mem_filter' hA).1).1)]; exact le_rfl
    · obtain ⟨h4, h5⟩ := mem_of_mem_filter' hA
      obtain ⟨h6, h7⟩ := Finset.mem_filter.1 h4
      exact mem_othersAt.2 ⟨hS A h6, h7, h5⟩

/-- **The load.** Consider the gas of all connected sets with at most `l^d` sites at the activities `-r_A`, `r_A ≥ 0`, not necessarily invariant. Let
the load of every site be at most `s`, where `s < R_l`.

* (a) Every finite set of clusters is positive at `r`.
* (b) Let `A` be a cluster that is not a cube, and let `β > 0` be a number such that the load of every site of `A` is at most `s - β`. For every
  finite set `S` of clusters that contains `A`, `1 - r_A β^(-|A|) ≤ Ξ_S(-r) / Ξ_{S \ {A}}(-r) ≤ 1`. -/
theorem load_lemma {l : ℕ} (hl : 0 < l) {r : Finset (Site d) → ℝ} (hr : ∀ A, 0 ≤ r A) {s : ℝ} (hs : s < Rcube d l)
    (hload : ∀ x, clusterLoad l r x ≤ s) :
    (∀ S : Finset (Finset (Site d)), (∀ A ∈ S, Conn A ∧ A.card ≤ l ^ d) → Pos inc r S) ∧
    ∀ A : Finset (Site d), Conn A → A.card ≤ l ^ d → (¬ ∃ x, A = cube l x) → ∀ β : ℝ, 0 < β → (∀ x ∈ A, clusterLoad l r x + β ≤ s) →
      ∀ S : Finset (Finset (Site d)), (∀ B ∈ S, Conn B ∧ B.card ≤ l ^ d) → A ∈ S →
        1 - r A * (β ^ A.card)⁻¹ ≤ Xi inc (fun g => -r g) S / Xi inc (fun g => -r g) (S.erase A) ∧
        Xi inc (fun g => -r g) S / Xi inc (fun g => -r g) (S.erase A) ≤ 1 := by
  classical
  have hcubes := fun r h0 h h' => cubes_pos (d := d) (l := l) r h0 h h'
  have ha : ∀ S : Finset (Finset (Site d)), (∀ A ∈ S, Conn A ∧ A.card ≤ l ^ d) → Pos inc r S := fun S hS S' hS' => by
    obtain ⟨E, r', h1, h2, h3, h4, h5⟩ := load_finite hl hr hS
    rw [Xi_congr (w' := fun g => -r' g) fun g hg => by rw [h4 g (hS' hg)]]
    exact merge_pos inc_refl inc_symm (cube_injective hl) hcubes _ E rfl h1 r' h2 h3 (fun x => ((h5 x).trans (hload x)).trans_lt hs) S'
  refine ⟨ha, fun A hAc hAX hAn β hβ hspare S hS hAS => ?_⟩
  have hpos := ha S hS
  have hS0 : S.erase A ⊆ S := Finset.erase_subset _ _
  have hp0 : 0 < Xi inc (fun g => -r g) (S.erase A) := hpos _ hS0
  constructor
  · obtain ⟨E, r', h1, h2, h3, h4, h5⟩ := load_finite hl hr hS
    have hcov : Covered inc (cube l) id A := by
      have h6 := mem_othersAt.2 ⟨⟨hAc, hAX⟩, hAn, firstSite_mem hAc.1⟩
      rw [othersAt, Finset.mem_filter] at h6
      exact covered_of_mem_others hl h6.1
    have h6 := merge_ratio inc_refl inc_symm (cube_injective hl) hcubes h1 h2 h3 hβ.le
      (fun x => ((h5 x).trans (hload x)).trans_lt hs) hcov
      (fun x hx => by have := h5 x; have := hspare x hx; linarith) (S.erase A)
    have h7 : ∀ T ⊆ S, Xi inc (fun g => -r' g) T = Xi inc (fun g => -r g) T := fun T hT =>
      Xi_congr fun g hg => by rw [h4 g (hT hg)]
    rw [h7 _ hS0, h7 _ ((far_subset _ _).trans hS0)] at h6
    have h8 : Xi inc (fun g => -r g) S = Xi inc (fun g => -r g) (S.erase A) -
        r A * Xi inc (fun g => -r g) (far inc A (S.erase A)) := by
      conv_lhs => rw [← Finset.insert_erase hAS]
      rw [Xi_insert inc_refl inc_symm _ (Finset.notMem_erase A S)]; ring
    have hβA : 0 < β ^ A.card := pow_pos hβ _
    rw [le_div_iff₀ hp0, h8, sub_mul, one_mul]
    have h9 : Xi inc (fun g => -r g) (far inc A (S.erase A)) ≤ (β ^ A.card)⁻¹ * Xi inc (fun g => -r g) (S.erase A) := by
      rw [inv_mul_eq_div, le_div_iff₀ hβA, mul_comm]; exact h6
    have h10 := mul_le_mul_of_nonneg_left h9 (hr A)
    linarith
  · rw [div_le_one hp0]
    exact hpos.anti inc_refl inc_symm hr hS0 Finset.Subset.rfl

end Load

/-! ## 10. The restricted Ising ensemble at low temperature: gas law and absence of zeros -/

section Restricted

variable {d : ℕ}

lemma zCube_eq {R : Type*} [CommSemiring R] (l : ℕ) (t u : R) :
    zCube d l t u = t ^ (l ^ d) * u ^ bdry (cube l (0 : Site d)) := by
  rw [zCube, zeta, card_cube]

/-- **The activity of the cube is the Boltzmann factor of a cubic droplet**: with `t = e^(-2h)` and
`u = e^(-2K)`, `z = exp (-(4 d K l^(d-1) + 2 h l^d))`. -/
theorem zCube_eq_exp {l : ℕ} (hl : 0 < l) (hd : 0 < d) (K h : ℂ) :
    zCube d l (Complex.exp (-2 * h)) (Complex.exp (-2 * K)) =
      Complex.exp (-(4 * d * K * l ^ (d - 1) + 2 * h * l ^ d)) := by
  have h1 := bdry_cube (d := d) hl (0 : Site d)
  have h2 : bdry (cube l (0 : Site d)) = 2 * d * l ^ (d - 1) := by
    refine Nat.eq_of_mul_eq_mul_left hl ?_
    rw [h1]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  rw [zCube_eq, h2, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_zCube (l : ℕ) (t : ℂ) {u : ℝ} (hu : 0 < u) : ‖zCube d l t (u : ℂ)‖ = zCube d l ‖t‖ u := by
  rw [zCube_eq, zCube_eq, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hu]

/-- The radius `t₀` at which the cube has the activity `ρ`. -/
lemma exists_radius {l : ℕ} (hl : 0 < l) {ρ u : ℝ} (hρ : 0 < ρ) (hu : 0 < u) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ zCube d l t₀ u = ρ := by
  have hX : l ^ d ≠ 0 := (pow_pos hl d).ne'
  have hB : (0 : ℝ) < u ^ bdry (cube l (0 : Site d)) := pow_pos hu _
  refine ⟨(ρ / u ^ bdry (cube l (0 : Site d))) ^ (((l ^ d : ℕ) : ℝ)⁻¹),
    Real.rpow_pos_of_pos (div_pos hρ hB) _, ?_⟩
  rw [zCube_eq, Real.rpow_inv_natCast_pow (div_pos hρ hB).le hX, div_mul_cancel₀ _ hB.ne']

lemma mem_ball_iff_zCube {l : ℕ} (hl : 0 < l) {ρ u t₀ : ℝ} (hu : 0 < u) (ht₀ : 0 < t₀)
    (hz : zCube d l t₀ u = ρ) (t : ℂ) : t ∈ ball (0 : ℂ) t₀ ↔ ‖zCube d l t (u : ℂ)‖ < ρ := by
  have hX : l ^ d ≠ 0 := (pow_pos hl d).ne'
  have hB : (0 : ℝ) < u ^ bdry (cube l (0 : Site d)) := pow_pos hu _
  rw [mem_ball_zero_iff, norm_zCube l t hu, ← hz, zCube_eq, zCube_eq, mul_lt_mul_iff_left₀ hB,
    pow_lt_pow_iff_left₀ (norm_nonneg t) ht₀.le hX]

/-- The disc in the plane of `t` in which the cube has an activity of modulus less than `ρ`. -/
lemma disc_eq {l : ℕ} (hl : 0 < l) {ρ u t₀ : ℝ} (hu : 0 < u) (ht₀ : 0 < t₀)
    (hz : zCube d l t₀ u = ρ) : {t : ℂ | ‖zCube d l t (u : ℂ)‖ < ρ} = ball 0 t₀ := by
  ext t; exact (mem_ball_iff_zCube hl hu ht₀ hz t).symm

/-- The small parameter of the expansion at low temperature, `v = e^(-2Kj/(l·l^d))`, tends to zero. -/
lemma tendsto_small {l j : ℕ} (hl : 0 < l) (hj0 : 0 < j) :
    Tendsto (fun K : ℝ => Real.exp (-2 * K * j / (l * l ^ d : ℕ))) atTop (𝓝 0) := by
  have hlX : (0 : ℝ) < ((l * l ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hl (pow_pos hl d)
  have hj : (0 : ℝ) < j := by exact_mod_cast hj0
  refine Real.tendsto_exp_atBot.comp ?_
  have h2 : (fun K : ℝ => -2 * K * j / ((l * l ^ d : ℕ) : ℝ)) =
      fun K : ℝ => -(2 * j / ((l * l ^ d : ℕ) : ℝ)) * K := by funext K; ring
  have h3 : 0 < 2 * (j : ℝ) / ((l * l ^ d : ℕ) : ℝ) := by positivity
  rw [h2]
  exact tendsto_id.const_mul_atTop_of_neg (by linarith)

lemma small_parameter {l j : ℕ} (hl : 0 < l) (hj0 : 0 < j) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) (N : ℝ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K ≥ K₀, N * Real.exp (-2 * K * j / (l * l ^ d : ℕ)) ≤ b ∧
      (Real.exp (-2 * K * j / (l * l ^ d : ℕ)) / b) ^ (l ^ d) ≤ 1 / 2 ∧
      N * (Real.exp (-2 * K * j / (l * l ^ d : ℕ)) / b) ^ (l ^ d) ≤ ε ∧
      N * Real.exp (-2 * K * j / (l * l ^ d : ℕ)) ^ (l ^ d) ≤ ε := by
  have hX : l ^ d ≠ 0 := (pow_pos hl d).ne'
  have h1 := tendsto_small (d := d) hl hj0
  have h2 : Tendsto (fun K : ℝ => N * Real.exp (-2 * K * j / (l * l ^ d : ℕ))) atTop (𝓝 0) := by
    simpa using h1.const_mul N
  have h3 : Tendsto (fun K : ℝ => (Real.exp (-2 * K * j / (l * l ^ d : ℕ)) / b) ^ (l ^ d)) atTop
      (𝓝 0) := by
    have := (h1.div_const b).pow (l ^ d)
    rwa [zero_div, zero_pow hX] at this
  have h4 : Tendsto (fun K : ℝ => N * (Real.exp (-2 * K * j / (l * l ^ d : ℕ)) / b) ^ (l ^ d)) atTop
      (𝓝 0) := by
    simpa using h3.const_mul N
  have h5 : Tendsto (fun K : ℝ => N * Real.exp (-2 * K * j / (l * l ^ d : ℕ)) ^ (l ^ d)) atTop
      (𝓝 0) := by
    have := (h1.pow (l ^ d)).const_mul N
    rwa [zero_pow hX, mul_zero] at this
  have h6 := (h2.eventually (ge_mem_nhds hb)).and ((h3.eventually (ge_mem_nhds
    (show (0 : ℝ) < 1 / 2 by norm_num))).and ((h4.eventually (ge_mem_nhds hε)).and
      (h5.eventually (ge_mem_nhds hε))))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 h6
  exact ⟨max K₀ 0, le_max_right _ _, fun K hK => hK₀ K ((le_max_left _ _).trans hK)⟩

lemma small_pow {l j : ℕ} (hl : 0 < l) (K : ℝ) :
    Real.exp (-2 * K * j / (l * l ^ d : ℕ)) ^ (l * l ^ d) = Real.exp (-2 * K) ^ j ∧
      Real.exp (-2 * K * j / (l * l ^ d : ℕ)) ^ (l ^ d) = Real.exp (-2 * K * j / l) := by
  have hX : ((l ^ d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hl d).ne'
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  constructor
  · rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast at hX ⊢
    field_simp
  · rw [← Real.exp_nat_mul]
    congr 1
    push_cast at hX ⊢
    field_simp

lemma norm_zeta_le {t₀ u : ℝ} (hu : 0 < u) {t : ℂ} (ht : ‖t‖ ≤ t₀) (A : Finset (Site d)) : ‖zeta t (u : ℂ) A‖ ≤ zeta t₀ u A := by
  rw [zeta, zeta, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  gcongr

lemma zeta_nonneg {t₀ u : ℝ} (ht₀ : 0 ≤ t₀) (hu : 0 ≤ u) (A : Finset (Site d)) : 0 ≤ zeta t₀ u A := by rw [zeta]; positivity

/-- **The load at low temperature.** Where the cube has the activity `ρ ≤ 1`, every other cluster contributes at most `v` to the
load of each of its sites, so that every load is at most `ρ + N v`. -/
lemma clusterLoad_le {l : ℕ} (hl : 0 < l) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {j : ℕ} (hj : IsGap d l j) {u v : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (huv : v ^ (l * l ^ d) = u ^ j) {t₀ : ℝ} (ht₀ : 0 < t₀) (hz : zCube d l t₀ u = ρ)
    (x : Site d) : clusterLoad l (zeta t₀ u) x ≤ ρ + numOthers d l * v := by
  rw [clusterLoad, zeta_cube, hz]
  refine add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ v fun A hA => ?_).trans ?_)
  · obtain ⟨⟨h1, h2⟩, h3, -⟩ := mem_othersAt.1 hA
    have hn0 : 0 < A.card := Finset.card_pos.2 h1.1
    refine le_of_pow_le_pow_left₀ hn0.ne' hv0 ?_
    rw [Real.rpow_inv_natCast_pow (zeta_nonneg ht₀.le hu0.le A) hn0.ne']
    exact (zeta_other_le hl (hj A h1 h2 h3) ht₀.le hu0 hu1 hv0 huv hz hρ0 hρ1).trans (pow_le_pow_of_le_one hv0 hv1 h2)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_othersAt_le l x)) hv0

/-- Every finite set of clusters is positive as long as the loads are below the threshold of the cubes. -/
theorem clusters_pos {l : ℕ} (hl : 0 < l) {ρ : ℝ} (hρ0 : 0 ≤ ρ) {j : ℕ} (hj : IsGap d l j) {u v : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (huv : v ^ (l * l ^ d) = u ^ j)
    (h1 : ρ + numOthers d l * v < Rcube d l) {t₀ : ℝ} (ht₀ : 0 < t₀) (hz : zCube d l t₀ u = ρ)
    {S : Finset (Finset (Site d))} (hS : ∀ A ∈ S, Conn A ∧ A.card ≤ l ^ d) : Pos inc (zeta t₀ u) S := by
  have hρ1 : ρ ≤ 1 := by
    have h2 : 0 ≤ numOthers d l * v := mul_nonneg (Nat.cast_nonneg _) hv0
    linarith [Rcube_le_one d l]
  exact (load_lemma hl (zeta_nonneg ht₀.le hu0.le) h1 (clusterLoad_le hl hρ0 hρ1 hj hu0 hu1 hv0 hv1 huv ht₀ hz)).1 S hS

/-- `-ln (1 - x) ≤ 2 x` for `0 ≤ x ≤ 1/2`. -/
lemma neg_log_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have h2 : 0 < 1 - x := by linarith
  have h3 := Real.one_sub_inv_le_log_of_pos h2
  have h4 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ h2]; nlinarith
  linarith

open Classical in
/-- **The other clusters are removed one at a time.** Let the cube have the activity `ρ < R_l`, let `b = (R_l - ρ) / 4`, `N v ≤ b`, and
`(v / b)^(l^d) ≤ 1/2` if there are other clusters. Each step changes the logarithm of the partition function at the negative activities by at most
`2 (v / b)^(l^d)`. -/
lemma log_removed_le {l : ℕ} (hl : 0 < l) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < Rcube d l) {j : ℕ} (hj : IsGap d l j) {u v : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (huv : v ^ (l * l ^ d) = u ^ j)
    (h1 : numOthers d l * v ≤ (Rcube d l - ρ) / 4) (h2 : 0 < numOthers d l → (v / ((Rcube d l - ρ) / 4)) ^ (l ^ d) ≤ 1 / 2) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hz : zCube d l t₀ u = ρ) {S' : Finset (Finset (Site d))} (hS' : ∀ A ∈ S', Conn A ∧ A.card ≤ l ^ d) (T : Finset (Finset (Site d)))
    (hT : ∀ A ∈ T, (Conn A ∧ A.card ≤ l ^ d) ∧ ¬ ∃ x, A = cube l x) :
    Real.log (Xi inc (fun g => -zeta t₀ u g) S' / Xi inc (fun g => -zeta t₀ u g) (S' ∪ T)) ≤
      T.card * (2 * (v / ((Rcube d l - ρ) / 4)) ^ (l ^ d)) := by
  set b : ℝ := (Rcube d l - ρ) / 4 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  have hR1 := Rcube_le_one d l
  have hb1 : b ≤ 1 := by rw [hb]; linarith
  have hρ1 : ρ ≤ 1 := by linarith
  set q : ℝ := (v / b) ^ (l ^ d) with hq
  have hq0 : 0 ≤ q := by positivity
  -- the loads leave room for `b`
  have hload : ∀ x, clusterLoad l (zeta t₀ u) x + b ≤ ρ + 2 * b := fun x => by
    have := clusterLoad_le hl hρ0 hρ1 hj hu0 hu1 hv0 hv1 huv ht₀ hz x
    linarith
  have hs : ρ + 2 * b < Rcube d l := by rw [hb]; linarith
  have hr0 := zeta_nonneg (d := d) ht₀.le hu0.le
  obtain ⟨hpos, hrem⟩ := load_lemma hl hr0 hs fun x => by linarith [hload x]
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.union_empty, div_self (hpos S' hS' S' Finset.Subset.rfl).ne', Real.log_one, Finset.card_empty, Nat.cast_zero, zero_mul]
  | insert A T hAT ih =>
    have ih' := ih fun B hB => hT B (Finset.mem_insert_of_mem hB)
    obtain ⟨⟨hAc, hAX⟩, hAn⟩ := hT A (Finset.mem_insert_self _ _)
    have hcard : ((insert A T).card : ℝ) = T.card + 1 := by rw [Finset.card_insert_of_notMem hAT]; push_cast; ring
    rw [Finset.union_insert]
    set M := S' ∪ T with hM
    have hMc : ∀ B ∈ insert A M, Conn B ∧ B.card ≤ l ^ d := fun B hB => by
      rcases Finset.mem_insert.1 hB with rfl | hB
      · exact ⟨hAc, hAX⟩
      · rcases Finset.mem_union.1 hB with hB | hB
        · exact hS' B hB
        · exact (hT B (Finset.mem_insert_of_mem hB)).1
    by_cases hAM : A ∈ M
    · rw [Finset.insert_eq_of_mem hAM, hcard]
      refine ih'.trans ?_
      have : 0 ≤ 2 * q := by positivity
      nlinarith
    · have hP := hpos _ hMc
      have hM0 : 0 < Xi inc (fun g => -zeta t₀ u g) M := hP _ (Finset.subset_insert _ _)
      have hM1 : 0 < Xi inc (fun g => -zeta t₀ u g) (insert A M) := hP _ Finset.Subset.rfl
      have hS0 : 0 < Xi inc (fun g => -zeta t₀ u g) S' := hP _ (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      have h3 := (hrem A hAc hAX hAn b hb0 (fun x _ => hload x) (insert A M) hMc (Finset.mem_insert_self _ _)).1
      rw [Finset.erase_insert hAM] at h3
      -- the activity of `A` compared with `b^|A|`
      have h4 : zeta t₀ u A * (b ^ A.card)⁻¹ ≤ q := by
        have h5 : zeta t₀ u A ≤ v ^ (l ^ d) := zeta_other_le hl (hj A hAc hAX hAn) ht₀.le hu0 hu1 hv0 huv hz hρ0 hρ1
        have h6 : (b ^ A.card)⁻¹ ≤ (b ^ (l ^ d))⁻¹ := inv_anti₀ (pow_pos hb0 _) (pow_le_pow_of_le_one hb0.le hb1 hAX)
        calc zeta t₀ u A * (b ^ A.card)⁻¹ ≤ v ^ (l ^ d) * (b ^ (l ^ d))⁻¹ :=
              mul_le_mul h5 h6 (by positivity) (by positivity)
          _ = q := by rw [← div_eq_mul_inv, ← div_pow]
      have h4' : 0 ≤ zeta t₀ u A * (b ^ A.card)⁻¹ := mul_nonneg (hr0 A) (by positivity)
      have hN : 0 < numOthers d l :=
        (Finset.card_pos.2 ⟨A, mem_othersAt.2 ⟨⟨hAc, hAX⟩, hAn, firstSite_mem hAc.1⟩⟩).trans_le (card_othersAt_le l _)
      have hq2 : q ≤ 1 / 2 := h2 hN
      have h5 : -Real.log (Xi inc (fun g => -zeta t₀ u g) (insert A M) / Xi inc (fun g => -zeta t₀ u g) M) ≤ 2 * q := by
        have h6 : Real.log (1 - zeta t₀ u A * (b ^ A.card)⁻¹) ≤
            Real.log (Xi inc (fun g => -zeta t₀ u g) (insert A M) / Xi inc (fun g => -zeta t₀ u g) M) :=
          Real.log_le_log (by linarith) h3
        have h7 := neg_log_one_sub_le h4' (h4.trans hq2)
        linarith
      rw [Real.log_div hM1.ne' hM0.ne'] at h5
      rw [Real.log_div hS0.ne' hM0.ne'] at ih'
      rw [Real.log_div hS0.ne' hM1.ne', hcard]
      linarith

open Classical in
/-- **The gas law in a finite volume, with explicit constants.** Let the cube have the activity `ρ < R_l` at `t = t₀`, let `b = (R_l - ρ) / 4`, and let
`v^(l l^d) = u^j`, where `j / l` is an energy gap (`v = e^(-2 κ K / l^d)` for `u = e^(-2K)` and the gap `κ = j / l`). If `N v ≤ b` and
`(v / b)^(l^d) ≤ 1/2` (no condition if there are no other clusters), then for every finite `V` and every `t` with `|t| ≤ t₀`, that is, `|z(t)| ≤ ρ`:

* `Ξ_V^{≤ l^d}(t) ≠ 0`,
* `|ln Ξ_V^{≤ l^d}(t) - ln Ξ_V^cubes(z(t))| ≤ ε |V|` and `|ln Ξ_V^{≤ l^d - 1}(t)| ≤ ε |V|` with `ε = 2 N' (v / b)^(l^d)`, where `N'` is the number of
  shapes of the other clusters,
* the same bounds hold for the partition functions at the negative activities, `ln (Ξ_V^cubes(-ρ) / Ξ_V(-r)) ≤ ε |V|`. -/
theorem gas_law {l : ℕ} (hl : 0 < l) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < Rcube d l) {j : ℕ} (hj : IsGap d l j) {u v : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (huv : v ^ (l * l ^ d) = u ^ j)
    (h1 : numOthers d l * v ≤ (Rcube d l - ρ) / 4) (h2 : 0 < numOthers d l → (v / ((Rcube d l - ρ) / 4)) ^ (l ^ d) ≤ 1 / 2) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hz : zCube d l t₀ u = ρ) (V : Finset (Site d)) :
    (∀ t : ℂ, ‖t‖ ≤ t₀ → restricted V (l ^ d) t (u : ℂ) ≠ 0 ∧
      ‖lnXi inc (clus V (l ^ d)) (zeta t (u : ℂ)) - lnXi inc (cubesIn l V) (zeta t (u : ℂ))‖ ≤
        2 * numShapes d l * (v / ((Rcube d l - ρ) / 4)) ^ (l ^ d) * V.card ∧
      ‖lnXi inc (clus V (l ^ d - 1)) (zeta t (u : ℂ))‖ ≤ 2 * numShapes d l * (v / ((Rcube d l - ρ) / 4)) ^ (l ^ d) * V.card) ∧
    Real.log (Xi inc (fun g => -zeta t₀ u g) (cubesIn l V) / Xi inc (fun g => -zeta t₀ u g) (clus V (l ^ d))) ≤
        2 * numShapes d l * (v / ((Rcube d l - ρ) / 4)) ^ (l ^ d) * V.card ∧
    -Real.log (Xi inc (fun g => -zeta t₀ u g) (clus V (l ^ d - 1))) ≤
        2 * numShapes d l * (v / ((Rcube d l - ρ) / 4)) ^ (l ^ d) * V.card := by
  set q : ℝ := (v / ((Rcube d l - ρ) / 4)) ^ (l ^ d) with hq
  have hq0 : 0 ≤ q := by
    have : 0 < (Rcube d l - ρ) / 4 := by linarith
    positivity
  have hr0 := zeta_nonneg (d := d) ht₀.le hu0.le
  have hcl : ∀ A ∈ clus V (l ^ d), Conn A ∧ A.card ≤ l ^ d := fun A hA => (mem_clus.1 hA).2
  have hcu : ∀ A ∈ cubesIn l V, Conn A ∧ A.card ≤ l ^ d := fun A hA => hcl A (Finset.mem_filter.1 hA).1
  have hot : ∀ A ∈ others l V, (Conn A ∧ A.card ≤ l ^ d) ∧ ¬ ∃ x, A = cube l x := fun A hA =>
    ⟨(mem_others.1 hA).1.2, (mem_others.1 hA).2⟩
  have hX1 : 1 ≤ l ^ d := pow_pos hl d
  -- the clusters with fewer sites are not cubes
  have hsm : clus V (l ^ d - 1) ⊆ others l V := by
    intro A hA
    obtain ⟨h5, h6, h7⟩ := mem_clus.1 hA
    refine mem_others.2 ⟨⟨h5, h6, by omega⟩, ?_⟩
    rintro ⟨x, rfl⟩
    rw [card_cube] at h7; omega
  have hb0 : 0 ≤ (numOthers d l : ℝ) * v := mul_nonneg (Nat.cast_nonneg _) hv0
  have hP : Pos inc (zeta t₀ u) (clus V (l ^ d)) := clusters_pos hl hρ0 hj hu0 hu1 hv0 hv1 huv (by linarith) ht₀ hz hcl
  have hsub : clus V (l ^ d - 1) ⊆ clus V (l ^ d) := hsm.trans (Finset.filter_subset _ _)
  -- the number of removed clusters
  have hfin : ∀ k : ℕ, k ≤ (others l V).card → (k : ℝ) * (2 * q) ≤ 2 * numShapes d l * q * V.card := by
    intro k hk
    have h5 : (k : ℝ) ≤ numShapes d l * V.card := by exact_mod_cast hk.trans (card_others_le_shapes l V)
    calc (k : ℝ) * (2 * q) ≤ (numShapes d l * V.card) * (2 * q) := by gcongr
      _ = _ := by ring
  have e1 : Real.log (Xi inc (fun g => -zeta t₀ u g) (cubesIn l V) / Xi inc (fun g => -zeta t₀ u g) (clus V (l ^ d))) ≤
      2 * numShapes d l * q * V.card := by
    have h5 := log_removed_le hl hρ0 hρ hj hu0 hu1 hv0 hv1 huv h1 h2 ht₀ hz hcu (others l V) hot
    rw [cubesIn_union_others] at h5
    exact h5.trans (hfin _ le_rfl)
  have e2 : Real.log (Xi inc (fun g => -zeta t₀ u g) (∅ : Finset (Finset (Site d))) / Xi inc (fun g => -zeta t₀ u g) (clus V (l ^ d - 1))) ≤
      2 * numShapes d l * q * V.card := by
    have h5 := log_removed_le hl hρ0 hρ hj hu0 hu1 hv0 hv1 huv h1 h2 ht₀ hz (S' := ∅) (fun _ hA => absurd hA (Finset.notMem_empty _))
      (clus V (l ^ d - 1)) fun A hA => hot A (hsm hA)
    rw [Finset.empty_union] at h5
    exact h5.trans (hfin _ (Finset.card_le_card hsm))
  refine ⟨fun t ht => ⟨?_, ?_, ?_⟩, e1, ?_⟩
  · rw [restricted_eq_Xi]
    exact hP.ne_zero inc_refl inc_symm hr0 fun g _ => norm_zeta_le hu0 ht g
  · exact (norm_lnXi_sub_le inc_refl inc_symm hr0 (Finset.filter_subset _ _) hP fun g => norm_zeta_le hu0 ht g).trans e1
  · have h5 := norm_lnXi_sub_le inc_refl inc_symm hr0 (Finset.empty_subset _) (hP.subset hsub) fun g => norm_zeta_le (d := d) hu0 ht g
    have h6 : lnXi inc (∅ : Finset (Finset (Site d))) (zeta t (u : ℂ)) = 0 := lnXi_eq_zero fun g hg => absurd hg (Finset.notMem_empty g)
    rw [h6, sub_zero] at h5
    exact h5.trans e2
  · rwa [Xi_empty, one_div, Real.log_inv] at e2

lemma zeta_zero_of_conn (u : ℂ) {A : Finset (Site d)} (hA : Conn A) : zeta (0 : ℂ) u A = 0 := by
  rw [zeta, zero_pow (Finset.card_pos.2 hA.1).ne', zero_mul]

/-- The logarithms are analytic functions of `t` in the disc. -/
lemma lnXi_zeta_differentiableOn {t₀ u : ℝ} (ht₀ : 0 < t₀) (hu : 0 < u) {S : Finset (Finset (Site d))} (hS : Pos inc (zeta t₀ u) S) :
    DifferentiableOn ℂ (fun t => lnXi inc S (zeta t (u : ℂ))) (ball 0 t₀) :=
  lnXi_differentiableOn inc_refl inc_symm (zeta_nonneg ht₀.le hu.le) hS isOpen_ball
    (fun _ => (differentiable_zeta _ _).differentiableOn) fun _ ht A => norm_zeta_le hu (mem_ball_zero_iff.1 ht).le A

lemma exp_lnXi_zeta {t₀ u : ℝ} (ht₀ : 0 < t₀) (hu : 0 < u) {S : Finset (Finset (Site d))} (hS : Pos inc (zeta t₀ u) S) {t : ℂ}
    (ht : ‖t‖ ≤ t₀) : Complex.exp (lnXi inc S (zeta t (u : ℂ))) = Xi inc (zeta t (u : ℂ)) S :=
  exp_lnXi inc_refl inc_symm (zeta_nonneg ht₀.le hu.le) hS fun A => norm_zeta_le hu ht A

/-- **The gas law with an explicit condition on the temperature**, `d ≥ 2`. Let `κ = j / l` be an energy gap, let `b = (R_l - ρ) / 4`, and let `K ≥ 0` satisfy
`N e^(-2 κ K / l^d) ≤ b`, where `N` is the number of other clusters that contain a given site. Then for every finite `V` and `|z(t)| ≤ ρ` the
partition function `Ξ_V^{≤ l^d}` has no zero, and `|ln Ξ_V^{≤ l^d} - ln Ξ_V^cubes(z)| ≤ ε |V|` and `|ln Ξ_V^{≤ l^d - 1}| ≤ ε |V|` with
`ε = 2 N' b^(-l^d) e^(-2 κ K)`. For `l ≥ 2` the condition implies `(e^(-2 κ K / l^d) / b)^(l^d) ≤ N^(-l^d) ≤ 1/2`, because `N ≥ 2`. For `l = 1` there are no
other clusters, and `ε = 0`. -/
theorem gas_law_explicit {l : ℕ} (hd : 2 ≤ d) (hl : 0 < l) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < Rcube d l) {j : ℕ} (hj : IsGap d l j) {K : ℝ} (hK : 0 ≤ K)
    (hcond : numOthers d l * Real.exp (-2 * K * j / (l * l ^ d : ℕ)) ≤ (Rcube d l - ρ) / 4) (V : Finset (Site d)) {t : ℂ}
    (ht : ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ ≤ ρ) :
    restricted V (l ^ d) t (Real.exp (-2 * K) : ℂ) ≠ 0 ∧
      ‖lnXi inc (clus V (l ^ d)) (zeta t (Real.exp (-2 * K) : ℂ)) - lnXi inc (cubesIn l V) (zeta t (Real.exp (-2 * K) : ℂ))‖ ≤
        2 * numShapes d l / ((Rcube d l - ρ) / 4) ^ (l ^ d) * Real.exp (-2 * K * j / l) * V.card ∧
      ‖lnXi inc (clus V (l ^ d - 1)) (zeta t (Real.exp (-2 * K) : ℂ))‖ ≤
        2 * numShapes d l / ((Rcube d l - ρ) / 4) ^ (l ^ d) * Real.exp (-2 * K * j / l) * V.card := by
  obtain ⟨h3, h4⟩ := small_pow (d := d) (j := j) hl K
  have hu0 : 0 < Real.exp (-2 * K) := Real.exp_pos _
  have hu1 : Real.exp (-2 * K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set v : ℝ := Real.exp (-2 * K * j / (l * l ^ d : ℕ)) with hv
  have hv0 : 0 < v := Real.exp_pos _
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
    (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith) (Nat.cast_nonneg _))
  set b : ℝ := (Rcube d l - ρ) / 4 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  have hX : l ^ d ≠ 0 := (pow_pos hl d).ne'
  have h2 : 0 < numOthers d l → (v / b) ^ (l ^ d) ≤ 1 / 2 := fun hN => by
    have hl2 : 2 ≤ l := by
      by_contra h5
      have h6 : l = 1 := by omega
      rw [h6, numOthers_one] at hN; exact lt_irrefl _ hN
    have hN2 : (2 : ℝ) ≤ numOthers d l := by exact_mod_cast two_le_numOthers hd hl2
    have h5 : v / b ≤ 1 / 2 := by
      rw [div_le_iff₀ hb0]
      have h6 : 2 * v ≤ numOthers d l * v := mul_le_mul_of_nonneg_right hN2 hv0.le
      linarith
    calc (v / b) ^ (l ^ d) ≤ (1 / 2 : ℝ) ^ (l ^ d) := pow_le_pow_left₀ (by positivity) h5 _
      _ ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hX
  obtain ⟨t₀, ht₀, hz⟩ := exists_radius (d := d) hl hρ0 hu0
  -- `|t| ≤ t₀`, because the activity of the cube grows with `|t|`
  have ht' : ‖t‖ ≤ t₀ := by
    by_contra hcon
    rw [not_le] at hcon
    rw [norm_zCube l _ hu0, ← hz, zCube_eq, zCube_eq] at ht
    have h9 : (0 : ℝ) < Real.exp (-2 * K) ^ bdry (cube l (0 : Site d)) := pow_pos hu0 _
    exact absurd ht (not_le.2 (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hcon ht₀.le hX) h9))
  obtain ⟨h5, h6, h7⟩ := (gas_law hl hρ0.le hρ hj hu0 hu1 hv0.le hv1 h3 hcond h2 ht₀ hz V).1 t ht'
  have h8 : 2 * numShapes d l * (v / b) ^ (l ^ d) * (V.card : ℝ) = 2 * numShapes d l / b ^ (l ^ d) * Real.exp (-2 * K * j / l) * V.card := by
    rw [div_pow, h4]; ring
  rw [← h8]
  exact ⟨h5, h6, h7⟩

/-- The expansion at low temperature: the ensembles with clusters of at most `l^d` and at most `l^d - 1`
sites, compared with the gas of hard cubes. -/
lemma restricted_expansion {l : ℕ} (hl : 0 < l) {j : ℕ} (hj0 : 0 < j)
    (hj : IsGap d l j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < Rcube d l) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ K ≥ K₀, ∀ V : Finset (Site d), ∃ δ₁ δ₂ : ℂ → ℂ,
        DifferentiableOn ℂ δ₁ {t | ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ < ρ} ∧
        DifferentiableOn ℂ δ₂ {t | ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ < ρ} ∧ δ₁ 0 = 0 ∧ δ₂ 0 = 0 ∧
        ∀ t : ℂ, ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ < ρ →
          restricted V (l ^ d) t (Real.exp (-2 * K) : ℂ) ≠ 0 ∧
          restricted V (l ^ d) t (Real.exp (-2 * K) : ℂ) =
            hardCubes l V (zCube d l t (Real.exp (-2 * K) : ℂ)) * Complex.exp (δ₁ t) ∧
          restricted V (l ^ d - 1) t (Real.exp (-2 * K) : ℂ) = Complex.exp (δ₂ t) ∧
          ‖δ₁ t‖ ≤ C * Real.exp (-2 * K * j / l) * V.card ∧
          ‖δ₂ t‖ ≤ C * Real.exp (-2 * K * j / l) * V.card := by
  classical
  set b : ℝ := (Rcube d l - ρ) / 4 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  obtain ⟨K₀, hK₀, hsmall⟩ := small_parameter (d := d) hl hj0 hb0 one_pos (numOthers d l : ℝ)
  refine ⟨2 * (numShapes d l / b ^ (l ^ d)) + 1, K₀, by positivity, fun K hK V => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hsmall K hK
  obtain ⟨h3, h4⟩ := small_pow (d := d) (j := j) hl K
  have hK0 : 0 ≤ K := hK₀.trans hK
  have hu0 : 0 < Real.exp (-2 * K) := Real.exp_pos _
  have hu1 : Real.exp (-2 * K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hv1 : Real.exp (-2 * K * j / (l * l ^ d : ℕ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          nlinarith) (Nat.cast_nonneg _))
  obtain ⟨t₀, ht₀, hz⟩ := exists_radius (d := d) hl hρ0 hu0
  obtain ⟨hgas, -, -⟩ := gas_law hl hρ0.le hρ hj hu0 hu1 (Real.exp_pos _).le hv1 h3 h1 (fun _ => h2) ht₀ hz V
  have hN : 0 ≤ (numOthers d l : ℝ) * Real.exp (-2 * K * j / (l * l ^ d : ℕ)) := by positivity
  have hP : Pos inc (zeta t₀ (Real.exp (-2 * K))) (clus V (l ^ d)) :=
    clusters_pos hl hρ0.le hj hu0 hu1 (Real.exp_pos _).le hv1 h3 (by linarith) ht₀ hz fun A hA => (mem_clus.1 hA).2
  have hPc : Pos inc (zeta t₀ (Real.exp (-2 * K))) (cubesIn l V) := hP.subset (Finset.filter_subset _ _)
  have hPs : Pos inc (zeta t₀ (Real.exp (-2 * K))) (clus V (l ^ d - 1)) := hP.subset fun A hA => by
    obtain ⟨h5, h6, h7⟩ := mem_clus.1 hA
    exact mem_clus.2 ⟨h5, h6, h7.trans (Nat.sub_le _ _)⟩
  rw [disc_eq hl hu0 ht₀ hz]
  refine ⟨fun t => lnXi inc (clus V (l ^ d)) (zeta t (Real.exp (-2 * K) : ℂ)) - lnXi inc (cubesIn l V) (zeta t (Real.exp (-2 * K) : ℂ)),
    fun t => lnXi inc (clus V (l ^ d - 1)) (zeta t (Real.exp (-2 * K) : ℂ)),
    (lnXi_zeta_differentiableOn ht₀ hu0 hP).sub (lnXi_zeta_differentiableOn ht₀ hu0 hPc), lnXi_zeta_differentiableOn ht₀ hu0 hPs, ?_, ?_,
    fun t ht => ?_⟩
  · show lnXi inc (clus V (l ^ d)) (zeta (0 : ℂ) _) - lnXi inc (cubesIn l V) (zeta (0 : ℂ) _) = 0
    have e1 : lnXi inc (clus V (l ^ d)) (zeta (0 : ℂ) (Real.exp (-2 * K) : ℂ)) = 0 :=
      lnXi_eq_zero fun _ hA => zeta_zero_of_conn _ (mem_clus.1 hA).2.1
    have e2 : lnXi inc (cubesIn l V) (zeta (0 : ℂ) (Real.exp (-2 * K) : ℂ)) = 0 :=
      lnXi_eq_zero fun _ hA => zeta_zero_of_conn _ (mem_clus.1 (Finset.mem_filter.1 hA).1).2.1
    rw [e1, e2, sub_zero]
  · exact lnXi_eq_zero fun _ hA => zeta_zero_of_conn _ (mem_clus.1 hA).2.1
  have ht' : ‖t‖ ≤ t₀ := (mem_ball_zero_iff.1 ((mem_ball_iff_zCube hl hu0 ht₀ hz t).2 ht)).le
  obtain ⟨h5, h6, h7⟩ := hgas t ht'
  have hfin : 2 * numShapes d l * (Real.exp (-2 * K * j / (l * l ^ d : ℕ)) / b) ^ l ^ d * V.card ≤
      (2 * (numShapes d l / b ^ (l ^ d)) + 1) * Real.exp (-2 * K * j / l) * V.card := by
    have h9 : 0 < Real.exp (-2 * K * j / l) := Real.exp_pos _
    calc _ = 2 * (numShapes d l / b ^ (l ^ d)) * Real.exp (-2 * K * j / l) * V.card := by
          rw [div_pow, h4]; ring
      _ ≤ _ := by gcongr; linarith
  refine ⟨h5, ?_, ?_, h6.trans hfin, h7.trans hfin⟩
  · have h8 : Xi inc (zeta t (Real.exp (-2 * K) : ℂ)) (cubesIn l V) ≠ 0 :=
      hPc.ne_zero inc_refl inc_symm (zeta_nonneg ht₀.le hu0.le) fun g _ => norm_zeta_le hu0 ht' g
    rw [restricted_eq_Xi, ← Xi_cubesIn hl, Complex.exp_sub, exp_lnXi_zeta ht₀ hu0 hP ht', exp_lnXi_zeta ht₀ hu0 hPc ht']
    exact (mul_div_cancel₀ _ h8).symm
  · rw [restricted_eq_Xi, exp_lnXi_zeta ht₀ hu0 hPs ht']

/-- **Theorem 1 (a), finite volume, in the plane of `t`.** Fix the size `l` of the cubes and `ρ < R_l`. Let `j ≥ 1` be such that
`|∂A| - 2d |A| / l ≥ j / l` for all clusters `A` with at most `l^d` sites that are not cubes (`IsGap`);
`j = 2` is always admissible (`isGap_two`). There are `C` and `K₀` such that for
all `K ≥ K₀` and **all finite `V`**: where the activity `z(t)` of the cube has modulus less than `ρ`, the
partition function of the Ising model with clusters of at most `l^d` reversed spins has no zero, and it
is the partition function of the gas of hard cubes up to a factor `e^δ`, `|δ| ≤ C e^(-2Kj/l) |V|`. -/
theorem restricted_gas_law {l : ℕ} (hl : 0 < l) {j : ℕ} (hj0 : 0 < j)
    (hj : IsGap d l j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < Rcube d l) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ K ≥ K₀, ∀ V : Finset (Site d), ∃ δ : ℂ → ℂ,
      DifferentiableOn ℂ δ {t | ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ < ρ} ∧ δ 0 = 0 ∧
      ∀ t : ℂ, ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ < ρ →
        restricted V (l ^ d) t (Real.exp (-2 * K) : ℂ) ≠ 0 ∧
        restricted V (l ^ d) t (Real.exp (-2 * K) : ℂ) =
          hardCubes l V (zCube d l t (Real.exp (-2 * K) : ℂ)) * Complex.exp (δ t) ∧
        ‖δ t‖ ≤ C * Real.exp (-2 * K * j / l) * V.card := by
  obtain ⟨C, K₀, hC, h⟩ := restricted_expansion hl hj0 hj hρ0 hρ
  refine ⟨C, K₀, hC, fun K hK V => ?_⟩
  obtain ⟨δ₁, δ₂, h1, _, h2, _, h3⟩ := h K hK V
  exact ⟨δ₁, h1, h2, fun t ht => ⟨(h3 t ht).1, (h3 t ht).2.1, (h3 t ht).2.2.2.1⟩⟩

/-- **The difference of two restricted free energies is the pressure of the gas.** Adding
the clusters with exactly `l^d` sites to the ensemble of the clusters with fewer sites multiplies the
partition function by that of the gas of hard cubes, up to `e^δ`, `|δ| ≤ C e^(-2Kj/l) |V|`. -/
theorem restricted_difference {l : ℕ} (hl : 0 < l) {j : ℕ} (hj0 : 0 < j)
    (hj : IsGap d l j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < Rcube d l) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ K ≥ K₀, ∀ V : Finset (Site d), ∃ δ : ℂ → ℂ,
      DifferentiableOn ℂ δ {t | ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ < ρ} ∧ δ 0 = 0 ∧
      ∀ t : ℂ, ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ < ρ →
        restricted V (l ^ d - 1) t (Real.exp (-2 * K) : ℂ) ≠ 0 ∧
        restricted V (l ^ d) t (Real.exp (-2 * K) : ℂ) =
          restricted V (l ^ d - 1) t (Real.exp (-2 * K) : ℂ) *
            hardCubes l V (zCube d l t (Real.exp (-2 * K) : ℂ)) * Complex.exp (δ t) ∧
        ‖δ t‖ ≤ C * Real.exp (-2 * K * j / l) * V.card := by
  obtain ⟨C, K₀, hC, h⟩ := restricted_expansion hl hj0 hj hρ0 hρ
  refine ⟨2 * C, K₀, by positivity, fun K hK V => ?_⟩
  obtain ⟨δ₁, δ₂, h1, h2, h3, h4, h5⟩ := h K hK V
  refine ⟨fun t => δ₁ t - δ₂ t, h1.sub h2, by show δ₁ 0 - δ₂ 0 = 0; rw [h3, h4, sub_zero],
    fun t ht => ?_⟩
  obtain ⟨-, h6, h7, h8, h9⟩ := h5 t ht
  refine ⟨by rw [h7]; exact Complex.exp_ne_zero _, ?_, ?_⟩
  · rw [h6, h7, Complex.exp_sub]
    have := Complex.exp_ne_zero (δ₂ t)
    field_simp
  · calc ‖δ₁ t - δ₂ t‖ ≤ ‖δ₁ t‖ + ‖δ₂ t‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add h8 h9
      _ = 2 * C * Real.exp (-2 * K * j / l) * V.card := by ring

end Restricted

/-! ## 11. The free energy per site -/

section FreeEnergy

variable {d : ℕ}

/-- **The particles are all connected sets with at most `Y` sites.** -/
def clusterParticles (d Y : ℕ) : Particles d where
  carrier := {A | Conn A ∧ A.card ≤ Y}
  conn _ hA := hA.1
  bounded := ⟨Y, fun _ hA => hA.2⟩
  invariant _ hA a := ⟨conn_tr hA.1, by rw [card_tr]; exact hA.2⟩

lemma inBox_clusterParticles (Y : ℕ) (V : Finset (Site d)) :
    ((clusterParticles d Y).inBox V).map (clusterParticles d Y).sets = clus V Y := by
  ext A
  rw [Finset.mem_map, mem_clus]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨(clusterParticles d Y).mem_inBox.1 hB, B.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨A, h2⟩, (clusterParticles d Y).mem_inBox.2 h1, rfl⟩

/-- **`F` is the free energy per site** (`lim ln Ξ / |V|`, without the factor `-1/β`) of the Ising model
with clusters of at most `Y` reversed spins, in the domain `D`: the partition functions in the boxes
`{0, …, n-1}^d` have analytic logarithms `L n` in `D` with the value `0` at `t = 0`, and `L n / n^d`
converges to `F`, locally uniformly in `D`. -/
def IsFreeEnergy (d Y : ℕ) (u : ℂ) (D : Set ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ L : ℕ → ℂ → ℂ, (∀ n, DifferentiableOn ℂ (L n) D ∧ L n 0 = 0 ∧
      ∀ t ∈ D, Complex.exp (L n t) = restricted (boxSites d n) Y t u) ∧
    TendstoLocallyUniformlyOn (fun (n : ℕ) t => L n t / (n : ℂ) ^ d) F atTop D

/-- **Existence of the free energy.** If every finite set of clusters is positive at the activities `t₀^|A| u^|∂A|`, and `-ln Ξ_V` at the negative
activities is at most a constant times `|V|`, then the free energy exists in the disc `|t| < t₀` by the lemma on large systems. The convergence
is uniform, so that the limit is analytic. -/
lemma exists_free_energy {Y : ℕ} {u t₀ c : ℝ} (ht₀ : 0 < t₀) (hu : 0 < u)
    (hpos : ∀ S : Finset (Finset (Site d)), (∀ A ∈ S, Conn A ∧ A.card ≤ Y) → Pos inc (zeta t₀ u) S)
    (hc : ∀ V : Finset (Site d), -Real.log (Xi inc (fun g => -zeta t₀ u g) (clus V Y)) ≤ c * V.card) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 t₀) ∧ IsFreeEnergy d Y (u : ℂ) (ball 0 t₀) F ∧
      ∀ t ∈ ball (0 : ℂ) t₀, Tendsto (fun n : ℕ => lnXi inc (clus (boxSites d n) Y) (zeta t (u : ℂ)) / (n : ℂ) ^ d) atTop (𝓝 (F t)) := by
  classical
  set 𝒢 := clusterParticles d Y with h𝒢
  have hr0 := zeta_nonneg (d := d) ht₀.le hu.le
  have hlog : ∀ (V : Finset (Site d)) (w : Finset (Site d) → ℂ),
      lnXi 𝒢.toGas.inc (𝒢.inBox V) (fun A : 𝒢.carrier => w A.1) = lnXi inc (clus V Y) w := fun V w => by
    rw [𝒢.lnXi_inBox, h𝒢, inBox_clusterParticles]
  have hreal : ∀ V : Finset (Site d), Xi 𝒢.toGas.inc (fun A : 𝒢.carrier => -zeta t₀ u A.1) (𝒢.inBox V) =
      Xi inc (fun g => -zeta t₀ u g) (clus V Y) := fun V => by
    rw [𝒢.Xi_inBox fun A => -zeta t₀ u A, h𝒢, inBox_clusterParticles]
  obtain ⟨-, -, hlim⟩ := 𝒢.volume (r := zeta t₀ u) hr0 (fun a A => by rw [zeta, zeta, card_tr, bdry_tr]) (fun L L' _ => by
    have h1 := Xi_map (inc := 𝒢.toGas.inc) (inc' := inc) 𝒢.sets 𝒢.inc_sets (fun A => -zeta t₀ u A) L'
    have h2 : Xi 𝒢.toGas.inc (fun A : 𝒢.carrier => -zeta t₀ u A.1) L' = Xi inc (fun g => -zeta t₀ u g) (L'.map 𝒢.sets) := by
      rw [h1]; rfl
    rw [h2]
    refine hpos (L'.map 𝒢.sets) (fun A hA => ?_) _ Finset.Subset.rfl
    obtain ⟨B, -, rfl⟩ := Finset.mem_map.1 hA
    exact B.2) (c := c) fun a n => by rw [hreal]; exact hc _
  set F : ℂ → ℂ := fun t => ∑' m : 𝒢.toGas.M0, (𝒢.toGas.coef m : ℂ) * mon (fun A : 𝒢.carrier => zeta t (u : ℂ) A.1) m with hF
  have hbox : ∀ n : ℕ, cubicBox (0 : Site d) n = boxSites d n := fun n => by rw [cubicBox, tr_zero]
  have hunif : ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ ball (0 : ℂ) t₀,
      ‖lnXi inc (clus (boxSites d n) Y) (zeta t (u : ℂ)) / (n : ℂ) ^ d - F t‖ ≤ δ := fun δ hδ => by
    obtain ⟨n₀, hn₀⟩ := hlim δ hδ
    refine ⟨n₀, fun n hn t ht => ?_⟩
    have h1 := hn₀ n hn 0 (zeta t (u : ℂ)) (fun a A => by rw [zeta, zeta, card_tr, bdry_tr])
      fun A => norm_zeta_le hu (mem_ball_zero_iff.1 ht).le A
    rw [hlog, hbox, card_boxSites] at h1
    push_cast at h1; exact h1
  have hU : TendstoUniformlyOn (fun (n : ℕ) t => lnXi inc (clus (boxSites d n) Y) (zeta t (u : ℂ)) / (n : ℂ) ^ d) F atTop
      (ball 0 t₀) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hunif (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop n₀] with n hn t ht
    rw [dist_comm, dist_eq_norm]
    exact (hn₀ n hn t ht).trans_lt (half_lt_self hε)
  have hP : ∀ n : ℕ, Pos inc (zeta t₀ u) (clus (boxSites d n) Y) := fun n => hpos _ fun A hA => (mem_clus.1 hA).2
  have hd : ∀ n : ℕ, DifferentiableOn ℂ (fun t => lnXi inc (clus (boxSites d n) Y) (zeta t (u : ℂ))) (ball 0 t₀) := fun n =>
    lnXi_zeta_differentiableOn ht₀ hu (hP n)
  refine ⟨F, ?_, ⟨fun n t => lnXi inc (clus (boxSites d n) Y) (zeta t (u : ℂ)), fun n => ⟨hd n, ?_, fun t ht => ?_⟩,
    hU.tendstoLocallyUniformlyOn⟩, fun t ht => hU.tendsto_at ht⟩
  · exact hU.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n => (hd n).div_const _) isOpen_ball
  · exact lnXi_eq_zero fun _ hA => zeta_zero_of_conn _ (mem_clus.1 hA).2.1
  · rw [restricted_eq_Xi]
    exact exp_lnXi_zeta ht₀ hu (hP n) (mem_ball_zero_iff.1 ht).le

/-- The bound for the gas of cubes: `-ln Ξ_V^cubes(-ρ) ≤ |V| ln (1 / (1 - ρ / R_l))`. -/
lemma neg_log_cubes_le {l : ℕ} (hl : 0 < l) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < Rcube d l) (V : Finset (Site d)) :
    -Real.log (Xi inc (fun _ => -ρ) (cubesIn l V)) ≤ V.card * Real.log (1 / (1 - ρ / Rcube d l)) := by
  classical
  obtain ⟨L, hL⟩ := (cubeShape d hl).exists_preimage (M := cubesIn l V) fun A hA => by
    obtain ⟨-, x, rfl⟩ := (mem_cubesIn hl).1 hA
    exact ⟨(), x, by show cube l x = tr x (cube l 0); rw [cube_tr, zero_add]⟩
  have h1 := (cubeGas d hl).neg_log_le hρ0 (by rw [cubeGas_R hl]; exact hρ) L V fun g hg => by
    have h2 : (cubeShape d hl).emb g ∈ cubesIn l V := by rw [← hL]; exact Finset.mem_map_of_mem _ hg
    exact ((mem_cubesIn hl).1 h2).1 ((cubeShape d hl).mem_poly g)
  rwa [Xi_cubeGas, ← map_emb_cube hl, hL, cubeGas_R hl] at h1

/-- **Theorem 1 (a), infinite volume, in the plane of `t`: the free energy inside is the pressure of hard
cubes.**
Fix `l` and `ρ < R_l`, and let `j ≥ 1` be an energy gap (`IsGap`; `j = 2` is always admissible). For
`K ≥ K₀` the free energies per site `F` and `F'` of the Ising model with clusters of at most `l^d` and at
most `l^d - 1` reversed spins exist and are analytic where the activity `z(t)` of the cube has modulus less
than `ρ`, and

  `|F - p_l(z)| ≤ C e^(-2Kj/l)`,   `|F'| ≤ C e^(-2Kj/l)`,   `|F - F' - p_l(z)| ≤ C e^(-2Kj/l)`,

with the pressure `p_l` of the gas of hard `l`-cubes. Without the clusters of `l^d` sites the free energy is
exponentially small. -/
theorem restricted_free_energy {l : ℕ} (hl : 0 < l) {j : ℕ} (hj0 : 0 < j)
    (hj : IsGap d l j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < Rcube d l) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ K ≥ K₀, ∃ F F' : ℂ → ℂ,
      IsFreeEnergy d (l ^ d) (Real.exp (-2 * K) : ℂ)
        {t | ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ < ρ} F ∧
      IsFreeEnergy d (l ^ d - 1) (Real.exp (-2 * K) : ℂ)
        {t | ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ < ρ} F' ∧
      DifferentiableOn ℂ F {t | ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ < ρ} ∧
      DifferentiableOn ℂ F' {t | ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ < ρ} ∧
      ∀ t : ℂ, ‖zCube d l t (Real.exp (-2 * K) : ℂ)‖ < ρ →
        ‖F t - (cubeGas d hl).pressure (zCube d l t (Real.exp (-2 * K) : ℂ))‖ ≤
          C * Real.exp (-2 * K * j / l) ∧
        ‖F' t‖ ≤ C * Real.exp (-2 * K * j / l) ∧
        ‖F t - F' t - (cubeGas d hl).pressure (zCube d l t (Real.exp (-2 * K) : ℂ))‖ ≤
          C * Real.exp (-2 * K * j / l) := by
  classical
  set b : ℝ := (Rcube d l - ρ) / 4 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  obtain ⟨K₀, hK₀, hsmall⟩ := small_parameter (d := d) hl hj0 hb0 one_pos (numOthers d l : ℝ)
  set C₀ : ℝ := 2 * (numShapes d l / b ^ (l ^ d)) + 1 with hC₀def
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨2 * C₀, K₀, by positivity, fun K hK => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hsmall K hK
  obtain ⟨h3, h4⟩ := small_pow (d := d) (j := j) hl K
  have hK0 : 0 ≤ K := hK₀.trans hK
  set u : ℝ := Real.exp (-2 * K) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hv1 : Real.exp (-2 * K * j / (l * l ^ d : ℕ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          nlinarith) (Nat.cast_nonneg _))
  set η : ℝ := C₀ * Real.exp (-2 * K * j / l) with hη
  have hη0 : 0 < η := mul_pos hC₀ (Real.exp_pos _)
  obtain ⟨t₀, ht₀, hz⟩ := exists_radius (d := d) hl hρ0 hu0
  have hfin : ∀ V : Finset (Site d), 2 * numShapes d l * (Real.exp (-2 * K * j / (l * l ^ d : ℕ)) / b) ^ l ^ d * V.card ≤ η * V.card := by
    intro V
    have h9 : 0 < Real.exp (-2 * K * j / l) := Real.exp_pos _
    calc _ = 2 * (numShapes d l / b ^ (l ^ d)) * Real.exp (-2 * K * j / l) * V.card := by
          rw [div_pow, h4]; ring
      _ ≤ _ := by rw [hη, hC₀def]; gcongr; linarith
  have hgas := fun V : Finset (Site d) => gas_law hl hρ0.le hρ hj hu0 hu1 (Real.exp_pos _).le hv1 h3 h1 (fun _ => h2) ht₀ hz V
  have hN : 0 ≤ (numOthers d l : ℝ) * Real.exp (-2 * K * j / (l * l ^ d : ℕ)) := by positivity
  have hpos : ∀ S : Finset (Finset (Site d)), (∀ A ∈ S, Conn A ∧ A.card ≤ l ^ d) → Pos inc (zeta t₀ u) S := fun S hS =>
    clusters_pos hl hρ0.le hj hu0 hu1 (Real.exp_pos _).le hv1 h3 (by linarith) ht₀ hz hS
  simp only [disc_eq hl hu0 ht₀ hz]
  have hD : ∀ t, t ∈ ball (0 : ℂ) t₀ ↔ ‖zCube d l t (u : ℂ)‖ < ρ := mem_ball_iff_zCube hl hu0 ht₀ hz
  have hcard : ∀ n : ℕ, ((boxSites d n).card : ℝ) = (n : ℝ) ^ d := cast_card_boxSites d
  set G := cubeGas d hl with hG
  have hGR : G.R = Rcube d l := cubeGas_R hl
  obtain ⟨c, hc⟩ := (cubeShape d hl).fills
  -- both free energies exist by the lemma on large systems
  have hcubes : ∀ V : Finset (Site d), Xi inc (fun g => -zeta t₀ u g) (cubesIn l V) = Xi inc (fun _ => -ρ) (cubesIn l V) := fun V =>
    Xi_congr fun g hg => by
      obtain ⟨-, x, rfl⟩ := (mem_cubesIn hl).1 hg
      rw [zeta_cube, hz]
  obtain ⟨F, hFd, hF, hFlim⟩ := exists_free_energy (d := d) (Y := l ^ d) (c := η + Real.log (1 / (1 - ρ / Rcube d l))) ht₀ hu0 hpos fun V => by
    have h5 := (hgas V).2.1.trans (hfin V)
    have hP := hpos (clus V (l ^ d)) fun A hA => (mem_clus.1 hA).2
    have hsub : cubesIn l V ⊆ clus V (l ^ d) := Finset.filter_subset _ _
    rw [Real.log_div (hP _ hsub).ne' (hP _ Finset.Subset.rfl).ne', hcubes] at h5
    have h6 := neg_log_cubes_le hl hρ0.le hρ V
    linarith
  obtain ⟨F', hF'd, hF', hF'lim⟩ := exists_free_energy (d := d) (Y := l ^ d - 1) (c := η) ht₀ hu0
    (fun S hS => hpos S fun A hA => ⟨(hS A hA).1, (hS A hA).2.trans (Nat.sub_le _ _)⟩) fun V => (hgas V).2.2.trans (hfin V)
  refine ⟨F, F', hF, hF', hFd, hF'd, fun t ht => ?_⟩
  have htb := (hD t).2 ht
  have ht' : ‖t‖ ≤ t₀ := (mem_ball_zero_iff.1 htb).le
  -- the comparison with the pressure
  have e1 : ‖F t - G.pressure (zCube d l t (u : ℂ))‖ ≤ η := by
    have h6 : Tendsto (fun n : ℕ => G.logZ ((cubeShape d hl).boxes n) (zCube d l t (u : ℂ)) /
        (n : ℂ) ^ d) atTop (𝓝 (G.pressure (zCube d l t (u : ℂ)))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [G.tendsto_logZ hc hρ0.le (by rw [hGR]; exact hρ) (half_pos hε)] with n hn
      rw [dist_eq_norm]
      exact (hn _ ht.le).trans_lt (half_lt_self hε)
    refine le_of_tendsto ((hFlim t htb).sub h6).norm ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) ^ d := by positivity
    have h7 : G.logZ ((cubeShape d hl).boxes n) (zCube d l t (u : ℂ)) = lnXi inc (cubesIn l (boxSites d n)) (zeta t (u : ℂ)) := by
      rw [hG, cubeGas, (cubeShape d hl).logZ_eq (fun _ => 1) (fun _ => one_pos) _ _ (w := zeta t (u : ℂ)) fun g _ => by
        rw [poly_cube hl, zeta_cube]; push_cast; rw [mul_one], cubesIn_box hl]
    rw [h7, ← sub_div, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ hn', ← hcard]
    exact ((hgas _).1 t ht').2.1.trans (hfin _)
  have e2 : ‖F' t‖ ≤ η := by
    refine le_of_tendsto (hF'lim t htb).norm ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) ^ d := by positivity
    rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ hn', ← hcard]
    exact ((hgas _).1 t ht').2.2.trans (hfin _)
  have h8 : 2 * C₀ * Real.exp (-2 * K * j / l) = 2 * η := by rw [hη]; ring
  rw [h8]
  refine ⟨e1.trans (by linarith), e2.trans (by linarith), ?_⟩
  calc ‖F t - F' t - G.pressure (zCube d l t (u : ℂ))‖ =
        ‖(F t - G.pressure (zCube d l t (u : ℂ))) - F' t‖ := by congr 1; ring
    _ ≤ η + η := (norm_sub_le _ _).trans (add_le_add e1 e2)
    _ = 2 * η := by ring

end FreeEnergy

/-! ## 12. A positive density of zeros: complex analysis -/

section Caratheodory

/-- The Taylor coefficients as averages over a circle. -/
lemma circleAverage_coeff {f : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DiffContOnCl ℂ f (ball c ρ)) (j : ℕ) :
    Real.circleAverage (fun z => f z / (z - c) ^ j) c ρ = iteratedDeriv j f c / j.factorial := by
  rw [Real.circleAverage_eq_circleIntegral hρ.ne']
  have h1 : (fun z => (z - c)⁻¹ • (f z / (z - c) ^ j)) = fun z => (1 / (z - c) ^ (j + 1)) • f z := by
    funext z
    rw [smul_eq_mul, smul_eq_mul, pow_succ, div_eq_mul_inv, one_div, mul_inv]; ring
  rw [h1, hf.circleIntegral_one_div_sub_center_pow_smul hρ j, smul_smul, smul_eq_mul]
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  field_simp

/-- **Carathéodory's inequality**: if `f` is analytic with `Re f ≤ α` in the disc of radius `r` around `c`, then its Taylor coefficients
of order `j ≥ 1` satisfy `|f^(j)(c)| / j! ≤ 2 (α - Re f(c)) / r^j`. -/
theorem caratheodory {f : ℂ → ℂ} {c : ℂ} {r α : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hre : ∀ z ∈ ball c r, (f z).re ≤ α) {j : ℕ} (hj : j ≠ 0) :
    ‖iteratedDeriv j f c‖ / j.factorial * r ^ j ≤ 2 * (α - (f c).re) := by
  -- smaller circles
  have key : ∀ ρ, 0 < ρ → ρ < r → ‖iteratedDeriv j f c‖ / j.factorial * ρ ^ j ≤ 2 * (α - (f c).re) := by
    intro ρ hρ hρr
    have hcl : closedBall c ρ ⊆ ball c r := closedBall_subset_ball hρr
    have hfc : DiffContOnCl ℂ f (ball c ρ) := (hf.mono (closure_ball_subset_closedBall.trans hcl)).diffContOnCl
    have hsph : sphere c |ρ| ⊆ ball c r := by rw [abs_of_pos hρ]; exact sphere_subset_closedBall.trans hcl
    have hne : ∀ z ∈ sphere c |ρ|, z - c ≠ 0 := fun z hz => by
      have h1 : ‖z - c‖ = |ρ| := by rw [← dist_eq_norm]; exact hz
      rw [← norm_pos_iff, h1]; exact abs_pos.2 hρ.ne'
    have hnorm : ∀ z ∈ sphere c |ρ|, ‖z - c‖ = ρ := fun z hz => by
      rw [← dist_eq_norm, mem_sphere.1 hz, abs_of_pos hρ]
    have hfcont : ContinuousOn f (sphere c |ρ|) := hf.continuousOn.mono hsph
    have hpow : ContinuousOn (fun z : ℂ => (z - c) ^ j) (sphere c |ρ|) := by fun_prop
    have hpow0 : ∀ z ∈ sphere c |ρ|, (z - c) ^ j ≠ 0 := fun z hz => pow_ne_zero _ (hne z hz)
    -- the average with the conjugate function vanishes
    have h1 : Real.circleAverage (fun z => conj (f z) / (z - c) ^ j) c ρ = 0 := by
      have h2 : DiffContOnCl ℂ (fun z => (z - c) ^ j * f z) (ball c |ρ|) := by
        rw [abs_of_pos hρ]
        have h3 : Differentiable ℂ fun z : ℂ => (z - c) ^ j := by fun_prop
        exact h3.diffContOnCl.smul hfc
      have h3 := h2.circleAverage
      rw [sub_self, zero_pow hj, zero_mul] at h3
      have h4 : CircleIntegrable (fun z => (z - c) ^ j * f z) c ρ := (hpow.mul hfcont).circleIntegrable'
      have h5 := Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm h4
      rw [h3, map_zero] at h5
      have h6 : Real.circleAverage (fun z => conj (f z) / (z - c) ^ j) c ρ =
          Real.circleAverage (fun z => ((ρ ^ (2 * j))⁻¹ : ℝ) • (Complex.conjCLE.toContinuousLinearMap ∘ fun z => (z - c) ^ j * f z) z) c ρ := by
        refine Real.circleAverage_congr_sphere fun z hz => ?_
        have h7 : (z - c) ^ j * conj ((z - c) ^ j) = ((ρ ^ (2 * j) : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hnorm z hz, ← pow_mul, mul_comm j 2]
        have h8 : ((ρ ^ (2 * j) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hρ _).ne'
        show conj (f z) / (z - c) ^ j = ((ρ ^ (2 * j))⁻¹ : ℝ) • conj ((z - c) ^ j * f z)
        rw [Complex.real_smul, map_mul, div_eq_iff (hpow0 z hz)]
        push_cast at h7 h8 ⊢
        have h9 : ((ρ : ℂ) ^ (2 * j))⁻¹ * (conj ((z - c) ^ j) * conj (f z)) * (z - c) ^ j =
            ((ρ : ℂ) ^ (2 * j))⁻¹ * ((z - c) ^ j * conj ((z - c) ^ j)) * conj (f z) := by ring
        rw [map_pow] at h7 h9 ⊢
        rw [h9, h7, inv_mul_cancel₀ h8, one_mul]
      rw [h6, Real.circleAverage_fun_smul, h5, smul_zero]
    -- the average of a constant vanishes
    have h2 : Real.circleAverage (fun z => (2 * α : ℂ) / (z - c) ^ j) c ρ = 0 := by
      have h3 := circleAverage_coeff (f := fun _ => (2 * α : ℂ)) (c := c) hρ diffContOnCl_const j
      rw [h3, iteratedDeriv_const, ite_eq_right hj, zero_div]
    have hI : ∀ {q : ℂ → ℂ}, ContinuousOn q (sphere c |ρ|) → CircleIntegrable (fun z => q z / (z - c) ^ j) c ρ := fun hq =>
      (hq.div hpow hpow0).circleIntegrable'
    have hcc : ContinuousOn (fun z => conj (f z)) (sphere c |ρ|) := Complex.continuous_conj.comp_continuousOn hfcont
    -- the coefficient as an average of `2 (Re f - α)`
    have h3 : iteratedDeriv j f c / j.factorial =
        Real.circleAverage (fun z => f z / (z - c) ^ j + conj (f z) / (z - c) ^ j - (2 * α : ℂ) / (z - c) ^ j) c ρ := by
      have hadd : CircleIntegrable (fun z => f z / (z - c) ^ j + conj (f z) / (z - c) ^ j) c ρ := (hI hfcont).add (hI hcc)
      have hcst : CircleIntegrable (fun z => (2 * α : ℂ) / (z - c) ^ j) c ρ := hI continuousOn_const
      rw [Real.circleAverage_fun_sub hadd hcst,
        Real.circleAverage_fun_add (hI hfcont) (hI hcc), circleAverage_coeff hρ hfc j, h1, h2, add_zero, sub_zero]
    have h4 : ‖iteratedDeriv j f c / j.factorial‖ ≤ Real.circleAverage (fun z => (ρ ^ j)⁻¹ • (2 * (α - (f z).re))) c ρ := by
      rw [h3]
      refine Real.norm_circleAverage_le_circleAverage_norm.trans (le_of_eq ?_)
      refine Real.circleAverage_congr_sphere fun z hz => ?_
      have h5 : f z / (z - c) ^ j + conj (f z) / (z - c) ^ j - (2 * α : ℂ) / (z - c) ^ j =
          ((2 * ((f z).re - α) : ℝ) : ℂ) / (z - c) ^ j := by
        rw [← add_div, ← sub_div, Complex.add_conj]; push_cast; ring
      have h6 := hre z (hsph hz)
      show ‖_‖ = _
      rw [h5, norm_div, norm_pow, hnorm z hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), smul_eq_mul]
      ring
    have h5 : Real.circleAverage (fun z => (ρ ^ j)⁻¹ • (2 * (α - (f z).re))) c ρ = (ρ ^ j)⁻¹ * (2 * (α - (f c).re)) := by
      have h6 : Real.circleAverage (fun z => (f z).re) c ρ = (f c).re := by
        have h7 := Complex.reCLM.circleAverage_comp_comm (hfcont.circleIntegrable')
        have h8 : Real.circleAverage f c ρ = f c := DiffContOnCl.circleAverage (by rwa [abs_of_pos hρ])
        rw [h8] at h7
        exact h7
      have hreI : CircleIntegrable (fun z => (f z).re) c ρ := (Complex.continuous_re.comp_continuousOn hfcont).circleIntegrable'
      have h7 : (fun z => (ρ ^ j)⁻¹ • (2 * (α - (f z).re))) = fun z => ((ρ ^ j)⁻¹ * 2) • (α - (f z).re) := by
        funext z; rw [smul_eq_mul, smul_eq_mul, mul_assoc]
      rw [h7, Real.circleAverage_fun_smul, Real.circleAverage_fun_sub (circleIntegrable_const _ _ _) hreI,
        Real.circleAverage_const, h6, smul_eq_mul, mul_assoc]
    rw [h5, norm_div, Complex.norm_natCast] at h4
    have hρj : 0 < ρ ^ j := pow_pos hρ j
    calc ‖iteratedDeriv j f c‖ / j.factorial * ρ ^ j ≤ (ρ ^ j)⁻¹ * (2 * (α - (f c).re)) * ρ ^ j :=
          mul_le_mul_of_nonneg_right h4 hρj.le
      _ = 2 * (α - (f c).re) := by field_simp
  -- the limit `ρ → r`
  have h1 : Tendsto (fun ρ : ℝ => ‖iteratedDeriv j f c‖ / j.factorial * ρ ^ j) (𝓝[<] r)
      (𝓝 (‖iteratedDeriv j f c‖ / j.factorial * r ^ j)) := by
    refine Tendsto.const_mul _ (Tendsto.pow ?_ j)
    exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with ρ hρ
  exact key ρ hρ.1 hρ.2

end Caratheodory

section Zeros

/-- A function without zeros in a disc has an analytic logarithm there. -/
lemma exists_log_on_ball {H : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hH : DifferentiableOn ℂ H (ball c r))
    (hne : ∀ z ∈ ball c r, H z ≠ 0) : ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (ball c r) ∧
      ∀ z ∈ ball c r, Complex.exp (Λ z) = H z := by
  have hd : DifferentiableOn ℂ (fun z => deriv H z / H z) (ball c r) :=
    (hH.deriv isOpen_ball).div hH hne
  obtain ⟨F, hF⟩ := hd.isExactOn_ball
  have hHd : ∀ z ∈ ball c r, HasDerivAt H (deriv H z) z := fun z hz =>
    (hH.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hconst : ∀ z ∈ ball c r, HasDerivAt (fun z => H z * Complex.exp (-F z)) 0 z := by
    intro z hz
    have h1 := (hHd z hz).fun_mul (hF z hz).fun_neg.cexp
    refine h1.congr_deriv ?_
    have := hne z hz
    field_simp
    ring
  have hc := mem_ball_self (x := c) hr
  have h2 : ∀ z ∈ ball c r, H z * Complex.exp (-F z) = H c * Complex.exp (-F c) := fun z hz =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun y hy => (hconst y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hconst y hy).deriv) hz hc
  have h3 : H c * Complex.exp (-F c) ≠ 0 := mul_ne_zero (hne c hc) (Complex.exp_ne_zero _)
  refine ⟨fun z => F z + Complex.log (H c * Complex.exp (-F c)), fun z hz => ?_, fun z hz => ?_⟩
  · exact ((hF z hz).differentiableAt.add_const _).differentiableWithinAt
  · rw [Complex.exp_add, Complex.exp_log h3, ← h2 z hz, mul_left_comm, ← Complex.exp_add]
    simp

/-- Schwarz-Pick: `ρ |ζ - w| ≤ |ρ² - w̄ ζ|` for points of the disc of radius `ρ`, with equality on the
boundary. -/
lemma blaschke_ineq {ρ : ℝ} {ζ w : ℂ} (hζ : ‖ζ‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ρ * ‖ζ - w‖ ≤ ‖(ρ : ℂ) ^ 2 - conj w * ζ‖ ∧
      (‖ζ‖ = ρ → ‖(ρ : ℂ) ^ 2 - conj w * ζ‖ = ρ * ‖ζ - w‖) := by
  have hρ : 0 ≤ ρ := (norm_nonneg ζ).trans hζ
  have key : ‖(ρ : ℂ) ^ 2 - conj w * ζ‖ ^ 2 - (ρ * ‖ζ - w‖) ^ 2 =
      (ρ ^ 2 - ‖ζ‖ ^ 2) * (ρ ^ 2 - ‖w‖ ^ 2) := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    have h1 : (ρ : ℂ) ^ 2 = ((ρ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : ‖ζ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζ 2
  have h3 : ‖w‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  constructor
  · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    have : 0 ≤ (ρ ^ 2 - ‖ζ‖ ^ 2) * (ρ ^ 2 - ‖w‖ ^ 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  · intro h
    rw [h, sub_self, zero_mul] at key
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by linarith)

/-- The denominator of the Blaschke factor of the disc `|v - v₀| < ρ` with the zero `w`, divided by `ρ`. -/
noncomputable def bfac (v₀ ρ : ℝ) (v w : ℂ) : ℂ :=
  ((ρ : ℂ) ^ 2 - conj (w - (v₀ : ℂ)) * (v - (v₀ : ℂ))) / ρ

lemma le_bfac {v₀ ρ : ℝ} (hρ : 0 < ρ) {v w : ℂ} (hv : ‖v - (v₀ : ℂ)‖ ≤ ρ) (hw : ‖w - (v₀ : ℂ)‖ ≤ ρ) :
    ‖v - w‖ ≤ ‖bfac v₀ ρ v w‖ ∧ (‖v - (v₀ : ℂ)‖ = ρ → ‖bfac v₀ ρ v w‖ = ‖v - w‖) := by
  obtain ⟨h1, h2⟩ := blaschke_ineq hv hw
  rw [sub_sub_sub_cancel_right] at h1 h2
  rw [bfac, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  refine ⟨by rwa [le_div_iff₀ hρ, mul_comm], fun h => ?_⟩
  rw [h2 h, mul_div_cancel_left₀ _ hρ.ne']

lemma bfac_ne_zero {v₀ ρ : ℝ} (hρ : 0 < ρ) {v w : ℂ} (hv : ‖v - (v₀ : ℂ)‖ < ρ)
    (hw : ‖w - (v₀ : ℂ)‖ < ρ) : bfac v₀ ρ v w ≠ 0 := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  refine div_ne_zero (fun h => ?_) hρc
  have h3 : ‖conj (w - (v₀ : ℂ)) * (v - (v₀ : ℂ))‖ < ρ ^ 2 := by
    rw [norm_mul, RCLike.norm_conj, sq]
    exact mul_lt_mul'' hw hv (norm_nonneg _) (norm_nonneg _)
  rw [← sub_eq_zero.1 h, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at h3
  exact lt_irrefl _ h3

/-- In the inner disc the modulus of the Blaschke factor is at least `1/12`: the zeros have `Re w < v₀ / 4`. -/
lemma bfac_le {v₀ : ℝ} (hv₀ : 0 < v₀) {v w : ℂ} (hv : ‖v - (v₀ : ℂ)‖ ≤ v₀ / 2)
    (hw : ‖w - (v₀ : ℂ)‖ ≤ 5 / 2 * v₀) (hw' : w.re ≤ v₀ / 4) :
    ‖bfac v₀ (5 / 2 * v₀) v w‖ ≤ 12 * ‖v - w‖ := by
  have hρ : 0 < 5 / 2 * v₀ := by positivity
  have hvre : v₀ / 2 ≤ v.re := by
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm (v - v₀)).trans hv)).1
    rw [Complex.sub_re, Complex.ofReal_re] at h1; linarith
  have h3 : v₀ / 4 ≤ ‖v - w‖ := by
    have h4 := Complex.re_le_norm (v - w)
    rw [Complex.sub_re] at h4
    linarith
  rw [bfac, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_le_iff₀ hρ]
  calc ‖((5 / 2 * v₀ : ℝ) : ℂ) ^ 2 - conj (w - (v₀ : ℂ)) * (v - (v₀ : ℂ))‖
      ≤ ‖((5 / 2 * v₀ : ℝ) : ℂ) ^ 2‖ + ‖conj (w - (v₀ : ℂ)) * (v - (v₀ : ℂ))‖ := norm_sub_le _ _
    _ ≤ (5 / 2 * v₀) ^ 2 + 5 / 2 * v₀ * (v₀ / 2) := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, norm_mul, RCLike.norm_conj]
        gcongr
    _ = 12 * (v₀ / 4) * (5 / 2 * v₀) := by ring
    _ ≤ 12 * ‖v - w‖ * (5 / 2 * v₀) := by gcongr

lemma differentiable_bfac (v₀ ρ : ℝ) (w : ℂ) : Differentiable ℂ fun v => bfac v₀ ρ v w := by
  unfold bfac; fun_prop

/-- The function `f` has **more than `N` zeros in `U`**, counted with multiplicity: for a family `s` of more than `N` points of `U`, not
necessarily different, the product of the factors `v - w`, `w ∈ s`, divides `f` in the open set `W`, with an analytic quotient. -/
def ManyZeros (f : ℂ → ℂ) (W U : Set ℂ) (N : ℝ) : Prop :=
  ∃ s : Multiset ℂ, N < s.card ∧ (∀ w ∈ s, w ∈ U) ∧
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E W ∧ ∀ v ∈ W, f v = E v * (s.map fun w => v - w).prod

lemma differentiable_prod_bfac (v₀ ρ : ℝ) (s : Multiset ℂ) : Differentiable ℂ fun v : ℂ => (s.map (bfac v₀ ρ v)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (differentiable_bfac v₀ ρ w).mul ih

/-- **Dividing out the zeros.** If `Q = E ∏ (v - w)` with an analytic function `E` without zeros in the disc of radius `ρ = 5/2 v₀`, then
`E ∏ b_w`, where `b_w` is the denominator of the Blaschke factor, is bounded by the same constant as `Q`, has no zeros in the disc, and near
`v₀` it is at least `|Q|` and at most `12^n |Q|`, where `n` is the number of zeros. -/
lemma divide_zeros {v₀ M : ℝ} (hv₀ : 0 < v₀) {W : Set ℂ} (hD : closedBall (v₀ : ℂ) (5 / 2 * v₀) ⊆ W) {Q E : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E W) {s : Multiset ℂ} (hQE : ∀ v ∈ W, Q v = E v * (s.map fun w => v - w).prod)
    (hEne : ∀ v ∈ ball (v₀ : ℂ) (5 / 2 * v₀), E v ≠ 0)
    (hs : ∀ w ∈ s, w ∈ ball (v₀ : ℂ) (5 / 2 * v₀) ∧ w.re ≤ v₀ / 4)
    (hU : ∀ v ∈ closedBall (v₀ : ℂ) (5 / 2 * v₀), ‖Q v‖ ≤ M) :
    DifferentiableOn ℂ (fun v => E v * (s.map (bfac v₀ (5 / 2 * v₀) v)).prod) W ∧
    (∀ v ∈ ball (v₀ : ℂ) (5 / 2 * v₀), E v * (s.map (bfac v₀ (5 / 2 * v₀) v)).prod ≠ 0) ∧
    (∀ v ∈ closedBall (v₀ : ℂ) (5 / 2 * v₀), ‖E v * (s.map (bfac v₀ (5 / 2 * v₀) v)).prod‖ ≤ M) ∧
    ∀ v ∈ closedBall (v₀ : ℂ) (v₀ / 2), ‖Q v‖ ≤ ‖E v * (s.map (bfac v₀ (5 / 2 * v₀) v)).prod‖ ∧
      ‖E v * (s.map (bfac v₀ (5 / 2 * v₀) v)).prod‖ ≤ 12 ^ s.card * ‖Q v‖ := by
  set ρ : ℝ := 5 / 2 * v₀ with hρ
  have hρ0 : 0 < ρ := by positivity
  set H : ℂ → ℂ := fun v => E v * (s.map (bfac v₀ ρ v)).prod with hH
  have hHd : DifferentiableOn ℂ H W := hE.mul (differentiable_prod_bfac v₀ ρ s).differentiableOn
  have hsρ : ∀ w ∈ s, ‖w - (v₀ : ℂ)‖ < ρ := fun w hw => by rw [← dist_eq_norm]; exact (hs w hw).1
  have hinner : closedBall (v₀ : ℂ) (v₀ / 2) ⊆ closedBall (v₀ : ℂ) ρ := closedBall_subset_closedBall (by rw [hρ]; linarith)
  refine ⟨hHd, fun v hv => ?_, ?_, fun v hv => ⟨?_, ?_⟩⟩
  · -- no zeros
    refine mul_ne_zero (hEne v hv) ?_
    rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    rintro ⟨w, hw, h1⟩
    exact bfac_ne_zero hρ0 (by rw [← dist_eq_norm]; exact hv) (hsρ w hw) h1
  · -- on the circle the moduli agree, and the maximum principle applies
    have hsphere : ∀ v ∈ sphere (v₀ : ℂ) ρ, ‖H v‖ = ‖Q v‖ := by
      intro v hv
      have hv' : ‖v - (v₀ : ℂ)‖ = ρ := by rw [← dist_eq_norm]; exact hv
      have h1 : ∀ s' : Multiset ℂ, s' ≤ s →
          ‖(s'.map (bfac v₀ ρ v)).prod‖ = ‖(s'.map fun w => v - w).prod‖ := by
        intro s'
        induction s' using Multiset.induction_on with
        | empty => intro _; simp
        | cons w s' ih =>
          intro hs'
          simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
          have hw : w ∈ s := Multiset.mem_of_le hs' (Multiset.mem_cons_self w s')
          rw [ih ((Multiset.le_cons_self s' w).trans hs'), (le_bfac hρ0 hv'.le (hsρ w hw).le).2 hv']
      rw [hQE v (hD (sphere_subset_closedBall hv)), hH]
      simp only [norm_mul]
      rw [h1 s le_rfl]
    intro v hv
    have hcl : DiffContOnCl ℂ H (ball (v₀ : ℂ) ρ) := (hHd.mono (closure_ball_subset_closedBall.trans hD)).diffContOnCl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (v₀ : ℂ) ρ) isBounded_ball hcl (fun z hz => ?_)
      (by rwa [closure_ball _ hρ0.ne'])
    rw [frontier_ball _ hρ0.ne'] at hz
    rw [hsphere z hz]
    exact hU z (sphere_subset_closedBall hz)
  · have hvD := hinner hv
    have hv' : ‖v - (v₀ : ℂ)‖ ≤ ρ := by rw [← dist_eq_norm]; exact hvD
    have h1 : ∀ s' : Multiset ℂ, s' ≤ s →
        ‖(s'.map fun w => v - w).prod‖ ≤ ‖(s'.map (bfac v₀ ρ v)).prod‖ := by
      intro s'
      induction s' using Multiset.induction_on with
      | empty => intro _; simp
      | cons w s' ih =>
        intro hs'
        simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
        have hw : w ∈ s := Multiset.mem_of_le hs' (Multiset.mem_cons_self w s')
        exact mul_le_mul (le_bfac hρ0 hv' (hsρ w hw).le).1
          (ih ((Multiset.le_cons_self s' w).trans hs')) (norm_nonneg _) (norm_nonneg _)
    rw [hQE v (hD hvD)]
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left (h1 s le_rfl) (norm_nonneg _)
  · have hvD := hinner hv
    have hvn : ‖v - (v₀ : ℂ)‖ ≤ v₀ / 2 := by rw [← dist_eq_norm]; exact hv
    have h1 : ∀ s' : Multiset ℂ, s' ≤ s →
        ‖(s'.map (bfac v₀ ρ v)).prod‖ ≤ 12 ^ s'.card * ‖(s'.map fun w => v - w).prod‖ := by
      intro s'
      induction s' using Multiset.induction_on with
      | empty => intro _; simp
      | cons w s' ih =>
        intro hs'
        simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
        have hw : w ∈ s := Multiset.mem_of_le hs' (Multiset.mem_cons_self w s')
        have h2 : ‖bfac v₀ ρ v w‖ ≤ 12 * ‖v - w‖ := bfac_le hv₀ hvn (hsρ w hw).le (hs w hw).2
        calc ‖bfac v₀ ρ v w‖ * ‖(s'.map (bfac v₀ ρ v)).prod‖
            ≤ (12 * ‖v - w‖) * (12 ^ s'.card * ‖(s'.map fun w => v - w).prod‖) :=
              mul_le_mul h2 (ih ((Multiset.le_cons_self s' w).trans hs')) (norm_nonneg _) (by positivity)
          _ = 12 ^ s'.card * 12 * (‖v - w‖ * ‖(s'.map fun w => v - w).prod‖) := by ring
    rw [hQE v (hD hvD)]
    simp only [norm_mul]
    calc ‖E v‖ * ‖(s.map (bfac v₀ ρ v)).prod‖ ≤
          ‖E v‖ * (12 ^ s.card * ‖(s.map fun w => v - w).prod‖) :=
          mul_le_mul_of_nonneg_left (h1 s le_rfl) (norm_nonneg _)
      _ = 12 ^ s.card * (‖E v‖ * ‖(s.map fun w => v - w).prod‖) := by ring

/-- `ln 12 < 3`. -/
lemma log_twelve_lt : Real.log 12 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2.5 : ℝ) < Real.exp 1 := by
    have h3 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
    have h4 : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / i.factorial = 8 / 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    rw [h4] at h3; linarith
  have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (12 : ℝ) < 2.5 ^ 3 := by norm_num
    _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)

/-- **The largest family of zeros.** A function `Q`, analytic in the open set `W`, is a product `E ∏ (v - w)` over a family of points of `U`,
such that `E` has no zeros in `U`, unless it has families of zeros with more than any given number of elements. -/
lemma exists_max_zeros {W U : Set ℂ} (hW : IsOpen W) (hUW : U ⊆ W) {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q W) {N : ℝ}
    (hN : ¬ ManyZeros Q W U N) : ∃ s : Multiset ℂ, (s.card : ℝ) ≤ N ∧ (∀ w ∈ s, w ∈ U) ∧
      ∃ E : ℂ → ℂ, DifferentiableOn ℂ E W ∧ (∀ v ∈ W, Q v = E v * (s.map fun w => v - w).prod) ∧ ∀ v ∈ U, E v ≠ 0 := by
  classical
  -- the possible numbers of elements
  set A : Set ℕ := {n | ∃ s : Multiset ℂ, s.card = n ∧ (∀ w ∈ s, w ∈ U) ∧
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E W ∧ ∀ v ∈ W, Q v = E v * (s.map fun w => v - w).prod} with hA
  have h0 : 0 ∈ A := ⟨0, rfl, fun w hw => absurd hw (Multiset.notMem_zero w), Q, hQ, fun v _ => by simp⟩
  have hbd : ∀ n ∈ A, (n : ℝ) ≤ N := by
    rintro n ⟨s, hs, h1, h2⟩
    by_contra hcon
    exact hN ⟨s, by rw [hs]; exact not_le.1 hcon, h1, h2⟩
  have hbdd : BddAbove A := ⟨⌊N⌋₊, fun n hn => Nat.le_floor (hbd n hn)⟩
  obtain ⟨s, hs, hsU, E, hE, hQE⟩ := Nat.sSup_mem ⟨0, h0⟩ hbdd
  refine ⟨s, by rw [hs]; exact hbd _ (Nat.sSup_mem ⟨0, h0⟩ hbdd), hsU, E, hE, hQE, fun w hw h1 => ?_⟩
  -- otherwise a further factor could be taken out
  have h2 : sSup A + 1 ∈ A := by
    refine ⟨w ::ₘ s, by rw [Multiset.card_cons, hs], fun v hv => ?_, dslope E w, ?_, fun v hv => ?_⟩
    · rcases Multiset.mem_cons.1 hv with rfl | hv
      · exact hw
      · exact hsU v hv
    · exact (Complex.differentiableOn_dslope (hW.mem_nhds (hUW hw))).2 hE
    · have h3 := sub_smul_dslope E w v
      rw [h1, sub_zero, smul_eq_mul] at h3
      rw [hQE v hv, Multiset.map_cons, Multiset.prod_cons, ← h3]; ring
  exact absurd (le_csSup hbdd h2) (by omega)

/-- **Zeros near a singular point, with an explicit constant.** Let `g` be analytic in the disc `|v - v₀| < v₀`, and let the coefficient `a_j`
of its Taylor series at `v₀`, `j ≥ 1`, satisfy `|a_j| v₀^j ≥ 4 (A + 1 + |g(v₀)|) 2^(-j)`. Put `ε = min (1/3) (|a_j| (v₀/2)^j / 25)`. Let `Q` be
analytic in a neighbourhood `W` of the disc `|v - v₀| ≤ 5/2 v₀` and `Ω > 0`. If `|Q| ≤ e^(A Ω)` in this disc, `Q ≠ 0` in it for
`Re v ≥ v₀/4`, and `|Ω⁻¹ ln |Q| + Re g| ≤ 2 ε` for `|v - v₀| ≤ v₀/2`, then `Q` has more than `ε Ω / 3` zeros in the disc. -/
theorem many_zeros_of_index {g : ℂ → ℂ} {v₀ A : ℝ} (hv₀ : 0 < v₀) (hA : 0 ≤ A) (hg : DifferentiableOn ℂ g (ball (v₀ : ℂ) v₀)) {j : ℕ}
    (hj : j ≠ 0) (hindex : 4 * (A + 1 + ‖g v₀‖) * (1 / 2) ^ j ≤ ‖iteratedDeriv j g (v₀ : ℂ)‖ / j.factorial * v₀ ^ j) {ε : ℝ}
    (hε : ε = min (1 / 3) (‖iteratedDeriv j g (v₀ : ℂ)‖ / j.factorial / 25 * (v₀ / 2) ^ j)) {Ω : ℝ} (hΩ : 0 < Ω) {W : Set ℂ}
    (hW : IsOpen W) (hD : closedBall (v₀ : ℂ) (5 / 2 * v₀) ⊆ W) {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q W)
    (hU : ∀ v ∈ closedBall (v₀ : ℂ) (5 / 2 * v₀), ‖Q v‖ ≤ Real.exp (A * Ω))
    (hne : ∀ v ∈ closedBall (v₀ : ℂ) (5 / 2 * v₀), v₀ / 4 ≤ v.re → Q v ≠ 0)
    (hL : ∀ v ∈ closedBall (v₀ : ℂ) (v₀ / 2), |Real.log ‖Q v‖ / Ω + (g v).re| ≤ 2 * ε) :
    ManyZeros Q W (ball (v₀ : ℂ) (5 / 2 * v₀)) (ε / 3 * Ω) := by
  set ρ : ℝ := 5 / 2 * v₀ with hρ
  have hρ0 : 0 < ρ := by positivity
  set a : ℝ := ‖iteratedDeriv j g (v₀ : ℂ)‖ / j.factorial with ha
  have hB : 0 < A + 1 + ‖g v₀‖ := by positivity
  have hav : 0 < a * v₀ ^ j := lt_of_lt_of_le (by positivity) hindex
  have ha0 : 0 < a := pos_of_mul_pos_left hav (by positivity)
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 3 := by rw [hε]; exact min_le_left _ _
  have hε2 : ε ≤ a / 25 * (v₀ / 2) ^ j := by rw [hε]; exact min_le_right _ _
  by_contra hcon
  obtain ⟨s, hsN, hsU, E, hE, hQE, hEne⟩ := exists_max_zeros hW (ball_subset_closedBall.trans hD) hQ hcon
  -- the zeros have `Re w < v₀ / 4`
  have hs : ∀ w ∈ s, w ∈ ball (v₀ : ℂ) ρ ∧ w.re ≤ v₀ / 4 := fun w hw => by
    refine ⟨hsU w hw, not_lt.1 fun h1 => hne w (ball_subset_closedBall (hsU w hw)) h1.le ?_⟩
    rw [hQE w (hD (ball_subset_closedBall (hsU w hw)))]
    refine mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨w, hw, sub_self w⟩))
  obtain ⟨hHd, hHne, hHle, hHQ⟩ := divide_zeros hv₀ hD hE hQE hEne hs hU
  set H : ℂ → ℂ := fun v => E v * (s.map (bfac v₀ ρ v)).prod with hH
  -- the logarithm of `H` per volume
  obtain ⟨Λ, hΛd, hΛ⟩ := exists_log_on_ball hρ0 (hHd.mono (ball_subset_closedBall.trans hD)) hHne
  set Φ : ℂ → ℂ := fun v => Λ v / Ω with hΦ
  have hΦd : DifferentiableOn ℂ Φ (ball (v₀ : ℂ) ρ) := hΛd.div_const _
  have hΦre : ∀ v ∈ ball (v₀ : ℂ) ρ, (Φ v).re = Real.log ‖H v‖ / Ω := fun v hv => by
    rw [hΦ]
    simp only [Complex.div_ofReal_re]
    rw [← hΛ v hv, Complex.norm_exp, Real.log_exp]
  have hΦA : ∀ v ∈ ball (v₀ : ℂ) ρ, (Φ v).re ≤ A := fun v hv => by
    rw [hΦre v hv, div_le_iff₀ hΩ]
    have h1 := Real.log_le_log (norm_pos_iff.2 (hHne v hv)) (hHle v (ball_subset_closedBall hv))
    rwa [Real.log_exp] at h1
  -- `|Re Φ + Re g| ≤ 3 ε` near `v₀`
  have hinner : ∀ v ∈ closedBall (v₀ : ℂ) (v₀ / 2), v ∈ ball (v₀ : ℂ) ρ := fun v hv =>
    mem_ball.2 ((mem_closedBall.1 hv).trans_lt (by rw [hρ]; linarith))
  have hclose : ∀ v ∈ closedBall (v₀ : ℂ) (v₀ / 2), |(Φ v).re + (g v).re| ≤ 3 * ε := by
    intro v hv
    have hvb := hinner v hv
    have hHpos : 0 < ‖H v‖ := norm_pos_iff.2 (hHne v hvb)
    obtain ⟨h5, h6⟩ := hHQ v hv
    have hQpos : 0 < ‖Q v‖ := by
      by_contra h
      have h1 : ‖Q v‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
      rw [h1, mul_zero] at h6
      exact absurd (hHpos.trans_le h6) (lt_irrefl _)
    have h1 := Real.log_le_log hQpos h5
    have h2 := Real.log_le_log hHpos h6
    rw [Real.log_mul (by positivity) hQpos.ne', Real.log_pow] at h2
    have h3 := abs_le.1 (hL v hv)
    have h4 : (s.card : ℝ) * Real.log 12 ≤ ε * Ω := by
      calc (s.card : ℝ) * Real.log 12 ≤ (ε / 3 * Ω) * 3 :=
            mul_le_mul hsN log_twelve_lt.le (Real.log_nonneg (by norm_num)) (by positivity)
        _ = ε * Ω := by ring
    have h7 : Real.log ‖Q v‖ / Ω ≤ Real.log ‖H v‖ / Ω := by gcongr
    have h8 : Real.log ‖H v‖ / Ω ≤ Real.log ‖Q v‖ / Ω + ε := by
      rw [div_le_iff₀ hΩ, add_mul, div_mul_cancel₀ _ hΩ.ne']
      linarith
    rw [hΦre v hvb, abs_le]
    constructor <;> linarith [h3.1, h3.2]
  -- Carathéodory's inequality for `Φ + g` in the inner disc and for `Φ` in the disc of radius `2 v₀`
  have hc : (v₀ : ℂ) ∈ closedBall (v₀ : ℂ) (v₀ / 2) := mem_closedBall_self (by positivity)
  have hcb : (v₀ : ℂ) ∈ ball (v₀ : ℂ) ρ := mem_ball_self hρ0
  have hc0 := abs_le.1 (hclose _ hc)
  have hsub : ball (v₀ : ℂ) (v₀ / 2) ⊆ ball (v₀ : ℂ) v₀ := ball_subset_ball (by linarith)
  have hsub' : ball (v₀ : ℂ) (v₀ / 2) ⊆ ball (v₀ : ℂ) ρ := ball_subset_ball (by rw [hρ]; linarith)
  have hsub2 : ball (v₀ : ℂ) (2 * v₀) ⊆ ball (v₀ : ℂ) ρ := ball_subset_ball (by rw [hρ]; linarith)
  have hb2 := caratheodory (f := fun v => Φ v + g v) (α := 3 * ε) (half_pos hv₀) ((hΦd.mono hsub').add (hg.mono hsub))
    (fun z hz => by rw [Complex.add_re]; exact (abs_le.1 (hclose z (ball_subset_closedBall hz))).2) hj
  have hb1 := caratheodory (f := Φ) (α := A) (r := 2 * v₀) (by positivity) (hΦd.mono hsub2) (fun z hz => hΦA z (hsub2 hz)) hj
  rw [Complex.add_re] at hb2
  have hsplit : iteratedDeriv j g (v₀ : ℂ) =
      iteratedDeriv j (fun v => Φ v + g v) (v₀ : ℂ) - iteratedDeriv j Φ (v₀ : ℂ) := by
    have h1 : ContDiffAt ℂ j Φ (v₀ : ℂ) := ((hΦd.analyticOnNhd isOpen_ball) _ hcb).contDiffAt
    have h2 : ContDiffAt ℂ j g (v₀ : ℂ) := ((hg.analyticOnNhd isOpen_ball) _ (mem_ball_self hv₀)).contDiffAt
    rw [iteratedDeriv_fun_add h1 h2, add_sub_cancel_left]
  set a₁ : ℝ := ‖iteratedDeriv j (fun v => Φ v + g v) (v₀ : ℂ)‖ / j.factorial with ha₁
  set a₂ : ℝ := ‖iteratedDeriv j Φ (v₀ : ℂ)‖ / j.factorial with ha₂
  have hfact : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have h12 : a ≤ a₁ + a₂ := by
    rw [ha, ha₁, ha₂, ← add_div, hsplit]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) hfact.le
  -- the first term
  have hv₀j : 0 < v₀ ^ j := pow_pos hv₀ j
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hh2 : ((1 : ℝ) / 2) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
  have e1 : a₁ * v₀ ^ j ≤ 12 / 25 * (a * v₀ ^ j) := by
    have h1 : a₁ * (v₀ / 2) ^ j ≤ 12 * (a / 25 * (v₀ / 2) ^ j) := by linarith [hc0.1]
    have h2 : (v₀ / 2) ^ j = v₀ ^ j * (1 / 2) ^ j := by rw [← mul_pow]; congr 1; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 h2j.le
    calc a₁ * v₀ ^ j = a₁ * (v₀ ^ j * (1 / 2) ^ j) * 2 ^ j := by linear_combination (-(a₁ * v₀ ^ j)) * hh2
      _ ≤ 12 * (a / 25 * (v₀ ^ j * (1 / 2) ^ j)) * 2 ^ j := h3
      _ = 12 / 25 * (a * v₀ ^ j) := by linear_combination (12 / 25 * (a * v₀ ^ j)) * hh2
  -- the second term
  have e2 : a₂ * v₀ ^ j ≤ 1 / 2 * (a * v₀ ^ j) := by
    have h1 : -(g v₀).re ≤ ‖g v₀‖ := by
      have := (abs_le.1 (Complex.abs_re_le_norm (g v₀))).1; linarith
    have h1' : (g v₀).re ≤ ‖g v₀‖ := Complex.re_le_norm _
    have h2 : a₂ * (2 * v₀) ^ j ≤ 2 * (A + 1 + ‖g v₀‖) := by linarith [hc0.1]
    rw [mul_pow] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ (1 / 2) ^ j by positivity)
    calc a₂ * v₀ ^ j = a₂ * (2 ^ j * v₀ ^ j) * (1 / 2) ^ j := by linear_combination (-(a₂ * v₀ ^ j)) * hh2
      _ ≤ 2 * (A + 1 + ‖g v₀‖) * (1 / 2) ^ j := h3
      _ = 1 / 2 * (4 * (A + 1 + ‖g v₀‖) * (1 / 2) ^ j) := by ring
      _ ≤ 1 / 2 * (a * v₀ ^ j) := by gcongr
  have e3 : a * v₀ ^ j ≤ a₁ * v₀ ^ j + a₂ * v₀ ^ j := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right h12 hv₀j.le
  linarith

/-- **The index.** If `g` is analytic for `Re v > 0` and `v = 0` is a singular point, the Taylor series of `g` at `v₀` has the radius of
convergence `v₀`. Hence for every `B` there is an index `j ≥ 1` with `|a_j| v₀^j ≥ B 2^(-j)`. -/
lemma exists_index {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {v | 0 < v.re}) (hs : SingularPoint g {v | 0 < v.re} 0) {v₀ : ℝ}
    (hv₀ : 0 < v₀) (B : ℝ) : ∃ j : ℕ, j ≠ 0 ∧ B * (1 / 2) ^ j ≤ ‖iteratedDeriv j g (v₀ : ℂ)‖ / j.factorial * v₀ ^ j := by
  have hsub : ball (v₀ : ℂ) v₀ ⊆ {v : ℂ | 0 < v.re} := fun v hv => by
    have h1 : ‖v - (v₀ : ℂ)‖ < v₀ := by rw [← dist_eq_norm]; exact hv
    have h2 := (abs_lt.1 ((Complex.abs_re_le_norm (v - v₀)).trans_lt h1)).1
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    show 0 < v.re
    linarith
  by_contra hcon
  push Not at hcon
  set a : ℕ → ℂ := fun j => iteratedDeriv j g (v₀ : ℂ) / j.factorial with ha
  have hanorm : ∀ j, ‖a j‖ = ‖iteratedDeriv j g (v₀ : ℂ)‖ / j.factorial := fun j => by
    rw [ha, norm_div, Complex.norm_natCast]
  -- otherwise the series converges in a larger disc
  set r : ℝ := 3 / 2 * v₀ with hr
  have hr0 : 0 < r := by positivity
  have hsum : Summable fun j => ‖a j‖ * r ^ j := by
    refine summable_of_isBigO_nat (g := fun j : ℕ => (3 / 4 : ℝ) ^ j)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    refine Asymptotics.IsBigO.of_bound |B| ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    have h1 := (hcon j hj.ne').le
    rw [← hanorm] at h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ‖a j‖ * r ^ j by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ (3 / 4) ^ j by positivity), hr, mul_pow]
    calc ‖a j‖ * ((3 / 2) ^ j * v₀ ^ j) = (3 / 2) ^ j * (‖a j‖ * v₀ ^ j) := by ring
      _ ≤ (3 / 2) ^ j * (|B| * (1 / 2) ^ j) := by
          have h2 : B * (1 / 2 : ℝ) ^ j ≤ |B| * (1 / 2) ^ j := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
          exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = |B| * (3 / 4) ^ j := by
          have h3 : (3 / 4 : ℝ) ^ j = (3 / 2) ^ j * (1 / 2) ^ j := by rw [← mul_pow]; norm_num
          rw [h3]; ring
  set q : ℂ → ℂ := fun w => ∑' j, a j * w ^ j with hq
  have hqs : ∀ w, ‖w‖ < r → HasSum (fun j => a j * w ^ j) (q w) := by
    intro w hw
    refine Summable.hasSum (Summable.of_norm_bounded hsum fun j => ?_)
    rw [norm_mul, norm_pow]
    gcongr
  have hqa : AnalyticOnNhd ℂ q (ball 0 r) := by
    have h := (hasFPowerSeriesOnBall_of_series hr0 hsum hqs).analyticOnNhd
    rwa [eball_ofReal] at h
  -- it agrees with `g` in the original disc
  have hqg : ∀ v ∈ ball (v₀ : ℂ) v₀, q (v - v₀) = g v := by
    intro v hv
    have h1 := Complex.hasSum_taylorSeries_on_ball (hg.mono hsub) hv
    have h2 : ‖v - (v₀ : ℂ)‖ < r := by
      rw [← dist_eq_norm]; exact (mem_ball.1 hv).trans (by rw [hr]; linarith)
    refine (hqs _ h2).unique (h1.congr_fun fun j => ?_)
    rw [ha, smul_eq_mul, smul_eq_mul]; ring
  -- a continuation to a neighbourhood of `v = 0`
  refine hs ⟨fun v => q (v - v₀), ?_, ?_⟩
  · have h1 : (0 : ℂ) - v₀ ∈ ball (0 : ℂ) r := by
      rw [zero_sub, mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv₀, hr]
      linarith
    exact AnalyticAt.comp (g := q) (f := fun v : ℂ => v - v₀) (hqa _ h1) (analyticAt_id.sub analyticAt_const)
  · have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[{v : ℂ | 0 < v.re}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [Complex.ofReal_zero] at this
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show 0 < (t : ℂ).re
        rw [Complex.ofReal_re]; exact ht
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hv₀] with t ht
    have h1 : (t : ℂ) ∈ ball (v₀ : ℂ) v₀ := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    filter_upwards [isOpen_ball.mem_nhds h1] with v hv
    exact (hqg v hv).symm

/-- **Zeros near a singular point.** Let `g` be analytic for `Re v > 0`, let `v = 0` be a singular point, and let `v₀ > 0` and `A ≥ 0`. There is
a number `ε` with `0 < ε ≤ 1/3`, which depends only on `g`, `v₀` and `A`, with the following property. Let `Q` be analytic in a
neighbourhood `W` of the disc `|v - v₀| ≤ 5/2 v₀`, and let `Ω > 0`. If

* `|Q| ≤ e^(A Ω)` in this disc,
* `Q ≠ 0` in this disc for `Re v ≥ v₀/4`,
* `|Ω⁻¹ ln |Q| + Re g| ≤ 2 ε` for `|v - v₀| ≤ v₀/2`,

then `Q` has more than `ε Ω / 3` zeros with `|v - v₀| < 5/2 v₀`, counted with multiplicity. -/
theorem many_zeros {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {v | 0 < v.re}) (hs : SingularPoint g {v | 0 < v.re} 0) {v₀ A : ℝ}
    (hv₀ : 0 < v₀) (hA : 0 ≤ A) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 3 ∧ ∀ Ω : ℝ, 0 < Ω → ∀ W : Set ℂ, IsOpen W →
      closedBall (v₀ : ℂ) (5 / 2 * v₀) ⊆ W → ∀ Q : ℂ → ℂ, DifferentiableOn ℂ Q W →
      (∀ v ∈ closedBall (v₀ : ℂ) (5 / 2 * v₀), ‖Q v‖ ≤ Real.exp (A * Ω)) →
      (∀ v ∈ closedBall (v₀ : ℂ) (5 / 2 * v₀), v₀ / 4 ≤ v.re → Q v ≠ 0) →
      (∀ v ∈ closedBall (v₀ : ℂ) (v₀ / 2), |Real.log ‖Q v‖ / Ω + (g v).re| ≤ 2 * ε) →
      ManyZeros Q W (ball (v₀ : ℂ) (5 / 2 * v₀)) (ε / 3 * Ω) := by
  obtain ⟨j, hj, hindex⟩ := exists_index hg hs hv₀ (4 * (A + 1 + ‖g v₀‖))
  have hsub : ball (v₀ : ℂ) v₀ ⊆ {v : ℂ | 0 < v.re} := fun v hv => by
    have h1 : ‖v - (v₀ : ℂ)‖ < v₀ := by rw [← dist_eq_norm]; exact hv
    have h2 := (abs_lt.1 ((Complex.abs_re_le_norm (v - v₀)).trans_lt h1)).1
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    show 0 < v.re
    linarith
  have hav : 0 < ‖iteratedDeriv j g (v₀ : ℂ)‖ / j.factorial * v₀ ^ j := lt_of_lt_of_le (by positivity) hindex
  have ha0 : 0 < ‖iteratedDeriv j g (v₀ : ℂ)‖ / j.factorial := pos_of_mul_pos_left hav (by positivity)
  refine ⟨min (1 / 3) (‖iteratedDeriv j g (v₀ : ℂ)‖ / j.factorial / 25 * (v₀ / 2) ^ j), lt_min (by norm_num) (by positivity),
    min_le_left _ _, fun Ω hΩ W hW hD Q hQ hU hne hL => ?_⟩
  exact many_zeros_of_index hv₀ hA (hg.mono hsub) hj hindex rfl hΩ hW hD hQ hU hne hL

end Zeros

/-- **A singular point in another coordinate.** Let `F(h) = c p(φ(h))` with a constant `c ≠ 0`, and let `ψ` be an analytic local
inverse of `φ` at `y₁ = φ(h₁)`. If `p` has no analytic continuation to a neighbourhood of `y₁`, then `F` has
none to a neighbourhood of `h₁`. -/
lemma SingularPoint.transport {p F φ ψ : ℂ → ℂ} {U W : Set ℂ} {y₁ h₁ : ℂ} (hs : SingularPoint p U y₁)
    (hφ : Tendsto φ (𝓝[W] h₁) (𝓝[U] y₁)) (hψ : AnalyticAt ℂ ψ y₁) (hψy : ψ y₁ = h₁)
    (h1 : ∀ᶠ h in 𝓝 h₁, ψ (φ h) = h) (h2 : ∀ᶠ y in 𝓝 y₁, φ (ψ y) = y) {c : ℂ} (hc : c ≠ 0) (hF : ∀ h, F h = c * p (φ h)) :
    SingularPoint F W h₁ := by
  rintro ⟨q, hq, hfreq⟩
  refine hs ⟨fun y => c⁻¹ * q (ψ y), analyticAt_const.mul (AnalyticAt.comp_of_eq hq hψ hψy), ?_⟩
  have hφ' : Tendsto φ (𝓝[W] h₁) (𝓝 y₁) := hφ.mono_right nhdsWithin_le_nhds
  have e1 : ∀ᶠ h in 𝓝[W] h₁, ψ (φ h) = h := h1.filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ h in 𝓝[W] h₁, ∀ᶠ y in 𝓝 (φ h), φ (ψ y) = y := hφ'.eventually h2.eventually_nhds
  have e3 : ∀ᶠ h in 𝓝[W] h₁, AnalyticAt ℂ ψ (φ h) := hφ'.eventually hψ.eventually_analyticAt
  refine hφ.frequently ((hfreq.and_eventually (e1.and (e2.and e3))).mono ?_)
  rintro h ⟨h3, h4, h5, h6⟩
  have h7 : Tendsto ψ (𝓝 (φ h)) (𝓝 h) := by
    have := h6.continuousAt.tendsto; rwa [h4] at this
  filter_upwards [h7.eventually h3, h5] with y hy hy'
  rw [← hy, hF, hy', inv_mul_cancel_left₀ hc]

/-! ### The local coordinate at a singular point -/

lemma mem_ball_local_exp {R : ℝ} (hR : 0 < R) {v : ℂ} (hv : 0 < v.re) : (R : ℂ) * Complex.exp (-v) ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp, Complex.neg_re]
  have h2 : Real.exp (-v.re) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  nlinarith

/-- A function `p` that is analytic for `|z| < R`, as a function of the local coordinate `v`, `z = R e^(-v)`. -/
lemma differentiableOn_local_exp {p : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hp : DifferentiableOn ℂ p (ball 0 R)) :
    DifferentiableOn ℂ (fun v => p ((R : ℂ) * Complex.exp (-v))) {v | 0 < v.re} := by
  have h1 : DifferentiableOn ℂ (fun v : ℂ => (R : ℂ) * Complex.exp (-v)) {v | 0 < v.re} := by fun_prop
  exact hp.comp h1 fun v hv => mem_ball_local_exp hR hv

/-- **A singular point in the local coordinate**: if `z = R` is a singular point of `p`, given for `|z| < R`, then `v = 0` is a singular point of
`p(R e^(-v))`, given for `Re v > 0`. -/
lemma SingularPoint.local_exp {p : ℂ → ℂ} {R : ℝ} (hs : SingularPoint p (ball 0 R) (R : ℂ)) (hR : 0 < R) :
    SingularPoint (fun v => p ((R : ℂ) * Complex.exp (-v))) {v | 0 < v.re} 0 := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine hs.transport (φ := fun v => (R : ℂ) * Complex.exp (-v)) (ψ := fun s => Complex.log ((R : ℂ) / s)) ?_ ?_ ?_ ?_ ?_
    one_ne_zero fun v => by rw [one_mul]
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun v : ℂ => (R : ℂ) * Complex.exp (-v) := by fun_prop
      have h2 := h1.tendsto 0
      rw [neg_zero, Complex.exp_zero, mul_one] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact mem_ball_local_exp hR hv
  · refine (analyticAt_const.div analyticAt_id hRc).clog ?_
    show (R : ℂ) / (R : ℂ) ∈ Complex.slitPlane
    rw [div_self hRc]; exact Complex.one_mem_slitPlane
  · rw [div_self hRc, Complex.log_one]
  · -- `ψ (φ v) = v` near `v = 0`
    have h1 : ∀ᶠ v : ℂ in 𝓝 0, ‖v‖ < Real.pi := by
      have h2 := (continuous_norm (E := ℂ)).tendsto 0
      rw [norm_zero] at h2
      exact h2.eventually (gt_mem_nhds Real.pi_pos)
    filter_upwards [h1] with v hv
    have h2 : (R : ℂ) / ((R : ℂ) * Complex.exp (-v)) = Complex.exp v := by
      rw [Complex.exp_neg]; field_simp
    have h3 := abs_lt.1 ((Complex.abs_im_le_norm v).trans_lt hv)
    rw [h2, Complex.log_exp h3.1 h3.2.le]
  · filter_upwards [isOpen_ne.mem_nhds hRc] with s hs
    rw [Complex.exp_neg, Complex.exp_log (div_ne_zero hRc hs)]
    field_simp

section Apply

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : LatticeGas d ι)

/-- `g(v) = -p(-R e^(-v))`: the logarithm of the partition function per site as a function of the local
coordinate `v` at the critical point, with the sign changed. -/
noncomputable def LatticeGas.gfun (v : ℂ) : ℂ := -G.pressure (-((G.R : ℂ) * Complex.exp (-v)))

lemma LatticeGas.neg_pressure_differentiableOn :
    DifferentiableOn ℂ (fun z => -G.pressure (-z)) (ball 0 G.R) := by
  intro z hz
  obtain ⟨r, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hz)
  have hr : 0 < r := (norm_nonneg z).trans_lt h1
  have h := (hasFPowerSeriesOnBall_of_series hr
    ((G.summable_pCoeff hr.le h2).congr fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (G.pCoeff_nonneg n)])
    fun y hy => G.hasSum_neg_pressure (hy.trans h2)).analyticOnNhd
  rw [eball_ofReal] at h
  exact (h z (mem_ball_zero_iff.2 h1)).differentiableAt.differentiableWithinAt

lemma norm_R_exp (v : ℂ) : ‖(G.R : ℂ) * Complex.exp (-v)‖ = G.R * Real.exp (-v.re) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.R_pos, Complex.norm_exp,
    Complex.neg_re]

lemma LatticeGas.gfun_differentiableOn : DifferentiableOn ℂ G.gfun {v | 0 < v.re} :=
  differentiableOn_local_exp G.R_pos G.neg_pressure_differentiableOn

/-- The point `v = 0` is a singular point of `g`, because `-R` is a singular point of the pressure. -/
lemma LatticeGas.gfun_singular : SingularPoint G.gfun {v | 0 < v.re} 0 := G.singular.local_exp G.R_pos

/-! ### The zeros of a polynomial in the local coordinate -/

open Classical in
/-- Let `P` be a polynomial, let `τ` be an injective analytic function on the open set `W` without critical points, and suppose that `∏ (v - w)`, the
product over a family `s` of points of `U ⊆ W`, divides `P(τ(v))` on `W`. Then `P` has at least as many roots, with multiplicity, in the image
of `U`. -/
lemma card_le_roots {W U : Set ℂ} (hW : IsOpen W) (hUW : U ⊆ W) {τ : ℂ → ℂ} (hτ : DifferentiableOn ℂ τ W) (hinj : InjOn τ W)
    (hτ' : ∀ w ∈ W, deriv τ w ≠ 0) (s : Multiset ℂ) : (∀ w ∈ s, w ∈ U) → ∀ (P : Polynomial ℂ) (E : ℂ → ℂ), P ≠ 0 → DifferentiableOn ℂ E W →
      (∀ v ∈ W, P.eval (τ v) = E v * (s.map fun w => v - w).prod) → s.card ≤ (P.roots.filter fun t => ∃ v ∈ U, t = τ v).card := by
  induction s using Multiset.induction_on with
  | empty => intro _ P E _ _ _; simp
  | cons w s ih =>
    intro hs P E hP hE hPE
    have hwU : w ∈ U := hs w (Multiset.mem_cons_self w s)
    have hwW := hUW hwU
    -- `τ(w)` is a root of `P`
    have h1 : P.eval (τ w) = 0 := by
      rw [hPE w hwW, Multiset.map_cons, Multiset.prod_cons, sub_self, zero_mul, mul_zero]
    obtain ⟨P₁, hP₁⟩ := Polynomial.dvd_iff_isRoot.2 h1
    have hP₁0 : P₁ ≠ 0 := fun h => hP (by rw [hP₁, h, mul_zero])
    have hdsl : DifferentiableOn ℂ (dslope τ w) W := (Complex.differentiableOn_dslope (hW.mem_nhds hwW)).2 hτ
    have hdsl0 : ∀ v ∈ W, dslope τ w v ≠ 0 := fun v hv h2 => by
      by_cases hvw : v = w
      · rw [hvw, dslope_same] at h2; exact hτ' w hwW h2
      · have h3 := sub_smul_dslope τ w v
        rw [h2, smul_zero] at h3
        exact hvw (hinj hv hwW (sub_eq_zero.1 h3.symm))
    -- the quotient
    have hE₁ : DifferentiableOn ℂ (fun v => E v / dslope τ w v) W := hE.div hdsl hdsl0
    have hprod : Continuous fun v : ℂ => (s.map fun w => v - w).prod :=
      continuous_multiset_prod _ fun a _ => continuous_id.sub continuous_const
    have hquo : ∀ v ∈ W, P₁.eval (τ v) = E v / dslope τ w v * (s.map fun w => v - w).prod := by
      have h2 : ∀ v ∈ W, v ≠ w → P₁.eval (τ v) = E v / dslope τ w v * (s.map fun w => v - w).prod := fun v hv hvw => by
        have h3 := hPE v hv
        have h4 := sub_smul_dslope τ w v
        rw [smul_eq_mul] at h4
        rw [hP₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← h4, Multiset.map_cons,
          Multiset.prod_cons] at h3
        have h5 := hdsl0 v hv
        have h6 : v - w ≠ 0 := sub_ne_zero.2 hvw
        have h7 : (v - w) * (dslope τ w v * P₁.eval (τ v)) = (v - w) * (E v * (s.map fun w => v - w).prod) := by
          linear_combination h3
        have h8 := mul_left_cancel₀ h6 h7
        field_simp
        linear_combination h8
      intro v hv
      by_cases hvw : v = w
      · -- by continuity
        subst hvw
        have h3 : ContinuousAt (fun v => P₁.eval (τ v)) v :=
          (P₁.continuous.continuousAt).comp (hτ.differentiableAt (hW.mem_nhds hv)).continuousAt
        have h4 : ContinuousAt (fun x => E x / dslope τ v x * (s.map fun w => x - w).prod) v :=
          (hE₁.differentiableAt (hW.mem_nhds hv)).continuousAt.mul hprod.continuousAt
        have h5 : ∀ᶠ x in 𝓝[≠] v, P₁.eval (τ x) = E x / dslope τ v x * (s.map fun w => x - w).prod := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hv)] with x hx hxW
          exact h2 x hxW hx
        exact tendsto_nhds_unique (h3.tendsto.mono_left nhdsWithin_le_nhds)
          ((h4.tendsto.mono_left nhdsWithin_le_nhds).congr' (h5.mono fun x hx => hx.symm))
      · exact h2 v hv hvw
    have h2 := ih (fun w' hw' => hs w' (Multiset.mem_cons_of_mem hw')) P₁ _ hP₁0 hE₁ hquo
    rw [hP₁, Polynomial.roots_mul (by rw [← hP₁]; exact hP), Polynomial.roots_X_sub_C, Multiset.filter_add, Multiset.card_add,
      Multiset.filter_singleton, ite_eq_left ⟨w, hwU, rfl⟩, Multiset.card_singleton, Multiset.card_cons, add_comm]
    exact Nat.add_le_add_left h2 1

open Classical in
/-- **Zeros in the plane of `t`.** `P` is a polynomial, `t₁ ≠ 0`, and `t = t₁ e^(-v/X)`. If `P` obeys the
bounds of `many_zeros` as a function of `v`, it has more than `ε Vol / 3` zeros (with multiplicity) in the
image of the disc `|v - v₀| < 5/2 v₀`. For `v₀ ≤ 1` the map from `v` to `t` is injective on the disc. -/
theorem many_roots {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {v | 0 < v.re}) (hs : SingularPoint g {v | 0 < v.re} 0) {v₀ A : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : v₀ ≤ 1) (hA : 0 ≤ A) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 3 ∧ ∀ (Vol : ℝ) (X : ℕ) (P : Polynomial ℂ) (t₁ : ℂ), 0 < Vol → 0 < X → P ≠ 0 →
      t₁ ≠ 0 →
      (∀ v ∈ closedBall (v₀ : ℂ) (5 / 2 * v₀), v₀ / 4 ≤ v.re → P.eval (t₁ * Complex.exp (-v / X)) ≠ 0) →
      (∀ v ∈ closedBall (v₀ : ℂ) (5 / 2 * v₀),
        ‖P.eval (t₁ * Complex.exp (-v / X))‖ ≤ Real.exp (A * Vol)) →
      (∀ v ∈ closedBall (v₀ : ℂ) (v₀ / 2),
        |Real.log ‖P.eval (t₁ * Complex.exp (-v / X))‖ / Vol + (g v).re| ≤ 2 * ε) →
      ε / 3 * Vol < (P.roots.filter fun t => ∃ v ∈ ball (v₀ : ℂ) (5 / 2 * v₀), v.re ≤ v₀ / 4 ∧
        t = t₁ * Complex.exp (-v / X)).card := by
  classical
  obtain ⟨ε, hε, hε1, hmain⟩ := many_zeros hg hs hv₀ hA
  refine ⟨ε, hε, hε1, fun Vol X P t₁ hVol hX hP ht₁ hI hU hL => ?_⟩
  set τ : ℂ → ℂ := fun v => t₁ * Complex.exp (-v / X) with hτ
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hτd : Differentiable ℂ τ := by rw [hτ]; fun_prop
  have hτ' : ∀ v, HasDerivAt τ (t₁ * (Complex.exp (-v / X) * (-1 / X))) v := fun v =>
    ((((hasDerivAt_id v).neg).div_const (X : ℂ)).cexp).const_mul t₁
  -- injectivity on a larger disc
  set W : Set ℂ := ball (v₀ : ℂ) (3 * v₀) with hW
  have hDW : closedBall (v₀ : ℂ) (5 / 2 * v₀) ⊆ W := closedBall_subset_ball (by linarith)
  have hinj : InjOn τ W := by
    intro v hv w hw h
    have h1 := mul_left_cancel₀ ht₁ h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 : w - v = X * (n * (2 * Real.pi * Complex.I)) := by
      field_simp at hn
      linear_combination hn
    have h3 : ‖w - v‖ < 6 := by
      have h4 := dist_triangle_right w v (v₀ : ℂ)
      rw [← dist_eq_norm]
      have h5 := mem_ball.1 hv
      have h6 := mem_ball.1 hw
      linarith
    have h4 : n = 0 := by
      by_contra hn0
      have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h6 : ‖w - v‖ = X * (|(n : ℝ)| * (2 * Real.pi)) := by
        rw [h2]
        simp only [norm_mul, Complex.norm_natCast, Complex.norm_intCast, Complex.norm_real,
          Complex.norm_I, mul_one, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have h7 : (1 : ℝ) ≤ X := by exact_mod_cast hX
      have h8 := Real.pi_gt_three
      have h9 : 1 * (1 * 6) ≤ (X : ℝ) * (|(n : ℝ)| * (2 * Real.pi)) := by
        refine mul_le_mul h7 (mul_le_mul h5 (by linarith) (by norm_num) (abs_nonneg _)) (by norm_num)
          (by positivity)
      linarith
    rw [h4] at h2
    simp only [Int.cast_zero, zero_mul, mul_zero] at h2
    exact (sub_eq_zero.1 h2).symm
  obtain ⟨s, hs1, hs2, E, hE, hPE⟩ := hmain Vol hVol W isOpen_ball hDW (fun v => P.eval (τ v))
    (P.differentiable.comp hτd).differentiableOn hU hI hL
  -- the zeros have `Re w ≤ v₀ / 4`
  have hs3 : ∀ w ∈ s, w ∈ {v : ℂ | v ∈ ball (v₀ : ℂ) (5 / 2 * v₀) ∧ v.re ≤ v₀ / 4} := fun w hw => by
    have hwD := ball_subset_closedBall (hs2 w hw)
    refine ⟨hs2 w hw, not_lt.1 fun h1 => hI w hwD h1.le ?_⟩
    have h2 := hPE w (hDW hwD)
    have h3 : (s.map fun w' => w - w').prod = 0 := Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨w, hw, sub_self w⟩)
    rw [h3, mul_zero] at h2
    exact h2
  have h1 := card_le_roots (U := {v : ℂ | v ∈ ball (v₀ : ℂ) (5 / 2 * v₀) ∧ v.re ≤ v₀ / 4}) isOpen_ball
    (fun v hv => hDW (ball_subset_closedBall hv.1)) hτd.differentiableOn hinj (fun w _ => by
    rw [(hτ' w).deriv]
    exact mul_ne_zero ht₁ (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (by norm_num) hXc))) s hs3 P E hP hE hPE
  refine hs1.trans_le ?_
  have h2 : (P.roots.filter fun t => ∃ v ∈ {v : ℂ | v ∈ ball (v₀ : ℂ) (5 / 2 * v₀) ∧ v.re ≤ v₀ / 4}, t = τ v) =
      P.roots.filter fun t => ∃ v ∈ ball (v₀ : ℂ) (5 / 2 * v₀), v.re ≤ v₀ / 4 ∧ t = t₁ * Complex.exp (-v / X) := by
    refine Multiset.filter_congr fun t _ => ?_
    constructor
    · rintro ⟨v, ⟨h3, h4⟩, h5⟩; exact ⟨v, h3, h4, h5⟩
    · rintro ⟨v, h3, h4, h5⟩; exact ⟨v, ⟨h3, h4⟩, h5⟩
  rw [h2] at h1
  exact_mod_cast h1

end Apply

/-! ## 13. The zeros of the Ising ensembles -/

section Final

/-- A crude bound: `|Ξ| ≤ exp ∑ |w|`. -/
lemma norm_Xi_le {P : Type*} {inc : P → P → Prop} (w : P → ℂ) (L : Finset P) :
    ‖Xi inc w L‖ ≤ Real.exp (∑ g ∈ L, ‖w g‖) := by
  classical
  calc ‖Xi inc w L‖ ≤ ∑ S ∈ L.powerset with Compat inc S, ‖∏ g ∈ S, w g‖ := norm_sum_le _ _
    _ ≤ ∑ S ∈ L.powerset, ‖∏ g ∈ S, w g‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _
    _ = ∑ S ∈ L.powerset, ∏ g ∈ S, ‖w g‖ := Finset.sum_congr rfl fun S _ => norm_prod _ _
    _ = ∏ g ∈ L, (1 + ‖w g‖) := (Finset.prod_one_add L).symm
    _ ≤ ∏ g ∈ L, Real.exp ‖w g‖ := Finset.prod_le_prod₀ (fun g _ => by positivity) fun g _ => by
        rw [add_comm]; exact Real.add_one_le_exp _
    _ = Real.exp (∑ g ∈ L, ‖w g‖) := (Real.exp_sum _ _).symm

lemma re_bounds {v₀ s : ℝ} {v : ℂ} (hv : v ∈ closedBall (v₀ : ℂ) s) : v₀ - s ≤ v.re ∧ v.re ≤ v₀ + s := by
  have h1 : ‖v - (v₀ : ℂ)‖ ≤ s := by rw [← dist_eq_norm]; exact hv
  have h2 := abs_le.1 ((Complex.abs_re_le_norm (v - v₀)).trans h1)
  rw [Complex.sub_re, Complex.ofReal_re] at h2
  constructor <;> linarith [h2.1, h2.2]

variable {d : ℕ}

/-- The power of the local coordinate: `(t₁ e^(-v/X))^X = t₁^X e^(-v)`. -/
lemma pow_local {X : ℕ} (hX : 0 < X) (t₁ v : ℂ) :
    (t₁ * Complex.exp (-v / X)) ^ X = t₁ ^ X * Complex.exp (-v) := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hXc]

/-- `e^(3/2) + 1 ≤ 6`. -/
lemma exp_three_half_le : Real.exp (3 / 2) + 1 ≤ 6 := by
  have h1 : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 < 2.8 := by
    have := Real.exp_bound' (show (0 : ℝ) ≤ 1 by norm_num) le_rfl (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this ⊢; linarith
  have h3 : Real.exp 1 ^ 3 < 25 := by
    calc Real.exp 1 ^ 3 < 2.8 ^ 3 := pow_lt_pow_left₀ h2 (Real.exp_pos 1).le (by norm_num)
      _ < 25 := by norm_num
  have h4 : Real.exp (3 / 2) ≤ 5 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [h1]; linarith
  linarith

/-- The polymers at one site exclude each other, so that `R ∑ λ_i ≤ 1`, the sum over the shapes. -/
lemma LatticeGas.R_mul_sum_weight_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : LatticeGas d ι) :
    G.R * ∑ i, G.weight i ≤ 1 := by
  classical
  have hW : 0 < ∑ i, G.weight i := Finset.sum_pos (fun i _ => G.weight_pos i) Finset.univ_nonempty
  rw [← le_div_iff₀ hW]
  obtain ⟨s₀, hs₀, -⟩ := G.exists_pos_mem_posSet
  refine csSup_le ⟨s₀, hs₀⟩ fun s hs => ?_
  rw [le_div_iff₀ hW]
  have h1 := hs.2 (Finset.univ.map ⟨fun i : ι => (i, (0 : Site d)), fun i j h => (Prod.ext_iff.1 h).1⟩)
  rw [Xi_clique G.inc_refl G.inc_symm fun g hg h hh => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hg
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hh
    exact G.inc_of_site_eq rfl, Finset.sum_map] at h1
  have h2 : ∑ i : ι, -(s * G.lam (i, 0)) = -(s * ∑ i, G.weight i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; rfl
  have h3 : 0 < 1 + ∑ i : ι, -(s * G.lam (i, 0)) := h1
  rw [h2] at h3; linarith

open Classical in
/-- **A positive density of zeros at the critical activity of any lattice gas of hard bodies.** If the
polynomials `P` are the partition functions in the boxes of side `n` as functions of `t`, with the
activity `z = a t^X`, then near every solution `t₁` of `a t₁^X = -R` there are more than `κ n^d` zeros,
for all large `n`; `κ` depends on the gas and on `v₀` only. -/
theorem LatticeGas.zeros {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : LatticeGas d ι)
    {S : ℕ → Finset (ι × Site d)} {c : ℕ} (hS : LatticeGas.Fills S c) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv₁ : v₀ ≤ 1) : ∃ κ > 0, ∀ᶠ n : ℕ in atTop, ∀ (X : ℕ) (a : ℂ) (P : Polynomial ℂ) (t₁ : ℂ), 0 < X →
      (∀ t, P.eval t = G.Z (S n) (a * t ^ X)) → a * t₁ ^ X = -(G.R : ℂ) →
      κ * (n : ℝ) ^ d < (P.roots.filter fun t => ∃ v ∈ ball (v₀ : ℂ) (5 / 2 * v₀), v.re ≤ v₀ / 4 ∧
        t = t₁ * Complex.exp (-v / X)).card := by
  have hR := G.R_pos
  obtain ⟨ε, hε, -, hmain⟩ := many_roots G.gfun_differentiableOn G.gfun_singular hv₀ hv₁ (show (0 : ℝ) ≤ 6 by norm_num)
  refine ⟨ε / 3, by positivity, ?_⟩
  have hρ1 : G.R * Real.exp (-(v₀ / 2)) < G.R := by
    have : Real.exp (-(v₀ / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    nlinarith
  filter_upwards [G.tendsto_logZ hS (by positivity) hρ1 hε, eventually_gt_atTop 0] with n hn hn0 X a P t₁
    hX hP ht₁
  have hVol : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  have hz : ∀ v : ℂ, a * (t₁ * Complex.exp (-v / X)) ^ X = -((G.R : ℂ) * Complex.exp (-v)) := fun v => by
    rw [pow_local hX, ← mul_assoc, ht₁]; ring
  have hznorm : ∀ v : ℂ, ‖-((G.R : ℂ) * Complex.exp (-v))‖ = G.R * Real.exp (-v.re) := fun v => by
    rw [norm_neg, norm_R_exp]
  have hP0 : P ≠ 0 := by
    rintro rfl
    have h1 := hP 0
    rw [Polynomial.eval_zero, zero_pow hX.ne', mul_zero, ← G.exp_logZ (S n) (by rw [norm_zero]; exact hR)] at h1
    exact Complex.exp_ne_zero _ h1.symm
  have ht₁0 : t₁ ≠ 0 := by
    rintro rfl
    rw [zero_pow hX.ne', mul_zero] at ht₁
    have : (G.R : ℂ) = 0 := by rw [← neg_eq_zero, ← ht₁]
    exact hR.ne' (by exact_mod_cast this)
  refine hmain _ X P t₁ hVol hX hP0 ht₁0 (fun v _ hv => ?_) (fun v hv => ?_) fun v hv => ?_
  · -- no zeros inside
    rw [hP, hz]
    refine G.Z_ne_zero (S n) ?_
    rw [hznorm]
    have : Real.exp (-v.re) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    nlinarith
  · -- the upper bound
    have h1 := (re_bounds hv).1
    rw [hP, hz, LatticeGas.Z]
    refine (norm_Xi_le _ _).trans (Real.exp_le_exp.2 ?_)
    have h2 : ∀ g ∈ S n, ‖-((G.R : ℂ) * Complex.exp (-v)) * (G.lam g : ℂ)‖ ≤
        G.R * Real.exp (3 / 2) * G.weight g.1 := by
      intro g _
      rw [norm_mul, hznorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (G.lam_nonneg g)]
      have h3 : Real.exp (-v.re) ≤ Real.exp (3 / 2) := Real.exp_le_exp.2 (by linarith)
      have h4 := G.lam_nonneg g
      show G.R * Real.exp (-v.re) * G.lam g ≤ G.R * Real.exp (3 / 2) * G.lam g
      gcongr
    refine (Finset.sum_le_sum h2).trans ?_
    have h5 : S n ⊆ Finset.univ ×ˢ boxSites d n := fun g hg =>
      Finset.mem_product.2 ⟨Finset.mem_univ _, hS.outer n g hg⟩
    calc ∑ g ∈ S n, G.R * Real.exp (3 / 2) * G.weight g.1
        ≤ ∑ g ∈ Finset.univ ×ˢ boxSites d n, G.R * Real.exp (3 / 2) * G.weight g.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg h5 fun g _ _ =>
            mul_nonneg (by positivity) (G.weight_pos g.1).le
      _ = (G.R * ∑ i, G.weight i) * (Real.exp (3 / 2) * (n : ℝ) ^ d) := by
          rw [Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.sum_const, nsmul_eq_mul, card_boxSites]
          push_cast; ring
      _ ≤ 1 * (Real.exp (3 / 2) * (n : ℝ) ^ d) := mul_le_mul_of_nonneg_right G.R_mul_sum_weight_le (by positivity)
      _ ≤ 6 * (n : ℝ) ^ d := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith [exp_three_half_le]) hVol.le
  · -- the gas law near `v₀`
    have h1 := (re_bounds hv).1
    have h2 : ‖-((G.R : ℂ) * Complex.exp (-v))‖ ≤ G.R * Real.exp (-(v₀ / 2)) := by
      rw [hznorm]
      have : Real.exp (-v.re) ≤ Real.exp (-(v₀ / 2)) := Real.exp_le_exp.2 (by linarith)
      gcongr
    have h3 := hn _ h2
    have h4 := (Complex.abs_re_le_norm _).trans h3
    rw [hP, hz, ← G.exp_logZ (S n) (h2.trans_lt hρ1), Complex.norm_exp, Real.log_exp, LatticeGas.gfun,
      Complex.neg_re, ← sub_eq_add_neg]
    rw [Complex.sub_re] at h4
    have h5 : (G.logZ (S n) (-((G.R : ℂ) * Complex.exp (-v))) / (n : ℂ) ^ d).re =
        (G.logZ (S n) (-((G.R : ℂ) * Complex.exp (-v)))).re / (n : ℝ) ^ d := by
      have : (n : ℂ) ^ d = (((n : ℝ) ^ d : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.div_ofReal_re]
    rw [h5] at h4
    linarith

/-- The partition functions as polynomials in `t = e^(-2h)`. -/
lemma eval_ensemble (V : Finset (Site d)) (p : Finset (Site d) → Prop) (u t : ℂ) :
    (ensemble V p (Polynomial.X : Polynomial ℂ) (Polynomial.C u)).eval t = ensemble V p t u := by
  classical
  rw [ensemble, ensemble, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun A _ => by simp

/-! ### The restricted ensemble at low temperature -/

lemma card_cubesIn_le {l : ℕ} (hl : 0 < l) (V : Finset (Site d)) : (cubesIn l V).card ≤ V.card := by
  classical
  have h1 : cubesIn l V ⊆ V.image (cube l) := by
    intro A hA
    obtain ⟨h2, x, rfl⟩ := (mem_cubesIn hl).1 hA
    exact Finset.mem_image_of_mem _ (h2 (mem_cube_self hl x))
  exact (Finset.card_le_card h1).trans Finset.card_image_le

open Classical in
/-- **Theorem 1 (b), zeros at the critical point of the gas, in the plane of `t`.** Fix the size `l` of the cubes and
`v₀ ∈ (0, 1]`. There are `κ > 0` and `K₀` such that for all large boxes and all `K ≥ K₀`, near **each** of the
`l^d` solutions `t₁` of `z(t₁) = -R_l`, the partition function of the Ising model with clusters of at most
`l^d` reversed spins has more than `κ |V|` zeros `t = t₁ e^(-v/l^d)` with `|v - v₀| < 5/2 v₀`, and they have
`Re v ≤ v₀/4`. Zeros are counted with multiplicity. The size of the box does not depend on `K`. -/
theorem restricted_zeros {l : ℕ} (hl : 0 < l) {v₀ : ℝ} (hv₀ : 0 < v₀) (hv₁ : v₀ ≤ 1) :
    ∃ κ > 0, ∃ K₀ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ K ≥ K₀, ∀ t₁ : ℂ,
      zCube d l t₁ (Real.exp (-2 * K) : ℂ) = -(Rcube d l : ℂ) →
        κ * (n : ℝ) ^ d < ((restricted (boxSites d n) (l ^ d) (Polynomial.X : Polynomial ℂ)
          (Polynomial.C (Real.exp (-2 * K) : ℂ))).roots.filter fun t =>
            ∃ v ∈ ball (v₀ : ℂ) (5 / 2 * v₀), v.re ≤ v₀ / 4 ∧
              t = t₁ * Complex.exp (-v / (l ^ d : ℕ))).card := by
  have hX : 0 < l ^ d := pow_pos hl d
  set G := cubeGas d hl with hG
  have hGR : G.R = Rcube d l := cubeGas_R hl
  have hR : 0 < Rcube d l := by rw [← hGR]; exact G.R_pos
  have hR1 := Rcube_le_one d l
  obtain ⟨c, hc⟩ := (cubeShape d hl).fills
  obtain ⟨ε, hε, -, hmain⟩ := many_roots G.gfun_differentiableOn G.gfun_singular hv₀ hv₁ (show (0 : ℝ) ≤ 6 by norm_num)
  -- the activities `ρ` (no zeros inside) and `ρ₁` (the gas law near `v₀`)
  set ρ : ℝ := Rcube d l * Real.exp (-(v₀ / 4)) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ : ρ < Rcube d l := by
    have : Real.exp (-(v₀ / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    nlinarith
  have hρ1 : G.R * Real.exp (-(v₀ / 2)) < G.R := by
    have h1 : Real.exp (-(v₀ / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have := G.R_pos
    nlinarith
  set b : ℝ := (Rcube d l - ρ) / 4 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  -- how large `K` has to be
  set η : ℝ := min (ε / 2) (Real.exp (-(3 / 2))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (Real.exp_pos _)
  set N : ℝ := (numOthers d l : ℝ) + numShapes d l with hN
  have hNo : (numOthers d l : ℝ) ≤ N := by rw [hN]; linarith [Nat.cast_nonneg (α := ℝ) (numShapes d l)]
  have hNs : (numShapes d l : ℝ) ≤ N := by rw [hN]; linarith [Nat.cast_nonneg (α := ℝ) (numOthers d l)]
  obtain ⟨K₀, hK₀, hsmall⟩ := small_parameter (d := d) (j := 2) hl two_pos hb0 hη0 N
  refine ⟨ε / 3, by positivity, K₀, ?_⟩
  filter_upwards [G.tendsto_logZ hc (by have := G.R_pos; positivity) hρ1 hε, eventually_gt_atTop 0] with
    n hn hn0 K hK t₁ ht₁
  have hVol : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  set V := boxSites d n with hV
  have hVcard : (V.card : ℝ) = (n : ℝ) ^ d := cast_card_boxSites d n
  -- the low-temperature parameters
  obtain ⟨h1, h2, h3, h4⟩ := hsmall K hK
  set v' : ℝ := Real.exp (-2 * K * (2 : ℕ) / (l * l ^ d : ℕ)) with hv'
  have hv'0 : 0 < v' := Real.exp_pos _
  obtain ⟨h5, -⟩ := small_pow (d := d) (j := 2) hl K
  have hK0 : 0 ≤ K := hK₀.trans hK
  set u : ℝ := Real.exp (-2 * K) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hv'1 : v' ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
    (by push_cast; linarith) (Nat.cast_nonneg _))
  have hgap := isGap_two d hl
  obtain ⟨t₀, ht₀, hz⟩ := exists_radius (d := d) hl hρ0 hu0
  have h1' : numOthers d l * v' ≤ (Rcube d l - ρ) / 4 := (mul_le_mul_of_nonneg_right hNo hv'0.le).trans h1
  obtain ⟨hgas, -, -⟩ := gas_law hl hρ0.le hρ hgap hu0 hu1 hv'0.le hv'1 h5 h1' (fun _ => h2) ht₀ hz V
  have hPos : Pos inc (zeta t₀ u) (clus V (l ^ d)) :=
    clusters_pos hl hρ0.le hgap hu0 hu1 hv'0.le hv'1 h5 (by linarith) ht₀ hz fun A hA => (mem_clus.1 hA).2
  -- the polynomial and the activity along the path
  have hP : ∀ t, (restricted V (l ^ d) (Polynomial.X : Polynomial ℂ) (Polynomial.C (u : ℂ))).eval t =
      restricted V (l ^ d) t (u : ℂ) := fun t => by
    rw [restricted, eval_ensemble, restricted]
  have hzv : ∀ v : ℂ, zCube d l (t₁ * Complex.exp (-v / (l ^ d : ℕ))) (u : ℂ) =
      -((Rcube d l : ℂ) * Complex.exp (-v)) := fun v => by
    rw [zCube_eq, pow_local hX, mul_right_comm, ← zCube_eq, ht₁]; ring
  have hznorm : ∀ v : ℂ, ‖-((Rcube d l : ℂ) * Complex.exp (-v))‖ = Rcube d l * Real.exp (-v.re) := by
    intro v
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp,
      Complex.neg_re]
  have hin : ∀ v : ℂ, v₀ / 4 ≤ v.re → ‖t₁ * Complex.exp (-v / (l ^ d : ℕ))‖ ≤ t₀ := by
    intro v hv
    by_contra hcon
    have h6 := mem_ball_iff_zCube (d := d) hl hu0 ht₀ hz
    rw [not_le] at hcon
    -- the activity is monotone in the modulus
    have h7 : ‖zCube d l (t₁ * Complex.exp (-v / (l ^ d : ℕ))) (u : ℂ)‖ ≤ ρ := by
      rw [hzv, hznorm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hR.le
    rw [norm_zCube l _ hu0, ← hz, zCube_eq, zCube_eq] at h7
    have h8 : t₀ ^ (l ^ d) < ‖t₁ * Complex.exp (-v / (l ^ d : ℕ))‖ ^ (l ^ d) := pow_lt_pow_left₀ hcon ht₀.le hX.ne'
    have h9 : (0 : ℝ) < u ^ bdry (cube l (0 : Site d)) := pow_pos hu0 _
    exact absurd h7 (not_le.2 (mul_lt_mul_of_pos_right h8 h9))
  have hP0 : restricted V (l ^ d) (Polynomial.X : Polynomial ℂ) (Polynomial.C (u : ℂ)) ≠ 0 := by
    intro h
    have h6 := (hgas 0 (by rw [norm_zero]; exact ht₀.le)).1
    rw [← hP, h, Polynomial.eval_zero] at h6
    exact h6 rfl
  have ht₁0 : t₁ ≠ 0 := by
    rintro rfl
    rw [zCube_eq, zero_pow hX.ne', zero_mul] at ht₁
    have h6 : (Rcube d l : ℂ) = 0 := by rw [← neg_eq_zero, ← ht₁]
    exact hR.ne' (by exact_mod_cast h6)
  refine hmain _ (l ^ d) _ t₁ hVol hX hP0 ht₁0 (fun v _ hv => ?_) (fun v hv => ?_) fun v hv => ?_
  · -- the second condition: no zeros inside
    rw [hP]; exact (hgas _ (hin v hv)).1
  · -- the first condition: the upper bound
    classical
    have hre := (re_bounds hv).1
    set t := t₁ * Complex.exp (-v / (l ^ d : ℕ)) with ht
    have hexp : Real.exp (-v.re) ≤ Real.exp (3 / 2) := Real.exp_le_exp.2 (by linarith)
    have hzt : ‖zCube d l t (u : ℂ)‖ ≤ Real.exp (3 / 2) := by
      rw [ht, hzv, hznorm]
      calc Rcube d l * Real.exp (-v.re) ≤ 1 * Real.exp (3 / 2) := by gcongr
        _ = Real.exp (3 / 2) := one_mul _
    -- `|w_A| = |z|^(|A| / l^d) e^(-2 K κ(A))`, with the ratio `s = |t| / t₂`, where the cube has the activity one at `t₂`
    obtain ⟨t₂, ht₂, hz₂⟩ := exists_radius (d := d) hl one_pos hu0
    set s : ℝ := ‖t‖ / t₂ with hs
    have hs0 : 0 ≤ s := by positivity
    have hts : ‖t‖ = s * t₂ := by rw [hs]; field_simp
    have hsX : s ^ (l ^ d) ≤ Real.exp (3 / 2) := by
      have h6 : s ^ (l ^ d) = ‖zCube d l t (u : ℂ)‖ := by
        rw [norm_zCube l t hu0, hts, zCube_eq, mul_pow, mul_assoc, ← zCube_eq, hz₂, mul_one]
      rw [h6]; exact hzt
    have hother : ∀ A ∈ others l V, ‖zeta t (u : ℂ) A‖ ≤ Real.exp (3 / 2) * v' ^ (l ^ d) := by
      intro A hA
      obtain ⟨⟨-, -, hcard⟩, -⟩ := mem_others.1 hA
      have h6 : ‖zeta t (u : ℂ) A‖ = s ^ A.card * zeta t₂ u A := by
        rw [zeta, zeta, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hu0, hts, mul_pow]; ring
      have h7 : zeta t₂ u A ≤ v' ^ (l ^ d) :=
        zeta_other_le hl (hgap.others V A hA) ht₂.le hu0 hu1 hv'0.le h5 hz₂ zero_le_one le_rfl
      have h8 : s ^ A.card ≤ Real.exp (3 / 2) := by
        rcases le_total s 1 with h9 | h9
        · exact (pow_le_one₀ hs0 h9).trans (Real.one_le_exp (by norm_num))
        · exact (pow_le_pow_right₀ h9 hcard).trans hsX
      rw [h6]
      exact mul_le_mul h8 h7 (zeta_nonneg ht₂.le hu0.le A) (Real.exp_pos _).le
    rw [hP, restricted_eq_Xi]
    refine (norm_Xi_le _ _).trans (Real.exp_le_exp.2 ?_)
    have hdisj : Disjoint (cubesIn l V) (others l V) := Finset.disjoint_left.2 fun A hA hO =>
      (mem_others.1 hO).2 ((mem_cubesIn hl).1 hA).2
    rw [← cubesIn_union_others l V, Finset.sum_union hdisj]
    have hc1 : ∑ g ∈ cubesIn l V, ‖zeta t (u : ℂ) g‖ ≤ (n : ℝ) ^ d * Real.exp (3 / 2) := by
      refine (Finset.sum_le_card_nsmul _ _ (Real.exp (3 / 2)) fun g hg => ?_).trans ?_
      · obtain ⟨-, x, rfl⟩ := (mem_cubesIn hl).1 hg
        rw [zeta_cube]; exact hzt
      · rw [nsmul_eq_mul, ← hVcard]
        gcongr
        exact card_cubesIn_le hl V
    have hc2 : ∑ g ∈ others l V, ‖zeta t (u : ℂ) g‖ ≤ (n : ℝ) ^ d * 1 := by
      refine (Finset.sum_le_card_nsmul _ _ _ hother).trans ?_
      rw [nsmul_eq_mul, ← hVcard]
      have h6 : ((others l V).card : ℝ) ≤ (numShapes d l : ℝ) * V.card := by
        exact_mod_cast card_others_le_shapes l V
      have h7 : numShapes d l * v' ^ (l ^ d) ≤ Real.exp (-(3 / 2)) :=
        (mul_le_mul_of_nonneg_right hNs (by positivity)).trans (h4.trans (min_le_right _ _))
      calc ((others l V).card : ℝ) * (Real.exp (3 / 2) * v' ^ l ^ d) ≤
            (numShapes d l * V.card) * (Real.exp (3 / 2) * v' ^ l ^ d) :=
              mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = V.card * (Real.exp (3 / 2) * (numShapes d l * v' ^ l ^ d)) := by ring
        _ ≤ V.card * (Real.exp (3 / 2) * Real.exp (-(3 / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le)
              (Nat.cast_nonneg _)
        _ = V.card * 1 := by
            have h14 : Real.exp (3 / 2) * Real.exp (-(3 / 2)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            rw [h14]
    calc _ ≤ (n : ℝ) ^ d * Real.exp (3 / 2) + (n : ℝ) ^ d * 1 := add_le_add hc1 hc2
      _ = (Real.exp (3 / 2) + 1) * (n : ℝ) ^ d := by ring
      _ ≤ 6 * (n : ℝ) ^ d := mul_le_mul_of_nonneg_right exp_three_half_le hVol.le
  · -- the third condition: the gas law near `v₀`
    have hre := (re_bounds hv).1
    have htin := hin v (by linarith)
    obtain ⟨-, h6, -⟩ := hgas _ htin
    set t := t₁ * Complex.exp (-v / (l ^ d : ℕ)) with ht
    have h8 : ‖-((G.R : ℂ) * Complex.exp (-v))‖ ≤ G.R * Real.exp (-(v₀ / 2)) := by
      rw [hGR, hznorm]
      have : Real.exp (-v.re) ≤ Real.exp (-(v₀ / 2)) := Real.exp_le_exp.2 (by linarith)
      gcongr
    have h9 := (Complex.abs_re_le_norm _).trans (hn _ h8)
    -- the logarithm for the gas of cubes
    have h10 : lnXi inc (cubesIn l V) (zeta t (u : ℂ)) =
        G.logZ ((cubeShape d hl).boxes n) (-((G.R : ℂ) * Complex.exp (-v))) := by
      rw [hG, cubeGas, (cubeShape d hl).logZ_eq (fun _ => 1) (fun _ => one_pos) _ _ (w := zeta t (u : ℂ)) fun g _ => by
        rw [poly_cube hl, zeta_cube, ht, hzv]; push_cast
        rw [mul_one]; congr 3; exact hGR.symm, cubesIn_box hl]
    have h11 : Real.log ‖restricted V (l ^ d) t (u : ℂ)‖ = (lnXi inc (clus V (l ^ d)) (zeta t (u : ℂ))).re := by
      rw [restricted_eq_Xi, ← exp_lnXi_zeta ht₀ hu0 hPos htin, Complex.norm_exp, Real.log_exp]
    rw [h10] at h6
    have h12 : (G.logZ ((cubeShape d hl).boxes n) (-((G.R : ℂ) * Complex.exp (-v))) / (n : ℂ) ^ d).re =
        (G.logZ ((cubeShape d hl).boxes n) (-((G.R : ℂ) * Complex.exp (-v)))).re / (n : ℝ) ^ d := by
      have : (n : ℂ) ^ d = (((n : ℝ) ^ d : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.div_ofReal_re]
    rw [Complex.sub_re, h12] at h9
    have h13 : |(lnXi inc (clus V (l ^ d)) (zeta t (u : ℂ))).re / (n : ℝ) ^ d -
        (G.logZ ((cubeShape d hl).boxes n) (-((G.R : ℂ) * Complex.exp (-v)))).re / (n : ℝ) ^ d| ≤ ε := by
      rw [← sub_div, abs_div, abs_of_pos hVol, div_le_iff₀ hVol, ← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans (h6.trans ?_)
      rw [hVcard]
      have h14 : numShapes d l * (v' / b) ^ (l ^ d) ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_right hNs (by positivity)).trans (h3.trans (min_le_left _ _))
      have h15 : 2 * (numShapes d l : ℝ) * (v' / b) ^ (l ^ d) ≤ ε := by linarith
      exact mul_le_mul_of_nonneg_right h15 hVol.le
    rw [hP, h11, LatticeGas.gfun, Complex.neg_re, ← sub_eq_add_neg]
    calc _ = |((lnXi inc (clus V (l ^ d)) (zeta t (u : ℂ))).re / (n : ℝ) ^ d -
          (G.logZ ((cubeShape d hl).boxes n) (-((G.R : ℂ) * Complex.exp (-v)))).re / (n : ℝ) ^ d) +
          ((G.logZ ((cubeShape d hl).boxes n) (-((G.R : ℂ) * Complex.exp (-v)))).re / (n : ℝ) ^ d -
            (G.pressure (-((G.R : ℂ) * Complex.exp (-v)))).re)| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-! ### Clusters of a fixed volume, and isolated spins -/

lemma nonempty_normalShapes (d X : ℕ) (hd : 0 < d) (hX : 0 < X) : Nonempty (normalShapes d X) := by
  classical
  -- a straight line of `X` sites
  set i₀ : Fin d := ⟨0, hd⟩ with hi₀
  set f : ℕ → Site d := fun k => Pi.single i₀ (k : ℤ) with hf
  have hfinj : Function.Injective f := fun a b h => by
    have := congrFun h i₀
    simpa [hf] using this
  set A : Finset (Site d) := (Finset.range X).image f with hA
  have hAc : A.card = X := by rw [hA, Finset.card_image_of_injective _ hfinj, Finset.card_range]
  have hreach : ∀ k < X, Reach A (f 0) (f k) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).tail ⟨?_, ?_, i₀, Or.inl ?_⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
      · exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hk)
      · rw [hf]; simp only [e]; rw [← Pi.single_add]; push_cast; rfl
  have hconn : Conn A := by
    refine ⟨⟨f 0, Finset.mem_image_of_mem _ (Finset.mem_range.2 hX)⟩, fun x hx y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    exact (hreach a (Finset.mem_range.1 ha)).symm.trans (hreach b (Finset.mem_range.1 hb))
  obtain ⟨B, hB, _⟩ := exists_normal hconn hAc
  exact ⟨⟨B, hB⟩⟩

/-- The critical activity (modulus) of the gas of clusters with exactly `X` sites. -/
noncomputable def Rvolume (d X : ℕ) {u : ℝ} (hu : 0 < u) : ℝ := (volumeGas d X hu).R

/-- **Theorem 2 (b), no zeros.** At every temperature and in every finite `V`
the ensemble in which all clusters have exactly `X` sites has no zero for `|t^X| < R_X(K)`. -/
theorem fixedVolume_ne_zero {X : ℕ} (hd : 0 < d) (hX : 0 < X) {u : ℝ} (hu : 0 < u) (V : Finset (Site d))
    {t : ℂ} (ht : ‖t ^ X‖ < Rvolume d X hu) :
    ensemble V (fun B => B.card = X) t (u : ℂ) ≠ 0 := by
  have := nonempty_normalShapes d X hd hX
  obtain ⟨L, hL⟩ := fixedVolume_eq_gas (X := X) hu V
  rw [hL]
  exact (volumeGas d X hu).Z_ne_zero L ht

open Classical in
/-- **Theorem 2 (b), zeros, in the plane of `t`.** At every temperature, for every `v₀ ∈ (0, 1]`,
there is `κ > 0` (depending on `u = e^(-2K)`) such that in all large boxes, near each of the `X`
solutions `t₁` of `t₁^X = -R_X(K)`, the partition function has more than `κ |V|` zeros
`t = t₁ e^(-v/X)` with `|v - v₀| < 5/2 v₀`. -/
theorem fixedVolume_zeros {X : ℕ} (hd : 0 < d) (hX : 0 < X) {u : ℝ} (hu : 0 < u) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv₁ : v₀ ≤ 1) : ∃ κ > 0, ∀ᶠ n : ℕ in atTop, ∀ t₁ : ℂ, t₁ ^ X = -(Rvolume d X hu : ℂ) →
      κ * (n : ℝ) ^ d < ((ensemble (boxSites d n) (fun B => B.card = X) (Polynomial.X : Polynomial ℂ)
        (Polynomial.C (u : ℂ))).roots.filter fun t => ∃ v ∈ ball (v₀ : ℂ) (5 / 2 * v₀),
          v.re ≤ v₀ / 4 ∧ t = t₁ * Complex.exp (-v / X)).card := by
  have := nonempty_normalShapes d X hd hX
  obtain ⟨c, hc⟩ := (volumeShapes d X).fills
  obtain ⟨κ, hκ, h⟩ := (volumeGas d X hu).zeros hc hv₀ hv₁
  refine ⟨κ, hκ, h.mono fun n hn t₁ ht₁ => ?_⟩
  exact hn X 1 _ t₁ hX (fun t => by rw [eval_ensemble, fixedVolume_eq_Z hu, one_mul])
    (by rw [one_mul]; exact ht₁)

/-- **Theorem 2 (a), in terms of `t` and `u`.** The ensemble of isolated reversed spins is exactly the gas of hard `1`-cubes, that
is, the lattice gas with nearest-neighbour exclusion, at the activity `z = t u^(2d)`, at every
temperature. -/
theorem isolated_spins (V : Finset (Site d)) (t u : ℂ) :
    restricted V 1 t u = hardCubes 1 V (t * u ^ (2 * d)) := by
  have h1 : cubesIn 1 V = clus V 1 := by
    ext A
    rw [mem_cubesIn one_pos, mem_clus]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨conn_cube one_pos x, by rw [card_cube, one_pow]⟩
    · rintro ⟨hc, hcard⟩
      have h2 : A.card = 1 := le_antisymm hcard (Finset.card_pos.2 hc.1)
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h2
      refine ⟨x, ?_⟩
      ext y
      rw [Finset.mem_singleton, mem_cube]
      constructor
      · rintro rfl; intro i; constructor <;> simp
      · intro h; funext i; have := h i; push_cast at this; omega
  have h2 : zCube d 1 t u = t * u ^ (2 * d) := by
    have h3 := bdry_cube (d := d) one_pos (0 : Site d)
    rw [one_mul, one_pow, mul_one] at h3
    rw [zCube, zeta, card_cube, h3, one_pow, pow_one]
  rw [restricted_eq_Xi, ← h1, Xi_cubesIn one_pos, h2]

open Classical in
/-- **Theorem 2 (a), zeros, in the plane of `t`**: the zeros of the ensemble of isolated reversed spins have a positive density
near the critical activity of the lattice gas with nearest-neighbour exclusion, `t u^(2d) = -R_1`, at
every temperature. Here `κ` does not depend on the temperature. -/
theorem isolated_spins_zeros {v₀ : ℝ} (hv₀ : 0 < v₀) (hv₁ : v₀ ≤ 1) : ∃ κ > 0, ∀ᶠ n : ℕ in atTop,
    ∀ u t₁ : ℂ, t₁ * u ^ (2 * d) = -(Rcube d 1 : ℂ) →
      κ * (n : ℝ) ^ d < ((restricted (boxSites d n) 1 (Polynomial.X : Polynomial ℂ)
        (Polynomial.C u)).roots.filter fun t => ∃ v ∈ ball (v₀ : ℂ) (5 / 2 * v₀),
          v.re ≤ v₀ / 4 ∧ t = t₁ * Complex.exp (-v)).card := by
  obtain ⟨c, hc⟩ := (cubeShape d one_pos).fills
  obtain ⟨κ, hκ, h⟩ := (cubeGas d one_pos).zeros hc hv₀ hv₁
  refine ⟨κ, hκ, h.mono fun n hn u t₁ ht₁ => ?_⟩
  have h1 := hn 1 (u ^ (2 * d)) (restricted (boxSites d n) 1 (Polynomial.X : Polynomial ℂ)
    (Polynomial.C u)) t₁ one_pos (fun t => by
      rw [restricted, eval_ensemble, ← restricted, isolated_spins, hardCubes_box one_pos, pow_one,
        mul_comm]) (by rw [pow_one, mul_comm, ht₁, cubeGas_R])
  simpa only [Nat.cast_one, div_one] using h1

end Final

/-! ## 14. The critical activity of clusters of fixed volume, the critical fields, and the total number of zeros -/

section Supplement

variable {d : ℕ}

lemma nonempty_normalShapes_pow {l : ℕ} (hl : 0 < l) : Nonempty (normalShapes d (l ^ d)) := by
  obtain ⟨B, hB, -⟩ := exists_normal (conn_cube hl (0 : Site d)) (card_cube l 0)
  exact ⟨⟨B, hB⟩⟩

/-- The gas of the clusters with exactly `X` sites at the activity `-s`, in terms of sets of sites. -/
lemma Xi_volumeGas {X : ℕ} {u : ℝ} (hu : 0 < u) (s : ℝ) (L : Finset (normalShapes d X × Site d)) :
    Xi (volumeGas d X hu).inc (fun g => -(s * (volumeGas d X hu).lam g)) L =
      Xi inc (fun A => -(s * u ^ bdry A)) (L.map (volumeShapes d X).emb) := by
  rw [Xi_map (volumeShapes d X).emb ((volumeShapes d X).inc_emb (fun i => u ^ bdry i.1)
    fun _ => pow_pos hu _)]
  refine Xi_congr fun g _ => ?_
  show -(s * u ^ bdry g.1.1) = -(s * u ^ bdry (tr g.2 g.1.1))
  rw [bdry_tr]

/-- **Theorem 2 (c), upper bound.** In the gas of all clusters with exactly `l^d`
sites, the activity of the cube at the critical point is at most `R_l`, at every temperature. -/
theorem Rvolume_mul_le {l : ℕ} (hl : 0 < l) {u : ℝ} (hu : 0 < u) :
    Rvolume d (l ^ d) hu * u ^ bdry (cube l (0 : Site d)) ≤ Rcube d l := by
  classical
  have := nonempty_normalShapes_pow (d := d) hl
  have hB : 0 < u ^ bdry (cube l (0 : Site d)) := pow_pos hu _
  rw [← le_div_iff₀ hB, Rvolume, LatticeGas.R]
  obtain ⟨s₀, hs₀, -⟩ := (volumeGas d (l ^ d) hu).exists_pos_mem_posSet
  refine csSup_le ⟨s₀, hs₀⟩ fun s hs => ?_
  rw [le_div_iff₀ hB]
  refine le_csSup (bddAbove_posSet d l) ⟨mul_nonneg hs.1 hB.le, fun L => ?_⟩
  obtain ⟨B₀, hB₀, x, hx⟩ := exists_normal (conn_cube hl (0 : Site d)) (card_cube l 0)
  have h1 := hs.2 (L.image fun y => ((⟨B₀, hB₀⟩ : normalShapes d (l ^ d)), x + y))
  rw [Xi_volumeGas] at h1
  have h2 : (L.image fun y => ((⟨B₀, hB₀⟩ : normalShapes d (l ^ d)), x + y)).map
      (volumeShapes d (l ^ d)).emb = L.image (cube l) := by
    rw [Finset.map_eq_image, Finset.image_image]
    refine Finset.image_congr fun y _ => ?_
    show tr (x + y) B₀ = cube l y
    rw [← tr_tr, ← hx, cube_tr, zero_add]
  rw [h2] at h1
  rwa [Xi_congr (w' := fun _ => -(s * u ^ bdry (cube l (0 : Site d)))) fun g hg => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hg
    rw [bdry_cube_eq]] at h1

/-- **Theorem 2 (c), lower bound**: with `v^(l·l^d) = u^j` (`u = e^(-2K)`) the
activity of the cube at the critical point is at least `R_l - N v`. -/
theorem le_Rvolume_mul {l : ℕ} (hl : 0 < l) {j : ℕ} {u v : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (huv : v ^ (l * l ^ d) = u ^ j)
    (hj : IsGap d l j) :
    Rcube d l - numOthers d l * v ≤ Rvolume d (l ^ d) hu0 * u ^ bdry (cube l (0 : Site d)) := by
  classical
  have := nonempty_normalShapes_pow (d := d) hl
  have hB : 0 < u ^ bdry (cube l (0 : Site d)) := pow_pos hu0 _
  have hR0 : 0 < Rvolume d (l ^ d) hu0 := (volumeGas d (l ^ d) hu0).R_pos
  refine le_of_forall_lt_imp_le_of_dense fun ρ hρ => ?_
  rcases le_or_gt ρ 0 with hρ0 | hρ0
  · exact hρ0.trans (mul_pos hR0 hB).le
  obtain ⟨t₀, ht₀, hz⟩ := exists_radius (d := d) hl hρ0 hu0
  have h1 : t₀ ^ (l ^ d) ≤ Rvolume d (l ^ d) hu0 := by
    refine le_csSup (volumeGas d (l ^ d) hu0).bddAbove_posSet ⟨by positivity, fun L => ?_⟩
    rw [Xi_volumeGas]
    set M := L.map (volumeShapes d (l ^ d)).emb with hM
    have hMX : ∀ A ∈ M, Conn A ∧ A.card = l ^ d := by
      intro A hA
      obtain ⟨g, -, h2⟩ := Finset.mem_map.1 hA
      have hi := (mem_normalShapes.1 g.1.2).1
      have h3 : A = tr g.2 g.1.1 := h2.symm
      rw [h3]
      exact ⟨conn_tr hi.1, by rw [card_tr]; exact hi.2⟩
    have h4 := clusters_pos hl hρ0.le hj hu0 hu1 hv0 hv1 huv (by linarith) ht₀ hz (S := M)
      (fun A hA => ⟨(hMX A hA).1, (hMX A hA).2.le⟩) M Finset.Subset.rfl
    rwa [Xi_congr (w' := fun A => -(t₀ ^ (l ^ d) * u ^ bdry A)) fun A hA => by
      rw [zeta, (hMX A hA).2]] at h4
  rw [← hz, zCube_eq]
  exact mul_le_mul_of_nonneg_right h1 hB.le

/-- **The critical activity of clusters of fixed volume at low temperature.** At fixed `l`, as `K → ∞`, the activity of
the cube at the critical point of the gas of all clusters with exactly `l^d` sites tends to the critical
activity of hard cubes. -/
theorem tendsto_Rvolume {l : ℕ} (hl : 0 < l) :
    Tendsto (fun K : ℝ => Rvolume d (l ^ d) (Real.exp_pos (-2 * K)) *
      Real.exp (-2 * K) ^ bdry (cube l (0 : Site d))) atTop (𝓝 (Rcube d l)) := by
  have h1 : Tendsto (fun K : ℝ => Rcube d l - numOthers d l *
      Real.exp (-2 * K * (2 : ℕ) / (l * l ^ d : ℕ))) atTop (𝓝 (Rcube d l)) := by
    have := (tendsto_small (d := d) (j := 2) hl two_pos).const_mul (numOthers d l : ℝ)
    simpa only [mul_zero, sub_zero] using this.const_sub (Rcube d l)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun K => Rvolume_mul_le hl _)
  filter_upwards [eventually_ge_atTop 0] with K hK
  refine le_Rvolume_mul (j := 2) hl (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith))
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (by push_cast; linarith) (Nat.cast_nonneg _))) (small_pow (d := d) (j := 2) hl K).1
    (isGap_two d hl)

/-- **The critical activity of clusters of fixed volume is at most the inverse of the weight of all clusters
through one site**: `R_X(K) X ∑ u^|∂A| ≤ 1`, the sum over the shapes with `X` sites, at every temperature. -/
theorem Rvolume_mul_sum_le {X : ℕ} (hd : 0 < d) (hX : 0 < X) {u : ℝ} (hu : 0 < u) :
    Rvolume d X hu * (X * ∑ A ∈ normalShapes d X, u ^ bdry A) ≤ 1 := by
  have := nonempty_normalShapes d X hd hX
  have h1 := (volumeShapes d X).R_mul_sum_le (fun i => u ^ bdry i.1) fun _ => pow_pos hu _
  have h2 : ∑ i : normalShapes d X, (((volumeShapes d X).shape i).card : ℝ) * u ^ bdry i.1 =
      X * ∑ A ∈ normalShapes d X, u ^ bdry A := by
    rw [← Finset.sum_coe_sort (normalShapes d X) fun A => u ^ bdry A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : ((volumeShapes d X).shape i).card = X := (mem_normalShapes.1 i.2).1.2
    rw [h3]
  rw [h2] at h1
  exact h1

/-! ### The critical fields -/

/-- **The critical condition in the field**: the activity of the cube is `-R_l` exactly where its energy
`E_l(h) = 4 d K l^(d-1) + 2 h l^d` equals `ln (1/R_l)` plus an odd multiple of `i π`. -/
theorem critical_field_iff {l : ℕ} (hl : 0 < l) (hd : 0 < d) (K h : ℂ) :
    zCube d l (Complex.exp (-2 * h)) (Complex.exp (-2 * K)) = -(Rcube d l : ℂ) ↔
      ∃ m : ℤ, 4 * d * K * l ^ (d - 1) + 2 * h * l ^ d =
        (Real.log (1 / Rcube d l) : ℂ) + (2 * m + 1) * Real.pi * Complex.I := by
  have hR := Rcube_pos d hl
  have h1 : -(Rcube d l : ℂ) = Complex.exp (-(Real.log (1 / Rcube d l) : ℂ) + Real.pi * Complex.I) := by
    have h2 : Complex.exp (-(Real.log (1 / Rcube d l) : ℂ)) = (Rcube d l : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, one_div, Real.log_inv, neg_neg, Real.exp_log hR]
    rw [Complex.exp_add, Complex.exp_pi_mul_I, h2]
    ring
  rw [zCube_eq_exp hl hd, h1, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n - 1, ?_⟩
    push_cast
    linear_combination -hn
  · rintro ⟨m, hm⟩
    refine ⟨-m - 1, ?_⟩
    push_cast
    linear_combination -hm

/-- There are exactly `l^d` solutions `t₁` of `z(t₁) = -R_l`. -/
theorem card_solutions {l : ℕ} (hl : 0 < l) {u : ℂ} (hu : u ≠ 0) :
    ∃ S : Finset ℂ, S.card = l ^ d ∧ ∀ t, t ∈ S ↔ zCube d l t u = -(Rcube d l : ℂ) := by
  classical
  have hX : 0 < l ^ d := pow_pos hl d
  have hB : u ^ bdry (cube l (0 : Site d)) ≠ 0 := pow_ne_zero _ hu
  have hR : (Rcube d l : ℂ) ≠ 0 := by exact_mod_cast (Rcube_pos d hl).ne'
  set a : ℂ := -(Rcube d l : ℂ) / u ^ bdry (cube l (0 : Site d)) with ha
  have ha0 : a ≠ 0 := div_ne_zero (neg_ne_zero.2 hR) hB
  have hprim := Complex.isPrimitiveRoot_exp (l ^ d) hX.ne'
  refine ⟨(Polynomial.nthRoots (l ^ d) a).toFinset, ?_, fun t => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (hprim.nthRoots_nodup ha0), hprim.card_nthRoots]
    refine ite_eq_left ?_
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a hX
    exact ⟨α, hα⟩
  · rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hX, zCube_eq, ha, eq_div_iff hB]

lemma sum_card_filter_le {α β : Type*} (S : Finset β) (p : β → α → Prop) (q : α → Prop)
    [∀ b, DecidablePred (p b)] [DecidablePred q] (hpq : ∀ b ∈ S, ∀ a, p b a → q a)
    (hdis : ∀ b ∈ S, ∀ b' ∈ S, ∀ a, p b a → p b' a → b = b') (m : Multiset α) :
    ∑ b ∈ S, (m.filter (p b)).card ≤ (m.filter q).card := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have h1 : ∀ (r : α → Prop) [DecidablePred r], ((a ::ₘ m).filter r).card =
        (m.filter r).card + if r a then 1 else 0 := by
      intro r _
      by_cases h : r a
      · rw [Multiset.filter_cons_of_pos _ h, Multiset.card_cons, ite_eq_left h]
      · rw [Multiset.filter_cons_of_neg _ h, ite_eq_right h, add_zero]
    simp only [h1]
    rw [Finset.sum_add_distrib]
    refine add_le_add ih ?_
    by_cases hq : q a
    · rw [ite_eq_left hq, ← Finset.card_filter]
      refine Finset.card_le_one.2 fun b hb b' hb' => ?_
      simp only [Finset.mem_filter] at hb hb'
      exact hdis b hb.1 b' hb'.1 a hb.2 hb'.2
    · rw [ite_eq_right hq]
      refine le_of_eq (Finset.sum_eq_zero fun b hb => ite_eq_right fun h => hq (hpq b hb a h))

open Classical in
/-- **The zeros near the critical activity are a positive fraction of the volume.** For large `K`, in all
large boxes, more than `l^d κ |V|` zeros (of at most `|V|`) satisfy `z(t) = -R_l e^(-v)` with
`|v - v₀| < 5/2 v₀` and `Re v ≤ v₀/4`: the `l^d` groups of zeros of `restricted_zeros` are disjoint. -/
theorem restricted_zeros_total {l : ℕ} (hl : 0 < l) {v₀ : ℝ} (hv₀ : 0 < v₀) (hv₁ : v₀ ≤ 1) :
    ∃ κ > 0, ∃ K₀ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ K ≥ K₀,
      (l ^ d : ℕ) * (κ * (n : ℝ) ^ d) <
        ((restricted (boxSites d n) (l ^ d) (Polynomial.X : Polynomial ℂ)
          (Polynomial.C (Real.exp (-2 * K) : ℂ))).roots.filter fun t =>
            ∃ v ∈ ball (v₀ : ℂ) (5 / 2 * v₀), v.re ≤ v₀ / 4 ∧
              zCube d l t (Real.exp (-2 * K) : ℂ) = -(Rcube d l : ℂ) * Complex.exp (-v)).card := by
  obtain ⟨κ, hκ, K₀, h⟩ := restricted_zeros (d := d) hl hv₀ hv₁
  refine ⟨κ, hκ, K₀, h.mono fun n hn K hK => ?_⟩
  have hX : 0 < l ^ d := pow_pos hl d
  have hXc : ((l ^ d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hu : (Real.exp (-2 * K) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hR : (Rcube d l : ℂ) ≠ 0 := by exact_mod_cast (Rcube_pos d hl).ne'
  obtain ⟨S, hS, hSmem⟩ := card_solutions (d := d) hl hu
  set u : ℂ := (Real.exp (-2 * K) : ℂ) with hu'
  have hpath : ∀ t₁ ∈ S, ∀ v : ℂ, zCube d l (t₁ * Complex.exp (-v / (l ^ d : ℕ))) u =
      -(Rcube d l : ℂ) * Complex.exp (-v) := fun t₁ ht₁ v => by
    rw [zCube_eq, pow_local hX, mul_right_comm, ← zCube_eq, (hSmem t₁).1 ht₁]
  have h1 := sum_card_filter_le S
    (fun t₁ t => ∃ v ∈ ball (v₀ : ℂ) (5 / 2 * v₀), v.re ≤ v₀ / 4 ∧
      t = t₁ * Complex.exp (-v / (l ^ d : ℕ)))
    (fun t => ∃ v ∈ ball (v₀ : ℂ) (5 / 2 * v₀), v.re ≤ v₀ / 4 ∧
      zCube d l t u = -(Rcube d l : ℂ) * Complex.exp (-v))
    (fun t₁ ht₁ t ⟨v, hv, hv', ht⟩ => ⟨v, hv, hv', by rw [ht]; exact hpath t₁ ht₁ v⟩)
    (fun t₁ ht₁ t₂ ht₂ t ⟨v, hv, _, hv'⟩ ⟨w, hw, _, hw'⟩ => by
      have h2 : -(Rcube d l : ℂ) * Complex.exp (-v) = -(Rcube d l : ℂ) * Complex.exp (-w) := by
        rw [← hpath t₁ ht₁ v, ← hv', hw', hpath t₂ ht₂ w]
      have h3 := mul_left_cancel₀ (neg_ne_zero.2 hR) h2
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
      have h4 : ‖w - v‖ < 6 := by
        have h5 := dist_triangle_right w v (v₀ : ℂ)
        rw [← dist_eq_norm]
        have h6 := mem_ball.1 hv
        have h7 := mem_ball.1 hw
        linarith
      have h5 : m = 0 := by
        by_contra hm0
        have h6 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        have h7 : ‖w - v‖ = |(m : ℝ)| * (2 * Real.pi) := by
          have : w - v = m * (2 * Real.pi * Complex.I) := by linear_combination hm
          rw [this]
          simp only [norm_mul, Complex.norm_intCast, Complex.norm_real, Complex.norm_I, mul_one,
            Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        have h8 := Real.pi_gt_three
        nlinarith
      rw [h5] at hm
      have h6 : v = w := by
        simp only [Int.cast_zero, zero_mul, add_zero] at hm
        exact neg_injective hm
      rw [hv', h6] at hw'
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) hw')
    (restricted (boxSites d n) (l ^ d) (Polynomial.X : Polynomial ℂ) (Polynomial.C u)).roots
  have h2 : ∑ _t₁ ∈ S, κ * (n : ℝ) ^ d = (l ^ d : ℕ) * (κ * (n : ℝ) ^ d) := by
    rw [Finset.sum_const, hS, nsmul_eq_mul]
  rw [← h2]
  refine lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 (by rw [hS]; exact hX))
    fun t₁ ht₁ => hn K hK t₁ ((hSmem t₁).1 ht₁)) ?_
  exact_mod_cast h1

end Supplement

/-! ## 15. The critical activity, the gas of hard cubes, and the gas of clusters of fixed volume: summary -/

section Summary

variable {d : ℕ}

lemma SingularPoint.of_neg {f : ℂ → ℂ} {R : ℝ}
    (h : SingularPoint (fun z => -f (-z)) (ball 0 R) (R : ℂ)) :
    SingularPoint f (ball 0 R) (-(R : ℂ)) := by
  rintro ⟨q, hq, hfreq⟩
  refine h ⟨fun z => -q (-z), ?_, ?_⟩
  · exact (AnalyticAt.comp_of_eq hq (analyticAt_id.neg) rfl).neg
  · have hmap : Tendsto (fun z : ℂ => -z) (𝓝[ball 0 R] (-(R : ℂ))) (𝓝[ball 0 R] (R : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 := (continuous_neg (G := ℂ)).tendsto (-(R : ℂ))
        rw [neg_neg] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hz
    refine hmap.frequently (hfreq.mono fun y hy => ?_)
    have h2 : Tendsto (fun z : ℂ => -z) (𝓝 (-y)) (𝓝 y) := by
      have := (continuous_neg (G := ℂ)).tendsto (-y)
      rwa [neg_neg] at this
    filter_upwards [h2.eventually hy] with z hz
    rw [hz]

/-- **The series of the pressure** of a lattice gas of hard bodies: the signs of its coefficients
alternate, and its radius of convergence is the threshold of positivity `R`. -/
theorem LatticeGas.pressure_series {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (G : LatticeGas d ι) : ∃ b : ℕ → ℝ, b 0 = 0 ∧ b 1 = ∑ i, G.weight i ∧
      (∀ k, 0 ≤ (-1) ^ k * b (k + 1)) ∧
      (∀ z : ℂ, ‖z‖ < G.R → HasSum (fun k => (b k : ℂ) * z ^ k) (G.pressure z)) ∧
      ∀ s, G.R < s → ¬ Summable fun k => b k * s ^ k := by
  have hsq : ∀ k : ℕ, ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := fun k => by
    rw [← mul_pow]; norm_num
  refine ⟨fun k => -((-1) ^ k * G.pCoeff k), by simp [G.pCoeff_zero], ?_, fun k => ?_, fun z hz => ?_,
    fun s hs h => ?_⟩
  · simp [G.pCoeff_one]
  · have h1 : (-1 : ℝ) ^ k * -((-1) ^ (k + 1) * G.pCoeff (k + 1)) = G.pCoeff (k + 1) := by
      rw [pow_succ]; linear_combination G.pCoeff (k + 1) * hsq k
    rw [h1]; exact G.pCoeff_nonneg _
  · have h1 := (G.hasSum_neg_pressure (z := -z) (by rwa [norm_neg])).neg
    rw [neg_neg, neg_neg] at h1
    refine h1.congr_fun fun k => ?_
    rw [neg_pow]; push_cast; ring
  · refine G.not_summable_pCoeff hs ?_
    have hs0 : 0 < s := G.R_pos.trans hs
    refine h.abs.congr fun k => ?_
    rw [abs_mul, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (G.pCoeff_nonneg k), abs_of_nonneg (pow_nonneg hs0.le k)]

/-- **The critical activity.** Let the particles be all translates of finitely many shapes, let every translate of the shape `i` have the weight
`λ_i > 0`, and let the activities be `y λ`. Let `R` be the supremum of all `s ≥ 0` for which `Ξ_S(-s λ) > 0` for every finite set `S` of particles.

* (a) `1 / (e q λ_max) ≤ R`, where `λ_max` is the largest weight and `q ≥ 2` is the largest number of particles that are incompatible with a given one,
  itself included. `R` times the sum of `λ_A` over the particles `A` that contain the origin is at most one. For `0 ≤ s < R` every finite set of
  particles is positive at `s λ`.
* (b) For `0 ≤ s < R` and every finite `V`, `-ln Ξ_V(-s λ) ≤ |V| ln (1 / (1 - s/R))`. The pressure `p(y) = lim |V|⁻¹ ln Ξ_V(y λ)` exists for `|y| < R`, and
  the convergence is uniform for `|y| ≤ s`. It has a convergent expansion `p(y) = ∑_{k ≥ 1} b_k y^k` with `(-1)^(k-1) b_k ≥ 0`.
* (c) `y = -R` is a singular point of `p`, and `p` is analytic for `|y| < R`. -/
theorem Shapes.critical_activity {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : Shapes d ι) (weight : ι → ℝ)
    (hw : ∀ i, 0 < weight i) :
    ((∀ (q : ℕ) (lmax : ℝ), 2 ≤ q → (∀ i, ((S.gas weight hw).nb (i, 0)).card ≤ q) → (∀ i, weight i ≤ lmax) →
        1 / (Real.exp 1 * q * lmax) ≤ (S.gas weight hw).R) ∧
      (S.gas weight hw).R * ∑ i, ((S.shape i).card : ℝ) * weight i ≤ 1 ∧
      ∀ s, 0 ≤ s → s < (S.gas weight hw).R → ∀ L, Pos (S.gas weight hw).inc (fun g => s * (S.gas weight hw).lam g) L) ∧
    ((∀ s, 0 ≤ s → s < (S.gas weight hw).R → ∀ (V : Finset (Site d)) (L : Finset (ι × Site d)), (∀ g ∈ L, S.poly g ⊆ V) →
        -Real.log (Xi (S.gas weight hw).inc (fun g => -(s * (S.gas weight hw).lam g)) L) ≤
          V.card * Real.log (1 / (1 - s / (S.gas weight hw).R))) ∧
      (∀ s, 0 ≤ s → s < (S.gas weight hw).R → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ y : ℂ, ‖y‖ ≤ s →
        ‖(S.gas weight hw).logZ (S.boxes n) y / (n : ℂ) ^ d - (S.gas weight hw).pressure y‖ ≤ ε) ∧
      ∃ b : ℕ → ℝ, b 0 = 0 ∧ (∀ k, 0 ≤ (-1) ^ k * b (k + 1)) ∧
        ∀ y : ℂ, ‖y‖ < (S.gas weight hw).R → HasSum (fun k => (b k : ℂ) * y ^ k) ((S.gas weight hw).pressure y)) ∧
    SingularPoint (S.gas weight hw).pressure (ball 0 (S.gas weight hw).R) (-((S.gas weight hw).R : ℂ)) ∧
      DifferentiableOn ℂ (S.gas weight hw).pressure (ball 0 (S.gas weight hw).R) := by
  set G := S.gas weight hw with hG
  obtain ⟨c, hc⟩ := S.fills
  obtain ⟨b, h0, -, h2, h3, -⟩ := G.pressure_series
  refine ⟨⟨fun q lmax hq2 hq hl => G.le_R hq2 hq hl, S.R_mul_sum_le weight hw, fun s hs0 hs L => G.pos_of_lt hs0 hs L⟩,
    ⟨fun s hs0 hs V L hL => G.neg_log_le hs0 hs L V fun g hg => hL g hg (S.mem_poly g),
      fun s hs0 hs ε hε => G.tendsto_logZ hc hs0 hs hε, b, h0, h2, h3⟩, G.singular.of_neg, ?_⟩
  have h4 : DifferentiableOn ℂ (fun z => -(-G.pressure (-(-z)))) (ball 0 G.R) :=
    (G.neg_pressure_differentiableOn.comp differentiable_neg.differentiableOn fun z hz => by
      rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hz).neg
  simpa only [neg_neg] using h4

/-! ### The critical activity for a set of particles -/

section ParticleActivity

variable (𝒢 : Particles d)

/-- The shapes of the particles: the particles with the first site `0`. -/
noncomputable def Particles.shapeSet : Finset (Finset (Site d)) := by
  classical
  exact (siteBall d 𝒢.bounded.choose).powerset.filter fun A => A ∈ 𝒢.carrier ∧ firstSite A = 0

lemma Particles.mem_shapeSet {A : Finset (Site d)} : A ∈ 𝒢.shapeSet ↔ A ∈ 𝒢.carrier ∧ firstSite A = 0 := by
  classical
  rw [Particles.shapeSet, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hc := 𝒢.conn A h.1
  have h0 : (0 : Site d) ∈ A := by have := firstSite_mem hc.1; rwa [h.2] at this
  exact hc.subset_siteBall h0 (𝒢.bounded.choose_spec A h.1)

/-- The particles are the translates of finitely many shapes. -/
noncomputable def Particles.shapes : Shapes d 𝒢.shapeSet where
  shape i := i.1
  nonempty i := (𝒢.conn _ (𝒢.mem_shapeSet.1 i.2).1).1
  first i := (𝒢.mem_shapeSet.1 i.2).2
  inj _ _ h := Subtype.ext h

/-- A particle is given by its shape and its first site. -/
noncomputable def Particles.shapeEquiv : 𝒢.shapeSet × Site d ≃ 𝒢.carrier where
  toFun g := ⟨tr g.2 g.1.1, 𝒢.invariant _ (𝒢.mem_shapeSet.1 g.1.2).1 g.2⟩
  invFun A := (⟨tr (-firstSite A.1) A.1, 𝒢.mem_shapeSet.2 ⟨𝒢.invariant _ A.2 _, by
    rw [firstSite_tr (𝒢.conn _ A.2).1, add_neg_cancel]⟩⟩, firstSite A.1)
  left_inv g := by
    have h1 : firstSite (tr g.2 g.1.1) = g.2 := 𝒢.shapes.firstSite_poly g
    refine Prod.ext (Subtype.ext ?_) h1
    show tr (-firstSite (tr g.2 g.1.1)) (tr g.2 g.1.1) = g.1.1
    rw [h1, tr_tr, add_neg_cancel, tr_zero]
  right_inv A := Subtype.ext (by
    show tr (firstSite A.1) (tr (-firstSite A.1) A.1) = A.1
    rw [tr_tr, neg_add_cancel, tr_zero])

/-- **The critical activity** (its modulus) of the particles with the weights `λ_A`: the supremum of all `s ≥ 0` for which `Ξ_S(-s λ) > 0` for every
finite set `S` of particles. -/
noncomputable def Particles.R (lam : Finset (Site d) → ℝ) : ℝ :=
  sSup {s | 0 ≤ s ∧ ∀ S : Finset 𝒢.carrier, 0 < Xi 𝒢.toGas.inc (fun A : 𝒢.carrier => -(s * lam A.1)) S}

/-- **The pressure** of the particles with the activities `y λ_A`: the sum of `c_m (y λ)^m` over the collections `m` with the first site `0`. -/
noncomputable def Particles.pressure (lam : Finset (Site d) → ℝ) (y : ℂ) : ℂ :=
  ∑' m : 𝒢.toGas.M0, (𝒢.toGas.coef m : ℂ) * mon (fun A : 𝒢.carrier => y * (lam A.1 : ℂ)) m

variable {𝒢} {lam : Finset (Site d) → ℝ} (hlam : ∀ A ∈ 𝒢.carrier, 0 < lam A) (hinv : ∀ a A, lam (tr a A) = lam A)

/-- The particles as a lattice gas. -/
noncomputable def Particles.lattice : LatticeGas d 𝒢.shapeSet :=
  𝒢.shapes.gas (fun i => lam i.1) fun i => hlam _ (𝒢.mem_shapeSet.1 i.2).1

lemma Particles.inc_shapeEquiv (g h : 𝒢.shapeSet × Site d) :
    𝒢.toGas.inc (𝒢.shapeEquiv.toEmbedding g) (𝒢.shapeEquiv.toEmbedding h) ↔ (Particles.lattice hlam).inc g h :=
  𝒢.shapes.inc_emb _ _ g h

include hinv in
lemma Particles.lam_shapeEquiv (g : 𝒢.shapeSet × Site d) : lam (𝒢.shapeEquiv.toEmbedding g).1 = (Particles.lattice hlam).lam g :=
  hinv g.2 g.1.1

/-- Every finite set of particles comes from a finite set of pairs of a shape and a site. -/
lemma Particles.exists_pairs (S : Finset 𝒢.carrier) : ∃ L : Finset (𝒢.shapeSet × Site d), L.map 𝒢.shapeEquiv.toEmbedding = S := by
  refine ⟨S.map 𝒢.shapeEquiv.symm.toEmbedding, ?_⟩
  ext A
  simp

include hinv in
lemma Particles.Xi_pairs (s : ℝ) (L : Finset (𝒢.shapeSet × Site d)) :
    Xi 𝒢.toGas.inc (fun A : 𝒢.carrier => -(s * lam A.1)) (L.map 𝒢.shapeEquiv.toEmbedding) =
      Xi (Particles.lattice hlam).inc (fun g => -(s * (Particles.lattice hlam).lam g)) L := by
  rw [Xi_map (inc := (Particles.lattice hlam).inc) 𝒢.shapeEquiv.toEmbedding (Particles.inc_shapeEquiv hlam)]
  exact Xi_congr fun g _ => by rw [Particles.lam_shapeEquiv hlam hinv]

include hinv in
lemma Particles.lnXi_pairs (y : ℂ) (L : Finset (𝒢.shapeSet × Site d)) :
    lnXi 𝒢.toGas.inc (L.map 𝒢.shapeEquiv.toEmbedding) (fun A : 𝒢.carrier => y * (lam A.1 : ℂ)) = (Particles.lattice hlam).logZ L y := by
  rw [lnXi_map (inc := (Particles.lattice hlam).inc) 𝒢.shapeEquiv.toEmbedding (Particles.inc_shapeEquiv hlam), LatticeGas.logZ]
  exact lnXi_congr fun g _ => by rw [Particles.lam_shapeEquiv hlam hinv]

include hinv in
lemma Particles.R_eq : 𝒢.R lam = (Particles.lattice hlam).R := by
  rw [Particles.R, LatticeGas.R]
  congr 1
  ext s
  refine and_congr_right fun _ => ⟨fun h L => ?_, fun h S => ?_⟩
  · rw [← Particles.Xi_pairs hlam hinv]; exact h _
  · obtain ⟨L, rfl⟩ := Particles.exists_pairs S
    rw [Particles.Xi_pairs hlam hinv]; exact h L

lemma SingularPoint.congr {p p' : ℂ → ℂ} {U : Set ℂ} {y₀ : ℂ} (hU : IsOpen U) (h : ∀ y ∈ U, p y = p' y) (hs : SingularPoint p U y₀) :
    SingularPoint p' U y₀ := by
  rintro ⟨q, hq, hf⟩
  refine hs ⟨q, hq, (hf.and_eventually self_mem_nhdsWithin).mono ?_⟩
  rintro y ⟨h1, h2⟩
  filter_upwards [h1, hU.mem_nhds h2] with z hz hzU
  rw [h z hzU, hz]

include hlam hinv in
/-- **The critical activity of a set of particles.** Let `𝒫` be a nonempty set of connected sets of sites with a bounded number of sites, invariant under
translations, and let invariant weights `λ_A > 0` be given for `A ∈ 𝒫`. Let `R` be the supremum of all `s ≥ 0` for which `Ξ_S(-s λ) > 0` for every finite set
`S ⊂ 𝒫`. Then `R > 0`.

* (a) `1 / (e q λ_max) ≤ R` if no weight is larger than `λ_max` and at most `q` particles, `q ≥ 2`, are incompatible with a given one, itself included.
  `R` times the sum of `λ_A` over the particles that contain the origin is at most one. For `0 ≤ s < R` every finite subset of `𝒫` is positive at `s λ`.
* (b) For `0 ≤ s < R` and every finite `V`, `-ln Ξ_V(-s λ) ≤ |V| ln (1 / (1 - s/R))`. The pressure `p(y) = lim |V|⁻¹ ln Ξ_V(y λ)` along cubic boxes exists for
  `|y| < R`, and the convergence is uniform for `|y| ≤ s`. It has a convergent expansion `p(y) = ∑_{k ≥ 1} b_k y^k` with `(-1)^(k-1) b_k ≥ 0`.
* (c) `y = -R` is a singular point of `p`, and `p` is analytic for `|y| < R`. -/
theorem Particles.critical_activity (hne : 𝒢.carrier.Nonempty) : 0 < 𝒢.R lam ∧
    ((∀ (q : ℕ) (lmax : ℝ), 2 ≤ q → (∀ (A : 𝒢.carrier) (S : Finset 𝒢.carrier), (∀ B ∈ S, inc A.1 B.1) → S.card ≤ q) →
        (∀ A ∈ 𝒢.carrier, lam A ≤ lmax) → 1 / (Real.exp 1 * q * lmax) ≤ 𝒢.R lam) ∧
      (∀ S : Finset 𝒢.carrier, (∀ A ∈ S, (0 : Site d) ∈ A.1) → 𝒢.R lam * ∑ A ∈ S, lam A.1 ≤ 1) ∧
      ∀ s, 0 ≤ s → s < 𝒢.R lam → ∀ S : Finset 𝒢.carrier, Pos 𝒢.toGas.inc (fun A : 𝒢.carrier => s * lam A.1) S) ∧
    ((∀ s, 0 ≤ s → s < 𝒢.R lam → ∀ V : Finset (Site d),
        -Real.log (Xi 𝒢.toGas.inc (fun A : 𝒢.carrier => -(s * lam A.1)) (𝒢.inBox V)) ≤ V.card * Real.log (1 / (1 - s / 𝒢.R lam))) ∧
      (∀ s, 0 ≤ s → s < 𝒢.R lam → ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (a : Site d) (y : ℂ), ‖y‖ ≤ s →
        ‖lnXi 𝒢.toGas.inc (𝒢.inBox (cubicBox a n)) (fun A : 𝒢.carrier => y * (lam A.1 : ℂ)) / ((cubicBox a n).card : ℂ) -
          𝒢.pressure lam y‖ ≤ δ) ∧
      ∃ b : ℕ → ℝ, b 0 = 0 ∧ (∀ k, 0 ≤ (-1) ^ k * b (k + 1)) ∧
        ∀ y : ℂ, ‖y‖ < 𝒢.R lam → HasSum (fun k => (b k : ℂ) * y ^ k) (𝒢.pressure lam y)) ∧
    SingularPoint (𝒢.pressure lam) (ball 0 (𝒢.R lam)) (-(𝒢.R lam : ℂ)) ∧ DifferentiableOn ℂ (𝒢.pressure lam) (ball 0 (𝒢.R lam)) := by
  classical
  have hnes : Nonempty 𝒢.shapeSet := by
    obtain ⟨A, hA⟩ := hne
    exact ⟨(𝒢.shapeEquiv.symm ⟨A, hA⟩).1⟩
  set G := Particles.lattice hlam with hG
  have hRe : 𝒢.R lam = G.R := Particles.R_eq hlam hinv
  have hpos : ∀ s, 0 ≤ s → s < G.R → ∀ S : Finset 𝒢.carrier, Pos 𝒢.toGas.inc (fun A : 𝒢.carrier => s * lam A.1) S := fun s hs0 hs S S' _ => by
    obtain ⟨L, rfl⟩ := Particles.exists_pairs S'
    rw [Particles.Xi_pairs hlam hinv]
    exact (G.mem_posSet_of_lt hs0 hs).2 L
  have hbd : ∀ s, 0 ≤ s → s < G.R → ∀ V : Finset (Site d),
      -Real.log (Xi 𝒢.toGas.inc (fun A : 𝒢.carrier => -(s * lam A.1)) (𝒢.inBox V)) ≤ V.card * Real.log (1 / (1 - s / G.R)) := fun s hs0 hs V => by
    obtain ⟨L, hL⟩ := Particles.exists_pairs (𝒢.inBox V)
    rw [← hL, Particles.Xi_pairs hlam hinv]
    refine G.neg_log_le hs0 hs L V fun g hg => ?_
    have h1 : 𝒢.shapeEquiv.toEmbedding g ∈ 𝒢.inBox V := by rw [← hL]; exact Finset.mem_map_of_mem _ hg
    exact (𝒢.mem_inBox.1 h1) (𝒢.shapes.mem_poly g)
  -- the limit, from the lemma on large systems with `r = s λ`
  have hlim : ∀ s, 0 ≤ s → s < G.R → ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (a : Site d) (y : ℂ), ‖y‖ ≤ s →
      ‖lnXi 𝒢.toGas.inc (𝒢.inBox (cubicBox a n)) (fun A : 𝒢.carrier => y * (lam A.1 : ℂ)) / ((cubicBox a n).card : ℂ) -
        𝒢.pressure lam y‖ ≤ δ := fun s hs0 hs δ hδ => by
    have habs : (fun A : 𝒢.carrier => s * |lam A.1|) = fun A : 𝒢.carrier => s * lam A.1 := by
      funext A; rw [abs_of_pos (hlam _ A.2)]
    have habs' : (fun A : 𝒢.carrier => -(s * |lam A.1|)) = fun A : 𝒢.carrier => -(s * lam A.1) := by
      funext A; rw [abs_of_pos (hlam _ A.2)]
    obtain ⟨-, -, h1⟩ := 𝒢.volume (r := fun A => s * |lam A|) (fun A => mul_nonneg hs0 (abs_nonneg _)) (fun a A => by rw [hinv])
      (fun L => by rw [habs]; exact hpos s hs0 hs L) (c := Real.log (1 / (1 - s / G.R))) fun a n => by
        rw [habs', mul_comm]; exact hbd s hs0 hs _
    obtain ⟨n₀, hn₀⟩ := h1 δ hδ
    refine ⟨n₀, fun n hn a y hy => ?_⟩
    exact hn₀ n hn a (fun A => y * (lam A : ℂ)) (fun a A => by rw [hinv]) fun A => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  -- the pressure is that of the lattice gas
  have hp : ∀ y ∈ ball (0 : ℂ) G.R, G.pressure y = 𝒢.pressure lam y := fun y hy => by
    have hy' : ‖y‖ < G.R := mem_ball_zero_iff.1 hy
    obtain ⟨c, hc⟩ := 𝒢.shapes.fills
    have hbox : ∀ n : ℕ, (𝒢.shapes.boxes n).map 𝒢.shapeEquiv.toEmbedding = 𝒢.inBox (cubicBox 0 n) := fun n => by
      ext A
      rw [Finset.mem_map, 𝒢.mem_inBox, cubicBox, tr_zero]
      constructor
      · rintro ⟨g, hg, rfl⟩; exact 𝒢.shapes.mem_boxes.1 hg
      · intro hA
        refine ⟨𝒢.shapeEquiv.symm A, 𝒢.shapes.mem_boxes.2 ?_, by simp⟩
        have h1 : 𝒢.shapes.poly (𝒢.shapeEquiv.symm A) = A.1 := congrArg Subtype.val (𝒢.shapeEquiv.apply_symm_apply A)
        rw [h1]; exact hA
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨n₀, h1⟩ := hlim ‖y‖ (norm_nonneg y) hy' (ε / 2) (half_pos hε)
    obtain ⟨n₁, h2⟩ := eventually_atTop.1 (G.tendsto_logZ hc (norm_nonneg y) hy' (half_pos hε))
    have h3 := h1 (max n₀ n₁) (le_max_left _ _) 0 y le_rfl
    have h4 := h2 (max n₀ n₁) (le_max_right _ _) y le_rfl
    rw [← hbox, Particles.lnXi_pairs hlam hinv, cubicBox, card_tr, card_boxSites, Nat.cast_pow] at h3
    rw [dist_eq_norm]
    calc ‖G.pressure y - 𝒢.pressure lam y‖ =
          ‖(G.logZ (𝒢.shapes.boxes (max n₀ n₁)) y / ((max n₀ n₁ : ℕ) : ℂ) ^ d - 𝒢.pressure lam y) -
            (G.logZ (𝒢.shapes.boxes (max n₀ n₁)) y / ((max n₀ n₁ : ℕ) : ℂ) ^ d - G.pressure y)‖ := by congr 1; ring
      _ ≤ ε / 2 + ε / 2 := (norm_sub_le _ _).trans (add_le_add h3 h4)
      _ = ε := by ring
  obtain ⟨b, h0, -, h2, h3, -⟩ := G.pressure_series
  rw [hRe]
  refine ⟨G.R_pos, ⟨fun q lmax hq2 hq hl => ?_, fun S hS => ?_, hpos⟩, ⟨hbd, hlim, b, h0, h2, fun y hy => ?_⟩,
    G.singular.of_neg.congr isOpen_ball hp, ?_⟩
  · -- the lower bound
    refine G.le_R hq2 (fun i => ?_) fun i => hl _ (𝒢.mem_shapeSet.1 i.2).1
    rw [← Finset.card_map 𝒢.shapeEquiv.toEmbedding]
    refine hq (𝒢.shapeEquiv.toEmbedding (i, 0)) _ fun B hB => ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hB
    exact (Particles.inc_shapeEquiv hlam (i, 0) g).2 ((G.mem_nb _ _).1 hg)
  · -- the upper bound: the particles in `S` exclude each other
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · rw [Finset.sum_empty, mul_zero]; exact zero_le_one
    have hW : 0 < ∑ A ∈ S, lam A.1 := Finset.sum_pos (fun A _ => hlam _ A.2) hSne
    rw [← le_div_iff₀ hW]
    refine le_of_forall_lt_imp_le_of_dense fun s hs => ?_
    rcases le_or_gt s 0 with hs0 | hs0
    · exact hs0.trans (by positivity)
    rw [le_div_iff₀ hW]
    have h4 := hpos s hs0.le hs S S Finset.Subset.rfl
    rw [Xi_clique 𝒢.toGas.refl 𝒢.toGas.symm fun A hA B hB => Or.inr ⟨0, hS A hA, 0, hS B hB, Or.inl rfl⟩, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at h4
    linarith
  · rw [← hp y (mem_ball_zero_iff.2 hy)]; exact h3 y hy
  · have h4 : DifferentiableOn ℂ (fun z => -(-G.pressure (-(-z)))) (ball 0 G.R) :=
      (G.neg_pressure_differentiableOn.comp differentiable_neg.differentiableOn fun z hz => by
        rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hz).neg
    refine DifferentiableOn.congr (f := fun z => -(-G.pressure (-(-z)))) h4 fun y hy => ?_
    rw [neg_neg, neg_neg]; exact (hp y hy).symm

end ParticleActivity

/-- The hard cubes in any finite `V` are a finite system of the lattice gas. -/
lemma hardCubes_eq_gas {l : ℕ} (hl : 0 < l) (V : Finset (Site d)) :
    ∃ Λ : Finset (Unit × Site d), ∀ z : ℂ, hardCubes l V z = (cubeGas d hl).Z Λ z := by
  obtain ⟨Λ, hΛ⟩ := (cubeShape d hl).exists_preimage (M := cubesIn l V) fun A hA => by
    obtain ⟨-, x, rfl⟩ := (mem_cubesIn hl).1 hA
    exact ⟨(), x, by show cube l x = tr x (cube l 0); rw [cube_tr, zero_add]⟩
  refine ⟨Λ, fun z => ?_⟩
  rw [hardCubes, cubeGas, (cubeShape d hl).Z_eq (fun _ => 1) (fun _ => one_pos) _ z (w := fun _ => z)
    fun g _ => by push_cast; rw [mul_one], hΛ]

/-- **The gas of hard `l`-cubes** on `Z^d`. With the critical activity `R_l > 0`: no partition function has a
zero with `|z| < R_l`, whatever the finite set `V`; `ln Ξ / |V|` converges to the pressure `p_l(z)` in large
boxes, uniformly for `|z| ≤ ρ < R_l`; the series `p_l(z) = z + ∑_{k≥2} b_k z^k` has coefficients of alternating
sign and the radius of convergence `R_l`; and `z = -R_l` is a singular point of `p_l`. -/
theorem hard_cubes (d : ℕ) {l : ℕ} (hl : 0 < l) : 0 < Rcube d l ∧
    (∀ (V : Finset (Site d)) (z : ℂ), ‖z‖ < Rcube d l → hardCubes l V z ≠ 0) ∧
    (∀ ρ, 0 ≤ ρ → ρ < Rcube d l → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ ρ →
      ∃ L : ℂ, Complex.exp L = hardCubes l (boxSites d n) z ∧
        ‖L / (n : ℂ) ^ d - (cubeGas d hl).pressure z‖ ≤ ε) ∧
    (∃ b : ℕ → ℝ, b 0 = 0 ∧ b 1 = 1 ∧ (∀ k, 0 ≤ (-1) ^ k * b (k + 1)) ∧
      (∀ z : ℂ, ‖z‖ < Rcube d l → HasSum (fun k => (b k : ℂ) * z ^ k) ((cubeGas d hl).pressure z)) ∧
      ∀ s, Rcube d l < s → ¬ Summable fun k => b k * s ^ k) ∧
    SingularPoint (cubeGas d hl).pressure (ball 0 (Rcube d l)) (-(Rcube d l : ℂ)) := by
  rw [← cubeGas_R hl]
  obtain ⟨c, hc⟩ := (cubeShape d hl).fills
  refine ⟨(cubeGas d hl).R_pos, fun V z hz => ?_, fun ρ hρ0 hρ ε hε => ?_, ?_,
    (cubeGas d hl).singular.of_neg⟩
  · obtain ⟨Λ, hΛ⟩ := hardCubes_eq_gas (d := d) hl V
    rw [hΛ]; exact (cubeGas d hl).Z_ne_zero Λ hz
  · filter_upwards [(cubeGas d hl).tendsto_logZ hc hρ0 hρ hε] with n hn z hz
    exact ⟨_, by rw [(cubeGas d hl).exp_logZ _ (hz.trans_lt hρ), hardCubes_box hl], hn z hz⟩
  · obtain ⟨b, h0, h1, h2, h3, h4⟩ := (cubeGas d hl).pressure_series
    refine ⟨b, h0, h1.trans ?_, h2, h3, h4⟩
    show ∑ _i : Unit, (1 : ℝ) = 1
    simp

/-- **The gas of clusters with exactly `X` sites**, at every temperature (`u = e^(-2K) > 0`).
With the critical activity `R_X(K) > 0`: `ln Ξ / |V|` converges in large boxes to a function `p(t^X)`,
uniformly for `|t^X| ≤ ρ < R_X(K)`; the series of `p` starts with `∑ u^|∂A|` over the shapes, has coefficients
of alternating sign and the radius of convergence `R_X(K)`; and `-R_X(K)` is a singular point of `p`. -/
theorem fixedVolume_pressure {X : ℕ} (hd : 0 < d) (hX : 0 < X) {u : ℝ} (hu : 0 < u) :
    0 < Rvolume d X hu ∧ ∃ p : ℂ → ℂ,
      (∀ ρ, 0 ≤ ρ → ρ < Rvolume d X hu → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, ‖t ^ X‖ ≤ ρ →
        ∃ L : ℂ, Complex.exp L = ensemble (boxSites d n) (fun B => B.card = X) t (u : ℂ) ∧
          ‖L / (n : ℂ) ^ d - p (t ^ X)‖ ≤ ε) ∧
      (∃ b : ℕ → ℝ, b 0 = 0 ∧ b 1 = ∑ A ∈ normalShapes d X, u ^ bdry A ∧
        (∀ k, 0 ≤ (-1) ^ k * b (k + 1)) ∧
        (∀ z : ℂ, ‖z‖ < Rvolume d X hu → HasSum (fun k => (b k : ℂ) * z ^ k) (p z)) ∧
        ∀ s, Rvolume d X hu < s → ¬ Summable fun k => b k * s ^ k) ∧
      SingularPoint p (ball 0 (Rvolume d X hu)) (-(Rvolume d X hu : ℂ)) := by
  have := nonempty_normalShapes d X hd hX
  obtain ⟨c, hc⟩ := (volumeShapes d X).fills
  refine ⟨(volumeGas d X hu).R_pos, (volumeGas d X hu).pressure, fun ρ hρ0 hρ ε hε => ?_, ?_,
    (volumeGas d X hu).singular.of_neg⟩
  · filter_upwards [(volumeGas d X hu).tendsto_logZ hc hρ0 hρ hε] with n hn t ht
    exact ⟨_, by rw [(volumeGas d X hu).exp_logZ _ (ht.trans_lt hρ), fixedVolume_eq_Z hu], hn _ ht⟩
  · obtain ⟨b, h0, h1, h2, h3, h4⟩ := (volumeGas d X hu).pressure_series
    refine ⟨b, h0, h1.trans ?_, h2, h3, h4⟩
    show ∑ i : normalShapes d X, u ^ bdry i.1 = _
    exact Finset.sum_coe_sort (normalShapes d X) fun A => u ^ bdry A

end Summary

/-! ## 16. The theorems in terms of the field

The same results, written directly for the Boltzmann weights as functions of the complex field `h`. -/

section Field

variable {d : ℕ}

/-- **Weight of the configuration** with the set `A` of reversed spins, relative to the one with all spins up:
`w_A(h) = exp (-2K |∂A| - 2h |A|)`. -/
noncomputable def weight (K : ℝ) (h : ℂ) (A : Finset (Site d)) : ℂ :=
  Complex.exp (-2 * K * bdry A - 2 * h * A.card)

open Classical in
/-- The sum of the weights of the configurations in `V` all of whose clusters have the property `p`. -/
noncomputable def XiOf (V : Finset (Site d)) (p : Finset (Site d) → Prop) (K : ℝ) (h : ℂ) : ℂ :=
  ∑ A ∈ V.powerset with ∀ B ∈ clusters A, p B, weight K h A

/-- `Ξ_V^{≤ n}(h)`: every cluster has at most `n` sites. -/
noncomputable def XiLe (V : Finset (Site d)) (n : ℕ) (K : ℝ) (h : ℂ) : ℂ :=
  XiOf V (fun B => B.card ≤ n) K h

/-- `Ξ_V^{= n}(h)`: every cluster has exactly `n` sites. -/
noncomputable def XiEq (V : Finset (Site d)) (n : ℕ) (K : ℝ) (h : ℂ) : ℂ :=
  XiOf V (fun B => B.card = n) K h

/-- **Weight of a cube** of side `l`: `z_l(h) = exp (-4dK l^(d-1) - 2h l^d)`. -/
noncomputable def cubeWeight (d l : ℕ) (K : ℝ) (h : ℂ) : ℂ :=
  Complex.exp (-4 * d * K * l ^ (d - 1) - 2 * h * l ^ d)

lemma XiOf_eq (V : Finset (Site d)) (p : Finset (Site d) → Prop) (K : ℝ) (h : ℂ) :
    XiOf V p K h = ensemble V p (Complex.exp (-2 * h)) (Real.exp (-2 * K) : ℂ) := by
  classical
  rw [XiOf, ensemble]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [weight, Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma XiLe_eq (V : Finset (Site d)) (n : ℕ) (K : ℝ) (h : ℂ) :
    XiLe V n K h = restricted V n (Complex.exp (-2 * h)) (Real.exp (-2 * K) : ℂ) := XiOf_eq V _ K h

/-! ### From the spins to the restricted ensemble -/

/-- The spins `s x = ±1` of the sites of `V`, continued by `+1` to all other sites. -/
noncomputable def plusOutside {V : Finset (Site d)} (s : V → ℤˣ) (x : Site d) : ℂ :=
  if hx : x ∈ V then (((s ⟨x, hx⟩ : ℤˣ) : ℤ) : ℂ) else 1

/-- The set of the reversed spins, `s x = -1`. -/
def reversed {V : Finset (Site d)} (s : V → ℤˣ) : Finset (Site d) :=
  (Finset.univ.filter fun x : V => s x = -1).map (Function.Embedding.subtype _)

/-- **Boltzmann factor** `exp (K ∑ s(x) s(y) + h ∑ s(x))` of the spins `s` in `V`; the first sum runs over the
nearest-neighbour bonds with at least one end in `V`. -/
noncomputable def boltzmann (V : Finset (Site d)) (K h : ℂ) (s : Site d → ℂ) : ℂ :=
  Complex.exp (K * bondSum V s + h * ∑ x ∈ V, s x)

lemma boltzmann_ne_zero (V : Finset (Site d)) (K h : ℂ) (s : Site d → ℂ) : boltzmann V K h s ≠ 0 :=
  Complex.exp_ne_zero _

open Classical in
/-- **Partition function of the Ising model in `V` with plus boundary condition**, restricted to the spin
configurations in which every cluster of reversed spins has the property `p`. -/
noncomputable def isingRestricted (V : Finset (Site d)) (p : Finset (Site d) → Prop) (K h : ℂ) : ℂ :=
  ∑ s : V → ℤˣ with ∀ B ∈ clusters (reversed s), p B, boltzmann V K h (plusOutside s)

lemma mem_reversed {V : Finset (Site d)} {s : V → ℤˣ} {x : Site d} :
    x ∈ reversed s ↔ ∃ hx : x ∈ V, s ⟨x, hx⟩ = -1 := by
  simp only [reversed, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]

lemma reversed_subset {V : Finset (Site d)} (s : V → ℤˣ) : reversed s ⊆ V := fun _ hx =>
  (mem_reversed.1 hx).1

lemma plusOutside_eq {V : Finset (Site d)} (s : V → ℤˣ) : plusOutside s = spin (reversed s) := by
  classical
  funext x
  rw [plusOutside, spin]
  by_cases hx : x ∈ V
  · rw [dite_eq_left hx]
    rcases Int.units_eq_one_or (s ⟨x, hx⟩) with h1 | h1
    · have h2 : x ∉ reversed s := fun h => by
        obtain ⟨_, h3⟩ := mem_reversed.1 h
        rw [h1] at h3; exact absurd h3 (by decide)
      rw [ite_eq_right h2, h1]; simp
    · rw [ite_eq_left (mem_reversed.2 ⟨hx, h1⟩), h1]; simp
  · rw [dite_eq_right hx, ite_eq_right fun h => hx (reversed_subset s h)]

/-- The Boltzmann factor of a configuration, relative to the one of all spins up, is `w_A(h)`. -/
lemma boltzmann_spin {V A : Finset (Site d)} (hA : A ⊆ V) (K : ℝ) (h : ℂ) :
    boltzmann V K h (spin A) = boltzmann V K h (fun _ => 1) * weight K h A := by
  rw [boltzmann, boltzmann, weight, bondSum_spin hA, sum_spin hA, ← Complex.exp_add]
  congr 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- **The restricted ensembles are the Ising model with a restriction on the clusters.** Take all
configurations of spins `±1` in `V`, with the spins outside equal to `+1`, in which every cluster of reversed
spins has the property `p`. The sum of their Boltzmann factors, divided by the factor of the configuration
with all spins up, is `XiOf V p K h`. -/
theorem isingRestricted_div (V : Finset (Site d)) (p : Finset (Site d) → Prop) (K : ℝ) (h : ℂ) :
    isingRestricted V p K h / boltzmann V K h (fun _ => 1) = XiOf V p K h := by
  classical
  rw [div_eq_iff (boltzmann_ne_zero _ _ _ _), isingRestricted, XiOf, Finset.sum_mul]
  refine Finset.sum_bij' (fun s _ => reversed s) (fun A _ => fun x => if x.1 ∈ A then -1 else 1) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨Finset.mem_powerset.2 (reversed_subset s), hs.2⟩
  · intro A hA
    rw [Finset.mem_filter] at hA ⊢
    have h1 : reversed (fun x : V => if x.1 ∈ A then (-1 : ℤˣ) else 1) = A := by
      ext x
      rw [mem_reversed]
      constructor
      · rintro ⟨hx, h2⟩
        by_contra h3
        rw [ite_eq_right h3] at h2; exact absurd h2 (by decide)
      · intro hx
        exact ⟨Finset.mem_powerset.1 hA.1 hx, ite_eq_left hx⟩
    rw [h1]; exact ⟨Finset.mem_univ _, hA.2⟩
  · intro s _
    funext x
    by_cases h1 : x.1 ∈ reversed s
    · obtain ⟨_, h2⟩ := mem_reversed.1 h1
      show (if x.1 ∈ reversed s then (-1 : ℤˣ) else 1) = s x
      rw [ite_eq_left h1]; exact h2.symm
    · show (if x.1 ∈ reversed s then (-1 : ℤˣ) else 1) = s x
      rw [ite_eq_right h1]
      rcases Int.units_eq_one_or (s x) with h2 | h2
      · exact h2.symm
      · exact absurd (mem_reversed.2 ⟨x.2, h2⟩) h1
  · intro A hA
    rw [Finset.mem_filter] at hA
    ext x
    show x ∈ reversed (fun x : V => if x.1 ∈ A then (-1 : ℤˣ) else 1) ↔ x ∈ A
    rw [mem_reversed]
    constructor
    · rintro ⟨hx, h2⟩
      by_contra h3
      rw [ite_eq_right h3] at h2; exact absurd h2 (by decide)
    · intro hx
      exact ⟨Finset.mem_powerset.1 hA.1 hx, ite_eq_left hx⟩
  · intro s _
    rw [plusOutside_eq, boltzmann_spin (reversed_subset s), mul_comm]

/-- **From the spins to the ensembles of Theorems 1 and 2.** `Ξ_V^{≤ n}(h)` is the partition function of the
Ising model in `V` with plus boundary condition, summed over the configurations whose clusters of reversed
spins have at most `n` sites, and divided by the Boltzmann factor of the configuration with all spins up;
likewise `Ξ_V^{= n}(h)` with clusters of exactly `n` sites. -/
theorem restricted_from_spins (V : Finset (Site d)) (n : ℕ) (K : ℝ) (h : ℂ) :
    isingRestricted V (fun B => B.card ≤ n) K h / boltzmann V K h (fun _ => 1) = XiLe V n K h ∧
    isingRestricted V (fun B => B.card = n) K h / boltzmann V K h (fun _ => 1) = XiEq V n K h :=
  ⟨isingRestricted_div V _ K h, isingRestricted_div V _ K h⟩

/-- Without a restriction the sum over the spins is the partition function `ising`. -/
theorem isingRestricted_true (V : Finset (Site d)) (K : ℝ) (h : ℂ) :
    isingRestricted V (fun _ => True) K h = ising V K h := by
  classical
  have h1 := isingRestricted_div V (fun _ => True) K h
  rw [div_eq_iff (boltzmann_ne_zero _ _ _ _)] at h1
  rw [h1, XiOf, ising, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun A hA => ?_
  · ext A; simp only [Finset.mem_filter, implies_true, and_true]
  · rw [mul_comm, ← boltzmann_spin (Finset.mem_powerset.1 hA)]; rfl

lemma cubeWeight_eq {l : ℕ} (hl : 0 < l) (hd : 0 < d) (K : ℝ) (h : ℂ) :
    cubeWeight d l K h = zCube d l (Complex.exp (-2 * h)) (Real.exp (-2 * K) : ℂ) := by
  have h1 : ((Real.exp (-2 * K) : ℝ) : ℂ) = Complex.exp (-2 * (K : ℂ)) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  rw [h1, zCube_eq_exp hl hd, cubeWeight]
  congr 1
  ring

/-- The weight of a cube as a cluster is `z_l(h)`. -/
lemma weight_cube {l : ℕ} (hl : 0 < l) (hd : 0 < d) (K : ℝ) (h : ℂ) (x : Site d) :
    weight K h (cube l x) = cubeWeight d l K h := by
  rw [cubeWeight_eq hl hd, ← zeta_cube l _ _ x, weight, zeta, Complex.ofReal_exp, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `L` is **the branch of `ln f` on `U` that vanishes for `Re h → ∞`**. -/
def IsLogBranch (U : Set ℂ) (f L : ℂ → ℂ) : Prop :=
  ContinuousOn L U ∧ (∀ h ∈ U, Complex.exp (L h) = f h) ∧ Tendsto L (comap Complex.re atTop) (𝓝 0)

/-- `F` is **the free energy per site** on `U`: `F = -lim |V|⁻¹ ln Ξ_V` along the cubic boxes
`V = {0, …, n-1}^d`, uniformly on `U`. Here `Ξ n` is the partition function of the `n`-th box, and `ln` is
the branch that vanishes for `Re h → ∞`. -/
def IsFreeEnergyPerSite (d : ℕ) (Ξ : ℕ → ℂ → ℂ) (U : Set ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ L : ℕ → ℂ → ℂ, (∀ n, IsLogBranch U (Ξ n) (L n)) ∧
    TendstoUniformlyOn (fun (n : ℕ) h => -(L n h / (n : ℂ) ^ d)) F atTop U

/-- The entire function `f` has **more than `N` zeros in `U`**, counted with multiplicity: for a family `s`
of more than `N` points of `U`, not necessarily different, the product of the factors `h - w`, `w ∈ s`,
divides `f`. -/
def MoreZerosThan (f : ℂ → ℂ) (U : Set ℂ) (N : ℝ) : Prop :=
  ∃ s : Multiset ℂ, N < s.card ∧ (∀ w ∈ s, w ∈ U) ∧
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ h, f h = E h * (s.map fun w => h - w).prod

/-- On a connected set that contains fields with arbitrarily large real part the branch is unique. -/
lemma IsLogBranch.unique {U : Set ℂ} {f L L' : ℂ → ℂ} (h : IsLogBranch U f L) (h' : IsLogBranch U f L')
    (hU : IsPreconnected U) (hinf : ∃ᶠ x : ℂ in comap Complex.re atTop, x ∈ U) : EqOn L L' U := by
  have h1 : ∀ᶠ x : ℂ in comap Complex.re atTop, ‖L x‖ < 1 := by
    have := h.2.2.norm; rw [norm_zero] at this; exact this.eventually (gt_mem_nhds one_pos)
  have h2 : ∀ᶠ x : ℂ in comap Complex.re atTop, ‖L' x‖ < 1 := by
    have := h'.2.2.norm; rw [norm_zero] at this; exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨x, hx, hx1, hx2⟩ := (hinf.and_eventually (h1.and h2)).exists
  have h3 : L x = L' x := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((h.2.1 x hx).trans (h'.2.1 x hx).symm)
    have h4 : n = 0 := by
      by_contra hn0
      have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h6 : ‖L x - L' x‖ = |(n : ℝ)| * (2 * Real.pi) := by
        rw [hn, add_sub_cancel_left]
        simp only [norm_mul, Complex.norm_intCast, Complex.norm_real, Complex.norm_I, mul_one,
          Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have h7 := norm_sub_le (L x) (L' x)
      have h8 := Real.pi_gt_three
      nlinarith
    rw [h4] at hn; simpa using hn
  exact Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hU h.1 h'.1
    (fun y hy => Subtype.ext ((h.2.1 y hy).trans (h'.2.1 y hy).symm)) hx h3

lemma tendsto_exp_field : Tendsto (fun h : ℂ => Complex.exp (-2 * h)) (comap Complex.re atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : (fun h : ℂ => ‖Complex.exp (-2 * h)‖) = (fun x : ℝ => Real.exp (-2 * x)) ∘ Complex.re := by
    funext h
    rw [Complex.norm_exp, Function.comp_apply]
    congr 1
    simp
  rw [h1]
  refine Tendsto.comp ?_ tendsto_comap
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))

/-- A logarithm in a disc in the plane of `t = e^(-2h)` gives the branch in the plane of the field. -/
lemma isLogBranch_of_disc {L f : ℂ → ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀) (hL : ContinuousOn L (ball 0 t₀))
    (h0 : L 0 = 0) (hexp : ∀ t ∈ ball (0 : ℂ) t₀, Complex.exp (L t) = f t) {U : Set ℂ}
    (hU : ∀ h ∈ U, Complex.exp (-2 * h) ∈ ball (0 : ℂ) t₀) :
    IsLogBranch U (fun h => f (Complex.exp (-2 * h))) fun h => L (Complex.exp (-2 * h)) := by
  refine ⟨hL.comp (by fun_prop) hU, fun h hh => hexp _ (hU h hh), ?_⟩
  have h1 : ContinuousAt L 0 := hL.continuousAt (isOpen_ball.mem_nhds (mem_ball_self ht₀))
  have h2 := h1.tendsto.comp tendsto_exp_field
  rwa [h0] at h2

/-- Locally uniform convergence in the disc gives uniform convergence on a smaller closed half-plane of the
field. -/
lemma tendstoUniformlyOn_field {G : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {t₀ t₁ : ℝ} (ht : t₁ < t₀)
    (h : TendstoLocallyUniformlyOn G F atTop (ball 0 t₀)) {U : Set ℂ}
    (hU : ∀ h ∈ U, ‖Complex.exp (-2 * h)‖ ≤ t₁) :
    TendstoUniformlyOn (fun n h => -G n (Complex.exp (-2 * h))) (fun h => -F (Complex.exp (-2 * h)))
      atTop U := by
  have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 h _
    (closedBall_subset_ball ht) (isCompact_closedBall (0 : ℂ) t₁)
  rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
  intro ε hε
  filter_upwards [h1 ε hε] with n hn x hx
  rw [dist_neg_neg]
  exact hn _ (mem_closedBall_zero_iff.2 (hU x hx))

/-- **Theorem 1 (a): the gas law in the field.** Let `d ≥ 1`, `l ≥ 1` and `0 < ρ < R_l`. There are `C` and `K₀`
such that for all `K ≥ K₀`, with `ε = C e^(-4K/l)`:

* if `|z_l(h)| ≤ ρ`, then `Ξ_V^{≤ l^d}(h) ≠ 0` and `|ln Ξ_V^{≤ l^d}(h) - ln Ξ_V^cubes(z_l(h))| ≤ ε |V|`, for every
  finite `V`;
* the free energies per site `F` and `F'` for the maximal sizes `l^d` and `l^d - 1` exist and are analytic,
  and `|F(h) + p_l(z_l(h))| ≤ ε`, `|F'(h)| ≤ ε`. -/
theorem gas_law_in_field {l : ℕ} (hd : 0 < d) (hl : 0 < l) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < Rcube d l) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ K ≥ K₀,
      (∀ V : Finset (Site d), (∀ h, ‖cubeWeight d l K h‖ ≤ ρ → XiLe V (l ^ d) K h ≠ 0) ∧
        ∃ L Lc : ℂ → ℂ, IsLogBranch {h | ‖cubeWeight d l K h‖ ≤ ρ} (XiLe V (l ^ d) K) L ∧
          IsLogBranch {h | ‖cubeWeight d l K h‖ ≤ ρ} (fun h => hardCubes l V (cubeWeight d l K h)) Lc ∧
          ∀ h, ‖cubeWeight d l K h‖ ≤ ρ → ‖L h - Lc h‖ ≤ C * Real.exp (-4 * K / l) * V.card) ∧
      ∃ F F' : ℂ → ℂ,
        IsFreeEnergyPerSite d (fun n => XiLe (boxSites d n) (l ^ d) K)
          {h | ‖cubeWeight d l K h‖ ≤ ρ} F ∧
        IsFreeEnergyPerSite d (fun n => XiLe (boxSites d n) (l ^ d - 1) K)
          {h | ‖cubeWeight d l K h‖ ≤ ρ} F' ∧
        DifferentiableOn ℂ F {h | ‖cubeWeight d l K h‖ < ρ} ∧
        DifferentiableOn ℂ F' {h | ‖cubeWeight d l K h‖ < ρ} ∧
        ∀ h, ‖cubeWeight d l K h‖ ≤ ρ →
          ‖F h + (cubeGas d hl).pressure (cubeWeight d l K h)‖ ≤ C * Real.exp (-4 * K / l) ∧
          ‖F' h‖ ≤ C * Real.exp (-4 * K / l) := by
  obtain ⟨ρ', h1, h2⟩ := exists_between hρ
  have hρ'0 : 0 < ρ' := hρ0.trans h1
  obtain ⟨C, K₀, hC, hfin⟩ := restricted_gas_law hl two_pos (isGap_two d hl) hρ'0 h2
  obtain ⟨C', K₀', hC', hinf⟩ := restricted_free_energy hl two_pos (isGap_two d hl) hρ'0 h2
  refine ⟨max C C', max K₀ K₀', lt_max_of_lt_left hC, fun K hK => ?_⟩
  have hrate : Real.exp (-2 * K * (2 : ℕ) / l) = Real.exp (-4 * K / l) := by
    congr 1; push_cast; ring
  set u : ℝ := Real.exp (-2 * K) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hEpos : 0 < Real.exp (-4 * K / l) := Real.exp_pos _
  obtain ⟨t₀, ht₀, hz⟩ := exists_radius (d := d) hl hρ'0 hu0
  obtain ⟨t₁, ht₁, hz₁⟩ := exists_radius (d := d) hl hρ0 hu0
  have hdisc := disc_eq (d := d) hl hu0 ht₀ hz
  have hw : ∀ h, cubeWeight d l K h = zCube d l (Complex.exp (-2 * h)) (u : ℂ) :=
    cubeWeight_eq hl hd K
  -- the half-plane of the field lies in the smaller disc
  have hX : l ^ d ≠ 0 := (pow_pos hl d).ne'
  have ht₁₀ : t₁ < t₀ := by
    have h3 := (mem_ball_iff_zCube (d := d) hl hu0 ht₀ hz ((t₁ : ℝ) : ℂ)).2 (by
      rw [norm_zCube l _ hu0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₁, hz₁]; exact h1)
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₁] at h3
  have hle : ∀ h, ‖cubeWeight d l K h‖ ≤ ρ → ‖Complex.exp (-2 * h)‖ ≤ t₁ := by
    intro h hh
    by_contra h3
    rw [not_le] at h3
    have hB : (0 : ℝ) < u ^ bdry (cube l (0 : Site d)) := pow_pos hu0 _
    have h4 : ρ < ‖cubeWeight d l K h‖ := by
      rw [hw, norm_zCube l _ hu0, ← hz₁, zCube_eq, zCube_eq]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h3 ht₁.le hX) hB
    linarith
  have hmem : ∀ h, ‖cubeWeight d l K h‖ ≤ ρ → Complex.exp (-2 * h) ∈ ball (0 : ℂ) t₀ := fun h hh =>
    mem_ball_zero_iff.2 ((hle h hh).trans_lt ht₁₀)
  have hexpd : Differentiable ℂ fun h : ℂ => Complex.exp (-2 * h) := by fun_prop
  constructor
  · intro V
    obtain ⟨δ, hδd, hδ0, hδ⟩ := hfin K ((le_max_left _ _).trans hK) V
    obtain ⟨Λ, hΛ⟩ := hardCubes_eq_gas (d := d) hl V
    refine ⟨fun h hh => ?_, ?_⟩
    · rw [XiLe_eq]
      exact (hδ _ (by rw [← hw]; exact hh.trans_lt h1)).1
    · set Lc : ℂ → ℂ := fun t => (cubeGas d hl).logZ Λ (zCube d l t (u : ℂ)) with hLc
      have hzd : Differentiable ℂ fun t : ℂ => zCube d l t (u : ℂ) := by
        unfold zCube; exact differentiable_zeta _ _
      have hzR : ∀ t ∈ ball (0 : ℂ) t₀, ‖zCube d l t (u : ℂ)‖ < (cubeGas d hl).R := fun t ht => by
        rw [cubeGas_R]; exact ((mem_ball_iff_zCube hl hu0 ht₀ hz t).1 ht).trans h2
      have hLcd : DifferentiableOn ℂ Lc (ball 0 t₀) :=
        ((cubeGas d hl).logZ_differentiableOn Λ).comp hzd.differentiableOn fun t ht =>
          mem_ball_zero_iff.2 (hzR t ht)
      have hLc0 : Lc 0 = 0 := by
        show (cubeGas d hl).logZ Λ (zCube d l (0 : ℂ) (u : ℂ)) = 0
        rw [zCube_eq, zero_pow hX, zero_mul, LatticeGas.logZ_zero]
      have hLcexp : ∀ t ∈ ball (0 : ℂ) t₀, Complex.exp (Lc t) = hardCubes l V (zCube d l t (u : ℂ)) :=
        fun t ht => by rw [hΛ, ← (cubeGas d hl).exp_logZ Λ (hzR t ht)]
      rw [hdisc] at hδd
      refine ⟨fun h => Lc (Complex.exp (-2 * h)) + δ (Complex.exp (-2 * h)),
        fun h => Lc (Complex.exp (-2 * h)), ?_, ?_, fun h hh => ?_⟩
      · have h3 := isLogBranch_of_disc (L := fun t => Lc t + δ t)
          (f := fun t => restricted V (l ^ d) t (u : ℂ)) ht₀ (hLcd.add hδd).continuousOn
          (by show Lc 0 + δ 0 = 0; rw [hLc0, hδ0, add_zero])
          (fun t ht => by
            rw [(hδ t ((mem_ball_iff_zCube hl hu0 ht₀ hz t).1 ht)).2.1, Complex.exp_add, hLcexp t ht])
          (U := {h | ‖cubeWeight d l K h‖ ≤ ρ}) hmem
        have h4 : XiLe V (l ^ d) K = fun h => restricted V (l ^ d) (Complex.exp (-2 * h)) (u : ℂ) :=
          funext fun h => XiLe_eq V _ K h
        rw [h4]; exact h3
      · have h3 := isLogBranch_of_disc (f := fun t => hardCubes l V (zCube d l t (u : ℂ))) ht₀
          hLcd.continuousOn hLc0 hLcexp (U := {h | ‖cubeWeight d l K h‖ ≤ ρ}) hmem
        have h4 : (fun h => hardCubes l V (cubeWeight d l K h)) =
            fun h => hardCubes l V (zCube d l (Complex.exp (-2 * h)) (u : ℂ)) :=
          funext fun h => by rw [hw]
        rw [h4]; exact h3
      · rw [add_sub_cancel_left]
        have h3 := (hδ (Complex.exp (-2 * h)) (by rw [← hw]; exact hh.trans_lt h1)).2.2
        rw [hrate] at h3
        refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hEpos.le
  · obtain ⟨F, F', ⟨L, hL, hLF⟩, ⟨L', hL', hLF'⟩, hFd, hF'd, hF⟩ := hinf K ((le_max_right _ _).trans hK)
    rw [hdisc] at hL hLF hL' hLF' hFd hF'd
    have hopen : ∀ h ∈ {h : ℂ | ‖cubeWeight d l K h‖ < ρ}, Complex.exp (-2 * h) ∈ ball (0 : ℂ) t₀ :=
      fun h hh => hmem h (le_of_lt hh)
    refine ⟨fun h => -F (Complex.exp (-2 * h)), fun h => -F' (Complex.exp (-2 * h)),
      ⟨fun n h => L n (Complex.exp (-2 * h)), fun n => ?_, ?_⟩,
      ⟨fun n h => L' n (Complex.exp (-2 * h)), fun n => ?_, ?_⟩,
      (hFd.comp hexpd.differentiableOn hopen).neg, (hF'd.comp hexpd.differentiableOn hopen).neg,
      fun h hh => ?_⟩
    · have h4 : XiLe (boxSites d n) (l ^ d) K =
          fun h => restricted (boxSites d n) (l ^ d) (Complex.exp (-2 * h)) (u : ℂ) :=
        funext fun h => XiLe_eq _ _ K h
      show IsLogBranch _ (XiLe (boxSites d n) (l ^ d) K) _
      rw [h4]
      exact isLogBranch_of_disc ht₀ (hL n).1.continuousOn (hL n).2.1 (hL n).2.2 hmem
    · exact tendstoUniformlyOn_field ht₁₀ hLF hle
    · have h4 : XiLe (boxSites d n) (l ^ d - 1) K =
          fun h => restricted (boxSites d n) (l ^ d - 1) (Complex.exp (-2 * h)) (u : ℂ) :=
        funext fun h => XiLe_eq _ _ K h
      show IsLogBranch _ (XiLe (boxSites d n) (l ^ d - 1) K) _
      rw [h4]
      exact isLogBranch_of_disc ht₀ (hL' n).1.continuousOn (hL' n).2.1 (hL' n).2.2 hmem
    · exact tendstoUniformlyOn_field ht₁₀ hLF' hle
    · obtain ⟨h3, h4, -⟩ := hF (Complex.exp (-2 * h)) (by rw [← hw]; exact hh.trans_lt h1)
      rw [hrate, ← hw] at h3
      rw [hrate] at h4
      have h5 : C' * Real.exp (-4 * K / l) ≤ max C C' * Real.exp (-4 * K / l) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hEpos.le
      constructor
      · have h6 : -F (Complex.exp (-2 * h)) + (cubeGas d hl).pressure (cubeWeight d l K h) =
            -(F (Complex.exp (-2 * h)) - (cubeGas d hl).pressure (cubeWeight d l K h)) := by ring
        rw [h6, norm_neg]; exact h3.trans h5
      · rw [norm_neg]; exact h4.trans h5

/-! ### Zeros in the field -/

/-- Zeros of a polynomial in `t = e^(-2h)` are zeros in the plane of the field, with their multiplicity. -/
lemma moreZeros_of_roots {P : Polynomial ℂ} {q : ℂ → Prop} [DecidablePred q] {U : Set ℂ} {N : ℝ}
    (hq : ∀ t, q t → ∃ h ∈ U, t = Complex.exp (-2 * h)) (hN : N < (P.roots.filter q).card) :
    MoreZerosThan (fun h => P.eval (Complex.exp (-2 * h))) U N := by
  classical
  set τ : ℂ → ℂ := fun h => Complex.exp (-2 * h) with hτ
  have hτd : Differentiable ℂ τ := by rw [hτ]; fun_prop
  have hch : ∀ t : ℂ, ∃ h : ℂ, q t → h ∈ U ∧ t = τ h := fun t => by
    by_cases h : q t
    · obtain ⟨v, hv, h1⟩ := hq t h; exact ⟨v, fun _ => ⟨hv, h1⟩⟩
    · exact ⟨0, fun h1 => absurd h1 h⟩
  choose σ hσ using hch
  set rin := P.roots.filter q with hrin
  set rout := P.roots.filter fun t => ¬ q t with hrout
  have hprodd : ∀ (s : Multiset ℂ) (f : ℂ → ℂ → ℂ), (∀ a ∈ s, Differentiable ℂ fun v => f v a) →
      Differentiable ℂ fun v => (s.map (f v)).prod := by
    intro s f
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (h a (Multiset.mem_cons_self a s)).mul (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))
  have hdsl : ∀ c, Differentiable ℂ (dslope τ c) := fun c => by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).2 hτd.differentiableOn
  refine ⟨rin.map σ, by rwa [Multiset.card_map], fun w hw => ?_,
    fun v => P.leadingCoeff * (rout.map fun a => τ v - a).prod *
      (rin.map fun a => dslope τ (σ a) v).prod, ?_, fun v => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hw
    exact (hσ a (Multiset.mem_filter.1 ha).2).1
  · exact ((differentiable_const _).mul (hprodd rout (fun v a => τ v - a) fun a _ => hτd.sub_const a)).mul
      (hprodd rin (fun v a => dslope τ (σ a) v) fun a _ => hdsl (σ a))
  · show P.eval (τ v) = _
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots]
    have h1 : (P.roots.map fun a => τ v - a).prod =
        (rin.map fun a => τ v - a).prod * (rout.map fun a => τ v - a).prod := by
      rw [← Multiset.prod_add, ← Multiset.map_add, hrin, hrout, Multiset.filter_add_not]
    have h2 : (rin.map fun a => τ v - a).prod =
        (rin.map fun a => v - σ a).prod * (rin.map fun a => dslope τ (σ a) v).prod := by
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun a ha => ?_
      have h3 := (hσ a (Multiset.mem_filter.1 ha).2).2
      have h4 := sub_smul_dslope τ (σ a) v
      rw [smul_eq_mul, ← h3] at h4
      exact h4.symm
    rw [h1, h2, Multiset.map_map]
    simp only [Function.comp_def]
    ring

/-- The local coordinate in the field: `t₁ e^(-v/X) = e^(-2h)` with `h = h₁ + v/(2X)`. For `|v - v₀| < 5/2 v₀` and `v₀ ≤ X δ / 2` the field
`h` is closer than `δ` to `h₁`, because `|v| < 7/2 v₀` and `|h - h₁| < 7 v₀ / (4X) ≤ 7/8 δ`. -/
lemma local_field {X : ℕ} (hX : 0 < X) {v₀ δ : ℝ} (hv₀ : 0 < v₀) (hδ : v₀ ≤ X * δ / 2) (h₁ : ℂ) {v : ℂ}
    (hv : v ∈ ball (v₀ : ℂ) (5 / 2 * v₀)) : ∃ h ∈ ball h₁ δ,
      Complex.exp (-2 * h₁) * Complex.exp (-v / X) = Complex.exp (-2 * h) := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  refine ⟨h₁ + v / (2 * X), ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, norm_mul, Complex.norm_ofNat,
      Complex.norm_natCast, div_lt_iff₀ (by positivity)]
    have h1 : ‖v‖ < 7 / 2 * v₀ := by
      have h2 := norm_add_le (v - v₀) (v₀ : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv₀] at h2
      have h3 := mem_ball.1 hv
      rw [dist_eq_norm] at h3
      linarith
    have h4 : 0 < X * δ := by linarith
    calc ‖v‖ < 7 / 2 * v₀ := h1
      _ ≤ 7 / 2 * (X * δ / 2) := by linarith
      _ ≤ δ * (2 * X) := by nlinarith
  · rw [← Complex.exp_add]
    congr 1
    field_simp
    ring

/-- **Theorem 1 (b): zeros at the critical points of the gas.** For every distance `δ > 0` there are `κ₀ > 0`,
independent of `K`, and `K₀` such that for all large cubic boxes `V`, all `K ≥ K₀` and **every** solution `h₁` of
`z_l(h₁) = -R_l`, the function `Ξ_V^{≤ l^d}(h)` has more than `κ₀ |V|` zeros with `|h - h₁| < δ`. -/
theorem zeros_in_field {l : ℕ} (hd : 0 < d) (hl : 0 < l) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ₀ > 0, ∃ K₀ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ K ≥ K₀, ∀ h₁ : ℂ,
      cubeWeight d l K h₁ = -(Rcube d l : ℂ) →
        MoreZerosThan (XiLe (boxSites d n) (l ^ d) K) (ball h₁ δ) (κ₀ * (n : ℝ) ^ d) := by
  classical
  have hX' : (0 : ℝ) < ((l ^ d : ℕ) : ℝ) := by exact_mod_cast pow_pos hl d
  have hv₀ : 0 < min 1 (((l ^ d : ℕ) : ℝ) * δ / 2) := lt_min one_pos (by positivity)
  obtain ⟨κ, hκ, K₀, h⟩ := restricted_zeros (d := d) hl hv₀ (min_le_left _ _)
  refine ⟨κ, hκ, K₀, h.mono fun n hn K hK h₁ hh₁ => ?_⟩
  rw [cubeWeight_eq hl hd] at hh₁
  have h1 := moreZeros_of_roots (U := ball h₁ δ) (fun t ht => by
    obtain ⟨v, hv, -, h2⟩ := ht
    obtain ⟨h, hh, h3⟩ := local_field (pow_pos hl d) hv₀ (min_le_right _ _) h₁ hv
    exact ⟨h, hh, h2.trans h3⟩) (hn K hK _ hh₁)
  have h2 : XiLe (boxSites d n) (l ^ d) K = fun h => (restricted (boxSites d n) (l ^ d)
      (Polynomial.X : Polynomial ℂ) (Polynomial.C (Real.exp (-2 * K) : ℂ))).eval (Complex.exp (-2 * h)) := by
    funext h
    rw [XiLe_eq, restricted, restricted, eval_ensemble]
  rw [h2]; exact h1

/-! ### Isolated reversed spins -/

/-- **Theorem 2 (a): isolated reversed spins.** For every `K`: `Ξ_V^{≤ 1}(h) = Ξ_V^cubes(z₁(h))`, the lattice gas
with nearest-neighbour exclusion; no zero for `|z₁(h)| < R₁`; the free energy per site is `-p₁(z₁(h))`; and for
every `δ` more than `κ₀ |V|` zeros closer than `δ` to every solution of `z₁(h) = -R₁`, with `κ₀` and the
size of the box independent of `K`. -/
theorem isolated_spins_in_field (hd : 0 < d) :
    (∀ (V : Finset (Site d)) (K : ℝ) (h : ℂ), XiLe V 1 K h = hardCubes 1 V (cubeWeight d 1 K h)) ∧
    (∀ (V : Finset (Site d)) (K : ℝ) (h : ℂ), ‖cubeWeight d 1 K h‖ < Rcube d 1 → XiLe V 1 K h ≠ 0) ∧
    (∀ K ρ : ℝ, 0 ≤ ρ → ρ < Rcube d 1 → IsFreeEnergyPerSite d (fun n => XiLe (boxSites d n) 1 K)
      {h | ‖cubeWeight d 1 K h‖ ≤ ρ} fun h => -(cubeGas d one_pos).pressure (cubeWeight d 1 K h)) ∧
    ∀ δ > 0, ∃ κ₀ > 0, ∀ᶠ n : ℕ in atTop, ∀ (K : ℝ) (h₁ : ℂ), cubeWeight d 1 K h₁ = -(Rcube d 1 : ℂ) →
      MoreZerosThan (XiLe (boxSites d n) 1 K) (ball h₁ δ) (κ₀ * (n : ℝ) ^ d) := by
  classical
  have hz1 : ∀ t u : ℂ, zCube d 1 t u = t * u ^ (2 * d) := by
    intro t u
    have h3 := bdry_cube (d := d) one_pos (0 : Site d)
    rw [one_mul, one_pow, mul_one] at h3
    rw [zCube_eq, h3, one_pow, pow_one]
  have hid : ∀ (V : Finset (Site d)) (K : ℝ) (h : ℂ),
      XiLe V 1 K h = hardCubes 1 V (cubeWeight d 1 K h) := fun V K h => by
    rw [XiLe_eq, isolated_spins, cubeWeight_eq one_pos hd, hz1]
  refine ⟨hid, fun V K h hh => by rw [hid]; exact (hard_cubes d one_pos).2.1 V _ hh, fun K ρ hρ0 hρ => ?_,
    fun δ hδ => ?_⟩
  · obtain ⟨c, hc⟩ := (cubeShape d one_pos).fills
    have hR : (cubeGas d one_pos).R = Rcube d 1 := cubeGas_R one_pos
    have hwt : Tendsto (cubeWeight d 1 K) (comap Complex.re atTop) (𝓝 0) := by
      have h1 : cubeWeight d 1 K = fun h => Complex.exp (-2 * h) * (Real.exp (-2 * K) : ℂ) ^ (2 * d) :=
        funext fun h => by rw [cubeWeight_eq one_pos hd, hz1]
      rw [h1]
      have := tendsto_exp_field.mul_const ((Real.exp (-2 * K) : ℂ) ^ (2 * d))
      rwa [zero_mul] at this
    have hwd : Continuous (cubeWeight d 1 K) := by unfold cubeWeight; fun_prop
    refine ⟨fun n h => (cubeGas d one_pos).logZ ((cubeShape d one_pos).boxes n) (cubeWeight d 1 K h),
      fun n => ⟨?_, fun h hh => ?_, ?_⟩, ?_⟩
    · refine ((cubeGas d one_pos).logZ_differentiableOn _).continuousOn.comp hwd.continuousOn
        fun h hh => ?_
      rw [mem_ball_zero_iff, hR]; exact lt_of_le_of_lt hh hρ
    · rw [(cubeGas d one_pos).exp_logZ _ (by rw [hR]; exact lt_of_le_of_lt hh hρ)]
      show _ = XiLe (boxSites d n) 1 K h
      rw [hid, hardCubes_box one_pos]
    · have h1 : ContinuousAt ((cubeGas d one_pos).logZ ((cubeShape d one_pos).boxes n)) 0 :=
        ((cubeGas d one_pos).logZ_differentiableOn _).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mem_ball_self (cubeGas d one_pos).R_pos))
      have h2 := h1.tendsto.comp hwt
      have h3 : (cubeGas d one_pos).logZ ((cubeShape d one_pos).boxes n) 0 = 0 := by
        exact LatticeGas.logZ_zero _ _
      rwa [h3] at h2
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(cubeGas d one_pos).tendsto_logZ hc hρ0 (by rw [hR]; exact hρ) (half_pos hε)] with
        n hn h hh
      rw [dist_neg_neg, dist_comm, dist_eq_norm]
      exact (hn _ hh).trans_lt (half_lt_self hε)
  · have hv₀ : 0 < min 1 (((1 : ℕ) : ℝ) * δ / 2) := lt_min one_pos (by positivity)
    obtain ⟨κ, hκ, h⟩ := isolated_spins_zeros (d := d) hv₀ (min_le_left _ _)
    refine ⟨κ, hκ, h.mono fun n hn K h₁ hh₁ => ?_⟩
    rw [cubeWeight_eq one_pos hd, hz1] at hh₁
    have h1 := moreZeros_of_roots (U := ball h₁ δ) (fun t ht => by
      obtain ⟨v, hv, -, h2⟩ := ht
      obtain ⟨h, hh, h3⟩ := local_field one_pos hv₀ (min_le_right _ _) h₁ hv
      refine ⟨h, hh, h2.trans ?_⟩
      rw [← h3, Nat.cast_one, div_one]) (hn _ _ hh₁)
    have h2 : XiLe (boxSites d n) 1 K = fun h => (restricted (boxSites d n) 1
        (Polynomial.X : Polynomial ℂ) (Polynomial.C (Real.exp (-2 * K) : ℂ))).eval
          (Complex.exp (-2 * h)) := by
      funext h
      rw [XiLe_eq, restricted, restricted, eval_ensemble]
    rw [h2]; exact h1

end Field

section FixedVolumeField

variable {d : ℕ}

/-! ### Clusters of a fixed volume -/

/-- `𝓡_n(K)`: the critical activity of the gas of all clusters with exactly `n` sites, each with the weight
`e^(-2K |∂A|)`. -/
noncomputable def Rfixed (d n : ℕ) (K : ℝ) : ℝ := Rvolume d n (Real.exp_pos (-2 * K))

lemma XiEq_eq (V : Finset (Site d)) (n : ℕ) (K : ℝ) (h : ℂ) :
    XiEq V n K h = ensemble V (fun B => B.card = n) (Complex.exp (-2 * h)) (Real.exp (-2 * K) : ℂ) :=
  XiOf_eq V _ K h

lemma exp_pow_field (n : ℕ) (h : ℂ) : Complex.exp (-2 * h) ^ n = Complex.exp (-2 * h * n) := by
  rw [← Complex.exp_nat_mul]; congr 1; ring

/-- **Theorem 2 (b): clusters with exactly `n` sites, at every temperature.** There is a number `𝓡_n(K) > 0`
such that `Ξ_V^{= n}(h) ≠ 0` for every finite `V` if `|e^(-2hn)| < 𝓡_n(K)`. The free energy per site exists and is
analytic in this region, uniformly for `|e^(-2hn)| ≤ ρ < 𝓡_n(K)`. At every point `h₁` with
`e^(-2 h₁ n) = -𝓡_n(K)` it is singular, and for every `δ > 0` there is `κ₀ > 0`, which may depend on `K`, such that
`Ξ_V^{= n}` has more than `κ₀ |V|` zeros with `|h - h₁| < δ` in all large cubic boxes. -/
theorem fixedVolume_in_field {n : ℕ} (hd : 0 < d) (hn : 0 < n) (K : ℝ) : 0 < Rfixed d n K ∧
    (∀ (V : Finset (Site d)) (h : ℂ), ‖Complex.exp (-2 * h * n)‖ < Rfixed d n K → XiEq V n K h ≠ 0) ∧
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {h | ‖Complex.exp (-2 * h * n)‖ < Rfixed d n K} ∧
      (∀ ρ, 0 ≤ ρ → ρ < Rfixed d n K → IsFreeEnergyPerSite d (fun m => XiEq (boxSites d m) n K)
        {h | ‖Complex.exp (-2 * h * n)‖ ≤ ρ} F) ∧
      ∀ h₁ : ℂ, Complex.exp (-2 * h₁ * n) = -(Rfixed d n K : ℂ) →
        SingularPoint F {h | ‖Complex.exp (-2 * h * n)‖ < Rfixed d n K} h₁ ∧
        ∀ δ > 0, ∃ κ₀ > 0, ∀ᶠ m : ℕ in atTop,
          MoreZerosThan (XiEq (boxSites d m) n K) (ball h₁ δ) (κ₀ * (m : ℝ) ^ d) := by
  classical
  have := nonempty_normalShapes d n hd hn
  have hu0 : 0 < Real.exp (-2 * K) := Real.exp_pos _
  set G := volumeGas d n hu0 with hG
  have hR : G.R = Rfixed d n K := rfl
  have hRpos : 0 < Rfixed d n K := G.R_pos
  obtain ⟨c, hc⟩ := (volumeShapes d n).fills
  set φ : ℂ → ℂ := fun h => Complex.exp (-2 * h * n) with hφ
  have hφd : Differentiable ℂ φ := by rw [hφ]; fun_prop
  have hφc : Continuous φ := hφd.continuous
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hφlim : Tendsto φ (comap Complex.re atTop) (𝓝 0) := by
    have h1 : φ = fun h => Complex.exp (-2 * h) ^ n := funext fun h => (exp_pow_field n h).symm
    rw [h1]
    have := tendsto_exp_field.pow n
    rwa [zero_pow hn.ne'] at this
  refine ⟨hRpos, fun V h hh => ?_, fun h => -G.pressure (φ h), ?_, fun ρ hρ0 hρ => ?_, fun h₁ hh₁ => ?_⟩
  · rw [XiEq_eq]
    exact fixedVolume_ne_zero hd hn hu0 V (by rw [exp_pow_field]; exact hh)
  · -- analytic
    have h1 : DifferentiableOn ℂ (fun h => -G.pressure (-(-φ h))) {h | ‖φ h‖ < Rfixed d n K} := by
      refine G.neg_pressure_differentiableOn.comp hφd.neg.differentiableOn fun h hh => ?_
      show -φ h ∈ ball (0 : ℂ) G.R
      rw [mem_ball_zero_iff, norm_neg]; exact hh
    simpa only [neg_neg] using h1
  · -- the limit
    refine ⟨fun m h => G.logZ ((volumeShapes d n).boxes m) (φ h), fun m => ⟨?_, fun h hh => ?_, ?_⟩, ?_⟩
    · refine (G.logZ_differentiableOn _).continuousOn.comp hφc.continuousOn fun h hh => ?_
      rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hh hρ
    · rw [G.exp_logZ _ (lt_of_le_of_lt hh hρ)]
      show _ = XiEq (boxSites d m) n K h
      rw [XiEq_eq, fixedVolume_eq_Z hu0, exp_pow_field]
    · have h1 : ContinuousAt (G.logZ ((volumeShapes d n).boxes m)) 0 :=
        (G.logZ_differentiableOn _).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mem_ball_self G.R_pos))
      have h2 := h1.tendsto.comp hφlim
      have h3 : G.logZ ((volumeShapes d n).boxes m) 0 = 0 := G.logZ_zero _
      rwa [h3] at h2
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [G.tendsto_logZ hc hρ0 hρ (half_pos hε)] with m hm h hh
      rw [dist_neg_neg, dist_comm, dist_eq_norm]
      exact (hm _ hh).trans_lt (half_lt_self hε)
  · have hRc : (Rfixed d n K : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
    constructor
    · -- the singular point
      set y₁ : ℂ := -(Rfixed d n K : ℂ) with hy₁
      have hy₁0 : y₁ ≠ 0 := neg_ne_zero.2 hRc
      have hφ₁ : φ h₁ = y₁ := hh₁
      let ψ : ℂ → ℂ := fun y => h₁ - Complex.log (y / y₁) / (2 * n)
      have hψ1 : ψ y₁ = h₁ := by simp [ψ, div_self hy₁0]
      have hψa : AnalyticAt ℂ ψ y₁ := by
        refine analyticAt_const.sub (AnalyticAt.div_const ?_)
        refine (analyticAt_id.div_const).clog ?_
        show y₁ / y₁ ∈ Complex.slitPlane
        rw [div_self hy₁0]; exact Complex.one_mem_slitPlane
      refine G.singular.of_neg.transport (φ := φ) (ψ := ψ) ?_ hψa hψ1 ?_ ?_ (c := -1) (by norm_num) fun h => by rw [neg_one_mul]
      · -- `φ` maps the region into the disc
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := hφc.tendsto h₁
          rw [hφ₁] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          rw [mem_ball_zero_iff]; exact hh
      · -- `ψ (φ h) = h` near `h₁`
        have h1 : ∀ᶠ h : ℂ in 𝓝 h₁, ‖-2 * (h - h₁) * (n : ℂ)‖ < Real.pi := by
          have h2 : Tendsto (fun h : ℂ => ‖-2 * (h - h₁) * (n : ℂ)‖) (𝓝 h₁) (𝓝 0) := by
            have h3 : Continuous fun h : ℂ => ‖-2 * (h - h₁) * (n : ℂ)‖ := by fun_prop
            have := h3.tendsto h₁
            simpa using this
          exact h2.eventually (gt_mem_nhds Real.pi_pos)
        filter_upwards [h1] with h hh
        have h2 : φ h / y₁ = Complex.exp (-2 * (h - h₁) * n) := by
          rw [← hφ₁, hφ]
          beta_reduce
          rw [← Complex.exp_sub]; congr 1; ring
        have h3 := (abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hh))
        show h₁ - Complex.log (φ h / y₁) / (2 * n) = h
        rw [h2, Complex.log_exp h3.1 h3.2.le]
        field_simp
        ring
      · -- `φ (ψ y) = y` near `y₁`
        filter_upwards [isOpen_ne.mem_nhds hy₁0] with y hy
        have h2 : -2 * ψ y * n = -2 * h₁ * n + Complex.log (y / y₁) := by
          show -2 * (h₁ - Complex.log (y / y₁) / (2 * n)) * n = _
          field_simp
          ring
        show Complex.exp (-2 * ψ y * n) = y
        rw [h2, Complex.exp_add, Complex.exp_log (div_ne_zero hy hy₁0)]
        have h3 : Complex.exp (-2 * h₁ * n) = y₁ := hφ₁
        rw [h3]; field_simp
    · intro δ hδ
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hv₀ : 0 < min 1 ((n : ℝ) * δ / 2) := lt_min one_pos (by positivity)
      obtain ⟨κ, hκ, h⟩ := fixedVolume_zeros hd hn hu0 hv₀ (min_le_left _ _)
      refine ⟨κ, hκ, h.mono fun m hm => ?_⟩
      have h1 := moreZeros_of_roots (U := ball h₁ δ) (fun t ht => by
        obtain ⟨v, hv, -, h2⟩ := ht
        obtain ⟨h, hh, h3⟩ := local_field hn hv₀ (min_le_right _ _) h₁ hv
        exact ⟨h, hh, h2.trans h3⟩) (hm (Complex.exp (-2 * h₁)) (by rw [exp_pow_field]; exact hh₁))
      have h2 : XiEq (boxSites d m) n K = fun h => (ensemble (boxSites d m) (fun B => B.card = n)
          (Polynomial.X : Polynomial ℂ) (Polynomial.C (Real.exp (-2 * K) : ℂ))).eval
            (Complex.exp (-2 * h)) := by
        funext h
        rw [XiEq_eq, eval_ensemble]
      rw [h2]; exact h1

/-- **Theorem 2 (c): the weight of the cube at the critical points.** For `n = l^d` the modulus
`e^(-4dK l^(d-1)) 𝓡_n(K)` of the weight of a cube at the points `h₁` of Theorem 2 (b) lies between
`R_l - N e^(-4K/l^(d+1))` and `R_l`, for all `K ≥ 0`; `N ≥ 0` depends only on `d` and `l`. -/
theorem Rfixed_bounds {l : ℕ} (hd : 0 < d) (hl : 0 < l) : ∃ N ≥ 0, ∀ K : ℝ, 0 ≤ K →
    Rcube d l - N * Real.exp (-4 * K / l ^ (d + 1)) ≤
        Real.exp (-4 * d * K * l ^ (d - 1)) * Rfixed d (l ^ d) K ∧
      Real.exp (-4 * d * K * l ^ (d - 1)) * Rfixed d (l ^ d) K ≤ Rcube d l := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  refine ⟨numOthers d l, Nat.cast_nonneg _, fun K hK => ?_⟩
  have h2 : bdry (cube l (0 : Site d)) = 2 * d * l ^ (d - 1) := by
    refine Nat.eq_of_mul_eq_mul_left hl ?_
    rw [bdry_cube hl]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  have h3 : Real.exp (-4 * d * K * l ^ (d - 1)) =
      Real.exp (-2 * K) ^ bdry (cube l (0 : Site d)) := by
    rw [h2, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : Real.exp (-4 * K / l ^ (d + 1)) = Real.exp (-2 * K * (2 : ℕ) / (l * l ^ d : ℕ)) := by
    congr 1; push_cast; field_simp; ring
  rw [h3, h4, mul_comm _ (Rfixed d (l ^ d) K)]
  refine ⟨le_Rvolume_mul (j := 2) hl (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith))
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (by push_cast; linarith) (Nat.cast_nonneg _))) (small_pow (d := d) (j := 2) hl K).1
    (isGap_two d hl), Rvolume_mul_le hl _⟩

/-- **The limits `K → ∞` and `l → ∞`**: the weight of the cube at the critical points of the gas of all clusters
with exactly `l^d` sites is at most `1 / (l^d ∑ e^(-2K κ(A)))`, `κ(A) = |∂A| - 2d l^(d-1)`, the sum over all
shapes `A` with `l^d` sites. -/
theorem Rfixed_le_shapes {l : ℕ} (hd : 0 < d) (hl : 0 < l) (K : ℝ) :
    Real.exp (-4 * d * K * l ^ (d - 1)) * Rfixed d (l ^ d) K *
      ((l : ℝ) ^ d * ∑ A ∈ normalShapes d (l ^ d),
        Real.exp (-2 * K * ((bdry A : ℝ) - 2 * d * (l : ℝ) ^ (d - 1)))) ≤ 1 := by
  have h1 := Rvolume_mul_sum_le hd (pow_pos hl d) (Real.exp_pos (-2 * K))
  refine le_trans (le_of_eq ?_) h1
  have h2 : ∀ A : Finset (Site d), Real.exp (-2 * K) ^ bdry A = Real.exp (-4 * d * K * l ^ (d - 1)) *
      Real.exp (-2 * K * ((bdry A : ℝ) - 2 * d * (l : ℝ) ^ (d - 1))) := fun A => by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  simp only [h2]
  rw [← Finset.mul_sum, Rfixed]
  push_cast
  ring

end FixedVolumeField

/-! ## 17. Check on a known answer: one dimension -/

section OneDimension

/-- Hard intervals on `Z`: two intervals of length `l` may neither overlap nor touch. -/
def incZ (l : ℕ) (a b : ℤ) : Prop := |a - b| ≤ l

lemma incZ_refl (l : ℕ) (a : ℤ) : incZ l a a := by simp [incZ]

lemma incZ_symm (l : ℕ) (a b : ℤ) (h : incZ l a b) : incZ l b a := by rwa [incZ, abs_sub_comm]

/-- The interval `{a, …, a+l-1}` as a cube of `Z^1`. -/
def interval {l : ℕ} (hl : 0 < l) : ℤ ↪ Finset (Site 1) :=
  ⟨fun a => cube l fun _ => a, fun a b h => by
    have := cube_injective hl h
    exact congrFun this 0⟩

lemma inc_interval {l : ℕ} (hl : 0 < l) (a b : ℤ) :
    inc (interval hl a) (interval hl b) ↔ incZ l a b := by
  show inc (cube l fun _ => a) (cube l fun _ => b) ↔ |a - b| ≤ l
  rw [abs_le]
  constructor
  · rintro (h | ⟨x, hx, y, hy, h⟩)
    · have h1 := congrFun (cube_injective hl h) 0
      beta_reduce at h1
      rw [h1]; constructor <;> omega
    · have h1 := mem_cube.1 hx 0
      have h2 := mem_cube.1 hy 0
      beta_reduce at h1 h2
      rcases h with rfl | ⟨i, h | h⟩
      · constructor <;> omega
      · have h3 := congrFun h 0
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp only [e, Pi.add_apply, Pi.single_eq_same] at h3
        constructor <;> omega
      · have h3 := congrFun h 0
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp only [e, Pi.sub_apply, Pi.single_eq_same] at h3
        constructor <;> omega
  · rintro ⟨h1, h2⟩
    right
    rcases le_or_gt a b with hab | hab
    · -- the last site of the left interval, or `b` itself
      rcases lt_or_ge b (a + l) with h3 | h3
      · refine ⟨fun _ => b, mem_cube.2 fun i => ⟨hab, h3⟩, fun _ => b,
          mem_cube.2 fun i => ⟨le_rfl, by omega⟩, Or.inl rfl⟩
      · refine ⟨fun _ => b - 1, mem_cube.2 fun i => ⟨by omega, by omega⟩, fun _ => b,
          mem_cube.2 fun i => ⟨le_rfl, by omega⟩, Or.inr ⟨0, Or.inl ?_⟩⟩
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp [e]
    · rcases lt_or_ge a (b + l) with h3 | h3
      · refine ⟨fun _ => a, mem_cube.2 fun i => ⟨le_rfl, by omega⟩, fun _ => a,
          mem_cube.2 fun i => ⟨hab.le, h3⟩, Or.inl rfl⟩
      · refine ⟨fun _ => a, mem_cube.2 fun i => ⟨le_rfl, by omega⟩, fun _ => a - 1,
          mem_cube.2 fun i => ⟨by omega, by omega⟩, Or.inr ⟨0, Or.inr ?_⟩⟩
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp [e]

lemma mem_posSet_one {l : ℕ} (hl : 0 < l) {s : ℝ} : s ∈ posSet 1 l ↔
    0 ≤ s ∧ ∀ L : Finset ℤ, 0 < Xi (incZ l) (fun _ => -s) L := by
  classical
  refine and_congr_right fun _ => ⟨fun h L => ?_, fun h L => ?_⟩
  · have h1 := h (L.image fun a _ => a)
    have h2 : (L.image fun a (_ : Fin 1) => a).image (cube l) = L.map (interval hl) := by
      rw [Finset.map_eq_image, Finset.image_image]; rfl
    rw [h2, Xi_map (interval hl) (inc_interval hl)] at h1
    exact h1
  · have h1 := h (L.image fun x => x 0)
    rw [← Xi_map (inc' := inc) (interval hl) (inc_interval hl) (fun _ => -s)] at h1
    have h2 : (L.image fun x => x 0).map (interval hl) = L.image (cube l) := by
      rw [Finset.map_eq_image, Finset.image_image]
      refine Finset.image_congr fun x _ => ?_
      show cube l (fun _ => x 0) = cube l x
      congr 1
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
    rwa [h2] at h1

/-- The transfer recursion: the last interval is absent or present. -/
lemma Xi_max (l : ℕ) (s : ℝ) {L : Finset ℤ} {m : ℤ} (hm : m ∈ L) (hmax : ∀ b ∈ L, b ≤ m) :
    Xi (incZ l) (fun _ => -s) L = Xi (incZ l) (fun _ => -s) (L.erase m) -
      s * Xi (incZ l) (fun _ => -s) ((L.erase m).filter fun b => b < m - l) := by
  classical
  conv_lhs => rw [← Finset.insert_erase hm, Xi_insert (incZ_refl l) (incZ_symm l) _
    (Finset.notMem_erase m L)]
  have h1 : far (incZ l) m (L.erase m) = (L.erase m).filter fun b => b < m - l := by
    ext b
    rw [mem_far, Finset.mem_filter]
    refine and_congr_right fun hb => ?_
    have h2 := hmax b (Finset.mem_of_mem_erase hb)
    rw [incZ, abs_of_nonneg (by linarith)]
    constructor <;> intro h <;> omega
  rw [h1]; ring

/-- `M^l (1 - M) ≤ l^l / (l+1)^(l+1)`: Bernoulli's inequality. -/
lemma pow_mul_one_sub_le {l : ℕ} (hl : 0 < l) {M : ℝ} (hM : 0 < M) :
    M ^ l * (1 - M) ≤ (l : ℝ) ^ l / ((l : ℝ) + 1) ^ (l + 1) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  set y : ℝ := l / ((l + 1) * M) with hy
  have hy0 : 0 < y := by positivity
  have h1 := one_add_mul_le_pow (a := y - 1) (by linarith) (l + 1)
  rw [add_sub_cancel] at h1
  push_cast at h1
  have h2 : y ^ (l + 1) = (l : ℝ) ^ (l + 1) / (((l : ℝ) + 1) ^ (l + 1) * M ^ (l + 1)) := by
    rw [hy, div_pow, mul_pow]
  have h3 : ((l : ℝ) + 1) * y = l / M := by rw [hy]; field_simp
  have h4 : (l : ℝ) / M - l ≤ (l : ℝ) ^ (l + 1) / (((l : ℝ) + 1) ^ (l + 1) * M ^ (l + 1)) := by
    rw [← h2]; linarith
  rw [le_div_iff₀ (by positivity)] at h4 ⊢
  have h5 : ((l : ℝ) / M - l) * (((l : ℝ) + 1) ^ (l + 1) * M ^ (l + 1)) =
      l * (M ^ l * (1 - M) * ((l : ℝ) + 1) ^ (l + 1)) := by
    rw [pow_succ M]; field_simp
  rw [h5, pow_succ (l : ℝ) l, mul_comm ((l : ℝ) ^ l)] at h4
  exact le_of_mul_le_mul_left h4 hl'

/-- **The critical activity of hard intervals on `Z`**: `R_l = l^l / (l+1)^(l+1)` in one dimension. This is
the known value (rods that occupy `l + 1` sites); `l = 1` is the lattice gas with nearest-neighbour
exclusion, whose pressure `ln ((1 + √(1 + 4z)) / 2)` has its singularity at `z = -1/4`. -/
theorem Rcube_one_dim {l : ℕ} (hl : 0 < l) :
    Rcube 1 l = (l : ℝ) ^ l / ((l : ℝ) + 1) ^ (l + 1) := by
  classical
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  set sc : ℝ := (l : ℝ) ^ l / ((l : ℝ) + 1) ^ (l + 1) with hsc
  have hsc0 : 0 < sc := by positivity
  refine le_antisymm ?_ (le_csSup (bddAbove_posSet 1 l) ((mem_posSet_one hl).2 ⟨hsc0.le, ?_⟩))
  · -- above `sc` some partition function is not positive
    refine csSup_le ⟨0, zero_mem_posSet 1 l⟩ fun s hs => ?_
    by_contra hcon
    rw [not_le] at hcon
    have hpos := ((mem_posSet_one hl).1 hs).2
    have hs0 : 0 < s := hsc0.trans hcon
    set δ : ℝ := s - sc with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    let f : ℕ → ℝ := fun n => Xi (incZ l) (fun _ => -s) (Finset.Ico (0 : ℤ) n)
    have hf : ∀ n, 0 < f n := fun n => hpos _
    have hrec : ∀ n, f (n + 1) = f n - s * f (n - l) := by
      intro n
      have h1 := Xi_max l s (L := Finset.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ)) (m := (n : ℤ))
        (Finset.mem_Ico.2 ⟨by omega, by push_cast; omega⟩)
        (fun b hb => by have := (Finset.mem_Ico.1 hb).2; push_cast at this; omega)
      have h2 : (Finset.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ)).erase (n : ℤ) = Finset.Ico (0 : ℤ) n := by
        ext b; rw [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Ico]; push_cast; omega
      have h3 : (Finset.Ico (0 : ℤ) n).filter (fun b => b < (n : ℤ) - l) =
          Finset.Ico (0 : ℤ) ((n - l : ℕ) : ℤ) := by
        ext b; rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]; omega
      rw [h2, h3] at h1
      exact h1
    have hdecay : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, f (n + 1) ≤ (1 - k * δ) * f n := by
      intro k
      induction k with
      | zero =>
        refine ⟨0, fun n _ => ?_⟩
        have := mul_pos hs0 (hf (n - l))
        rw [hrec]; push_cast; linarith
      | succ k ih =>
        obtain ⟨N, hN⟩ := ih
        set M : ℝ := 1 - k * δ with hM
        have hM0 : 0 < M := by
          have h1 := (hf (N + 1)).trans_le (hN N le_rfl)
          exact pos_of_mul_pos_left h1 (hf N).le
        refine ⟨N + l, fun n hn => ?_⟩
        have h1 : ∀ i, f (N + (n - l - N) + i) ≤ M ^ i * f (N + (n - l - N)) := by
          intro i
          induction i with
          | zero => simp
          | succ i ihi =>
            calc f (N + (n - l - N) + (i + 1)) ≤ M * f (N + (n - l - N) + i) :=
                  hN (N + (n - l - N) + i) (by omega)
              _ ≤ M * (M ^ i * f (N + (n - l - N))) := by gcongr
              _ = _ := by ring
        have h2 := h1 l
        have h3 : N + (n - l - N) = n - l := by omega
        have h4 : n - l + l = n := by omega
        rw [h3, h4] at h2
        have hMl : 0 < M ^ l := by positivity
        have h5 : f n / M ^ l ≤ f (n - l) := by rw [div_le_iff₀ hMl, mul_comm]; exact h2
        have h6 : 1 - s / M ^ l ≤ M - δ := by
          have h7 := pow_mul_one_sub_le hl hM0
          have hM1 : M ^ l ≤ 1 := pow_le_one₀ hM0.le (by
            rw [hM]; have : 0 ≤ (k : ℝ) * δ := by positivity
            linarith)
          have h8 : (1 - M + δ) * M ^ l ≤ s := by
            have h9 : δ * M ^ l ≤ δ := by nlinarith
            calc (1 - M + δ) * M ^ l = M ^ l * (1 - M) + δ * M ^ l := by ring
              _ ≤ sc + δ := add_le_add h7 h9
              _ = s := by rw [hδ]; ring
          have h9 : 1 - M + δ ≤ s / M ^ l := by rw [le_div_iff₀ hMl]; exact h8
          linarith
        calc f (n + 1) = f n - s * f (n - l) := hrec n
          _ ≤ f n - s * (f n / M ^ l) := by gcongr
          _ = (1 - s / M ^ l) * f n := by ring
          _ ≤ (M - δ) * f n := mul_le_mul_of_nonneg_right h6 (hf n).le
          _ = (1 - ((k + 1 : ℕ) : ℝ) * δ) * f n := by rw [hM]; push_cast; ring
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    obtain ⟨N, hN⟩ := hdecay k
    have h1 := (hf (N + 1)).trans_le (hN N le_rfl)
    have h2 : 0 < 1 - k * δ := pos_of_mul_pos_left h1 (hf N).le
    rw [div_lt_iff₀ hδ0] at hk
    linarith
  · -- at `sc` all partition functions are positive
    set c : ℝ := l / (l + 1) with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; linarith
    have hcs : sc = c ^ l * (1 - c) := by
      rw [hsc, hc, div_pow, pow_succ]; field_simp; ring
    have hstep : ∀ XF XM : ℝ, c ^ l * XF ≤ XM → c * XM ≤ XM - sc * XF := fun XF XM h => by
      have h7 : 0 ≤ 1 - c := by linarith
      rw [hcs]; nlinarith [mul_le_mul_of_nonneg_left h h7]
    have key : ∀ L : Finset ℤ, 0 < Xi (incZ l) (fun _ => -sc) L ∧ ∀ a : ℤ,
        c ^ (L.filter fun b => a ≤ b).card * Xi (incZ l) (fun _ => -sc) (L.filter fun b => b < a) ≤
          Xi (incZ l) (fun _ => -sc) L := by
      intro L
      induction L using Finset.strongInduction with
      | H L ih =>
        rcases L.eq_empty_or_nonempty with rfl | hne
        · simp [Xi_empty]
        set m := L.max' hne with hm
        have hmL : m ∈ L := L.max'_mem hne
        have hmax : ∀ b ∈ L, b ≤ m := fun b hb => L.le_max' b hb
        have hss : L.erase m ⊂ L := Finset.erase_ssubset hmL
        obtain ⟨h1, h2⟩ := ih (L.erase m) hss
        have h3 := Xi_max l sc hmL hmax
        set M := L.erase m with hM
        have h4 : (M.filter fun b => m - l ≤ b).card ≤ l := by
          have h5 : (M.filter fun b => m - l ≤ b) ⊆ Finset.Ico (m - l) m := by
            intro b hb
            obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hb
            have h8 := hmax b (Finset.mem_of_mem_erase h6)
            have h9 := Finset.ne_of_mem_erase h6
            exact Finset.mem_Ico.2 ⟨h7, by omega⟩
          refine (Finset.card_le_card h5).trans ?_
          rw [Int.card_Ico]; omega
        have h5 : c * Xi (incZ l) (fun _ => -sc) M ≤ Xi (incZ l) (fun _ => -sc) L := by
          have h6 : c ^ l * Xi (incZ l) (fun _ => -sc) (M.filter fun b => b < m - l) ≤
              Xi (incZ l) (fun _ => -sc) M := by
            refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0.le hc1 h4) ?_) (h2 (m - l))
            exact (ih _ (Finset.ssubset_of_subset_of_ssubset (Finset.filter_subset _ _) hss)).1.le
          rw [h3]
          exact hstep _ _ h6
        have hLpos : 0 < Xi (incZ l) (fun _ => -sc) L := (mul_pos hc0 h1).trans_le h5
        refine ⟨hLpos, fun a => ?_⟩
        rcases lt_or_ge m a with ha | ha
        · have h6 : (L.filter fun b => a ≤ b) = ∅ :=
            Finset.filter_eq_empty_iff.2 fun b hb => by have := hmax b hb; omega
          have h7 : (L.filter fun b => b < a) = L :=
            Finset.filter_true_of_mem fun b hb => by have := hmax b hb; omega
          rw [h6, h7]; simp
        · have h6 : (L.filter fun b => b < a) = M.filter fun b => b < a := by
            ext b
            rw [Finset.mem_filter, Finset.mem_filter, hM, Finset.mem_erase]
            constructor
            · rintro ⟨h7, h8⟩; exact ⟨⟨by omega, h7⟩, h8⟩
            · rintro ⟨⟨_, h7⟩, h8⟩; exact ⟨h7, h8⟩
          have h7 : (L.filter fun b => a ≤ b).card = (M.filter fun b => a ≤ b).card + 1 := by
            have h8 : (L.filter fun b => a ≤ b) = insert m (M.filter fun b => a ≤ b) := by
              ext b
              rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, hM, Finset.mem_erase]
              constructor
              · rintro ⟨h9, h10⟩
                by_cases h11 : b = m
                · exact Or.inl h11
                · exact Or.inr ⟨⟨h11, h9⟩, h10⟩
              · rintro (rfl | ⟨⟨_, h9⟩, h10⟩)
                · exact ⟨hmL, ha⟩
                · exact ⟨h9, h10⟩
            rw [h8, Finset.card_insert_of_notMem]
            rw [Finset.mem_filter, hM]
            exact fun h9 => Finset.notMem_erase m L h9.1
          rw [h6, h7, pow_succ]
          calc _ = c * (c ^ (M.filter fun b => a ≤ b).card *
                Xi (incZ l) (fun _ => -sc) (M.filter fun b => b < a)) := by ring
            _ ≤ c * Xi (incZ l) (fun _ => -sc) M := by gcongr; exact h2 a
            _ ≤ _ := h5
    exact fun L => (key L).1

/-- The lattice gas with nearest-neighbour exclusion on `Z` has the critical activity `-1/4`. -/
theorem Rcube_one_one : Rcube 1 1 = 1 / 4 := by
  rw [Rcube_one_dim one_pos]; norm_num

end OneDimension

end LatticeTheorem
