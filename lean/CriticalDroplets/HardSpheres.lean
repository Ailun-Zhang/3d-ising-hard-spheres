import Mathlib
import CriticalDroplets.Alexandrov

set_option linter.unusedSectionVars false

/-!
# The critical point of a gas of droplets is the critical point of hard spheres

Below the critical temperature of an Ising magnet the free energy per volume at a complex field `h`
has two values, `F` (long route, through the metastable states) and `F₀` (short route). For large
droplets a configuration is a region `Ω` of `R^d` with the weight `exp (-σ S(Ω) + μ V(Ω))`, `σ` the
interface tension, `μ = 2 M₀ |h|`. The two values differ by the stationary regions. This file derives

  `F₀ - F = pc / (2R)^d`   at the first field with   `Y = z (2R)^d = Yc`,

where `R` is the critical radius, `z` the weight of one droplet per volume, and `Yc`, `pc` the critical
activity and the critical pressure of hard spheres of unit diameter. The weight `z` drops out.

## What is assumed

Six premises, all of them physical (`critical_point_of_droplets`):

1. `TwoRoutes`: the ratio `Z/Z₀` of the two partition functions is the sum over the stationary regions,
   and `F₀ - F` is its logarithm per volume. This is the physics of the steepest descent. It is close to
   the result, see its documentation.
2. `EdgeSetting`: `F₀`, the critical radius, the barrier and the fluctuation factor of one droplet are
   analytic along the route in the plane of the field; the route starts where droplets are rare.
3. `StaysInDomain`: until the activity reaches `Yc`, `|Y| < |Yc|`.
4. `Transversal`: the activity passes `Yc` with a nonzero derivative.
5. `RegularBefore`: no singularity of `F` precedes the edge (extended analyticity).
6. `SingularAlong`: the edge is a singularity of `F`.

Everything else is proved: everything about hard spheres, for all `d ≥ 1`, and that the stationary
regions are unions of balls, for all `d ≥ 2` (Alexandrov's theorem, in `Alexandrov.lean`).

## Main theorems

* `hard_sphere_pressure` (part A): the thermodynamic limit exists for all complex `|Y| < |Yc|`; the
  signs of the Mayer coefficients alternate; the first singularity is at `Yc < 0`; `pc` is finite.
* `isDroplets_iff`, `positions_eq` (part B): the stationary regions with `k` components are the unions of
  `k` balls of radius `R = (d-1) σ/μ` with centres at distances larger than `2R`.
* `TwoRoutes.ratio_eq`, `free_energy_difference` (part C): `Z/Z₀ = Ξ(2R)`, `F₀ - F = p(Y) / (2R)^d`.
* `edge_is_critical_point` (part D): the edge is the first solution of `Y = Yc`.
* `critical_point_of_droplets`: the complete derivation. `critical_point_contact`: the same with one
  contact distance `D(h)` in the place of `2R`.
* Part E: `premises_consistent`, `edgePremises_hardSpheres`, `hard_rods` (`d = 1`: `p e^p = Y`,
  `Yc = -1/e`, `pc = -1`), and six examples which show that no main premise can be dropped.

## Dictionary

| here | physics |
|---|---|
| `Space d` | `R^d` |
| `conf D Λ k`, `confVol D Λ k` | configurations of `k` spheres of diameter `D` in `Λ`, their volume |
| `Xi D Λ z` | grand partition function at the activity `z` |
| `box d L` | the cube `[0, L)^d` |
| `IsPressure d D U p` | `p = lim (1/L^d) ln Ξ` on the set `U` of complex activities |
| `b d n`, `pressure d`, `Yc d`, `pc d` | `b_n`, `p(Y) = Σ b_n Y^n`, `Y_c`, `p_c` for unit diameter |
| `perimeter`, `energy σ μ`, `IsStationary σ μ` | surface, `σ S - μ V`, first variation zero |
| `IsDroplets σ μ x Ω` | `Ω` is stationary, its components have the centres of mass `x` |
| `action Ω` | `e(Ω)`, equal to `1` for one critical droplet; the weight is `exp (-w e)` |
| `R`, `w`, `a` | complex critical radius, barrier, fluctuation factor of one droplet; `z = a e^(-w)` |
| `γ`, `tE` | route in the plane of the complex field, `γ tE` is the edge |
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise

namespace HardSpheres

section

/-! ## A. Hard spheres -/

/-- Position space `R^d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Gas

variable {E : Type*} [PseudoMetricSpace E]

/-- Allowed configurations of `k` hard spheres of diameter `D` with centres in `Λ`: the centres are
farther apart than `D`. -/
def conf (D : ℝ) (Λ : Set E) (k : ℕ) : Set (Fin k → E) :=
  {x | (∀ i, x i ∈ Λ) ∧ ∀ i j, i ≠ j → D < dist (x i) (x j)}

/-- The same, but the spheres may touch. -/
def confTouch (D : ℝ) (Λ : Set E) (k : ℕ) : Set (Fin k → E) :=
  {x | (∀ i, x i ∈ Λ) ∧ ∀ i j, i ≠ j → D ≤ dist (x i) (x j)}

/-- Volume of the set of allowed configurations, `∫_{|x_i - x_j| > D} dx_1 ⋯ dx_k`. -/
noncomputable def confVol [MeasureSpace E] (D : ℝ) (Λ : Set E) (k : ℕ) : ℝ :=
  volume.real (conf D Λ k)

/-- Grand partition function at the complex activity `z`,
`Ξ = ∑_k z^k / k! ∫_{|x_i - x_j| > D} dx_1 ⋯ dx_k`. -/
noncomputable def Xi [MeasureSpace E] (D : ℝ) (Λ : Set E) (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k / (k.factorial : ℂ) * (confVol D Λ k : ℂ)

lemma conf_mono {D : ℝ} {A B : Set E} (h : A ⊆ B) (k : ℕ) : conf D A k ⊆ conf D B k :=
  fun _ hx => ⟨fun i => h (hx.1 i), hx.2⟩

/-- One centre at `x i`, the others outside the ball of radius `D` around it. -/
lemma mem_conf_succ {D : ℝ} {A : Set E} {k : ℕ} (i : Fin (k + 1)) (x : Fin (k + 1) → E) :
    x ∈ conf D A (k + 1) ↔
      x i ∈ A ∧ (fun j => x (i.succAbove j)) ∈ conf D (A \ closedBall (x i) D) k := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1 i, fun j => ⟨h1 _, ?_⟩, fun j l hjl => h2 _ _ fun h => hjl ?_⟩
    · rw [mem_closedBall, not_le]
      exact h2 _ _ (Fin.succAbove_ne i j)
    · exact Fin.succAbove_right_injective h
  · rintro ⟨h1, h2, h3⟩
    have key : ∀ j, D < dist (x (i.succAbove j)) (x i) := fun j => by
      have := (h2 j).2
      rwa [mem_closedBall, not_le] at this
    constructor
    · intro m
      rcases Fin.eq_self_or_eq_succAbove i m with h | ⟨j, h⟩
      · rw [h]; exact h1
      · rw [h]; exact (h2 j).1
    · intro m n hmn
      rcases Fin.eq_self_or_eq_succAbove i m with h | ⟨j, h⟩ <;>
        rcases Fin.eq_self_or_eq_succAbove i n with h' | ⟨l, h'⟩
      · exact absurd (h.trans h'.symm) hmn
      · rw [h, h', dist_comm]; exact key l
      · rw [h, h']; exact key j
      · rw [h, h']
        refine h3 j l fun hjl => hmn ?_
        rw [h, h', hjl]

variable [MeasureSpace E]

lemma measurableSet_conf [OpensMeasurableSpace E] [SecondCountableTopology E] (D : ℝ) {Λ : Set E}
    (hΛ : MeasurableSet Λ) (k : ℕ) : MeasurableSet (conf D Λ k) := by
  have h : conf D Λ k = (⋂ i, {x : Fin k → E | x i ∈ Λ}) ∩
      ⋂ i, ⋂ j, {x : Fin k → E | i ≠ j → D < dist (x i) (x j)} := by
    ext x; simp [conf]
  rw [h]
  refine (MeasurableSet.iInter fun i => measurable_pi_apply i hΛ).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using
      measurableSet_lt measurable_const ((measurable_pi_apply i).dist (measurable_pi_apply j))

variable [SigmaFinite (volume : Measure E)]

lemma volume_conf_le (D : ℝ) (Λ : Set E) (k : ℕ) : volume (conf D Λ k) ≤ volume Λ ^ k := by
  calc volume (conf D Λ k) ≤ volume (Set.pi univ fun _ : Fin k => Λ) :=
        measure_mono fun x hx i _ => hx.1 i
    _ = volume Λ ^ k := by rw [volume_pi_pi]; simp

lemma volume_conf_ne_top {D : ℝ} {Λ : Set E} (hv : volume Λ ≠ ∞) (k : ℕ) :
    volume (conf D Λ k) ≠ ∞ :=
  ((volume_conf_le D Λ k).trans_lt (ENNReal.pow_lt_top hv.lt_top)).ne

lemma confVol_nonneg (D : ℝ) (Λ : Set E) (k : ℕ) : 0 ≤ confVol D Λ k := measureReal_nonneg

lemma confVol_le {D : ℝ} {Λ : Set E} (hv : volume Λ ≠ ∞) (k : ℕ) :
    confVol D Λ k ≤ volume.real Λ ^ k := by
  have h := ENNReal.toReal_mono (ENNReal.pow_ne_top hv) (volume_conf_le D Λ k)
  rwa [ENNReal.toReal_pow] at h

lemma confVol_zero (D : ℝ) (Λ : Set E) : confVol D Λ 0 = 1 := by
  have h : conf D Λ 0 = univ := by
    ext x; simp [conf]
  rw [confVol, h, measureReal_def, volume_pi, Measure.pi_univ]
  simp

lemma confVol_empty (D : ℝ) (k : ℕ) : confVol D (∅ : Set E) (k + 1) = 0 := by
  have h : conf D (∅ : Set E) (k + 1) = ∅ := by
    ext x
    simp only [conf, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro h; exact absurd (h 0) (by simp)
  rw [confVol, h, measureReal_empty]

/-- The series of the grand partition function converges absolutely for every activity. -/
lemma summable_Xi {D : ℝ} {Λ : Set E} (hv : volume Λ ≠ ∞) (r : ℝ) :
    Summable fun k : ℕ => |r| ^ k / (k.factorial : ℝ) * confVol D Λ k := by
  refine Summable.of_nonneg_of_le (fun k => by have := confVol_nonneg D Λ k; positivity)
    (fun k => ?_) (Real.summable_pow_div_factorial (|r| * volume.real Λ))
  calc |r| ^ k / (k.factorial : ℝ) * confVol D Λ k ≤ |r| ^ k / (k.factorial : ℝ) * volume.real Λ ^ k :=
        mul_le_mul_of_nonneg_left (confVol_le hv k) (by positivity)
    _ = (|r| * volume.real Λ) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring

lemma hasSum_Xi {D : ℝ} {Λ : Set E} (hv : volume Λ ≠ ∞) (z : ℂ) :
    HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ) * (confVol D Λ k : ℂ)) (Xi D Λ z) := by
  refine Summable.hasSum (Summable.of_norm ?_)
  refine (summable_Xi (D := D) hv ‖z‖).congr fun k => ?_
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (confVol_nonneg D Λ k), abs_norm]

/-- **The grand partition function in a region of finite volume is entire in the activity.** -/
theorem Xi_differentiable {D : ℝ} {Λ : Set E} (hv : volume Λ ≠ ∞) :
    Differentiable ℂ (Xi D Λ) := by
  intro z₀
  have hd : DifferentiableOn ℂ (fun z => ∑' k : ℕ, z ^ k / (k.factorial : ℂ) * (confVol D Λ k : ℂ))
      (ball 0 (‖z₀‖ + 1)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_Xi (D := D) hv (‖z₀‖ + 1)) (fun k => ?_) isOpen_ball (fun k z hz => ?_)
    · exact ((differentiable_id.pow k).div_const _ |>.mul_const _).differentiableOn
    · rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (confVol_nonneg D Λ k)]
      have hz' : ‖z‖ ≤ |‖z₀‖ + 1| := by
        rw [mem_ball_zero_iff] at hz
        exact hz.le.trans (le_abs_self _)
      have := confVol_nonneg D Λ k
      gcongr
  exact hd.differentiableAt (isOpen_ball.mem_nhds (by simp))

lemma Xi_zero (D : ℝ) (Λ : Set E) : Xi D Λ 0 = 1 := by
  rw [Xi, tsum_eq_single 0]
  · simp [confVol_zero]
  · intro k hk; simp [hk]

lemma Xi_empty (D : ℝ) (z : ℂ) : Xi D (∅ : Set E) z = 1 := by
  rw [Xi, tsum_eq_single 0]
  · simp [confVol_zero]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [confVol_empty]

/-! ### One particle integrated out -/

section Fubini

variable [OpensMeasurableSpace E] [SecondCountableTopology E]

lemma measurableSet_conf_diff (D : ℝ) {A S : Set E} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (k : ℕ) : MeasurableSet {p : E × (Fin k → E) |
      p.1 ∈ A ∩ S ∧ p.2 ∈ conf D (A \ closedBall p.1 D) k} := by
  have h : {p : E × (Fin k → E) | p.1 ∈ A ∩ S ∧ p.2 ∈ conf D (A \ closedBall p.1 D) k} =
      (Prod.fst ⁻¹' (A ∩ S) ∩ Prod.snd ⁻¹' conf D A k) ∩
        ⋂ i, {p : E × (Fin k → E) | D < dist (p.2 i) p.1} := by
    ext p
    simp only [conf, mem_ofPred_eq, Set.mem_sdiff, mem_closedBall, not_le, mem_inter_iff, mem_preimage,
      mem_iInter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, fun i => (h2 i).1, h3⟩, fun i => (h2 i).2⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, fun i => ⟨h2 i, h4 i⟩, h3⟩
  rw [h]
  refine ((measurable_fst (hA.inter hS)).inter (measurable_snd (measurableSet_conf D hA k))).inter
    (MeasurableSet.iInter fun i => measurableSet_lt measurable_const ?_)
  exact ((measurable_pi_apply i).comp measurable_snd).dist measurable_fst

lemma measurable_volume_conf (D : ℝ) {A : Set E} (hA : MeasurableSet A) (k : ℕ) :
    Measurable fun y => volume (conf D (A \ closedBall y D) k) := by
  have h := measurable_measure_prodMk_left (ν := (volume : Measure (Fin k → E)))
    (s := {p : E × (Fin k → E) | p.2 ∈ conf D (A \ closedBall p.1 D) k}) ?_
  · exact h
  · have h : {p : E × (Fin k → E) | p.2 ∈ conf D (A \ closedBall p.1 D) k} =
        Prod.snd ⁻¹' conf D A k ∩ ⋂ i, {p : E × (Fin k → E) | D < dist (p.2 i) p.1} := by
      ext p
      simp only [conf, mem_ofPred_eq, Set.mem_sdiff, mem_closedBall, not_le, mem_inter_iff,
        mem_preimage, mem_iInter]
      exact ⟨fun h => ⟨⟨fun i => (h.1 i).1, h.2⟩, fun i => (h.1 i).2⟩,
        fun h => ⟨fun i => ⟨h.1.1 i, h.2 i⟩, h.1.2⟩⟩
    rw [h]
    exact (measurable_snd (measurableSet_conf D hA k)).inter
      (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
        (((measurable_pi_apply i).comp measurable_snd).dist measurable_fst))

/-- The centre number `i` lies in `S`: integrate over its position. -/
lemma volume_conf_at (D : ℝ) {A S : Set E} (hA : MeasurableSet A) (hS : MeasurableSet S) (k : ℕ)
    (i : Fin (k + 1)) :
    volume {x | x ∈ conf D A (k + 1) ∧ x i ∈ S} =
      ∫⁻ y in A ∩ S, volume (conf D (A \ closedBall y D) k) := by
  have hT := measurableSet_conf_diff D hA hS k
  have h1 : {x | x ∈ conf D A (k + 1) ∧ x i ∈ S} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => E) i) ⁻¹'
        {p : E × (Fin k → E) | p.1 ∈ A ∩ S ∧ p.2 ∈ conf D (A \ closedBall p.1 D) k} := by
    ext x
    have h := mem_conf_succ (D := D) (A := A) i x
    simp only [mem_ofPred_eq, mem_preimage]
    rw [h]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [h1, (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => E) i).measure_preimage
    hT.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hT,
    ← lintegral_indicator (hA.inter hS)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ A ∩ S
  · rw [indicator_of_mem hy]
    congr 1
    ext x
    simp only [mem_preimage, mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  · rw [indicator_of_notMem hy]
    have : Prod.mk y ⁻¹' {p : E × (Fin k → E) | p.1 ∈ A ∩ S ∧
        p.2 ∈ conf D (A \ closedBall p.1 D) k} = ∅ := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hy h.1
    rw [this, measure_empty]

lemma volume_conf_succ (D : ℝ) {A : Set E} (hA : MeasurableSet A) (k : ℕ) :
    volume (conf D A (k + 1)) = ∫⁻ y in A, volume (conf D (A \ closedBall y D) k) := by
  have h := volume_conf_at D hA MeasurableSet.univ k 0
  simpa using h

/-- **Removal of a small block.** If no two points of `S` are farther apart than `D`, at most one
centre lies in `S`. -/
lemma volume_conf_block {D : ℝ} {A S : Set E} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hSD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (k : ℕ) :
    volume (conf D A (k + 1)) = volume (conf D (A \ S) (k + 1)) +
      (k + 1 : ℕ) * ∫⁻ y in A ∩ S, volume (conf D ((A \ S) \ closedBall y D) k) := by
  have h1 : conf D A (k + 1) = conf D (A \ S) (k + 1) ∪
      ⋃ i, {x | x ∈ conf D A (k + 1) ∧ x i ∈ S} := by
    ext x
    simp only [mem_union, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hx
      by_cases h : ∃ i, x i ∈ S
      · obtain ⟨i, hi⟩ := h
        exact Or.inr ⟨i, hx, hi⟩
      · push Not at h
        exact Or.inl ⟨fun i => ⟨hx.1 i, h i⟩, hx.2⟩
    · rintro (h | ⟨i, h, -⟩)
      · exact conf_mono sdiff_subset _ h
      · exact h
  have hm : ∀ i : Fin (k + 1), MeasurableSet {x | x ∈ conf D A (k + 1) ∧ x i ∈ S} := fun i =>
    (measurableSet_conf D hA _).inter (measurable_pi_apply i hS)
  have h2 : Disjoint (conf D (A \ S) (k + 1)) (⋃ i, {x | x ∈ conf D A (k + 1) ∧ x i ∈ S}) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [mem_iUnion, mem_ofPred_eq] at hx'
    obtain ⟨i, -, hi⟩ := hx'
    exact (hx.1 i).2 hi
  have h3 : Pairwise (Function.onFun Disjoint
      fun i : Fin (k + 1) => {x | x ∈ conf D A (k + 1) ∧ x i ∈ S}) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨hx, hi⟩ ⟨-, hj⟩
    exact absurd (hx.2 i j hij) (not_lt.2 (hSD _ hi _ hj))
  rw [h1, measure_union h2 (MeasurableSet.iUnion hm), measure_iUnion h3 hm, tsum_fintype]
  congr 1
  rw [Finset.sum_congr rfl fun i _ => volume_conf_at D hA hS k i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  refine setLIntegral_congr_fun (hA.inter hS) fun y hy => ?_
  have : A \ closedBall y D = (A \ S) \ closedBall y D := by
    ext x
    simp only [Set.mem_sdiff, mem_closedBall, not_le]
    exact ⟨fun h => ⟨⟨h.1, fun hx => absurd h.2 (not_lt.2 (hSD x hx y hy.2))⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  simp only [this]

lemma volume_diff_ne_top {A : Set E} (hv : volume A ≠ ∞) (B : Set E) : volume (A \ B) ≠ ∞ :=
  measure_ne_top_of_subset sdiff_subset hv

lemma integrableOn_confVol {D : ℝ} {A B : Set E} (hA : MeasurableSet A) (hv : volume A ≠ ∞)
    (hvB : volume B ≠ ∞) (k : ℕ) :
    IntegrableOn (fun y => confVol D (A \ closedBall y D) k) B := by
  refine Measure.integrableOn_of_bounded (M := volume.real A ^ k) hvB
    (measurable_volume_conf D hA k).ennreal_toReal.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (confVol_nonneg _ _ _)]
  exact (confVol_le (volume_diff_ne_top hv _) k).trans
    (pow_le_pow_left₀ measureReal_nonneg (measureReal_mono sdiff_subset hv) k)

lemma toReal_lintegral_conf {D : ℝ} {A : Set E} (hA : MeasurableSet A) (hv : volume A ≠ ∞)
    (B : Set E) (k : ℕ) :
    (∫⁻ y in B, volume (conf D (A \ closedBall y D) k)).toReal =
      ∫ y in B, confVol D (A \ closedBall y D) k :=
  (integral_toReal (measurable_volume_conf D hA k).aemeasurable
    (Eventually.of_forall fun _ => (volume_conf_ne_top (volume_diff_ne_top hv _) k).lt_top)).symm

lemma confVol_succ (D : ℝ) {A : Set E} (hA : MeasurableSet A) (hv : volume A ≠ ∞) (k : ℕ) :
    confVol D A (k + 1) = ∫ y in A, confVol D (A \ closedBall y D) k := by
  rw [confVol, measureReal_def, volume_conf_succ D hA k, toReal_lintegral_conf hA hv]

lemma confVol_block {D : ℝ} {A S : Set E} (hA : MeasurableSet A) (hv : volume A ≠ ∞)
    (hS : MeasurableSet S) (hSD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (k : ℕ) :
    confVol D A (k + 1) = confVol D (A \ S) (k + 1) +
      (k + 1) * ∫ y in A ∩ S, confVol D ((A \ S) \ closedBall y D) k := by
  have h := volume_conf_block hA hS hSD k
  have h1 := volume_conf_ne_top (D := D) hv (k + 1)
  have h2 := volume_conf_ne_top (D := D) (volume_diff_ne_top hv S) (k + 1)
  have h3 : ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ y in A ∩ S, volume (conf D ((A \ S) \ closedBall y D) k)
      ≠ ∞ := by
    intro h3
    rw [h3, add_top] at h
    exact h1 h
  rw [confVol, measureReal_def, h, ENNReal.toReal_add h2 h3, ENNReal.toReal_mul,
    toReal_lintegral_conf (hA.diff hS) (volume_diff_ne_top hv S), ENNReal.toReal_natCast]
  push_cast
  rfl

end Fubini

end Gas

/-! ### Touching spheres and scaling -/

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

lemma volume_dist_eq_zero [Nontrivial E] (D : ℝ) {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    volume {x : Fin k → E | dist (x i) (x j) = D} = 0 := by
  have hs : Function.Surjective
      ((LinearMap.proj i : (Fin k → E) →ₗ[ℝ] E) - (LinearMap.proj j : (Fin k → E) →ₗ[ℝ] E)) := by
    intro y
    refine ⟨Pi.single i y, ?_⟩
    simp [Pi.single_eq_of_ne hij.symm]
  have hm : MeasurableSet {y : E | ‖y‖ = D}ᶜ :=
    (measurableSet_eq_fun measurable_norm measurable_const).compl
  have h1 : ∀ᵐ y : E ∂volume, y ∈ {y : E | ‖y‖ = D}ᶜ := by
    have h2 : {y : E | ‖y‖ = D} = sphere 0 D := by ext y; simp
    rw [h2]
    exact measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume (0 : E) D)
  have h3 := (ae_comp_linearMap_mem_iff _ (volume : Measure (Fin k → E)) (volume : Measure E)
    hs hm).2 h1
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h3] with x hx hx'
  apply hx
  simpa [dist_eq_norm] using hx'

/-- **Touching configurations are a null set**: `|x_i - x_j| ≥ D` and `|x_i - x_j| > D` give the same
configuration integrals. -/
theorem confTouch_ae_eq [Nontrivial E] (D : ℝ) (Λ : Set E) (k : ℕ) :
    confTouch D Λ k =ᵐ[volume] conf D Λ k := by
  have h : ∀ᵐ x : Fin k → E ∂volume, ∀ i j, i ≠ j → dist (x i) (x j) ≠ D := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun x hx => absurd hij hx
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_dist_eq_zero (E := E) D hij)]
        with x hx _ using hx
  filter_upwards [h] with x hx
  refine ⟨fun hc => ⟨hc.1, fun i j hij => ?_⟩, fun hc => ⟨hc.1, fun i j hij => ?_⟩⟩
  · exact lt_of_le_of_ne (hc.2 i j hij) (hx i j hij).symm
  · exact (hc.2 i j hij).le

theorem volume_confTouch [Nontrivial E] (D : ℝ) (Λ : Set E) (k : ℕ) :
    volume.real (confTouch D Λ k) = confVol D Λ k := by
  rw [confVol, measureReal_def, measure_congr (confTouch_ae_eq D Λ k), measureReal_def]

lemma conf_eq_smul {D c : ℝ} (hc : 0 < c) (Λ : Set E) (k : ℕ) :
    conf D Λ k = c • conf (D / c) (c⁻¹ • Λ) k := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => forall_congr' fun j =>
    imp_congr_right fun _ => ?_)
  · rw [Pi.smul_apply, smul_mem_smul_set_iff₀ (inv_ne_zero hc.ne')]
  · rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, norm_inv, Real.norm_eq_abs, abs_of_pos hc,
      div_lt_iff₀ hc]
    constructor
    · intro h; rw [mul_comm, mul_inv_cancel_left₀ hc.ne']; exact h
    · intro h; rwa [mul_comm, mul_inv_cancel_left₀ hc.ne'] at h

lemma confVol_scaling {D c : ℝ} (hc : 0 < c) (Λ : Set E) (k : ℕ) :
    confVol D Λ k = (c ^ Module.finrank ℝ E) ^ k * confVol (D / c) (c⁻¹ • Λ) k := by
  rw [confVol, conf_eq_smul hc, measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hc _), confVol, measureReal_def,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm k, pow_mul]

/-- **Scaling of the grand partition function.** Spheres of diameter `D` in `Λ` at the activity `z`
are spheres of diameter `D / c` in `Λ / c` at the activity `z c^d`. -/
theorem Xi_scaling {D c : ℝ} (hc : 0 < c) (Λ : Set E) (z : ℂ) :
    Xi D Λ z = Xi (D / c) (c⁻¹ • Λ) (z * (c : ℂ) ^ Module.finrank ℝ E) := by
  rw [Xi, Xi]
  refine tsum_congr fun k => ?_
  rw [confVol_scaling hc, mul_pow]
  push_cast
  ring

lemma confVol_translate (D : ℝ) (Λ : Set E) (a : E) (k : ℕ) :
    confVol D ((fun y => y + a) ⁻¹' Λ) k = confVol D Λ k := by
  have h : conf D ((fun y => y + a) ⁻¹' Λ) k = (fun x : Fin k → E => x + fun _ => a) ⁻¹'
      conf D Λ k := by
    ext x; simp [conf]
  rw [confVol, h, measureReal_def, measure_preimage_add_right, confVol, measureReal_def]

end Haar

end

section

/-! ## A, continued. The pressure exists; its first singularity lies at a negative activity

The proof removes small pieces from the region one after the other. If no two points of `S` are
farther apart than `D`, at most one centre lies in `S`, and (`confVol_block`)

  `Ξ[A] = Ξ[A \ S] + z ∫_{A ∩ S} Ξ[(A \ S) \ B(y, D)] dy`.

With `z = -t` this is a recursion for the ratios `ρ(A, S) = Ξ[A \ S] / Ξ[A]` as power series in `t`:
`ρ(A, S) = 1 / (1 - t q)`, `q = ∫_{A ∩ S} ρ(A \ S, B(y, D)) dy`. All coefficients are therefore
nonnegative, they grow with the region `A`, and they obey a bound that does not depend on `A`. -/

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The partition function `Ξ[A]` at the activity `-t` as a formal power series in `t`. -/
noncomputable def gas (D : ℝ) (A : Set E) : PowerSeries ℝ :=
  PowerSeries.mk fun k => (-1) ^ k * confVol D A k / (k.factorial : ℝ)

/-- The ratio `Ξ[A \ S] / Ξ[A]` at the activity `-t` as a formal power series in `t`. -/
noncomputable def rho (D : ℝ) (A S : Set E) : PowerSeries ℝ := gas D (A \ S) * (gas D A)⁻¹

lemma coeff_gas (D : ℝ) (A : Set E) (k : ℕ) :
    PowerSeries.coeff k (gas D A) = (-1) ^ k * confVol D A k / (k.factorial : ℝ) := by
  rw [gas, PowerSeries.coeff_mk]

lemma constantCoeff_gas (D : ℝ) (A : Set E) : PowerSeries.constantCoeff (gas D A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_gas, confVol_zero]; simp

lemma gas_mul_inv (D : ℝ) (A : Set E) : gas D A * (gas D A)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_gas]; exact one_ne_zero)

lemma gas_inv_mul (D : ℝ) (A : Set E) : (gas D A)⁻¹ * gas D A = 1 :=
  PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_gas]; exact one_ne_zero)

lemma gas_mul_rho (D : ℝ) (A S : Set E) : gas D A * rho D A S = gas D (A \ S) := by
  rw [rho, mul_left_comm, gas_mul_inv, mul_one]

lemma rho_empty (D : ℝ) (A : Set E) : rho D A ∅ = 1 := by rw [rho, sdiff_empty, gas_mul_inv]

lemma rho_union (D : ℝ) (A S T : Set E) : rho D A (S ∪ T) = rho D A S * rho D (A \ S) T := by
  rw [rho, rho, rho, ← sdiff_sdiff]
  calc gas D ((A \ S) \ T) * (gas D A)⁻¹
      = gas D ((A \ S) \ T) * (gas D A)⁻¹ * (gas D (A \ S) * (gas D (A \ S))⁻¹) := by
        rw [gas_mul_inv, mul_one]
    _ = _ := by ring

lemma coeff_zero_rho (D : ℝ) (A S : Set E) : PowerSeries.coeff 0 (rho D A S) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, rho, map_mul, PowerSeries.constantCoeff_inv,
    constantCoeff_gas, constantCoeff_gas]
  norm_num

lemma integrableOn_coeff_gas {D : ℝ} {A B : Set E} (hA : MeasurableSet A) (hv : volume A ≠ ∞)
    (hvB : volume B ≠ ∞) (k : ℕ) :
    IntegrableOn (fun y => PowerSeries.coeff k (gas D (A \ closedBall y D))) B := by
  simp only [coeff_gas]
  exact ((integrableOn_confVol hA hv hvB k).const_mul _).div_const _

lemma integrableOn_coeff_rho {D : ℝ} {A B : Set E} (hA : MeasurableSet A) (hv : volume A ≠ ∞)
    (hvB : volume B ≠ ∞) (k : ℕ) :
    IntegrableOn (fun y => PowerSeries.coeff k (rho D A (closedBall y D))) B := by
  simp only [rho, PowerSeries.coeff_mul]
  exact integrable_finsetSum _ fun p _ => (integrableOn_coeff_gas hA hv hvB p.1).mul_const _

/-- `∫_B ρ(A, B(y, D)) dy`, coefficient by coefficient. -/
noncomputable def insertion (D : ℝ) (A B : Set E) : PowerSeries ℝ :=
  PowerSeries.mk fun m => ∫ y in B, PowerSeries.coeff m (rho D A (closedBall y D))

lemma coeff_insertion (D : ℝ) (A B : Set E) (m : ℕ) : PowerSeries.coeff m (insertion D A B) =
    ∫ y in B, PowerSeries.coeff m (rho D A (closedBall y D)) := by
  rw [insertion, PowerSeries.coeff_mk]

lemma coeff_gas_mul_insertion {D : ℝ} {A B : Set E} (hA : MeasurableSet A) (hv : volume A ≠ ∞)
    (hvB : volume B ≠ ∞) (m : ℕ) :
    PowerSeries.coeff m (gas D A * insertion D A B) =
      ∫ y in B, PowerSeries.coeff m (gas D (A \ closedBall y D)) := by
  have h : ∀ y, PowerSeries.coeff m (gas D (A \ closedBall y D)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff p.1 (gas D A) *
        PowerSeries.coeff p.2 (rho D A (closedBall y D)) := fun y => by
    rw [← gas_mul_rho D A, PowerSeries.coeff_mul]
  simp only [h]
  rw [PowerSeries.coeff_mul, integral_finsetSum _ fun p _ =>
    (integrableOn_coeff_rho hA hv hvB p.2).const_mul _]
  exact Finset.sum_congr rfl fun p _ => by rw [coeff_insertion, integral_const_mul]

/-- **The recursion**: `ρ(A, S) = 1 + t q ρ(A, S)` for a small piece `S`. -/
lemma rho_block {D : ℝ} {A S : Set E} (hA : MeasurableSet A) (hv : volume A ≠ ∞)
    (hS : MeasurableSet S) (hSD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    rho D A S = 1 + PowerSeries.X * (insertion D (A \ S) (A ∩ S) * rho D A S) := by
  have hA' : MeasurableSet (A \ S) := hA.diff hS
  have hv' := volume_diff_ne_top hv S
  have hvS : volume (A ∩ S) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hv
  -- the block identity as an identity of power series
  have h1 : gas D A = gas D (A \ S) -
      PowerSeries.X * (gas D (A \ S) * insertion D (A \ S) (A ∩ S)) := by
    ext n
    rw [map_sub]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_gas, constantCoeff_gas, sub_zero]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_gas_mul_insertion hA' hv' hvS, coeff_gas, coeff_gas,
        confVol_block hA hv hS hSD m]
      simp only [coeff_gas]
      rw [integral_div, integral_const_mul, Nat.factorial_succ]
      have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have h3 : (m.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  have h2 : gas D A * rho D A S = gas D (A \ S) := gas_mul_rho D A S
  have h3 : gas D (A \ S) * (rho D A S -
      PowerSeries.X * (insertion D (A \ S) (A ∩ S) * rho D A S)) = gas D (A \ S) * 1 := by
    rw [mul_one]
    conv_rhs => rw [← h2, h1]
    ring
  have hc : ∀ f, (gas D (A \ S))⁻¹ * (gas D (A \ S) * f) = f := fun f => by
    rw [← mul_assoc, gas_inv_mul, one_mul]
  have h4 := congrArg (fun f => (gas D (A \ S))⁻¹ * f) h3
  beta_reduce at h4
  rw [hc, hc] at h4
  exact eq_add_of_sub_eq h4

/-! ### Signs and monotonicity -/

/-- A property of bounded sets that holds for small sets and for disjoint unions holds for all
bounded sets. -/
lemma bounded_induction {Q : Set E → Prop} {ε : ℝ} (hε : 0 < ε) (h0 : Q ∅)
    (hU : ∀ S T, MeasurableSet S → MeasurableSet T → Bornology.IsBounded S → Bornology.IsBounded T →
      Disjoint S T → Q S → Q T → Q (S ∪ T))
    (hs : ∀ S, MeasurableSet S → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ ε) → Q S) :
    ∀ S, MeasurableSet S → Bornology.IsBounded S → Q S := by
  classical
  intro S hS hb
  have hcov : ∃ F : Finset E, S ⊆ ⋃ c ∈ F, ball c (ε / 2) := by
    obtain ⟨r, hr⟩ := hb.subset_closedBall 0
    obtain ⟨t, ht, hst⟩ := Metric.totallyBounded_iff.1 ((isCompact_closedBall (0 : E) r).totallyBounded)
      (ε / 2) (half_pos hε)
    exact ⟨ht.toFinset, hr.trans (by simpa using hst)⟩
  obtain ⟨F, hF⟩ := hcov
  have key : ∀ F : Finset E, Q (S ∩ ⋃ c ∈ F, ball c (ε / 2)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simpa using h0
    | insert c F hc ih =>
      have hm : MeasurableSet (⋃ c ∈ F, ball c (ε / 2)) :=
        Finset.measurableSet_biUnion F fun c _ => measurableSet_ball
      have h1 : S ∩ ⋃ c' ∈ insert c F, ball c' (ε / 2) =
          (S ∩ ⋃ c ∈ F, ball c (ε / 2)) ∪ ((S ∩ ball c (ε / 2)) \ ⋃ c ∈ F, ball c (ε / 2)) := by
        ext x
        simp only [Finset.set_biUnion_insert, mem_inter_iff, mem_union, Set.mem_sdiff]
        tauto
      rw [h1]
      refine hU _ _ (hS.inter hm) ((hS.inter measurableSet_ball).diff hm)
        (hb.subset inter_subset_left) (hb.subset (sdiff_subset.trans inter_subset_left)) ?_ ih ?_
      · exact disjoint_sdiff_right.mono_left inter_subset_right
      · refine hs _ ((hS.inter measurableSet_ball).diff hm) fun x hx y hy => ?_
        have h2 := mem_ball.1 hx.1.2
        have h3 := mem_ball.1 hy.1.2
        have h4 := dist_triangle_right x y c
        linarith
  rw [← inter_eq_left.2 hF]
  exact key F

/-- **Signs and monotonicity** (Groeneveld): all coefficients of `Ξ[A \ S] / Ξ[A]` at the activity `-t`
are nonnegative, and they grow with the region `A`. -/
lemma coeff_rho_mono {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∀ S : Set E, MeasurableSet S → Bornology.IsBounded S →
      ∀ A B : Set E, MeasurableSet A → volume A ≠ ∞ → MeasurableSet B → B ⊆ A → ∀ m ≤ n,
        0 ≤ PowerSeries.coeff m (rho D B S) ∧
          PowerSeries.coeff m (rho D B S) ≤ PowerSeries.coeff m (rho D A S) := by
  induction n with
  | zero =>
    intro S _ _ A B _ _ _ _ m hm
    rw [Nat.le_zero.1 hm, coeff_zero_rho, coeff_zero_rho]
    exact ⟨zero_le_one, le_rfl⟩
  | succ n ih =>
    refine bounded_induction hD ?_ ?_ ?_
    · intro A B _ _ _ _ m _
      rw [rho_empty, rho_empty]
      refine ⟨?_, le_rfl⟩
      rw [PowerSeries.coeff_one]; split_ifs <;> norm_num
    · intro S T hS _ _ _ _ h1 h2 A B hA hv hB hBA m hm
      rw [rho_union, rho_union, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      have h3 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, p.1 ≤ n + 1 ∧ p.2 ≤ n + 1 := fun p hp => by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        omega
      have h4 := fun p hp => h1 A B hA hv hB hBA p.1 (h3 p hp).1
      have h5 := fun p hp => h2 (A \ S) (B \ S) (hA.diff hS) (volume_diff_ne_top hv S) (hB.diff hS)
        (sdiff_subset_sdiff_left hBA) p.2 (h3 p hp).2
      exact ⟨Finset.sum_nonneg fun p hp => mul_nonneg (h4 p hp).1 (h5 p hp).1,
        Finset.sum_le_sum fun p hp => mul_le_mul (h4 p hp).2 (h5 p hp).2 (h5 p hp).1
          ((h4 p hp).1.trans (h4 p hp).2)⟩
    · intro S hS hSD A B hA hv hB hBA m hm
      cases m with
      | zero => rw [coeff_zero_rho, coeff_zero_rho]; exact ⟨zero_le_one, le_rfl⟩
      | succ m =>
        have hSb : Bornology.IsBounded S := by
          rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
          · exact Bornology.isBounded_empty
          · exact isBounded_closedBall.subset fun y hy => mem_closedBall.2 (hSD y hy x hx)
        have hvB : volume B ≠ ∞ := measure_ne_top_of_subset hBA hv
        rw [rho_block hA hv hS hSD, rho_block hB hvB hS hSD]
        rw [map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        have hm' : m ≤ n := by omega
        have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, p.1 ≤ n ∧ p.2 ≤ n := fun p hp => by
          have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          omega
        have h2 := fun p hp => ih S hS hSb A B hA hv hB hBA p.2 (h1 p hp).2
        have h3 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            0 ≤ PowerSeries.coeff p.1 (insertion D (B \ S) (B ∩ S)) ∧
              PowerSeries.coeff p.1 (insertion D (B \ S) (B ∩ S)) ≤
                PowerSeries.coeff p.1 (insertion D (A \ S) (A ∩ S)) := by
          intro p hp
          have h4 := fun y : E => ih (closedBall y D) measurableSet_closedBall isBounded_closedBall
            (A \ S) (B \ S) (hA.diff hS) (volume_diff_ne_top hv S) (hB.diff hS)
            (sdiff_subset_sdiff_left hBA) p.1 (h1 p hp).1
          have hvS : volume (A ∩ S) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hv
          have hi := integrableOn_coeff_rho (D := D) (hA.diff hS) (volume_diff_ne_top hv S) hvS p.1
          have hi' := integrableOn_coeff_rho (D := D) (hB.diff hS) (volume_diff_ne_top hvB S)
            (measure_ne_top_of_subset (inter_subset_left (t := S)) hvB) p.1
          rw [coeff_insertion, coeff_insertion]
          refine ⟨integral_nonneg fun y => (h4 y).1, ?_⟩
          refine (integral_mono hi' (hi.mono_set (inter_subset_inter_left S hBA))
            fun y => (h4 y).2).trans ?_
          exact setIntegral_mono_set hi (Eventually.of_forall fun y => (h4 y).1.trans (h4 y).2)
            (Eventually.of_forall (inter_subset_inter_left S hBA))
        constructor
        · have h5 : (0 : ℝ) ≤ PowerSeries.coeff (m + 1) (1 : PowerSeries ℝ) := by
            rw [PowerSeries.coeff_one]; split_ifs <;> norm_num
          exact add_nonneg h5 (Finset.sum_nonneg fun p hp => mul_nonneg (h3 p hp).1 (h2 p hp).1)
        · exact add_le_add le_rfl (Finset.sum_le_sum fun p hp => mul_le_mul (h3 p hp).2
            (h2 p hp).2 (h2 p hp).1 ((h3 p hp).1.trans (h3 p hp).2))

lemma coeff_rho_nonneg {D : ℝ} (hD : 0 < D) {A S : Set E} (hA : MeasurableSet A)
    (hv : volume A ≠ ∞) (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (rho D A S) :=
  (coeff_rho_mono hD m S hS hb A A hA hv hA Subset.rfl m le_rfl).1

lemma coeff_rho_le {D : ℝ} (hD : 0 < D) {A B S : Set E} (hA : MeasurableSet A) (hv : volume A ≠ ∞)
    (hB : MeasurableSet B) (hBA : B ⊆ A) (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (m : ℕ) :
    PowerSeries.coeff m (rho D B S) ≤ PowerSeries.coeff m (rho D A S) :=
  (coeff_rho_mono hD m S hS hb A B hA hv hB hBA m le_rfl).2

/-- The coefficients of `Ξ[A \ S] / Ξ[A]` also grow with the removed set `S`. -/
lemma coeff_rho_le_of_subset {D : ℝ} (hD : 0 < D) {A S T : Set E} (hA : MeasurableSet A)
    (hv : volume A ≠ ∞) (hS : MeasurableSet S) (hT : MeasurableSet T) (hbT : Bornology.IsBounded T)
    (hST : S ⊆ T) (m : ℕ) :
    PowerSeries.coeff m (rho D A S) ≤ PowerSeries.coeff m (rho D A T) := by
  have h1 : T = S ∪ (T \ S) := (union_sdiff_cancel hST).symm
  rw [h1, rho_union, PowerSeries.coeff_mul]
  have h2 : (m, 0) ∈ Finset.HasAntidiagonal.antidiagonal m := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp
  have h3 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      0 ≤ PowerSeries.coeff p.1 (rho D A S) * PowerSeries.coeff p.2 (rho D (A \ S) (T \ S)) :=
    fun p _ => mul_nonneg (coeff_rho_nonneg hD hA hv hS (hbT.subset hST) _)
      (coeff_rho_nonneg hD (hA.diff hS) (volume_diff_ne_top hv S) (hT.diff hS)
        (hbT.subset sdiff_subset) _)
  refine le_trans ?_ (Finset.single_le_sum h3 h2)
  rw [coeff_zero_rho, mul_one]

/-- Translation invariance. -/
lemma rho_translate (D : ℝ) (A S : Set E) (a : E) :
    rho D ((fun y => y + a) ⁻¹' A) ((fun y => y + a) ⁻¹' S) = rho D A S := by
  have h : ∀ B : Set E, gas D ((fun y => y + a) ⁻¹' B) = gas D B := fun B => by
    ext k; rw [coeff_gas, coeff_gas, confVol_translate]
  rw [rho, rho, ← preimage_sdiff, h, h]

/-! ### A bound that does not depend on the region -/

/-- Partial sum of a power series. -/
noncomputable def partialSum (f : PowerSeries ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, PowerSeries.coeff m f * t ^ m

lemma partialSum_mul_le {f g : PowerSeries ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ m, 0 ≤ PowerSeries.coeff m f) (hg : ∀ m, 0 ≤ PowerSeries.coeff m g) (n : ℕ) :
    partialSum (f * g) t n ≤ partialSum f t n * partialSum g t n := by
  rw [partialSum, partialSum, partialSum, Finset.sum_mul_sum, ← Finset.sum_product']
  have h1 : ∀ m, PowerSeries.coeff m (f * g) * t ^ m =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (PowerSeries.coeff p.1 f * t ^ p.1) * (PowerSeries.coeff p.2 g * t ^ p.2) := fun m => by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]; ring
  simp only [h1]
  have h2 : Set.PairwiseDisjoint (↑(Finset.range n))
      (fun m : ℕ => Finset.HasAntidiagonal.antidiagonal m) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hp'
    exact hij (hp.symm.trans hp')
  rw [← Finset.sum_biUnion h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ?_
  · obtain ⟨m, hm, hp⟩ := Finset.mem_biUnion.1 hp
    rw [Finset.mem_range] at hm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  · exact mul_nonneg (mul_nonneg (hf _) (pow_nonneg ht _)) (mul_nonneg (hg _) (pow_nonneg ht _))

lemma partialSum_mono {f : PowerSeries ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ m, 0 ≤ PowerSeries.coeff m f) {n m : ℕ} (h : n ≤ m) :
    partialSum f t n ≤ partialSum f t m :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun _ _ _ => mul_nonneg (hf _) (pow_nonneg ht _)

lemma coeff_insertion_nonneg {D : ℝ} (hD : 0 < D) {A : Set E} (hA : MeasurableSet A)
    (hv : volume A ≠ ∞) (B : Set E) (m : ℕ) : 0 ≤ PowerSeries.coeff m (insertion D A B) := by
  rw [coeff_insertion]
  exact integral_nonneg fun y =>
    coeff_rho_nonneg hD hA hv measurableSet_closedBall isBounded_closedBall m

lemma partialSum_insertion {D : ℝ} {A B : Set E} (hA : MeasurableSet A) (hv : volume A ≠ ∞)
    (hvB : volume B ≠ ∞) (t : ℝ) (n : ℕ) :
    partialSum (insertion D A B) t n = ∫ y in B, partialSum (rho D A (closedBall y D)) t n := by
  simp only [partialSum, coeff_insertion]
  rw [integral_finsetSum _ fun m _ => (integrableOn_coeff_rho hA hv hvB m).mul_const _]
  exact Finset.sum_congr rfl fun m _ => (integral_mul_const _ _).symm

/-- Volume of the exclusion ball of radius `D`. -/
noncomputable def exclusionVolume (E : Type*) [NormedAddCommGroup E] [MeasureSpace E] (D : ℝ) : ℝ :=
  volume.real (closedBall (0 : E) D)

lemma volume_closedBall_eq (D : ℝ) (y : E) :
    volume.real (closedBall y D) = exclusionVolume E D := by
  rw [exclusionVolume, measureReal_def, measureReal_def, Measure.addHaar_closedBall_center]

lemma exclusionVolume_pos {D : ℝ} (hD : 0 < D) : 0 < exclusionVolume E D := by
  rw [exclusionVolume, measureReal_def]
  exact ENNReal.toReal_pos (measure_closedBall_pos _ _ hD).ne' measure_closedBall_lt_top.ne

/-- There are small balls: the volume of a set of small diameter is small. -/
lemma exists_small [Nontrivial E] {s₀ : ℝ} (hs₀ : 0 < s₀) {D : ℝ} (hD : 0 < D) :
    ∃ ε, 0 < ε ∧ ε ≤ D ∧ ∀ S : Set E, (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ ε) → volume.real S ≤ s₀ := by
  have h1 : Tendsto (fun ε : ℝ => exclusionVolume E ε) (𝓝[>] 0) (𝓝 0) := by
    have h2 : ∀ ε ∈ Ioi (0 : ℝ), exclusionVolume E ε =
        ε ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1) := fun ε hε => by
      rw [exclusionVolume, measureReal_def, Measure.addHaar_closedBall _ _ (le_of_lt hε),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hε) _), measureReal_def]
    have h3 : Tendsto (fun ε : ℝ => ε ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1)) (𝓝[>] 0)
        (𝓝 0) := by
      have h4 : ContinuousAt
          (fun ε : ℝ => ε ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1)) 0 := by fun_prop
      have h5 := h4.tendsto
      rw [zero_pow Module.finrank_pos.ne', zero_mul] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    exact h3.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε using (h2 ε hε).symm)
  obtain ⟨ε, hε1, hε2⟩ := ((h1.eventually (gt_mem_nhds hs₀)).and (Ioc_mem_nhdsGT hD)).exists
  refine ⟨ε, hε2.1, hε2.2, fun S hS => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simpa using hs₀.le
  · have h2 : volume.real S ≤ volume.real (closedBall x ε) :=
      measureReal_mono (fun y hy => mem_closedBall.2 (hS y hy x hx)) measure_closedBall_lt_top.ne
    rw [volume_closedBall_eq] at h2
    exact h2.trans hε1.le

/-- **The bound**: if `t e^(α v) < α`, where `v` is the volume of the exclusion ball, then
`Ξ[A \ S] / Ξ[A] ≤ e^(α |S|)` at the activity `-t`, for all regions `A`, order by order. -/
lemma partialSum_rho_le [Nontrivial E] {D : ℝ} (hD : 0 < D) {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    (hαt : t * Real.exp (α * exclusionVolume E D) < α) (n : ℕ) :
    ∀ S : Set E, MeasurableSet S → Bornology.IsBounded S → ∀ A : Set E, MeasurableSet A →
      volume A ≠ ∞ → partialSum (rho D A S) t n ≤ Real.exp (α * volume.real S) := by
  induction n with
  | zero =>
    intro S _ _ A _ _
    simp only [partialSum, Finset.range_zero, Finset.sum_empty]
    exact (Real.exp_pos _).le
  | succ n ih =>
    -- small pieces
    set κ : ℝ := t * Real.exp (α * exclusionVolume E D) / α with hκ
    have hκ1 : κ < 1 := (div_lt_one hα).2 hαt
    have hκ0 : 0 ≤ κ := by positivity
    obtain ⟨ε, hε, hεD, hεs⟩ := exists_small (E := E) (s₀ := 2 * (1 - κ) / α)
      (div_pos (by linarith) hα) hD
    refine bounded_induction hε ?_ ?_ ?_
    · intro A _ _
      rw [rho_empty, partialSum, Finset.sum_range_succ', Finset.sum_eq_zero]
      · simp
      · intro m _
        rw [PowerSeries.coeff_one]; simp
    · intro S T hS hT hSb hTb hST h1 h2 A hA hv
      rw [rho_union, measureReal_union hST hT hSb.measure_lt_top.ne hTb.measure_lt_top.ne, mul_add,
        Real.exp_add]
      refine (partialSum_mul_le ht (fun m => coeff_rho_nonneg hD hA hv hS hSb m) (fun m =>
        coeff_rho_nonneg hD (hA.diff hS) (volume_diff_ne_top hv S) hT hTb m) _).trans ?_
      refine mul_le_mul (h1 A hA hv) (h2 _ (hA.diff hS) (volume_diff_ne_top hv S)) ?_
        (Real.exp_pos _).le
      exact Finset.sum_nonneg fun m _ => mul_nonneg
        (coeff_rho_nonneg hD (hA.diff hS) (volume_diff_ne_top hv S) hT hTb m) (pow_nonneg ht _)
    · intro S hS hSε A hA hv
      have hSD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D := fun x hx y hy => (hSε x hx y hy).trans hεD
      have hSb : Bornology.IsBounded S := by
        rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · exact Bornology.isBounded_empty
        · exact isBounded_closedBall.subset fun y hy => mem_closedBall.2 (hSD y hy x hx)
      have hA' := hA.diff hS
      have hv' := volume_diff_ne_top hv S
      have hvS : volume (A ∩ S) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hv
      set s := volume.real S with hs
      have hs0 : 0 ≤ s := measureReal_nonneg
      have hss : α * s ≤ 2 * (1 - κ) := by
        have := hεs S hSε
        rwa [le_div_iff₀ hα, mul_comm] at this
      have h1 : partialSum (rho D A S) t (n + 1) =
          1 + t * partialSum (insertion D (A \ S) (A ∩ S) * rho D A S) t n := by
        conv_lhs => rw [rho_block hA hv hS hSD]
        rw [partialSum, Finset.sum_range_succ', partialSum, Finset.mul_sum, add_comm]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, zero_add]
          ring
      have h2 : partialSum (insertion D (A \ S) (A ∩ S)) t n ≤
          s * Real.exp (α * exclusionVolume E D) := by
        rw [partialSum_insertion hA' hv' hvS]
        have hint : IntegrableOn (fun y => partialSum (rho D (A \ S) (closedBall y D)) t n)
            (A ∩ S) := by
          simp only [partialSum]
          exact integrable_finsetSum _ fun m _ => (integrableOn_coeff_rho hA' hv' hvS m).mul_const _
        calc ∫ y in A ∩ S, partialSum (rho D (A \ S) (closedBall y D)) t n
            ≤ ∫ _y in A ∩ S, Real.exp (α * exclusionVolume E D) := by
              refine integral_mono hint (integrableOn_const hvS) fun y => ?_
              have := ih (closedBall y D) measurableSet_closedBall isBounded_closedBall _ hA' hv'
              rwa [volume_closedBall_eq] at this
          _ = volume.real (A ∩ S) * Real.exp (α * exclusionVolume E D) := by simp
          _ ≤ s * Real.exp (α * exclusionVolume E D) :=
              mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_right hSb.measure_lt_top.ne)
                (Real.exp_pos _).le
      have h3 : partialSum (rho D A S) t n ≤ Real.exp (α * s) := ih S hS hSb A hA hv
      have h4 : partialSum (insertion D (A \ S) (A ∩ S) * rho D A S) t n ≤
          s * Real.exp (α * exclusionVolume E D) * Real.exp (α * s) := by
        refine (partialSum_mul_le ht (fun m => coeff_insertion_nonneg hD hA' hv' _ m)
          (fun m => coeff_rho_nonneg hD hA hv hS hSb m) n).trans ?_
        refine mul_le_mul h2 h3 ?_ (by positivity)
        exact Finset.sum_nonneg fun m _ => mul_nonneg (coeff_rho_nonneg hD hA hv hS hSb m)
          (pow_nonneg ht _)
      rw [h1]
      -- `1 - e^(-u) ≥ κ u` for `0 ≤ u ≤ 2 (1 - κ)`
      have h5 : κ * (α * s) ≤ 1 - Real.exp (-(α * s)) := by
        have hu : 0 ≤ α * s := by positivity
        have h6 := Real.quadratic_le_exp_of_nonneg hu
        have h8 : 1 ≤ (1 - κ * (α * s)) * Real.exp (α * s) := by
          have h9 : 1 - α * s + (α * s) ^ 2 / 2 ≤ 1 - κ * (α * s) := by nlinarith
          have h10 : 0 ≤ 1 - α * s + (α * s) ^ 2 / 2 := by nlinarith [sq_nonneg (α * s - 1)]
          calc (1 : ℝ) ≤ (1 - α * s + (α * s) ^ 2 / 2) * (1 + α * s + (α * s) ^ 2 / 2) := by
                nlinarith [pow_nonneg hu 4]
            _ ≤ (1 - κ * (α * s)) * Real.exp (α * s) := by
                gcongr
                exact h10.trans h9
        have h11 : Real.exp (-(α * s)) * Real.exp (α * s) = 1 := by rw [← Real.exp_add]; simp
        have h12 := Real.exp_pos (α * s)
        have h13 : Real.exp (-(α * s)) ≤ 1 - κ * (α * s) :=
          le_of_mul_le_mul_right (h11.trans_le h8) h12
        linarith
      have h7 : t * (s * Real.exp (α * exclusionVolume E D) * Real.exp (α * s)) =
          κ * (α * s) * Real.exp (α * s) := by
        rw [hκ]; field_simp
      calc 1 + t * partialSum (insertion D (A \ S) (A ∩ S) * rho D A S) t n
          ≤ 1 + κ * (α * s) * Real.exp (α * s) := by
            rw [← h7]; gcongr
        _ ≤ 1 + (1 - Real.exp (-(α * s))) * Real.exp (α * s) := by gcongr
        _ = Real.exp (α * s) := by
            rw [sub_mul, ← Real.exp_add]; simp

end Series

end

section

section Infinite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-! ### The infinite system -/

/-- The coefficient of `t^m` in `Ξ[A \ B(0, D)] / Ξ[A]` at the activity `-t`, in the limit in which `A`
fills the space. Up to the sign it is the coefficient of the density of particles, divided by the
activity. -/
noncomputable def rhoInf (E : Type*) [NormedAddCommGroup E] [MeasureSpace E] (D : ℝ) (m : ℕ) : ℝ :=
  ⨆ n : ℕ, PowerSeries.coeff m (rho D (ball (0 : E) n) (closedBall 0 D))

variable {D : ℝ} (hD : 0 < D)
include hD

/-- Some pair of constants with `t e^(α v) < α` exists for every `t < 1 / (e v)`. -/
lemma exists_alpha {t : ℝ} (ht : t < 1 / (Real.exp 1 * exclusionVolume E D)) :
    ∃ α : ℝ, 0 < α ∧ t * Real.exp (α * exclusionVolume E D) < α := by
  have hv := exclusionVolume_pos (E := E) hD
  refine ⟨1 / exclusionVolume E D, by positivity, ?_⟩
  rw [one_div_mul_cancel hv.ne', lt_div_iff₀ hv]
  rw [lt_div_iff₀ (by positivity)] at ht
  linarith

lemma coeff_rho_ball_mono (m : ℕ) :
    Monotone fun n : ℕ => PowerSeries.coeff m (rho D (ball (0 : E) n) (closedBall 0 D)) := by
  intro n k hnk
  exact coeff_rho_le hD measurableSet_ball measure_ball_lt_top.ne measurableSet_ball
    (ball_subset_ball (by exact_mod_cast hnk)) measurableSet_closedBall isBounded_closedBall m

lemma sum_coeff_rho_le {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    (hαt : t * Real.exp (α * exclusionVolume E D) < α) (N n : ℕ) :
    ∑ m ∈ Finset.range N, PowerSeries.coeff m (rho D (ball (0 : E) n) (closedBall 0 D)) * t ^ m ≤
      Real.exp (α * exclusionVolume E D) :=
  partialSum_rho_le hD hα ht hαt N (closedBall 0 D) measurableSet_closedBall isBounded_closedBall _
    measurableSet_ball measure_ball_lt_top.ne

lemma bddAbove_coeff_rho (m : ℕ) : BddAbove
    (range fun n : ℕ => PowerSeries.coeff m (rho D (ball (0 : E) n) (closedBall 0 D))) := by
  have hv := exclusionVolume_pos (E := E) hD
  set t : ℝ := 1 / (2 * (Real.exp 1 * exclusionVolume E D)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 / (Real.exp 1 * exclusionVolume E D) := by
    have h1 : 0 < Real.exp 1 * exclusionVolume E D := by positivity
    exact one_div_lt_one_div_of_lt h1 (by linarith)
  obtain ⟨α, hα, hαt⟩ := exists_alpha hD ht1
  refine ⟨Real.exp (α * exclusionVolume E D) / t ^ m, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [le_div_iff₀ (pow_pos ht0 m)]
  have h1 := sum_coeff_rho_le hD hα ht0.le hαt (m + 1) n
  refine le_trans ?_ h1
  refine Finset.single_le_sum (f := fun m => PowerSeries.coeff m
    (rho D (ball (0 : E) n) (closedBall 0 D)) * t ^ m) (fun k _ => ?_) (Finset.self_mem_range_succ m)
  exact mul_nonneg (coeff_rho_nonneg hD measurableSet_ball measure_ball_lt_top.ne
    measurableSet_closedBall isBounded_closedBall k) (pow_nonneg ht0.le _)

lemma tendsto_rhoInf (m : ℕ) : Tendsto
    (fun n : ℕ => PowerSeries.coeff m (rho D (ball (0 : E) n) (closedBall 0 D))) atTop
    (𝓝 (rhoInf E D m)) :=
  tendsto_atTop_ciSup (coeff_rho_ball_mono hD m) (bddAbove_coeff_rho hD m)

/-- The ball around `y` and the ball around `0` are equivalent. -/
lemma rho_closedBall (A : Set E) (y : E) :
    rho D A (closedBall y D) = rho D ((fun x => x + y) ⁻¹' A) (closedBall 0 D) := by
  have h : closedBall (0 : E) D = (fun x => x + y) ⁻¹' closedBall y D := by
    ext x; simp [dist_eq_norm]
  rw [h, rho_translate]

/-- In a bounded region every coefficient is at most the one of the infinite system. -/
lemma coeff_rho_le_rhoInf {A : Set E} (hA : MeasurableSet A) (hb : Bornology.IsBounded A) (y : E)
    (m : ℕ) : PowerSeries.coeff m (rho D A (closedBall y D)) ≤ rhoInf E D m := by
  rw [rho_closedBall hD]
  have hm : Measurable fun x : E => x + y := measurable_id.add_const y
  obtain ⟨r, hr⟩ := hb.subset_ball y
  obtain ⟨n, hn⟩ := exists_nat_ge r
  refine le_trans ?_ (le_ciSup (bddAbove_coeff_rho hD m) n)
  refine coeff_rho_le hD measurableSet_ball measure_ball_lt_top.ne (hm hA) (fun x hx => ?_)
    measurableSet_closedBall isBounded_closedBall m
  have h1 := mem_ball.1 (hr hx)
  rw [mem_ball_zero_iff]
  rw [dist_eq_norm, add_sub_cancel_right] at h1
  exact h1.trans_le hn

/-- Deep inside a region the coefficient is close to the one of the infinite system. -/
lemma rhoInf_approx (m : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, ∀ A : Set E, MeasurableSet A →
    volume A ≠ ∞ → ∀ y, ball y (n : ℝ) ⊆ A →
      rhoInf E D m - δ ≤ PowerSeries.coeff m (rho D A (closedBall y D)) := by
  obtain ⟨n, hn⟩ := ((tendsto_rhoInf (E := E) hD m).eventually
    (lt_mem_nhds (show rhoInf E D m - δ < rhoInf E D m by linarith))).exists
  refine ⟨n, fun A hA hv y hy => ?_⟩
  refine hn.le.trans ?_
  rw [rho_closedBall hD A y]
  have hm : Measurable fun x : E => x + y := measurable_id.add_const y
  refine coeff_rho_le hD (hm hA) ?_ measurableSet_ball (fun x hx => hy ?_) measurableSet_closedBall
    isBounded_closedBall m
  · rw [measure_preimage_add_right]; exact hv
  · rw [mem_ball_zero_iff] at hx
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact hx

lemma rhoInf_nonneg (m : ℕ) : 0 ≤ rhoInf E D m :=
  (coeff_rho_nonneg hD measurableSet_ball measure_ball_lt_top.ne measurableSet_closedBall
    isBounded_closedBall m).trans (le_ciSup (bddAbove_coeff_rho (E := E) hD m) 0)

lemma rhoInf_zero : rhoInf E D 0 = 1 := by
  simp only [rhoInf, coeff_zero_rho, ciSup_const]

/-- `Σ ρ_m t^m` converges for `t < 1 / (e v)`. -/
lemma summable_rhoInf_of_lt {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < 1 / (Real.exp 1 * exclusionVolume E D)) : Summable fun m => rhoInf E D m * t ^ m := by
  obtain ⟨α, hα, hαt⟩ := exists_alpha hD ht
  refine summable_of_sum_range_le (c := Real.exp (α * exclusionVolume E D))
    (fun m => mul_nonneg (rhoInf_nonneg hD m) (pow_nonneg ht0 m)) fun N => ?_
  have h1 : Tendsto (fun n : ℕ => ∑ m ∈ Finset.range N,
      PowerSeries.coeff m (rho D (ball (0 : E) n) (closedBall 0 D)) * t ^ m) atTop
      (𝓝 (∑ m ∈ Finset.range N, rhoInf E D m * t ^ m)) :=
    tendsto_finsetSum _ fun m _ => (tendsto_rhoInf hD m).mul_const _
  exact le_of_tendsto h1 (Eventually.of_forall fun n => sum_coeff_rho_le hD hα ht0 hαt N n)

lemma rho_empty_left (S : Set E) : rho D ∅ S = 1 := by
  rw [rho, empty_sdiff, gas_mul_inv]

/-- A region `S` that admits one particle only: `Ξ[∅] / Ξ[S] = 1 / (1 - t |S|)`. -/
lemma coeff_rho_self {S : Set E} (hS : MeasurableSet S) (hv : volume S ≠ ∞)
    (hSD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (m : ℕ) :
    PowerSeries.coeff m (rho D S S) = volume.real S ^ m := by
  have h1 : insertion D (S \ S) (S ∩ S) = PowerSeries.C (volume.real S) := by
    ext k
    rw [coeff_insertion, sdiff_self, inter_self]
    simp only [rho_empty_left hD, PowerSeries.coeff_one, PowerSeries.coeff_C]
    split_ifs <;> simp
  induction m with
  | zero => rw [coeff_zero_rho, pow_zero]
  | succ m ih =>
    rw [rho_block hS hv hS hSD, map_add, PowerSeries.coeff_succ_X_mul, h1,
      PowerSeries.coeff_C_mul, ih, PowerSeries.coeff_one]
    simp [pow_succ, mul_comm]

/-- `ρ_m ≥ s^m`, where `s` is the volume of a ball of diameter `D`. -/
lemma pow_le_rhoInf (m : ℕ) : volume.real (ball (0 : E) (D / 2)) ^ m ≤ rhoInf E D m := by
  have hSD : ∀ x ∈ ball (0 : E) (D / 2), ∀ y ∈ ball (0 : E) (D / 2), dist x y ≤ D := by
    intro x hx y hy
    have h1 := mem_ball.1 hx
    have h2 := mem_ball.1 hy
    have h3 := dist_triangle_right x y 0
    linarith
  rw [← coeff_rho_self hD measurableSet_ball measure_ball_lt_top.ne hSD m]
  obtain ⟨n, hn⟩ := exists_nat_ge (D / 2)
  refine le_trans ?_ (le_ciSup (bddAbove_coeff_rho hD m) n)
  refine (coeff_rho_le_of_subset (A := ball (0 : E) (D / 2)) (S := ball (0 : E) (D / 2))
    (T := closedBall (0 : E) D) hD measurableSet_ball measure_ball_lt_top.ne measurableSet_ball
    measurableSet_closedBall isBounded_closedBall
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) m).trans ?_
  exact coeff_rho_le hD measurableSet_ball measure_ball_lt_top.ne measurableSet_ball
    (ball_subset_ball hn) measurableSet_closedBall isBounded_closedBall m

end Infinite

/-! ### From formal power series to analytic functions -/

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

section Log

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The logarithm of the partition function as a power series in the activity. Its coefficients are
integrals over the position of one particle: `ln Ξ[A] = ∑_m (-1)^m z^(m+1) / (m+1) ∫_A ρ_m`. -/
noncomputable def logXi (D : ℝ) (A : Set E) (z : ℂ) : ℂ :=
  ∑' m : ℕ, ((((-1) ^ m * PowerSeries.coeff m (insertion D A A) : ℝ) : ℂ)) / (m + 1) * z ^ (m + 1)

lemma logXi_zero (D : ℝ) (A : Set E) : logXi D A 0 = 0 := by
  simp [logXi]

/-- The recursion for the volumes: `∑_{i+j=n} V_i / i! · (-1)^j g_j = V_{n+1} / n!`. -/
lemma sum_confVol_insertion {D : ℝ} {A : Set E} (hA : MeasurableSet A) (hv : volume A ≠ ∞) (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, confVol D A p.1 / (p.1.factorial : ℝ) *
      ((-1) ^ p.2 * PowerSeries.coeff p.2 (insertion D A A)) =
      confVol D A (n + 1) / (n.factorial : ℝ) := by
  have h1 := coeff_gas_mul_insertion (D := D) hA hv hv n
  simp only [coeff_gas] at h1
  rw [integral_div, integral_const_mul, ← confVol_succ D hA hv, PowerSeries.coeff_mul] at h1
  have h2 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, confVol D A p.1 / (p.1.factorial : ℝ) *
      ((-1) ^ p.2 * PowerSeries.coeff p.2 (insertion D A A)) =
      (-1) ^ n * (PowerSeries.coeff p.1 (gas D A) * PowerSeries.coeff p.2 (insertion D A A)) := by
    intro p hp
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, coeff_gas, pow_add]
    have h3 : ((-1 : ℝ) ^ p.1) * (-1) ^ p.1 = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(confVol D A p.1 / (p.1.factorial : ℝ) *
      ((-1) ^ p.2 * PowerSeries.coeff p.2 (insertion D A A)))) * h3
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, h1]
  have h3 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (confVol D A (n + 1) / (n.factorial : ℝ)) * h3

/-- **`exp (ln Ξ) = Ξ`** inside the circle of convergence. In particular `Ξ` has no zeros there. -/
lemma exp_logXi {D : ℝ} {A : Set E} (hD : 0 < D) (hA : MeasurableSet A) (hv : volume A ≠ ∞) {r : ℝ}
    (hr : Summable fun m => PowerSeries.coeff m (insertion D A A) * r ^ m) {z : ℂ} (hz : ‖z‖ < r) :
    Complex.exp (logXi D A z) = Xi D A z := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  have hg := coeff_insertion_nonneg hD hA hv A
  have hr' : Summable fun m =>
      ‖(((-1) ^ m * PowerSeries.coeff m (insertion D A A) : ℝ) : ℂ)‖ * r ^ m := by
    refine hr.congr fun m => ?_
    rw [Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_eq_abs, abs_of_nonneg (hg m)]
  -- the derivative of the partition function
  have hV : ∀ y : ℂ, Xi D A y = 1 + ∑' j : ℕ,
      ((confVol D A (j + 1) / (j.factorial : ℝ) : ℝ) : ℂ) / (j + 1) * y ^ (j + 1) := by
    intro y
    have h1 := hasSum_Xi (D := D) hv y
    rw [← h1.tsum_eq, h1.summable.tsum_eq_zero_add]
    congr 1
    · simp [confVol_zero]
    · refine tsum_congr fun j => ?_
      have h2 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have h3 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      rw [Nat.factorial_succ]
      push_cast
      field_simp
  have hVs : Summable fun j : ℕ =>
      ‖((confVol D A (j + 1) / (j.factorial : ℝ) : ℝ) : ℂ)‖ * r ^ j := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      ((Real.summable_pow_div_factorial (volume.real A * r)).mul_left (volume.real A))
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (confVol_nonneg _ _ _) (Nat.cast_nonneg _))]
    calc confVol D A (j + 1) / (j.factorial : ℝ) * r ^ j ≤
          volume.real A ^ (j + 1) / (j.factorial : ℝ) * r ^ j := by
          gcongr; exact confVol_le hv _
      _ = volume.real A * ((volume.real A * r) ^ j / (j.factorial : ℝ)) := by rw [mul_pow]; ring
  have hXi' : ∀ y : ℂ, ‖y‖ < r → HasDerivAt (Xi D A)
      (∑' j : ℕ, ((confVol D A (j + 1) / (j.factorial : ℝ) : ℝ) : ℂ) * y ^ j) y := by
    intro y hy
    have h1 := (hasDerivAt_series hVs hy).const_add 1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hV)
  have hlog' : ∀ y : ℂ, ‖y‖ < r → HasDerivAt (logXi D A)
      (∑' m : ℕ, (((-1) ^ m * PowerSeries.coeff m (insertion D A A) : ℝ) : ℂ) * y ^ m) y :=
    fun y hy => hasDerivAt_series hr' hy
  -- `Ξ' = Ξ (ln Ξ)'`
  have hprod : ∀ y : ℂ, ‖y‖ < r →
      ∑' j : ℕ, ((confVol D A (j + 1) / (j.factorial : ℝ) : ℝ) : ℂ) * y ^ j = Xi D A y *
        ∑' m : ℕ, (((-1) ^ m * PowerSeries.coeff m (insertion D A A) : ℝ) : ℂ) * y ^ m := by
    intro y hy
    have h1 := (hasSum_Xi (D := D) hv y)
    have h2 : Summable fun k : ℕ => ‖y ^ k / (k.factorial : ℂ) * (confVol D A k : ℂ)‖ := by
      refine (summable_Xi (D := D) hv ‖y‖).congr fun k => ?_
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (confVol_nonneg D A k), abs_norm]
    have h3 : Summable fun m : ℕ =>
        ‖(((-1) ^ m * PowerSeries.coeff m (insertion D A A) : ℝ) : ℂ) * y ^ m‖ := by
      refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hr'
      rw [norm_mul, norm_pow]
      gcongr
    rw [← h1.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h2 h3]
    refine tsum_congr fun n => ?_
    rw [← sum_confVol_insertion hA hv n]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    ring
  -- `Ξ exp (- ln Ξ)` is constant
  have hconst : ∀ y ∈ ball (0 : ℂ) r, HasDerivAt
      (fun y => Xi D A y * Complex.exp (-logXi D A y)) 0 y := by
    intro y hy
    have hy' := mem_ball_zero_iff.1 hy
    have h1 := (hXi' y hy').fun_mul (hlog' y hy').fun_neg.cexp
    refine h1.congr_deriv ?_
    rw [hprod y hy']; ring
  have h1 : Xi D A z * Complex.exp (-logXi D A z) = Xi D A 0 * Complex.exp (-logXi D A 0) :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun y hy => (hconst y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hconst y hy).deriv) (mem_ball_zero_iff.2 hz) (mem_ball_self hr0)
  rw [Xi_zero, logXi_zero, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at h1
  have h2 := Complex.exp_ne_zero (logXi D A z)
  field_simp at h1
  exact h1.symm

end Log

end

section

variable {d : ℕ}

/-! ### Boxes and the pressure -/

/-- The half-open cube of side `L`. -/
def box (d : ℕ) (L : ℝ) : Set (Space d) := {x | ∀ i, 0 ≤ x i ∧ x i < L}

lemma measurableSet_box (d : ℕ) (L : ℝ) : MeasurableSet (box d L) := by
  have h : box d L = ⋂ i, {x : Space d | 0 ≤ x i ∧ x i < L} := by ext x; simp [box]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  have hm : Measurable fun x : Space d => x i :=
    (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).continuous.measurable
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

lemma isBounded_box (d : ℕ) (L : ℝ) : Bornology.IsBounded (box d L) := by
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt (d * L ^ 2), fun x hx => ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, L ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        exact pow_le_pow_left₀ (hx i).1 (hx i).2.le 2
    _ = d * L ^ 2 := by simp

lemma volume_box_ne_top (d : ℕ) (L : ℝ) : volume (box d L) ≠ ∞ := (isBounded_box d L).measure_lt_top.ne

lemma smul_box {c : ℝ} (hc : 0 < c) (d : ℕ) (L : ℝ) : c • box d L = box d (c * L) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  refine forall_congr' fun i => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [inv_mul_lt_iff₀ hc, inv_mul_eq_div, le_div_iff₀ hc, zero_mul]

/-- **The pressure in the thermodynamic limit.** `p` is the pressure of hard spheres of diameter `D`
on the set `U` of complex activities if, for every large box, the partition function has a continuous
logarithm `ℓ L` on `U` that vanishes at zero activity, and `ℓ L / L^d → p`. -/
def IsPressure (d : ℕ) (D : ℝ) (U : Set ℂ) (p : ℂ → ℂ) : Prop :=
  ∃ ℓ : ℝ → ℂ → ℂ,
    (∀ᶠ L in atTop, ContinuousOn (ℓ L) U ∧ ℓ L 0 = 0 ∧
      ∀ z ∈ U, Complex.exp (ℓ L z) = Xi D (box d L) z) ∧
    ∀ z ∈ U, Tendsto (fun L : ℝ => ℓ L z / (L : ℂ) ^ d) atTop (𝓝 (p z))

lemma Xi_box_scaling {D c : ℝ} (hc : 0 < c) (L : ℝ) (z : ℂ) :
    Xi (c * D) (box d (c * L)) z = Xi D (box d L) (z * (c : ℂ) ^ d) := by
  rw [Xi_scaling hc, ← smul_box hc, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
    mul_div_cancel_left₀ _ hc.ne', finrank_euclideanSpace_fin]

/-- **Scaling of the pressure**: `p_D(z) = D^(-d) p_1(z D^d)`, wherever the limit exists. -/
theorem IsPressure.scaling {U : Set ℂ} {p : ℂ → ℂ} {D₀ : ℝ} (h : IsPressure d D₀ U p) {c : ℝ}
    (hc : 0 < c) :
    IsPressure d (c * D₀) {z | z * (c : ℂ) ^ d ∈ U}
      (fun z => p (z * (c : ℂ) ^ d) / (c : ℂ) ^ d) := by
  obtain ⟨ℓ, h1, h2⟩ := h
  have hlim : Tendsto (fun L : ℝ => L / c) atTop atTop := tendsto_id.atTop_div_const hc
  refine ⟨fun L z => ℓ (L / c) (z * (c : ℂ) ^ d), ?_, fun z hz => ?_⟩
  · filter_upwards [hlim.eventually h1] with L hL
    refine ⟨hL.1.comp (by fun_prop) fun z hz => hz, by rw [zero_mul]; exact hL.2.1, fun z hz => ?_⟩
    rw [hL.2.2 _ hz, ← Xi_box_scaling hc, mul_div_cancel₀ _ hc.ne']
  · have h3 := ((h2 _ hz).comp hlim).div_const ((c : ℂ) ^ d)
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    simp only [Function.comp_apply, Complex.ofReal_div, div_pow]
    field_simp

/-- On a connected set a continuous logarithm is determined by its value at one point. -/
lemma log_unique {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {g₁ g₂ : X → ℂ} (h₁ : ContinuousOn g₁ S) (h₂ : ContinuousOn g₂ S)
    (he : ∀ x ∈ S, Complex.exp (g₁ x) = Complex.exp (g₂ x)) {x₀ : X} (hx₀ : x₀ ∈ S)
    (h0 : g₁ x₀ = g₂ x₀) : EqOn g₁ g₂ S :=
  Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hS h₁ h₂ (fun x hx => Subtype.ext (he x hx)) hx₀ h0

/-- The pressure is determined by the definition if `U` is connected and contains `0`. -/
theorem IsPressure.unique {D : ℝ} {U : Set ℂ} (hU : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    {p q : ℂ → ℂ} (hp : IsPressure d D U p) (hq : IsPressure d D U q) : EqOn p q U := by
  obtain ⟨ℓ, h1, h2⟩ := hp
  obtain ⟨ℓ', h1', h2'⟩ := hq
  intro z hz
  refine tendsto_nhds_unique ((h2 z hz).congr' ?_) (h2' z hz)
  filter_upwards [h1, h1'] with L hL hL'
  rw [log_unique hU hL.1 hL'.1 (fun x hx => by rw [hL.2.2 x hx, hL'.2.2 x hx]) h0
    (hL.2.1.trans hL'.2.1.symm) hz]

end

section

/-! ### The thermodynamic limit -/

section Boxes

variable {d : ℕ}

lemma volume_cube (d : ℕ) (a b : ℝ) :
    volume {x : Space d | ∀ i, a ≤ x i ∧ x i < b} = ENNReal.ofReal (b - a) ^ d := by
  have h := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have h1 : {x : Space d | ∀ i, a ≤ x i ∧ x i < b} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.pi univ fun _ => Ico a b) := by
    ext x; simp [Set.mem_pi]
  rw [h1, h.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Ico]

lemma volume_box {L : ℝ} (hL : 0 ≤ L) : volume.real (box d L) = L ^ d := by
  have h := volume_cube d 0 L
  rw [sub_zero] at h
  rw [measureReal_def, box, h, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL]

lemma nontrivial_space (hd : 0 < d) : Nontrivial (Space d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  infer_instance

variable {D : ℝ} (hD : 0 < D) (hd : 0 < d)
include hD hd

lemma coeff_insertion_box_le {L : ℝ} (hL : 0 ≤ L) (m : ℕ) :
    PowerSeries.coeff m (insertion D (box d L) (box d L)) ≤ L ^ d * rhoInf (Space d) D m := by
  have := nontrivial_space hd
  rw [coeff_insertion, ← volume_box (d := d) hL]
  have h1 : ∫ y in box d L, PowerSeries.coeff m (rho D (box d L) (closedBall y D)) ≤
      ∫ _y in box d L, rhoInf (Space d) D m :=
    integral_mono (integrableOn_coeff_rho (measurableSet_box d L) (volume_box_ne_top d L)
      (volume_box_ne_top d L) m) (integrableOn_const (volume_box_ne_top d L))
      fun y => coeff_rho_le_rhoInf hD (measurableSet_box d L) (isBounded_box d L) y m
  simpa using h1

/-- **The thermodynamic limit of the Mayer coefficients**: the position of the added particle is
averaged over the box; deep inside, which is almost everywhere in a large box, the coefficient has
reached its value in the infinite system. -/
lemma tendsto_insertion_box (m : ℕ) : Tendsto
    (fun L : ℝ => PowerSeries.coeff m (insertion D (box d L) (box d L)) / L ^ d) atTop
    (𝓝 (rhoInf (Space d) D m)) := by
  have := nontrivial_space hd
  set ρ := rhoInf (Space d) D m with hρ
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower bound
    set δ := (ρ - a) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨n, hn⟩ := rhoInf_approx (E := Space d) hD m hδ0
    have h1 : ∀ᶠ L : ℝ in atTop, (L - 2 * n) ^ d / L ^ d * (ρ - δ) ≤
        PowerSeries.coeff m (insertion D (box d L) (box d L)) / L ^ d := by
      filter_upwards [eventually_gt_atTop (2 * n : ℝ), eventually_gt_atTop (0 : ℝ)] with L hL hL0
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hL0.le _)
      set I : Set (Space d) := {x | ∀ i, (n : ℝ) ≤ x i ∧ x i < L - n} with hI
      have hIv : volume.real I = (L - 2 * n) ^ d := by
        rw [measureReal_def, hI, volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
        ring
      have hIbox : I ⊆ box d L := fun x hx i => by
        have h2 := hx i
        have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        constructor <;> linarith [h2.1, h2.2]
      have hin : ∀ y ∈ I, ball y (n : ℝ) ⊆ box d L := by
        intro y hy x hx i
        have h2 : ‖(x - y) i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
        have h3 : ‖x - y‖ < n := by rwa [← dist_eq_norm, ← mem_ball]
        have h4 := abs_lt.1 ((Real.norm_eq_abs ((x - y) i)) ▸ (h2.trans_lt h3))
        simp only [PiLp.sub_apply] at h4
        have h5 := hy i
        constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
      have hbox := measurableSet_box d L
      have hvbox := volume_box_ne_top d L
      have hint := integrableOn_coeff_rho (D := D) hbox hvbox hvbox m
      have hIm : MeasurableSet I := by
        have h2 : I = ⋂ i, {x : Space d | (n : ℝ) ≤ x i ∧ x i < L - n} := by ext x; simp [hI]
        rw [h2]
        refine MeasurableSet.iInter fun i => ?_
        have hm : Measurable fun x : Space d => x i :=
          (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).continuous.measurable
        exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
      have hvI : volume I ≠ ∞ := measure_ne_top_of_subset hIbox hvbox
      calc (L - 2 * n) ^ d * (ρ - δ) = ∫ _y in I, (ρ - δ) := by
            rw [setIntegral_const, hIv, smul_eq_mul]
        _ ≤ ∫ y in I, PowerSeries.coeff m (rho D (box d L) (closedBall y D)) :=
            setIntegral_mono_on (integrableOn_const hvI) (hint.mono_set hIbox) hIm
              fun y hy => hn _ hbox hvbox y (hin y hy)
        _ ≤ ∫ y in box d L, PowerSeries.coeff m (rho D (box d L) (closedBall y D)) :=
            setIntegral_mono_set hint (Eventually.of_forall fun y => coeff_rho_nonneg hD hbox hvbox
              measurableSet_closedBall isBounded_closedBall m) (Eventually.of_forall hIbox)
        _ = PowerSeries.coeff m (insertion D (box d L) (box d L)) := (coeff_insertion _ _ _ _).symm
    have h2 : Tendsto (fun L : ℝ => (L - 2 * n) ^ d / L ^ d * (ρ - δ)) atTop (𝓝 (ρ - δ)) := by
      have h3 : Tendsto (fun L : ℝ => (1 - 2 * n / L) ^ d * (ρ - δ)) atTop (𝓝 ((1 - 0) ^ d * (ρ - δ))) :=
        (((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).pow d).mul_const _)
      rw [sub_zero, one_pow, one_mul] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [← div_pow, sub_div, div_self hL.ne']
    have h4 : a < ρ - δ := by rw [hδ]; linarith
    filter_upwards [h1, h2.eventually (lt_mem_nhds h4)] with L hL1 hL2 using hL2.trans_le hL1
  · -- upper bound
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    refine lt_of_le_of_lt ?_ hb
    rw [div_le_iff₀ (pow_pos hL d), mul_comm]
    exact coeff_insertion_box_le hD hd hL.le m

end Boxes

/-! ### Power series -/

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

/-! ### The pressure of hard spheres -/

section Pressure

variable {d : ℕ}

/-- **Mayer coefficient** (cluster integral): the coefficient of `z^n` in `ln Ξ`. -/
noncomputable def mayer (D : ℝ) (Λ : Set (Space d)) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun z => Complex.log (Xi D Λ z)) 0 / (n.factorial : ℂ)

/-- Mayer coefficient per volume of hard spheres of unit diameter in the limit of large boxes. -/
noncomputable def b (d n : ℕ) : ℝ :=
  limUnder atTop fun L : ℝ => (mayer 1 (box d L) n).re / L ^ d

/-- **Pressure of hard spheres of unit diameter** as a function of the activity: the series
`p(Y) = ∑ b_n Y^n`. -/
noncomputable def pressure (d : ℕ) (Y : ℂ) : ℂ := ∑' n : ℕ, (b d n : ℂ) * Y ^ n

/-- **Critical activity**: minus the radius of convergence of the series of the pressure. -/
noncomputable def Yc (d : ℕ) : ℝ := -sSup {r : ℝ | 0 ≤ r ∧ Summable fun n : ℕ => |b d n| * r ^ n}

/-- **Critical pressure**: the value of the series at the critical activity. -/
noncomputable def pc (d : ℕ) : ℝ := ∑' n : ℕ, b d n * Yc d ^ n

/-- The coefficients of `ln Ξ` for a bounded region. -/
lemma mayer_eq {D : ℝ} (hD : 0 < D) (hd : 0 < d) {L : ℝ} (hL : 0 < L) (n : ℕ) :
    mayer D (box d L) n = shiftCoeff (fun m =>
      (((-1) ^ m * PowerSeries.coeff m (insertion D (box d L) (box d L)) : ℝ) : ℂ)) n := by
  have := nontrivial_space hd
  have hbox := measurableSet_box d L
  have hvbox := volume_box_ne_top d L
  have hv := exclusionVolume_pos (E := Space d) hD
  set r : ℝ := 1 / (2 * (Real.exp 1 * exclusionVolume (Space d) D)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 / (Real.exp 1 * exclusionVolume (Space d) D) := by
    have h1 : 0 < Real.exp 1 * exclusionVolume (Space d) D := by positivity
    exact one_div_lt_one_div_of_lt h1 (by linarith)
  have hs1 : Summable fun m =>
      PowerSeries.coeff m (insertion D (box d L) (box d L)) * r ^ m := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg
      (coeff_insertion_nonneg hD hbox hvbox _ m) (pow_nonneg hr0.le _)) (fun m => ?_)
      ((summable_rhoInf_of_lt (E := Space d) hD hr0.le hr1).mul_left (L ^ d))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coeff_insertion_box_le hD hd hL.le m) (pow_nonneg hr0.le _)
  set c : ℕ → ℂ := fun m =>
    (((-1) ^ m * PowerSeries.coeff m (insertion D (box d L) (box d L)) : ℝ) : ℂ) with hc
  have hcs : Summable fun m => ‖c m‖ * r ^ m := by
    refine hs1.congr fun m => ?_
    rw [hc, Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_eq_abs, abs_of_nonneg (coeff_insertion_nonneg hD hbox hvbox _ m)]
  have hcs' := summable_shiftCoeff hr0.le hcs
  have hsum : ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun n => shiftCoeff c n * z ^ n) (logXi D (box d L) z) := by
    intro z hz
    refine hasSum_shiftCoeff (Summable.hasSum ?_)
    have h1 : Summable fun m => shiftCoeff c (m + 1) * z ^ (m + 1) := by
      rw [summable_nat_add_iff (f := fun n => shiftCoeff c n * z ^ n) 1]
      refine Summable.of_norm_bounded hcs' fun n => ?_
      rw [norm_mul, norm_pow]
      gcongr
    exact h1
  -- near zero `ln Ξ` is the principal logarithm
  have hev : (fun z => Complex.log (Xi D (box d L) z)) =ᶠ[𝓝 0] logXi D (box d L) := by
    have hcont : ContinuousAt (logXi D (box d L)) 0 :=
      (hasFPowerSeriesOnBall_of_series hr0 hcs' hsum).analyticAt.continuousAt
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖logXi D (box d L) z‖ < 1 := by
      have h2 : ‖logXi D (box d L) 0‖ < 1 := by rw [logXi_zero, norm_zero]; exact one_pos
      exact hcont.norm.eventually (gt_mem_nhds h2)
    filter_upwards [h1, ball_mem_nhds (0 : ℂ) hr0] with z hz1 hz2
    rw [← exp_logXi hD hbox hvbox hs1 (mem_ball_zero_iff.1 hz2)]
    have h3 := (Complex.abs_im_le_norm (logXi D (box d L) z)).trans_lt hz1
    have h4 := abs_lt.1 h3
    have h5 := Real.pi_gt_three
    exact Complex.log_exp (by linarith [h4.1]) (by linarith [h4.2])
  have h1 : iteratedDeriv n (fun z => Complex.log (Xi D (box d L) z)) 0 =
      iteratedDeriv n (logXi D (box d L)) 0 := hev.iteratedDeriv_eq n
  rw [mayer, h1, iteratedDeriv_of_series hr0 hcs' hsum n, mul_div_cancel_left₀]
  exact_mod_cast n.factorial_ne_zero

lemma b_zero (hd : 0 < d) : b d 0 = 0 := by
  have h : Tendsto (fun L : ℝ => (mayer 1 (box d L) 0).re / L ^ d) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [mayer_eq one_pos hd hL]; simp [shiftCoeff]
  exact h.limUnder_eq

/-- **The limit of the Mayer coefficients exists**, and its sign alternates:
`b_{m+1} = (-1)^m ρ_m / (m + 1)` with `ρ_m > 0`. -/
lemma tendsto_mayer (hd : 0 < d) (m : ℕ) :
    Tendsto (fun L : ℝ => (mayer 1 (box d L) (m + 1)).re / L ^ d) atTop
      (𝓝 ((-1) ^ m * rhoInf (Space d) 1 m / (m + 1))) := by
  have h := ((tendsto_insertion_box one_pos hd m).const_mul ((-1) ^ m)).div_const ((m : ℝ) + 1)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [mayer_eq one_pos hd hL, shiftCoeff]
  have h1 : (((-1) ^ m * PowerSeries.coeff m (insertion 1 (box d L) (box d L)) : ℝ) : ℂ) /
      ((m : ℂ) + 1) = (((-1) ^ m * PowerSeries.coeff m (insertion 1 (box d L) (box d L)) /
        ((m : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.ofReal_re]
  ring

lemma b_succ (hd : 0 < d) (m : ℕ) : b d (m + 1) = (-1) ^ m * rhoInf (Space d) 1 m / (m + 1) :=
  (tendsto_mayer hd m).limUnder_eq

lemma abs_b_succ (hd : 0 < d) (m : ℕ) : |b d (m + 1)| = rhoInf (Space d) 1 m / (m + 1) := by
  have := nontrivial_space hd
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [b_succ hd, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (rhoInf_nonneg one_pos m), abs_of_pos h1]

end Pressure

end

section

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

end

section

/-! ### The first singularity -/

section Critical

variable {d : ℕ} (hd : 0 < d)
include hd

lemma summable_b_of_rho {r : ℝ} (hr : 0 ≤ r) (h : Summable fun m => rhoInf (Space d) 1 m * r ^ m) :
    Summable fun n => |b d n| * r ^ n := by
  have := nontrivial_space hd
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h.mul_left r)
  rw [abs_b_succ hd, pow_succ]
  have h1 := rhoInf_nonneg (E := Space d) one_pos m
  have h2 : rhoInf (Space d) 1 m / ((m : ℝ) + 1) ≤ rhoInf (Space d) 1 m :=
    div_le_self h1 (by linarith [Nat.cast_nonneg (α := ℝ) m])
  calc rhoInf (Space d) 1 m / ((m : ℝ) + 1) * (r ^ m * r) ≤
        rhoInf (Space d) 1 m * (r ^ m * r) := by gcongr
    _ = r * (rhoInf (Space d) 1 m * r ^ m) := by ring

lemma summable_rho_of_b {r r' : ℝ} (hr' : 0 ≤ r') (hrr' : r' < r)
    (h : Summable fun n => |b d n| * r ^ n) : Summable fun m => rhoInf (Space d) 1 m * r' ^ m := by
  have := nontrivial_space hd
  have hr : 0 < r := hr'.trans_lt hrr'
  rw [← summable_nat_add_iff 1] at h
  set q := r' / r with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hr).2 hrr'
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (rhoInf_nonneg one_pos m) (pow_nonneg hr' m))
    (fun m => ?_) (h.mul_left (1 / (1 - q) / r))
  have h1 : ((m : ℝ) + 1) * q ^ m ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ (by linarith)]
    have h2 : ((m : ℝ) + 1) * q ^ m ≤ ∑ k ∈ Finset.range (m + 1), q ^ k := by
      calc ((m : ℝ) + 1) * q ^ m = ∑ _k ∈ Finset.range (m + 1), q ^ m := by simp
        _ ≤ ∑ k ∈ Finset.range (m + 1), q ^ k := Finset.sum_le_sum fun k hk =>
            pow_le_pow_of_le_one hq0 hq1.le (by rw [Finset.mem_range] at hk; omega)
    have h3 := mul_neg_geom_sum q (m + 1)
    have h4 : 0 ≤ q ^ (m + 1) := pow_nonneg hq0 _
    calc ((m : ℝ) + 1) * q ^ m * (1 - q) ≤ (∑ k ∈ Finset.range (m + 1), q ^ k) * (1 - q) := by
          gcongr
      _ ≤ 1 := by rw [mul_comm, h3]; linarith
  have h5 : r' ^ m = q ^ m * r ^ m := by rw [hq, div_pow, div_mul_cancel₀ _ (pow_ne_zero m hr.ne')]
  have h6 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h7 := rhoInf_nonneg (E := Space d) one_pos m
  rw [abs_b_succ hd, h5]
  calc rhoInf (Space d) 1 m * (q ^ m * r ^ m) =
        (((m : ℝ) + 1) * q ^ m) * (rhoInf (Space d) 1 m / ((m : ℝ) + 1) * r ^ m) := by field_simp
    _ ≤ 1 / (1 - q) * (rhoInf (Space d) 1 m / ((m : ℝ) + 1) * r ^ m) := by gcongr
    _ = 1 / (1 - q) / r * (rhoInf (Space d) 1 m / ((m : ℝ) + 1) * r ^ (m + 1)) := by
        rw [pow_succ]; field_simp

lemma halfBall_pos : 0 < volume.real (ball (0 : Space d) (1 / 2)) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne

/-- The series of the density diverges at `t = 1 / s`, `s` the volume of a ball of diameter one. -/
lemma mul_lt_one_of_summable_rho {r : ℝ} (hr : 0 ≤ r)
    (h : Summable fun m => rhoInf (Space d) 1 m * r ^ m) :
    volume.real (ball (0 : Space d) (1 / 2)) * r < 1 := by
  have := nontrivial_space hd
  have hs := halfBall_pos hd
  have h1 : Summable fun m : ℕ => (volume.real (ball (0 : Space d) (1 / 2)) * r) ^ m := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_rhoInf one_pos m) (pow_nonneg hr m)
  have h2 := summable_geometric_iff_norm_lt_one.1 h1
  rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2

lemma le_of_mem_radiusSet {r : ℝ} (h : Summable fun n => |b d n| * r ^ n) :
    r ≤ 1 / volume.real (ball (0 : Space d) (1 / 2)) := by
  have hs := halfBall_pos hd
  refine le_of_forall_lt_imp_le_of_dense fun r' hr' => ?_
  rcases le_or_gt r' 0 with h0 | h0
  · exact h0.trans (by positivity)
  · have h1 := mul_lt_one_of_summable_rho hd h0.le (summable_rho_of_b hd h0.le hr' h)
    rw [le_div_iff₀ hs, mul_comm]; exact h1.le

lemma bddAbove_radiusSet : BddAbove {r : ℝ | 0 ≤ r ∧ Summable fun n : ℕ => |b d n| * r ^ n} :=
  ⟨_, fun _ hr => le_of_mem_radiusSet hd hr.2⟩

/-- Lower bound for the critical activity: `|Yc| ≥ 1 / (e v)`, `v` the volume of the unit ball, which
is the volume excluded by one sphere of unit diameter. -/
theorem le_abs_Yc : 1 / (Real.exp 1 * volume.real (closedBall (0 : Space d) 1)) ≤ |Yc d| := by
  have := nontrivial_space hd
  have hv : 0 < volume.real (closedBall (0 : Space d) 1) := exclusionVolume_pos one_pos
  have h0 : 0 ≤ sSup {r : ℝ | 0 ≤ r ∧ Summable fun n : ℕ => |b d n| * r ^ n} :=
    Real.sSup_nonneg fun r hr => hr.1
  rw [Yc, abs_neg, abs_of_nonneg h0]
  refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
  rcases le_or_gt t 0 with h1 | h1
  · exact h1.trans h0
  · exact le_csSup (bddAbove_radiusSet hd)
      ⟨h1.le, summable_b_of_rho hd h1.le (summable_rhoInf_of_lt one_pos h1.le ht)⟩

lemma abs_Yc_pos : 0 < |Yc d| := by
  have := nontrivial_space hd
  have hv : 0 < volume.real (closedBall (0 : Space d) 1) := exclusionVolume_pos one_pos
  exact lt_of_lt_of_le (by positivity) (le_abs_Yc hd)

lemma abs_Yc_eq : |Yc d| = sSup {r : ℝ | 0 ≤ r ∧ Summable fun n : ℕ => |b d n| * r ^ n} := by
  have h0 : 0 ≤ sSup {r : ℝ | 0 ≤ r ∧ Summable fun n : ℕ => |b d n| * r ^ n} :=
    Real.sSup_nonneg fun r hr => hr.1
  rw [Yc, abs_neg, abs_of_nonneg h0]

/-- **The critical activity is negative.** -/
theorem Yc_neg : Yc d < 0 := by
  have h := abs_Yc_pos hd
  rw [abs_Yc_eq hd] at h
  rw [Yc]; linarith

lemma Yc_eq_neg_abs : Yc d = -|Yc d| := by rw [abs_of_neg (Yc_neg hd), neg_neg]

omit hd in
lemma zero_mem_radiusSet : (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ Summable fun n : ℕ => |b d n| * r ^ n} := by
  refine ⟨le_rfl, summable_of_ne_finset_zero (s := {0}) fun n hn => ?_⟩
  rw [Finset.mem_singleton] at hn
  rw [zero_pow hn, mul_zero]

/-- Upper bound: `|Yc| ≤ 1 / s`, `s` the volume of one sphere of unit diameter. -/
theorem abs_Yc_le : |Yc d| ≤ 1 / volume.real (ball (0 : Space d) (1 / 2)) := by
  rw [abs_Yc_eq hd]
  exact csSup_le ⟨0, zero_mem_radiusSet⟩ fun r hr => le_of_mem_radiusSet hd hr.2

/-- Inside the disc there is room for a slightly larger radius of absolute convergence. -/
lemma exists_summable_rho {x : ℝ} (hx : 0 ≤ x) (h : x < |Yc d|) :
    ∃ r, x < r ∧ Summable fun m => rhoInf (Space d) 1 m * r ^ m := by
  rw [abs_Yc_eq hd] at h
  obtain ⟨r, hr, hxr⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_radiusSet⟩ h
  obtain ⟨r', h1, h2⟩ := exists_between hxr
  exact ⟨r', h1, summable_rho_of_b hd (hx.trans h1.le) h2 hr.2⟩

lemma summable_b_of_lt {r : ℝ} (hr : 0 ≤ r) (h : r < |Yc d|) :
    Summable fun n => |b d n| * r ^ n := by
  have := nontrivial_space hd
  obtain ⟨r', h1, h2⟩ := exists_summable_rho hd hr h
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_b_of_rho hd (hr.trans h1.le) h2)
  gcongr

lemma not_summable_b {r : ℝ} (h : |Yc d| < r) : ¬ Summable fun n => |b d n| * r ^ n := by
  intro h1
  rw [abs_Yc_eq hd] at h
  have h2 : 0 ≤ r := (Real.sSup_nonneg fun r (hr : r ∈ {r : ℝ | 0 ≤ r ∧
    Summable fun n : ℕ => |b d n| * r ^ n}) => hr.1).trans h.le
  exact absurd (le_csSup (bddAbove_radiusSet hd) ⟨h2, h1⟩) (not_le.2 h)

lemma hasSum_pressure {Y : ℂ} (hY : ‖Y‖ < |Yc d|) :
    HasSum (fun n : ℕ => (b d n : ℂ) * Y ^ n) (pressure d Y) := by
  refine Summable.hasSum (Summable.of_norm ?_)
  refine (summable_b_of_lt hd (norm_nonneg Y) hY).congr fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

/-- **The pressure is analytic in the disc `|Y| < |Yc|`.** -/
theorem pressure_analytic : AnalyticOnNhd ℂ (pressure d) (ball 0 |Yc d|) := by
  intro Y hY
  obtain ⟨r, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hY)
  have hr : 0 < r := (norm_nonneg Y).trans_lt h1
  have h := (hasFPowerSeriesOnBall_of_series hr
    ((summable_b_of_lt hd hr.le h2).congr fun n => by rw [Complex.norm_real, Real.norm_eq_abs])
    fun z hz => hasSum_pressure hd (hz.trans h2)).analyticOnNhd
  rw [eball_ofReal] at h
  exact h Y (mem_ball_zero_iff.2 h1)

/-- With `Y = -t` the series of `-p` has nonnegative coefficients. -/
lemma b_mul_neg_pow (n : ℕ) (t : ℂ) : (b d n : ℂ) * (-t) ^ n = -((|b d n| : ℝ) * t ^ n) := by
  have := nontrivial_space hd
  cases n with
  | zero => simp [b_zero hd]
  | succ m =>
    rw [abs_b_succ hd, b_succ hd, neg_pow t]
    have h : ((-1 : ℂ) ^ m) * (-1) ^ (m + 1) = -1 := by
      rw [← pow_add, show m + (m + 1) = 2 * m + 1 by ring, pow_succ, pow_mul]; norm_num
    push_cast
    linear_combination ((rhoInf (Space d) 1 m : ℂ) / (m + 1) * t ^ (m + 1)) * h

/-- **The first singularity of the pressure lies at the negative activity `Yc`** (Groeneveld): `p` has
no analytic continuation to a neighbourhood of `Yc`. -/
theorem pressure_singular : SingularPoint (pressure d) (ball 0 |Yc d|) (Yc d : ℂ) := by
  have hf : ∀ z : ℂ, ‖z‖ < |Yc d| →
      HasSum (fun n : ℕ => ((|b d n| : ℝ) : ℂ) * z ^ n) (-pressure d (-z)) := by
    intro z hz
    have h := (hasSum_pressure hd (Y := -z) (by rwa [norm_neg])).neg
    refine h.congr_fun fun n => ?_
    rw [b_mul_neg_pow hd, neg_neg]
  have h := pringsheim (fun n => abs_nonneg (b d n)) (abs_Yc_pos hd)
    (fun r hr hrR => summable_b_of_lt hd hr hrR) (fun r hr => not_summable_b hd hr) hf
  rintro ⟨q, hq, hfreq⟩
  have hY : (Yc d : ℂ) = -((|Yc d| : ℝ) : ℂ) := by
    conv_lhs => rw [Yc_eq_neg_abs hd]
    push_cast; rfl
  refine h ⟨fun z => -q (-z), ?_, ?_⟩
  · refine AnalyticAt.neg (AnalyticAt.comp (g := q) (f := fun z : ℂ => -z) ?_ analyticAt_id.neg)
    rw [← hY]; exact hq
  · have ht : Tendsto (fun y : ℂ => -y) (𝓝[ball 0 |Yc d|] (Yc d : ℂ))
        (𝓝[ball 0 |Yc d|] ((|Yc d| : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 := (continuous_neg (G := ℂ)).tendsto (Yc d : ℂ)
        rw [hY, neg_neg] at h1
        rw [hY]
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simpa using hy
    refine ht.frequently (hfreq.mono fun y hy => ?_)
    have hc : Tendsto (fun z : ℂ => -z) (𝓝 (-y)) (𝓝 y) := by
      simpa using (continuous_neg (G := ℂ)).tendsto (-y)
    filter_upwards [hc.eventually hy] with z hz
    rw [hz]

lemma summable_insertion_box {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r)
    (h : Summable fun m => rhoInf (Space d) 1 m * r ^ m) :
    Summable fun m => PowerSeries.coeff m (insertion 1 (box d L) (box d L)) * r ^ m := by
  have := nontrivial_space hd
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (coeff_insertion_nonneg one_pos
    (measurableSet_box d L) (volume_box_ne_top d L) _ m) (pow_nonneg hr _)) (fun m => ?_)
    (h.mul_left (L ^ d))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_insertion_box_le one_pos hd hL.le m) (pow_nonneg hr _)

/-- In the disc `|z| < |Yc|` the partition function of a box is the exponential of its series. -/
lemma exp_logXi_box {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : ‖z‖ < |Yc d|) :
    Complex.exp (logXi 1 (box d L) z) = Xi 1 (box d L) z := by
  have := nontrivial_space hd
  obtain ⟨r, h1, h2⟩ := exists_summable_rho hd (norm_nonneg z) hz
  exact exp_logXi one_pos (measurableSet_box d L) (volume_box_ne_top d L)
    (summable_insertion_box hd hL ((norm_nonneg z).trans h1.le) h2) h1

/-- The logarithm per volume converges to the pressure. -/
lemma tendsto_logXi_box {z : ℂ} (hz : ‖z‖ < |Yc d|) :
    Tendsto (fun L : ℝ => logXi 1 (box d L) z / (L : ℂ) ^ d) atTop (𝓝 (pressure d z)) := by
  have := nontrivial_space hd
  obtain ⟨r, h1, h2⟩ := exists_summable_rho hd (norm_nonneg z) hz
  have hr : 0 ≤ r := (norm_nonneg z).trans h1.le
  have h3 : pressure d z = ∑' m : ℕ, ((((-1) ^ m * rhoInf (Space d) 1 m : ℝ) : ℂ)) / (m + 1) *
      z ^ (m + 1) := by
    have h4 := hasSum_pressure hd hz
    rw [← h4.tsum_eq, h4.summable.tsum_eq_zero_add, b_zero hd]
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    refine tsum_congr fun m => ?_
    rw [b_succ hd]; push_cast; ring
  rw [h3]
  have h4 : ∀ L : ℝ, logXi 1 (box d L) z / (L : ℂ) ^ d = ∑' m : ℕ,
      ((((-1) ^ m * (PowerSeries.coeff m (insertion 1 (box d L) (box d L)) / L ^ d) : ℝ) : ℂ)) /
        (m + 1) * z ^ (m + 1) := by
    intro L
    rw [logXi, ← tsum_div_const]
    refine tsum_congr fun m => ?_
    push_cast; ring
  simp only [h4]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun m => r * (rhoInf (Space d) 1 m * r ^ m)) (h2.mul_left r) (fun m => ?_) ?_
  · have h5 := ((tendsto_insertion_box one_pos hd m).const_mul ((-1) ^ m))
    exact (((Complex.continuous_ofReal.tendsto _).comp h5).div_const _).mul_const _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL m
    have h5 : 0 ≤ PowerSeries.coeff m (insertion 1 (box d L) (box d L)) / L ^ d :=
      div_nonneg (coeff_insertion_nonneg one_pos (measurableSet_box d L)
        (volume_box_ne_top d L) _ m) (pow_nonneg hL.le _)
    have h6 : PowerSeries.coeff m (insertion 1 (box d L) (box d L)) / L ^ d ≤
        rhoInf (Space d) 1 m := by
      rw [div_le_iff₀ (pow_pos hL d), mul_comm]
      exact coeff_insertion_box_le one_pos hd hL.le m
    have h7 : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
      have : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; ring
    rw [norm_mul, norm_div, Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Real.norm_eq_abs, abs_of_nonneg h5, h7, norm_pow]
    calc PowerSeries.coeff m (insertion 1 (box d L) (box d L)) / L ^ d / ((m : ℝ) + 1) *
          ‖z‖ ^ (m + 1) ≤ rhoInf (Space d) 1 m * r ^ (m + 1) := by
          refine mul_le_mul ((div_le_self h5 ?_).trans h6)
            (pow_le_pow_left₀ (norm_nonneg z) h1.le _) (by positivity) (rhoInf_nonneg one_pos m)
          linarith [Nat.cast_nonneg (α := ℝ) m]
      _ = r * (rhoInf (Space d) 1 m * r ^ m) := by rw [pow_succ]; ring

/-- **Existence of the thermodynamic limit**: in the disc `|Y| < |Yc|` the partition function of every
box has an analytic logarithm, and the logarithm per volume converges to `p`. -/
theorem isPressure_pressure : IsPressure d 1 (ball 0 |Yc d|) (pressure d) := by
  have := nontrivial_space hd
  refine ⟨fun L => logXi 1 (box d L), ?_, fun z hz => tendsto_logXi_box hd (mem_ball_zero_iff.1 hz)⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  refine ⟨fun z hz => ?_, logXi_zero _ _, fun z hz => exp_logXi_box hd hL (mem_ball_zero_iff.1 hz)⟩
  obtain ⟨r, h1, h2⟩ := exists_summable_rho hd (norm_nonneg z) (mem_ball_zero_iff.1 hz)
  have h3 : Summable fun m => ‖(((-1) ^ m *
      PowerSeries.coeff m (insertion 1 (box d L) (box d L)) : ℝ) : ℂ)‖ * r ^ m := by
    refine (summable_insertion_box hd hL ((norm_nonneg z).trans h1.le) h2).congr fun m => ?_
    rw [Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_eq_abs, abs_of_nonneg (coeff_insertion_nonneg one_pos (measurableSet_box d L)
        (volume_box_ne_top d L) _ m)]
  exact (hasDerivAt_series h3 h1).continuousAt.continuousWithinAt

end Critical

/-! ### The critical pressure is finite -/

/-- Value of a power series at `t`. -/
noncomputable def val (f : PowerSeries ℝ) (t : ℝ) : ℝ := ∑' m : ℕ, PowerSeries.coeff m f * t ^ m

lemma val_mul {f g : PowerSeries ℝ} {t : ℝ}
    (hf : Summable fun m => ‖PowerSeries.coeff m f * t ^ m‖)
    (hg : Summable fun m => ‖PowerSeries.coeff m g * t ^ m‖) :
    val (f * g) t = val f t * val g t := by
  rw [val, val, val, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]; ring

section Finite

variable {d : ℕ} (hd : 0 < d)
include hd

lemma summable_gas {A : Set (Space d)} (hv : volume A ≠ ∞) (t : ℝ) :
    Summable fun m => ‖PowerSeries.coeff m (gas 1 A) * t ^ m‖ := by
  refine (summable_Xi (D := 1) hv t).congr fun k => ?_
  rw [coeff_gas, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_eq_abs, abs_of_nonneg (confVol_nonneg _ _ _), Real.norm_natCast, norm_pow,
    Real.norm_eq_abs]
  ring

lemma Xi_neg_eq {A : Set (Space d)} (t : ℝ) : Xi 1 A (-(t : ℂ)) = ((val (gas 1 A) t : ℝ) : ℂ) := by
  rw [Xi, val, Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  rw [coeff_gas, neg_pow]
  push_cast; ring

section

variable {t : ℝ} (ht0 : 0 < t) (ht : Summable fun m => rhoInf (Space d) 1 m * t ^ m)
include ht0 ht

lemma summable_rho {A T : Set (Space d)} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hT : MeasurableSet T) (hTD : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1) :
    Summable fun m => ‖PowerSeries.coeff m (rho 1 A T) * t ^ m‖ := by
  have := nontrivial_space hd
  have hAv : volume A ≠ ∞ := hAb.measure_lt_top.ne
  have hTb : Bornology.IsBounded T := by
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Bornology.isBounded_empty
    · exact isBounded_closedBall.subset fun y hy => mem_closedBall.2 (hTD y hy x hx)
  have h0 : ∀ m, 0 ≤ PowerSeries.coeff m (rho 1 A T) := fun m =>
    coeff_rho_nonneg one_pos hA hAv hT hTb m
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 m) (pow_nonneg ht0.le m))]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0.le m)
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [rho_empty]
    have h1 := h0 m
    cases m with
    | zero => rw [rhoInf_zero one_pos]; simp
    | succ m =>
      rw [PowerSeries.coeff_one]
      simpa using rhoInf_nonneg (E := Space d) one_pos (m + 1)
  · exact (coeff_rho_le_of_subset one_pos hA hAv hT measurableSet_closedBall isBounded_closedBall
      (fun y hy => mem_closedBall.2 (hTD y hy x hx)) m).trans
      (coeff_rho_le_rhoInf one_pos hA hAb x m)

lemma one_le_val_rho {A T : Set (Space d)} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hT : MeasurableSet T) (hTD : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1) : 1 ≤ val (rho 1 A T) t := by
  have hTb : Bornology.IsBounded T := by
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Bornology.isBounded_empty
    · exact isBounded_closedBall.subset fun y hy => mem_closedBall.2 (hTD y hy x hx)
  have h1 := (summable_rho hd ht0 ht hA hAb hT hTD).of_norm.le_tsum 0 fun m _ =>
    mul_nonneg (coeff_rho_nonneg one_pos hA hAb.measure_lt_top.ne hT hTb m) (pow_nonneg ht0.le m)
  rwa [coeff_zero_rho, pow_zero, one_mul] at h1

/-- **A cell next to an empty cell.** If `S` lies outside the region `A` and no two points of `S ∪ T`
are farther apart than the diameter, the removal of `T` from `A` changes the partition function by a
factor of at most `1 / (t |S|)`, up to the first singularity. -/
lemma val_rho_le {A S T : Set (Space d)} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hST : ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, dist x y ≤ 1) (hAS : Disjoint A S)
    (hSv : 0 < volume.real S) : val (rho 1 A T) t ≤ 1 / (t * volume.real S) := by
  have := nontrivial_space hd
  have hSD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 := fun x hx y hy => hST x (Or.inl hx) y (Or.inl hy)
  have hTD : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1 := fun x hx y hy => hST x (Or.inr hx) y (Or.inr hy)
  have hSne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hSv
  obtain ⟨x₀, hx₀⟩ := hSne
  have hSb : Bornology.IsBounded S :=
    isBounded_closedBall.subset fun y hy => mem_closedBall.2 (hSD y hy x₀ hx₀)
  have hTb : Bornology.IsBounded T := isBounded_closedBall.subset fun y hy =>
    mem_closedBall.2 (hST y (Or.inr hy) x₀ (Or.inl hx₀))
  have hAv : volume A ≠ ∞ := hAb.measure_lt_top.ne
  have hSvt : volume S ≠ ∞ := hSb.measure_lt_top.ne
  -- the region with `S` added
  have hU : MeasurableSet (A ∪ S) := hA.union hS
  have hUb : Bornology.IsBounded (A ∪ S) := hAb.union hSb
  have hdiff : (A ∪ S) \ S = A := by rw [union_sdiff_right, hAS.sdiff_eq_left]
  have hinter : (A ∪ S) ∩ S = S := union_inter_cancel_right
  have h1 := rho_block (D := 1) hU hUb.measure_lt_top.ne hS hSD
  rw [hdiff, hinter] at h1
  set f := insertion 1 A S with hf
  set g := rho 1 (A ∪ S) S with hg
  have hgs := summable_rho hd ht0 ht hU hUb hS hSD
  have hf0 : ∀ m, 0 ≤ PowerSeries.coeff m f := coeff_insertion_nonneg one_pos hA hAv S
  have hfle : ∀ m, PowerSeries.coeff m f ≤ volume.real S * rhoInf (Space d) 1 m := by
    intro m
    rw [hf, coeff_insertion]
    have h2 : ∫ y in S, PowerSeries.coeff m (rho 1 A (closedBall y 1)) ≤
        ∫ _y in S, rhoInf (Space d) 1 m :=
      integral_mono (integrableOn_coeff_rho hA hAv hSvt m) (integrableOn_const hSvt)
        fun y => coeff_rho_le_rhoInf one_pos hA hAb y m
    simpa using h2
  have hfs : Summable fun m => ‖PowerSeries.coeff m f * t ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
      (ht.mul_left (volume.real S))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 m) (pow_nonneg ht0.le m)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hfle m) (pow_nonneg ht0.le m)
  -- `R = 1 + t q R`
  have h2 : val g t = 1 + t * (val f t * val g t) := by
    rw [← val_mul hfs hgs]
    have h3 : Summable fun m => PowerSeries.coeff m g * t ^ m := hgs.of_norm
    rw [val, h3.tsum_eq_zero_add, val, ← tsum_mul_left]
    congr 1
    · rw [hg, coeff_zero_rho, pow_zero, one_mul]
    · refine tsum_congr fun m => ?_
      conv_lhs => rw [h1]
      rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, zero_add]
      ring
  have hg1 : 1 ≤ val g t := one_le_val_rho hd ht0 ht hU hUb hS hSD
  have h3 : t * val f t < 1 := by
    have h4 : (t * val f t) * val g t < 1 * val g t := by
      calc (t * val f t) * val g t = val g t - 1 := by linarith [h2]
        _ < 1 * val g t := by linarith
    exact lt_of_mul_lt_mul_right h4 (by linarith)
  -- `q ≥ |S| ρ(A, T)`
  have h5 : volume.real S * val (rho 1 A T) t ≤ val f t := by
    rw [val, val, ← tsum_mul_left]
    refine ((summable_rho hd ht0 ht hA hAb hT hTD).of_norm.mul_left _).tsum_le_tsum (fun m => ?_)
      hfs.of_norm
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0.le m)
    rw [hf, coeff_insertion]
    have h6 : ∫ _y in S, PowerSeries.coeff m (rho 1 A T) ≤
        ∫ y in S, PowerSeries.coeff m (rho 1 A (closedBall y 1)) :=
      setIntegral_mono_on (integrableOn_const hSvt) (integrableOn_coeff_rho hA hAv hSvt m) hS
        fun y hy => coeff_rho_le_of_subset one_pos hA hAv hT measurableSet_closedBall
          isBounded_closedBall
          (fun x hx => mem_closedBall.2 (hST x (Or.inr hx) y (Or.inl hy))) m
    simpa using h6
  rw [le_div_iff₀ (mul_pos ht0 hSv)]
  calc val (rho 1 A T) t * (t * volume.real S) = t * (volume.real S * val (rho 1 A T) t) := by ring
    _ ≤ t * val f t := by gcongr
    _ ≤ 1 := h3.le

/-- Adding such a cell multiplies the partition function by at least `t |S|`. -/
lemma val_gas_union {A S T : Set (Space d)} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hST : ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, dist x y ≤ 1) (hAS : Disjoint A S) (hTS : Disjoint T S)
    (hAT : Disjoint A T) (hSv : 0 < volume.real S) (h0 : 0 ≤ val (gas 1 A) t) :
    val (gas 1 A) t * (t * volume.real S) ≤ val (gas 1 (A ∪ T)) t := by
  have hTD : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1 := fun x hx y hy => hST x (Or.inr hx) y (Or.inr hy)
  have hSne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hSv
  obtain ⟨x₀, hx₀⟩ := hSne
  have hTb : Bornology.IsBounded T := isBounded_closedBall.subset fun y hy =>
    mem_closedBall.2 (hST y (Or.inr hy) x₀ (Or.inl hx₀))
  have hU := hA.union hT
  have hUb := hAb.union hTb
  have h1 : gas 1 (A ∪ T) * rho 1 (A ∪ T) T = gas 1 A := by
    rw [gas_mul_rho, union_sdiff_right, hAT.sdiff_eq_left]
  have h2 := val_mul (summable_gas hd hUb.measure_lt_top.ne t) (summable_rho hd ht0 ht hU hUb hT hTD)
  rw [h1] at h2
  have h3 := val_rho_le hd ht0 ht hU hUb hS hT hST (disjoint_union_left.2 ⟨hAS, hTS⟩) hSv
  have h4 := one_le_val_rho hd ht0 ht hU hUb hT hTD
  have h5 : 0 ≤ val (gas 1 (A ∪ T)) t := by
    by_contra h
    have : val (gas 1 A) t < 0 := by
      rw [h2]; exact mul_neg_of_neg_of_pos (not_le.1 h) (by linarith)
    linarith
  have h6 : 0 < t * volume.real S := mul_pos ht0 hSv
  rw [h2, mul_assoc]
  refine mul_le_of_le_one_right h5 ?_
  calc val (rho 1 (A ∪ T) T) t * (t * volume.real S) ≤
        1 / (t * volume.real S) * (t * volume.real S) := by gcongr
    _ = 1 := by field_simp

end

end Finite

section Cells

variable {d : ℕ}

/-- A half-open cube with the corner `u` and the side `a`. -/
def cube (u : Fin d → ℝ) (a : ℝ) : Set (Space d) := {x | ∀ k, u k ≤ x k ∧ x k < u k + a}

lemma measurableSet_cube (u : Fin d → ℝ) (a : ℝ) : MeasurableSet (cube u a) := by
  have h : cube u a = ⋂ k, {x : Space d | u k ≤ x k ∧ x k < u k + a} := by ext x; simp [cube]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  have hm : Measurable fun x : Space d => x i :=
    (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).continuous.measurable
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

lemma volume_cube' (u : Fin d → ℝ) {a : ℝ} (ha : 0 ≤ a) : volume.real (cube u a) = a ^ d := by
  have h := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have h1 : cube u a = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.pi univ fun k => Ico (u k) (u k + a)) := by
    ext x; simp [cube, Set.mem_pi]
  rw [measureReal_def, h1,
    h.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Ico, ENNReal.toReal_ofReal ha]

lemma dist_le_of_coord (hd : 0 < d) {x y : Space d} (h : ∀ k, |x k - y k| ≤ 2 * (1 / (2 * d))) :
    dist x y ≤ 1 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.2 ?_
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  calc ∑ k, ‖(x - y) k‖ ^ 2 ≤ ∑ _k : Fin d, (2 * (1 / (2 * d : ℝ))) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Real.norm_eq_abs, PiLp.sub_apply]
        exact pow_le_pow_left₀ (abs_nonneg _) (h k) 2
    _ = 1 / d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hd1

/-- Any finite union of cells of the lattice with spacing `a = 1 / (2d)`: the partition function at the
activity `-t` is at least `(t a^d)^N`, `N` the number of cells, for every `t` up to the first
singularity. The cells are added in the order of decreasing first coordinate, so that the left
neighbour of the new cell is always empty. -/
lemma val_gas_cells (hd : 0 < d) {t : ℝ} (ht0 : 0 < t)
    (ht : Summable fun m => rhoInf (Space d) 1 m * t ^ m) (M : ℕ) (s : Finset (Fin d → Fin M)) :
    (t * (1 / (2 * d) : ℝ) ^ d) ^ s.card ≤
      val (gas 1 (⋃ i ∈ s, cube (fun k => 1 / (2 * d) * ((i k : ℕ) : ℝ)) (1 / (2 * d)))) t := by
  classical
  set a : ℝ := 1 / (2 * d) with ha
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 < a := by positivity
  let k₀ : Fin d := ⟨0, hd⟩
  let T : (Fin d → Fin M) → Set (Space d) := fun i => cube (fun k => a * ((i k : ℕ) : ℝ)) a
  let S : (Fin d → Fin M) → Set (Space d) := fun i =>
    cube (fun k => a * ((i k : ℕ) : ℝ) - if k = k₀ then a else 0) a
  show _ ≤ val (gas 1 (⋃ i ∈ s, T i)) t
  induction s using Finset.induction_on_min_value (fun i : Fin d → Fin M => ((i k₀ : ℕ))) with
  | empty =>
    have h1 : gas 1 (∅ : Set (Space d)) = 1 := by
      ext n
      rw [coeff_gas, PowerSeries.coeff_one]
      cases n with
      | zero => simp [confVol_zero]
      | succ n => simp [confVol_empty]
    simp only [Finset.card_empty, pow_zero, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, h1]
    rw [val, tsum_eq_single 0]
    · simp
    · intro n hn; rw [PowerSeries.coeff_one]; simp [hn]
  | insert i s his hmin ih =>
    have hA : MeasurableSet (⋃ j ∈ s, T j) :=
      Finset.measurableSet_biUnion s fun j _ => measurableSet_cube _ _
    have hcubeb : ∀ j, Bornology.IsBounded (T j) := by
      intro j
      refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt (∑ k, (a * ((j k : ℕ) : ℝ) + a) ^ 2),
        fun x hx => ?_⟩
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
      rw [Real.norm_eq_abs, sq_abs]
      have h1 : 0 ≤ a * ((j k : ℕ) : ℝ) := by positivity
      exact pow_le_pow_left₀ (h1.trans (hx k).1) (hx k).2.le 2
    have hAb : Bornology.IsBounded (⋃ j ∈ s, T j) :=
      (Bornology.isBounded_biUnion_finset s).2 fun j _ => hcubeb j
    have hdisjT : ∀ j, j ≠ i → Disjoint (T j) (T i) := by
      intro j hj
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hj
      have hk' : (j k : ℕ) ≠ (i k : ℕ) := fun h => hk (Fin.ext h)
      have h1 := hx k
      have h2 := hx' k
      rcases lt_or_gt_of_ne hk' with h | h
      · have h3 : ((j k : ℕ) : ℝ) + 1 ≤ ((i k : ℕ) : ℝ) := by exact_mod_cast h
        nlinarith [h1.2, h2.1, mul_le_mul_of_nonneg_left h3 ha0.le]
      · have h3 : ((i k : ℕ) : ℝ) + 1 ≤ ((j k : ℕ) : ℝ) := by exact_mod_cast h
        nlinarith [h1.1, h2.2, mul_le_mul_of_nonneg_left h3 ha0.le]
    have hAS : Disjoint (⋃ j ∈ s, T j) (S i) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [mem_iUnion] at hx
      obtain ⟨j, hj, hxj⟩ := hx
      have h1 := hxj k₀
      have h2 := (hx' k₀).2
      simp only [ite_true] at h2
      have h3 : ((i k₀ : ℕ) : ℝ) ≤ ((j k₀ : ℕ) : ℝ) := by exact_mod_cast hmin j hj
      nlinarith [h1.1, mul_le_mul_of_nonneg_left h3 ha0.le]
    have hTS : Disjoint (T i) (S i) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      have h1 := hx k₀
      have h2 := (hx' k₀).2
      simp only [ite_true] at h2
      linarith [h1.1]
    have hAT : Disjoint (⋃ j ∈ s, T j) (T i) := by
      rw [disjoint_iUnion₂_left]
      exact fun j hj => hdisjT j fun h => his (h ▸ hj)
    have hST : ∀ x ∈ S i ∪ T i, ∀ y ∈ S i ∪ T i, dist x y ≤ 1 := by
      have hbd : ∀ x ∈ S i ∪ T i, ∀ k, a * ((i k : ℕ) : ℝ) - a ≤ x k ∧
          x k ≤ a * ((i k : ℕ) : ℝ) + a := by
        intro x hx k
        rcases hx with hx | hx
        · have h1 := hx k
          by_cases hk : k = k₀
          · simp only [hk, ite_true] at h1 ⊢
            constructor <;> linarith [h1.1, h1.2]
          · simp only [hk, ite_false] at h1
            constructor <;> linarith [h1.1, h1.2]
        · have h1 := hx k
          constructor <;> linarith [h1.1, h1.2]
      intro x hx y hy
      refine dist_le_of_coord hd fun k => ?_
      rw [← ha]
      have h1 := hbd x hx k
      have h2 := hbd y hy k
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hSv : volume.real (S i) = a ^ d := volume_cube' _ ha0.le
    have h0 : 0 ≤ val (gas 1 (⋃ j ∈ s, T j)) t := le_trans (by positivity) ih
    have h1 := val_gas_union hd ht0 ht hA hAb (measurableSet_cube _ _) (measurableSet_cube _ _)
      hST hAS hTS hAT (by rw [hSv]; positivity) h0
    have h2 : ⋃ j ∈ insert i s, T j = (⋃ j ∈ s, T j) ∪ T i := by
      rw [Finset.set_biUnion_insert, union_comm]
    rw [h2, Finset.card_insert_of_notMem his, pow_succ]
    rw [hSv] at h1
    refine le_trans ?_ h1
    gcongr

/-- The box as a union of cells. -/
lemma box_eq_cells (hd : 0 < d) (M : ℕ) : box d (1 / (2 * d) * M) =
    ⋃ i ∈ (Finset.univ : Finset (Fin d → Fin M)),
      cube (fun k => 1 / (2 * d) * ((i k : ℕ) : ℝ)) (1 / (2 * d)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set a : ℝ := 1 / (2 * d) with ha
  have ha0 : 0 < a := by positivity
  ext x
  simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
  constructor
  · intro hx
    have h1 : ∀ k, ⌊x k / a⌋₊ < M := fun k => by
      rw [Nat.floor_lt (div_nonneg (hx k).1 ha0.le), div_lt_iff₀ ha0, mul_comm]
      exact (hx k).2
    refine ⟨fun k => ⟨⌊x k / a⌋₊, h1 k⟩, fun k => ?_⟩
    have h2 := Nat.floor_le (div_nonneg (hx k).1 ha0.le)
    have h3 := Nat.lt_floor_add_one (x k / a)
    rw [le_div_iff₀ ha0] at h2
    rw [div_lt_iff₀ ha0] at h3
    constructor <;> [skip; skip] <;> simp only <;> nlinarith
  · rintro ⟨i, hi⟩ k
    have h1 := hi k
    have h2 : ((i k : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast (i k).2
    have h3 : (0 : ℝ) ≤ a * ((i k : ℕ) : ℝ) := by positivity
    constructor
    · linarith [h1.1]
    · nlinarith [h1.2, mul_le_mul_of_nonneg_left h2 ha0.le]

end Cells

section CriticalPressure

variable {d : ℕ} (hd : 0 < d)
include hd

lemma logXi_neg_real {L t : ℝ} : (logXi 1 (box d L) (-(t : ℂ))).im = 0 := by
  have h : logXi 1 (box d L) (-(t : ℂ)) = ((∑' m : ℕ, ((-1) ^ m *
      PowerSeries.coeff m (insertion 1 (box d L) (box d L))) / ((m : ℝ) + 1) *
      (-t) ^ (m + 1) : ℝ) : ℂ) := by
    rw [logXi, Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    push_cast; ring
  rw [h, Complex.ofReal_im]

/-- **A bound for the pressure up to the first singularity**: `-p(-t) ≤ (2d)^d ln ((2d)^d / t)`. -/
lemma tsum_b_le {t : ℝ} (ht0 : 0 < t) (ht : t < |Yc d|) :
    ∑' n : ℕ, |b d n| * t ^ n ≤ (2 * d) ^ d * Real.log ((2 * d) ^ d / t) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set a : ℝ := 1 / (2 * d) with ha
  have ha0 : 0 < a := by positivity
  have hz : ‖(-(t : ℂ))‖ < |Yc d| := by
    rwa [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  have hts : Summable fun m => rhoInf (Space d) 1 m * t ^ m := by
    obtain ⟨r, h1, h2⟩ := exists_summable_rho hd ht0.le ht
    have := nontrivial_space hd
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (rhoInf_nonneg one_pos m)
      (pow_nonneg ht0.le m)) (fun m => ?_) h2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le h1.le m) (rhoInf_nonneg one_pos m)
  have h1 : ((∑' n : ℕ, |b d n| * t ^ n : ℝ) : ℂ) = -pressure d (-(t : ℂ)) := by
    rw [← (hasSum_pressure hd hz).tsum_eq, ← tsum_neg, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [b_mul_neg_pow hd]; push_cast; ring
  have h2 : ∑' n : ℕ, |b d n| * t ^ n = -(pressure d (-(t : ℂ))).re := by
    rw [← Complex.neg_re, ← h1, Complex.ofReal_re]
  have hta : 0 < t * a ^ d := by positivity
  -- lower bound for the logarithm in the boxes of side `a M`
  have h3 : ∀ M : ℕ, 0 < M → a⁻¹ ^ d * Real.log (t * a ^ d) ≤
      (logXi 1 (box d (a * M)) (-(t : ℂ)) / ((a * M : ℝ) : ℂ) ^ d).re := by
    intro M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have hL : 0 < a * M := by positivity
    have h4 := exp_logXi_box hd hL hz
    rw [Xi_neg_eq hd] at h4
    have h5 : ((logXi 1 (box d (a * M)) (-(t : ℂ))).re : ℂ) = logXi 1 (box d (a * M)) (-(t : ℂ)) :=
      Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, logXi_neg_real hd])
    rw [← h5, ← Complex.ofReal_exp, Complex.ofReal_inj] at h4
    have h6 := val_gas_cells hd ht0 hts M Finset.univ
    rw [← box_eq_cells hd M, ← ha, ← h4, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at h6
    have h7 := Real.log_le_log (pow_pos hta _) h6
    rw [Real.log_exp, Real.log_pow] at h7
    have h8 : (logXi 1 (box d (a * M)) (-(t : ℂ)) / ((a * M : ℝ) : ℂ) ^ d).re =
        (logXi 1 (box d (a * M)) (-(t : ℂ))).re / (a * M) ^ d := by
      rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
    rw [h8, le_div_iff₀ (pow_pos hL d)]
    calc a⁻¹ ^ d * Real.log (t * a ^ d) * (a * M) ^ d =
          ((M ^ d : ℕ) : ℝ) * Real.log (t * a ^ d) := by
          push_cast; rw [mul_pow, inv_pow]; field_simp
      _ ≤ _ := h7
  have h4 : Tendsto (fun M : ℕ => a * (M : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha0
  have h5 : Tendsto (fun M : ℕ => (logXi 1 (box d (a * M)) (-(t : ℂ)) / ((a * M : ℝ) : ℂ) ^ d).re)
      atTop (𝓝 (pressure d (-(t : ℂ))).re) :=
    (Complex.continuous_re.tendsto _).comp ((tendsto_logXi_box hd hz).comp h4)
  have h6 : a⁻¹ ^ d * Real.log (t * a ^ d) ≤ (pressure d (-(t : ℂ))).re :=
    ge_of_tendsto h5 (by filter_upwards [eventually_gt_atTop 0] with M hM using h3 M hM)
  have h7 : (2 * d : ℝ) ^ d = a⁻¹ ^ d := by rw [ha, one_div, inv_inv]
  have h8 : Real.log ((2 * d : ℝ) ^ d / t) = -Real.log (t * a ^ d) := by
    rw [← Real.log_inv, h7, mul_inv, inv_pow, div_eq_mul_inv, mul_comm]
  rw [h2, h8, h7]
  linarith

lemma sum_range_b_le (N : ℕ) : ∑ n ∈ Finset.range N, |b d n| * |Yc d| ^ n ≤
    (2 * d) ^ d * Real.log ((2 * d) ^ d / |Yc d|) := by
  have hc := abs_Yc_pos hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : Tendsto (fun t : ℝ => ∑ n ∈ Finset.range N, |b d n| * t ^ n) (𝓝[<] |Yc d|)
      (𝓝 (∑ n ∈ Finset.range N, |b d n| * |Yc d| ^ n)) := by
    have h2 : Continuous fun t : ℝ => ∑ n ∈ Finset.range N, |b d n| * t ^ n := by fun_prop
    exact (h2.tendsto _).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun t : ℝ => (2 * d : ℝ) ^ d * Real.log ((2 * d) ^ d / t)) (𝓝[<] |Yc d|)
      (𝓝 ((2 * d) ^ d * Real.log ((2 * d) ^ d / |Yc d|))) := by
    have h4 : ContinuousAt (fun t : ℝ => (2 * d : ℝ) ^ d * Real.log ((2 * d) ^ d / t)) |Yc d| := by
      refine continuousAt_const.mul (ContinuousAt.log ?_ ?_)
      · exact continuousAt_const.div continuousAt_id hc.ne'
      · positivity
    exact h4.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h1 h3 ?_
  filter_upwards [Ioo_mem_nhdsLT hc] with t ht
  refine le_trans ?_ (tsum_b_le hd ht.1 ht.2)
  exact (summable_b_of_lt hd ht.1.le ht.2).sum_le_tsum _ fun n _ =>
    mul_nonneg (abs_nonneg _) (pow_nonneg ht.1.le n)

/-- The series of the pressure converges absolutely at the critical activity. -/
theorem summable_b_Yc : Summable fun n => |b d n| * |Yc d| ^ n :=
  summable_of_sum_range_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) n))
    (sum_range_b_le hd)

lemma pc_eq : pc d = -∑' n : ℕ, |b d n| * |Yc d| ^ n := by
  rw [pc, ← tsum_neg]
  refine tsum_congr fun n => ?_
  have h := b_mul_neg_pow hd n (|Yc d| : ℝ)
  have h1 : ((b d n * (-|Yc d|) ^ n : ℝ) : ℂ) = ((-(|b d n| * |Yc d| ^ n) : ℝ) : ℂ) := by
    push_cast; exact h
  rw [Complex.ofReal_inj, ← Yc_eq_neg_abs hd] at h1
  exact h1

/-- **The critical pressure is negative.** -/
theorem pc_neg : pc d < 0 := by
  have := nontrivial_space hd
  have h1 := (summable_b_Yc hd).le_tsum 1 fun n _ =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) n)
  have h2 : |b d 1| = 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, abs_b_succ hd, rhoInf_zero one_pos]; norm_num
  rw [h2, pow_one, one_mul] at h1
  rw [pc_eq hd]
  linarith [abs_Yc_pos hd]

/-- **The critical pressure is finite**, with an explicit bound. -/
theorem abs_pc_le : |pc d| ≤ (2 * d) ^ d * Real.log ((2 * d) ^ d / |Yc d|) := by
  rw [pc_eq hd, abs_neg, abs_of_nonneg (tsum_nonneg fun n =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) n))]
  exact (summable_b_Yc hd).tsum_le_of_sum_range_le (sum_range_b_le hd)

/-- **At the critical activity the pressure takes the value `pc`**, the limit from inside the disc. -/
theorem pressure_tendsto :
    Tendsto (pressure d) (𝓝[ball 0 |Yc d|] (Yc d : ℂ)) (𝓝 (pc d : ℂ)) := by
  have h1 : ContinuousOn (fun Y : ℂ => ∑' n : ℕ, (b d n : ℂ) * Y ^ n) (closedBall 0 |Yc d|) := by
    refine continuousOn_tsum (fun n => by fun_prop) (summable_b_Yc hd) fun n Y hY => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have := mem_closedBall_zero_iff.1 hY
    gcongr
  have h2 : (Yc d : ℂ) ∈ closedBall (0 : ℂ) |Yc d| := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have h3 := (h1 _ h2).mono ball_subset_closedBall
  have h4 : ∑' n : ℕ, (b d n : ℂ) * (Yc d : ℂ) ^ n = (pc d : ℂ) := by
    rw [pc, Complex.ofReal_tsum]
    exact tsum_congr fun n => by push_cast; rfl
  have h5 : Tendsto (fun Y : ℂ => ∑' n : ℕ, (b d n : ℂ) * Y ^ n) (𝓝[ball 0 |Yc d|] (Yc d : ℂ))
      (𝓝 (∑' n : ℕ, (b d n : ℂ) * (Yc d : ℂ) ^ n)) := h3
  rw [h4] at h5
  exact h5

/-- The first Mayer coefficients and the alternation of signs (Groeneveld). -/
theorem b_signs : b d 0 = 0 ∧ b d 1 = 1 ∧ ∀ n, 0 < (-1) ^ n * b d (n + 1) := by
  have := nontrivial_space hd
  refine ⟨b_zero hd, ?_, fun n => ?_⟩
  · rw [show (1 : ℕ) = 0 + 1 from rfl, b_succ hd, rhoInf_zero one_pos]; norm_num
  · have h1 : 0 < rhoInf (Space d) 1 n :=
      (pow_pos (halfBall_pos hd) n).trans_le (pow_le_rhoInf one_pos n)
    have h2 : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [b_succ hd, mul_div_assoc, ← mul_assoc, h2, one_mul]
    positivity

/-- **The second Mayer coefficient** is minus one half of the volume excluded by one sphere,
`b_2 = -v_d / 2`. -/
theorem b_two : b d 2 = -volume.real (closedBall (0 : Space d) 1) / 2 := by
  have := nontrivial_space hd
  have hV : ∀ A : Set (Space d), MeasurableSet A → volume A ≠ ∞ → confVol 1 A 1 = volume.real A := by
    intro A hA hv
    rw [show (1 : ℕ) = 0 + 1 from rfl, confVol_succ 1 hA hv 0]
    simp [confVol_zero]
  have h1 : ∀ᶠ n : ℕ in atTop,
      PowerSeries.coeff 1 (rho 1 (ball (0 : Space d) n) (closedBall 0 1)) =
        volume.real (closedBall (0 : Space d) 1) := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hsub : closedBall (0 : Space d) 1 ⊆ ball 0 n :=
      closedBall_subset_ball (by exact_mod_cast hn)
    have hv : volume (ball (0 : Space d) (n : ℝ)) ≠ ∞ := measure_ball_lt_top.ne
    have h2 := congrArg (PowerSeries.coeff 1)
      (gas_mul_rho 1 (ball (0 : Space d) (n : ℝ)) (closedBall 0 1))
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ] at h2
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add, coeff_zero_rho,
      coeff_gas, confVol_zero, hV _ measurableSet_ball hv,
      hV _ (measurableSet_ball.diff measurableSet_closedBall) (volume_diff_ne_top hv _),
      measureReal_sdiff hsub measurableSet_closedBall] at h2
    norm_num at h2
    linarith
  have h3 : rhoInf (Space d) 1 1 = volume.real (closedBall (0 : Space d) 1) :=
    tendsto_nhds_unique (tendsto_rhoInf one_pos 1) (tendsto_const_nhds.congr' (h1.mono fun n h => h.symm))
  rw [show (2 : ℕ) = 1 + 1 from rfl, b_succ hd, h3]
  norm_num

/-- **The hard-sphere gas in any dimension `d ≥ 1`** (unit diameter), from its definition:

* the limit of large boxes exists for all complex activities with `|Y| < |Yc|`, and the pressure is
  analytic there;
* the Mayer coefficients per volume converge, and their signs alternate, `b_1 = 1`;
* the first singularity lies at the negative activity `Yc`: `p` has no analytic continuation through
  it;
* the critical pressure `pc`, the limit of `p` at `Yc`, is finite and negative. -/
theorem hard_sphere_pressure :
    Yc d < 0 ∧ pc d < 0 ∧
    IsPressure d 1 (ball 0 |Yc d|) (pressure d) ∧
    AnalyticOnNhd ℂ (pressure d) (ball 0 |Yc d|) ∧
    (b d 0 = 0 ∧ b d 1 = 1 ∧ ∀ n, 0 < (-1) ^ n * b d (n + 1)) ∧
    SingularPoint (pressure d) (ball 0 |Yc d|) (Yc d : ℂ) ∧
    Tendsto (pressure d) (𝓝[ball 0 |Yc d|] (Yc d : ℂ)) (𝓝 (pc d : ℂ)) :=
  ⟨Yc_neg hd, pc_neg hd, isPressure_pressure hd, pressure_analytic hd, b_signs hd,
    pressure_singular hd, pressure_tendsto hd⟩

end CriticalPressure

/-- In three dimensions `p = Y - (2π/3) Y² + …`. -/
theorem b_two_three : b 3 1 = 1 ∧ b 3 2 = -(2 * Real.pi / 3) := by
  refine ⟨(b_signs (d := 3) (by norm_num)).2.1, ?_⟩
  rw [b_two (by norm_num), measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball,
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  ring

end

section

/-! ## B. Stationary regions -/

variable {d : ℕ}

/-- Divergence of a vector field. -/
noncomputable def divergence (X : Space d → Space d) (x : Space d) : ℝ :=
  ∑ i, fderiv ℝ X x (EuclideanSpace.single i 1) i

/-- Test fields: vector fields of class `C¹` with compact support. -/
def IsTestField (X : Space d → Space d) : Prop := ContDiff ℝ 1 X ∧ HasCompactSupport X

/-- **Perimeter** (De Giorgi): the supremum of `∫_Ω div X` over the test fields with `|X| ≤ 1`. For a
region with a smooth boundary it is the area of the boundary. -/
noncomputable def perimeter (Ω : Set (Space d)) : ℝ≥0∞ :=
  ⨆ (X : Space d → Space d) (_ : IsTestField X ∧ ∀ x, ‖X x‖ ≤ 1),
    ENNReal.ofReal (∫ x in Ω, divergence X x)

/-- Energy of a region of the reversed phase: `σ · surface - μ · volume`. In the magnet `σ = Σ` is the
interface tension and `μ = 2 M₀ |h|` the gain of field energy per volume. -/
noncomputable def energy (σ μ : ℝ) (Ω : Set (Space d)) : ℝ :=
  σ * (perimeter Ω).toReal - μ * volume.real Ω

/-- Deformation of space along the vector field `X`: `x ↦ x + t X(x)`. -/
def deform (X : Space d → Space d) (t : ℝ) (x : Space d) : Space d := x + t • X x

/-- `Ω` is **stationary**: under every deformation along a test field the energy does not change to
first order. -/
def IsStationary (σ μ : ℝ) (Ω : Set (Space d)) : Prop :=
  ∀ X, IsTestField X → HasDerivAt (fun t => energy σ μ (deform X t '' Ω)) 0 0

/-! ### Elementary properties -/

lemma sum_coord_smul (v : Space d) : ∑ i, v i • (EuclideanSpace.single i (1 : ℝ)) = v := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  simpa using h

lemma fderiv_coord {X : Space d → Space d} {x : Space d} (hX : DifferentiableAt ℝ X x) (i : Fin d)
    (v : Space d) : fderiv ℝ (fun y => X y i) x v = fderiv ℝ X x v i := by
  have h := (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).hasFDerivAt.comp x
    hX.hasFDerivAt
  have h1 : fderiv ℝ (fun y => X y i) x = _ := h.fderiv
  rw [h1]; rfl

lemma continuous_divergence {X : Space d → Space d} (hX : ContDiff ℝ 1 X) :
    Continuous (divergence X) := by
  unfold divergence
  refine continuous_finsetSum _ fun i _ => ?_
  have h : Continuous fun x => fderiv ℝ X x (EuclideanSpace.single i 1) :=
    (hX.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).continuous.comp h

lemma divergence_eq_zero_of_notMem {X : Space d → Space d} {x : Space d} (hx : x ∉ tsupport X) :
    divergence X x = 0 := by
  have h : fderiv ℝ X x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  simp [divergence, h]

lemma hasCompactSupport_divergence {X : Space d → Space d} (hX : HasCompactSupport X) :
    HasCompactSupport (divergence X) :=
  HasCompactSupport.intro hX fun _ hx => divergence_eq_zero_of_notMem hx

lemma integrable_divergence {X : Space d → Space d} (hX : IsTestField X) :
    Integrable (divergence X) :=
  (continuous_divergence hX.1).integrable_of_hasCompactSupport (hasCompactSupport_divergence hX.2)

/-- The divergence depends on the field near the point only. -/
lemma divergence_congr {X Y : Space d → Space d} {x : Space d} (h : X =ᶠ[𝓝 x] Y) :
    divergence X x = divergence Y x := by
  simp only [divergence, h.fderiv_eq]

/-- **Integration by parts**: `∫ φ div Y = - ∫ ∇φ · Y`. -/
lemma integral_mul_divergence {φ : Space d → ℝ} {Y : Space d → Space d} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hY : ContDiff ℝ 1 Y) :
    ∫ x, φ x * divergence Y x = -∫ x, fderiv ℝ φ x (Y x) := by
  have hYi : ∀ i, ContDiff ℝ 1 fun y => Y y i := fun i =>
    (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).contDiff.comp hY
  have hYd : ∀ x, DifferentiableAt ℝ Y x := fun x => (hY.differentiable one_ne_zero) x
  have hc1 : ∀ i, Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := fun i =>
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc2 : ∀ i, Continuous fun x => fderiv ℝ (fun y => Y y i) x (EuclideanSpace.single i 1) :=
    fun i => ((hYi i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs1 : ∀ i, HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := fun i =>
    hφc.fderiv_apply ℝ _
  have hI1 : ∀ i, Integrable fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) * Y x i := fun i =>
    ((hc1 i).mul (hYi i).continuous).integrable_of_hasCompactSupport (hs1 i).mul_right
  have hI2 : ∀ i, Integrable
      fun x => φ x * fderiv ℝ (fun y => Y y i) x (EuclideanSpace.single i 1) := fun i =>
    (hφ.continuous.mul (hc2 i)).integrable_of_hasCompactSupport hφc.mul_right
  have hI3 : ∀ i, Integrable fun x => φ x * Y x i := fun i =>
    (hφ.continuous.mul (hYi i).continuous).integrable_of_hasCompactSupport hφc.mul_right
  have h1 : ∀ x, φ x * divergence Y x =
      ∑ i, φ x * fderiv ℝ (fun y => Y y i) x (EuclideanSpace.single i 1) := fun x => by
    rw [divergence, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [fderiv_coord (hYd x)]
  have h2 : ∀ x, fderiv ℝ φ x (Y x) =
      ∑ i, fderiv ℝ φ x (EuclideanSpace.single i 1) * Y x i := fun x => by
    conv_lhs => rw [← sum_coord_smul (Y x), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  simp only [h1, h2]
  rw [integral_finsetSum _ fun i _ => hI2 i, integral_finsetSum _ fun i _ => hI1 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hI1 i) (hI2 i) (hI3 i) (fun x _ => hφ.differentiable one_ne_zero x)
    (fun x _ => (hYi i).differentiable one_ne_zero x)

lemma divergence_sub_const (c x : Space d) : divergence (fun y => y - c) x = d := by
  have h : fderiv ℝ (fun y : Space d => y - c) x = ContinuousLinearMap.id ℝ (Space d) := by
    rw [fderiv_sub_const, fderiv_fun_id]
  simp [divergence, h]

/-- The perimeter does not see null sets. -/
lemma perimeter_congr {Ω Ω' : Set (Space d)} (h : Ω =ᵐ[volume] Ω') : perimeter Ω = perimeter Ω' := by
  unfold perimeter
  refine iSup_congr fun X => iSup_congr fun _ => ?_
  rw [setIntegral_congr_set h]

lemma energy_congr (σ μ : ℝ) {Ω Ω' : Set (Space d)} (h : Ω =ᵐ[volume] Ω') :
    energy σ μ Ω = energy σ μ Ω' := by
  rw [energy, energy, perimeter_congr h, measureReal_congr h]

lemma le_perimeter (Ω : Set (Space d)) {X : Space d → Space d} (hX : IsTestField X)
    (hX1 : ∀ x, ‖X x‖ ≤ 1) : ENNReal.ofReal (∫ x in Ω, divergence X x) ≤ perimeter Ω :=
  le_iSup₂_of_le X ⟨hX, hX1⟩ le_rfl

lemma perimeter_empty : perimeter (∅ : Set (Space d)) = 0 := by
  simp [perimeter]

lemma energy_empty (σ μ : ℝ) : energy σ μ (∅ : Set (Space d)) = 0 := by
  simp [energy, perimeter_empty]

/-! ### The perimeter of disjoint balls -/

/-- Radial cut-off: `1` for `|x - c| ≤ s`, `0` for `|x - c| ≥ r`. -/
noncomputable def cutoff (c : Space d) (s r : ℝ) (x : Space d) : ℝ :=
  Real.smoothTransition ((r ^ 2 - ‖x - c‖ ^ 2) / (r ^ 2 - s ^ 2))

section Cutoff

variable {c : Space d} {s r : ℝ}

lemma cutoff_contDiff {n : ℕ∞} : ContDiff ℝ n (cutoff c s r) := by
  unfold cutoff
  refine Real.smoothTransition.contDiff.comp ?_
  exact (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _

lemma cutoff_nonneg (x : Space d) : 0 ≤ cutoff c s r x := Real.smoothTransition.nonneg _

lemma cutoff_le_one (x : Space d) : cutoff c s r x ≤ 1 := Real.smoothTransition.le_one _

lemma sq_sub_pos (hs : 0 ≤ s) (hsr : s < r) : 0 < r ^ 2 - s ^ 2 := by nlinarith

lemma cutoff_eq_one (hs : 0 ≤ s) (hsr : s < r) {x : Space d} (hx : ‖x - c‖ ≤ s) :
    cutoff c s r x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (sq_sub_pos hs hsr), one_mul]
  have := pow_le_pow_left₀ (norm_nonneg _) hx 2
  linarith

lemma cutoff_eq_zero (hs : 0 ≤ s) (hsr : s < r) {x : Space d} (hx : r ≤ ‖x - c‖) :
    cutoff c s r x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_sub_pos hs hsr).le
  have := pow_le_pow_left₀ (hs.trans hsr.le) hx 2
  linarith

lemma cutoff_hasCompactSupport (hs : 0 ≤ s) (hsr : s < r) :
    HasCompactSupport (cutoff c s r) := by
  refine HasCompactSupport.intro (isCompact_closedBall c r) fun x hx => ?_
  refine cutoff_eq_zero hs hsr ?_
  rw [mem_closedBall, dist_eq_norm, not_le] at hx
  exact hx.le

/-- The gradient of the cut-off points towards the centre and vanishes for `|x - c| < s`. -/
lemma cutoff_fderiv (hs : 0 ≤ s) (hsr : s < r) : ∃ g : Space d → ℝ, (∀ x, 0 ≤ g x) ∧
    (∀ x, ‖x - c‖ < s → g x = 0) ∧
    ∀ x v, fderiv ℝ (cutoff c s r) x v = -(g x * ⟪x - c, v⟫) := by
  have h0 := sq_sub_pos hs hsr
  refine ⟨fun x => deriv Real.smoothTransition ((r ^ 2 - ‖x - c‖ ^ 2) / (r ^ 2 - s ^ 2)) *
    (2 / (r ^ 2 - s ^ 2)), fun x => ?_, fun x hx => ?_, fun x v => ?_⟩
  · exact mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg) (by positivity)
  · have h1 : 1 < (r ^ 2 - ‖x - c‖ ^ 2) / (r ^ 2 - s ^ 2) := by
      rw [lt_div_iff₀ h0, one_mul]
      have := pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
      linarith
    have h2 : Real.smoothTransition =ᶠ[𝓝 ((r ^ 2 - ‖x - c‖ ^ 2) / (r ^ 2 - s ^ 2))]
        fun _ => 1 := by
      filter_upwards [lt_mem_nhds h1] with u hu
      exact Real.smoothTransition.one_of_one_le hu.le
    beta_reduce
    rw [h2.deriv_eq, deriv_const, zero_mul]
  · have h1 : HasFDerivAt (fun y : Space d => (r ^ 2 - ‖y - c‖ ^ 2) / (r ^ 2 - s ^ 2))
        (((r ^ 2 - s ^ 2)⁻¹ : ℝ) • (-(2 • innerSL ℝ (x - c)) : Space d →L[ℝ] ℝ)) x := by
      have h2 : HasFDerivAt (fun y : Space d => ‖y - c‖ ^ 2)
          (2 • innerSL ℝ (x - c) : Space d →L[ℝ] ℝ) x := by
        simpa using ((hasFDerivAt_id x).sub_const c).norm_sq
      simpa [div_eq_mul_inv] using (h2.const_sub (r ^ 2)).mul_const ((r ^ 2 - s ^ 2)⁻¹)
    have h3 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((r ^ 2 - ‖x - c‖ ^ 2) / (r ^ 2 - s ^ 2)))
        ((r ^ 2 - ‖x - c‖ ^ 2) / (r ^ 2 - s ^ 2)) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h4 := HasDerivAt.comp_hasFDerivAt_of_eq x h3 h1 rfl
    have h5 : cutoff c s r =
        Real.smoothTransition ∘ fun y => (r ^ 2 - ‖y - c‖ ^ 2) / (r ^ 2 - s ^ 2) := rfl
    rw [h5, h4.fderiv]
    simp only [smul_apply, neg_apply, innerSL_apply_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, inner_sub_left]
    ring

end Cutoff

lemma fderiv_eq_zero_of_notMem {f : Space d → ℝ} {x : Space d} (hx : x ∉ tsupport f) :
    fderiv ℝ f x = 0 := by
  by_contra h
  exact hx (support_fderiv_subset ℝ h)

/-- **Divergence theorem for a ball, as an inequality**: `∫_B div X ≤ (d/r) |B|` if `|X| ≤ 1`. The
right side is the area of the sphere. -/
lemma integral_ball_divergence_le {c : Space d} {r : ℝ} (hr : 0 < r) {X : Space d → Space d}
    (hX : IsTestField X) (hX1 : ∀ x, ‖X x‖ ≤ 1) :
    ∫ x in ball c r, divergence X x ≤ d / r * volume.real (ball c r) := by
  -- the inequality for the smoothed ball
  have h1 : ∀ s, 0 < s → s < r →
      ∫ x, cutoff c s r x * divergence X x ≤ d / s * volume.real (ball c r) := by
    intro s hs hsr
    obtain ⟨g, hg0, hgs, hg⟩ := cutoff_fderiv (c := c) hs.le hsr
    have hcs := cutoff_hasCompactSupport (c := c) hs.le hsr
    have hcd : ContDiff ℝ 1 (cutoff c s r) := cutoff_contDiff (n := 1)
    have hY : ContDiff ℝ 1 fun x : Space d => x - c := contDiff_id.sub contDiff_const
    have h2 := integral_mul_divergence hcd hcs hX.1
    have h3 := integral_mul_divergence hcd hcs hY
    have hint : ∀ {Y : Space d → Space d}, Continuous Y →
        Integrable fun x => fderiv ℝ (cutoff c s r) x (Y x) := fun {Y} hY =>
      ((hcd.continuous_fderiv one_ne_zero).clm_apply hY).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hcs fun x hx => by rw [fderiv_eq_zero_of_notMem hx]; rfl)
    have hi1 : Integrable fun x => -(fderiv ℝ (cutoff c s r) x (X x)) := (hint hX.1.continuous).neg
    have hi2 : Integrable fun x => -(fderiv ℝ (cutoff c s r) x (x - c)) :=
      (hint (continuous_id.sub continuous_const)).neg
    rw [h2, ← integral_neg]
    have h4 : ∀ x, -(fderiv ℝ (cutoff c s r) x (X x)) ≤
        s⁻¹ * -(fderiv ℝ (cutoff c s r) x (x - c)) := by
      intro x
      rw [hg, hg, neg_neg, neg_neg, real_inner_self_eq_norm_sq]
      by_cases hx : ‖x - c‖ < s
      · rw [hgs x hx]; simp
      · have hx' : s ≤ ‖x - c‖ := not_lt.1 hx
        have h5 : ⟪x - c, X x⟫ ≤ ‖x - c‖ := by
          calc ⟪x - c, X x⟫ ≤ ‖x - c‖ * ‖X x‖ := real_inner_le_norm _ _
            _ ≤ ‖x - c‖ * 1 := mul_le_mul_of_nonneg_left (hX1 x) (norm_nonneg _)
            _ = ‖x - c‖ := mul_one _
        have h6 : ‖x - c‖ ≤ s⁻¹ * ‖x - c‖ ^ 2 := by
          rw [inv_mul_eq_div, le_div_iff₀ hs, sq]
          exact mul_le_mul_of_nonneg_left hx' (norm_nonneg _)
        calc g x * ⟪x - c, X x⟫ ≤ g x * (s⁻¹ * ‖x - c‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (h5.trans h6) (hg0 x)
          _ = s⁻¹ * (g x * ‖x - c‖ ^ 2) := by ring
    refine (integral_mono hi1 (hi2.const_mul _) h4).trans ?_
    rw [integral_const_mul, integral_neg, ← h3]
    have h7 : ∫ x, cutoff c s r x * divergence (fun y => y - c) x =
        d * ∫ x, cutoff c s r x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [divergence_sub_const]; ring
    have h8 : ∫ x, cutoff c s r x ≤ volume.real (ball c r) := by
      have h9 : ∫ x, cutoff c s r x = ∫ x in ball c r, cutoff c s r x := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
        rw [mem_ball, dist_eq_norm, not_lt] at hx
        exact cutoff_eq_zero hs.le hsr hx
      rw [h9]
      have h10 : ∫ x in ball c r, cutoff c s r x ≤ ∫ x in ball c r, (1 : ℝ) :=
        integral_mono ((hcd.continuous.integrable_of_hasCompactSupport hcs).integrableOn)
          (integrableOn_const measure_ball_lt_top.ne) fun x => cutoff_le_one x
      simpa using h10
    rw [h7, div_mul_eq_mul_div, inv_mul_eq_div]
    gcongr
  -- the limit `s → r`
  have h2 : Tendsto (fun s => ∫ x, cutoff c s r x * divergence X x) (𝓝[<] r)
      (𝓝 (∫ x in ball c r, divergence X x)) := by
    rw [← integral_indicator measurableSet_ball]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖divergence X x‖) ?_ ?_
      (integrable_divergence hX).norm ?_
    · exact Eventually.of_forall fun s =>
        ((cutoff_contDiff (n := 1)).continuous.mul (continuous_divergence hX.1)).aestronglyMeasurable
    · refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one x)
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ ball c r
      · rw [indicator_of_mem hx]
        refine tendsto_const_nhds.congr' ?_
        have hx' : max ‖x - c‖ 0 < r := by
          rw [mem_ball, dist_eq_norm] at hx
          exact max_lt hx hr
        filter_upwards [Ioo_mem_nhdsLT hx'] with s hs
        rw [cutoff_eq_one ((le_max_right _ _).trans hs.1.le) hs.2 ((le_max_left _ _).trans hs.1.le),
          one_mul]
      · rw [indicator_of_notMem hx]
        refine tendsto_const_nhds.congr' ?_
        rw [mem_ball, dist_eq_norm, not_lt] at hx
        filter_upwards [Ioo_mem_nhdsLT hr] with s hs
        rw [cutoff_eq_zero hs.1.le hs.2 hx, zero_mul]
  have h3 : Tendsto (fun s => d / s * volume.real (ball c r)) (𝓝[<] r)
      (𝓝 (d / r * volume.real (ball c r))) :=
    ((tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) hr.ne').mul_const _)
  refine le_of_tendsto_of_tendsto h2 h3 ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs using h1 s hs.1 hs.2

lemma divergence_smul {ψ : Space d → ℝ} {Y : Space d → Space d} {x : Space d}
    (hψ : DifferentiableAt ℝ ψ x) (hY : DifferentiableAt ℝ Y x) :
    divergence (fun y => ψ y • Y y) x = ψ x * divergence Y x + fderiv ℝ ψ x (Y x) := by
  have h : fderiv ℝ (fun y => ψ y • Y y) x = ψ x • fderiv ℝ Y x + (fderiv ℝ ψ x).smulRight (Y x) :=
    (hψ.hasFDerivAt.fun_smul hY.hasFDerivAt).fderiv
  rw [divergence, h, divergence, Finset.mul_sum]
  conv_rhs => rw [← sum_coord_smul (Y x), map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- **Points have zero capacity** in dimension `d ≥ 2`: there is a cut-off that vanishes near a given
finite set and whose gradient has a small integral. -/
lemma exists_cutoff_finset (hd : 2 ≤ d) (Q : Finset (Space d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (ψ : Space d → ℝ), 0 < η ∧ ContDiff ℝ 1 ψ ∧ (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      (∀ q ∈ Q, ∀ x, dist x q < η → ψ x = 0) ∧
      Integrable (fun x => 1 - ψ x) ∧ ∫ x, (1 - ψ x) ≤ ε ∧
      Integrable (fun x => ‖fderiv ℝ ψ x‖) ∧ ∫ x, ‖fderiv ℝ ψ x‖ ≤ ε := by
  classical
  induction Q using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨1, fun _ => 1, one_pos, contDiff_const, fun _ => zero_le_one, fun _ => le_rfl,
      fun q hq => absurd hq (Finset.notMem_empty q), ?_, ?_, ?_, ?_⟩ <;> simp [hε.le]
  | insert q Q hq ih =>
    obtain ⟨η₁, ψ₁, hη₁, hc₁, h0₁, h1₁, hv₁, hi₁, hI₁, hj₁, hJ₁⟩ := ih (half_pos hε)
    -- the bump at the point `q`
    let ζ : ContDiffBump (0 : Space d) := ⟨1, 2, one_pos, one_lt_two⟩
    have hζc : ContDiff ℝ 1 ζ := ζ.contDiff
    have hζs : HasCompactSupport ζ := ζ.hasCompactSupport
    have hζi : Integrable (ζ : Space d → ℝ) := ζ.continuous.integrable_of_hasCompactSupport hζs
    have hζj : Integrable fun x => ‖fderiv ℝ ζ x‖ :=
      ((hζc.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport (hζs.fderiv ℝ).norm
    set A : ℝ := ∫ x, ζ x with hA
    set B : ℝ := ∫ x, ‖fderiv ℝ ζ x‖ with hB
    have hA0 : 0 ≤ A := integral_nonneg fun x => ζ.nonneg
    have hB0 : 0 ≤ B := integral_nonneg fun x => norm_nonneg _
    obtain ⟨δ, hδ0, hδ1, hδA, hδB⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * A ≤ ε / 2 ∧ δ * B ≤ ε / 2 := by
      refine ⟨min 1 (min (ε / 2 / (A + 1)) (ε / 2 / (B + 1))), by positivity, min_le_left _ _, ?_, ?_⟩
      · calc _ ≤ ε / 2 / (A + 1) * A :=
              mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hA0
          _ ≤ ε / 2 / (A + 1) * (A + 1) := by gcongr; linarith
          _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
      · calc _ ≤ ε / 2 / (B + 1) * B :=
              mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hB0
          _ ≤ ε / 2 / (B + 1) * (B + 1) := by gcongr; linarith
          _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
    let ψ₂ : Space d → ℝ := fun x => 1 - ζ (δ⁻¹ • (x - q))
    have hc₂ : ContDiff ℝ 1 ψ₂ :=
      contDiff_const.sub (hζc.comp (by fun_prop : ContDiff ℝ 1 fun x : Space d => δ⁻¹ • (x - q)))
    have h0₂ : ∀ x, 0 ≤ ψ₂ x := fun x => sub_nonneg.2 ζ.le_one
    have h1₂ : ∀ x, ψ₂ x ≤ 1 := fun x => sub_le_self _ ζ.nonneg
    have hf₂ : ∀ x, ‖fderiv ℝ ψ₂ x‖ = δ⁻¹ * ‖fderiv ℝ ζ (δ⁻¹ • (x - q))‖ := by
      intro x
      have h1 : HasFDerivAt (fun x : Space d => δ⁻¹ • (x - q))
          (δ⁻¹ • ContinuousLinearMap.id ℝ (Space d)) x :=
        ((hasFDerivAt_id x).sub_const q).const_smul δ⁻¹
      have h2 := ((hζc.differentiable one_ne_zero (δ⁻¹ • (x - q))).hasFDerivAt.comp x h1).const_sub 1
      have h3 : fderiv ℝ ψ₂ x = _ := h2.fderiv
      rw [h3, norm_neg, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
        norm_inv, Real.norm_eq_abs, abs_of_pos hδ0]
    have hsc : ∀ f : Space d → ℝ, ∫ x, f (δ⁻¹ • (x - q)) = δ ^ d * ∫ x, f x := by
      intro f
      rw [integral_sub_right_eq_self (fun x => f (δ⁻¹ • x)) q, Measure.integral_comp_smul,
        finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hδ0 d), smul_eq_mul]
    have hsi : ∀ f : Space d → ℝ, Integrable f → Integrable fun x => f (δ⁻¹ • (x - q)) := by
      intro f hf
      exact ((integrable_comp_smul_iff volume f (inv_ne_zero hδ0.ne')).2 hf).comp_sub_right q
    have hi₂ : Integrable fun x => 1 - ψ₂ x := by
      simpa [ψ₂] using hsi _ hζi
    have hδd : δ ^ d ≤ δ := by
      calc δ ^ d ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0.le hδ1 (by omega)
        _ = δ := pow_one δ
    have hI₂ : ∫ x, (1 - ψ₂ x) ≤ ε / 2 := by
      have h1 : ∫ x, (1 - ψ₂ x) = δ ^ d * A := by
        simp only [ψ₂, sub_sub_cancel]; exact hsc _
      rw [h1]
      exact (mul_le_mul_of_nonneg_right hδd hA0).trans hδA
    have hj₂ : Integrable fun x => ‖fderiv ℝ ψ₂ x‖ := by
      simp only [hf₂]; exact (hsi _ hζj).const_mul _
    have hJ₂ : ∫ x, ‖fderiv ℝ ψ₂ x‖ ≤ ε / 2 := by
      have h1 : ∫ x, ‖fderiv ℝ ψ₂ x‖ = δ ^ (d - 1) * B := by
        simp only [hf₂]
        rw [integral_const_mul, hsc fun x => ‖fderiv ℝ ζ x‖, ← mul_assoc]
        congr 1
        obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        rw [pow_succ, Nat.add_sub_cancel]; field_simp
      rw [h1]
      refine (mul_le_mul_of_nonneg_right ?_ hB0).trans hδB
      calc δ ^ (d - 1) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0.le hδ1 (by omega)
        _ = δ := pow_one δ
    have hp1 : ∀ x, ψ₁ x * ψ₂ x ≤ 1 := fun x => by
      nlinarith [h0₁ x, h1₁ x, h0₂ x, h1₂ x]
    have hle : ∀ x, 1 - ψ₁ x * ψ₂ x ≤ (1 - ψ₁ x) + (1 - ψ₂ x) := fun x => by
      nlinarith [h0₁ x, h1₁ x, h0₂ x, h1₂ x]
    have hdle : ∀ x, ‖fderiv ℝ (fun x => ψ₁ x * ψ₂ x) x‖ ≤ ‖fderiv ℝ ψ₁ x‖ + ‖fderiv ℝ ψ₂ x‖ := by
      intro x
      have h1 : fderiv ℝ (fun x => ψ₁ x * ψ₂ x) x = ψ₁ x • fderiv ℝ ψ₂ x + ψ₂ x • fderiv ℝ ψ₁ x :=
        (((hc₁.differentiable one_ne_zero) x).hasFDerivAt.fun_mul
          ((hc₂.differentiable one_ne_zero) x).hasFDerivAt).fderiv
      rw [h1, add_comm]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0₂ x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (h1₂ x)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0₁ x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (h1₁ x)
    have hci : Integrable fun x => 1 - ψ₁ x * ψ₂ x := by
      refine (hi₁.add hi₂).mono' ((continuous_const.sub
        (hc₁.mul hc₂).continuous).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hp1 x))]
      exact hle x
    have hdi : Integrable fun x => ‖fderiv ℝ (fun x => ψ₁ x * ψ₂ x) x‖ := by
      refine (hj₁.add hj₂).mono'
        (((hc₁.mul hc₂).continuous_fderiv one_ne_zero).norm.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_norm]
      exact hdle x
    -- the product
    refine ⟨min η₁ δ, fun x => ψ₁ x * ψ₂ x, lt_min hη₁ hδ0, hc₁.mul hc₂,
      fun x => mul_nonneg (h0₁ x) (h0₂ x), hp1, ?_, ?_, ?_,
      ?_, ?_⟩
    · intro p hp x hx
      rcases Finset.mem_insert.1 hp with rfl | hp
      · have h1 : ζ (δ⁻¹ • (x - p)) = 1 := by
          refine ζ.one_of_mem_closedBall ?_
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hδ0,
            inv_mul_le_iff₀ hδ0, ← dist_eq_norm]
          show dist x p ≤ δ * 1
          rw [mul_one]
          exact (hx.trans_le (min_le_right _ _)).le
        simp [ψ₂, h1]
      · beta_reduce
        rw [hv₁ p hp x (hx.trans_le (min_le_left _ _)), zero_mul]
    · exact hci
    · calc ∫ x, (1 - ψ₁ x * ψ₂ x) ≤ ∫ x, ((1 - ψ₁ x) + (1 - ψ₂ x)) :=
            integral_mono hci (hi₁.add hi₂) hle
        _ = (∫ x, (1 - ψ₁ x)) + ∫ x, (1 - ψ₂ x) := integral_add hi₁ hi₂
        _ ≤ ε := by linarith
    · exact hdi
    · calc ∫ x, ‖fderiv ℝ (fun x => ψ₁ x * ψ₂ x) x‖ ≤ ∫ x, (‖fderiv ℝ ψ₁ x‖ + ‖fderiv ℝ ψ₂ x‖) :=
            integral_mono hdi (hj₁.add hj₂) hdle
        _ = (∫ x, ‖fderiv ℝ ψ₁ x‖) + ∫ x, ‖fderiv ℝ ψ₂ x‖ := integral_add hj₁ hj₂
        _ ≤ ε := by linarith

/-- Balls of radius `r' = (r² + η²)^(1/2)` around two centres at distance `≥ 2r` meet only near the
point halfway between the centres. -/
lemma dist_midpoint_lt {c₁ c₂ x : Space d} {r r' η : ℝ} (hη : 0 < η)
    (hr' : r' ^ 2 = r ^ 2 + η ^ 2) (hr0 : 0 < r) (h : 2 * r ≤ dist c₁ c₂) (h1 : ‖x - c₁‖ < r')
    (h2 : ‖x - c₂‖ < r') : dist x (midpoint ℝ c₁ c₂) < η := by
  have h3 := parallelogram_law_with_norm (𝕜 := ℝ) (x - c₁) (x - c₂)
  have h4 : x - c₁ - (x - c₂) = c₂ - c₁ := by abel
  have h5 : x - c₁ + (x - c₂) = (2 : ℝ) • (x - midpoint ℝ c₁ c₂) := by
    rw [midpoint_eq_smul_add, smul_sub, smul_smul, two_smul]
    norm_num
    abel
  have h6 : 2 * r ≤ ‖c₂ - c₁‖ := by rwa [← dist_eq_norm, dist_comm]
  rw [h4, h5, norm_smul, Real.norm_eq_abs, abs_two] at h3
  have h7 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
  have h8 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
  have h9 : (2 * r) ^ 2 ≤ ‖c₂ - c₁‖ ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hη.le ?_
  nlinarith

lemma ball_disjoint_of_dist {c₁ c₂ : Space d} {r : ℝ} (h : 2 * r ≤ dist c₁ c₂) :
    Disjoint (ball c₁ r) (ball c₂ r) := ball_disjoint_ball (by linarith)

/-- **The perimeter of disjoint balls is at least the sum of the areas of the spheres**, also if the
balls touch. -/
lemma le_perimeter_balls (hd : 2 ≤ d) {k : ℕ} {c : Fin k → Space d} {r : ℝ} (hr : 0 < r)
    (hc : ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)) :
    ENNReal.ofReal (d / r * volume.real (⋃ i, ball (c i) r)) ≤ perimeter (⋃ i, ball (c i) r) := by
  classical
  set V : Set (Space d) := ⋃ i, ball (c i) r with hV
  have hVm : MeasurableSet V := MeasurableSet.iUnion fun i => measurableSet_ball
  have hVv : volume V ≠ ∞ :=
    ((measure_iUnion_le _).trans_lt (by
      rw [tsum_fintype]; exact ENNReal.sum_lt_top.2 fun i _ => measure_ball_lt_top)).ne
  have hdisj : Pairwise (Function.onFun Disjoint fun i => ball (c i) r) := fun i j hij =>
    ball_disjoint_of_dist (hc i j hij)
  -- the inequality with a loss `ε`
  have key : ∀ ε : ℝ, 0 < ε → ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ →
      ENNReal.ofReal ((d * (volume.real V - ε) - r * ε) / Real.sqrt (r ^ 2 + η ^ 2)) ≤
        perimeter V := by
    intro ε hε
    obtain ⟨η₀, ψ, hη₀, hψc, hψ0, hψ1, hψv, hψi, hψI, hψj, hψJ⟩ := exists_cutoff_finset hd
      (Finset.univ.image fun p : Fin k × Fin k => midpoint ℝ (c p.1) (c p.2)) hε
    refine ⟨η₀, hη₀, fun η hη hηη₀ => ?_⟩
    set r' := Real.sqrt (r ^ 2 + η ^ 2) with hr'
    have hr'sq : r' ^ 2 = r ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
    have hrr' : r < r' := Real.lt_sqrt_of_sq_lt (by linarith [pow_pos hη 2])
    have hr'0 : 0 < r' := hr.trans hrr'
    -- where the cut-off does not vanish, at most one of the larger balls is present
    have hone : ∀ x, ψ x ≠ 0 → ∀ i j, ‖x - c i‖ < r' → ‖x - c j‖ < r' → i = j := by
      intro x hx i j hi hj
      by_contra hij
      refine hx (hψv (midpoint ℝ (c i) (c j)) ?_ x ?_)
      · exact Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩
      · exact (dist_midpoint_lt hη hr'sq hr (hc i j hij) hi hj).trans_le hηη₀
    let X : Space d → Space d := fun x =>
      ψ x • ∑ i, cutoff (c i) r r' x • (r'⁻¹ • (x - c i))
    have hXc : ContDiff ℝ 1 X := by
      refine hψc.smul (ContDiff.sum fun i _ => ?_)
      exact (cutoff_contDiff (n := 1)).smul (by fun_prop)
    have hXs : HasCompactSupport X := by
      refine HasCompactSupport.intro
        (isCompact_iUnion fun i => isCompact_closedBall (c i) r') fun x hx => ?_
      simp only [mem_iUnion, mem_closedBall, dist_eq_norm, not_exists, not_le] at hx
      have : ∑ i, cutoff (c i) r r' x • (r'⁻¹ • (x - c i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [cutoff_eq_zero hr.le hrr' (hx i).le, zero_smul]
      simp only [X, this, smul_zero]
    have hX1 : ∀ x, ‖X x‖ ≤ 1 := by
      intro x
      by_cases hx : ψ x = 0
      · simp [X, hx]
      · by_cases hex : ∃ i, ‖x - c i‖ < r'
        · obtain ⟨i, hi⟩ := hex
          have h1 : ∑ i, cutoff (c i) r r' x • (r'⁻¹ • (x - c i)) =
              cutoff (c i) r r' x • (r'⁻¹ • (x - c i)) := by
            refine Finset.sum_eq_single i (fun j _ hji => ?_) fun h => absurd (Finset.mem_univ i) h
            rw [cutoff_eq_zero hr.le hrr' (not_lt.1 fun h => hji (hone x hx j i h hi)), zero_smul]
          simp only [X, h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ0 x),
            abs_of_nonneg (cutoff_nonneg (c := c i) (s := r) (r := r') x), norm_inv,
            abs_of_pos hr'0]
          have h2 : r'⁻¹ * ‖x - c i‖ ≤ 1 := by
            rw [inv_mul_le_iff₀ hr'0, mul_one]; exact hi.le
          have h3 : cutoff (c i) r r' x * (r'⁻¹ * ‖x - c i‖) ≤ 1 := by
            have := cutoff_nonneg (c := c i) (s := r) (r := r') x
            have := cutoff_le_one (c := c i) (s := r) (r := r') x
            have h4 : 0 ≤ r'⁻¹ * ‖x - c i‖ := by positivity
            nlinarith
          have h4 : 0 ≤ cutoff (c i) r r' x * (r'⁻¹ * ‖x - c i‖) := by
            have := cutoff_nonneg (c := c i) (s := r) (r := r') x
            positivity
          nlinarith [hψ0 x, hψ1 x]
        · push Not at hex
          have : ∑ i, cutoff (c i) r r' x • (r'⁻¹ • (x - c i)) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [cutoff_eq_zero hr.le hrr' (hex i), zero_smul]
          simp [X, this]
    -- the field inside the ball number `j`
    have hXj : ∀ j, ∀ x ∈ ball (c j) r, X x = ψ x • (r'⁻¹ • (x - c j)) := by
      intro j x hxj
      rw [mem_ball, dist_eq_norm] at hxj
      by_cases hx : ψ x = 0
      · simp [X, hx]
      · have h1 : ∑ i, cutoff (c i) r r' x • (r'⁻¹ • (x - c i)) = r'⁻¹ • (x - c j) := by
          rw [Finset.sum_eq_single j (fun i _ hij => ?_) fun h => absurd (Finset.mem_univ j) h,
            cutoff_eq_one hr.le hrr' hxj.le, one_smul]
          rw [cutoff_eq_zero hr.le hrr'
            (not_lt.1 fun h => hij (hone x hx i j h (hxj.trans hrr'))), zero_smul]
        simp only [X, h1]
    have hdiv : ∀ j, ∀ x ∈ ball (c j) r,
        r'⁻¹ * (d * ψ x - r * ‖fderiv ℝ ψ x‖) ≤ divergence X x := by
      intro j x hx
      have h1 : X =ᶠ[𝓝 x] fun y => ψ y • (r'⁻¹ • (y - c j)) := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hXj j y hy
      have h2 : DifferentiableAt ℝ ψ x := hψc.differentiable one_ne_zero x
      have h3 : divergence (fun y => r'⁻¹ • (y - c j)) x = r'⁻¹ * d := by
        have h4 := divergence_smul (ψ := fun _ => r'⁻¹) (Y := fun y : Space d => y - c j) (x := x)
          (differentiableAt_const _) (by fun_prop)
        rw [h4, divergence_sub_const]; simp
      rw [divergence_congr h1, divergence_smul h2 (by fun_prop), h3, map_smul, smul_eq_mul]
      have h5 : -(r * ‖fderiv ℝ ψ x‖) ≤ fderiv ℝ ψ x (x - c j) := by
        have h6 := (fderiv ℝ ψ x).le_opNorm (x - c j)
        have h7 : ‖x - c j‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le
        have h8 := abs_le.1 (h6.trans (mul_le_mul_of_nonneg_left h7 (norm_nonneg _)))
        linarith [h8.1, mul_comm r ‖fderiv ℝ ψ x‖]
      have h9 : 0 < r'⁻¹ := inv_pos.2 hr'0
      nlinarith
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_perimeter V ⟨hXc, hXs⟩ hX1)
    have hψV : IntegrableOn ψ V := by
      refine IntegrableOn.congr_fun (f := fun x => 1 - (1 - ψ x)) ?_ (fun x _ => by ring) hVm
      exact (integrableOn_const hVv).sub hψi.integrableOn
    have hint1 : IntegrableOn (fun x => r'⁻¹ * (d * ψ x - r * ‖fderiv ℝ ψ x‖)) V :=
      ((hψV.const_mul _).sub (hψj.integrableOn.const_mul _)).const_mul _
    calc (d * (volume.real V - ε) - r * ε) / r' ≤
          ∫ x in V, r'⁻¹ * (d * ψ x - r * ‖fderiv ℝ ψ x‖) := by
          have e1 : ∫ x in V, (1 - ψ x) ≤ ε :=
            (setIntegral_le_integral hψi (Eventually.of_forall fun x => sub_nonneg.2 (hψ1 x))).trans
              hψI
          have e2 : ∫ x in V, ‖fderiv ℝ ψ x‖ ≤ ε :=
            (setIntegral_le_integral hψj (Eventually.of_forall fun x => norm_nonneg _)).trans hψJ
          have e3 : ∫ x in V, (1 - ψ x) = volume.real V - ∫ x in V, ψ x := by
            rw [integral_sub (integrableOn_const hVv) hψV]; simp
          rw [integral_const_mul, integral_sub (hψV.const_mul _) (hψj.integrableOn.const_mul _),
            integral_const_mul, integral_const_mul, div_eq_inv_mul]
          have h1 : (d : ℝ) * (volume.real V - ε) ≤ d * ∫ x in V, ψ x :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
          have h2 : r * ∫ x in V, ‖fderiv ℝ ψ x‖ ≤ r * ε := mul_le_mul_of_nonneg_left e2 hr.le
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hr'0).le
      _ ≤ ∫ x in V, divergence X x := by
          refine setIntegral_mono_on hint1 (integrable_divergence ⟨hXc, hXs⟩).integrableOn hVm ?_
          intro x hx
          obtain ⟨j, hj⟩ := mem_iUnion.1 hx
          exact hdiv j x hj
  -- the limit `η → 0`
  have key2 : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal ((d * (volume.real V - ε) - r * ε) / r) ≤ perimeter V := by
    intro ε hε
    obtain ⟨η₀, hη₀, h⟩ := key ε hε
    have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal
        ((d * (volume.real V - ε) - r * ε) / Real.sqrt (r ^ 2 + η ^ 2))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal ((d * (volume.real V - ε) - r * ε) / r))) := by
      refine ENNReal.tendsto_ofReal ?_
      have h2 : ContinuousAt (fun η : ℝ => (d * (volume.real V - ε) - r * ε) /
          Real.sqrt (r ^ 2 + η ^ 2)) 0 := by
        refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
        have : (0 : ℝ) < Real.sqrt (r ^ 2 + 0 ^ 2) := Real.sqrt_pos.2 (by positivity)
        exact this.ne'
      have h3 := h2.tendsto
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_sq hr.le] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT hη₀] with η hη using h η hη.1 hη.2
  -- the limit `ε → 0`
  have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ((d * (volume.real V - ε) - r * ε) / r)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (d / r * volume.real V))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h2 : ContinuousAt (fun ε : ℝ => (d * (volume.real V - ε) - r * ε) / r) 0 := by fun_prop
    have h3 := h2.tendsto
    simp only [sub_zero, mul_zero] at h3
    rw [div_mul_eq_mul_div]
    exact h3.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using key2 ε hε

/-- The perimeter of disjoint balls is at most the sum of the areas of the spheres. -/
lemma perimeter_balls_le {k : ℕ} {c : Fin k → Space d} {r : ℝ} (hr : 0 < r)
    (hc : ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)) :
    perimeter (⋃ i, ball (c i) r) ≤ ENNReal.ofReal (d / r * volume.real (⋃ i, ball (c i) r)) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun i => ball (c i) r) := fun i j hij =>
    ball_disjoint_of_dist (hc i j hij)
  refine iSup₂_le fun X hX => ENNReal.ofReal_le_ofReal ?_
  rw [integral_iUnion_fintype (fun i => measurableSet_ball) hdisj
    (fun i => (integrable_divergence hX.1).integrableOn),
    measureReal_iUnion_fintype hdisj (fun i => measurableSet_ball)
    (fun i => measure_ball_lt_top.ne), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => integral_ball_divergence_le hr hX.1 hX.2

/-- **The perimeter of disjoint balls**, `d v_d r^(d-1)` for each ball. The balls may touch. -/
theorem perimeter_balls (hd : 2 ≤ d) {k : ℕ} {c : Fin k → Space d} {r : ℝ} (hr : 0 < r)
    (hc : ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)) :
    perimeter (⋃ i, ball (c i) r) = ENNReal.ofReal (d / r * volume.real (⋃ i, ball (c i) r)) :=
  le_antisymm (perimeter_balls_le hr hc) (le_perimeter_balls hd hr hc)

/-- Volume of `k` disjoint balls. -/
lemma volume_balls {k : ℕ} {c : Fin k → Space d} {r : ℝ} (hr : 0 < r)
    (hc : ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)) :
    volume.real (⋃ i, ball (c i) r) = k * (r ^ d * volume.real (ball (0 : Space d) 1)) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun i => ball (c i) r) := fun i j hij =>
    ball_disjoint_of_dist (hc i j hij)
  rw [measureReal_iUnion_fintype hdisj (fun i => measurableSet_ball)
    (fun i => measure_ball_lt_top.ne)]
  have h : ∀ i, volume.real (ball (c i) r) = r ^ d * volume.real (ball (0 : Space d) 1) := by
    intro i
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), finrank_euclideanSpace_fin, measureReal_def]
  simp [h]

end

section

variable {d : ℕ}

/-! ### Dilation fixes the radius -/

lemma perimeter_smul_le (Ω : Set (Space d)) {c : ℝ} (hc : 0 < c) :
    perimeter (c • Ω) ≤ ENNReal.ofReal (c ^ d / c) * perimeter Ω := by
  refine iSup₂_le fun X hX => ?_
  have hd1 : ∀ x, divergence (fun y => X (c • y)) x = c * divergence X (c • x) := by
    intro x
    have h1 : HasFDerivAt (fun y : Space d => c • y) (c • ContinuousLinearMap.id ℝ (Space d)) x :=
      (hasFDerivAt_id x).const_smul c
    have h2 := ((hX.1.1.differentiable one_ne_zero) (c • x)).hasFDerivAt.comp x h1
    have h3 : fderiv ℝ (fun y => X (c • y)) x = _ := h2.fderiv
    rw [divergence, h3, divergence, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hXc : IsTestField fun y => X (c • y) :=
    ⟨hX.1.1.comp (contDiff_const_smul c), hX.1.2.comp_smul hc.ne'⟩
  have h1 : ∫ x in c • Ω, divergence X x = c ^ d / c * ∫ x in Ω, divergence (fun y => X (c • y)) x := by
    have h2 := Measure.setIntegral_comp_smul_of_pos volume (divergence X) Ω hc
    simp only [hd1]
    rw [integral_const_mul, h2, finrank_euclideanSpace_fin, smul_eq_mul]
    have : c ^ d ≠ 0 := pow_ne_zero _ hc.ne'
    field_simp
  rw [h1, ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact le_perimeter Ω hXc fun x => hX.2 _

/-- Scaling of the perimeter: `P(c Ω) = c^(d-1) P(Ω)`. -/
lemma perimeter_smul (Ω : Set (Space d)) {c : ℝ} (hc : 0 < c) :
    perimeter (c • Ω) = ENNReal.ofReal (c ^ d / c) * perimeter Ω := by
  refine le_antisymm (perimeter_smul_le Ω hc) ?_
  have h1 := perimeter_smul_le (c • Ω) (inv_pos.2 hc)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h1
  calc ENNReal.ofReal (c ^ d / c) * perimeter Ω ≤
        ENNReal.ofReal (c ^ d / c) * (ENNReal.ofReal (c⁻¹ ^ d / c⁻¹) * perimeter (c • Ω)) := by
        gcongr
    _ = perimeter (c • Ω) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have : c ^ d / c * (c⁻¹ ^ d / c⁻¹) = 1 := by
          have : c ^ d ≠ 0 := pow_ne_zero _ hc.ne'
          rw [inv_pow]; field_simp
        rw [this, ENNReal.ofReal_one, one_mul]

lemma volume_smul_set (Ω : Set (Space d)) {c : ℝ} (hc : 0 < c) :
    volume.real (c • Ω) = c ^ d * volume.real Ω := by
  rw [measureReal_def, Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hc d), measureReal_def]

lemma energy_smul (σ μ : ℝ) (Ω : Set (Space d)) {c : ℝ} (hc : 0 < c) :
    energy σ μ (c • Ω) = σ * (c ^ d / c * (perimeter Ω).toReal) - μ * (c ^ d * volume.real Ω) := by
  rw [energy, perimeter_smul Ω hc, volume_smul_set Ω hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- **The dilation**: for a bounded stationary region `σ (d - 1) S = μ d V`. -/
lemma IsStationary.dilation {σ μ : ℝ} {Ω : Set (Space d)} (h : IsStationary σ μ Ω)
    (hb : Bornology.IsBounded Ω) :
    σ * ((d - 1) * (perimeter Ω).toReal) = μ * (d * volume.real Ω) := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ Ω ⊆ closedBall 0 M := by
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    exact ⟨max M 1, lt_max_of_lt_right one_pos, hM.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hM1 : M < M + 1 := by linarith
  let X : Space d → Space d := fun x => cutoff 0 M (M + 1) x • x
  have hX : IsTestField X :=
    ⟨(cutoff_contDiff (n := 1)).smul contDiff_id, (cutoff_hasCompactSupport hM0.le hM1).smul_right⟩
  have h1 := h X hX
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, energy σ μ (deform X t '' Ω) =
      σ * ((1 + t) ^ d / (1 + t) * (perimeter Ω).toReal) - μ * ((1 + t) ^ d * volume.real Ω) := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have h3 : deform X t '' Ω = (1 + t) • Ω := by
      rw [← image_smul]
      refine image_congr fun x hx => ?_
      have hx' : ‖x - 0‖ ≤ M := by simpa using hM hx
      simp only [deform, X, cutoff_eq_one hM0.le hM1 hx', one_smul, add_smul]
    rw [h3, energy_smul σ μ Ω (by linarith)]
  have h4 : HasDerivAt (fun t : ℝ => (1 + t) ^ d) (d : ℝ) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow d
    simpa using this
  have h5 : HasDerivAt (fun t : ℝ => (1 + t) ^ d / (1 + t)) ((d : ℝ) - 1) 0 := by
    have := h4.fun_div ((hasDerivAt_id (0 : ℝ)).const_add 1) (by norm_num)
    simpa using this
  have h6 : HasDerivAt (fun t : ℝ => σ * ((1 + t) ^ d / (1 + t) * (perimeter Ω).toReal) -
      μ * ((1 + t) ^ d * volume.real Ω))
      (σ * (((d : ℝ) - 1) * (perimeter Ω).toReal) - μ * (d * volume.real Ω)) 0 :=
    ((h5.mul_const _).const_mul σ).fun_sub ((h4.mul_const _).const_mul μ)
  have h7 := h1.unique (h6.congr_of_eventuallyEq h2)
  linarith

lemma deform_image_ae_eq {X : Space d → Space d} (hX : IsTestField X) (t : ℝ)
    {Ω Ω' : Set (Space d)} (h : Ω =ᵐ[volume] Ω') :
    deform X t '' Ω =ᵐ[volume] deform X t '' Ω' := by
  have hd : Differentiable ℝ (deform X t) := by
    have := hX.1.differentiable one_ne_zero
    unfold deform
    fun_prop
  rw [ae_eq_set] at h ⊢
  constructor
  · refine measure_mono_null (subset_image_sdiff _ _ _) ?_
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd.differentiableOn h.1
  · refine measure_mono_null (subset_image_sdiff _ _ _) ?_
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd.differentiableOn h.2

/-- Stationarity does not see null sets. -/
lemma IsStationary.congr {σ μ : ℝ} {Ω Ω' : Set (Space d)} (h : IsStationary σ μ Ω)
    (hΩ : Ω =ᵐ[volume] Ω') : IsStationary σ μ Ω' := by
  intro X hX
  have h1 := h X hX
  have h2 : (fun t => energy σ μ (deform X t '' Ω')) = fun t => energy σ μ (deform X t '' Ω) := by
    funext t
    exact (energy_congr σ μ (deform_image_ae_eq hX t hΩ)).symm
  rw [h2]; exact h1

lemma isStationary_empty (σ μ : ℝ) : IsStationary σ μ (∅ : Set (Space d)) := by
  intro X _
  simp only [image_empty, energy_empty]
  exact hasDerivAt_const _ _

lemma energy_scale (σ μ a : ℝ) (Ω : Set (Space d)) :
    energy (a * σ) (a * μ) Ω = a * energy σ μ Ω := by
  simp only [energy]; ring

lemma IsStationary.scale {σ μ : ℝ} {Ω : Set (Space d)} (h : IsStationary σ μ Ω) (a : ℝ) :
    IsStationary (a * σ) (a * μ) Ω := by
  intro X hX
  have h1 := (h X hX).const_mul a
  rw [mul_zero] at h1
  simpa only [energy_scale] using h1

lemma isBounded_balls {k : ℕ} (c : Fin k → Space d) (r : ℝ) :
    Bornology.IsBounded (⋃ i, ball (c i) r) :=
  Bornology.isBounded_iUnion.2 fun _ => isBounded_ball

lemma volume_unit_ball_pos : 0 < volume.real (ball (0 : Space d) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- **The critical radius** `R = (d - 1) σ / μ`: only balls of this radius are in equilibrium. -/
lemma radius_of_isStationary (hd : 2 ≤ d) {σ μ : ℝ} (hμ : μ ≠ 0) {k : ℕ} (hk : 0 < k)
    {c : Fin k → Space d} {r : ℝ} (hr : 0 < r) (hc : ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j))
    (h : IsStationary σ μ (⋃ i, ball (c i) r)) : r = (d - 1) * σ / μ := by
  have h1 := h.dilation (isBounded_balls c r)
  have hV : 0 < volume.real (⋃ i, ball (c i) r) := by
    rw [volume_balls hr hc]
    have := volume_unit_ball_pos (d := d)
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  rw [perimeter_balls hd hr hc, ENNReal.toReal_ofReal (by positivity)] at h1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h2 : (d * volume.real (⋃ i, ball (c i) r)) * (σ * (d - 1)) =
      (d * volume.real (⋃ i, ball (c i) r)) * (μ * r) := by
    have h3 : σ * ((d - 1) * (d / r * volume.real (⋃ i, ball (c i) r))) * r =
        μ * (d * volume.real (⋃ i, ball (c i) r)) * r := by rw [h1]
    have h4 : σ * ((d - 1) * (d / r * volume.real (⋃ i, ball (c i) r))) * r =
        (d * volume.real (⋃ i, ball (c i) r)) * (σ * (d - 1)) := by field_simp
    rw [← h4, h3]; ring
  have h5 := mul_left_cancel₀ (mul_pos hd0 hV).ne' h2
  rw [eq_div_iff hμ]
  linarith

/-! ### Regions and their components -/

lemma exists_orthogonal (hd : 2 ≤ d) (u : Space d) : ∃ w : Space d, w ≠ 0 ∧ ⟪u, w⟫ = 0 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
  have h2 : Module.finrank ℝ (ℝ ∙ u) ≤ 1 :=
    (finrank_span_le_card (R := ℝ) ({u} : Set (Space d))).trans (by simp)
  rw [finrank_euclideanSpace_fin] at h1
  have h3 : 0 < Module.finrank ℝ (ℝ ∙ u)ᗮ := by omega
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h3
  exact ⟨w, fun h => hw (Subtype.ext h), Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2⟩

/-- In dimension `d ≥ 2` closed disjoint balls that touch leave a gap at the contact point: the
interior of their union is the union of the open balls. -/
lemma interior_iUnion_closedBall (hd : 2 ≤ d) {k : ℕ} {c : Fin k → Space d} {r : ℝ} (hr : 0 < r)
    (hc : ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)) :
    interior (⋃ i, closedBall (c i) r) = ⋃ i, ball (c i) r := by
  refine Subset.antisymm (fun x hx => ?_)
    (interior_maximal (iUnion_mono fun i => ball_subset_closedBall)
      (isOpen_iUnion fun i => isOpen_ball))
  by_contra hcon
  simp only [mem_iUnion, not_exists, mem_ball, not_lt, dist_eq_norm] at hcon
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (interior_subset hx)
  have hu : ‖x - c i₀‖ = r := le_antisymm (by simpa [dist_eq_norm] using hi₀) (hcon i₀)
  obtain ⟨w, hw0, hw⟩ := exists_orthogonal hd (x - c i₀)
  -- all spheres through `x` have the same tangent plane
  have hall : ∀ j, r < ‖x - c j‖ ∨ (‖x - c j‖ = r ∧ ⟪x - c j, w⟫ = 0) := by
    intro j
    rcases (hcon j).lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h.symm, ?_⟩
      by_cases hj : j = i₀
      · rw [hj]; exact hw
      · have h1 := parallelogram_law_with_norm (𝕜 := ℝ) (x - c i₀) (x - c j)
        have h2 : x - c i₀ - (x - c j) = c j - c i₀ := by abel
        have h3 : 2 * r ≤ ‖c j - c i₀‖ := by rw [← dist_eq_norm]; exact hc j i₀ hj
        have h4 : ‖x - c i₀ + (x - c j)‖ = 0 := by
          rw [h2, hu, ← h] at h1
          nlinarith [norm_nonneg (x - c i₀ + (x - c j)), norm_nonneg (c j - c i₀)]
        have h5 : x - c j = -(x - c i₀) := by
          rw [norm_eq_zero] at h4
          exact (neg_eq_of_add_eq_zero_right h4).symm
        rw [h5, inner_neg_left, hw, neg_zero]
  have hout : ∀ j, ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • w ∉ closedBall (c j) r := by
    intro j
    rcases hall j with h | ⟨h, h'⟩
    · have hcont : ContinuousAt (fun ε : ℝ => ‖x + ε • w - c j‖) 0 := by fun_prop
      have h1 : r < ‖x + (0 : ℝ) • w - c j‖ := by simpa using h
      filter_upwards [(hcont.eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds] with ε hε
      rw [mem_closedBall, dist_eq_norm, not_le]; exact hε
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [mem_closedBall, dist_eq_norm, not_le]
      have h1 : x + ε • w - c j = (x - c j) + ε • w := by abel
      have h2 : ‖x - c j + ε • w‖ ^ 2 = r ^ 2 + ε ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, h', h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      rw [h1]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [h2]
      have h3 : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have h4 : (0 : ℝ) < ε := hε
      have : 0 < ε ^ 2 * ‖w‖ ^ 2 := by positivity
      linarith
  have hin : ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • w ∈ ⋃ i, closedBall (c i) r := by
    have hcont : ContinuousAt (fun ε : ℝ => x + ε • w) 0 := by fun_prop
    have h1 : ⋃ i, closedBall (c i) r ∈ 𝓝 (x + (0 : ℝ) • w) := by
      simpa using mem_interior_iff_mem_nhds.1 hx
    exact (hcont.eventually h1).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, h1, h2⟩ := ((eventually_all.2 hout).and hin).exists
  obtain ⟨j, hj⟩ := mem_iUnion.1 h2
  exact h1 j hj

lemma closure_balls {k : ℕ} (c : Fin k → Space d) {r : ℝ} (hr : 0 < r) :
    closure (⋃ i, ball (c i) r) = ⋃ i, closedBall (c i) r := by
  rw [closure_iUnion_of_finite]
  exact iUnion_congr fun i => closure_ball _ hr.ne'

/-- Two open sets that fill the interior of their closure coincide if they differ by a null set. -/
lemma eq_of_ae_eq {Ω Ω' : Set (Space d)} (h1 : IsOpen Ω) (h1' : IsOpen Ω')
    (h2 : interior (closure Ω) = Ω) (h2' : interior (closure Ω') = Ω') (h : Ω =ᵐ[volume] Ω') :
    Ω = Ω' := by
  have key : ∀ {A B : Set (Space d)}, IsOpen A → interior (closure B) = B → volume (A \ B) = 0 →
      A ⊆ B := by
    intro A B hA hB hAB
    have h3 : A \ closure B = ∅ := by
      refine ((hA.sdiff isClosed_closure).measure_eq_zero_iff volume).1 ?_
      exact measure_mono_null (sdiff_subset_sdiff_right subset_closure) hAB
    rw [← hB]
    exact interior_maximal (sdiff_eq_empty.1 h3) hA
  rw [ae_eq_set] at h
  exact Subset.antisymm (key h1 h2' h.1) (key h1' h2 h.2)

/-- Connected components of a set. -/
noncomputable def components (Ω : Set (Space d)) : Set (Set (Space d)) := connectedComponentIn Ω '' Ω

/-- Centre of mass of a set. -/
noncomputable def centre (C : Set (Space d)) : Space d := ⨍ x in C, x

lemma centre_ball (c : Space d) {r : ℝ} (hr : 0 < r) : centre (ball c r) = c := by
  have hv : volume.real (ball c r) ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne).ne'
  have hint : IntegrableOn (fun x : Space d => x - c) (ball c r) :=
    ((continuous_id.sub continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have h1 : ∫ x in ball c r, (x - c) = 0 := by
    have h2 : ∫ x in ball c r, (x - c) = ∫ x : Space d, (ball (0 : Space d) r).indicator id x := by
      rw [← integral_indicator measurableSet_ball,
        ← integral_sub_right_eq_self (fun x => (ball (0 : Space d) r).indicator id x) c]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ ball c r
      · have hx' : x - c ∈ ball (0 : Space d) r := by simpa [dist_eq_norm] using hx
        simp [indicator_of_mem hx, indicator_of_mem hx']
      · have hx' : x - c ∉ ball (0 : Space d) r := by simpa [dist_eq_norm] using hx
        simp [indicator_of_notMem hx, indicator_of_notMem hx']
    have h3 : ∫ x : Space d, (ball (0 : Space d) r).indicator id x =
        -∫ x : Space d, (ball (0 : Space d) r).indicator id x := by
      conv_lhs => rw [← integral_neg_eq_self]
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ ball (0 : Space d) r
      · have hx' : -x ∈ ball (0 : Space d) r := by simpa using hx
        simp [indicator_of_mem hx, indicator_of_mem hx']
      · have hx' : -x ∉ ball (0 : Space d) r := by simpa using hx
        simp [indicator_of_notMem hx, indicator_of_notMem hx']
    rw [h2]
    have h6 : (2 : ℝ) • ∫ x : Space d, (ball (0 : Space d) r).indicator id x = 0 := by
      rw [two_smul]; nth_rewrite 1 [h3]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
  have h4 : ∫ x in ball c r, x = volume.real (ball c r) • c := by
    have h5 : ∫ x in ball c r, x = ∫ x in ball c r, ((x - c) + c) := by simp
    rw [h5, integral_add hint (integrableOn_const measure_ball_lt_top.ne), h1, zero_add]
    simp
  rw [centre, setAverage_eq, h4, smul_smul, inv_mul_cancel₀ hv, one_smul]

lemma connectedComponentIn_balls {k : ℕ} {c : Fin k → Space d} {r : ℝ}
    (hc : ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)) (i : Fin k) {y : Space d}
    (hy : y ∈ ball (c i) r) : connectedComponentIn (⋃ i, ball (c i) r) y = ball (c i) r := by
  have hyV : y ∈ ⋃ i, ball (c i) r := mem_iUnion.2 ⟨i, hy⟩
  refine Subset.antisymm ?_ ?_
  · refine IsPreconnected.subset_left_of_subset_union isOpen_ball
      (isOpen_iUnion fun j : {j // j ≠ i} => (isOpen_ball : IsOpen (ball (c j) r))) ?_ ?_
      ⟨y, mem_connectedComponentIn hyV, hy⟩ isPreconnected_connectedComponentIn
    · rw [disjoint_iUnion_right]
      exact fun j => ball_disjoint_of_dist (hc i j (Ne.symm j.2))
    · refine (connectedComponentIn_subset _ _).trans fun x hx => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      by_cases hji : j = i
      · left; rwa [← hji]
      · right; exact mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩
  · exact (convex_ball (c i) r).isPreconnected.subset_connectedComponentIn hy
      (subset_iUnion (fun i => ball (c i) r) i)

lemma components_balls {k : ℕ} {c : Fin k → Space d} {r : ℝ} (hr : 0 < r)
    (hc : ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)) :
    components (⋃ i, ball (c i) r) = range fun i => ball (c i) r := by
  ext C
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ⟨i, (connectedComponentIn_balls hc i hi).symm⟩
  · rintro ⟨i, rfl⟩
    have h1 : c i ∈ ball (c i) r := mem_ball_self hr
    exact ⟨c i, mem_iUnion.2 ⟨i, h1⟩, connectedComponentIn_balls hc i h1⟩

lemma sUnion_components (Ω : Set (Space d)) : ⋃₀ components Ω = Ω := by
  refine Subset.antisymm (sUnion_subset ?_) fun x hx => ?_
  · rintro _ ⟨y, _, rfl⟩
    exact connectedComponentIn_subset _ _
  · exact ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

/-! ### The stationary regions are the configurations of hard spheres

Alexandrov's theorem is proved in `Alexandrov.lean` for bounded open sets with boundary of class `C²`,
together with the first variation of the perimeter. The definitions of `Alexandrov.HS` there are those
of this file, so that its theorems can be used directly. -/

/-- A **region** of the reversed phase: a bounded open set whose boundary is of class `C²`, that is,
near each point of the boundary the set is `{ρ < 0}` for a function `ρ` of class `C²` with nonzero
gradient. -/
abbrev IsRegion (Ω : Set (Space d)) : Prop := _root_.Alexandrov.IsC2Region Ω

/-- `Ω` is a **stationary region with `k` components** (droplets), whose centres of mass are
`x 0, …, x (k-1)`. The list `C` enumerates the connected components without repetition. -/
def IsDroplets (σ μ : ℝ) {k : ℕ} (x : Fin k → Space d) (Ω : Set (Space d)) : Prop :=
  IsRegion Ω ∧ IsStationary σ μ Ω ∧
    ∃ C : Fin k → Set (Space d), Function.Injective C ∧ range C = components Ω ∧
      ∀ i, x i = centre (C i)

/-- **Positions of the `k`-component stationary regions**: the `k`-tuples of centres of mass in `Λ`. -/
def positions (σ μ : ℝ) (Λ : Set (Space d)) (k : ℕ) : Set (Fin k → Space d) :=
  {x | (∀ i, x i ∈ Λ) ∧ ∃ Ω, IsDroplets σ μ x Ω}

/-- **The stationary regions are the configurations of hard spheres.** Let `d ≥ 2`, `σ, μ > 0`, and let
`R = (d - 1) σ / μ` be the critical radius. The points `x 0, …, x (k-1)` are the centres of mass of the
`k` components of the stationary region `Ω` if and only if their distances are larger than `2R` and `Ω`
is the union of the balls of radius `R` around them. No hypothesis is left: this is Alexandrov's
theorem with the first variation of the perimeter. -/
theorem isDroplets_iff (hd : 2 ≤ d) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {k : ℕ}
    (x : Fin k → Space d) (Ω : Set (Space d)) :
    IsDroplets σ μ x Ω ↔ (∀ i j, i ≠ j → 2 * ((d - 1) * σ / μ) < dist (x i) (x j)) ∧
      Ω = ⋃ i, ball (x i) ((d - 1) * σ / μ) :=
  _root_.Alexandrov.HS.isDroplets_iff hd hσ hμ x Ω

/-- **Positions of the droplets = configurations of hard spheres of diameter `2R`.** -/
theorem positions_eq (hd : 2 ≤ d) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (Λ : Set (Space d)) (k : ℕ) :
    positions σ μ Λ k = conf (2 * ((d - 1) * σ / μ)) Λ k :=
  _root_.Alexandrov.HS.positions_eq hd hσ hμ Λ k

/-- One stationary region has one configuration of centres, up to the numbering of the droplets. -/
theorem IsDroplets.unique_up_to_numbering {σ μ : ℝ} {k : ℕ} {x y : Fin k → Space d}
    {Ω : Set (Space d)} (hx : IsDroplets σ μ x Ω) (hy : IsDroplets σ μ y Ω) :
    ∃ τ : Equiv.Perm (Fin k), ∀ i, y i = x (τ i) := by
  obtain ⟨-, -, C, hC, hCr, hCx⟩ := hx
  obtain ⟨-, -, C', hC', hC'r, hC'x⟩ := hy
  have h1 : ∀ i, ∃ j, C j = C' i := fun i => by
    have : C' i ∈ range C := by rw [hCr, ← hC'r]; exact mem_range_self i
    exact this
  choose τ hτ using h1
  have hinj : Function.Injective τ := fun i j hij => hC' (by rw [← hτ i, ← hτ j, hij])
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj), fun i => ?_⟩
  rw [hC'x i, ← hτ i, Equiv.ofBijective_apply, hCx]

/-- Energy of `k` droplets of the critical radius: `k` times the barrier `σ v_d R^(d-1)` of one. -/
theorem energy_droplets (hd : 2 ≤ d) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ)
    {k : ℕ} {x : Fin k → Space d} {Ω : Set (Space d)} (h : IsDroplets σ μ x Ω) :
    energy σ μ Ω = k * (σ * volume.real (ball (0 : Space d) 1) * ((d - 1) * σ / μ) ^ (d - 1)) := by
  obtain ⟨hx, rfl⟩ := (isDroplets_iff hd hσ hμ x Ω).1 h
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hR : 0 < (d - 1) * σ / μ := by positivity
  have hd0 : (0 : ℝ) < d := by linarith
  have hv := volume_unit_ball_pos (d := d)
  have hx' : ∀ i j, i ≠ j → 2 * ((d - 1) * σ / μ) ≤ dist (x i) (x j) := fun i j h => (hx i j h).le
  rw [energy, perimeter_balls hd hR hx', volume_balls hR hx', ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  push_cast at hd1 ⊢
  have hm : (0 : ℝ) < m := by linarith
  have h1 : (m : ℝ) + 1 - 1 = m := by ring
  rw [h1]
  set v := volume.real (ball (0 : Space (m + 1)) 1)
  set P := (m * σ / μ) ^ m
  field_simp
  ring

end

section

variable {d : ℕ}

/-! ### Remark: regions of finite perimeter

The theorem of Delgadino and Maggi extends Alexandrov's theorem to all sets of finite perimeter. It is
not proved here. If it is taken as a hypothesis, the regions may be arbitrary open sets of finite
perimeter: droplets that touch are then admitted, and nothing else changes, because touching
configurations are a null set (`volume_positions`). -/

namespace FinitePerimeter

/-- `Ω` is a **critical point of the isoperimetric problem**: for some constant `lam`, the energy
`perimeter - lam · volume` does not change to first order under any deformation. (Delgadino and
Maggi, Sec. 2.4, Eq. (2.18); equivalently the perimeter does not change to first order under
deformations that preserve the volume.) -/
def IsCriticalPoint (Ω : Set (Space d)) : Prop := ∃ lam : ℝ, IsStationary 1 lam Ω

/-- `Ω` is, up to a null set, a finite union of disjoint balls of equal radii. They may touch. -/
def IsUnionOfEqualBalls (Ω : Set (Space d)) : Prop :=
  ∃ (k : ℕ) (r : ℝ) (c : Fin k → Space d), 0 < r ∧
    (∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)) ∧ Ω =ᵐ[volume] ⋃ i, ball (c i) r

/-- **Alexandrov's theorem** in the form of Delgadino and Maggi (Analysis & PDE 12, 1613 (2019),
Theorem 1): among sets of finite perimeter and finite volume, finite unions of balls with equal radii
are the unique critical points of the Euclidean isoperimetric problem. It holds for `d ≥ 2`. In this
file it is a hypothesis. -/
def Alexandrov (d : ℕ) : Prop :=
  ∀ Ω : Set (Space d), MeasurableSet Ω → volume Ω ≠ ∞ → perimeter Ω ≠ ∞ →
    (IsCriticalPoint Ω ↔ IsUnionOfEqualBalls Ω)

/-- A **region** of the reversed phase: an open set of finite volume and finite perimeter. The
condition `regular` removes the ambiguity by null sets, which change neither the surface nor the
volume: no point or surface is missing inside. -/
structure IsRegion (Ω : Set (Space d)) : Prop where
  isOpen : IsOpen Ω
  regular : interior (closure Ω) = Ω
  finite_volume : volume Ω ≠ ∞
  finite_perimeter : perimeter Ω ≠ ∞

/-- `Ω` is a **stationary region with `k` components** (droplets), whose centres of mass are
`x 0, …, x (k-1)`. The list `C` enumerates the connected components without repetition. -/
def IsDroplets (σ μ : ℝ) {k : ℕ} (x : Fin k → Space d) (Ω : Set (Space d)) : Prop :=
  IsRegion Ω ∧ IsStationary σ μ Ω ∧
    ∃ C : Fin k → Set (Space d), Function.Injective C ∧ range C = components Ω ∧
      ∀ i, x i = centre (C i)

/-- **Positions of the `k`-component stationary regions**: the `k`-tuples of centres of mass in `Λ`. -/
def positions (σ μ : ℝ) (Λ : Set (Space d)) (k : ℕ) : Set (Fin k → Space d) :=
  {x | (∀ i, x i ∈ Λ) ∧ ∃ Ω, IsDroplets σ μ x Ω}

lemma isRegion_balls (hd : 2 ≤ d) {k : ℕ} {c : Fin k → Space d} {r : ℝ} (hr : 0 < r)
    (hc : ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)) : IsRegion (⋃ i, ball (c i) r) where
  isOpen := isOpen_iUnion fun _ => isOpen_ball
  regular := by rw [closure_balls c hr, interior_iUnion_closedBall hd hr hc]
  finite_volume := (isBounded_balls c r).measure_lt_top.ne
  finite_perimeter := by rw [perimeter_balls hd hr hc]; exact ENNReal.ofReal_ne_top

/-- Disjoint balls of the critical radius are stationary. -/
lemma isStationary_balls (hA : Alexandrov d) (hd : 2 ≤ d) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ)
    {k : ℕ} {c : Fin k → Space d}
    (hc : ∀ i j, i ≠ j → 2 * ((d - 1) * σ / μ) ≤ dist (c i) (c j)) :
    IsStationary σ μ (⋃ i, ball (c i) ((d - 1) * σ / μ)) := by
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hR : 0 < (d - 1) * σ / μ := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [iUnion_of_empty]; exact isStationary_empty σ μ
  have hreg := isRegion_balls hd hR hc
  obtain ⟨lam, hlam⟩ := (hA _ hreg.isOpen.measurableSet hreg.finite_volume hreg.finite_perimeter).2
    ⟨k, _, c, hR, hc, Eventually.of_forall fun _ => Iff.rfl⟩
  have hlam0 : lam ≠ 0 := by
    intro h0
    have h1 := hlam.dilation (isBounded_balls c _)
    rw [h0, zero_mul, one_mul, perimeter_balls hd hR hc] at h1
    have hV : 0 < volume.real (⋃ i, ball (c i) ((d - 1) * σ / μ)) := by
      rw [volume_balls hR hc]
      have := volume_unit_ball_pos (d := d)
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hd0 : (0 : ℝ) < d := by linarith
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    have : 0 < (d - 1 : ℝ) * (d / ((d - 1) * σ / μ) *
      volume.real (⋃ i, ball (c i) ((d - 1) * σ / μ))) := by positivity
    linarith
  have h1 := radius_of_isStationary hd hlam0 hk hR hc hlam
  have h2 := hlam.scale σ
  have h3 : σ * lam = μ := by
    rw [mul_one] at h1
    field_simp at h1
    linarith
  rwa [mul_one, h3] at h2

/-- **The stationary regions are the configurations of hard spheres.** Let Alexandrov's theorem hold
in dimension `d ≥ 2` and let `R = (d - 1) σ / μ` be the critical radius. The points `x 0, …, x (k-1)`
are the centres of mass of the `k` components of the stationary region `Ω` if and only if they are at
distances `≥ 2R` from one another and `Ω` is the union of the balls of radius `R` around them. -/
theorem isDroplets_iff (hA : Alexandrov d) (hd : 2 ≤ d) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ)
    {k : ℕ} (x : Fin k → Space d) (Ω : Set (Space d)) :
    IsDroplets σ μ x Ω ↔ (∀ i j, i ≠ j → 2 * ((d - 1) * σ / μ) ≤ dist (x i) (x j)) ∧
      Ω = ⋃ i, ball (x i) ((d - 1) * σ / μ) := by
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hR : 0 < (d - 1) * σ / μ := by positivity
  constructor
  · rintro ⟨hreg, hstat, C, hCinj, hCr, hCx⟩
    have hcrit : IsCriticalPoint Ω := by
      refine ⟨μ / σ, ?_⟩
      have h := hstat.scale σ⁻¹
      rwa [inv_mul_cancel₀ hσ.ne', inv_mul_eq_div] at h
    obtain ⟨m, r, c, hr, hc, hΩ⟩ :=
      (hA Ω hreg.isOpen.measurableSet hreg.finite_volume hreg.finite_perimeter).1 hcrit
    have hV := isRegion_balls hd hr hc
    have hΩV : Ω = ⋃ i, ball (c i) r := eq_of_ae_eq hreg.isOpen hV.isOpen hreg.regular hV.regular hΩ
    have hcomp : range C = range fun i => ball (c i) r := by
      rw [hCr, hΩV, components_balls hr hc]
    -- every component is one of the balls
    have hτ : ∀ i, ∃ j, C i = ball (c j) r := fun i => by
      have h1 : C i ∈ range fun i => ball (c i) r := hcomp ▸ mem_range_self i
      obtain ⟨j, hj⟩ := h1
      exact ⟨j, hj.symm⟩
    choose τ hτ using hτ
    have hx : ∀ i, x i = c (τ i) := fun i => by rw [hCx i, hτ i, centre_ball _ hr]
    have hrR : ∀ _ : Fin k, r = (d - 1) * σ / μ := fun i =>
      radius_of_isStationary hd hμ.ne' (Fin.pos (τ i)) hr hc (hΩV ▸ hstat)
    refine ⟨fun i j hij => ?_, ?_⟩
    · rw [← hrR i, hx i, hx j]
      refine hc _ _ fun h => hij (hCinj ?_)
      rw [hτ i, hτ j, h]
    · have h1 : Ω = ⋃ i, C i := by
        rw [← sUnion_range, hCr, sUnion_components]
      rw [h1]
      exact iUnion_congr fun i => by rw [hτ i, hx i, ← hrR i]
  · rintro ⟨hx, rfl⟩
    refine ⟨isRegion_balls hd hR hx, isStationary_balls hA hd hσ hμ hx,
      fun i => ball (x i) ((d - 1) * σ / μ), fun i j hij => ?_, (components_balls hR hx).symm,
      fun i => (centre_ball _ hR).symm⟩
    by_contra hne
    have h1 := ball_disjoint_of_dist (hx i j hne)
    have h2 : ball (x i) ((d - 1) * σ / μ) = ball (x j) ((d - 1) * σ / μ) := hij
    rw [h2, disjoint_self] at h1
    exact (nonempty_ball.2 hR).ne_empty h1

/-- Positions of the droplets = configurations of hard spheres of diameter `2R` that may touch. -/
theorem positions_eq (hA : Alexandrov d) (hd : 2 ≤ d) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ)
    (Λ : Set (Space d)) (k : ℕ) :
    positions σ μ Λ k = confTouch (2 * ((d - 1) * σ / μ)) Λ k := by
  ext x
  simp only [positions, confTouch, mem_ofPred_eq, isDroplets_iff hA hd hσ hμ]
  exact ⟨fun h => ⟨h.1, h.2.choose_spec.1⟩, fun h => ⟨h.1, _, h.2, rfl⟩⟩

/-- **The contribution of `k` droplets is the same** for regions of finite perimeter, with the theorem of
Delgadino and Maggi as a hypothesis, and for regions with boundary of class `C²`. -/
theorem volume_positions (hA : Alexandrov d) (hd : 2 ≤ d) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ)
    (Λ : Set (Space d)) (k : ℕ) :
    volume.real (positions σ μ Λ k) = volume.real (HardSpheres.positions σ μ Λ k) := by
  have : Nontrivial (Space d) := nontrivial_space (by omega)
  rw [positions_eq hA hd hσ hμ, HardSpheres.positions_eq hd hσ hμ, volume_confTouch, confVol]

end FinitePerimeter

end

section

variable {d : ℕ}

/-! ## C. The premise of the steepest descent -/

/-- Dimensionless action of a region, with all lengths in units of the critical radius `R`:
`e(Ω) = [S - (d-1) V] / v_d`, where `v_d` is the volume of the unit ball. One critical droplet has
`e = 1`. -/
noncomputable def action (Ω : Set (Space d)) : ℝ :=
  energy 1 (d - 1) Ω / volume.real (ball (0 : Space d) 1)

/-- **The weight of a region.** For the interface tension `σ` and the gain `μ` of field energy per
volume let `R = (d-1) σ/μ` be the critical radius and `w = σ v_d R^(d-1)` the barrier. Then
`σ S - μ V = w e(Ω / R)`, so that `exp (-σ S + μ V) = exp (-w e)`. -/
theorem energy_eq_barrier_mul_action (hd : 2 ≤ d) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ)
    (Ω : Set (Space d)) :
    energy σ μ (((d - 1) * σ / μ) • Ω) =
      σ * volume.real (ball (0 : Space d) 1) * ((d - 1) * σ / μ) ^ (d - 1) * action Ω := by
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hR : 0 < (d - 1) * σ / μ := by positivity
  have hv := volume_unit_ball_pos (d := d)
  rw [energy_smul σ μ Ω hR, action, energy]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  push_cast at hd1 ⊢
  have hm : (0 : ℝ) < m := by linarith
  have h1 : (m : ℝ) + 1 - 1 = m := by ring
  rw [h1]
  set v := volume.real (ball (0 : Space (m + 1)) 1)
  set P := (m * σ / μ) ^ m
  field_simp

/-- The stationary region whose droplets have their centres of mass at `x` (lengths in units of
`R`). It is unique, see `regionAt_eq`. -/
noncomputable def regionAt {k : ℕ} (x : Fin k → Space d) : Set (Space d) :=
  Classical.epsilon (IsDroplets 1 (d - 1) x)

/-- **Contribution of the stationary regions with `k` droplets** in the box of side `L` (in units of
`R`): the integral over the positions of the droplets of the weight `exp (-w e(Ω))` of the region,
times a factor `a` for each droplet, the effect of the fluctuations around the saddle point per
volume. The volume element is `(R^d)^k d^d x_1 ⋯ d^d x_k`, and `1/k!` counts every region once. -/
noncomputable def contribution (d : ℕ) (R w a : ℂ) (L : ℝ) (k : ℕ) : ℂ :=
  1 / (k.factorial : ℂ) * ∫ x in positions 1 ((d : ℝ) - 1) (box d L) k,
    (a * R ^ d) ^ k * Complex.exp (-w * action (regionAt x))

/-- **Premise of the steepest descent.** `Z L` and `Z₀ L` are the partition functions of the magnet
in the box of side `L` (in units of the critical radius `R`) on the long and on the short route.
`R`, the barrier `w`, and the fluctuation factor `a` of one droplet are complex numbers: at complex
field the regions are real in the frame in which all lengths are divided by the complex number `R`.

This premise is close to the result, and it carries the physics of the derivation. It says that the
two routes are two paths of integration for the same sum over regions, that they differ by the
stationary regions, that each family of stationary regions is taken once, and that the fluctuations
give one factor `a` per droplet, whatever the positions. Corrections in the width of the walls and at
the boundary of the box are left out.

Not part of the premise, and proved below: the stationary regions are unions of balls of one radius;
the balls exclude each other like hard spheres; the exponential weight of `k` droplets is
`exp (-k w)` wherever they are; the sum is the partition function of hard spheres. -/
structure TwoRoutes (d : ℕ) (R w a : ℂ) where
  /-- partition function on the long route, which passes the metastable states -/
  Z : ℝ → ℂ
  /-- partition function on the short route, where there are no droplets -/
  Z₀ : ℝ → ℂ
  /-- the state without droplets has no zero of the partition function -/
  Z₀_ne : ∀ L, 0 < L → Z₀ L ≠ 0
  /-- the ratio of the two is the sum of the contributions of the stationary regions, ordered by the
  number of their components -/
  saddle_sum : ∀ L, 0 < L → HasSum (contribution d R w a L) (Z L / Z₀ L)

section Routes

variable (hd : 2 ≤ d)
include hd

lemma isDroplets_one_iff {k : ℕ} (x : Fin k → Space d) (Ω : Set (Space d)) :
    IsDroplets 1 ((d : ℝ) - 1) x Ω ↔ (∀ i j, i ≠ j → 2 < dist (x i) (x j)) ∧
      Ω = ⋃ i, ball (x i) 1 := by
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h := isDroplets_iff hd one_pos hd1 x Ω
  rwa [mul_one, div_self hd1.ne', mul_one] at h

lemma positions_one_eq (Λ : Set (Space d)) (k : ℕ) :
    positions 1 ((d : ℝ) - 1) Λ k = conf 2 Λ k := by
  ext x
  simp only [positions, conf, mem_ofPred_eq, isDroplets_one_iff hd]
  exact ⟨fun h => ⟨h.1, h.2.choose_spec.1⟩, fun h => ⟨h.1, _, h.2, rfl⟩⟩

lemma regionAt_eq {k : ℕ} {x : Fin k → Space d} (hx : ∀ i j, i ≠ j → 2 < dist (x i) (x j)) :
    regionAt x = ⋃ i, ball (x i) 1 := by
  have h : IsDroplets 1 ((d : ℝ) - 1) x (regionAt x) :=
    Classical.epsilon_spec ⟨_, (isDroplets_one_iff hd x _).2 ⟨hx, rfl⟩⟩
  exact ((isDroplets_one_iff hd x _).1 h).2

/-- The action of `k` droplets is `k`, wherever they are. -/
lemma action_regionAt {k : ℕ} {x : Fin k → Space d} (hx : ∀ i j, i ≠ j → 2 < dist (x i) (x j)) :
    action (regionAt x) = k := by
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h := energy_droplets hd one_pos hd1 ((isDroplets_one_iff hd x _).2 ⟨hx, rfl⟩)
  rw [regionAt_eq hd hx, action, h, mul_one, div_self hd1.ne', one_pow, mul_one, one_mul,
    mul_div_cancel_right₀ _ volume_unit_ball_pos.ne']

/-- The contribution of `k` droplets is `ζ^k / k!` times the volume of the configurations of `k` hard
spheres of diameter `2`, with `ζ = a e^(-w) R^d`. -/
theorem contribution_eq (R w a : ℂ) (L : ℝ) (k : ℕ) :
    contribution d R w a L k =
      (a * Complex.exp (-w) * R ^ d) ^ k / (k.factorial : ℂ) * (confVol 2 (box d L) k : ℂ) := by
  have : Nontrivial (Space d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have h1 : ∫ x in positions 1 ((d : ℝ) - 1) (box d L) k,
      (a * R ^ d) ^ k * Complex.exp (-w * action (regionAt x)) =
      ∫ x in conf 2 (box d L) k, (a * Complex.exp (-w) * R ^ d) ^ k := by
    rw [positions_one_eq hd]
    refine setIntegral_congr_fun (measurableSet_conf 2 (measurableSet_box d L) k)
      fun x hx => ?_
    rw [action_regionAt hd hx.2, mul_right_comm, mul_pow (a * R ^ d), ← Complex.exp_nat_mul]
    congr 2
    push_cast; ring
  rw [contribution, h1, setIntegral_const, Complex.real_smul, confVol]
  ring

/-- The same in words: `ζ^k / k!` times the volume of the positions of the stationary regions with `k`
components. -/
theorem contribution_eq_positions (R w a : ℂ) (L : ℝ) (k : ℕ) :
    contribution d R w a L k = (a * Complex.exp (-w) * R ^ d) ^ k / (k.factorial : ℂ) *
      (volume.real (positions 1 ((d : ℝ) - 1) (box d L) k) : ℂ) := by
  have : Nontrivial (Space d) := nontrivial_space (by omega)
  rw [contribution_eq hd, positions_one_eq hd, confVol]

/-- **The ratio of the two partition functions is the partition function of hard spheres** of
diameter `2` (in units of the critical radius) at the activity `ζ = z R^d`, `z = a e^(-w)`. -/
theorem TwoRoutes.ratio_eq {R w a : ℂ} (T : TwoRoutes d R w a) {L : ℝ} (hL : 0 < L) :
    T.Z L / T.Z₀ L = Xi 2 (box d L) (a * Complex.exp (-w) * R ^ d) := by
  rw [← (T.saddle_sum L hL).tsum_eq, Xi]
  exact tsum_congr fun k => contribution_eq hd R w a L k

/-- The same in physical units, if the critical radius `R` is real and positive: spheres of diameter
`2R` in the box of side `R L`, at the activity `z = a e^(-w)`, the weight of one droplet per volume. -/
theorem TwoRoutes.ratio_eq_of_real {R : ℝ} (hR : 0 < R) {w a : ℂ} (T : TwoRoutes d R w a) {L : ℝ}
    (hL : 0 < L) :
    T.Z L / T.Z₀ L = Xi (2 * R) (box d (R * L)) (a * Complex.exp (-w)) := by
  rw [T.ratio_eq hd hL, mul_comm 2 R, Xi_box_scaling hR]

end Routes

/-- **The difference `F₀ - F` of the free energies per volume** on the two routes, defined by the
contributions of the droplets: `J = lim (1 / (R L)^d) ln (Z/Z₀)`. The logarithm of the complex number
`Z/Z₀` is the branch that is reached continuously from `0` when the droplets are switched on, that
is, when the weight of every droplet is multiplied by `s` and `s` grows from `0` to `1`. -/
def IsFreeEnergyDifference (d : ℕ) (R w a : ℂ) (J : ℂ) : Prop :=
  ∃ ℓ : ℝ → ℝ → ℂ,
    (∀ᶠ L in atTop, ContinuousOn (ℓ L) (Icc 0 1) ∧ ℓ L 0 = 0 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (ℓ L s) = ∑' k, (s : ℂ) ^ k * contribution d R w a L k) ∧
    Tendsto (fun L : ℝ => ℓ L 1 / (R ^ d * (L : ℂ) ^ d)) atTop (𝓝 J)

/-- The definition determines the difference. -/
theorem IsFreeEnergyDifference.unique {R w a J J' : ℂ} (h : IsFreeEnergyDifference d R w a J)
    (h' : IsFreeEnergyDifference d R w a J') : J = J' := by
  obtain ⟨ℓ, h1, h2⟩ := h
  obtain ⟨ℓ', h1', h2'⟩ := h'
  refine tendsto_nhds_unique (h2.congr' ?_) h2'
  filter_upwards [h1, h1'] with L hL hL'
  rw [log_unique (convex_Icc (0 : ℝ) 1).isPreconnected hL.1 hL'.1
    (fun x hx => by rw [hL.2.2 x hx, hL'.2.2 x hx]) ⟨le_rfl, zero_le_one⟩
    (hL.2.1.trans hL'.2.1.symm) ⟨zero_le_one, le_rfl⟩]

/-- At the full weight `s = 1` the logarithm belongs to the ratio `Z/Z₀` of the two routes. -/
theorem TwoRoutes.exp_log_eq {R w a : ℂ} (T : TwoRoutes d R w a) {J : ℂ}
    (h : IsFreeEnergyDifference d R w a J) :
    ∃ ℓ : ℝ → ℂ, (∀ᶠ L in atTop, Complex.exp (ℓ L) = T.Z L / T.Z₀ L) ∧
      Tendsto (fun L : ℝ => ℓ L / (R ^ d * (L : ℂ) ^ d)) atTop (𝓝 J) := by
  obtain ⟨ℓ, h1, h2⟩ := h
  refine ⟨fun L => ℓ L 1, ?_, h2⟩
  filter_upwards [h1, eventually_gt_atTop 0] with L hL hL0
  rw [hL.2.2 1 ⟨zero_le_one, le_rfl⟩, ← (T.saddle_sum L hL0).tsum_eq]
  simp

/-- **`F₀ - F = p(Y) / (2R)^d` with `Y = z (2R)^d`**, where `z = a e^(-w)` is the weight of one droplet
per volume and `p` the pressure of hard spheres of unit diameter, given on a set `U` of activities
that contains the segment from `0` to `Y`. -/
theorem free_energy_difference (hd : 2 ≤ d) {R w a : ℂ} {U : Set ℂ} {p : ℂ → ℂ}
    (hp : IsPressure d 1 U p)
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * (a * Complex.exp (-w) * (2 * R) ^ d) ∈ U) :
    IsFreeEnergyDifference d R w a (p (a * Complex.exp (-w) * (2 * R) ^ d) / (2 * R) ^ d) := by
  obtain ⟨ℓ, h1, h2⟩ := hp.scaling two_pos
  rw [mul_one] at h1
  have hζ : ∀ s : ℝ, (s : ℂ) * (a * Complex.exp (-w) * R ^ d) * ((2 : ℝ) : ℂ) ^ d =
      s * (a * Complex.exp (-w) * (2 * R) ^ d) := fun s => by
    rw [mul_pow]; push_cast; ring
  refine ⟨fun L s => ℓ L (s * (a * Complex.exp (-w) * R ^ d)), ?_, ?_⟩
  · filter_upwards [h1] with L hL
    refine ⟨hL.1.comp (by fun_prop) fun s hs => ?_, ?_, fun s hs => ?_⟩
    · simp only [mem_ofPred_eq, hζ]; exact hU s hs
    · simp only [Complex.ofReal_zero, zero_mul]; exact hL.2.1
    · have h3 : (s : ℂ) * (a * Complex.exp (-w) * R ^ d) ∈
          {z : ℂ | z * ((2 : ℝ) : ℂ) ^ d ∈ U} := by
        simp only [mem_ofPred_eq, hζ]; exact hU s hs
      rw [hL.2.2 _ h3, Xi]
      refine tsum_congr fun k => ?_
      rw [contribution_eq hd, mul_pow]
      ring
  · have h3 : (((1 : ℝ) : ℂ) * (a * Complex.exp (-w) * R ^ d)) ∈
        {z : ℂ | z * ((2 : ℝ) : ℂ) ^ d ∈ U} := by
      simp only [mem_ofPred_eq, hζ]; exact hU 1 ⟨zero_le_one, le_rfl⟩
    have h4 := (h2 _ h3).div_const (R ^ d)
    beta_reduce at h4 ⊢
    rw [hζ, Complex.ofReal_one, one_mul, one_mul] at h4
    have h5 : p (a * Complex.exp (-w) * (2 * R) ^ d) / ((2 : ℝ) : ℂ) ^ d / R ^ d =
        p (a * Complex.exp (-w) * (2 * R) ^ d) / (2 * R) ^ d := by
      rw [div_div, mul_pow]; push_cast; rfl
    rw [h5] at h4
    refine h4.congr fun L => ?_
    rw [Complex.ofReal_one, one_mul, div_div, mul_comm (R ^ d)]

end

section

/-! ## D. The edge -/

/-- `F` has **no analytic continuation along the route `γ` to the point `γ t₀`**. -/
def SingularAlong (F : ℂ → ℂ) (γ : ℝ → ℂ) (t₀ : ℝ) : Prop :=
  ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G (γ t₀) ∧ ∀ᶠ t in 𝓝[<] t₀, F =ᶠ[𝓝 (γ t)] G

/-- The reduced activity `Y = z D^d` as a function of the field. -/
def activity (d : ℕ) (z D : ℂ → ℂ) (h : ℂ) : ℂ := z h * D h ^ d

/-- **The gas of droplets**: before the edge, `F = F₀ - p(Y)/D^d` near the fields of the route, as long
as the activity `Y = z D^d` has stayed in the domain `U` of the pressure `p`. -/
def GasLaw (d : ℕ) (p : ℂ → ℂ) (U : Set ℂ) (F F₀ z D : ℂ → ℂ) (γ : ℝ → ℂ) (tE : ℝ) : Prop :=
  ∀ t ∈ Ico 0 tE, (∀ s ∈ Icc 0 t, activity d z D (γ s) ∈ U) →
    ∀ᶠ h in 𝓝 (γ t), F h = F₀ h - p (activity d z D h) / D h ^ d

/-- As long as the activity has not reached the critical value it stays in the domain of `p`. -/
def StaysInDomain (y : ℝ → ℂ) (U : Set ℂ) (Yc : ℂ) (tE : ℝ) : Prop :=
  ∀ t ∈ Icc 0 tE, (∀ s ∈ Icc 0 t, y s ≠ Yc) → y t ∈ U

/-- The activity passes the critical value with a nonzero derivative. -/
def Transversal (Y : ℂ → ℂ) (Yc : ℂ) (γ : ℝ → ℂ) (tE : ℝ) : Prop :=
  ∀ t ∈ Icc 0 tE, Y (γ t) = Yc → deriv Y (γ t) ≠ 0

/-- **Extended analyticity**: no singularity of the free energy precedes the edge. -/
def RegularBefore (F : ℂ → ℂ) (γ : ℝ → ℂ) (tE : ℝ) : Prop := ∀ t ∈ Ico 0 tE, AnalyticAt ℂ F (γ t)

/-- The setting: a route `γ : [0, tE] → ℂ` in the plane of the complex field, and the quantities that
belong to a single droplet or to the state without droplets. They are regular on the whole route, the
end point included. -/
structure EdgeSetting (d : ℕ) (U : Set ℂ) (F₀ z D : ℂ → ℂ) (γ : ℝ → ℂ) (tE : ℝ) : Prop where
  /-- the route has a positive length -/
  tE_pos : 0 < tE
  /-- the route is continuous -/
  route : ContinuousOn γ (Icc 0 tE)
  /-- the free energy per volume of the state without droplets is analytic in the field -/
  F₀_analytic : ∀ t ∈ Icc 0 tE, AnalyticAt ℂ F₀ (γ t)
  /-- the weight of a single droplet per volume is analytic in the field -/
  z_analytic : ∀ t ∈ Icc 0 tE, AnalyticAt ℂ z (γ t)
  /-- the contact distance is analytic in the field -/
  D_analytic : ∀ t ∈ Icc 0 tE, AnalyticAt ℂ D (γ t)
  /-- and does not vanish -/
  D_ne : ∀ t ∈ Icc 0 tE, D (γ t) ≠ 0
  /-- the route starts where droplets are rare, in the domain of the pressure -/
  dilute : activity d z D (γ 0) ∈ U

/-- **The premises on the free energies along a route.** The route ends at the edge `γ tE`. `F` is the
free energy per volume on the long route, `F₀` the one on the short route, `z` the weight of one
droplet per volume, `D` the contact distance, `p` the pressure of the gas, given on the set `U` of
activities, and `Yc` its critical activity. -/
structure EdgePremises (d : ℕ) (p : ℂ → ℂ) (U : Set ℂ) (Yc : ℂ) (F F₀ z D : ℂ → ℂ) (γ : ℝ → ℂ)
    (tE : ℝ) : Prop extends EdgeSetting d U F₀ z D γ tE where
  /-- the droplets are a gas with the pressure `p` -/
  gas_law : GasLaw d p U F F₀ z D γ tE
  /-- the activity leaves the domain of the pressure only through the critical point -/
  stays : StaysInDomain (fun t => activity d z D (γ t)) U Yc tE
  /-- it passes the critical point with a nonzero derivative -/
  transversal : Transversal (activity d z D) Yc γ tE
  /-- no singularity of the free energy precedes the edge -/
  regular_before : RegularBefore F γ tE
  /-- the free energy is singular at the edge -/
  singular_at_edge : SingularAlong F γ tE

section Edge

variable {d : ℕ} {p : ℂ → ℂ} {U : Set ℂ} {Yc pc : ℂ} {F F₀ z D : ℂ → ℂ} {γ : ℝ → ℂ} {tE : ℝ}

lemma EdgeSetting.activity_analytic (H : EdgeSetting d U F₀ z D γ tE) {t : ℝ}
    (ht : t ∈ Icc 0 tE) : AnalyticAt ℂ (activity d z D) (γ t) :=
  (H.z_analytic t ht).mul ((H.D_analytic t ht).pow d)

lemma EdgeSetting.activity_continuous (H : EdgeSetting d U F₀ z D γ tE) :
    ContinuousOn (fun t => activity d z D (γ t)) (Icc 0 tE) := fun t ht =>
  (H.activity_analytic ht).continuousAt.comp_continuousWithinAt (H.route t ht)

/-- The local inverse of the activity transports the free energy to the plane of `Y`: if `F` is
analytic at a field where `Y = Yc` with nonzero derivative, `p` continues analytically through
`Yc`. -/
lemma EdgePremises.activity_ne (hp : AnalyticOnNhd ℂ p U)
    (hs : SingularPoint p U Yc) (H : EdgePremises d p U Yc F F₀ z D γ tE) :
    ∀ t ∈ Ico 0 tE, activity d z D (γ t) ≠ Yc := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, hyt⟩ := hcon
  -- the first solution `t₁`
  have hclosed : IsCompact {t | t ∈ Icc 0 tE ∧ activity d z D (γ t) = Yc} :=
    isCompact_Icc.of_isClosed_subset
      (H.activity_continuous.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      fun _ h => h.1
  obtain ⟨t₁, ⟨ht₁, hy₁⟩, hleast⟩ := hclosed.exists_isLeast ⟨t, Ico_subset_Icc_self ht, hyt⟩
  have ht₁E : t₁ < tE := (hleast ⟨Ico_subset_Icc_self ht, hyt⟩).trans_lt ht.2
  have hYcU : Yc ∉ U := hs.notMem hp
  have ht₁0 : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁.1 fun h => hYcU ?_
    rw [← hy₁, ← h]; exact H.dilute
  have hbefore : ∀ s ∈ Ico 0 t₁, activity d z D (γ s) ∈ U := by
    intro s hs'
    refine H.stays s ⟨hs'.1, hs'.2.le.trans ht₁.2⟩ fun r hr hyr => ?_
    exact absurd (hleast ⟨⟨hr.1, (hr.2.trans hs'.2.le).trans ht₁.2⟩, hyr⟩)
      (not_le.2 (hr.2.trans_lt hs'.2))
  -- local inverse of the activity
  have hYa := H.activity_analytic ht₁
  have hY' := H.transversal t₁ ht₁ hy₁
  obtain ⟨ψ, hψa, hψl, hψr⟩ : ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ Yc ∧
      (∀ᶠ h in 𝓝 (γ t₁), ψ (activity d z D h) = h) ∧
      ∀ᶠ y in 𝓝 Yc, activity d z D (ψ y) = y := by
    refine ⟨hYa.hasStrictDerivAt.localInverse _ _ _ hY', ?_, ?_, ?_⟩
    · rw [← hy₁]; exact hYa.analyticAt_localInverse hY'
    · exact hYa.hasStrictDerivAt.eventually_left_inverse hY'
    · rw [← hy₁]; exact hYa.hasStrictDerivAt.eventually_right_inverse hY'
  have hψ1 : ψ Yc = γ t₁ := by rw [← hy₁]; exact hψl.self_of_nhds
  -- the continuation of the pressure
  have hKa : AnalyticAt ℂ (fun h => (F₀ h - F h) * D h ^ d) (ψ Yc) := by
    rw [hψ1]
    exact ((H.F₀_analytic t₁ ht₁).sub (H.regular_before t₁ ⟨ht₁.1, ht₁E⟩)).mul
      ((H.D_analytic t₁ ht₁).pow d)
  refine hs ⟨fun y => (F₀ (ψ y) - F (ψ y)) * D (ψ y) ^ d,
    AnalyticAt.comp (g := fun h => (F₀ h - F h) * D h ^ d) hKa hψa, ?_⟩
  -- the activity approaches `Yc` inside `U`
  have hIco : ∀ᶠ s in 𝓝[<] t₁, s ∈ Ico 0 t₁ := by
    filter_upwards [Ico_mem_nhdsLT ht₁0] with s hs' using hs'
  have hγ : Tendsto γ (𝓝[<] t₁) (𝓝 (γ t₁)) := by
    refine (H.route t₁ ht₁).mono_left ?_
    refine nhdsWithin_le_of_mem ?_
    filter_upwards [hIco] with s hs' using ⟨hs'.1, hs'.2.le.trans ht₁.2⟩
  have hy : Tendsto (fun s => activity d z D (γ s)) (𝓝[<] t₁) (𝓝 Yc) := by
    rw [← hy₁]; exact hYa.continuousAt.tendsto.comp hγ
  have hyU : Tendsto (fun s => activity d z D (γ s)) (𝓝[<] t₁) (𝓝[U] Yc) :=
    tendsto_nhdsWithin_iff.2 ⟨hy, hIco.mono hbefore⟩
  refine hyU.frequently (Eventually.frequently ?_)
  have h1 : ∀ᶠ y in 𝓝 Yc, ∀ᶠ y' in 𝓝 y, activity d z D (ψ y') = y' := hψr.eventually_nhds
  have h2 : ∀ᶠ y in 𝓝 Yc, AnalyticAt ℂ ψ y := hψa.eventually_analyticAt
  filter_upwards [hIco, hy.eventually h1, hy.eventually h2, hγ.eventually hψl] with s hs1 hs2 hs3 hs4
  have hsI : s ∈ Icc 0 tE := ⟨hs1.1, hs1.2.le.trans ht₁.2⟩
  have hlaw := H.gas_law s ⟨hs1.1, hs1.2.trans ht₁E⟩
    fun r hr => hbefore r ⟨hr.1, hr.2.trans_lt hs1.2⟩
  have hD : ∀ᶠ h in 𝓝 (γ s), D h ≠ 0 :=
    (H.D_analytic s hsI).continuousAt.eventually_ne (H.D_ne s hsI)
  have hψs : Tendsto ψ (𝓝 (activity d z D (γ s))) (𝓝 (γ s)) := by
    have h := hs3.continuousAt.tendsto
    rwa [hs4] at h
  filter_upwards [hs2, hψs.eventually hlaw, hψs.eventually hD] with y hy1 hy2 hy3
  rw [hy2, hy1, sub_sub_cancel, div_mul_cancel₀ _ (pow_ne_zero d hy3)]

/-- **The edge is the first critical point of the gas of droplets, and there the weight of a droplet
drops out.** Let `p` be analytic at the points of `U`, without analytic continuation to a
neighbourhood of `Yc`, with the limit `pc` at `Yc`. Under the premises `EdgePremises` the end point
`tE` of the route, the edge, is the first solution of `Y = Yc`, and
`F₀ - F → pc / D^d` at the edge. The weight `z` does not appear in the limit. -/
theorem edge_is_critical_point (hp : AnalyticOnNhd ℂ p U)
    (hs : SingularPoint p U Yc) (hpc : Tendsto p (𝓝[U] Yc) (𝓝 pc))
    (H : EdgePremises d p U Yc F F₀ z D γ tE) :
    IsLeast {t | t ∈ Icc 0 tE ∧ activity d z D (γ t) = Yc} tE ∧
      Tendsto (fun t => F₀ (γ t) - F (γ t)) (𝓝[<] tE) (𝓝 (pc / D (γ tE) ^ d)) := by
  have hne := H.activity_ne hp hs
  have hmem : ∀ t ∈ Ico 0 tE, activity d z D (γ t) ∈ U := fun t ht =>
    H.stays t (Ico_subset_Icc_self ht) fun s hs' => hne s ⟨hs'.1, hs'.2.trans_lt ht.2⟩
  have hE : tE ∈ Icc 0 tE := ⟨H.tE_pos.le, le_rfl⟩
  have hIco : ∀ᶠ s in 𝓝[<] tE, s ∈ Ico 0 tE := by
    filter_upwards [Ico_mem_nhdsLT H.tE_pos] with s hs' using hs'
  have hyE : activity d z D (γ tE) = Yc := by
    by_contra hcon
    have hEU : activity d z D (γ tE) ∈ U := H.stays tE hE fun s hs' => by
      rcases hs'.2.lt_or_eq with h | h
      · exact hne s ⟨hs'.1, h⟩
      · rw [h]; exact hcon
    refine H.singular_at_edge ⟨fun h => F₀ h - p (activity d z D h) / D h ^ d, ?_, ?_⟩
    · exact (H.F₀_analytic tE hE).sub (((hp _ hEU).comp (H.activity_analytic hE)).div
        ((H.D_analytic tE hE).pow d) (pow_ne_zero d (H.D_ne tE hE)))
    · filter_upwards [hIco] with t ht
      exact H.gas_law t ht fun s hs' => hmem s ⟨hs'.1, hs'.2.trans_lt ht.2⟩
  refine ⟨⟨⟨hE, hyE⟩, fun t ht => ?_⟩, ?_⟩
  · by_contra h
    exact hne t ⟨ht.1.1, not_le.1 h⟩ ht.2
  · have hγ : Tendsto γ (𝓝[<] tE) (𝓝 (γ tE)) := by
      refine (H.route tE hE).mono_left (nhdsWithin_le_of_mem ?_)
      filter_upwards [hIco] with s hs' using Ico_subset_Icc_self hs'
    have hyU : Tendsto (fun s => activity d z D (γ s)) (𝓝[<] tE) (𝓝[U] Yc) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hIco.mono hmem⟩
      rw [← hyE]
      exact (H.activity_analytic hE).continuousAt.tendsto.comp hγ
    have hD : Tendsto (fun s => D (γ s) ^ d) (𝓝[<] tE) (𝓝 (D (γ tE) ^ d)) :=
      ((H.D_analytic tE hE).continuousAt.tendsto.comp hγ).pow d
    refine ((hpc.comp hyU).div hD (pow_ne_zero d (H.D_ne tE hE))).congr' ?_
    filter_upwards [hIco] with t ht
    have h := (H.gas_law t ht fun s hs' => hmem s ⟨hs'.1, hs'.2.trans_lt ht.2⟩).self_of_nhds
    rw [h, sub_sub_cancel]
    rfl

/-- The activity stays in the domain of analyticity of the pressure before the edge. -/
theorem activity_mem_of_lt_edge (hp : AnalyticOnNhd ℂ p U)
    (hs : SingularPoint p U Yc) (H : EdgePremises d p U Yc F F₀ z D γ tE) {t : ℝ}
    (ht : t ∈ Ico 0 tE) : activity d z D (γ t) ∈ U :=
  H.stays t (Ico_subset_Icc_self ht) fun s hs' =>
    H.activity_ne hp hs s ⟨hs'.1, hs'.2.trans_lt ht.2⟩

end Edge

end

section

/-! ## The complete derivation -/

variable {d : ℕ}

/-- `F₀ - F = J` for the free energies per volume on the two routes: `J = lim (1/V) ln (Z/Z₀)`, where
`V = (R L)^d` and the logarithm is the branch that vanishes when the droplets are switched off (see
`IsFreeEnergyDifference` and `TwoRoutes.exp_log_eq`). -/
def TwoRoutes.HasFreeEnergyDifference {R w a : ℂ} (_T : TwoRoutes d R w a) (J : ℂ) : Prop :=
  IsFreeEnergyDifference d R w a J

/-- **The gas law follows from the premise of the two routes.** -/
theorem gasLaw_of_twoRoutes (hd : 2 ≤ d) {F F₀ R w a : ℂ → ℂ} {γ : ℝ → ℂ}
    {tE : ℝ}
    (setting : EdgeSetting d (ball 0 |Yc d|) F₀ (fun h => a h * Complex.exp (-w h))
      (fun h => 2 * R h) γ tE)
    (routes : ∀ t ∈ Ico 0 tE,
      ‖activity d (fun h => a h * Complex.exp (-w h)) (fun h => 2 * R h) (γ t)‖ < |Yc d| →
      ∀ᶠ h in 𝓝 (γ t), ∃ T : TwoRoutes d (R h) (w h) (a h), T.HasFreeEnergyDifference (F₀ h - F h)) :
    GasLaw d (pressure d) (ball 0 |Yc d|) F F₀ (fun h => a h * Complex.exp (-w h))
      (fun h => 2 * R h) γ tE := by
  have hd0 : 0 < d := by omega
  intro t ht hU
  have hYt := mem_ball_zero_iff.1 (hU t ⟨ht.1, le_rfl⟩)
  have hcont := (setting.activity_analytic (Ico_subset_Icc_self ht)).continuousAt
  have h1 : ∀ᶠ h in 𝓝 (γ t), ‖activity d (fun h => a h * Complex.exp (-w h))
      (fun h => 2 * R h) h‖ < |Yc d| := hcont.norm.eventually (gt_mem_nhds hYt)
  filter_upwards [routes t ht hYt, h1] with h hT hY
  obtain ⟨T, hT⟩ := hT
  have h2 := free_energy_difference hd (R := R h) (w := w h) (a := a h) (isPressure_pressure hd0)
    (fun s hs => by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hY)
  have h3 : F₀ h - F h = _ := IsFreeEnergyDifference.unique hT h2
  rw [activity, ← h3, sub_sub_cancel]

/-- **The critical point of the gas of droplets.** Let `d ≥ 2`. Consider a route in the plane of the
complex field `h` that ends at the edge, and suppose:

* `setting`: `F₀`, the critical radius `R`, the barrier `w` and the fluctuation factor `a` of a single
  droplet are analytic along the route, `R ≠ 0`, and droplets are rare where the route starts;
* `routes`: near every field of the route at which the activity is below the critical one, the
  partition functions of the two routes differ by the stationary regions (`TwoRoutes`), and
  `F₀ - F` is the difference of the free energies;
* `stays`: until the activity `Y = a e^(-w) (2R)^d` reaches `Yc`, `|Y| < |Yc|`;
* `transversal`: `Y` passes `Yc` with a nonzero derivative;
* `regular`, `singular`: `F` is analytic along the route before the edge and singular at the edge.

Then the edge is the first field of the route with `Y = Yc`, and there

  `F₀ - F = pc / (2R)^d`.

`Yc` and `pc` are the critical activity and the critical pressure of hard spheres of unit diameter.
The weight of a droplet, `a e^(-w)`, does not appear. -/
theorem critical_point_of_droplets (hd : 2 ≤ d) {F F₀ R w a : ℂ → ℂ}
    {γ : ℝ → ℂ} {tE : ℝ}
    (setting : EdgeSetting d (ball 0 |Yc d|) F₀ (fun h => a h * Complex.exp (-w h))
      (fun h => 2 * R h) γ tE)
    (routes : ∀ t ∈ Ico 0 tE,
      ‖activity d (fun h => a h * Complex.exp (-w h)) (fun h => 2 * R h) (γ t)‖ < |Yc d| →
      ∀ᶠ h in 𝓝 (γ t), ∃ T : TwoRoutes d (R h) (w h) (a h), T.HasFreeEnergyDifference (F₀ h - F h))
    (stays : StaysInDomain
      (fun t => activity d (fun h => a h * Complex.exp (-w h)) (fun h => 2 * R h) (γ t))
      (ball 0 |Yc d|) (Yc d) tE)
    (transversal : Transversal
      (activity d (fun h => a h * Complex.exp (-w h)) (fun h => 2 * R h)) (Yc d) γ tE)
    (regular : RegularBefore F γ tE) (singular : SingularAlong F γ tE) :
    IsLeast {t | t ∈ Icc 0 tE ∧
      a (γ t) * Complex.exp (-w (γ t)) * (2 * R (γ t)) ^ d = (Yc d : ℂ)} tE ∧
    Tendsto (fun t => F₀ (γ t) - F (γ t)) (𝓝[<] tE) (𝓝 ((pc d : ℂ) / (2 * R (γ tE)) ^ d)) := by
  have hd0 : 0 < d := by omega
  exact edge_is_critical_point (pressure_analytic hd0) (pressure_singular hd0) (pressure_tendsto hd0)
    { setting with
      gas_law := gasLaw_of_twoRoutes hd setting routes
      stays := stays
      transversal := transversal
      regular_before := regular
      singular_at_edge := singular }

/-- **The same with one contact distance `D(h)`** in the place of `2R`: if the droplets are a gas of hard
spheres of diameter `D` (`gas_law` of `EdgePremises`), then at the edge `Y = z D^d = Yc` for the first
time and `F₀ - F = pc / D^d`. The premise `TwoRoutes` is replaced here by the gas law. The dimension may be any `d ≥ 1`. -/
theorem critical_point_contact (hd : 0 < d) {F F₀ z D : ℂ → ℂ} {γ : ℝ → ℂ} {tE : ℝ}
    (H : EdgePremises d (pressure d) (ball 0 |Yc d|) (Yc d) F F₀ z D γ tE) :
    IsLeast {t | t ∈ Icc 0 tE ∧ z (γ t) * D (γ t) ^ d = (Yc d : ℂ)} tE ∧
    Tendsto (fun t => F₀ (γ t) - F (γ t)) (𝓝[<] tE) (𝓝 ((pc d : ℂ) / D (γ tE) ^ d)) :=
  edge_is_critical_point (pressure_analytic hd) (pressure_singular hd) (pressure_tendsto hd) H

end

section

/-! ## E. Checks

The premises are not empty, and none of the main ones can be dropped. -/

/-! ### An instance -/

/-- **The premises can be met by every gas** whose pressure is analytic in a disc and singular at its
negative end point `-ρ`: take the activity itself as the field, `F₀ = 0`, `D = 1`, `F = -p`. -/
theorem edgePremises_of_gas (d : ℕ) {p : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hp : AnalyticOnNhd ℂ p (ball 0 ρ)) (hs : SingularPoint p (ball 0 ρ) (-ρ : ℂ)) :
    EdgePremises d p (ball 0 ρ) (-ρ : ℂ) (fun h => -p h) (fun _ => 0) (fun h => h) (fun _ => 1)
      (fun t => -(t : ℂ)) ρ where
  tE_pos := hρ
  route := by fun_prop
  F₀_analytic _ _ := analyticAt_const
  z_analytic _ _ := analyticAt_id
  D_analytic _ _ := analyticAt_const
  D_ne _ _ := one_ne_zero
  dilute := by simp [activity, hρ]
  gas_law t _ _ := by
    refine Eventually.of_forall fun h => ?_
    simp [activity]
  stays t ht hne := by
    simp only [activity, one_pow, mul_one, mem_ball_zero_iff, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    refine lt_of_le_of_ne ht.2 fun h => hne t ⟨ht.1, le_rfl⟩ ?_
    simp [activity, h]
  transversal t _ _ := by
    have h : activity d (fun h => h) (fun _ => 1) = fun h => h := by
      funext h; simp [activity]
    rw [h, deriv_id'']
    exact one_ne_zero
  regular_before t ht := by
    refine (hp _ ?_).neg
    simpa [abs_of_nonneg ht.1] using ht.2
  singular_at_edge := by
    rintro ⟨G, hG, hev⟩
    refine hs ⟨fun y => -G y, hG.neg, ?_⟩
    have ht : Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[<] ρ) (𝓝[ball 0 ρ] (-ρ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((Complex.continuous_ofReal.neg).tendsto ρ).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ico_mem_nhdsLT hρ] with t ht
        simpa [abs_of_nonneg ht.1] using ht.2
    refine ht.frequently (hev.mono fun t h => ?_).frequently
    filter_upwards [h] with y hy
    rw [← hy, neg_neg]

/-! ### None of the main premises can be dropped

The examples use the square root, the simplest pressure with a singularity at `Y = -1`. -/

/-- The principal square root. -/
noncomputable def csqrt (x : ℂ) : ℂ := x ^ (1 / 2 : ℂ)

lemma csqrt_sq (x : ℂ) : csqrt x ^ 2 = x := by
  simp [csqrt]

lemma csqrt_re_pos {x : ℂ} (hx : x ∈ Complex.slitPlane) : 0 < (csqrt x).re := by
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  have h1 : csqrt x = Complex.exp (Complex.log x * (1 / 2)) := by
    rw [csqrt, Complex.cpow_def_of_ne_zero hx0]
  have h2 : (Complex.log x * (1 / 2)).im = Complex.arg x / 2 := by
    have : Complex.log x * (1 / 2) = Complex.log x / 2 := by ring
    rw [this, Complex.div_ofNat_im, Complex.log_im]
  rw [h1, Complex.exp_re, h2]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · linarith [Complex.neg_pi_lt_arg x]
  · have := lt_of_le_of_ne (Complex.arg_le_pi x) (Complex.mem_slitPlane_iff_arg.1 hx).1
    linarith

lemma analyticAt_csqrt {x : ℂ} (hx : x ∈ Complex.slitPlane) : AnalyticAt ℂ csqrt x :=
  analyticAt_id.cpow analyticAt_const hx

/-- The square root is singular at a simple zero of the radicand. -/
lemma no_analytic_sqrt {G r : ℂ → ℂ} {x₀ : ℂ} (hG : AnalyticAt ℂ G x₀) (hr : AnalyticAt ℂ r x₀)
    (h0 : r x₀ = 0) (h1 : deriv r x₀ ≠ 0) (hf : ∃ᶠ x in 𝓝[≠] x₀, G x ^ 2 = r x) : False := by
  have h2 : ∀ᶠ x in 𝓝 x₀, G x ^ 2 = r x := by
    have h := ((hG.pow 2).sub hr).frequently_zero_iff_eventually_zero.1
      (hf.mono fun x hx => by simp [hx])
    exact h.mono fun x hx => sub_eq_zero.1 hx
  have h3 : G x₀ = 0 := by
    have h := h2.self_of_nhds
    rw [h0] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 h
  have h4 : deriv (fun x => G x ^ 2) x₀ = deriv r x₀ := EventuallyEq.deriv_eq h2
  rw [((hG.differentiableAt.hasDerivAt).fun_pow 2).deriv, h3] at h4
  exact h1 (by rw [← h4]; simp)

/-- The pressure of the examples, `p = (1 + Y)^(1/2) - 1`, on the unit disc. -/
noncomputable def toyPressure (Y : ℂ) : ℂ := csqrt (1 + Y) - 1

lemma one_add_mem_slitPlane {Y : ℂ} (hY : ‖Y‖ < 1) : 1 + Y ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have := (abs_lt.1 ((Complex.abs_re_le_norm Y).trans_lt hY)).1
  simp only [Complex.add_re, Complex.one_re]
  linarith

lemma toyPressure_analytic : AnalyticOnNhd ℂ toyPressure (ball 0 1) := by
  intro Y hY
  have h := one_add_mem_slitPlane (mem_ball_zero_iff.1 hY)
  exact ((analyticAt_csqrt h).comp (analyticAt_const.add analyticAt_id)).sub analyticAt_const

lemma toyPressure_singular : SingularPoint toyPressure (ball 0 1) (-1) := by
  rintro ⟨q, hq, hf⟩
  refine no_analytic_sqrt (G := fun Y => q Y + 1) (r := fun Y => 1 + Y) (x₀ := -1)
    (hq.add analyticAt_const) (analyticAt_const.add analyticAt_id) (by norm_num) ?_ ?_
  · rw [deriv_const_add, deriv_id'']; exact one_ne_zero
  · have h1 : ∃ᶠ y in 𝓝[ball 0 1] (-1 : ℂ), q y + 1 = csqrt (1 + y) :=
      hf.mono fun y hy => by rw [← hy.self_of_nhds, toyPressure, sub_add_cancel]
    have h2 : 𝓝[ball (0 : ℂ) 1] (-1) ≤ 𝓝[≠] (-1) := by
      refine nhdsWithin_mono _ fun y hy h => ?_
      rw [mem_singleton_iff] at h
      rw [h] at hy
      simp at hy
    exact (h1.filter_mono h2).mono fun y hy => by rw [hy, csqrt_sq]

lemma tendsto_csqrt_zero : Tendsto csqrt (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : ∀ x : ℂ, ‖csqrt x‖ = ‖x‖ ^ (1 / 2 : ℝ) := fun x => by
    have := Complex.norm_cpow_real x (1 / 2)
    rw [← this, csqrt]; norm_num
  simp only [h]
  have h2 : Tendsto (fun x : ℂ => ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  simpa using h2.rpow_const (p := 1 / 2) (Or.inr (by norm_num))

lemma toyPressure_tendsto : Tendsto toyPressure (𝓝[ball 0 1] (-1)) (𝓝 (-1)) := by
  have h : Tendsto (fun Y : ℂ => 1 + Y) (𝓝[ball 0 1] (-1)) (𝓝 0) := by
    have h1 : Tendsto (fun Y : ℂ => 1 + Y) (𝓝 (-1)) (𝓝 (1 + -1)) :=
      (continuous_const.add continuous_id).tendsto (-1)
    rw [add_neg_cancel] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h2 := (tendsto_csqrt_zero.comp h).sub_const 1
  rw [zero_sub] at h2
  exact h2

/-- The setting of the examples: `F₀ = 0`, `D = 1`, so that `Y = z`. -/
lemma toySetting {z : ℂ → ℂ} {γ : ℝ → ℂ} {tE : ℝ} (d : ℕ) (hE : 0 < tE) (hγ : Continuous γ)
    (hz : ∀ t ∈ Icc 0 tE, AnalyticAt ℂ z (γ t)) (h0 : z (γ 0) ∈ ball (0 : ℂ) 1) :
    EdgeSetting d (ball 0 1) (fun _ => 0) z (fun _ => 1) γ tE where
  tE_pos := hE
  route := hγ.continuousOn
  F₀_analytic _ _ := analyticAt_const
  z_analytic := hz
  D_analytic _ _ := analyticAt_const
  D_ne _ _ := one_ne_zero
  dilute := by simpa [activity] using h0

lemma activity_one (d : ℕ) (z : ℂ → ℂ) : activity d z (fun _ => 1) = z := by
  funext h; simp [activity]

lemma hasDerivAt_example : HasDerivAt (fun h : ℂ => (1 - h) ^ 2 * (1 - h / 2)) (-(1 / 2)) 2 := by
  have h1 := ((hasDerivAt_id (2 : ℂ)).const_sub 1).fun_pow 2
  have h2 := ((hasDerivAt_id (2 : ℂ)).div_const 2).const_sub 1
  have h3 := h1.mul h2
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
  · norm_num
  · simp

/-- **The nonzero derivative of the activity is needed.** `Y + 1 = (1 - h)² (1 - h/2)` has a double
zero at `h = 1`. The free energy is regular there, `p(Y(h)) = (1 - h) (1 - h/2)^(1/2) - 1`, and its
first singularity, the edge, is the second solution of `Y = -1`, `h = 2`. All other premises hold. -/
theorem transversal_needed (d : ℕ) : ∃ (F z : ℂ → ℂ) (γ : ℝ → ℂ) (tE : ℝ),
    EdgeSetting d (ball 0 1) (fun _ => 0) z (fun _ => 1) γ tE ∧
    GasLaw d toyPressure (ball 0 1) F (fun _ => 0) z (fun _ => 1) γ tE ∧
    StaysInDomain (fun t => activity d z (fun _ => 1) (γ t)) (ball 0 1) (-1) tE ∧
    RegularBefore F γ tE ∧ SingularAlong F γ tE ∧
    ¬ IsLeast {t | t ∈ Icc 0 tE ∧ activity d z (fun _ => 1) (γ t) = -1} tE := by
  have hslit : ∀ t : ℝ, t < 2 → 1 - (t : ℂ) / 2 ∈ Complex.slitPlane := fun t ht => by
    have h : (1 : ℂ) - (t : ℂ) / 2 = ((1 - t / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.ofReal_mem_slitPlane]; linarith
  have hz1 : ∀ h : ℂ, 1 + (-1 + (1 - h) ^ 2 * (1 - h / 2)) = ((1 - h) * csqrt (1 - h / 2)) ^ 2 := by
    intro h; rw [mul_pow, csqrt_sq]; ring
  have hyreal : ∀ t : ℝ, (-1 : ℂ) + (1 - t) ^ 2 * (1 - t / 2) =
      ((-1 + (1 - t) ^ 2 * (1 - t / 2) : ℝ) : ℂ) := fun t => by push_cast; ring
  have hFa : ∀ t : ℝ, t < 2 →
      AnalyticAt ℂ (fun h : ℂ => 1 - (1 - h) * csqrt (1 - h / 2)) (t : ℂ) := by
    intro t ht
    refine analyticAt_const.sub ((analyticAt_const.sub analyticAt_id).mul ?_)
    exact AnalyticAt.comp (g := csqrt) (f := fun h : ℂ => 1 - h / 2) (analyticAt_csqrt (hslit t ht))
      (analyticAt_const.sub (analyticAt_id.div analyticAt_const two_ne_zero))
  refine ⟨fun h => 1 - (1 - h) * csqrt (1 - h / 2), fun h => -1 + (1 - h) ^ 2 * (1 - h / 2),
    fun t => (t : ℂ), 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine toySetting d two_pos Complex.continuous_ofReal (fun t _ => ?_) (by simp)
    exact Differentiable.analyticAt (by fun_prop) _
  · intro t ht hU
    have ht1 : t < 1 := by
      by_contra h
      have h1 := hU 1 ⟨zero_le_one, not_lt.1 h⟩
      rw [activity_one] at h1
      simp at h1
    -- both sides are the square root with positive real part
    have h1 : ContinuousAt (fun h : ℂ => (1 - h) * csqrt (1 - h / 2)) (t : ℂ) := by
      have h := ((hFa t (by linarith)).continuousAt).const_sub 1
      simp only [sub_sub_cancel] at h
      exact h
    have h2 : 0 < ((1 - (t : ℂ)) * csqrt (1 - (t : ℂ) / 2)).re := by
      have h3 : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
      rw [h3, Complex.re_ofReal_mul]
      exact mul_pos (by linarith) (csqrt_re_pos (hslit t (by linarith)))
    have h4 : ∀ᶠ h : ℂ in 𝓝 (t : ℂ), 0 < ((1 - h) * csqrt (1 - h / 2)).re :=
      (Complex.continuous_re.continuousAt.comp h1).eventually (lt_mem_nhds h2)
    have h5 : ∀ᶠ h : ℂ in 𝓝 (t : ℂ), -1 + (1 - h) ^ 2 * (1 - h / 2) ∈ ball (0 : ℂ) 1 := by
      have hc : ContinuousAt (fun h : ℂ => -1 + (1 - h) ^ 2 * (1 - h / 2)) (t : ℂ) := by fun_prop
      refine hc.eventually (isOpen_ball.mem_nhds ?_)
      have h6 := hU t ⟨ht.1, le_rfl⟩
      rwa [activity_one] at h6
    filter_upwards [h4, h5] with h h6 h7
    rw [activity_one, toyPressure]
    have h8 := csqrt_re_pos (one_add_mem_slitPlane (mem_ball_zero_iff.1 h7))
    have h9 : csqrt (1 + (-1 + (1 - h) ^ 2 * (1 - h / 2))) = (1 - h) * csqrt (1 - h / 2) := by
      have h10 := (csqrt_sq _).trans (hz1 h)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h10 with h11 | h11
      · exact h11
      · exfalso
        rw [h11, Complex.neg_re] at h8
        linarith
    rw [h9]; simp
  · intro t ht hne
    simp only [activity_one] at hne ⊢
    have ht1 : t ≠ 1 := fun h => hne t ⟨ht.1, le_rfl⟩ (by rw [h]; norm_num)
    have ht2 : t ≠ 2 := fun h => hne t ⟨ht.1, le_rfl⟩ (by rw [h]; norm_num)
    have h1 : t < 1 := by
      by_contra h
      exact hne 1 ⟨zero_le_one, not_lt.1 h⟩ (by norm_num)
    have h2 : 0 < (1 - t) ^ 2 * (1 - t / 2) := by
      have : 0 < 1 - t := by linarith
      have : 0 < 1 - t / 2 := by linarith
      positivity
    have h3 : (1 - t) ^ 2 * (1 - t / 2) ≤ 1 := by
      have h4 : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1]
      have h5 : 1 - t / 2 ≤ 1 := by linarith [ht.1]
      have h6 : 0 ≤ 1 - t / 2 := by linarith
      nlinarith [sq_nonneg (1 - t)]
    rw [hyreal, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  · exact fun t ht => hFa t ht.2
  · rintro ⟨G, hG, hev⟩
    have ht := tendsto_route 1 2 one_ne_zero
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ofNat] at ht hG
    refine no_analytic_sqrt (G := fun h => 1 - G h) (r := fun h : ℂ => (1 - h) ^ 2 * (1 - h / 2))
      (x₀ := 2) (analyticAt_const.sub hG) (Differentiable.analyticAt (by fun_prop) _)
      (by norm_num) ?_ ?_
    · rw [hasDerivAt_example.deriv]; norm_num
    · refine ht.frequently (hev.mono fun t h => ?_).frequently
      rw [← h.self_of_nhds, sub_sub_cancel, mul_pow, csqrt_sq]
  · intro h
    have h1 : (2 : ℝ) ≤ 1 := h.2 ⟨⟨zero_le_one, one_le_two⟩, by rw [activity_one]; norm_num⟩
    norm_num at h1

/-- The route of the remaining examples, `h = Y = -t`. -/
lemma toySetting_neg (d : ℕ) {tE : ℝ} (hE : 0 < tE) :
    EdgeSetting d (ball 0 1) (fun _ => 0) (fun h => h) (fun _ => 1) (fun t => -(t : ℂ)) tE :=
  toySetting d hE (by fun_prop) (fun _ _ => analyticAt_id) (by simp)

lemma mem_ball_neg {t : ℝ} (ht : 0 ≤ t) : -(t : ℂ) ∈ ball (0 : ℂ) 1 ↔ t < 1 := by
  rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

lemma toyStays (d : ℕ) (tE : ℝ) :
    StaysInDomain (fun t => activity d (fun h => h) (fun _ => 1) (-(t : ℂ))) (ball 0 1) (-1) tE := by
  intro t ht hne
  simp only [activity_one] at hne ⊢
  rw [mem_ball_neg ht.1]
  by_contra h
  exact hne 1 ⟨zero_le_one, not_lt.1 h⟩ (by norm_num)

lemma toyTransversal (d : ℕ) (Yc : ℂ) (γ : ℝ → ℂ) (tE : ℝ) :
    Transversal (activity d (fun h => h) (fun _ => 1)) Yc γ tE := by
  intro t _ _
  rw [activity_one, deriv_id'']
  exact one_ne_zero

lemma toy_not_least (d : ℕ) {tE : ℝ} (h : tE ≠ 1) :
    ¬ IsLeast {t : ℝ | t ∈ Icc 0 tE ∧
      activity d (fun h => h) (fun _ => 1) (-(t : ℂ)) = -1} tE := by
  intro h1
  have h2 := h1.1.2
  rw [activity_one, neg_inj] at h2
  exact h (by exact_mod_cast h2)

lemma tendsto_neg_route (x₀ : ℝ) :
    Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[<] x₀) (𝓝[≠] (-(x₀ : ℂ))) := by
  have h := tendsto_route (-1) x₀ (by norm_num)
  simpa using h

/-- A free energy that equals `c - (1 + a h)^(1/2)` near the end of the route `h = -t`, `a tE = 1`, is
singular there. -/
lemma toySingular {F : ℂ → ℂ} {a tE : ℝ} (c : ℂ) (ha : a * tE = 1)
    (hF : ∀ᶠ t : ℝ in 𝓝[<] tE, F (-(t : ℂ)) = c - csqrt (1 + a * (-(t : ℂ)))) :
    SingularAlong F (fun t => -(t : ℂ)) tE := by
  rintro ⟨G, hG, hev⟩
  have ha0 : (a : ℂ) ≠ 0 := by
    intro h
    rw [Complex.ofReal_eq_zero] at h
    rw [h, zero_mul] at ha
    exact zero_ne_one ha
  refine no_analytic_sqrt (G := fun h => c - G h) (r := fun h : ℂ => 1 + a * h) (x₀ := -(tE : ℂ))
    (analyticAt_const.sub hG) (Differentiable.analyticAt (by fun_prop) _) ?_ ?_ ?_
  · have : (a : ℂ) * tE = 1 := by exact_mod_cast ha
    linear_combination -this
  · rw [deriv_const_add, deriv_const_mul_field, deriv_id'', mul_one]; exact ha0
  · refine (tendsto_neg_route tE).frequently ((hev.and hF).mono fun t h => ?_).frequently
    rw [← h.1.self_of_nhds, h.2, sub_sub_cancel, csqrt_sq]

lemma toyRegular {a t : ℝ} (c : ℂ) (h : a * t < 1) :
    AnalyticAt ℂ (fun h : ℂ => c - csqrt (1 + a * h)) (-(t : ℂ)) := by
  have h1 : 1 + (a : ℂ) * (-(t : ℂ)) ∈ Complex.slitPlane := by
    have h2 : 1 + (a : ℂ) * (-(t : ℂ)) = ((1 - a * t : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.ofReal_mem_slitPlane]; linarith
  exact analyticAt_const.sub (AnalyticAt.comp (g := csqrt) (f := fun h : ℂ => 1 + a * h)
    (analyticAt_csqrt h1) (Differentiable.analyticAt (by fun_prop) _))

/-- **The singularity of the pressure at `Yc` is needed.** If `p = (1 + Y/2)^(1/2) - 1` is given on
the unit disc, `Y = -1` is a regular point, and the edge lies at `Y = -2`. -/
theorem singularPoint_needed (d : ℕ) : ∃ (p F z : ℂ → ℂ) (γ : ℝ → ℂ) (tE : ℝ),
    AnalyticOnNhd ℂ p (ball 0 1) ∧
    EdgePremises d p (ball 0 1) (-1) F (fun _ => 0) z (fun _ => 1) γ tE ∧
    ¬ IsLeast {t | t ∈ Icc 0 tE ∧ activity d z (fun _ => 1) (γ t) = -1} tE := by
  refine ⟨fun Y => csqrt (1 + ((1 / 2 : ℝ) : ℂ) * Y) - 1,
    fun h => 1 - csqrt (1 + ((1 / 2 : ℝ) : ℂ) * h), fun h => h, fun t => -(t : ℂ), 2, ?_,
    { toySetting_neg d two_pos with
      gas_law := ?_, stays := toyStays d 2, transversal := toyTransversal d _ _ _,
      regular_before := fun t ht => toyRegular 1 (by linarith [ht.2]),
      singular_at_edge := toySingular 1 (by norm_num) (Eventually.of_forall fun t => rfl) },
    toy_not_least d (by norm_num)⟩
  · intro Y hY
    have h1 : 1 + ((1 / 2 : ℝ) : ℂ) * Y ∈ Complex.slitPlane := by
      refine one_add_mem_slitPlane ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have := mem_ball_zero_iff.1 hY
      linarith [norm_nonneg Y]
    exact (AnalyticAt.comp (g := csqrt) (f := fun h : ℂ => 1 + ((1 / 2 : ℝ) : ℂ) * h)
      (analyticAt_csqrt h1) (Differentiable.analyticAt (by fun_prop) _)).sub analyticAt_const
  · intro t _ _
    refine Eventually.of_forall fun h => ?_
    simp [activity]

/-- **"No singularity precedes the edge" is needed.** The free energy is singular at `Y = -1` and,
after a jump to another branch, again at `Y = -2`. If the second singularity is called the edge, it
is not a solution of `Y = -1`. -/
theorem regularBefore_needed (d : ℕ) : ∃ (F z : ℂ → ℂ) (γ : ℝ → ℂ) (tE : ℝ),
    EdgeSetting d (ball 0 1) (fun _ => 0) z (fun _ => 1) γ tE ∧
    GasLaw d toyPressure (ball 0 1) F (fun _ => 0) z (fun _ => 1) γ tE ∧
    StaysInDomain (fun t => activity d z (fun _ => 1) (γ t)) (ball 0 1) (-1) tE ∧
    Transversal (activity d z fun _ => 1) (-1) γ tE ∧ SingularAlong F γ tE ∧
    ¬ IsLeast {t | t ∈ Icc 0 tE ∧ activity d z (fun _ => 1) (γ t) = -1} tE := by
  refine ⟨fun h => if -1 < h.re then -toyPressure h else 1 - csqrt (1 + ((1 / 2 : ℝ) : ℂ) * h),
    fun h => h, fun t => -(t : ℂ), 2, toySetting_neg d two_pos, ?_, toyStays d 2,
    toyTransversal d _ _ _, ?_, toy_not_least d (by norm_num)⟩
  · intro t ht hU
    have h1 := hU t ⟨ht.1, le_rfl⟩
    simp only [activity_one] at h1
    rw [mem_ball_neg ht.1] at h1
    have h2 : ∀ᶠ h : ℂ in 𝓝 (-(t : ℂ)), -1 < h.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simpa using h1))
    filter_upwards [h2] with h h3
    simp [activity, h3]
  · refine toySingular (a := 1 / 2) 1 (by norm_num) ?_
    filter_upwards [Ioo_mem_nhdsLT one_lt_two] with t ht
    rw [ite_eq_right]
    simp only [Complex.neg_re, Complex.ofReal_re, not_lt]
    linarith [ht.1]

/-- **The path of the activity must stay in the domain of the pressure.** The pressure
`p = (1 - Y²)^(1/2) - 1` is singular at `Y = -1` and at `Y = 1`. If the activity runs to `Y = 1`, the
edge is not a solution of `Y = -1`. -/
theorem staysInDomain_needed (d : ℕ) : ∃ (p F z : ℂ → ℂ) (γ : ℝ → ℂ) (tE : ℝ),
    AnalyticOnNhd ℂ p (ball 0 1) ∧ SingularPoint p (ball 0 1) (-1) ∧
    EdgeSetting d (ball 0 1) (fun _ => 0) z (fun _ => 1) γ tE ∧
    GasLaw d p (ball 0 1) F (fun _ => 0) z (fun _ => 1) γ tE ∧
    Transversal (activity d z fun _ => 1) (-1) γ tE ∧ RegularBefore F γ tE ∧
    SingularAlong F γ tE ∧
    ¬ IsLeast {t | t ∈ Icc 0 tE ∧ activity d z (fun _ => 1) (γ t) = -1} tE := by
  have hslit : ∀ Y : ℂ, ‖Y‖ < 1 → 1 - Y ^ 2 ∈ Complex.slitPlane := fun Y hY => by
    rw [sub_eq_add_neg]
    refine one_add_mem_slitPlane ?_
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hY two_ne_zero
  have hpa : AnalyticOnNhd ℂ (fun Y : ℂ => csqrt (1 - Y ^ 2) - 1) (ball 0 1) := fun Y hY =>
    (AnalyticAt.comp (g := csqrt) (f := fun h : ℂ => 1 - h ^ 2)
      (analyticAt_csqrt (hslit Y (mem_ball_zero_iff.1 hY)))
      (Differentiable.analyticAt (by fun_prop) _)).sub analyticAt_const
  have hder : ∀ x : ℂ, deriv (fun h : ℂ => 1 - h ^ 2) x = -(2 * x) := fun x => by
    rw [deriv_const_sub, deriv_pow_field]; simp
  refine ⟨fun Y => csqrt (1 - Y ^ 2) - 1, fun h => -(csqrt (1 - h ^ 2) - 1), fun h => h,
    fun t => (t : ℂ), 1, hpa, ?_, ?_, ?_, toyTransversal d _ _ _, ?_, ?_, ?_⟩
  · rintro ⟨q, hq, hf⟩
    refine no_analytic_sqrt (G := fun Y => q Y + 1) (r := fun Y => 1 - Y ^ 2) (x₀ := -1)
      (hq.add analyticAt_const) (Differentiable.analyticAt (by fun_prop) _) (by norm_num) ?_ ?_
    · rw [hder]; norm_num
    · have h2 : 𝓝[ball (0 : ℂ) 1] (-1) ≤ 𝓝[≠] (-1) := by
        refine nhdsWithin_mono _ fun y hy h => ?_
        rw [mem_singleton_iff] at h
        rw [h] at hy
        simp at hy
      refine (hf.filter_mono h2).mono fun y hy => ?_
      rw [← hy.self_of_nhds, sub_add_cancel, csqrt_sq]
  · exact toySetting d one_pos Complex.continuous_ofReal (fun _ _ => analyticAt_id) (by simp)
  · intro t _ _
    refine Eventually.of_forall fun h => ?_
    simp [activity]
  · intro t ht
    refine (hpa _ ?_).neg
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  · rintro ⟨G, hG, hev⟩
    have ht := tendsto_route 1 1 one_ne_zero
    simp only [Complex.ofReal_one, one_mul] at ht hG
    refine no_analytic_sqrt (G := fun h => 1 - G h) (r := fun h : ℂ => 1 - h ^ 2)
      (x₀ := 1) (analyticAt_const.sub hG) (Differentiable.analyticAt (by fun_prop) _)
      (by norm_num) ?_ ?_
    · rw [hder]; norm_num
    · refine ht.frequently (hev.mono fun t h => ?_).frequently
      rw [← h.self_of_nhds]
      beta_reduce
      rw [neg_sub, sub_sub_cancel, csqrt_sq]
  · intro h1
    have h2 := h1.1.2
    rw [activity_one] at h2
    norm_num at h2

/-- **The gas law is needed.** Without it the free energy may have a singularity that has nothing to
do with the droplets, here `F = -(1 + 2h)^(1/2)` with the edge at `Y = -1/2`. -/
theorem gasLaw_needed (d : ℕ) : ∃ (F z : ℂ → ℂ) (γ : ℝ → ℂ) (tE : ℝ),
    EdgeSetting d (ball 0 1) (fun _ => 0) z (fun _ => 1) γ tE ∧
    StaysInDomain (fun t => activity d z (fun _ => 1) (γ t)) (ball 0 1) (-1) tE ∧
    Transversal (activity d z fun _ => 1) (-1) γ tE ∧ RegularBefore F γ tE ∧
    SingularAlong F γ tE ∧
    ¬ IsLeast {t | t ∈ Icc 0 tE ∧ activity d z (fun _ => 1) (γ t) = -1} tE :=
  ⟨fun h => 0 - csqrt (1 + ((2 : ℝ) : ℂ) * h), fun h => h, fun t => -(t : ℂ), 1 / 2,
    toySetting_neg d (by norm_num), toyStays d _, toyTransversal d _ _ _,
    fun t ht => toyRegular 0 (by linarith [ht.2]),
    toySingular 0 (by norm_num) (Eventually.of_forall fun t => rfl), toy_not_least d (by norm_num)⟩

/-- **The singularity at the end point is needed.** Without it the end of the route, `Y = -1/2` here,
is an arbitrary point. -/
theorem singularAlong_needed (d : ℕ) : ∃ (F z : ℂ → ℂ) (γ : ℝ → ℂ) (tE : ℝ),
    EdgeSetting d (ball 0 1) (fun _ => 0) z (fun _ => 1) γ tE ∧
    GasLaw d toyPressure (ball 0 1) F (fun _ => 0) z (fun _ => 1) γ tE ∧
    StaysInDomain (fun t => activity d z (fun _ => 1) (γ t)) (ball 0 1) (-1) tE ∧
    Transversal (activity d z fun _ => 1) (-1) γ tE ∧ RegularBefore F γ tE ∧
    ¬ IsLeast {t | t ∈ Icc 0 tE ∧ activity d z (fun _ => 1) (γ t) = -1} tE := by
  refine ⟨fun h => -toyPressure h, fun h => h, fun t => -(t : ℂ), 1 / 2,
    toySetting_neg d (by norm_num), ?_, toyStays d _, toyTransversal d _ _ _, fun t ht => ?_,
    toy_not_least d (by norm_num)⟩
  · intro t _ _
    refine Eventually.of_forall fun h => ?_
    simp [activity]
  · refine (toyPressure_analytic _ ?_).neg
    rw [mem_ball_neg ht.1]
    linarith [ht.2]

section Instances

variable {d : ℕ}

/-! ## E. The premises are consistent -/

lemma Yc_cast (hd : 0 < d) : (-((|Yc d| : ℝ) : ℂ)) = (Yc d : ℂ) := by
  conv_rhs => rw [Yc_eq_neg_abs hd]
  push_cast; rfl

/-- **An instance with hard spheres in every dimension**: the activity itself is the field, `F₀ = 0`,
`D = 1`, `F = -p`, and the route runs along the negative axis from `0` to `Yc`. -/
theorem edgePremises_hardSpheres (hd : 0 < d) :
    EdgePremises d (pressure d) (ball 0 |Yc d|) (Yc d) (fun h => -pressure d h) (fun _ => 0)
      (fun h => h) (fun _ => 1) (fun t => -(t : ℂ)) |Yc d| := by
  have h := edgePremises_of_gas d (abs_Yc_pos hd) (pressure_analytic hd)
    (by rw [Yc_cast hd]; exact pressure_singular hd)
  rwa [Yc_cast hd] at h

/-- **All premises of `critical_point_of_droplets` can be met at once**, for every `d ≥ 2`. (In the example the critical radius is `1/2`, the barrier is `0` and the
fluctuation factor is the field.) -/
theorem premises_consistent (hd : 2 ≤ d) :
    ∃ (F F₀ R w a : ℂ → ℂ) (γ : ℝ → ℂ) (tE : ℝ),
      EdgeSetting d (ball 0 |Yc d|) F₀ (fun h => a h * Complex.exp (-w h)) (fun h => 2 * R h) γ tE ∧
      (∀ t ∈ Ico 0 tE,
        ‖activity d (fun h => a h * Complex.exp (-w h)) (fun h => 2 * R h) (γ t)‖ < |Yc d| →
        ∀ᶠ h in 𝓝 (γ t), ∃ T : TwoRoutes d (R h) (w h) (a h),
          T.HasFreeEnergyDifference (F₀ h - F h)) ∧
      StaysInDomain
        (fun t => activity d (fun h => a h * Complex.exp (-w h)) (fun h => 2 * R h) (γ t))
        (ball 0 |Yc d|) (Yc d) tE ∧
      Transversal (activity d (fun h => a h * Complex.exp (-w h)) (fun h => 2 * R h)) (Yc d) γ tE ∧
      RegularBefore F γ tE ∧ SingularAlong F γ tE := by
  have hd0 : 0 < d := by omega
  have H := edgePremises_hardSpheres hd0
  have hz : (fun h : ℂ => h * Complex.exp (-0)) = fun h => h := by funext h; simp
  have hD : (fun _ : ℂ => (2 : ℂ) * (1 / 2)) = fun _ => 1 := by funext h; norm_num
  refine ⟨fun h => -pressure d h, fun _ => 0, fun _ => 1 / 2, fun _ => 0, fun h => h,
    fun t => -(t : ℂ), |Yc d|, ?_, fun t _ ht => ?_, ?_, ?_, H.regular_before, H.singular_at_edge⟩
  · rw [hz, hD]; exact H.toEdgeSetting
  · have h1 : ∀ᶠ h in 𝓝 (-(t : ℂ)), ‖h‖ < |Yc d| := by
      refine continuous_norm.continuousAt.eventually (gt_mem_nhds ?_)
      rw [hz, hD] at ht
      simpa [activity] using ht
    filter_upwards [h1] with h hh
    have hsum : ∀ L : ℝ, HasSum (contribution d (1 / 2) 0 h L)
        (∑' k, contribution d (1 / 2) 0 h L k) := by
      intro L
      refine Summable.hasSum ?_
      have h2 := (hasSum_Xi (D := 2) (volume_box_ne_top d L)
        (h * Complex.exp (-0) * (1 / 2 : ℂ) ^ d)).summable
      exact h2.congr fun k => (contribution_eq hd (1 / 2) 0 h L k).symm
    refine ⟨⟨fun L => ∑' k, contribution d (1 / 2) 0 h L k, fun _ => 1, fun _ _ => one_ne_zero,
      fun L _ => by rw [div_one]; exact hsum L⟩, ?_⟩
    have h3 := free_energy_difference hd (R := 1 / 2) (w := 0) (a := h)
      (isPressure_pressure hd0) (fun s hs => by
        have h4 : (s : ℂ) * (h * Complex.exp (-0) * (2 * (1 / 2)) ^ d) = s * h := by norm_num
        rw [h4, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hh)
    have h5 : pressure d (h * Complex.exp (-0) * (2 * (1 / 2)) ^ d) / (2 * (1 / 2)) ^ d =
        0 - -pressure d h := by norm_num
    rw [h5] at h3
    exact h3
  · rw [hz, hD]; exact H.stays
  · rw [hz, hD]; exact H.transversal

end Instances

/-! ### Hard rods: the explicit case `d = 1`

For rods of unit length on a line everything is explicit: `p e^p = Y` (Tonks), that is
`p = W(Y)`, `Yc = -1/e`, `pc = -1`. This is derived here from the general definitions, as a check. -/

/-- The coordinate of a point of the line. -/
lemma measurePreserving_coord : MeasurePreserving (fun x : Space 1 => x 0) volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
  have h2 := volume_preserving_funUnique (Fin 1) ℝ
  exact h2.comp h1

lemma norm_space_one (x : Space 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

lemma mem_box_one {L : ℝ} {x : Space 1} : x ∈ box 1 L ↔ 0 ≤ x 0 ∧ x 0 < L :=
  ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

/-- A rod at `y`, to the right of all others, leaves the region `[0, y - 1)` to them. -/
lemma box_diff_closedBall {L' : ℝ} {y : Space 1} (hy : L' ≤ y 0) (hy1 : y 0 - 1 ≤ L') :
    box 1 L' \ closedBall y 1 = box 1 (y 0 - 1) := by
  ext x
  rw [Set.mem_sdiff, mem_closedBall, dist_eq_norm, norm_space_one, not_le, mem_box_one, mem_box_one,
    PiLp.sub_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [abs_of_neg (by linarith)] at h3
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, by linarith⟩, ?_⟩
    rw [abs_of_neg (by linarith)]
    linarith

lemma box_one_diff {L L' : ℝ} (hL' : 0 ≤ L') :
    box 1 L \ box 1 L' = (fun x : Space 1 => x 0) ⁻¹' Ico L' L := by
  ext x
  rw [Set.mem_sdiff, mem_box_one, mem_box_one, mem_preimage, mem_Ico, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨hL'.trans h1, h2⟩, fun _ => h1⟩

lemma box_one_mono {L L' : ℝ} (h : L' ≤ L) : box 1 L' ⊆ box 1 L := fun x hx => by
  rw [mem_box_one] at hx ⊢
  exact ⟨hx.1, hx.2.trans_le h⟩

/-- Partition function of the rods on `[0, L)` at a real activity `z`. -/
noncomputable def rods (z L : ℝ) : ℝ := ∑' k : ℕ, z ^ k / (k.factorial : ℝ) * confVol 1 (box 1 L) k

lemma summable_rods (z L : ℝ) :
    Summable fun k : ℕ => z ^ k / (k.factorial : ℝ) * confVol 1 (box 1 L) k := by
  refine Summable.of_norm ((summable_Xi (D := 1) (volume_box_ne_top 1 L) z).congr fun k => ?_)
  rw [norm_mul, norm_div, norm_pow, Real.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (confVol_nonneg _ _ _)]

lemma Xi_eq_rods (z L : ℝ) : Xi 1 (box 1 L) (z : ℂ) = ((rods z L : ℝ) : ℂ) := by
  rw [Xi, rods, Complex.ofReal_tsum]
  exact tsum_congr fun k => by push_cast; ring

lemma rods_of_nonpos (z : ℝ) {L : ℝ} (hL : L ≤ 0) : rods z L = 1 := by
  have h : box 1 L = ∅ := by
    ext x
    rw [mem_box_one, mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; linarith
  rw [rods, tsum_eq_single 0]
  · simp [confVol_zero]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [h]; simp [confVol_empty]

lemma confVol_box_mono {L L' : ℝ} (h : L' ≤ L) (k : ℕ) :
    confVol 1 (box 1 L') k ≤ confVol 1 (box 1 L) k :=
  measureReal_mono (conf_mono (box_one_mono h) k) (volume_conf_ne_top (volume_box_ne_top 1 L) k)

lemma rods_mono {z : ℝ} (hz : 0 ≤ z) {L L' : ℝ} (h : L' ≤ L) : rods z L' ≤ rods z L := by
  refine (summable_rods z L').tsum_le_tsum (fun k => ?_) (summable_rods z L)
  have := confVol_box_mono h k
  gcongr

/-- **The equation of the rods**: `Ξ(L) = Ξ(L') + z ∫_{L'}^{L} Ξ(s - 1) ds` for `L' ≤ L ≤ L' + 1`. -/
lemma rods_eq {z : ℝ} (hz : 0 ≤ z) {L L' : ℝ} (hL' : 0 ≤ L') (h : L' ≤ L) (h1 : L ≤ L' + 1) :
    rods z L = rods z L' + z * ∫ s in Ico L' L, rods z (s - 1) := by
  have hbox := measurableSet_box 1 L
  have hvbox := volume_box_ne_top 1 L
  have hbox' := measurableSet_box 1 L'
  set S := box 1 L \ box 1 L' with hS
  have hSm : MeasurableSet S := hbox.diff hbox'
  have hSe : S = (fun x : Space 1 => x 0) ⁻¹' Ico L' L := box_one_diff hL'
  have hSD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 := by
    intro x hx y hy
    rw [hSe, mem_preimage, mem_Ico] at hx hy
    rw [dist_eq_norm, norm_space_one, PiLp.sub_apply, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hdiff : box 1 L \ S = box 1 L' := by
    rw [hS, sdiff_sdiff_right_self, inter_eq_right]
    exact box_one_mono h
  have hinter : box 1 L ∩ S = S := inter_eq_right.2 sdiff_subset
  -- transport to the real line
  have hint : ∀ f : ℝ → ℝ, ∫ y in S, f (y 0) = ∫ s in Ico L' L, f s := by
    intro f
    rw [hSe]
    exact measurePreserving_coord.setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding
        ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ))) f _
  have hV : ∀ k, confVol 1 (box 1 L) (k + 1) = confVol 1 (box 1 L') (k + 1) +
      (k + 1) * ∫ s in Ico L' L, confVol 1 (box 1 (s - 1)) k := by
    intro k
    rw [confVol_block hbox hvbox hSm hSD k, hdiff, hinter, ← hint fun s => confVol 1 (box 1 (s - 1)) k]
    congr 2
    refine setIntegral_congr_fun hSm fun y hy => ?_
    rw [hSe, mem_preimage, mem_Ico] at hy
    rw [box_diff_closedBall hy.1 (by linarith [hy.2])]
  -- sum over the number of rods
  have hterm : ∀ k : ℕ, z ^ (k + 1) / ((k + 1).factorial : ℝ) * confVol 1 (box 1 L) (k + 1) =
      z ^ (k + 1) / ((k + 1).factorial : ℝ) * confVol 1 (box 1 L') (k + 1) +
        z * ∫ s in Ico L' L, z ^ k / (k.factorial : ℝ) * confVol 1 (box 1 (s - 1)) k := by
    intro k
    rw [hV k, integral_const_mul, Nat.factorial_succ]
    have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hmeas : ∀ k, AEStronglyMeasurable (fun s : ℝ => confVol 1 (box 1 (s - 1)) k) volume := fun k =>
    (Monotone.measurable fun a b hab => confVol_box_mono (by linarith) k).aestronglyMeasurable
  have hbound : ∀ k, ∀ s ∈ Ico L' L, ‖z ^ k / (k.factorial : ℝ) * confVol 1 (box 1 (s - 1)) k‖ ≤
      z ^ k / (k.factorial : ℝ) * confVol 1 (box 1 L) k := by
    intro k s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (confVol_nonneg _ _ _))]
    have := confVol_box_mono (show s - 1 ≤ L by linarith [hs.2]) k
    gcongr
  have hswap : ∑' k : ℕ, ∫ s in Ico L' L, z ^ k / (k.factorial : ℝ) * confVol 1 (box 1 (s - 1)) k =
      ∫ s in Ico L' L, rods z (s - 1) := by
    have hvI : volume (Ico L' L) ≠ ∞ := by simp [Real.volume_Ico]
    have hi : ∀ k : ℕ, IntegrableOn
        (fun s => z ^ k / (k.factorial : ℝ) * confVol 1 (box 1 (s - 1)) k) (Ico L' L) := fun k =>
      Measure.integrableOn_of_bounded hvI ((hmeas k).const_mul _)
        ((ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall (hbound k)))
    refine integral_tsum_of_summable_integral_norm hi ?_
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun s => norm_nonneg _) (fun k => ?_)
      ((summable_rods z L).mul_left (volume.real (Ico L' L)))
    calc ∫ s in Ico L' L, ‖z ^ k / (k.factorial : ℝ) * confVol 1 (box 1 (s - 1)) k‖ ≤
          ∫ _s in Ico L' L, z ^ k / (k.factorial : ℝ) * confVol 1 (box 1 L) k :=
          setIntegral_mono_on (hi k).norm (integrableOn_const hvI) measurableSet_Ico (hbound k)
      _ = volume.real (Ico L' L) * (z ^ k / (k.factorial : ℝ) * confVol 1 (box 1 L) k) := by simp
  have hs1 := (summable_rods z L)
  have hs2 := (summable_rods z L')
  have hs1' := (summable_nat_add_iff 1).2 hs1
  have hs2' := (summable_nat_add_iff 1).2 hs2
  have hs3 : Summable fun k : ℕ =>
      z * ∫ s in Ico L' L, z ^ k / (k.factorial : ℝ) * confVol 1 (box 1 (s - 1)) k := by
    refine (hs1'.sub hs2').congr fun k => ?_
    rw [hterm k, add_sub_cancel_left]
  rw [rods, hs1.tsum_eq_zero_add, rods, hs2.tsum_eq_zero_add]
  simp only [hterm]
  rw [hs2'.tsum_add hs3, tsum_mul_left, hswap]
  simp only [confVol_zero]
  ring

/-- **Exact exponential growth**: if `w e^w = z`, `w > 0`, then `e^(w L) ≤ Ξ(L) ≤ e^(w (L + 1))`. -/
lemma rods_bounds {z w : ℝ} (hw : 0 < w) (hwz : w * Real.exp w = z) (n : ℕ) :
    ∀ L : ℝ, -1 ≤ L → L ≤ n → Real.exp (w * L) ≤ rods z L ∧ rods z L ≤ Real.exp (w * (L + 1)) := by
  have hz : 0 ≤ z := by rw [← hwz]; positivity
  induction n with
  | zero =>
    intro L h1 h2
    have h2' : L ≤ 0 := by simpa using h2
    rw [rods_of_nonpos z h2']
    exact ⟨Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hw.le h2'),
      Real.one_le_exp (mul_nonneg hw.le (by linarith))⟩
  | succ n ih =>
    intro L h1 h2
    push_cast at h2
    rcases le_or_gt L n with h | h
    · exact ih L h1 h
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [rods_eq hz hn h.le h2]
    have hvI : volume (Ico (n : ℝ) L) ≠ ∞ := by simp [Real.volume_Ico]
    have hi1 : IntegrableOn (fun s : ℝ => rods z (s - 1)) (Ico (n : ℝ) L) :=
      ((Monotone.monotoneOn (fun a b hab => rods_mono hz (by linarith)) _ :
        MonotoneOn (fun s : ℝ => rods z (s - 1)) (Icc (n : ℝ) L)).integrableOn_isCompact
        isCompact_Icc).mono_set Ico_subset_Icc_self
    have hcont : ∀ c : ℝ, Continuous fun s : ℝ => Real.exp (w * (s - c)) := fun c => by fun_prop
    have hi2 : ∀ c : ℝ, IntegrableOn (fun s : ℝ => Real.exp (w * (s - c))) (Ico (n : ℝ) L) :=
      fun c => ((hcont c).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ico_subset_Icc_self
    -- the exponential function solves the same equation
    have hexp : ∀ c : ℝ, z * ∫ s in Ico (n : ℝ) L, Real.exp (w * (s - c)) =
        Real.exp (w * (L + 1 - c)) - Real.exp (w * (n + 1 - c)) := by
      intro c
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.le]
      have hd : ∀ s ∈ uIcc (n : ℝ) L, HasDerivAt (fun s => Real.exp (w * (s - c)) / w)
          (Real.exp (w * (s - c))) s := by
        intro s _
        have h3 := ((((hasDerivAt_id s).sub_const c).const_mul w).exp).div_const w
        refine h3.congr_deriv ?_
        simp only [id_eq, mul_one]
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hcont c).intervalIntegrable _ _),
        ← hwz]
      have e1 : Real.exp (w * (L + 1 - c)) = Real.exp w * Real.exp (w * (L - c)) := by
        rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (w * (n + 1 - c)) = Real.exp w * Real.exp (w * (n - c)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e1, e2]
      field_simp
    have hn1 := ih n (by linarith) le_rfl
    constructor
    · have h3 : ∫ s in Ico (n : ℝ) L, Real.exp (w * (s - 1)) ≤ ∫ s in Ico (n : ℝ) L, rods z (s - 1) :=
        setIntegral_mono_on (hi2 1) hi1 measurableSet_Ico fun s hs =>
          (ih (s - 1) (by linarith [hs.1]) (by linarith [hs.2])).1
      have h4 := mul_le_mul_of_nonneg_left h3 hz
      rw [hexp 1] at h4
      simp only [add_sub_cancel_right] at h4
      linarith [hn1.1]
    · have h3 : ∫ s in Ico (n : ℝ) L, rods z (s - 1) ≤ ∫ s in Ico (n : ℝ) L, Real.exp (w * (s - 0)) :=
        setIntegral_mono_on hi1 (hi2 0) measurableSet_Ico fun s hs => by
          have h5 := (ih (s - 1) (by linarith [hs.1]) (by linarith [hs.2])).2
          rw [sub_add_cancel] at h5
          rw [sub_zero]; exact h5
      have h4 := mul_le_mul_of_nonneg_left h3 hz
      rw [hexp 0] at h4
      simp only [sub_zero] at h4
      linarith [hn1.2]

/-- At a small positive activity the pressure of the rods is the root `w` of `w e^w = z`. -/
lemma pressure_one_of_pos {z w : ℝ} (hz : 0 < z) (hz1 : z < |Yc 1|) (hw : 0 < w)
    (hwz : w * Real.exp w = z) : pressure 1 (z : ℂ) = (w : ℂ) := by
  have hzn : ‖(z : ℂ)‖ < |Yc 1| := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
  refine tendsto_nhds_unique (tendsto_logXi_box one_pos hzn) ?_
  -- the logarithm is real
  have h1 : ∀ᶠ L : ℝ in atTop, logXi 1 (box 1 L) (z : ℂ) / (L : ℂ) ^ 1 =
      ((Real.log (rods z L) / L : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have him : (logXi 1 (box 1 L) (z : ℂ)).im = 0 := by
      have h := logXi_neg_real (d := 1) one_pos (L := L) (t := -z)
      rwa [Complex.ofReal_neg, neg_neg] at h
    have h2 : ((logXi 1 (box 1 L) (z : ℂ)).re : ℂ) = logXi 1 (box 1 L) (z : ℂ) :=
      Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])
    have h3 := exp_logXi_box one_pos hL hzn
    rw [← h2, Xi_eq_rods, ← Complex.ofReal_exp, Complex.ofReal_inj] at h3
    rw [← h2, ← h3, Real.log_exp, pow_one]
    push_cast; rfl
  refine Tendsto.congr' (h1.mono fun L hL => hL.symm) ?_
  refine (Complex.continuous_ofReal.tendsto w).comp ?_
  -- `w L ≤ ln Ξ ≤ w (L + 1)`
  have h2 : ∀ᶠ L : ℝ in atTop, w ≤ Real.log (rods z L) / L ∧
      Real.log (rods z L) / L ≤ w + w / L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    obtain ⟨n, hn⟩ := exists_nat_ge L
    obtain ⟨h3, h4⟩ := rods_bounds hw hwz n L (by linarith) hn
    have h5 : 0 < rods z L := (Real.exp_pos _).trans_le h3
    have h6 := (Real.le_log_iff_exp_le h5).2 h3
    have h7 := (Real.log_le_iff_le_exp h5).2 h4
    constructor
    · rwa [le_div_iff₀ hL]
    · rw [div_le_iff₀ hL]
      calc Real.log (rods z L) ≤ w * (L + 1) := h7
        _ = (w + w / L) * L := by field_simp
  have h3 : Tendsto (fun L : ℝ => w + w / L) atTop (𝓝 w) := by
    have := (tendsto_const_nhds (x := w)).add ((tendsto_const_nhds (x := w)).div_atTop tendsto_id)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (h2.mono fun L h => h.1) (h2.mono fun L h => h.2)

/-- **The equation of state of hard rods** (Tonks): `p e^p = Y` in the whole disc `|Y| < |Yc|`. -/
theorem rods_equation {Y : ℂ} (hY : ‖Y‖ < |Yc 1|) :
    pressure 1 Y * Complex.exp (pressure 1 Y) = Y := by
  have hR := abs_Yc_pos (d := 1) one_pos
  have hpa := pressure_analytic (d := 1) one_pos
  have hF : AnalyticOnNhd ℂ (fun Y => pressure 1 Y * Complex.exp (pressure 1 Y) - Y)
      (ball 0 |Yc 1|) := fun y hy => ((hpa y hy).mul (hpa y hy).cexp).sub analyticAt_id
  have hreal : ∀ t : ℝ, 0 < t → t < |Yc 1| →
      pressure 1 (t : ℂ) * Complex.exp (pressure 1 (t : ℂ)) - t = 0 := by
    intro t ht ht1
    obtain ⟨w, hw, hwt⟩ : ∃ w ∈ Icc 0 t, w * Real.exp w = t := by
      have hc : ContinuousOn (fun x : ℝ => x * Real.exp x) (Icc 0 t) := by fun_prop
      have h1 := intermediate_value_Icc ht.le hc
      have h2 : t ∈ Icc ((0 : ℝ) * Real.exp 0) (t * Real.exp t) := by
        rw [zero_mul]
        exact ⟨ht.le, le_mul_of_one_le_right ht.le (Real.one_le_exp ht.le)⟩
      obtain ⟨w, hw, h3⟩ := h1 h2
      exact ⟨w, hw, h3⟩
    have hw0 : 0 < w := by
      refine lt_of_le_of_ne hw.1 fun h => ?_
      rw [← h, zero_mul] at hwt
      exact ht.ne hwt
    rw [pressure_one_of_pos ht ht1 hw0 hwt, ← Complex.ofReal_exp, ← Complex.ofReal_mul, hwt, sub_self]
  set x₀ : ℝ := |Yc 1| / 2 with hx₀
  have hx₀0 : 0 < x₀ := by positivity
  have hx₀1 : x₀ < |Yc 1| := by rw [hx₀]; linarith
  have hx₀U : (x₀ : ℂ) ∈ ball (0 : ℂ) |Yc 1| := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx₀0]
  have hfreq : ∃ᶠ y in 𝓝[≠] (x₀ : ℂ), pressure 1 y * Complex.exp (pressure 1 y) - y = 0 := by
    have h1 := tendsto_route 1 x₀ one_ne_zero
    simp only [Complex.ofReal_one, one_mul] at h1
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsLT hx₀0] with t ht using hreal t ht.1 (ht.2.trans hx₀1)
  have h := hF.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
    hx₀U hfreq (mem_ball_zero_iff.2 hY)
  exact sub_eq_zero.1 h

/-- **Hard rods**: the critical activity is `-1/e` and the critical pressure is `-1`, and in the disc
`|Y| < 1/e` the pressure is the Lambert function, the solution of `p e^p = Y`. -/
theorem hard_rods : Yc 1 = -Real.exp (-1) ∧ pc 1 = -1 ∧
    ∀ Y : ℂ, ‖Y‖ < Real.exp (-1) → pressure 1 Y * Complex.exp (pressure 1 Y) = Y := by
  have hR := abs_Yc_pos (d := 1) one_pos
  have hlim := pressure_tendsto (d := 1) one_pos
  have hne : (𝓝[ball 0 |Yc 1|] (Yc 1 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_ball _ hR.ne', mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  -- the equation holds at the critical point
  have hc : (pc 1 : ℂ) * Complex.exp (pc 1) = (Yc 1 : ℂ) := by
    have h1 : Tendsto (fun Y => pressure 1 Y * Complex.exp (pressure 1 Y))
        (𝓝[ball 0 |Yc 1|] (Yc 1 : ℂ)) (𝓝 ((pc 1 : ℂ) * Complex.exp (pc 1))) :=
      hlim.mul ((Complex.continuous_exp.tendsto _).comp hlim)
    have h2 : Tendsto (fun Y : ℂ => Y) (𝓝[ball 0 |Yc 1|] (Yc 1 : ℂ)) (𝓝 (Yc 1 : ℂ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [self_mem_nhdsWithin] with Y hY using rods_equation (mem_ball_zero_iff.1 hY)
  -- if `pc ≠ -1`, the equation can be inverted near the critical point
  have hpc : pc 1 = -1 := by
    by_contra hcon
    set f : ℂ → ℂ := fun w => w * Complex.exp w with hf
    have hfa : AnalyticAt ℂ f (pc 1 : ℂ) := analyticAt_id.mul analyticAt_id.cexp
    have hfd : HasDerivAt f (1 * Complex.exp (pc 1) + pc 1 * Complex.exp (pc 1)) (pc 1 : ℂ) :=
      (hasDerivAt_id _).mul (Complex.hasDerivAt_exp _)
    have hf' : deriv f (pc 1 : ℂ) ≠ 0 := by
      rw [hfd.deriv, ← add_mul]
      refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
      intro h
      apply hcon
      have h1 : ((1 + pc 1 : ℝ) : ℂ) = 0 := by push_cast; exact h
      rw [Complex.ofReal_eq_zero] at h1
      linarith
    refine pressure_singular (d := 1) one_pos
      ⟨hfa.hasStrictDerivAt.localInverse _ _ _ hf', ?_, ?_⟩
    · have h1 := hfa.analyticAt_localInverse hf'
      have h2 : f (pc 1 : ℂ) = (Yc 1 : ℂ) := hc
      rwa [h2] at h1
    · have h1 := hfa.hasStrictDerivAt.eventually_left_inverse hf'
      have h2 : ∀ᶠ y in 𝓝[ball 0 |Yc 1|] (Yc 1 : ℂ), pressure 1 y =
          hfa.hasStrictDerivAt.localInverse f (deriv f (pc 1 : ℂ)) (pc 1 : ℂ) hf' y := by
        filter_upwards [hlim.eventually h1, self_mem_nhdsWithin] with y hy hyU
        have h3 : f (pressure 1 y) = y := rods_equation (mem_ball_zero_iff.1 hyU)
        rw [h3] at hy
        exact hy.symm
      have h3 := eventually_eventually_nhdsWithin.2 h2
      refine Eventually.frequently ?_
      filter_upwards [h3, self_mem_nhdsWithin] with y hy hyU
      rw [isOpen_ball.nhdsWithin_eq hyU] at hy
      exact hy
  have hYc : Yc 1 = -Real.exp (-1) := by
    rw [hpc] at hc
    have h1 : ((-1 * Real.exp (-1) : ℝ) : ℂ) = (Yc 1 : ℂ) := by
      rw [← hc]; push_cast; ring
    rw [Complex.ofReal_inj] at h1
    linarith
  refine ⟨hYc, hpc, fun Y hY => rods_equation ?_⟩
  rw [hYc, abs_neg, abs_of_pos (Real.exp_pos _)]
  exact hY

/-- **All premises of the theorem on the edge, with every quantity explicit**: hard rods, `d = 1`. The
field is the activity, the route runs from `0` to `-1/e`, and at the edge `F₀ - F = -1`. -/
theorem edgePremises_rods :
    EdgePremises 1 (pressure 1) (ball 0 (Real.exp (-1))) (-Real.exp (-1) : ℝ)
      (fun h => -pressure 1 h) (fun _ => 0) (fun h => h) (fun _ => 1) (fun t => -(t : ℂ))
      (Real.exp (-1)) ∧
    Tendsto (fun t : ℝ => 0 - -pressure 1 (-(t : ℂ))) (𝓝[<] Real.exp (-1)) (𝓝 (-1)) := by
  have H := edgePremises_hardSpheres (d := 1) one_pos
  have h1 : |Yc 1| = Real.exp (-1) := by
    rw [hard_rods.1, abs_neg, abs_of_pos (Real.exp_pos _)]
  have h2 := (critical_point_contact one_pos H).2
  rw [h1] at H h2
  rw [hard_rods.1] at H
  refine ⟨H, ?_⟩
  rw [hard_rods.2.1] at h2
  simpa using h2

end

end HardSpheres
