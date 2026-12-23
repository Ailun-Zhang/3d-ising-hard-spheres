import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option linter.unusedSectionVars false

/-!
# One contact distance for any number of droplets

Two droplets that come within a few correlation lengths of each other feel each other's walls. The weight of
the pair then falls from one to zero within a narrow window of distances around `D`, instead of jumping at
`D`, and on the paths of steepest descent it is complex in the window. To first order in the width of the
window **one length `d_c` takes the place of the diameter, the same for any number of droplets**. This file
proves it for the cluster integrals of every number of particles.

Let `W(r)` be the factor by which a pair at the distance `r` changes the weight, and let it differ from the
one of hard spheres of diameter `D` only for `|r - D| ≤ ε`. Let `b_n` be Mayer's cluster integral of `n`
particles, the coefficient of `z^n` in the pressure as a function of the activity `z`. Then

  `b_n[W] = d_c^(d (n-1)) b_n[spheres of unit diameter] + O(ε²)`,   `d_c^d = (1/v) ∫ (1 - W(|u|)) du`,

with the volume `v` of the unit ball. The integral is the volume that one particle denies to another; two
particles determine `d_c`. The pressure up to any finite order in `z` is therefore `p(Y) / d_c^d` with
`Y = z d_c^d` and the pressure `p` of hard spheres of unit diameter, up to a correction of second order in the
width of the window.

## What is assumed

`NearContact D ε W`: `W` is measurable and `|W| ≤ 1`; `W = 0` for `r < D - ε` and `W = 1` for `r > D + ε`.
Nothing is assumed about `W` in between. The space is `R^d`, `d ≥ 1`, or any other real normed space of finite
positive dimension with a translation-invariant volume. The constant in `O(ε²)` depends on `D`, on the space
and on the number of particles, but not on `W` and `ε`. Uniformity in the number of particles is not claimed.

## Main theorems

* `cluster_near_contact`, `one_contact_distance`: the relation above, for every number of particles.
* `cluster_two`: for two particles it is exact. `cluster_sharp`, `contactVolume_sharp`: for hard spheres of any
  diameter it is exact, with `d_c = D`.
* `gas_law_near_contact`: the pressure up to any finite order in the activity.

## The proof

1. The volume of the configurations in a bounded region with two different bonds at contact is `O(ε²)`
   (`exists_two_shells`). In a connected graph all particles stay in a bounded region.
2. Up to such configurations the product over the bonds of a graph is linear in the change of one bond
   (`expansion`).
3. With one bond at contact, the other bonds may be evaluated at the distance `D` of this pair: an error
   needs a second bond at contact. The integral over the length of the bond then factorizes from everything
   else (`radial_separation`, `one_bond`). So the first-order change of the contribution of a graph is
   `∫ (W - W_D) du` times a number that does not depend on `W`.
4. A change of the diameter of hard spheres is one of the admitted changes, and for it the result is known
   exactly by scaling. This determines the number (`coefficient_eq`).

## Dictionary

| here | meaning |
|---|---|
| `E` | the space, for instance `EuclideanSpace ℝ (Fin d)`; its dimension is `Module.finrank ℝ E` |
| `pos x i`, `bond e x` | position of particle `i` (particle `0` at the origin), distance of the pair `e` |
| `sharp D`, `NearContact D ε W` | pair factor of hard spheres of diameter `D`, pair factor close to it |
| `IsConnected G`, `graphIntegral E W G` | connected graph, its contribution `∫ ∏ (W - 1)` |
| `cluster E k W` | `b_{k+1}`: sum over the connected graphs with `k + 1` particles, divided by `(k+1)!` |
| `contactVolume E W` | `d_c^d = (1/v) ∫ (1 - W(|u|)) du` |
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace ContactDistance

/-! ## 1. Volumes -/

section Contact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- Positions of `k + 1` particles: particle `0` sits at the origin, the others at `x`. -/
def pos {k : ℕ} (x : Fin k → E) : Fin (k + 1) → E := Fin.cons 0 x

/-- Distance of the two particles of the bond `e`. -/
def bond {k : ℕ} (e : Fin (k + 1) × Fin (k + 1)) (x : Fin k → E) : ℝ := ‖pos x e.1 - pos x e.2‖

/-- Pair factor of hard spheres of diameter `D`. -/
noncomputable def sharp (D r : ℝ) : ℂ := if D < r then 1 else 0

/-- A pair factor `W` that differs from the one of hard spheres of diameter `D` only at distances in
the window `|r - D| ≤ ε`. -/
structure NearContact (D ε : ℝ) (W : ℝ → ℂ) : Prop where
  measurable : Measurable W
  norm_le : ∀ r, ‖W r‖ ≤ 1
  below : ∀ r, r < D - ε → W r = 0
  above : ∀ r, D + ε < r → W r = 1

lemma measurable_sharp (D : ℝ) : Measurable (sharp D) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma measurable_pos {k : ℕ} (i : Fin (k + 1)) : Measurable fun x : Fin k → E => pos x i := by
  refine Fin.cases ?_ (fun m => ?_) i
  · simp only [pos, Fin.cons_zero]; exact measurable_const
  · simp only [pos, Fin.cons_succ]; exact measurable_pi_apply m

lemma measurable_bond {k : ℕ} (e : Fin (k + 1) × Fin (k + 1)) :
    Measurable fun x : Fin k → E => bond e x :=
  ((measurable_pos e.1).sub (measurable_pos e.2)).norm

/-! ### Volumes -/

/-- A thin shell has a volume proportional to its width. -/
lemma exists_shell_bound {D : ℝ} (hD : 0 < D) : ∃ C : ℝ, 0 < C ∧ ∀ ε, 0 < ε → ε ≤ D → ε ≤ 1 →
    ∀ c : E, volume {v : E | |‖v - c‖ - D| ≤ ε} ≤ ENNReal.ofReal (C * ε) := by
  set n := Module.finrank ℝ E with hn
  have hn0 : 0 < n := Module.finrank_pos
  set v₁ := volume.real (ball (0 : E) 1) with hv₁
  have hv₁0 : 0 < v₁ := by
    rw [hv₁, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨2 * (n * (D + 1) ^ (n - 1)) * v₁, by positivity, fun ε hε hεD hε1 c => ?_⟩
  have h1 : {v : E | |‖v - c‖ - D| ≤ ε} ⊆ closedBall c (D + ε) \ ball c (D - ε) := by
    intro v hv
    rw [mem_ofPred_eq, abs_le] at hv
    rw [Set.mem_sdiff, mem_closedBall, mem_ball, dist_eq_norm, not_lt]
    constructor <;> linarith [hv.1, hv.2]
  refine (measure_mono h1).trans ?_
  have hsub : ball c (D - ε) ⊆ closedBall c (D + ε) :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_closedBall _ c (by linarith : 0 ≤ D + ε),
    Measure.addHaar_ball _ c (by linarith : 0 ≤ D - ε), ← hn]
  have h2 : volume (ball (0 : E) 1) = ENNReal.ofReal v₁ := by
    rw [hv₁, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _),
    ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg (by linarith) _) hv₁0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sub_mul]
  have h3 : (D + ε) ^ n - (D - ε) ^ n ≤ 2 * ε * (n * (D + 1) ^ (n - 1)) := by
    have h4 := (Commute.all (D + ε) (D - ε)).geom_sum₂_mul n
    rw [← h4]
    have h5 : D + ε - (D - ε) = 2 * ε := by ring
    rw [h5, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ i ∈ Finset.range n, (D + ε) ^ i * (D - ε) ^ (n - 1 - i) ≤
          ∑ i ∈ Finset.range n, (D + 1) ^ i * (D + 1) ^ (n - 1 - i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h6 : 0 ≤ D - ε := by linarith
          gcongr
          linarith
      _ = n * (D + 1) ^ (n - 1) := by
          rw [Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          rw [← pow_add]
          congr 1
          rw [Finset.mem_range] at hi
          omega
  calc ((D + ε) ^ n - (D - ε) ^ n) * v₁ ≤ 2 * ε * (n * (D + 1) ^ (n - 1)) * v₁ := by gcongr
    _ = 2 * (n * (D + 1) ^ (n - 1)) * v₁ * ε := by ring

/-- **Two contacts are of second order.** The volume of the configurations in a bounded region in
which two particles `p ≠ q` lie in thin shells. The centre of the shell of `p` does not depend on
the position of `p`, the one of `q` neither on `p` nor on `q`. -/
lemma volume_two_shells {k : ℕ} {D s ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ}
    (hs : ∀ c : E, volume {v : E | |‖v - c‖ - D| ≤ ε} ≤ ENNReal.ofReal s) (hs0 : 0 ≤ s)
    {p q : Fin k} (hpq : p ≠ q) {cp cq : (Fin k → E) → E} (hcp : Measurable cp)
    (hcq : Measurable cq) (hp : ∀ x v, cp (Function.update x p v) = cp x)
    (hq : ∀ x v, cq (Function.update x q v) = cq x)
    (hqp : ∀ x v, cq (Function.update x p v) = cq x) :
    volume {x : Fin k → E | (∀ i, ‖x i‖ ≤ ρ) ∧ |‖x p - cp x‖ - D| ≤ ε ∧ |‖x q - cq x‖ - D| ≤ ε} ≤
      ENNReal.ofReal ((s / volume.real (closedBall (0 : E) ρ)) ^ 2 *
        volume.real (closedBall (0 : E) ρ) ^ k) := by
  classical
  set Λ := closedBall (0 : E) ρ with hΛ
  set V := volume.real Λ with hV
  have hV0 : 0 < V := by
    rw [hV, measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos _ _ hρ).ne' measure_closedBall_lt_top.ne
  have hVe : volume Λ = ENNReal.ofReal V := by
    rw [hV, measureReal_def, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  let μ : Fin k → Measure E := fun _ => volume.restrict Λ
  have hμ : ∀ i, μ i univ = ENNReal.ofReal V := fun i => by
    simp only [μ, Measure.restrict_apply_univ, hVe]
  set Tq : Set (Fin k → E) := {x | |‖x q - cq x‖ - D| ≤ ε} with hTq
  set Tp : Set (Fin k → E) := {x | |‖x p - cp x‖ - D| ≤ ε} with hTp
  have hTqm : MeasurableSet Tq := measurableSet_le
    ((((measurable_pi_apply q).sub hcq).norm.sub_const D).abs) measurable_const
  have hTpm : MeasurableSet Tp := measurableSet_le
    ((((measurable_pi_apply p).sub hcp).norm.sub_const D).abs) measurable_const
  -- the region in terms of the restricted product measure
  have h1 : volume {x : Fin k → E | (∀ i, ‖x i‖ ≤ ρ) ∧ |‖x p - cp x‖ - D| ≤ ε ∧
      |‖x q - cq x‖ - D| ≤ ε} = Measure.pi μ (Tp ∩ Tq) := by
    rw [← Measure.restrict_pi_pi, Measure.restrict_apply (hTpm.inter hTqm), volume_pi]
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, hTp, hTq, Set.mem_pi, mem_univ, true_implies, hΛ,
      mem_closedBall_zero_iff]
    tauto
  have hratio : ENNReal.ofReal s = ENNReal.ofReal (s / V) * ENNReal.ofReal V := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hV0.ne']
  -- integrate over the position of `p`
  have h2 : Measure.pi μ (Tp ∩ Tq) ≤ ENNReal.ofReal (s / V) * Measure.pi μ Tq := by
    rw [← lintegral_indicator_one (hTpm.inter hTqm), ← lintegral_indicator_one hTqm,
      ← lintegral_const_mul _ (measurable_one.indicator hTqm)]
    refine lintegral_le_of_lmarginal_le {p} (measurable_one.indicator (hTpm.inter hTqm))
      ((measurable_one.indicator hTqm).const_mul _) ?_
    rw [lmarginal_singleton, lmarginal_singleton]
    intro x
    beta_reduce
    have h3 : ∀ v, (Tq.indicator 1 (Function.update x p v) : ℝ≥0∞) = Tq.indicator 1 x := by
      intro v
      have : Function.update x p v ∈ Tq ↔ x ∈ Tq := by
        simp only [hTq, mem_ofPred_eq, hqp, Function.update_of_ne hpq.symm]
      by_cases hx : x ∈ Tq
      · rw [indicator_of_mem hx, indicator_of_mem (this.2 hx)]; rfl
      · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (this.1 h)]
    simp only [h3]
    rw [lintegral_const, hμ p]
    by_cases hx : x ∈ Tq
    · rw [indicator_of_mem hx]
      calc ∫⁻ v, (Tp ∩ Tq).indicator 1 (Function.update x p v) ∂μ p ≤
            ∫⁻ v, {v : E | |‖v - cp x‖ - D| ≤ ε}.indicator 1 v ∂μ p := by
            refine lintegral_mono fun v => ?_
            by_cases hv : Function.update x p v ∈ Tp ∩ Tq
            · have h4 : v ∈ {v : E | |‖v - cp x‖ - D| ≤ ε} := by
                have := hv.1
                simpa only [hTp, mem_ofPred_eq, hp, Function.update_self] using this
              rw [indicator_of_mem hv, indicator_of_mem h4]; rfl
            · rw [indicator_of_notMem hv]; exact zero_le
        _ ≤ ∫⁻ v, {v : E | |‖v - cp x‖ - D| ≤ ε}.indicator 1 v :=
            lintegral_mono' Measure.restrict_le_self le_rfl
        _ = volume {v : E | |‖v - cp x‖ - D| ≤ ε} := lintegral_indicator_one
            (measurableSet_le (((measurable_id.sub_const _).norm.sub_const D).abs) measurable_const)
        _ ≤ ENNReal.ofReal s := hs _
        _ = _ := by rw [hratio]; simp
    · refine le_trans (le_of_eq ?_) zero_le
      rw [lintegral_eq_zero_iff']
      · refine Eventually.of_forall fun v => ?_
        refine indicator_of_notMem (fun hv => hx ?_) _
        have := hv.2
        simpa only [hTq, mem_ofPred_eq, hqp, Function.update_of_ne hpq.symm] using this
      · exact ((measurable_one.indicator (hTpm.inter hTqm)).comp
          (measurable_update x (a := p))).aemeasurable
  -- integrate over the position of `q`
  have h3 : Measure.pi μ Tq ≤ ENNReal.ofReal (s / V) * Measure.pi μ univ := by
    rw [← lintegral_indicator_one hTqm, ← lintegral_one, ← lintegral_const_mul _ measurable_const]
    refine lintegral_le_of_lmarginal_le {q} (measurable_one.indicator hTqm) (by fun_prop) ?_
    rw [lmarginal_singleton, lmarginal_singleton]
    intro x
    beta_reduce
    rw [lintegral_const, hμ q, mul_one, ← hratio]
    calc ∫⁻ v, Tq.indicator 1 (Function.update x q v) ∂μ q ≤
          ∫⁻ v, {v : E | |‖v - cq x‖ - D| ≤ ε}.indicator 1 v ∂μ q := by
          refine lintegral_mono fun v => ?_
          by_cases hv : Function.update x q v ∈ Tq
          · have h4 : v ∈ {v : E | |‖v - cq x‖ - D| ≤ ε} := by
              simpa only [hTq, mem_ofPred_eq, hq, Function.update_self] using hv
            rw [indicator_of_mem hv, indicator_of_mem h4]; rfl
          · rw [indicator_of_notMem hv]; exact zero_le
      _ ≤ ∫⁻ v, {v : E | |‖v - cq x‖ - D| ≤ ε}.indicator 1 v :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = volume {v : E | |‖v - cq x‖ - D| ≤ ε} := lintegral_indicator_one
          (measurableSet_le (((measurable_id.sub_const _).norm.sub_const D).abs) measurable_const)
      _ ≤ ENNReal.ofReal s := hs _
  have h4 : Measure.pi μ univ = ENNReal.ofReal (V ^ k) := by
    rw [Measure.pi_univ]
    simp only [hμ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow hV0.le]
  rw [h1]
  calc Measure.pi μ (Tp ∩ Tq) ≤ ENNReal.ofReal (s / V) * (ENNReal.ofReal (s / V) *
        ENNReal.ofReal (V ^ k)) := by
        refine h2.trans ?_
        rw [← h4]; gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- **Radial and angular integration separate**: if `G` is constant on the rays from the origin, the
integral of `h(|u|) G(u)` is `∫ h(|u|) du` times the average of `G` over the directions. -/
lemma integral_radial_mul (h : ℝ → ℂ) {G : E → ℂ} (hG : ∀ (c : ℝ) (u : E), 0 < c → G (c • u) = G u) :
    ∫ u : E, h ‖u‖ * G u = (∫ u : E, h ‖u‖) *
      ((((volume : Measure E).toSphere.real univ : ℝ) : ℂ)⁻¹ *
        ∫ ω : sphere (0 : E) 1, G ω ∂(volume : Measure E).toSphere) := by
  have key : ∀ F : E → ℂ, ∫ u, F u = ∫ q : sphere (0 : E) 1 × Ioi (0 : ℝ),
      F (((homeomorphUnitSphereProd E).symm q : ({0}ᶜ : Set E)) : E)
        ∂(volume : Measure E).toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1)) := by
    intro F
    have h1 := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integral_comp
      (Homeomorph.measurableEmbedding _)
      (fun q => F (((homeomorphUnitSphereProd E).symm q : ({0}ᶜ : Set E)) : E))
    rw [← h1]
    simp only [Homeomorph.symm_apply_apply]
    rw [integral_subtype_comap (measurableSet_singleton _).compl fun x => F x,
      restrict_compl_singleton]
  have hsymm : ∀ q : sphere (0 : E) 1 × Ioi (0 : ℝ),
      (((homeomorphUnitSphereProd E).symm q : ({0}ᶜ : Set E)) : E) = (q.2 : ℝ) • (q.1 : E) := by
    intro q; simp [homeomorphUnitSphereProd]
  have hnorm : ∀ q : sphere (0 : E) 1 × Ioi (0 : ℝ), ‖(q.2 : ℝ) • (q.1 : E)‖ = q.2 := by
    intro q
    have h2 : (0 : ℝ) < q.2 := q.2.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2]; simp
  have hσ : (((volume : Measure E).toSphere.real univ : ℝ) : ℂ) ≠ 0 := by
    rw [Measure.toSphere_real_apply_univ]
    have h3 : 0 < volume.real (ball (0 : E) 1) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    have h4 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
    exact_mod_cast (mul_pos h4 h3).ne'
  rw [key, key fun u => h ‖u‖]
  simp only [hsymm, hnorm]
  have h5 : ∀ q : sphere (0 : E) 1 × Ioi (0 : ℝ), h q.2 * G ((q.2 : ℝ) • (q.1 : E)) =
      G q.1 * h q.2 := fun q => by rw [hG _ _ q.2.2, mul_comm]
  simp only [h5]
  rw [integral_prod_mul (fun ω : sphere (0 : E) 1 => G ω) (fun r : Ioi (0 : ℝ) => h r),
    integral_fun_snd (fun r : Ioi (0 : ℝ) => h r), Complex.real_smul]
  field_simp

end Contact

/-! ## 2. Graphs -/

section Graphs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- The pairs of the particles `0, …, k`. -/
def pairs (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter fun e => e.1 < e.2

lemma mem_pairs {k : ℕ} {e : Fin (k + 1) × Fin (k + 1)} : e ∈ pairs k ↔ e.1 < e.2 := by simp [pairs]

/-- The graph with the set `G` of bonds is **connected**: every particle can be reached from particle `0`. -/
def IsConnected {k : ℕ} (G : Finset (Fin (k + 1) × Fin (k + 1))) : Prop :=
  ∀ i, Relation.ReflTransGen (fun a b => (a, b) ∈ G ∨ (b, a) ∈ G) 0 i

lemma pos_update {k : ℕ} (x : Fin k → E) {p : Fin k} (v : E) {a : Fin (k + 1)} (ha : a ≠ p.succ) :
    pos (Function.update x p v) a = pos x a := by
  induction a using Fin.cases with
  | zero => rfl
  | succ m =>
    have hm : m ≠ p := fun h => ha (by rw [h])
    simp only [pos, Fin.cons_succ]
    exact Function.update_of_ne hm _ _

lemma pos_succ {k : ℕ} (x : Fin k → E) (m : Fin k) : pos x m.succ = x m := by simp [pos]

/-- In a connected graph short bonds keep all particles close to the origin. -/
lemma IsConnected.bound {k : ℕ} {G : Finset (Fin (k + 1) × Fin (k + 1))} (hG : IsConnected G) :
    ∃ m : ℕ, ∀ (x : Fin k → E) (L : ℝ), 0 ≤ L → (∀ e ∈ G, bond e x ≤ L) → ∀ i, ‖x i‖ ≤ m * L := by
  have h1 : ∀ i, ∃ m : ℕ, ∀ (x : Fin k → E) (L : ℝ), 0 ≤ L → (∀ e ∈ G, bond e x ≤ L) →
      ‖pos x i‖ ≤ m * L := by
    intro i
    induction hG i with
    | refl => exact ⟨0, fun x L _ _ => by simp [pos]⟩
    | @tail b c _ hbc ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + 1, fun x L hL h => ?_⟩
      have h2 : ‖pos x c - pos x b‖ ≤ L := by
        rcases hbc with h3 | h3
        · have := h _ h3; rw [bond, norm_sub_rev] at this; exact this
        · exact h _ h3
      calc ‖pos x c‖ = ‖(pos x c - pos x b) + pos x b‖ := by rw [sub_add_cancel]
        _ ≤ L + m * L := (norm_add_le _ _).trans (add_le_add h2 (hm x L hL h))
        _ = ((m + 1 : ℕ) : ℝ) * L := by push_cast; ring
  choose m hm using h1
  refine ⟨∑ i, m i, fun x L hL h i => ?_⟩
  have h2 := hm i.succ x L hL h
  rw [pos_succ] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ hL)
  exact_mod_cast Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.succ)

/-- Configurations in the region `|x_i| ≤ ρ` in which the bonds `e` and `e'` are both at contact. -/
def twoShells {k : ℕ} (ρ D ε : ℝ) (e e' : Fin (k + 1) × Fin (k + 1)) : Set (Fin k → E) :=
  {x | (∀ i, ‖x i‖ ≤ ρ) ∧ |bond e x - D| ≤ ε ∧ |bond e' x - D| ≤ ε}

lemma measurableSet_twoShells {k : ℕ} (ρ D ε : ℝ) (e e' : Fin (k + 1) × Fin (k + 1)) :
    MeasurableSet (twoShells (E := E) ρ D ε e e') := by
  have h1 : MeasurableSet {x : Fin k → E | ∀ i, ‖x i‖ ≤ ρ} := by
    have : {x : Fin k → E | ∀ i, ‖x i‖ ≤ ρ} = ⋂ i, {x | ‖x i‖ ≤ ρ} := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const
  exact h1.inter ((measurableSet_le ((measurable_bond e).sub_const D).abs measurable_const).inter
    (measurableSet_le ((measurable_bond e').sub_const D).abs measurable_const))

/-- **Two contacts are of second order**: the volume of the configurations in a bounded region with two
different bonds at contact is at most `C ε²`. -/
lemma exists_two_shells (k : ℕ) {D ρ : ℝ} (hD : 0 < D) (hρ : 0 < ρ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε, 0 < ε → ε ≤ D → ε ≤ 1 → ∀ e ∈ pairs k, ∀ e' ∈ pairs k, e ≠ e' →
      volume.real (twoShells (E := E) ρ D ε e e') ≤ C * ε ^ 2 := by
  obtain ⟨C₁, hC₁, hshell⟩ := exists_shell_bound (E := E) hD
  set V := volume.real (closedBall (0 : E) ρ) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨(C₁ / V) ^ 2 * V ^ k, by positivity, fun ε hε hεD hε1 => ?_⟩
  -- particle `p` belongs to the first bond only, particle `q ≠ p` to the second
  have aux : ∀ (e e' : Fin (k + 1) × Fin (k + 1)) (p q : Fin k) (a b : Fin (k + 1)), p ≠ q →
      a ≠ p.succ → b ≠ q.succ → b ≠ p.succ → (∀ x : Fin k → E, bond e x = ‖x p - pos x a‖) →
      (∀ x : Fin k → E, bond e' x = ‖x q - pos x b‖) →
      volume.real (twoShells (E := E) ρ D ε e e') ≤ (C₁ / V) ^ 2 * V ^ k * ε ^ 2 := by
    intro e e' p q a b hpq ha hb hb' he he'
    have h1 := volume_two_shells (E := E) (k := k) (D := D) (s := C₁ * ε) hρ (hshell ε hε hεD hε1)
      (by positivity) hpq (cp := fun x => pos x a) (cq := fun x => pos x b) (measurable_pos a)
      (measurable_pos b) (fun x v => pos_update x v ha) (fun x v => pos_update x v hb)
      (fun x v => pos_update x v hb')
    have h2 : twoShells (E := E) ρ D ε e e' = {x : Fin k → E | (∀ i, ‖x i‖ ≤ ρ) ∧
        |‖x p - pos x a‖ - D| ≤ ε ∧ |‖x q - pos x b‖ - D| ≤ ε} := by
      ext x; simp only [twoShells, mem_ofPred_eq, he, he']
    rw [h2, measureReal_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans (le_of_eq ?_)
    rw [ENNReal.toReal_ofReal (by positivity), ← hV]
    ring
  -- half of the cases
  have half : ∀ e ∈ pairs k, ∀ e' ∈ pairs k,
      (e'.2 < e.2 ∨ (e.2 = e'.2 ∧ e.1 ≠ e'.1 ∧ e.1 ≠ 0)) →
      volume.real (twoShells (E := E) ρ D ε e e') ≤ (C₁ / V) ^ 2 * V ^ k * ε ^ 2 := by
    intro e he e' he' hcase
    have h1 := mem_pairs.1 he
    have h2 := mem_pairs.1 he'
    obtain ⟨q, hq⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h2)
    have e'bond : ∀ x : Fin k → E, bond e' x = ‖x q - pos x e'.1‖ := fun x => by
      rw [bond, norm_sub_rev, ← hq, pos_succ]
    rcases hcase with h3 | ⟨h3, h4, h5⟩
    · obtain ⟨p, hp⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h1)
      refine aux e e' p q e.1 e'.1 (fun h => ?_) (hp ▸ h1.ne) (hq ▸ h2.ne) (hp ▸ (h2.trans h3).ne)
        (fun x => ?_) e'bond
      · rw [← hp, ← hq, h] at h3; exact lt_irrefl _ h3
      · rw [bond, norm_sub_rev, ← hp, pos_succ]
    · obtain ⟨p, hp⟩ := Fin.exists_succ_eq.2 h5
      refine aux e e' p q e.2 e'.1 (fun h => ?_) (hp ▸ h1.ne') (hq ▸ h2.ne) (hp ▸ h4.symm)
        (fun x => ?_) e'bond
      · rw [h, hq, ← h3] at hp; exact h1.ne hp.symm
      · rw [bond, ← hp, pos_succ]
  intro e he e' he' hne
  have hsymm : twoShells (E := E) ρ D ε e e' = twoShells ρ D ε e' e := by
    ext x; simp only [twoShells, mem_ofPred_eq]; tauto
  rcases lt_trichotomy e.2 e'.2 with h | h | h
  · rw [hsymm]; exact half e' he' e he (Or.inl h)
  · have h1 : e.1 ≠ e'.1 := fun h2 => hne (Prod.ext h2 h)
    by_cases h2 : e.1 = 0
    · rw [hsymm]; exact half e' he' e he (Or.inr ⟨h.symm, h1.symm, fun h3 => h1 (h2.trans h3.symm)⟩)
    · exact half e he e' he' (Or.inr ⟨h, h1, h2⟩)
  · exact half e he e' he' (Or.inl h)

/-- A bounded measurable function that vanishes outside a bounded region is integrable. -/
lemma integrable_of_region {k : ℕ} {F : (Fin k → E) → ℂ} (hF : Measurable F) {B ρ : ℝ} (hρ : 0 ≤ ρ)
    (hB : ∀ x, ‖F x‖ ≤ B) (hs : ∀ x, ¬ (∀ i, ‖x i‖ ≤ ρ) → F x = 0) : Integrable F := by
  have h1 : IntegrableOn F (closedBall 0 ρ) :=
    Measure.integrableOn_of_bounded (M := B) measure_closedBall_lt_top.ne hF.aestronglyMeasurable
      (Eventually.of_forall hB)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hρ]
  by_contra h2
  exact hx (hs x h2)

/-- A function that is not zero only if two bonds are at contact has an integral of second order. -/
lemma norm_integral_le_two_shells {k : ℕ} {F : (Fin k → E) → ℂ} {ρ D ε M C : ℝ} (hM : 0 ≤ M)
    (S : Finset ((Fin (k + 1) × Fin (k + 1)) × (Fin (k + 1) × Fin (k + 1))))
    (hS : ∀ p ∈ S, volume.real (twoShells (E := E) ρ D ε p.1 p.2) ≤ C * ε ^ 2)
    (hF : ∀ x, ‖F x‖ ≤ M * ∑ p ∈ S, (twoShells (E := E) ρ D ε p.1 p.2).indicator (fun _ => (1 : ℝ)) x) :
    ‖∫ x, F x‖ ≤ M * (S.card * C) * ε ^ 2 := by
  have hfin : ∀ p : (Fin (k + 1) × Fin (k + 1)) × (Fin (k + 1) × Fin (k + 1)),
      volume (twoShells (E := E) ρ D ε p.1 p.2) ≠ ∞ := fun p => by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Fin k → E)) (r := max ρ 0)).ne
      (measure_mono fun x hx => ?_)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    exact fun i => (hx.1 i).trans (le_max_left _ _)
  have hint : ∀ p ∈ S, Integrable
      ((twoShells (E := E) ρ D ε p.1 p.2).indicator fun _ => (1 : ℝ)) := fun p _ =>
    (integrable_indicator_iff (measurableSet_twoShells ρ D ε p.1 p.2)).2
      (integrableOn_const (hfin p))
  have h1 : Integrable fun x => M * ∑ p ∈ S,
      (twoShells (E := E) ρ D ε p.1 p.2).indicator (fun _ => (1 : ℝ)) x :=
    (integrable_finsetSum S hint).const_mul M
  refine (norm_integral_le_of_norm_le h1 (Eventually.of_forall hF)).trans ?_
  rw [integral_const_mul, integral_finsetSum S hint, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM
  calc ∑ p ∈ S, ∫ x, (twoShells (E := E) ρ D ε p.1 p.2).indicator (fun _ => (1 : ℝ)) x
      ≤ ∑ p ∈ S, C * ε ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have h2 : ∫ x, (twoShells (E := E) ρ D ε p.1 p.2).indicator (fun _ => (1 : ℝ)) x =
            volume.real (twoShells (E := E) ρ D ε p.1 p.2) := by
          rw [integral_indicator (measurableSet_twoShells ρ D ε p.1 p.2)]
          simp [measureReal_def]
        rw [h2]; exact hS p hp
    _ = S.card * C * ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Expansion to first order -/

lemma norm_sharp_le (D r : ℝ) : ‖sharp D r‖ ≤ 1 := by
  rw [sharp]; split_ifs <;> simp

lemma norm_sharp_sub_le (D r : ℝ) : ‖sharp D r - 1‖ ≤ 1 := by
  rw [sharp]; split_ifs <;> simp

lemma indicator_one_nonneg {α : Type*} (s : Set α) (x : α) : 0 ≤ s.indicator (fun _ => (1 : ℝ)) x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

/-- The pairs of different bonds of `G`. -/
def twoOf {k : ℕ} (G : Finset (Fin (k + 1) × Fin (k + 1))) :
    Finset ((Fin (k + 1) × Fin (k + 1)) × (Fin (k + 1) × Fin (k + 1))) :=
  (G ×ˢ G).filter fun p => p.1 ≠ p.2

variable {k : ℕ} {G : Finset (Fin (k + 1) × Fin (k + 1))} {D ε ρ : ℝ} {W : ℝ → ℂ}

lemma one_le_sum_twoOf {e e' : Fin (k + 1) × Fin (k + 1)} (he : e ∈ G) (he' : e' ∈ G) (hne : e ≠ e')
    {x : Fin k → E} (hx : x ∈ twoShells ρ D ε e e') :
    1 ≤ ∑ p ∈ twoOf G, (twoShells (E := E) ρ D ε p.1 p.2).indicator (fun _ => (1 : ℝ)) x := by
  have h1 : (e, e') ∈ twoOf G := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨he, he'⟩, hne⟩
  have h2 := Finset.single_le_sum (s := twoOf G)
    (f := fun p => (twoShells (E := E) ρ D ε p.1 p.2).indicator (fun _ => (1 : ℝ)) x)
    (fun p _ => indicator_one_nonneg _ x) h1
  refine le_trans (le_of_eq ?_) h2
  show (1 : ℝ) = (twoShells (E := E) ρ D ε e e').indicator (fun _ => (1 : ℝ)) x
  rw [indicator_of_mem hx]

lemma sum_twoOf_nonneg (x : Fin k → E) :
    0 ≤ ∑ p ∈ twoOf G, (twoShells (E := E) ρ D ε p.1 p.2).indicator (fun _ => (1 : ℝ)) x :=
  Finset.sum_nonneg fun _ _ => indicator_one_nonneg _ x

/-- **Expansion of the product of the bonds.** Up to configurations with two bonds at contact the product
over the graph is the one of hard spheres plus the sum over one changed bond. -/
lemma expansion (hW : NearContact D ε W) (hε : 0 ≤ ε)
    (hρ : ∀ x : Fin k → E, (∀ e ∈ G, bond e x ≤ D + ε) → ∀ i, ‖x i‖ ≤ ρ) (x : Fin k → E) :
    ‖∏ e ∈ G, (W (bond e x) - 1) - ∏ e ∈ G, (sharp D (bond e x) - 1) -
      ∑ e ∈ G, (W (bond e x) - sharp D (bond e x)) * ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1)‖ ≤
      (2 ^ G.card + 1 + G.card * 2) *
        ∑ p ∈ twoOf G, (twoShells (E := E) ρ D ε p.1 p.2).indicator (fun _ => (1 : ℝ)) x := by
  classical
  -- away from contact the two pair factors agree
  have hout : ∀ r, ¬ |r - D| ≤ ε → W r = sharp D r := by
    intro r hr
    rw [abs_le, not_and_or, not_le, not_le] at hr
    rcases hr with h | h
    · rw [hW.below r (by linarith), sharp, ite_eq_right (by linarith)]
    · rw [hW.above r (by linarith), sharp, ite_eq_left (by linarith)]
  by_cases hlong : ∃ e ∈ G, D + ε < bond e x
  · -- a long bond: all terms vanish
    obtain ⟨e₀, he₀, h1⟩ := hlong
    have h2 : W (bond e₀ x) - 1 = 0 := by rw [hW.above _ h1, sub_self]
    have h3 : sharp D (bond e₀ x) - 1 = 0 := by
      rw [sharp, ite_eq_left (by linarith), sub_self]
    have h4 : ∑ e ∈ G, (W (bond e x) - sharp D (bond e x)) *
        ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases h5 : e = e₀
      · rw [h5, hout _ (by rw [abs_le]; intro h6; linarith [h6.2]), sub_self, zero_mul]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun h6 => h5 h6.symm, he₀⟩) h3, mul_zero]
    rw [Finset.prod_eq_zero he₀ h2, Finset.prod_eq_zero he₀ h3, h4, sub_zero, sub_zero, norm_zero]
    exact mul_nonneg (by positivity) (sum_twoOf_nonneg x)
  · push Not at hlong
    have hx := hρ x hlong
    by_cases htwo : ∃ e ∈ G, ∃ e' ∈ G, e ≠ e' ∧ |bond e x - D| ≤ ε ∧ |bond e' x - D| ≤ ε
    · -- two bonds at contact
      obtain ⟨e, he, e', he', hne, h1, h2⟩ := htwo
      have h3 := one_le_sum_twoOf (E := E) (ρ := ρ) (D := D) (ε := ε) he he' hne (x := x) ⟨hx, h1, h2⟩
      have h4 : ‖∏ e ∈ G, (W (bond e x) - 1)‖ ≤ 2 ^ G.card := by
        rw [norm_prod, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => ?_
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one]; linarith [hW.norm_le (bond e x)]
      have h5 : ∀ S : Finset (Fin (k + 1) × Fin (k + 1)), ‖∏ e ∈ S, (sharp D (bond e x) - 1)‖ ≤ 1 := by
        intro S
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun e _ => norm_sharp_sub_le D _
      have h6 : ‖∑ e ∈ G, (W (bond e x) - sharp D (bond e x)) *
          ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1)‖ ≤ G.card * 2 := by
        refine (norm_sum_le _ _).trans ?_
        rw [← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun e _ => ?_
        rw [norm_mul]
        calc _ ≤ (1 + 1) * 1 := mul_le_mul ((norm_sub_le _ _).trans
              (add_le_add (hW.norm_le _) (norm_sharp_le D _))) (h5 _) (norm_nonneg _) (by norm_num)
          _ = 2 := by norm_num
      calc _ ≤ (2 : ℝ) ^ G.card + 1 + (G.card : ℝ) * 2 :=
            (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h4 (h5 G))) h6)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h3
    · -- at most one bond at contact: the expansion is exact
      push Not at htwo
      have h0 : ∏ e ∈ G, (W (bond e x) - 1) - ∏ e ∈ G, (sharp D (bond e x) - 1) -
          ∑ e ∈ G, (W (bond e x) - sharp D (bond e x)) *
            ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1) = 0 := by
        by_cases hone : ∃ e ∈ G, |bond e x - D| ≤ ε
        · obtain ⟨e₀, he₀, h1⟩ := hone
          have h2 : ∀ e ∈ G, e ≠ e₀ → W (bond e x) = sharp D (bond e x) := fun e he hne =>
            hout _ fun h3 => (htwo e₀ he₀ e he hne.symm h1).not_ge h3
          have h3 : ∏ e ∈ G.erase e₀, (W (bond e x) - 1) = ∏ e ∈ G.erase e₀, (sharp D (bond e x) - 1) :=
            Finset.prod_congr rfl fun e he => by
              rw [h2 e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)]
          rw [← Finset.mul_prod_erase G _ he₀, ← Finset.mul_prod_erase G (fun e => sharp D (bond e x) - 1) he₀,
            h3, Finset.sum_eq_single_of_mem e₀ he₀ fun e he hne => by
              rw [h2 e he hne, sub_self, zero_mul]]
          ring
        · push Not at hone
          have h2 : ∀ e ∈ G, W (bond e x) = sharp D (bond e x) := fun e he =>
            hout _ (not_le.2 (hone e he))
          rw [Finset.prod_congr rfl fun e he => by rw [h2 e he], sub_self,
            Finset.sum_eq_zero fun e he => by rw [h2 e he, sub_self, zero_mul], sub_zero]
      rw [h0, norm_zero]
      exact mul_nonneg (by positivity) (sum_twoOf_nonneg x)

end Graphs

/-! ## 3. One bond at contact -/

section OneBond

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- The configuration in which particle `p` has been moved, on the line to particle `a`, to the distance
`D` from it. -/
noncomputable def toContact {k : ℕ} (D : ℝ) (p : Fin k) (a : Fin (k + 1)) (x : Fin k → E) : Fin k → E :=
  Function.update x p (pos x a + (D / ‖x p - pos x a‖) • (x p - pos x a))

/-- **Radial and angular integration of one bond.** The integral of `h(r) Q`, `r` the length of the bond and
`Q` taken at contact, is `∫ h(|u|) du` times a number that does not depend on `h`. -/
lemma radial_separation {n : ℕ} (p : Fin (n + 1)) {a : Fin (n + 2)} (ha : a ≠ p.succ) (D : ℝ)
    (Q : (Fin (n + 1) → E) → ℂ) : ∃ κ : ℂ, ∀ h : ℝ → ℂ,
      Integrable (fun x : Fin (n + 1) → E => h ‖x p - pos x a‖ * Q (toContact D p a x)) →
      ∫ x : Fin (n + 1) → E, h ‖x p - pos x a‖ * Q (toContact D p a x) = (∫ u : E, h ‖u‖) * κ := by
  -- the position of the neighbour does not depend on particle `p`
  let ins : E → (Fin n → E) → (Fin (n + 1) → E) := fun v y => Fin.insertNth (α := fun _ => E) p v y
  let c : (Fin n → E) → E := fun y => pos (ins 0 y) a
  have hupd : ∀ (v w : E) (y : Fin n → E), Function.update (ins v y) p w = ins w y := fun v w y =>
    Fin.update_insertNth (α := fun _ => E) p v w y
  have hself : ∀ (v : E) (y : Fin n → E), ins v y p = v := fun v y =>
    Fin.insertNth_apply_same (α := fun _ => E) p v y
  have hc : ∀ (v : E) (y : Fin n → E), pos (ins v y) a = c y := fun v y => by
    show pos (ins v y) a = pos (ins 0 y) a
    rw [← hupd 0 v y, pos_update _ _ ha]
  refine ⟨∫ y, ((((volume : Measure E).toSphere.real univ : ℝ) : ℂ)⁻¹ *
    ∫ ω : sphere (0 : E) 1, Q (ins (c y + D • (ω : E)) y) ∂(volume : Measure E).toSphere),
    fun h hint => ?_⟩
  set F : (Fin (n + 1) → E) → ℂ := fun x => h ‖x p - pos x a‖ * Q (toContact D p a x) with hF
  have hins : ∀ (v : E) (y : Fin n → E), F (ins v y) =
      h ‖v - c y‖ * Q (ins (c y + (D / ‖v - c y‖) • (v - c y)) y) := fun v y => by
    simp only [hF, toContact, hself, hc, hupd]
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E) p).symm
  have h1 : ∫ x, F x = ∫ q : E × (Fin n → E), F (ins q.1 q.2) := (hmp.integral_comp' F).symm
  have h2 : Integrable (fun q : E × (Fin n → E) => F (ins q.1 q.2)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint
  rw [h1, Measure.volume_eq_prod, integral_prod_symm _ h2]
  have h3 : ∀ y, ∫ v, F (ins v y) = (∫ u : E, h ‖u‖) *
      ((((volume : Measure E).toSphere.real univ : ℝ) : ℂ)⁻¹ *
        ∫ ω : sphere (0 : E) 1, Q (ins (c y + D • (ω : E)) y) ∂(volume : Measure E).toSphere) := by
    intro y
    simp only [hins]
    rw [integral_sub_right_eq_self
      (fun u : E => h ‖u‖ * Q (ins (c y + (D / ‖u‖) • u) y)) (c y)]
    rw [integral_radial_mul h (G := fun u => Q (ins (c y + (D / ‖u‖) • u) y)) fun t u ht => ?_]
    · congr 2
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have h4 : ‖(ω : E)‖ = 1 := by simp
      show Q (ins (c y + (D / ‖(ω : E)‖) • (ω : E)) y) = _
      rw [h4, div_one]
    · have h4 : (D / ‖t • u‖) • (t • u) = (D / ‖u‖) • u := by
        rcases eq_or_ne u 0 with rfl | hu
        · simp
        · have h5 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul]
          congr 1
          field_simp
      show Q (ins (c y + (D / ‖t • u‖) • (t • u)) y) = _
      rw [h4]
  simp only [h3]
  rw [integral_const_mul]

/-- Moving a particle to contact changes the bonds by at most `ε`. -/
lemma bond_toContact {k : ℕ} {D ε : ℝ} {p : Fin k} {a : Fin (k + 1)} {x : Fin k → E}
    (hx : |‖x p - pos x a‖ - D| ≤ ε) (e : Fin (k + 1) × Fin (k + 1)) (he : e.1 ≠ e.2) :
    |bond e (toContact D p a x) - bond e x| ≤ ε := by
  set u := x p - pos x a with hu
  set w := (D / ‖u‖) • u - u with hw
  have hε : 0 ≤ ε := (abs_nonneg _).trans hx
  have hwn : ‖w‖ ≤ ε := by
    rcases eq_or_ne u 0 with h | h
    · rw [hw, h]; simpa using hε
    · have h1 : 0 < ‖u‖ := norm_pos_iff.2 h
      have h2 : w = (D / ‖u‖ - 1) • u := by rw [hw, sub_smul, one_smul]
      rw [h2, norm_smul, Real.norm_eq_abs, ← abs_of_pos h1, ← abs_mul, abs_of_pos h1, sub_mul,
        div_mul_cancel₀ _ h1.ne', one_mul, abs_sub_comm]
      exact hx
  have hp : pos (toContact D p a x) p.succ = pos x p.succ + w := by
    rw [pos_succ, pos_succ, toContact, Function.update_self, hw, hu]
    abel
  have hne : ∀ i, i ≠ p.succ → pos (toContact D p a x) i = pos x i := fun i hi => pos_update x _ hi
  have key : ‖(pos (toContact D p a x) e.1 - pos (toContact D p a x) e.2) - (pos x e.1 - pos x e.2)‖ ≤ ε := by
    by_cases h1 : e.1 = p.succ
    · have h2 : e.2 ≠ p.succ := fun h => he (h1.trans h.symm)
      rw [h1, hp, hne _ h2]
      have : pos x p.succ + w - pos x e.2 - (pos x p.succ - pos x e.2) = w := by abel
      rw [this]; exact hwn
    · by_cases h2 : e.2 = p.succ
      · rw [h2, hp, hne _ h1]
        have : pos x e.1 - (pos x p.succ + w) - (pos x e.1 - pos x p.succ) = -w := by abel
        rw [this, norm_neg]; exact hwn
      · rw [hne _ h1, hne _ h2, sub_self, norm_zero]; exact hε
  exact (abs_norm_sub_norm_le _ _).trans key

lemma measurable_toContact {k : ℕ} (D : ℝ) (p : Fin k) (a : Fin (k + 1)) :
    Measurable (toContact (E := E) D p a) := by
  have h1 : Measurable fun x : Fin k → E => x p - pos x a := (measurable_pi_apply p).sub (measurable_pos a)
  have h2 : Measurable fun x : Fin k → E =>
      pos x a + (D / ‖x p - pos x a‖) • (x p - pos x a) :=
    (measurable_pos a).add ((h1.norm.const_div D).smul h1)
  exact (measurable_update' (a := p)).comp (measurable_id.prodMk h2)

variable {k : ℕ} {G : Finset (Fin (k + 1) × Fin (k + 1))}

lemma norm_prod_sharp_le (D : ℝ) (S : Finset (Fin (k + 1) × Fin (k + 1))) (x : Fin k → E) :
    ‖∏ e ∈ S, (sharp D (bond e x) - 1)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun e _ => norm_sharp_sub_le D _

lemma measurable_prod_sharp (D : ℝ) (S : Finset (Fin (k + 1) × Fin (k + 1))) :
    Measurable fun x : Fin k → E => ∏ e ∈ S, (sharp D (bond e x) - 1) :=
  Finset.measurable_fun_prod S fun e _ =>
    ((measurable_sharp D).comp (measurable_bond e)).sub_const 1

/-- If the product of hard-sphere bonds is not zero, all bonds are short. -/
lemma bond_le_of_prod_ne_zero {D : ℝ} {S : Finset (Fin (k + 1) × Fin (k + 1))} {x : Fin k → E}
    (h : ∏ e ∈ S, (sharp D (bond e x) - 1) ≠ 0) : ∀ e ∈ S, bond e x ≤ D := by
  intro e he
  by_contra h1
  refine h (Finset.prod_eq_zero he ?_)
  rw [sharp, ite_eq_left (not_le.1 h1), sub_self]

/-- **One bond at contact.** The integral over the configurations with one changed bond `e` is, up to second
order in `ε`, the integral `∫ (W - W_D) du` times a number `κ` that depends only on the graph. -/
lemma one_bond (hG : IsConnected G) (hGp : G ⊆ pairs k) {D : ℝ} (hD : 0 < D)
    {e : Fin (k + 1) × Fin (k + 1)} (he : e ∈ G) : ∃ κ : ℂ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ D → ε ≤ 1 →
      ∀ W, NearContact D ε W →
        Integrable (fun x : Fin k → E => (W (bond e x) - sharp D (bond e x)) *
          ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1)) ∧
        ‖(∫ x : Fin k → E, (W (bond e x) - sharp D (bond e x)) *
          ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1)) - (∫ u : E, (W ‖u‖ - sharp D ‖u‖)) * κ‖ ≤
            C * ε ^ 2 := by
  classical
  have hlt := mem_pairs.1 (hGp he)
  obtain ⟨p, hp⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hlt)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := by
    cases k with
    | zero => exact p.elim0
    | succ n => exact ⟨n, rfl⟩
  have ha : e.1 ≠ p.succ := by rw [hp]; exact hlt.ne
  have hbond : ∀ x : Fin (n + 1) → E, bond e x = ‖x p - pos x e.1‖ := fun x => by
    rw [bond, norm_sub_rev, ← hp, pos_succ]
  set Q : (Fin (n + 1) → E) → ℂ := fun x => ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1) with hQ
  have hQm : Measurable Q := measurable_prod_sharp D _
  have hQ1 : ∀ x, ‖Q x‖ ≤ 1 := norm_prod_sharp_le D _
  obtain ⟨κ, hκ⟩ := radial_separation (E := E) p ha D Q
  obtain ⟨m, hm⟩ := hG.bound (E := E)
  set ρ : ℝ := m * (2 * D) + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨C, hC, htwo⟩ := exists_two_shells (E := E) (n + 1) hD hρ0
  set S := (G.erase e).image fun e' => (e, e') with hS
  refine ⟨κ, 4 * (S.card * C), by positivity, fun ε hε hεD hε1 W hW => ?_⟩
  have hout : ∀ r, ¬ |r - D| ≤ ε → W r - sharp D r = 0 := by
    intro r hr
    rw [abs_le, not_and_or, not_le, not_le] at hr
    rcases hr with h | h
    · rw [hW.below r (by linarith), sharp, ite_eq_right (by linarith), sub_self]
    · rw [hW.above r (by linarith), sharp, ite_eq_left (by linarith), sub_self]
  have hg2 : ∀ r, ‖W r - sharp D r‖ ≤ 2 := fun r =>
    (norm_sub_le _ _).trans (by linarith [hW.norm_le r, norm_sharp_le D r])
  have hgm : Measurable fun x : Fin (n + 1) → E => W (bond e x) - sharp D (bond e x) :=
    (hW.measurable.comp (measurable_bond e)).sub ((measurable_sharp D).comp (measurable_bond e))
  -- the region of integration is bounded
  have hreg : ∀ x : Fin (n + 1) → E, |bond e x - D| ≤ ε → (Q x ≠ 0 ∨ Q (toContact D p e.1 x) ≠ 0) →
      ∀ i, ‖x i‖ ≤ ρ := by
    intro x hx hne i
    refine (hm x (D + ε) (by linarith) (fun e' he' => ?_) i).trans ?_
    · by_cases h1 : e' = e
      · rw [h1]; linarith [(abs_le.1 hx).2]
      · have h2 : e' ∈ G.erase e := Finset.mem_erase.2 ⟨h1, he'⟩
        rcases hne with h3 | h3
        · linarith [bond_le_of_prod_ne_zero h3 e' h2]
        · have h4 := bond_le_of_prod_ne_zero h3 e' h2
          have h6 : |‖x p - pos x e.1‖ - D| ≤ ε := by rw [← hbond]; exact hx
          have h5 := abs_le.1 (bond_toContact h6 e' (mem_pairs.1 (hGp he')).ne)
          linarith [h5.1]
    · have : (m : ℝ) * (D + ε) ≤ m * (2 * D) := by gcongr; linarith
      linarith
  have hint : ∀ Q' : (Fin (n + 1) → E) → ℂ, Measurable Q' → (∀ x, ‖Q' x‖ ≤ 1) →
      (∀ x : Fin (n + 1) → E, |bond e x - D| ≤ ε → Q' x ≠ 0 → ∀ i, ‖x i‖ ≤ ρ) →
      Integrable fun x : Fin (n + 1) → E => (W (bond e x) - sharp D (bond e x)) * Q' x := by
    intro Q' hQ'm hQ'1 hQ'r
    refine integrable_of_region (B := 2) (hgm.mul hQ'm) hρ0.le (fun x => ?_) fun x hx => ?_
    · rw [norm_mul]
      calc _ ≤ 2 * 1 := mul_le_mul (hg2 _) (hQ'1 x) (norm_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    · by_cases h1 : |bond e x - D| ≤ ε
      · by_cases h2 : Q' x = 0
        · rw [h2, mul_zero]
        · exact absurd (hQ'r x h1 h2) hx
      · rw [hout _ h1, zero_mul]
  have hint1 := hint Q hQm hQ1 fun x h1 h2 => hreg x h1 (Or.inl h2)
  have hint2 := hint (fun x => Q (toContact D p e.1 x)) (hQm.comp (measurable_toContact D p e.1))
    (fun x => hQ1 _) fun x h1 h2 => hreg x h1 (Or.inr h2)
  refine ⟨hint1, ?_⟩
  -- the integral with the other bonds taken at contact
  have h1 : ∫ x : Fin (n + 1) → E, (W (bond e x) - sharp D (bond e x)) * Q (toContact D p e.1 x) =
      (∫ u : E, (W ‖u‖ - sharp D ‖u‖)) * κ := by
    have h2 := hκ (fun r => W r - sharp D r) (by simpa only [hbond] using hint2)
    simpa only [hbond] using h2
  rw [← h1, ← integral_sub hint1 hint2]
  refine norm_integral_le_two_shells (ρ := ρ) (D := D) (by norm_num) S (fun q hq => ?_) (fun x => ?_)
  · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hq
    exact htwo ε hε hεD hε1 e (hGp he) e' (hGp (Finset.mem_of_mem_erase he'))
      (Finset.ne_of_mem_erase he').symm
  · -- the two integrands differ only if a second bond is at contact
    have hnn : 0 ≤ ∑ q ∈ S, (twoShells (E := E) ρ D ε q.1 q.2).indicator (fun _ => (1 : ℝ)) x :=
      Finset.sum_nonneg fun _ _ => indicator_one_nonneg _ x
    rw [← mul_sub]
    by_cases hx : |bond e x - D| ≤ ε
    swap
    · rw [hout _ hx, zero_mul, norm_zero]; exact mul_nonneg (by norm_num) hnn
    by_cases hQQ : Q x = Q (toContact D p e.1 x)
    · rw [hQQ, sub_self, mul_zero, norm_zero]; exact mul_nonneg (by norm_num) hnn
    obtain ⟨e', he', h2⟩ : ∃ e' ∈ G.erase e, sharp D (bond e' x) ≠
        sharp D (bond e' (toContact D p e.1 x)) := by
      by_contra hcon
      push Not at hcon
      exact hQQ (Finset.prod_congr rfl fun e' he' => by rw [hcon e' he'])
    have hx' : |‖x p - pos x e.1‖ - D| ≤ ε := by rw [← hbond]; exact hx
    have h3 := abs_le.1 (bond_toContact hx' e' (mem_pairs.1 (hGp (Finset.mem_of_mem_erase he'))).ne)
    have h4 : |bond e' x - D| ≤ ε := by
      rw [abs_le]
      by_cases h5 : D < bond e' x
      · have h6 : ¬ D < bond e' (toContact D p e.1 x) := fun h7 => h2 (by
          rw [sharp, sharp, ite_eq_left h5, ite_eq_left h7])
        constructor <;> linarith [h3.1, h3.2]
      · have h6 : D < bond e' (toContact D p e.1 x) := by
          by_contra h7
          exact h2 (by rw [sharp, sharp, ite_eq_right h5, ite_eq_right h7])
        constructor <;> linarith [h3.1, h3.2]
    have h5 : Q x ≠ 0 ∨ Q (toContact D p e.1 x) ≠ 0 := by
      by_contra h6
      push Not at h6
      exact hQQ (h6.1.trans h6.2.symm)
    have h6 : x ∈ twoShells (E := E) ρ D ε e e' := ⟨hreg x hx h5, hx, h4⟩
    have h7 : (1 : ℝ) ≤ ∑ q ∈ S, (twoShells (E := E) ρ D ε q.1 q.2).indicator (fun _ => (1 : ℝ)) x := by
      have h8 := Finset.single_le_sum (s := S)
        (f := fun q => (twoShells (E := E) ρ D ε q.1 q.2).indicator (fun _ => (1 : ℝ)) x)
        (fun _ _ => indicator_one_nonneg _ x) (Finset.mem_image_of_mem (fun e' => (e, e')) he')
      refine le_trans (le_of_eq ?_) h8
      show (1 : ℝ) = (twoShells (E := E) ρ D ε e e').indicator (fun _ => (1 : ℝ)) x
      rw [indicator_of_mem h6]
    rw [norm_mul]
    calc _ ≤ 2 * (1 + 1) := mul_le_mul (hg2 _) ((norm_sub_le _ _).trans (add_le_add (hQ1 _) (hQ1 _)))
          (norm_nonneg _) (by norm_num)
      _ = 4 * 1 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by norm_num)

end OneBond

/-! ## 4. One length for any number of particles -/

section Main

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The contribution of the graph `G`: the integral over the positions of the particles `1, …, k`, with
particle `0` at the origin, of the product of the bonds `W(r) - 1`. -/
noncomputable def graphIntegral {k : ℕ} (W : ℝ → ℂ) (G : Finset (Fin (k + 1) × Fin (k + 1))) : ℂ :=
  ∫ x : Fin k → E, ∏ e ∈ G, (W (bond e x) - 1)

open Classical in
/-- **Mayer's cluster integral** `b_{k+1}` of a gas with the pair factor `W`: `1/(k+1)!` times the sum over the
connected graphs with `k + 1` particles. -/
noncomputable def cluster (k : ℕ) (W : ℝ → ℂ) : ℂ :=
  ((k + 1).factorial : ℂ)⁻¹ * ∑ G ∈ (pairs k).powerset with IsConnected G, graphIntegral E W G

/-- **The contact distance** to the power of the dimension, `d_c^d = (1/v) ∫ (1 - W(|u|)) du`, `v` the volume of
the unit ball: the volume that one particle denies to another, in units of `v`. -/
noncomputable def contactVolume (W : ℝ → ℂ) : ℂ :=
  ((volume.real (ball (0 : E) 1) : ℝ) : ℂ)⁻¹ * ∫ u : E, (1 - W ‖u‖)

variable {E} [Nontrivial E]

lemma ball_pos' : 0 < volume.real (ball (0 : E) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- For hard spheres of diameter `D` the contact distance is `D`. -/
lemma integral_one_sub_sharp {D : ℝ} (hD : 0 ≤ D) : ∫ u : E, (1 - sharp D ‖u‖) =
    ((D ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1) : ℝ) : ℂ) := by
  have h1 : (fun u : E => 1 - sharp D ‖u‖) = (closedBall (0 : E) D).indicator fun _ => (1 : ℂ) := by
    funext u
    by_cases h : u ∈ closedBall (0 : E) D
    · rw [indicator_of_mem h, sharp, ite_eq_right (not_lt.2 (mem_closedBall_zero_iff.1 h)), sub_zero]
    · rw [indicator_of_notMem h, sharp, ite_eq_left (not_le.1 fun h2 => h (mem_closedBall_zero_iff.2 h2)),
        sub_self]
  rw [h1, integral_indicator measurableSet_closedBall, integral_const, measureReal_restrict_apply_univ,
    Complex.real_smul, mul_one]
  congr 1
  rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall _ _ hD, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem contactVolume_sharp {D : ℝ} (hD : 0 ≤ D) :
    contactVolume E (sharp D) = (D : ℂ) ^ Module.finrank ℝ E := by
  have h1 : ((volume.real (ball (0 : E) 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ball_pos' (E := E)).ne'
  rw [contactVolume, integral_one_sub_sharp hD]
  push_cast
  field_simp

lemma integrable_one_sub {D ε : ℝ} {W : ℝ → ℂ} (hW : NearContact D ε W) :
    Integrable fun u : E => 1 - W ‖u‖ := by
  have hm : Measurable fun u : E => 1 - W ‖u‖ := (hW.measurable.comp measurable_norm).const_sub 1
  have h1 : IntegrableOn (fun u : E => 1 - W ‖u‖) (closedBall 0 (D + ε)) :=
    Measure.integrableOn_of_bounded (M := 2) measure_closedBall_lt_top.ne hm.aestronglyMeasurable
      (Eventually.of_forall fun u => (norm_sub_le _ _).trans (by
        rw [norm_one]; linarith [hW.norm_le ‖u‖]))
  refine (integrableOn_iff_integrable_of_support_subset fun u hu => ?_).1 h1
  rw [mem_closedBall_zero_iff]
  by_contra h2
  exact hu (by show 1 - W ‖u‖ = 0; rw [hW.above _ (not_le.1 h2), sub_self])

lemma nearContact_sharp {D ε : ℝ} {D' : ℝ} (h : |D' - D| ≤ ε) : NearContact D ε (sharp D') := by
  have h1 := abs_le.1 h
  refine ⟨measurable_sharp D', norm_sharp_le D', fun r hr => ?_, fun r hr => ?_⟩
  · rw [sharp, ite_eq_right (by linarith)]
  · rw [sharp, ite_eq_left (by linarith)]

/-- The change of the pair factor, integrated, is the change of the contact volume. -/
lemma integral_change {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε) {W : ℝ → ℂ} (hW : NearContact D ε W) :
    ∫ u : E, (W ‖u‖ - sharp D ‖u‖) = ((volume.real (ball (0 : E) 1) : ℝ) : ℂ) *
      ((D : ℂ) ^ Module.finrank ℝ E - contactVolume E W) := by
  have h1 : ((volume.real (ball (0 : E) 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ball_pos' (E := E)).ne'
  have h2 := integrable_one_sub (E := E) hW
  have h3 := integrable_one_sub (E := E) (nearContact_sharp (ε := ε) (D := D) (D' := D) (by simpa using hε))
  have h4 : (fun u : E => W ‖u‖ - sharp D ‖u‖) = fun u : E => (1 - sharp D ‖u‖) - (1 - W ‖u‖) := by
    funext u; ring
  rw [h4, integral_sub h3 h2, integral_one_sub_sharp hD, contactVolume, mul_sub, mul_inv_cancel_left₀ h1]
  push_cast
  ring

/-- The change of the contact volume is of first order in the width. -/
lemma exists_change_bound {D : ℝ} (hD : 0 < D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ D → ε ≤ 1 →
    ∀ W, NearContact D ε W → ‖(D : ℂ) ^ Module.finrank ℝ E - contactVolume E W‖ ≤ C * ε := by
  obtain ⟨C₁, hC₁, hshell⟩ := exists_shell_bound (E := E) hD
  have hv := ball_pos' (E := E)
  set v := volume.real (ball (0 : E) 1) with hvdef
  refine ⟨2 * C₁ / v, by positivity, fun ε hε hεD hε1 W hW => ?_⟩
  have h1 : ((v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have h2 := integral_change (E := E) hD.le hε.le hW
  have h3 : ‖∫ u : E, (W ‖u‖ - sharp D ‖u‖)‖ ≤ 2 * (C₁ * ε) := by
    set T : Set E := {u | |‖u - 0‖ - D| ≤ ε} with hT
    have hTm : MeasurableSet T := measurableSet_le
      (((measurable_id.sub_const 0).norm.sub_const D).abs) measurable_const
    have hTv : volume.real T ≤ C₁ * ε := by
      rw [measureReal_def]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hshell ε hε hεD hε1 0)).trans (le_of_eq ?_)
      rw [ENNReal.toReal_ofReal (by positivity)]
    have hTf : volume T ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hshell ε hε hεD hε1 0)
    have hint : Integrable (T.indicator fun _ => (2 : ℝ)) :=
      (integrable_indicator_iff hTm).2 (integrableOn_const hTf)
    refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun u => ?_)).trans ?_
    · by_cases hu : u ∈ T
      · rw [indicator_of_mem hu]
        exact (norm_sub_le _ _).trans (by linarith [hW.norm_le ‖u‖, norm_sharp_le D ‖u‖])
      · rw [indicator_of_notMem hu]
        have hu' : ¬ |‖u‖ - D| ≤ ε := by simpa only [hT, mem_ofPred_eq, sub_zero] using hu
        rw [abs_le, not_and_or, not_le, not_le] at hu'
        rcases hu' with h | h
        · rw [hW.below _ (by linarith), sharp, ite_eq_right (by linarith), sub_self, norm_zero]
        · rw [hW.above _ (by linarith), sharp, ite_eq_left (by linarith), sub_self, norm_zero]
    · rw [integral_indicator hTm, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
      gcongr
  rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ hv, mul_comm]
  linarith

variable {k : ℕ} {G : Finset (Fin (k + 1) × Fin (k + 1))}

/-- **Scaling**: `k` integrations over the space give the power `k d` of the length. -/
lemma graphIntegral_scale {c : ℝ} (hc : 0 < c) (D : ℝ) (G : Finset (Fin (k + 1) × Fin (k + 1))) :
    graphIntegral E (sharp (c * D)) G =
      ((c : ℂ) ^ Module.finrank ℝ E) ^ k * graphIntegral E (sharp D) G := by
  have h1 : ∀ x : Fin k → E, ∏ e ∈ G, (sharp (c * D) (bond e (c • x)) - 1) =
      ∏ e ∈ G, (sharp D (bond e x) - 1) := by
    intro x
    refine Finset.prod_congr rfl fun e _ => ?_
    have h2 : ∀ i, pos (c • x) i = c • pos x i := by
      intro i
      refine Fin.cases ?_ (fun m => ?_) i
      · simp [pos]
      · simp [pos]
    have h3 : bond e (c • x) = c * bond e x := by
      rw [bond, h2, h2, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc, bond]
    rw [h3, sharp, sharp]
    congr 2
    exact propext (mul_lt_mul_iff_right₀ hc)
  have h4 := Measure.integral_comp_smul (volume : Measure (Fin k → E))
    (fun x => ∏ e ∈ G, (sharp (c * D) (bond e x) - 1)) c
  simp only [h1] at h4
  have h5 : Module.finrank ℝ (Fin k → E) = Module.finrank ℝ E * k := by
    rw [Module.finrank_pi_fintype]; simp [mul_comm]
  have h6 : (0 : ℝ) < c ^ (Module.finrank ℝ E * k) := by positivity
  rw [h5, abs_of_pos (inv_pos.2 h6), Complex.real_smul] at h4
  rw [graphIntegral, graphIntegral, h4, ← pow_mul, ← mul_assoc]
  have h7 : ((c : ℂ)) ^ (Module.finrank ℝ E * k) ≠ 0 := by exact_mod_cast h6.ne'
  push_cast
  rw [mul_inv_cancel₀ h7, one_mul]

/-- **Expansion of the contribution of a graph** to first order in the width of the contact zone. -/
lemma graph_expansion (hG : IsConnected G) (hGp : G ⊆ pairs k) {D : ℝ} (hD : 0 < D) :
    ∃ κ : ℂ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ D → ε ≤ 1 → ∀ W, NearContact D ε W →
      ‖graphIntegral E W G - graphIntegral E (sharp D) G -
        (∫ u : E, (W ‖u‖ - sharp D ‖u‖)) * κ‖ ≤ C * ε ^ 2 := by
  classical
  choose! κ C hC hone using fun e (he : e ∈ G) => one_bond (E := E) hG hGp hD he
  obtain ⟨m, hm⟩ := hG.bound (E := E)
  set ρ : ℝ := m * (2 * D) + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨C₂, hC₂, htwo⟩ := exists_two_shells (E := E) k hD hρ0
  set M : ℝ := (2 ^ G.card + 1 + G.card * 2 : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨∑ e ∈ G, κ e, M * ((twoOf G).card * C₂) + ∑ e ∈ G, C e,
    add_nonneg (by positivity) (Finset.sum_nonneg hC), fun ε hε hεD hε1 W hW => ?_⟩
  have hreg : ∀ x : Fin k → E, (∀ e ∈ G, bond e x ≤ D + ε) → ∀ i, ‖x i‖ ≤ ρ := by
    intro x hx i
    refine (hm x (D + ε) (by linarith) hx i).trans ?_
    have : (m : ℝ) * (D + ε) ≤ m * (2 * D) := by gcongr; linarith
    linarith
  -- integrability
  have hint : ∀ W', NearContact D ε W' → Integrable fun x : Fin k → E => ∏ e ∈ G, (W' (bond e x) - 1) := by
    intro W' hW'
    refine integrable_of_region (B := 2 ^ G.card) (Finset.measurable_fun_prod G fun e _ =>
      (hW'.measurable.comp (measurable_bond e)).sub_const 1) hρ0.le (fun x => ?_) fun x hx => ?_
    · rw [norm_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => ?_
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]; linarith [hW'.norm_le (bond e x)]
    · by_contra h1
      refine hx (hreg x fun e he => ?_)
      by_contra h2
      exact h1 (Finset.prod_eq_zero he (by rw [hW'.above _ (not_le.1 h2), sub_self]))
  have hs : NearContact D ε (sharp D) := nearContact_sharp (by simpa using hε.le)
  have hL : ∀ e ∈ G, Integrable fun x : Fin k → E => (W (bond e x) - sharp D (bond e x)) *
      ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1) := fun e he => (hone e he ε hε hεD hε1 W hW).1
  -- the remainder of the expansion
  have h1 : ‖∫ x : Fin k → E, (∏ e ∈ G, (W (bond e x) - 1) - ∏ e ∈ G, (sharp D (bond e x) - 1) -
      ∑ e ∈ G, (W (bond e x) - sharp D (bond e x)) * ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1))‖ ≤
        M * ((twoOf G).card * C₂) * ε ^ 2 := by
    refine norm_integral_le_two_shells (ρ := ρ) (D := D) hM0 (twoOf G) (fun p hp => ?_)
      (expansion hW hε.le hreg)
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hp
    obtain ⟨h4, h5⟩ := Finset.mem_product.1 h2
    exact htwo ε hε hεD hε1 p.1 (hGp h4) p.2 (hGp h5) h3
  have e1 : ∫ x : Fin k → E, (∏ e ∈ G, (W (bond e x) - 1) - ∏ e ∈ G, (sharp D (bond e x) - 1) -
      ∑ e ∈ G, (W (bond e x) - sharp D (bond e x)) * ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1)) =
      (∫ x : Fin k → E, (∏ e ∈ G, (W (bond e x) - 1) - ∏ e ∈ G, (sharp D (bond e x) - 1))) -
        ∫ x : Fin k → E, ∑ e ∈ G, (W (bond e x) - sharp D (bond e x)) *
          ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1) :=
    integral_sub ((hint W hW).sub (hint _ hs)) (integrable_finsetSum _ hL)
  rw [e1, integral_sub (hint W hW) (hint _ hs), integral_finsetSum _ hL] at h1
  have h2 : graphIntegral E W G - graphIntegral E (sharp D) G -
      (∫ u : E, (W ‖u‖ - sharp D ‖u‖)) * ∑ e ∈ G, κ e =
      (((∫ x : Fin k → E, ∏ e ∈ G, (W (bond e x) - 1)) - ∫ x : Fin k → E, ∏ e ∈ G,
        (sharp D (bond e x) - 1)) - ∑ e ∈ G, ∫ x : Fin k → E, (W (bond e x) - sharp D (bond e x)) *
          ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1)) +
      ∑ e ∈ G, ((∫ x : Fin k → E, (W (bond e x) - sharp D (bond e x)) *
          ∏ e' ∈ G.erase e, (sharp D (bond e' x) - 1)) - (∫ u : E, (W ‖u‖ - sharp D ‖u‖)) * κ e) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, graphIntegral, graphIntegral]; ring
  rw [h2, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add h1 ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun e he => (hone e he ε hε hεD hε1 W hW).2)))

end Main

section Theorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- **The first-order coefficient follows from the exact scaling of hard spheres**: a small change of the
diameter is one of the admitted changes of the pair factor. -/
lemma coefficient_eq {k : ℕ} {G : Finset (Fin (k + 1) × Fin (k + 1))} {D : ℝ} (hD : 0 < D) {κ : ℂ} {C : ℝ}
    (hκ : ∀ ε, 0 < ε → ε ≤ D → ε ≤ 1 → ∀ W, NearContact D ε W →
      ‖graphIntegral E W G - graphIntegral E (sharp D) G -
        (∫ u : E, (W ‖u‖ - sharp D ‖u‖)) * κ‖ ≤ C * ε ^ 2) :
    ((volume.real (ball (0 : E) 1) : ℝ) : ℂ) * (D : ℂ) ^ Module.finrank ℝ E * κ =
      -(k * graphIntegral E (sharp D) G) := by
  set n := Module.finrank ℝ E with hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E)).ne'
  set v : ℂ := ((volume.real (ball (0 : E) 1) : ℝ) : ℂ) with hv
  set A := graphIntegral E (sharp D) G with hA
  let φ : ℝ → ℂ := fun t => (((1 + (t : ℂ)) ^ n) ^ k - 1) * A - v * (D : ℂ) ^ n * (1 - (1 + (t : ℂ)) ^ n) * κ
  -- the derivative at zero
  have hd1 : HasDerivAt (fun t : ℝ => 1 + (t : ℂ)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add (1 : ℂ)
  have hd2 : HasDerivAt (fun t : ℝ => (1 + (t : ℂ)) ^ n) (n : ℂ) 0 := by
    simpa using hd1.fun_pow n
  have hd3 : HasDerivAt (fun t : ℝ => ((1 + (t : ℂ)) ^ n) ^ k) (k * n : ℂ) 0 := by
    simpa using hd2.fun_pow k
  have hφ : HasDerivAt φ ((k * n : ℂ) * A + v * (D : ℂ) ^ n * n * κ) 0 := by
    have h1 := ((hd3.sub_const 1).mul_const A).fun_sub
      ((((hd2.const_sub 1).const_mul (v * (D : ℂ) ^ n))).mul_const κ)
    refine h1.congr_deriv ?_
    ring
  have h0 : φ 0 = 0 := by simp [φ]
  -- the bound for small `t`
  have hbd : ∀ t : ℝ, 0 < t → t ≤ min 1 (1 / D) → ‖φ t‖ ≤ C * D ^ 2 * t ^ 2 := by
    intro t ht0 ht
    have ht1 : t ≤ 1 := ht.trans (min_le_left _ _)
    have ht2 : t * D ≤ 1 := by
      have := ht.trans (min_le_right _ _)
      rwa [le_div_iff₀ hD] at this
    have hW : NearContact D (t * D) (sharp ((1 + t) * D)) := nearContact_sharp (by
      have : (1 + t) * D - D = t * D := by ring
      rw [this, abs_of_pos (by positivity)])
    have h1 := hκ (t * D) (by positivity) (by nlinarith) ht2 _ hW
    rw [graphIntegral_scale (by linarith : (0 : ℝ) < 1 + t), integral_change hD.le (by positivity) hW,
      contactVolume_sharp (by positivity)] at h1
    have h2 : φ t = (((1 + t : ℝ) : ℂ) ^ n) ^ k * A - A -
        v * ((D : ℂ) ^ n - (((1 + t) * D : ℝ) : ℂ) ^ n) * κ := by
      simp only [φ]
      push_cast
      rw [mul_pow]
      ring
    rw [h2]
    refine h1.trans (le_of_eq (by ring))
  have hlim := hφ.tendsto_slope_zero_right
  have hlim0 : Tendsto (fun t : ℝ => t⁻¹ • (φ (0 + t) - φ 0)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun t : ℝ => C * D ^ 2 * t) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => C * D ^ 2 * t) (𝓝 0) (𝓝 (C * D ^ 2 * 0)) :=
        tendsto_id.const_mul _
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h3
    have h4 : (0 : ℝ) < min 1 (1 / D) := lt_min one_pos (by positivity)
    filter_upwards [Ioc_mem_nhdsGT h4] with t ht
    rw [zero_add, h0, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht.1]
    have h5 := hbd t ht.1 ht.2
    rw [inv_mul_le_iff₀ ht.1]
    refine h5.trans (le_of_eq (by ring))
  have h6 := tendsto_nhds_unique hlim hlim0
  have h7 : (n : ℂ) * (v * (D : ℂ) ^ n * κ + k * A) = 0 := by rw [← h6]; ring
  have h8 := (mul_eq_zero.1 h7).resolve_left hn0
  linear_combination h8

/-- Second-order remainder of a power, multiplied by the base. -/
lemma power_remainder (a : ℂ) {S : ℝ} (hS : 0 ≤ S) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, ‖s‖ ≤ S →
    ‖a * (a - s) ^ k - a ^ (k + 1) + k * a ^ k * s‖ ≤ K * ‖s‖ ^ 2 := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun s _ => by simp⟩
  | succ k ih =>
    obtain ⟨K, hK, h⟩ := ih
    refine ⟨(‖a‖ + S) * K + k * ‖a‖ ^ k, by positivity, fun s hs => ?_⟩
    have h1 : a * (a - s) ^ (k + 1) - a ^ (k + 1 + 1) + ((k + 1 : ℕ) : ℂ) * a ^ (k + 1) * s =
        (a - s) * (a * (a - s) ^ k - a ^ (k + 1) + k * a ^ k * s) + k * a ^ k * s ^ 2 := by
      push_cast; ring
    rw [h1, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [norm_mul]
      calc ‖a - s‖ * ‖a * (a - s) ^ k - a ^ (k + 1) + k * a ^ k * s‖ ≤ (‖a‖ + S) * (K * ‖s‖ ^ 2) :=
            mul_le_mul ((norm_sub_le _ _).trans (by linarith)) (h s hs) (norm_nonneg _) (by positivity)
        _ = (‖a‖ + S) * K * ‖s‖ ^ 2 := by ring
    · rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]

/-- **One contact distance for every graph.** -/
lemma graph_near_contact {k : ℕ} {G : Finset (Fin (k + 1) × Fin (k + 1))} (hG : IsConnected G)
    (hGp : G ⊆ pairs k) {D : ℝ} (hD : 0 < D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ D → ε ≤ 1 →
      ∀ W, NearContact D ε W →
        ‖graphIntegral E W G - contactVolume E W ^ k * graphIntegral E (sharp 1) G‖ ≤ C * ε ^ 2 := by
  set n := Module.finrank ℝ E with hn
  obtain ⟨κ, C₁, hC₁, h1⟩ := graph_expansion (E := E) hG hGp hD
  obtain ⟨C₂, hC₂, h2⟩ := exists_change_bound (E := E) hD
  have hcoef := coefficient_eq hD h1
  set v : ℂ := ((volume.real (ball (0 : E) 1) : ℝ) : ℂ) with hv
  set a : ℂ := (D : ℂ) ^ n with ha
  have ha0 : a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
  set A₁ := graphIntegral E (sharp 1) G with hA₁
  have hA : graphIntegral E (sharp D) G = a ^ k * A₁ := by
    have := graphIntegral_scale (E := E) hD 1 G
    rwa [mul_one] at this
  obtain ⟨K, hK, h3⟩ := power_remainder a hC₂ k
  refine ⟨C₁ + ‖A₁‖ / ‖a‖ * (K * C₂ ^ 2), by positivity, fun ε hε hεD hε1 W hW => ?_⟩
  set s : ℂ := a - contactVolume E W with hs
  have hs1 : ‖s‖ ≤ C₂ * ε := h2 ε hε hεD hε1 W hW
  have hs2 : ‖s‖ ≤ C₂ := hs1.trans (mul_le_of_le_one_right hC₂ hε1)
  have h4 := h1 ε hε hεD hε1 W hW
  rw [integral_change hD.le hε.le hW, ← hv, ← hn, ← ha, ← hs, hA] at h4
  rw [hA] at hcoef
  have hlam : contactVolume E W = a - s := by rw [hs]; ring
  -- the two first-order terms cancel
  have h5 : graphIntegral E W G - contactVolume E W ^ k * A₁ =
      (graphIntegral E W G - a ^ k * A₁ - v * s * κ) -
        A₁ / a * (a * (a - s) ^ k - a ^ (k + 1) + k * a ^ k * s) := by
    rw [hlam]
    field_simp
    linear_combination s * hcoef
  rw [h5, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add h4 ?_)
  rw [norm_mul, norm_div]
  have h6 : K * ‖s‖ ^ 2 ≤ K * (C₂ * ε) ^ 2 := by gcongr
  calc ‖A₁‖ / ‖a‖ * ‖a * (a - s) ^ k - a ^ (k + 1) + k * a ^ k * s‖ ≤
        ‖A₁‖ / ‖a‖ * (K * (C₂ * ε) ^ 2) :=
        mul_le_mul_of_nonneg_left ((h3 s hs2).trans h6) (by positivity)
    _ = ‖A₁‖ / ‖a‖ * (K * C₂ ^ 2) * ε ^ 2 := by ring

/-- **One contact distance for any number of particles.** Let the pair factor `W` differ from that of hard
spheres of diameter `D` only at distances with `|r - D| ≤ ε`; it may be complex there. Then for every `k`
Mayer's cluster integral of `k + 1` particles is, up to an error of **second** order in the width `ε`, that of
hard spheres with **one** diameter `d_c`, the same for every `k`:

  `b_{k+1}[W] = d_c^(d k) b_{k+1}[unit spheres] + O(ε²)`,   `d_c^d = (1/v) ∫ (1 - W(|u|)) du`. -/
theorem cluster_near_contact {D : ℝ} (hD : 0 < D) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ D → ε ≤ 1 →
    ∀ W, NearContact D ε W →
      ‖cluster E k W - contactVolume E W ^ k * cluster E k (sharp 1)‖ ≤ C * ε ^ 2 := by
  classical
  have h1 : ∀ G ∈ (pairs k).powerset.filter IsConnected, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ D → ε ≤ 1 →
      ∀ W, NearContact D ε W →
        ‖graphIntegral E W G - contactVolume E W ^ k * graphIntegral E (sharp 1) G‖ ≤ C * ε ^ 2 :=
    fun G hG => graph_near_contact (Finset.mem_filter.1 hG).2
      (Finset.mem_powerset.1 (Finset.mem_filter.1 hG).1) hD
  choose! C hC h2 using h1
  have hf : (0 : ℝ) < (((k + 1).factorial : ℝ))⁻¹ := inv_pos.2 (by exact_mod_cast (k + 1).factorial_pos)
  refine ⟨((k + 1).factorial : ℝ)⁻¹ * ∑ G ∈ (pairs k).powerset.filter IsConnected, C G,
    mul_nonneg hf.le (Finset.sum_nonneg hC), fun ε hε hεD hε1 W hW => ?_⟩
  have h3 : cluster E k W - contactVolume E W ^ k * cluster E k (sharp 1) =
      ((k + 1).factorial : ℂ)⁻¹ * ∑ G ∈ (pairs k).powerset.filter IsConnected,
        (graphIntegral E W G - contactVolume E W ^ k * graphIntegral E (sharp 1) G) := by
    rw [cluster, cluster, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [h3, norm_mul, norm_inv, Complex.norm_natCast, mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun G hG => h2 G hG ε hε hεD hε1 W hW)) hf.le

end Theorem

/-! ## 5. Consequences -/

section Consequences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- `b₁ = 1`. -/
theorem cluster_one (W : ℝ → ℂ) : cluster E 0 W = 1 := by
  classical
  have h1 : (pairs 0).powerset.filter IsConnected = {∅} := by
    ext G
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    have h2 : pairs 0 = ∅ := by decide
    rw [h2, Finset.subset_empty]
    refine ⟨fun h => h.1, fun h => ⟨h, fun i => ?_⟩⟩
    obtain rfl : i = 0 := Fin.ext (by have := i.2; omega)
    exact Relation.ReflTransGen.refl
  have h2 : (volume : Measure (Fin 0 → E)).real univ = 1 := by
    rw [measureReal_def, volume_pi, Measure.pi_univ]; simp
  rw [cluster, h1, Finset.sum_singleton, graphIntegral]
  simp [h2]

variable [Nontrivial E]

lemma graphIntegral_two (W : ℝ → ℂ) : graphIntegral E W ({(0, 1)} : Finset (Fin 2 × Fin 2)) =
    ∫ u : E, (W ‖u‖ - 1) := by
  have h1 := (volume_preserving_funUnique (Fin 1) E).integral_comp' fun u : E => W ‖u‖ - 1
  rw [← h1, graphIntegral]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ∏ e ∈ ({(0, 1)} : Finset (Fin 2 × Fin 2)), (W (bond e x) - 1) = W ‖x default‖ - 1
  rw [Finset.prod_singleton]
  have h2 : bond ((0, 1) : Fin 2 × Fin 2) x = ‖x default‖ := by
    have h3 : pos x (1 : Fin 2) = x 0 := pos_succ x 0
    have h4 : pos x (0 : Fin 2) = 0 := rfl
    show ‖pos x (0 : Fin 2) - pos x (1 : Fin 2)‖ = _
    rw [h3, h4, zero_sub, norm_neg]; rfl
  rw [h2]

/-- **Two particles determine the contact distance**: for them the relation is exact, for every pair factor. -/
theorem cluster_two (W : ℝ → ℂ) : cluster E 1 W = contactVolume E W * cluster E 1 (sharp 1) := by
  classical
  have h1 : (pairs 1).powerset.filter IsConnected = {{(0, 1)}} := by
    ext G
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    have h2 : pairs 1 = {(0, 1)} := by decide
    rw [h2, Finset.subset_singleton_iff]
    constructor
    · rintro ⟨rfl | h, h3⟩
      · exfalso
        rcases (h3 1).cases_tail with h4 | ⟨b, _, h4⟩
        · exact absurd h4 (by decide)
        · simp at h4
      · exact h
    · intro h
      refine ⟨Or.inr h, fun i => ?_⟩
      rw [h]
      fin_cases i
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (Or.inl (Finset.mem_singleton_self _))
  have hv : ((volume.real (ball (0 : E) 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ball_pos' (E := E)).ne'
  have h2 : ∀ W' : ℝ → ℂ, graphIntegral E W' ({(0, 1)} : Finset (Fin 2 × Fin 2)) =
      -(((volume.real (ball (0 : E) 1) : ℝ) : ℂ) * contactVolume E W') := fun W' => by
    rw [graphIntegral_two, contactVolume, mul_inv_cancel_left₀ hv, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  have h3 : contactVolume E (sharp 1) = 1 := by
    rw [contactVolume_sharp zero_le_one, Complex.ofReal_one, one_pow]
  rw [cluster, cluster, h1, Finset.sum_singleton, Finset.sum_singleton, h2, h2, h3]
  ring

/-- **One contact distance**, in terms of the length `d_c`: `b_{k+1}[W] = d_c^(d k) b_{k+1}[unit spheres] + O(ε²)`
for every complex `d_c` with `d_c^d = (1/v) ∫ (1 - W(|u|)) du`. The constant does not depend on `W`. -/
theorem one_contact_distance {D : ℝ} (hD : 0 < D) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ D → ε ≤ 1 →
    ∀ W, NearContact D ε W → ∀ dc : ℂ, dc ^ Module.finrank ℝ E = contactVolume E W →
      ‖cluster E k W - dc ^ (Module.finrank ℝ E * k) * cluster E k (sharp 1)‖ ≤ C * ε ^ 2 := by
  obtain ⟨C, hC, h⟩ := cluster_near_contact (E := E) hD k
  refine ⟨C, hC, fun ε hε hεD hε1 W hW dc hdc => ?_⟩
  rw [pow_mul, hdc]
  exact h ε hε hεD hε1 W hW

/-- **The gas law with one contact distance, to any finite order in the activity.** The pressure of the gas
with the pair factor `W`, summed up to `K` particles, is that of hard spheres of unit diameter at the
activity `Y = z d_c^d`, divided by `d_c^d`, up to an error of second order in the width of the contact zone,
uniformly for `|z| ≤ z₀`:

  `∑_{k<K} b_{k+1}[W] z^(k+1) = d_c^(-d) ∑_{k<K} b_{k+1}[unit spheres] Y^(k+1) + O(ε²)`. -/
theorem gas_law_near_contact {D : ℝ} (hD : 0 < D) (K : ℕ) {z₀ : ℝ} (hz₀ : 0 ≤ z₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε, 0 < ε → ε ≤ D → ε ≤ 1 → ∀ W, NearContact D ε W → contactVolume E W ≠ 0 → ∀ z : ℂ, ‖z‖ ≤ z₀ →
      ‖∑ k ∈ Finset.range K, cluster E k W * z ^ (k + 1) -
        (∑ k ∈ Finset.range K, cluster E k (sharp 1) * (z * contactVolume E W) ^ (k + 1)) /
          contactVolume E W‖ ≤ C * ε ^ 2 := by
  choose C hC h using fun k => cluster_near_contact (E := E) hD k
  refine ⟨∑ k ∈ Finset.range K, C k * z₀ ^ (k + 1), Finset.sum_nonneg fun k _ =>
    mul_nonneg (hC k) (pow_nonneg hz₀ _), fun ε hε hεD hε1 W hW h0 z hz => ?_⟩
  have h1 : ∑ k ∈ Finset.range K, cluster E k W * z ^ (k + 1) -
      (∑ k ∈ Finset.range K, cluster E k (sharp 1) * (z * contactVolume E W) ^ (k + 1)) /
        contactVolume E W =
      ∑ k ∈ Finset.range K, (cluster E k W - contactVolume E W ^ k * cluster E k (sharp 1)) *
        z ^ (k + 1) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, pow_succ (contactVolume E W) k]
    field_simp
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow]
  calc ‖cluster E k W - contactVolume E W ^ k * cluster E k (sharp 1)‖ * ‖z‖ ^ (k + 1) ≤
        (C k * ε ^ 2) * z₀ ^ (k + 1) :=
        mul_le_mul (h k ε hε hεD hε1 W hW) (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity)
          (mul_nonneg (hC k) (sq_nonneg ε))
    _ = C k * z₀ ^ (k + 1) * ε ^ 2 := by ring

/-- **Hard spheres of any diameter** satisfy the relation exactly, `b_{k+1}[D] = D^(d k) b_{k+1}[1]`: with
`contactVolume_sharp` the contact distance of hard spheres of diameter `D` is `D`. -/
theorem cluster_sharp {D : ℝ} (hD : 0 < D) (k : ℕ) :
    cluster E k (sharp D) = contactVolume E (sharp D) ^ k * cluster E k (sharp 1) := by
  have h1 : ∀ G : Finset (Fin (k + 1) × Fin (k + 1)), graphIntegral E (sharp D) G =
      ((D : ℂ) ^ Module.finrank ℝ E) ^ k * graphIntegral E (sharp 1) G := fun G => by
    have := graphIntegral_scale (E := E) hD 1 G
    rwa [mul_one] at this
  rw [contactVolume_sharp hD.le, cluster, cluster]
  simp only [h1]
  rw [← Finset.mul_sum]
  ring

end Consequences

end ContactDistance
