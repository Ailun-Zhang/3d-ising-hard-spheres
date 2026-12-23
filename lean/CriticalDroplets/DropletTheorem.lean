import CriticalDroplets.FluctuatingBodies
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Critical droplets are a gas of hard bodies up to its critical point

A droplet of the size `r` has the energy `σ r^(d-1) - h r^d`, a surface cost and a gain of volume energy, and
the statistical weight `ζ r^(-α) e^(-energy)`. Droplets may not overlap. In units of the critical size, at which
the energy is stationary and has the value `w`, the weight of the size `l` is
`f_w(l) = ζ R_c^(d+1-α) l^(-α) e^(-w e(l))` with `e(l) = d l^(d-1) - (d-1) l^d`. The saddle point `l = 1` contributes
`Y(w) = ζ R_c^(d+1-α) e^(-w) (2 π / (-ν w))^(1/2)`, `ν = d (d-1)`, to its integral. This is the activity of the critical
droplets. For large complex `w` the droplets have the partition function of equal bodies with the activity `Y(w)`,
although the modulus of the weights has a much larger integral, and near every large solution of
`Y(w) = -yc` the partition function has a positive density of zeros in the plane of `w`.

There are no physical premises beyond the weights: all statements are proved. The norm is arbitrary, so that the
droplets may have any convex shape `K = -K`. The surface term is written `r^(n+1)` and the volume term `r^(n+2)`, with
`n = d - 2` for `d ≥ 2` and `n = 0` for rods.

| theorem | content |
|---|---|
| `droplets_gas_law` | sizes near the critical one, any fugacity: the gas law |
| `droplets_zeros`, `droplets_zeros_boxes` | sizes near the critical one, any fugacity: zeros |
| `all_sizes_gas_law` | all sizes, `α < 1`, `Re w < 0`: the gas law |
| `all_sizes_zeros` | all sizes, `α < 1`, `Re w < 0`: zeros |
| `weight_at_real_field` | the weight at a real field |
| `droplet_saddle` | the critical size is a nondegenerate saddle point |
| `sizes_near_saddle` | sizes near a saddle point satisfy the conditions of the general theorem |
| `vdc_bv` | oscillating integrals with an amplitude of bounded variation |
| `exists_coord` | the coordinate `v = w - w₁ - b ln (w/w₁)` at a solution `w₁`, in which `Y(w) = Y(w₁) e^(-v)` |
| `saddle_value` | the value of the saddle point integral with the error `|w|^(-3/5)` |

| symbol | meaning |
|---|---|
| `XiS E f Λ z` | partition function of bodies `x + l K` with the density `z f(l)` of the sizes |
| `Rc`, `fw`, `Yw` | critical size, weight and activity for `|arg w| < π` |
| `RX`, `fX`, `YX` | the same for `-3π/2 < arg w < -π/2` |
| `Saddle` | a `C³` function with a nondegenerate minimum, a Lipschitz continuous amplitude, and their bounds in a window |
-/

set_option linter.unusedSectionVars false

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace Droplets

/-! ## 1. Oscillating integrals on intervals -/

section Amplitude

/-- **A monotonic amplitude** is a superposition of a constant and of the indicator functions of the intervals `[t, d]`, with
its Stieltjes measure as weight. If the integrals of `g` over all intervals in `[c, d]` are at most `K`, this bounds the
integral with the amplitude. -/
lemma amp_mono {c d : ℝ} (hcd : c ≤ d) {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ}
    (hK : ∀ u v, c ≤ u → u ≤ v → v ≤ d → ‖∫ l in u..v, g l‖ ≤ K) {a : ℝ → ℝ} (ha : MonotoneOn a (Icc c d)) :
    ∃ y ∈ Icc (a c) (a d), ‖∫ l in c..d, (a l : ℂ) * g l‖ ≤ (|y| + (a d - y)) * K := by
  classical
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK c c le_rfl le_rfl hcd)
  set pr : ℝ → ℝ := fun l => max c (min d l) with hpr
  have hprm : ∀ l, pr l ∈ Icc c d := fun l => ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
  have hpri : ∀ l ∈ Icc c d, pr l = l := fun l hl => by
    simp only [hpr]; rw [min_eq_right hl.2, max_eq_right hl.1]
  have hb : Monotone fun l => a (pr l) := fun x y hxy => ha (hprm x) (hprm y) (max_le_max le_rfl (min_le_min le_rfl hxy))
  set F := hb.stieltjesFunction with hF
  have hFv : ∀ l, F l = Function.rightLim (fun l => a (pr l)) l := fun l => rfl
  have hc := left_mem_Icc.2 hcd
  have hd := right_mem_Icc.2 hcd
  have hFd : F d = a d := by
    refine le_antisymm ?_ ?_
    · rw [hFv]
      refine (hb.rightLim_le (lt_add_one d)).trans (le_of_eq ?_)
      simp only [hpr]; rw [min_eq_left (by linarith), max_eq_right hcd]
    · rw [hFv]
      have := hb.le_rightLim (le_refl d)
      beta_reduce at this
      rwa [hpri d hd] at this
  have hFc : a c ≤ F c := by
    rw [hFv]
    have := hb.le_rightLim (le_refl c)
    beta_reduce at this
    rwa [hpri c hc] at this
  have hFcd : F c ≤ F d := F.mono hcd
  refine ⟨F c, ⟨hFc, hFcd.trans hFd.le⟩, ?_⟩
  set μ' := F.measure.restrict (Ioc c d) with hμ'
  set ν' := (volume : Measure ℝ).restrict (Ioc c d) with hν'
  have hfin : IsFiniteMeasure μ' := ⟨by
    rw [hμ', Measure.restrict_apply_univ, F.measure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hgi : Integrable g ν' := (hg.integrableOn_Icc (a := c) (b := d)).mono_set Ioc_subset_Icc_self
  -- the amplitude as a superposition
  have e1 : ∫ l in c..d, (a l : ℂ) * g l = ∫ l, ((F l : ℝ) : ℂ) * g l ∂ν' := by
    rw [intervalIntegral.integral_of_le hcd]
    refine integral_congr_ae ?_
    have h1 : ∀ᵐ l ∂ν', l ∈ Ioc c d := ae_restrict_mem measurableSet_Ioc
    have h2 : ∀ᵐ l ∂ν', l ∉ {x | ¬ ContinuousAt (fun l => a (pr l)) x} :=
      ae_restrict_of_ae (hb.countable_not_continuousAt.ae_notMem volume)
    filter_upwards [h1, h2] with l hl hl'
    have h3 : F l = a (pr l) := by
      have hl' : ContinuousAt (fun l => a (pr l)) l := not_not.1 hl'
      rw [hFv]
      exact _root_.rightLim_eq_of_tendsto (hl'.tendsto.mono_left nhdsWithin_le_nhds)
    rw [h3, hpri l ⟨hl.1.le, hl.2⟩]
  -- the indicator function of `t ≤ l`
  set θ : ℝ → ℝ → ℝ := fun l t => (Iic l).indicator (fun _ => (1 : ℝ)) t with hθ
  have hθ1 : ∀ {l t : ℝ}, t ≤ l → θ l t = 1 := fun {l t} h => indicator_of_mem (show t ∈ Iic l from h) _
  have hθ0 : ∀ {l t : ℝ}, ¬ t ≤ l → θ l t = 0 := fun {l t} h => indicator_of_notMem (show t ∉ Iic l from h) _
  have e2 : ∀ l ∈ Ioc c d, F l = F c + ∫ t, θ l t ∂μ' := fun l hl => by
    simp only [hθ]
    rw [integral_indicator measurableSet_Iic, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ,
      measureReal_def, hμ', Measure.restrict_apply measurableSet_Iic]
    have h1 : Iic l ∩ Ioc c d = Ioc c l := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hl.2⟩⟩
    rw [h1, F.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 (F.mono hl.1.le))]; ring
  have hint : Integrable (fun p : ℝ × ℝ => ((θ p.1 p.2 : ℝ) : ℂ) * g p.1) (ν'.prod μ') := by
    have h1 : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ * (1 : ℝ)) (ν'.prod μ') := hgi.norm.mul_prod (integrable_const _)
    refine Integrable.mono' h1 ?_ (Eventually.of_forall fun p => ?_)
    · have h2 : Measurable fun p : ℝ × ℝ => θ p.1 p.2 := by
        have h3 : (fun p : ℝ × ℝ => θ p.1 p.2) = fun p => if p.2 ≤ p.1 then 1 else 0 := by
          funext p; simp only [hθ, indicator, mem_Iic]
        rw [h3]; exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const measurable_const
      exact ((Complex.measurable_ofReal.comp h2).mul (hg.measurable.comp measurable_fst)).aestronglyMeasurable
    · rw [norm_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      by_cases h : p.2 ≤ p.1
      · rw [hθ1 h, abs_one]
      · rw [hθ0 h, abs_zero]; exact zero_le_one
  have e3 : ∫ l, ((F l : ℝ) : ℂ) * g l ∂ν' = (F c : ℂ) * ∫ l, g l ∂ν' +
      ∫ t, ∫ l, ((θ l t : ℝ) : ℂ) * g l ∂ν' ∂μ' := by
    rw [← integral_integral_swap hint, ← integral_const_mul, ← integral_add (hgi.const_mul _) hint.integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    rw [integral_mul_const, integral_complex_ofReal, e2 l hl]
    push_cast; ring
  have e4 : ∀ t ∈ Ioc c d, ∫ l, ((θ l t : ℝ) : ℂ) * g l ∂ν' = ∫ l in t..d, g l := fun t ht => by
    have h1 : (fun l => ((θ l t : ℝ) : ℂ) * g l) = (Ici t).indicator g := by
      funext l
      by_cases h : t ≤ l
      · rw [hθ1 h, indicator_of_mem (show l ∈ Ici t from h)]; simp
      · rw [hθ0 h, indicator_of_notMem (show l ∉ Ici t from h)]; simp
    have h2 : Ici t ∩ Ioc c d = Icc t d := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ht.1.trans_le h.1, h.2⟩⟩
    rw [h1, integral_indicator measurableSet_Ici, hν', Measure.restrict_restrict measurableSet_Ici, h2,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.2]
  have h5 : ‖∫ l, g l ∂ν'‖ ≤ K := by
    have := hK c d le_rfl hcd le_rfl
    rwa [intervalIntegral.integral_of_le hcd] at this
  have h6 : ‖∫ t, ∫ l, ((θ l t : ℝ) : ℂ) * g l ∂ν' ∂μ'‖ ≤ (a d - F c) * K := by
    have h7 := norm_integral_le_of_norm_le_const (μ := μ') (C := K)
      (f := fun t => ∫ l, ((θ l t : ℝ) : ℂ) * g l ∂ν') (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [e4 t ht]; exact hK t d ht.1.le ht.2 le_rfl)
    refine h7.trans (le_of_eq ?_)
    rw [hμ', measureReal_restrict_apply_univ, measureReal_def, F.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hFcd),
      hFd]; ring
  rw [e1, e3]
  calc _ ≤ |F c| * K + (a d - F c) * K := by
        refine (norm_add_le _ _).trans (add_le_add ?_ h6)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
    _ = _ := by ring

/-- **An amplitude of bounded variation** is a difference of two monotonic functions. -/
theorem amp_bv {c d : ℝ} (hcd : c ≤ d) {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ}
    (hK : ∀ u v, c ≤ u → u ≤ v → v ≤ d → ‖∫ l in u..v, g l‖ ≤ K) {a : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V)
    (ha : eVariationOn a (Icc c d) ≤ ENNReal.ofReal V) : ‖∫ l in c..d, (a l : ℂ) * g l‖ ≤ (|a c| + 3 * V) * K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK c c le_rfl le_rfl hcd)
  have hc := left_mem_Icc.2 hcd
  have hd := right_mem_Icc.2 hcd
  have hbv : BoundedVariationOn a (Icc c d) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
  have hl := hbv.locallyBoundedVariationOn
  set p : ℝ → ℝ := variationOnFromTo a (Icc c d) c with hp
  have hpm : MonotoneOn p (Icc c d) := variationOnFromTo.monotoneOn hl hc
  have hqm : MonotoneOn (p - a) (Icc c d) := variationOnFromTo.sub_self_monotoneOn hl hc
  have hpc : p c = 0 := variationOnFromTo.self _ _ _
  have hpd : p d ≤ V := by
    rw [hp, variationOnFromTo.eq_of_le _ _ hcd, inter_self]
    exact ENNReal.toReal_le_of_le_ofReal hV ha
  have hpd0 : 0 ≤ p d := by rw [← hpc]; exact hpm hc hd hcd
  have had : |a d - a c| ≤ V := by
    have h1 := (hbv.dist_le hd hc)
    rw [Real.dist_eq] at h1
    exact h1.trans (ENNReal.toReal_le_of_le_ofReal hV ha)
  obtain ⟨y, hy, h1⟩ := amp_mono hcd hg hK hpm
  obtain ⟨z, hz, h2⟩ := amp_mono hcd hg hK hqm
  have ip : ∀ {r : ℝ → ℝ}, MonotoneOn r (Icc c d) → IntervalIntegrable (fun l => (r l : ℂ) * g l) volume c d :=
    fun {r} hr => by
      have h3 : IntervalIntegrable r volume c d := by
        refine MonotoneOn.intervalIntegrable ?_
        rwa [uIcc_of_le hcd]
      have h4 : IntervalIntegrable (fun l => (r l : ℂ)) volume c d := ⟨h3.1.ofReal, h3.2.ofReal⟩
      exact h4.mul_continuousOn hg.continuousOn
  have h3 : ∫ l in c..d, (a l : ℂ) * g l = (∫ l in c..d, (p l : ℂ) * g l) - ∫ l in c..d, ((p - a) l : ℂ) * g l := by
    rw [← intervalIntegral.integral_sub (ip hpm) (ip hqm)]
    refine intervalIntegral.integral_congr fun l _ => ?_
    simp only [Pi.sub_apply]; push_cast; ring
  rw [h3]
  have hy0 : 0 ≤ y := by have := hy.1; rwa [hpc] at this
  have e1 : (|y| + (p d - y)) * K ≤ V * K :=
    mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hy0]; linarith) hK0
  have e2 : (|z| + ((p - a) d - z)) * K ≤ (|a c| + 2 * V) * K := by
    refine mul_le_mul_of_nonneg_right ?_ hK0
    have h4 := abs_le.1 had
    have h5 := hz.1
    simp only [Pi.sub_apply, hpc, zero_sub] at h5 ⊢
    have h6 := le_abs_self (a c)
    have h7 := neg_abs_le (a c)
    rcases le_total 0 z with h8 | h8
    · rw [abs_of_nonneg h8]; linarith [h4.1]
    · rw [abs_of_nonpos h8]; linarith [h4.1]
  calc _ ≤ V * K + (|a c| + 2 * V) * K := (norm_sub_le _ _).trans (add_le_add (h1.trans e1) (h2.trans e2))
    _ = _ := by ring

/-- The same for complex amplitudes. -/
theorem amp_bv_complex {c d : ℝ} (hcd : c ≤ d) {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ}
    (hK : ∀ u v, c ≤ u → u ≤ v → v ≤ d → ‖∫ l in u..v, g l‖ ≤ K) {a : ℝ → ℂ} {V : ℝ} (hV : 0 ≤ V)
    (ha : eVariationOn a (Icc c d) ≤ ENNReal.ofReal V) : ‖∫ l in c..d, a l * g l‖ ≤ 2 * (‖a c‖ + 3 * V) * K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK c c le_rfl le_rfl hcd)
  have hr : eVariationOn (fun l => (a l).re) (Icc c d) ≤ ENNReal.ofReal V := by
    have h1 : LipschitzOnWith 1 Complex.re univ := (LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← Complex.sub_re, Complex.dist_eq]
      exact Complex.abs_re_le_norm _).lipschitzOnWith
    have h2 := h1.comp_eVariationOn_le (g := a) (s := Icc c d) (mapsTo_univ _ _)
    rw [ENNReal.coe_one, one_mul] at h2
    exact h2.trans ha
  have hi : eVariationOn (fun l => (a l).im) (Icc c d) ≤ ENNReal.ofReal V := by
    have h1 : LipschitzOnWith 1 Complex.im univ := (LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← Complex.sub_im, Complex.dist_eq]
      exact Complex.abs_im_le_norm _).lipschitzOnWith
    have h2 := h1.comp_eVariationOn_le (g := a) (s := Icc c d) (mapsTo_univ _ _)
    rw [ENNReal.coe_one, one_mul] at h2
    exact h2.trans ha
  have b1 := amp_bv hcd hg hK hV hr
  have b2 := amp_bv hcd hg hK hV hi
  have ii : ∀ {r : ℝ → ℝ}, eVariationOn r (Icc c d) ≤ ENNReal.ofReal V →
      IntervalIntegrable (fun l => (r l : ℂ) * g l) volume c d := fun {r} hr => by
    have h0 : BoundedVariationOn r (Icc c d) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr
    obtain ⟨p, q, hp, hq, h1⟩ := h0.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
    have h3 : IntervalIntegrable r volume c d := by
      rw [h1]
      exact (MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le hcd])).sub
        (MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le hcd]))
    exact (show IntervalIntegrable (fun l => (r l : ℂ)) volume c d from ⟨h3.1.ofReal, h3.2.ofReal⟩).mul_continuousOn
      hg.continuousOn
  have h3 : ∫ l in c..d, a l * g l = (∫ l in c..d, ((a l).re : ℂ) * g l) + Complex.I * ∫ l in c..d, ((a l).im : ℂ) * g l := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (ii hr) ((ii hi).const_mul _)]
    refine intervalIntegral.integral_congr fun l _ => ?_
    nth_rewrite 1 [← Complex.re_add_im (a l)]
    ring
  rw [h3]
  calc _ ≤ (|(a c).re| + 3 * V) * K + 1 * ((|(a c).im| + 3 * V) * K) := by
        refine (norm_add_le _ _).trans (add_le_add b1 ?_)
        rw [norm_mul, Complex.norm_I]
        exact mul_le_mul_of_nonneg_left b2 zero_le_one
    _ ≤ (‖a c‖ + 3 * V) * K + 1 * ((‖a c‖ + 3 * V) * K) := by
        have := Complex.abs_re_le_norm (a c)
        have := Complex.abs_im_le_norm (a c)
        gcongr
    _ = _ := by ring

/-- A Lipschitz continuous function has bounded variation. -/
lemma variation_lip {c d : ℝ} (hcd : c ≤ d) {a : ℝ → ℂ} {C₀ : ℝ} (hC : 0 ≤ C₀)
    (ha : ∀ l ∈ Icc c d, ∀ l' ∈ Icc c d, ‖a l - a l'‖ ≤ C₀ * |l - l'|) :
    eVariationOn a (Icc c d) ≤ ENNReal.ofReal (C₀ * (d - c)) := by
  have h1 : LipschitzOnWith (Real.toNNReal C₀) a (Icc c d) := LipschitzOnWith.of_dist_le_mul fun l hl l' hl' => by
    rw [Real.coe_toNNReal _ hC, dist_eq_norm, Real.dist_eq]; exact ha l hl l' hl'
  have h2 := h1.comp_eVariationOn_le (g := id) (s := Icc c d) (mapsTo_id _)
  have h3 : eVariationOn (id : ℝ → ℝ) (Icc c d) ≤ ENNReal.ofReal (d - c) := by
    have h4 := (monotone_id.monotoneOn (Icc c d)).eVariationOn_eq (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd)
    rw [inter_self] at h4; exact h4.le
  rw [ENNReal.ofReal_mul hC]
  exact h2.trans (mul_le_mul_right h3 _)

end Amplitude

section VanDerCorput

/-- The phase `w q(l) + i k l`. -/
noncomputable def ph (q : ℝ → ℝ) (w : ℂ) (k : ℝ) (l : ℝ) : ℂ := w * (q l : ℂ) + Complex.I * (k * l)

lemma norm_exp_ph (q : ℝ → ℝ) (w : ℂ) (k l : ℝ) : ‖Complex.exp (ph q w k l)‖ = Real.exp (w.re * q l) := by
  rw [Complex.norm_exp, ph]; congr 1; simp

variable {q q' q'' : ℝ → ℝ} (h1 : ∀ l, HasDerivAt q (q' l) l) (h2 : ∀ l, HasDerivAt q' (q'' l) l)
  (h3 : Continuous q'')
include h1

lemma continuous_exp_ph (w : ℂ) (k : ℝ) : Continuous fun l => Complex.exp (ph q w k l) := by
  have hq : Continuous q := continuous_iff_continuousAt.2 fun l => (h1 l).continuousAt
  unfold ph; fun_prop

lemma hasDerivAt_ph (w : ℂ) (k l : ℝ) : HasDerivAt (ph q w k) (w * (q' l : ℂ) + Complex.I * k) l := by
  have e1 := ((h1 l).ofReal_comp).const_mul w
  have e2 : HasDerivAt (fun l : ℝ => Complex.I * ((k : ℂ) * (l : ℂ))) (Complex.I * k) l := by
    have := ((hasDerivAt_id l).ofReal_comp.const_mul (k : ℂ)).const_mul Complex.I
    simpa using this
  exact e1.add e2

/-- The integral of `q'' / r²` with `r = q' - m` of constant sign. -/
lemma integral_inv_sq_le (h2 : ∀ l, HasDerivAt q' (q'' l) l) (h3 : Continuous q'') {a b : ℝ} (hab : a ≤ b) {m s : ℝ}
    (hs : 0 < s) (hsgn : (∀ l ∈ Icc a b, s ≤ q' l - m) ∨ ∀ l ∈ Icc a b, q' l - m ≤ -s) :
    IntervalIntegrable (fun l => q'' l / (q' l - m) ^ 2) volume a b ∧
      ∫ l in a..b, q'' l / (q' l - m) ^ 2 ≤ 1 / s := by
  have hc1 : Continuous q' := continuous_iff_continuousAt.2 fun l => (h2 l).continuousAt
  have hu : ∀ l ∈ uIcc a b, l ∈ Icc a b := fun l hl => by rwa [uIcc_of_le hab] at hl
  have hr0 : ∀ l ∈ Icc a b, q' l - m ≠ 0 := fun l hl h => by
    rcases hsgn with h5 | h5
    · have := h5 l hl; linarith
    · have := h5 l hl; linarith
  have hGd : ∀ l ∈ uIcc a b, HasDerivAt (fun l => -(q' l - m)⁻¹) (q'' l / (q' l - m) ^ 2) l := by
    intro l hl
    have e2 : HasDerivAt (fun l => q' l - m) (q'' l) l := (h2 l).sub_const _
    exact ((e2.fun_inv (hr0 l (hu l hl))).fun_neg).congr_deriv (by ring)
  have hrc : ContinuousOn (fun l => q'' l / (q' l - m) ^ 2) (uIcc a b) :=
    ContinuousOn.div h3.continuousOn (((hc1.sub continuous_const).pow 2).continuousOn)
      fun l hl => pow_ne_zero 2 (hr0 l (hu l hl))
  refine ⟨hrc.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hrc.intervalIntegrable]
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  rcases hsgn with h | h
  · have e1 : (q' a - m)⁻¹ ≤ 1 / s := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hs (h a ha)
    have e2 : 0 ≤ (q' b - m)⁻¹ := inv_nonneg.2 (hs.le.trans (h b hb))
    linarith
  · have e1 : -(q' b - m)⁻¹ ≤ 1 / s := by
      rw [← inv_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le hs ?_
      have := h b hb; linarith
    have e2 : (q' a - m)⁻¹ ≤ 0 := inv_nonpos.2 (by have := h a ha; linarith)
    linarith

include h2

lemma hasDerivAt_quot {w p₀ : ℂ} {k : ℝ} (hp : w * p₀ = -(Complex.I * k)) {l : ℝ} (hl : (q' l : ℂ) - p₀ ≠ 0) :
    HasDerivAt (fun l => Complex.exp (ph q w k l) / ((q' l : ℂ) - p₀))
      (w * Complex.exp (ph q w k l) - Complex.exp (ph q w k l) * (q'' l : ℂ) / ((q' l : ℂ) - p₀) ^ 2) l := by
  have e1 := (hasDerivAt_ph h1 w k l).cexp
  have e2 : HasDerivAt (fun l => (q' l : ℂ) - p₀) (q'' l : ℂ) l := (h2 l).ofReal_comp.sub_const p₀
  refine (e1.fun_div e2 hl).congr_deriv ?_
  have e3 : w * (q' l : ℂ) + Complex.I * k = w * ((q' l : ℂ) - p₀) := by rw [mul_sub, hp]; ring
  rw [e3]
  generalize (q' l : ℂ) - p₀ = D at hl ⊢
  generalize Complex.exp (ph q w k l) = e
  generalize (q'' l : ℂ) = r
  field_simp

include h3

/-- Integration by parts away from the stationary point. -/
lemma vdc_parts {a b : ℝ} (hab : a ≤ b) {w p₀ : ℂ} {k : ℝ} (hp : w * p₀ = -(Complex.I * k))
    (hD0 : ∀ l ∈ Icc a b, (q' l : ℂ) - p₀ ≠ 0) :
    w * ∫ l in a..b, Complex.exp (ph q w k l) = Complex.exp (ph q w k b) / ((q' b : ℂ) - p₀) -
      Complex.exp (ph q w k a) / ((q' a : ℂ) - p₀) +
        ∫ l in a..b, Complex.exp (ph q w k l) * (q'' l : ℂ) / ((q' l : ℂ) - p₀) ^ 2 := by
  have hc1 : Continuous q' := continuous_iff_continuousAt.2 fun l => (h2 l).continuousAt
  have hu : ∀ l ∈ uIcc a b, l ∈ Icc a b := fun l hl => by rwa [uIcc_of_le hab] at hl
  have hce := continuous_exp_ph h1 w k
  have hcD : Continuous fun l => (q' l : ℂ) - p₀ := (Complex.continuous_ofReal.comp hc1).sub continuous_const
  have hgc : ContinuousOn (fun l => Complex.exp (ph q w k l) * (q'' l : ℂ) / ((q' l : ℂ) - p₀) ^ 2) (uIcc a b) := by
    have c1 : Continuous fun l => Complex.exp (ph q w k l) * (q'' l : ℂ) :=
      hce.mul (Complex.continuous_ofReal.comp h3)
    have c2 : Continuous fun l => ((q' l : ℂ) - p₀) ^ 2 := hcD.pow 2
    exact c1.continuousOn.div c2.continuousOn fun l hl => pow_ne_zero 2 (hD0 l (hu l hl))
  have i1 : IntervalIntegrable (fun l => w * Complex.exp (ph q w k l)) volume a b :=
    (continuous_const.mul hce).intervalIntegrable _ _
  have i2 := hgc.intervalIntegrable (μ := volume)
  have i3 : IntervalIntegrable (fun l => w * Complex.exp (ph q w k l) -
      Complex.exp (ph q w k l) * (q'' l : ℂ) / ((q' l : ℂ) - p₀) ^ 2) volume a b := i1.sub i2
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun l hl => hasDerivAt_quot h1 h2 hp (hD0 l (hu l hl))) i3
  have h6 := intervalIntegral.integral_sub i1 i2
  have h7 : ∫ l in a..b, w * Complex.exp (ph q w k l) = w * ∫ l in a..b, Complex.exp (ph q w k l) :=
    intervalIntegral.integral_const_mul _ _
  rw [← h7]
  linear_combination h5 - h6

/-- **Away from the stationary point.** -/
lemma vdc_away {a b : ℝ} (hab : a ≤ b) (h4 : ∀ l ∈ Icc a b, 0 ≤ q'' l) {w : ℂ} (hw : w ≠ 0) {B : ℝ}
    (hB : ∀ l ∈ Icc a b, w.re * q l ≤ B) {k s : ℝ} (hs : 0 < s)
    (hsgn : (∀ l ∈ Icc a b, s ≤ q' l - (-(Complex.I * k) / w).re) ∨
      ∀ l ∈ Icc a b, q' l - (-(Complex.I * k) / w).re ≤ -s) :
    ‖∫ l in a..b, Complex.exp (ph q w k l)‖ ≤ 3 * Real.exp B / (‖w‖ * s) := by
  have hp : w * (-(Complex.I * k) / w) = -(Complex.I * k) := by field_simp
  generalize -(Complex.I * (k : ℂ)) / w = p₀ at hp hsgn
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨i1, h7⟩ := integral_inv_sq_le h1 h2 h3 hab hs hsgn
  have hrne : ∀ l ∈ Icc a b, s ≤ |q' l - p₀.re| := by
    intro l hl
    rcases hsgn with h | h
    · exact (h l hl).trans (le_abs_self _)
    · have h5 := h l hl
      rw [abs_of_nonpos (by linarith)]; linarith
  have hDr : ∀ l, |q' l - p₀.re| ≤ ‖(q' l : ℂ) - p₀‖ := fun l => by
    have h5 := Complex.abs_re_le_norm ((q' l : ℂ) - p₀)
    rwa [Complex.sub_re, Complex.ofReal_re] at h5
  have hDs : ∀ l ∈ Icc a b, s ≤ ‖(q' l : ℂ) - p₀‖ := fun l hl => (hrne l hl).trans (hDr l)
  have hD0 : ∀ l ∈ Icc a b, (q' l : ℂ) - p₀ ≠ 0 := fun l hl h => by
    have := hDs l hl; rw [h, norm_zero] at this; linarith
  have hFle : ∀ l ∈ Icc a b, ‖Complex.exp (ph q w k l) / ((q' l : ℂ) - p₀)‖ ≤ Real.exp B / s := fun l hl => by
    rw [norm_div, norm_exp_ph]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (hB l hl)) hs (hDs l hl)
  have h8 : ‖∫ l in a..b, Complex.exp (ph q w k l) * (q'' l : ℂ) / ((q' l : ℂ) - p₀) ^ 2‖ ≤ Real.exp B * (1 / s) := by
    have e1 : ‖∫ l in a..b, Complex.exp (ph q w k l) * (q'' l : ℂ) / ((q' l : ℂ) - p₀) ^ 2‖ ≤
        ∫ l in a..b, Real.exp B * (q'' l / (q' l - p₀.re) ^ 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall fun l hl => ?_) (i1.const_mul _)
      have hl' : l ∈ Icc a b := ⟨hl.1.le, hl.2⟩
      rw [norm_div, norm_mul, norm_exp_ph, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h4 l hl'), norm_pow,
        mul_div_assoc]
      have e2 : (q' l - p₀.re) ^ 2 ≤ ‖(q' l : ℂ) - p₀‖ ^ 2 := by
        rw [← sq_abs (q' l - p₀.re)]; exact pow_le_pow_left₀ (abs_nonneg _) (hDr l) 2
      have e3 : 0 < (q' l - p₀.re) ^ 2 := by
        rw [← sq_abs]; exact pow_pos (hs.trans_le (hrne l hl')) 2
      exact mul_le_mul (Real.exp_le_exp.2 (hB l hl')) (div_le_div_of_nonneg_left (h4 l hl') e3 e2)
        (div_nonneg (h4 l hl') (sq_nonneg _)) (Real.exp_pos _).le
    refine e1.trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
  have h10 : ‖w‖ * ‖∫ l in a..b, Complex.exp (ph q w k l)‖ ≤ 3 * Real.exp B / s := by
    rw [← norm_mul, vdc_parts h1 h2 h3 hab hp hD0]
    calc _ ≤ Real.exp B / s + Real.exp B / s + Real.exp B * (1 / s) :=
          (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (hFle b (right_mem_Icc.2 hab)) (hFle a (left_mem_Icc.2 hab)))) h8)
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  calc _ = (‖w‖ * ‖∫ l in a..b, Complex.exp (ph q w k l)‖) * s := by ring
    _ ≤ 3 * Real.exp B / s * s := mul_le_mul_of_nonneg_right h10 hs.le
    _ = _ := by field_simp

omit h1 h2 h3 in
/-- A continuous monotone function crosses a level once. -/
lemma exists_cross {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn g (Icc a b)) (hm : MonotoneOn g (Icc a b))
    (c₀ : ℝ) : ∃ c ∈ Icc a b, (c = a ∨ ∀ l ∈ Icc a c, g l ≤ c₀) ∧ (c = b ∨ ∀ l ∈ Icc c b, c₀ ≤ g l) := by
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  rcases le_total c₀ (g a) with h | h
  · exact ⟨a, ha, Or.inl rfl, Or.inr fun l hl => h.trans (hm ha hl hl.1)⟩
  rcases le_total (g b) c₀ with h' | h'
  · exact ⟨b, hb, Or.inr fun l hl => (hm hl hb hl.2).trans h', Or.inl rfl⟩
  obtain ⟨c, hc', h5⟩ := intermediate_value_Icc hab hc ⟨h, h'⟩
  refine ⟨c, hc', Or.inr fun l hl => ?_, Or.inr fun l hl => ?_⟩
  · rw [← h5]; exact hm ⟨hl.1, hl.2.trans hc'.2⟩ hc' hl.2
  · rw [← h5]; exact hm hc' ⟨hc'.1.trans hl.1, hl.2⟩ hl.1

/-- **Van der Corput's bound with plane waves.** If `q'' ≥ ν₀ > 0` on the interval and `Re w q ≤ B` there, then
`|∫ e^(w q(l) + i k l) dl| ≤ C |w|^(-1/2)` for every real `k`, with `C = (6 + 2/ν₀) e^B`. -/
theorem vdc {a b : ℝ} (hab : a ≤ b) {ν₀ : ℝ} (hν : 0 < ν₀) (h4 : ∀ l ∈ Icc a b, ν₀ ≤ q'' l) {w : ℂ} (hw : w ≠ 0)
    {B : ℝ} (hB : ∀ l ∈ Icc a b, w.re * q l ≤ B) (k : ℝ) :
    ‖∫ l in a..b, Complex.exp (ph q w k l)‖ ≤ (6 + 2 / ν₀) * Real.exp B / Real.sqrt ‖w‖ := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  set R := Real.sqrt ‖w‖ with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 hw0
  have hRR : R * R = ‖w‖ := Real.mul_self_sqrt hw0.le
  set s := 1 / R with hs
  have hs0 : 0 < s := by positivity
  have hws : ‖w‖ * s = R := by rw [hs, ← hRR]; field_simp
  have hc1 : Continuous q' := continuous_iff_continuousAt.2 fun l => (h2 l).continuousAt
  have hm : MonotoneOn q' (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hc1.continuousOn
      (fun l _ => (h2 l).differentiableAt.differentiableWithinAt) fun l hl => ?_
    rw [(h2 l).deriv]; exact hν.le.trans (h4 l (interior_subset hl))
  set m := (-(Complex.I * k) / w).re with hm'
  obtain ⟨c₁, hc₁, h5, h6⟩ := exists_cross hab hc1.continuousOn hm (m - s)
  have hsub : Icc c₁ b ⊆ Icc a b := Icc_subset_Icc hc₁.1 le_rfl
  obtain ⟨c₂, hc₂, h7, h8⟩ := exists_cross hc₁.2 (hc1.continuousOn.mono hsub) (hm.mono hsub) (m + s)
  have hce := continuous_exp_ph h1 w k
  have hE := Real.exp_pos B
  -- the three pieces
  have b1 : ‖∫ l in a..c₁, Complex.exp (ph q w k l)‖ ≤ 3 * Real.exp B / R := by
    rcases h5 with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]; positivity
    · have hs1 : Icc a c₁ ⊆ Icc a b := Icc_subset_Icc le_rfl hc₁.2
      have := vdc_away h1 h2 h3 hc₁.1 (fun l hl => hν.le.trans (h4 l (hs1 hl))) hw (fun l hl => hB l (hs1 hl))
        (k := k) hs0 (Or.inr fun l hl => by have := h l hl; linarith)
      rwa [hws] at this
  have b3 : ‖∫ l in c₂..b, Complex.exp (ph q w k l)‖ ≤ 3 * Real.exp B / R := by
    rcases h8 with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]; positivity
    · have hs1 : Icc c₂ b ⊆ Icc a b := Icc_subset_Icc (hc₁.1.trans hc₂.1) le_rfl
      have := vdc_away h1 h2 h3 hc₂.2 (fun l hl => hν.le.trans (h4 l (hs1 hl))) hw (fun l hl => hB l (hs1 hl))
        (k := k) hs0 (Or.inl fun l hl => by have := h l hl; linarith)
      rwa [hws] at this
  have b2 : ‖∫ l in c₁..c₂, Complex.exp (ph q w k l)‖ ≤ 2 / ν₀ * Real.exp B / R := by
    rcases hc₂.1.eq_or_lt with h | h
    · rw [← h, intervalIntegral.integral_same, norm_zero]; positivity
    · have e1 : m - s ≤ q' c₁ := by
        rcases h6 with h' | h'
        · exact absurd (h' ▸ h) (not_lt.2 hc₂.2)
        · exact h' c₁ ⟨le_rfl, hc₁.2⟩
      have e2 : q' c₂ ≤ m + s := by
        rcases h7 with h' | h'
        · exact absurd (h'.symm ▸ h) (lt_irrefl _)
        · exact h' c₂ ⟨hc₂.1, le_rfl⟩
      have e3 : ν₀ * (c₂ - c₁) ≤ q' c₂ - q' c₁ := by
        refine (convex_Icc c₁ c₂).mul_sub_le_image_sub_of_le_deriv hc1.continuousOn
          (fun l _ => (h2 l).differentiableAt.differentiableWithinAt) (fun l hl => ?_) c₁
          (left_mem_Icc.2 h.le) c₂ (right_mem_Icc.2 h.le) h.le
        rw [(h2 l).deriv]
        have := interior_subset hl
        exact h4 l ⟨hc₁.1.trans this.1, this.2.trans hc₂.2⟩
      have e4 : c₂ - c₁ ≤ 2 * s / ν₀ := by rw [le_div_iff₀ hν]; linarith
      have e5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₁) (b := c₂) (C := Real.exp B)
        (f := fun l => Complex.exp (ph q w k l)) (fun l hl => by
          rw [uIoc_of_le h.le] at hl
          rw [norm_exp_ph]
          exact Real.exp_le_exp.2 (hB l ⟨hc₁.1.trans hl.1.le, hl.2.trans hc₂.2⟩))
      rw [abs_of_nonneg (by linarith)] at e5
      refine e5.trans ((mul_le_mul_of_nonneg_left e4 hE.le).trans (le_of_eq ?_))
      rw [hs]; ring
  have hsplit : ∫ l in a..b, Complex.exp (ph q w k l) = (∫ l in a..c₁, Complex.exp (ph q w k l)) +
      (∫ l in c₁..c₂, Complex.exp (ph q w k l)) + ∫ l in c₂..b, Complex.exp (ph q w k l) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hce.intervalIntegrable _ _) (hce.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hce.intervalIntegrable _ _) (hce.intervalIntegrable _ _)]
  rw [hsplit]
  calc _ ≤ 3 * Real.exp B / R + 2 / ν₀ * Real.exp B / R + 3 * Real.exp B / R :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)
    _ = _ := by ring

/-- **The same bound with an amplitude** `A` of bounded variation. The amplitude is a superposition of the
constant and of indicator functions of intervals, so that the bound for `A = 1` on all intervals gives this one. -/
theorem vdc_bv {a b : ℝ} (hab : a ≤ b) {ν₀ : ℝ} (hν : 0 < ν₀) (h4 : ∀ l ∈ Icc a b, ν₀ ≤ q'' l)
    {w : ℂ} (hw : w ≠ 0) {B : ℝ} (hB : ∀ l ∈ Icc a b, w.re * q l ≤ B) (k : ℝ) {A : ℝ → ℂ} {V : ℝ} (hV : 0 ≤ V)
    (hA : eVariationOn A (Icc a b) ≤ ENNReal.ofReal V) : ‖∫ l in a..b, A l * Complex.exp (ph q w k l)‖ ≤
      2 * (‖A a‖ + 3 * V) * ((6 + 2 / ν₀) * Real.exp B / Real.sqrt ‖w‖) :=
  amp_bv_complex hab (continuous_exp_ph h1 w k) (fun u v hu huv hv => by
    have hs : Icc u v ⊆ Icc a b := Icc_subset_Icc hu hv
    exact vdc h1 h2 h3 huv hν (fun l hl => h4 l (hs hl)) hw (fun l hl => hB l (hs hl)) k) hV hA

omit h1 h2 h3 in
/-- An integral over an interval of any kind is an integral between two points. -/
lemma exists_interval {J : Set ℝ} (hJ : J.OrdConnected) {c d : ℝ} (hcd : c ≤ d) (g : ℝ → ℂ) :
    ∃ a b, c ≤ a ∧ a ≤ b ∧ b ≤ d ∧ ∫ l in J ∩ Icc c d, g l = ∫ l in a..b, g l := by
  set K := J ∩ Icc c d with hK
  rcases K.eq_empty_or_nonempty with h | hne
  · exact ⟨c, c, le_rfl, le_rfl, hcd, by rw [h]; simp⟩
  have hKc : K.OrdConnected := hJ.inter ordConnected_Icc
  have hbb : BddBelow K := ⟨c, fun x hx => hx.2.1⟩
  have hba : BddAbove K := ⟨d, fun x hx => hx.2.2⟩
  have h1 : c ≤ sInf K := le_csInf hne fun x hx => hx.2.1
  have h2 : sSup K ≤ d := csSup_le hne fun x hx => hx.2.2
  have h3 : sInf K ≤ sSup K := csInf_le_csSup hne hbb hba
  refine ⟨sInf K, sSup K, h1, h3, h2, ?_⟩
  rw [intervalIntegral.integral_of_le h3]
  refine setIntegral_congr_set ?_
  have h4 : Ioo (sInf K) (sSup K) ⊆ K := by
    intro x hx
    obtain ⟨y, hy, h5⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨z, hz, h6⟩ := exists_lt_of_lt_csSup hne hx.2
    exact hKc.out hy hz ⟨h5.le, h6.le⟩
  have h5 : K ⊆ Icc (sInf K) (sSup K) := fun x hx => ⟨csInf_le hbb hx, le_csSup hba hx⟩
  have h6 : (Icc (sInf K) (sSup K) : Set ℝ) =ᵐ[volume] Ioo (sInf K) (sSup K) := Ioo_ae_eq_Icc.symm
  have h7 : K =ᵐ[volume] Ioo (sInf K) (sSup K) := by
    filter_upwards [h6] with x hx
    exact ⟨fun h => hx.1 (h5 h), fun h => h4 h⟩
  exact h7.trans Ioo_ae_eq_Ioc

end VanDerCorput

/-! ## 2. The Gaussian integral over a window -/

section Rays

/-- The integral of an analytic function along a segment. -/
lemma integral_segment {f F : ℂ → ℂ} {r : ℝ} (hF : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt F (f z) z) (hf : Continuous f)
    {p e : ℂ} {a b : ℝ} (hab : a ≤ b) (hseg : ∀ s ∈ Icc a b, p + s * e ∈ ball (0 : ℂ) r) :
    ∫ s in a..b, f (p + s * e) * e = F (p + b * e) - F (p + a * e) := by
  have h1 : ∀ s ∈ uIcc a b, HasDerivAt (fun s : ℝ => F (p + s * e)) (f (p + s * e) * e) s := fun s hs => by
    rw [uIcc_of_le hab] at hs
    have h2 : HasDerivAt (fun s : ℝ => p + (s : ℂ) * e) e s := by
      have := (((hasDerivAt_id s).ofReal_comp).mul_const e).const_add p
      simpa using this
    exact (hF _ (hseg s hs)).comp s h2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- **Cauchy's theorem for a parallelogram** with the corners `0`, `δ`, `δ + S e`, `S e`. -/
lemma parallelogram {f : ℂ → ℂ} (hf : Differentiable ℂ f) {δ S : ℝ} (hδ : 0 ≤ δ) (hS : 0 ≤ S) (e : ℂ) :
    (∫ x in (0 : ℝ)..δ, f x) + ∫ s in (0 : ℝ)..S, f (δ + s * e) * e =
      (∫ s in (0 : ℝ)..S, f (s * e) * e) + ∫ x in (0 : ℝ)..δ, f (x + S * e) := by
  set r := δ + S * ‖e‖ + 1 with hr
  obtain ⟨F, hF⟩ := (hf.differentiableOn (s := ball (0 : ℂ) r)).isExactOn_ball
  have hSe : 0 ≤ S * ‖e‖ := mul_nonneg hS (norm_nonneg _)
  have hmem : ∀ x ∈ Icc (0 : ℝ) δ, ∀ s ∈ Icc (0 : ℝ) S, (x : ℂ) + s * e ∈ ball (0 : ℂ) r := fun x hx s hs => by
    rw [mem_ball_zero_iff]
    calc ‖(x : ℂ) + s * e‖ ≤ ‖(x : ℂ)‖ + ‖(s : ℂ) * e‖ := norm_add_le _ _
      _ = x + s * ‖e‖ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1,
            abs_of_nonneg hs.1]
      _ ≤ δ + S * ‖e‖ := add_le_add hx.2 (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _))
      _ < r := by rw [hr]; linarith
  have h0δ := left_mem_Icc.2 hδ
  have h0S := left_mem_Icc.2 hS
  have i1 := integral_segment hF hf.continuous (p := 0) (e := 1) hδ fun x hx => by
    have := hmem x hx 0 h0S; simpa using this
  have i2 := integral_segment hF hf.continuous (p := δ) (e := e) hS fun s hs => hmem δ (right_mem_Icc.2 hδ) s hs
  have i3 := integral_segment hF hf.continuous (p := 0) (e := e) hS fun s hs => by
    have := hmem 0 h0δ s hs; simpa using this
  have i4 := integral_segment hF hf.continuous (p := S * e) (e := 1) hδ fun x hx => by
    have := hmem x hx S (right_mem_Icc.2 hS)
    rw [mul_one, add_comm]; exact this
  simp only [mul_one, zero_add, Complex.ofReal_zero, zero_mul, add_zero] at i1 i2 i3 i4
  have i4' : ∫ x in (0 : ℝ)..δ, f (x + S * e) = F (S * e + δ) - F (S * e) := by
    rw [← i4]; exact intervalIntegral.integral_congr fun x _ => by rw [add_comm]
  rw [i1, i2, i3, i4', add_comm (δ : ℂ) (S * e)]
  ring

/-- The square root `(-w)^(1/2)` for `Re w ≤ |w|/2`: its square is `-w`, and its real part is at least half its modulus. -/
lemma sqrt_facts {w : ℂ} (hw0 : 0 < ‖w‖) (hw : w.re ≤ ‖w‖ / 2) : ((-w) ^ (1 / 2 : ℂ)) ^ 2 = -w ∧
    ‖(-w) ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ ∧ Real.sqrt ‖w‖ / 2 ≤ ((-w) ^ (1 / 2 : ℂ)).re := by
  have hwne : w ≠ 0 := norm_pos_iff.1 hw0
  set S : ℂ := (-w) ^ (1 / 2 : ℂ) with hSdef
  have hS2 : S ^ 2 = -w := by
    rw [hSdef, ← Complex.cpow_nat_mul]
    norm_num
  have hSn : ‖S‖ = Real.sqrt ‖w‖ := by
    have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hSdef, e2, Complex.norm_cpow_real, norm_neg, Real.sqrt_eq_rpow]
  refine ⟨hS2, hSn, ?_⟩
  -- the real part is nonnegative
  have hre : 0 ≤ S.re := by
    rw [hSdef, Complex.cpow_def_of_ne_zero (neg_ne_zero.2 hwne), Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    · have h1 : (Complex.log (-w) * (1 / 2)).im = (-w).arg / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]; ring
      rw [h1]; have := Complex.neg_pi_lt_arg (-w); linarith
    · have h1 : (Complex.log (-w) * (1 / 2)).im = (-w).arg / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]; ring
      rw [h1]; have := Complex.arg_le_pi (-w); linarith
  -- and its square is `(|w| - Re w) / 2`
  have h1 : S.re ^ 2 - S.im ^ 2 = -w.re := by
    have := congrArg Complex.re hS2
    rw [sq, Complex.mul_re, Complex.neg_re] at this
    linarith [sq S.re, sq S.im]
  have h2 : S.re ^ 2 + S.im ^ 2 = ‖w‖ := by
    have h3 : ‖S‖ ^ 2 = S.re ^ 2 + S.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← h3, hSn, Real.sq_sqrt hw0.le]
  refine (abs_le_of_sq_le_sq' ?_ hre).2
  rw [div_pow, Real.sq_sqrt hw0.le]
  linarith

/-- **The Gaussian function with a complex exponent.** The tails of its integral are taken along the rays on which it
decays. For `ν > 0`, `Re w ≤ |w|/2` and `½ ν Re w δ² ≤ M`
`|∫_(-δ)^δ e^(½ ν w x²) dx - (2π/ν)^(1/2) (-w)^(-1/2)| ≤ 4 e^M / (ν δ |w|)`. -/
theorem gauss_window {ν δ M : ℝ} (hν : 0 < ν) (hδ : 0 < δ) {w : ℂ} (hw0 : 0 < ‖w‖) (hw : w.re ≤ ‖w‖ / 2)
    (hM : ν / 2 * w.re * δ ^ 2 ≤ M) :
    ‖(∫ x in (-δ)..δ, Complex.exp (w * ((ν / 2 * x ^ 2 : ℝ) : ℂ))) -
      ((Real.sqrt (2 * Real.pi / ν) : ℝ) : ℂ) / (-w) ^ (1 / 2 : ℂ)‖ ≤ 4 * Real.exp M / (ν * δ * ‖w‖) := by
  obtain ⟨hS2, hSn, hSre⟩ := sqrt_facts hw0 hw
  set S₀ : ℂ := (-w) ^ (1 / 2 : ℂ) with hS₀
  set R := Real.sqrt ‖w‖ with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 hw0
  have hRR : R ^ 2 = ‖w‖ := Real.sq_sqrt hw0.le
  have hS0 : S₀ ≠ 0 := norm_pos_iff.1 (by rw [hSn]; exact hR0)
  -- the direction of the ray
  set e : ℂ := (R : ℂ) / S₀ with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_div, hSn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0, div_self hR0.ne']
  have hwe : w * e = -(R * S₀) := by
    have h1 : w = -S₀ ^ 2 := by rw [hS2, neg_neg]
    rw [he]; nth_rewrite 1 [h1]; field_simp
  have hwee : w * e ^ 2 = -(‖w‖ : ℂ) := by
    have h1 : w * e ^ 2 = (w * e) * e := by ring
    rw [h1, hwe, he, ← hRR]; push_cast; field_simp
  have hwer : (w * e).re ≤ -(‖w‖ / 2) := by
    rw [hwe, Complex.neg_re, Complex.re_ofReal_mul]
    have h1 := mul_le_mul_of_nonneg_left hSre hR0.le
    have h2 : R * (R / 2) = ‖w‖ / 2 := by rw [← hRR]; ring
    linarith
  set f : ℂ → ℂ := fun z => Complex.exp (w * (ν / 2) * z ^ 2) with hf
  have hfd : Differentiable ℂ f := by simp only [hf]; fun_prop
  -- the modulus on the rays
  have hre : ∀ x s : ℝ, 0 ≤ x → 0 ≤ s → (w * (ν / 2) * ((x : ℂ) + s * e) ^ 2).re ≤
      ν / 2 * w.re * x ^ 2 - ν / 2 * x * ‖w‖ * s - ν / 2 * ‖w‖ * s ^ 2 := by
    intro x s hx hs
    have h1 : w * (ν / 2) * ((x : ℂ) + s * e) ^ 2 =
        ((ν / 2 * x ^ 2 : ℝ) : ℂ) * w + ((ν * x * s : ℝ) : ℂ) * (w * e) + ((ν / 2 * s ^ 2 : ℝ) : ℂ) * (w * e ^ 2) := by
      push_cast; ring
    rw [h1, hwee, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.neg_re, Complex.ofReal_re]
    have h2 := mul_le_mul_of_nonneg_left hwer (show 0 ≤ ν * x * s by positivity)
    nlinarith
  set c := ν / 2 * ‖w‖ with hc
  have hc0 : 0 < c := by positivity
  -- one half of the window
  have hhalf : ∀ T : ℝ, 0 ≤ T → ‖(∫ x in (0 : ℝ)..δ, f x) - e * ((∫ s in (0 : ℝ)..T, Real.exp (-c * s ^ 2) : ℝ) : ℂ)‖ ≤
      2 * Real.exp M / (ν * δ * ‖w‖) + δ * Real.exp (c * δ ^ 2 - c * T ^ 2) := by
    intro T hT
    have h1 := parallelogram hfd hδ.le hT e
    have h2 : ∫ s in (0 : ℝ)..T, f (s * e) * e = e * ((∫ s in (0 : ℝ)..T, Real.exp (-c * s ^ 2) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have h3 : w * (ν / 2) * ((s : ℂ) * e) ^ 2 = ((-c * s ^ 2 : ℝ) : ℂ) := by
        have h4 : w * (ν / 2) * ((s : ℂ) * e) ^ 2 = (ν / 2) * s ^ 2 * (w * e ^ 2) := by ring
        rw [h4, hwee, hc]; push_cast; ring
      simp only [hf]
      rw [h3, Complex.ofReal_exp]; ring
    rw [h2] at h1
    have h3 : ‖∫ s in (0 : ℝ)..T, f (δ + s * e) * e‖ ≤ 2 * Real.exp M / (ν * δ * ‖w‖) := by
      set k := ν / 2 * δ * ‖w‖ with hk
      have hk0 : 0 < k := by positivity
      have h4 : ‖∫ s in (0 : ℝ)..T, f (δ + s * e) * e‖ ≤ ∫ s in (0 : ℝ)..T, Real.exp M * Real.exp (-k * s) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hT (Eventually.of_forall fun s hs => ?_)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        rw [norm_mul, hen, mul_one, Complex.norm_exp, ← Real.exp_add]
        refine Real.exp_le_exp.2 ((hre δ s hδ.le hs.1.le).trans ?_)
        have : 0 ≤ c * s ^ 2 := by positivity
        rw [hk]; linarith
      refine h4.trans ?_
      have h5 : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s => -(Real.exp M / k) * Real.exp (-k * s))
          (Real.exp M * Real.exp (-k * s)) s := fun s _ => by
        have h6 := ((hasDerivAt_id s).const_mul (-k)).exp.const_mul (-(Real.exp M / k))
        refine h6.congr_deriv ?_
        simp only [id]; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h5 (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have h6 : 0 < Real.exp M / k * Real.exp (-k * T) := by positivity
      have h7 : 2 * Real.exp M / (ν * δ * ‖w‖) = Real.exp M / k := by rw [hk]; field_simp
      rw [h7, mul_zero, Real.exp_zero]; linarith
    have h4 : ‖∫ x in (0 : ℝ)..δ, f (x + T * e)‖ ≤ δ * Real.exp (c * δ ^ 2 - c * T ^ 2) := by
      have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
        (C := Real.exp (c * δ ^ 2 - c * T ^ 2)) (f := fun x : ℝ => f (x + T * e)) fun x hx => by
          rw [uIoc_of_le hδ.le] at hx
          rw [Complex.norm_exp]
          refine Real.exp_le_exp.2 ((hre x T hx.1.le hT).trans ?_)
          have h6 : ν / 2 * w.re * x ^ 2 ≤ c * δ ^ 2 := by
            have h7 : w.re ≤ ‖w‖ := Complex.re_le_norm w
            have h8 : x ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hx.1.le hx.2 2
            calc ν / 2 * w.re * x ^ 2 ≤ ν / 2 * ‖w‖ * x ^ 2 := by gcongr
              _ ≤ ν / 2 * ‖w‖ * δ ^ 2 := by gcongr
          have h7 : 0 ≤ ν / 2 * x * ‖w‖ * T := by have := hx.1.le; positivity
          linarith
      rw [sub_zero, abs_of_pos hδ] at h5
      linarith
    have h5 : (∫ x in (0 : ℝ)..δ, f x) - e * ((∫ s in (0 : ℝ)..T, Real.exp (-c * s ^ 2) : ℝ) : ℂ) =
        (∫ x in (0 : ℝ)..δ, f (x + T * e)) - ∫ s in (0 : ℝ)..T, f (δ + s * e) * e := by linear_combination h1
    rw [h5]
    refine (norm_sub_le _ _).trans ?_
    linarith
  -- the end of the ray goes to infinity
  have hlim : ‖(∫ x in (0 : ℝ)..δ, f x) - e * ((Real.sqrt (Real.pi / c) / 2 : ℝ) : ℂ)‖ ≤ 2 * Real.exp M / (ν * δ * ‖w‖) := by
    have h1 : Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..T, Real.exp (-c * s ^ 2)) atTop (𝓝 (Real.sqrt (Real.pi / c) / 2)) := by
      rw [← integral_gaussian_Ioi]
      exact intervalIntegral_tendsto_integral_Ioi 0 (integrable_exp_neg_mul_sq hc0).integrableOn tendsto_id
    have h2 : Tendsto (fun T : ℝ => ‖(∫ x in (0 : ℝ)..δ, f x) - e * ((∫ s in (0 : ℝ)..T, Real.exp (-c * s ^ 2) : ℝ) : ℂ)‖) atTop
        (𝓝 ‖(∫ x in (0 : ℝ)..δ, f x) - e * ((Real.sqrt (Real.pi / c) / 2 : ℝ) : ℂ)‖) :=
      ((((Complex.continuous_ofReal.tendsto _).comp h1).const_mul e).const_sub _).norm
    have h3 : Tendsto (fun T : ℝ => 2 * Real.exp M / (ν * δ * ‖w‖) + δ * Real.exp (c * δ ^ 2 - c * T ^ 2)) atTop
        (𝓝 (2 * Real.exp M / (ν * δ * ‖w‖) + δ * 0)) := by
      refine tendsto_const_nhds.add (Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_))
      have h4 : Tendsto (fun T : ℝ => c * T ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).const_mul_atTop hc0
      have h5 := tendsto_atBot_add_const_left atTop (c * δ ^ 2) (tendsto_neg_atTop_atBot.comp h4)
      exact h5.congr fun T => by simp only [Function.comp_apply]; ring
    rw [mul_zero, add_zero] at h3
    exact le_of_tendsto_of_tendsto h2 h3 ((eventually_ge_atTop 0).mono fun T hT => hhalf T hT)
  -- both halves
  have hff : ∀ x : ℝ, Complex.exp (w * ((ν / 2 * x ^ 2 : ℝ) : ℂ)) = f x := fun x => by
    simp only [hf]; congr 1; push_cast; ring
  have hfc : Continuous fun x : ℝ => f x := hfd.continuous.comp Complex.continuous_ofReal
  have h1 : ∫ x in (-δ)..δ, Complex.exp (w * ((ν / 2 * x ^ 2 : ℝ) : ℂ)) = 2 * ∫ x in (0 : ℝ)..δ, f x := by
    simp only [hff]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable (-δ) 0) (hfc.intervalIntegrable 0 δ)]
    have h2 : ∫ x in (-δ)..0, f x = ∫ x in (0 : ℝ)..δ, f x := by
      have h3 := intervalIntegral.integral_comp_neg (a := 0) (b := δ) fun x : ℝ => f x
      rw [neg_zero] at h3
      rw [← h3]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hf]; push_cast; rw [neg_sq]
    rw [h2]; ring
  have h2 : ((Real.sqrt (2 * Real.pi / ν) : ℝ) : ℂ) / S₀ = 2 * (e * ((Real.sqrt (Real.pi / c) / 2 : ℝ) : ℂ)) := by
    have h3 : Real.sqrt (Real.pi / c) = Real.sqrt (2 * Real.pi / ν) / R := by
      rw [hR, ← Real.sqrt_div (by positivity)]; congr 1; rw [hc]; field_simp
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    rw [h3, he]; push_cast; field_simp
  rw [h1, h2, ← mul_sub, norm_mul]
  calc _ ≤ 2 * (2 * Real.exp M / (ν * δ * ‖w‖)) := by
        rw [Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left hlim zero_le_two
    _ = _ := by ring

end Rays

/-! ## 3. The value of the saddle point integral -/

section SaddlePoint

/-- **A saddle point at `l = 1`**: the exponent is `w q(l)` with a real function `q` of the class `C³`, for
which `q(1) = q'(1) = 0` and `q'' ≥ c₀ > 0`, and the amplitude `A` with `A(1) = 1` is Lipschitz continuous. The bounds
hold for `|l - 1| ≤ ε₁`, and `C₀` bounds the third derivative and the Lipschitz constant. -/
structure Saddle (q q' q'' q''' : ℝ → ℝ) (A : ℝ → ℂ) (ε₁ c₀ C₀ : ℝ) : Prop where
  ε0 : 0 < ε₁
  ε1 : ε₁ ≤ 1 / 10
  c0 : 0 < c₀
  C0 : 1 ≤ C₀
  dq : ∀ l, HasDerivAt q (q' l) l
  dq' : ∀ l, HasDerivAt q' (q'' l) l
  dq'' : ∀ l, HasDerivAt q'' (q''' l) l
  q1 : q 1 = 0
  q1' : q' 1 = 0
  convex : ∀ l ∈ Icc (1 - ε₁) (1 + ε₁), c₀ ≤ q'' l
  bq : ∀ l ∈ Icc (1 - ε₁) (1 + ε₁), |q''' l| ≤ C₀
  A1 : A 1 = 1
  lip : ∀ l ∈ Icc (1 - ε₁) (1 + ε₁), ∀ l' ∈ Icc (1 - ε₁) (1 + ε₁), ‖A l - A l'‖ ≤ C₀ * |l - l'|

variable {q q' q'' q''' : ℝ → ℝ} {A : ℝ → ℂ} {ε₁ c₀ C₀ : ℝ}

/-- The integral over the sizes in the window. -/
noncomputable def Jw (q : ℝ → ℝ) (A : ℝ → ℂ) (ε : ℝ) (ω : ℂ) : ℂ :=
  ∫ l in (1 - ε)..(1 + ε), A l * Complex.exp (ω * (q l : ℂ))

/-- The constant of the Gaussian integral. -/
noncomputable def D₀ (q'' : ℝ → ℝ) : ℝ := Real.sqrt (2 * Real.pi / q'' 1)

/-- One step of Taylor's formula at the point `1`. -/
lemma taylor_step {g g' : ℝ → ℝ} {ε₁ K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hg : ∀ l, HasDerivAt g (g' l) l) (h1 : g 1 = 0)
    (hb : ∀ l ∈ Icc (1 - ε₁) (1 + ε₁), |g' l| ≤ K * |l - 1| ^ n) {l : ℝ} (hl : l ∈ Icc (1 - ε₁) (1 + ε₁)) :
    |g l| ≤ K * |l - 1| ^ (n + 1) := by
  set r := |l - 1| with hr
  have hr0 : 0 ≤ r := abs_nonneg _
  have hrε : r ≤ ε₁ := abs_le.2 ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hl' : l ∈ Icc (1 - r) (1 + r) := by
    have := abs_le.1 (le_refl r); constructor <;> linarith [this.1, this.2]
  have h2 := (convex_Icc (1 - r) (1 + r)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := K * r ^ n)
    (fun x _ => (hg x).hasDerivWithinAt) (fun x hx => by
      have h3 : |x - 1| ≤ r := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine (hb x ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h3 n) hK)
    (show (1 : ℝ) ∈ Icc (1 - r) (1 + r) from ⟨by linarith, by linarith⟩) hl'
  rw [h1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  rw [pow_succ, ← mul_assoc]; exact h2

variable (hS : Saddle q q' q'' q''' A ε₁ c₀ C₀)
include hS

lemma Saddle.cq : Continuous q'' := continuous_iff_continuousAt.2 fun l => (hS.dq'' l).continuousAt
lemma Saddle.cq0 : Continuous q := continuous_iff_continuousAt.2 fun l => (hS.dq l).continuousAt

lemma Saddle.exp_cont (ω : ℂ) : Continuous fun l : ℝ => Complex.exp (ω * (q l : ℂ)) := by
  have := hS.cq0; fun_prop

lemma Saddle.win {ε : ℝ} (hε : ε ≤ ε₁) : Icc (1 - ε) (1 + ε) ⊆ Icc (1 - ε₁) (1 + ε₁) :=
  Icc_subset_Icc (by linarith) (by linarith)

lemma Saddle.mem1 : (1 : ℝ) ∈ Icc (1 - ε₁) (1 + ε₁) := ⟨by linarith [hS.ε0], by linarith [hS.ε0]⟩

lemma Saddle.cA0 : ContinuousOn A (Icc (1 - ε₁) (1 + ε₁)) := by
  have hC : 0 ≤ C₀ := zero_le_one.trans hS.C0
  exact (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal C₀) fun l hl l' hl' => by
    rw [Real.coe_toNNReal _ hC, dist_eq_norm, Real.dist_eq]; exact hS.lip l hl l' hl').continuousOn

lemma Saddle.norm_A_le {l : ℝ} (hl : l ∈ Icc (1 - ε₁) (1 + ε₁)) : ‖A l‖ ≤ 11 / 10 * C₀ := by
  have h1 := hS.lip l hl 1 hS.mem1
  rw [hS.A1] at h1
  have h2 : |l - 1| ≤ 1 / 10 := (abs_le.2 ⟨by linarith [hl.1], by linarith [hl.2]⟩ : |l - 1| ≤ ε₁).trans hS.ε1
  have h3 := norm_le_norm_add_norm_sub' (A l) 1
  rw [norm_one] at h3
  have hC := hS.C0
  have h4 : C₀ * |l - 1| ≤ C₀ * (1 / 10) := mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

lemma Saddle.ν_pos : 0 < q'' 1 := hS.c0.trans_le (hS.convex 1 hS.mem1)

/-- **Taylor's formula** at the saddle point. -/
lemma Saddle.taylor {l : ℝ} (hl : l ∈ Icc (1 - ε₁) (1 + ε₁)) : |q l - q'' 1 / 2 * (l - 1) ^ 2| ≤ C₀ * |l - 1| ^ 3 := by
  have hC : 0 ≤ C₀ := zero_le_one.trans hS.C0
  have h2 : ∀ l ∈ Icc (1 - ε₁) (1 + ε₁), |q'' l - q'' 1| ≤ C₀ * |l - 1| ^ 1 := fun l hl =>
    taylor_step (g := fun l => q'' l - q'' 1) (n := 0) hC (fun l => (hS.dq'' l).sub_const _) (sub_self _)
      (fun l hl => by rw [pow_zero, mul_one]; exact hS.bq l hl) hl
  have h1 : ∀ l ∈ Icc (1 - ε₁) (1 + ε₁), |q' l - q'' 1 * (l - 1)| ≤ C₀ * |l - 1| ^ 2 := fun l hl =>
    taylor_step (g := fun l => q' l - q'' 1 * (l - 1)) (g' := fun l => q'' l - q'' 1) (n := 1) hC (fun l => by
      have := (hS.dq' l).sub (((hasDerivAt_id l).sub_const 1).const_mul (q'' 1))
      exact this.congr_deriv (by ring)) (by rw [hS.q1']; ring) h2 hl
  exact taylor_step (g := fun l => q l - q'' 1 / 2 * (l - 1) ^ 2) (g' := fun l => q' l - q'' 1 * (l - 1)) (n := 2) hC
    (fun l => by
      have h3 : HasDerivAt (fun l : ℝ => (l - 1) ^ 2) (2 * (l - 1)) l := by
        have := ((hasDerivAt_id l).sub_const 1).fun_pow 2
        simpa using this
      exact ((hS.dq l).sub (h3.const_mul (q'' 1 / 2))).congr_deriv (by ring)) (by rw [hS.q1]; ring) h1 hl

/-- The slope grows at least linearly. -/
lemma Saddle.slope {l l' : ℝ} (hl : l ∈ Icc (1 - ε₁) (1 + ε₁)) (hl' : l' ∈ Icc (1 - ε₁) (1 + ε₁)) (h : l ≤ l') :
    c₀ * (l' - l) ≤ q' l' - q' l := by
  have hc1 : Continuous q' := continuous_iff_continuousAt.2 fun l => (hS.dq' l).continuousAt
  exact (convex_Icc (1 - ε₁) (1 + ε₁)).mul_sub_le_image_sub_of_le_deriv hc1.continuousOn
    (fun l _ => (hS.dq' l).differentiableAt.differentiableWithinAt)
    (fun l hl => by rw [(hS.dq' l).deriv]; exact hS.convex l (interior_subset hl)) l hl l' hl' h

/-- The lower bound for the exponent. -/
lemma Saddle.qlow {l : ℝ} (hl : l ∈ Icc (1 - ε₁) (1 + ε₁)) : c₀ / 2 * (l - 1) ^ 2 ≤ q l := by
  set g : ℝ → ℝ := fun l => q l - c₀ / 2 * (l - 1) ^ 2 with hg
  have hd : ∀ l, HasDerivAt g (q' l - c₀ * (l - 1)) l := fun l => by
    have h3 : HasDerivAt (fun l : ℝ => (l - 1) ^ 2) (2 * (l - 1)) l := by
      have := ((hasDerivAt_id l).sub_const 1).fun_pow 2
      simpa using this
    exact ((hS.dq l).sub (h3.const_mul (c₀ / 2))).congr_deriv (by ring)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun l => (hd l).continuousAt
  have hg1 : g 1 = 0 := by simp only [hg]; rw [hS.q1]; ring
  have h0 : 0 ≤ g l := by
    rw [← hg1]
    rcases le_total 1 l with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 1 l) hgc.continuousOn
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
      have hx' := interior_subset hx
      have h2 := hS.slope hS.mem1 (l' := x) ⟨by linarith [hS.ε0, hx'.1], hx'.2.trans hl.2⟩ hx'.1
      rw [(hd x).deriv]; rw [hS.q1'] at h2; linarith
    · refine antitoneOn_of_deriv_nonpos (convex_Icc l 1) hgc.continuousOn
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
      have hx' := interior_subset hx
      have h2 := hS.slope (l := x) ⟨hl.1.trans hx'.1, by linarith [hS.ε0, hx'.2]⟩ hS.mem1 hx'.2
      rw [(hd x).deriv]; rw [hS.q1'] at h2; linarith
  simp only [hg] at h0; linarith

end SaddlePoint

section SaddleValue

variable {q q' q'' q''' : ℝ → ℝ} {A : ℝ → ℂ} {ε₁ c₀ C₀ : ℝ}

/-- The constant in the error of the saddle point integral. -/
noncomputable def KS (c₀ C₀ : ℝ) : ℝ := (6 * C₀ + (21 * C₀ + 12) / c₀) * Real.exp 1

/-- The lower bound for `|w|`. -/
noncomputable def NS (c₀ C₀ : ℝ) : ℝ := max 1 (max ((4 / c₀) ^ 5) (C₀ ^ 5))

/-- The relative error of the leading term, up to a constant factor: `C |w|^(-1/10)`. -/
noncomputable def saddleErr (c₀ C₀ N : ℝ) : ℝ := KS c₀ C₀ * N ^ (-(1 / 10) : ℝ)

variable (hS : Saddle q q' q'' q''' A ε₁ c₀ C₀)
include hS

/-- **The rest of the window.** By the same integration by parts as in `vdc` the integral over an interval on which
`|l - 1| ≥ δ` is of the order `1 / (|w| δ)`. -/
lemma saddle_rest {a b δ : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (1 - ε₁) (1 + ε₁)) (hδ : 0 < δ)
    (hside : (∀ l ∈ Icc a b, 1 + δ ≤ l) ∨ ∀ l ∈ Icc a b, l ≤ 1 - δ) {w : ℂ} (hw : w ≠ 0)
    (hB : ∀ l ∈ Icc a b, w.re * q l ≤ 1) :
    ‖∫ l in a..b, A l * Complex.exp (w * (q l : ℂ))‖ ≤ 51 / 5 * C₀ / c₀ * Real.exp 1 / (‖w‖ * δ) := by
  have hc := hS.c0
  have hC := hS.C0
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hph : ∀ l : ℝ, w * (q l : ℂ) = ph q w 0 l := fun l => by rw [ph]; push_cast; ring
  have hm : (-(Complex.I * ((0 : ℝ) : ℂ)) / w).re = 0 := by simp
  have hK : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ‖∫ l in u..v, Complex.exp (w * (q l : ℂ))‖ ≤
      3 * Real.exp 1 / (‖w‖ * (c₀ * δ)) := by
    intro u v hu huv hv
    have hs : Icc u v ⊆ Icc a b := Icc_subset_Icc hu hv
    simp only [hph]
    refine vdc_away hS.dq hS.dq' hS.cq huv (fun l hl => hc.le.trans (hS.convex l (hsub (hs hl)))) hw
      (fun l hl => hB l (hs hl)) (by positivity) ?_
    rw [hm]
    rcases hside with h | h
    · refine Or.inl fun l hl => ?_
      have h1 := h l (hs hl)
      have h2 := hS.slope hS.mem1 (hsub (hs hl)) (by linarith)
      rw [hS.q1'] at h2
      have h3 := mul_le_mul_of_nonneg_left (show δ ≤ l - 1 by linarith) hc.le
      linarith
    · refine Or.inr fun l hl => ?_
      have h1 := h l (hs hl)
      have h2 := hS.slope (hsub (hs hl)) hS.mem1 (by linarith)
      rw [hS.q1'] at h2
      have h3 := mul_le_mul_of_nonneg_left (show δ ≤ 1 - l by linarith) hc.le
      linarith
  have ha := hsub (left_mem_Icc.2 hab)
  have hb := hsub (right_mem_Icc.2 hab)
  have hlen : b - a ≤ 1 / 5 := by linarith [ha.1, hb.2, hS.ε1]
  have hV := variation_lip hab (a := A) (C₀ := C₀) (by linarith) fun l hl l' hl' => hS.lip l (hsub hl) l' (hsub hl')
  have h1 := amp_bv_complex hab (hS.exp_cont w) hK (mul_nonneg (by linarith : 0 ≤ C₀) (sub_nonneg.2 hab)) hV
  refine h1.trans ?_
  have h2 := hS.norm_A_le ha
  have h3 : C₀ * (b - a) ≤ C₀ * (1 / 5) := mul_le_mul_of_nonneg_left hlen (by linarith)
  have h4 : 2 * (‖A a‖ + 3 * (C₀ * (b - a))) ≤ 34 / 10 * C₀ := by linarith
  calc _ ≤ 34 / 10 * C₀ * (3 * Real.exp 1 / (‖w‖ * (c₀ * δ))) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by field_simp; ring

/-- **Near the saddle point** the integrand is replaced by the Gaussian function with the exponent `½ w q''(1) (l - 1)²`. The
error is at most `C (|l - 1| + |w| |l - 1|³)`. -/
lemma saddle_middle {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε₁) {w : ℂ} (hw : ‖w‖ * (C₀ * δ ^ 3) ≤ 1)
    (hB : ∀ l ∈ Icc (1 - δ) (1 + δ), w.re * q l ≤ 1) :
    ‖(∫ l in (1 - δ)..(1 + δ), A l * Complex.exp (w * (q l : ℂ))) -
      ∫ x in (-δ)..δ, Complex.exp (w * ((q'' 1 / 2 * x ^ 2 : ℝ) : ℂ))‖ ≤
        (C₀ * δ + 2 * (‖w‖ * (C₀ * δ ^ 3))) * Real.exp 1 * (2 * δ) := by
  have hC : 0 ≤ C₀ := zero_le_one.trans hS.C0
  have hsub := hS.win hδε
  have hab : 1 - δ ≤ 1 + δ := by linarith
  have h1 : ∫ x in (-δ)..δ, Complex.exp (w * ((q'' 1 / 2 * x ^ 2 : ℝ) : ℂ)) =
      ∫ l in (1 - δ)..(1 + δ), Complex.exp (w * ((q'' 1 / 2 * (l - 1) ^ 2 : ℝ) : ℂ)) := by
    have h2 := intervalIntegral.integral_comp_sub_right (a := 1 - δ) (b := 1 + δ)
      (fun x : ℝ => Complex.exp (w * ((q'' 1 / 2 * x ^ 2 : ℝ) : ℂ))) 1
    rw [h2]; congr 1 <;> ring
  have hA := hS.cA0.mono hsub
  rw [← uIcc_of_le hab] at hA
  have i1 : IntervalIntegrable (fun l => A l * Complex.exp (w * (q l : ℂ))) volume (1 - δ) (1 + δ) :=
    (hA.mul (hS.exp_cont w).continuousOn).intervalIntegrable
  have i2 : IntervalIntegrable (fun l : ℝ => Complex.exp (w * ((q'' 1 / 2 * (l - 1) ^ 2 : ℝ) : ℂ))) volume (1 - δ) (1 + δ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h1, ← intervalIntegral.integral_sub i1 i2]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - δ) (b := 1 + δ)
    (C := (C₀ * δ + 2 * (‖w‖ * (C₀ * δ ^ 3))) * Real.exp 1)
    (f := fun l => A l * Complex.exp (w * (q l : ℂ)) - Complex.exp (w * ((q'' 1 / 2 * (l - 1) ^ 2 : ℝ) : ℂ))) fun l hl => by
      rw [uIoc_of_le hab] at hl
      have hl' : l ∈ Icc (1 - δ) (1 + δ) := ⟨hl.1.le, hl.2⟩
      have hx : |l - 1| ≤ δ := abs_le.2 ⟨by linarith [hl'.1], by linarith [hl'.2]⟩
      have e1 : ‖Complex.exp (w * (q l : ℂ))‖ ≤ Real.exp 1 := by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.2 ?_
        simpa using hB l hl'
      have e2 : ‖A l - 1‖ ≤ C₀ * δ := by
        have := hS.lip l (hsub hl') 1 hS.mem1
        rw [hS.A1] at this
        exact this.trans (mul_le_mul_of_nonneg_left hx hC)
      set d : ℂ := w * ((q'' 1 / 2 * (l - 1) ^ 2 : ℝ) : ℂ) - w * (q l : ℂ) with hd
      have e3 : ‖d‖ ≤ ‖w‖ * (C₀ * δ ^ 3) := by
        rw [hd, ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        refine mul_le_mul_of_nonneg_left ((hS.taylor (hsub hl')).trans ?_) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 3) hC
      have e4 : A l * Complex.exp (w * (q l : ℂ)) - Complex.exp (w * ((q'' 1 / 2 * (l - 1) ^ 2 : ℝ) : ℂ)) =
          (A l - 1) * Complex.exp (w * (q l : ℂ)) - Complex.exp (w * (q l : ℂ)) * (Complex.exp d - 1) := by
        have : Complex.exp (w * ((q'' 1 / 2 * (l - 1) ^ 2 : ℝ) : ℂ)) = Complex.exp (w * (q l : ℂ)) * Complex.exp d := by
          rw [← Complex.exp_add, hd]; congr 1; ring
        rw [this]; ring
      have e5 : ‖Complex.exp d - 1‖ ≤ 2 * ‖d‖ := Complex.norm_exp_sub_one_le (e3.trans hw)
      have he := (Real.exp_pos 1).le
      rw [e4]
      calc _ ≤ C₀ * δ * Real.exp 1 + Real.exp 1 * (2 * (‖w‖ * (C₀ * δ ^ 3))) := by
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul]; exact mul_le_mul e2 e1 (norm_nonneg _) (by positivity)
            · rw [norm_mul]
              exact mul_le_mul e1 (e5.trans (mul_le_mul_of_nonneg_left e3 zero_le_two)) (norm_nonneg _) he
        _ = _ := by ring
  have h3 : |1 + δ - (1 - δ)| = 2 * δ := by rw [abs_of_nonneg (by linarith)]; ring
  rwa [h3] at h2

/-- **The value of the saddle point integral.** For `|l - 1| ≤ |w|^(-2/5)` the integrand is a Gaussian function up
to a small error, the rest of the window and the tails of the Gaussian integral are of the order `|w|^(-3/5)`. The
condition `Re w q ≤ 1` in the window excludes directions near the positive real axis. -/
theorem saddle_value {ε : ℝ} (hε : ε ≤ ε₁) {w : ℂ} (hw : NS c₀ C₀ ≤ ‖w‖) (hδε : ‖w‖ ^ (-(2 / 5) : ℝ) ≤ ε)
    (hB : ∀ l ∈ Icc (1 - ε) (1 + ε), w.re * q l ≤ 1) : w.re ≤ ‖w‖ / 2 ∧
      ‖Jw q A ε w - ((D₀ q'' : ℝ) : ℂ) / (-w) ^ (1 / 2 : ℂ)‖ ≤ KS c₀ C₀ * ‖w‖ ^ (-(3 / 5) : ℝ) := by
  have hc := hS.c0
  have hC := hS.C0
  have hC0 : 0 < C₀ := by linarith
  have hν := hS.ν_pos
  have hνc : c₀ ≤ q'' 1 := hS.convex 1 hS.mem1
  have hw1 : 1 ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hw0 : 0 < ‖w‖ := by linarith
  have hwne : w ≠ 0 := norm_pos_iff.1 hw0
  -- everything in terms of `p = |w|^(1/5)`
  set p := ‖w‖ ^ (1 / 5 : ℝ) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hw0 _
  have hp5 : p ^ 5 = ‖w‖ := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
  have hroot : ∀ {x : ℝ}, 0 ≤ x → x ^ 5 ≤ ‖w‖ → x ≤ p := fun {x} hx h => by
    have h1 := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 1 / 5 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show (((5 : ℕ) : ℝ) * (1 / 5)) = 1 by norm_num, Real.rpow_one] at h1
  have hpc : 4 / c₀ ≤ p := hroot (by positivity) (((le_max_left _ _).trans (le_max_right _ _)).trans hw)
  have hpC : C₀ ≤ p := hroot hC0.le (((le_max_right _ _).trans (le_max_right _ _)).trans hw)
  have hp1 : 1 ≤ p := hC.trans hpC
  set δ := ‖w‖ ^ (-(2 / 5) : ℝ) with hδ
  have hδp : δ = 1 / p ^ 2 := by
    rw [hδ, hp, Real.rpow_neg hw0.le, one_div, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
  have h35 : ‖w‖ ^ (-(3 / 5) : ℝ) = 1 / p ^ 3 := by
    rw [hp, Real.rpow_neg hw0.le, one_div, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
  have hδ0 : 0 < δ := by rw [hδp]; positivity
  have h0 : 0 < ε := hδ0.trans_le hδε
  have hwin := hS.win hε
  have hδw : 1 + δ ∈ Icc (1 - ε) (1 + ε) := ⟨by linarith, by linarith⟩
  have hNδ3 : ‖w‖ * (C₀ * δ ^ 3) = C₀ / p := by rw [← hp5, hδp]; field_simp
  have hNδ3' : ‖w‖ * (C₀ * δ ^ 3) ≤ 1 := by rw [hNδ3, div_le_one hp0]; exact hpC
  -- the direction of `w`
  have hre : w.re ≤ ‖w‖ / 2 := by
    rcases le_total w.re 0 with h | h
    · linarith
    · have h1 := hB _ hδw
      have h2 := hS.qlow (hwin hδw)
      rw [add_sub_cancel_left] at h2
      have h3 := (mul_le_mul_of_nonneg_left h2 h).trans h1
      have h4 : w.re * (c₀ / 2 * δ ^ 2) = w.re * c₀ / (2 * p ^ 4) := by rw [hδp]; field_simp
      rw [h4, div_le_one (by positivity)] at h3
      have h5 : 4 ≤ p * c₀ := by rwa [div_le_iff₀ hc] at hpc
      have h6 : w.re * 4 ≤ 2 * p ^ 5 := by
        calc w.re * 4 ≤ w.re * (p * c₀) := mul_le_mul_of_nonneg_left h5 h
          _ = p * (w.re * c₀) := by ring
          _ ≤ p * (2 * p ^ 4) := mul_le_mul_of_nonneg_left h3 hp0.le
          _ = _ := by ring
      rw [← hp5]; linarith
  refine ⟨hre, ?_⟩
  have hM : q'' 1 / 2 * w.re * δ ^ 2 ≤ 2 := by
    rcases le_total w.re 0 with h | h
    · have : q'' 1 / 2 * w.re * δ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (sq_nonneg _)
      linarith
    · have h1 := hB _ hδw
      have h2 := (abs_le.1 (hS.taylor (hwin hδw))).1
      rw [add_sub_cancel_left, abs_of_pos hδ0] at h2
      have h3 : q'' 1 / 2 * δ ^ 2 ≤ q (1 + δ) + C₀ * δ ^ 3 := by linarith
      have h4 : w.re * (C₀ * δ ^ 3) ≤ ‖w‖ * (C₀ * δ ^ 3) :=
        mul_le_mul_of_nonneg_right (Complex.re_le_norm w) (by positivity)
      calc _ = w.re * (q'' 1 / 2 * δ ^ 2) := by ring
        _ ≤ w.re * (q (1 + δ) + C₀ * δ ^ 3) := mul_le_mul_of_nonneg_left h3 h
        _ = w.re * q (1 + δ) + w.re * (C₀ * δ ^ 3) := by ring
        _ ≤ 2 := by linarith
  -- the four parts
  have hsm : Icc (1 - δ) (1 + δ) ⊆ Icc (1 - ε) (1 + ε) := Icc_subset_Icc (by linarith) (by linarith)
  have b1 := saddle_middle hS hδ0 (hδε.trans hε) hNδ3' fun l hl => hB l (hsm hl)
  have b2 := gauss_window hν hδ0 hw0 hre hM
  have hr : Icc (1 + δ) (1 + ε) ⊆ Icc (1 - ε) (1 + ε) := Icc_subset_Icc (by linarith) le_rfl
  have hl : Icc (1 - ε) (1 - δ) ⊆ Icc (1 - ε) (1 + ε) := Icc_subset_Icc le_rfl (by linarith)
  have b3 := saddle_rest hS (a := 1 + δ) (b := 1 + ε) (by linarith) (hr.trans hwin) hδ0 (Or.inl fun l hl => hl.1) hwne
    fun l h => hB l (hr h)
  have b4 := saddle_rest hS (a := 1 - ε) (b := 1 - δ) (by linarith) (hl.trans hwin) hδ0 (Or.inr fun l hl => hl.2) hwne
    fun l h => hB l (hl h)
  have hint : ∀ {a b : ℝ}, a ≤ b → Icc a b ⊆ Icc (1 - ε) (1 + ε) →
      IntervalIntegrable (fun l => A l * Complex.exp (w * (q l : ℂ))) volume a b := fun {a b} hab hs => by
    have hA := hS.cA0.mono (hs.trans hwin)
    rw [← uIcc_of_le hab] at hA
    exact (hA.mul (hS.exp_cont w).continuousOn).intervalIntegrable
  have hsplit : Jw q A ε w = (∫ l in (1 - ε)..(1 - δ), A l * Complex.exp (w * (q l : ℂ))) +
      (∫ l in (1 - δ)..(1 + δ), A l * Complex.exp (w * (q l : ℂ))) + ∫ l in (1 + δ)..(1 + ε), A l * Complex.exp (w * (q l : ℂ)) := by
    rw [Jw, intervalIntegral.integral_add_adjacent_intervals (hint (by linarith) hl) (hint (by linarith) hsm),
      intervalIntegral.integral_add_adjacent_intervals (hint (by linarith) (Icc_subset_Icc le_rfl (by linarith)))
        (hint (by linarith) hr)]
  -- the sizes of the bounds
  have he := Real.exp_pos 1
  have he3 : Real.exp 2 ≤ 3 * Real.exp 1 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h1]; exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le he.le
  have c1 : (C₀ * δ + 2 * (‖w‖ * (C₀ * δ ^ 3))) * Real.exp 1 * (2 * δ) ≤ 6 * C₀ * Real.exp 1 * (1 / p ^ 3) := by
    rw [hNδ3, hδp]
    have h1 : 1 / p ^ 2 ≤ 1 / p := one_div_le_one_div_of_le hp0 (by nlinarith)
    calc _ = (C₀ * (1 / p ^ 2) + 2 * (C₀ * (1 / p))) * Real.exp 1 * (2 * (1 / p ^ 2)) := by ring
      _ ≤ (C₀ * (1 / p) + 2 * (C₀ * (1 / p))) * Real.exp 1 * (2 * (1 / p ^ 2)) := by gcongr
      _ = _ := by field_simp; ring
  have hNδ : ‖w‖ * δ = p ^ 3 := by rw [← hp5, hδp]; field_simp
  have c2 : 4 * Real.exp 2 / (q'' 1 * δ * ‖w‖) ≤ 12 / c₀ * Real.exp 1 * (1 / p ^ 3) := by
    have h1 : q'' 1 * δ * ‖w‖ = q'' 1 * p ^ 3 := by rw [← hNδ]; ring
    rw [h1]
    calc _ ≤ 4 * (3 * Real.exp 1) / (c₀ * p ^ 3) := by gcongr
      _ = _ := by field_simp; ring
  rw [hNδ] at b3 b4
  rw [hsplit, h35, D₀, KS]
  have h9 : ∀ x y z u v : ℂ, x + y + z - v = x + z + (y - u) + (u - v) := fun x y z u v => by ring
  rw [h9 _ _ _ (∫ x in (-δ)..δ, Complex.exp (w * ((q'' 1 / 2 * x ^ 2 : ℝ) : ℂ))) _]
  calc _ ≤ 51 / 5 * C₀ / c₀ * Real.exp 1 / p ^ 3 + 51 / 5 * C₀ / c₀ * Real.exp 1 / p ^ 3 +
        6 * C₀ * Real.exp 1 * (1 / p ^ 3) + 12 / c₀ * Real.exp 1 * (1 / p ^ 3) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add b4 b3)) (b1.trans c1))) (b2.trans c2))
    _ = (6 * C₀ + (102 / 5 * C₀ + 12) / c₀) * Real.exp 1 * (1 / p ^ 3) := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

end SaddleValue

/-! ## 4. Families of densities -/

section Families

/-- The quadratic remainder of an analytic function that is bounded by `K` in a disc of radius `2 r`. -/
lemma quad_remainder {φ : ℂ → ℂ} {v₀ : ℂ} {r K : ℝ} (hr : 0 < r) (hφ : DifferentiableOn ℂ φ (ball v₀ (2 * r)))
    (hb : ∀ v ∈ ball v₀ (2 * r), ‖φ v‖ ≤ K) {v : ℂ} (hv : ‖v - v₀‖ < r / 2) :
    ‖φ v - φ v₀ - (v - v₀) * deriv φ v₀‖ ≤ 8 * K / r ^ 2 * ‖v - v₀‖ ^ 2 := by
  have hv₀ : v₀ ∈ ball v₀ (2 * r) := mem_ball_self (by linarith)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb v₀ hv₀)
  -- the first quotient
  set u := dslope φ v₀ with hu
  have hud : DifferentiableOn ℂ u (ball v₀ (2 * r)) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hv₀)).2 hφ
  have hφu : ∀ x, φ x - φ v₀ = (x - v₀) * u x := fun x => (sub_smul_dslope φ v₀ x).symm
  have hu0 : u v₀ = deriv φ v₀ := dslope_same _ _
  -- the quotient is bounded on a circle, hence in the disc
  have hub : ∀ x ∈ sphere v₀ r, ‖u x‖ ≤ 2 * K / r := by
    intro x hx
    have h1 : ‖x - v₀‖ = r := by rw [← dist_eq_norm]; exact hx
    have h2 : x ∈ ball v₀ (2 * r) := by rw [mem_ball, mem_sphere.1 hx]; linarith
    have h3 : ‖x - v₀‖ * ‖u x‖ ≤ 2 * K := by
      rw [← norm_mul, ← hφu]; exact (norm_sub_le _ _).trans (by linarith [hb x h2, hb v₀ hv₀])
    rw [h1] at h3
    rw [le_div_iff₀ hr]; linarith
  have hub' : ∀ x ∈ closedBall v₀ r, ‖u x‖ ≤ 2 * K / r := by
    intro x hx
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball v₀ r) isBounded_ball
      (hud.diffContOnCl_ball (closedBall_subset_ball (by linarith))) (fun z hz => ?_)
      (by rwa [closure_ball _ hr.ne'])
    rw [frontier_ball _ hr.ne'] at hz; exact hub z hz
  -- the derivative of the quotient
  have hu' : ∀ x ∈ ball v₀ (r / 2), ‖deriv u x‖ ≤ 2 * K / r / (r / 2) := by
    intro x hx
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun z hz => ?_
    · refine (hud.mono ?_).diffContOnCl_ball (U := ball v₀ (2 * r)) ?_
      · exact Subset.rfl
      · intro z hz
        have h1 := dist_triangle z x v₀
        rw [mem_ball]; linarith [mem_closedBall.1 hz, mem_ball.1 hx]
    · refine hub' z ?_
      have h1 := dist_triangle z x v₀
      rw [mem_closedBall]; linarith [mem_sphere.1 hz, mem_ball.1 hx]
  have h1 : ‖u v - u v₀‖ ≤ 2 * K / r / (r / 2) * ‖v - v₀‖ := by
    refine (convex_ball v₀ (r / 2)).norm_image_sub_le_of_norm_deriv_le (fun x hx => ?_) hu'
      (mem_ball_self (by positivity)) (by rw [mem_ball, dist_eq_norm]; exact hv)
    exact hud.differentiableAt (isOpen_ball.mem_nhds (by
      rw [mem_ball]; linarith [mem_ball.1 hx]))
  have h2 : φ v - φ v₀ - (v - v₀) * deriv φ v₀ = (v - v₀) * (u v - u v₀) := by
    rw [hφu, hu0]; ring
  rw [h2, norm_mul]
  calc _ ≤ ‖v - v₀‖ * (2 * K / r / (r / 2) * ‖v - v₀‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = 4 * K / r ^ 2 * ‖v - v₀‖ ^ 2 := by field_simp; ring
    _ ≤ 8 * K / r ^ 2 * ‖v - v₀‖ ^ 2 := by gcongr; linarith

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {ν : Measure P} [SigmaFinite ν] {Λ : Set E}

/-- **The partition function is analytic along an analytic family of densities.** The density of the labels is
`g v p`, analytic in `v ∈ U` for every label and bounded by one integrable function of the label. -/
theorem ZZ_analytic {U : Set ℂ} (hU : IsOpen U) {M : ℂ → Model E P} {o : E × P → E × P → Prop}
    (hoM : ∀ v, (M v).o = o) (ho : MeasurableSet {p : (E × P) × (E × P) | o p.1 p.2}) (hsy : ∀ X Y, o X Y → o Y X)
    (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ)
    (hg : ∀ p, DifferentiableOn ℂ (fun v => (M v).f₁ p + (M v).f₂ p) U)
    (hm : ∀ v ∈ U, Measurable fun p => (M v).f₁ p + (M v).f₂ p) {H : P → ℝ} (hH : Integrable H ν)
    (hb : ∀ v ∈ U, ∀ p, ‖(M v).f₁ p + (M v).f₂ p‖ ≤ H p) : DifferentiableOn ℂ (fun v => ZZ (M v) ν Λ 1) U := by
  intro v₀ hv₀
  set g : ℂ → P → ℂ := fun v p => (M v).f₁ p + (M v).f₂ p with hgdef
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU v₀ hv₀
  set r := R / 2 with hr
  have hr0 : 0 < r := by positivity
  have hball : ball v₀ (2 * r) ⊆ U := by rw [hr]; convert hRU using 2; ring
  set g' : P → ℂ := fun p => deriv (fun v => g v p) v₀ with hg'
  have hHn : ∀ p, 0 ≤ H p := fun p => (norm_nonneg _).trans (hb v₀ hv₀ p)
  -- the derivative of the density
  have hdiff : ∀ p, DifferentiableAt ℂ (fun v => g v p) v₀ := fun p => (hg p).differentiableAt (hU.mem_nhds hv₀)
  have hg'm : Measurable g' := by
    obtain ⟨u, hu⟩ : ∃ u : ℕ → ℂ, Tendsto u atTop (𝓝[≠] 0) ∧ ∀ n, v₀ + u n ∈ U := by
      refine ⟨fun n => ((R / 2 / ((n : ℝ) + 1) : ℝ) : ℂ), ?_, fun n => ?_⟩
      · refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
        · have h1 : Tendsto (fun n : ℕ => R / 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) _
          have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
          simpa [Function.comp_def] using h2
        · have h1 : (R / 2 / ((n : ℝ) + 1)) ≠ 0 := by positivity
          exact Complex.ofReal_ne_zero.2 h1
      · refine hRU ?_
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        have h1 : R / 2 / ((n : ℝ) + 1) ≤ R / 2 := div_le_self (by positivity) (by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith)
        linarith
    refine measurable_of_tendsto_metrizable (f := fun n p => (u n)⁻¹ • (g (v₀ + u n) p - g v₀ p)) (fun n => ?_) ?_
    · exact ((hm _ (hu.2 n)).sub (hm v₀ hv₀)).const_smul ((u n)⁻¹)
    · rw [tendsto_pi_nhds]
      exact fun p => (hdiff p).hasDerivAt.tendsto_slope_zero.comp hu.1
  have hg'b : ∀ p, ‖g' p‖ ≤ H p / r := fun p => by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 ?_ fun z hz => ?_
    · exact ((hg p).mono hball).diffContOnCl_ball (closedBall_subset_ball (by linarith))
    · exact hb z (hball (by rw [mem_ball, mem_sphere.1 hz]; linarith)) p
  have hg'i : Integrable g' ν := Integrable.mono' (hH.div_const r) hg'm.aestronglyMeasurable
    (Eventually.of_forall hg'b)
  have hgi : ∀ v ∈ U, Integrable (g v) ν := fun v hv =>
    Integrable.mono' hH (hm v hv).aestronglyMeasurable (Eventually.of_forall (hb v hv))
  have hact : ∀ v, act₀ (M v) Λ 1 = fun X => ind Λ X.1 * g v X.2 := fun v => by funext X; rw [act₀, one_mul]
  have hactm : ∀ k : P → ℂ, Measurable k → Integrable k ν →
      Act ((volume : Measure E).prod ν) fun X => ind Λ X.1 * k X.2 := fun k hk hki =>
    ⟨((measurable_ind hΛ).comp measurable_fst).mul (hk.comp measurable_snd),
      (integrable_ind hΛ hΛb).mul_prod hki⟩
  have key := hasDerivAt_Z (μ := (volume : Measure E).prod ν) ho hsy (F := fun v X => ind Λ X.1 * g v X.2)
    (F' := fun X => ind Λ X.1 * g' X.2) (w₀ := v₀) (hactm g' hg'm hg'i)
    (C := volume.real Λ * (8 / r ^ 2 * ∫ p, H p ∂ν)) (δ := r / 2) (by positivity)
    (by have := integral_nonneg (μ := ν) hHn; positivity) (fun v hv => ?_) fun v hv => ?_
  · have h1 : (fun v => ZZ (M v) ν Λ 1) = fun v => Z ((volume : Measure E).prod ν) o fun X => ind Λ X.1 * g v X.2 := by
      funext v; rw [ZZ, hoM, hact]
    rw [h1]; exact key.differentiableAt.differentiableWithinAt
  · have hvU : v ∈ U := hball (by rw [mem_ball, dist_eq_norm]; linarith)
    exact hactm _ (hm v hvU) (hgi v hvU)
  · have i1 : Integrable (fun x : E => Λ.indicator (fun _ => (1 : ℝ)) x) :=
      (integrable_indicator_iff hΛ).2 (integrableOn_const hΛb.measure_lt_top.ne)
    have h2 : ∀ X : E × P, ‖ind Λ X.1 * g v X.2 - ind Λ X.1 * g v₀ X.2 - (v - v₀) * (ind Λ X.1 * g' X.2)‖ ≤
        Λ.indicator (fun _ => (1 : ℝ)) X.1 * (8 / r ^ 2 * ‖v - v₀‖ ^ 2 * H X.2) := by
      intro X
      have h3 := quad_remainder hr0 ((hg X.2).mono hball) (fun x hx => hb x (hball hx) X.2) hv
      have h4 : ind Λ X.1 * g v X.2 - ind Λ X.1 * g v₀ X.2 - (v - v₀) * (ind Λ X.1 * g' X.2) =
          ind Λ X.1 * (g v X.2 - g v₀ X.2 - (v - v₀) * g' X.2) := by ring
      rw [h4, norm_mul]
      by_cases hx : X.1 ∈ Λ
      · rw [indicator_of_mem hx]
        refine mul_le_mul (norm_ind_le _) (h3.trans (le_of_eq (by ring))) (norm_nonneg _) zero_le_one
      · rw [ind_of_notMem hx, indicator_of_notMem hx]; simp
    calc _ ≤ ∫ X : E × P, Λ.indicator (fun _ => (1 : ℝ)) X.1 * (8 / r ^ 2 * ‖v - v₀‖ ^ 2 * H X.2)
          ∂((volume : Measure E).prod ν) := by
          exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (i1.mul_prod (hH.const_mul _)) (Eventually.of_forall h2)
      _ = _ := by
          rw [integral_prod_mul (fun x : E => Λ.indicator (fun _ => (1 : ℝ)) x)
            (fun p => 8 / r ^ 2 * ‖v - v₀‖ ^ 2 * H p), integral_const_mul, integral_indicator hΛ, integral_const,
            measureReal_restrict_apply_univ]
          simp only [smul_eq_mul, mul_one]; ring

end Families

/-! ## 5. The density at a saddle point satisfies the conditions -/

section SaddleDensity

/-- **The density of the sizes in the window** `|l - 1| ≤ ε`: `c A(l) e^(w q(l))`. -/
noncomputable def wD (q : ℝ → ℝ) (A : ℝ → ℂ) (ε : ℝ) (c w : ℂ) : ℝ → ℂ :=
  (Icc (1 - ε) (1 + ε)).indicator fun l => c * (A l * Complex.exp (w * (q l : ℂ)))

variable {q q' q'' q''' : ℝ → ℝ} {A : ℝ → ℂ} {ε₁ c₀ C₀ : ℝ}

/-- **The activity of the critical bodies**: the leading term of the integral of the density. -/
noncomputable def YS (q'' : ℝ → ℝ) (c w : ℂ) : ℂ := c / (-w) ^ (1 / 2 : ℂ) * ((D₀ q'' : ℝ) : ℂ)

/-- The bound for the cancellation at a saddle point. -/
noncomputable def κS (q'' : ℝ → ℝ) (c₀ C₀ : ℝ) : ℝ :=
  max 1 (2 / D₀ q'' * (4 * C₀ * ((6 + 2 / c₀) * Real.exp 1)))

/-- The ratio of the maximum of the density to its integral. -/
noncomputable def XS (q'' : ℝ → ℝ) (C₀ N : ℝ) : ℝ := max 1 (2 / D₀ q'' * (2 * C₀ * Real.exp 1) * Real.sqrt N)

variable (hS : Saddle q q' q'' q''' A ε₁ c₀ C₀)
include hS

lemma Saddle.D₀_pos : 0 < D₀ q'' := by
  have h1 := hS.ν_pos
  have h2 := Real.pi_pos
  exact Real.sqrt_pos.2 (by positivity)

lemma Saddle.contOn {ε : ℝ} (hε : ε ≤ ε₁) (c w : ℂ) :
    ContinuousOn (fun l => c * (A l * Complex.exp (w * (q l : ℂ)))) (Icc (1 - ε) (1 + ε)) :=
  continuousOn_const.mul ((hS.cA0.mono (hS.win hε)).mul (hS.exp_cont w).continuousOn)

lemma Saddle.measurable_wD {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ ε₁) (c w : ℂ) : Measurable (wD q A ε c w) := by
  set pr : ℝ → ℝ := fun l => max (1 - ε) (min (1 + ε) l) with hpr
  have hpc : Continuous pr := by fun_prop
  have hpm : ∀ l, pr l ∈ Icc (1 - ε) (1 + ε) := fun l =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have h1 : wD q A ε c w = (Icc (1 - ε) (1 + ε)).indicator
      fun l => c * (A (pr l) * Complex.exp (w * (q (pr l) : ℂ))) := by
    funext l
    by_cases hl : l ∈ Icc (1 - ε) (1 + ε)
    · rw [wD, indicator_of_mem hl, indicator_of_mem hl]
      have : pr l = l := by simp only [hpr]; rw [min_eq_right hl.2, max_eq_right hl.1]
      rw [this]
    · rw [wD, indicator_of_notMem hl, indicator_of_notMem hl]
  rw [h1]
  exact ((hS.contOn hε c w).comp_continuous hpc hpm).measurable.indicator measurableSet_Icc

lemma Saddle.norm_wD_le {ε : ℝ} (hε : ε ≤ ε₁) {c w : ℂ} {B : ℝ} (hB : ∀ l ∈ Icc (1 - ε) (1 + ε), w.re * q l ≤ B) (l : ℝ) :
    ‖wD q A ε c w l‖ ≤ ‖c‖ * (2 * C₀ * Real.exp B) := by
  have hC : 0 ≤ C₀ := zero_le_one.trans hS.C0
  by_cases hl : l ∈ Icc (1 - ε) (1 + ε)
  · rw [wD, indicator_of_mem hl, norm_mul, norm_mul, Complex.norm_exp]
    have h1 := hS.norm_A_le (hS.win hε hl)
    refine mul_le_mul_of_nonneg_left (mul_le_mul (h1.trans (by linarith)) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (by positivity)) (norm_nonneg _)
    simpa using hB l hl
  · rw [wD, indicator_of_notMem hl, norm_zero]; positivity

lemma Saddle.integral_wD {ε : ℝ} (h0 : 0 < ε) (c w : ℂ) :
    ∫ l in Icc (1 - ε) (1 + ε), wD q A ε c w l = c * Jw q A ε w := by
  have h1 : ∫ l in Icc (1 - ε) (1 + ε), wD q A ε c w l =
      ∫ l in Icc (1 - ε) (1 + ε), c * (A l * Complex.exp (w * (q l : ℂ))) :=
    setIntegral_congr_fun measurableSet_Icc fun l hl => by rw [wD, indicator_of_mem hl]
  rw [h1, integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), Jw]

/-- **The conditions hold at a saddle point.** If the error of the leading term is at most one half, then the density
in the window satisfies the conditions on the sizes with the constant `κS`, which does not depend on `w`, and
with a ratio `XS` of the order `|w|^(1/2)`. The total activity is `YS` up to a small relative error. -/
theorem saddle_density {ε : ℝ} (hε : ε ≤ ε₁) {w : ℂ} (hw : NS c₀ C₀ ≤ ‖w‖) (hδε : ‖w‖ ^ (-(2 / 5) : ℝ) ≤ ε)
    (hB : ∀ l ∈ Icc (1 - ε) (1 + ε), w.re * q l ≤ 1)
    (herr : saddleErr c₀ C₀ ‖w‖ ≤ D₀ q'' / 2) {c : ℂ} (hc : c ≠ 0) {N : ℝ} (hN : ‖w‖ ≤ N) :
    ‖(∫ l in Icc (1 - ε) (1 + ε), wD q A ε c w l) - YS q'' c w‖ ≤
        ‖YS q'' c w‖ * (saddleErr c₀ C₀ ‖w‖ / D₀ q'') ∧
      SizeDensity (wD q A ε c w) ‖∫ l in Icc (1 - ε) (1 + ε), wD q A ε c w l‖ (κS q'' c₀ C₀) ε (XS q'' C₀ N) := by
  have hD := hS.D₀_pos
  have hC : 0 ≤ C₀ := zero_le_one.trans hS.C0
  have hc₀ := hS.c0
  have hw1 : 1 ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hw0 : 0 < ‖w‖ := zero_lt_one.trans_le hw1
  have h0 : 0 < ε := (Real.rpow_pos_of_pos hw0 _).trans_le hδε
  have hwne : w ≠ 0 := norm_pos_iff.1 hw0
  set S : ℂ := (-w) ^ (1 / 2 : ℂ) with hSdef
  have hSn : ‖S‖ = Real.sqrt ‖w‖ := by
    have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hSdef, e2, Complex.norm_cpow_real, norm_neg, Real.sqrt_eq_rpow]
  have hR : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.2 hw0
  have hS0 : S ≠ 0 := norm_pos_iff.1 (by rw [hSn]; exact hR)
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  set I := ∫ l in Icc (1 - ε) (1 + ε), wD q A ε c w l with hI
  have hIJ : I = c * Jw q A ε w := hS.integral_wD h0 c w
  have hYn : ‖YS q'' c w‖ = ‖c‖ / Real.sqrt ‖w‖ * D₀ q'' := by
    rw [YS, norm_mul, norm_div, ← hSdef, hSn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  -- the leading term
  have e1 : ‖I - YS q'' c w‖ ≤ ‖YS q'' c w‖ * (saddleErr c₀ C₀ ‖w‖ / D₀ q'') := by
    have h1 := (saddle_value hS hε hw hδε hB).2
    have h2 : I - YS q'' c w = c * (Jw q A ε w - ((D₀ q'' : ℝ) : ℂ) / S) := by
      rw [hIJ, YS, ← hSdef]; field_simp
    have h3 : ‖w‖ ^ (-(3 / 5) : ℝ) = ‖w‖ ^ (-(1 / 10) : ℝ) / Real.sqrt ‖w‖ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hw0]; norm_num
    rw [h2, norm_mul, hYn, saddleErr]
    calc _ ≤ ‖c‖ * (KS c₀ C₀ * ‖w‖ ^ (-(3 / 5) : ℝ)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by rw [h3]; field_simp
  have e2 : ‖c‖ / Real.sqrt ‖w‖ ≤ 2 / D₀ q'' * ‖I‖ := by
    have h1 : ‖I - YS q'' c w‖ ≤ ‖YS q'' c w‖ / 2 := by
      refine e1.trans ?_
      have : saddleErr c₀ C₀ ‖w‖ / D₀ q'' ≤ 1 / 2 := by rw [div_le_iff₀ hD]; linarith
      calc _ ≤ ‖YS q'' c w‖ * (1 / 2) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = _ := by ring
    have h2 := norm_sub_norm_le (YS q'' c w) I
    rw [norm_sub_rev] at h2
    have h3 : ‖YS q'' c w‖ ≤ 2 * ‖I‖ := by linarith
    rw [hYn] at h3
    calc ‖c‖ / Real.sqrt ‖w‖ = ‖c‖ / Real.sqrt ‖w‖ * D₀ q'' / D₀ q'' := by field_simp
      _ ≤ 2 * ‖I‖ / D₀ q'' := by gcongr
      _ = _ := by ring
  have hIpos : 0 < ‖I‖ := by
    by_contra h1
    have h2 : ‖I‖ = 0 := le_antisymm (not_lt.1 h1) (norm_nonneg _)
    rw [h2, mul_zero] at e2
    have : 0 < ‖c‖ / Real.sqrt ‖w‖ := by positivity
    linarith
  have hε12 : ε ≤ 1 / 10 := hε.trans hS.ε1
  refine ⟨e1, ⟨hIpos, h0.le, hε12, le_max_left _ _, le_max_left _ _, hS.measurable_wD h0 hε c w, ?_, le_rfl, ?_, ?_⟩⟩
  · -- integrability
    have h1 : wD q A ε c w = (Icc (1 - ε) (1 + ε)).indicator (wD q A ε c w) := by
      funext l
      by_cases hl : l ∈ Icc (1 - ε) (1 + ε)
      · rw [indicator_of_mem hl]
      · rw [indicator_of_notMem hl, wD, indicator_of_notMem hl]
    rw [h1, integrable_indicator_iff measurableSet_Icc]
    refine Integrable.mono' (integrableOn_const (C := ‖c‖ * (2 * C₀ * Real.exp 1)) (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) (hS.measurable_wD h0 hε c w).aestronglyMeasurable
      (Eventually.of_forall fun l => hS.norm_wD_le hε hB l)
  · -- oscillation
    intro k J hJ
    obtain ⟨a, b, h1, h2, h3, h4⟩ := exists_interval hJ (show 1 - ε ≤ 1 + ε by linarith)
      (fun l => Complex.exp (Complex.I * (k * l)) * wD q A ε c w l)
    have hsub : Icc a b ⊆ Icc (1 - ε) (1 + ε) := Icc_subset_Icc h1 h3
    have h5 : ∫ l in a..b, Complex.exp (Complex.I * (k * l)) * wD q A ε c w l =
        c * ∫ l in a..b, A l * Complex.exp (ph q w k l) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun l hl => ?_
      rw [uIcc_of_le h2] at hl
      rw [wD, indicator_of_mem (hsub hl), ph, Complex.exp_add]; ring
    have hsub' : Icc a b ⊆ Icc (1 - ε₁) (1 + ε₁) := hsub.trans (hS.win hε)
    have hV := variation_lip h2 (a := A) (C₀ := C₀) hC fun l hl l' hl' => hS.lip l (hsub' hl) l' (hsub' hl')
    have h6 := vdc_bv hS.dq hS.dq' hS.cq h2 hc₀ (fun l hl => hS.convex l (hsub' hl)) hwne (fun l hl => hB l (hsub hl)) k
      (mul_nonneg hC (sub_nonneg.2 h2)) hV
    have h7 : 2 * (‖A a‖ + 3 * (C₀ * (b - a))) ≤ 4 * C₀ := by
      have h8 := hS.norm_A_le (hsub' (left_mem_Icc.2 h2))
      have h9 : C₀ * (b - a) ≤ C₀ * (1 / 5) := mul_le_mul_of_nonneg_left (by linarith) hC
      linarith
    rw [h4, h5, norm_mul]
    calc _ ≤ ‖c‖ * (4 * C₀ * ((6 + 2 / c₀) * Real.exp 1 / Real.sqrt ‖w‖)) :=
          mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_right h7 (by positivity))) (norm_nonneg _)
      _ = ‖c‖ / Real.sqrt ‖w‖ * (4 * C₀ * ((6 + 2 / c₀) * Real.exp 1)) := by ring
      _ ≤ 2 / D₀ q'' * ‖I‖ * (4 * C₀ * ((6 + 2 / c₀) * Real.exp 1)) := by gcongr
      _ = 2 / D₀ q'' * (4 * C₀ * ((6 + 2 / c₀) * Real.exp 1)) * ‖I‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · -- the crude bound
    intro l _
    refine (hS.norm_wD_le hε hB l).trans ?_
    calc ‖c‖ * (2 * C₀ * Real.exp 1) = ‖c‖ / Real.sqrt ‖w‖ * (2 * C₀ * Real.exp 1) * Real.sqrt ‖w‖ := by field_simp
      _ ≤ 2 / D₀ q'' * ‖I‖ * (2 * C₀ * Real.exp 1) * Real.sqrt N := by
          have := Real.sqrt_le_sqrt hN
          gcongr
      _ = 2 / D₀ q'' * (2 * C₀ * Real.exp 1) * Real.sqrt N * ‖I‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end SaddleDensity

/-! ## 6. Bodies near the critical size -/

section Asymptotics

/-- The width of the window. -/
noncomputable def εw (s : ℕ) (N : ℝ) : ℝ := (Real.log N ^ s)⁻¹

lemma tendsto_log_pow (s : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℝ => Real.log N ^ s * N ^ (-a)) atTop (𝓝 0) := by
  have h1 := isLittleO_log_rpow_rpow_atTop (s := a) (s : ℝ) ha
  have h2 := h1.tendsto_div_nhds_zero
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
  rw [Real.rpow_natCast, Real.rpow_neg (by linarith), div_eq_mul_inv]

lemma tendsto_εw {s : ℕ} (hs : s ≠ 0) : Tendsto (εw s) atTop (𝓝 0) :=
  ((tendsto_pow_atTop hs).comp Real.tendsto_log_atTop).inv_tendsto_atTop

variable {q q' q'' q''' : ℝ → ℝ} {A : ℝ → ℂ} {ε₁ c₀ C₀ : ℝ}

/-- **The errors for large `|w|`**, for all windows `c⁻¹ N^(-1/3) ≤ ε ≤ c (ln N)^(-m-1)` with `N = |w|`. -/
lemma eventually_errors (hS : Saddle q q' q'' q''' A ε₁ c₀ C₀) (m : ℕ) {cR Cq c : ℝ} (hcR : 0 ≤ cR) (hCq : 0 ≤ Cq)
    (hc1 : 1 ≤ c) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop, 1 ≤ Real.log N ∧ ∀ ε : ℝ, c⁻¹ * N ^ (-(1 / 3) : ℝ) ≤ ε →
      ε ≤ c * εw (m + 1) N → 0 < ε ∧ ε ≤ ε₁ ∧ cR * Real.log N * (Cq * ε ^ 2) ≤ 1 ∧
        GX (XS q'' C₀ (2 * N)) ^ m * ε ≤ K / Real.log N ∧ saddleErr c₀ C₀ (N / 2) ≤ K / Real.log N ∧
          NS c₀ C₀ ≤ N / 2 ∧ (N / 2) ^ (-(2 / 5) : ℝ) ≤ ε := by
  have hc := hS.c0
  have hD := hS.D₀_pos
  have hC : 0 ≤ C₀ := zero_le_one.trans hS.C0
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hlog := Real.tendsto_log_atTop
  have hε := tendsto_εw (s := m + 1) (Nat.succ_ne_zero m)
  -- the logarithm of the ratio
  set k := max 1 (2 / D₀ q'' * (2 * C₀ * Real.exp 1)) with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  set cG := linC 1 * (6 + 2 * Real.log (2 * k)) with hcG
  have hcG0 : 0 < cG := by
    have := Real.log_nonneg (show 1 ≤ 2 * k by linarith)
    have := zero_lt_one.trans_le (one_le_linC 1)
    positivity
  -- the error of the leading term
  have hKS : 0 ≤ KS c₀ C₀ := by rw [KS]; positivity
  have t1 := (tendsto_log_pow 1 (a := 1 / 10) (by norm_num)).const_mul (KS c₀ C₀ * (1 / 2 : ℝ) ^ (-(1 / 10) : ℝ))
  have t2 : Tendsto (fun N : ℝ => c * (1 / 2 : ℝ) ^ (-(2 / 5) : ℝ) * N ^ (-(1 / 15) : ℝ)) atTop
      (𝓝 (c * (1 / 2 : ℝ) ^ (-(2 / 5) : ℝ) * 0)) := (tendsto_rpow_neg_atTop (by norm_num)).const_mul _
  have t3 : Tendsto (fun N : ℝ => cR * Cq * c ^ 2 * εw (m + 1) N) atTop (𝓝 (cR * Cq * c ^ 2 * 0)) := hε.const_mul _
  have t4 : Tendsto (fun N : ℝ => c * εw (m + 1) N) atTop (𝓝 (c * 0)) := hε.const_mul _
  rw [mul_zero] at t1 t2 t3 t4
  refine ⟨c * cG ^ m + 2, by positivity, ?_⟩
  filter_upwards [hlog.eventually_ge_atTop 1, t4.eventually (gt_mem_nhds hS.ε0), t4.eventually (gt_mem_nhds one_pos),
    t1.eventually (gt_mem_nhds one_pos), t2.eventually (gt_mem_nhds one_pos), t3.eventually (gt_mem_nhds one_pos),
    eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (2 * NS c₀ C₀)] with N h1 h2 h2' h3 h4 h5 h6 h6'
  have hN0 : 0 < N := by linarith
  set l := Real.log N with hl
  have hl0 : 0 < l := by linarith
  have hεe : εw (m + 1) N = (l ^ (m + 1))⁻¹ := rfl
  have hεw : 0 < εw (m + 1) N := by rw [hεe]; positivity
  have hεl : εw (m + 1) N * l ≤ 1 := by
    rw [hεe, inv_mul_le_iff₀ (by positivity), mul_one, pow_succ]
    exact le_mul_of_one_le_left hl0.le (one_le_pow₀ h1)
  refine ⟨h1, fun ε hεlo hεhi => ?_⟩
  have hr0 : 0 < N ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hN0 _
  have hεp : 0 < ε := lt_of_lt_of_le (by positivity) hεlo
  have hε1 : ε ≤ 1 := hεhi.trans h2'.le
  refine ⟨hεp, hεhi.trans h2.le, ?_, ?_, ?_, by linarith, ?_⟩
  · -- the exponent in the window
    have h7 : ε ^ 2 ≤ (c * εw (m + 1) N) ^ 2 := pow_le_pow_left₀ hεp.le hεhi 2
    calc _ ≤ cR * l * (Cq * (c * εw (m + 1) N) ^ 2) := by gcongr
      _ = (cR * Cq * c ^ 2 * εw (m + 1) N) * (εw (m + 1) N * l) := by ring
      _ ≤ 1 := mul_le_one_aux h5.le (by positivity) hεl
  · -- the price of the overlap
    have hX : Real.log (XS q'' C₀ (2 * N)) ≤ Real.log (2 * k) + l := by
      rw [← Real.log_mul (by positivity) hN0.ne']
      refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
      · nlinarith
      · have h7 : Real.sqrt (2 * N) ≤ 2 * N := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        have h8 : 2 / D₀ q'' * (2 * C₀ * Real.exp 1) ≤ k := le_max_right _ _
        calc _ ≤ k * (2 * N) := mul_le_mul h8 h7 (Real.sqrt_nonneg _) (by positivity)
          _ = _ := by ring
    have hG : GX (XS q'' C₀ (2 * N)) ≤ cG * l :=
      GX_le (le_max_left _ _) (Real.log_nonneg (show 1 ≤ 2 * k by linarith)) h1 hX
    have hG0 : 0 ≤ GX (XS q'' C₀ (2 * N)) := zero_le_one.trans (one_le_GX (le_max_left _ _))
    calc _ ≤ (cG * l) ^ m * (c * εw (m + 1) N) := by gcongr
      _ = c * cG ^ m / l := by rw [hεe, mul_pow, pow_succ]; field_simp
      _ ≤ _ := by gcongr; linarith
  · -- the leading term
    have e1 : (N / 2) ^ (-(1 / 10) : ℝ) = (1 / 2 : ℝ) ^ (-(1 / 10) : ℝ) * N ^ (-(1 / 10) : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hN0.le]; congr 1; ring
    rw [saddleErr, e1, le_div_iff₀ hl0]
    calc _ = KS c₀ C₀ * (1 / 2 : ℝ) ^ (-(1 / 10) : ℝ) * (l ^ 1 * N ^ (-(1 / 10) : ℝ)) := by ring
      _ ≤ 1 := h3.le
      _ ≤ c * cG ^ m + 2 := by have : 0 ≤ c * cG ^ m := by positivity
                               linarith
  · -- the window is not too small
    have e1 : (N / 2) ^ (-(2 / 5) : ℝ) = (1 / 2 : ℝ) ^ (-(2 / 5) : ℝ) * N ^ (-(2 / 5) : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hN0.le]; congr 1; ring
    have e2 : N ^ (-(2 / 5) : ℝ) = N ^ (-(1 / 15) : ℝ) * N ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    refine le_trans ?_ hεlo
    rw [e1, e2, ← div_eq_inv_mul, le_div_iff₀ hc0]
    calc _ = c * (1 / 2 : ℝ) ^ (-(2 / 5) : ℝ) * N ^ (-(1 / 15) : ℝ) * N ^ (-(1 / 3) : ℝ) := by ring
      _ ≤ 1 * N ^ (-(1 / 3) : ℝ) := mul_le_mul_of_nonneg_right h4.le hr0.le
      _ = _ := one_mul _

end Asymptotics

/-! ### Sizes near a saddle point -/

section SaddleLemma

variable {q q' q'' q''' : ℝ → ℝ} {A : ℝ → ℂ} {ε₁ c₀ C₀ : ℝ}

/-- The leading term is `c (2π / (-q''(1) w))^(1/2)`. -/
lemma YS_eq (hν : 0 < q'' 1) {w : ℂ} (hw : -w ∈ Complex.slitPlane) (c : ℂ) :
    YS q'' c w = c * (((2 * Real.pi : ℝ) : ℂ) / (-((q'' 1 : ℝ) : ℂ) * w)) ^ (1 / 2 : ℂ) := by
  have hw0 : -w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hw1 : w ≠ 0 := neg_ne_zero.1 hw0
  have hνc : ((q'' 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hp : 0 < 2 * Real.pi / q'' 1 := by have := Real.pi_pos; positivity
  have h1 : ((2 * Real.pi : ℝ) : ℂ) / (-((q'' 1 : ℝ) : ℂ) * w) = ((2 * Real.pi / q'' 1 : ℝ) : ℂ) * (-w)⁻¹ := by
    push_cast; field_simp
  have h2 : ((2 * Real.pi / q'' 1 : ℝ) : ℂ) * (-w)⁻¹ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hp.ne') (inv_ne_zero hw0)
  have h3 : ((D₀ q'' : ℝ) : ℂ) = Complex.exp ((Real.log (2 * Real.pi / q'' 1) : ℝ) * (1 / 2)) := by
    rw [D₀, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [h1, Complex.cpow_def_of_ne_zero h2, Complex.log_ofReal_mul hp (inv_ne_zero hw0),
    Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hw), add_mul, Complex.exp_add, ← h3, YS,
    Complex.cpow_def_of_ne_zero hw0, neg_mul, Complex.exp_neg]
  field_simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Sizes near a saddle point.** Let `q` be a real function of the class `C³` with `q(1) = q'(1) = 0` and
`q'' ≥ c₀ > 0`, and let the amplitude `A` be Lipschitz continuous with `A(1) = 1`. There are constants `κ₀` and `C` with the
following property. For `|w| ≥ C`, `|w|^(-2/5) ≤ ε ≤ ε₁` and `Re w q ≤ 1` in the window, the bodies `x + l K` with the
density `a₀ A(l) e^(w q(l))`, `|l - 1| ≤ ε`, satisfy the conditions (C1)--(C3) with `κ₀` and `G ≤ C ln |w|`, and their
total activity is `a₀ (2π / (-q''(1) w))^(1/2) (1 + O(|w|^(-1/10)))`. -/
theorem sizes_near_saddle (hS : Saddle q q' q'' q''' A ε₁ c₀ C₀) : ∃ κ₀ C : ℝ, 1 ≤ κ₀ ∧ 1 ≤ C ∧
    ∀ (ε : ℝ) (w a₀ : ℂ), ε ≤ ε₁ → C ≤ ‖w‖ → ‖w‖ ^ (-(2 / 5) : ℝ) ≤ ε →
      (∀ l ∈ Icc (1 - ε) (1 + ε), w.re * q l ≤ 1) → a₀ ≠ 0 →
      ‖(∫ l in Icc (1 - ε) (1 + ε), wD q A ε a₀ w l) -
          a₀ * (((2 * Real.pi : ℝ) : ℂ) / (-((q'' 1 : ℝ) : ℂ) * w)) ^ (1 / 2 : ℂ)‖ ≤ C * ‖w‖ ^ (-(1 / 10) : ℝ) *
            ‖a₀ * (((2 * Real.pi : ℝ) : ℂ) / (-((q'' 1 : ℝ) : ℂ) * w)) ^ (1 / 2 : ℂ)‖ ∧
      ∃ G, G ≤ C * Real.log ‖w‖ ∧ (sizeM E (wD q A ε a₀ w) ε).Hyp volume
        ‖∫ l in Icc (1 - ε) (1 + ε), wD q A ε a₀ w l‖ κ₀ ε G := by
  have hD := hS.D₀_pos
  have hc := hS.c0
  have hC : 0 ≤ C₀ := zero_le_one.trans hS.C0
  have hKS : 0 ≤ KS c₀ C₀ := by rw [KS]; positivity
  set k := max 1 (2 / D₀ q'' * (2 * C₀ * Real.exp 1)) with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  -- the error of the leading term is small for large `|w|`
  have t1 := (tendsto_rpow_neg_atTop (y := 1 / 10) (by norm_num)).const_mul (KS c₀ C₀)
  rw [mul_zero] at t1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (t1.eventually (gt_mem_nhds (show 0 < D₀ q'' / 2 by positivity)))
  set C := max (max (NS c₀ C₀) N₁) (max (Real.exp 1) (max (KS c₀ C₀ / D₀ q'') (linC 1 * (6 + 2 * Real.log k)))) with hCdef
  have c1 : NS c₀ C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have c2 : N₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have c3 : Real.exp 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have c4 : KS c₀ C₀ / D₀ q'' ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have c5 : linC 1 * (6 + 2 * Real.log k) ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨κS q'' c₀ C₀, C, le_max_left _ _, (Real.one_le_exp zero_le_one).trans c3, fun ε w a₀ hε hw hwε hB ha => ?_⟩
  have hw1 : Real.exp 1 ≤ ‖w‖ := c3.trans hw
  have hw0 : 0 < ‖w‖ := (Real.exp_pos 1).trans_le hw1
  have hl1 : 1 ≤ Real.log ‖w‖ := by rwa [Real.le_log_iff_exp_le hw0]
  have hw2 : 1 ≤ ‖w‖ := (Real.one_le_exp zero_le_one).trans hw1
  obtain ⟨hre, _⟩ := saddle_value hS hε (c1.trans hw) hwε hB
  have hsl : -w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    rw [Complex.neg_im, neg_eq_zero] at h2
    rw [Complex.neg_re] at h1
    have h3 := Complex.norm_le_abs_re_add_abs_im w
    rw [h2, abs_zero, add_zero, abs_of_nonneg (by linarith)] at h3
    linarith
  obtain ⟨e1, e2⟩ := saddle_density hS hε (c1.trans hw) hwε hB (hN₁ _ (c2.trans hw)).le ha (le_refl ‖w‖)
  rw [← YS_eq hS.ν_pos hsl]
  refine ⟨e1.trans ?_, GX (XS q'' C₀ ‖w‖), ?_, size_hyp e2⟩
  · have h1 : saddleErr c₀ C₀ ‖w‖ / D₀ q'' = KS c₀ C₀ / D₀ q'' * ‖w‖ ^ (-(1 / 10) : ℝ) := by rw [saddleErr]; ring
    rw [h1, mul_comm]
    have := Real.rpow_nonneg hw0.le (-(1 / 10))
    gcongr
  · have hX : Real.log (XS q'' C₀ ‖w‖) ≤ Real.log k + Real.log ‖w‖ := by
      rw [← Real.log_mul (by positivity) hw0.ne']
      refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
      · exact one_le_mul_of_one_le_of_one_le hk1 hw2
      · have h7 : Real.sqrt ‖w‖ ≤ ‖w‖ := by
          rw [Real.sqrt_le_left hw0.le]; nlinarith
        exact mul_le_mul (le_max_right _ _) h7 (Real.sqrt_nonneg _) (by positivity)
    exact (GX_le (le_max_left _ _) (Real.log_nonneg hk1) hl1 hX).trans
      (mul_le_mul_of_nonneg_right c5 (by linarith))

end SaddleLemma

section Critical

variable {q q' q'' q''' : ℝ → ℝ} {A : ℝ → ℂ} {ε₁ c₀ C₀ : ℝ}

lemma KS_nonneg (hc : 0 < c₀) (hC : 1 ≤ C₀) : 0 ≤ KS c₀ C₀ := by
  have : 0 ≤ C₀ := zero_le_one.trans hC
  rw [KS]; positivity

lemma saddleErr_anti (hc : 0 < c₀) (hC : 1 ≤ C₀) {N N' : ℝ} (hN : 0 < N) (hNN : N ≤ N') :
    saddleErr c₀ C₀ N' ≤ saddleErr c₀ C₀ N :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hN hNN (by norm_num)) (KS_nonneg hc hC)

lemma saddleErr_nonneg (hc : 0 < c₀) (hC : 1 ≤ C₀) {N : ℝ} (hN : 0 < N) : 0 ≤ saddleErr c₀ C₀ N :=
  mul_nonneg (KS_nonneg hc hC) (Real.rpow_nonneg hN.le _)

/-- The exponent is of second order at the saddle point. -/
lemma Saddle.q_upper (hS : Saddle q q' q'' q''' A ε₁ c₀ C₀) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ l ∈ Icc (1 - ε₁) (1 + ε₁), q l ≤ Cq * (l - 1) ^ 2 := by
  have hν := hS.ν_pos
  have hC : 0 < C₀ := zero_lt_one.trans_le hS.C0
  refine ⟨q'' 1 / 2 + C₀, by positivity, fun l hl => ?_⟩
  have h1 := (abs_le.1 (hS.taylor hl)).2
  have h2 : |l - 1| ≤ 1 := (abs_le.2 ⟨by linarith [hl.1], by linarith [hl.2]⟩ : |l - 1| ≤ ε₁).trans
    (hS.ε1.trans (by norm_num))
  have h3 : |l - 1| ^ 3 ≤ (l - 1) ^ 2 := by
    rw [pow_succ, sq_abs]; exact mul_le_of_le_one_right (sq_nonneg _) h2
  have h4 := mul_le_mul_of_nonneg_left h3 hC.le
  linarith

/-- In the window the exponent stays bounded. -/
lemma re_le_one (hS : Saddle q q' q'' q''' A ε₁ c₀ C₀) {Cq : ℝ} (hCq0 : 0 ≤ Cq)
    (hCq : ∀ l ∈ Icc (1 - ε₁) (1 + ε₁), q l ≤ Cq * (l - 1) ^ 2) {ε : ℝ} (hε : ε ≤ ε₁) {w : ℂ} {a : ℝ}
    (hw : |w.re| ≤ a) (ha : a * (Cq * ε ^ 2) ≤ 1) : ∀ l ∈ Icc (1 - ε) (1 + ε), w.re * q l ≤ 1 := by
  intro l hl
  have hl' := hS.win hε hl
  have h1 : 0 ≤ q l := (mul_nonneg (by have := hS.c0; positivity) (sq_nonneg _)).trans (hS.qlow hl')
  have h2 : (l - 1) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs (l - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [hl.1], by linarith [hl.2]⟩) 2
  calc _ ≤ |w.re| * q l := mul_le_mul_of_nonneg_right (le_abs_self _) h1
    _ ≤ a * (Cq * ε ^ 2) := mul_le_mul hw ((hCq l hl').trans (mul_le_mul_of_nonneg_left h2 hCq0)) h1
        ((abs_nonneg _).trans hw)
    _ ≤ 1 := ha

/-- For `|Re w| ≤ |w|/4` the point `w` does not lie on the real axis. -/
lemma far_from_axis {w : ℂ} (hw : 0 < ‖w‖) (h1 : |w.re| ≤ ‖w‖ / 4) : -w ∈ Complex.slitPlane := by
  have h2 := Complex.norm_le_abs_re_add_abs_im w
  have h3 : 0 < |w.im| := by linarith
  refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
  rw [Complex.neg_im, neg_ne_zero]; exact abs_pos.1 h3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- In the window there are no other sizes. -/
lemma window_facts (q : ℝ → ℝ) (A : ℝ → ℂ) (ε : ℝ) (c w : ℂ) : (sizeM E (wD q A ε c w) ε).f₁ = wD q A ε c w ∧
    (sizeM E (wD q A ε c w) ε).f₂ = fun _ => 0 := by
  constructor
  · funext l
    show (Icc (1 - ε) (1 + ε)).indicator (wD q A ε c w) l = wD q A ε c w l
    by_cases hl : l ∈ Icc (1 - ε) (1 + ε)
    · rw [indicator_of_mem hl]
    · rw [indicator_of_notMem hl, wD, indicator_of_notMem hl]
  · funext l
    show (Icc (1 - ε) (1 + ε))ᶜ.indicator (wD q A ε c w) l = 0
    by_cases hl : l ∈ Icc (1 - ε) (1 + ε)
    · exact indicator_of_notMem (fun h : l ∈ (Icc (1 - ε) (1 + ε))ᶜ => h hl) _
    · rw [indicator_of_mem (show l ∈ (Icc (1 - ε) (1 + ε))ᶜ from hl), wD, indicator_of_notMem hl]

lemma window_integral (q : ℝ → ℝ) (A : ℝ → ℂ) (ε : ℝ) (c w : ℂ) :
    ∫ l, (sizeM E (wD q A ε c w) ε).f₁ l = ∫ l in Icc (1 - ε) (1 + ε), wD q A ε c w l := by
  rw [← integral_indicator measurableSet_Icc]; rfl

lemma window_err (q : ℝ → ℝ) (A : ℝ → ℂ) (ε : ℝ) (c w : ℂ) (κ₀ G C : ℝ) :
    Integrable (fun l => ‖(sizeM E (wD q A ε c w) ε).f₂ l‖ * Real.exp (C * κ₀ * gr (sizeM E (wD q A ε c w) ε) l)) ∧
      err (sizeM E (wD q A ε c w) ε) volume κ₀ ε G C = BB E κ₀ G * ε := by
  rw [err, tail, (window_facts (E := E) q A ε c w).2]
  simp

/-- **The errors for large `|w|`** with the price of contact. -/
lemma eventually_errors' (hS : Saddle q q' q'' q''' A ε₁ c₀ C₀) {κ₀ : ℝ} (hκ : 1 ≤ κ₀) {cR Cq c : ℝ} (hcR : 0 ≤ cR)
    (hCq : 0 ≤ Cq) (hc1 : 1 ≤ c) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop, 1 ≤ Real.log N ∧
      ∀ ε : ℝ, c⁻¹ * N ^ (-(1 / 3) : ℝ) ≤ ε → ε ≤ c * εw (4 ^ dm E + 1 + 1) N → 0 < ε ∧ ε ≤ ε₁ ∧
        cR * Real.log N * (Cq * ε ^ 2) ≤ 1 ∧ BB E κ₀ (GX (XS q'' C₀ (2 * N))) * ε ≤ K / Real.log N ∧
          saddleErr c₀ C₀ (N / 2) ≤ K / Real.log N ∧ NS c₀ C₀ ≤ N / 2 ∧ (N / 2) ^ (-(2 / 5) : ℝ) ≤ ε := by
  obtain ⟨K, hK, hev⟩ := eventually_errors hS (4 ^ dm E + 1) hcR hCq hc1
  have hκ0 : 0 < κ₀ := zero_lt_one.trans_le hκ
  set k := (4 : ℝ) ^ (4 ^ dm E + 1) * κ₀ ^ (4 ^ dm E + 2) with hk
  have hk1 : 1 ≤ k := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hκ)
  refine ⟨k * K, by positivity, ?_⟩
  filter_upwards [hev] with N hN
  obtain ⟨h1, h2⟩ := hN
  have hl0 : 0 < Real.log N := by linarith
  refine ⟨h1, fun ε hεlo hεhi => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h2 ε hεlo hεhi
  have hG1 : 1 ≤ GX (XS q'' C₀ (2 * N)) := one_le_GX (le_max_left _ _)
  refine ⟨g1, g2, g3, ?_, ?_, g6, g7⟩
  · have e1 : BB E κ₀ (GX (XS q'' C₀ (2 * N))) ≤ k * GX (XS q'' C₀ (2 * N)) ^ (4 ^ dm E + 1) := by
      have e2 : 2 * (1 + GX (XS q'' C₀ (2 * N))) ≤ 4 * GX (XS q'' C₀ (2 * N)) := by linarith
      calc _ ≤ (4 * GX (XS q'' C₀ (2 * N))) ^ (4 ^ dm E + 1) * κ₀ ^ (4 ^ dm E + 2) := by rw [BB]; gcongr
        _ = _ := by rw [hk, mul_pow]; ring
    calc _ ≤ k * GX (XS q'' C₀ (2 * N)) ^ (4 ^ dm E + 1) * ε := mul_le_mul_of_nonneg_right e1 g1.le
      _ = k * (GX (XS q'' C₀ (2 * N)) ^ (4 ^ dm E + 1) * ε) := by ring
      _ ≤ k * (K / Real.log N) := mul_le_mul_of_nonneg_left g4 (by positivity)
      _ = _ := by ring
  · refine g5.trans ?_
    have : K ≤ k * K := le_mul_of_one_le_left hK.le hk1
    gcongr

variable [Nontrivial E]

/-- **Bodies near a saddle point at fixed fugacity: the gas law.** Bodies `x + l K` of the sizes `|l - 1| ≤ ε` have the density
`c A(l) e^(w q(l))` with a saddle point at `l = 1`. For large `|w|` with `|Re w| ≤ c_R ln |w|` and for every
window `c_W⁻¹ |w|^(-1/3) ≤ ε ≤ c_W (ln |w|)^(-m-1)`, `m = 4^d + 1`, their partition function in any region `Λ`
is the one of the bodies of unit diameter at the activity `YS` of the critical bodies, up to a factor `e^L` with
`|L| ≤ C |Λ| / ln |w|`, as long as `|YS| ≤ ρ`, where `ρ` is any number below the critical activity. In
particular it has no zeros. The logarithm `ℓ` is the one that vanishes at zero activity. -/
theorem critical_gas_law (hS : Saddle q q' q'' q''' A ε₁ c₀ C₀) {ρ : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc E)
    {cR cW : ℝ} (hcR : 0 ≤ cR) (hcW : 1 ≤ cW) :
    ∃ C N₀ : ℝ, 0 < C ∧ ∀ w : ℂ, N₀ ≤ ‖w‖ → |w.re| ≤ cR * Real.log ‖w‖ → ∀ c : ℂ, ‖YS q'' c w‖ ≤ ρ →
      ∀ ε : ℝ, cW⁻¹ * ‖w‖ ^ (-(1 / 3) : ℝ) ≤ ε → ε ≤ cW * (Real.log ‖w‖ ^ (4 ^ dm E + 1 + 1))⁻¹ →
      ∀ {Λ : Set E}, MeasurableSet Λ → Bornology.IsBounded Λ →
        ∃ ℓ : ℂ → ℂ, IsLog (ZZ (sizeM E (wD q A ε c w) ε) volume Λ) ℓ ∧
          ‖ℓ 1 - HardSpheres.logXi 1 Λ (YS q'' c w)‖ ≤ C * volume.real Λ / Real.log ‖w‖ := by
  have hD := hS.D₀_pos
  obtain ⟨Cq, hCq0, hCq⟩ := hS.q_upper
  set κ₀ := κS q'' c₀ C₀ with hκ₀
  obtain ⟨K, hK0, hev⟩ := eventually_errors' (E := E) hS (κ₀ := κ₀) (le_max_left _ _) hcR hCq0.le hcW
  set ρ₁ := (ρ + yc E) / 2 with hρ₁
  have hρρ₁ : ρ < ρ₁ := by rw [hρ₁]; linarith
  have hρ₁y : ρ₁ < yc E := by rw [hρ₁]; linarith
  have hρ₁0 : 0 < ρ₁ := hρ.trans hρρ₁
  obtain ⟨C₂, C, δ, _, hC0, hδ0, hgas⟩ := gas_law_log (E := E) hρ₁0 hρ₁y
  set CL := refC E ρ₁ with hCL
  have hCL0 : 0 < CL := zero_lt_one.trans_le (one_le_refC (below_of_lt hρ₁0.le hρ₁y) hρ₁0.le)
  have hsmall : Tendsto (fun N : ℝ => K / Real.log N) atTop (𝓝 0) :=
    Tendsto.const_div_atTop Real.tendsto_log_atTop _
  have hη : 0 < min δ (min (D₀ q'' / 2) ((ρ₁ - ρ) * D₀ q'' / ρ)) := by
    have : 0 < ρ₁ - ρ := by linarith
    positivity
  have hlogN : ∀ᶠ N : ℝ in atTop, cR * Real.log N ≤ N / 4 := by
    have h1 := (Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (4 * (cR + 1)) by positivity))
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with N hN hN1
    have h2 : 0 ≤ Real.log N := Real.log_nonneg hN1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg h2, abs_of_nonneg (by linarith)] at hN
    calc cR * Real.log N ≤ (cR + 1) * (1 / (4 * (cR + 1)) * N) := by gcongr; linarith
      _ = N / 4 := by field_simp
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (((hev.and (hsmall.eventually (gt_mem_nhds hη))).and hlogN).and
    (eventually_ge_atTop (1 : ℝ)))
  refine ⟨C * K + CL * (ρ * (K / D₀ q'')), N₀, by positivity, fun w hw hwre c hcY ε hεlo hεhi {Λ} hΛ hΛb => ?_⟩
  obtain ⟨⟨⟨⟨h1, hwin⟩, h7⟩, h8⟩, h9⟩ := hN₀ ‖w‖ hw
  obtain ⟨h2, h3, h4, h5, h6, h6', h6''⟩ := hwin ε hεlo hεhi
  set l := Real.log ‖w‖ with hl
  have hl0 : 0 < l := by linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have h7a : K / l ≤ δ := h7.le.trans (min_le_left _ _)
  have h7b : K / l ≤ D₀ q'' / 2 := h7.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h7c : K / l ≤ (ρ₁ - ρ) * D₀ q'' / ρ := h7.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hB := re_le_one hS hCq0.le hCq h3 hwre h4
  have hserr : saddleErr c₀ C₀ ‖w‖ ≤ K / l := (saddleErr_anti hS.c0 hS.C0 (by positivity) (by linarith)).trans h6
  have hwε : ‖w‖ ^ (-(2 / 5) : ℝ) ≤ ε :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)).trans h6''
  have hYρ₁ : ‖YS q'' c w‖ ≤ ρ₁ := hcY.trans hρρ₁.le
  have hv := measureReal_nonneg (μ := (volume : Measure E)) (s := Λ)
  by_cases hc : c = 0
  · -- no bodies at all
    have hY : YS q'' c w = 0 := by rw [YS, hc]; simp
    have h11 : ∀ z, act₀ (sizeM E (wD q A ε c w) ε) Λ z = fun _ => 0 := fun z => by
      funext X
      rw [act₀, (window_facts (E := E) q A ε c w).1, (window_facts (E := E) q A ε c w).2, wD, hc]
      by_cases hX : X.2 ∈ Icc (1 - ε) (1 + ε)
      · rw [indicator_of_mem hX]; simp
      · rw [indicator_of_notMem hX]; simp
    refine ⟨fun _ => 0, ⟨continuousOn_const, rfl, fun z _ => ?_⟩, ?_⟩
    · rw [ZZ, h11, Z_zero, Complex.exp_zero]
    · rw [hY, HardSpheres.logXi_zero, sub_zero, norm_zero]; positivity
  obtain ⟨e1, e2⟩ := saddle_density hS h3 (by linarith) hwε hB (hserr.trans h7b) hc (N := 2 * ‖w‖) (by linarith)
  set I := ∫ l in Icc (1 - ε) (1 + ε), wD q A ε c w l with hI
  -- the total activity
  have e3 : ‖I - YS q'' c w‖ ≤ ρ * (K / D₀ q'') / l := by
    refine e1.trans ?_
    calc _ ≤ ρ * (K / l / D₀ q'') := by
          have := saddleErr_nonneg hS.c0 hS.C0 hw0
          gcongr
      _ = _ := by field_simp
  have e4 : ‖I‖ ≤ ρ₁ := by
    have h10 := norm_le_norm_add_norm_sub' I (YS q'' c w)
    have h11 : ρ * (K / D₀ q'') / l ≤ ρ₁ - ρ := by
      calc _ = ρ / D₀ q'' * (K / l) := by field_simp
        _ ≤ ρ / D₀ q'' * ((ρ₁ - ρ) * D₀ q'' / ρ) := mul_le_mul_of_nonneg_left h7c (by positivity)
        _ = _ := by field_simp
    linarith
  have hyp := hyp_mono (size_hyp (E := E) e2) e4
  have hint := window_integral (E := E) q A ε c w
  have hG1 : 1 ≤ GX (XS q'' C₀ (2 * ‖w‖)) := one_le_GX (le_max_left _ _)
  obtain ⟨w1, w2⟩ := window_err (E := E) q A ε c w κ₀ (GX (XS q'' C₀ (2 * ‖w‖))) C₂
  have herr : err (sizeM E (wD q A ε c w) ε) volume κ₀ ε (GX (XS q'' C₀ (2 * ‖w‖))) C₂ ≤ K / l := by rw [w2]; exact h5
  obtain ⟨ℓ, h11, h12⟩ := hgas _ volume hyp hG1 w1 (herr.trans h7a) hΛ hΛb
  have h13 := h12 1 (mem_closedBall_zero_iff.2 (by simp))
  rw [one_mul, hint] at h13
  have h14 := logXi_lipschitz hΛ hΛb hρ₁0.le hρ₁y hYρ₁ e4
  refine ⟨ℓ, h11, ?_⟩
  calc _ ≤ ‖ℓ 1 - HardSpheres.logXi 1 Λ I‖ + ‖HardSpheres.logXi 1 Λ I - HardSpheres.logXi 1 Λ (YS q'' c w)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * volume.real Λ * (K / l) + volume.real Λ * CL * (ρ * (K / D₀ q'') / l) :=
        add_le_add (h13.trans (mul_le_mul_of_nonneg_left herr (by positivity)))
          (h14.trans (mul_le_mul_of_nonneg_left e3 (by positivity)))
    _ = _ := by ring

end Critical

section CriticalZeros

variable {q q' q'' q''' : ℝ → ℝ} {A : ℝ → ℂ} {ε₁ c₀ C₀ : ℝ}

/-- **The activity of the critical bodies as a function of `w`**: `Y(w) = C_Y (-w)^b e^(-w)`. -/
noncomputable def Yl (b : ℝ) (CY : ℂ) (w : ℂ) : ℂ := CY * (-w) ^ (b : ℂ) * Complex.exp (-w)

/-- The corresponding prefactor of the density. -/
noncomputable def cl (q'' : ℝ → ℝ) (b : ℝ) (CY : ℂ) (w : ℂ) : ℂ := Yl b CY w * (-w) ^ (1 / 2 : ℂ) / ((D₀ q'' : ℝ) : ℂ)

/-- **The partition function of the bodies near the critical size**, as a function of `w`. -/
noncomputable def XiW (E : Type) [NormedAddCommGroup E] [MeasureSpace E] (q q'' : ℝ → ℝ) (A : ℝ → ℂ) (b : ℝ) (CY : ℂ)
    (ε : ℝ) (Λ : Set E) (w : ℂ) : ℂ := ZZ (sizeM E (wD q A ε (cl q'' b CY w) w) ε) volume Λ 1

lemma Yl_ne_zero {b : ℝ} {CY w : ℂ} (hC : CY ≠ 0) (hw : w ≠ 0) : Yl b CY w ≠ 0 :=
  mul_ne_zero (mul_ne_zero hC (by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.2 hw)]; exact Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

variable (hS : Saddle q q' q'' q''' A ε₁ c₀ C₀)
include hS

lemma YS_cl {b : ℝ} {CY w : ℂ} (hw : w ≠ 0) : YS q'' (cl q'' b CY w) w = Yl b CY w := by
  have h1 : ((D₀ q'' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.D₀_pos.ne'
  have h2 : (-w) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.2 hw)]; exact Complex.exp_ne_zero _
  rw [YS, cl]; field_simp

lemma cl_ne_zero {b : ℝ} {CY w : ℂ} (hC : CY ≠ 0) (hw : w ≠ 0) : cl q'' b CY w ≠ 0 := by
  have h1 : ((D₀ q'' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.D₀_pos.ne'
  have h2 : (-w) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.2 hw)]; exact Complex.exp_ne_zero _
  exact div_ne_zero (mul_ne_zero (Yl_ne_zero hC hw) h2) h1

omit hS in
lemma differentiableAt_cl (b : ℝ) (CY : ℂ) {w : ℂ} (hw : -w ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (cl q'' b CY) w := by
  have e1 : ∀ r : ℂ, DifferentiableAt ℂ (fun w : ℂ => (-w) ^ r) w := fun r =>
    ((differentiableAt_id.neg).cpow_const hw : _)
  have e2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-w)) w := by fun_prop
  exact ((((e1 (b : ℂ)).const_mul CY).mul e2).mul (e1 (1 / 2))).div_const _

omit hS in
/-- The variation of the logarithm in a convex set outside the cut. -/
lemma log_var' {N : ℝ} (hN : 0 < N) {s : Set ℂ} (hs : Convex ℝ s) (hz : ∀ z ∈ s, z ∈ Complex.slitPlane ∧ N ≤ ‖z‖)
    {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s) : ‖Complex.log b - Complex.log a‖ ≤ N⁻¹ * ‖b - a‖ := by
  refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.log) (f' := fun z => z⁻¹) (fun z hzs => ?_)
    (fun z hzs => ?_) ha hb
  · exact (Complex.hasDerivAt_log (hz z hzs).1).hasDerivWithinAt
  · rw [norm_inv]; exact inv_anti₀ hN (hz z hzs).2

omit hS in
/-- The variation of the logarithm far from the real axis. -/
lemma log_var {N : ℝ} (hN : 0 < N) {a b : ℂ} (h : (N < a.im ∧ N < b.im) ∨ (a.im < -N ∧ b.im < -N)) :
    ‖Complex.log b - Complex.log a‖ ≤ N⁻¹ * ‖b - a‖ := by
  have key : ∀ z : ℂ, N < |z.im| → z ∈ Complex.slitPlane ∧ N ≤ ‖z‖ := fun z hz =>
    ⟨Complex.mem_slitPlane_iff.2 (Or.inr fun h0 => by rw [h0, abs_zero] at hz; linarith),
      hz.le.trans (Complex.abs_im_le_norm z)⟩
  rcases h with h | h
  · refine log_var' hN (s := {z | N < z.im}) (convex_halfSpace_im_gt N) (fun z hz => key z ?_) h.1 h.2
    exact (show N < z.im from hz).trans_le (le_abs_self _)
  · refine log_var' hN (s := {z | z.im < -N}) (convex_halfSpace_im_lt (-N)) (fun z hz => key z ?_) h.1 h.2
    have h1 : z.im < -N := hz
    rw [abs_of_neg (by linarith)]; linarith

omit hS in
/-- **The coordinate at a solution.** In the coordinate `v = w - w₁ - b ln (w/w₁)` the activity is `Y(w) = Y(w₁) e^(-v)`
without any error, and `v = (w - w₁)(1 + O(1/|w₁|))`. The function `φ` is the inverse, `w = φ(v)`, for `|v| < 1/2`. -/
theorem exists_coord (b : ℝ) {w₁ : ℂ} (h4 : 4 ≤ ‖w₁‖) (hb : 8 * |b| ≤ ‖w₁‖)
    (hsl : ∀ z ∈ closedBall (-w₁) 1, z ∈ Complex.slitPlane) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 (1 / 2)) ∧ InjOn φ (ball 0 (1 / 2)) ∧
      (∀ v ∈ ball (0 : ℂ) (1 / 2), deriv φ v ≠ 0) ∧
      (∀ v ∈ ball (0 : ℂ) (1 / 2), v = φ v - w₁ - b * (Complex.log (-φ v) - Complex.log (-w₁))) ∧
      (∀ v ∈ ball (0 : ℂ) (1 / 2), ‖φ v - w₁ - v‖ ≤ 2 * |b| / ‖w₁‖ * ‖v‖) ∧
      (∀ v ∈ ball (0 : ℂ) (1 / 2), ‖φ v - w₁‖ ≤ 6 / 5 * ‖v‖) ∧
      ∀ CY, ∀ v ∈ ball (0 : ℂ) (1 / 2), Yl b CY (φ v) = Yl b CY w₁ * Complex.exp (-v) := by
  set N := ‖w₁‖ with hN
  have hN0 : 0 < N := by linarith
  have hz : ∀ z ∈ closedBall (-w₁) 1, z ∈ Complex.slitPlane ∧ 3 / 4 * N ≤ ‖z‖ := fun z hz => by
    refine ⟨hsl z hz, ?_⟩
    have h1 := mem_closedBall.1 hz
    rw [dist_comm, dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (-w₁) z
    rw [norm_neg] at h2
    linarith
  -- the coordinate as a function of `u = w - w₁`
  set V : ℂ → ℂ := fun u => u - b * (Complex.log (-(w₁ + u)) - Complex.log (-w₁)) with hV
  have hV0 : V 0 = 0 := by simp [hV]
  have hmem : ∀ u ∈ ball (0 : ℂ) 1, -(w₁ + u) ∈ closedBall (-w₁) 1 := fun u hu => by
    rw [mem_closedBall, dist_eq_norm, show -(w₁ + u) - -w₁ = -u by ring, norm_neg]; exact (mem_ball_zero_iff.1 hu).le
  have hlip : ∀ u ∈ ball (0 : ℂ) 1, ∀ u' ∈ ball (0 : ℂ) 1,
      ‖(V u - V u') - (u - u')‖ ≤ 4 * |b| / (3 * N) * ‖u - u'‖ := fun u hu u' hu' => by
    have h1 := log_var' (N := 3 / 4 * N) (by positivity) (convex_closedBall _ _) hz (hmem u' hu') (hmem u hu)
    rw [show -(w₁ + u) - -(w₁ + u') = -(u - u') by ring, norm_neg] at h1
    have h2 : (V u - V u') - (u - u') = -(b * (Complex.log (-(w₁ + u)) - Complex.log (-(w₁ + u')))) := by
      simp only [hV]; ring
    rw [h2, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |b| * ((3 / 4 * N)⁻¹ * ‖u - u'‖) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = _ := by field_simp
  have hc : 4 * |b| / (3 * N) ≤ 1 / 6 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hlip' : ∀ u ∈ ball (0 : ℂ) 1, ∀ u' ∈ ball (0 : ℂ) 1, ‖(V u - V u') - (u - u')‖ ≤ 1 / 6 * ‖u - u'‖ :=
    fun u hu u' hu' => (hlip u hu u' hu').trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  -- it is one-to-one
  have hinj : ∀ u ∈ ball (0 : ℂ) 1, ∀ u' ∈ ball (0 : ℂ) 1, ‖u - u'‖ ≤ 6 / 5 * ‖V u - V u'‖ := fun u hu u' hu' => by
    have h1 := hlip' u hu u' hu'
    have h2 := norm_le_norm_add_norm_sub (V u - V u') (u - u')
    linarith
  -- its values fill the disk
  have hap : ApproximatesLinearOn V (ContinuousLinearMap.id ℂ ℂ) (ball 0 1) (1 / 6) := fun u hu u' hu' => by
    have h1 := hlip' u hu u' hu'
    rw [ContinuousLinearMap.id_apply]
    refine h1.trans (le_of_eq ?_)
    norm_num
  have hsurj : ∀ v ∈ ball (0 : ℂ) (1 / 2), ∃ u ∈ ball (0 : ℂ) 1, V u = v := fun v hv => by
    have h1 := hap.surjOn_closedBall_of_nonlinearRightInverse ⟨id, 1, fun y => by simp, fun y => rfl⟩ (ε := 9 / 10)
      (b := 0) (by norm_num) (closedBall_subset_ball (by norm_num))
    obtain ⟨u, hu, h3⟩ := h1 (show v ∈ _ by
      rw [hV0, mem_closedBall_zero_iff]
      refine (mem_ball_zero_iff.1 hv).le.trans ?_
      push_cast; norm_num)
    exact ⟨u, closedBall_subset_ball (by norm_num) hu, h3⟩
  choose! g hg1 hg2 using hsurj
  have h01 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hgl : ∀ v ∈ ball (0 : ℂ) (1 / 2), ∀ v' ∈ ball (0 : ℂ) (1 / 2), ‖g v - g v'‖ ≤ 6 / 5 * ‖v - v'‖ :=
    fun v hv v' hv' => by
      have := hinj _ (hg1 v hv) _ (hg1 v' hv')
      rwa [hg2 v hv, hg2 v' hv'] at this
  have hgc : ContinuousOn g (ball 0 (1 / 2)) :=
    (LipschitzOnWith.of_dist_le_mul (K := 6 / 5) fun v hv v' hv' => by
      rw [dist_eq_norm, dist_eq_norm]
      refine (hgl v hv v' hv').trans (le_of_eq ?_)
      norm_num).continuousOn
  -- the derivatives
  have hVd : ∀ u ∈ ball (0 : ℂ) 1, HasDerivAt V (1 - b * (-1 / -(w₁ + u))) u := fun u hu => by
    have h1 : HasDerivAt (fun u : ℂ => -(w₁ + u)) (-1) u := ((hasDerivAt_id u).const_add w₁).fun_neg
    have h2 := (h1.clog (hsl _ (hmem u hu))).sub_const (Complex.log (-w₁))
    exact (hasDerivAt_id u).fun_sub (h2.const_mul (b : ℂ))
  have hVne : ∀ u ∈ ball (0 : ℂ) 1, (1 - b * (-1 / -(w₁ + u)) : ℂ) ≠ 0 := fun u hu h => by
    have h1 := (hz _ (hmem u hu)).2
    have h2 := congrArg norm (sub_eq_zero.1 h).symm
    have h3 : 0 < ‖-(w₁ + u)‖ := lt_of_lt_of_le (by positivity) h1
    rw [norm_mul, norm_div, norm_neg (1 : ℂ), norm_one, Complex.norm_real, Real.norm_eq_abs, mul_one_div,
      div_eq_one_iff_eq h3.ne'] at h2
    linarith
  have hder : ∀ v ∈ ball (0 : ℂ) (1 / 2), HasDerivAt (fun v => w₁ + g v) (1 - b * (-1 / -(w₁ + g v)))⁻¹ v :=
    fun v hv => (HasDerivAt.of_local_left_inverse (hgc.continuousAt (isOpen_ball.mem_nhds hv)) (hVd _ (hg1 v hv))
      (hVne _ (hg1 v hv)) (Filter.eventually_of_mem (isOpen_ball.mem_nhds hv) fun v' hv' => hg2 v' hv')).const_add w₁
  refine ⟨fun v => w₁ + g v, fun v hv => (hder v hv).differentiableAt.differentiableWithinAt, fun v hv v' hv' h => ?_,
    fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun CY v hv => ?_⟩
  · rw [← hg2 v hv, ← hg2 v' hv', add_left_cancel h]
  · rw [(hder v hv).deriv]; exact inv_ne_zero (hVne _ (hg1 v hv))
  · beta_reduce
    rw [add_sub_cancel_left]; exact (hg2 v hv).symm
  · have h1 := hlip _ (hg1 v hv) 0 h01
    have h2 := hinj _ (hg1 v hv) 0 h01
    rw [hV0, hg2 v hv, sub_zero, sub_zero] at h1 h2
    beta_reduce
    rw [add_sub_cancel_left, norm_sub_rev]
    calc _ ≤ 4 * |b| / (3 * N) * (6 / 5 * ‖v‖) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 8 / 5 * (|b| / N * ‖v‖) := by field_simp; ring
      _ ≤ 2 * (|b| / N * ‖v‖) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  · have h2 := hinj _ (hg1 v hv) 0 h01
    rw [hV0, hg2 v hv, sub_zero, sub_zero] at h2
    beta_reduce
    rwa [add_sub_cancel_left]
  · beta_reduce
    have h1 := hg2 v hv
    simp only [hV] at h1
    have h2 : -w₁ ≠ 0 := Complex.slitPlane_ne_zero (hsl _ (mem_closedBall_self zero_le_one))
    have h3 : -(w₁ + g v) ≠ 0 := Complex.slitPlane_ne_zero (hsl _ (hmem _ (hg1 v hv)))
    have h5 : Complex.log (-(w₁ + g v)) * b + -(w₁ + g v) = Complex.log (-w₁) * b + -w₁ + -v := by
      linear_combination -h1
    rw [Yl, Yl, Complex.cpow_def_of_ne_zero h2, Complex.cpow_def_of_ne_zero h3, mul_assoc, ← Complex.exp_add, h5,
      Complex.exp_add, Complex.exp_add]
    ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- **The partition function of the critical bodies is analytic in `w`** away from the positive real axis. -/
theorem XiW_analytic {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ ε₁) (b : ℝ) (CY : ℂ) {w₁ : ℂ} {r : ℝ}
    (hr : ∀ w ∈ closedBall w₁ r, -w ∈ Complex.slitPlane) {Λ : Set E} (hΛ : MeasurableSet Λ)
    (hΛb : Bornology.IsBounded Λ) : DifferentiableOn ℂ (XiW E q q'' A b CY ε Λ) (ball w₁ r) := by
  have hcont : ContinuousOn (cl q'' b CY) (closedBall w₁ r) := fun w hw =>
    (differentiableAt_cl b CY (hr w hw)).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall w₁ r).exists_bound_of_continuousOn hcont
  -- a common bound for the exponent
  obtain ⟨Q, hQ⟩ := (isCompact_Icc (a := 1 - ε) (b := 1 + ε)).exists_bound_of_continuousOn hS.cq0.continuousOn
  set B := (‖w₁‖ + r) * Q with hB
  have hexp : ∀ w ∈ ball w₁ r, ∀ l ∈ Icc (1 - ε) (1 + ε), w.re * q l ≤ B := by
    intro w hw l hl
    have h1 : ‖w‖ ≤ ‖w₁‖ + r := by
      have h2 := norm_le_norm_add_norm_sub' w w₁
      have h3 : ‖w - w₁‖ < r := by rw [← dist_eq_norm]; exact hw
      linarith
    calc w.re * q l ≤ |w.re * q l| := le_abs_self _
      _ = |w.re| * |q l| := abs_mul _ _
      _ ≤ (‖w₁‖ + r) * Q := mul_le_mul ((Complex.abs_re_le_norm w).trans h1) (hQ l hl) (abs_nonneg _)
          ((norm_nonneg _).trans h1)
  have hsum : ∀ w l, (sizeM E (wD q A ε (cl q'' b CY w) w) ε).f₁ l + (sizeM E (wD q A ε (cl q'' b CY w) w) ε).f₂ l =
      wD q A ε (cl q'' b CY w) w l := fun w l => by
    rw [(window_facts (E := E) q A ε _ w).1, (window_facts (E := E) q A ε _ w).2, add_zero]
  have hM : (sizeM E (fun _ => 0) ε).o = fun X X' : E × ℝ => dist X.1 X'.1 ≤ (X.2 + X'.2) / 2 := rfl
  have hmo : MeasurableSet {p : (E × ℝ) × (E × ℝ) | dist p.1.1 p.2.1 ≤ (p.1.2 + p.2.2) / 2} := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    exact measurableSet_le (measurable_fst.fst.dist measurable_snd.fst)
      ((measurable_fst.snd.add measurable_snd.snd).div_const 2)
  refine ZZ_analytic (ν := (volume : Measure ℝ)) isOpen_ball (M := fun w => sizeM E (wD q A ε (cl q'' b CY w) w) ε)
    (o := fun X X' : E × ℝ => dist X.1 X'.1 ≤ (X.2 + X'.2) / 2) (fun _ => rfl) hmo (fun X Y h => by
      rw [dist_comm]; linarith) hΛ hΛb (fun l => ?_) (fun w _ => ?_)
    (H := (Icc (1 - ε) (1 + ε)).indicator fun _ => K * (2 * C₀ * Real.exp B))
    ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))) fun w hw l => ?_
  · simp only [hsum]
    by_cases hl : l ∈ Icc (1 - ε) (1 + ε)
    · have h1 : (fun w => wD q A ε (cl q'' b CY w) w l) =
          fun w => cl q'' b CY w * (A l * Complex.exp (w * (q l : ℂ))) := by
        funext w; rw [wD, indicator_of_mem hl]
      rw [h1]
      intro w hw
      have h2 := differentiableAt_cl (q'' := q'') b CY (hr w (ball_subset_closedBall hw))
      have h3 : DifferentiableAt ℂ (fun w : ℂ => A l * Complex.exp (w * (q l : ℂ))) w := by fun_prop
      exact (h2.mul h3).differentiableWithinAt
    · have h1 : (fun w => wD q A ε (cl q'' b CY w) w l) = fun _ => 0 := by
        funext w; rw [wD, indicator_of_notMem hl]
      rw [h1]; exact differentiableOn_const _
  · simp only [hsum]; exact hS.measurable_wD h0 hε _ w
  · rw [hsum]
    by_cases hl : l ∈ Icc (1 - ε) (1 + ε)
    · rw [indicator_of_mem hl]
      refine (hS.norm_wD_le hε (hexp w hw) l).trans ?_
      have hC : 0 ≤ C₀ := zero_le_one.trans hS.C0
      exact mul_le_mul_of_nonneg_right (hK w (ball_subset_closedBall hw)) (by positivity)
    · rw [wD, indicator_of_notMem hl, indicator_of_notMem hl, norm_zero]

end CriticalZeros

section CriticalZeros2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- **Bodies near a saddle point at fixed fugacity: zeros.** For every `δ ≤ 1/2` there are a number `κ > 0` and a set `𝓛`
of regions that contains all sufficiently large ones. Both depend on the norm and on `δ` only. Let
`Y(w) = C_Y (-w)^b e^(-w)` be the activity of the critical bodies. For every saddle point, every `b` and all `c_R`,
`c_W` there is `R₀` with the following property for all `Λ ∈ 𝓛` and all constants `C_Y ≠ 0`. For every solution
`w₁` of `Y(w₁) = -yc` with `|w₁| ≥ R₀` and `|Re w₁| ≤ c_R ln |w₁|`, and for every window
`c_W⁻¹ |w₁|^(-1/3) ≤ ε ≤ c_W (ln |w₁|)^(-m-1)`, `m = 4^d + 1`, the partition function of the bodies with
sizes `|l - 1| ≤ ε` has more than `κ |Λ|` zeros `w` with `|w - w₁| < δ`. -/
theorem critical_zeros {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) : ∃ κ : ℝ, 0 < κ ∧ ∃ 𝓛 ∈ vanHove E,
    ∀ {q q' q'' q''' : ℝ → ℝ} {A : ℝ → ℂ} {ε₁ c₀ C₀ : ℝ}, Saddle q q' q'' q''' A ε₁ c₀ C₀ → ∀ (b : ℝ) {cR cW : ℝ},
      0 ≤ cR → 1 ≤ cW → ∃ R₀ : ℝ, ∀ Λ ∈ 𝓛, ∀ CY : ℂ, CY ≠ 0 → ∀ w₁ : ℂ, R₀ ≤ ‖w₁‖ →
      |w₁.re| ≤ cR * Real.log ‖w₁‖ → Yl b CY w₁ = -(yc E : ℂ) → ∀ ε : ℝ, cW⁻¹ * ‖w₁‖ ^ (-(1 / 3) : ℝ) ≤ ε →
        ε ≤ cW * (Real.log ‖w₁‖ ^ (4 ^ dm E + 1 + 1))⁻¹ →
          ManyZeros (XiW E q q'' A b CY ε Λ) (ball w₁ δ) (ball w₁ δ) (κ * volume.real Λ) := by
  have hv₀0 : 0 < δ / 8 := by positivity
  obtain ⟨C₂, δ₁, κ, _, hδ₁, hκ, hfam⟩ := zeros_of_family (E := E) hv₀0 (by linarith)
  refine ⟨κ, hκ, _, hfam.and vanHove_region, fun {q q' q'' q''' A ε₁ c₀ C₀} hS b {cR cW} hcR hcW => ?_⟩
  set κ₀ := κS q'' c₀ C₀ with hκ₀
  have hD := hS.D₀_pos
  set y := yc E with hy
  have hy0 : 0 < y := yc_pos
  have he := Real.exp_pos 1
  set v₀ := δ / 8 with hv₀
  obtain ⟨Cq, hCq0, hCq⟩ := hS.q_upper
  obtain ⟨K, hK0, hev⟩ := eventually_errors' (E := E) hS (κ₀ := κ₀) (le_max_left _ _) (cR := cR + 1) (by linarith)
    hCq0.le hcW
  have hsmall : Tendsto (fun N : ℝ => K / Real.log N) atTop (𝓝 0) :=
    Tendsto.const_div_atTop Real.tendsto_log_atTop _
  set η := min δ₁ (min (D₀ q'' / 2) (δ₁ * D₀ q'' / (y * Real.exp 1))) with hη
  have hη0 : 0 < η := by positivity
  have hlogN : ∀ᶠ N : ℝ in atTop, (cR + 1) * Real.log N ≤ N / 8 := by
    have h1 := (Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (8 * (cR + 1)) by positivity))
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with N hN hN1
    have h2 : 0 ≤ Real.log N := Real.log_nonneg hN1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg h2, abs_of_nonneg (by linarith)] at hN
    calc (cR + 1) * Real.log N ≤ (cR + 1) * (1 / (8 * (cR + 1)) * N) := by gcongr
      _ = N / 8 := by field_simp
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (((hev.and (hsmall.eventually (gt_mem_nhds hη0))).and hlogN).and
    ((eventually_ge_atTop (4 : ℝ)).and (eventually_ge_atTop (8 * |b|))))
  refine ⟨R₀, fun Λ hΛ𝓛 CY hC w₁ hw₁ hre hsol ε hεlo hεhi => ?_⟩
  obtain ⟨hfam, hreg⟩ := hΛ𝓛
  obtain ⟨hbox, hboxb, _⟩ := hreg
  obtain ⟨⟨⟨⟨h1, hwin⟩, h7⟩, h8⟩, h10, h11⟩ := hR₀ ‖w₁‖ hw₁
  obtain ⟨h2, h3, h4, h5, h6, h6', h6''⟩ := hwin ε hεlo hεhi
  set N := ‖w₁‖ with hN
  set l := Real.log N with hl
  have hl0 : 0 < l := by linarith
  have hN0 : 0 < N := by linarith
  have h7a : K / l ≤ δ₁ := h7.le.trans (min_le_left _ _)
  have h7b : K / l ≤ D₀ q'' / 2 := h7.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h7c : K / l ≤ δ₁ * D₀ q'' / (y * Real.exp 1) := h7.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hG1 : 1 ≤ GX (XS q'' C₀ (2 * N)) := one_le_GX (le_max_left _ _)
  -- points near the solution
  have hpt : ∀ w : ℂ, ‖w - w₁‖ ≤ 1 → N / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * N ∧ |w.re| ≤ (cR + 1) * l ∧ -w ∈ Complex.slitPlane := by
    intro w hw
    have e1 := norm_sub_norm_le w₁ w
    rw [norm_sub_rev] at e1
    have e2 := norm_le_norm_add_norm_sub' w w₁
    have e3 : |w.re| ≤ (cR + 1) * l := by
      have e4 := (Complex.abs_re_le_norm (w - w₁)).trans hw
      rw [Complex.sub_re] at e4
      have e5 := abs_sub_abs_le_abs_sub w.re w₁.re
      nlinarith
    exact ⟨by linarith, by linarith, e3, far_from_axis (by linarith) (e3.trans (by linarith))⟩
  -- the coordinate at the solution
  obtain ⟨φ, hφd, hφi, hφ', _, _, hφn, hφY⟩ := exists_coord b h10 h11 fun z hz => by
    have e1 := mem_closedBall.1 hz
    rw [dist_eq_norm, ← norm_neg, show -(z - -w₁) = -z - w₁ by ring] at e1
    simpa using (hpt (-z) e1).2.2.2
  have hball : ∀ v ∈ ball (v₀ : ℂ) (3 * v₀), ‖v‖ < δ / 2 := by
    intro v hv
    have e1 := dist_triangle v (v₀ : ℂ) 0
    rw [dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv₀0] at e1
    have e2 := mem_ball.1 hv
    rw [hv₀] at *; linarith
  have hsub : ball (v₀ : ℂ) (3 * v₀) ⊆ ball 0 (1 / 2) := fun v hv => mem_ball_zero_iff.2 (by linarith [hball v hv])
  have hmaps : MapsTo φ (ball (v₀ : ℂ) (3 * v₀)) (ball w₁ δ) := fun v hv => by
    rw [mem_ball, dist_eq_norm]; linarith [hφn v (hsub hv), hball v hv]
  -- analyticity
  have hF : DifferentiableOn ℂ (XiW E q q'' A b CY ε Λ) (ball w₁ δ) := by
    refine XiW_analytic hS h2 h3 b CY (fun w hw => ?_) hbox hboxb
    exact (hpt w (by rw [← dist_eq_norm]; exact (mem_closedBall.1 hw).trans (by linarith))).2.2.2
  have key := hfam (volume : Measure ℝ) (fun v => sizeM E (wD q A ε (cl q'' b CY (φ v)) (φ v)) ε) hG1
    (fun v hv => by
      have hv' : v ∈ ball (v₀ : ℂ) (3 * v₀) := closedBall_subset_ball (by linarith) hv
      have hv1 := hball v hv'
      obtain ⟨p1, p2, p3, p4⟩ := hpt (φ v) (by linarith [hφn v (hsub hv')])
      have hw0 : φ v ≠ 0 := norm_pos_iff.1 (by linarith)
      have hB := re_le_one hS hCq0.le hCq h3 p3 h4
      have hserr : saddleErr c₀ C₀ ‖φ v‖ ≤ K / l := (saddleErr_anti hS.c0 hS.C0 (by positivity) p1).trans h6
      have hwε : ‖φ v‖ ^ (-(2 / 5) : ℝ) ≤ ε :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) p1 (by norm_num)).trans h6''
      obtain ⟨e1, e2⟩ := saddle_density hS h3 (h6'.trans p1) hwε hB (hserr.trans h7b)
        (cl_ne_zero hS (b := b) hC hw0) p2
      have hint := window_integral (E := E) q A ε (cl q'' b CY (φ v)) (φ v)
      obtain ⟨g1, g2⟩ := window_err (E := E) q A ε (cl q'' b CY (φ v)) (φ v) κ₀ (GX (XS q'' C₀ (2 * N))) C₂
      refine ⟨by rw [hint]; exact size_hyp (E := E) e2, g1, by rw [g2]; exact h5.trans h7a, ?_⟩
      -- the activity is `-yc e^(-v)`
      rw [YS_cl hS hw0, hφY CY v (hsub hv'), hsol] at e1
      have e5 : ‖-(y : ℂ) * Complex.exp (-v)‖ ≤ y * Real.exp 1 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, Complex.norm_exp]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)) hy0.le
        rw [norm_neg]; linarith
      have hse0 := saddleErr_nonneg hS.c0 hS.C0 (show 0 < ‖φ v‖ by linarith)
      rw [hint]
      refine e1.trans ?_
      calc _ ≤ y * Real.exp 1 * (δ₁ * D₀ q'' / (y * Real.exp 1) / D₀ q'') := by gcongr; exact hserr.trans h7c
        _ = δ₁ := by field_simp)
    (hF.comp (hφd.mono hsub) hmaps)
  have hres := key.comp (φ := φ) (F := XiW E q q'' A b CY ε Λ) (W := ball w₁ δ) isOpen_ball isOpen_ball
    (hφd.mono hsub) (hφi.mono hsub) (fun v hv => hφ' v (hsub hv)) hmaps hF (ball_subset_ball (by linarith))
      (fun v _ => rfl)
  obtain ⟨s, hs, hsU, F, hF', hfF⟩ := hres
  refine ⟨s, hs, fun w hw => ?_, F, hF', hfF⟩
  obtain ⟨v, hv, rfl⟩ := hsU w hw
  exact hmaps (ball_subset_ball (by linarith) hv)

/-- **The large solutions of the equation** `C_Y (-w)^b e^(-w) = Y₀`: for all large `n` there is one at
`w = 2 π i n + b ln (2 π n) + O(1)`. -/
theorem exists_solution {b : ℝ} {CY Y₀ : ℂ} (hC : CY ≠ 0) (hY : Y₀ ≠ 0) : ∃ (C : ℝ) (n₀ : ℕ), 1 ≤ n₀ ∧
    ∀ n ≥ n₀, ∃ w : ℂ, ‖w - (2 * Real.pi * n * Complex.I + ((b * Real.log (2 * Real.pi * n) : ℝ) : ℂ))‖ ≤ C ∧
      0 < w.im ∧ Yl b CY w = Y₀ := by
  set κc := Complex.log (CY / Y₀) with hκc
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  -- a large integer
  have hlim : ∀ᶠ x : ℝ in atTop, |b| * (Real.log (3 * x) + Real.pi) + ‖κc‖ ≤ x := by
    have h1 : Tendsto (fun x : ℝ => Real.log (3 * x) / (3 * x)) atTop (𝓝 0) := by
      have h2 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      exact h2.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
    have h2 := (h1.const_mul (3 * |b|)).eventually (gt_mem_nhds (show 3 * |b| * 0 < 1 / 2 by norm_num))
    filter_upwards [h2, eventually_ge_atTop (2 * (|b| * Real.pi + ‖κc‖)), eventually_gt_atTop (0 : ℝ)] with x h3 h4 h5
    have h6 : |b| * Real.log (3 * x) ≤ x / 2 := by
      have h7 : 3 * |b| * (Real.log (3 * x) / (3 * x)) * x = |b| * Real.log (3 * x) := by field_simp
      rw [← h7]
      have := mul_le_mul_of_nonneg_right h3.le h5.le
      linarith
    linarith
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (hlim.and (eventually_ge_atTop (4 * |b| + 1)))
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max x₀ 1)
  have hn₀1 : 1 ≤ n₀ := by exact_mod_cast (le_max_right x₀ 1).trans hn₀
  refine ⟨|b| * (1 + Real.pi) + ‖κc‖, n₀, hn₀1, fun n hnn => ?_⟩
  have hn : max x₀ 1 ≤ (n : ℝ) := hn₀.trans (by exact_mod_cast hnn)
  set x := Real.pi * n with hx
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hxn : (n : ℝ) ≤ x := by rw [hx]; nlinarith
  obtain ⟨g1, g4⟩ := hx₀ x (((le_max_left _ _).trans hn).trans hxn)
  have hx0 : 0 < x := by positivity
  set z₀ : ℂ := 2 * x * Complex.I with hz₀
  set T : ℂ → ℂ := fun w => z₀ + b * Complex.log (-w) + κc with hT
  set B := closedBall z₀ x with hB
  have hBpt : ∀ w ∈ B, x ≤ w.im ∧ x ≤ ‖w‖ ∧ ‖w‖ ≤ 3 * x := by
    intro w hw
    have e1 : ‖w - z₀‖ ≤ x := by rw [← dist_eq_norm]; exact hw
    have e2 := abs_le.1 ((Complex.abs_im_le_norm (w - z₀)).trans e1)
    have e3 : z₀.im = 2 * x := by simp [hz₀]
    have e4 : ‖z₀‖ = 2 * x := by
      rw [hz₀]; simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, mul_one, Real.norm_eq_abs]
      rw [abs_of_pos hx0]
    rw [Complex.sub_im, e3] at e2
    have e5 : x ≤ w.im := by linarith [e2.1]
    refine ⟨e5, e5.trans ((le_abs_self _).trans (Complex.abs_im_le_norm w)), ?_⟩
    have := norm_le_norm_add_norm_sub' w z₀
    linarith
  have hlogb : ∀ w ∈ B, ‖(b : ℂ) * Complex.log (-w) + κc‖ ≤ |b| * (Real.log (3 * x) + Real.pi) + ‖κc‖ := by
    intro w hw
    obtain ⟨_, e2, e3⟩ := hBpt w hw
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · rw [Complex.log_re, norm_neg]
      have e4 : 1 ≤ ‖w‖ := by linarith
      rw [abs_of_nonneg (Real.log_nonneg e4)]
      exact Real.log_le_log (by linarith) e3
    · rw [Complex.log_im]; exact Complex.abs_arg_le_pi _
  have hmaps : MapsTo T B B := by
    intro w hw
    rw [hB, mem_closedBall, dist_eq_norm]
    have e1 : T w - z₀ = (b : ℂ) * Complex.log (-w) + κc := by simp only [hT]; ring
    rw [e1]; exact (hlogb w hw).trans g1
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict T B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    obtain ⟨e1, _, _⟩ := hBpt u.1 u.2
    obtain ⟨e2, _, _⟩ := hBpt w.1 w.2
    have e3 := log_var (N := x / 2) (by positivity) (a := -w.1) (b := -u.1) (Or.inr (by
      simp only [Complex.neg_im]; constructor <;> linarith))
    show dist (T u.1) (T w.1) ≤ _
    have e4 : T u.1 - T w.1 = (b : ℂ) * (Complex.log (-u.1) - Complex.log (-w.1)) := by simp only [hT]; ring
    have e5 : -u.1 - -w.1 = -(u.1 - w.1) := by ring
    rw [e5, norm_neg] at e3
    have e6 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [dist_eq_norm, e4, norm_mul, Complex.norm_real, Real.norm_eq_abs, e6, Subtype.dist_eq, dist_eq_norm]
    calc _ ≤ |b| * ((x / 2)⁻¹ * ‖u.1 - w.1‖) := mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
      _ = 2 * |b| / x * ‖u.1 - w.1‖ := by field_simp
      _ ≤ 1 / 2 * ‖u.1 - w.1‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [div_le_iff₀ hx0]; linarith
  obtain ⟨w, hw, hfix, _⟩ := ContractingWith.exists_fixedPoint' (isClosed_closedBall.isComplete) hmaps hcontr
    (mem_closedBall_self hx0.le) (edist_ne_top _ _)
  obtain ⟨e1, e2, e3⟩ := hBpt w hw
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hfix' : z₀ + b * Complex.log (-w) + κc = w := hfix
  have hz₀' : z₀ = 2 * Real.pi * n * Complex.I := by rw [hz₀, hx]; push_cast; ring
  have h2x : 2 * Real.pi * (n : ℝ) = 2 * x := by rw [hx]; ring
  refine ⟨w, ?_, hx0.trans_le e1, ?_⟩
  · -- the asymptotic form
    have e4 : w - (2 * Real.pi * n * Complex.I + ((b * Real.log (2 * Real.pi * n) : ℝ) : ℂ)) =
        (b : ℂ) * (Complex.log (-w) - ((Real.log (2 * x) : ℝ) : ℂ)) + κc := by
      rw [← hz₀', h2x]; push_cast; linear_combination -hfix'
    rw [e4]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · rw [Complex.sub_re, Complex.log_re, norm_neg, Complex.ofReal_re]
      have hw1 : 0 < ‖w‖ := by linarith
      have e5 : Real.log ‖w‖ ≤ Real.log (2 * x) + 1 := by
        have e6 : ‖w‖ / (2 * x) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
        have e7 := Real.log_le_sub_one_of_pos (show 0 < ‖w‖ / (2 * x) by positivity)
        rw [Real.log_div hw1.ne' (by positivity)] at e7; linarith
      have e6 : Real.log (2 * x) ≤ Real.log ‖w‖ + 1 := by
        have e7 : 2 * x / ‖w‖ ≤ 2 := by rw [div_le_iff₀ hw1]; linarith
        have e8 := Real.log_le_sub_one_of_pos (show 0 < 2 * x / ‖w‖ by positivity)
        rw [Real.log_div (by positivity) hw1.ne'] at e8; linarith
      rw [abs_le]; constructor <;> linarith
    · rw [Complex.sub_im, Complex.log_im, Complex.ofReal_im, sub_zero]; exact Complex.abs_arg_le_pi _
  · -- the equation
    have e4 : (-w) ^ (b : ℂ) = Complex.exp (Complex.log (-w) * b) := Complex.cpow_def_of_ne_zero (neg_ne_zero.2 hw0) _
    have e5 : Complex.log (-w) * b + -w = -κc + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hz₀'] at hfix'
      push_cast
      linear_combination hfix'
    rw [Yl, e4, mul_assoc, ← Complex.exp_add, e5, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_neg, hκc, Complex.exp_log (div_ne_zero hC hY)]
    field_simp

end CriticalZeros2

/-! ## 7. Droplets: surface against volume -/

section Physical

/-- **A function of the class `C³` with a nondegenerate minimum at `1`** and a Lipschitz continuous amplitude define a saddle
point in a small window. -/
theorem exists_saddle {q : ℝ → ℝ} {A : ℝ → ℂ} (hq : ContDiff ℝ 3 q) (q1 : q 1 = 0) (q1' : deriv q 1 = 0)
    (q2 : 0 < deriv (deriv q) 1) {K : ℝ} (hA : ∀ l ∈ Icc (9 / 10 : ℝ) (11 / 10), ∀ l' ∈ Icc (9 / 10 : ℝ) (11 / 10),
      ‖A l - A l'‖ ≤ K * |l - l'|) (A1 : A 1 = 1) :
    ∃ ε₁ c₀ C₀ : ℝ, Saddle q (deriv q) (deriv (deriv q)) (deriv (deriv (deriv q))) A ε₁ c₀ C₀ := by
  have hq1 : ContDiff ℝ 2 (deriv q) := by
    have e2 : ((2 : WithTop ℕ∞) + 1) = 3 := by norm_num
    rw [← e2] at hq; exact (contDiff_succ_iff_deriv.1 hq).2.2
  have hq2 : ContDiff ℝ 1 (deriv (deriv q)) := by
    have e2 : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
    rw [← e2] at hq1; exact (contDiff_succ_iff_deriv.1 hq1).2.2
  have hcq : Continuous (deriv (deriv q)) := hq2.continuous
  have hcq3 : Continuous (deriv (deriv (deriv q))) := hq2.continuous_deriv le_rfl
  set ν := deriv (deriv q) 1 with hν
  -- a small window
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (hcq.continuousAt.eventually (lt_mem_nhds (show ν / 2 < deriv (deriv q) 1 by rw [← hν]; linarith)))
  set ε₁ := min (r / 2) (1 / 10) with hε₁
  have hε0 : 0 < ε₁ := by positivity
  have hεh : ε₁ ≤ 1 / 10 := min_le_right _ _
  have hwin : ∀ l ∈ Icc (1 - ε₁) (1 + ε₁), ν / 2 < deriv (deriv q) l := fun l hl => by
    refine hball ?_
    rw [Real.dist_eq]
    have h2 : |l - 1| ≤ ε₁ := abs_le.2 ⟨by linarith [hl.1], by linarith [hl.2]⟩
    linarith [min_le_left (r / 2) (1 / 10 : ℝ)]
  have hsub : Icc (1 - ε₁) (1 + ε₁) ⊆ Icc (9 / 10 : ℝ) (11 / 10) := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := 1 - ε₁) (b := 1 + ε₁)).exists_bound_of_continuousOn hcq3.continuousOn
  refine ⟨ε₁, ν / 2, max 1 (max K₁ K), ⟨hε0, hεh, by positivity, le_max_left _ _,
    fun l => (hq.differentiable (by norm_num) l).hasDerivAt, fun l => (hq1.differentiable (by norm_num) l).hasDerivAt,
    fun l => (hq2.differentiable (by norm_num) l).hasDerivAt, q1, q1', fun l hl => (hwin l hl).le,
    fun l hl => (hK₁ l hl).trans ((le_max_left _ _).trans (le_max_right _ _)), A1, fun l hl l' hl' => ?_⟩⟩
  exact (hA l (hsub hl) l' (hsub hl')).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))

/-! ### The energy of a droplet -/

/-- **The exponent of a droplet of the size `l`** in units of the critical size, for the surface `l^(n+1)` and the
volume `l^(n+2)`: the energy is `w (1 - q(l))`. In `d ≥ 2` dimensions `n = d - 2`, and for rods `n = 0`. -/
noncomputable def qn (n : ℕ) (l : ℝ) : ℝ := 1 - (n + 2) * l ^ (n + 1) + (n + 1) * l ^ (n + 2)

/-- The polynomial `q / (l - 1)²`. -/
noncomputable def sn (n : ℕ) (l : ℝ) : ℝ := ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) * l ^ j

lemma qn_eq (n : ℕ) (l : ℝ) : qn n l = (l - 1) ^ 2 * sn n l := by
  induction n with
  | zero => simp [qn, sn]; ring
  | succ n ih =>
    have h1 : sn (n + 1) l = sn n l + ((n : ℝ) + 2) * l ^ (n + 1) := by
      rw [sn, Finset.sum_range_succ, ← sn]; push_cast; ring
    have h2 : qn (n + 1) l = qn n l + ((n : ℝ) + 2) * l ^ (n + 1) * (l - 1) ^ 2 := by
      rw [qn, qn]; push_cast; ring
    rw [h2, ih, h1]; ring

lemma one_le_sn (n : ℕ) {l : ℝ} (hl : 0 ≤ l) : 1 ≤ sn n l := by
  rw [sn, Finset.sum_range_succ']
  have h1 : 0 ≤ ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) + 1) * l ^ (k + 1) := Finset.sum_nonneg fun _ _ => by positivity
  have h2 : (((0 : ℕ) : ℝ) + 1) * l ^ 0 = 1 := by simp
  rw [h2]; linarith

/-- `q` grows like the volume. -/
lemma sn_lower (n : ℕ) {l : ℝ} (hl : 0 ≤ l) : (1 + l) ^ n ≤ 2 ^ n * sn n l := by
  rw [add_comm, add_pow, sn, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : ((n.choose j : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n j
  have h2 : (1 : ℝ) ≤ (j : ℝ) + 1 := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
                                        linarith
  rw [one_pow, mul_one]
  calc l ^ j * ((n.choose j : ℕ) : ℝ) ≤ l ^ j * 2 ^ n := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 ^ n * (1 * l ^ j) := by ring
    _ ≤ _ := by gcongr

lemma hasDerivAt_qn (n : ℕ) (l : ℝ) : HasDerivAt (qn n) ((n + 2) * (n + 1) * l ^ n * (l - 1)) l := by
  have e1 := ((hasDerivAt_pow (n + 1) l).const_mul ((n : ℝ) + 2)).const_sub 1
  have e2 := (hasDerivAt_pow (n + 2) l).const_mul ((n : ℝ) + 1)
  refine (e1.add e2).congr_deriv ?_
  simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 from rfl]
  push_cast; ring

lemma deriv_qn (n : ℕ) : deriv (qn n) = fun l => ((n : ℝ) + 2) * (n + 1) * l ^ n * (l - 1) :=
  funext fun l => (hasDerivAt_qn n l).deriv

lemma deriv2_qn (n : ℕ) : deriv (deriv (qn n)) 1 = ((n : ℝ) + 1) * (n + 2) := by
  rw [deriv_qn]
  have e1 := (((hasDerivAt_pow n (1 : ℝ)).const_mul (((n : ℝ) + 2) * (n + 1))).fun_mul
    ((hasDerivAt_id (1 : ℝ)).sub_const 1)).deriv
  simp only [id] at e1
  rw [e1]; simp; ring

/-- A power is Lipschitz continuous near `1`. -/
lemma rpow_lip (α : ℝ) : ∃ K : ℝ, ∀ l ∈ Icc (9 / 10 : ℝ) (11 / 10), ∀ l' ∈ Icc (9 / 10 : ℝ) (11 / 10),
    ‖((l ^ (-α) : ℝ) : ℂ) - ((l' ^ (-α) : ℝ) : ℂ)‖ ≤ K * |l - l'| := by
  have hpos : ∀ l ∈ Icc (9 / 10 : ℝ) (11 / 10), l ≠ 0 := fun l hl h => by rw [h] at hl; norm_num at hl
  have hd : ∀ l ∈ Icc (9 / 10 : ℝ) (11 / 10), HasDerivAt (fun l : ℝ => l ^ (-α)) (-α * l ^ (-α - 1)) l := fun l hl =>
    Real.hasDerivAt_rpow_const (Or.inl (hpos l hl))
  have hc : ContinuousOn (fun l : ℝ => -α * l ^ (-α - 1)) (Icc (9 / 10) (11 / 10)) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun l hl => Or.inl (hpos l hl))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨K, fun l hl l' hl' => ?_⟩
  have h1 := (convex_Icc (9 / 10 : ℝ) (11 / 10)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) hK hl' hl
  rwa [← Complex.ofReal_sub, Complex.norm_real]

/-- **The droplet has a saddle point at the critical size**, for every power `l^(-α)` in the amplitude. -/
theorem droplet_saddle (n : ℕ) (α : ℝ) : ∃ (q3 : ℝ → ℝ) (ε₁ c₀ C₀ : ℝ),
    Saddle (qn n) (deriv (qn n)) (deriv (deriv (qn n))) q3 (fun l => ((l ^ (-α) : ℝ) : ℂ)) ε₁ c₀ C₀ := by
  obtain ⟨K, hK⟩ := rpow_lip α
  obtain ⟨ε₁, c₀, C₀, hS⟩ := exists_saddle (q := qn n) (A := fun l : ℝ => ((l ^ (-α) : ℝ) : ℂ)) (by unfold qn; fun_prop)
    (by rw [qn_eq]; ring) (by rw [deriv_qn]; simp) (by rw [deriv2_qn]; positivity) hK (by simp)
  exact ⟨_, ε₁, c₀, C₀, hS⟩

end Physical

/-! ## 8. Critical droplets at fixed fugacity -/

section Printed

/-- **The partition function of bodies `x + l K`** with positions in `Λ` and the density `z f(l)` of the sizes: the sum
over the number `N` of bodies of `1 / N!` times the integral of `∏ z f(l_i)` over all positions and sizes for which
no two bodies overlap. Two bodies overlap if the distance of their centres is at most `(l + l') / 2`. -/
noncomputable def XiS (E : Type) [NormedAddCommGroup E] [MeasureSpace E] (f : ℝ → ℂ) (Λ : Set E) (z : ℂ) : ℂ :=
  Z ((volume : Measure E).prod (volume : Measure ℝ)) (fun X X' => dist X.1 X'.1 ≤ (X.2 + X'.2) / 2)
    fun X => z * (ind Λ X.1 * f X.2)

/-- The division of the sizes into two classes does not change the gas. -/
lemma ZZ_sizeM {E : Type} [NormedAddCommGroup E] [MeasureSpace E] (f : ℝ → ℂ) (ε : ℝ) (Λ : Set E) (z : ℂ) :
    ZZ (sizeM E f ε) volume Λ z = XiS E f Λ z := by
  have h1 : act₀ (sizeM E f ε) Λ z = fun X => z * (ind Λ X.1 * f X.2) := by
    funext X
    have h2 : (sizeM E f ε).f₁ X.2 + (sizeM E f ε).f₂ X.2 = f X.2 := by
      show (Icc (1 - ε) (1 + ε)).indicator f X.2 + (Icc (1 - ε) (1 + ε))ᶜ.indicator f X.2 = f X.2
      by_cases h : X.2 ∈ Icc (1 - ε) (1 + ε)
      · rw [indicator_of_mem h, indicator_of_notMem fun h' : X.2 ∈ (Icc (1 - ε) (1 + ε))ᶜ => h' h, add_zero]
      · rw [indicator_of_notMem h, indicator_of_mem (show X.2 ∈ (Icc (1 - ε) (1 + ε))ᶜ from h), zero_add]
    rw [act₀, h2]
  rw [ZZ, h1]; rfl

/-- **The critical size** at the energy `w`, for the surface cost `σ r^(n+1)` and the volume `r^(n+2)`:
`w = σ R_c^(n+1) / (n+2)`. -/
noncomputable def Rc (n : ℕ) (σ : ℝ) (w : ℂ) : ℂ := (((n + 2) / σ : ℝ) * w) ^ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)

/-- The energy of a droplet of the size `l` in units of the critical one: `e(1) = 1`. -/
def en (n : ℕ) (l : ℝ) : ℝ := (n + 2) * l ^ (n + 1) - (n + 1) * l ^ (n + 2)

/-- **The weight of a droplet** of the size `l`, in units of the critical size, in a space of `D` dimensions:
`f_w(l) = ζ R_c^(D+1-α) l^(-α) e^(-w e(l))`. -/
noncomputable def fw (D n : ℕ) (ζ σ α : ℝ) (w : ℂ) (l : ℝ) : ℂ :=
  ζ * Rc n σ w ^ (((D : ℝ) + 1 - α : ℝ) : ℂ) * ((l ^ (-α) : ℝ) : ℂ) * Complex.exp (-w * (en n l : ℂ))

/-- **The activity of the critical droplets**: `Y(w) = ζ R_c^(D+1-α) e^(-w) (2 π / (-ν w))^(1/2)`,
`ν = (n+1) (n+2)`. -/
noncomputable def Yw (D n : ℕ) (ζ σ α : ℝ) (w : ℂ) : ℂ :=
  ζ * Rc n σ w ^ (((D : ℝ) + 1 - α : ℝ) : ℂ) * Complex.exp (-w) *
    (2 * Real.pi / (-((((n : ℝ) + 1) * (n + 2) : ℝ) * w))) ^ (1 / 2 : ℂ)

/-- **The weight at real field.** Let `R > 0` be the critical size, `w = σ R^(n+1) / (n+2)` the energy and
`h = (n+1) σ / ((n+2) R)` the field. Then `f_w(l)` is the weight `ζ r^(-α) exp (-σ r^(n+1) + h r^(n+2))` of a droplet
of the size `r = R l`, times the factor `R^(D+1)` from the units of length in `dx dr`. -/
theorem weight_at_real_field (D n : ℕ) (ζ α : ℝ) {σ R l : ℝ} (hσ : 0 < σ) (hR : 0 < R) (hl : 0 < l) :
    fw D n ζ σ α ((σ * R ^ (n + 1) / (n + 2) : ℝ) : ℂ) l =
      ((R ^ (D + 1) * (ζ * (R * l) ^ (-α) *
        Real.exp (-σ * (R * l) ^ (n + 1) + (n + 1) * σ / ((n + 2) * R) * (R * l) ^ (n + 2))) : ℝ) : ℂ) := by
  have h1 : Rc n σ ((σ * R ^ (n + 1) / (n + 2) : ℝ) : ℂ) = (R : ℂ) := by
    have h2 : (((n + 2) / σ : ℝ) : ℂ) * ((σ * R ^ (n + 1) / (n + 2) : ℝ) : ℂ) = ((R ^ (n + 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; field_simp
    rw [Rc, h2, ← Complex.ofReal_cpow (by positivity)]
    congr 1
    have h3 : ((n : ℝ) + 1)⁻¹ = (((n + 1 : ℕ) : ℝ))⁻¹ := by push_cast; rfl
    rw [h3, Real.pow_rpow_inv_natCast hR.le (Nat.succ_ne_zero n)]
  rw [fw, h1, ← Complex.ofReal_cpow hR.le]
  have h4 : -((σ * R ^ (n + 1) / (n + 2) : ℝ) : ℂ) * (en n l : ℂ) =
      ((-σ * (R * l) ^ (n + 1) + (n + 1) * σ / ((n + 2) * R) * (R * l) ^ (n + 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
    congr 1
    rw [en, mul_pow, mul_pow]; field_simp; ring
  rw [h4, ← Complex.ofReal_exp]
  have h5 : R ^ ((D : ℝ) + 1 - α) = R ^ (D + 1) * R ^ (-α) := by
    have h6 : (D : ℝ) + 1 - α = ((D + 1 : ℕ) : ℝ) + -α := by push_cast; ring
    rw [h6, Real.rpow_add hR, Real.rpow_natCast]
  rw [h5, Real.mul_rpow hR.le hl.le]
  push_cast; ring

/-- A positive factor in a complex power. -/
lemma ofReal_mul_cpow {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((x : ℂ) * z) ^ s = Complex.exp (Real.log x * s) * z ^ s := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hx' hz), Complex.log_ofReal_mul hx hz,
    Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add]
  congr 1; ring

/-- The prefactor of the density. -/
noncomputable def cw (D n : ℕ) (ζ σ α : ℝ) (w : ℂ) : ℂ :=
  ζ * Rc n σ w ^ (((D : ℝ) + 1 - α : ℝ) : ℂ) * Complex.exp (-w)

/-- In the window the weight has the form of a saddle point. -/
lemma fw_window (D n : ℕ) (ζ σ α ε : ℝ) (w : ℂ) : (Icc (1 - ε) (1 + ε)).indicator (fw D n ζ σ α w) =
    wD (qn n) (fun l => ((l ^ (-α) : ℝ) : ℂ)) ε (cw D n ζ σ α w) w := by
  funext l
  rw [wD]
  by_cases hl : l ∈ Icc (1 - ε) (1 + ε)
  · rw [indicator_of_mem hl, indicator_of_mem hl, fw, cw]
    have h1 : -w * (en n l : ℂ) = -w + w * (qn n l : ℂ) := by
      rw [en, qn]; push_cast; ring
    rw [h1, Complex.exp_add]; ring
  · rw [indicator_of_notMem hl, indicator_of_notMem hl]

/-- The activity `Yw` is the contribution of the saddle point. -/
lemma Yw_eq (D n : ℕ) (ζ σ α : ℝ) {w : ℂ} (hw : -w ∈ Complex.slitPlane) :
    Yw D n ζ σ α w = YS (deriv (deriv (qn n))) (cw D n ζ σ α w) w := by
  have hν : (0 : ℝ) < ((n : ℝ) + 1) * (n + 2) := by positivity
  have hw0 : -w ≠ 0 := Complex.slitPlane_ne_zero hw
  have h1 : 2 * (Real.pi : ℂ) / (-((((n : ℝ) + 1) * (n + 2) : ℝ) * w)) =
      ((2 * Real.pi / (((n : ℝ) + 1) * (n + 2)) : ℝ) : ℂ) * (-w)⁻¹ := by
    have h2 : ((((n : ℝ) + 1) * (n + 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
    have h3 : w ≠ 0 := neg_ne_zero.1 hw0
    push_cast at h2 ⊢
    field_simp
  have h2 : (0 : ℝ) < 2 * Real.pi / (((n : ℝ) + 1) * (n + 2)) := by have := Real.pi_pos; positivity
  have h3 : ((D₀ (deriv (deriv (qn n))) : ℝ) : ℂ) =
      Complex.exp (Real.log (2 * Real.pi / (((n : ℝ) + 1) * (n + 2))) * (1 / 2)) := by
    rw [D₀, deriv2_qn, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2]; push_cast; rfl
  rw [Yw, YS, h1, ofReal_mul_cpow h2 (inv_ne_zero hw0), Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 hw).1, h3,
    cw]
  rw [div_eq_mul_inv]; ring

/-- **The partition function of the droplets** near the critical size: `Ξ_Λ[z f_w]` with the sizes `|l - 1| ≤ ε`, the
lengths in units of the critical size. -/
noncomputable def XiD (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] (n : ℕ) (ζ σ α ε : ℝ)
    (Λ : Set E) (w z : ℂ) : ℂ :=
  XiS E ((Icc (1 - ε) (1 + ε)).indicator (fw (dm E) n ζ σ α w)) Λ z

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- For large `|w|` the condition on the real part keeps `w` away from the real axis. -/
lemma eventually_log_le {c : ℝ} (hc : 0 < c) : ∀ᶠ N : ℝ in atTop, c * Real.log N ≤ N / 4 := by
  have h1 := (Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (4 * c) by positivity))
  filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with N hN hN1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (Real.log_nonneg hN1), abs_of_nonneg (by linarith)] at hN
  calc c * Real.log N ≤ c * (1 / (4 * c) * N) := by gcongr
    _ = N / 4 := by field_simp

/-- **Critical droplets at fixed fugacity: the gas law.** Droplets `x + l K` with the energy `w e(l)`, in
units of the critical size. For every `ρ` below the critical activity and every `c ≥ 1` there are `w₀` and `C`,
which depend on the norm, `n`, `α`, `ρ` and `c` only. If `|w| ≥ w₀`, `|Re w| ≤ c ln |w|`, `|Y(w)| ≤ ρ` and
`c⁻¹ |w|^(-1/3) ≤ ε ≤ c (ln |w|)^(-M-1)` with `M = 4^d + 1`, then the partition function of the droplets with the
sizes `|l - 1| ≤ ε` has no zeros for `|z| ≤ 1`, and its logarithm differs from the one of the bodies of unit
diameter at the activity `Y(w)` by at most `C |Λ| / ln |w|`, in every bounded region. There is no condition on
the fugacity `ζ` and on the tension `σ`. In `d ≥ 2` dimensions `n = d - 2`, and for rods `n = 0`. -/
theorem droplets_gas_law (n : ℕ) (α : ℝ) {ρ c : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc E) (hc : 1 ≤ c) :
    ∃ C w₀ : ℝ, 0 < C ∧ ∀ (ζ σ : ℝ) (w : ℂ), w₀ ≤ ‖w‖ → |w.re| ≤ c * Real.log ‖w‖ → ‖Yw (dm E) n ζ σ α w‖ ≤ ρ →
      ∀ ε : ℝ, c⁻¹ * ‖w‖ ^ (-(1 / 3) : ℝ) ≤ ε → ε ≤ c * (Real.log ‖w‖ ^ (4 ^ dm E + 1 + 1))⁻¹ →
      ∀ {Λ : Set E}, MeasurableSet Λ → Bornology.IsBounded Λ → ∃ ℓ : ℂ → ℂ, IsLog (XiD E n ζ σ α ε Λ w) ℓ ∧
        ‖ℓ 1 - HardSpheres.logXi 1 Λ (Yw (dm E) n ζ σ α w)‖ ≤ C * volume.real Λ / Real.log ‖w‖ := by
  obtain ⟨_, ε₁, c₀, C₀, hS⟩ := droplet_saddle n α
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  obtain ⟨C, N₀, hC, hlaw⟩ := critical_gas_law (E := E) hS hρ hρy hc0 hc
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_log_le (zero_lt_one.trans_le hc))
  refine ⟨C, max N₀ (max N₁ 1), hC, fun ζ σ w hw hre hY ε hε1 hε2 {Λ} hΛ hΛb => ?_⟩
  have hw1 : 0 < ‖w‖ := by linarith [(le_max_right N₁ 1).trans ((le_max_right _ _).trans hw)]
  have hs := far_from_axis hw1 (hre.trans (hN₁ _ ((le_max_left N₁ 1).trans ((le_max_right _ _).trans hw))))
  rw [Yw_eq _ _ _ _ _ hs] at hY ⊢
  have h1 := hlaw w ((le_max_left _ _).trans hw) hre (cw (dm E) n ζ σ α w) hY ε hε1 hε2 hΛ hΛb
  have h2 : XiD E n ζ σ α ε Λ w =
      ZZ (sizeM E (wD (qn n) (fun l => ((l ^ (-α) : ℝ) : ℂ)) ε (cw (dm E) n ζ σ α w) w) ε) volume Λ := by
    funext z; rw [XiD, fw_window, ZZ_sizeM]
  rw [h2]; exact h1

/-- The exponent in `|Y(w)| = const |w|^b e^(-Re w)`. -/
noncomputable def bY (D n : ℕ) (α : ℝ) : ℝ := ((D : ℝ) + 1 - α) / (n + 1) - 1 / 2

/-- The constant in `Y(w) = C_Y (-w)^b e^(-w)`, with `s = 1` in the upper and `s = -1` in the lower half-plane. -/
noncomputable def CYw (D n : ℕ) (ζ σ α s : ℝ) : ℂ :=
  ζ * Complex.exp (((Real.log ((n + 2) / σ) : ℝ) + s * (Real.pi * Complex.I)) * ((((D : ℝ) + 1 - α) / (n + 1) : ℝ) : ℂ)) *
    ((D₀ (deriv (deriv (qn n))) : ℝ) : ℂ)

/-- The logarithm of `w` and the one of `-w`. -/
lemma log_eq_log_neg {s : ℝ} {w : ℂ} (hs : s = 1 ∧ 0 < w.im ∨ s = -1 ∧ w.im < 0) :
    Complex.log w = Complex.log (-w) + s * (Real.pi * Complex.I) := by
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h2, h1]; push_cast; ring
  · rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg h2, h1]; push_cast; ring

/-- The logarithm of the critical size. -/
lemma log_Rc (n : ℕ) {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw0 : w ≠ 0) : Rc n σ w ≠ 0 ∧
    Complex.log (Rc n σ w) = (Real.log ((n + 2) / σ) + Complex.log w) * ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
  have hK : (0 : ℝ) < (n + 2) / σ := by positivity
  have hKc : (((n + 2) / σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hR : Rc n σ w = Complex.exp ((Real.log ((n + 2) / σ) + Complex.log w) * ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) := by
    rw [Rc, Complex.cpow_def_of_ne_zero (mul_ne_zero hKc hw0), Complex.log_ofReal_mul hK hw0]
  refine ⟨by rw [hR]; exact Complex.exp_ne_zero _, ?_⟩
  have h1 : ((Real.log ((n + 2) / σ) + Complex.log w) * ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)).im = w.arg * ((n : ℝ) + 1)⁻¹ := by
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Complex.add_im, Complex.ofReal_im,
      zero_add, Complex.log_im]
  have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h3 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  have h4 := Complex.neg_pi_lt_arg w
  have h5 := Complex.arg_le_pi w
  have hπ := Real.pi_pos
  rw [hR, Complex.log_exp]
  · rw [h1]
    rcases le_total 0 w.arg with h | h
    · have : 0 ≤ w.arg * ((n : ℝ) + 1)⁻¹ := mul_nonneg h h3.le
      linarith
    · nlinarith
  · rw [h1]
    rcases le_total 0 w.arg with h | h
    · nlinarith
    · have : w.arg * ((n : ℝ) + 1)⁻¹ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h h3.le
      linarith

/-- In a half-plane the activity is `C_Y (-w)^b e^(-w)`. -/
lemma Yw_half (D n : ℕ) (ζ α : ℝ) {σ s : ℝ} (hσ : 0 < σ) {w : ℂ} (hs : s = 1 ∧ 0 < w.im ∨ s = -1 ∧ w.im < 0) :
    Yw D n ζ σ α w = Yl (bY D n α) (CYw D n ζ σ α s) w := by
  have him : w.im ≠ 0 := by
    rcases hs with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.ne'
    · exact h.ne
  have hw0 : w ≠ 0 := fun h => him (by rw [h, Complex.zero_im])
  have hnw : -w ≠ 0 := neg_ne_zero.2 hw0
  have hsl : -w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (by rw [Complex.neg_im, neg_ne_zero]; exact him))
  obtain ⟨hR0, hlogR⟩ := log_Rc n hσ hw0
  have h12 : (-w) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hnw]; exact Complex.exp_ne_zero _
  rw [Yw_eq D n ζ σ α hsl, YS, cw, Yl, CYw, Complex.cpow_def_of_ne_zero hR0, hlogR, log_eq_log_neg hs]
  have h13 : (-w) ^ ((bY D n α : ℝ) : ℂ) = Complex.exp (Complex.log (-w) * ((((D : ℝ) + 1 - α) / (n + 1) : ℝ) : ℂ)) /
      (-w) ^ (1 / 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hnw, Complex.cpow_def_of_ne_zero hnw, ← Complex.exp_sub]
    congr 1; rw [bY]; push_cast; ring
  have h14 : (Real.log ((n + 2) / σ) + (Complex.log (-w) + s * (Real.pi * Complex.I))) * ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
      (((D : ℝ) + 1 - α : ℝ) : ℂ) = ((Real.log ((n + 2) / σ) : ℝ) + s * (Real.pi * Complex.I)) *
        ((((D : ℝ) + 1 - α) / (n + 1) : ℝ) : ℂ) + Complex.log (-w) * ((((D : ℝ) + 1 - α) / (n + 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h13, h14, Complex.exp_add]
  field_simp

lemma CYw_ne_zero (D n : ℕ) {ζ : ℝ} (hζ : 0 < ζ) (σ α s : ℝ) : CYw D n ζ σ α s ≠ 0 := by
  obtain ⟨_, ε₁, c₀, C₀, hS⟩ := droplet_saddle n α
  have h1 : ((D₀ (deriv (deriv (qn n))) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.D₀_pos.ne'
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hζ.ne') (Complex.exp_ne_zero _)) h1

/-- In a half-plane the two forms of the partition function agree. -/
lemma XiD_half (n : ℕ) (ζ α ε : ℝ) {σ s : ℝ} (hσ : 0 < σ) (Λ : Set E) {w : ℂ}
    (hs : s = 1 ∧ 0 < w.im ∨ s = -1 ∧ w.im < 0) : XiD E n ζ σ α ε Λ w 1 =
      XiW E (qn n) (deriv (deriv (qn n))) (fun l => ((l ^ (-α) : ℝ) : ℂ)) (bY (dm E) n α) (CYw (dm E) n ζ σ α s) ε Λ w := by
  obtain ⟨_, ε₁, c₀, C₀, hS⟩ := droplet_saddle n α
  have him : w.im ≠ 0 := by
    rcases hs with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.ne'
    · exact h.ne
  have hw0 : w ≠ 0 := fun h => him (by rw [h, Complex.zero_im])
  have hsl : -w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (by rw [Complex.neg_im, neg_ne_zero]; exact him))
  have h1 : ((D₀ (deriv (deriv (qn n))) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.D₀_pos.ne'
  have h2 : (-w) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.2 hw0)]; exact Complex.exp_ne_zero _
  have h3 : cl (deriv (deriv (qn n))) (bY (dm E) n α) (CYw (dm E) n ζ σ α s) w = cw (dm E) n ζ σ α w := by
    rw [cl, ← Yw_half (dm E) n ζ α hσ hs, Yw_eq _ _ _ _ _ hsl, YS]; field_simp
  rw [XiD, XiW, fw_window, h3, ZZ_sizeM]

/-- **Critical droplets at fixed fugacity: zeros near every large solution of `Y(w) = -yc`.** For every
`δ ≤ 1/2` there are a number `κ > 0` and a set `𝓛` of regions that contains all sufficiently large ones. Both depend
on the norm and on `δ` only. For all `n`, `α` and `c ≥ 1` there is `R₀` with the following property for all `Λ ∈ 𝓛`
and all `ζ, σ > 0`. For every solution `w₁` with `|w₁| ≥ R₀`, `|Re w₁| ≤ c ln |w₁|` and every window
`c⁻¹ |w₁|^(-1/3) ≤ ε ≤ c (ln |w₁|)^(-M-1)`, the function `w ↦ Ξ_Λ[f_w]` has more than `κ |Λ|` zeros with
`|w - w₁| < δ`. -/
theorem droplets_zeros {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) : ∃ κ : ℝ, 0 < κ ∧ ∃ 𝓛 ∈ vanHove E,
    ∀ (n : ℕ) (α : ℝ) {c : ℝ}, 1 ≤ c → ∃ R₀ : ℝ, ∀ Λ ∈ 𝓛, ∀ ζ σ : ℝ, 0 < ζ → 0 < σ → ∀ w₁ : ℂ, R₀ ≤ ‖w₁‖ →
      |w₁.re| ≤ c * Real.log ‖w₁‖ → Yw (dm E) n ζ σ α w₁ = -(yc E : ℂ) → ∀ ε : ℝ, c⁻¹ * ‖w₁‖ ^ (-(1 / 3) : ℝ) ≤ ε →
        ε ≤ c * (Real.log ‖w₁‖ ^ (4 ^ dm E + 1 + 1))⁻¹ →
          ManyZeros (fun w => XiD E n ζ σ α ε Λ w 1) (ball w₁ δ) (ball w₁ δ) (κ * volume.real Λ) := by
  obtain ⟨κ, hκ, 𝓛, h𝓛, hz0⟩ := critical_zeros (E := E) hδ hδ1
  refine ⟨κ, hκ, 𝓛, h𝓛, fun n α {c} hc => ?_⟩
  obtain ⟨_, ε₁, c₀, C₀, hS⟩ := droplet_saddle n α
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  obtain ⟨R₁, hz1⟩ := hz0 hS (bY (dm E) n α) hc0 hc
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_log_le (zero_lt_one.trans_le hc))
  refine ⟨max R₁ (max N₁ 2), fun Λ hΛ ζ σ hζ hσ w₁ hw₁ hre hY ε hε1 hε2 => ?_⟩
  have hz := hz1 Λ hΛ
  have hR₁ : R₁ ≤ ‖w₁‖ := (le_max_left _ _).trans hw₁
  have hN : N₁ ≤ ‖w₁‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hw₁)
  have hN2 : 2 ≤ ‖w₁‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hw₁)
  have him : 1 < |w₁.im| := by
    have e1 := Complex.norm_le_abs_re_add_abs_im w₁
    linarith [hN₁ _ hN]
  -- the sign of the imaginary part is the same in the disc
  have hball : ∀ w ∈ ball w₁ δ, |w.im - w₁.im| < 1 := fun w hw => by
    rw [← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans_lt ?_
    rw [← dist_eq_norm]; linarith [mem_ball.1 hw]
  have conclude : ∀ s : ℝ, (∀ w ∈ ball w₁ δ, s = 1 ∧ 0 < w.im ∨ s = -1 ∧ w.im < 0) →
      ManyZeros (fun w => XiD E n ζ σ α ε Λ w 1) (ball w₁ δ) (ball w₁ δ) (κ * volume.real Λ) := by
    intro s hs
    obtain ⟨t, ht, htU, F, hF, hfF⟩ := hz (CYw (dm E) n ζ σ α s) (CYw_ne_zero (dm E) n hζ σ α s) w₁ hR₁ hre
      (by rw [← Yw_half (dm E) n ζ α hσ (hs w₁ (mem_ball_self hδ))]; exact hY) ε hε1 hε2
    exact ⟨t, ht, htU, F, hF, fun w hw => (XiD_half n ζ α ε hσ Λ (hs w hw)).trans (hfF w hw)⟩
  rcases lt_or_gt_of_ne (show w₁.im ≠ 0 from fun h0 => by rw [h0, abs_zero] at him; linarith) with h0 | h0
  · exact conclude (-1) fun w hw => Or.inr ⟨rfl, by
      rw [abs_of_neg h0] at him; linarith [(abs_lt.1 (hball w hw)).2]⟩
  · exact conclude 1 fun w hw => Or.inl ⟨rfl, by
      rw [abs_of_pos h0] at him; linarith [(abs_lt.1 (hball w hw)).1]⟩

end Printed

section Sequence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- Size and real part of a number of the form `i x + b ln x + O(1)`. -/
lemma sequence_size (b C R₀ : ℝ) : ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, ∀ w : ℂ,
    ‖w - (((x : ℝ) : ℂ) * Complex.I + ((b * Real.log x : ℝ) : ℂ))‖ ≤ C →
      R₀ ≤ ‖w‖ ∧ |w.re| ≤ (|b| + 1) * Real.log ‖w‖ ∧ 0 ≤ Real.log ‖w‖ := by
  have hlim : ∀ᶠ x : ℝ in atTop, |b| * Real.log x + C ≤ x / 2 := by
    have h1 := (Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (4 * (|b| + 1)) by positivity))
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4 * C)] with x hx hx1 hx2
    have h2 := Real.log_nonneg hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg h2, abs_of_nonneg (show (0 : ℝ) ≤ x by linarith)] at hx
    have h3 : |b| * Real.log x ≤ x / 4 := by
      calc _ ≤ (|b| + 1) * (1 / (4 * (|b| + 1)) * x) := by gcongr; linarith
        _ = x / 4 := by field_simp
    linarith
  have hlim2 : ∀ᶠ x : ℝ in atTop, |b| * 1 + C + 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (hlim.and (hlim2.and (eventually_ge_atTop (2 * (|R₀| + 1)))))
  refine ⟨max x₀ 1, le_max_right _ _, fun x hx w f1 => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hx₀ x ((le_max_left x₀ 1).trans hx)
  have hx1 : 1 ≤ x := (le_max_right x₀ 1).trans hx
  have hx0 : 0 < x := by linarith
  have hlx := Real.log_nonneg hx1
  have hz : ‖((x : ℝ) : ℂ) * Complex.I‖ = x := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have hbl : ‖((b * Real.log x : ℝ) : ℂ)‖ ≤ |b| * Real.log x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlx]
  have f3 : ‖w - ((x : ℝ) : ℂ) * Complex.I‖ ≤ x / 2 := by
    have e1 : w - ((x : ℝ) : ℂ) * Complex.I = (w - (((x : ℝ) : ℂ) * Complex.I + ((b * Real.log x : ℝ) : ℂ))) +
        ((b * Real.log x : ℝ) : ℂ) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    linarith
  have f4 : x / 2 ≤ ‖w‖ := by
    have e1 := norm_sub_norm_le (((x : ℝ) : ℂ) * Complex.I) w
    rw [hz, norm_sub_rev] at e1; linarith
  have hw1 : 0 < ‖w‖ := by linarith
  have f6 : Real.log x ≤ Real.log ‖w‖ + 1 := by
    have e7 : x / ‖w‖ ≤ 2 := by rw [div_le_iff₀ hw1]; linarith
    have e8 := Real.log_le_sub_one_of_pos (show 0 < x / ‖w‖ by positivity)
    rw [Real.log_div (by positivity) hw1.ne'] at e8; linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans f1
  refine ⟨by linarith [le_abs_self R₀], ?_, by linarith [abs_nonneg b]⟩
  have e1 : (w - (((x : ℝ) : ℂ) * Complex.I + ((b * Real.log x : ℝ) : ℂ))).re = w.re - b * Real.log x := by
    simp
  have e2 := (Complex.abs_re_le_norm _).trans f1
  rw [e1] at e2
  have e3 : |w.re| ≤ C + |b| * Real.log x := by
    have e4 := abs_sub_abs_le_abs_sub w.re (b * Real.log x)
    rw [abs_mul, abs_of_nonneg hlx] at e4; linarith
  have e5 : |b| * Real.log x ≤ |b| * (Real.log ‖w‖ + 1) := mul_le_mul_of_nonneg_left f6 (abs_nonneg b)
  nlinarith

/-- **The sequence of the solutions.** For fixed `ζ, σ > 0` the equation `Y(w) = -yc` has the solutions
`w_k = 2 π i k + b ln (2 π k) + O(1)`. -/
theorem droplet_solutions (n : ℕ) (α : ℝ) {ζ σ : ℝ} (hζ : 0 < ζ) (hσ : 0 < σ) :
    ∃ (wk : ℕ → ℂ) (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ‖wk k - (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I +
        ((bY (dm E) n α * Real.log (2 * Real.pi * k) : ℝ) : ℂ))‖ ≤ C ∧ Yw (dm E) n ζ σ α (wk k) = -(yc E : ℂ) := by
  have hyc : -(yc E : ℂ) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast (yc_pos (E := E)).ne')
  set b := bY (dm E) n α with hb
  obtain ⟨C, k₀, hk₀, hsol⟩ := exists_solution (b := b) (CYw_ne_zero (dm E) n hζ σ α 1) hyc
  have h1 : ∀ k : ℕ, ∃ w : ℂ, k₀ ≤ k → ‖w - (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I +
      ((b * Real.log (2 * Real.pi * k) : ℝ) : ℂ))‖ ≤ C ∧
        0 < w.im ∧ Yl b (CYw (dm E) n ζ σ α 1) w = -(yc E : ℂ) := fun k => by
    by_cases hk : k₀ ≤ k
    · obtain ⟨w, hw1, hw2⟩ := hsol k hk
      refine ⟨w, fun _ => ⟨?_, hw2⟩⟩
      have e1 : ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I = 2 * Real.pi * k * Complex.I := by push_cast; ring
      rw [e1]; exact hw1
    · exact ⟨0, fun h => absurd h hk⟩
  choose wk hwk using h1
  refine ⟨wk, C, k₀, fun k hk => ⟨(hwk k hk).1, ?_⟩⟩
  obtain ⟨_, h2, h3⟩ := hwk k hk
  rw [Yw_half (dm E) n ζ α hσ (s := 1) (Or.inl ⟨rfl, h2⟩)]; exact h3

/-- **Critical droplets at fixed fugacity: zeros at the solutions `w_k`, in boxes.** For every `δ ≤ 1/2` and fixed
coordinates `e` there are `κ > 0` and `L`, which do not depend on `n`, `α`, `ζ` and `σ`. For every sequence of
solutions `w_k = 2 π i k + b ln (2 π k) + O(1)` of `Y(w) = -yc` there is `k₁` with the following property. Let `k ≥ k₁`
and `|w_k|^(-1/3) ≤ ε ≤ (ln |w_k|)^(-M-1)`. In every box with sides at least `L` along the coordinates `e` the function
`w ↦ Ξ_Λ[f_w]` has more than `κ |Λ|` zeros with `|w - w_k| < δ`. -/
theorem droplets_zeros_boxes {ι : Type} [Fintype ι] (e : E ≃L[ℝ] (ι → ℝ)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ κ L : ℝ, 0 < κ ∧ ∀ (n : ℕ) (α : ℝ) {ζ σ : ℝ}, 0 < ζ → 0 < σ → ∀ (wk : ℕ → ℂ) (C : ℝ) (k₀ : ℕ),
      (∀ k ≥ k₀, ‖wk k - (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I +
        ((bY (dm E) n α * Real.log (2 * Real.pi * k) : ℝ) : ℂ))‖ ≤ C ∧ Yw (dm E) n ζ σ α (wk k) = -(yc E : ℂ)) →
      ∃ k₁ : ℕ, ∀ k ≥ k₁, ∀ ε : ℝ, ‖wk k‖ ^ (-(1 / 3) : ℝ) ≤ ε → ε ≤ (Real.log ‖wk k‖ ^ (4 ^ dm E + 1 + 1))⁻¹ →
        ∀ a : ι → ℝ, (∀ i, L ≤ a i) → ManyZeros (fun w => XiD E n ζ σ α ε (boxE e a) w 1) (ball (wk k) δ)
          (ball (wk k) δ) (κ * volume.real (boxE e a)) := by
  obtain ⟨κ, hκ, 𝓛, h𝓛, hz⟩ := droplets_zeros (E := E) hδ hδ1
  have h𝓛' : ∀ᶠ Λ in vanHove E, Λ ∈ 𝓛 := h𝓛
  obtain ⟨L, _, hL⟩ := boxes_vanHove e h𝓛'
  refine ⟨κ, L, hκ, fun n α {ζ σ} hζ hσ wk C k₀ hwk => ?_⟩
  set b := bY (dm E) n α with hb
  have hcR1 : 1 ≤ |b| + 1 := by linarith [abs_nonneg b]
  obtain ⟨R₀, hz⟩ := hz n α (c := |b| + 1) hcR1
  obtain ⟨x₀, hx₀1, hx₀⟩ := sequence_size b C R₀
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge x₀
  refine ⟨max k₀ k₁, fun k hk ε hε1 hε2 a ha => ?_⟩
  have hkk₀ : k₀ ≤ k := (le_max_left _ _).trans hk
  have hkk₁ : (k₁ : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  have hk1 : (1 : ℝ) ≤ k := hx₀1.trans (hk₁.trans hkk₁)
  have hπ := Real.pi_gt_three
  have hxk : (k : ℝ) ≤ 2 * Real.pi * k := by nlinarith
  obtain ⟨g1, g2, g3⟩ := hx₀ (2 * Real.pi * k) (hk₁.trans (hkk₁.trans hxk)) (wk k) (hwk k hkk₀).1
  have hw0 : 0 ≤ ‖wk k‖ ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  refine hz _ (hL a ha) ζ σ hζ hσ (wk k) g1 g2 (hwk k hkk₀).2 ε (le_trans ?_ hε1) (hε2.trans ?_)
  · exact mul_le_of_le_one_left hw0 (inv_le_one_of_one_le₀ hcR1)
  · exact le_mul_of_one_le_left (by positivity) hcR1

end Sequence

/-! ## 9. Droplets of all sizes -/

section AllSizes

/-- **The density of all sizes `l > 0`** with the prefactor `c`: `c l^(-α) e^(w (1 - e(l)))`. -/
noncomputable def fA (n : ℕ) (α : ℝ) (c w : ℂ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator fun l => c * (((l ^ (-α) : ℝ) : ℂ) * Complex.exp (w * (qn n l : ℂ)))

lemma fA_window (n : ℕ) (α : ℝ) (c w : ℂ) {ε : ℝ} (hε : ε < 1) :
    ∀ l ∈ Icc (1 - ε) (1 + ε), fA n α c w l = wD (qn n) (fun l => ((l ^ (-α) : ℝ) : ℂ)) ε c w l := by
  intro l hl
  have h0 : l ∈ Ioi (0 : ℝ) := by have := hl.1; show 0 < l; linarith
  rw [fA, wD, indicator_of_mem h0, indicator_of_mem hl]

lemma measurable_fA (n : ℕ) (α : ℝ) (c w : ℂ) : Measurable (fA n α c w) := by
  have h1 : Measurable fun l : ℝ => ((l ^ (-α) : ℝ) : ℂ) := Complex.measurable_ofReal.comp (measurable_id.pow_const _)
  have h2 : Continuous (qn n) := by unfold qn; fun_prop
  have h3 : Measurable fun l : ℝ => Complex.exp (w * (qn n l : ℂ)) := by
    have : Continuous fun l : ℝ => Complex.exp (w * (qn n l : ℂ)) := by fun_prop
    exact this.measurable
  exact ((h1.mul h3).const_mul c).indicator measurableSet_Ioi

lemma norm_fA_of_pos (n : ℕ) (α : ℝ) (c w : ℂ) {l : ℝ} (hl : 0 < l) :
    ‖fA n α c w l‖ = ‖c‖ * (l ^ (-α) * Real.exp (w.re * qn n l)) := by
  have h1 : (w * (qn n l : ℂ)).re = w.re * qn n l := by simp
  rw [fA, indicator_of_mem (mem_Ioi.2 hl), norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hl.le _), Complex.norm_exp, h1]

lemma fA_of_nonpos (n : ℕ) (α : ℝ) (c w : ℂ) {l : ℝ} (hl : l ≤ 0) : fA n α c w l = 0 :=
  indicator_of_notMem (fun h : l ∈ Ioi (0 : ℝ) => absurd (mem_Ioi.1 h) (not_lt.2 hl)) _

/-- The integral that controls the small sizes. -/
lemma gamma_integrable {α : ℝ} (hα : α < 1) :
    Integrable ((Ioi (0 : ℝ)).indicator fun l => Real.exp (-l) * l ^ (-α)) := by
  have h1 := Real.GammaIntegral_convergent (s := 1 - α) (by linarith)
  have h2 : (1 - α) - 1 = -α := by ring
  rw [h2] at h1
  exact (integrable_indicator_iff measurableSet_Ioi).2 h1

lemma gamma_integral {α : ℝ} (hα : α < 1) :
    ∫ l, (Ioi (0 : ℝ)).indicator (fun l => Real.exp (-l) * l ^ (-α)) l = Real.Gamma (1 - α) := by
  have h2 : (1 - α) - 1 = -α := by ring
  rw [integral_indicator measurableSet_Ioi, Real.Gamma_eq_integral (by linarith : 0 < 1 - α), h2]

/-- For `Re w < 0` the density of all sizes is integrable. Small sizes require `α < 1`. -/
lemma integrable_fA (n : ℕ) {α : ℝ} (hα : α < 1) (c : ℂ) {w : ℂ} (hw : w.re < 0) : Integrable (fA n α c w) := by
  set X := -w.re with hX
  have hX0 : 0 < X := by rw [hX]; linarith
  refine Integrable.mono' ((gamma_integrable hα).const_mul (‖c‖ * Real.exp (1 + 1 / (4 * X))))
    (measurable_fA n α c w).aestronglyMeasurable (Eventually.of_forall fun l => ?_)
  rcases le_or_gt l 0 with hl | hl
  · rw [fA_of_nonpos n α c w hl, norm_zero, indicator_of_notMem fun h : l ∈ Ioi (0 : ℝ) => absurd (mem_Ioi.1 h) (not_lt.2 hl)]
    simp
  · rw [norm_fA_of_pos n α c w hl, indicator_of_mem (mem_Ioi.2 hl)]
    have h1 : (l - 1) ^ 2 ≤ qn n l := by
      rw [qn_eq]; exact le_mul_of_one_le_right (sq_nonneg _) (one_le_sn n hl.le)
    have h2 : w.re * qn n l ≤ (1 + 1 / (4 * X)) + -l := by
      have h3 : 0 ≤ (2 * X * (l - 1) - 1) ^ 2 / (4 * X) := by positivity
      have h4 : (2 * X * (l - 1) - 1) ^ 2 / (4 * X) = X * (l - 1) ^ 2 - (l - 1) + 1 / (4 * X) := by field_simp; ring
      have h5 : w.re = -X := by rw [hX]; ring
      rw [h5]
      nlinarith [mul_le_mul_of_nonneg_left h1 hX0.le]
    have h3 : Real.exp (w.re * qn n l) ≤ Real.exp (1 + 1 / (4 * X)) * Real.exp (-l) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 h2
    have h4 : 0 ≤ l ^ (-α) := Real.rpow_nonneg hl.le _
    calc _ ≤ ‖c‖ * (l ^ (-α) * (Real.exp (1 + 1 / (4 * X)) * Real.exp (-l))) := by gcongr
      _ = _ := by ring

/-- **Outside the window** the exponent grows at least like `ε²` times the volume. -/
lemma qn_lower (n : ℕ) {l ε : ℝ} (hl : 0 ≤ l) (h0 : 0 ≤ ε) (hε : ε ≤ 1) (h : ε ≤ |l - 1|) :
    ε ^ 2 / 9 * (1 + l) ^ (n + 2) ≤ 2 ^ n * qn n l := by
  have h1 : (1 + l) * ε ≤ 3 * |l - 1| := by
    rcases le_total 1 l with h2 | h2
    · rw [abs_of_nonneg (by linarith)] at h ⊢; nlinarith
    · rw [abs_of_nonpos (by linarith)] at h ⊢; nlinarith
  have h2 : ((1 + l) * ε) ^ 2 ≤ 9 * (l - 1) ^ 2 := by
    calc _ ≤ (3 * |l - 1|) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by rw [mul_pow, sq_abs]; norm_num
  have h3 := sn_lower n hl
  have h4 : 0 ≤ (1 + l) ^ n := by positivity
  rw [qn_eq]
  calc ε ^ 2 / 9 * (1 + l) ^ (n + 2) = ((1 + l) * ε) ^ 2 / 9 * (1 + l) ^ n := by ring
    _ ≤ (l - 1) ^ 2 * (2 ^ n * sn n l) := mul_le_mul (by linarith) h3 h4 (sq_nonneg _)
    _ = _ := by ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **The sizes outside the window have a small weight**, even with a factor that is exponential in the volume. -/
lemma tail_fA (n : ℕ) (hn : dm E ≤ n + 2) {α : ℝ} (hα : α < 1) {C₂ κ₀ L ε : ℝ} (hC₃ : 0 ≤ C₂ * κ₀) (hL : 1 / 2 ≤ L)
    (h0 : 0 < ε) (hε : ε ≤ 1) {w : ℂ} (hX : 2 ^ n * (C₂ * κ₀ + 2 * L) ≤ -w.re * (ε ^ 2 / 9)) (c : ℂ) :
    Integrable (fun l => ‖(sizeM E (fA n α c w) ε).f₂ l‖ * Real.exp (C₂ * κ₀ * gr (sizeM E (fA n α c w) ε) l)) ∧
      tail (sizeM E (fA n α c w) ε) volume κ₀ C₂ ≤ ‖c‖ * Real.exp (-(2 * L)) * Real.Gamma (1 - α) := by
  rw [tail]
  set C₃ := C₂ * κ₀ with hC₃def
  have hm : Measurable fun l => ‖(sizeM E (fA n α c w) ε).f₂ l‖ *
      Real.exp (C₃ * gr (sizeM E (fA n α c w) ε) l) := by
    have h1 : Measurable (sizeM E (fA n α c w) ε).f₂ := (measurable_fA n α c w).indicator measurableSet_Icc.compl
    have h2 : Measurable fun l : ℝ => (1 + |l| / 2) ^ dm E := by fun_prop
    exact h1.norm.mul ((h2.const_mul C₃).exp)
  have hb : ∀ l, ‖(sizeM E (fA n α c w) ε).f₂ l‖ * Real.exp (C₃ * gr (sizeM E (fA n α c w) ε) l) ≤
      ‖c‖ * Real.exp (-(2 * L)) * (Ioi (0 : ℝ)).indicator (fun l => Real.exp (-l) * l ^ (-α)) l := by
    intro l
    have hR : 0 ≤ ‖c‖ * Real.exp (-(2 * L)) * (Ioi (0 : ℝ)).indicator (fun l => Real.exp (-l) * l ^ (-α)) l := by
      refine mul_nonneg (by positivity) (indicator_nonneg (fun x hx => ?_) _)
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.1 hx).le _)
    have hf₂ : (sizeM E (fA n α c w) ε).f₂ l = (Icc (1 - ε) (1 + ε))ᶜ.indicator (fA n α c w) l := rfl
    by_cases hw : l ∈ Icc (1 - ε) (1 + ε)
    · rw [hf₂, indicator_of_notMem fun h : l ∈ (Icc (1 - ε) (1 + ε))ᶜ => h hw, norm_zero, zero_mul]; exact hR
    rcases le_or_gt l 0 with hl | hl
    · rw [hf₂, indicator_of_mem (show l ∈ (Icc (1 - ε) (1 + ε))ᶜ from hw), fA_of_nonpos n α c w hl, norm_zero, zero_mul]
      exact hR
    rw [hf₂, indicator_of_mem (show l ∈ (Icc (1 - ε) (1 + ε))ᶜ from hw), norm_fA_of_pos n α c w hl,
      indicator_of_mem (mem_Ioi.2 hl)]
    have h1 : ε ≤ |l - 1| := by
      by_contra h2
      have h3 := abs_lt.1 (not_le.1 h2)
      exact hw ⟨by linarith [h3.1], by linarith [h3.2]⟩
    have h2 := qn_lower n hl.le h0.le hε h1
    set W := (1 + l) ^ (n + 2) with hW
    have hW1 : 1 + l ≤ W := by
      rw [hW, pow_succ]; exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    -- the exponent
    have h3 : w.re * qn n l ≤ -((C₃ + 2 * L) * W) := by
      have hX0 : 0 ≤ -w.re := by
        by_contra h
        have h5 : -w.re * (ε ^ 2 / 9) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (by positivity)
        have h6 : 0 < 2 ^ n * (C₃ + 2 * L) := by positivity
        linarith
      have h4 : 2 ^ n * ((C₃ + 2 * L) * W) ≤ 2 ^ n * (-w.re * qn n l) := by
        calc _ = 2 ^ n * (C₃ + 2 * L) * W := by ring
          _ ≤ -w.re * (ε ^ 2 / 9) * W := mul_le_mul_of_nonneg_right hX (by positivity)
          _ = -w.re * (ε ^ 2 / 9 * W) := by ring
          _ ≤ -w.re * (2 ^ n * qn n l) := mul_le_mul_of_nonneg_left h2 hX0
          _ = _ := by ring
      have h5 := le_of_mul_le_mul_left h4 h2n
      linarith
    have h4 : gr (sizeM E (fA n α c w) ε) l ≤ W := by
      show (1 + |l| / 2) ^ dm E ≤ W
      rw [abs_of_pos hl]
      calc (1 + l / 2) ^ dm E ≤ (1 + l) ^ dm E := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ W := pow_le_pow_right₀ (by linarith) hn
    have h5 : w.re * qn n l + C₃ * gr (sizeM E (fA n α c w) ε) l ≤ -(2 * L) + -l := by
      have h6 : C₃ * gr (sizeM E (fA n α c w) ε) l ≤ C₃ * W := mul_le_mul_of_nonneg_left h4 hC₃
      have h7 : 2 * L * (1 + l) ≤ 2 * L * W := mul_le_mul_of_nonneg_left hW1 (by linarith)
      nlinarith
    calc ‖c‖ * (l ^ (-α) * Real.exp (w.re * qn n l)) * Real.exp (C₃ * gr (sizeM E (fA n α c w) ε) l) =
          ‖c‖ * l ^ (-α) * Real.exp (w.re * qn n l + C₃ * gr (sizeM E (fA n α c w) ε) l) := by
          rw [Real.exp_add]; ring
      _ ≤ ‖c‖ * l ^ (-α) * Real.exp (-(2 * L) + -l) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hl.le _))
      _ = _ := by rw [Real.exp_add]; ring
  have hg := (gamma_integrable hα).const_mul (‖c‖ * Real.exp (-(2 * L)))
  have hi : Integrable fun l => ‖(sizeM E (fA n α c w) ε).f₂ l‖ * Real.exp (C₃ * gr (sizeM E (fA n α c w) ε) l) := by
    refine Integrable.mono' hg hm.aestronglyMeasurable (Eventually.of_forall fun l => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hb l
  refine ⟨hi, ?_⟩
  refine (integral_mono hi hg hb).trans (le_of_eq ?_)
  rw [integral_const_mul, gamma_integral hα]

/-- The conditions on the sizes concern the window only. -/
lemma SizeDensity.extend {f g : ℝ → ℂ} {ρ κ₀ ε X₀ : ℝ} (h : SizeDensity g ρ κ₀ ε X₀)
    (hfg : ∀ l ∈ Icc (1 - ε) (1 + ε), f l = g l) (hm : Measurable f) (hi : Integrable f) : SizeDensity f ρ κ₀ ε X₀ where
  ρ0 := h.ρ0
  ε0 := h.ε0
  ε1 := h.ε1
  κ1 := h.κ1
  X1 := h.X1
  meas := hm
  int := hi
  total := by rw [setIntegral_congr_fun measurableSet_Icc hfg]; exact h.total
  osc k J hJ := by
    have h1 : ∫ l in J ∩ Icc (1 - ε) (1 + ε), Complex.exp (Complex.I * (k * l)) * f l =
        ∫ l in J ∩ Icc (1 - ε) (1 + ε), Complex.exp (Complex.I * (k * l)) * g l :=
      setIntegral_congr_fun (hJ.measurableSet.inter measurableSet_Icc) fun l hl => by rw [hfg l hl.2]
    rw [h1]; exact h.osc k J hJ
  sup l hl := by rw [hfg l hl]; exact h.sup l hl

variable {q3 : ℝ → ℝ} {ε₁ c₀ C₀ : ℝ}

/-- **The conditions of the general theorem for droplets of all sizes** at a point with `Re w < 0`. -/
lemma fA_conditions {n : ℕ} {α : ℝ}
    (hS : Saddle (qn n) (deriv (qn n)) (deriv (deriv (qn n))) q3 (fun l => ((l ^ (-α) : ℝ) : ℂ)) ε₁ c₀ C₀)
    (hα : α < 1) {ε : ℝ} (hε : ε ≤ ε₁) {w : ℂ} (hw : w.re < 0) (hw1 : NS c₀ C₀ ≤ ‖w‖)
    (hδε : ‖w‖ ^ (-(2 / 5) : ℝ) ≤ ε)
    (herr : saddleErr c₀ C₀ ‖w‖ ≤ D₀ (deriv (deriv (qn n))) / 2) {c : ℂ} (hc : c ≠ 0) {N : ℝ} (hN : ‖w‖ ≤ N) :
    ‖(∫ l, (sizeM E (fA n α c w) ε).f₁ l) - YS (deriv (deriv (qn n))) c w‖ ≤
        ‖YS (deriv (deriv (qn n))) c w‖ * (saddleErr c₀ C₀ ‖w‖ / D₀ (deriv (deriv (qn n)))) ∧
      (sizeM E (fA n α c w) ε).Hyp volume ‖∫ l, (sizeM E (fA n α c w) ε).f₁ l‖ (κS (deriv (deriv (qn n))) c₀ C₀) ε
        (GX (XS (deriv (deriv (qn n))) C₀ N)) := by
  have hε1 : ε < 1 := by linarith [hS.ε1]
  have hB : ∀ l ∈ Icc (1 - ε) (1 + ε), w.re * qn n l ≤ 1 := fun l hl => by
    have h1 : 0 ≤ l := by linarith [hl.1]
    have h2 : 0 ≤ qn n l := by
      rw [qn_eq]; exact mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_sn n h1))
    exact (mul_nonpos_of_nonpos_of_nonneg hw.le h2).trans zero_le_one
  obtain ⟨e1, e2⟩ := saddle_density hS hε hw1 hδε hB herr hc hN
  have hI : ∫ l, (sizeM E (fA n α c w) ε).f₁ l =
      ∫ l in Icc (1 - ε) (1 + ε), wD (qn n) (fun l => ((l ^ (-α) : ℝ) : ℂ)) ε c w l := by
    have h1 : (sizeM E (fA n α c w) ε).f₁ = (Icc (1 - ε) (1 + ε)).indicator (fA n α c w) := rfl
    rw [h1, integral_indicator measurableSet_Icc]
    exact setIntegral_congr_fun measurableSet_Icc (fA_window n α c w hε1)
  rw [hI]
  exact ⟨e1, size_hyp (e2.extend (fA_window n α c w hε1) (measurable_fA n α c w) (integrable_fA n hα c hw))⟩

/-- **The window for all sizes**: for `X = -Re w ≥ (ln |w|)^(2m+3) / 4` there is a width `ε` in the range of the critical
droplets for which the sizes outside are suppressed. -/
lemma exists_window (n m : ℕ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂) : ∃ cW : ℝ, 1 ≤ cW ∧ ∀ᶠ N : ℝ in atTop, ∀ X : ℝ,
    Real.log N ^ (2 * m + 3) ≤ 4 * X → ∃ ε : ℝ, cW⁻¹ * N ^ (-(1 / 3) : ℝ) ≤ ε ∧ ε ≤ cW * εw (m + 1) N ∧
      2 ^ n * (C₂ + 2 * Real.log N) ≤ X / 2 * (ε ^ 2 / 9) := by
  set C₅ := 18 * 2 ^ n * (C₂ + 2) with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  set cW := Real.sqrt (4 * C₅ + 1) with hcW
  have hcW1 : 1 ≤ cW := Real.one_le_sqrt.2 (by linarith)
  refine ⟨cW, hcW1, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ),
    (tendsto_log_pow (2 * m + 2) (a := 2 / 3) (by norm_num)).eventually (gt_mem_nhds one_pos)] with N h1 hN h2 X hX
  set l := Real.log N with hl
  have hl0 : 0 < l := by linarith
  have hX0 : 0 < X := by
    have h3 : 0 < l ^ (2 * m + 3) := by positivity
    linarith
  set s := C₅ * l / X + N ^ (-(2 / 3) : ℝ) with hs
  have hr0 : 0 < N ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hN _
  have hs0 : 0 ≤ s := by positivity
  have hε2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  refine ⟨Real.sqrt s, ?_, ?_, ?_⟩
  · have h3 : N ^ (-(1 / 3) : ℝ) = Real.sqrt (N ^ (-(2 / 3) : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]; norm_num
    have h4 : N ^ (-(1 / 3) : ℝ) ≤ Real.sqrt s := by
      rw [h3]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hN.le _) (inv_le_one_of_one_le₀ hcW1)).trans h4
  · have h3 : s ≤ (4 * C₅ + 1) * (l ^ (2 * m + 2))⁻¹ := by
      have h4 : C₅ * l / X ≤ 4 * C₅ * (l ^ (2 * m + 2))⁻¹ := by
        have h6 : l / X ≤ 4 * (l ^ (2 * m + 2))⁻¹ := by
          rw [div_le_iff₀ hX0]
          have h7 : 0 < l ^ (2 * m + 2) := by positivity
          have h8 : l * l ^ (2 * m + 2) ≤ 4 * X := by
            calc l * l ^ (2 * m + 2) = l ^ (2 * m + 3) := by ring
              _ ≤ 4 * X := hX
          calc l = l * l ^ (2 * m + 2) * (l ^ (2 * m + 2))⁻¹ := by field_simp
            _ ≤ 4 * X * (l ^ (2 * m + 2))⁻¹ := mul_le_mul_of_nonneg_right h8 (by positivity)
            _ = _ := by ring
        calc C₅ * l / X = C₅ * (l / X) := by ring
          _ ≤ C₅ * (4 * (l ^ (2 * m + 2))⁻¹) := mul_le_mul_of_nonneg_left h6 hC₅0.le
          _ = _ := by ring
      have h5 : N ^ (-(2 / 3) : ℝ) ≤ (l ^ (2 * m + 2))⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by positivity), mul_comm]; exact h2.le
      rw [hs, add_mul, one_mul]; exact add_le_add h4 h5
    have h4 : (4 * C₅ + 1) * (l ^ (2 * m + 2))⁻¹ = (cW * εw (m + 1) N) ^ 2 := by
      rw [mul_pow, hcW, Real.sq_sqrt (by positivity), εw, ← hl, inv_pow, ← pow_mul]
      congr 3; ring
    have h5 : 0 ≤ cW * εw (m + 1) N := by rw [εw, ← hl]; positivity
    rw [← Real.sqrt_sq h5, ← h4]; exact Real.sqrt_le_sqrt h3
  · rw [hε2]
    have h3 : C₅ * l / X ≤ s := le_add_of_nonneg_right hr0.le
    calc 2 ^ n * (C₂ + 2 * l) ≤ 2 ^ n * ((C₂ + 2) * l) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = X / 2 * (C₅ * l / X / 9) := by rw [hC₅]; field_simp; ring
      _ ≤ X / 2 * (s / 9) := by gcongr

end AllSizes

section AllSizes2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- The prefactor of the density in terms of the activity. -/
lemma norm_prefactor {D : ℝ} {q'' : ℝ → ℝ} (hD : D₀ q'' = D) (hD0 : 0 < D) {c w : ℂ} (hw : 0 < ‖w‖) :
    ‖c‖ = ‖YS q'' c w‖ * Real.sqrt ‖w‖ / D := by
  have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h1 : ‖(-w) ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
    rw [e2, Complex.norm_cpow_real, norm_neg, Real.sqrt_eq_rpow]
  have h2 : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.2 hw
  rw [YS, norm_mul, norm_div, h1, hD, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD0]
  field_simp

/-- **All sizes: the gas law.** All sizes `l > 0` are admitted, with the density
`c l^(-α) e^(w (1 - e(l)))`, `α < 1`. For every `ρ` below the critical activity there are `C` and `N₀` with the
following property. If `|w| ≥ N₀`, `-Re w ≥ (ln |w|)^(2M+3) / 4` with `M = 4^d + 1`, and if the activity `YS` of the
critical droplets satisfies `|YS| ≤ ρ`, then the partition function has no zeros for `|z| ≤ 1`, and its logarithm
differs from the one of the bodies of unit diameter at the activity `YS` by at most `C |Λ| / ln |w|`, in every
bounded region. -/
theorem all_gas_law (n : ℕ) (hn : dm E ≤ n + 2) {α : ℝ} (hα : α < 1) {ρ : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc E) :
    ∃ C N₀ : ℝ, 0 < C ∧ ∀ w : ℂ, N₀ ≤ ‖w‖ → Real.log ‖w‖ ^ (2 * (4 ^ dm E + 1) + 3) ≤ 4 * -w.re →
      ∀ c : ℂ, ‖YS (deriv (deriv (qn n))) c w‖ ≤ ρ → ∀ {Λ : Set E}, MeasurableSet Λ → Bornology.IsBounded Λ →
        ∃ ℓ : ℂ → ℂ, IsLog (XiS E (fA n α c w) Λ) ℓ ∧
          ‖ℓ 1 - HardSpheres.logXi 1 Λ (YS (deriv (deriv (qn n))) c w)‖ ≤ C * volume.real Λ / Real.log ‖w‖ := by
  obtain ⟨_, ε₁, c₀, C₀, hS⟩ := droplet_saddle n α
  set q'' := deriv (deriv (qn n)) with hq''
  set m := 4 ^ dm E + 1 with hm
  have hD := hS.D₀_pos
  set ρ₁ := (ρ + yc E) / 2 with hρ₁
  have hρρ₁ : ρ < ρ₁ := by rw [hρ₁]; linarith
  have hρ₁y : ρ₁ < yc E := by rw [hρ₁]; linarith
  have hρ₁0 : 0 < ρ₁ := hρ.trans hρρ₁
  obtain ⟨C₂, C, δ, hC₂0, hC0, hδ0, hgas⟩ := gas_law_log (E := E) hρ₁0 hρ₁y
  set κ₀ := κS q'' c₀ C₀ with hκ₀
  have hκ1 : 1 ≤ κ₀ := le_max_left _ _
  have hCκ : 0 ≤ C₂ * κ₀ := mul_nonneg hC₂0.le (zero_le_one.trans hκ1)
  set CL := refC E ρ₁ with hCL
  have hCL0 : 0 < CL := zero_lt_one.trans_le (one_le_refC (below_of_lt hρ₁0.le hρ₁y) hρ₁0.le)
  obtain ⟨cW, hcW, hwin⟩ := exists_window n m hCκ
  obtain ⟨K, hK0, hev⟩ := eventually_errors' (E := E) hS hκ1 (cR := 0) (Cq := 0) le_rfl le_rfl hcW
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  set K' := K + ρ * Real.Gamma (1 - α) / D₀ q'' with hK'
  have hK'0 : 0 < K' := by positivity
  have hsmall : Tendsto (fun N : ℝ => K' / Real.log N) atTop (𝓝 0) :=
    Tendsto.const_div_atTop Real.tendsto_log_atTop _
  have hη : 0 < min δ (min (D₀ q'' / 2) ((ρ₁ - ρ) * D₀ q'' / ρ)) := by
    have : 0 < ρ₁ - ρ := by linarith
    positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (((hev.and hwin).and (hsmall.eventually (gt_mem_nhds hη))).and
    (((tendsto_log_pow 1 (a := 3 / 2) (by norm_num)).eventually (gt_mem_nhds one_pos)).and
      (eventually_ge_atTop (1 : ℝ))))
  refine ⟨C * K' + CL * (ρ * (K' / D₀ q'')), N₀, by positivity, fun w hw hX c hcY {Λ} hΛ hΛb => ?_⟩
  obtain ⟨⟨⟨⟨h1, herrs⟩, hwin'⟩, h7⟩, h8, h9⟩ := hN₀ ‖w‖ hw
  obtain ⟨ε, hεlo, hεhi, hεX⟩ := hwin' (-w.re) hX
  obtain ⟨h2, h3, _, h5, h6, h6', h6''⟩ := herrs ε hεlo hεhi
  set l := Real.log ‖w‖ with hl
  have hl0 : 0 < l := by linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have hwre : w.re < 0 := by
    have : 0 < l ^ (2 * m + 3) := by positivity
    linarith
  have hKK' : K / l ≤ K' / l := by
    refine div_le_div_of_nonneg_right ?_ hl0.le
    rw [hK']; exact le_add_of_nonneg_right (by positivity)
  have h7a : K' / l ≤ δ := h7.le.trans (min_le_left _ _)
  have h7b : K' / l ≤ D₀ q'' / 2 := h7.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h7c : K' / l ≤ (ρ₁ - ρ) * D₀ q'' / ρ := h7.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hserr : saddleErr c₀ C₀ ‖w‖ ≤ K' / l :=
    ((saddleErr_anti hS.c0 hS.C0 (by positivity) (by linarith)).trans h6).trans hKK'
  have hwε : ‖w‖ ^ (-(2 / 5) : ℝ) ≤ ε :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)).trans h6''
  have hYρ₁ : ‖YS q'' c w‖ ≤ ρ₁ := hcY.trans hρρ₁.le
  have hv := measureReal_nonneg (μ := (volume : Measure E)) (s := Λ)
  by_cases hc : c = 0
  · -- no bodies at all
    have hY : YS q'' c w = 0 := by rw [YS, hc]; simp
    have h11 : ∀ z, XiS E (fA n α c w) Λ z = 1 := fun z => by
      have h12 : (fun X : E × ℝ => z * (ind Λ X.1 * fA n α c w X.2)) = fun _ => 0 := by
        funext X
        have h13 : fA n α c w X.2 = 0 := by
          rw [fA, hc]
          by_cases hX : X.2 ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem hX, zero_mul]
          · rw [indicator_of_notMem hX]
        rw [h13]; simp
      rw [XiS, h12]; exact Z_zero _
    refine ⟨fun _ => 0, ⟨continuousOn_const, rfl, fun z _ => ?_⟩, ?_⟩
    · rw [h11, Complex.exp_zero]
    · rw [hY, HardSpheres.logXi_zero, sub_zero, norm_zero]; positivity
  obtain ⟨e1, hyp⟩ := fA_conditions (E := E) hS hα h3 hwre (by linarith) hwε (hserr.trans h7b) hc (N := 2 * ‖w‖) (by linarith)
  set I := ∫ l, (sizeM E (fA n α c w) ε).f₁ l with hI
  -- the total activity
  have e3 : ‖I - YS q'' c w‖ ≤ ρ * (K' / D₀ q'') / l := by
    refine e1.trans ?_
    calc _ ≤ ρ * (K' / l / D₀ q'') := by
          have := saddleErr_nonneg hS.c0 hS.C0 hw0
          gcongr
      _ = _ := by field_simp
  have e4 : ‖I‖ ≤ ρ₁ := by
    have h10 := norm_le_norm_add_norm_sub' I (YS q'' c w)
    have h11 : ρ * (K' / D₀ q'') / l ≤ ρ₁ - ρ := by
      calc _ = ρ / D₀ q'' * (K' / l) := by field_simp
        _ ≤ ρ / D₀ q'' * ((ρ₁ - ρ) * D₀ q'' / ρ) := mul_le_mul_of_nonneg_left h7c (by positivity)
        _ = _ := by field_simp
    linarith
  have hyp := hyp_mono hyp e4
  have hG1 : 1 ≤ GX (XS q'' C₀ (2 * ‖w‖)) := one_le_GX (le_max_left _ _)
  -- the other sizes
  have hX2 : -w.re / 2 ≤ -w.re := by linarith
  obtain ⟨w1, w2⟩ := tail_fA (E := E) n hn hα (L := l) hCκ (by linarith) h2 (by linarith [hS.ε1])
    (hεX.trans (mul_le_mul_of_nonneg_right hX2 (by positivity))) c
  have w3 : tail (sizeM E (fA n α c w) ε) volume κ₀ C₂ ≤ ρ * Real.Gamma (1 - α) / D₀ q'' / l := by
    refine w2.trans ?_
    have e5 : Real.sqrt ‖w‖ * Real.exp (-(2 * l)) = ‖w‖ ^ (-(3 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hw0, Real.rpow_def_of_pos hw0, ← Real.exp_add, ← hl]
      congr 1; ring
    have e6 : ‖w‖ ^ (-(3 / 2) : ℝ) ≤ 1 / l := by
      rw [le_div_iff₀ hl0, mul_comm]; rw [pow_one] at h8; exact h8.le
    rw [norm_prefactor (q'' := q'') rfl hD hw0]
    calc _ = ‖YS q'' c w‖ * (Real.sqrt ‖w‖ * Real.exp (-(2 * l))) * (Real.Gamma (1 - α) / D₀ q'') := by ring
      _ ≤ ρ * (1 / l) * (Real.Gamma (1 - α) / D₀ q'') := by rw [e5]; gcongr
      _ = _ := by field_simp
  have herr : err (sizeM E (fA n α c w) ε) volume κ₀ ε (GX (XS q'' C₀ (2 * ‖w‖))) C₂ ≤ K' / l := by
    rw [err, hK', add_div]; exact add_le_add h5 w3
  obtain ⟨ℓ, h11, h12⟩ := hgas _ volume hyp hG1 w1 (herr.trans h7a) hΛ hΛb
  have h13 := h12 1 (mem_closedBall_zero_iff.2 (by simp))
  rw [one_mul] at h13
  have h14 := logXi_lipschitz hΛ hΛb hρ₁0.le hρ₁y hYρ₁ e4
  have h15 : ZZ (sizeM E (fA n α c w) ε) volume Λ = XiS E (fA n α c w) Λ := funext fun z => ZZ_sizeM _ _ _ _
  rw [h15] at h11
  refine ⟨ℓ, h11, ?_⟩
  calc _ ≤ ‖ℓ 1 - HardSpheres.logXi 1 Λ I‖ + ‖HardSpheres.logXi 1 Λ I - HardSpheres.logXi 1 Λ (YS q'' c w)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * volume.real Λ * (K' / l) + volume.real Λ * CL * (ρ * (K' / D₀ q'') / l) :=
        add_le_add (h13.trans (mul_le_mul_of_nonneg_left herr (by positivity)))
          (h14.trans (mul_le_mul_of_nonneg_left e3 (by positivity)))
    _ = _ := by ring

/-- **The partition function of the droplets of all sizes is analytic in `w`** for `Re w < 0`. -/
lemma XiS_analytic (n : ℕ) {α : ℝ} (hα : α < 1) (b : ℝ) (CY : ℂ) {w₁ : ℂ} {r : ℝ} (hr : r < -w₁.re) {Λ : Set E}
    (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) :
    DifferentiableOn ℂ (fun w => XiS E (fA n α (cl (deriv (deriv (qn n))) b CY w) w) Λ 1) (ball w₁ r) := by
  set q'' := deriv (deriv (qn n)) with hq''
  have hre : ∀ w ∈ closedBall w₁ r, w.re ≤ w₁.re + r := fun w hw => by
    have h1 : ‖w - w₁‖ ≤ r := by rw [← dist_eq_norm]; exact hw
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm (w - w₁)).trans h1)).2
    rw [Complex.sub_re] at h2; linarith
  have hsl : ∀ w ∈ closedBall w₁ r, -w ∈ Complex.slitPlane := fun w hw =>
    Complex.mem_slitPlane_iff.2 (Or.inl (by rw [Complex.neg_re]; linarith [hre w hw]))
  have hcont : ContinuousOn (cl q'' b CY) (closedBall w₁ r) := fun w hw =>
    (differentiableAt_cl b CY (hsl w hw)).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall w₁ r).exists_bound_of_continuousOn hcont
  set W : ℂ := ((w₁.re + r : ℝ) : ℂ) with hW
  have hWre : W.re < 0 := by rw [hW, Complex.ofReal_re]; linarith
  have hsum : ∀ w l, (sizeM E (fA n α (cl q'' b CY w) w) (1 / 20)).f₁ l +
      (sizeM E (fA n α (cl q'' b CY w) w) (1 / 20)).f₂ l = fA n α (cl q'' b CY w) w l := fun w l => by
    show (Icc (1 - 1 / 20 : ℝ) (1 + 1 / 20)).indicator (fA n α (cl q'' b CY w) w) l +
      (Icc (1 - 1 / 20 : ℝ) (1 + 1 / 20))ᶜ.indicator (fA n α (cl q'' b CY w) w) l = _
    by_cases h : l ∈ Icc (1 - 1 / 20 : ℝ) (1 + 1 / 20)
    · rw [indicator_of_mem h, indicator_of_notMem fun h' : l ∈ (Icc (1 - 1 / 20 : ℝ) (1 + 1 / 20))ᶜ => h' h, add_zero]
    · rw [indicator_of_notMem h, indicator_of_mem (show l ∈ (Icc (1 - 1 / 20 : ℝ) (1 + 1 / 20))ᶜ from h), zero_add]
  have hmo : MeasurableSet {p : (E × ℝ) × (E × ℝ) | dist p.1.1 p.2.1 ≤ (p.1.2 + p.2.2) / 2} := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    exact measurableSet_le (measurable_fst.fst.dist measurable_snd.fst)
      ((measurable_fst.snd.add measurable_snd.snd).div_const 2)
  have key := ZZ_analytic (ν := (volume : Measure ℝ)) isOpen_ball
    (M := fun w => sizeM E (fA n α (cl q'' b CY w) w) (1 / 20))
    (o := fun X X' : E × ℝ => dist X.1 X'.1 ≤ (X.2 + X'.2) / 2) (fun _ => rfl) hmo (fun X Y h => by
      rw [dist_comm]; linarith) hΛ hΛb (U := ball w₁ r) (fun l => ?_) (fun w _ => ?_)
    (H := fun l => ‖fA n α (K : ℂ) W l‖) (integrable_fA n hα _ hWre).norm fun w hw l => ?_
  · simp only [ZZ_sizeM] at key; exact key
  · simp only [hsum]
    rcases le_or_gt l 0 with hl | hl
    · simp only [fA_of_nonpos n α _ _ hl]; exact differentiableOn_const _
    · have h1 : (fun w => fA n α (cl q'' b CY w) w l) =
          fun w => cl q'' b CY w * (((l ^ (-α) : ℝ) : ℂ) * Complex.exp (w * (qn n l : ℂ))) := by
        funext w; rw [fA, indicator_of_mem (mem_Ioi.2 hl)]
      rw [h1]
      intro w hw
      have h2 := differentiableAt_cl (q'' := q'') b CY (hsl w (ball_subset_closedBall hw))
      have h3 : DifferentiableAt ℂ (fun w : ℂ => ((l ^ (-α) : ℝ) : ℂ) * Complex.exp (w * (qn n l : ℂ))) w := by fun_prop
      exact (h2.mul h3).differentiableWithinAt
  · simp only [hsum]; exact measurable_fA n α _ w
  · rw [hsum]
    rcases le_or_gt l 0 with hl | hl
    · rw [fA_of_nonpos n α _ _ hl, fA_of_nonpos n α _ _ hl]
    · rw [norm_fA_of_pos n α _ _ hl, norm_fA_of_pos n α _ _ hl]
      have h1 := hK w (ball_subset_closedBall hw)
      have h2 : 0 ≤ qn n l := by
        rw [qn_eq]; exact mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_sn n hl.le))
      have h3 : ‖(K : ℂ)‖ = K := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans h1)]
      have h4 : w.re * qn n l ≤ W.re * qn n l := by
        refine mul_le_mul_of_nonneg_right ?_ h2
        rw [hW, Complex.ofReal_re]; exact hre w (ball_subset_closedBall hw)
      have h5 : 0 ≤ l ^ (-α) := Real.rpow_nonneg hl.le _
      have hK0 : 0 ≤ K := (norm_nonneg _).trans h1
      rw [h3]
      gcongr

end AllSizes2

section AllZeros

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- **All sizes: zeros.** Let `Y(w) = C_Y (-w)^b e^(-w)` be the activity of the critical
droplets. For every `δ ≤ 1/2` there are a number `κ > 0` and a set `𝓛` of regions that contains all sufficiently large
ones. Both depend on the norm and on `δ` only. For all `n ≥ d - 2`, `α < 1` and `b` there is `R₀` with the following
property for all `Λ ∈ 𝓛` and all `C_Y ≠ 0`. For every solution `w₁` of `Y(w₁) = -yc` with `|w₁| ≥ R₀` and
`-Re w₁ ≥ (ln |w₁|)^(2M+3)`, `M = 4^d + 1`, the partition function of the droplets of all sizes has, as a function of
`w`, more than `κ |Λ|` zeros with `|w - w₁| < δ`. -/
theorem all_zeros {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) : ∃ κ : ℝ, 0 < κ ∧ ∃ 𝓛 ∈ vanHove E,
    ∀ (n : ℕ), dm E ≤ n + 2 → ∀ {α : ℝ}, α < 1 → ∀ b : ℝ, ∃ R₀ : ℝ, ∀ Λ ∈ 𝓛, ∀ CY : ℂ, CY ≠ 0 → ∀ w₁ : ℂ, R₀ ≤ ‖w₁‖ →
      Real.log ‖w₁‖ ^ (2 * (4 ^ dm E + 1) + 3) ≤ -w₁.re → Yl b CY w₁ = -(yc E : ℂ) →
        ManyZeros (fun w => XiS E (fA n α (cl (deriv (deriv (qn n))) b CY w) w) Λ 1) (ball w₁ δ) (ball w₁ δ)
          (κ * volume.real Λ) := by
  have hv₀0 : 0 < δ / 8 := by positivity
  obtain ⟨C₂, δ₁, κ, hC₂0, hδ₁, hκ, hfam⟩ := zeros_of_family (E := E) hv₀0 (by linarith)
  refine ⟨κ, hκ, _, hfam.and vanHove_region, fun n hn {α} hα b => ?_⟩
  obtain ⟨_, ε₁, c₀, C₀, hS⟩ := droplet_saddle n α
  set q'' := deriv (deriv (qn n)) with hq''
  set m := 4 ^ dm E + 1 with hm
  set κ₀ := κS q'' c₀ C₀ with hκ₀
  have hκ1 : 1 ≤ κ₀ := le_max_left _ _
  have hCκ : 0 ≤ C₂ * κ₀ := mul_nonneg hC₂0.le (zero_le_one.trans hκ1)
  have hD := hS.D₀_pos
  set y := yc E with hy
  have hy0 : 0 < y := yc_pos
  have he := Real.exp_pos 1
  set v₀ := δ / 8 with hv₀
  obtain ⟨cW, hcW, hwin⟩ := exists_window n m hCκ
  obtain ⟨K, hK0, hev⟩ := eventually_errors' (E := E) hS hκ1 (cR := 0) (Cq := 0) le_rfl le_rfl hcW
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  set B := y * Real.exp 1 with hB
  have hB0 : 0 < B := by positivity
  set K' := K + 2 * B * Real.Gamma (1 - α) / D₀ q'' with hK'
  have hK'0 : 0 < K' := by positivity
  have hsmall : Tendsto (fun N : ℝ => K' / Real.log N) atTop (𝓝 0) :=
    Tendsto.const_div_atTop Real.tendsto_log_atTop _
  set η := min δ₁ (min (D₀ q'' / 2) (δ₁ * D₀ q'' / B)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 ((((hev.and hwin).and (hsmall.eventually (gt_mem_nhds hη0))).and
    ((tendsto_log_pow 1 (a := 3 / 2) (by norm_num)).eventually (gt_mem_nhds one_pos))).and ((eventually_ge_atTop (8 : ℝ)).and ((eventually_ge_atTop (8 * |b|)).and
        (Real.tendsto_log_atTop.eventually_ge_atTop 2))))
  refine ⟨R₀, fun Λ hΛ𝓛 CY hC w₁ hw₁ hX hsol => ?_⟩
  obtain ⟨hfam, hreg⟩ := hΛ𝓛
  obtain ⟨hΛ, hΛb, _⟩ := hreg
  obtain ⟨⟨⟨⟨h1, herrs⟩, hwin'⟩, h7⟩, h9⟩ := (hR₀ ‖w₁‖ hw₁).1
  obtain ⟨h10, h11, h12⟩ := (hR₀ ‖w₁‖ hw₁).2
  have hX' : Real.log ‖w₁‖ ^ (2 * m + 3) ≤ 4 * -w₁.re := by
    have h13 : 0 ≤ Real.log ‖w₁‖ ^ (2 * m + 3) := pow_nonneg (by linarith) _
    linarith
  obtain ⟨ε, hεlo, hεhi, hεX⟩ := hwin' (-w₁.re) hX'
  obtain ⟨h2, h3, _, h5, h6, h6', h6''⟩ := herrs ε hεlo hεhi
  set N := ‖w₁‖ with hN
  set l := Real.log N with hl
  have hl0 : 0 < l := by linarith
  have hN0 : 0 < N := by linarith
  have hKK' : K / l ≤ K' / l := by
    refine div_le_div_of_nonneg_right ?_ hl0.le
    rw [hK']; exact le_add_of_nonneg_right (by positivity)
  have h7a : K' / l ≤ δ₁ := h7.le.trans (min_le_left _ _)
  have h7b : K' / l ≤ D₀ q'' / 2 := h7.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h7c : K' / l ≤ δ₁ * D₀ q'' / B := h7.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hG1 : 1 ≤ GX (XS q'' C₀ (2 * N)) := one_le_GX (le_max_left _ _)
  -- the real part is large and negative
  have hX4 : 4 ≤ -w₁.re := by
    refine le_trans ?_ hX
    calc (4 : ℝ) ≤ 2 ^ (2 * m + 3) := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (2 * m + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ l ^ (2 * m + 3) := pow_le_pow_left₀ (by norm_num) h12 _
  -- points near the solution
  have hpt : ∀ w : ℂ, ‖w - w₁‖ ≤ 1 → N / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * N ∧ -w₁.re / 2 ≤ -w.re := by
    intro w hw
    have e1 := norm_sub_norm_le w₁ w
    rw [norm_sub_rev] at e1
    have e2 := norm_le_norm_add_norm_sub' w w₁
    have e3 := (abs_le.1 ((Complex.abs_re_le_norm (w - w₁)).trans hw)).2
    rw [Complex.sub_re] at e3
    exact ⟨by linarith, by linarith, by linarith⟩
  -- the coordinate at the solution
  obtain ⟨φ, hφd, hφi, hφ', _, _, hφn, hφY⟩ := exists_coord b (show 4 ≤ ‖w₁‖ by linarith) h11 fun z hz => by
    have e1 := mem_closedBall.1 hz
    rw [dist_eq_norm, ← norm_neg, show -(z - -w₁) = -z - w₁ by ring] at e1
    have e2 := (hpt (-z) e1).2.2
    rw [Complex.neg_re, neg_neg] at e2
    exact Complex.mem_slitPlane_iff.2 (Or.inl (by linarith))
  have hball : ∀ v ∈ ball (v₀ : ℂ) (3 * v₀), ‖v‖ < δ / 2 := by
    intro v hv
    have e1 := dist_triangle v (v₀ : ℂ) 0
    rw [dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv₀0] at e1
    have e2 := mem_ball.1 hv
    rw [hv₀] at *; linarith
  have hsub : ball (v₀ : ℂ) (3 * v₀) ⊆ ball 0 (1 / 2) := fun v hv => mem_ball_zero_iff.2 (by linarith [hball v hv])
  have hmaps : MapsTo φ (ball (v₀ : ℂ) (3 * v₀)) (ball w₁ δ) := fun v hv => by
    rw [mem_ball, dist_eq_norm]; linarith [hφn v (hsub hv), hball v hv]
  -- analyticity
  have hF : DifferentiableOn ℂ (fun w => XiS E (fA n α (cl q'' b CY w) w) Λ 1) (ball w₁ δ) :=
    XiS_analytic n hα b CY (by linarith) hΛ hΛb
  have hZZ : ∀ v, ZZ (sizeM E (fA n α (cl q'' b CY (φ v)) (φ v)) ε) volume Λ 1 =
      XiS E (fA n α (cl q'' b CY (φ v)) (φ v)) Λ 1 := fun v => ZZ_sizeM _ _ _ _
  have hcomp : DifferentiableOn ℂ (fun v => ZZ (sizeM E (fA n α (cl q'' b CY (φ v)) (φ v)) ε) volume Λ 1)
      (ball (v₀ : ℂ) (3 * v₀)) := by
    simp only [hZZ]; exact hF.comp (hφd.mono hsub) hmaps
  have key := hfam (volume : Measure ℝ) (fun v => sizeM E (fA n α (cl q'' b CY (φ v)) (φ v)) ε) hG1
    (fun v hv => by
      have hv' : v ∈ ball (v₀ : ℂ) (3 * v₀) := closedBall_subset_ball (by linarith) hv
      have hv1 := hball v hv'
      obtain ⟨p1, p2, p3⟩ := hpt (φ v) (by linarith [hφn v (hsub hv')])
      have hw0 : 0 < ‖φ v‖ := by linarith
      have hwne : φ v ≠ 0 := norm_pos_iff.1 hw0
      have hwre : (φ v).re < 0 := by linarith
      have hserr : saddleErr c₀ C₀ ‖φ v‖ ≤ K' / l :=
        ((saddleErr_anti hS.c0 hS.C0 (by positivity) p1).trans h6).trans hKK'
      have hwε : ‖φ v‖ ^ (-(2 / 5) : ℝ) ≤ ε :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) p1 (by norm_num)).trans h6''
      have hc := cl_ne_zero hS (b := b) hC hwne
      set c := cl q'' b CY (φ v) with hcdef
      obtain ⟨e1, hyp⟩ := fA_conditions (E := E) hS hα h3 hwre (h6'.trans p1) hwε (hserr.trans h7b) hc p2
      -- the activity is `-yc e^(-v)`
      have hYS : YS q'' c (φ v) = -(y : ℂ) * Complex.exp (-v) := by
        rw [hcdef, YS_cl hS hwne, hφY CY v (hsub hv'), hsol]
      have e5 : ‖-(y : ℂ) * Complex.exp (-v)‖ ≤ B := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, Complex.norm_exp]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)) hy0.le
        rw [norm_neg]; linarith
      rw [hYS] at e1
      have hse0 := saddleErr_nonneg hS.c0 hS.C0 hw0
      -- the other sizes
      obtain ⟨w1, w2⟩ := tail_fA (E := E) n hn hα (L := l) hCκ (by linarith) h2 (by linarith [hS.ε1])
        (hεX.trans (mul_le_mul_of_nonneg_right p3 (by positivity))) c
      have w3 : tail (sizeM E (fA n α c (φ v)) ε) volume κ₀ C₂ ≤ 2 * B * Real.Gamma (1 - α) / D₀ q'' / l := by
        refine w2.trans ?_
        have f1 : Real.sqrt ‖φ v‖ ≤ 2 * Real.sqrt N := by
          calc _ ≤ Real.sqrt (2 ^ 2 * N) := Real.sqrt_le_sqrt (by linarith)
            _ = 2 * Real.sqrt N := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        have f2 : Real.sqrt N * Real.exp (-(2 * l)) = N ^ (-(3 / 2) : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hN0, ← Real.exp_add, ← hl]
          congr 1; ring
        have f3 : N ^ (-(3 / 2) : ℝ) ≤ 1 / l := by
          rw [le_div_iff₀ hl0, mul_comm]; rw [pow_one] at h9; exact h9.le
        rw [norm_prefactor (q'' := q'') rfl hD hw0, hYS]
        calc _ ≤ B * (2 * Real.sqrt N) / D₀ q'' * Real.exp (-(2 * l)) * Real.Gamma (1 - α) := by gcongr
          _ = B * 2 * (Real.sqrt N * Real.exp (-(2 * l))) * (Real.Gamma (1 - α) / D₀ q'') := by ring
          _ ≤ B * 2 * (1 / l) * (Real.Gamma (1 - α) / D₀ q'') := by rw [f2]; gcongr
          _ = _ := by field_simp
      refine ⟨hyp, w1, ?_, e1.trans ?_⟩
      · refine le_trans ?_ h7a
        rw [err, hK', add_div]; exact add_le_add h5 w3
      · calc _ ≤ B * (δ₁ * D₀ q'' / B / D₀ q'') := by gcongr; exact hserr.trans h7c
          _ = δ₁ := by field_simp) hcomp
  have hres := key.comp (φ := φ) (F := fun w => XiS E (fA n α (cl q'' b CY w) w) Λ 1) (W := ball w₁ δ) isOpen_ball
    isOpen_ball (hφd.mono hsub) (hφi.mono hsub) (fun v hv => hφ' v (hsub hv)) hmaps hF
      (ball_subset_ball (by linarith)) (fun v _ => hZZ v)
  obtain ⟨s, hs, hsU, F, hF', hfF⟩ := hres
  refine ⟨s, hs, fun w hw => ?_, F, hF', hfF⟩
  obtain ⟨v, hv, rfl⟩ := hsU w hw
  exact hmaps (ball_subset_ball (by linarith) hv)

end AllZeros

/-! ### Critical size, weight and activity behind the half-line `h > 0` -/

section Sheet

/-- **The logarithm of `w`** with `-3π/2 < arg w < -π/2`, for `Re w < 0`. -/
noncomputable def logX (w : ℂ) : ℂ := Complex.log (-w) - Real.pi * Complex.I

lemma logX_spec {w : ℂ} (hw : w.re < 0) : Complex.exp (logX w) = w ∧ -(3 * Real.pi / 2) < (logX w).im ∧
    (logX w).im < -(Real.pi / 2) := by
  have h0 : -w ≠ 0 := fun h => by
    have := congrArg Complex.re h; rw [Complex.neg_re, Complex.zero_re] at this; linarith
  have h1 : |Complex.arg (-w)| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by
    rw [Complex.neg_re]; linarith))
  have h2 := abs_lt.1 h1
  have h3 : (logX w).im = Complex.arg (-w) - Real.pi := by simp [logX, Complex.log_im]
  refine ⟨?_, by rw [h3]; linarith, by rw [h3]; linarith⟩
  rw [logX, Complex.exp_sub, Complex.exp_log h0, Complex.exp_pi_mul_I]; ring

/-- **The critical size** `R_c = ((n+2) w / σ)^(1/(n+1))` with this logarithm. -/
noncomputable def RX (n : ℕ) (σ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (((Real.log ((n + 2) / σ) : ℝ) + logX w) * (((n : ℝ) + 1)⁻¹ : ℝ))

lemma RX_pow (n : ℕ) {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : w.re < 0) :
    RX n σ w ^ (n + 1) = ((n + 2) / σ : ℝ) * w := by
  have hK : (0 : ℝ) < (n + 2) / σ := by positivity
  rw [RX, ← Complex.exp_nat_mul]
  have h1 : ((n + 1 : ℕ) : ℂ) * (((Real.log ((n + 2) / σ) : ℝ) + logX w) * (((n : ℝ) + 1)⁻¹ : ℝ)) =
      (Real.log ((n + 2) / σ) : ℝ) + logX w := by
    have h2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast; field_simp
  rw [h1, Complex.exp_add, (logX_spec hw).1, ← Complex.ofReal_exp, Real.exp_log hK]

/-- The power `R_c^s` with this logarithm. -/
noncomputable def RXpow (n : ℕ) (σ s : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (((Real.log ((n + 2) / σ) : ℝ) + logX w) * ((s / (n + 1) : ℝ) : ℂ))

/-- **The weight of a droplet** of the size `l > 0` for `Re w < 0`: `f_w(l) = ζ R_c^(D+1-α) l^(-α) e^(-w e(l))`, continued
from the lower half-plane. -/
noncomputable def fX (D n : ℕ) (ζ σ α : ℝ) (w : ℂ) : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun l =>
  ζ * RXpow n σ ((D : ℝ) + 1 - α) w * ((l ^ (-α) : ℝ) : ℂ) * Complex.exp (-w * (en n l : ℂ))

/-- **The activity of the critical droplets** for `Re w < 0`: `Y(w) = ζ R_c^(D+1-α) e^(-w) (2 π / (-ν w))^(1/2)`. -/
noncomputable def YX (D n : ℕ) (ζ σ α : ℝ) (w : ℂ) : ℂ :=
  ζ * RXpow n σ ((D : ℝ) + 1 - α) w * Complex.exp (-w) *
    (2 * Real.pi / (-((((n : ℝ) + 1) * (n + 2) : ℝ) * w))) ^ (1 / 2 : ℂ)

/-- In the common quadrant the weights and the activities are the ones used for droplets near the critical size. -/
lemma sheet_eq (D n : ℕ) (ζ α : ℝ) {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : w.im < 0) :
    fX D n ζ σ α w = (Ioi (0 : ℝ)).indicator (fw D n ζ σ α w) ∧ YX D n ζ σ α w = Yw D n ζ σ α w := by
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw; exact lt_irrefl _ hw
  obtain ⟨h1, h2⟩ := log_Rc n hσ hw0
  have h3 : Complex.log w = logX w := by
    rw [log_eq_log_neg (s := -1) (Or.inr ⟨rfl, hw⟩), logX]; push_cast; ring
  have h4 : Rc n σ w ^ (((D : ℝ) + 1 - α : ℝ) : ℂ) = RXpow n σ ((D : ℝ) + 1 - α) w := by
    rw [Complex.cpow_def_of_ne_zero h1, h2, RXpow, h3]
    congr 1; push_cast; ring
  constructor
  · rw [fX]; congr 1; funext l; rw [fw, h4]
  · rw [YX, Yw, h4]

/-- The prefactor for all sizes. -/
noncomputable def cX (D n : ℕ) (ζ σ α : ℝ) (w : ℂ) : ℂ := ζ * RXpow n σ ((D : ℝ) + 1 - α) w * Complex.exp (-w)

lemma fX_eq (D n : ℕ) (ζ σ α : ℝ) (w : ℂ) : fX D n ζ σ α w = fA n α (cX D n ζ σ α w) w := by
  rw [fX, fA]
  congr 1; funext l
  have h1 : -w * (en n l : ℂ) = -w + w * (qn n l : ℂ) := by rw [en, qn]; push_cast; ring
  rw [h1, Complex.exp_add, cX]; ring

lemma YX_eq (D n : ℕ) (ζ σ α : ℝ) {w : ℂ} (hw : -w ∈ Complex.slitPlane) :
    YX D n ζ σ α w = YS (deriv (deriv (qn n))) (cX D n ζ σ α w) w ∧
      YX D n ζ σ α w = Yl (bY D n α) (CYw D n ζ σ α (-1)) w ∧
        cl (deriv (deriv (qn n))) (bY D n α) (CYw D n ζ σ α (-1)) w = cX D n ζ σ α w := by
  have hν : (0 : ℝ) < ((n : ℝ) + 1) * (n + 2) := by positivity
  have hw0 : -w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hwn : w ≠ 0 := neg_ne_zero.1 hw0
  obtain ⟨_, ε₁, c₀, C₀, hS⟩ := droplet_saddle n α
  have hD0 : ((D₀ (deriv (deriv (qn n))) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.D₀_pos.ne'
  have h12 : (-w) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hw0]; exact Complex.exp_ne_zero _
  have h1 : 2 * (Real.pi : ℂ) / (-((((n : ℝ) + 1) * (n + 2) : ℝ) * w)) =
      ((2 * Real.pi / (((n : ℝ) + 1) * (n + 2)) : ℝ) : ℂ) * (-w)⁻¹ := by
    have h2 : ((((n : ℝ) + 1) * (n + 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
    push_cast at h2 ⊢
    field_simp
  have h2 : (0 : ℝ) < 2 * Real.pi / (((n : ℝ) + 1) * (n + 2)) := by have := Real.pi_pos; positivity
  have h3 : ((D₀ (deriv (deriv (qn n))) : ℝ) : ℂ) =
      Complex.exp (Real.log (2 * Real.pi / (((n : ℝ) + 1) * (n + 2))) * (1 / 2)) := by
    rw [D₀, deriv2_qn, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2]; push_cast; rfl
  have e1 : YX D n ζ σ α w = YS (deriv (deriv (qn n))) (cX D n ζ σ α w) w := by
    rw [YX, YS, h1, ofReal_mul_cpow h2 (inv_ne_zero hw0), Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 hw).1,
      h3, cX]
    rw [div_eq_mul_inv]; ring
  have e2 : YX D n ζ σ α w = Yl (bY D n α) (CYw D n ζ σ α (-1)) w := by
    have h13 : (-w) ^ ((bY D n α : ℝ) : ℂ) = Complex.exp (Complex.log (-w) * ((((D : ℝ) + 1 - α) / (n + 1) : ℝ) : ℂ)) /
        (-w) ^ (1 / 2 : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero hw0, Complex.cpow_def_of_ne_zero hw0, ← Complex.exp_sub]
      congr 1; rw [bY]; push_cast; ring
    have h14 : ((Real.log ((n + 2) / σ) : ℝ) + logX w) * ((((D : ℝ) + 1 - α) / (n + 1) : ℝ) : ℂ) =
        ((Real.log ((n + 2) / σ) : ℝ) + ((-1 : ℝ) : ℂ) * (Real.pi * Complex.I)) * ((((D : ℝ) + 1 - α) / (n + 1) : ℝ) : ℂ) +
          Complex.log (-w) * ((((D : ℝ) + 1 - α) / (n + 1) : ℝ) : ℂ) := by
      rw [logX]; push_cast; ring
    rw [e1, YS, cX, RXpow, Yl, CYw, h13, h14, Complex.exp_add]
    field_simp
  refine ⟨e1, e2, ?_⟩
  rw [cl, ← e2, e1, YS]; field_simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

lemma neg_mem_slitPlane {w : ℂ} (hw : w.re < 0) : -w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl (by rw [Complex.neg_re]; linarith))

/-- **Droplets of all sizes at small fugacity: the gas law.** Droplets of all sizes `l > 0` with the weights
`f_w`, in the region `-3π/2 < arg w < -π/2`. Let `α < 1`. For every `ρ` below the critical activity there are `w₀` and
`C`, which depend on the norm, `n`, `α` and `ρ` only. If `|w| ≥ w₀`, `-Re w ≥ (ln |w|)^(2M+3)` with `M = 4^d + 1`, and
`|Y(w)| ≤ ρ`, then the partition function has no zeros for `|z| ≤ 1`, and its logarithm differs from the one of the
bodies of unit diameter at the activity `Y(w)` by at most `C |Λ| / ln |w|`, in every bounded region. -/
theorem all_sizes_gas_law (n : ℕ) (hn : dm E ≤ n + 2) {α : ℝ} (hα : α < 1) {ρ : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc E) :
    ∃ C w₀ : ℝ, 0 < C ∧ ∀ (ζ σ : ℝ) (w : ℂ), w₀ ≤ ‖w‖ → Real.log ‖w‖ ^ (2 * (4 ^ dm E + 1) + 3) ≤ -w.re →
      ‖YX (dm E) n ζ σ α w‖ ≤ ρ → ∀ {Λ : Set E}, MeasurableSet Λ → Bornology.IsBounded Λ →
        ∃ ℓ : ℂ → ℂ, IsLog (XiS E (fX (dm E) n ζ σ α w) Λ) ℓ ∧
          ‖ℓ 1 - HardSpheres.logXi 1 Λ (YX (dm E) n ζ σ α w)‖ ≤ C * volume.real Λ / Real.log ‖w‖ := by
  obtain ⟨C, N₀, hC, hlaw⟩ := all_gas_law (E := E) n hn hα hρ hρy
  refine ⟨C, max N₀ 3, hC, fun ζ σ w hw hX hY {Λ} hΛ hΛb => ?_⟩
  have h3 : 3 ≤ ‖w‖ := (le_max_right _ _).trans hw
  have hl : 0 < Real.log ‖w‖ := Real.log_pos (by linarith)
  have hwre : w.re < 0 := by
    have : 0 < Real.log ‖w‖ ^ (2 * (4 ^ dm E + 1) + 3) := by positivity
    linarith
  obtain ⟨e1, _, _⟩ := YX_eq (dm E) n ζ σ α (neg_mem_slitPlane hwre)
  rw [e1] at hY ⊢
  rw [fX_eq]
  exact hlaw w ((le_max_left _ _).trans hw) (by linarith) _ hY hΛ hΛb

/-- **Droplets of all sizes at small fugacity: zeros.** For every `δ ≤ 1/2` there are a number `κ > 0` and a set `𝓛` of
regions that contains all sufficiently large ones. Both depend on the norm and on `δ` only. For all `n ≥ d - 2` and
`α < 1` there is `R₀` with the following property for all `Λ ∈ 𝓛` and all `ζ, σ > 0`. For every solution `w₁` of
`Y(w₁) = -yc` with `|w₁| ≥ R₀` and `-Re w₁ ≥ (ln |w₁|)^(2M+3)`, the partition function of the droplets of all sizes
has, as a function of `w`, more than `κ |Λ|` zeros with `|w - w₁| < δ`. -/
theorem all_sizes_zeros {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) : ∃ κ : ℝ, 0 < κ ∧ ∃ 𝓛 ∈ vanHove E,
    ∀ (n : ℕ), dm E ≤ n + 2 → ∀ {α : ℝ}, α < 1 → ∃ R₀ : ℝ, ∀ Λ ∈ 𝓛, ∀ ζ σ : ℝ, 0 < ζ → 0 < σ → ∀ w₁ : ℂ, R₀ ≤ ‖w₁‖ →
      Real.log ‖w₁‖ ^ (2 * (4 ^ dm E + 1) + 3) ≤ -w₁.re → YX (dm E) n ζ σ α w₁ = -(yc E : ℂ) →
        ManyZeros (fun w => XiS E (fX (dm E) n ζ σ α w) Λ 1) (ball w₁ δ) (ball w₁ δ) (κ * volume.real Λ) := by
  obtain ⟨κ, hκ, 𝓛, h𝓛, hz0⟩ := all_zeros (E := E) hδ hδ1
  refine ⟨κ, hκ, 𝓛, h𝓛, fun n hn {α} hα => ?_⟩
  obtain ⟨R₀, hz1⟩ := hz0 n hn hα (bY (dm E) n α)
  refine ⟨max R₀ 3, fun Λ hΛ ζ σ hζ hσ w₁ hw₁ hX hY => ?_⟩
  have hz := hz1 Λ hΛ
  have h3 : 3 ≤ ‖w₁‖ := (le_max_right _ _).trans hw₁
  have hl : 1 ≤ Real.log ‖w₁‖ := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hX1 : 1 ≤ -w₁.re := (one_le_pow₀ hl).trans hX
  have hre : ∀ w ∈ ball w₁ δ, w.re < 0 := fun w hw => by
    have h1 : ‖w - w₁‖ < δ := by rw [← dist_eq_norm]; exact hw
    have h2 := (abs_lt.1 ((Complex.abs_re_le_norm (w - w₁)).trans_lt h1)).2
    rw [Complex.sub_re] at h2; linarith
  obtain ⟨_, e2, _⟩ := YX_eq (dm E) n ζ σ α (neg_mem_slitPlane (hre w₁ (mem_ball_self hδ)))
  obtain ⟨t, ht, htU, F, hF, hfF⟩ := hz (CYw (dm E) n ζ σ α (-1)) (CYw_ne_zero (dm E) n hζ σ α _) w₁
    ((le_max_left _ _).trans hw₁) hX (by rw [← e2]; exact hY)
  refine ⟨t, ht, htU, F, hF, fun w hw => ?_⟩
  obtain ⟨_, _, e3⟩ := YX_eq (dm E) n ζ σ α (neg_mem_slitPlane (hre w hw))
  rw [← hfF w hw]
  simp only [fX_eq, e3]

end Sheet

end Droplets
