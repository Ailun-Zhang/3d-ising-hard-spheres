import Mathlib

/-!
# Singular points of the metastable free energy accumulate at zero field

Notation of the paper and of this file:

* `w`: barrier, the energy of a critical droplet in units of `k_B T`. On the path
  `h = |h| e^(-i(π+ϑ))`, which leads from the stable states through the metastable ones (`ϑ = 0`)
  into the complex field, `w = w₀ |h|^(-(d-1)) e^(i(d-1)ϑ)` (`barrier`). `|w| → ∞` is `h → 0`.
* `Y(w) = i C w^s e^(-w) (1 + r(w))`: activity of the critical droplets (`activity`), `r → 0`.
* `D = -(2R_c)^d (F_meta - F_0)`: difference of the two values of the free energy at the same point
  of the complex plane, `F_meta = F(|h| e^(-i(π+ϑ)))`, `F_0 = F(|h| e^(i(π-ϑ)))` (`jump`).
* The free energy is a function on the Riemann surface of `log h`. As in `EquationOfState.lean` its
  argument is `ζ = log h`, and the sector `|arg h| < a` is the strip `|Im ζ| < a`.
* "Near the direction `arg w = π/2`, for large `|w|`" is the set `nearImag ε W`:
  `|arg w - π/2| < ε`, `|w| > W`.
* `Q s κ μ C T` is the rectangle
  `(s-μ) ln T ≤ Re w ≤ (s+κ) ln T + ln(2C)`, `|Im w - T| ≤ (ln T)²`.

Main results:

* `no_bounded_continuation`: if `D/Y → b₁ ≠ 0` where `|Y| ≤ |w|^(-κ)` (law of one droplet), then for
  `μ > m` and all large `T` the function `D` has no holomorphic continuation to `Q_T` that is bounded
  by `A |w|^m`. `no_bounded_continuation_right` is the same with less: the continuation has to agree
  with `D` on the right side of `Q_T` only.
* `no_bounded_continuation_droplets`: the same for the law of up to `k₀` droplets,
  `D = b₁ Y + ... + b_(k₀-1) Y^(k₀-1) + (b₀ + o(1)) Y^k₀`, with `μ > m/k₀`.
* `singular_or_large`, `singular_points_accumulate`: the same as a statement on singular points.
* `singular_points_in_field`: `F_meta` has singular points `h_n → 0`, `|arg h_n| → π + π/(2(d-1))`.
* `gap_exponent_le`: if `F` is holomorphic with a power bound in `|arg h| < π (Δ - 1/2)`, then
  `Δ ≤ 3/2 + 1/(2(d-1))`.
* `gap_exponent_optimal`: this bound cannot be improved without further assumptions. The ideal gas of
  critical droplets (`idealGas`), for which `D = Y`, satisfies all of them with equality.
* `idealGas_eq_sizeGas`: the ideal gas is the function (F2) of the paper, an integral over the sizes of the
  droplets; `sizeGas_attains`: this function attains the bound.

Idea of the proof (`contour_estimate`): the integral of `(D/Y) exp((w - c)²/(ln T)²)` over the
boundary of `Q_T` would vanish. The centre `c` is the middle of the right side. There the weight is
positive and `D/Y ≈ b₁`; the other three sides contribute less.

Not assumed because not needed: `s > 0`, `A > 0`, that `D` is holomorphic where `|Y| ≤ |w|^(-κ)`, that
the correction `r` of the activity is holomorphic (except in `no_bounded_continuation_droplets`), and,
in the corollary, `Δ ≥ 3/2` and `d ≥ 2` (any real `d > 1`).
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real Interval ComplexConjugate

namespace Accumulation

/-! ### Definitions -/

/-- Neighbourhood of the direction `arg w = π/2` at large `|w|`. -/
def nearImag (ε W : ℝ) : Set ℂ := {w | W < ‖w‖ ∧ |arg w - π / 2| < ε}

/-- The rectangle `Q_T`. -/
def Q (s κ μ C T : ℝ) : Set ℂ :=
  {w | (s - μ) * Real.log T ≤ w.re ∧ w.re ≤ (s + κ) * Real.log T + Real.log (2 * C) ∧
    |w.im - T| ≤ Real.log T ^ 2}

/-- The activity `Y(w) = i C w^s e^(-w) (1 + r(w))`. -/
noncomputable def activity (C s : ℝ) (r : ℂ → ℂ) (w : ℂ) : ℂ :=
  I * C * w ^ (s : ℂ) * cexp (-w) * (1 + r w)

/-! ### Geometry of `Q_T` -/

/-- On `Q_T` the ratio `w / T` tends to `i`, uniformly, as `T → ∞`. -/
lemma ratio_tendsto (s κ μ C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ w ∈ Q s κ μ C T, ‖w / (T : ℂ) - I‖ < η := by
  have h1 : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun T : ℝ => Real.log T ^ 2 / T) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have h3 : Tendsto (fun T : ℝ => |Real.log (2 * C)| / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h4 : Tendsto (fun T : ℝ => (|s - μ| + |s + κ|) * (Real.log T / T)
      + |Real.log (2 * C)| / T + Real.log T ^ 2 / T) atTop (𝓝 0) := by
    simpa using ((h1.const_mul (|s - μ| + |s + κ|)).add h3).add h2
  filter_upwards [h4.eventually (gt_mem_nhds hη), eventually_gt_atTop (1 : ℝ)] with T hT hT1 w hw
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hre : |w.re| ≤ (|s - μ| + |s + κ|) * Real.log T + |Real.log (2 * C)| := by
    have a1 : -(|s - μ| * Real.log T) ≤ (s - μ) * Real.log T := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le (s - μ)) hL
      linarith
    have a2 : (s + κ) * Real.log T ≤ |s + κ| * Real.log T :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hL
    have a3 : 0 ≤ |s - μ| * Real.log T := by positivity
    have a4 : 0 ≤ |s + κ| * Real.log T := by positivity
    have a5 := le_abs_self (Real.log (2 * C))
    have a6 := abs_nonneg (Real.log (2 * C))
    rw [abs_le]
    constructor <;> nlinarith
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
  have e : w / (T : ℂ) - I = (w - T * I) / (T : ℂ) := by field_simp
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le]
  have h5 : ‖w - T * I‖ ≤ |w.re| + |w.im - T| := by
    have h := Complex.norm_le_abs_re_add_abs_im (w - T * I)
    simpa using h
  calc ‖w - T * I‖ / T
      ≤ ((|s - μ| + |s + κ|) * Real.log T + |Real.log (2 * C)| + Real.log T ^ 2) / T := by
        refine div_le_div_of_nonneg_right ?_ hT0.le
        linarith
    _ = (|s - μ| + |s + κ|) * (Real.log T / T) + |Real.log (2 * C)| / T + Real.log T ^ 2 / T := by
        ring
    _ < η := hT

/-- A property that holds near `i` holds for `w / T`, for all `w ∈ Q_T` and all large `T`. -/
lemma eventually_ratio (s κ μ C : ℝ) {P : ℂ → Prop} (hP : ∀ᶠ u in 𝓝 I, P u) :
    ∀ᶠ T : ℝ in atTop, ∀ w ∈ Q s κ μ C T, P (w / (T : ℂ)) := by
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 hP
  filter_upwards [ratio_tendsto s κ μ C hη] with T hT w hw
  exact h (by rw [dist_eq_norm]; exact hT w hw)

/-- `Q_T` moves out to infinity in the direction `arg w = π/2`. -/
lemma Q_subset_nearImag (s κ μ C : ℝ) {ε : ℝ} (hε : 0 < ε) (W : ℝ) :
    ∀ᶠ T : ℝ in atTop, Q s κ μ C T ⊆ nearImag ε W := by
  have h1 : ∀ᶠ u : ℂ in 𝓝 I, |arg u - π / 2| < ε := by
    have hc : ContinuousAt (fun u : ℂ => |arg u - π / 2|) I :=
      ((Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff])).sub
        continuousAt_const).abs
    refine hc.eventually_lt continuousAt_const ?_
    simpa using hε
  have h2 : ∀ᶠ u : ℂ in 𝓝 I, 1 / 2 < ‖u‖ := by
    refine continuousAt_const.eventually_lt continuous_norm.continuousAt ?_
    simp only [Complex.norm_I]
    norm_num
  filter_upwards [eventually_ratio s κ μ C h1, eventually_ratio s κ μ C h2,
    eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (2 * W)] with T hT1 hT2 hT0 hTW w hw
  have hn : ‖w / (T : ℂ)‖ = ‖w‖ / T := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le]
  refine ⟨?_, ?_⟩
  · have h := hT2 w hw
    rw [hn, lt_div_iff₀ hT0] at h
    linarith
  · have h := hT1 w hw
    have e : w / (T : ℂ) = ((1 / T : ℝ) : ℂ) * w := by push_cast; ring
    rwa [e, Complex.arg_real_mul _ (by positivity)] at h

/-- `|Y| = C |w|^s e^(-Re w) |1 + r|`. -/
lemma norm_activity (C s : ℝ) (hC : 0 < C) (r : ℂ → ℂ) (w : ℂ) :
    ‖activity C s r w‖ = C * ‖w‖ ^ s * Real.exp (-w.re) * ‖1 + r w‖ := by
  simp only [activity, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hC.le,
    Complex.norm_cpow_real, Complex.norm_exp, Complex.neg_re]

/-! ### The contour integral -/

/-- **Contour estimate.** Let `g` be holomorphic in the rectangle `[xL, xR] × [T - L², T + L²]`, with
`|g - b| ≤ δ` on the right side, `|g| ≤ η` on the left side and `|g| ≤ M` on the horizontal sides.
Cauchy's theorem for `g(w) exp((w - xR - iT)²/L²)` gives an inequality between these numbers. The
weight is centred at the middle of the right side, where it is positive. -/
lemma contour_estimate {xL xR T L : ℝ} (hL : 1 ≤ L) (hx : xL ≤ xR) {g : ℂ → ℂ}
    (hc : ContinuousOn g (Icc xL xR ×ℂ Icc (T - L ^ 2) (T + L ^ 2)))
    (hd : DifferentiableOn ℂ g (Ioo xL xR ×ℂ Ioo (T - L ^ 2) (T + L ^ 2)))
    {b : ℂ} {δ η M : ℝ} (hδ : δ ≤ ‖b‖)
    (hright : ∀ y ∈ Icc (T - L ^ 2) (T + L ^ 2), ‖g (xR + y * I) - b‖ ≤ δ)
    (hleft : ∀ y ∈ Icc (T - L ^ 2) (T + L ^ 2), ‖g (xL + y * I)‖ ≤ η)
    (hbot : ∀ x ∈ Icc xL xR, ‖g (x + (T - L ^ 2 : ℝ) * I)‖ ≤ M)
    (htop : ∀ x ∈ Icc xL xR, ‖g (x + (T + L ^ 2 : ℝ) * I)‖ ≤ M) :
    (‖b‖ - δ) * (2 * L * Real.exp (-1)) ≤
      Real.exp (((xR - xL) / L) ^ 2) *
        (2 * L ^ 2 * η + 2 * (xR - xL) * M * Real.exp (-L ^ 2)) := by
  have hL0 : 0 < L := by linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hy : T - L ^ 2 ≤ T + L ^ 2 := by nlinarith [sq_nonneg L]
  -- the weight
  set X : ℂ → ℂ := fun w => cexp ((w - (xR + T * I)) ^ 2 / (L : ℂ) ^ 2) with hXdef
  have hXd : Differentiable ℂ X := by
    intro w
    simp only [hXdef]
    fun_prop
  have hXn : ∀ x y : ℝ,
      ‖X (x + y * I)‖ = Real.exp ((x - xR) ^ 2 / L ^ 2 - (y - T) ^ 2 / L ^ 2) := by
    intro x y
    simp only [hXdef, Complex.norm_exp]
    congr 1
    have h : (((x : ℂ) + y * I - (xR + T * I)) ^ 2 / (L : ℂ) ^ 2)
        = (((x - xR) ^ 2 / L ^ 2 - (y - T) ^ 2 / L ^ 2 : ℝ) : ℂ)
          + ((2 * (x - xR) * (y - T) / L ^ 2 : ℝ) : ℂ) * I := by
      push_cast
      have h2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
      field_simp
      ring_nf
      rw [h2]
      ring
    rw [h, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  set G : ℝ → ℝ := fun y => Real.exp (-((y - T) / L) ^ 2) with hG
  have hGc : Continuous G := by
    simp only [hG]
    fun_prop
  have hXR : ∀ y : ℝ, X (xR + y * I) = ((G y : ℝ) : ℂ) := by
    intro y
    simp only [hXdef, hG]
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have h2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    have : ((xR : ℂ) + y * I - (xR + T * I)) ^ 2 = (I : ℂ) ^ 2 * (y - T) ^ 2 := by ring
    rw [this, h2]
    ring
  -- Cauchy's theorem for `f = g X`
  set f : ℂ → ℂ := fun w => g w * X w with hf
  have hcau := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    ⟨xL, T - L ^ 2⟩ ⟨xR, T + L ^ 2⟩ (by
      simp only [uIcc_of_le hx, uIcc_of_le hy]
      exact hc.mul hXd.continuous.continuousOn) (by
      simp only [min_eq_left hx, max_eq_right hx, min_eq_left hy, max_eq_right hy]
      exact hd.mul hXd.differentiableOn)
  simp only at hcau
  set JR : ℂ := ∫ y : ℝ in (T - L ^ 2)..(T + L ^ 2), f (xR + y * I) with hJR
  set JL : ℂ := ∫ y : ℝ in (T - L ^ 2)..(T + L ^ 2), f (xL + y * I) with hJL
  set JB : ℂ := ∫ x : ℝ in xL..xR, f (x + (T - L ^ 2 : ℝ) * I) with hJB
  set JT : ℂ := ∫ x : ℝ in xL..xR, f (x + (T + L ^ 2 : ℝ) * I) with hJT
  have hsum : ‖JR‖ ≤ ‖JL‖ + ‖JB‖ + ‖JT‖ := by
    have h : I * JR = I * JL - JB + JT := by
      simp only [smul_eq_mul] at hcau
      linear_combination hcau
    calc ‖JR‖ = ‖I * JR‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ = ‖I * JL - JB + JT‖ := by rw [h]
      _ ≤ ‖I * JL‖ + ‖JB‖ + ‖JT‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = ‖JL‖ + ‖JB‖ + ‖JT‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  -- the right side: the weight is positive there
  have hGi : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b => hGc.intervalIntegrable a b
  have hGpos : 2 * L * Real.exp (-1) ≤ ∫ y in (T - L ^ 2)..(T + L ^ 2), G y := by
    calc 2 * L * Real.exp (-1) = ∫ _ in (T - L)..(T + L), Real.exp (-1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ y in (T - L)..(T + L), G y := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (intervalIntegrable_const) (hGi _ _) (fun y hy' => ?_)
          refine Real.exp_le_exp.2 ?_
          have h1 : ((y - T) / L) ^ 2 ≤ 1 := by
            rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hL0, div_le_one hL0, abs_le]
            constructor <;> linarith [hy'.1, hy'.2]
          linarith
      _ ≤ ∫ y in (T - L ^ 2)..(T + L ^ 2), G y :=
          intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
            (ae_of_all _ fun y => (Real.exp_pos _).le) (hGi _ _)
  have hR : (‖b‖ - δ) * (2 * L * Real.exp (-1)) ≤ ‖JR‖ := by
    have hvert : ContinuousOn (fun y : ℝ => f (xR + y * I)) (Icc (T - L ^ 2) (T + L ^ 2)) := by
      refine ContinuousOn.comp (hc.mul hXd.continuous.continuousOn) (by fun_prop) ?_
      intro y hy'
      have h1 : ((xR : ℂ) + y * I).re = xR := by simp
      have h2 : ((xR : ℂ) + y * I).im = y := by simp
      rw [Complex.mem_reProdIm, h1, h2]
      exact ⟨⟨hx, le_rfl⟩, hy'⟩
    have hfi : IntervalIntegrable (fun y : ℝ => f (xR + y * I)) volume
        (T - L ^ 2) (T + L ^ 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [uIcc_of_le hy]
    have hbi : IntervalIntegrable (fun y : ℝ => b * ((G y : ℝ) : ℂ)) volume
        (T - L ^ 2) (T + L ^ 2) := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul (Complex.continuous_ofReal.comp hGc)
    have h1 : JR - b * ((∫ y in (T - L ^ 2)..(T + L ^ 2), G y : ℝ) : ℂ)
        = ∫ y : ℝ in (T - L ^ 2)..(T + L ^ 2), (f (xR + y * I) - b * ((G y : ℝ) : ℂ)) := by
      rw [intervalIntegral.integral_sub hfi hbi, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal]
    have h2 : ‖JR - b * ((∫ y in (T - L ^ 2)..(T + L ^ 2), G y : ℝ) : ℂ)‖
        ≤ δ * ∫ y in (T - L ^ 2)..(T + L ^ 2), G y := by
      rw [h1, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hy (ae_of_all _ fun y hy' => ?_)
        ((hGi _ _).const_mul δ)
      have h3 : f (xR + y * I) - b * ((G y : ℝ) : ℂ) = (g (xR + y * I) - b) * ((G y : ℝ) : ℂ) := by
        simp only [hf]
        rw [hXR y]
        ring
      rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hright y (Ioc_subset_Icc_self hy')) (Real.exp_pos _).le
    have hGnn : 0 ≤ ∫ y in (T - L ^ 2)..(T + L ^ 2), G y :=
      le_trans (by positivity) hGpos
    have h4 : ‖b * ((∫ y in (T - L ^ 2)..(T + L ^ 2), G y : ℝ) : ℂ)‖
        = ‖b‖ * ∫ y in (T - L ^ 2)..(T + L ^ 2), G y := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hGnn]
    have h5 := norm_sub_norm_le (b * ((∫ y in (T - L ^ 2)..(T + L ^ 2), G y : ℝ) : ℂ)) JR
    rw [norm_sub_rev, h4] at h5
    calc (‖b‖ - δ) * (2 * L * Real.exp (-1))
        ≤ (‖b‖ - δ) * ∫ y in (T - L ^ 2)..(T + L ^ 2), G y :=
          mul_le_mul_of_nonneg_left hGpos (sub_nonneg.2 hδ)
      _ ≤ ‖JR‖ := by linarith
  -- the left side
  set q : ℝ := Real.exp (((xR - xL) / L) ^ 2) with hq
  have hη : 0 ≤ η := (norm_nonneg _).trans (hleft T ⟨by nlinarith, by nlinarith⟩)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbot xL ⟨le_rfl, hx⟩)
  have hLbound : ‖JL‖ ≤ η * q * (2 * L ^ 2) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := T - L ^ 2) (b := T + L ^ 2)
      (f := fun y : ℝ => f (xL + y * I)) (C := η * q) (fun y hy' => by
        rw [uIoc_of_le hy] at hy'
        simp only [hf]
        rw [norm_mul, hXn]
        refine mul_le_mul (hleft y (Ioc_subset_Icc_self hy')) ?_ (Real.exp_pos _).le hη
        refine Real.exp_le_exp.2 ?_
        have h1 : (xL - xR) ^ 2 / L ^ 2 = ((xR - xL) / L) ^ 2 := by rw [div_pow]; ring
        rw [h1]
        have : 0 ≤ (y - T) ^ 2 / L ^ 2 := by positivity
        linarith)
    have h1 : |T + L ^ 2 - (T - L ^ 2)| = 2 * L ^ 2 := by
      rw [abs_of_nonneg (by nlinarith [sq_nonneg L])]; ring
    rwa [h1] at h
  -- the horizontal sides
  have hhor : ∀ y : ℝ, (y - T) ^ 2 = (L ^ 2) ^ 2 →
      (∀ x ∈ Icc xL xR, ‖g (x + y * I)‖ ≤ M) →
      ‖∫ x : ℝ in xL..xR, f (x + y * I)‖ ≤ M * (q * Real.exp (-L ^ 2)) * (xR - xL) := by
    intro y hyT hgM
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := xL) (b := xR)
      (f := fun x : ℝ => f (x + y * I)) (C := M * (q * Real.exp (-L ^ 2))) (fun x hx' => by
        rw [uIoc_of_le hx] at hx'
        simp only [hf]
        rw [norm_mul, hXn]
        refine mul_le_mul (hgM x (Ioc_subset_Icc_self hx')) ?_ (Real.exp_pos _).le hM
        rw [hq, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : (y - T) ^ 2 / L ^ 2 = L ^ 2 := by rw [hyT]; field_simp
        have h2 : (x - xR) ^ 2 / L ^ 2 ≤ ((xR - xL) / L) ^ 2 := by
          rw [div_pow]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [hx'.1, hx'.2]
        linarith)
    rwa [abs_of_nonneg (sub_nonneg.2 hx)] at h
  have hB := hhor (T - L ^ 2) (by ring) hbot
  have hT := hhor (T + L ^ 2) (by ring) htop
  calc (‖b‖ - δ) * (2 * L * Real.exp (-1)) ≤ ‖JR‖ := hR
    _ ≤ ‖JL‖ + ‖JB‖ + ‖JT‖ := hsum
    _ ≤ η * q * (2 * L ^ 2) + M * (q * Real.exp (-L ^ 2)) * (xR - xL)
          + M * (q * Real.exp (-L ^ 2)) * (xR - xL) := add_le_add (add_le_add hLbound hB) hT
    _ = q * (2 * L ^ 2 * η + 2 * (xR - xL) * M * Real.exp (-L ^ 2)) := by ring

/-! ### The theorem -/

/-- The remainder of the contour estimate tends to zero. -/
lemma remainder_tendsto {ν : ℝ} (hν : 0 < ν) (p c₁ c₂ c₃ : ℝ) :
    Tendsto (fun L : ℝ => c₃ * (c₁ * (L ^ 2 * Real.exp (-ν * L)) +
      c₂ * (L * Real.exp (p * L - L ^ 2)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => L ^ 2 * Real.exp (-ν * L)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 ν hν
    refine h.congr fun L => ?_
    norm_num
  have h2 : Tendsto (fun L : ℝ => L * Real.exp (p * L - L ^ 2)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      positivity
    · filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (p + 1)] with L hL hLp
      rw [Real.rpow_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hL
      nlinarith
  simpa using ((h1.const_mul c₁).add (h2.const_mul c₂)).const_mul c₃

/-- **No holomorphic quotient.** For large `T` no function `g`, holomorphic in `Q_T`, is close to
`b ≠ 0` on the right side, `O(T^(-ν))` on the left side and `O(T^N)` everywhere in `Q_T`. -/
lemma no_holomorphic_quotient {s κ μ C P ν N : ℝ} {b : ℂ} (hκμ : 0 < κ + μ) (hb : b ≠ 0)
    (hν : 0 < ν) (hP : 0 ≤ P) :
    ∀ᶠ T : ℝ in atTop, ¬ ∃ g : ℂ → ℂ,
      ContinuousOn g (Q s κ μ C T) ∧ DifferentiableOn ℂ g (interior (Q s κ μ C T)) ∧
      (∀ w ∈ Q s κ μ C T, w.re = (s + κ) * Real.log T + Real.log (2 * C) → ‖g w - b‖ ≤ ‖b‖ / 2) ∧
      (∀ w ∈ Q s κ μ C T, w.re = (s - μ) * Real.log T → ‖g w‖ ≤ P * Real.exp (-ν * Real.log T)) ∧
      (∀ w ∈ Q s κ μ C T, ‖g w‖ ≤ P * Real.exp (N * Real.log T)) := by
  have hβ : 0 < ‖b‖ := norm_pos_iff.2 hb
  set q : ℝ := κ + μ + |Real.log (2 * C)| with hq
  have hq0 : 0 < q := by have := abs_nonneg (Real.log (2 * C)); linarith
  have hsmall := (remainder_tendsto hν N (2 * P) (2 * q * P)
    (Real.exp (q ^ 2))).comp Real.tendsto_log_atTop
  filter_upwards [hsmall.eventually (gt_mem_nhds (show 0 < ‖b‖ * Real.exp (-1) by positivity)),
    eventually_ge_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (|Real.log (2 * C)| / (κ + μ)))]
    with T hrem hTe hLbig
  rintro ⟨g, hgc, hgd, hgR, hgL, hgM⟩
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hTe
  have hL1 : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hTe
  set L : ℝ := Real.log T with hLdef
  have hL0 : 0 < L := by linarith
  set xL : ℝ := (s - μ) * L with hxL
  set xR : ℝ := (s + κ) * L + Real.log (2 * C) with hxR
  have hx : xL ≤ xR := by
    have h1 : |Real.log (2 * C)| ≤ L * (κ + μ) := (div_le_iff₀ hκμ).1 hLbig
    have h2 := neg_abs_le (Real.log (2 * C))
    simp only [hxL, hxR]
    nlinarith
  have hwidth : xR - xL ≤ q * L := by
    have h1 := le_abs_self (Real.log (2 * C))
    have h2 : |Real.log (2 * C)| ≤ |Real.log (2 * C)| * L :=
      le_mul_of_one_le_right (abs_nonneg _) hL1
    simp only [hxL, hxR, hq]
    nlinarith
  -- `Q_T` as a product of intervals
  have hQeq : Q s κ μ C T = Icc xL xR ×ℂ Icc (T - L ^ 2) (T + L ^ 2) := by
    ext w
    simp only [Q, mem_ofPred_eq, Complex.mem_reProdIm, mem_Icc, abs_le, ← hLdef]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, h2, by linarith, by linarith⟩
  have hQint : interior (Q s κ μ C T) = Ioo xL xR ×ℂ Ioo (T - L ^ 2) (T + L ^ 2) := by
    rw [hQeq, interior_reProdIm, interior_Icc, interior_Icc]
  have hre : ∀ x y : ℝ, ((x : ℂ) + y * I).re = x := fun x y => by simp
  have hmem : ∀ x y : ℝ, x ∈ Icc xL xR → y ∈ Icc (T - L ^ 2) (T + L ^ 2) →
      (x : ℂ) + y * I ∈ Q s κ μ C T := by
    intro x y hx' hy'
    have h2 : ((x : ℂ) + y * I).im = y := by simp
    rw [hQeq, Complex.mem_reProdIm, hre, h2]
    exact ⟨hx', hy'⟩
  have hLsq : 0 ≤ L ^ 2 := sq_nonneg L
  -- the contour estimate
  have hkey := contour_estimate (T := T) hL1 hx (g := g) (b := b)
    (δ := ‖b‖ / 2) (η := P * Real.exp (-ν * L)) (M := P * Real.exp (N * L))
    (by rwa [hQeq] at hgc) (by rwa [hQint] at hgd) (by linarith)
    (fun y hy => hgR _ (hmem xR y ⟨hx, le_rfl⟩ hy) (hre xR y))
    (fun y hy => hgL _ (hmem xL y ⟨le_rfl, hx⟩ hy) (hre xL y))
    (fun x hx' => hgM _ (hmem x (T - L ^ 2) hx' ⟨le_rfl, by linarith⟩))
    (fun x hx' => hgM _ (hmem x (T + L ^ 2) hx' ⟨by linarith, le_rfl⟩))
  -- the two sides of the estimate contradict each other for large `T`
  have h1 : Real.exp (((xR - xL) / L) ^ 2) ≤ Real.exp (q ^ 2) := by
    refine Real.exp_le_exp.2 (pow_le_pow_left₀ (div_nonneg (sub_nonneg.2 hx) hL0.le) ?_ 2)
    rwa [div_le_iff₀ hL0]
  have h2 : 2 * L ^ 2 * (P * Real.exp (-ν * L)) +
      2 * (xR - xL) * (P * Real.exp (N * L)) * Real.exp (-L ^ 2)
      ≤ 2 * P * (L ^ 2 * Real.exp (-ν * L)) + 2 * q * P * (L * Real.exp (N * L - L ^ 2)) := by
    have e : Real.exp (N * L - L ^ 2) = Real.exp (N * L) * Real.exp (-L ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : 0 ≤ 2 * P * (Real.exp (N * L) * Real.exp (-L ^ 2)) := by positivity
    have h4 := mul_le_mul_of_nonneg_right hwidth h3
    rw [e]
    linarith
  have h5 : 0 ≤ 2 * L ^ 2 * (P * Real.exp (-ν * L)) +
      2 * (xR - xL) * (P * Real.exp (N * L)) * Real.exp (-L ^ 2) := by
    have := sub_nonneg.2 hx
    positivity
  have h6 : ‖b‖ * Real.exp (-1) ≤ (‖b‖ - ‖b‖ / 2) * (2 * L * Real.exp (-1)) := by
    have h7 : 0 ≤ ‖b‖ * Real.exp (-1) := by positivity
    have h8 := mul_le_mul_of_nonneg_left hL1 h7
    linarith
  have h9 := hkey.trans (mul_le_mul h1 h2 h5 (Real.exp_pos _).le)
  have h10 : Real.exp (q ^ 2) * (2 * P * (L ^ 2 * Real.exp (-ν * L)) +
      2 * q * P * (L * Real.exp (N * L - L ^ 2))) < ‖b‖ * Real.exp (-1) := hrem
  linarith

/-- **The activity in `Q_T`**, for large `T`: `Y` is holomorphic if `r` is, `|Y| ≥ (C/4) T^s e^(-Re w)`,
the right side of `Q_T` lies in the region `|Y| ≤ |w|^(-κ)`, and `|w|^m ≤ 2 T^m`. -/
lemma activity_in_window {s κ C ε W : ℝ} (μ m : ℝ) {r : ℂ → ℂ} (hC : 0 < C) (hε : 0 < ε)
    (hr0 : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ → ‖r w‖ < δ) :
    ∀ᶠ T : ℝ in atTop, Q s κ μ C T ⊆ nearImag ε W ∧
      (DifferentiableOn ℂ r (nearImag ε W) → DifferentiableOn ℂ (activity C s r) (Q s κ μ C T)) ∧
      (∀ w ∈ Q s κ μ C T,
        C / 4 * Real.exp (s * Real.log T - w.re) ≤ ‖activity C s r w‖) ∧
      (∀ w ∈ Q s κ μ C T, w.re = (s + κ) * Real.log T + Real.log (2 * C) →
        ‖activity C s r w‖ ≤ ‖w‖ ^ (-κ)) ∧
      (∀ w ∈ Q s κ μ C T, ‖w‖ ^ m ≤ 2 * Real.exp (m * Real.log T)) := by
  obtain ⟨W₁, hW₁⟩ := hr0 (1 / 4) (by norm_num)
  have hpow : ∀ p a b : ℝ, a < 1 → 1 < b → ∀ᶠ u : ℂ in 𝓝 I, a < ‖u‖ ^ p ∧ ‖u‖ ^ p < b := by
    intro p a b ha hb'
    have hc : ContinuousAt (fun u : ℂ => ‖u‖ ^ p) I :=
      continuous_norm.continuousAt.rpow_const (Or.inl (by simp))
    have h1 : (fun u : ℂ => ‖u‖ ^ p) I = 1 := by simp
    exact (hc.eventually (lt_mem_nhds (by rw [h1]; exact ha))).and
      (hc.eventually (gt_mem_nhds (by rw [h1]; exact hb')))
  have him : ∀ᶠ u : ℂ in 𝓝 I, 0 < u.im :=
    continuousAt_const.eventually_lt Complex.continuous_im.continuousAt (by simp)
  filter_upwards [Q_subset_nearImag s κ μ C hε W, Q_subset_nearImag s κ μ C hε W₁,
    eventually_ratio s κ μ C him,
    eventually_ratio s κ μ C (hpow s (1 / 2) 2 (by norm_num) (by norm_num)),
    eventually_ratio s κ μ C (hpow (s + κ) (1 / 2) (3 / 2) (by norm_num) (by norm_num)),
    eventually_ratio s κ μ C (hpow m (1 / 2) 2 (by norm_num) (by norm_num)),
    eventually_gt_atTop (0 : ℝ)] with T hQ hQ1 himT hsT hsκT hmT hT0
  set L : ℝ := Real.log T with hLdef
  have hnorm : ∀ w : ℂ, ‖w / (T : ℂ)‖ = ‖w‖ / T := fun w => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le]
  have hratio : ∀ (p : ℝ) (w : ℂ), ‖w‖ ^ p = ‖w / (T : ℂ)‖ ^ p * Real.exp (p * L) := by
    intro p w
    rw [hnorm, Real.div_rpow (norm_nonneg _) hT0.le, Real.rpow_def_of_pos hT0, ← hLdef, mul_comm L p]
    field_simp
  have himpos : ∀ w ∈ Q s κ μ C T, 0 < w.im := by
    intro w hw
    have h := himT w hw
    have e : (w / (T : ℂ)).im = w.im / T := Complex.div_ofReal_im w T
    rw [e] at h
    exact (div_pos_iff_of_pos_right hT0).1 h
  have h1r : ∀ w ∈ Q s κ μ C T, 3 / 4 ≤ ‖1 + r w‖ ∧ ‖1 + r w‖ ≤ 5 / 4 := by
    intro w hw
    have h1 := hW₁ w (hQ hw) (hQ1 hw).1
    have h2 : ‖(1 : ℂ)‖ - ‖r w‖ ≤ ‖1 + r w‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-(r w))
      rwa [norm_neg, sub_neg_eq_add] at h
    have h3 : ‖1 + r w‖ ≤ ‖(1 : ℂ)‖ + ‖r w‖ := norm_add_le _ _
    rw [norm_one] at h2 h3
    constructor <;> linarith
  refine ⟨hQ, ?_, ?_, ?_, ?_⟩
  · intro hr w hw
    have hslit : w ∈ slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      exact Or.inr (himpos w hw).ne'
    have h1 : DifferentiableWithinAt ℂ (fun w : ℂ => w ^ (s : ℂ)) (Q s κ μ C T) w :=
      (differentiableAt_id.cpow_const hslit).differentiableWithinAt
    have h2 : DifferentiableWithinAt ℂ (fun w : ℂ => cexp (-w)) (Q s κ μ C T) w := by
      fun_prop
    exact ((h1.const_mul (I * C)).mul h2).mul ((hr.mono hQ w hw).const_add 1)
  · intro w hw
    rw [norm_activity C s hC, hratio s w, sub_eq_add_neg, Real.exp_add]
    have h1 := (hsT w hw).1
    have h2 := (h1r w hw).1
    have h3 : (1 / 2) * (3 / 4) ≤ ‖w / (T : ℂ)‖ ^ s * ‖1 + r w‖ :=
      mul_le_mul h1.le h2 (by norm_num) (by positivity)
    have h4 : 0 < C * Real.exp (s * L) * Real.exp (-w.re) := by positivity
    calc C / 4 * (Real.exp (s * L) * Real.exp (-w.re))
        = (C * Real.exp (s * L) * Real.exp (-w.re)) * (1 / 4) := by ring
      _ ≤ (C * Real.exp (s * L) * Real.exp (-w.re)) * (‖w / (T : ℂ)‖ ^ s * ‖1 + r w‖) :=
          mul_le_mul_of_nonneg_left (by linarith) h4.le
      _ = _ := by ring
  · intro w hw hwre
    have hwpos : 0 < ‖w‖ := by
      rw [norm_pos_iff]
      intro h0
      have h := himpos w hw
      rw [h0] at h
      simp at h
    rw [Real.rpow_neg hwpos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hwpos _),
      norm_activity C s hC, hwre]
    have e1 : C * ‖w‖ ^ s * Real.exp (-((s + κ) * L + Real.log (2 * C))) * ‖1 + r w‖ * ‖w‖ ^ κ
        = C * ‖w‖ ^ (s + κ) * Real.exp (-((s + κ) * L + Real.log (2 * C))) * ‖1 + r w‖ := by
      rw [Real.rpow_add hwpos]; ring
    have e2 : Real.exp (-((s + κ) * L + Real.log (2 * C)))
        = (Real.exp ((s + κ) * L))⁻¹ * (2 * C)⁻¹ := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity)]
    rw [e1, hratio (s + κ) w, e2]
    have h1 := (hsκT w hw).2
    have h2 := (h1r w hw).2
    have h3 : ‖w / (T : ℂ)‖ ^ (s + κ) * ‖1 + r w‖ ≤ (3 / 2) * (5 / 4) :=
      mul_le_mul h1.le h2 (norm_nonneg _) (by norm_num)
    have e3 : C * (‖w / (T : ℂ)‖ ^ (s + κ) * Real.exp ((s + κ) * L)) *
        ((Real.exp ((s + κ) * L))⁻¹ * (2 * C)⁻¹) * ‖1 + r w‖
        = (‖w / (T : ℂ)‖ ^ (s + κ) * ‖1 + r w‖) / 2 := by
      field_simp
    rw [e3]
    linarith
  · intro w hw
    rw [hratio m w]
    exact mul_le_mul_of_nonneg_right (hmT w hw).2.le (Real.exp_pos _).le

/-- **Theorem for `k₀` droplets, strong form.** Let `Y(w) = i C w^s e^(-w) (1 + r(w))`, `r → 0`, and let

  `D = b₁(w) Y + ... + b_(k₀-1)(w) Y^(k₀-1) + (b₀ + o(1)) Y^k₀`,   `b₀ ≠ 0`,

uniformly where `|Y| ≤ |w|^(-κ)`, with coefficients `b_k(w)` that are holomorphic and bounded near the
direction `arg w = π/2`. Then for `μ > m/k₀` and all large `T` there is no function `E`, continuous on
`Q_T` and holomorphic inside, that agrees with `D` on the right side of `Q_T` and satisfies
`|E| ≤ A |w|^m` on `Q_T`. -/
theorem no_bounded_continuation_droplets
    {s κ C m A μ ε W β : ℝ} {k₀ : ℕ} {b : ℕ → ℂ → ℂ} {b₀ : ℂ} {r D : ℂ → ℂ}
    (hk₀ : 1 ≤ k₀) (hκ : 0 < κ) (hC : 0 < C) (hm : 0 ≤ m) (hμ : m / k₀ < μ) (hb₀ : b₀ ≠ 0)
    (hε : 0 < ε)
    (hr : DifferentiableOn ℂ r (nearImag ε W))
    (hr0 : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ → ‖r w‖ < δ)
    (hb : ∀ k ∈ Finset.Ico 1 k₀, DifferentiableOn ℂ (b k) (nearImag ε W))
    (hbβ : ∀ k ∈ Finset.Ico 1 k₀, ∀ w ∈ nearImag ε W, ‖b k w‖ ≤ β)
    (hD : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ →
      ‖activity C s r w‖ ≤ ‖w‖ ^ (-κ) →
      ‖(D w - ∑ k ∈ Finset.Ico 1 k₀, b k w * activity C s r w ^ k) / activity C s r w ^ k₀ - b₀‖
        < δ) :
    ∀ᶠ T : ℝ in atTop, ¬ ∃ E : ℂ → ℂ,
      ContinuousOn E (Q s κ μ C T) ∧ DifferentiableOn ℂ E (interior (Q s κ μ C T)) ∧
      (∀ w ∈ Q s κ μ C T, w.re = (s + κ) * Real.log T + Real.log (2 * C) →
        ‖activity C s r w‖ ≤ ‖w‖ ^ (-κ) → E w = D w) ∧
      (∀ w ∈ Q s κ μ C T, ‖E w‖ ≤ A * ‖w‖ ^ m) := by
  have hk₀' : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
  have hμ0 : 0 < μ := (div_nonneg hm hk₀'.le).trans_lt hμ
  have hμk : 0 < μ * k₀ - m := by
    have := (div_lt_iff₀ hk₀').1 hμ
    linarith
  set ν : ℝ := min μ (μ * k₀ - m) with hν
  have hν0 : 0 < ν := lt_min hμ0 hμk
  set B : ℝ := 2 * |A| + k₀ * |β| with hB
  have hB0 : 0 ≤ B := by positivity
  set a : ℝ := max 8 (4 / C) with ha
  have ha1 : 1 ≤ a := le_trans (by norm_num) (le_max_left _ _)
  obtain ⟨W₂, hW₂⟩ := hD (‖b₀‖ / 2) (by have := norm_pos_iff.2 hb₀; positivity)
  filter_upwards [no_holomorphic_quotient (s := s) (κ := κ) (μ := μ) (C := C) (P := B * a ^ k₀)
      (N := m + κ * k₀) (by linarith) hb₀ hν0 (by positivity),
    activity_in_window (s := s) (κ := κ) μ m hC hε hr0, Q_subset_nearImag s κ μ C hε W₂,
    eventually_ge_atTop (1 : ℝ)] with T hT hwin hQ2 hT1
  obtain ⟨hQ, hYd', hYlow, hYright, hwm⟩ := hwin
  have hYd := hYd' hr
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  rintro ⟨E, hEc, hEd, hED, hEb⟩
  set L : ℝ := Real.log T with hLdef
  set Y : ℂ → ℂ := activity C s r with hY
  have hYpos : ∀ w ∈ Q s κ μ C T, 0 < ‖Y w‖ := fun w hw =>
    lt_of_lt_of_le (by positivity) (hYlow w hw)
  have hY0 : ∀ w ∈ Q s κ μ C T, Y w ≠ 0 := fun w hw => norm_pos_iff.1 (hYpos w hw)
  -- the sum over fewer than `k₀` droplets is holomorphic
  have hSd : DifferentiableOn ℂ (fun w => ∑ k ∈ Finset.Ico 1 k₀, b k w * Y w ^ k)
      (Q s κ μ C T) := by
    refine DifferentiableOn.fun_sum fun k hk => ?_
    exact ((hb k hk).mono hQ).mul (hYd.pow k)
  -- general bound of the quotient in terms of a bound `τ` of `1/|Y|`
  have hquot : ∀ w ∈ Q s κ μ C T, ∀ τ : ℝ, ‖Y w‖⁻¹ ≤ τ →
      ‖(E w - ∑ k ∈ Finset.Ico 1 k₀, b k w * Y w ^ k) / Y w ^ k₀‖ ≤
        2 * |A| * Real.exp (m * L) * τ ^ k₀ + ∑ k ∈ Finset.Ico 1 k₀, |β| * τ ^ (k₀ - k) := by
    intro w hw τ hτ
    have hYw := hYpos w hw
    have hτ0 : 0 ≤ τ := (inv_nonneg.2 hYw.le).trans hτ
    have h1 : ‖E w‖ ≤ 2 * |A| * Real.exp (m * L) := by
      calc ‖E w‖ ≤ A * ‖w‖ ^ m := hEb w hw
        _ ≤ |A| * ‖w‖ ^ m := mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
        _ ≤ |A| * (2 * Real.exp (m * L)) := mul_le_mul_of_nonneg_left (hwm w hw) (abs_nonneg _)
        _ = 2 * |A| * Real.exp (m * L) := by ring
    have h2 : ‖∑ k ∈ Finset.Ico 1 k₀, b k w * Y w ^ k / Y w ^ k₀‖ ≤
        ∑ k ∈ Finset.Ico 1 k₀, |β| * τ ^ (k₀ - k) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk2 : k ≤ k₀ := (Finset.mem_Ico.1 hk).2.le
      have e : b k w * Y w ^ k / Y w ^ k₀ = b k w * (Y w)⁻¹ ^ (k₀ - k) := by
        rw [inv_pow, ← pow_sub_mul_pow (Y w) hk2]
        have h3 : Y w ^ k ≠ 0 := pow_ne_zero _ (hY0 w hw)
        have h4 : Y w ^ (k₀ - k) ≠ 0 := pow_ne_zero _ (hY0 w hw)
        field_simp
      rw [e, norm_mul, norm_pow, norm_inv]
      exact mul_le_mul ((hbβ k hk w (hQ hw)).trans (le_abs_self β))
        (pow_le_pow_left₀ (inv_nonneg.2 hYw.le) hτ _) (by positivity) (abs_nonneg _)
    have h3 : ‖E w / Y w ^ k₀‖ ≤ 2 * |A| * Real.exp (m * L) * τ ^ k₀ := by
      rw [div_eq_mul_inv, norm_mul, norm_inv, norm_pow, ← inv_pow]
      exact mul_le_mul h1 (pow_le_pow_left₀ (inv_nonneg.2 hYw.le) hτ _) (by positivity)
        (by positivity)
    rw [sub_div, Finset.sum_div]
    exact (norm_sub_le _ _).trans (add_le_add h3 h2)
  have hinv : ∀ w ∈ Q s κ μ C T, ‖Y w‖⁻¹ ≤ 4 / C * Real.exp (w.re - s * L) := by
    intro w hw
    have h1 := inv_anti₀ (by positivity) (hYlow w hw)
    refine h1.trans (le_of_eq ?_)
    rw [mul_inv, ← Real.exp_neg, inv_div, neg_sub]
  have hcard : ∀ x : ℝ, 0 ≤ x → ∑ _k ∈ Finset.Ico 1 k₀, x ≤ k₀ * x := by
    intro x hx
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hx
    exact_mod_cast Nat.sub_le k₀ 1
  refine hT ⟨fun w => (E w - ∑ k ∈ Finset.Ico 1 k₀, b k w * Y w ^ k) / Y w ^ k₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hEc.sub hSd.continuousOn).div (hYd.continuousOn.pow k₀)
      fun w hw => pow_ne_zero _ (hY0 w hw)
  · exact (hEd.sub (hSd.mono interior_subset)).div ((hYd.mono interior_subset).pow k₀)
      fun w hw => pow_ne_zero _ (hY0 w (interior_subset hw))
  · intro w hw hwre
    have hlaw := hYright w hw hwre
    show ‖(E w - ∑ k ∈ Finset.Ico 1 k₀, b k w * Y w ^ k) / Y w ^ k₀ - b₀‖ ≤ ‖b₀‖ / 2
    rw [hED w hw hwre hlaw]
    exact (hW₂ w (hQ hw) (hQ2 hw).1 hlaw).le
  · -- the left side
    intro w hw hwre
    have h1 : ‖Y w‖⁻¹ ≤ a * Real.exp (-μ * L) := by
      refine (hinv w hw).trans ?_
      rw [hwre, show (s - μ) * L - s * L = -μ * L by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    refine (hquot w hw _ h1).trans ?_
    have hpowτ : ∀ j : ℕ, j ≤ k₀ → (a * Real.exp (-μ * L)) ^ j ≤
        a ^ k₀ * Real.exp (-(μ * j) * L) := by
      intro j hj
      rw [mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul (pow_le_pow_right₀ ha1 hj) (le_of_eq ?_) (Real.exp_pos _).le (by positivity)
      congr 1; ring
    have h2 : 2 * |A| * Real.exp (m * L) * (a * Real.exp (-μ * L)) ^ k₀ ≤
        2 * |A| * (a ^ k₀ * Real.exp (-ν * L)) := by
      have h3 := hpowτ k₀ le_rfl
      calc 2 * |A| * Real.exp (m * L) * (a * Real.exp (-μ * L)) ^ k₀
          ≤ 2 * |A| * Real.exp (m * L) * (a ^ k₀ * Real.exp (-(μ * k₀) * L)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * |A| * (a ^ k₀ * Real.exp (-(μ * k₀ - m) * L)) := by
            have e : Real.exp (-(μ * k₀ - m) * L)
                = Real.exp (m * L) * Real.exp (-(μ * k₀) * L) := by
              rw [← Real.exp_add]; ring_nf
            rw [e]; ring
        _ ≤ 2 * |A| * (a ^ k₀ * Real.exp (-ν * L)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
              (by positivity)) (by positivity)
            exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hL0
    have h4 : ∑ k ∈ Finset.Ico 1 k₀, |β| * (a * Real.exp (-μ * L)) ^ (k₀ - k) ≤
        k₀ * (|β| * (a ^ k₀ * Real.exp (-ν * L))) := by
      refine (Finset.sum_le_sum fun k hk => ?_).trans (hcard _ (by positivity))
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (hpowτ (k₀ - k) (Nat.sub_le _ _)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) hL0
      have h5 : (1 : ℝ) ≤ ((k₀ - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₀ - k)
      calc ν ≤ μ := min_le_left _ _
        _ = μ * 1 := (mul_one μ).symm
        _ ≤ μ * ((k₀ - k : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h5 hμ0.le
    calc _ ≤ 2 * |A| * (a ^ k₀ * Real.exp (-ν * L)) +
          k₀ * (|β| * (a ^ k₀ * Real.exp (-ν * L))) := add_le_add h2 h4
      _ = B * a ^ k₀ * Real.exp (-ν * L) := by rw [hB]; ring
  · -- the whole rectangle
    intro w hw
    have h1 : ‖Y w‖⁻¹ ≤ a * Real.exp (κ * L) := by
      refine (hinv w hw).trans ?_
      have h2 : w.re - s * L ≤ κ * L + Real.log (2 * C) := by
        have := hw.2.1
        rw [← hLdef] at this
        linarith
      calc 4 / C * Real.exp (w.re - s * L) ≤ 4 / C * Real.exp (κ * L + Real.log (2 * C)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)
        _ = 8 * Real.exp (κ * L) := by
            rw [Real.exp_add, Real.exp_log (by positivity)]
            field_simp
            ring
        _ ≤ a * Real.exp (κ * L) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    refine (hquot w hw _ h1).trans ?_
    have hpowτ : ∀ j : ℕ, j ≤ k₀ → (a * Real.exp (κ * L)) ^ j ≤
        a ^ k₀ * Real.exp (κ * k₀ * L) := by
      intro j hj
      rw [mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul (pow_le_pow_right₀ ha1 hj) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (by positivity)
      have h3 : (j : ℝ) ≤ k₀ := by exact_mod_cast hj
      calc (j : ℝ) * (κ * L) ≤ k₀ * (κ * L) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = κ * k₀ * L := by ring
    have h2 : 2 * |A| * Real.exp (m * L) * (a * Real.exp (κ * L)) ^ k₀ ≤
        2 * |A| * (a ^ k₀ * Real.exp ((m + κ * k₀) * L)) := by
      calc 2 * |A| * Real.exp (m * L) * (a * Real.exp (κ * L)) ^ k₀
          ≤ 2 * |A| * Real.exp (m * L) * (a ^ k₀ * Real.exp (κ * k₀ * L)) :=
            mul_le_mul_of_nonneg_left (hpowτ k₀ le_rfl) (by positivity)
        _ = 2 * |A| * (a ^ k₀ * Real.exp ((m + κ * k₀) * L)) := by
            have e : Real.exp ((m + κ * k₀) * L) = Real.exp (m * L) * Real.exp (κ * k₀ * L) := by
              rw [← Real.exp_add]; ring_nf
            rw [e]; ring
    have h4 : ∑ k ∈ Finset.Ico 1 k₀, |β| * (a * Real.exp (κ * L)) ^ (k₀ - k) ≤
        k₀ * (|β| * (a ^ k₀ * Real.exp ((m + κ * k₀) * L))) := by
      refine (Finset.sum_le_sum fun k _ => ?_).trans (hcard _ (by positivity))
      refine mul_le_mul_of_nonneg_left ((hpowτ (k₀ - k) (Nat.sub_le _ _)).trans ?_) (abs_nonneg _)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have := mul_nonneg hm hL0
      linarith
    calc _ ≤ 2 * |A| * (a ^ k₀ * Real.exp ((m + κ * k₀) * L)) +
          k₀ * (|β| * (a ^ k₀ * Real.exp ((m + κ * k₀) * L))) := add_le_add h2 h4
      _ = B * a ^ k₀ * Real.exp ((m + κ * k₀) * L) := by rw [hB]; ring

/-- **Theorem, strong form.** As `no_bounded_continuation` below, but the function `E` is only required
to agree with `D` on the right side of `Q_T`, to be continuous on `Q_T` and holomorphic inside.

The correction `r` need not be holomorphic, not even continuous. Let `Y₀ = i C w^s e^(-w)`, and let `D'` be
`D` where `|Y| ≤ |w|^(-κ)` and `b₁ Y₀` elsewhere. Then `D'/Y₀ → b₁`, because `D/Y₀ = (D/Y) (1 + r)`, and
`D' = D` on the right side of `Q_T`. So the case `k₀ = 1`, `r = 0` of `no_bounded_continuation_droplets`
applies to `D'`. -/
theorem no_bounded_continuation_right
    {s κ C m A μ ε W : ℝ} {b₁ : ℂ} {r D : ℂ → ℂ}
    (hκ : 0 < κ) (hC : 0 < C) (hm : 0 ≤ m) (hμ : m < μ) (hb : b₁ ≠ 0) (hε : 0 < ε)
    (hr0 : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ → ‖r w‖ < δ)
    (hD : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ →
      ‖activity C s r w‖ ≤ ‖w‖ ^ (-κ) → ‖D w / activity C s r w - b₁‖ < δ) :
    ∀ᶠ T : ℝ in atTop, ¬ ∃ E : ℂ → ℂ,
      ContinuousOn E (Q s κ μ C T) ∧ DifferentiableOn ℂ E (interior (Q s κ μ C T)) ∧
      (∀ w ∈ Q s κ μ C T, w.re = (s + κ) * Real.log T + Real.log (2 * C) →
        ‖activity C s r w‖ ≤ ‖w‖ ^ (-κ) → E w = D w) ∧
      (∀ w ∈ Q s κ μ C T, ‖E w‖ ≤ A * ‖w‖ ^ m) := by
  classical
  set D' : ℂ → ℂ := fun w =>
    if ‖activity C s r w‖ ≤ ‖w‖ ^ (-κ) then D w else b₁ * activity C s 0 w with hD'
  have hlaw : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ →
      ‖activity C s 0 w‖ ≤ ‖w‖ ^ (-κ) → ‖D' w / activity C s 0 w - b₁‖ < δ := by
    intro δ hδ
    have hN : 0 < 4 * (‖b₁‖ + 1) := by positivity
    obtain ⟨W₁, h1⟩ := hD (δ / 4) (by positivity)
    obtain ⟨W₂, h2⟩ := hr0 (min 1 (δ / (4 * (‖b₁‖ + 1)))) (lt_min one_pos (by positivity))
    refine ⟨max 0 (max W₁ W₂), fun w hw hwW _ => ?_⟩
    have hw0 : 0 < ‖w‖ := (le_max_left _ _).trans_lt hwW
    have hY₀ : activity C s 0 w ≠ 0 := by
      rw [← norm_pos_iff, norm_activity C s hC]
      simp only [Pi.zero_apply, add_zero, norm_one, mul_one]
      positivity
    by_cases h3 : ‖activity C s r w‖ ≤ ‖w‖ ^ (-κ)
    · have h4 := h1 w hw (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hwW) h3
      have h5 := h2 w hw (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hwW)
      have h6 : ‖r w‖ < 1 := h5.trans_le (min_le_left _ _)
      have h7 : (‖b₁‖ + 1) * ‖r w‖ ≤ δ / 4 := by
        have h8 := (lt_div_iff₀ hN).1 (h5.trans_le (min_le_right _ _))
        linarith
      have h9 : 1 + r w ≠ 0 := by
        intro h
        have h10 : ‖r w‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
        linarith
      have h11 : activity C s r w = activity C s 0 w * (1 + r w) := by simp [activity]
      have h12 : D' w / activity C s 0 w - b₁ =
          (D w / activity C s r w - b₁) * (1 + r w) + b₁ * r w := by
        have h13 : D' w = D w := ite_eq_left h3
        rw [h13, h11]
        field_simp
        ring
      rw [h12]
      have h14 : ‖1 + r w‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      calc ‖(D w / activity C s r w - b₁) * (1 + r w) + b₁ * r w‖
          ≤ ‖D w / activity C s r w - b₁‖ * ‖1 + r w‖ + ‖b₁‖ * ‖r w‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_mul, norm_mul]
        _ ≤ δ / 4 * 2 + δ / 4 := by
            refine add_le_add (mul_le_mul h4.le h14 (norm_nonneg _) (by positivity)) ?_
            nlinarith [norm_nonneg (r w)]
        _ < δ := by linarith
    · have h13 : D' w = b₁ * activity C s 0 w := ite_eq_right h3
      rw [h13, mul_div_assoc, div_self hY₀, mul_one, sub_self, norm_zero]
      exact hδ
  have key := no_bounded_continuation_droplets (k₀ := 1) (b := fun _ _ => 0) (β := 0) (A := A)
    (r := 0) (D := D') le_rfl hκ hC hm (by simpa using hμ) hb hε (differentiableOn_const 0)
    (fun δ hδ => ⟨0, fun w _ _ => by simpa using hδ⟩) (by simp) (by simp) (by simpa using hlaw)
  filter_upwards [key, activity_in_window (s := s) (κ := κ) μ m hC hε hr0] with T hT hwin
  rintro ⟨E, h1, h2, h3, h4⟩
  refine hT ⟨E, h1, h2, fun w hw hre _ => ?_, h4⟩
  have h5 := hwin.2.2.2.1 w hw hre
  have h6 : D' w = D w := ite_eq_left h5
  rw [h6]
  exact h3 w hw hre h5

/-- **Theorem.** Let `Y(w) = i C w^s e^(-w) (1 + r(w))` near the direction `arg w = π/2`, where `r` is
any function with `r → 0` uniformly as `|w| → ∞`, and let `D / Y → b₁ ≠ 0` uniformly where
`|Y| ≤ |w|^(-κ)` (law of one droplet). Then for every `μ > m` and all large `T` the function `D` has
no holomorphic continuation `E` to the rectangle `Q_T` with `|E| ≤ A |w|^m`. -/
theorem no_bounded_continuation
    {s κ C m A μ ε W : ℝ} {b₁ : ℂ} {r D : ℂ → ℂ}
    (hκ : 0 < κ) (hC : 0 < C) (hm : 0 ≤ m) (hμ : m < μ) (hb : b₁ ≠ 0) (hε : 0 < ε)
    -- (a) the activity `Y = i C w^s e^(-w) (1 + r)`, `r → 0`
    (hr0 : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ → ‖r w‖ < δ)
    -- (b) the law of one droplet: `D/Y → b₁` where `|Y| ≤ |w|^(-κ)`
    (hD : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ →
      ‖activity C s r w‖ ≤ ‖w‖ ^ (-κ) → ‖D w / activity C s r w - b₁‖ < δ) :
    ∀ᶠ T : ℝ in atTop, ¬ ∃ E : ℂ → ℂ,
      DifferentiableOn ℂ E (Q s κ μ C T) ∧
      (∀ w ∈ Q s κ μ C T, ‖activity C s r w‖ ≤ ‖w‖ ^ (-κ) → E w = D w) ∧
      (∀ w ∈ Q s κ μ C T, ‖E w‖ ≤ A * ‖w‖ ^ m) := by
  filter_upwards [no_bounded_continuation_right (A := A) hκ hC hm hμ hb hε hr0 hD] with T hT
  rintro ⟨E, h1, h2, h3⟩
  exact hT ⟨E, h1.continuousOn, h1.mono interior_subset, fun w hw _ hY => h2 w hw hY, h3⟩

/-- **The two alternatives.** Let `D` be defined near the direction `arg w = π/2` in any way (for
instance with branch cuts) and obey the law of one droplet. Then every rectangle `Q_T`, `T` large,
contains a point at which `D` is not holomorphic, or a point at which `|D| > A |w|^m`. -/
theorem singular_or_large
    {s κ C m μ ε W : ℝ} (A : ℝ) {b₁ : ℂ} {r D : ℂ → ℂ}
    (hκ : 0 < κ) (hC : 0 < C) (hm : 0 ≤ m) (hμ : m < μ) (hb : b₁ ≠ 0) (hε : 0 < ε)
    (hr0 : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ → ‖r w‖ < δ)
    (hD : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ →
      ‖activity C s r w‖ ≤ ‖w‖ ^ (-κ) → ‖D w / activity C s r w - b₁‖ < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ w ∈ Q s κ μ C T,
      ¬ DifferentiableAt ℂ D w ∨ A * ‖w‖ ^ m < ‖D w‖ := by
  filter_upwards [no_bounded_continuation (A := A) hκ hC hm hμ hb hε hr0 hD] with T hT
  by_contra hcon
  push Not at hcon
  exact hT ⟨D, fun w hw => (hcon w hw).1.differentiableWithinAt, fun _ _ _ => rfl,
    fun w hw => (hcon w hw).2⟩

/-- **Accumulation of singular points.** If `D` obeys the law of one droplet and grows at most like
a power of `|w|`, it has singular points `w_n` with `|w_n| → ∞` and `arg w_n → π/2`. -/
theorem singular_points_accumulate
    {s κ C m A ε W : ℝ} {b₁ : ℂ} {r D : ℂ → ℂ}
    (hκ : 0 < κ) (hC : 0 < C) (hm : 0 ≤ m) (hb : b₁ ≠ 0) (hε : 0 < ε)
    (hr0 : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ → ‖r w‖ < δ)
    (hD : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ →
      ‖activity C s r w‖ ≤ ‖w‖ ^ (-κ) → ‖D w / activity C s r w - b₁‖ < δ)
    (hbound : ∀ w ∈ nearImag ε W, ‖D w‖ ≤ A * ‖w‖ ^ m) :
    ∃ w : ℕ → ℂ, (∀ n, w n ∈ nearImag ε W ∧ ¬ DifferentiableAt ℂ D (w n)) ∧
      Tendsto (fun n => ‖w n‖) atTop atTop ∧ Tendsto (fun n => arg (w n)) atTop (𝓝 (π / 2)) := by
  have h1 := singular_or_large (μ := m + 1) A hκ hC hm (by linarith) hb hε hr0 hD
  have h2 := Q_subset_nearImag s κ (m + 1) C hε W
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (h1.and h2)
  have h3 : ∀ n : ℕ, ∃ w ∈ Q s κ (m + 1) C (T₀ + n), w ∈ nearImag ε W ∧ ¬ DifferentiableAt ℂ D w := by
    intro n
    obtain ⟨⟨w, hw, hw'⟩, hsub⟩ := hT₀ (T₀ + n) (by linarith [n.cast_nonneg (α := ℝ)])
    refine ⟨w, hw, hsub hw, ?_⟩
    rcases hw' with h | h
    · exact h
    · exact absurd (hbound w (hsub hw)) (not_le.2 h)
  choose w hwQ hw using h3
  have hT : Tendsto (fun n : ℕ => T₀ + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  refine ⟨w, hw, ?_, ?_⟩
  · rw [tendsto_atTop]
    intro R
    filter_upwards [hT.eventually (Q_subset_nearImag s κ (m + 1) C hε R)] with n hn
    exact (hn (hwQ n)).1.le
  · rw [Metric.tendsto_nhds]
    intro ε' hε'
    filter_upwards [hT.eventually (Q_subset_nearImag s κ (m + 1) C hε' 0)] with n hn
    rw [Real.dist_eq]
    exact (hn (hwQ n)).2

/-! ### The free energy as a function of the field -/

/-- Barrier `w = w₀ |h|^(-(d-1)) e^(i(d-1)ϑ)` on the path `h = |h| e^(-i(π+ϑ))`, `ρ = |h|`. -/
noncomputable def barrier (d w₀ ρ ϑ : ℝ) : ℂ :=
  ((w₀ * ρ ^ (-(d - 1)) : ℝ) : ℂ) * cexp (((d - 1) * ϑ : ℝ) * I)

/-- `D = -(2R_c)^d (F_meta - F_0)` with `(2R_c)^d = K |h|^(-d) e^(idϑ)`,
`F_meta = F(|h| e^(-i(π+ϑ)))`, `F_0 = F(|h| e^(i(π-ϑ)))`. The argument of `F` is `ζ = log h`. -/
noncomputable def jump (d K : ℝ) (F : ℂ → ℂ) (ρ ϑ : ℝ) : ℂ :=
  -(((K * ρ ^ (-d) : ℝ) : ℂ) * cexp ((d * ϑ : ℝ) * I) *
    (F (Real.log ρ - (π + ϑ) * I) - F (Real.log ρ + (π - ϑ) * I)))

/-- `log(-h)` as a function of the barrier `w`. -/
noncomputable def logField (d w₀ : ℝ) (w : ℂ) : ℂ :=
  -(Complex.log w - Real.log w₀) / ((d - 1 : ℝ) : ℂ)

/-- `|h|` as a function of the barrier. -/
noncomputable def rhoOf (d w₀ : ℝ) (w : ℂ) : ℝ := Real.exp (-(Real.log ‖w‖ - Real.log w₀) / (d - 1))

lemma logField_eq (d w₀ : ℝ) (w : ℂ) :
    logField d w₀ w = Real.log (rhoOf d w₀ w) - (arg w / (d - 1) : ℝ) * I := by
  simp only [logField, rhoOf, Real.log_exp, Complex.log]
  push_cast
  ring

lemma rhoOf_rpow {d w₀ : ℝ} (hd : 1 < d) (hw₀ : 0 < w₀) {w : ℂ} (hw : 0 < ‖w‖) (p : ℝ) :
    rhoOf d w₀ w ^ (-p) = (‖w‖ / w₀) ^ (p / (d - 1)) := by
  have hd' : d - 1 ≠ 0 := by linarith
  rw [rhoOf, ← Real.exp_mul, Real.rpow_def_of_pos (div_pos hw hw₀), Real.log_div hw.ne' hw₀.ne']
  congr 1
  field_simp

lemma barrier_rhoOf {d w₀ : ℝ} (hd : 1 < d) (hw₀ : 0 < w₀) {w : ℂ} (hw : 0 < ‖w‖) :
    barrier d w₀ (rhoOf d w₀ w) (arg w / (d - 1)) = w := by
  have hd' : d - 1 ≠ 0 := by linarith
  have h1 : w₀ * rhoOf d w₀ w ^ (-(d - 1)) = ‖w‖ := by
    rw [rhoOf_rpow hd hw₀ hw, div_self hd', Real.rpow_one]
    field_simp
  have h2 : (d - 1) * (arg w / (d - 1)) = arg w := by field_simp
  rw [barrier, h1, h2]
  exact Complex.norm_mul_exp_arg_mul_I w

lemma jump_rhoOf {d w₀ K : ℝ} (F : ℂ → ℂ) (w : ℂ) :
    jump d K F (rhoOf d w₀ w) (arg w / (d - 1)) =
      -((K : ℂ) * cexp (-(d : ℂ) * logField d w₀ w) *
        (F (logField d w₀ w - π * I) - F (logField d w₀ w + π * I))) := by
  have hρ : 0 < rhoOf d w₀ w := Real.exp_pos _
  have e1 : (((K * rhoOf d w₀ w ^ (-d) : ℝ) : ℂ)) * cexp ((d * (arg w / (d - 1)) : ℝ) * I)
      = (K : ℂ) * cexp (-(d : ℂ) * logField d w₀ w) := by
    rw [Real.rpow_def_of_pos hρ, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
      ← Complex.exp_add, logField_eq]
    congr 2
    push_cast
    ring
  have e2 : (Real.log (rhoOf d w₀ w) : ℂ) - (π + (arg w / (d - 1) : ℝ)) * I
      = logField d w₀ w - π * I := by rw [logField_eq]; ring
  have e3 : (Real.log (rhoOf d w₀ w) : ℂ) + (π - (arg w / (d - 1) : ℝ)) * I
      = logField d w₀ w + π * I := by rw [logField_eq]; ring
  rw [jump, e1, e2, e3]

/-- `|h| < h₁` for large `|w|`. -/
lemma rhoOf_lt {d w₀ h₁ : ℝ} (hd : 1 < d) (hw₀ : 0 < w₀) (hh₁ : 0 < h₁) {w : ℂ}
    (hw : w₀ * h₁ ^ (-(d - 1)) < ‖w‖) : rhoOf d w₀ w < h₁ := by
  have hd' : 0 < d - 1 := by linarith
  have h0 : 0 < w₀ * h₁ ^ (-(d - 1)) := by positivity
  have hwpos : 0 < ‖w‖ := h0.trans hw
  have h1 := Real.log_lt_log h0 hw
  rw [Real.log_mul hw₀.ne' (by positivity), Real.log_rpow hh₁] at h1
  rw [rhoOf, ← Real.lt_log_iff_exp_lt hh₁, div_lt_iff₀ hd']
  linarith

/-- **Accumulation of singular points in the field.** Let the law of one droplet hold for
`|arg h|` near `π + π/(2(d-1))`, let `F_0` be regular there and let `F` grow at most like a power of
`1/|h|`. Then `F_meta` has singular points `h_n → 0` with `|arg h_n| → π + π/(2(d-1))`. -/
theorem singular_points_in_field
    {d s κ C ε W w₀ K h₀ B p : ℝ} {b₁ : ℂ} {r F : ℂ → ℂ}
    (hd : 1 < d) (hκ : 0 < κ) (hC : 0 < C) (hb : b₁ ≠ 0) (hε : 0 < ε) (hw₀ : 0 < w₀) (hK : 0 < K)
    (hh₀ : 0 < h₀) (hp : 0 ≤ p)
    -- the activity `Y = i C w^s e^(-w) (1 + r)`, `r → 0`
    (hr0 : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ → ‖r w‖ < δ)
    -- law of one droplet near `|arg h| = π + π/(2(d-1))`; `(d-1)ϑ` is the argument of the barrier
    (hlaw : ∀ δ > 0, ∃ h₁ > 0, ∀ ρ ϑ : ℝ, 0 < ρ → ρ < h₁ → |(d - 1) * ϑ - π / 2| < ε →
      ‖activity C s r (barrier d w₀ ρ ϑ)‖ ≤ ‖barrier d w₀ ρ ϑ‖ ^ (-κ) →
      ‖jump d K F ρ ϑ / activity C s r (barrier d w₀ ρ ϑ) - b₁‖ < δ)
    -- `F_0`, the value reached without crossing the metastable direction, is regular
    (hstable : ∀ ρ ϑ : ℝ, 0 < ρ → ρ < h₀ → |(d - 1) * ϑ - π / 2| < ε →
      DifferentiableAt ℂ F (Real.log ρ + (π - ϑ) * I))
    -- power bound in `1/|h|` for both values
    (hbound : ∀ ρ ϑ : ℝ, 0 < ρ → ρ < h₀ → |(d - 1) * ϑ - π / 2| < ε →
      ‖F (Real.log ρ - (π + ϑ) * I)‖ ≤ B * ρ ^ (-p) ∧
      ‖F (Real.log ρ + (π - ϑ) * I)‖ ≤ B * ρ ^ (-p)) :
    ∃ ρ ϑ : ℕ → ℝ,
      (∀ n, 0 < ρ n ∧ ¬ DifferentiableAt ℂ F (Real.log (ρ n) - (π + ϑ n) * I)) ∧
      Tendsto ρ atTop (𝓝 0) ∧ Tendsto ϑ atTop (𝓝 (π / (2 * (d - 1)))) := by
  have hd' : 0 < d - 1 := by linarith
  have hdne : d - 1 ≠ 0 := hd'.ne'
  set ε' : ℝ := min ε (π / 4) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  set W₀ : ℝ := max (max W 0) (w₀ * h₀ ^ (-(d - 1))) with hW₀
  have hsub : nearImag ε' W₀ ⊆ nearImag ε W := by
    rintro w ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) h1,
      h2.trans_le (min_le_left _ _)⟩
  have hpos : ∀ w ∈ nearImag ε' W₀, 0 < ‖w‖ := fun w hw =>
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hw.1
  have hsmall : ∀ w ∈ nearImag ε' W₀, rhoOf d w₀ w < h₀ := fun w hw =>
    rhoOf_lt hd hw₀ hh₀ (lt_of_le_of_lt (le_max_right _ _) hw.1)
  have hang : ∀ w ∈ nearImag ε' W₀, |(d - 1) * (arg w / (d - 1)) - π / 2| < ε := by
    intro w hw
    rw [mul_div_cancel₀ _ hdne]
    exact hw.2.trans_le (min_le_left _ _)
  set D : ℂ → ℂ := fun w => jump d K F (rhoOf d w₀ w) (arg w / (d - 1)) with hD
  set m : ℝ := (d + p) / (d - 1) with hm
  have hm0 : 0 ≤ m := div_nonneg (by linarith) hd'.le
  obtain ⟨w, hw1, hw2, hw3⟩ := singular_points_accumulate (s := s) (κ := κ) (C := C) (m := m)
    (A := 2 * K * B * (w₀ ^ m)⁻¹) (ε := ε') (W := W₀) (b₁ := b₁) (r := r) (D := D)
    hκ hC hm0 hb hε'0
    (fun δ hδ => by
      obtain ⟨W', hW'⟩ := hr0 δ hδ
      exact ⟨W', fun w hw h => hW' w (hsub hw) h⟩)
    (fun δ hδ => by
      obtain ⟨h₁, hh₁, h⟩ := hlaw δ hδ
      refine ⟨w₀ * h₁ ^ (-(d - 1)), fun w hw hwW hY => ?_⟩
      have h2 := h (rhoOf d w₀ w) (arg w / (d - 1)) (Real.exp_pos _) (rhoOf_lt hd hw₀ hh₁ hwW)
        (hang w hw)
      rw [barrier_rhoOf hd hw₀ (hpos w hw)] at h2
      exact h2 hY)
    (fun w hw => by
      have hρ : 0 < rhoOf d w₀ w := Real.exp_pos _
      obtain ⟨h1, h2⟩ := hbound _ _ hρ (hsmall w hw) (hang w hw)
      have h3 : rhoOf d w₀ w ^ (-d) * rhoOf d w₀ w ^ (-p) = (w₀ ^ m)⁻¹ * ‖w‖ ^ m := by
        rw [← Real.rpow_add hρ, show -d + -p = -(d + p) by ring, rhoOf_rpow hd hw₀ (hpos w hw),
          ← hm, Real.div_rpow (norm_nonneg _) hw₀.le]
        ring
      simp only [hD, jump]
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      calc K * rhoOf d w₀ w ^ (-d) * ‖_ - _‖
          ≤ K * rhoOf d w₀ w ^ (-d) * (B * rhoOf d w₀ w ^ (-p) + B * rhoOf d w₀ w ^ (-p)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (norm_sub_le _ _).trans (add_le_add h1 h2)
        _ = 2 * K * B * (rhoOf d w₀ w ^ (-d) * rhoOf d w₀ w ^ (-p)) := by ring
        _ = 2 * K * B * (w₀ ^ m)⁻¹ * ‖w‖ ^ m := by rw [h3]; ring)
  refine ⟨fun n => rhoOf d w₀ (w n), fun n => arg (w n) / (d - 1), fun n => ⟨Real.exp_pos _, ?_⟩,
    ?_, ?_⟩
  · intro hdiff
    obtain ⟨hwn, hnd⟩ := hw1 n
    apply hnd
    have hslit : w n ∈ slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, norm_pos_iff.1 (hpos _ hwn)⟩
      have h1 := (abs_lt.1 hwn.2).2
      have h2 : ε' ≤ π / 4 := min_le_right _ _
      intro h3
      rw [h3] at h1
      linarith [Real.pi_pos]
    have hZ : DifferentiableAt ℂ (logField d w₀) (w n) := by
      unfold logField
      exact (((Complex.differentiableAt_log hslit).sub_const _).neg).div_const _
    have e2 : (Real.log (rhoOf d w₀ (w n)) : ℂ) - (π + (arg (w n) / (d - 1) : ℝ)) * I
        = logField d w₀ (w n) - π * I := by rw [logField_eq]; ring
    have e3 : (Real.log (rhoOf d w₀ (w n)) : ℂ) + (π - (arg (w n) / (d - 1) : ℝ)) * I
        = logField d w₀ (w n) + π * I := by rw [logField_eq]; ring
    have hF0 := hstable _ _ (Real.exp_pos _) (hsmall _ hwn) (hang _ hwn)
    rw [← rhoOf, e3] at hF0
    rw [e2] at hdiff
    have hDeq : D = fun w => -((K : ℂ) * cexp (-(d : ℂ) * logField d w₀ w) *
        (F (logField d w₀ w - π * I) - F (logField d w₀ w + π * I))) := by
      funext w
      exact jump_rhoOf F w
    rw [hDeq]
    have h1 : DifferentiableAt ℂ (fun w => F (logField d w₀ w - π * I)) (w n) :=
      DifferentiableAt.comp (w n) (g := F) (f := fun w => logField d w₀ w - π * I) hdiff
        (hZ.sub_const _)
    have h2 : DifferentiableAt ℂ (fun w => F (logField d w₀ w + π * I)) (w n) :=
      DifferentiableAt.comp (w n) (g := F) (f := fun w => logField d w₀ w + π * I) hF0
        (hZ.add_const _)
    exact (((hZ.const_mul _).cexp.const_mul _).mul (h1.sub h2)).neg
  · have h1 : Tendsto (fun n => -(Real.log ‖w n‖ - Real.log w₀) / (d - 1)) atTop atBot := by
      have h2 : Tendsto (fun n => Real.log ‖w n‖ - Real.log w₀) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp hw2)
      have h3 := (tendsto_neg_atTop_atBot.comp h2).atBot_div_const hd'
      exact h3
    exact Real.tendsto_exp_atBot.comp h1
  · have h1 := hw3.div_const (d - 1)
    have h2 : π / 2 / (d - 1) = π / (2 * (d - 1)) := by rw [div_div]
    rwa [h2] at h1

/-- **Corollary: a bound on the gap exponent.** Let `F` be holomorphic and bounded by a power of
`1/|h|` in the sector `|arg h| < π (Δ - 1/2)` at small `|h|`, and let the law of one droplet hold for
`|arg h|` near `π + π/(2(d-1))`. Then `Δ ≤ 3/2 + 1/(2(d-1))`. (Where this direction lies outside the
sector, the law refers to the continuation of `F`; the proof uses it only inside the sector.) -/
theorem gap_exponent_le
    {d Δ s κ C ε W w₀ K h₀ B p : ℝ} {b₁ : ℂ} {r F : ℂ → ℂ}
    (hd : 1 < d) (hκ : 0 < κ) (hC : 0 < C) (hb : b₁ ≠ 0) (hε : 0 < ε) (hw₀ : 0 < w₀) (hK : 0 < K)
    (hh₀ : 0 < h₀) (hp : 0 ≤ p)
    -- `F` is holomorphic and power bounded in the sector `|arg h| < π (Δ - 1/2)`, `|h| < h₀`
    (hF : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < π * (Δ - 1 / 2) ∧ ζ.re < Real.log h₀})
    (hbound : ∀ ζ : ℂ, |ζ.im| < π * (Δ - 1 / 2) → ζ.re < Real.log h₀ →
      ‖F ζ‖ ≤ B * Real.exp ζ.re ^ (-p))
    -- the activity `Y = i C w^s e^(-w) (1 + r)`, `r → 0`
    (hr0 : ∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ → ‖r w‖ < δ)
    -- law of one droplet near `|arg h| = π + π/(2(d-1))`
    (hlaw : ∀ δ > 0, ∃ h₁ > 0, ∀ ρ ϑ : ℝ, 0 < ρ → ρ < h₁ → |(d - 1) * ϑ - π / 2| < ε →
      ‖activity C s r (barrier d w₀ ρ ϑ)‖ ≤ ‖barrier d w₀ ρ ϑ‖ ^ (-κ) →
      ‖jump d K F ρ ϑ / activity C s r (barrier d w₀ ρ ϑ) - b₁‖ < δ) :
    Δ ≤ 3 / 2 + 1 / (2 * (d - 1)) := by
  by_contra hcon
  push Not at hcon
  have hd' : 0 < d - 1 := by linarith
  set a : ℝ := π * (Δ - 1 / 2) with ha
  have hgap : π / 2 < (d - 1) * (a - π) := by
    have h1 : 1 / (2 * (d - 1)) < Δ - 3 / 2 := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (mul_pos hd' Real.pi_pos)
    have h3 : (d - 1) * π * (1 / (2 * (d - 1))) = π / 2 := by field_simp
    rw [h3] at h2
    calc π / 2 < (d - 1) * π * (Δ - 3 / 2) := h2
      _ = (d - 1) * (a - π) := by rw [ha]; ring
  have haπ : π < a := by
    have : 0 < (d - 1) * (a - π) := lt_trans (by positivity) hgap
    have := (mul_pos_iff_of_pos_left hd').1 this
    linarith
  set ε' : ℝ := min ε (min ((d - 1) * (a - π) - π / 2) (π / 4)) with hε'
  have hε'0 : 0 < ε' := lt_min hε (lt_min (by linarith) (by positivity))
  have hε'1 : ε' ≤ (d - 1) * (a - π) - π / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'2 : ε' ≤ π / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : nearImag ε' W ⊆ nearImag ε W := fun w hw => ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
  -- the angles near `π/(2(d-1))` lie inside the sector
  have hϑ : ∀ ϑ : ℝ, |(d - 1) * ϑ - π / 2| < ε' → 0 < ϑ ∧ ϑ < a - π := by
    intro ϑ h
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    constructor
    · refine (mul_pos_iff_of_pos_left hd').1 ?_
      linarith [Real.pi_pos]
    · refine lt_of_mul_lt_mul_left (a := d - 1) ?_ hd'.le
      linarith
  have him1 : ∀ ρ ϑ : ℝ, ((Real.log ρ : ℂ) - (π + ϑ) * I).im = -(π + ϑ) ∧
      ((Real.log ρ : ℂ) - (π + ϑ) * I).re = Real.log ρ := by
    intro ρ ϑ
    constructor <;> simp
  have him2 : ∀ ρ ϑ : ℝ, ((Real.log ρ : ℂ) + (π - ϑ) * I).im = π - ϑ ∧
      ((Real.log ρ : ℂ) + (π - ϑ) * I).re = Real.log ρ := by
    intro ρ ϑ
    constructor <;> simp
  have hopen : IsOpen {ζ : ℂ | |ζ.im| < a ∧ ζ.re < Real.log h₀} :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hin1 : ∀ ρ ϑ : ℝ, 0 < ρ → ρ < h₀ → 0 < ϑ → ϑ < a - π →
      |((Real.log ρ : ℂ) - (π + ϑ) * I).im| < a ∧
        ((Real.log ρ : ℂ) - (π + ϑ) * I).re < Real.log h₀ := by
    intro ρ ϑ h1 h2 h3 h4
    rw [(him1 ρ ϑ).1, (him1 ρ ϑ).2, abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
    exact ⟨by linarith, Real.log_lt_log h1 h2⟩
  have hin2 : ∀ ρ ϑ : ℝ, 0 < ρ → ρ < h₀ → 0 < ϑ → ϑ < a - π →
      |((Real.log ρ : ℂ) + (π - ϑ) * I).im| < a ∧
        ((Real.log ρ : ℂ) + (π - ϑ) * I).re < Real.log h₀ := by
    intro ρ ϑ h1 h2 h3 h4
    rw [(him2 ρ ϑ).1, (him2 ρ ϑ).2, abs_lt]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith⟩, Real.log_lt_log h1 h2⟩
  obtain ⟨ρ, ϑ, h1, h2, h3⟩ := singular_points_in_field (s := s) (κ := κ) (C := C) (ε := ε') (W := W)
    (w₀ := w₀) (K := K) (h₀ := h₀) (B := B) (p := p) (b₁ := b₁) (r := r) (F := F)
    hd hκ hC hb hε'0 hw₀ hK hh₀ hp
    (fun δ hδ => by
      obtain ⟨W', hW'⟩ := hr0 δ hδ
      exact ⟨W', fun w hw h => hW' w (hsub hw) h⟩)
    (fun δ hδ => by
      obtain ⟨h₁, hh₁, h⟩ := hlaw δ hδ
      exact ⟨h₁, hh₁, fun ρ ϑ hρ hρ' hϑ' => h ρ ϑ hρ hρ' (hϑ'.trans_le (min_le_left _ _))⟩)
    (fun ρ ϑ hρ hρ' hϑ' => by
      obtain ⟨h4, h5⟩ := hϑ ϑ hϑ'
      exact hF.differentiableAt (hopen.mem_nhds (hin2 ρ ϑ hρ hρ' h4 h5)))
    (fun ρ ϑ hρ hρ' hϑ' => by
      obtain ⟨h4, h5⟩ := hϑ ϑ hϑ'
      have h6 := hin1 ρ ϑ hρ hρ' h4 h5
      have h7 := hin2 ρ ϑ hρ hρ' h4 h5
      have h8 := hbound _ h6.1 h6.2
      have h9 := hbound _ h7.1 h7.2
      rw [(him1 ρ ϑ).2, Real.exp_log hρ] at h8
      rw [(him2 ρ ϑ).2, Real.exp_log hρ] at h9
      exact ⟨h8, h9⟩)
  have hlim : π / (2 * (d - 1)) < a - π := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hlim0 : 0 < π / (2 * (d - 1)) := by positivity
  obtain ⟨n, hn1, hn2, hn3⟩ := ((h2.eventually (gt_mem_nhds hh₀)).and
    ((h3.eventually (lt_mem_nhds hlim0)).and (h3.eventually (gt_mem_nhds hlim)))).exists
  exact (h1 n).2 (hF.differentiableAt (hopen.mem_nhds (hin1 _ _ (h1 n).1 hn1 hn2 hn3)))

/-! ### Checks: the power bound is needed, and the assumptions are consistent -/

lemma activity_zero_ne {C : ℝ} (hC : 0 < C) (s : ℝ) {w : ℂ} (hw : 0 < ‖w‖) :
    activity C s 0 w ≠ 0 := by
  rw [← norm_pos_iff, norm_activity C s hC]
  simp only [Pi.zero_apply, add_zero, norm_one, mul_one]
  positivity

lemma differentiableAt_activity_zero (C s : ℝ) {w : ℂ} (hw : w ∈ slitPlane) :
    DifferentiableAt ℂ (activity C s 0) w := by
  have h : activity C s 0 = fun w : ℂ => I * C * w ^ (s : ℂ) * cexp (-w) := by
    funext w
    simp [activity]
  rw [h]
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w ^ (s : ℂ)) w := differentiableAt_id.cpow_const hw
  have h2 : DifferentiableAt ℂ (fun w : ℂ => cexp (-w)) w := by fun_prop
  exact (h1.const_mul (I * C)).mul h2

/-- **The power bound cannot be dropped.** The ideal gas of droplets, `D = Y` (`r = 0`, `b₁ = 1`),
obeys the law of one droplet exactly and is holomorphic in every `Q_T`, `T` large. -/
theorem power_bound_needed (s κ μ C ε W : ℝ) (hC : 0 < C) :
    (∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ →
      ‖activity C s 0 w‖ ≤ ‖w‖ ^ (-κ) → ‖activity C s 0 w / activity C s 0 w - 1‖ < δ) ∧
    ∀ᶠ T : ℝ in atTop, ∀ w ∈ Q s κ μ C T, DifferentiableAt ℂ (activity C s 0) w := by
  constructor
  · intro δ hδ
    refine ⟨0, fun w _ hw _ => ?_⟩
    rwa [div_self (activity_zero_ne hC s hw), sub_self, norm_zero]
  · filter_upwards [Q_subset_nearImag s κ μ C (ε := π / 4) (by positivity) 0] with T hT w hw
    obtain ⟨h1, h2⟩ := hT hw
    refine differentiableAt_activity_zero C s ?_
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h => ?_, norm_pos_iff.1 h1⟩
    rw [h, abs_lt] at h2
    linarith [h2.2, Real.pi_pos]

/-- `v = (1 + 4y)^(1/2)`, principal branch. -/
noncomputable def root (y : ℂ) : ℂ := (1 + 4 * y) ^ ((1 / 2 : ℝ) : ℂ)

lemma root_sq (y : ℂ) : root y ^ 2 = 1 + 4 * y := by
  rw [root, ← Complex.cpow_nat_mul]
  norm_num

lemma root_re_nonneg (y : ℂ) : 0 ≤ (root y).re := by
  rw [root]
  by_cases h0 : 1 + 4 * y = 0
  · rw [h0, Complex.zero_cpow (by norm_num)]
    simp
  · rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    · have := Complex.neg_pi_lt_arg (1 + 4 * y)
      rw [Complex.im_mul_ofReal, Complex.log_im]
      linarith
    · have := Complex.arg_le_pi (1 + 4 * y)
      rw [Complex.im_mul_ofReal, Complex.log_im]
      linarith

lemma root_add_one_ne (y : ℂ) : root y + 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h1
  linarith [root_re_nonneg y]

lemma differentiableAt_root {y : ℂ} (hy : ‖y‖ < 1 / 4) : DifferentiableAt ℂ root y := by
  unfold root
  refine DifferentiableAt.cpow_const (by fun_prop) ?_
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : |(4 * y).re| ≤ ‖4 * y‖ := Complex.abs_re_le_norm _
  have h2 : ‖4 * y‖ = 4 * ‖y‖ := by rw [norm_mul]; norm_num
  rw [Complex.add_re, Complex.one_re]
  have h3 := (abs_le.1 h1).1
  linarith

/-- `(v - 1)/(v + 1) = y - 2y² + ...`, a function of the activity that saturates: its modulus never
exceeds one. -/
noncomputable def saturated (y : ℂ) : ℂ := (root y - 1) / (root y + 1)

lemma norm_saturated_le_one (y : ℂ) : ‖saturated y‖ ≤ 1 := by
  rw [saturated, norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  have h1 := root_re_nonneg y
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.one_im]
  nlinarith

lemma differentiableAt_saturated {y : ℂ} (hy : ‖y‖ < 1 / 4) : DifferentiableAt ℂ saturated y :=
  ((differentiableAt_root hy).sub_const 1).div ((differentiableAt_root hy).add_const 1)
    (root_add_one_ne y)

lemma saturated_div {y : ℂ} (hy : y ≠ 0) : saturated y / y = 4 / (root y + 1) ^ 2 := by
  have h1 := root_sq y
  have h2 := root_add_one_ne y
  rw [saturated, div_div, div_eq_div_iff (mul_ne_zero h2 hy) (pow_ne_zero 2 h2)]
  linear_combination (root y + 1) * h1

lemma root_zero : root 0 = 1 := by simp [root]

lemma saturated_div_near_zero {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ y : ℂ, y ≠ 0 → ‖y‖ < η → ‖saturated y / y - 1‖ < δ := by
  have h1 : ContinuousAt root 0 := (differentiableAt_root (by norm_num)).continuousAt
  have h2 : Tendsto (fun y : ℂ => (4 : ℂ) / (root y + 1) ^ 2) (𝓝 0) (𝓝 (4 / (1 + 1) ^ 2)) := by
    have h3 : Tendsto root (𝓝 0) (𝓝 1) := by
      have h := h1.tendsto
      rwa [root_zero] at h
    have h5 : Tendsto (fun y : ℂ => (root y + 1) ^ 2) (𝓝 0) (𝓝 ((1 + 1) ^ 2)) :=
      (h3.add_const 1).pow 2
    have h6 : ((1 : ℂ) + 1) ^ 2 ≠ 0 := by norm_num
    have h7 : Tendsto (fun y : ℂ => ((root y + 1) ^ 2)⁻¹) (𝓝 0) (𝓝 ((1 + 1) ^ 2)⁻¹) := h5.inv₀ h6
    simpa only [div_eq_mul_inv] using h7.const_mul 4
  have h4 : (4 : ℂ) / (1 + 1) ^ 2 = 1 := by norm_num
  rw [h4, Metric.tendsto_nhds_nhds] at h2
  obtain ⟨η, hη, h5⟩ := h2 δ hδ
  refine ⟨η, hη, fun y hy hyη => ?_⟩
  have h6 := h5 (x := y) (by rwa [dist_zero_right])
  rwa [dist_eq_norm, ← saturated_div hy] at h6

/-- **The assumptions are consistent.** The gas `D = (v - 1)/(v + 1)`, `v = (1 + 4Y)^(1/2)`, `r = 0`,
obeys the law of one droplet with `b₁ = 1`, satisfies `|D| ≤ 1` everywhere, and is holomorphic where
`|Y| < 1/4`. (With the pressure `p = (v - 1)/2` of the droplets of the Ising chain, `D = p/(1 + p)`.)
By `singular_points_accumulate` its singular points accumulate in the direction `arg w = π/2`. -/
theorem assumptions_consistent (s κ C ε W : ℝ) (hκ : 0 < κ) (hC : 0 < C) :
    ∃ D : ℂ → ℂ,
      (∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ →
        ‖activity C s 0 w‖ ≤ ‖w‖ ^ (-κ) → ‖D w / activity C s 0 w - 1‖ < δ) ∧
      (∀ w, ‖D w‖ ≤ 1) ∧
      (∀ w ∈ slitPlane, ‖activity C s 0 w‖ < 1 / 4 → DifferentiableAt ℂ D w) := by
  refine ⟨fun w => saturated (activity C s 0 w), ?_, fun w => norm_saturated_le_one _, ?_⟩
  · intro δ hδ
    obtain ⟨η, hη, h2⟩ := saturated_div_near_zero hδ
    have h3 : Tendsto (fun x : ℝ => x ^ (-κ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hκ
    obtain ⟨W', hW'⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds hη))
    refine ⟨max W' 0, fun w _ hw hY => ?_⟩
    exact h2 _ (activity_zero_ne hC s ((le_max_right _ _).trans_lt hw))
      (hY.trans_lt (hW' _ ((le_max_left _ _).trans hw.le)))
  · intro w hw hY
    exact DifferentiableAt.comp w (g := saturated) (f := activity C s 0)
      (differentiableAt_saturated hY) (differentiableAt_activity_zero C s hw)

/-! ### The bound on `Δ` is attained by the ideal gas of critical droplets -/

lemma integrable_exp_neg_mul_abs {β : ℝ} (hβ : 0 < β) :
    Integrable (fun t : ℝ => Real.exp (-β * |t|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hβ 0).congr_fun (fun t ht => ?_) measurableSet_Iic
    show Real.exp (β * t) = Real.exp (-β * |t|)
    rw [abs_of_nonpos ht]
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hβ) 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
    show Real.exp (-β * t) = Real.exp (-β * |t|)
    rw [abs_of_pos ht]

lemma half_exp_abs_le_cosh (x : ℝ) : Real.exp |x| / 2 ≤ Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  linarith [Real.exp_pos (-|x|)]

/-- `Γ(1/2 + it)`. -/
noncomputable def gam (t : ℝ) : ℂ := Complex.Gamma (((1 / 2 : ℝ) : ℂ) + t * I)

lemma norm_gam_sq (t : ℝ) : ‖gam t‖ ^ 2 = π / Real.cosh (π * t) := by
  have h1 := Complex.Gamma_mul_Gamma_one_sub (((1 / 2 : ℝ) : ℂ) + t * I)
  have h2 : (1 : ℂ) - (((1 / 2 : ℝ) : ℂ) + t * I) = conj (((1 / 2 : ℝ) : ℂ) + t * I) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have h3 : Complex.sin (π * (((1 / 2 : ℝ) : ℂ) + t * I)) = ((Real.cosh (π * t) : ℝ) : ℂ) := by
    have e : (π : ℂ) * (((1 / 2 : ℝ) : ℂ) + t * I) = ((π * t : ℝ) : ℂ) * I + π / 2 := by
      push_cast; ring
    rw [e, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [h2, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, h3] at h1
  have h4 : ((‖gam t‖ ^ 2 : ℝ) : ℂ) = ((π / Real.cosh (π * t) : ℝ) : ℂ) := by
    rw [gam, h1]
    push_cast
    ring
  exact_mod_cast h4

lemma norm_gam_le (t : ℝ) : ‖gam t‖ ≤ 3 * Real.exp (-(π / 2) * |t|) := by
  have h1 := norm_gam_sq t
  have h2 := half_exp_abs_le_cosh (π * t)
  rw [abs_mul, abs_of_pos Real.pi_pos] at h2
  have h3 : ‖gam t‖ ^ 2 ≤ (3 * Real.exp (-(π / 2) * |t|)) ^ 2 := by
    rw [h1, mul_pow, ← Real.exp_nat_mul]
    have h4 : Real.exp (((2 : ℕ) : ℝ) * (-(π / 2) * |t|)) = (Real.exp (π * |t|))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; push_cast; ring
    rw [h4]
    have h5 : 0 < Real.exp (π * |t|) := Real.exp_pos _
    calc π / Real.cosh (π * t) ≤ π / (Real.exp (π * |t|) / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h2
      _ = 2 * π * (Real.exp (π * |t|))⁻¹ := by field_simp
      _ ≤ 3 ^ 2 * (Real.exp (π * |t|))⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [Real.pi_lt_four]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

lemma continuous_gam : Continuous gam := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h1 : DifferentiableAt ℂ Complex.Gamma (((1 / 2 : ℝ) : ℂ) + t * I) := by
    refine Complex.differentiableAt_Gamma _ fun m hm => ?_
    have h := congrArg Complex.re hm
    simp at h
    have h0 : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  exact ContinuousAt.comp (f := fun t : ℝ => ((1 / 2 : ℝ) : ℂ) + t * I) h1.continuousAt
    (by fun_prop)

/-- Integrand of the free energy of the ideal droplet gas, `c = d - 1`. -/
noncomputable def idealIntegrand (c : ℝ) (ζ : ℂ) (t : ℝ) : ℂ :=
  gam t * ((Real.cosh (π * c * t) : ℝ) : ℂ)⁻¹ * cexp ((1 / 2 + c * t * I) * ζ)

/-- Free energy of the ideal gas of critical droplets, as a function of `ζ = log h`:
`F(ζ) = (1/4π) ∫ Γ(1/2 + it) e^((1/2 + i(d-1)t)ζ) / cosh(π(d-1)t) dt`. -/
noncomputable def idealGas (c : ℝ) (ζ : ℂ) : ℂ := (4 * π : ℂ)⁻¹ * ∫ t : ℝ, idealIntegrand c ζ t

lemma continuous_idealIntegrand (c : ℝ) (ζ : ℂ) : Continuous (idealIntegrand c ζ) := by
  unfold idealIntegrand
  refine (continuous_gam.mul (Continuous.inv₀ ?_ fun t => ?_)).mul (by fun_prop)
  · exact Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (by fun_prop))
  · exact_mod_cast (Real.cosh_pos _).ne'

lemma norm_idealIntegrand_le {c : ℝ} (hc : 0 < c) (ζ : ℂ) (t : ℝ) :
    ‖idealIntegrand c ζ t‖ ≤
      6 * Real.exp (ζ.re / 2) * Real.exp (-(π / 2 + c * (π - |ζ.im|)) * |t|) := by
  have h1 := norm_gam_le t
  have h2 : (Real.cosh (π * c * t))⁻¹ ≤ 2 * Real.exp (-(π * c) * |t|) := by
    have h := half_exp_abs_le_cosh (π * c * t)
    rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos hc)] at h
    have h' : 0 < Real.exp (π * c * |t|) / 2 := by positivity
    calc (Real.cosh (π * c * t))⁻¹ ≤ (Real.exp (π * c * |t|) / 2)⁻¹ := inv_anti₀ h' h
      _ = 2 * Real.exp (-(π * c) * |t|) := by
          rw [neg_mul, Real.exp_neg]
          field_simp
  have h3 : ‖cexp ((1 / 2 + c * t * I) * ζ)‖ ≤ Real.exp (ζ.re / 2) * Real.exp (c * |ζ.im| * |t|) := by
    have e : ((1 / 2 + c * t * I) * ζ).re = ζ.re / 2 - c * t * ζ.im := by
      simp [Complex.mul_re, Complex.add_re, Complex.add_im]
      ring
    rw [Complex.norm_exp, e, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : -(t * ζ.im) ≤ |t| * |ζ.im| := by
      rw [← abs_mul]; exact neg_le_abs _
    have h5 := mul_le_mul_of_nonneg_left h4 hc.le
    linarith
  have hcosh : ‖((Real.cosh (π * c * t) : ℝ) : ℂ)⁻¹‖ = (Real.cosh (π * c * t))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  rw [idealIntegrand, norm_mul, norm_mul, hcosh]
  calc ‖gam t‖ * (Real.cosh (π * c * t))⁻¹ * ‖cexp ((1 / 2 + c * t * I) * ζ)‖
      ≤ (3 * Real.exp (-(π / 2) * |t|)) * (2 * Real.exp (-(π * c) * |t|)) *
          (Real.exp (ζ.re / 2) * Real.exp (c * |ζ.im| * |t|)) := by
        refine mul_le_mul (mul_le_mul h1 h2 ?_ (by positivity)) h3 (norm_nonneg _) (by positivity)
        exact inv_nonneg.2 (Real.cosh_pos _).le
    _ = 6 * Real.exp (ζ.re / 2) * (Real.exp (-(π / 2) * |t|) * Real.exp (-(π * c) * |t|) *
          Real.exp (c * |ζ.im| * |t|)) := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

lemma rate_pos {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : y < π + π / (2 * c)) :
    0 < π / 2 + c * (π - y) := by
  have h := mul_lt_mul_of_pos_left hy hc
  have h2 : c * (π + π / (2 * c)) = c * π + π / 2 := by field_simp
  rw [h2] at h
  linarith

lemma integrable_idealIntegrand {c : ℝ} (hc : 0 < c) {ζ : ℂ} (hζ : |ζ.im| < π + π / (2 * c)) :
    Integrable (idealIntegrand c ζ) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_abs (rate_pos hc hζ)).const_mul
    (6 * Real.exp (ζ.re / 2))) (continuous_idealIntegrand c ζ).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  exact norm_idealIntegrand_le hc ζ t

/-- `F` is holomorphic in the open strip `|Im ζ| < π + π/(2c)`. -/
lemma differentiableAt_idealGas {c : ℝ} (hc : 0 < c) {ζ₁ : ℂ} (hζ₁ : |ζ₁.im| < π + π / (2 * c)) :
    DifferentiableAt ℂ (idealGas c) ζ₁ := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hζ₁
  set α : ℝ := π / 2 + c * (π - b) with hα
  have hα0 : 0 < α := rate_pos hc hb2
  set R : ℝ := ζ₁.re + 1 with hR
  set S : Set ℂ := {ζ : ℂ | |ζ.im| < b ∧ ζ.re < R} with hS
  have hSo : IsOpen S := (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hSm : S ∈ 𝓝 ζ₁ := hSo.mem_nhds ⟨hb1, by rw [hR]; linarith⟩
  have hderiv : ∀ (t : ℝ) (ζ : ℂ), HasDerivAt (fun ζ => idealIntegrand c ζ t)
      ((1 / 2 + c * t * I) * idealIntegrand c ζ t) ζ := by
    intro t ζ
    have h1 : HasDerivAt (fun ζ : ℂ => (1 / 2 + (c : ℂ) * t * I) * ζ) (1 / 2 + c * t * I) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul (1 / 2 + (c : ℂ) * t * I)
    have h2 := (h1.cexp).const_mul (gam t * ((Real.cosh (π * c * t) : ℝ) : ℂ)⁻¹)
    refine h2.congr_deriv ?_
    rw [idealIntegrand]
    ring
  have hbound : ∀ (t : ℝ), ∀ ζ ∈ S, ‖(1 / 2 + (c : ℂ) * t * I) * idealIntegrand c ζ t‖ ≤
      (1 / 2 + 2 * c / α) * (6 * Real.exp (R / 2)) * Real.exp (-(α / 2) * |t|) := by
    rintro t ζ ⟨h1, h2⟩
    have h3 : ‖(1 / 2 + (c : ℂ) * t * I)‖ ≤ 1 / 2 + c * |t| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hc.le, Real.norm_eq_abs]
      norm_num
    have h4 : ‖idealIntegrand c ζ t‖ ≤ 6 * Real.exp (R / 2) * Real.exp (-α * |t|) := by
      refine (norm_idealIntegrand_le hc ζ t).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num))
        (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
      rw [hα]
      nlinarith
    have h5 : (1 / 2 + c * |t|) * Real.exp (-α * |t|) ≤
        (1 / 2 + 2 * c / α) * Real.exp (-(α / 2) * |t|) := by
      have h6 : Real.exp (-α * |t|) = Real.exp (-(α / 2) * |t|) * Real.exp (-(α / 2) * |t|) := by
        rw [← Real.exp_add]; ring_nf
      have h7 : (1 / 2 + c * |t|) * Real.exp (-(α / 2) * |t|) ≤ 1 / 2 + 2 * c / α := by
        have h8 : Real.exp (-(α / 2) * |t|) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := abs_nonneg t
          nlinarith
        have h9 : (α / 2 * |t|) * Real.exp (-(α / 2) * |t|) ≤ 1 := by
          have h10 : α / 2 * |t| ≤ Real.exp (α / 2 * |t|) := by
            linarith [Real.add_one_le_exp (α / 2 * |t|)]
          calc (α / 2 * |t|) * Real.exp (-(α / 2) * |t|)
              ≤ Real.exp (α / 2 * |t|) * Real.exp (-(α / 2) * |t|) :=
                mul_le_mul_of_nonneg_right h10 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have h11 : c * |t| * Real.exp (-(α / 2) * |t|)
            = 2 * c / α * ((α / 2 * |t|) * Real.exp (-(α / 2) * |t|)) := by
          field_simp
        have h12 : 2 * c / α * ((α / 2 * |t|) * Real.exp (-(α / 2) * |t|)) ≤ 2 * c / α * 1 :=
          mul_le_mul_of_nonneg_left h9 (by positivity)
        rw [add_mul, h11]
        linarith
      rw [h6, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    rw [norm_mul]
    calc ‖(1 / 2 + (c : ℂ) * t * I)‖ * ‖idealIntegrand c ζ t‖
        ≤ (1 / 2 + c * |t|) * (6 * Real.exp (R / 2) * Real.exp (-α * |t|)) :=
          mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
      _ = 6 * Real.exp (R / 2) * ((1 / 2 + c * |t|) * Real.exp (-α * |t|)) := by ring
      _ ≤ 6 * Real.exp (R / 2) * ((1 / 2 + 2 * c / α) * Real.exp (-(α / 2) * |t|)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun ζ t => idealIntegrand c ζ t)
    (F' := fun ζ t => (1 / 2 + (c : ℂ) * t * I) * idealIntegrand c ζ t) (x₀ := ζ₁)
    (bound := fun t => (1 / 2 + 2 * c / α) * (6 * Real.exp (R / 2)) * Real.exp (-(α / 2) * |t|))
    hSm (Eventually.of_forall fun ζ => (continuous_idealIntegrand c ζ).aestronglyMeasurable)
    (integrable_idealIntegrand hc hζ₁)
    (Continuous.aestronglyMeasurable (by
      have := continuous_idealIntegrand c ζ₁
      fun_prop))
    (ae_of_all _ fun t ζ hζ => hbound t ζ hζ)
    ((integrable_exp_neg_mul_abs (half_pos hα0)).const_mul _)
    (ae_of_all _ fun t ζ _ => hderiv t ζ)
  exact (hmain.2.const_mul _).differentiableAt

/-- The difference of the two values of `F` at the same point of the complex plane. -/
lemma idealGas_sub {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : |z.im| < π / (2 * c)) :
    idealGas c (z + π * I) - idealGas c (z - π * I) =
      I * ((2 * π : ℂ)⁻¹ * ∫ t : ℝ, gam t * cexp ((1 / 2 + c * t * I) * z)) := by
  have him1 : (z + π * I).im = z.im + π := by simp
  have him2 : (z - π * I).im = z.im - π := by simp
  obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
  have h0 : 0 < π / (2 * c) := by positivity
  have hi1 : Integrable (idealIntegrand c (z + π * I)) := by
    refine integrable_idealIntegrand hc ?_
    rw [him1, abs_lt]
    constructor <;> linarith [Real.pi_pos]
  have hi2 : Integrable (idealIntegrand c (z - π * I)) := by
    refine integrable_idealIntegrand hc ?_
    rw [him2, abs_lt]
    constructor <;> linarith [Real.pi_pos]
  have hpt : ∀ t : ℝ, idealIntegrand c (z + π * I) t - idealIntegrand c (z - π * I) t
      = 2 * I * (gam t * cexp ((1 / 2 + c * t * I) * z)) := by
    intro t
    have hcosh : ((Real.cosh (π * c * t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
    have e1 : cexp ((1 / 2 + c * t * I) * (z + π * I))
        = cexp ((1 / 2 + c * t * I) * z) * (I * cexp (-(π * c * t))) := by
      have : (1 / 2 + (c : ℂ) * t * I) * (z + π * I)
          = (1 / 2 + c * t * I) * z + (π / 2 * I + -(π * c * t)) := by
        linear_combination (c * t * π : ℂ) * Complex.I_sq
      rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    have e2 : cexp ((1 / 2 + c * t * I) * (z - π * I))
        = cexp ((1 / 2 + c * t * I) * z) * (-I * cexp (π * c * t)) := by
      have : (1 / 2 + (c : ℂ) * t * I) * (z - π * I)
          = (1 / 2 + c * t * I) * z + (-(π / 2 * I) + π * c * t) := by
        linear_combination (-(c * t * π) : ℂ) * Complex.I_sq
      rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
        Complex.inv_I]
    have e3 : cexp (π * c * t) + cexp (-(π * c * t)) = 2 * ((Real.cosh (π * c * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cosh, Complex.cosh]
      push_cast
      ring
    rw [idealIntegrand, idealIntegrand, e1, e2]
    calc _ = gam t * ((Real.cosh (π * c * t) : ℝ) : ℂ)⁻¹ * cexp ((1 / 2 + c * t * I) * z) * I *
          (cexp (π * c * t) + cexp (-(π * c * t))) := by ring
      _ = _ := by
          rw [e3]
          field_simp
  rw [idealGas, idealGas, ← mul_sub, ← integral_sub hi1 hi2]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  generalize (∫ t : ℝ, gam t * cexp ((1 / 2 + c * t * I) * z)) = J
  have h4 : (4 * π : ℂ)⁻¹ * 2 = (2 * π : ℂ)⁻¹ := by
    field_simp
    norm_num
  linear_combination (I * J) * h4

/-- Mellin inversion of the Gamma function on the line `Re = 1/2`. -/
lemma gam_inversion (c u : ℝ) :
    (2 * π : ℂ)⁻¹ * ∫ t : ℝ, gam t * cexp ((1 / 2 + c * t * I) * u) =
      cexp ((1 - c) * u / 2) * cexp (-cexp (-c * u)) := by
  set f : ℝ → ℂ := fun x => ((Real.exp (-x) : ℝ) : ℂ) with hf
  have hG : ∀ t : ℝ, mellin f (((1 / 2 : ℝ) : ℂ) + t * I) = gam t := by
    intro t
    rw [gam, Complex.Gamma_eq_integral (by simp), Complex.GammaIntegral_eq_mellin]
  have h1 : MellinConvergent f ((1 / 2 : ℝ) : ℂ) := by
    have h := Complex.GammaIntegral_convergent (s := ((1 / 2 : ℝ) : ℂ)) (by simp)
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [hf, smul_eq_mul]
    ring
  have h2 : Complex.VerticalIntegrable (mellin f) (1 / 2) := by
    unfold Complex.VerticalIntegrable
    simp_rw [hG]
    refine Integrable.mono' ((integrable_exp_neg_mul_abs (β := π / 2) (by positivity)).const_mul 3)
      continuous_gam.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    exact norm_gam_le t
  have h3 := mellinInv_mellin_eq (1 / 2) f (Real.exp_pos (-c * u)) h1 h2 (by
    simp only [hf]
    fun_prop)
  rw [mellinInv] at h3
  simp_rw [hG] at h3
  have h4 : ∀ t : ℝ, ((Real.exp (-c * u) : ℝ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + t * I)) • gam t
      = cexp (-((1 - c) * u / 2)) * (gam t * cexp ((1 / 2 + c * t * I) * u)) := by
    intro t
    have h5 : ((Real.exp (-c * u) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    rw [Complex.cpow_def_of_ne_zero h5, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp,
      smul_eq_mul, mul_left_comm, ← Complex.exp_add, mul_comm (gam t)]
    congr 2
    push_cast
    ring
  simp_rw [h4] at h3
  rw [integral_const_mul] at h3
  have h6 : f (Real.exp (-c * u)) = cexp (-cexp (-c * u)) := by
    simp only [hf]
    push_cast
    rfl
  rw [h6, Complex.real_smul] at h3
  rw [← h3]
  have h7 : cexp ((1 - c) * u / 2) * cexp (-((1 - c) * u / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  push_cast
  linear_combination (-(2 * π : ℂ)⁻¹ * ∫ t : ℝ, gam t * cexp ((1 / 2 + c * t * I) * u)) * h7

/-- Identity theorem on the strip `|Im z| < b`: a holomorphic function that vanishes on the real axis
vanishes on the strip. -/
lemma eq_zero_of_real_axis {b : ℝ} (hb : 0 < b) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {z : ℂ | |z.im| < b}) (h0 : ∀ u : ℝ, G (u : ℂ) = 0) :
    ∀ z : ℂ, |z.im| < b → G z = 0 := by
  have hopen : IsOpen {z : ℂ | |z.im| < b} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hconv : Convex ℝ {z : ℂ | |z.im| < b} := by
    have h : {z : ℂ | |z.im| < b} = Complex.imLm ⁻¹' (Ioo (-b) b) := by
      ext z
      simp [abs_lt]
    rw [h]
    exact (convex_Ioo (-b) b).linear_preimage Complex.imLm
  have hA : AnalyticOnNhd ℂ G {z : ℂ | |z.im| < b} := hG.analyticOnNhd hopen
  have hm : ((0 : ℝ) : ℂ) ∈ {z : ℂ | |z.im| < b} := by simp [hb]
  have ht : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] 0) (𝓝[≠] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  have hfreq : ∃ᶠ z in 𝓝[≠] ((0 : ℝ) : ℂ), G z = 0 :=
    ht.frequently (Eventually.of_forall h0).frequently
  exact fun z hz => hA.eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconv.isPreconnected hm hfreq hz

/-- The ideal gas obeys the law of one droplet exactly: with `z = log(-h)` and barrier `w = e^(-cz)`
the difference `F_0 - F_meta` is `i e^((1-c)z/2) e^(-w)`. -/
lemma idealGas_jump {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : |z.im| < π / (2 * c)) :
    idealGas c (z + π * I) - idealGas c (z - π * I) =
      I * (cexp ((1 - c) * z / 2) * cexp (-cexp (-c * z))) := by
  have hb : 0 < π / (2 * c) := by positivity
  have hdiff : DifferentiableOn ℂ (fun z => idealGas c (z + π * I) - idealGas c (z - π * I) -
      I * (cexp ((1 - c) * z / 2) * cexp (-cexp (-c * z)))) {z : ℂ | |z.im| < π / (2 * c)} := by
    intro z hz
    have hz' : |z.im| < π / (2 * c) := hz
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hz'
    have him1 : (z + π * I).im = z.im + π := by simp
    have him2 : (z - π * I).im = z.im - π := by simp
    have h1 : DifferentiableAt ℂ (fun z => idealGas c (z + π * I)) z := by
      refine DifferentiableAt.comp z (g := idealGas c) (f := fun z : ℂ => z + π * I)
        (differentiableAt_idealGas hc ?_) (by fun_prop)
      rw [him1, abs_lt]
      constructor <;> linarith [Real.pi_pos]
    have h2 : DifferentiableAt ℂ (fun z => idealGas c (z - π * I)) z := by
      refine DifferentiableAt.comp z (g := idealGas c) (f := fun z : ℂ => z - π * I)
        (differentiableAt_idealGas hc ?_) (by fun_prop)
      rw [him2, abs_lt]
      constructor <;> linarith [Real.pi_pos]
    have h3 : DifferentiableAt ℂ
        (fun z : ℂ => I * (cexp ((1 - c) * z / 2) * cexp (-cexp (-c * z)))) z := by fun_prop
    exact ((h1.sub h2).sub h3).differentiableWithinAt
  have h := eq_zero_of_real_axis hb hdiff (fun u => by
    show idealGas c (u + π * I) - idealGas c (u - π * I) -
      I * (cexp ((1 - c) * u / 2) * cexp (-cexp (-c * u))) = 0
    rw [idealGas_sub hc (z := (u : ℂ)) (by simpa using hb), gam_inversion c u, sub_self]) z hz
  exact sub_eq_zero.1 h

/-- Power bound of the ideal gas in the open strip, up to its boundary. -/
lemma idealGas_bound {c : ℝ} (hc : 1 ≤ c) :
    ∃ B : ℝ, ∀ ζ : ℂ, |ζ.im| < π + π / (2 * c) → ζ.re < 0 →
      ‖idealGas c ζ‖ ≤ B * Real.exp ζ.re ^ (-((c - 1) / 2)) := by
  have hc0 : 0 < c := by linarith
  set B₀ : ℝ := (4 * π)⁻¹ * (6 * ∫ t : ℝ, Real.exp (-(π / 2) * |t|)) with hB₀
  have hint : 0 ≤ ∫ t : ℝ, Real.exp (-(π / 2) * |t|) :=
    integral_nonneg fun t => (Real.exp_pos _).le
  have hB₀0 : 0 ≤ B₀ := by positivity
  -- inside `|Im ζ| ≤ π`
  have hin : ∀ ζ : ℂ, |ζ.im| ≤ π → ζ.re < 0 → ‖idealGas c ζ‖ ≤ B₀ := by
    intro ζ h1 h2
    have h3 : ‖∫ t : ℝ, idealIntegrand c ζ t‖ ≤ ∫ t : ℝ, 6 * Real.exp (-(π / 2) * |t|) := by
      refine norm_integral_le_of_norm_le
        ((integrable_exp_neg_mul_abs (by positivity)).const_mul 6) (ae_of_all _ fun t => ?_)
      refine (norm_idealIntegrand_le hc0 ζ t).trans ?_
      have h4 : Real.exp (ζ.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h5 : Real.exp (-(π / 2 + c * (π - |ζ.im|)) * |t|) ≤ Real.exp (-(π / 2) * |t|) := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
        have : 0 ≤ c * (π - |ζ.im|) := mul_nonneg hc0.le (by linarith)
        linarith
      calc 6 * Real.exp (ζ.re / 2) * Real.exp (-(π / 2 + c * (π - |ζ.im|)) * |t|)
          ≤ 6 * 1 * Real.exp (-(π / 2) * |t|) :=
            mul_le_mul (by linarith) h5 (Real.exp_pos _).le (by norm_num)
        _ = 6 * Real.exp (-(π / 2) * |t|) := by ring
    rw [idealGas, norm_mul, hB₀, ← integral_const_mul]
    refine mul_le_mul (le_of_eq ?_) h3 (norm_nonneg _) (by positivity)
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  -- the droplet term is bounded up to the boundary of the strip
  have hJ : ∀ z : ℂ, |z.im| < π / (2 * c) →
      ‖I * (cexp ((1 - c) * z / 2) * cexp (-cexp (-c * z)))‖ ≤ Real.exp z.re ^ (-((c - 1) / 2)) := by
    intro z hz
    have e1 : (((1 : ℂ) - c) * z / 2).re = z.re * (-((c - 1) / 2)) := by
      have : ((1 : ℂ) - c) * z / 2 = (((1 - c) / 2 : ℝ) : ℂ) * z := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
      ring
    have e2 : 0 ≤ (cexp (-c * z)).re := by
      have h1 : (-(c : ℂ) * z).im = -(c * z.im) := by simp
      rw [Complex.exp_re, h1, Real.cos_neg]
      have h2 : |c * z.im| < π / 2 := by
        rw [abs_mul, abs_of_pos hc0]
        calc c * |z.im| < c * (π / (2 * c)) := mul_lt_mul_of_pos_left hz hc0
          _ = π / 2 := by field_simp
      exact mul_nonneg (Real.exp_pos _).le
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 h2).1], (abs_lt.1 h2).2⟩).le
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, e1,
      Complex.neg_re, ← Real.exp_mul]
    calc _ ≤ Real.exp (z.re * (-((c - 1) / 2))) * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
      _ = _ := mul_one _
  have hpow : ∀ x : ℝ, x < 0 → 1 ≤ Real.exp x ^ (-((c - 1) / 2)) := by
    intro x hx
    rw [← Real.exp_mul]
    refine Real.one_le_exp ?_
    nlinarith
  have hsmall : π / (2 * c) ≤ π / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith)
  refine ⟨B₀ + 1, fun ζ h1 h2 => ?_⟩
  have hP := hpow ζ.re h2
  have hfin : ∀ x y : ℝ, x ≤ B₀ → y ≤ Real.exp ζ.re ^ (-((c - 1) / 2)) →
      x + y ≤ (B₀ + 1) * Real.exp ζ.re ^ (-((c - 1) / 2)) := by
    intro x y hx hy
    have := mul_le_mul_of_nonneg_left hP hB₀0
    linarith
  by_cases h3 : |ζ.im| ≤ π
  · have h := hfin ‖idealGas c ζ‖ 0 (hin ζ h3 h2) (by linarith)
    linarith
  · rw [not_le] at h3
    obtain ⟨h4, h5⟩ := abs_lt.1 h1
    rcases lt_abs.1 h3 with h6 | h6
    · -- `π < Im ζ`
      have him : (ζ - π * I).im = ζ.im - π := by simp
      have hre : (ζ - π * I).re = ζ.re := by simp
      have hz : |(ζ - π * I).im| < π / (2 * c) := by
        rw [him, abs_lt]
        constructor <;> linarith [show 0 < π / (2 * c) by positivity]
      have h7 := idealGas_jump hc0 hz
      have e : ζ - π * I + π * I = ζ := by ring
      rw [e] at h7
      have him2 : (ζ - π * I - π * I).im = ζ.im - 2 * π := by simp; ring
      have hre2 : (ζ - π * I - π * I).re = ζ.re := by simp
      have h8 := hin (ζ - π * I - π * I) (by
        rw [him2, abs_le]
        constructor <;> linarith [Real.pi_pos]) (by rw [hre2]; exact h2)
      have h9 := hJ _ hz
      rw [hre, ← h7] at h9
      have h10 : ‖idealGas c ζ‖ ≤ ‖idealGas c (ζ - π * I - π * I)‖ +
          ‖idealGas c ζ - idealGas c (ζ - π * I - π * I)‖ := by
        have := norm_add_le (idealGas c (ζ - π * I - π * I))
          (idealGas c ζ - idealGas c (ζ - π * I - π * I))
        rwa [add_sub_cancel] at this
      exact h10.trans (hfin _ _ h8 h9)
    · -- `Im ζ < -π`
      have him : (ζ + π * I).im = ζ.im + π := by simp
      have hre : (ζ + π * I).re = ζ.re := by simp
      have hz : |(ζ + π * I).im| < π / (2 * c) := by
        rw [him, abs_lt]
        constructor <;> linarith [show 0 < π / (2 * c) by positivity]
      have h7 := idealGas_jump hc0 hz
      have e : ζ + π * I - π * I = ζ := by ring
      rw [e] at h7
      have him2 : (ζ + π * I + π * I).im = ζ.im + 2 * π := by simp; ring
      have hre2 : (ζ + π * I + π * I).re = ζ.re := by simp
      have h8 := hin (ζ + π * I + π * I) (by
        rw [him2, abs_le]
        constructor <;> linarith [Real.pi_pos]) (by rw [hre2]; exact h2)
      have h9 := hJ _ hz
      rw [hre, ← h7] at h9
      have h10 : ‖idealGas c ζ‖ ≤ ‖idealGas c (ζ + π * I + π * I)‖ +
          ‖idealGas c (ζ + π * I + π * I) - idealGas c ζ‖ := by
        have := norm_sub_le (idealGas c (ζ + π * I + π * I))
          (idealGas c (ζ + π * I + π * I) - idealGas c ζ)
        rwa [sub_sub_cancel] at this
      exact h10.trans (hfin _ _ h8 h9)

/-- For the ideal gas `D = Y` exactly, with `s = (3d-2)/(2(d-1))`, `C = K = w₀ = 1` and `r = 0`, as long
as `|arg w| < π/2`. -/
lemma jump_idealGas {d : ℝ} (hd : 1 < d) {ρ ϑ : ℝ} (hρ : 0 < ρ) (hϑ : |(d - 1) * ϑ| < π / 2) :
    jump d 1 (idealGas (d - 1)) ρ ϑ =
      activity 1 ((3 * d - 2) / (2 * (d - 1))) 0 (barrier d 1 ρ ϑ) := by
  have hc : 0 < d - 1 := by linarith
  set z : ℂ := (Real.log ρ : ℂ) - ϑ * I with hz
  have hzim : z.im = -ϑ := by simp [hz]
  have hz1 : |z.im| < π / (2 * (d - 1)) := by
    rw [hzim, abs_neg, lt_div_iff₀ (by positivity)]
    rw [abs_mul, abs_of_pos hc] at hϑ
    linarith
  have e1 : (Real.log ρ : ℂ) - (π + ϑ) * I = z - π * I := by rw [hz]; ring
  have e2 : (Real.log ρ : ℂ) + (π - ϑ) * I = z + π * I := by rw [hz]; ring
  have hw : barrier d 1 ρ ϑ = cexp (-((d - 1 : ℝ) : ℂ) * z) := by
    rw [barrier, one_mul, Real.rpow_def_of_pos hρ, Complex.ofReal_exp, ← Complex.exp_add, hz]
    congr 1
    push_cast
    ring
  have hlog : Complex.log (barrier d 1 ρ ϑ) = -((d - 1 : ℝ) : ℂ) * z := by
    have him : (-((d - 1 : ℝ) : ℂ) * z).im = (d - 1) * ϑ := by
      rw [← Complex.ofReal_neg, Complex.im_ofReal_mul, hzim]
      ring
    rw [hw, Complex.log_exp]
    · rw [him]; linarith [(abs_lt.1 hϑ).1, Real.pi_pos]
    · rw [him]; linarith [(abs_lt.1 hϑ).2, Real.pi_pos]
  have hwne : barrier d 1 ρ ϑ ≠ 0 := by rw [hw]; exact Complex.exp_ne_zero _
  have hpow : barrier d 1 ρ ϑ ^ (((3 * d - 2) / (2 * (d - 1)) : ℝ) : ℂ)
      = cexp (-(d : ℂ) * z) * cexp ((1 - ((d - 1 : ℝ) : ℂ)) * z / 2) := by
    rw [Complex.cpow_def_of_ne_zero hwne, hlog, ← Complex.exp_add]
    congr 1
    have hc' : ((d : ℂ) - 1) ≠ 0 := by
      have : ((d - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      push_cast at this
      exact this
    push_cast
    field_simp
    ring
  have hfac : ((1 * ρ ^ (-d) : ℝ) : ℂ) * cexp ((d * ϑ : ℝ) * I) = cexp (-(d : ℂ) * z) := by
    rw [one_mul, Real.rpow_def_of_pos hρ, Complex.ofReal_exp, ← Complex.exp_add, hz]
    congr 1
    push_cast
    ring
  have hj := idealGas_jump hc hz1
  rw [jump, e1, e2, hfac, activity, hpow]
  have h2 : idealGas (d - 1) (z - π * I) - idealGas (d - 1) (z + π * I)
      = -(I * (cexp ((1 - ((d - 1 : ℝ) : ℂ)) * z / 2) * cexp (-cexp (-((d - 1 : ℝ) : ℂ) * z)))) := by
    rw [← hj]; ring
  rw [h2, ← hw]
  simp only [Pi.zero_apply, Complex.ofReal_one]
  ring

/-- **The assumptions of the corollary, for given `d` and `Δ`:** there is a free energy `F` that is
holomorphic and bounded by a power of `1/|h|` in the sector `|arg h| < π (Δ - 1/2)` at small `|h|`, and
obeys the law of one droplet for `|arg h|` near `π + π/(2(d-1))`, with some activity
`Y = i C w^s e^(-w) (1 + r)`, `r → 0`. -/
def Admissible (d Δ : ℝ) : Prop :=
  ∃ (s κ C ε W w₀ K h₀ B p : ℝ) (b₁ : ℂ) (r F : ℂ → ℂ),
    0 < κ ∧ 0 < C ∧ b₁ ≠ 0 ∧ 0 < ε ∧ 0 < w₀ ∧ 0 < K ∧ 0 < h₀ ∧ 0 ≤ p ∧
    DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < π * (Δ - 1 / 2) ∧ ζ.re < Real.log h₀} ∧
    (∀ ζ : ℂ, |ζ.im| < π * (Δ - 1 / 2) → ζ.re < Real.log h₀ →
      ‖F ζ‖ ≤ B * Real.exp ζ.re ^ (-p)) ∧
    (∀ δ > 0, ∃ W', ∀ w ∈ nearImag ε W, W' < ‖w‖ → ‖r w‖ < δ) ∧
    (∀ δ > 0, ∃ h₁ > 0, ∀ ρ ϑ : ℝ, 0 < ρ → ρ < h₁ → |(d - 1) * ϑ - π / 2| < ε →
      ‖activity C s r (barrier d w₀ ρ ϑ)‖ ≤ ‖barrier d w₀ ρ ϑ‖ ^ (-κ) →
      ‖jump d K F ρ ϑ / activity C s r (barrier d w₀ ρ ϑ) - b₁‖ < δ)

/-- **The bound on the gap exponent is optimal.** For `d ≥ 2` the assumptions of the corollary can be
met if and only if `Δ ≤ 3/2 + 1/(2(d-1))`. The bound is attained by the ideal gas of critical
droplets, `idealGas`. -/
theorem gap_exponent_optimal {d Δ : ℝ} (hd : 2 ≤ d) :
    Admissible d Δ ↔ Δ ≤ 3 / 2 + 1 / (2 * (d - 1)) := by
  constructor
  · rintro ⟨s, κ, C, ε, W, w₀, K, h₀, B, p, b₁, r, F, hκ, hC, hb, hε, hw₀, hK, hh₀, hp, hF, hbd,
      hr0, hlaw⟩
    exact gap_exponent_le (by linarith) hκ hC hb hε hw₀ hK hh₀ hp hF hbd hr0 hlaw
  · intro hΔ
    have hc : 1 ≤ d - 1 := by linarith
    have hc0 : 0 < d - 1 := by linarith
    have hstrip : π * (Δ - 1 / 2) ≤ π + π / (2 * (d - 1)) := by
      calc π * (Δ - 1 / 2) ≤ π * (3 / 2 + 1 / (2 * (d - 1)) - 1 / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
        _ = π + π / (2 * (d - 1)) := by ring
    obtain ⟨B, hB⟩ := idealGas_bound hc
    refine ⟨(3 * d - 2) / (2 * (d - 1)), 1, 1, π / 4, 0, 1, 1, 1, B, (d - 1 - 1) / 2, 1, 0,
      idealGas (d - 1), one_pos, one_pos, one_ne_zero, by positivity, one_pos, one_pos, one_pos,
      by linarith, ?_, ?_, ?_, ?_⟩
    · rintro ζ ⟨h1, _⟩
      exact (differentiableAt_idealGas hc0 (h1.trans_le hstrip)).differentiableWithinAt
    · intro ζ h1 h2
      rw [Real.log_one] at h2
      exact hB ζ (h1.trans_le hstrip) h2
    · intro δ hδ
      exact ⟨0, fun w _ _ => by simpa using hδ⟩
    · intro δ hδ
      refine ⟨1, one_pos, fun ρ ϑ hρ hρ1 hϑ hY => ?_⟩
      obtain ⟨hϑ1, hϑ2⟩ := abs_lt.1 hϑ
      -- modulus and real part of the barrier
      have hP : 1 < ρ ^ (-(d - 1)) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hρ hρ1 (by linarith)
      have hwn : ‖barrier d 1 ρ ϑ‖ = ρ ^ (-(d - 1)) := by
        rw [barrier, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have hwre : (barrier d 1 ρ ϑ).re = ρ ^ (-(d - 1)) * Real.cos ((d - 1) * ϑ) := by
        rw [barrier, one_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have hnorm := norm_activity 1 ((3 * d - 2) / (2 * (d - 1))) one_pos 0 (barrier d 1 ρ ϑ)
      simp only [Pi.zero_apply, add_zero, norm_one, mul_one, one_mul] at hnorm
      have hs : 0 ≤ (3 * d - 2) / (2 * (d - 1)) := div_nonneg (by linarith) (by linarith)
      -- the law refers to `arg w < π/2` only
      have hlt : (d - 1) * ϑ < π / 2 := by
        by_contra hcon
        rw [not_lt] at hcon
        have h1 : Real.cos ((d - 1) * ϑ) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hcon (by linarith [Real.pi_pos])
        have h2 : (barrier d 1 ρ ϑ).re ≤ 0 := by
          rw [hwre]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
        have h3 : 1 ≤ ‖activity 1 ((3 * d - 2) / (2 * (d - 1))) 0 (barrier d 1 ρ ϑ)‖ := by
          rw [hnorm, hwn]
          exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hP.le hs)
            (Real.one_le_exp (by linarith))
        have h4 : ‖barrier d 1 ρ ϑ‖ ^ (-1 : ℝ) < 1 := by
          rw [hwn]
          exact Real.rpow_lt_one_of_one_lt_of_neg hP (by norm_num)
        linarith
      have habs : |(d - 1) * ϑ| < π / 2 := by
        rw [abs_lt]
        constructor <;> linarith [Real.pi_pos]
      have hne : activity 1 ((3 * d - 2) / (2 * (d - 1))) 0 (barrier d 1 ρ ϑ) ≠ 0 := by
        rw [← norm_pos_iff, hnorm, hwn]
        positivity
      rw [jump_idealGas (by linarith) hρ habs, div_self hne, sub_self, norm_zero]
      exact hδ

/-! ### The ideal gas as an integral over the sizes, Eq. (F2) of the paper -/

/-- Eq. (F2): `F(h) = (h/2π) ∫_0^∞ x^(-d/2) exp (-x^(1-d)) / (x + h) dx`. -/
noncomputable def sizeGas (d : ℝ) (h : ℂ) : ℂ :=
  h / (2 * π) * ∫ x in Ioi (0 : ℝ), ((x ^ (-d / 2) * Real.exp (-x ^ (1 - d)) : ℝ) : ℂ) / (x + h)

/-- The Beta integral on the line: `∫ e^(sv) / (1 + e^v) dv = π / sin (π s)` for `0 < Re s < 1`. -/
lemma integral_exp_div_one_add {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    ∫ v : ℝ, cexp (s * v) / (1 + cexp v) = π / Complex.sin (π * s) := by
  have hb : Complex.betaIntegral s (1 - s) = π / Complex.sin (π * s) := by
    have h2 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := s) (t := 1 - s) h0 (by simpa using h1)
    rw [add_sub_cancel, Complex.Gamma_one, one_mul, Complex.Gamma_mul_Gamma_one_sub] at h2
    exact h2.symm
  rw [← hb, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← Real.range_sigmoid, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt) Real.sigmoid_injective.injOn,
    Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  beta_reduce
  -- all factors as exponentials
  set A : ℝ := Real.log (1 + Real.exp v) with hA
  have hp : 0 < 1 + Real.exp v := by positivity
  have eA : Real.exp A = 1 + Real.exp v := Real.exp_log hp
  have e1 : Real.sigmoid v = Real.exp (v - A) := by
    rw [Real.sigmoid_def, Real.exp_sub, eA, Real.exp_neg]; field_simp; ring
  have e2 : 1 - Real.sigmoid v = Real.exp (-A) := by
    rw [e1, Real.exp_sub, Real.exp_neg, eA]; field_simp; ring
  have e3 : (1 : ℂ) - ((Real.sigmoid v : ℝ) : ℂ) = ((Real.exp (-A) : ℝ) : ℂ) := by
    rw [← e2]; push_cast; ring
  have hcp : ∀ (y : ℝ) (z : ℂ), ((Real.exp y : ℝ) : ℂ) ^ z = cexp (y * z) := fun y z => by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos y).ne'),
      ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]
  rw [e3, e2, e1, hcp, hcp, ← Real.exp_add, abs_of_pos (Real.exp_pos _), Complex.real_smul, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  have e4 : (1 : ℂ) + cexp v = cexp A := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, eA]; push_cast; rfl
  rw [e4, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- `|e^u + e^ζ| ≥ cos (Im ζ / 2) (e^u + e^(Re ζ))`. -/
lemma norm_exp_add_exp_ge {ζ : ℂ} (hζ : |ζ.im| < π) (u : ℝ) :
    Real.cos (ζ.im / 2) * (Real.exp u + Real.exp ζ.re) ≤ ‖cexp u + cexp ζ‖ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hζ
  have hc : 0 < Real.cos (ζ.im / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h3 : ‖cexp u + cexp ζ‖ ^ 2 = (Real.exp u + Real.exp ζ.re * Real.cos ζ.im) ^ 2 +
      (Real.exp ζ.re * Real.sin ζ.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_re, Complex.exp_im]
    ring
  have h4 : Real.cos (ζ.im / 2) ^ 2 = (1 + Real.cos ζ.im) / 2 := by
    rw [Real.cos_sq]; ring_nf
  have h5 := Real.sin_sq_add_cos_sq ζ.im
  have h6 : 0 ≤ (1 - Real.cos ζ.im) * (Real.exp u - Real.exp ζ.re) ^ 2 :=
    mul_nonneg (by linarith [Real.cos_le_one ζ.im]) (sq_nonneg _)
  have h7 : (Real.exp u + Real.exp ζ.re * Real.cos ζ.im) ^ 2 + (Real.exp ζ.re * Real.sin ζ.im) ^ 2 -
      (1 + Real.cos ζ.im) / 2 * (Real.exp u + Real.exp ζ.re) ^ 2 =
        (1 - Real.cos ζ.im) * (Real.exp u - Real.exp ζ.re) ^ 2 / 2 := by
    linear_combination Real.exp ζ.re ^ 2 * h5
  rw [h3, mul_pow, h4]
  linarith

lemma exp_add_exp_ne {ζ : ℂ} (hζ : |ζ.im| < π) (u : ℝ) : cexp u + cexp ζ ≠ 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hζ
  have hc : 0 < Real.cos (ζ.im / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact norm_pos_iff.1 ((mul_pos hc (by positivity)).trans_le (norm_exp_add_exp_ge hζ u))

lemma integrable_exp_half_div {m : ℝ} (hm : 0 < m) :
    Integrable fun u : ℝ => Real.exp (u / 2) / (Real.exp u + m) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_abs (β := 1 / 2) (by norm_num)).const_mul (1 + m⁻¹)) ?_
    (Eventually.of_forall fun u => ?_)
  · exact ((Real.continuous_exp.comp (continuous_id.div_const 2)).div
      (Real.continuous_exp.add continuous_const) fun u => (add_pos (Real.exp_pos u) hm).ne').aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have hm' : 0 < m⁻¹ := inv_pos.2 hm
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
      calc Real.exp (u / 2) / (Real.exp u + m) ≤ Real.exp (u / 2) / Real.exp u := by gcongr; linarith
        _ = 1 * Real.exp (-(1 / 2) * u) := by rw [← Real.exp_sub, one_mul]; congr 1; ring
        _ ≤ (1 + m⁻¹) * Real.exp (-(1 / 2) * u) := by gcongr; linarith
    · rw [abs_of_nonpos h]
      calc Real.exp (u / 2) / (Real.exp u + m) ≤ Real.exp (u / 2) / m := by
            gcongr; linarith [Real.exp_pos u]
        _ = m⁻¹ * Real.exp (-(1 / 2) * -u) := by rw [div_eq_inv_mul]; congr 2; ring
        _ ≤ (1 + m⁻¹) * Real.exp (-(1 / 2) * -u) := by gcongr; linarith

/-- The function `e^(su) / (e^u + e^ζ)` with `s = 1/2 + iτ`. -/
noncomputable def lineKernel (τ : ℝ) (ζ : ℂ) (u : ℝ) : ℂ := cexp ((1 / 2 + τ * I) * u) / (cexp u + cexp ζ)

lemma norm_exp_half_line (τ u : ℝ) : ‖cexp ((1 / 2 + τ * I) * u)‖ = Real.exp (u / 2) := by
  rw [Complex.norm_exp]; congr 1; simp; ring

lemma continuous_lineKernel (τ : ℝ) {ζ : ℂ} (hζ : |ζ.im| < π) : Continuous (lineKernel τ ζ) := by
  have h1 : Continuous fun u : ℝ => cexp ((1 / 2 + τ * I) * u) := by fun_prop
  have h2 : Continuous fun u : ℝ => cexp u + cexp ζ := by fun_prop
  exact h1.div h2 (exp_add_exp_ne hζ)

lemma norm_lineKernel_le (τ : ℝ) {ζ : ℂ} (hζ : |ζ.im| < π) (u : ℝ) :
    ‖lineKernel τ ζ u‖ ≤ (Real.cos (ζ.im / 2))⁻¹ * (Real.exp (u / 2) / (Real.exp u + Real.exp ζ.re)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hζ
  have hc : 0 < Real.cos (ζ.im / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [lineKernel, norm_div, norm_exp_half_line, inv_mul_eq_div, div_div]
  refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_
  rw [mul_comm]; exact norm_exp_add_exp_ge hζ u

lemma integrable_lineKernel (τ : ℝ) {ζ : ℂ} (hζ : |ζ.im| < π) : Integrable (lineKernel τ ζ) :=
  Integrable.mono' ((integrable_exp_half_div (Real.exp_pos ζ.re)).const_mul _)
    (continuous_lineKernel τ hζ).aestronglyMeasurable (Eventually.of_forall (norm_lineKernel_le τ hζ))

lemma hasDerivAt_lineKernel (τ : ℝ) {ζ : ℂ} (hζ : |ζ.im| < π) (u : ℝ) : HasDerivAt (fun ζ => lineKernel τ ζ u)
    (-(cexp ((1 / 2 + τ * I) * u) * cexp ζ) / (cexp u + cexp ζ) ^ 2) ζ := by
  have hne := exp_add_exp_ne hζ u
  have h1 : HasDerivAt (fun ζ => cexp u + cexp ζ) (cexp ζ) ζ := (Complex.hasDerivAt_exp ζ).const_add _
  refine ((hasDerivAt_const ζ (cexp ((1 / 2 + τ * I) * u))).div h1 hne).congr_deriv ?_
  rw [zero_mul, zero_sub]

lemma continuous_deriv_lineKernel (τ : ℝ) {ζ : ℂ} (hζ : |ζ.im| < π) :
    Continuous fun u : ℝ => -(cexp ((1 / 2 + τ * I) * u) * cexp ζ) / (cexp u + cexp ζ) ^ 2 := by
  have h1 : Continuous fun u : ℝ => -(cexp ((1 / 2 + τ * I) * u) * cexp ζ) := by fun_prop
  have h2 : Continuous fun u : ℝ => (cexp u + cexp ζ) ^ 2 := by fun_prop
  exact h1.div h2 fun u => pow_ne_zero 2 (exp_add_exp_ne hζ u)

/-- A bound of the derivative in a neighbourhood of a point of the strip. -/
lemma norm_deriv_lineKernel_le (τ : ℝ) {b r : ℝ} (hb : b < π) {ζ : ℂ} (h1 : |ζ.im| < b) (h2 : |ζ.re - r| < 1) (u : ℝ) :
    ‖-(cexp ((1 / 2 + τ * I) * u) * cexp ζ) / (cexp u + cexp ζ) ^ 2‖ ≤
      Real.exp (r + 1) / (Real.cos (b / 2) ^ 2 * Real.exp (r - 1)) *
        (Real.exp (u / 2) / (Real.exp u + Real.exp (r - 1))) := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans h1.le
  have hκ0 : 0 < Real.cos (b / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h3 : Real.cos (b / 2) ≤ Real.cos (ζ.im / 2) := by
    rw [← Real.cos_abs (ζ.im / 2), abs_div, abs_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have h4 : Real.exp (r - 1) ≤ Real.exp ζ.re := Real.exp_le_exp.2 (by linarith [(abs_lt.1 h2).1])
  have h5 : Real.cos (b / 2) * (Real.exp u + Real.exp (r - 1)) ≤ ‖cexp u + cexp ζ‖ := by
    refine le_trans ?_ (norm_exp_add_exp_ge (h1.trans hb) u)
    exact mul_le_mul h3 (by linarith) (by positivity) (hκ0.le.trans h3)
  have h6 : ‖cexp ζ‖ ≤ Real.exp (r + 1) := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (by linarith [(abs_lt.1 h2).2])
  rw [norm_div, norm_neg, norm_mul, norm_exp_half_line, norm_pow]
  generalize ‖cexp u + cexp ζ‖ = D at h5
  generalize ‖cexp ζ‖ = E at h6
  have hu := Real.exp_pos u
  have hm := Real.exp_pos (r - 1)
  have hM := Real.exp_pos (r + 1)
  have hh := Real.exp_pos (u / 2)
  generalize Real.exp u = U at *
  generalize Real.exp (r - 1) = m at *
  generalize Real.exp (r + 1) = M at *
  generalize Real.exp (u / 2) = H at *
  generalize Real.cos (b / 2) = κ at *
  have h7 : 0 < κ * (U + m) := by positivity
  calc H * E / D ^ 2 ≤ H * M / (κ * (U + m)) ^ 2 := by gcongr
    _ = M / κ ^ 2 * (H / (U + m)) * (U + m)⁻¹ := by field_simp
    _ ≤ M / κ ^ 2 * (H / (U + m)) * m⁻¹ := by gcongr; linarith
    _ = _ := by field_simp

/-- The integral of the kernel is holomorphic in the strip `|Im ζ| < π`. -/
lemma differentiableAt_integral_lineKernel (τ : ℝ) {ζ₁ : ℂ} (hζ₁ : |ζ₁.im| < π) :
    DifferentiableAt ℂ (fun ζ => ∫ u, lineKernel τ ζ u) ζ₁ := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hζ₁
  have hSo : IsOpen {ζ : ℂ | |ζ.im| < b ∧ |ζ.re - ζ₁.re| < 1} :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const)
  have hSm : {ζ : ℂ | |ζ.im| < b ∧ |ζ.re - ζ₁.re| < 1} ∈ 𝓝 ζ₁ := hSo.mem_nhds ⟨hb1, by simp⟩
  have hF1 : ∀ᶠ ζ in 𝓝 ζ₁, AEStronglyMeasurable (lineKernel τ ζ) volume := by
    filter_upwards [hSm] with ζ hζ
    exact (continuous_lineKernel τ (hζ.1.trans hb2)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ)
    (F := fun ζ u => lineKernel τ ζ u) (x₀ := ζ₁) hSm hF1 (integrable_lineKernel τ hζ₁)
    (continuous_deriv_lineKernel τ hζ₁).aestronglyMeasurable
    (Eventually.of_forall fun u ζ hζ => norm_deriv_lineKernel_le τ hb2 hζ.1 hζ.2 u)
    ((integrable_exp_half_div (Real.exp_pos (ζ₁.re - 1))).const_mul _)
    (Eventually.of_forall fun u ζ hζ => hasDerivAt_lineKernel τ (hζ.1.trans hb2) u)).2.differentiableAt

/-- **The integral over the sizes for one power**: `∫ e^(su) / (e^u + e^ζ) du = e^((s-1)ζ) π / cosh (π τ)`,
`s = 1/2 + iτ`, in the strip `|Im ζ| < π`. -/
lemma integral_lineKernel (τ : ℝ) {ζ : ℂ} (hζ : |ζ.im| < π) :
    ∫ u, lineKernel τ ζ u = cexp ((-1 / 2 + τ * I) * ζ) * (π / ((Real.cosh (π * τ) : ℝ) : ℂ)) := by
  have hsin : Complex.sin (π * (1 / 2 + τ * I)) = ((Real.cosh (π * τ) : ℝ) : ℂ) := by
    have e : (π : ℂ) * (1 / 2 + τ * I) = ((π * τ : ℝ) : ℂ) * I + π / 2 := by push_cast; ring
    rw [e, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hreal : ∀ r : ℝ, (∫ u, lineKernel τ r u) -
      cexp ((-1 / 2 + τ * I) * r) * (π / ((Real.cosh (π * τ) : ℝ) : ℂ)) = 0 := by
    intro r
    have h1 := integral_exp_div_one_add (s := 1 / 2 + τ * I) (by simp) (by simp; norm_num)
    rw [hsin] at h1
    rw [← h1, ← integral_const_mul, ← integral_add_right_eq_self _ r, sub_eq_zero]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    beta_reduce
    have e1 : cexp ((v + r : ℝ) : ℂ) + cexp r = cexp r * (1 + cexp v) := by
      push_cast; rw [Complex.exp_add]; ring
    have e2 : (1 : ℂ) + cexp v ≠ 0 := by
      have h2 : (1 : ℂ) + cexp v = ((1 + Real.exp v : ℝ) : ℂ) := by push_cast; rfl
      rw [h2]; exact_mod_cast (by positivity : (0 : ℝ) < 1 + Real.exp v).ne'
    rw [lineKernel, e1, mul_div_assoc', ← Complex.exp_add, div_eq_div_iff (mul_ne_zero (Complex.exp_ne_zero _) e2) e2,
      ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  refine sub_eq_zero.1 (eq_zero_of_real_axis Real.pi_pos (G := fun ζ => (∫ u, lineKernel τ ζ u) -
    cexp ((-1 / 2 + τ * I) * ζ) * (π / ((Real.cosh (π * τ) : ℝ) : ℂ))) (fun ζ hζ => ?_) hreal ζ hζ)
  exact ((differentiableAt_integral_lineKernel τ hζ).sub (by fun_prop)).differentiableWithinAt

/-- The weight of the size `x = e^u` in Eq. (F2) as an integral over powers of `x` (Mellin inversion of `Γ`). -/
lemma size_weight {d : ℝ} (ζ : ℂ) (u : ℝ) :
    |Real.exp u| • (((Real.exp u ^ (-d / 2) * Real.exp (-Real.exp u ^ (1 - d)) : ℝ) : ℂ) / (((Real.exp u : ℝ) : ℂ) + cexp ζ)) =
      ∫ t : ℝ, (2 * π : ℂ)⁻¹ * (gam t * lineKernel ((d - 1) * t) ζ u) := by
  have h1 := gam_inversion (d - 1) u
  have h2 : ((Real.exp u * (Real.exp u ^ (-d / 2) * Real.exp (-Real.exp u ^ (1 - d))) : ℝ) : ℂ) =
      cexp ((1 - (d - 1 : ℝ)) * u / 2) * cexp (-cexp (-(d - 1 : ℝ) * u)) := by
    have e1 : Real.exp u * Real.exp u ^ (-d / 2) = Real.exp ((1 - (d - 1)) * u / 2) := by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp u ^ (1 - d) = Real.exp (-(d - 1) * u) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [← mul_assoc, e1, e2]; push_cast; rfl
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, mul_div_assoc', ← Complex.ofReal_mul, h2, ← h1,
    mul_div_assoc, ← integral_div, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  have e3 : (((d - 1) * t : ℝ) : ℂ) = ((d - 1 : ℝ) : ℂ) * t := Complex.ofReal_mul _ _
  rw [lineKernel, e3, Complex.ofReal_exp, mul_div_assoc]

/-- The order of the integrations over the size and over `t` can be changed. -/
lemma integrable_size_kernel (c : ℝ) {ζ : ℂ} (hζ : |ζ.im| < π) :
    Integrable (fun q : ℝ × ℝ => (2 * π : ℂ)⁻¹ * (gam q.2 * lineKernel (c * q.2) ζ q.1)) (volume.prod volume) := by
  have hcos : 0 < Real.cos (ζ.im / 2) := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hζ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcontk : Continuous fun q : ℝ × ℝ => (2 * π : ℂ)⁻¹ * (gam q.2 * lineKernel (c * q.2) ζ q.1) := by
    have h1 : Continuous fun q : ℝ × ℝ => cexp ((1 / 2 + ((c * q.2 : ℝ) : ℂ) * I) * q.1) := by fun_prop
    have h2 : Continuous fun q : ℝ × ℝ => cexp (q.1 : ℂ) + cexp ζ := by fun_prop
    exact continuous_const.mul ((continuous_gam.comp continuous_snd).mul (h1.div h2 fun q => exp_add_exp_ne hζ q.1))
  have hg : Integrable fun t : ℝ => 3 * Real.exp (-(π / 2) * |t|) :=
    (integrable_exp_neg_mul_abs (by positivity)).const_mul 3
  have hk := (integrable_exp_half_div (Real.exp_pos ζ.re)).const_mul (Real.cos (ζ.im / 2))⁻¹
  refine Integrable.mono' (hk.mul_prod hg) hcontk.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  have h1 := norm_gam_le q.2
  have h2 := norm_lineKernel_le (c * q.2) hζ q.1
  have h3 : ‖(2 * π : ℂ)⁻¹‖ ≤ 1 := by
    have e : (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  rw [norm_mul, norm_mul]
  calc ‖(2 * π : ℂ)⁻¹‖ * (‖gam q.2‖ * ‖lineKernel (c * q.2) ζ q.1‖)
      ≤ 1 * (3 * Real.exp (-(π / 2) * |q.2|) *
          ((Real.cos (ζ.im / 2))⁻¹ * (Real.exp (q.1 / 2) / (Real.exp q.1 + Real.exp ζ.re)))) :=
        mul_le_mul h3 (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
    _ = _ := by ring

/-- **The printed function is the ideal gas.** For every real `d` and `|arg h| < π`, `h = e^ζ`, Eq. (F2) converges, and
its value is `idealGas (d - 1) ζ`. For `d > 1` the function `idealGas (d - 1)` is therefore the analytic continuation of the function (F2) to the sector
`|arg h| < π + π/(2(d-1))`. -/
theorem idealGas_eq_sizeGas (d : ℝ) {ζ : ℂ} (hζ : |ζ.im| < π) :
    IntegrableOn (fun x : ℝ => ((x ^ (-d / 2) * Real.exp (-x ^ (1 - d)) : ℝ) : ℂ) / (x + cexp ζ)) (Ioi 0) ∧
      idealGas (d - 1) ζ = sizeGas d (cexp ζ) := by
  -- the variable `x = e^u`
  have himg : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]
  have hder : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp u) univ u := fun u _ =>
    (Real.hasDerivAt_exp u).hasDerivWithinAt
  have hint := integrable_size_kernel (d - 1) hζ
  constructor
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hder Real.exp_injective.injOn,
      integrableOn_univ]
    exact hint.integral_prod_left.congr (Eventually.of_forall fun u => (size_weight ζ u).symm)
  · rw [sizeGas, ← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hder Real.exp_injective.injOn,
      Measure.restrict_univ, integral_congr_ae (Eventually.of_forall (size_weight ζ)), integral_integral_swap hint,
      idealGas, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [integral_const_mul, integral_const_mul, integral_lineKernel _ hζ, idealIntegrand]
    have hcosh : ((Real.cosh (π * (d - 1) * t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have e1 : cexp ((1 / 2 + (d - 1 : ℝ) * t * I) * ζ) =
        cexp ζ * cexp ((-1 / 2 + (((d - 1) * t : ℝ) : ℂ) * I) * ζ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : π * ((d - 1) * t) = π * (d - 1) * t := by ring
    rw [e1, e2]
    field_simp
    ring

/-- **The function (F2) attains the bound.** For `d ≥ 2` the function `F(h)` of Eq. (F2) has an analytic continuation from
the plane cut along the negative axis to the sector `|arg h| < π + π/(2(d-1))`, which is `|arg h| < π (Δ - 1/2)` with
`Δ = 3/2 + 1/(2(d-1))`. It is bounded by a power of `1/|h|` there. Its discontinuity on the negative axis is
`i |h|^(1 - d/2) e^(-w)`, `w = |h|^(1-d)`, and on the whole sector `|arg w| < π/2` it obeys the law of one droplet, `D = Y`. -/
theorem sizeGas_attains {d : ℝ} (hd : 2 ≤ d) : ∃ F : ℂ → ℂ,
    (∀ ζ : ℂ, |ζ.im| < π → F ζ = sizeGas d (cexp ζ)) ∧
    DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < π * (3 / 2 + 1 / (2 * (d - 1)) - 1 / 2)} ∧
    (∃ B p : ℝ, 0 ≤ p ∧ ∀ ζ : ℂ, |ζ.im| < π * (3 / 2 + 1 / (2 * (d - 1)) - 1 / 2) → ζ.re < 0 →
      ‖F ζ‖ ≤ B * Real.exp ζ.re ^ (-p)) ∧
    (∀ ρ : ℝ, 0 < ρ → F (Real.log ρ + π * I) - F (Real.log ρ - π * I) =
      I * ((ρ ^ (1 - d / 2) * Real.exp (-ρ ^ (1 - d)) : ℝ) : ℂ)) ∧
    ∀ ρ ϑ : ℝ, 0 < ρ → |(d - 1) * ϑ| < π / 2 →
      jump d 1 F ρ ϑ = activity 1 ((3 * d - 2) / (2 * (d - 1))) 0 (barrier d 1 ρ ϑ) := by
  have hc : 1 ≤ d - 1 := by linarith
  have hc0 : 0 < d - 1 := by linarith
  have hstrip : π * (3 / 2 + 1 / (2 * (d - 1)) - 1 / 2) = π + π / (2 * (d - 1)) := by ring
  rw [hstrip]
  obtain ⟨B, hB⟩ := idealGas_bound hc
  refine ⟨idealGas (d - 1), fun ζ hζ => (idealGas_eq_sizeGas d hζ).2,
    fun ζ hζ => (differentiableAt_idealGas hc0 hζ).differentiableWithinAt,
    ⟨B, (d - 1 - 1) / 2, by linarith, fun ζ h1 h2 => hB ζ h1 h2⟩, fun ρ hρ => ?_,
    fun ρ ϑ hρ hϑ => jump_idealGas (by linarith) hρ hϑ⟩
  have hz : |((Real.log ρ : ℝ) : ℂ).im| < π / (2 * (d - 1)) := by
    rw [Complex.ofReal_im, abs_zero]; positivity
  rw [idealGas_jump hc0 hz, Real.rpow_def_of_pos hρ, Real.rpow_def_of_pos hρ]
  congr 1
  push_cast
  congr 3
  · ring
  · congr 1; ring

end Accumulation
