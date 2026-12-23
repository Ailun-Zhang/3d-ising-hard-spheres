import CriticalDroplets.ZeroDensity
import Mathlib.Analysis.Complex.HasPrimitives
import CriticalDroplets.FalseVacuum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Convex.PathConnected

/-!
# The density of the zeros, Step 4 of the proof of Theorem 2

Partition functions `Z n` of systems with the volumes `V n → ∞` have the property of Lee and Yang, no zeros at `λ ≥ 0`, and at most the growth `exp [C V (1 + |λ|)^(3/2)]` (`Family`, `Growth`). The file follows the printed proof.

* `Good.count_le`, `Family.counting`: **the number of zeros in `(-a, 0)`, divided by `V`, is at most `C' (1 + a)^(3/2)`** for all large systems (consequence of the formula of Jensen: comparison of `|Z|` on a large circle with `|Z(1)|`).
* `Good.hadamard_sum`, `Good.hadamard`: **the formula of Hadamard, Eq. (3.12)**, at finite volume: `-(ln Z)''(λ) = ∑ 1/(λ + a_k)²`, and the same as an integral over the counting function.
* `helly`: the selection theorem for nondecreasing functions. `Family.limit_point`: **every limit point `N` satisfies Eq. (3.13)**.
* `exists_affine`: two integrations. `Counting.boundary`: **the boundary values on the cut**, wherever `N` is continuous. `Dens.unique`, `Family.exists_dens`: the limit is unique, so the counting functions converge.
* `Family.no_atoms`: **the density has no jumps**; the maximum principle, and the lower bound of `|Z(-s)|` from the poles of the series (3.11).
* `Counting.dN`, `integral_dN`: the measure `dN` and the integration by parts. `energy_formulas`: **Eqs. (3.13) and (3.14) with `dN` as printed, and `Im E₀'(λ) = Im λ ∫ dN(a)/|λ + a|² > 0`.**
* `Family.cut`, `Family.edge`: the end `lam₀` of the zeros is the end of the cut: `N(a) = 0` exactly for `a ≤ |lam₀|`, `E₀` is analytic in the plane without `(-∞, lam₀]` and singular at `lam₀`; Eqs. (3.5) and (3.6).

The integrals `∫ g dN` are used in the form `∫ N(a) k(a) da` with `g(a) = ∫_a^∞ k`, that is, after the integration by parts by which the text passes from Eq. (3.14) to Eq. (3.6).
-/

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate

namespace FreeEnergy

/-! ### One partition function: the number of its zeros, and the formula of Hadamard -/

section Finite

/-- The properties of one partition function `f` that are used: the property of Lee and Yang, no zeros at `λ ≥ 0`, the growth `exp [K (1 + |λ|)^(3/2)]`, and a lower bound at `λ = 1`. -/
structure Good (f : ℂ → ℂ) (K P : ℝ) : Prop where
  ly : LeeYang f
  nz : ∀ x : ℝ, 0 ≤ x → f x ≠ 0
  K0 : 0 ≤ K
  gr : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖) ^ (3 / 2 : ℝ))
  P0 : 0 ≤ P
  low : -P ≤ Real.log ‖f 1‖

variable {f : ℂ → ℂ} {K P : ℝ}

lemma Good.at_zero (h : Good f K P) : f 0 ≠ 0 := by have := h.nz 0 le_rfl; rwa [Complex.ofReal_zero] at this

lemma Good.at_one (h : Good f K P) : f 1 ≠ 0 := by have := h.nz 1 zero_le_one; rwa [Complex.ofReal_one] at this

lemma Good.le_circle (h : Good f K P) {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) : ‖f z‖ ≤ Real.exp (K * (1 + ρ) ^ (3 / 2 : ℝ)) := by
  refine (h.gr z).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ h.K0))
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)

/-- No zeros off the negative axis. -/
lemma Good.ne_zero (h : Good f K P) {z : ℂ} (hz : z ∈ cutPlane 0) : f z ≠ 0 := by
  by_cases him : z.im = 0
  · rcases mem_cutPlane_zero.1 hz with h1 | h1
    · exact absurd him h1
    · have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
      rw [h2]; exact h.nz _ h1.le
  · exact h.ly.ne_zero ⟨0, h.at_zero⟩ him

/-- The number of zeros in a large interval, by the comparison of `|f|` on a large circle with `|f(1)|` (Jensen). -/
lemma Good.count_le_of_one_le (h : Good f K P) {A : ℝ} (hA : 1 ≤ A) : (zeroCount f A : ℝ) * Real.log (3 / 2) ≤ K * (1 + 4 * A) ^ (3 / 2 : ℝ) + P := by
  have hA0 : 0 < A := by linarith
  have h00 := h.at_zero
  have h1 := h.at_one
  obtain ⟨hrd, -, hfg⟩ := remF_spec h.ly.differentiable ⟨0, h00⟩ A
  set s := zo f A with hs
  set M : ℝ := Real.exp (K * (1 + 4 * A) ^ (3 / 2 : ℝ)) with hM
  have hsA : ∀ x ∈ s, ‖(x : ℂ)‖ ≤ A := fun x hx => by
    have h2 := zo_neg h.ly.differentiable h00 A x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have h2 : ‖remF f A 1‖ ≤ M / (3 * A) ^ s.card := by
    refine norm_le_of_circle hrd (c := 0) (ρ := 4 * A) (by linarith) (fun w hw => ?_) (by rw [sub_zero, norm_one]; linarith)
    rw [sub_zero] at hw
    have h3 : (3 * A) ^ s.card ≤ ‖rootPoly s w‖ := by
      refine pow_card_le_norm_rootPoly (by linarith) fun x hx => ?_
      have := norm_sub_norm_le w (x : ℂ)
      have := hsA x hx
      linarith
    have h4 := h.le_circle hw.le
    rw [hfg, norm_mul] at h4
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h4
  have h3 : ‖rootPoly s 1‖ ≤ (2 * A) ^ s.card := by
    refine norm_rootPoly_le_pow_card fun x hx => (norm_sub_le _ _).trans ?_
    rw [norm_one]; have := hsA x hx; linarith
  have h4 : ‖f 1‖ ≤ M * (2 / 3) ^ s.card := by
    rw [hfg, norm_mul]
    calc ‖rootPoly s 1‖ * ‖remF f A 1‖ ≤ (2 * A) ^ s.card * (M / (3 * A) ^ s.card) := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
      _ = M * ((2 * A) / (3 * A)) ^ s.card := by rw [div_pow]; ring
      _ = _ := by rw [mul_div_mul_right _ _ hA0.ne']
  have h5 := Real.log_le_log (norm_pos_iff.2 h1) h4
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at h5
  have h6 : Real.log (2 / 3) = -Real.log (3 / 2) := by rw [← Real.log_inv]; norm_num
  rw [h6, hs, card_zo h.ly.differentiable h00] at h5
  have h7 := h.low
  linarith

/-- The constant in the bound of the number of zeros. -/
noncomputable def cJ (K P : ℝ) : ℝ := (5 ^ (3 / 2 : ℝ) * K + P) / Real.log (3 / 2)

lemma log_three_half_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)

lemma cJ_nonneg (hK : 0 ≤ K) (hP : 0 ≤ P) : 0 ≤ cJ K P := by
  have := log_three_half_pos
  unfold cJ; positivity

lemma zeroCount_mono (h : Good f K P) {a b : ℝ} (hab : a ≤ b) : zeroCount f a ≤ zeroCount f b := by
  rw [← card_zo_filter h.ly.differentiable h.at_zero hab, ← card_zo h.ly.differentiable h.at_zero b]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

/-- **The number of zeros in `(-a, 0)` is at most `C (1 + a)^(3/2)`**, by Jensen's formula. -/
theorem Good.count_le (h : Good f K P) {a : ℝ} (ha : 0 ≤ a) : (zeroCount f a : ℝ) ≤ cJ K P * (a + 1) ^ (3 / 2 : ℝ) := by
  have hl := log_three_half_pos
  have h1 := h.count_le_of_one_le (show 1 ≤ a + 1 by linarith)
  have h2 : (zeroCount f a : ℝ) ≤ zeroCount f (a + 1) := by exact_mod_cast zeroCount_mono h (by linarith)
  have h3 : (1 + 4 * (a + 1)) ^ (3 / 2 : ℝ) ≤ 5 ^ (3 / 2 : ℝ) * (a + 1) ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h4 : 1 ≤ (a + 1) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h5 := mul_le_mul_of_nonneg_left h3 h.K0
  have h6 := mul_le_mul_of_nonneg_left h4 h.P0
  rw [cJ, div_mul_eq_mul_div, le_div_iff₀ hl]
  have h7 := mul_le_mul_of_nonneg_right h2 hl.le
  nlinarith

/-- The logarithmic derivative of the function without its zeros in `(-A, 0]`. -/
noncomputable def qF (f : ℂ → ℂ) (A : ℝ) (z : ℂ) : ℂ := deriv (remF f A) z / remF f A z

lemma remF_ne_zero (h : Good f K P) {A : ℝ} {z : ℂ} (hz : z ∈ ball (1 : ℂ) A) : remF f A z ≠ 0 := by
  obtain ⟨-, hg0, hfg⟩ := remF_spec h.ly.differentiable ⟨0, h.at_zero⟩ A
  intro hz0
  by_cases hzc : z ∈ cutPlane 0
  · exact h.ne_zero hzc (by rw [hfg, hz0, mul_zero])
  · have him : z.im = 0 := by by_contra h1; exact hzc (Or.inl h1)
    have hre : z.re ≤ 0 := not_lt.1 fun h1 => hzc (Or.inr h1)
    have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
    have h3 := (abs_lt.1 ((Complex.abs_re_le_norm (z - 1)).trans_lt (mem_ball_iff_norm.1 hz))).1
    rw [Complex.sub_re, Complex.one_re] at h3
    rw [h2] at hz0
    exact hg0 z.re ⟨by linarith, hre⟩ hz0

/-- The bound of the real part of the logarithm, `|λ - 1| < A`. -/
noncomputable def bM (K P A : ℝ) : ℝ := K * (1 + (2 * A + 2)) ^ (3 / 2 : ℝ) + P + cJ K P * (A + 1) ^ (3 / 2 : ℝ) * Real.log (1 + A) + 1

/-- **After the removal of the zeros in `(-A, 0)` the logarithmic derivative is nearly constant** near the centre of the disc `|λ - 1| < A`, by the inequality of Borel and Carathéodory. -/
lemma Good.qF_diff (h : Good f K P) {A : ℝ} (hA : 1 ≤ A) {z w : ℂ} (hz : ‖z - 1‖ ≤ A / 8) (hw : ‖w - 1‖ ≤ A / 8) :
    ‖qF f A z - qF f A w‖ ≤ 64 * bM K P A / A ^ 2 * ‖z - w‖ := by
  have hA0 : 0 < A := by linarith
  have hlogA : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
  have hcJ := cJ_nonneg h.K0 h.P0
  have hM0 : 0 < bM K P A := by have := h.K0; have := h.P0; unfold bM; positivity
  obtain ⟨hgd, -, hfg⟩ := remF_spec h.ly.differentiable ⟨0, h.at_zero⟩ A
  have hne := fun z (hz : z ∈ ball (1 : ℂ) A) => remF_ne_zero h hz
  -- a primitive of the logarithmic derivative
  have hqd : DifferentiableOn ℂ (qF f A) (ball 1 A) := ((hgd.differentiableOn.deriv isOpen_ball)).div hgd.differentiableOn hne
  obtain ⟨H, hH⟩ := hqd.isExactOn_ball
  have h1m : (1 : ℂ) ∈ ball (1 : ℂ) A := mem_ball_self hA0
  have hconst : ∀ u ∈ ball (1 : ℂ) A, remF f A u * Complex.exp (-H u) = remF f A 1 * Complex.exp (-H 1) := fun u hu => by
    have hF : ∀ v ∈ ball (1 : ℂ) A, HasDerivAt (fun v => remF f A v * Complex.exp (-H v)) 0 v := fun v hv => by
      refine ((hgd v).hasDerivAt.mul (hH v hv).fun_neg.cexp).congr_deriv ?_
      have h2 := hne v hv
      rw [qF]; field_simp; ring
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (1 : ℂ) A).isPreconnected (fun v hv => (hF v hv).differentiableAt.differentiableWithinAt) (fun v hv => (hF v hv).deriv) hu h1m
  have hre : ∀ u ∈ ball (1 : ℂ) A, (H u).re - (H 1).re = Real.log ‖remF f A u‖ - Real.log ‖remF f A 1‖ := fun u hu => by
    have h2 := congrArg (fun v => Real.log ‖v‖) (hconst u hu)
    beta_reduce at h2
    rw [norm_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hne u hu)) (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)),
      Real.log_mul (norm_ne_zero_iff.2 (hne 1 h1m)) (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)), Complex.norm_exp, Complex.norm_exp, Real.log_exp, Real.log_exp, Complex.neg_re, Complex.neg_re] at h2
    linarith
  -- the upper bound
  have hup : ∀ u ∈ ball (1 : ℂ) A, Real.log ‖remF f A u‖ ≤ K * (1 + (2 * A + 2)) ^ (3 / 2 : ℝ) := fun u hu => by
    have h2 : ‖u‖ ≤ 2 * A + 2 := by
      have h3 := norm_le_norm_add_norm_sub' u 1
      rw [norm_one] at h3
      have h4 := mem_ball_iff_norm.1 hu
      linarith
    have h3 := norm_remainder_le hgd hfg hA0.le (fun x hx => by
      have := zo_neg h.ly.differentiable h.at_zero A x hx; exact ⟨this.1.le, this.2.le⟩) (show A + 1 ≤ 2 * A + 2 by linarith) (fun v hv => h.le_circle hv.le) h2
    have h4 := Real.log_le_log (norm_pos_iff.2 (hne u hu)) h3
    rwa [Real.log_exp] at h4
  -- the value at the centre
  have hlow : -Real.log ‖remF f A 1‖ ≤ P + cJ K P * (A + 1) ^ (3 / 2 : ℝ) * Real.log (1 + A) := by
    have h1 := h.at_one
    have h2 := hne 1 h1m
    have h3 : rootPoly (zo f A) 1 ≠ 0 := fun h4 => h1 (by rw [hfg, h4, zero_mul])
    have h4 : ‖rootPoly (zo f A) 1‖ ≤ (1 + A) ^ (zo f A).card := by
      refine norm_rootPoly_le_pow_card fun x hx => (norm_sub_le _ _).trans ?_
      have h5 := zo_neg h.ly.differentiable h.at_zero A x hx
      rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h5.2]; linarith
    have h5 := Real.log_le_log (norm_pos_iff.2 h3) h4
    rw [Real.log_pow, card_zo h.ly.differentiable h.at_zero] at h5
    have h6 : Real.log ‖f 1‖ = Real.log ‖rootPoly (zo f A) 1‖ + Real.log ‖remF f A 1‖ := by
      nth_rw 1 [hfg]
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 h3) (norm_ne_zero_iff.2 h2)]
    have h7 := mul_le_mul_of_nonneg_right (h.count_le hA0.le) hlogA
    have h8 := h.low
    linarith
  have h1 := deriv_diff_le (g := fun u => -H u) hA0 hM0 (fun u hu => (hH u hu).differentiableAt.neg.differentiableWithinAt) (fun u hu => by
    rw [Complex.neg_re, Complex.neg_re]
    have h2 := hre u hu
    have h3 := hup u hu
    unfold bM; linarith) hz hw
  have h2 : ∀ u : ℂ, ‖u - 1‖ ≤ A / 8 → deriv (fun u => -H u) u = -qF f A u := fun u hu =>
    (hH u (by rw [mem_ball_iff_norm]; linarith)).fun_neg.deriv
  rw [h2 z hz, h2 w hw, neg_sub_neg, norm_sub_rev] at h1
  exact h1

/-- The bound tends to zero, because the exponent `3/2` of the growth is less than two. -/
lemma tendsto_bM (K P : ℝ) : Tendsto (fun A : ℝ => 64 * bM K P A / A ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun A : ℝ => A ^ (-(1 / 4) : ℝ) * Real.log (1 + A)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) := (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
    have h3 : Tendsto (fun A : ℝ => 1 + A) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    have h4 := (h2.comp h3).const_mul (2 ^ (1 / 4 : ℝ))
    rw [mul_zero] at h4
    refine squeeze_zero' ?_ ?_ h4
    · filter_upwards [eventually_ge_atTop 1] with A hA
      have := Real.log_nonneg (show 1 ≤ 1 + A by linarith)
      have : 0 ≤ A ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (by linarith) _
      positivity
    · filter_upwards [eventually_ge_atTop 1] with A hA
      have hA0 : 0 < A := by linarith
      rw [Function.comp_apply, Real.rpow_neg hA0.le]
      have h5 : (1 + A) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) * A ^ (1 / 4 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) hA0.le]; exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h6 : 0 < (1 + A) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have h7 : 0 < A ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hA0 _
      have h8 := Real.log_nonneg (show 1 ≤ 1 + A by linarith)
      rw [inv_mul_eq_div, mul_div_assoc', div_le_div_iff₀ h7 h6]
      nlinarith [mul_le_mul_of_nonneg_left h5 h8]
  have h2 : ∀ p : ℝ, 0 < p → Tendsto (fun A : ℝ => A ^ (-p)) atTop (𝓝 0) := fun p hp => tendsto_rpow_neg_atTop hp
  -- `((A + 1)/A)^(3/2)` and `((3 + 2A)/A)^(3/2)` are bounded
  have h3 : Tendsto (fun A : ℝ => ((A + 1) / A) ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun A : ℝ => (A + 1) / A) atTop (𝓝 1) := by
      have h5 : Tendsto (fun A : ℝ => 1 + A⁻¹) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_inv_atTop_zero
      rw [add_zero] at h5
      refine h5.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with A hA; field_simp
    have h5 := h4.rpow_const (p := (3 / 2 : ℝ)) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h5
  have h4 : Tendsto (fun A : ℝ => ((1 + (2 * A + 2)) / A) ^ (3 / 2 : ℝ)) atTop (𝓝 (2 ^ (3 / 2 : ℝ))) := by
    have h4 : Tendsto (fun A : ℝ => (1 + (2 * A + 2)) / A) atTop (𝓝 2) := by
      have h5 : Tendsto (fun A : ℝ => 2 + 3 * A⁻¹) atTop (𝓝 (2 + 3 * 0)) := tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul 3)
      rw [mul_zero, add_zero] at h5
      refine h5.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with A hA; field_simp; ring
    exact h4.rpow_const (Or.inl two_ne_zero)
  have h5 := ((((h4.mul (h2 (1 / 2) (by norm_num))).const_mul K).add ((h2 2 (by norm_num)).const_mul (P + 1))).add
    (((h3.mul (h1.mul (h2 (1 / 4) (by norm_num))))).const_mul (cJ K P))).const_mul 64
  simp only [mul_zero, add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with A hA
  have e1 : A ^ (-(2 : ℝ)) = (A ^ 2)⁻¹ := by rw [Real.rpow_neg hA.le, ← Real.rpow_natCast]; norm_num
  have hAp : 0 < A ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hA _
  have e2 : A ^ (-(1 / 4) : ℝ) * A ^ (-(1 / 4) : ℝ) = A ^ (3 / 2 : ℝ) * (A ^ 2)⁻¹ := by
    rw [← e1, ← Real.rpow_add hA, ← Real.rpow_add hA]; norm_num
  have e3 : A ^ (-(1 / 2) : ℝ) = A ^ (3 / 2 : ℝ) * (A ^ 2)⁻¹ := by rw [← e1, ← Real.rpow_add hA]; norm_num
  rw [Real.div_rpow (by linarith) hA.le, Real.div_rpow (by linarith) hA.le, e3, e1,
    show A ^ (-(1 / 4) : ℝ) * Real.log (1 + A) * A ^ (-(1 / 4) : ℝ) = A ^ (-(1 / 4) : ℝ) * A ^ (-(1 / 4) : ℝ) * Real.log (1 + A) by ring, e2, bM]
  field_simp
  ring

end Finite

end FreeEnergy

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate

namespace FreeEnergy

section Hadamard

variable {f : ℂ → ℂ} {K P : ℝ}

/-- The sum of `1/(z - x)²` over points `x`. -/
noncomputable def sum2 (s : Multiset ℝ) (z : ℂ) : ℂ := (s.map fun x : ℝ => ((z - (x : ℂ)) ^ 2)⁻¹).sum

/-- The derivative of the sum over the poles. -/
lemma hasDerivAt_poles {z : ℂ} (s : Multiset ℝ) : (∀ x ∈ s, z ≠ (x : ℂ)) → HasDerivAt (fun w : ℂ => (s.map fun x : ℝ => (w - (x : ℂ))⁻¹).sum) (-sum2 s z) z := by
  induction s using Multiset.induction_on with
  | empty => intro _; simpa [sum2] using hasDerivAt_const z (0 : ℂ)
  | cons x s ih =>
    intro hs
    have h1 := ih fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    have h2 : z - (x : ℂ) ≠ 0 := sub_ne_zero.2 (hs x (Multiset.mem_cons_self x s))
    have h3 : HasDerivAt (fun w : ℂ => (w - (x : ℂ))⁻¹) (-1 / (z - (x : ℂ)) ^ 2) z := ((hasDerivAt_id z).sub_const (x : ℂ)).fun_inv h2
    have h4 := h3.add h1
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine h4.congr_deriv ?_
    rw [sum2, sum2, Multiset.map_cons, Multiset.sum_cons, neg_div, one_div, neg_add]

/-- The logarithmic derivative as a sum over the zeros in `(-A, 0)` and the rest. -/
lemma Good.logDeriv_eq (h : Good f K P) {A : ℝ} {z : ℂ} (hz : z ∈ cutPlane 0) :
    deriv f z / f z = ((zo f A).map fun x : ℝ => (z - (x : ℂ))⁻¹).sum + qF f A z := by
  obtain ⟨hgd, -, hfg⟩ := remF_spec h.ly.differentiable ⟨0, h.at_zero⟩ A
  have h1 : ∀ x ∈ zo f A, z ≠ (x : ℂ) := fun x hx h2 => by
    have h3 := zo_neg h.ly.differentiable h.at_zero A x hx
    rw [h2] at hz
    rcases mem_cutPlane_zero.1 hz with h4 | h4
    · rw [Complex.ofReal_im] at h4; exact h4 rfl
    · rw [Complex.ofReal_re] at h4; linarith [h3.2]
  exact deriv_div_eq hgd hfg h1 fun h2 => h.ne_zero hz (by rw [hfg, h2, mul_zero])

/-- **The formula of Hadamard, Eq. (3.12)**, for one partition function: `-(ln f)''(z) = ∑ 1/(z - x)²` over all zeros `x` of `f`. The sums over the zeros in `(-A, 0)` converge for `A → ∞`. -/
theorem Good.hadamard_sum (h : Good f K P) {z : ℂ} (hz : z ∈ cutPlane 0) : Tendsto (fun A : ℝ => sum2 (zo f A) z) atTop (𝓝 (-deriv (fun w => deriv f w / f w) z)) := by
  have hopen := isOpen_cutPlane 0
  have hfd : DifferentiableOn ℂ (fun w => deriv f w / f w) (cutPlane 0) :=
    ((h.ly.differentiable.differentiableOn (s := cutPlane 0)).deriv hopen).div h.ly.differentiable.differentiableOn fun w hw => h.ne_zero hw
  have hne : ∀ A : ℝ, ∀ x ∈ zo f A, z ≠ (x : ℂ) := fun A x hx h2 => by
    have h3 := zo_neg h.ly.differentiable h.at_zero A x hx
    rw [h2] at hz
    rcases mem_cutPlane_zero.1 hz with h4 | h4
    · rw [Complex.ofReal_im] at h4; exact h4 rfl
    · rw [Complex.ofReal_re] at h4; linarith [h3.2]
  -- the difference is the derivative of the remainder
  have h1 : ∀ᶠ A : ℝ in atTop, ‖sum2 (zo f A) z - -deriv (fun w => deriv f w / f w) z‖ ≤ 64 * bM K P A / A ^ 2 := by
    filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (8 * ‖z - 1‖)] with A hA hAz
    have hA0 : 0 < A := by linarith
    have hM0 : 0 ≤ 64 * bM K P A / A ^ 2 := by
      have := h.K0; have := h.P0; have := cJ_nonneg h.K0 h.P0
      have : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
      unfold bM; positivity
    have h2 : HasDerivAt (qF f A) (deriv (fun w => deriv f w / f w) z - -sum2 (zo f A) z) z := by
      have h3 := ((hfd.differentiableAt (hopen.mem_nhds hz)).hasDerivAt).sub (hasDerivAt_poles (zo f A) (hne A))
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz] with w hw
      rw [Pi.sub_apply, h.logDeriv_eq (A := A) hw]; ring
    have h4 : ‖deriv (qF f A) z‖ ≤ 64 * bM K P A / A ^ 2 := by
      refine norm_deriv_le_of_lip' hM0 ?_
      have h5 : ∀ᶠ w in 𝓝 z, ‖w - 1‖ < A / 8 := by
        have h6 : Continuous fun w : ℂ => ‖w - 1‖ := by fun_prop
        exact (h6.tendsto z).eventually (gt_mem_nhds (by linarith))
      filter_upwards [h5] with w hw
      exact h.qF_diff hA hw.le (by linarith)
    rw [h2.deriv] at h4
    refine le_trans (le_of_eq ?_) h4
    congr 1; ring
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h1 (tendsto_bM K P))

/-- The kernel `2/(z + a)³`. -/
noncomputable def k3 (z : ℂ) (a : ℝ) : ℂ := 2 * ((z + (a : ℂ)) ^ 3)⁻¹

lemma continuousOn_k3 {z : ℂ} (hz : z ∈ cutPlane 0) : ContinuousOn (k3 z) (Ici 0) := by
  have h1 : ∀ a ∈ Ici (0 : ℝ), (z + (a : ℂ)) ^ 3 ≠ 0 := fun a ha => pow_ne_zero 3 (add_ne_zero_of_mem hz (mem_Ici.1 ha))
  have h2 : Continuous fun a : ℝ => (z + (a : ℂ)) ^ 3 := by fun_prop
  have h3 : ContinuousOn (fun a : ℝ => ((z + (a : ℂ)) ^ 3)⁻¹) (Ici 0) := h2.continuousOn.inv₀ h1
  exact continuousOn_const.mul h3

lemma hasDerivAt_inv_sq {u : ℂ} (hu : u ≠ 0) : HasDerivAt (fun u : ℂ => -(u ^ 2)⁻¹) (2 * (u ^ 3)⁻¹) u := by
  have h1 : HasDerivAt (fun u : ℂ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  refine (h1.fun_inv (pow_ne_zero 2 hu)).fun_neg.congr_deriv ?_
  field_simp

lemma hasDerivAt_kernel {z : ℂ} {a : ℝ} (h2 : z + (a : ℂ) ≠ 0) : HasDerivAt (fun a : ℝ => -((z + (a : ℂ)) ^ 2)⁻¹) (k3 z a) a := by
  have h3 : HasDerivAt (fun a : ℝ => z + (a : ℂ)) 1 a := by simpa using (hasDerivAt_id (a : ℂ)).comp_ofReal.const_add z
  have h4 := HasDerivAt.scomp a (hasDerivAt_inv_sq h2) h3
  rw [one_smul] at h4
  exact h4

/-- One zero. -/
lemma inv_sq_eq_integral {z : ℂ} (hz : z ∈ cutPlane 0) {b A : ℝ} (hb : 0 ≤ b) (hbA : b ≤ A) :
    ((z + (b : ℂ)) ^ 2)⁻¹ = ((z + (A : ℂ)) ^ 2)⁻¹ + ∫ a in b..A, k3 z a := by
  have hint : IntervalIntegrable (k3 z) volume b A := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hbA]
    exact (continuousOn_k3 hz).mono fun a ha => hb.trans ha.1
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a ha => hasDerivAt_kernel (z := z) (a := a) (by
    rw [uIcc_of_le hbA] at ha
    exact add_ne_zero_of_mem hz (hb.trans ha.1))) hint
  rw [h1]; ring

/-- **Summation by parts** for the sum of `1/(z - x)²` over points `x` in `(-A, 0)`. -/
lemma sum2_eq {z : ℂ} (hz : z ∈ cutPlane 0) {A : ℝ} (hA : 0 < A) (s : Multiset ℝ) : (∀ x ∈ s, -A < x ∧ x < 0) →
    IntervalIntegrable (fun a : ℝ => ((s.filter (-a < ·)).card : ℂ) * k3 z a) volume 0 A ∧
    sum2 s z = (s.card : ℂ) * ((z + (A : ℂ)) ^ 2)⁻¹ + ∫ a in (0 : ℝ)..A, ((s.filter (-a < ·)).card : ℂ) * k3 z a := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp [sum2]
  | cons x s ih =>
    intro hs
    obtain ⟨h1, h2⟩ := ih fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    obtain ⟨hx1, hx2⟩ := hs x (Multiset.mem_cons_self x s)
    set g : ℝ → ℂ := k3 z with hg
    have hgi : IntegrableOn g (Ioc 0 A) := (((continuousOn_k3 hz).mono (Icc_subset_Ici_self)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have h3 : ∀ a : ℝ, (((x ::ₘ s).filter (-a < ·)).card : ℂ) * g a = (Ioi (-x)).indicator g a + ((s.filter (-a < ·)).card : ℂ) * g a := fun a => by
      by_cases h4 : -a < x
      · rw [Multiset.filter_cons_of_pos _ h4, Multiset.card_cons, indicator_of_mem (show a ∈ Ioi (-x) from show -x < a by linarith)]
        push_cast; ring
      · rw [Multiset.filter_cons_of_neg _ h4, indicator_of_notMem (show a ∉ Ioi (-x) from fun h5 => h4 (by have : -x < a := h5; linarith)), zero_add]
    have h4 : IntervalIntegrable ((Ioi (-x)).indicator g) volume 0 A := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le]; exact hgi.indicator measurableSet_Ioi
    have h5 : (∫ a in (0 : ℝ)..A, (Ioi (-x)).indicator g a) = ∫ a in (-x)..A, g a := by
      rw [intervalIntegral.integral_of_le hA.le, intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Ioi]
      congr 2
      ext a
      constructor
      · rintro ⟨h6, h7⟩; exact ⟨h7, h6.2⟩
      · rintro ⟨h6, h7⟩; exact ⟨⟨by linarith, h7⟩, h6⟩
    have h6 : ((z - (x : ℂ)) ^ 2)⁻¹ = ((z + (A : ℂ)) ^ 2)⁻¹ + ∫ a in (-x)..A, g a := by
      have h7 := inv_sq_eq_integral hz (show 0 ≤ -x by linarith) (show -x ≤ A by linarith)
      rwa [Complex.ofReal_neg, ← sub_eq_add_neg] at h7
    have h3' : (fun a : ℝ => (((x ::ₘ s).filter (-a < ·)).card : ℂ) * g a) =
        fun a : ℝ => (Ioi (-x)).indicator g a + ((s.filter (-a < ·)).card : ℂ) * g a := funext h3
    rw [h3']
    refine ⟨h4.add h1, ?_⟩
    rw [sum2] at h2
    rw [intervalIntegral.integral_add h4 h1, h5, sum2, Multiset.map_cons, Multiset.sum_cons, h6, h2, Multiset.card_cons]
    push_cast; ring

/-- A nondecreasing function on `(0, ∞)` with the growth `a^(3/2)`. -/
structure Counting (N : ℝ → ℝ) (C : ℝ) : Prop where
  C0 : 0 ≤ C
  nonneg : ∀ a : ℝ, 0 < a → 0 ≤ N a
  mono : MonotoneOn N (Ioi 0)
  le : ∀ a : ℝ, 0 < a → N a ≤ C * (a + 1) ^ (3 / 2 : ℝ)

lemma Counting.aesm {N : ℝ → ℝ} {C : ℝ} (hN : Counting N C) {b : ℝ} (hb : 0 ≤ b) : AEStronglyMeasurable (fun a : ℝ => (N a : ℂ)) (volume.restrict (Ioi b)) :=
  (Complex.measurable_ofReal.comp_aemeasurable (aemeasurable_restrict_of_monotoneOn measurableSet_Ioi (hN.mono.mono (Ioi_subset_Ioi hb)))).aestronglyMeasurable

lemma rpow_three_half {a : ℝ} (ha : 0 < a + 1) : (a + 1) ^ (3 / 2 : ℝ) * ((a + 1) ^ 3)⁻¹ = (a + 1) ^ (-(3 / 2) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]; norm_num

/-- Integrals of a counting function against a kernel of the order `a^(-3)`. -/
lemma Counting.integrableOn {N : ℝ → ℝ} {C : ℝ} (hN : Counting N C) {b : ℝ} (hb : 0 ≤ b) {k : ℝ → ℂ} {B : ℝ} (hk : AEStronglyMeasurable k (volume.restrict (Ioi b)))
    (hkB : ∀ a : ℝ, b < a → ‖k a‖ ≤ B * ((a + 1) ^ 3)⁻¹) : IntegrableOn (fun a : ℝ => (N a : ℂ) * k a) (Ioi b) ∧ ∀ a : ℝ, b < a → ‖(N a : ℂ) * k a‖ ≤ C * B * (a + 1) ^ (-(3 / 2) : ℝ) := by
  have h1 : ∀ a : ℝ, b < a → ‖(N a : ℂ) * k a‖ ≤ C * B * (a + 1) ^ (-(3 / 2) : ℝ) := fun a ha => by
    have ha0 : 0 < a := by linarith
    have ha1 : 0 < a + 1 := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hN.nonneg a ha0), ← rpow_three_half ha1]
    have := hN.C0
    refine (mul_le_mul (hN.le a ha0) (hkB a ha) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  refine ⟨Integrable.mono' (integrableOn_major (C * B) b hb) ((hN.aesm hb).mul hk) ?_, h1⟩
  exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => h1 a ha)

lemma k3_bound {b : ℝ} (hb : 0 ≤ b) {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : ∀ a : ℝ, b ≤ a → c * (1 + a) ≤ ‖z + (a : ℂ)‖) {a : ℝ} (ha : b < a) : ‖k3 z a‖ ≤ 2 / c ^ 3 * ((a + 1) ^ 3)⁻¹ := by
  have ha1 : 0 < 1 + a := by linarith
  have h1 := pow_le_pow_left₀ (by positivity) (hz a ha.le) 3
  rw [k3, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  calc 2 * (‖z + (a : ℂ)‖ ^ 3)⁻¹ ≤ 2 * ((c * (1 + a)) ^ 3)⁻¹ := by gcongr
    _ = _ := by rw [mul_pow, mul_inv, add_comm a 1]; ring

lemma mem_neg_zero {z : ℂ} (hz : z ∈ cutPlane 0) : z ∈ cutPlane (-0) := by rwa [neg_zero]

/-- The counting function of `f`. -/
lemma Good.counting (h : Good f K P) : Counting (fun a => (zeroCount f a : ℝ)) (cJ K P) where
  C0 := cJ_nonneg h.K0 h.P0
  nonneg _ _ := Nat.cast_nonneg _
  mono _ _ _ _ hab := Nat.cast_le.2 (zeroCount_mono h hab)
  le _ ha := h.count_le ha.le

/-- **The formula of Hadamard as an integral**, Eq. (3.12) after an integration by parts: `-(ln f)''(z) = ∫ 2 n(a)/(z + a)³ da`, where `n(a)` is the number of zeros in `(-a, 0)`. -/
theorem Good.hadamard (h : Good f K P) {z : ℂ} (hz : z ∈ cutPlane 0) :
    -deriv (fun w => deriv f w / f w) z = ∫ a in Ioi (0 : ℝ), ((zeroCount f a : ℝ) : ℂ) * k3 z a := by
  obtain ⟨c, hc, r, hr, hz1⟩ := lower_growth le_rfl (mem_neg_zero hz)
  have hz2 := hz1 z (mem_ball_self hr)
  have hkm : AEStronglyMeasurable (k3 z) (volume.restrict (Ioi 0)) := ((continuousOn_k3 hz).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hint := (h.counting.integrableOn le_rfl hkm fun a ha => k3_bound le_rfl hc hz2 ha).1
  refine tendsto_nhds_unique (h.hadamard_sum hz) ?_
  -- the boundary term
  have h1 : Tendsto (fun A : ℝ => ((zeroCount f A : ℝ) : ℂ) * ((z + (A : ℂ)) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h2 : Tendsto (fun A : ℝ => cJ K P / c ^ 2 * (A + 1) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
      have h3 := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).const_mul (cJ K P / c ^ 2)
      rw [mul_zero] at h3; exact h3
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop 0] with A hA
    have hA1 : 0 < A + 1 := by linarith
    have h3 := pow_le_pow_left₀ (by positivity) (hz2 A hA.le) 2
    have hcJ := cJ_nonneg h.K0 h.P0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), norm_inv, norm_pow]
    calc (zeroCount f A : ℝ) * (‖z + (A : ℂ)‖ ^ 2)⁻¹ ≤ cJ K P * (A + 1) ^ (3 / 2 : ℝ) * ((c * (1 + A)) ^ 2)⁻¹ :=
          mul_le_mul (h.count_le hA.le) (inv_anti₀ (by positivity) h3) (by positivity) (by positivity)
      _ = cJ K P / c ^ 2 * ((A + 1) ^ (3 / 2 : ℝ) * ((A + 1) ^ 2)⁻¹) := by rw [mul_pow, mul_inv, add_comm 1 A]; ring
      _ = _ := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_neg hA1.le, ← Real.rpow_add hA1]; norm_num
  have h4 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  have h5 := h1.add h4
  rw [zero_add] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with A hA
  rw [(sum2_eq hz hA (zo f A) (zo_neg h.ly.differentiable h.at_zero A)).2, card_zo h.ly.differentiable h.at_zero, Complex.ofReal_natCast]
  congr 1
  refine intervalIntegral.integral_congr fun a ha => ?_
  rw [id, uIcc_of_le hA.le] at ha
  rw [card_zo_filter h.ly.differentiable h.at_zero ha.2, Complex.ofReal_natCast]

end Hadamard

end FreeEnergy

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate

namespace FreeEnergy

/-! ### Limit points of the counting functions -/

section Helly

/-- **The selection theorem of Helly** for counting functions: a sequence of nondecreasing functions with a common bound has a subsequence that converges to a nondecreasing function `N` at all points at which `N` is continuous. -/
theorem helly {F : ℕ → ℝ → ℝ} {C : ℝ} (hF : ∀ j, Counting (F j) C) : ∃ (φ : ℕ → ℕ) (N : ℝ → ℝ), StrictMono φ ∧ Counting N C ∧
    ∀ a : ℝ, 0 < a → ContinuousAt N a → Tendsto (fun j => F (φ j) a) atTop (𝓝 (N a)) := by
  have hC : 0 ≤ C := (hF 0).C0
  have hpow : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → C * (a + 1) ^ (3 / 2 : ℝ) ≤ C * (b + 1) ^ (3 / 2 : ℝ) := fun {a b} ha hab =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)) hC
  -- convergence at the rational points
  set x : ℕ → ℚ → ℝ := fun j q => if 0 < q then F j q else 0 with hx
  have hK : IsCompact (univ.pi fun q : ℚ => Icc (0 : ℝ) (C * (|(q : ℝ)| + 1) ^ (3 / 2 : ℝ))) := isCompact_univ_pi fun q => isCompact_Icc
  have hxK : ∀ j, x j ∈ univ.pi fun q : ℚ => Icc (0 : ℝ) (C * (|(q : ℝ)| + 1) ^ (3 / 2 : ℝ)) := fun j q _ => by
    rw [hx]; beta_reduce
    split_ifs with hq
    · have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      rw [abs_of_pos hq']
      exact ⟨(hF j).nonneg q hq', (hF j).le q hq'⟩
    · exact ⟨le_rfl, by positivity⟩
  obtain ⟨L, -, φ, hφ, hL⟩ := hK.tendsto_subseq hxK
  rw [tendsto_pi_nhds] at hL
  have hLq : ∀ q : ℚ, 0 < q → Tendsto (fun j => F (φ j) q) atTop (𝓝 (L q)) := fun q hq => by
    refine (hL q).congr fun j => ?_
    rw [Function.comp_apply, hx]; beta_reduce; rw [ite_eq_left hq]
  have hcast : ∀ {q : ℚ}, 0 < q → (0 : ℝ) < q := fun hq => by exact_mod_cast hq
  have hLmono : ∀ q q' : ℚ, 0 < q → q ≤ q' → L q ≤ L q' := fun q q' hq hqq =>
    le_of_tendsto_of_tendsto (hLq q hq) (hLq q' (hq.trans_le hqq)) (Eventually.of_forall fun j => (hF (φ j)).mono (hcast hq) (hcast (hq.trans_le hqq)) (by exact_mod_cast hqq))
  have hL0 : ∀ q : ℚ, 0 < q → 0 ≤ L q := fun q hq => ge_of_tendsto (hLq q hq) (Eventually.of_forall fun j => (hF (φ j)).nonneg q (hcast hq))
  have hLle : ∀ q : ℚ, 0 < q → L q ≤ C * ((q : ℝ) + 1) ^ (3 / 2 : ℝ) := fun q hq => le_of_tendsto (hLq q hq) (Eventually.of_forall fun j => (hF (φ j)).le q (hcast hq))
  -- the limit function, continuous from the left
  set S : ℝ → Set ℝ := fun a => L '' {q : ℚ | 0 < q ∧ (q : ℝ) < a} with hS
  set N : ℝ → ℝ := fun a => sSup (S a) with hN
  have hSne : ∀ a : ℝ, 0 < a → (S a).Nonempty := fun a ha => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha
    exact ⟨L q, q, ⟨by exact_mod_cast hq1, hq2⟩, rfl⟩
  have hSle : ∀ a : ℝ, 0 < a → ∀ y ∈ S a, y ≤ C * (a + 1) ^ (3 / 2 : ℝ) := by
    rintro a ha y ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact (hLle q hq1).trans (hpow (hcast hq1).le hq2.le)
  have hSb : ∀ a : ℝ, 0 < a → BddAbove (S a) := fun a ha => ⟨_, hSle a ha⟩
  have hNge : ∀ (a : ℝ) (q : ℚ), 0 < q → (q : ℝ) < a → L q ≤ N a := fun a q hq hqa => le_csSup (hSb a ((hcast hq).trans hqa)) ⟨q, ⟨hq, hqa⟩, rfl⟩
  have hNc : Counting N C := by
    refine ⟨hC, fun a ha => ?_, fun a ha b _ hab => ?_, fun a ha => csSup_le (hSne a ha) (hSle a ha)⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha
      have hq : 0 < q := by exact_mod_cast hq1
      exact (hL0 q hq).trans (hNge a q hq hq2)
    · refine csSup_le (hSne a ha) ?_
      rintro y ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact hNge b q hq1 (hq2.trans_le hab)
  refine ⟨φ, N, hφ, hNc, fun a ha hcont => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · obtain ⟨y, ⟨q, ⟨hq1, hq2⟩, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hSne a ha) hc
    filter_upwards [(hLq q hq1).eventually (lt_mem_nhds hy)] with j hj
    exact hj.trans_le ((hF (φ j)).mono (hcast hq1) ha hq2.le)
  · have h1 : ∀ᶠ b in 𝓝 a, N b < c := hcont.eventually (gt_mem_nhds hc)
    obtain ⟨b, hb1, hb2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ b in 𝓝[>] a, b ∈ Ioi a)).exists
    have hab : a < b := hb2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
    have hq : 0 < q := by exact_mod_cast ha.trans hq1
    filter_upwards [(hLq q hq).eventually (gt_mem_nhds ((hNge b q hq hq2).trans_lt hb1))] with j hj
    exact ((hF (φ j)).mono ha (hcast hq) hq1.le).trans_lt hj

/-- A counting function is continuous almost everywhere. -/
lemma Counting.ae_continuousAt {N : ℝ → ℝ} {C : ℝ} (hN : Counting N C) : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)), ContinuousAt N a := by
  have h1 := hN.mono.countable_not_continuousWithinAt
  have h2 : ∀ᵐ a : ℝ, a ∉ {x ∈ Ioi (0 : ℝ) | ¬ContinuousWithinAt N (Ioi 0) x} := h1.ae_notMem volume
  refine (ae_restrict_iff' measurableSet_Ioi).2 (h2.mono fun a ha ha0 => ?_)
  by_contra h3
  exact ha ⟨ha0, fun h4 => h3 (h4.continuousAt (isOpen_Ioi.mem_nhds ha0))⟩

/-- The points of continuity are dense. -/
lemma Counting.exists_continuousAt {N : ℝ → ℝ} {C : ℝ} (hN : Counting N C) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∃ c, a < c ∧ c < b ∧ ContinuousAt N c := by
  have h1 := hN.ae_continuousAt
  by_contra hcon
  push Not at hcon
  have h2 : volume (Ioo a b) = 0 := by
    have h3 : ∀ᵐ c : ℝ, c ∈ Ioi (0 : ℝ) → ContinuousAt N c := (ae_restrict_iff' measurableSet_Ioi).1 h1
    refine measure_mono_null (fun c hc => ?_) h3
    exact fun h4 => hcon c hc.1 hc.2 (h4 (ha.trans_lt hc.1))
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

end Helly

section Limit

variable {α : Type*} {l : Filter α} {V : α → ℝ} {Z : α → ℂ → ℂ} {Φ : ℂ → ℂ}

/-- The lower bound at `λ = 1` that enters the bound of the number of zeros. -/
noncomputable def P1 (Φ : ℂ → ℂ) : ℝ := |(Φ 1).re| + 1

/-- The partition functions of large systems have the properties of `Good` with constants proportional to the volume. -/
lemma Family.good (h : Family l V Z Φ) {C₀ : ℝ} (hg : Growth l V Z C₀) : ∀ᶠ n in l, 0 < V n ∧ Good (Z n) (C₀ * V n) (P1 Φ * V n) := by
  have hV0 : ∀ᶠ n in l, 0 < V n := h.V_lim.eventually_gt_atTop 0
  have h1 := (h.conv 1 (Or.inr (by rw [Complex.one_re]; exact one_pos))).eventually (lt_mem_nhds (show -(Φ 1).re - 1 < -(Φ 1).re by linarith))
  filter_upwards [hV0, h.ly, h.nz, hg.2, h1] with n hVn hly hnz hgr h2
  refine ⟨hVn, hly, hnz, mul_nonneg hg.1 hVn.le, hgr, mul_nonneg (by unfold P1; positivity) hVn.le, ?_⟩
  rw [← div_eq_inv_mul, lt_div_iff₀ hVn] at h2
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (Φ 1).re) hVn.le
  unfold P1; linarith

/-- The number of zeros in `(-a, 0)`, divided by the volume. -/
noncomputable def NV (V : α → ℝ) (Z : α → ℂ → ℂ) (n : α) (a : ℝ) : ℝ := (V n)⁻¹ * (zeroCount (Z n) a : ℝ)

/-- **`N_T(a) ≤ C' (1 + a)^(3/2)`** for all large systems, with one constant (Jensen). -/
lemma Family.counting (h : Family l V Z Φ) {C₀ : ℝ} (hg : Growth l V Z C₀) : ∀ᶠ n in l, Counting (NV V Z n) (cJ C₀ (P1 Φ)) := by
  filter_upwards [h.good hg] with n ⟨hVn, hG⟩
  have h1 := hG.counting
  have h2 : cJ (C₀ * V n) (P1 Φ * V n) = V n * cJ C₀ (P1 Φ) := by unfold cJ; ring
  refine ⟨cJ_nonneg hg.1 (by unfold P1; positivity), fun a ha => mul_nonneg (inv_nonneg.2 hVn.le) (h1.nonneg a ha), fun a ha b hb hab => mul_le_mul_of_nonneg_left (h1.mono ha hb hab) (inv_nonneg.2 hVn.le), fun a ha => ?_⟩
  have h3 := h1.le a ha
  rw [h2] at h3
  rw [NV, ← div_eq_inv_mul, div_le_iff₀ hVn]
  refine h3.trans (le_of_eq ?_)
  ring

/-- The second derivatives of the free energies converge. -/
lemma Family.tendsto_second [l.NeBot] (h : Family l V Z Φ) {z : ℂ} (hz : z ∈ cutPlane 0) :
    Tendsto (fun n => ((V n)⁻¹ : ℂ) * -deriv (fun w => deriv (Z n) w / Z n w) z) l (𝓝 (deriv (deriv Φ) z)) := by
  have hopen := isOpen_cutPlane 0
  have hne : ∀ᶠ n in l, ∀ w ∈ cutPlane 0, Z n w ≠ 0 := by
    filter_upwards [h.ly, h.nz] with n hly hnz w hw
    by_cases him : w.im = 0
    · rcases mem_cutPlane_zero.1 hw with h1 | h1
      · exact absurd him h1
      · have h2 : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
        rw [h2]; exact hnz _ h1.le
    · exact hly.ne_zero ⟨((0 : ℝ) : ℂ), hnz 0 le_rfl⟩ him
  have hqd : ∀ᶠ n in l, DifferentiableOn ℂ (fun w => deriv (Z n) w / Z n w) (cutPlane 0) := by
    filter_upwards [h.ly, hne] with n hly h1
    exact ((hly.differentiable.differentiableOn (s := cutPlane 0)).deriv hopen).div hly.differentiable.differentiableOn h1
  have hd : ∀ᶠ n in l, DifferentiableOn ℂ (fun w => -((V n : ℂ)⁻¹ * (deriv (Z n) w / Z n w))) (cutPlane 0) := by
    filter_upwards [hqd] with n h1 using (h1.const_mul _).neg
  obtain ⟨G, hG, hGloc⟩ := FalseVacuum.vitali_on (l := l) (cutMap (a := 0) (x₀ := 1) one_pos) hd (fun K hK hKc => by
    obtain ⟨C, hC⟩ := h.derbd K hK hKc
    refine ⟨C, ?_⟩
    filter_upwards [hC] with n h1 w hw
    rw [norm_neg]; exact h1 w hw) one_pos fun x _ hx => ⟨_, h.der x hx⟩
  have hGΦ : EqOn G (deriv Φ) (cutPlane 0) := fun w hw => tendsto_nhds_unique (hGloc.tendsto_at hw) (h.der w hw)
  have h1 := (hGloc.deriv hd hopen).tendsto_at hz
  have h2 : deriv G z = deriv (deriv Φ) z := Filter.EventuallyEq.deriv_eq (by filter_upwards [hopen.mem_nhds hz] with w hw using hGΦ hw)
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [hqd] with n h3
  rw [Function.comp_apply, deriv.fun_neg, deriv_const_mul _ (h3.differentiableAt (hopen.mem_nhds hz))]; ring

/-- **Eq. (3.13)** for a limit point `N` of the counting functions along a sequence `u` of systems: `E₀''(z) = ∫ 2 N(a)/(z + a)³ da`, the integral `∫ dN(a)/(z + a)²` after an integration by parts. -/
theorem Family.limit_point [l.NeBot] (h : Family l V Z Φ) {C₀ : ℝ} (hg : Growth l V Z C₀) {u : ℕ → α} (hu : Tendsto u atTop l) {N : ℝ → ℝ} {C : ℝ} (hN : Counting N C)
    (hlim : ∀ a : ℝ, 0 < a → ContinuousAt N a → Tendsto (fun j => NV V Z (u j) a) atTop (𝓝 (N a))) {z : ℂ} (hz : z ∈ cutPlane 0) :
    deriv (deriv Φ) z = ∫ a in Ioi (0 : ℝ), (N a : ℂ) * k3 z a := by
  obtain ⟨c, hc, r, hr, hz1⟩ := lower_growth le_rfl (mem_neg_zero hz)
  have hz2 := hz1 z (mem_ball_self hr)
  have hkm : AEStronglyMeasurable (k3 z) (volume.restrict (Ioi 0)) := ((continuousOn_k3 hz).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hkB : ∀ a : ℝ, 0 < a → ‖k3 z a‖ ≤ 2 / c ^ 3 * ((a + 1) ^ 3)⁻¹ := fun a ha => k3_bound le_rfl hc hz2 ha
  refine tendsto_nhds_unique ((h.tendsto_second hz).comp hu) ?_
  -- dominated convergence
  have h1 : Tendsto (fun j => ∫ a in Ioi (0 : ℝ), (NV V Z (u j) a : ℂ) * k3 z a) atTop (𝓝 (∫ a in Ioi (0 : ℝ), (N a : ℂ) * k3 z a)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => cJ C₀ (P1 Φ) * (2 / c ^ 3) * (a + 1) ^ (-(3 / 2) : ℝ)) ?_ ?_ (integrableOn_major _ 0 le_rfl) ?_
    · filter_upwards [hu.eventually (h.counting hg)] with j hj using (hj.aesm le_rfl).mul hkm
    · filter_upwards [hu.eventually (h.counting hg)] with j hj
      exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => (hj.integrableOn le_rfl hkm hkB).2 a ha)
    · filter_upwards [hN.ae_continuousAt, ae_restrict_mem measurableSet_Ioi] with a ha ha0
      exact ((Complex.continuous_ofReal.tendsto _).comp (hlim a ha0 ha)).mul_const _
  refine h1.congr' ?_
  filter_upwards [hu.eventually (h.good hg)] with j ⟨hVn, hG⟩
  rw [Function.comp_apply, hG.hadamard hz, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  beta_reduce
  rw [NV]; push_cast; ring

end Limit

end FreeEnergy

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate

namespace FreeEnergy

/-! ### Two integrations -/

section Integrate

variable {N : ℝ → ℝ} {C b : ℝ}

/-- Differentiation under the integral sign for kernels of the order `a^(-3)`. -/
lemma Counting.hasDerivAt (hN : Counting N C) (hb : 0 ≤ b) {k k' : ℂ → ℝ → ℂ} {z₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (h1 : ∀ z ∈ ball z₀ r, AEStronglyMeasurable (k z) (volume.restrict (Ioi b))) (h2 : AEStronglyMeasurable (k' z₀) (volume.restrict (Ioi b)))
    (h3 : ∀ a : ℝ, b < a → ‖k z₀ a‖ ≤ B * ((a + 1) ^ 3)⁻¹) (h4 : ∀ z ∈ ball z₀ r, ∀ a : ℝ, b < a → ‖k' z a‖ ≤ B * ((a + 1) ^ 3)⁻¹)
    (h5 : ∀ z ∈ ball z₀ r, ∀ a : ℝ, b < a → HasDerivAt (fun z => k z a) (k' z a) z) :
    HasDerivAt (fun z => ∫ a in Ioi b, (N a : ℂ) * k z a) (∫ a in Ioi b, (N a : ℂ) * k' z₀ a) z₀ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun a => C * B * (a + 1) ^ (-(3 / 2) : ℝ)) (F := fun z a => (N a : ℂ) * k z a) (F' := fun z a => (N a : ℂ) * k' z a)
    (ball_mem_nhds z₀ hr) ?_ (hN.integrableOn hb (h1 z₀ (mem_ball_self hr)) h3).1 ((hN.aesm hb).mul h2) ?_ (integrableOn_major (C * B) b hb) ?_).2
  · filter_upwards [ball_mem_nhds z₀ hr] with z hz using (hN.aesm hb).mul (h1 z hz)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha z hz => ?_)
    have ha' : b < a := ha
    have ha0 : 0 < a := by linarith
    have ha1 : 0 < a + 1 := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hN.nonneg a ha0), ← rpow_three_half ha1]
    have := hN.C0
    refine (mul_le_mul (hN.le a ha0) (h4 z hz a ha') (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha z hz => (h5 z hz a ha).const_mul _)

lemma hasDerivAt_sder {a : ℝ} {z : ℂ} (hz : z + (a : ℂ) ≠ 0) : HasDerivAt (fun z => sder z a) (k3 z a) z := by
  have h1 := HasDerivAt.comp z (hasDerivAt_inv_sq hz) ((hasDerivAt_id z).add_const (a : ℂ))
  have h2 := h1.const_add (((0 : ℂ) + (a : ℂ)) ^ 2)⁻¹
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_deriv ?_
  · rw [sder, sub_eq_add_neg]; rfl
  · rw [k3, mul_one]; rfl

/-- The integral `z² ∫ N(a)/(a² (a + z)) da` of Eq. (3.6). -/
noncomputable def Tint (N : ℝ → ℝ) (b : ℝ) (z : ℂ) : ℂ := ∫ a in Ioi b, (N a : ℂ) * sker z a

/-- Its derivative. -/
noncomputable def Tder (N : ℝ → ℝ) (b : ℝ) (z : ℂ) : ℂ := ∫ a in Ioi b, (N a : ℂ) * sder z a

/-- A disc around a point of the cut plane, with a uniform lower bound of `|z + a|`. -/
lemma exists_disc (hb : 0 ≤ b) {z₀ : ℂ} (hz₀ : z₀ ∈ cutPlane (-b)) : ∃ r > 0, ∃ c > 0, (∀ z ∈ ball z₀ r, z ∈ cutPlane (-b)) ∧ (∀ z ∈ ball z₀ r, ‖z‖ ≤ ‖z₀‖ + 1) ∧
    (∀ z ∈ ball z₀ r, ∀ a : ℝ, b ≤ a → c * (1 + a) ≤ ‖z + (a : ℂ)‖) ∧ ∀ z ∈ ball z₀ r, ∀ a : ℝ, b ≤ a → z + (a : ℂ) ≠ 0 := by
  obtain ⟨c, hc, r₁, hr₁, h1⟩ := lower_growth hb hz₀
  obtain ⟨r₂, hr₂, h2⟩ := Metric.isOpen_iff.1 (isOpen_cutPlane (-b)) z₀ hz₀
  refine ⟨min r₁ (min r₂ 1), lt_min hr₁ (lt_min hr₂ one_pos), c, hc, fun z hz => h2 (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz), fun z hz => ?_,
    fun z hz => h1 z (ball_subset_ball (min_le_left _ _) hz), fun z hz a ha => ?_⟩
  · have h3 := norm_le_norm_add_norm_sub' z z₀
    have h4 := (mem_ball_iff_norm.1 hz).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  · have h3 := h1 z (ball_subset_ball (min_le_left _ _) hz) a ha
    have h4 : 0 < 1 + a := by linarith
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h3)

lemma aesm_k3 {b : ℝ} {z : ℂ} (hz : ∀ a : ℝ, b ≤ a → z + (a : ℂ) ≠ 0) : AEStronglyMeasurable (k3 z) (volume.restrict (Ioi b)) := by
  have h1 : ∀ a ∈ Ioi b, (z + (a : ℂ)) ^ 3 ≠ 0 := fun a ha => pow_ne_zero 3 (hz a (mem_Ioi.1 ha).le)
  have h2 : Continuous fun a : ℝ => (z + (a : ℂ)) ^ 3 := by fun_prop
  exact (continuousOn_const.mul (h2.continuousOn.inv₀ h1)).aestronglyMeasurable measurableSet_Ioi

lemma aesm_sder (hb : 0 < b) {z : ℂ} (hz : ∀ a : ℝ, b ≤ a → z + (a : ℂ) ≠ 0) : AEStronglyMeasurable (sder z) (volume.restrict (Ioi b)) := by
  have h1 : ∀ a ∈ Ioi b, (z + (a : ℂ)) ^ 2 ≠ 0 := fun a ha => pow_ne_zero 2 (hz a (mem_Ioi.1 ha).le)
  have h0 : ∀ a ∈ Ioi b, ((0 : ℂ) + (a : ℂ)) ^ 2 ≠ 0 := fun a ha => pow_ne_zero 2 (by rw [zero_add]; exact_mod_cast (hb.trans (mem_Ioi.1 ha)).ne')
  have h2 : Continuous fun a : ℝ => (z + (a : ℂ)) ^ 2 := by fun_prop
  have h3 : Continuous fun a : ℝ => ((0 : ℂ) + (a : ℂ)) ^ 2 := by fun_prop
  exact ((h3.continuousOn.inv₀ h0).sub (h2.continuousOn.inv₀ h1)).aestronglyMeasurable measurableSet_Ioi

lemma sder_bound (hb : 0 < b) {z : ℂ} {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (hz : ∀ a : ℝ, b ≤ a → c * (1 + a) ≤ ‖z + (a : ℂ)‖)
    (h0 : ∀ a : ℝ, b ≤ a → c' * (1 + a) ≤ ‖(0 : ℂ) + (a : ℂ)‖) {R : ℝ} (hR : ‖z‖ ≤ R) {a : ℝ} (ha : b < a) : ‖sder z a‖ ≤ R * (R + 2) / (c ^ 2 * c' ^ 2) * ((a + 1) ^ 3)⁻¹ := by
  have h1 := kernel_bound hb.le hc hc' hz h0 ha.le
  rw [sub_zero, norm_zero, add_zero] at h1
  refine h1.trans ?_
  have h2 := norm_nonneg z
  have ha1 : 0 < a + 1 := by linarith
  have hR0 : 0 ≤ R := h2.trans hR
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  gcongr

/-- **The first derivative of the integral.** -/
theorem Counting.hasDerivAt_Tint (hN : Counting N C) (hb : 0 < b) {z₀ : ℂ} (hz₀ : z₀ ∈ cutPlane (-b)) : HasDerivAt (Tint N b) (Tder N b z₀) z₀ := by
  obtain ⟨r, hr, c, hc, -, hn, h1, h2⟩ := exists_disc hb.le hz₀
  obtain ⟨r', hr', c', hc', -, -, h0, -⟩ := exists_disc hb.le (zero_mem_cutPlane hb)
  have h0' := h0 0 (mem_ball_self hr')
  have hz1 := mem_ball_self (x := z₀) hr
  set R : ℝ := ‖z₀‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  set B : ℝ := R * (R + 2) / (c ^ 2 * c' ^ 2) + R ^ 2 * (1 / ((b / (1 + b)) ^ 2 * c)) with hB
  have hB1 : 0 ≤ R * (R + 2) / (c ^ 2 * c' ^ 2) := by positivity
  have hB2 : 0 ≤ R ^ 2 * (1 / ((b / (1 + b)) ^ 2 * c)) := by positivity
  have hpos : ∀ a : ℝ, b < a → 0 ≤ ((a + 1) ^ 3)⁻¹ := fun a ha => by
    have : 0 < a + 1 := by linarith
    positivity
  refine hN.hasDerivAt hb.le hr (B := B) (fun z hz => (continuousOn_sker hb (h2 z hz)).aestronglyMeasurable measurableSet_Ioi) (aesm_sder hb (h2 z₀ hz1)) (fun a ha => ?_)
    (fun z hz a ha => ?_) fun z hz a ha => hasDerivAt_sker (hb.trans ha) (h2 z hz a ha.le)
  · rw [sker_eq, norm_mul, norm_pow]
    have h3 := norm_sk_le hb hc (h1 z₀ hz1) ha.le
    calc ‖z₀‖ ^ 2 * ‖sk z₀ a‖ ≤ R ^ 2 * (1 / ((b / (1 + b)) ^ 2 * c) * ((a + 1) ^ 3)⁻¹) := by
          refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hn z₀ hz1) 2) h3 (norm_nonneg _) (by positivity)
      _ = R ^ 2 * (1 / ((b / (1 + b)) ^ 2 * c)) * ((a + 1) ^ 3)⁻¹ := by ring
      _ ≤ B * ((a + 1) ^ 3)⁻¹ := mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (hpos a ha)
  · refine (sder_bound hb hc hc' (h1 z hz) h0' (hn z hz) ha).trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (hpos a ha)

/-- **The second derivative of the integral.** -/
theorem Counting.hasDerivAt_Tder (hN : Counting N C) (hb : 0 < b) {z₀ : ℂ} (hz₀ : z₀ ∈ cutPlane (-b)) : HasDerivAt (Tder N b) (∫ a in Ioi b, (N a : ℂ) * k3 z₀ a) z₀ := by
  obtain ⟨r, hr, c, hc, -, hn, h1, h2⟩ := exists_disc hb.le hz₀
  obtain ⟨r', hr', c', hc', -, -, h0, -⟩ := exists_disc hb.le (zero_mem_cutPlane hb)
  have h0' := h0 0 (mem_ball_self hr')
  have hz1 := mem_ball_self (x := z₀) hr
  set R : ℝ := ‖z₀‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  set B : ℝ := R * (R + 2) / (c ^ 2 * c' ^ 2) + 2 / c ^ 3 with hB
  have hB1 : 0 ≤ R * (R + 2) / (c ^ 2 * c' ^ 2) := by positivity
  have hB2 : 0 ≤ 2 / c ^ 3 := by positivity
  have hpos : ∀ a : ℝ, b < a → 0 ≤ ((a + 1) ^ 3)⁻¹ := fun a ha => by
    have : 0 < a + 1 := by linarith
    positivity
  refine hN.hasDerivAt hb.le hr (B := B) (fun z hz => aesm_sder hb (h2 z hz)) (aesm_k3 (h2 z₀ hz1)) (fun a ha => ?_)
    (fun z hz a ha => ?_) fun z hz a ha => hasDerivAt_sder (h2 z hz a ha.le)
  · refine (sder_bound hb hc hc' (h1 z₀ hz1) h0' (hn z₀ hz1) ha).trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (hpos a ha)
  · refine (k3_bound hb.le hc (h1 z hz) ha).trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (hpos a ha)

lemma Tint_zero (N : ℝ → ℝ) (b : ℝ) : Tint N b 0 = 0 := by
  have h1 : (fun a : ℝ => (N a : ℂ) * sker 0 a) = fun _ => 0 := by ext a; rw [sker]; simp
  rw [Tint, h1, integral_zero]

lemma Tder_zero (N : ℝ → ℝ) (b : ℝ) : Tder N b 0 = 0 := by
  have h1 : (fun a : ℝ => (N a : ℂ) * sder 0 a) = fun _ => 0 := by ext a; rw [sder, sub_self, mul_zero]
  rw [Tder, h1, integral_zero]

/-- On the real axis the integral is real. -/
lemma Tint_real (N : ℝ → ℝ) (b x : ℝ) : (Tint N b x).im = 0 := by
  have h1 : (fun a : ℝ => (N a : ℂ) * sker x a) = fun a : ℝ => ((N a * (x ^ 2 / (a ^ 2 * (a + x))) : ℝ) : ℂ) := by
    ext a; rw [sker]; push_cast; ring
  rw [Tint, h1, integral_complex_ofReal, Complex.ofReal_im]

/-- **Two integrations.** Let `Φ` be analytic off the negative axis, real on the positive axis, with `Φ''(z) = ∫ 2 N(a)/(z + a)³ da`, and let `N` vanish on `(0, b]`. Then `Φ(z) = β + α z + z² ∫ N(a)/(a² (a + z)) da` with real numbers `α`, `β`. -/
theorem exists_affine (hN : Counting N C) (hb : 0 < b) (hNb : ∀ a : ℝ, 0 < a → a ≤ b → N a = 0) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ (cutPlane 0)) (hreal : ∀ x : ℝ, 0 < x → (Φ x).im = 0)
    (h2 : ∀ z ∈ cutPlane 0, deriv (deriv Φ) z = ∫ a in Ioi (0 : ℝ), (N a : ℂ) * k3 z a) : ∃ α β : ℝ, ∀ z ∈ cutPlane 0, Φ z = β + α * z + Tint N b z := by
  have hopen := isOpen_cutPlane 0
  have hconn : IsPreconnected (cutPlane 0) := isPreconnected_of_discMap (cutMap (a := 0) (x₀ := 1) one_pos)
  have hsub : cutPlane 0 ⊆ cutPlane (-b) := fun w hw => by
    rcases mem_cutPlane_zero.1 hw with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have hrm : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ cutPlane 0 := fun x hx => Or.inr (by rw [Complex.ofReal_re]; exact hx)
  have h1m := hrm 1 one_pos
  -- the first derivatives differ by a constant
  have e1 : ∀ z ∈ cutPlane 0, HasDerivAt (fun z => deriv Φ z - Tder N b z) 0 z := fun z hz => by
    have k1 := (((hΦ.deriv hopen).differentiableAt (hopen.mem_nhds hz)).hasDerivAt).sub (hN.hasDerivAt_Tder hb (hsub hz))
    refine k1.congr_deriv ?_
    rw [h2 z hz, sub_eq_zero]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hb.le) fun a ha => ?_
    rw [hNb a ha.1 (not_lt.1 ha.2), Complex.ofReal_zero, zero_mul]
  set α : ℂ := deriv Φ ((1 : ℝ) : ℂ) - Tder N b ((1 : ℝ) : ℂ) with hα
  have e2 : ∀ z ∈ cutPlane 0, deriv Φ z - Tder N b z = α := fun z hz =>
    hopen.is_const_of_deriv_eq_zero hconn (fun w hw => (e1 w hw).differentiableAt.differentiableWithinAt) (fun w hw => (e1 w hw).deriv) hz h1m
  have e3 : ∀ z ∈ cutPlane 0, HasDerivAt (fun z => Φ z - α * z - Tint N b z) 0 z := fun z hz => by
    have k1 := ((hΦ.differentiableAt (hopen.mem_nhds hz)).hasDerivAt.sub ((hasDerivAt_id z).const_mul α)).sub (hN.hasDerivAt_Tint hb (hsub hz))
    refine k1.congr_deriv ?_
    rw [mul_one, ← e2 z hz]; ring
  set β : ℂ := Φ ((1 : ℝ) : ℂ) - α * ((1 : ℝ) : ℂ) - Tint N b ((1 : ℝ) : ℂ) with hβ
  have e4 : ∀ z ∈ cutPlane 0, Φ z = β + α * z + Tint N b z := fun z hz => by
    have k1 : Φ z - α * z - Tint N b z = β := hopen.is_const_of_deriv_eq_zero hconn (fun w hw => (e3 w hw).differentiableAt.differentiableWithinAt) (fun w hw => (e3 w hw).deriv) hz h1m
    linear_combination k1
  -- both constants are real
  have e5 : ∀ x : ℝ, 0 < x → β.im + α.im * x = 0 := fun x hx => by
    have k1 := congrArg Complex.im (e4 x (hrm x hx))
    rw [hreal x hx, Complex.add_im, Complex.add_im, Tint_real, Complex.im_mul_ofReal] at k1
    linarith
  have k1 := e5 1 one_pos
  have k2 := e5 2 two_pos
  have hα0 : α.im = 0 := by linarith
  have hβ0 : β.im = 0 := by linarith
  refine ⟨α.re, β.re, fun z hz => ?_⟩
  have h3 : ((α.re : ℝ) : ℂ) = α := Complex.ext rfl (by rw [Complex.ofReal_im, hα0])
  have h4 : ((β.re : ℝ) : ℂ) = β := Complex.ext rfl (by rw [Complex.ofReal_im, hβ0])
  rw [h3, h4]; exact e4 z hz

end Integrate

end FreeEnergy

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate Real

namespace FreeEnergy

/-! ### The boundary values on the cut -/

section Boundary

/-- The kernel of Poisson. -/
noncomputable def pk (δ x : ℝ) : ℝ := δ / (x ^ 2 + δ ^ 2)

/-- The kernel of Poisson picks out the value of a bounded function at a point of continuity. -/
lemma tendsto_poisson {G : ℝ → ℝ} (hG : Measurable G) {B : ℝ} (hB : ∀ a, |G a| ≤ B) {s : ℝ} (hs : ContinuousAt G s) :
    Tendsto (fun δ : ℝ => ∫ a, G a * pk δ (a - s)) (𝓝[>] 0) (𝓝 (π * G s)) := by
  have h1 : ∀ δ : ℝ, 0 < δ → ∫ a, G a * pk δ (a - s) = ∫ t : ℝ, G (s + δ * t) * (1 + t ^ 2)⁻¹ := fun δ hδ => by
    have e1 := MeasureTheory.Measure.integral_comp_mul_left (fun a : ℝ => G (s + a) * pk δ a) δ
    have e2 := MeasureTheory.integral_add_left_eq_self (μ := volume) (fun a : ℝ => G a * pk δ (a - s)) s
    simp only [add_sub_cancel_left] at e2
    rw [e2, abs_of_pos (inv_pos.2 hδ), smul_eq_mul] at e1
    have e3 : ∫ a, G a * pk δ (a - s) = δ * ∫ t : ℝ, G (s + δ * t) * pk δ (δ * t) := by rw [e1]; field_simp
    rw [e3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [pk]
    have h2 : (δ * t) ^ 2 + δ ^ 2 ≠ 0 := by positivity
    have h3 : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hint : Integrable fun t : ℝ => B * (1 + t ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul B
  have h2 : Tendsto (fun δ : ℝ => ∫ t : ℝ, G (s + δ * t) * (1 + t ^ 2)⁻¹) (𝓝[>] 0) (𝓝 (∫ t : ℝ, G s * (1 + t ^ 2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => B * (1 + t ^ 2)⁻¹) ?_ ?_ hint ?_
    · refine Eventually.of_forall fun δ => ?_
      have h3 : Measurable fun t : ℝ => G (s + δ * t) := hG.comp (by fun_prop)
      have h4 : Measurable fun t : ℝ => (1 + t ^ 2)⁻¹ := by fun_prop
      exact (h3.mul h4).aestronglyMeasurable
    · refine Eventually.of_forall fun δ => Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + t ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
    · refine Eventually.of_forall fun t => Tendsto.mul_const _ ?_
      have h3 : Tendsto (fun δ : ℝ => s + δ * t) (𝓝[>] 0) (𝓝 s) := by
        have h4 : Continuous fun δ : ℝ => s + δ * t := by fun_prop
        have h5 := h4.tendsto 0
        rw [zero_mul, add_zero] at h5
        exact h5.mono_left nhdsWithin_le_nhds
      exact hs.tendsto.comp h3
  rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ using (h1 δ hδ).symm

variable {N : ℝ → ℝ} {C b : ℝ}

lemma sker_split {a : ℝ} (ha : (a : ℂ) ≠ 0) {w : ℂ} (h : (a : ℂ) + w ≠ 0) : sker w a = (w - a) * (((a ^ 2)⁻¹ : ℝ) : ℂ) + ((a : ℂ) + w)⁻¹ := by
  rw [sker]; push_cast; field_simp; ring

/-- The imaginary part of the kernel of Eq. (3.6) above the point `-s` of the cut. -/
lemma sker_im {a s δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) : (sker (((-s : ℝ) : ℂ) + δ * Complex.I) a).im = δ * (a ^ 2)⁻¹ - pk δ (a - s) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have him : ((a : ℂ) + (((-s : ℝ) : ℂ) + δ * Complex.I)).im = δ := by simp
  have hre : ((a : ℂ) + (((-s : ℝ) : ℂ) + δ * Complex.I)).re = a - s := by simp; ring
  have h1 : (a : ℂ) + (((-s : ℝ) : ℂ) + δ * Complex.I) ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at him; exact hδ.ne him
  have h2 : ((((-s : ℝ) : ℂ) + δ * Complex.I) - a).im = δ := by simp
  rw [sker_split ha0 h1, Complex.add_im, Complex.im_mul_ofReal, h2, Complex.inv_im, Complex.normSq_apply, him, hre, pk, neg_div]
  ring

/-- **The boundary values on the cut.** At every point `s > 0` at which `N` is continuous, `Im [z² ∫ N(a)/(a² (a + z)) da] → -π N(s)` for `z = -s + iδ`, `δ → 0+`. -/
theorem Counting.boundary (hN : Counting N C) (hb : 0 < b) (hNb : ∀ a : ℝ, 0 < a → a ≤ b → N a = 0) {s : ℝ} (hs : 0 < s) (hsc : ContinuousAt N s) :
    Tendsto (fun δ : ℝ => (Tint N b (((-s : ℝ) : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (-(π * N s))) := by
  have hC := hN.C0
  set M : ℝ := max (s + 1) (b + 1) with hM
  have hbM : b < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hsM : s + 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  -- the part near the point
  set G : ℝ → ℝ := (Ioc b M).indicator fun a => if 0 < a then N a else 0 with hG
  have hGm : Measurable G := by
    refine Measurable.indicator (Monotone.measurable fun a a' haa => ?_) measurableSet_Ioc
    split_ifs with h1 h2 h2
    · exact hN.mono h1 h2 haa
    · exact absurd (h1.trans_le haa) h2
    · exact hN.nonneg a' h2
    · exact le_rfl
  have hGin : ∀ a ∈ Ioc b M, G a = N a := fun a ha => by rw [hG, indicator_of_mem ha, ite_eq_left (hb.trans ha.1)]
  have hGout : ∀ a ∉ Ioc b M, G a = 0 := fun a ha => indicator_of_notMem ha _
  have hGB : ∀ a, |G a| ≤ N M := fun a => by
    by_cases ha : a ∈ Ioc b M
    · have ha0 : 0 < a := hb.trans ha.1
      rw [hGin a ha, abs_of_nonneg (hN.nonneg a ha0)]
      exact hN.mono ha0 hM0 ha.2
    · rw [hGout a ha, abs_zero]; exact hN.nonneg M hM0
  have hGN : G =ᶠ[𝓝 s] N := by
    filter_upwards [lt_mem_nhds hs, gt_mem_nhds (show s < M by linarith)] with a ha1 ha2
    by_cases hab : a ≤ b
    · rw [hGout a fun h => absurd h.1 (not_lt.2 hab), hNb a ha1 hab]
    · exact hGin a ⟨not_le.1 hab, ha2.le⟩
  have h1 := tendsto_poisson hGm hGB (hsc.congr hGN.symm)
  rw [hGN.eq_of_nhds] at h1
  -- the remaining terms are of the order `δ`
  set κ : ℝ := (s + 1) ^ 2 * (4 * (s + 2) ^ 2) with hκ
  have hfar : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a : ℝ, M < a → |δ * (a ^ 2)⁻¹ - pk δ (a - s)| ≤ δ * κ * ((a + 1) ^ 3)⁻¹ := fun δ hδ hδ1 a ha => by
    have ha1 : 1 < a := by linarith
    have has : (a + 1) / (s + 2) ≤ a - s := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hq : 0 < (a + 1) / (s + 2) := by positivity
    have has0 : 0 < a - s := hq.trans_le has
    have e1 : δ * (a ^ 2)⁻¹ - pk δ (a - s) = δ * ((s ^ 2 - 2 * a * s + δ ^ 2) / (a ^ 2 * ((a - s) ^ 2 + δ ^ 2))) := by
      rw [pk]
      have : a ^ 2 ≠ 0 := by positivity
      have : (a - s) ^ 2 + δ ^ 2 ≠ 0 := by positivity
      field_simp; ring
    have e2 : |s ^ 2 - 2 * a * s + δ ^ 2| ≤ (s + 1) ^ 2 * (a + 1) := by
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
      rw [abs_le]; constructor <;> nlinarith [mul_pos hs (show 0 < a by linarith), sq_nonneg s, sq_nonneg δ, mul_nonneg (sq_nonneg s) (show 0 ≤ a by linarith)]
    have e3 : ((a + 1) / 2) ^ 2 * ((a + 1) / (s + 2)) ^ 2 ≤ a ^ 2 * ((a - s) ^ 2 + δ ^ 2) := by
      refine mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) ?_ (by positivity) (by positivity)
      have := pow_le_pow_left₀ hq.le has 2
      nlinarith [sq_nonneg δ]
    have e4 : 0 < ((a + 1) / 2) ^ 2 * ((a + 1) / (s + 2)) ^ 2 := by positivity
    rw [e1, abs_mul, abs_of_pos hδ, abs_div, abs_of_pos (e4.trans_le e3), show δ * κ * ((a + 1) ^ 3)⁻¹ = δ * (κ * ((a + 1) ^ 3)⁻¹) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    refine (div_le_div₀ (by positivity) e2 e4 e3).trans (le_of_eq ?_)
    rw [hκ]
    have : a + 1 ≠ 0 := by linarith
    have : s + 2 ≠ 0 := by linarith
    field_simp
    norm_num
  -- the integral in three parts
  have hker : ∀ δ : ℝ, 0 < δ → IntegrableOn (fun a : ℝ => (N a : ℂ) * sker (((-s : ℝ) : ℂ) + δ * Complex.I) a) (Ioi b) := fun δ hδ => by
    have hz : (((-s : ℝ) : ℂ) + δ * Complex.I) ∈ cutPlane (-b) := Or.inl (by simp; exact hδ.ne')
    obtain ⟨r, hr, c, hc, -, -, k1, k2⟩ := exists_disc hb.le hz
    refine (hN.integrableOn hb.le (B := ‖((-s : ℝ) : ℂ) + δ * Complex.I‖ ^ 2 * (1 / ((b / (1 + b)) ^ 2 * c))) ((continuousOn_sker hb (k2 _ (mem_ball_self hr))).aestronglyMeasurable measurableSet_Ioi) fun a ha => ?_).1
    rw [sker_eq, norm_mul, norm_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_sk_le hb hc (k1 _ (mem_ball_self hr)) ha.le) (by positivity)
  have h2 : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → |(Tint N b (((-s : ℝ) : ℂ) + δ * Complex.I)).im - -(∫ a, G a * pk δ (a - s))| ≤
      δ * (∫ a in Ioc b M, N a * (a ^ 2)⁻¹) + δ * ∫ a in Ioi M, C * κ * (a + 1) ^ (-(3 / 2) : ℝ) := fun δ hδ hδ1 => by
    have i0 := (hker δ hδ).im
    have e0 : (Tint N b (((-s : ℝ) : ℂ) + δ * Complex.I)).im = ∫ a in Ioi b, N a * (δ * (a ^ 2)⁻¹ - pk δ (a - s)) := by
      have k1 := integral_im (hker δ hδ)
      change (∫ a in Ioi b, (N a : ℂ) * sker (((-s : ℝ) : ℂ) + δ * Complex.I) a).im = _
      have k2 : (∫ a in Ioi b, (N a : ℂ) * sker (((-s : ℝ) : ℂ) + δ * Complex.I) a).im = ∫ a in Ioi b, ((N a : ℂ) * sker (((-s : ℝ) : ℂ) + δ * Complex.I) a).im := k1.symm
      rw [k2]
      refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
      rw [Complex.im_ofReal_mul, sker_im (hb.trans ha) hδ]
    have i1 : IntegrableOn (fun a : ℝ => N a * (δ * (a ^ 2)⁻¹ - pk δ (a - s))) (Ioi b) := by
      refine (Integrable.congr i0 ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => ?_)))
      change ((N a : ℂ) * sker (((-s : ℝ) : ℂ) + δ * Complex.I) a).im = _
      rw [Complex.im_ofReal_mul, sker_im (hb.trans ha) hδ]
    have hNmon : MonotoneOn N (Icc b M) := hN.mono.mono fun a ha => hb.trans_le ha.1
    have hNi : IntegrableOn N (Ioc b M) := (hNmon.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have i2 : IntegrableOn (fun a : ℝ => N a * (a ^ 2)⁻¹) (Ioc b M) := by
      refine Integrable.mul_bdd (c := (b ^ 2)⁻¹) hNi (by fun_prop) ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun a ha => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hb.le ha.1.le 2)
    have i3 : IntegrableOn (fun a : ℝ => N a * pk δ (a - s)) (Ioc b M) := by
      have k1 := i1.mono_set (show Ioc b M ⊆ Ioi b from Ioc_subset_Ioi_self)
      have k2 : IntegrableOn (fun a : ℝ => δ * (N a * (a ^ 2)⁻¹) - N a * (δ * (a ^ 2)⁻¹ - pk δ (a - s))) (Ioc b M) := (i2.const_mul δ).sub k1
      exact k2.congr (Eventually.of_forall fun a => by beta_reduce; ring)
    have e1 : ∫ a, G a * pk δ (a - s) = ∫ a in Ioc b M, N a * pk δ (a - s) := by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      beta_reduce
      by_cases ha : a ∈ Ioc b M
      · rw [hGin a ha, indicator_of_mem ha]
      · rw [hGout a ha, indicator_of_notMem ha, zero_mul]
    have e2 : ∫ a in Ioi b, N a * (δ * (a ^ 2)⁻¹ - pk δ (a - s)) = (δ * (∫ a in Ioc b M, N a * (a ^ 2)⁻¹) - ∫ a in Ioc b M, N a * pk δ (a - s)) + ∫ a in Ioi M, N a * (δ * (a ^ 2)⁻¹ - pk δ (a - s)) := by
      rw [← Ioc_union_Ioi_eq_Ioi hbM.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (i1.mono_set Ioc_subset_Ioi_self) (i1.mono_set (Ioi_subset_Ioi hbM.le)), ← integral_const_mul,
        ← integral_sub (i2.const_mul δ) i3]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun a => by beta_reduce; ring)
    have e3 : |∫ a in Ioi M, N a * (δ * (a ^ 2)⁻¹ - pk δ (a - s))| ≤ δ * ∫ a in Ioi M, C * κ * (a + 1) ^ (-(3 / 2) : ℝ) := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((integrableOn_major (C * κ) M hM0.le).const_mul δ) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => ?_))
      have ha' : M < a := ha
      have ha0 : 0 < a := by linarith
      have ha1 : 0 < a + 1 := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hN.nonneg a ha0), ← rpow_three_half ha1]
      refine (mul_le_mul (hN.le a ha0) (hfar δ hδ hδ1 a ha') (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    have e4 : 0 ≤ ∫ a in Ioc b M, N a * (a ^ 2)⁻¹ := setIntegral_nonneg measurableSet_Ioc fun a ha => mul_nonneg (hN.nonneg a (hb.trans ha.1)) (by positivity)
    rw [e0, e1, e2]
    have e5 : δ * (∫ a in Ioc b M, N a * (a ^ 2)⁻¹) - (∫ a in Ioc b M, N a * pk δ (a - s)) + (∫ a in Ioi M, N a * (δ * (a ^ 2)⁻¹ - pk δ (a - s))) - -(∫ a in Ioc b M, N a * pk δ (a - s)) =
        δ * (∫ a in Ioc b M, N a * (a ^ 2)⁻¹) + ∫ a in Ioi M, N a * (δ * (a ^ 2)⁻¹ - pk δ (a - s)) := by ring
    rw [e5]
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg (mul_nonneg hδ.le e4))) e3)
  -- the limit
  have h3 : Tendsto (fun δ : ℝ => δ * (∫ a in Ioc b M, N a * (a ^ 2)⁻¹) + δ * ∫ a in Ioi M, C * κ * (a + 1) ^ (-(3 / 2) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h4 : Continuous fun δ : ℝ => δ * (∫ a in Ioc b M, N a * (a ^ 2)⁻¹) + δ * ∫ a in Ioi M, C * κ * (a + 1) ^ (-(3 / 2) : ℝ) := by fun_prop
    have h5 := h4.tendsto 0
    rw [zero_mul, zero_mul, add_zero] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun δ : ℝ => (Tint N b (((-s : ℝ) : ℂ) + δ * Complex.I)).im - -(∫ a, G a * pk δ (a - s))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with δ hδ hδ1
    exact h2 δ hδ hδ1.le
  have h5 := h4.add h1.neg
  rw [zero_add] at h5
  exact h5.congr fun δ => by ring

end Boundary

end FreeEnergy

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate Real

namespace FreeEnergy

/-! ### The limit is unique, and it has no jumps -/

section Unique

variable {α : Type*} {l : Filter α} {V : α → ℝ} {Z : α → ℂ → ℂ} {Φ : ℂ → ℂ}

/-- What a limit point `N` of the counting functions has to do with the free energy: `Φ` is the integral over `N` up to a real linear function, and `N` is the boundary value of `-Im Φ/π` wherever it is continuous. -/
structure Dens (Φ : ℂ → ℂ) (N : ℝ → ℝ) (C b : ℝ) : Prop where
  cnt : Counting N C
  zero : ∀ a : ℝ, 0 < a → a ≤ b → N a = 0
  second : ∀ z ∈ cutPlane 0, deriv (deriv Φ) z = ∫ a in Ioi (0 : ℝ), (N a : ℂ) * k3 z a
  affine : ∃ α β : ℝ, ∀ z ∈ cutPlane 0, Φ z = β + α * z + Tint N b z
  bv : ∀ s : ℝ, 0 < s → ContinuousAt N s → Tendsto (fun δ : ℝ => (Φ (((-s : ℝ) : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (-(π * N s)))

/-- **Every limit point has these properties.** `u` is a sequence of systems with `V → ∞`; the zeros in `(-δ, 0)` have the density zero. -/
theorem Family.dens_of_limit [l.NeBot] (h : Family l V Z Φ) {C₀ : ℝ} (hg : Growth l V Z C₀) {δ : ℝ} (hδ : 0 < δ) (hδN : Tendsto (fun n => NV V Z n δ) l (𝓝 0)) {u : ℕ → α} (hu : Tendsto u atTop l)
    {N : ℝ → ℝ} {C : ℝ} (hN : Counting N C) (hlim : ∀ a : ℝ, 0 < a → ContinuousAt N a → Tendsto (fun j => NV V Z (u j) a) atTop (𝓝 (N a))) : Dens Φ N C (δ / 2) := by
  have hz : ∀ a : ℝ, 0 < a → a ≤ δ / 2 → N a = 0 := fun a ha haδ => by
    obtain ⟨c, hc1, hc2, hc⟩ := hN.exists_continuousAt ha.le (show a < δ by linarith)
    have hc0 : 0 < c := ha.trans hc1
    have h1 : N c ≤ 0 := by
      refine le_of_tendsto_of_tendsto (hlim c hc0 hc) (hδN.comp hu) ?_
      filter_upwards [hu.eventually (h.counting hg)] with j hj using hj.mono hc0 hδ hc2.le
    exact le_antisymm ((hN.mono ha hc0 hc1.le).trans h1) (hN.nonneg a ha)
  have h2 : ∀ z ∈ cutPlane 0, deriv (deriv Φ) z = ∫ a in Ioi (0 : ℝ), (N a : ℂ) * k3 z a := fun z hzm => h.limit_point hg hu hN hlim hzm
  obtain ⟨α, β, h3⟩ := exists_affine hN (half_pos hδ) hz h.diff h.real h2
  refine ⟨hN, hz, h2, ⟨α, β, h3⟩, fun s hs hsc => ?_⟩
  have h4 := hN.boundary (half_pos hδ) hz hs hsc
  have h5 : Tendsto (fun δ : ℝ => α * δ) (𝓝[>] 0) (𝓝 0) := by
    have h6 : Continuous fun δ : ℝ => α * δ := by fun_prop
    have h7 := h6.tendsto 0
    rw [mul_zero] at h7; exact h7.mono_left nhdsWithin_le_nhds
  have h6 := h5.add h4
  rw [zero_add] at h6
  refine h6.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  have hm : ((-s : ℝ) : ℂ) + ε * Complex.I ∈ cutPlane 0 := Or.inl (by simp; exact hε'.ne')
  rw [h3 _ hm, Complex.add_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul]
  simp

/-- **The limit is unique**: two limit points agree where both are continuous, because the free energy determines the boundary values. -/
lemma Dens.unique {N N' : ℝ → ℝ} {C C' b b' : ℝ} (h : Dens Φ N C b) (h' : Dens Φ N' C' b') {s : ℝ} (hs : 0 < s) (h1 : ContinuousAt N s) (h2 : ContinuousAt N' s) : N s = N' s := by
  have h3 := tendsto_nhds_unique (h.bv s hs h1) (h'.bv s hs h2)
  have := Real.pi_pos
  have h4 : π * N s = π * N' s := by linarith
  exact mul_left_cancel₀ Real.pi_pos.ne' h4

/-- Common points of continuity. -/
lemma Counting.exists_continuousAt₂ {N N' : ℝ → ℝ} {C C' : ℝ} (hN : Counting N C) (hN' : Counting N' C') {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∃ c, a < c ∧ c < b ∧ ContinuousAt N c ∧ ContinuousAt N' c := by
  have h1 := hN.ae_continuousAt.and hN'.ae_continuousAt
  by_contra hcon
  push Not at hcon
  have h2 : volume (Ioo a b) = 0 := by
    have h3 : ∀ᵐ c : ℝ, c ∈ Ioi (0 : ℝ) → ContinuousAt N c ∧ ContinuousAt N' c := (ae_restrict_iff' measurableSet_Ioi).1 h1
    refine measure_mono_null (fun c hc => ?_) h3
    exact fun h4 => hcon c hc.1 hc.2 (h4 (ha.trans_lt hc.1)).1 (h4 (ha.trans_lt hc.1)).2
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

/-- **The counting functions converge** to one function `N` at all its points of continuity. -/
theorem Family.exists_dens [l.NeBot] [l.IsCountablyGenerated] (h : Family l V Z Φ) {C₀ : ℝ} (hg : Growth l V Z C₀) {δ : ℝ} (hδ : 0 < δ) (hδN : Tendsto (fun n => NV V Z n δ) l (𝓝 0)) :
    ∃ N : ℝ → ℝ, Dens Φ N (cJ C₀ (P1 Φ)) (δ / 2) ∧ ∀ a : ℝ, 0 < a → ContinuousAt N a → Tendsto (fun n => NV V Z n a) l (𝓝 (N a)) := by
  -- a subsequence of every sequence
  have key : ∀ u : ℕ → α, Tendsto u atTop l → ∃ (ψ : ℕ → ℕ) (N : ℝ → ℝ), Tendsto ψ atTop atTop ∧ Dens Φ N (cJ C₀ (P1 Φ)) (δ / 2) ∧ ∀ a : ℝ, 0 < a → ContinuousAt N a → Tendsto (fun j => NV V Z (u (ψ j)) a) atTop (𝓝 (N a)) := by
    intro u hu
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hu.eventually (h.counting hg))
    obtain ⟨φ, N, hφ, hN, h1⟩ := helly (F := fun j => NV V Z (u (j + j₀))) fun j => hj₀ (j + j₀) (Nat.le_add_left _ _)
    have hψ : Tendsto (fun j => φ j + j₀) atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_right (φ j) j₀) hφ.tendsto_atTop
    exact ⟨fun j => φ j + j₀, N, hψ, h.dens_of_limit hg hδ hδN (hu.comp hψ) hN h1, h1⟩
  obtain ⟨u₀, hu₀⟩ := l.exists_seq_tendsto
  obtain ⟨-, N, -, hD, -⟩ := key u₀ hu₀
  refine ⟨N, hD, fun a ha hac => tendsto_of_subseq_tendsto fun u hu => ?_⟩
  obtain ⟨ψ, N', hψ, hD', h1⟩ := key u hu
  refine ⟨ψ, tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · -- a common point of continuity below `a`
    have h2 : ∀ᶠ b in 𝓝[<] a, c < N b := (hac.eventually (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
    obtain ⟨b, hb, hbs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset.1 h2)
    have hba : b < a := hb
    obtain ⟨d, hd1, hd2, hd3, hd4⟩ := hD.cnt.exists_continuousAt₂ hD'.cnt (le_max_right b 0) (max_lt hba ha)
    have hd0 : 0 < d := (le_max_right b 0).trans_lt hd1
    have h3 : c < N d := hbs ⟨(le_max_left b 0).trans_lt hd1, hd2⟩
    rw [hD.unique hD' hd0 hd3 hd4] at h3
    filter_upwards [(h1 d hd0 hd4).eventually (lt_mem_nhds h3), (hu.comp hψ).eventually (h.counting hg)] with j hj hj'
    exact hj.trans_le (hj'.mono hd0 ha hd2.le)
  · have h2 : ∀ᶠ b in 𝓝[>] a, N b < c := (hac.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
    obtain ⟨b, hb, hbs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 h2)
    have hab : a < b := hb
    obtain ⟨d, hd1, hd2, hd3, hd4⟩ := hD.cnt.exists_continuousAt₂ hD'.cnt ha.le hab
    have hd0 : 0 < d := ha.trans hd1
    have h3 : N d < c := hbs ⟨hd1, hd2⟩
    rw [hD.unique hD' hd0 hd3 hd4] at h3
    filter_upwards [(h1 d hd0 hd4).eventually (gt_mem_nhds h3), (hu.comp hψ).eventually (h.counting hg)] with j hj hj'
    exact (hj'.mono ha hd0 hd1.le).trans_lt hj

/-- A jump of a nondecreasing function. -/
lemma Counting.jump {N : ℝ → ℝ} {C : ℝ} (hN : Counting N C) {a : ℝ} (ha : 0 < a) (hac : ¬ContinuousAt N a) : ∃ j > 0, ∀ c d : ℝ, 0 < c → c < a → a < d → j ≤ N d - N c := by
  by_contra hcon
  push Not at hcon
  refine hac (Metric.continuousAt_iff.2 fun ε hε => ?_)
  obtain ⟨c, d, hc0, hca, had, h1⟩ := hcon ε hε
  refine ⟨min (a - c) (d - a), lt_min (by linarith) (by linarith), fun {b} hb => ?_⟩
  rw [Real.dist_eq, abs_lt] at hb
  have hb1 := min_le_left (a - c) (d - a)
  have hb2 := min_le_right (a - c) (d - a)
  have hbc : c ≤ b := by linarith [hb.1]
  have hbd : b ≤ d := by linarith [hb.2]
  have hb0 : 0 < b := by linarith
  have k1 := hN.mono hc0 hb0 hbc
  have k2 := hN.mono hb0 (show (0 : ℝ) < d by linarith) hbd
  have k3 := hN.mono hc0 ha hca.le
  have k4 := hN.mono ha (show (0 : ℝ) < d by linarith) had.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **The density has no jumps.** A positive fraction of the zeros in an arbitrarily small neighbourhood of `-a` would make `|Z n(-a)|` smaller than every exponential of the volume, by the maximum principle. -/
theorem Family.no_atoms [l.NeBot] (h : Family l V Z Φ) {N : ℝ → ℝ} {C : ℝ} (hN : Counting N C) (hlim : ∀ a : ℝ, 0 < a → ContinuousAt N a → Tendsto (fun n => NV V Z n a) l (𝓝 (N a)))
    (hatom : ∀ a : ℝ, 0 < a → ∃ B : ℝ, ∃ᶠ n in l, Real.exp (-(B * V n)) ≤ ‖Z n ((-a : ℝ) : ℂ)‖) {a : ℝ} (ha : 0 < a) : ContinuousAt N a := by
  by_contra hac
  obtain ⟨j, hj, hjump⟩ := hN.jump ha hac
  have hV0 : ∀ᶠ n in l, 0 < V n := h.V_lim.eventually_gt_atTop 0
  obtain ⟨B, hB⟩ := hatom a ha
  obtain ⟨C', hC'⟩ := h.bd (closedBall 0 (a + 1)) (isCompact_closedBall _ _)
  set K : ℝ := 2 / j * (|B| + |C'| + 1) with hK
  have hK0 : 0 < K := by positivity
  set ρ : ℝ := min (min (a / 2) (1 / 4)) (Real.exp (-K) / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
  have hρa : ρ < a := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hρ4 : ρ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρe : 2 * ρ ≤ Real.exp (-K) := by have := min_le_right (min (a / 2) (1 / 4)) (Real.exp (-K) / 2); linarith
  have hq0 : 0 ≤ ρ / (1 - ρ) := div_nonneg hρ0.le (by linarith)
  have hq : ρ / (1 - ρ) ≤ Real.exp (-K) := by
    refine le_trans ?_ hρe
    rw [div_le_iff₀ (by linarith)]; nlinarith
  -- points of continuity on both sides
  obtain ⟨c, hc1, hc2, hc⟩ := hN.exists_continuousAt (show 0 ≤ a - ρ by linarith) (show a - ρ < a by linarith)
  obtain ⟨d, hd1, hd2, hd⟩ := hN.exists_continuousAt ha.le (show a < a + ρ by linarith)
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have h1 := hjump c d hc0 hc2 hd1
  have h2 := (hlim c hc0 hc).eventually (gt_mem_nhds (show N c < N c + j / 4 by linarith))
  have h3 := (hlim d hd0 hd).eventually (lt_mem_nhds (show N d - j / 4 < N d by linarith))
  obtain ⟨n, h4, h5, h6, h9, h10, h11, h12⟩ := (hB.and_eventually (h2.and (h3.and (hV0.and (hC'.and (h.ly.and h.nz)))))).exists
  have h00 : Z n 0 ≠ 0 := by have := h12 0 le_rfl; rwa [Complex.ofReal_zero] at this
  -- many zeros near `-a`
  have h13 : j / 2 * V n ≤ (zeroCount (Z n) d : ℝ) - zeroCount (Z n) c := by
    have h14 : j / 2 ≤ NV V Z n d - NV V Z n c := by linarith
    have h15 := mul_le_mul_of_nonneg_right h14 h9.le
    have h16 : (NV V Z n d - NV V Z n c) * V n = (zeroCount (Z n) d : ℝ) - zeroCount (Z n) c := by unfold NV; field_simp
    rwa [h16] at h15
  obtain ⟨g, hg, -, -, hfg⟩ := zerosOn_spec h11.differentiable ⟨0, h00⟩ d
  set s := zerosOn (Z n) d with hs
  set t := (s.filter (-d < ·)).filter fun x => ¬ -c < x with ht
  have hts : t ≤ s := (Multiset.filter_le _ _).trans (Multiset.filter_le _ _)
  have htcard : (t.card : ℝ) = (zeroCount (Z n) d : ℝ) - zeroCount (Z n) c := by
    rw [zeroCount_eq_card h11.differentiable h00 (le_refl d), zeroCount_eq_card h11.differentiable h00 (show c ≤ d by linarith)]
    have h14 := Multiset.filter_add_not (fun x => -c < x) (s.filter (-d < ·))
    have h15 : (s.filter (-d < ·)).filter (fun x => -c < x) = s.filter (-c < ·) := by
      rw [Multiset.filter_filter]
      refine Multiset.filter_congr fun x _ => ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩
    rw [h15] at h14
    have h16 := congrArg Multiset.card h14
    rw [Multiset.card_add] at h16
    rw [← hs, ← h16]; push_cast; ring
  have h14 := norm_le_of_many_zeros hg hfg hts (y := -a) hρ0.le (by linarith) (fun x hx => by
      obtain ⟨h15, h16⟩ := Multiset.mem_filter.1 hx
      have h17 := (Multiset.mem_filter.1 h15).2
      rw [not_lt] at h16
      rw [abs_le]; constructor <;> linarith) (M := Real.exp (C' * V n)) (fun w hw => h10 w (by
      rw [mem_closedBall_zero_iff]
      have h15 := norm_add_le (w - ((-a : ℝ) : ℂ)) ((-a : ℝ) : ℂ)
      rw [sub_add_cancel, hw, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ha] at h15
      linarith))
  have h15 : (ρ / (1 - ρ)) ^ t.card ≤ Real.exp (-((|B| + |C'| + 1) * V n)) := by
    refine (pow_le_pow_left₀ hq0 hq _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h16 : j / 2 * V n * K ≤ t.card * K := mul_le_mul_of_nonneg_right (by rw [htcard]; exact h13) hK0.le
    have h17 : j / 2 * V n * K = (|B| + |C'| + 1) * V n := by rw [hK]; field_simp
    rw [h17] at h16; linarith
  have h16 : ‖Z n ((-a : ℝ) : ℂ)‖ < Real.exp (-(B * V n)) := by
    refine (h14.trans (mul_le_mul_of_nonneg_left h15 (Real.exp_pos _).le)).trans_lt ?_
    rw [← Real.exp_add]
    refine Real.exp_lt_exp.2 ?_
    have h17 := mul_le_mul_of_nonneg_right (le_abs_self B) h9.le
    have h18 := mul_le_mul_of_nonneg_right (le_abs_self C') h9.le
    nlinarith
  linarith

end Unique

end FreeEnergy

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate Real ENNReal

namespace FreeEnergy

/-! ### The same formulas with the measure `dN` -/

section Measure

variable {N : ℝ → ℝ} {C b : ℝ}

/-- The distribution function of the zeros on the whole line. -/
noncomputable def Counting.dist (hN : Counting N C) (hc : ContinuousOn N (Ioi 0)) (hb : 0 < b) (hNb : ∀ a : ℝ, 0 < a → a ≤ b → N a = 0) : StieltjesFunction ℝ where
  toFun a := if 0 < a then N a else 0
  mono' a a' haa := by
    beta_reduce
    split_ifs with h1 h2 h2
    · exact hN.mono h1 h2 haa
    · exact absurd (h1.trans_le haa) h2
    · exact hN.nonneg a' h2
    · exact le_rfl
  right_continuous' a := by
    rcases lt_or_ge 0 a with ha | ha
    · have h1 : (fun a : ℝ => if 0 < a then N a else 0) =ᶠ[𝓝 a] N := by filter_upwards [lt_mem_nhds ha] with x hx using ite_eq_left hx
      exact ((hc.continuousAt (isOpen_Ioi.mem_nhds ha)).congr h1.symm).continuousWithinAt
    · have h1 : (fun a : ℝ => if 0 < a then N a else 0) =ᶠ[𝓝 a] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show a < b by linarith)] with x hx
        split_ifs with h2
        · exact hNb x h2 hx.le
        · rfl
      exact (continuousAt_const.congr h1.symm).continuousWithinAt

/-- **The measure `dN`** of the density of the zeros. -/
noncomputable def Counting.dN (hN : Counting N C) (hc : ContinuousOn N (Ioi 0)) (hb : 0 < b) (hNb : ∀ a : ℝ, 0 < a → a ≤ b → N a = 0) : Measure ℝ := (hN.dist hc hb hNb).measure

variable (hN : Counting N C) (hc : ContinuousOn N (Ioi 0)) (hb : 0 < b) (hNb : ∀ a : ℝ, 0 < a → a ≤ b → N a = 0)

lemma dist_apply {a : ℝ} (ha : 0 < a) : hN.dist hc hb hNb a = N a := ite_eq_left ha

/-- `dN (b, a) = N(a)`. -/
lemma dN_Ioo {a : ℝ} (ha : b < a) : hN.dN hc hb hNb (Ioo b a) = ENNReal.ofReal (N a) := by
  have ha0 : 0 < a := hb.trans ha
  have h1 : Function.leftLim (hN.dist hc hb hNb) a = N a := by
    have h2 : ContinuousAt (hN.dist hc hb hNb) a := by
      have h3 : (hN.dist hc hb hNb : ℝ → ℝ) =ᶠ[𝓝 a] N := by filter_upwards [lt_mem_nhds ha0] with x hx using dist_apply hN hc hb hNb hx
      exact (hc.continuousAt (isOpen_Ioi.mem_nhds ha0)).congr h3.symm
    rw [h2.continuousWithinAt.leftLim_eq, dist_apply hN hc hb hNb ha0]
  rw [Counting.dN, StieltjesFunction.measure_Ioo, h1, dist_apply hN hc hb hNb hb, hNb b hb le_rfl, sub_zero]

/-- **Integration by parts.** If `g(a) = ∫_a^∞ k(x) dx` with a kernel `k` of the order `x^(-3)`, then `∫ g dN = ∫ N(a) k(a) da`. -/
theorem integral_dN {k g : ℝ → ℂ} {B : ℝ} (hk : AEStronglyMeasurable k (volume.restrict (Ioi b))) (hkB : ∀ a : ℝ, b < a → ‖k a‖ ≤ B * ((a + 1) ^ 3)⁻¹) (hg : ∀ a : ℝ, b < a → g a = ∫ x in Ioi a, k x) :
    IntegrableOn g (Ioi b) (hN.dN hc hb hNb) ∧ ∫ a in Ioi b, g a ∂(hN.dN hc hb hNb) = ∫ a in Ioi b, (N a : ℂ) * k a := by
  set μ := (hN.dN hc hb hNb).restrict (Ioi b) with hμ
  set ν := (volume : Measure ℝ).restrict (Ioi b) with hν
  have : SFinite (hN.dN hc hb hNb) := by unfold Counting.dN; infer_instance
  have hint := hN.integrableOn hb.le hk hkB
  -- the function on the plane
  set f : ℝ × ℝ → ℂ := fun p => {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => k p.2) p with hf
  have hms : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hfm : AEStronglyMeasurable f (μ.prod ν) := (hk.comp_snd).indicator hms
  have hμIoo : ∀ x : ℝ, b < x → μ.real (Iio x) = N x := fun x hx => by
    have h1 : Iio x ∩ Ioi b = Ioo b x := by ext y; exact and_comm
    rw [Measure.real, hμ, Measure.restrict_apply measurableSet_Iio, h1, dN_Ioo hN hc hb hNb hx, ENNReal.toReal_ofReal (hN.nonneg x (hb.trans hx))]
  have hμfin : ∀ x : ℝ, b < x → μ (Iio x) ≠ ∞ := fun x hx => by
    have h1 : Iio x ∩ Ioi b = Ioo b x := by ext y; exact and_comm
    rw [hμ, Measure.restrict_apply measurableSet_Iio, h1, dN_Ioo hN hc hb hNb hx]; exact ENNReal.ofReal_ne_top
  have hf1 : ∀ a x : ℝ, a < x → f (a, x) = k x := fun a x h => indicator_of_mem (s := {p : ℝ × ℝ | p.1 < p.2}) (show (a, x) ∈ {p : ℝ × ℝ | p.1 < p.2} from h) fun p : ℝ × ℝ => k p.2
  have hf0 : ∀ a x : ℝ, ¬ a < x → f (a, x) = 0 := fun a x h => indicator_of_notMem (s := {p : ℝ × ℝ | p.1 < p.2}) (show (a, x) ∉ {p : ℝ × ℝ | p.1 < p.2} from h) fun p : ℝ × ℝ => k p.2
  have hsec : ∀ x : ℝ, (fun a => f (a, x)) = (Iio x).indicator fun _ => k x := fun x => by
    ext a
    by_cases h1 : a < x
    · rw [hf1 a x h1, indicator_of_mem (show a ∈ Iio x from h1)]
    · rw [hf0 a x h1, indicator_of_notMem (show a ∉ Iio x from h1)]
  have hfi : Integrable f (μ.prod ν) := by
    refine (integrable_prod_iff' hfm).2 ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      rw [hsec x, integrable_indicator_iff measurableSet_Iio]
      exact integrableOn_const (hμfin x hx)
    · refine (hint.1.norm.congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)))
      have h1 : (fun a => ‖f (a, x)‖) = (Iio x).indicator fun _ => ‖k x‖ := by
        ext a
        rw [congrFun (hsec x) a, norm_indicator_eq_indicator_norm]
      beta_reduce
      rw [h1, integral_indicator measurableSet_Iio, setIntegral_const, hμIoo x hx, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hN.nonneg x (hb.trans hx))]
  have h1 : ∀ a : ℝ, b < a → ∫ x, f (a, x) ∂ν = g a := fun a ha => by
    have h2 : (fun x => f (a, x)) = (Ioi a).indicator k := by
      ext x
      by_cases h1 : a < x
      · rw [hf1 a x h1, indicator_of_mem (show x ∈ Ioi a from h1)]
      · rw [hf0 a x h1, indicator_of_notMem (show x ∉ Ioi a from h1)]
    rw [h2, integral_indicator measurableSet_Ioi, hν, Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi ha.le), hg a ha]
  have h2 : ∀ x : ℝ, b < x → ∫ a, f (a, x) ∂μ = (N x : ℂ) * k x := fun x hx => by
    rw [hsec x, integral_indicator measurableSet_Iio, setIntegral_const, hμIoo x hx]; rfl
  refine ⟨?_, ?_⟩
  · refine (hfi.integral_prod_left).congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => h1 a ha))
  · have h3 := integral_integral_swap (f := fun a x => f (a, x)) hfi
    rw [setIntegral_congr_fun measurableSet_Ioi (fun a ha => (h1 a ha).symm)]
    refine h3.trans ?_
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => h2 x hx

/-- A kernel is the difference of its primitive at infinity. -/
lemma eq_tail {k F : ℝ → ℂ} (hF : ∀ a : ℝ, b < a → HasDerivAt F (-k a) a) (hk : IntegrableOn k (Ioi b)) (h0 : Tendsto F atTop (𝓝 0)) {a : ℝ} (ha : b < a) : F a = ∫ x in Ioi a, k x := by
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (f := F) (f' := fun x => -k x) (a := a) (m := 0) (fun x hx => hF x (ha.trans_le hx)) ((hk.mono_set (Ioi_subset_Ioi ha.le)).neg) h0
  rw [integral_neg, zero_sub] at h1
  exact (neg_injective h1).symm

lemma hasDerivAt_ofReal_add {z : ℂ} (a : ℝ) : HasDerivAt (fun a : ℝ => (a : ℂ) + z) 1 a := by simpa using (hasDerivAt_id (a : ℂ)).comp_ofReal.add_const z

lemma tendsto_inv_add (z : ℂ) : Tendsto (fun a : ℝ => ((a : ℂ) + z)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun a : ℝ => (a - ‖z‖)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop ‖z‖] with a ha
  rw [norm_inv]
  refine inv_anti₀ (by linarith) ?_
  have h2 := norm_sub_norm_le (a : ℂ) (-z)
  rw [norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ((norm_nonneg z).trans_lt ha)] at h2
  exact h2

/-- **Eq. (3.13)**: `∫ dN(a)/(z + a)²`. -/
theorem integral_inv_sq {z : ℂ} (hz : z ∈ cutPlane (-b)) : IntegrableOn (fun a : ℝ => ((z + (a : ℂ)) ^ 2)⁻¹) (Ioi b) (hN.dN hc hb hNb) ∧
    ∫ a in Ioi b, ((z + (a : ℂ)) ^ 2)⁻¹ ∂(hN.dN hc hb hNb) = ∫ a in Ioi b, (N a : ℂ) * k3 z a := by
  obtain ⟨r, hr, c, hc0, -, -, h1, h2⟩ := exists_disc hb.le hz
  have h1' := h1 z (mem_ball_self hr)
  have h2' := h2 z (mem_ball_self hr)
  have hkm := aesm_k3 (b := b) h2'
  have hkB : ∀ a : ℝ, b < a → ‖k3 z a‖ ≤ 2 / c ^ 3 * ((a + 1) ^ 3)⁻¹ := fun a ha => k3_bound hb.le hc0 h1' ha
  have hki : IntegrableOn (k3 z) (Ioi b) := by
    refine Integrable.mono' (integrableOn_major (2 / c ^ 3) b hb.le) hkm ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => (hkB a ha).trans ?_))
    have ha1 : 1 ≤ a + 1 := by have : b < a := ha; linarith
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  refine integral_dN hN hc hb hNb hkm hkB fun a ha => eq_tail (F := fun a : ℝ => ((z + (a : ℂ)) ^ 2)⁻¹) (fun x hx => ?_) hki ?_ ha
  · have h3 := (hasDerivAt_kernel (h2' x hx.le)).fun_neg
    simpa using h3
  · have h3 := (tendsto_inv_add z).pow 2
    rw [zero_pow two_ne_zero] at h3
    exact h3.congr fun a => by rw [inv_pow, add_comm]

/-- The derivative of the energy as an integral over the zeros: `∫ [1/a - 1/(z + a)] dN(a)`. -/
theorem integral_inv_sub {z : ℂ} (hz : z ∈ cutPlane (-b)) : IntegrableOn (fun a : ℝ => (a : ℂ)⁻¹ - (z + (a : ℂ))⁻¹) (Ioi b) (hN.dN hc hb hNb) ∧
    ∫ a in Ioi b, ((a : ℂ)⁻¹ - (z + (a : ℂ))⁻¹) ∂(hN.dN hc hb hNb) = Tder N b z := by
  obtain ⟨r, hr, c, hc0, -, -, h1, h2⟩ := exists_disc hb.le hz
  obtain ⟨r', hr', c', hc', -, -, h0, -⟩ := exists_disc hb.le (zero_mem_cutPlane hb)
  have h0' := h0 0 (mem_ball_self hr')
  have h1' := h1 z (mem_ball_self hr)
  have h2' := h2 z (mem_ball_self hr)
  have hkm := aesm_sder hb h2'
  have hkB : ∀ a : ℝ, b < a → ‖sder z a‖ ≤ ‖z‖ * (‖z‖ + 2) / (c ^ 2 * c' ^ 2) * ((a + 1) ^ 3)⁻¹ := fun a ha => sder_bound hb hc0 hc' h1' h0' le_rfl ha
  have hki : IntegrableOn (sder z) (Ioi b) := by
    refine Integrable.mono' (integrableOn_major (‖z‖ * (‖z‖ + 2) / (c ^ 2 * c' ^ 2)) b hb.le) hkm ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => (hkB a ha).trans ?_))
    have ha1 : 1 ≤ a + 1 := by have : b < a := ha; linarith
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  refine integral_dN hN hc hb hNb hkm hkB fun a ha => eq_tail (F := fun a : ℝ => (a : ℂ)⁻¹ - (z + (a : ℂ))⁻¹) (fun x hx => ?_) hki ?_ ha
  · have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (hb.trans hx).ne'
    have h3 : HasDerivAt (fun a : ℝ => ((a : ℂ))⁻¹) (-1 / (x : ℂ) ^ 2) x := by
      have := (hasDerivAt_ofReal_add (z := 0) x).fun_inv (by rwa [add_zero])
      simpa using this
    have h4 : HasDerivAt (fun a : ℝ => (z + (a : ℂ))⁻¹) (-1 / (z + (x : ℂ)) ^ 2) x := by
      have h5 : HasDerivAt (fun a : ℝ => z + (a : ℂ)) 1 x := by simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal.const_add z
      exact h5.fun_inv (h2' x hx.le)
    refine (h3.sub h4).congr_deriv ?_
    rw [sder, zero_add]; ring
  · have h3 := (tendsto_inv_add 0).sub (tendsto_inv_add z)
    rw [sub_zero] at h3
    exact h3.congr fun a => by rw [add_zero, add_comm z]

/-- **The sign of the imaginary part**: `Im E₀'(z) = Im z ∫ dN(a)/|z + a|²` is positive for `Im z > 0`. -/
theorem im_Tder_pos (hNp : ∃ a : ℝ, b < a ∧ 0 < N a) {z : ℂ} (hz : 0 < z.im) : (Tder N b z).im = z.im * ∫ a in Ioi b, (‖z + (a : ℂ)‖ ^ 2)⁻¹ ∂(hN.dN hc hb hNb) ∧ 0 < (Tder N b z).im := by
  have hzm : z ∈ cutPlane (-b) := Or.inl hz.ne'
  obtain ⟨h1, h2⟩ := integral_inv_sub hN hc hb hNb hzm
  have h3 : ∀ a : ℝ, ((a : ℂ)⁻¹ - (z + (a : ℂ))⁻¹).im = z.im * (‖z + (a : ℂ)‖ ^ 2)⁻¹ := fun a => by
    rw [Complex.sub_im, ← Complex.ofReal_inv, Complex.ofReal_im, Complex.inv_im, Complex.normSq_eq_norm_sq]; simp; ring
  have h4 : (Tder N b z).im = ∫ a in Ioi b, z.im * (‖z + (a : ℂ)‖ ^ 2)⁻¹ ∂(hN.dN hc hb hNb) := by
    rw [← h2]
    have h5 := integral_im h1
    refine h5.symm.trans (integral_congr_ae (Eventually.of_forall fun a => ?_))
    exact h3 a
  have h5 : Integrable (fun a : ℝ => z.im * (‖z + (a : ℂ)‖ ^ 2)⁻¹) ((hN.dN hc hb hNb).restrict (Ioi b)) := h1.im.congr (Eventually.of_forall fun a => h3 a)
  have hpos : ∀ a : ℝ, 0 < z.im * (‖z + (a : ℂ)‖ ^ 2)⁻¹ := fun a => by
    have h6 : z + (a : ℂ) ≠ 0 := fun h7 => by
      have h8 := congrArg Complex.im h7
      simp at h8; exact hz.ne' h8
    have := norm_pos_iff.2 h6
    positivity
  refine ⟨by rw [h4, integral_const_mul], ?_⟩
  rw [h4, integral_pos_iff_support_of_nonneg (fun a => (hpos a).le) h5]
  have h6 : Function.support (fun a : ℝ => z.im * (‖z + (a : ℂ)‖ ^ 2)⁻¹) = univ := by ext a; simp only [Function.mem_support, mem_univ, iff_true]; exact (hpos a).ne'
  rw [h6, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  obtain ⟨a, ha, ha'⟩ := hNp
  refine lt_of_lt_of_le ?_ (measure_mono (show Ioo b a ⊆ Ioi b from Ioo_subset_Ioi_self))
  rw [dN_Ioo hN hc hb hNb ha]
  exact ENNReal.ofReal_pos.2 ha'

end Measure

end FreeEnergy

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate Real ENNReal

namespace FreeEnergy

section Formulas

variable {N : ℝ → ℝ} {C b : ℝ} (hN : Counting N C) (hc : ContinuousOn N (Ioi 0)) (hb : 0 < b) (hNb : ∀ a : ℝ, 0 < a → a ≤ b → N a = 0)

lemma one_add_div_mem {z : ℂ} (hz : z ∈ cutPlane (-b)) (hb : 0 < b) {a : ℝ} (ha : b ≤ a) : 1 + z / (a : ℂ) ∈ Complex.slitPlane := by
  have ha0 : 0 < a := hb.trans_le ha
  have h1 : (z / (a : ℂ)).im = z.im / a := Complex.div_ofReal_im z a
  have h2 : (z / (a : ℂ)).re = z.re / a := Complex.div_ofReal_re z a
  rcases hz with h | h
  · right
    rw [Complex.add_im, Complex.one_im, zero_add, h1]
    exact div_ne_zero h ha0.ne'
  · left
    rw [Complex.add_re, Complex.one_re, h2]
    have h3 : -b < z.re := h
    have h4 : -1 < z.re / a := by rw [lt_div_iff₀ ha0]; linarith
    linarith

/-- **Eq. (3.14)**: `∫ [z/a - ln (1 + z/a)] dN(a)`. Every zero contributes a logarithm. -/
theorem integral_log {z : ℂ} (hz : z ∈ cutPlane (-b)) : IntegrableOn (fun a : ℝ => z / (a : ℂ) - Complex.log (1 + z / (a : ℂ))) (Ioi b) (hN.dN hc hb hNb) ∧
    ∫ a in Ioi b, (z / (a : ℂ) - Complex.log (1 + z / (a : ℂ))) ∂(hN.dN hc hb hNb) = Tint N b z := by
  obtain ⟨r, hr, c, hc0, -, -, h1, h2⟩ := exists_disc hb.le hz
  have h1' := h1 z (mem_ball_self hr)
  have h2' := h2 z (mem_ball_self hr)
  have hkm : AEStronglyMeasurable (sker z) (volume.restrict (Ioi b)) := (continuousOn_sker hb h2').aestronglyMeasurable measurableSet_Ioi
  have hkB : ∀ a : ℝ, b < a → ‖sker z a‖ ≤ ‖z‖ ^ 2 * (1 / ((b / (1 + b)) ^ 2 * c)) * ((a + 1) ^ 3)⁻¹ := fun a ha => by
    rw [sker_eq, norm_mul, norm_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_sk_le hb hc0 h1' ha.le) (by positivity)
  have hki : IntegrableOn (sker z) (Ioi b) := by
    refine Integrable.mono' (integrableOn_major (‖z‖ ^ 2 * (1 / ((b / (1 + b)) ^ 2 * c))) b hb.le) hkm ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => (hkB a ha).trans ?_))
    have ha1 : 1 ≤ a + 1 := by have : b < a := ha; linarith
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have hdiv : Tendsto (fun a : ℝ => z / (a : ℂ)) atTop (𝓝 0) := by
    have h3 := (tendsto_inv_add 0).const_mul z
    rw [mul_zero] at h3
    exact h3.congr fun a => by rw [add_zero, div_eq_mul_inv]
  refine integral_dN hN hc hb hNb hkm hkB fun a ha => eq_tail (F := fun a : ℝ => z / (a : ℂ) - Complex.log (1 + z / (a : ℂ))) (fun x hx => ?_) hki ?_ ha
  · have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (hb.trans hx).ne'
    have hzx : (x : ℂ) + z ≠ 0 := by have := h2' x hx.le; rwa [add_comm] at this
    have hslit := one_add_div_mem hz hb hx.le
    have h3 : HasDerivAt (fun a : ℝ => z / (a : ℂ)) (-(z / (x : ℂ) ^ 2)) x := by
      have h4 : HasDerivAt (fun a : ℝ => ((a : ℂ))⁻¹) (-1 / (x : ℂ) ^ 2) x := by
        have := (hasDerivAt_ofReal_add (z := 0) x).fun_inv (by rwa [add_zero])
        simpa using this
      refine ((h4.const_mul z).congr_of_eventuallyEq (Eventually.of_forall fun a => div_eq_mul_inv _ _)).congr_deriv ?_
      ring
    have h4 := (h3.const_add 1).clog_real hslit
    refine (h3.sub h4).congr_deriv ?_
    have hne : 1 + z / (x : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit
    have e1 : 1 + z / (x : ℂ) = ((x : ℂ) + z) / x := by field_simp
    rw [sker, e1]
    field_simp
    ring
  · have h3 : Tendsto (fun a : ℝ => Complex.log (1 + z / (a : ℂ))) atTop (𝓝 (Complex.log 1)) := by
      have h4 := hdiv.const_add 1
      rw [add_zero] at h4
      exact (continuousAt_clog (x := (1 : ℂ)) (Or.inl (by simp))).tendsto.comp h4
    rw [Complex.log_one] at h3
    have h4 := hdiv.sub h3
    rwa [sub_zero] at h4

/-- **Eqs. (3.13) and (3.14), and the sign of the imaginary part of the derivative**, as printed, for `E₀(z) = β + ρ z + z² ∫ N(a)/(a² (a + z)) da` with real numbers `β`, `ρ`. -/
theorem energy_formulas (hNp : ∃ a : ℝ, b < a ∧ 0 < N a) {E₀ : ℂ → ℂ} {β ρ : ℝ} (hE : ∀ z, E₀ z = β + ρ * z + Tint N b z) :
    (∀ z ∈ cutPlane (-b), deriv (deriv E₀) z = ∫ a in Ioi b, ((z + (a : ℂ)) ^ 2)⁻¹ ∂(hN.dN hc hb hNb)) ∧
    (∀ z ∈ cutPlane (-b), E₀ z = E₀ 0 + z * deriv E₀ 0 + ∫ a in Ioi b, (z / (a : ℂ) - Complex.log (1 + z / (a : ℂ))) ∂(hN.dN hc hb hNb)) ∧
    ∀ z : ℂ, 0 < z.im → (deriv E₀ z).im = z.im * ∫ a in Ioi b, (‖z + (a : ℂ)‖ ^ 2)⁻¹ ∂(hN.dN hc hb hNb) ∧ 0 < (deriv E₀ z).im := by
  have hopen := isOpen_cutPlane (-b)
  have hE' : E₀ = fun z => β + ρ * z + Tint N b z := funext hE
  have hd : ∀ z ∈ cutPlane (-b), HasDerivAt E₀ (ρ + Tder N b z) z := fun z hz => by
    rw [hE']
    refine ((((hasDerivAt_id z).const_mul (ρ : ℂ)).const_add (β : ℂ)).add (hN.hasDerivAt_Tint hb hz)).congr_deriv ?_
    rw [mul_one]
  have hE0 : E₀ 0 = β := by rw [hE, Tint_zero, mul_zero, add_zero, add_zero]
  have hE1 : deriv E₀ 0 = ρ := by rw [(hd 0 (zero_mem_cutPlane hb)).deriv, Tder_zero, add_zero]
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : deriv E₀ =ᶠ[𝓝 z] fun z => ρ + Tder N b z := by filter_upwards [hopen.mem_nhds hz] with w hw using (hd w hw).deriv
    rw [h1.deriv_eq, ((hN.hasDerivAt_Tder hb hz).const_add (ρ : ℂ)).deriv]
    exact (integral_inv_sq hN hc hb hNb hz).2.symm
  · rw [(integral_log hN hc hb hNb hz).2, hE0, hE1, hE]; ring
  · have h1 := im_Tder_pos hN hc hb hNb hNp hz
    rw [(hd z (Or.inl hz.ne')).deriv, Complex.add_im, Complex.ofReal_im, zero_add]
    exact h1

end Formulas

end FreeEnergy

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate Real

namespace FreeEnergy

/-! ### The end of the zeros is a singular point of the free energy -/

section Edge

lemma starConvex_cutPlane {a p : ℝ} (hp : a < p) : StarConvex ℝ (p : ℂ) (cutPlane a) := by
  intro z hz s t hs ht hst
  have h1 : (s • (p : ℂ) + t • z).im = t * z.im := by simp
  have h2 : (s • (p : ℂ) + t • z).re = s * p + t * z.re := by simp
  rcases ht.eq_or_lt with h | h
  · right
    rw [h2, ← h]
    have : s = 1 := by linarith
    rw [this]; linarith
  · rcases hz with h3 | h3
    · left; rw [h1]; exact mul_ne_zero h.ne' h3
    · right; rw [h2]
      have h4 : a < z.re := h3
      have h5 := mul_le_mul_of_nonneg_left hp.le hs
      have h6 := mul_lt_mul_of_pos_left h4 h
      calc a = s * a + t * a := by rw [← add_mul, hst, one_mul]
        _ < _ := by linarith

/-- Two analytic functions on a preconnected open set that agree on a real interval agree. -/
lemma eqOn_of_interval {U : Set ℂ} {F G : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U) {p : ℝ}
    (hp : (p : ℂ) ∈ U) (h : ∀ᶠ x : ℝ in 𝓝 p, F x = G x) : EqOn F G U := by
  refine (hF.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hG.analyticOnNhd hU) hUc hp ?_
  have h7 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] p) (𝓝[≠] (p : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto p).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx h8
    exact hx (Complex.ofReal_injective h8)
  exact h7.frequently (Eventually.frequently (nhdsWithin_le_nhds h))

lemma differentiableOn_conj_conj {U : Set ℂ} {F : ℂ → ℂ} (hU : IsOpen U) (hs : ∀ z ∈ U, conj z ∈ U) (hF : DifferentiableOn ℂ F U) :
    DifferentiableOn ℂ (fun z => conj (F (conj z))) U := fun z hz => by
  have h12 := (hF.differentiableAt (hU.mem_nhds (hs z hz))).conj_conj
  rw [Complex.conj_conj] at h12
  exact h12.differentiableWithinAt

variable {α : Type*} {l : Filter α} {V : α → ℝ} {Z : α → ℂ → ℂ} {Φ : ℂ → ℂ}

/-- The integral at the complex conjugate point. -/
lemma Tint_conj (N : ℝ → ℝ) (b : ℝ) (z : ℂ) : Tint N b (conj z) = conj (Tint N b z) := by
  rw [Tint, Tint, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  beta_reduce
  rw [sker, sker, map_mul, map_div₀, map_mul, map_pow, map_pow, map_add, Complex.conj_ofReal, Complex.conj_ofReal]

/-- **The density of the zeros and the end of the cut.** The counting functions converge at every `a > 0` to a continuous function `N`. If the free energy is not affine there is a number `a₀ ≥ δ` with `N(a) = 0` for `a ≤ a₀` and `N(a) > 0` for
`a > a₀`, and `Φ(z) = β + r z + z² ∫ N(a)/(a² (a + z)) da` with the integral over `a > a₀` and real `r`, `β`. -/
theorem Family.cut [l.NeBot] [l.IsCountablyGenerated] (h : Family l V Z Φ) {C₀ : ℝ} (hg : Growth l V Z C₀)
    (hatom : ∀ a : ℝ, 0 < a → ∃ B : ℝ, ∃ᶠ n in l, Real.exp (-(B * V n)) ≤ ‖Z n ((-a : ℝ) : ℂ)‖) {δ : ℝ} (hδ : 0 < δ)
    (hδN : Tendsto (fun n => (V n)⁻¹ * (zeroCount (Z n) δ : ℝ)) l (𝓝 0)) (hna : ¬ ∃ a b : ℂ, ∀ z ∈ cutPlane 0, Φ z = a * z + b) :
    ∃ (a₀ r β C : ℝ) (N : ℝ → ℝ), δ ≤ a₀ ∧ Counting N C ∧ ContinuousOn N (Ioi 0) ∧ (∀ a : ℝ, 0 < a → Tendsto (fun n => (V n)⁻¹ * (zeroCount (Z n) a : ℝ)) l (𝓝 (N a))) ∧
      (∀ a : ℝ, 0 < a → a ≤ a₀ → N a = 0) ∧ (∀ a : ℝ, a₀ < a → 0 < N a) ∧
      (∀ a : ℝ, 0 < a → Tendsto (fun δ : ℝ => (Φ (((-a : ℝ) : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (-(π * N a)))) ∧
      ∀ z ∈ cutPlane 0, Φ z = β + r * z + Tint N a₀ z := by
  obtain ⟨N, hD, hlim⟩ := h.exists_dens hg hδ hδN
  have hcont : ∀ a : ℝ, 0 < a → ContinuousAt N a := fun a ha => h.no_atoms hD.cnt hlim hatom ha
  have hN : ∀ a : ℝ, 0 < a → Tendsto (fun n => (V n)⁻¹ * (zeroCount (Z n) a : ℝ)) l (𝓝 (N a)) := fun a ha => hlim a ha (hcont a ha)
  have hNm := hD.cnt.mono
  have hN0 := hD.cnt.nonneg
  have hNδ : N δ = 0 := tendsto_nhds_unique (hN δ hδ) hδN
  -- the density does not vanish identically, because the free energy is not affine
  obtain ⟨a₁, ha₁, hNa₁⟩ : ∃ a₁ : ℝ, 0 < a₁ ∧ N a₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, β, h1⟩ := hD.affine
    refine hna ⟨r, β, fun z hz => ?_⟩
    have h2 : Tint N (δ / 2) z = 0 := by
      rw [Tint, ← integral_zero ℝ ℂ (μ := volume.restrict (Ioi (δ / 2)))]
      refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
      rw [hcon a (lt_trans (by positivity) (mem_Ioi.1 ha)), Complex.ofReal_zero, zero_mul]
    rw [h1 z hz, h2]; ring
  -- the end of the zeros
  set S : Set ℝ := {a | 0 < a ∧ N a = 0} with hS
  have hSne : S.Nonempty := ⟨δ, hδ, hNδ⟩
  have hSb : BddAbove S := ⟨a₁, fun a ha => by
    by_contra h1
    push Not at h1
    have h2 := hNm (show a₁ ∈ Ioi (0 : ℝ) from ha₁) (show a ∈ Ioi (0 : ℝ) from ha.1) h1.le
    rw [ha.2] at h2
    exact hNa₁ (le_antisymm h2 (hN0 a₁ ha₁))⟩
  set a₀ : ℝ := sSup S with ha₀d
  have hδa : δ ≤ a₀ := le_csSup hSb ⟨hδ, hNδ⟩
  have ha₀ : 0 < a₀ := hδ.trans_le hδa
  have hlt : ∀ a : ℝ, 0 < a → a < a₀ → N a = 0 := fun a ha h1 => by
    obtain ⟨b, hb, hab⟩ := exists_lt_of_lt_csSup hSne h1
    have h2 := hNm (show a ∈ Ioi (0 : ℝ) from ha) (show b ∈ Ioi (0 : ℝ) from hb.1) hab.le
    rw [hb.2] at h2
    exact le_antisymm h2 (hN0 a ha)
  have hNa₀ : N a₀ = 0 := by
    refine tendsto_nhds_unique ((hcont a₀ ha₀).tendsto.mono_left nhdsWithin_le_nhds : Tendsto N (𝓝[<] a₀) (𝓝 (N a₀))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds ha₀)] with b hb hb0 using (hlt b hb0 hb).symm
  have hNle : ∀ a : ℝ, 0 < a → a ≤ a₀ → N a = 0 := fun a ha h1 => by
    rcases h1.eq_or_lt with h2 | h2
    · rw [h2, hNa₀]
    · exact hlt a ha h2
  have hNgt : ∀ a : ℝ, a₀ < a → 0 < N a := fun a h1 => by
    have ha : 0 < a := ha₀.trans h1
    refine lt_of_le_of_ne (hN0 a ha) fun h2 => ?_
    exact absurd (le_csSup hSb ⟨ha, h2.symm⟩) (not_le.2 h1)
  obtain ⟨r, β, h1⟩ := exists_affine hD.cnt ha₀ hNle h.diff h.real hD.second
  exact ⟨a₀, r, β, _, N, hδa, hD.cnt, fun a ha => (hcont a ha).continuousWithinAt, hN, hNle, hNgt, fun a ha => hD.bv a ha (hcont a ha), h1⟩

/-- **The end of the zeros.** The partition functions form a `Family` with the growth `exp [C V (1+|z|)^(3/2)]`, `|Z n(-a)|` is not smaller than every exponential of the volume,
the zeros in some interval `(-δ, 0)` have the density zero, and the free energy is not affine. Then there are a number `lam₀ ≤ -δ`, the continuation `E₀` of the free energy to the plane
without `(-∞, lam₀]`, and the density `N` of the zeros with all properties of Theorem 2: `N(a) = 0` exactly for `a ≤ |lam₀|`, Eqs. (3.5) and (3.6), `Im E₀' > 0` for `Im z > 0`, and `E₀` has no analytic
continuation to a neighbourhood of `lam₀`. -/
theorem Family.edge [l.NeBot] [l.IsCountablyGenerated] (h : Family l V Z Φ) {C₀ : ℝ} (hg : Growth l V Z C₀)
    (hatom : ∀ a : ℝ, 0 < a → ∃ B : ℝ, ∃ᶠ n in l, Real.exp (-(B * V n)) ≤ ‖Z n ((-a : ℝ) : ℂ)‖) {δ : ℝ} (hδ : 0 < δ)
    (hδN : Tendsto (fun n => (V n)⁻¹ * (zeroCount (Z n) δ : ℝ)) l (𝓝 0)) (hna : ¬ ∃ a b : ℂ, ∀ z ∈ cutPlane 0, Φ z = a * z + b) :
    ∃ (lam₀ : ℝ) (E₀ : ℂ → ℂ) (N : ℝ → ℝ), lam₀ ≤ -δ ∧ DifferentiableOn ℂ E₀ (cutPlane lam₀) ∧ EqOn E₀ Φ (cutPlane 0) ∧ (∀ x : ℝ, lam₀ < x → (E₀ x).im = 0) ∧
      (¬ ∃ g : ℂ → ℂ, AnalyticAt ℂ g lam₀ ∧ ∀ᶠ x : ℝ in 𝓝[>] lam₀, g x = E₀ x) ∧
      (∀ a : ℝ, 0 < a → Tendsto (fun n => (V n)⁻¹ * (zeroCount (Z n) a : ℝ)) l (𝓝 (N a))) ∧ MonotoneOn N (Ioi 0) ∧ ContinuousOn N (Ioi 0) ∧
      (∀ a : ℝ, 0 < a → a ≤ |lam₀| → N a = 0) ∧ (∀ a : ℝ, |lam₀| < a → 0 < N a) ∧
      (∀ a : ℝ, 0 < a → Tendsto (fun δ : ℝ => (E₀ (((-a : ℝ) : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (-(π * N a)))) ∧
      (∀ a : ℝ, 0 < a → Tendsto (fun δ : ℝ => (E₀ (((-a : ℝ) : ℂ) - δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (π * N a))) ∧
      (∀ z ∈ cutPlane lam₀, IntegrableOn (fun a : ℝ => (N a : ℂ) * ((a : ℂ) ^ 2 * ((a : ℂ) + z))⁻¹) (Ioi |lam₀|) ∧
        E₀ z = E₀ 0 + z * (deriv E₀ 0 + z * ∫ a in Ioi |lam₀|, (N a : ℂ) * ((a : ℂ) ^ 2 * ((a : ℂ) + z))⁻¹)) ∧
      ∀ z : ℂ, 0 < z.im → 0 < (deriv E₀ z).im := by
  obtain ⟨a₀, ρ, β, C, N, hδa, hNc, hNcont, hN, hNle, hNgt, hbvΦ, haff⟩ := h.cut hg hatom hδ hδN hna
  have ha₀ : 0 < a₀ := hδ.trans_le hδa
  have hopen := isOpen_cutPlane (-a₀)
  -- the continuation is given by the formula
  set E₀ : ℂ → ℂ := fun z => β + ρ * z + Tint N a₀ z with hE₀
  have hEd : ∀ z ∈ cutPlane (-a₀), HasDerivAt E₀ (ρ + Tder N a₀ z) z := fun z hz => by
    have h1 := (((hasDerivAt_id z).const_mul (ρ : ℂ)).const_add (β : ℂ)).add (hNc.hasDerivAt_Tint ha₀ hz)
    refine h1.congr_deriv ?_
    rw [mul_one]
  have hE : DifferentiableOn ℂ E₀ (cutPlane (-a₀)) := fun z hz => (hEd z hz).differentiableAt.differentiableWithinAt
  have hEΦ : EqOn E₀ Φ (cutPlane 0) := fun z hz => (haff z hz).symm
  have hreal' : ∀ x : ℝ, (E₀ x).im = 0 := fun x => by
    rw [hE₀]; beta_reduce
    rw [Complex.add_im, Complex.add_im, Tint_real, Complex.ofReal_im, ← Complex.ofReal_mul, Complex.ofReal_im]; ring
  have hreal : ∀ x : ℝ, -a₀ < x → (E₀ x).im = 0 := fun x _ => hreal' x
  have hbv : ∀ a : ℝ, 0 < a → Tendsto (fun δ : ℝ => (E₀ (((-a : ℝ) : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (-(π * N a))) := fun a ha => by
    refine (hbvΦ a ha).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    rw [hEΦ (Or.inl (by simp; exact hδ'.ne'))]
  have hE0 : E₀ 0 = β := by rw [hE₀]; beta_reduce; rw [Tint_zero, mul_zero, add_zero, add_zero]
  have hE1 : deriv E₀ 0 = ρ := by rw [(hEd 0 (zero_mem_cutPlane ha₀)).deriv, Tder_zero, add_zero]
  have habs : |(-a₀)| = a₀ := by rw [abs_neg, abs_of_pos ha₀]
  refine ⟨-a₀, E₀, N, by linarith, hE, hEΦ, hreal, ?_, hN, hNc.mono, hNcont, by rw [habs]; exact hNle, by rw [habs]; exact hNgt, hbv, fun a ha => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · -- the singularity
    rintro ⟨g, hg1, hg2⟩
    obtain ⟨r₁, hr₁, hg3⟩ := Metric.eventually_nhds_iff_ball.1 hg1.eventually_analyticAt
    obtain ⟨u, hu, hu2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 hg2)
    have hu0 : -a₀ < u := hu
    set r : ℝ := min r₁ (u + a₀) with hr
    have hr0 : 0 < r := lt_min hr₁ (by linarith)
    have hgd : DifferentiableOn ℂ g (ball ((-a₀ : ℝ) : ℂ) r) := fun z hz => (hg3 z (ball_subset_ball (min_le_left _ _) hz)).differentiableAt.differentiableWithinAt
    have hgE : ∀ x : ℝ, -a₀ < x → x < -a₀ + r → g x = E₀ x := fun x h1 h2 => hu2 ⟨h1, by have := min_le_right r₁ (u + a₀); linarith⟩
    set p : ℝ := -a₀ + r / 2 with hp
    have hpa : -a₀ < p := by linarith
    have hpb : (p : ℂ) ∈ ball ((-a₀ : ℝ) : ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hp, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
    have hev : ∀ᶠ x : ℝ in 𝓝 p, -a₀ < x ∧ x < -a₀ + r := (lt_mem_nhds hpa).and (gt_mem_nhds (by linarith))
    -- `g` coincides with `E₀` on the disc without the cut
    set W : Set ℂ := ball ((-a₀ : ℝ) : ℂ) r ∩ cutPlane (-a₀) with hW
    have hWo : IsOpen W := isOpen_ball.inter hopen
    have hpW : (p : ℂ) ∈ W := ⟨hpb, Or.inr (by rw [Complex.ofReal_re]; exact hpa)⟩
    have hWc : IsPreconnected W := by
      have h1 : StarConvex ℝ (p : ℂ) W := ((convex_ball _ _).starConvex hpb).inter (starConvex_cutPlane hpa)
      exact (h1.isPathConnected hpW).isConnected.isPreconnected
    have hgW : EqOn g E₀ W := eqOn_of_interval hWo hWc (hgd.mono inter_subset_left) (hE.mono inter_subset_right) hpW (by
      filter_upwards [hev] with x hx using hgE x hx.1 hx.2)
    -- `g` is real on the real axis
    have hcb : ∀ z ∈ ball ((-a₀ : ℝ) : ℂ) r, conj z ∈ ball ((-a₀ : ℝ) : ℂ) r := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      rw [show conj z - ((-a₀ : ℝ) : ℂ) = conj (z - ((-a₀ : ℝ) : ℂ)) by rw [map_sub, Complex.conj_ofReal], Complex.norm_conj]; exact hz
    have hgs : EqOn (fun z => conj (g (conj z))) g (ball ((-a₀ : ℝ) : ℂ) r) := by
      refine eqOn_of_interval isOpen_ball (convex_ball _ _).isPreconnected (differentiableOn_conj_conj isOpen_ball hcb hgd) hgd hpb ?_
      filter_upwards [hev] with x hx
      rw [Complex.conj_ofReal, hgE x hx.1 hx.2]
      exact Complex.conj_eq_iff_im.2 (hreal x hx.1)
    -- so the density vanishes beyond the end
    set a : ℝ := a₀ + r / 2 with ha
    have haa : a₀ < a := by linarith
    have hab : ((-a : ℝ) : ℂ) ∈ ball ((-a₀ : ℝ) : ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ha, show -(a₀ + r / 2) - -a₀ = -(r / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
    have h1 : Tendsto (fun δ : ℝ => ((-a : ℝ) : ℂ) + δ * Complex.I) (𝓝[>] 0) (𝓝 ((-a : ℝ) : ℂ)) := by
      have h9 : Continuous fun δ : ℝ => ((-a : ℝ) : ℂ) + δ * Complex.I := by fun_prop
      have h10 := h9.tendsto 0
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h10
      exact h10.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ => (E₀ (((-a : ℝ) : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 0) := by
      have h3 : ContinuousAt g ((-a : ℝ) : ℂ) := (hgd.differentiableAt (isOpen_ball.mem_nhds hab)).continuousAt
      have h4 := (Complex.continuous_im.tendsto _).comp (h3.tendsto.comp h1)
      have h5 : (g ((-a : ℝ) : ℂ)).im = 0 := by
        have h6 := hgs hab
        beta_reduce at h6
        rw [Complex.conj_ofReal] at h6
        exact Complex.conj_eq_iff_im.1 h6
      rw [h5] at h4
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin, h1.eventually (isOpen_ball.mem_nhds hab)] with δ hδ hδb
      have hδ' : (0 : ℝ) < δ := hδ
      rw [Function.comp_apply, Function.comp_apply, hgW ⟨hδb, Or.inl (by simp; exact hδ'.ne')⟩]
    have h3 := tendsto_nhds_unique (hbv a (ha₀.trans haa)) h2
    have h4 := hNgt a haa
    have h5 := Real.pi_pos
    nlinarith
  · -- the lower side of the cut
    have h7 := (hbv a ha).neg
    rw [neg_neg] at h7
    refine h7.congr fun δ => ?_
    have h12 : E₀ (((-a : ℝ) : ℂ) - δ * Complex.I) = conj (E₀ (((-a : ℝ) : ℂ) + δ * Complex.I)) := by
      have h13 : ((-a : ℝ) : ℂ) - δ * Complex.I = conj (((-a : ℝ) : ℂ) + δ * Complex.I) := by rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [h13, hE₀]; beta_reduce
      rw [Tint_conj]
      simp only [map_add, map_mul, Complex.conj_ofReal]
    rw [h12, Complex.conj_im]
  · rw [habs]
    obtain ⟨r, hr, c, hc, -, -, k1, k2⟩ := exists_disc ha₀.le hz
    have k3 : ContinuousOn (sk z) (Ioi a₀) := by
      have k4 : Continuous fun a : ℝ => (a : ℂ) ^ 2 * ((a : ℂ) + z) := by fun_prop
      refine k4.continuousOn.inv₀ fun a ha => ?_
      have ha' : a₀ < a := ha
      have k5 := k2 z (mem_ball_self hr) a ha'.le
      rw [add_comm] at k5
      exact mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast (ha₀.trans ha').ne')) k5
    refine ⟨(hNc.integrableOn ha₀.le (k3.aestronglyMeasurable measurableSet_Ioi) fun a ha => norm_sk_le ha₀ hc (k1 z (mem_ball_self hr)) ha.le).1, ?_⟩
    rw [hE0, hE1]
    have k4 : Tint N a₀ z = z ^ 2 * ∫ a in Ioi a₀, (N a : ℂ) * ((a : ℂ) ^ 2 * ((a : ℂ) + z))⁻¹ := by
      rw [Tint, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      beta_reduce
      rw [sker_eq, sk]; ring
    change (β : ℂ) + ρ * z + Tint N a₀ z = _
    rw [k4]; ring
  · -- the sign of the imaginary part
    exact ((energy_formulas hNc hNcont ha₀ hNle ⟨a₀ + 1, by linarith, hNgt _ (by linarith)⟩ (E₀ := E₀) (β := β) (ρ := ρ) fun _ => rfl).2.2 z hz).2

end Edge

end FreeEnergy

end
