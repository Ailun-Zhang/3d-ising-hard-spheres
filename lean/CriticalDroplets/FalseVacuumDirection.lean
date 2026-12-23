import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The direction of the false vacuum in the plane of `λ`

In two dimensions the theory with the coupling `b = ρ e^{iα}` corresponds to the point `λ(b) = 1/(12 b) - (3/(8π)) log b`, and real
coupling is the phase `α = -π`. The partition functions have no zeros for `Im λ > 0`. Where does the false vacuum lie?

* `im_lam`, `im_lam_pos`: `Im λ = -sin α/(12 ρ) - 3α/(8π)`, which is positive for `-π ≤ α < 0` at every strength `ρ`;
* `im_lam_neg_pi`: at real coupling `Im λ = 3/8` for every strength;
* `ell_lt_max`, `ell_two_solutions`: the real part has its only maximum at `ρ = 2π/9`, and every smaller value belongs to exactly two
  couplings;
* `im_lam_eq_zero_iff`, `cut_exists`, `cut_angle`, `cut_iff`: the first points behind the physical direction at which `λ` is real;
  they exist for `ρ ≤ ρ_c` with `0.151 < ρ_c < 0.152`, at the angle `9ρ/2 + O(ρ²)`;
* `one_dim_direction`, `shift_one_dim`, `direction_iff`: one dimension, and the statement that the direction `|arg λ| = 4π/(6-d)` lies in
  the half-plane without zeros if and only if `d < 2`.
-/

open Set Filter Topology

namespace FalseVacuum

noncomputable section

/-- The variable `λ(b) = 1/(12 b) - (3/(8π)) log b` of the theory in two dimensions, Eq. (4.4), at
`b = ρ e^{iα}`. The phase `α` is kept as a variable, so that `log b = log ρ + i α` also for `α = -π`. -/
def lam (ρ α : ℝ) : ℂ :=
  1 / (12 * ((ρ : ℂ) * Complex.exp (α * Complex.I))) -
    (3 / (8 * Real.pi) : ℝ) * ((Real.log ρ : ℂ) + α * Complex.I)

/-- The real part of `λ` in the physical direction, Eq. (4.8). -/
def ell (ρ : ℝ) : ℝ := -(1 / (12 * ρ)) - 3 / (8 * Real.pi) * Real.log ρ

lemma lam_eq (ρ α : ℝ) (hρ : 0 < ρ) :
    lam ρ α = ((Real.cos α / (12 * ρ) - 3 / (8 * Real.pi) * Real.log ρ : ℝ) : ℂ) +
      ((-(Real.sin α / (12 * ρ)) - 3 * α / (8 * Real.pi) : ℝ) : ℂ) * Complex.I := by
  have h2 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h3 : Complex.exp (α * Complex.I) * Complex.exp (-(α * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h4 : Complex.exp (-(α * Complex.I)) = (Real.cos α : ℂ) - Real.sin α * Complex.I := by
    rw [show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h5 : 1 / (12 * ((ρ : ℂ) * Complex.exp (α * Complex.I))) =
      ((Real.cos α : ℂ) - Real.sin α * Complex.I) / (12 * ρ) := by
    rw [← h4]
    have h1 : Complex.exp (α * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    generalize Complex.exp (α * Complex.I) = E at h1 h3 ⊢
    generalize Complex.exp (-(α * Complex.I)) = E' at h3 ⊢
    rw [div_eq_div_iff (by simp [h1, h2]) (by simp [h2])]
    linear_combination (-(12 * (ρ : ℂ))) * h3
  rw [lam, h5]
  have h6 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  generalize Real.cos α = c
  generalize Real.sin α = s
  generalize Real.log ρ = l
  push_cast
  ring

/-- Eq. (4.7): the imaginary part of `λ`. -/
theorem im_lam (ρ α : ℝ) (hρ : 0 < ρ) :
    (lam ρ α).im = -(Real.sin α / (12 * ρ)) - 3 * α / (8 * Real.pi) := by
  rw [lam_eq ρ α hρ, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_add]

/-- The real part of `λ`. -/
theorem re_lam (ρ α : ℝ) (hρ : 0 < ρ) :
    (lam ρ α).re = Real.cos α / (12 * ρ) - 3 / (8 * Real.pi) * Real.log ρ := by
  rw [lam_eq ρ α hρ, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

/-- For `-π < α ≤ π` the function `lam` is `1/(12 b) - (3/(8π)) log b` with the principal logarithm. -/
theorem lam_eq_log (ρ α : ℝ) (hρ : 0 < ρ) (h1 : -Real.pi < α) (h2 : α ≤ Real.pi) :
    lam ρ α = 1 / (12 * ((ρ : ℂ) * Complex.exp (α * Complex.I))) -
      3 / (8 * Real.pi) * Complex.log ((ρ : ℂ) * Complex.exp (α * Complex.I)) := by
  rw [lam, Complex.log_ofReal_mul hρ (Complex.exp_ne_zero _), Complex.log_exp]
  · push_cast; ring
  · simpa using h1
  · simpa using h2

/-- **The false vacuum lies in the half-plane without zeros.** For every strength `ρ = |b| > 0` and every
phase `-π ≤ α < 0` the imaginary part of `λ(b)` is positive. -/
theorem im_lam_pos {ρ α : ℝ} (hρ : 0 < ρ) (h1 : -Real.pi ≤ α) (h2 : α < 0) : 0 < (lam ρ α).im := by
  rw [im_lam ρ α hρ]
  have h3 : Real.sin α ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le h2.le h1
  have h4 : Real.sin α / (12 * ρ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h3 (by positivity)
  have h5 : 3 * α / (8 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

/-- **At real coupling the imaginary part is `3/8` for every strength.** -/
theorem im_lam_neg_pi (ρ : ℝ) (hρ : 0 < ρ) : (lam ρ (-Real.pi)).im = 3 / 8 := by
  rw [im_lam ρ _ hρ, Real.sin_neg, Real.sin_pi]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- The false vacuum with the strength `ρ` is the point `ℓ(ρ) + 3i/8`, Eq. (4.9). -/
theorem lam_neg_pi (ρ : ℝ) (hρ : 0 < ρ) : lam ρ (-Real.pi) = (ell ρ : ℂ) + ((3 / 8 : ℝ) : ℂ) * Complex.I := by
  have h1 := lam_eq ρ (-Real.pi) hρ
  rw [← im_lam ρ _ hρ, im_lam_neg_pi ρ hρ, Real.cos_neg, Real.cos_pi] at h1
  rw [h1, ell, neg_div]

/-! ### The maximum of `ℓ` -/

lemma hasDerivAt_ell {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt ell (1 / (12 * ρ ^ 2) - 3 / (8 * Real.pi) / ρ) ρ := by
  have h1 : HasDerivAt (fun x : ℝ => -(1 / (12 * x))) (1 / (12 * ρ ^ 2)) ρ := by
    have h2 := ((hasDerivAt_inv hρ.ne').const_mul (1 / 12 : ℝ)).neg
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
    · simp only [Pi.neg_apply]; rw [one_div, mul_inv]; ring
    · field_simp
  have h3 := (Real.hasDerivAt_log hρ.ne').const_mul (3 / (8 * Real.pi))
  exact (h1.sub h3).congr_deriv (by rw [div_eq_mul_inv (3 / (8 * Real.pi)) ρ])

lemma deriv_ell {ρ : ℝ} (hρ : 0 < ρ) :
    deriv ell ρ = 3 / (8 * Real.pi) / ρ ^ 2 * (2 * Real.pi / 9 - ρ) := by
  rw [(hasDerivAt_ell hρ).deriv]
  have := Real.pi_pos.ne'
  field_simp
  ring

lemma continuousOn_ell : ContinuousOn ell (Ioi 0) := fun _ hx =>
  (hasDerivAt_ell hx).continuousAt.continuousWithinAt

/-- `ℓ` increases on `(0, 2π/9]`. -/
theorem strictMonoOn_ell : StrictMonoOn ell (Ioc 0 (2 * Real.pi / 9)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) (continuousOn_ell.mono fun x hx => hx.1) fun x hx => ?_
  rw [interior_Ioc] at hx
  rw [deriv_ell hx.1]
  have := hx.1
  have h1 := Real.pi_pos
  exact mul_pos (by positivity) (sub_pos.2 hx.2)

/-- `ℓ` decreases on `[2π/9, ∞)`. -/
theorem strictAntiOn_ell : StrictAntiOn ell (Ici (2 * Real.pi / 9)) := by
  have h1 := Real.pi_pos
  have h2 : 0 < 2 * Real.pi / 9 := by positivity
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuousOn_ell.mono fun x hx => h2.trans_le hx)
    fun x hx => ?_
  rw [interior_Ici] at hx
  have h3 : 0 < x := h2.trans hx
  rw [deriv_ell h3]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 hx)

/-- Eq. (4.21): the value at the maximum. -/
theorem ell_max : ell (2 * Real.pi / 9) = -(3 / (8 * Real.pi)) * (1 + Real.log (2 * Real.pi / 9)) := by
  rw [ell]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **The only maximum of `ℓ` lies at `|b| = 2π/9`.** -/
theorem ell_lt_max {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ≠ 2 * Real.pi / 9) : ell ρ < ell (2 * Real.pi / 9) := by
  have h1 : 0 < 2 * Real.pi / 9 := by have := Real.pi_pos; positivity
  rcases lt_or_gt_of_ne h with h2 | h2
  · exact strictMonoOn_ell ⟨hρ, h2.le⟩ ⟨h1, le_rfl⟩ h2
  · exact strictAntiOn_ell self_mem_Ici h2.le h2

lemma tendsto_ell_atTop : Tendsto ell atTop atBot := by
  have h1 : Tendsto (fun ρ : ℝ => -(1 / (12 * ρ))) atTop (𝓝 (-0)) := by
    refine Tendsto.neg ?_
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
  have h2 : Tendsto (fun ρ : ℝ => -(3 / (8 * Real.pi) * Real.log ρ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.const_mul_atTop (by have := Real.pi_pos; positivity))
  have h3 := h1.add_atBot h2
  exact h3.congr fun ρ => by rw [ell]; ring

lemma tendsto_ell_zero : Tendsto ell (𝓝[>] 0) atBot := by
  -- `ℓ(1/y) = -y/12 + (3/(8π)) log y`
  have h1 : Tendsto (fun y : ℝ => -(y * (1 / 12 - 3 / (8 * Real.pi) * (Real.log y / y)))) atTop atBot := by
    refine tendsto_neg_atTop_atBot.comp ?_
    have h2 : Tendsto (fun y : ℝ => 1 / 12 - 3 / (8 * Real.pi) * (Real.log y / y)) atTop
        (𝓝 (1 / 12 - 3 / (8 * Real.pi) * 0)) := by
      refine tendsto_const_nhds.sub (Tendsto.const_mul _ ?_)
      have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      simpa using this
    rw [mul_zero, sub_zero] at h2
    exact tendsto_id.atTop_mul_pos (by norm_num) h2
  have h3 := h1.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ' : (0 : ℝ) < ρ := hρ
  rw [Function.comp_apply, Real.log_inv, ell]
  field_simp
  ring

/-- **Every value below the maximum is taken at exactly two couplings**, one on each side of `2π/9`. -/
theorem ell_two_solutions {v : ℝ} (hv : v < ell (2 * Real.pi / 9)) :
    ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₁ ∧ ρ₁ < 2 * Real.pi / 9 ∧ 2 * Real.pi / 9 < ρ₂ ∧
      {ρ : ℝ | 0 < ρ ∧ ell ρ = v} = {ρ₁, ρ₂} := by
  have h1 : 0 < 2 * Real.pi / 9 := by have := Real.pi_pos; positivity
  -- a small coupling with a smaller value
  obtain ⟨a, ha, ha1, ha2⟩ : ∃ a, 0 < a ∧ a < 2 * Real.pi / 9 ∧ ell a < v := by
    have h2 := (tendsto_ell_zero.eventually (eventually_lt_atBot v)).and
      (Ioo_mem_nhdsGT h1)
    obtain ⟨a, h3, h4⟩ := h2.exists
    exact ⟨a, h4.1, h4.2, h3⟩
  obtain ⟨c, hc1, hc2⟩ : ∃ c, 2 * Real.pi / 9 < c ∧ ell c < v :=
    ((eventually_gt_atTop _).and (tendsto_ell_atTop.eventually (eventually_lt_atBot v))).exists
  obtain ⟨ρ₁, h5, h6⟩ := intermediate_value_Ioo ha1.le
    (continuousOn_ell.mono fun x hx => ha.trans_le hx.1) ⟨ha2, hv⟩
  obtain ⟨ρ₂, h7, h8⟩ := intermediate_value_Ioo' hc1.le
    (continuousOn_ell.mono fun x hx => h1.trans_le hx.1) ⟨hc2, hv⟩
  refine ⟨ρ₁, ρ₂, ha.trans h5.1, h5.2, h7.1, Set.ext fun ρ => ⟨?_, ?_⟩⟩
  · rintro ⟨h9, h10⟩
    rcases le_total ρ (2 * Real.pi / 9) with h11 | h11
    · left
      exact strictMonoOn_ell.injOn ⟨h9, h11⟩ ⟨ha.trans h5.1, h5.2.le⟩ (h10.trans h6.symm)
    · right
      exact strictAntiOn_ell.injOn h11 h7.1.le (h10.trans h8.symm)
  · rintro (rfl | rfl)
    · exact ⟨ha.trans h5.1, h6⟩
    · exact ⟨h1.trans h7.1, h8⟩

/-! ### The cut behind the physical direction -/

/-- Eq. (4.20): the curve on which the imaginary part of `λ` vanishes. -/
theorem im_lam_eq_zero_iff {ρ α : ℝ} (hρ : 0 < ρ) (hα : α < 0) :
    (lam ρ α).im = 0 ↔ Real.sin (|α| - Real.pi) = 9 * ρ / (2 * Real.pi) * |α| := by
  have h1 := Real.pi_pos
  rw [im_lam ρ α hρ, abs_of_neg hα, Real.sin_sub_pi, Real.sin_neg, neg_neg]
  constructor
  · intro h
    have h2 : Real.sin α = 12 * ρ * (Real.sin α / (12 * ρ)) := by field_simp
    rw [h2, show Real.sin α / (12 * ρ) = -(3 * α / (8 * Real.pi)) by linarith]
    field_simp; ring
  · intro h
    rw [h]; field_simp; ring

/-- Behind the physical direction, at `α = -(π + θ)`. -/
lemma im_lam_behind (ρ θ : ℝ) (hρ : 0 < ρ) :
    (lam ρ (-(Real.pi + θ))).im = (9 * ρ / (2 * Real.pi) * (Real.pi + θ) - Real.sin θ) / (12 * ρ) := by
  have h1 := Real.pi_pos
  rw [im_lam _ _ hρ, Real.sin_neg, add_comm Real.pi θ, Real.sin_add_pi]
  field_simp
  ring

/-- **The first point behind the physical direction at which `λ` becomes real.** For `|b| ≤ 4/27` there is an
angle `0 < θ ≤ π/2` such that `Im λ = 0` at `α = -(π + θ)` and `Im λ > 0` for all `-(π + θ) < α < 0`. -/
theorem cut_exists {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ≤ 4 / 27) :
    ∃ θ, 0 < θ ∧ θ ≤ Real.pi / 2 ∧ (lam ρ (-(Real.pi + θ))).im = 0 ∧
      ∀ α, -(Real.pi + θ) < α → α < 0 → 0 < (lam ρ α).im := by
  have hpi := Real.pi_pos
  set k : ℝ := 9 * ρ / (2 * Real.pi) with hk
  have hk0 : 0 < k := by positivity
  set A : Set ℝ := {θ | θ ∈ Icc 0 (Real.pi / 2) ∧ k * (Real.pi + θ) ≤ Real.sin θ} with hA
  have hAc : IsCompact A := by
    refine isCompact_Icc.inter_right (isClosed_le ?_ Real.continuous_sin)
    fun_prop
  have hAn : A.Nonempty := by
    refine ⟨Real.pi / 2, ⟨by positivity, le_rfl⟩, ?_⟩
    rw [Real.sin_pi_div_two, hk]
    have : 9 * ρ / (2 * Real.pi) * (Real.pi + Real.pi / 2) = 27 / 4 * ρ := by field_simp; ring
    rw [this]; linarith
  obtain ⟨θ, hθ, hmin⟩ := hAc.exists_isLeast hAn
  have hθ0 : 0 < θ := by
    rcases hθ.1.1.lt_or_eq with h1 | h1
    · exact h1
    · have h2 := hθ.2
      rw [← h1, Real.sin_zero, add_zero] at h2
      nlinarith
  have hlt : ∀ s, 0 ≤ s → s < θ → Real.sin s < k * (Real.pi + s) := by
    intro s hs0 hs
    by_contra h1
    exact absurd (hmin ⟨⟨hs0, hs.le.trans hθ.1.2⟩, not_lt.1 h1⟩) (not_le.2 hs)
  have heq : Real.sin θ = k * (Real.pi + θ) := by
    refine le_antisymm ?_ hθ.2
    have h1 : Tendsto (fun s => k * (Real.pi + s) - Real.sin s) (𝓝[<] θ) (𝓝 (k * (Real.pi + θ) - Real.sin θ)) := by
      have : Continuous fun s => k * (Real.pi + s) - Real.sin s := by fun_prop
      exact (this.tendsto θ).mono_left nhdsWithin_le_nhds
    have h2 : 0 ≤ k * (Real.pi + θ) - Real.sin θ := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsLT hθ0] with s hs
      exact (sub_pos.2 (hlt s hs.1.le hs.2)).le
    linarith
  refine ⟨θ, hθ0, hθ.1.2, ?_, fun α h1 h2 => ?_⟩
  · rw [im_lam_behind ρ θ hρ, heq, sub_self, zero_div]
  · rcases le_or_gt (-Real.pi) α with h3 | h3
    · exact im_lam_pos hρ h3 h2
    · have h4 : α = -(Real.pi + (-α - Real.pi)) := by ring
      rw [h4, im_lam_behind ρ _ hρ]
      exact div_pos (sub_pos.2 (hlt _ (by linarith) (by linarith))) (by positivity)

/-- **At weak coupling the cut lies at the angle `9|b|/2` behind the physical direction.** -/
theorem cut_angle {ρ θ : ℝ} (hρ : 0 < ρ) (h : ρ ≤ 9 / 100) (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 2)
    (h0 : (lam ρ (-(Real.pi + θ))).im = 0) : 9 / 2 * ρ < θ ∧ θ ≤ 9 / 2 * ρ + 50 * ρ ^ 2 := by
  have hpi := Real.pi_pos
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  rw [im_lam_behind ρ θ hρ, div_eq_zero_iff] at h0
  have h1 : Real.sin θ = 9 * ρ / (2 * Real.pi) * (Real.pi + θ) := by
    rcases h0 with h0 | h0
    · linarith
    · exact absurd h0 (by positivity)
  set k : ℝ := 9 * ρ / (2 * Real.pi) with hk
  have hkpi : k * Real.pi = 9 / 2 * ρ := by rw [hk]; field_simp
  have hk0 : 0 < k := by positivity
  have hk1 : k ≤ 3 / 2 * ρ := by
    rw [hk, div_le_iff₀ (by positivity)]; nlinarith
  have h2 : Real.sin θ < θ := Real.sin_lt hθ
  have h3 : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ.le hθ'
  -- a first bound
  have h4 : θ ≤ 54 / 5 * ρ := by
    have h5 : 2 / Real.pi * θ ≤ k * (Real.pi + Real.pi / 2) := by
      rw [h1] at h3; exact h3.trans (by gcongr)
    have h6 : k * (Real.pi + Real.pi / 2) = 27 / 4 * ρ := by
      calc k * (Real.pi + Real.pi / 2) = 3 / 2 * (k * Real.pi) := by ring
        _ = 27 / 4 * ρ := by rw [hkpi]; ring
    rw [h6, div_mul_eq_mul_div, div_le_iff₀ hpi] at h5
    nlinarith
  have h7 : θ ≤ 1 := by linarith
  have h8 := Real.sin_gt_sub_cube hθ
  refine ⟨by nlinarith, ?_⟩
  have h9 : θ ^ 3 / 6 ≤ 30 * ρ ^ 2 := by
    have : θ ^ 3 ≤ (54 / 5 * ρ) ^ 3 := by gcongr
    have h10 : ρ ^ 3 ≤ 9 / 100 * ρ ^ 2 := by nlinarith [sq_nonneg ρ]
    nlinarith
  have h11 : k * θ ≤ 3 / 2 * ρ * (54 / 5 * ρ) := by gcongr
  nlinarith

/-- **Beyond a critical strength there is no cut.** There is a number `0.151 < ρ_c < 0.152` such that `λ(b)`
becomes real at some phase `α < 0` if and only if `|b| ≤ ρ_c`. -/
theorem cut_iff : ∃ ρc : ℝ, 0.151 < ρc ∧ ρc < 0.152 ∧
    ∀ ρ, 0 < ρ → ((∃ α, α < 0 ∧ (lam ρ α).im = 0) ↔ ρ ≤ ρc) := by
  have hpi := Real.pi_pos
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  -- the maximum of `sin θ / (π + θ)`
  obtain ⟨θ, hθ, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_isMaxOn
    ⟨0, le_rfl, hpi.le⟩ (f := fun s => Real.sin s / (Real.pi + s)) (by
      refine Real.continuous_sin.continuousOn.div (by fun_prop) fun s hs => ?_
      have := hs.1; positivity)
  have hmax' : ∀ s ∈ Icc (0 : ℝ) Real.pi, Real.sin s / (Real.pi + s) ≤ Real.sin θ / (Real.pi + θ) :=
    fun s hs => hmax hs
  set m : ℝ := Real.sin θ / (Real.pi + θ) with hm
  have hθ1 : 0 < Real.pi + θ := by have := hθ.1; positivity
  -- lower bound for the maximum
  have hlow : 0.151 < 2 * Real.pi / 9 * m := by
    have h1 := hmax' (Real.pi / 2 - 0.22) ⟨by linarith, by linarith⟩
    rw [Real.sin_pi_div_two_sub] at h1
    have h2 := Real.cos_bound (x := 0.22) (by norm_num [abs_of_pos])
    have h3 := (abs_le.1 h2).1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.22)] at h3
    have h4 : 0.9756 ≤ Real.cos 0.22 := by norm_num at h3 ⊢; linarith
    have h6 : (0 : ℝ) < Real.pi + (Real.pi / 2 - 0.22) := by linarith
    have h5 : 0.9756 / (Real.pi + (Real.pi / 2 - 0.22)) ≤ m :=
      (div_le_div_of_nonneg_right h4 h6.le).trans h1
    have h7 : 0.151 * (9 / (2 * Real.pi)) < 0.9756 / (Real.pi + (Real.pi / 2 - 0.22)) := by
      rw [lt_div_iff₀ h6, mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have h8 := h7.trans_le h5
    calc (0.151 : ℝ) = 2 * Real.pi / 9 * (0.151 * (9 / (2 * Real.pi))) := by field_simp
      _ < 2 * Real.pi / 9 * m := by gcongr
  -- upper bound for the maximum
  have hup : 2 * Real.pi / 9 * m < 0.152 := by
    have h1 : Real.sin θ < 0.152 * (9 / (2 * Real.pi)) * (Real.pi + θ) := by
      have h2 : 0.152 * (9 / (2 * Real.pi)) * (Real.pi + θ) = 0.684 + 0.684 / Real.pi * θ := by
        field_simp; ring
      rw [h2]
      have hc : 0.2177 < 0.684 / Real.pi := by rw [lt_div_iff₀ hpi]; linarith
      have hc' : 0.684 / Real.pi < 0.21774 := by rw [div_lt_iff₀ hpi]; linarith
      have hc2 : 0.684 / Real.pi * (Real.pi / 2) = 0.342 := by field_simp; norm_num
      -- `θ = π/2 - y`
      obtain ⟨y, rfl⟩ : ∃ y, θ = Real.pi / 2 - y := ⟨Real.pi / 2 - θ, by ring⟩
      rw [Real.sin_pi_div_two_sub, mul_sub, hc2]
      have hy1 : y ≤ Real.pi / 2 := by have := hθ.1; linarith
      rcases le_or_gt y 0 with hy | hy
      · have h3 := Real.cos_le_one y
        have h4 : 0 ≤ -(0.684 / Real.pi * y) := by
          have : 0.684 / Real.pi * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hy
          linarith
        norm_num at h4 ⊢; linarith
      · have hcy : 0.684 / Real.pi * y ≤ 0.21774 * y := by gcongr
        rcases le_or_gt y 1 with hy2 | hy2
        · have h3 := Real.cos_bound (x := y) (by rwa [abs_of_pos hy])
          have h4 := (abs_le.1 h3).2
          rw [abs_of_pos hy] at h4
          rcases le_or_gt y (1 / 2) with hy3 | hy3
          · have h6 : y ^ 2 ≤ 1 / 4 := by nlinarith
            have h5 : y ^ 4 ≤ 1 / 4 * y ^ 2 := by nlinarith [sq_nonneg y]
            nlinarith [sq_nonneg (y - 0.2235)]
          · have h6 : y ^ 2 ≤ 1 := by nlinarith
            have h5 : y ^ 4 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
            nlinarith
        · have h3 : Real.cos y ≤ Real.cos 1 :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) hy2.le
          have h4 := (abs_le.1 (Real.cos_bound (x := 1) (by norm_num))).2
          norm_num at h4
          nlinarith
    have h2 : m < 0.152 * (9 / (2 * Real.pi)) := by rw [hm, div_lt_iff₀ hθ1]; exact h1
    calc 2 * Real.pi / 9 * m < 2 * Real.pi / 9 * (0.152 * (9 / (2 * Real.pi))) := by gcongr
      _ = 0.152 := by field_simp
  refine ⟨2 * Real.pi / 9 * m, hlow, hup, fun ρ hρ => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨α, hα, h0⟩
    by_contra h1
    rw [not_le] at h1
    have hk : m < 9 * ρ / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]
      have : 2 * Real.pi / 9 * m * 9 = m * (2 * Real.pi) := by ring
      linarith
    have h2 : α < -Real.pi := by
      by_contra h3
      exact (im_lam_pos hρ (not_lt.1 h3) hα).ne' h0
    have h4 : α = -(Real.pi + (-α - Real.pi)) := by ring
    rw [h4, im_lam_behind ρ _ hρ, div_eq_zero_iff] at h0
    have h5 : Real.sin (-α - Real.pi) = 9 * ρ / (2 * Real.pi) * (Real.pi + (-α - Real.pi)) := by
      rcases h0 with h0 | h0
      · linarith
      · exact absurd h0 (by positivity)
    rcases le_or_gt (-α - Real.pi) Real.pi with h6 | h6
    · have h7 := hmax' (-α - Real.pi) ⟨by linarith, h6⟩
      rw [div_le_iff₀ (by linarith), h5] at h7
      have h8 : 0 < Real.pi + (-α - Real.pi) := by linarith
      nlinarith
    · have h7 := Real.sin_le_one (-α - Real.pi)
      have h8 : 9 * ρ / (2 * Real.pi) * (2 * Real.pi) = 9 * ρ := by field_simp
      have h9 : 0 < 9 * ρ / (2 * Real.pi) := by positivity
      rw [h5] at h7
      nlinarith
  · -- the intermediate value theorem
    have hk : 9 * ρ / (2 * Real.pi) ≤ m := by
      rw [div_le_iff₀ (by positivity)]
      have : 2 * Real.pi / 9 * m * 9 = m * (2 * Real.pi) := by ring
      linarith
    have h1 : 9 * ρ / (2 * Real.pi) * (Real.pi + θ) - Real.sin θ ≤ 0 := by
      have h2 : m * (Real.pi + θ) = Real.sin θ := by rw [hm]; field_simp
      nlinarith
    have h2 : 0 ≤ 9 * ρ / (2 * Real.pi) * (Real.pi + 0) - Real.sin 0 := by
      rw [Real.sin_zero, add_zero, sub_zero]; positivity
    obtain ⟨s, hs, h3⟩ := intermediate_value_Icc' hθ.1
      (f := fun s => 9 * ρ / (2 * Real.pi) * (Real.pi + s) - Real.sin s) (by fun_prop) ⟨h1, h2⟩
    refine ⟨-(Real.pi + s), by have := hs.1; linarith, ?_⟩
    rw [im_lam_behind ρ s hρ]
    beta_reduce at h3
    rw [h3, zero_div]

/-! ### Other dimensions -/

/-- **One dimension.** The false vacuum has the direction `arg λ = 4π/5`, Eq. (3.3), and lies in the upper
half-plane. -/
theorem one_dim_direction {t : ℝ} (ht : 0 < t) :
    0 < ((t : ℂ) * Complex.exp ((4 * Real.pi / 5 : ℝ) * Complex.I)).im := by
  have hpi := Real.pi_pos
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_pos ht (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))

/-- Eq. (3.2): the substitution that leads from the cubic oscillator with a mass term to `H_λ`, for the
potentials. With `s^10 = b` it reads `x² + i √b x³ = b^(1/5) i (u³ + λ u) - 2/(27 b)`, where `u = s x - i/(3 s^4)`
and `λ = 1/(3 s^8)`. -/
theorem shift_one_dim {s : ℂ} (hs : s ≠ 0) (x : ℂ) :
    x ^ 2 + Complex.I * s ^ 5 * x ^ 3 =
      s ^ 2 * (Complex.I * ((s * x - Complex.I / (3 * s ^ 4)) ^ 3 +
        1 / (3 * s ^ 8) * (s * x - Complex.I / (3 * s ^ 4)))) - 2 / (27 * s ^ 10) := by
  have h1 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h2 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h1]; ring
  have h3 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  field_simp
  ring_nf
  simp only [h1, h2, h3]
  ring

/-- **Other dimensions.** Real coupling corresponds to `|arg λ| = 4π/(6-d)`, Eq. (6.1). For `d < 6` this direction
lies in the half-plane without zeros, `0 < arg λ < π`, if and only if `d < 2`. -/
theorem direction_iff {d : ℝ} (hd : d < 6) :
    (0 < 4 * Real.pi / (6 - d) ∧ 4 * Real.pi / (6 - d) < Real.pi) ↔ d < 2 := by
  have hpi := Real.pi_pos
  have h1 : 0 < 6 - d := by linarith
  rw [div_lt_iff₀ h1]
  constructor
  · rintro ⟨_, h⟩; nlinarith
  · intro h; exact ⟨by positivity, by nlinarith⟩

end

end FalseVacuum
