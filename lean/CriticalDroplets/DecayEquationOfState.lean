import CriticalDroplets.DecayExponents
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The decay at one temperature determines the equation of state

Scaling equation of state near a critical point: with the field `h > 0`, the reduced temperature `t` and
the exponents `β`, `Δ`,

  `M = |t|^β f_±(h / |t|^Δ)`,

with one function `f_-` below the transition, `t < 0`, and one function `f_+` above it. The function `f_-` is
written in the variable `ζ = log x`, so that the sector `|arg x| < π + ε` is the strip `|Im ζ| < π + ε`. The
assumptions are

* (i) `f_-` is analytic for `|arg x| < π + ε`, with some `ε > 0`, and real for positive `x`;
* (ii) `f_- → B` for `x → 0`, uniformly in `|arg x| ≤ π`;
* (iii) for `h > 0` the magnetization `M` is analytic in `t` at all real `t`.

Nothing is assumed about complex temperatures or about the growth of `f_-` at large `x`. The decay of the
metastable state is the discontinuity `D(x) = (f_-(x e^{iπ}) - f_-(x e^{-iπ})) / (2i)`.

* `decay_determines_equation_of_state`: if the decays of two equations of state, each with its own exponents,
  agree at one temperature for the fields of some interval, then the exponents are equal and `M₁ = M₂` for all
  real `t` and all `h > 0`.
* `same_exponents_same_state`: with equal exponents no condition on the critical isotherm is needed.
* `no_decay_no_magnetization`: if the metastable state does not decay at one temperature for the fields of some
  interval, then `M = 0` for all real `t` and all `h > 0`.
-/

open Filter Topology Set Complex
open scoped Real

namespace EquationOfState

open MetastableDecay

/-! ### The assumptions -/

/-- **The assumptions on an equation of state** with the exponents `β`, `Δ`, the magnetization `M t h` and the
scaling function `f ζ = f_-(e^ζ)`. -/
structure IsScalingEquationOfState (β Δ ε : ℝ) (M : ℝ → ℝ → ℝ) (f : ℂ → ℂ) : Prop where
  /-- (i) `f_-` is analytic for `|arg x| < π + ε` -/
  analytic : DifferentiableOn ℂ f {ζ : ℂ | |ζ.im| < π + ε}
  /-- `f_-` is real for positive `x` -/
  real : ∀ u : ℝ, (f (u : ℂ)).im = 0
  /-- (ii) `f_- → B` for `x → 0`, uniformly in `|arg x| ≤ π` -/
  coexistence : ∃ B : ℂ, ∀ η > 0, ∃ u₀ : ℝ, ∀ ζ : ℂ, ζ.re ≤ u₀ → |ζ.im| ≤ π → ‖f ζ - B‖ ≤ η
  /-- (iii) for `h > 0` the magnetization is analytic in `t` at all real `t` -/
  temperature : ∀ h : ℝ, 0 < h → ∀ t : ℝ, AnalyticAt ℝ (fun t => M t h) t
  /-- scaling below the transition: `M = |t|^β f_-(h / |t|^Δ)` for `t < 0` -/
  below : ∀ t h : ℝ, t < 0 → 0 < h → M t h = |t| ^ β * (f ((Real.log (h / |t| ^ Δ) : ℝ) : ℂ)).re
  /-- scaling above the transition: `M = |t|^β f_+(h / |t|^Δ)` for `t > 0` -/
  above : ∃ g : ℝ → ℝ, ∀ t h : ℝ, 0 < t → 0 < h → M t h = |t| ^ β * g (h / |t| ^ Δ)

/-- **The decay of the metastable state** at the field `x = e^u`, in units in which `t = -1`:
`D(x) = (f_-(x e^{iπ}) - f_-(x e^{-iπ})) / (2i)`. -/
noncomputable def decay (f : ℂ → ℂ) (u : ℝ) : ℂ := (f ((u : ℂ) + π * I) - f ((u : ℂ) - π * I)) / (2 * I)

/-- **The decay of the metastable state** at the temperature `t < 0` in the reversed field of the strength `h`:
`|t|^β D(h / |t|^Δ)`. -/
noncomputable def decayAt (β Δ : ℝ) (f : ℂ → ℂ) (t h : ℝ) : ℂ :=
  ((|t| ^ β : ℝ) : ℂ) * decay f (Real.log (h / |t| ^ Δ))

/-! ### The growth at large field -/

/-- A real function that is analytic at `0` is given near `0` by a function of a complex variable that is
analytic and bounded in a disc. -/
lemma exists_complex_extension {G : ℝ → ℝ} (hG : AnalyticAt ℝ G 0) :
    ∃ (Gc : ℂ → ℂ) (r C : ℝ), 0 < r ∧ DifferentiableOn ℂ Gc (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ‖Gc z‖ ≤ C) ∧ ∀ t : ℝ, |t| < r → Gc (t : ℂ) = (G t : ℂ) := by
  obtain ⟨p, R, hp⟩ := hG
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr : (0 : ℝ) < r := by exact_mod_cast hr0
  have hsum : Summable fun n => ‖p n‖ * (r : ℝ) ^ n := p.summable_norm_mul_pow (hrR.trans_le hp.r_le)
  set a : ℕ → ℝ := fun n => p.coeff n with ha
  have hab : ∀ n, |a n| ≤ ‖p n‖ := fun n => by
    rw [← Real.norm_eq_abs, FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have hterm : ∀ n, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖(a n : ℂ) * z ^ n‖ ≤ ‖p n‖ * (r : ℝ) ^ n := fun n z hz => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hz' : ‖z‖ ≤ r := (mem_ball_zero_iff.1 hz).le
    exact mul_le_mul (hab n) (pow_le_pow_left₀ (norm_nonneg _) hz' n) (by positivity) (norm_nonneg _)
  refine ⟨fun z => ∑' n, (a n : ℂ) * z ^ n, r, ∑' n, ‖p n‖ * (r : ℝ) ^ n, hr, ?_, fun z hz => ?_, fun t ht => ?_⟩
  · exact differentiableOn_tsum_of_summable_norm hsum (fun n => by fun_prop) Metric.isOpen_ball hterm
  · exact tsum_of_norm_bounded hsum.hasSum fun n => hterm n z hz
  · have hmem : t ∈ Metric.eball (0 : ℝ) R := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_trans ?_ hrR
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_lt_coe_iff (abs_nonneg t)]
      exact ht
    have h1 := hp.hasSum hmem
    rw [zero_add] at h1
    have h2 : HasSum (fun n => a n * t ^ n) (G t) := by
      refine h1.congr_fun fun n => ?_
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
    have h3 := (Complex.hasSum_ofReal.2 h2).tsum_eq
    rw [← h3]
    exact tsum_congr fun n => by push_cast; rfl

/-- **The growth at large field follows from the analyticity in the temperature.** For large `x` and all
directions `|arg x| ≤ π` one has `|f_-(x)| ≤ C |x|^{β/Δ}`. -/
lemma IsScalingEquationOfState.growth {β Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) {M : ℝ → ℝ → ℝ} {f : ℂ → ℂ}
    (H : IsScalingEquationOfState β Δ ε M f) :
    ∃ C u₁ : ℝ, ∀ ζ : ℂ, u₁ ≤ ζ.re → |ζ.im| ≤ π → ‖f ζ‖ ≤ C * Real.exp (β / Δ * ζ.re) := by
  obtain ⟨Gc, r, C, hr, hGd, hGb, hGr⟩ := exists_complex_extension (H.temperature 1 one_pos 0)
  -- the point `-x^(-1/Δ)` in the plane of the temperature
  set s : ℂ → ℂ := fun ζ => -Complex.exp (-(ζ / Δ)) with hs
  have hsn : ∀ ζ : ℂ, ‖s ζ‖ = Real.exp (-(ζ.re / Δ)) := fun ζ => by
    simp only [hs]
    rw [norm_neg, Complex.norm_exp, Complex.neg_re, Complex.div_ofReal_re]
  set u₁ : ℝ := -(Δ * Real.log r) with hu₁
  have hsr : ∀ ζ : ℂ, u₁ < ζ.re → s ζ ∈ Metric.ball (0 : ℂ) r := fun ζ hζ => by
    rw [mem_ball_zero_iff, hsn, ← Real.lt_log_iff_exp_lt hr]
    have h1 : -(ζ.re / Δ) < -(u₁ / Δ) := neg_lt_neg ((div_lt_div_iff_of_pos_right hΔ).2 hζ)
    have h2 : -(u₁ / Δ) = Real.log r := by rw [hu₁]; field_simp
    linarith
  -- the function on the right-hand side
  set F : ℂ → ℂ := fun ζ => Complex.exp ((β / Δ : ℝ) * ζ) * Gc (s ζ) with hF
  set S : Set ℂ := {ζ : ℂ | u₁ < ζ.re} ∩ strip (π + ε) with hS
  have hSo : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_strip _)
  have hSc : IsPreconnected S := ((convex_halfSpace_re_gt u₁).inter (convex_strip _)).isPreconnected
  have hfa : AnalyticOnNhd ℂ f S := (H.analytic.mono fun ζ (hζ : ζ ∈ S) => hζ.2).analyticOnNhd hSo
  have hFa : AnalyticOnNhd ℂ F S := by
    refine DifferentiableOn.analyticOnNhd (fun ζ hζ => ?_) hSo
    have h1 : DifferentiableAt ℂ Gc (s ζ) := hGd.differentiableAt (Metric.isOpen_ball.mem_nhds (hsr ζ hζ.1))
    have h2 : DifferentiableAt ℂ s ζ := by simp only [hs]; fun_prop
    have h3 : DifferentiableAt ℂ (fun ζ : ℂ => Complex.exp ((β / Δ : ℝ) * ζ)) ζ := by fun_prop
    exact (h3.mul (h1.comp ζ h2)).differentiableWithinAt
  -- both sides agree on the real axis
  have hreal : ∀ u : ℝ, u₁ < u → f (u : ℂ) = F (u : ℂ) := by
    intro u hu
    set τ : ℝ := Real.exp (-(u / Δ)) with hτ
    have hτ0 : 0 < τ := Real.exp_pos _
    have hsu : s (u : ℂ) = ((-τ : ℝ) : ℂ) := by simp only [hs, hτ]; push_cast; rfl
    have hτr : |-τ| < r := by
      have h1 := hsr (u : ℂ) (by simpa using hu)
      rwa [hsu, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h1
    have h1 := H.below (-τ) 1 (neg_lt_zero.2 hτ0) one_pos
    have h2 : |-τ| = τ := by rw [abs_neg, abs_of_pos hτ0]
    have h3 : Real.log (1 / τ ^ Δ) = u := by
      rw [one_div, Real.log_inv, Real.log_rpow hτ0, hτ, Real.log_exp]; field_simp
    have h4 : τ ^ β = Real.exp (-(β / Δ * u)) := by
      rw [Real.rpow_def_of_pos hτ0, hτ, Real.log_exp]; congr 1; ring
    rw [h2, h3, h4] at h1
    have h5 : (f (u : ℂ)).re = Real.exp (β / Δ * u) * M (-τ) 1 := by
      rw [h1, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have h6 : f (u : ℂ) = (((f (u : ℂ)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [H.real u])
    rw [h6, h5]
    simp only [hF]
    rw [hsu, hGr _ hτr]
    push_cast; rfl
  have hmem : ∀ u : ℝ, u₁ < u → (u : ℂ) ∈ S := fun u hu => by
    refine ⟨by simpa using hu, ?_⟩
    show |((u : ℝ) : ℂ).im| < π + ε
    rw [Complex.ofReal_im, abs_zero]; linarith [Real.pi_pos]
  have hEq : EqOn f F S := by
    refine hfa.eqOn_of_preconnected_of_frequently_eq hFa hSc (hmem (u₁ + 1) (by linarith)) ?_
    have ht : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] (u₁ + 1)) (𝓝[≠] ((u₁ + 1 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact fun h1 => hu (Complex.ofReal_injective h1)
    refine ht.frequently (Eventually.frequently ?_)
    have h1 : ∀ᶠ u : ℝ in 𝓝 (u₁ + 1), u₁ < u := eventually_gt_nhds (by linarith)
    exact (h1.filter_mono nhdsWithin_le_nhds).mono fun u hu => hreal u hu
  refine ⟨C, u₁ + 1, fun ζ hζ hζ' => ?_⟩
  have h1 : ζ ∈ S := ⟨by show u₁ < ζ.re; linarith, by show |ζ.im| < π + ε; linarith⟩
  rw [hEq h1]
  simp only [hF]
  rw [norm_mul, norm_exp_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hGb _ (hsr ζ h1.1)) (Real.exp_pos _).le

/-- The assumptions used in `EquationOfState.lean` and `DecayExponents.lean` follow. -/
lemma IsScalingEquationOfState.weak {β Δ ε : ℝ} (hΔ : 0 < Δ) (hβΔ : β < Δ) (hε : 0 < ε) {M : ℝ → ℝ → ℝ} {f : ℂ → ℂ}
    (H : IsScalingEquationOfState β Δ ε M f) {h₀ : ℝ} (hh₀ : 0 < h₀) : IsEquationOfState β Δ ε h₀ M f where
  analytic := H.analytic
  real := H.real
  scaling t h ht hh := by rw [H.below t h ht hh, abs_of_neg ht]
  bounded := by
    obtain ⟨B, hB⟩ := H.coexistence
    obtain ⟨u₀, hu₀⟩ := hB 1 one_pos
    refine ⟨‖B‖ + 1, u₀, fun ζ hζ hζ' => ?_⟩
    have h1 := norm_le_norm_add_norm_sub' (f ζ) B
    linarith [hu₀ ζ hζ hζ']
  sublinear := by
    obtain ⟨C, u₁, hC⟩ := H.growth hΔ hε
    have hκ : β / Δ < 1 := (div_lt_one hΔ).2 hβΔ
    intro δ hδ
    have h1 : Tendsto (fun u : ℝ => |C| * Real.exp ((β / Δ - 1) * u)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun u : ℝ => (β / Δ - 1) * u) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul |C|
    obtain ⟨u₂, hu₂⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hδ))
    refine ⟨max u₁ u₂, fun ζ hζ hζ' => ?_⟩
    have h3 := hu₂ ζ.re ((le_max_right _ _).trans hζ)
    have h4 : Real.exp (β / Δ * ζ.re) = Real.exp ((β / Δ - 1) * ζ.re) * Real.exp ζ.re := by
      rw [← Real.exp_add]; ring_nf
    calc ‖f ζ‖ ≤ C * Real.exp (β / Δ * ζ.re) := hC ζ ((le_max_left _ _).trans hζ) hζ'
      _ ≤ |C| * Real.exp (β / Δ * ζ.re) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ = |C| * Real.exp ((β / Δ - 1) * ζ.re) * Real.exp ζ.re := by rw [h4]; ring
      _ ≤ δ * Real.exp ζ.re := mul_le_mul_of_nonneg_right h3.le (Real.exp_pos _).le
  field_pos := hh₀
  smooth := (H.temperature h₀ hh₀ 0).differentiableAt

/-! ### Units of the temperature -/

/-- The equation of state in other units of the temperature. -/
lemma IsScalingEquationOfState.rescale {β Δ ε : ℝ} {M : ℝ → ℝ → ℝ} {f : ℂ → ℂ}
    (H : IsScalingEquationOfState β Δ ε M f) {s : ℝ} (hs : 0 < s) :
    IsScalingEquationOfState β Δ ε (fun t h => M (s * t) h)
      (fun ζ => ((s ^ β : ℝ) : ℂ) * f (ζ - ((Δ * Real.log s : ℝ) : ℂ))) where
  analytic := by
    refine DifferentiableOn.const_mul (H.analytic.comp (by fun_prop) fun ζ hζ => ?_) _
    have hζ' : |ζ.im| < π + ε := hζ
    show |(ζ - ((Δ * Real.log s : ℝ) : ℂ)).im| < π + ε
    rwa [Complex.sub_im, Complex.ofReal_im, sub_zero]
  real u := by
    have h1 : (u : ℂ) - ((Δ * Real.log s : ℝ) : ℂ) = ((u - Δ * Real.log s : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.im_ofReal_mul, H.real, mul_zero]
  coexistence := by
    obtain ⟨B, hB⟩ := H.coexistence
    have hsβ : 0 < s ^ β := Real.rpow_pos_of_pos hs _
    refine ⟨((s ^ β : ℝ) : ℂ) * B, fun η hη => ?_⟩
    obtain ⟨u₀, hu₀⟩ := hB (η / s ^ β) (by positivity)
    refine ⟨u₀ + Δ * Real.log s, fun ζ hζ hζ' => ?_⟩
    have h1 := hu₀ (ζ - ((Δ * Real.log s : ℝ) : ℂ)) (by rw [Complex.sub_re, Complex.ofReal_re]; linarith)
      (by rwa [Complex.sub_im, Complex.ofReal_im, sub_zero])
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsβ]
    calc _ ≤ s ^ β * (η / s ^ β) := mul_le_mul_of_nonneg_left h1 hsβ.le
      _ = η := by field_simp
  temperature h hh t := by
    have h1 : AnalyticAt ℝ (fun t : ℝ => s * t) t := analyticAt_const.mul analyticAt_id
    exact (H.temperature h hh (s * t)).comp h1
  below t h ht hh := by
    have h1 := H.below (s * t) h (mul_neg_of_pos_of_neg hs ht) hh
    have ht' : 0 < |t| := abs_pos.2 ht.ne
    have h2 : |s * t| = s * |t| := by rw [abs_mul, abs_of_pos hs]
    have h3 : Real.log (h / (s * |t|) ^ Δ) = Real.log (h / |t| ^ Δ) - Δ * Real.log s := by
      rw [Real.mul_rpow hs.le ht'.le, Real.log_div hh.ne' (by positivity), Real.log_div hh.ne' (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_rpow hs]
      ring
    rw [h1, h2, h3, Real.mul_rpow hs.le ht'.le, Complex.re_ofReal_mul]
    push_cast; ring
  above := by
    obtain ⟨g, hg⟩ := H.above
    refine ⟨fun x => s ^ β * g (x / s ^ Δ), fun t h ht hh => ?_⟩
    have h2 : |s * t| = s * |t| := by rw [abs_mul, abs_of_pos hs]
    have ht' : 0 < |t| := abs_pos.2 ht.ne'
    rw [hg (s * t) h (mul_pos hs ht) hh, h2, Real.mul_rpow hs.le ht'.le, Real.mul_rpow hs.le ht'.le]
    have h4 : h / (s ^ Δ * |t| ^ Δ) = h / |t| ^ Δ / s ^ Δ := by
      have h5 : s ^ Δ ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      have h6 : |t| ^ Δ ≠ 0 := (Real.rpow_pos_of_pos ht' _).ne'
      field_simp
    rw [h4]; ring

/-- The decay at the temperature `t < 0` is the decay at `t = -1` in other units. -/
lemma decay_rescale {β Δ : ℝ} (f : ℂ → ℂ) {t h : ℝ} (ht : t < 0) (hh : 0 < h) :
    decay (fun ζ => ((|t| ^ β : ℝ) : ℂ) * f (ζ - ((Δ * Real.log |t| : ℝ) : ℂ))) (Real.log h) = decayAt β Δ f t h := by
  have ht' : 0 < |t| := abs_pos.2 ht.ne
  have h1 : Real.log (h / |t| ^ Δ) = Real.log h - Δ * Real.log |t| := by
    rw [Real.log_div hh.ne' (by positivity), Real.log_rpow ht']
  have h2 : ((Real.log h : ℝ) : ℂ) + π * I - ((Δ * Real.log |t| : ℝ) : ℂ) =
      ((Real.log h - Δ * Real.log |t| : ℝ) : ℂ) + π * I := by push_cast; ring
  have h3 : ((Real.log h : ℝ) : ℂ) - π * I - ((Δ * Real.log |t| : ℝ) : ℂ) =
      ((Real.log h - Δ * Real.log |t| : ℝ) : ℂ) - π * I := by push_cast; ring
  rw [decayAt, decay, decay, h1, h2, h3]; ring

/-- Because `f_-` is real for positive `x`, the decay is the imaginary part of `f_-` on one side of the cut. -/
lemma IsScalingEquationOfState.decay_eq {β Δ ε : ℝ} (hε : 0 < ε) {M : ℝ → ℝ → ℝ} {f : ℂ → ℂ}
    (H : IsScalingEquationOfState β Δ ε M f) (u : ℝ) : decay f u = (((f ((u : ℂ) + π * I)).im : ℝ) : ℂ) := by
  have hmem : (u : ℂ) + π * I ∈ strip (π + ε) := by
    have him : ((u : ℂ) + π * I).im = π := by simp
    show |((u : ℂ) + π * I).im| < π + ε
    rw [him, abs_of_pos Real.pi_pos]; linarith
  have h1 := reflection (by linarith [Real.pi_pos]) H.analytic H.real _ hmem
  have h2 : (starRingEnd ℂ) ((u : ℂ) + π * I) = (u : ℂ) - π * I := by simp [sub_eq_add_neg]
  rw [h2] at h1
  rw [decay, h1, Complex.sub_conj]
  have hI : (2 * I : ℂ) ≠ 0 := by simp
  field_simp
  push_cast; ring

/-- Two magnetizations that agree below the transition agree at all temperatures. -/
lemma eq_at_all_temperatures {M₁ M₂ : ℝ → ℝ → ℝ} {h : ℝ} (h₁ : ∀ t : ℝ, AnalyticAt ℝ (fun t => M₁ t h) t)
    (h₂ : ∀ t : ℝ, AnalyticAt ℝ (fun t => M₂ t h) t) (hneg : ∀ t : ℝ, t < 0 → M₁ t h = M₂ t h) (t : ℝ) :
    M₁ t h = M₂ t h := by
  have h3 : (fun t => M₁ t h) = fun t => M₂ t h := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℝ) (z₀ := -1) (fun t _ => h₁ t) (fun t _ => h₂ t) ?_
    filter_upwards [eventually_lt_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    exact hneg t ht
  exact congrFun h3 t

/-- An interval of fields as an interval of `u = log h`. -/
lemma log_interval {h₀ h₁ : ℝ} (h0 : 0 ≤ h₀) (h01 : h₀ < h₁) : ∃ u₀ u₁ : ℝ, u₀ < u₁ ∧
    ∀ u : ℝ, u₀ < u → u < u₁ → h₀ < Real.exp u ∧ Real.exp u < h₁ := by
  obtain ⟨m, hm0, hm1⟩ := exists_between h01
  have hm : 0 < m := h0.trans_lt hm0
  refine ⟨Real.log m, Real.log h₁, Real.log_lt_log hm hm1, fun u hu0 hu1 => ⟨?_, ?_⟩⟩
  · exact hm0.trans ((Real.log_lt_iff_lt_exp hm).1 hu0)
  · exact (Real.lt_log_iff_exp_lt (hm.trans hm1)).1 hu1

/-! ### The theorems -/

/-- **Theorem. The decay at one temperature determines the exponents and the equation of state.**
Let two equations of state satisfy the assumptions (i)-(iii) and the scaling form, each with its own exponents
`0 < β < 1`, `Δ > β` and its own sector. On the critical isotherm `t = 0` let the magnetization and its first
derivative with respect to the temperature be different from zero. If the decays of the two metastable states agree
at one temperature `t₀ < 0` for all fields `h₀ < h < h₁`, then `β₁ = β₂`, `Δ₁ = Δ₂`, and `M₁ t h = M₂ t h` for all
real `t` and all `h > 0`. -/
theorem decay_determines_equation_of_state {β₁ β₂ Δ₁ Δ₂ ε₁ ε₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁' : β₁ < 1) (hβ₂ : 0 < β₂)
    (hβ₂' : β₂ < 1) (hΔ₁ : β₁ < Δ₁) (hΔ₂ : β₂ < Δ₂) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {M₁ M₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℂ → ℂ}
    (H₁ : IsScalingEquationOfState β₁ Δ₁ ε₁ M₁ f₁) (H₂ : IsScalingEquationOfState β₂ Δ₂ ε₂ M₂ f₂)
    (hc₁ : ∃ h > 0, M₁ 0 h ≠ 0 ∧ deriv (fun t => M₁ t h) 0 ≠ 0)
    (hc₂ : ∃ h > 0, M₂ 0 h ≠ 0 ∧ deriv (fun t => M₂ t h) 0 ≠ 0)
    (hdecay : ∃ t₀ < 0, ∃ h₀ h₁ : ℝ, 0 ≤ h₀ ∧ h₀ < h₁ ∧ ∀ h : ℝ, h₀ < h → h < h₁ →
      decayAt β₁ Δ₁ f₁ t₀ h = decayAt β₂ Δ₂ f₂ t₀ h) :
    β₁ = β₂ ∧ Δ₁ = Δ₂ ∧ ∀ t h : ℝ, 0 < h → M₁ t h = M₂ t h := by
  obtain ⟨t₀, ht₀, h₀, h₁, h0, h01, hd⟩ := hdecay
  obtain ⟨k₁, hk₁, m₁, d₁⟩ := hc₁
  obtain ⟨k₂, hk₂, m₂, d₂⟩ := hc₂
  have hs : 0 < |t₀| := abs_pos.2 ht₀.ne
  have K₁ := H₁.rescale hs
  have K₂ := H₂.rescale hs
  obtain ⟨u₀, u₁, hu, hint⟩ := log_interval h0 h01
  have hderiv : ∀ (M : ℝ → ℝ → ℝ) (k : ℝ), deriv (fun t => M t k) 0 ≠ 0 → deriv (fun t => M (|t₀| * t) k) 0 ≠ 0 := by
    intro M k hk
    have h2 := deriv_comp_mul_left |t₀| (fun t => M t k) 0
    rw [mul_zero, smul_eq_mul] at h2
    rw [h2]; exact mul_ne_zero hs.ne' hk
  obtain ⟨e1, e2, e3⟩ := decay_determines_exponents hβ₁ hβ₁' hβ₂ hβ₂' (hβ₁.trans hΔ₁) (hβ₂.trans hΔ₂) hε₁ hε₂
    (K₁.weak (hβ₁.trans hΔ₁) hΔ₁ hε₁ hk₁) (K₂.weak (hβ₂.trans hΔ₂) hΔ₂ hε₂ hk₂) (by simpa using m₁)
    (by simpa using m₂) (hderiv M₁ k₁ d₁) (hderiv M₂ k₂ d₂) ⟨u₀, u₁, hu, fun u hu0 hu1 => by
      obtain ⟨g1, g2⟩ := hint u hu0 hu1
      have g3 := hd (Real.exp u) g1 g2
      rw [← decay_rescale f₁ ht₀ (Real.exp_pos u), ← decay_rescale f₂ ht₀ (Real.exp_pos u), Real.log_exp,
        K₁.decay_eq hε₁, K₂.decay_eq hε₂] at g3
      exact_mod_cast g3⟩
  refine ⟨e1, e2, fun t h hh => eq_at_all_temperatures (H₁.temperature h hh) (H₂.temperature h hh)
    (fun t ht => ?_) t⟩
  have h2 := e3 (t / |t₀|) h (div_neg_of_neg_of_pos ht hs) hh
  rwa [mul_div_cancel₀ _ hs.ne'] at h2

/-- The assumptions hold in every smaller sector. -/
lemma IsScalingEquationOfState.mono {β Δ ε ε' : ℝ} {M : ℝ → ℝ → ℝ} {f : ℂ → ℂ}
    (H : IsScalingEquationOfState β Δ ε M f) (hε : ε' ≤ ε) : IsScalingEquationOfState β Δ ε' M f := by
  have h1 : {ζ : ℂ | |ζ.im| < π + ε'} ⊆ {ζ : ℂ | |ζ.im| < π + ε} := fun ζ hζ => by
    have h2 : |ζ.im| < π + ε' := hζ
    show |ζ.im| < π + ε
    linarith
  exact { H with analytic := H.analytic.mono h1 }

/-- **Corollary. With equal exponents the decay determines the equation of state** without a condition on the
critical isotherm: if the decays agree at one temperature for the fields of some interval, then `M₁ t h = M₂ t h`
for all real `t` and all `h > 0`, including the normalization. -/
theorem same_exponents_same_state {β Δ ε₁ ε₂ : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hΔ : β < Δ) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) {M₁ M₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℂ → ℂ} (H₁ : IsScalingEquationOfState β Δ ε₁ M₁ f₁)
    (H₂ : IsScalingEquationOfState β Δ ε₂ M₂ f₂)
    (hdecay : ∃ t₀ < 0, ∃ h₀ h₁ : ℝ, 0 ≤ h₀ ∧ h₀ < h₁ ∧ ∀ h : ℝ, h₀ < h → h < h₁ →
      decayAt β Δ f₁ t₀ h = decayAt β Δ f₂ t₀ h) :
    ∀ t h : ℝ, 0 < h → M₁ t h = M₂ t h := by
  obtain ⟨t₀, ht₀, h₀, h₁, h0, h01, hd⟩ := hdecay
  have hs : 0 < |t₀| := abs_pos.2 ht₀.ne
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hΔ0 : 0 < Δ := hβ.trans hΔ
  have K₁ := (H₁.mono (min_le_left ε₁ ε₂)).rescale hs
  have K₂ := (H₂.mono (min_le_right ε₁ ε₂)).rescale hs
  obtain ⟨u₀, u₁, hu, hint⟩ := log_interval h0 h01
  have e3 := (same_decay_same_state hβ hβ' hε (K₁.weak hΔ0 hΔ hε one_pos) (K₂.weak hΔ0 hΔ hε one_pos)
    ⟨u₀, u₁, hu, fun u hu0 hu1 => by
      obtain ⟨g1, g2⟩ := hint u hu0 hu1
      have g3 := hd (Real.exp u) g1 g2
      rw [← decay_rescale f₁ ht₀ (Real.exp_pos u), ← decay_rescale f₂ ht₀ (Real.exp_pos u), Real.log_exp,
        K₁.decay_eq hε, K₂.decay_eq hε] at g3
      exact_mod_cast g3⟩).2
  intro t h hh
  refine eq_at_all_temperatures (H₁.temperature h hh) (H₂.temperature h hh) (fun t ht => ?_) t
  have h2 := e3 (t / |t₀|) h (div_neg_of_neg_of_pos ht hs) hh
  rwa [mul_div_cancel₀ _ hs.ne'] at h2

/-- **Theorem. No decay, no magnetization.** If the metastable state does not decay at one temperature `t₀ < 0`
for the fields `h₀ < h < h₁`, then `M t h = 0` for all real `t` and all `h > 0`. -/
theorem no_decay_no_magnetization {β Δ ε : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hΔ : β < Δ) (hε : 0 < ε)
    {M : ℝ → ℝ → ℝ} {f : ℂ → ℂ} (H : IsScalingEquationOfState β Δ ε M f)
    (hdecay : ∃ t₀ < 0, ∃ h₀ h₁ : ℝ, 0 ≤ h₀ ∧ h₀ < h₁ ∧ ∀ h : ℝ, h₀ < h → h < h₁ → decayAt β Δ f t₀ h = 0) :
    ∀ t h : ℝ, 0 < h → M t h = 0 := by
  obtain ⟨t₀, ht₀, h₀, h₁, h0, h01, hd⟩ := hdecay
  have hs : 0 < |t₀| := abs_pos.2 ht₀.ne
  have hΔ0 : 0 < Δ := hβ.trans hΔ
  have K := H.rescale hs
  obtain ⟨u₀, u₁, hu, hint⟩ := log_interval h0 h01
  have e3 := magnetization_eq_zero hβ hβ' hε (K.weak hΔ0 hΔ hε one_pos) ⟨u₀, u₁, hu, fun u hu0 hu1 => by
      obtain ⟨g1, g2⟩ := hint u hu0 hu1
      have g3 := hd (Real.exp u) g1 g2
      rw [← decay_rescale f ht₀ (Real.exp_pos u), Real.log_exp, K.decay_eq hε] at g3
      exact_mod_cast g3⟩
  intro t h hh
  refine eq_at_all_temperatures (M₂ := fun _ _ => 0) (H.temperature h hh) (fun _ => analyticAt_const) (fun t ht => ?_) t
  have h2 := e3 (t / |t₀|) h (div_neg_of_neg_of_pos ht hs) hh
  rwa [mul_div_cancel₀ _ hs.ne'] at h2

end EquationOfState
