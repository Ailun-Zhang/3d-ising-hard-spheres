import CriticalDroplets.MetastableDecay
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# No metastable decay, no spontaneous magnetization

Scaling equation of state below the transition, `t < 0`, `h > 0`:

  `M t h = (-t)^β f(ζ)`,   `ζ = log x`,   `x = h / (-t)^Δ`.

The sector `|arg x| < π + ε` is the strip `|Im ζ| < π + ε`. The metastable branch (field reversed,
`x → e^{iπ} x`) is the line `Im ζ = π`, and `Im f(u + iπ)` is the decay of the metastable state at
the field `x = e^u`. Assumed is analyticity slightly beyond this line, for some `ε > 0`.

* `magnetization_eq_zero`: if the metastable state does not decay on an interval of fields, `M = 0`.
* `same_decay_same_state`: two equations of state with the same decay on an interval of fields are
  identical.
* `wide_sector_needed`: with `ε = 0` the first statement is false.

`const_of_sublinear` and `const_of_no_decay` are proved here under weaker assumptions on the growth
than in `MetastableDecay.lean`; the other lemmas are taken from that file.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace EquationOfState

open MetastableDecay

/-- A function holomorphic on the punctured plane, bounded near the origin and `o(|z|)` at infinity,
is constant (removable singularity and Liouville). -/
lemma const_of_sublinear {g : ℂ → ℂ} (hd : ∀ z, z ≠ 0 → DifferentiableAt ℂ g z)
    {M r₀ : ℝ} (hr₀ : 0 < r₀) (hM : ∀ z, z ≠ 0 → ‖z‖ < r₀ → ‖g z‖ ≤ M)
    (hC : ∀ δ > 0, ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → ‖g z‖ ≤ δ * ‖z‖) :
    ∃ c, ∀ z, z ≠ 0 → g z = c := by
  obtain ⟨gt, hgt⟩ : ∃ gt : ℂ → ℂ, gt = Function.update g 0 (limUnder (𝓝[≠] (0:ℂ)) g) := ⟨_, rfl⟩
  have hball : DifferentiableOn ℂ gt (Metric.ball 0 r₀) := by
    rw [hgt]
    refine Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds _ hr₀) ?_ ?_
    · intro z hz
      exact (hd z (by simpa using hz.2)).differentiableWithinAt
    · refine ⟨M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hM z (by simpa using hz.2) (mem_ball_zero_iff.1 hz.1)
  have hgt_ne : ∀ z, z ≠ 0 → gt z = g z := fun z hz => by
    rw [hgt]; exact Function.update_of_ne hz _ _
  have hent : Differentiable ℂ gt := by
    intro z
    by_cases hz : z = 0
    · subst hz
      exact hball.differentiableAt (Metric.ball_mem_nhds _ hr₀)
    · refine (hd z hz).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact hgt_ne w hw
  have hds : Differentiable ℂ (dslope gt 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).2 hent.differentiableOn
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
  have hlim : Tendsto (dslope gt 0) (cocompact ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨R, hR⟩ := hC (δ / 2) (by positivity)
    filter_upwards [hnorm.eventually (eventually_ge_atTop R),
      hnorm.eventually (eventually_gt_atTop (2 * ‖gt 0‖ / δ)),
      hnorm.eventually (eventually_gt_atTop 0)] with z hz1 hz2 hz3
    have hz0 : z ≠ 0 := norm_pos_iff.1 hz3
    rw [dist_zero_right, dslope_of_ne _ hz0, slope_def_field, hgt_ne z hz0, sub_zero, norm_div,
      div_lt_iff₀ hz3]
    have h1 := hR z hz1
    have h2 : 2 * ‖gt 0‖ < ‖z‖ * δ := (div_lt_iff₀ hδ).1 hz2
    calc ‖g z - gt 0‖ ≤ ‖g z‖ + ‖gt 0‖ := norm_sub_le _ _
      _ < δ * ‖z‖ := by linarith
  have hzero : ∀ z, dslope gt 0 z = 0 := fun z => hds.apply_eq_of_tendsto_cocompact z hlim
  refine ⟨gt 0, fun z hz => ?_⟩
  have h := hzero z
  rw [dslope_of_ne _ hz, slope_def_field, sub_zero, div_eq_zero_iff] at h
  rcases h with h | h
  · rw [← hgt_ne z hz]
    exact sub_eq_zero.1 h
  · exact absurd h hz

/-- If the decay vanishes on an interval of fields (`h1`), `F` is bounded near `x = 0` (`h2`) and
grows more slowly than `x` (`h3`), then `F` is constant on the strip `|Im ζ| < a`, for every
`a > π`. -/
theorem const_of_no_decay {a : ℝ} (ha : π < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip a))
    (h1 : ∃ u0 u1 : ℝ, u0 < u1 ∧
      ∀ u : ℝ, u0 < u → u < u1 → F ((u : ℂ) + π * I) = F ((u : ℂ) - π * I))
    (h2 : ∃ K u₀ : ℝ, ∀ z : ℂ, z.re ≤ u₀ → |z.im| ≤ π → ‖F z‖ ≤ K)
    (h3 : ∀ δ > 0, ∃ u₁ : ℝ, ∀ z : ℂ, u₁ ≤ z.re → |z.im| ≤ π → ‖F z‖ ≤ δ * Real.exp z.re) :
    ∃ c : ℂ, ∀ z ∈ strip a, F z = c := by
  obtain ⟨u0, u1, hu, h1⟩ := h1
  obtain ⟨K, u₀, h2⟩ := h2
  have hG := no_monodromy ha hF hu h1
  obtain ⟨c, hc⟩ := const_of_sublinear (g := fun w => F (Complex.log w)) (M := K)
    (fun z hz => differentiableAt_comp_log ha hF hG hz) (Real.exp_pos u₀)
    (fun z hz hz1 => h2 _ (by
        rw [Complex.log_re]
        exact ((Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)).2 hz1).le)
      (by rw [Complex.log_im]; exact Complex.abs_arg_le_pi z))
    (fun δ hδ => by
      obtain ⟨u₁, h⟩ := h3 δ hδ
      refine ⟨Real.exp u₁, fun z hz => ?_⟩
      have hzpos : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz
      have h' := h (Complex.log z) (by
        rw [Complex.log_re]
        exact (Real.le_log_iff_exp_le hzpos).2 hz)
        (by rw [Complex.log_im]; exact Complex.abs_arg_le_pi z)
      rwa [Complex.log_re, Real.exp_log hzpos] at h')
  refine ⟨c, ?_⟩
  have hreal : ∀ u : ℝ, F (u : ℂ) = c := by
    intro u
    have h : F (Complex.log (Complex.exp u)) = c := hc (Complex.exp u) (Complex.exp_ne_zero _)
    rwa [Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])] at h
  have h := eq_zero_of_real_interval (b := a) (Real.pi_pos.trans ha) (G := fun z => F z - c)
    (hF.sub_const c) (u0 := 0) (u1 := 1) one_pos (fun u _ _ => by simp [hreal u])
  exact fun z hz => sub_eq_zero.1 (h z hz)

/-- Schwarz reflection on the strip: a function that is holomorphic on `|Im ζ| < a` and real on
the real axis satisfies `f (conj ζ) = conj (f ζ)`. -/
lemma reflection {a : ℝ} (ha : 0 < a) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (strip a))
    (hreal : ∀ u : ℝ, (f (u : ℂ)).im = 0) : ∀ z ∈ strip a, f (conj z) = conj (f z) := by
  have hmem : ∀ z ∈ strip a, conj z ∈ strip a := by
    intro z hz
    simpa [strip] using hz
  have hd : DifferentiableOn ℂ (fun z => conj (f (conj z))) (strip a) := by
    intro z hz
    have h : DifferentiableAt ℂ f (conj z) :=
      hf.differentiableAt ((isOpen_strip a).mem_nhds (hmem z hz))
    have h' := h.hasDerivAt.conj_conj
    simp only [Complex.conj_conj] at h'
    exact h'.differentiableAt.differentiableWithinAt
  have h0 := eq_zero_of_real_interval ha (hd.sub hf) (u0 := 0) (u1 := 1) one_pos
    (fun u _ _ => by
      simp only [Pi.sub_apply, Complex.conj_ofReal]
      rw [Complex.conj_eq_iff_im.2 (hreal u), sub_self])
  intro z hz
  have h : conj (f (conj z)) = f z := sub_eq_zero.1 (h0 z hz)
  rw [← h, Complex.conj_conj]

/-! ### The equation of state -/

/-- **The assumptions on an equation of state** with exponents `β`, `Δ`, magnetization `M t h` and
scaling function `f`, as a function of `ζ = log x`. -/
structure IsEquationOfState (β Δ ε h₀ : ℝ) (M : ℝ → ℝ → ℝ) (f : ℂ → ℂ) : Prop where
  /-- `f` is analytic in the sector `|arg x| < π + ε` -/
  analytic : DifferentiableOn ℂ f {ζ : ℂ | |ζ.im| < π + ε}
  /-- `f` is real for real `x > 0` -/
  real : ∀ u : ℝ, (f (u : ℂ)).im = 0
  /-- scaling form below the transition -/
  scaling : ∀ t h : ℝ, t < 0 → 0 < h →
    M t h = (-t) ^ β * (f ((Real.log (h / (-t) ^ Δ) : ℝ) : ℂ)).re
  /-- `f` is bounded for `x → 0`, uniformly in `|arg x| ≤ π` -/
  bounded : ∃ K u₀ : ℝ, ∀ ζ : ℂ, ζ.re ≤ u₀ → |ζ.im| ≤ π → ‖f ζ‖ ≤ K
  /-- `f / x → 0` for `|x| → ∞`, uniformly in `|arg x| ≤ π` -/
  sublinear : ∀ δ > 0, ∃ u₁ : ℝ, ∀ ζ : ℂ, u₁ ≤ ζ.re → |ζ.im| ≤ π → ‖f ζ‖ ≤ δ * Real.exp ζ.re
  /-- at the one field `h₀ > 0` the magnetization is differentiable in `t` at `t = 0` -/
  field_pos : 0 < h₀
  smooth : DifferentiableAt ℝ (fun t => M t h₀) 0

/-- The scaling function vanishes if the metastable state does not decay on an interval of fields. -/
theorem scaling_function_eq_zero {β Δ ε h₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    {M : ℝ → ℝ → ℝ} {f : ℂ → ℂ} (H : IsEquationOfState β Δ ε h₀ M f)
    (hdecay : ∃ u0 u1 : ℝ, u0 < u1 ∧
      ∀ u : ℝ, u0 < u → u < u1 → (f ((u : ℂ) + π * I)).im = 0) :
    ∀ ζ : ℂ, |ζ.im| < π + ε → f ζ = 0 := by
  have ha : π < π + ε := by linarith
  have ha0 : 0 < π + ε := Real.pi_pos.trans ha
  have hf : DifferentiableOn ℂ f (strip (π + ε)) := H.analytic
  have hrefl := reflection ha0 hf H.real
  obtain ⟨u0, u1, hu, h4⟩ := hdecay
  have h1 : ∀ u : ℝ, u0 < u → u < u1 → f ((u : ℂ) + π * I) = f ((u : ℂ) - π * I) := by
    intro u hu0 hu1
    have hmem : (u : ℂ) + π * I ∈ strip (π + ε) := by
      have him : ((u : ℂ) + π * I).im = π := by simp
      show |((u : ℂ) + π * I).im| < _
      rw [him, abs_of_pos Real.pi_pos]
      exact ha
    have hc : conj ((u : ℂ) + π * I) = (u : ℂ) - π * I := by
      simp [sub_eq_add_neg]
    have h := hrefl _ hmem
    rw [hc, Complex.conj_eq_iff_im.2 (h4 u hu0 hu1)] at h
    exact h.symm
  obtain ⟨c, hc⟩ := const_of_no_decay ha hf ⟨u0, u1, hu, h1⟩ H.bounded H.sublinear
  have hmem : ∀ u : ℝ, (u : ℂ) ∈ strip (π + ε) := by
    intro u
    show |((u : ℝ) : ℂ).im| < _
    rw [Complex.ofReal_im, abs_zero]
    exact ha0
  -- `M t h = Re c (-t)^β` is differentiable at `t = 0` only if `Re c = 0`
  have hB : c.re = 0 := by
    refine amplitude_eq_zero hβ0 hβ1 one_pos H.smooth (fun t ht => ?_)
    show M t h₀ = _
    rw [H.scaling t h₀ ht.2 H.field_pos, hc _ (hmem _), mul_comm]
  have hI : c.im = 0 := by
    rw [← hc _ (hmem 0)]
    exact H.real 0
  have hc0 : c = 0 := Complex.ext hB hI
  intro ζ hζ
  rw [hc ζ hζ, hc0]

/-- **No metastable decay, no spontaneous magnetization.** Let `0 < β < 1` and let the scaling
function be analytic in a sector `|arg x| < π + ε` with some `ε > 0`. If the metastable state does
not decay on an interval of fields, `Im f(u + iπ) = 0` for `u0 < u < u1`, then `M t h = 0` for all
`t < 0`, `h > 0`. The exponent `Δ` is arbitrary. -/
theorem magnetization_eq_zero {β Δ ε h₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    {M : ℝ → ℝ → ℝ} {f : ℂ → ℂ} (H : IsEquationOfState β Δ ε h₀ M f)
    (hdecay : ∃ u0 u1 : ℝ, u0 < u1 ∧
      ∀ u : ℝ, u0 < u → u < u1 → (f ((u : ℂ) + π * I)).im = 0) :
    ∀ t h : ℝ, t < 0 → 0 < h → M t h = 0 := by
  intro t h ht hh
  have h0 := scaling_function_eq_zero hβ0 hβ1 hε H hdecay ((Real.log (h / (-t) ^ Δ) : ℝ) : ℂ) (by
    rw [Complex.ofReal_im, abs_zero]
    linarith [Real.pi_pos])
  rw [H.scaling t h ht hh, h0, Complex.zero_re, mul_zero]

/-- The assumptions are linear: the difference of two equations of state satisfies them. -/
lemma IsEquationOfState.sub {β Δ ε h₀ : ℝ} {M₁ M₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℂ → ℂ}
    (H₁ : IsEquationOfState β Δ ε h₀ M₁ f₁) (H₂ : IsEquationOfState β Δ ε h₀ M₂ f₂) :
    IsEquationOfState β Δ ε h₀ (fun t h => M₁ t h - M₂ t h) (fun ζ => f₁ ζ - f₂ ζ) where
  analytic := H₁.analytic.sub H₂.analytic
  real u := by rw [Complex.sub_im, H₁.real, H₂.real, sub_zero]
  scaling t h ht hh := by
    rw [H₁.scaling t h ht hh, H₂.scaling t h ht hh, Complex.sub_re]
    ring
  bounded := by
    obtain ⟨K₁, u₁, h₁⟩ := H₁.bounded
    obtain ⟨K₂, u₂, h₂⟩ := H₂.bounded
    refine ⟨K₁ + K₂, min u₁ u₂, fun ζ hζ hζ' => ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add (h₁ ζ (hζ.trans (min_le_left _ _)) hζ')
      (h₂ ζ (hζ.trans (min_le_right _ _)) hζ'))
  sublinear δ hδ := by
    obtain ⟨u₁, h₁⟩ := H₁.sublinear (δ / 2) (by positivity)
    obtain ⟨u₂, h₂⟩ := H₂.sublinear (δ / 2) (by positivity)
    refine ⟨max u₁ u₂, fun ζ hζ hζ' => ?_⟩
    calc ‖f₁ ζ - f₂ ζ‖ ≤ ‖f₁ ζ‖ + ‖f₂ ζ‖ := norm_sub_le _ _
      _ ≤ δ / 2 * Real.exp ζ.re + δ / 2 * Real.exp ζ.re :=
          add_le_add (h₁ ζ ((le_max_left _ _).trans hζ) hζ')
            (h₂ ζ ((le_max_right _ _).trans hζ) hζ')
      _ = δ * Real.exp ζ.re := by ring
  field_pos := H₁.field_pos
  smooth := H₁.smooth.sub H₂.smooth

/-- **The decay determines the equation of state.** Two equations of state with the same exponents
whose metastable states decay in the same way on some interval of fields are identical: the scaling
functions agree in the whole sector, and `M₁ t h = M₂ t h` for all `t < 0`, `h > 0`. No free
constant remains. -/
theorem same_decay_same_state {β Δ ε h₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    {M₁ M₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℂ → ℂ}
    (H₁ : IsEquationOfState β Δ ε h₀ M₁ f₁) (H₂ : IsEquationOfState β Δ ε h₀ M₂ f₂)
    (hdecay : ∃ u0 u1 : ℝ, u0 < u1 ∧ ∀ u : ℝ, u0 < u → u < u1 →
      (f₁ ((u : ℂ) + π * I)).im = (f₂ ((u : ℂ) + π * I)).im) :
    (∀ ζ : ℂ, |ζ.im| < π + ε → f₁ ζ = f₂ ζ) ∧
      ∀ t h : ℝ, t < 0 → 0 < h → M₁ t h = M₂ t h := by
  obtain ⟨u0, u1, hu, hd⟩ := hdecay
  have hd' : ∃ u0 u1 : ℝ, u0 < u1 ∧ ∀ u : ℝ, u0 < u → u < u1 →
      (f₁ ((u : ℂ) + π * I) - f₂ ((u : ℂ) + π * I)).im = 0 :=
    ⟨u0, u1, hu, fun u h0 h1 => by rw [Complex.sub_im, hd u h0 h1, sub_self]⟩
  exact ⟨fun ζ hζ => sub_eq_zero.1 (scaling_function_eq_zero hβ0 hβ1 hε (H₁.sub H₂) hd' ζ hζ),
    fun t h ht hh => sub_eq_zero.1 (magnetization_eq_zero hβ0 hβ1 hε (H₁.sub H₂) hd' t h ht hh)⟩

/-- Growth with a power `κ < 1` of `x` (in the scaling theory `κ = 1/δ`) is slower than linear, so
the assumption `sublinear` covers the one of `EquationOfState.lean`. -/
lemma sublinear_of_power {f : ℂ → ℂ} {C κ : ℝ} (hκ : κ < 1)
    (h : ∀ ζ : ℂ, 0 ≤ ζ.re → |ζ.im| ≤ π → ‖f ζ‖ ≤ C * Real.exp (κ * ζ.re)) :
    ∀ δ > 0, ∃ u₁ : ℝ, ∀ ζ : ℂ, u₁ ≤ ζ.re → |ζ.im| ≤ π → ‖f ζ‖ ≤ δ * Real.exp ζ.re := by
  intro δ hδ
  have h1 : Tendsto (fun u : ℝ => |C| * Real.exp ((κ - 1) * u)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun u : ℝ => (κ - 1) * u) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul |C|
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hδ))
  refine ⟨max u₁ 0, fun ζ hζ hζ' => ?_⟩
  have h3 := hu₁ ζ.re ((le_max_left _ _).trans hζ)
  have h4 : Real.exp (κ * ζ.re) = Real.exp ((κ - 1) * ζ.re) * Real.exp ζ.re := by
    rw [← Real.exp_add]; ring_nf
  calc ‖f ζ‖ ≤ C * Real.exp (κ * ζ.re) := h ζ ((le_max_right _ _).trans hζ) hζ'
    _ ≤ |C| * Real.exp (κ * ζ.re) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ = |C| * Real.exp ((κ - 1) * ζ.re) * Real.exp ζ.re := by rw [h4]; ring
    _ ≤ δ * Real.exp ζ.re := mul_le_mul_of_nonneg_right h3.le (Real.exp_pos _).le

/-! ### Check: the sector must be wider than `π` -/

/-- **`ε > 0` cannot be dropped.** `M t h = (|t|^(3/2) + h)^(1/2)`, that is `f = (1 + x)^(1/2)`,
`β = 3/4`, `Δ = 3/2`, satisfies all assumptions with `ε = 0`. Its metastable state does not decay for
`0 < |x| < 1`, up to the spinodal `x = -1`, where `f` is still continuous on the line `arg x = π`,
and `M` vanishes nowhere. -/
theorem wide_sector_needed : ∃ (M : ℝ → ℝ → ℝ) (f : ℂ → ℂ),
    IsEquationOfState (3 / 4) (3 / 2) 0 1 M f ∧
    (∀ u : ℝ, u < 0 → (f ((u : ℂ) + π * I)).im = 0 ∧ ContinuousAt f ((u : ℂ) + π * I)) ∧
    ∀ t h : ℝ, t < 0 → 0 < h → M t h ≠ 0 := by
  have hexp : ∀ ζ : ℂ, ‖(1 + Complex.exp ζ) ^ ((1 / 2 : ℝ) : ℂ)‖ = ‖1 + Complex.exp ζ‖ ^ (1 / 2 : ℝ) :=
    fun ζ => Complex.norm_cpow_real _ _
  have hle : ∀ ζ : ℂ, ‖1 + Complex.exp ζ‖ ≤ 1 + Real.exp ζ.re := fun ζ => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp]
  have hline : ∀ u : ℝ, Complex.exp ((u : ℂ) + π * I) = ((-Real.exp u : ℝ) : ℂ) := fun u => by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    push_cast
    ring
  have hslit : ∀ ζ : ℂ, |ζ.im| < π → 1 + Complex.exp ζ ∈ slitPlane := by
    intro ζ hζ
    rw [Complex.mem_slitPlane_iff]
    by_cases h : Real.sin ζ.im = 0
    · left
      have h0 : ζ.im = 0 := by
        obtain ⟨h1, h2⟩ := abs_lt.1 hζ
        exact (Real.sin_eq_zero_iff_of_lt_of_lt h1 h2).1 h
      rw [Complex.add_re, Complex.one_re, Complex.exp_re, h0, Real.cos_zero, mul_one]
      positivity
    · right
      rw [Complex.add_im, Complex.one_im, zero_add, Complex.exp_im]
      exact mul_ne_zero (Real.exp_pos _).ne' h
  refine ⟨fun t h => (|t| ^ (3 / 2 : ℝ) + h) ^ (1 / 2 : ℝ),
    fun ζ => (1 + Complex.exp ζ) ^ ((1 / 2 : ℝ) : ℂ), ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, one_pos, ?_⟩
    · intro ζ hζ
      have hζ' : |ζ.im| < π := by simpa using hζ
      refine DifferentiableAt.differentiableWithinAt ?_
      exact DifferentiableAt.cpow_const (by fun_prop) (hslit ζ hζ')
    · intro u
      have h1 : (1 : ℂ) + Complex.exp (u : ℂ) = ((1 + Real.exp u : ℝ) : ℂ) := by push_cast; ring
      show ((1 + Complex.exp (u : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)).im = 0
      rw [h1, ← Complex.ofReal_cpow (by positivity), Complex.ofReal_im]
    · intro t h ht hh
      have ht' : 0 < -t := neg_pos.2 ht
      have hp : 0 < (-t) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ht' _
      show (|t| ^ (3 / 2 : ℝ) + h) ^ (1 / 2 : ℝ) = _
      have h1 : (1 : ℂ) + Complex.exp ((Real.log (h / (-t) ^ (3 / 2 : ℝ)) : ℝ) : ℂ)
          = ((1 + h / (-t) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log (div_pos hh hp)]
        push_cast
        ring
      have h2 : (-t) ^ (3 / 4 : ℝ) = ((-t) ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul ht'.le]
        norm_num
      have h3 : (0 : ℝ) ≤ 1 + h / (-t) ^ (3 / 2 : ℝ) := by positivity
      show _ = (-t) ^ (3 / 4 : ℝ) *
        ((1 + Complex.exp ((Real.log (h / (-t) ^ (3 / 2 : ℝ)) : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)).re
      rw [h1, ← Complex.ofReal_cpow h3, Complex.ofReal_re, h2, ← Real.mul_rpow hp.le h3,
        abs_of_neg ht]
      congr 1
      field_simp
    · refine ⟨2 ^ (1 / 2 : ℝ), 0, fun ζ hζ _ => ?_⟩
      show ‖(1 + Complex.exp ζ) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤ _
      rw [hexp]
      refine Real.rpow_le_rpow (norm_nonneg _) ((hle ζ).trans ?_) (by norm_num)
      have := Real.exp_le_one_iff.2 hζ
      linarith
    · refine sublinear_of_power (C := 2 ^ (1 / 2 : ℝ)) (κ := 1 / 2) (by norm_num) fun ζ hζ _ => ?_
      show ‖(1 + Complex.exp ζ) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤ _
      have h1 : Real.exp (1 / 2 * ζ.re) = Real.exp ζ.re ^ (1 / 2 : ℝ) := by
        rw [← Real.exp_mul]; ring_nf
      rw [hexp, h1, ← Real.mul_rpow (by norm_num) (Real.exp_pos _).le]
      refine Real.rpow_le_rpow (norm_nonneg _) ((hle ζ).trans ?_) (by norm_num)
      have := Real.one_le_exp hζ
      linarith
    · have h1 : HasDerivAt (fun t : ℝ => |t| ^ (3 / 2 : ℝ)) (3 / 2 * |(0 : ℝ)| ^ (3 / 2 - 2 : ℝ) * 0) 0 :=
        hasDerivAt_abs_rpow 0 (by norm_num)
      have h2 : DifferentiableAt ℝ (fun t : ℝ => |t| ^ (3 / 2 : ℝ) + 1) 0 :=
        h1.differentiableAt.add_const 1
      refine h2.rpow_const (Or.inl ?_)
      norm_num
  · intro u hu
    have hu1 : Real.exp u < 1 := Real.exp_lt_one_iff.2 hu
    have h1 : (1 : ℂ) + Complex.exp ((u : ℂ) + π * I) = ((1 - Real.exp u : ℝ) : ℂ) := by
      rw [hline]; push_cast; ring
    constructor
    · show ((1 + Complex.exp ((u : ℂ) + π * I)) ^ ((1 / 2 : ℝ) : ℂ)).im = 0
      rw [h1, ← Complex.ofReal_cpow (by linarith), Complex.ofReal_im]
    · refine DifferentiableAt.continuousAt (𝕜 := ℂ) (DifferentiableAt.cpow_const (by fun_prop) ?_)
      rw [h1, Complex.ofReal_mem_slitPlane]
      linarith
  · intro t h _ hh
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'

end EquationOfState
