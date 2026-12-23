import CriticalDroplets.EquationOfState

/-!
# The decay at one temperature determines the critical exponents

Two equations of state, each with its own exponents `β`, `Δ` and its own scaling function, are
compared at the temperature `t = -1` below the transition. If their metastable states decay in the
same way for the fields of some interval, however short, then the exponents are equal and the
magnetizations agree at all temperatures below the transition.

The two scaling functions differ by a constant. At large field they have the expansions
`x^(β/Δ) (a + b x^(-1/Δ) + ...)`, where `a` is the critical isotherm and `b` the first derivative
with respect to temperature. A constant difference forces the two leading powers, then the two next
powers, to agree, and then the constant vanishes.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace EquationOfState

open MetastableDecay

/-! ### Two asymptotic expansions that differ by a constant -/

/-- `c e^{ρ u}` with `ρ > 0` has a finite limit only for `c = 0`, and then the limit is `0`. -/
lemma const_exp_limit {c ρ b : ℝ} (hρ : 0 < ρ)
    (h : Tendsto (fun u : ℝ => c * Real.exp (ρ * u)) atTop (𝓝 b)) : c = 0 ∧ b = 0 := by
  have h0 : Tendsto (fun u : ℝ => Real.exp (-ρ * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have h1 : Tendsto (fun _ : ℝ => c) atTop (𝓝 (b * 0)) := by
    refine (h.mul h0).congr fun u => ?_
    rw [mul_assoc, ← Real.exp_add]
    simp
  have hc : c = 0 := by
    rw [mul_zero] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  refine ⟨hc, ?_⟩
  have h2 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 b) := by
    refine h.congr fun u => ?_
    rw [hc, zero_mul]
  exact (tendsto_nhds_unique h2 tendsto_const_nhds)

lemma exp_neg_limit {ρ : ℝ} (hρ : ρ < 0) :
    Tendsto (fun u : ℝ => Real.exp (ρ * u)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hρ)

/-- The leading powers of two functions that differ by a constant: neither can exceed the other. -/
lemma not_leading_lt {g₁ g₂ : ℝ → ℝ} {κ₁ κ₂ a₁ a₂ c : ℝ} (hκ₁ : 0 < κ₁) (ha₁ : a₁ ≠ 0)
    (h₁ : Tendsto (fun u => Real.exp (-κ₁ * u) * g₁ u) atTop (𝓝 a₁))
    (h₂ : Tendsto (fun u => Real.exp (-κ₂ * u) * g₂ u) atTop (𝓝 a₂))
    (hc : ∀ u, g₁ u = g₂ u + c) : ¬ κ₂ < κ₁ := by
  intro hlt
  have h3 : Tendsto (fun u => Real.exp ((κ₂ - κ₁) * u) * (Real.exp (-κ₂ * u) * g₂ u)
      + c * Real.exp (-κ₁ * u)) atTop (𝓝 (0 * a₂ + c * 0)) :=
    ((exp_neg_limit (by linarith)).mul h₂).add ((exp_neg_limit (by linarith)).const_mul c)
  have h4 : Tendsto (fun u => Real.exp (-κ₁ * u) * g₁ u) atTop (𝓝 (0 * a₂ + c * 0)) := by
    refine h3.congr fun u => ?_
    rw [hc u, ← mul_assoc, ← Real.exp_add]
    ring_nf
  exact ha₁ (by simpa using tendsto_nhds_unique h₁ h4)

/-- The next powers: with the same leading term neither can be smaller than the other. -/
lemma not_next_lt {g₁ g₂ : ℝ → ℝ} {κ l₁ l₂ a b₁ b₂ c : ℝ} (hκ : κ < l₁) (hb₁ : b₁ ≠ 0)
    (h₁ : Tendsto (fun u => Real.exp (l₁ * u) * (Real.exp (-κ * u) * g₁ u - a)) atTop (𝓝 b₁))
    (h₂ : Tendsto (fun u => Real.exp (l₂ * u) * (Real.exp (-κ * u) * g₂ u - a)) atTop (𝓝 b₂))
    (hc : ∀ u, g₁ u = g₂ u + c) : ¬ l₁ < l₂ := by
  intro hlt
  have h3 : Tendsto (fun u => Real.exp ((l₁ - l₂) * u)
      * (Real.exp (l₂ * u) * (Real.exp (-κ * u) * g₂ u - a))) atTop (𝓝 (0 * b₂)) :=
    (exp_neg_limit (by linarith)).mul h₂
  have h4 : Tendsto (fun u => c * Real.exp ((l₁ - κ) * u)) atTop (𝓝 (b₁ - 0 * b₂)) := by
    refine (h₁.sub h3).congr fun u => ?_
    have e1 : Real.exp ((l₁ - l₂) * u) * Real.exp (l₂ * u) = Real.exp (l₁ * u) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (l₁ * u) * Real.exp (-κ * u) = Real.exp ((l₁ - κ) * u) := by
      rw [← Real.exp_add]; ring_nf
    rw [hc u, ← mul_assoc (Real.exp ((l₁ - l₂) * u)), e1, ← e2]
    ring
  have h5 := (const_exp_limit (by linarith) h4).2
  rw [zero_mul, sub_zero] at h5
  exact hb₁ h5

/-- **Two expansions that differ by a constant are the same expansion.** -/
lemma same_expansion {g₁ g₂ : ℝ → ℝ} {κ₁ κ₂ l₁ l₂ a₁ a₂ b₁ b₂ c : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hl₁ : κ₁ < l₁) (hl₂ : κ₂ < l₂)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (h₁ : Tendsto (fun u => Real.exp (-κ₁ * u) * g₁ u) atTop (𝓝 a₁))
    (h₂ : Tendsto (fun u => Real.exp (-κ₂ * u) * g₂ u) atTop (𝓝 a₂))
    (n₁ : Tendsto (fun u => Real.exp (l₁ * u) * (Real.exp (-κ₁ * u) * g₁ u - a₁)) atTop (𝓝 b₁))
    (n₂ : Tendsto (fun u => Real.exp (l₂ * u) * (Real.exp (-κ₂ * u) * g₂ u - a₂)) atTop (𝓝 b₂))
    (hc : ∀ u, g₁ u = g₂ u + c) : κ₁ = κ₂ ∧ l₁ = l₂ ∧ c = 0 := by
  have hc' : ∀ u, g₂ u = g₁ u + -c := fun u => by rw [hc u]; ring
  have hκ : κ₁ = κ₂ := le_antisymm (not_lt.1 (not_leading_lt hκ₁ ha₁ h₁ h₂ hc))
    (not_lt.1 (not_leading_lt hκ₂ ha₂ h₂ h₁ hc'))
  subst hκ
  have ha : a₁ = a₂ := by
    have h3 : Tendsto (fun u => Real.exp (-κ₁ * u) * g₂ u + c * Real.exp (-κ₁ * u)) atTop
        (𝓝 (a₂ + c * 0)) := h₂.add ((exp_neg_limit (by linarith)).const_mul c)
    have h4 : Tendsto (fun u => Real.exp (-κ₁ * u) * g₁ u) atTop (𝓝 (a₂ + c * 0)) := by
      refine h3.congr fun u => ?_
      rw [hc u]; ring
    simpa using tendsto_nhds_unique h₁ h4
  subst ha
  have hl : l₁ = l₂ := le_antisymm (not_lt.1 (not_next_lt hl₂ hb₂ n₂ n₁ hc'))
    (not_lt.1 (not_next_lt hl₁ hb₁ n₁ n₂ hc))
  subst hl
  refine ⟨rfl, rfl, ?_⟩
  have h5 : Tendsto (fun u => c * Real.exp ((l₁ - κ₁) * u)) atTop (𝓝 (b₁ - b₂)) := by
    refine (n₁.sub n₂).congr fun u => ?_
    have e2 : Real.exp (l₁ * u) * Real.exp (-κ₁ * u) = Real.exp ((l₁ - κ₁) * u) := by
      rw [← Real.exp_add]; ring_nf
    rw [hc u, ← e2]
    ring
  exact (const_exp_limit (by linarith) h5).1

/-! ### The expansion of an equation of state at large field -/

/-- At the one field `h₀` the scaling form turns the values of `f` on the real axis into values of
the magnetization near the critical temperature: `u → ∞` is `t → 0`. -/
lemma field_to_temperature {β Δ ε h₀ : ℝ} (hΔ : 0 < Δ) {M : ℝ → ℝ → ℝ} {f : ℂ → ℂ}
    (H : IsEquationOfState β Δ ε h₀ M f) :
    ∃ τ : ℝ → ℝ, (∀ u, 0 < τ u) ∧ Tendsto τ atTop (𝓝 0) ∧
      (∀ u, Real.exp (1 / Δ * u) * τ u = Real.exp (Real.log h₀ / Δ)) ∧
      ∀ u : ℝ, Real.exp (-(β / Δ) * u) * (f (u : ℂ)).re
        = Real.exp (-(β / Δ) * Real.log h₀) * M (-τ u) h₀ := by
  refine ⟨fun u => Real.exp ((Real.log h₀ - u) / Δ), fun u => Real.exp_pos _, ?_, fun u => ?_,
    fun u => ?_⟩
  · have h1 : Tendsto (fun u : ℝ => (Real.log h₀ - u) / Δ) atTop atBot := by
      have h2 : Tendsto (fun u : ℝ => Real.log h₀ + -u) atTop atBot :=
        tendsto_atBot_add_const_left atTop _ tendsto_neg_atTop_atBot
      simpa [sub_eq_add_neg] using h2.atBot_div_const hΔ
    exact Real.tendsto_exp_atBot.comp h1
  · rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  · have hs0 : 0 < Real.exp ((Real.log h₀ - u) / Δ) := Real.exp_pos _
    have hlog : Real.log (h₀ / Real.exp ((Real.log h₀ - u) / Δ) ^ Δ) = u := by
      rw [Real.log_div H.field_pos.ne' (Real.rpow_pos_of_pos hs0 _).ne', Real.log_rpow hs0,
        Real.log_exp]
      field_simp
      ring
    have h := H.scaling (-Real.exp ((Real.log h₀ - u) / Δ)) h₀ (neg_lt_zero.2 hs0) H.field_pos
    rw [neg_neg, hlog] at h
    show _ = _ * M (-Real.exp ((Real.log h₀ - u) / Δ)) h₀
    rw [h, Real.rpow_def_of_pos hs0, Real.log_exp, ← mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring

/-- The first two terms of the expansion at large field: the critical isotherm and the first
derivative with respect to temperature. -/
lemma large_field {β Δ ε h₀ : ℝ} (hΔ : 0 < Δ) {M : ℝ → ℝ → ℝ} {f : ℂ → ℂ}
    (H : IsEquationOfState β Δ ε h₀ M f) :
    Tendsto (fun u : ℝ => Real.exp (-(β / Δ) * u) * (f (u : ℂ)).re) atTop
      (𝓝 (Real.exp (-(β / Δ) * Real.log h₀) * M 0 h₀)) ∧
    Tendsto (fun u : ℝ => Real.exp (1 / Δ * u) * (Real.exp (-(β / Δ) * u) * (f (u : ℂ)).re
        - Real.exp (-(β / Δ) * Real.log h₀) * M 0 h₀)) atTop
      (𝓝 (-(Real.exp (-(β / Δ) * Real.log h₀) * Real.exp (Real.log h₀ / Δ)
        * deriv (fun t => M t h₀) 0))) := by
  obtain ⟨τ, hτ0, hτ, hτe, hτf⟩ := field_to_temperature hΔ H
  have hneg : Tendsto (fun u => -τ u) atTop (𝓝 0) := by simpa using hτ.neg
  have hneg' : Tendsto (fun u => -τ u) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg
      (Eventually.of_forall fun u => (neg_lt_zero.2 (hτ0 u)).ne)
  constructor
  · have h1 : Tendsto (fun u => M (-τ u) h₀) atTop (𝓝 (M 0 h₀)) :=
      H.smooth.continuousAt.tendsto.comp hneg
    exact (h1.const_mul _).congr fun u => (hτf u).symm
  · have h2 : Tendsto (fun u => slope (fun t => M t h₀) 0 (-τ u)) atTop
        (𝓝 (deriv (fun t => M t h₀) 0)) :=
      (hasDerivAt_iff_tendsto_slope.1 H.smooth.hasDerivAt).comp hneg'
    refine ((h2.const_mul (Real.exp (-(β / Δ) * Real.log h₀)
      * Real.exp (Real.log h₀ / Δ))).neg).congr fun u => ?_
    have hne : τ u ≠ 0 := (hτ0 u).ne'
    have e : τ u * ((M (-τ u) h₀ - M 0 h₀) / τ u) = M (-τ u) h₀ - M 0 h₀ := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hne]
    rw [hτf u, slope_def_field, ← hτe u, sub_zero, div_neg]
    calc -(Real.exp (-(β / Δ) * Real.log h₀) * (Real.exp (1 / Δ * u) * τ u)
          * -((M (-τ u) h₀ - M 0 h₀) / τ u))
        = Real.exp (-(β / Δ) * Real.log h₀) * Real.exp (1 / Δ * u)
          * (τ u * ((M (-τ u) h₀ - M 0 h₀) / τ u)) := by ring
      _ = _ := by rw [e]; ring

/-! ### The theorem -/

/-- **The decay of the metastable state at one temperature determines the critical exponents.**
Let two equations of state satisfy the assumptions `IsEquationOfState`, each with its own exponents
`0 < βᵢ < 1`, `Δᵢ > 0`, its own sector and its own scaling function. On the critical isotherm let the
magnetization and its first derivative with respect to temperature be different from zero. If at the
temperature `t = -1` the two metastable states decay in the same way for the fields `x = e^u`,
`u₀ < u < u₁`, then `β₁ = β₂`, `Δ₁ = Δ₂`, and the magnetizations agree for all `t < 0`, `h > 0`. -/
theorem decay_determines_exponents {β₁ β₂ Δ₁ Δ₂ ε₁ ε₂ h₁ h₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁' : β₁ < 1) (hβ₂ : 0 < β₂) (hβ₂' : β₂ < 1) (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {M₁ M₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℂ → ℂ}
    (H₁ : IsEquationOfState β₁ Δ₁ ε₁ h₁ M₁ f₁) (H₂ : IsEquationOfState β₂ Δ₂ ε₂ h₂ M₂ f₂)
    (hM₁ : M₁ 0 h₁ ≠ 0) (hM₂ : M₂ 0 h₂ ≠ 0)
    (hD₁ : deriv (fun t => M₁ t h₁) 0 ≠ 0) (hD₂ : deriv (fun t => M₂ t h₂) 0 ≠ 0)
    (hdecay : ∃ u0 u1 : ℝ, u0 < u1 ∧ ∀ u : ℝ, u0 < u → u < u1 →
      (f₁ ((u : ℂ) + π * I)).im = (f₂ ((u : ℂ) + π * I)).im) :
    β₁ = β₂ ∧ Δ₁ = Δ₂ ∧ ∀ t h : ℝ, t < 0 → 0 < h → M₁ t h = M₂ t h := by
  -- the difference of the two scaling functions is a constant
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have ha : π < π + min ε₁ ε₂ := by linarith
  have ha0 : 0 < π + min ε₁ ε₂ := Real.pi_pos.trans ha
  have hf₁ : DifferentiableOn ℂ f₁ (strip (π + min ε₁ ε₂)) := H₁.analytic.mono fun ζ hζ =>
    show |ζ.im| < π + ε₁ from lt_of_lt_of_le (show |ζ.im| < π + min ε₁ ε₂ from hζ)
      (by linarith [min_le_left ε₁ ε₂])
  have hf₂ : DifferentiableOn ℂ f₂ (strip (π + min ε₁ ε₂)) := H₂.analytic.mono fun ζ hζ =>
    show |ζ.im| < π + ε₂ from lt_of_lt_of_le (show |ζ.im| < π + min ε₁ ε₂ from hζ)
      (by linarith [min_le_right ε₁ ε₂])
  have hF : DifferentiableOn ℂ (fun ζ => f₁ ζ - f₂ ζ) (strip (π + min ε₁ ε₂)) := hf₁.sub hf₂
  have hFr : ∀ u : ℝ, ((fun ζ => f₁ ζ - f₂ ζ) (u : ℂ)).im = 0 := fun u => by
    simp only [Complex.sub_im, H₁.real, H₂.real, sub_zero]
  have hrefl := reflection ha0 hF hFr
  obtain ⟨u0, u1, hu, hd⟩ := hdecay
  have hmono : ∀ u : ℝ, u0 < u → u < u1 →
      (fun ζ => f₁ ζ - f₂ ζ) ((u : ℂ) + π * I) = (fun ζ => f₁ ζ - f₂ ζ) ((u : ℂ) - π * I) := by
    intro u hu0 hu1
    have hmem : (u : ℂ) + π * I ∈ strip (π + min ε₁ ε₂) := by
      have him : ((u : ℂ) + π * I).im = π := by simp
      show |((u : ℂ) + π * I).im| < _
      rw [him, abs_of_pos Real.pi_pos]
      exact ha
    have hc : conj ((u : ℂ) + π * I) = (u : ℂ) - π * I := by
      simp [sub_eq_add_neg]
    have him0 : ((fun ζ => f₁ ζ - f₂ ζ) ((u : ℂ) + π * I)).im = 0 := by
      simp only [Complex.sub_im, hd u hu0 hu1, sub_self]
    have h := hrefl _ hmem
    rw [hc, Complex.conj_eq_iff_im.2 him0] at h
    exact h.symm
  have hbd : ∃ K u₀ : ℝ, ∀ ζ : ℂ, ζ.re ≤ u₀ → |ζ.im| ≤ π → ‖(fun ζ => f₁ ζ - f₂ ζ) ζ‖ ≤ K := by
    obtain ⟨K₁, v₁, k₁⟩ := H₁.bounded
    obtain ⟨K₂, v₂, k₂⟩ := H₂.bounded
    exact ⟨K₁ + K₂, min v₁ v₂, fun ζ hζ hζ' => (norm_sub_le _ _).trans
      (add_le_add (k₁ ζ (hζ.trans (min_le_left _ _)) hζ')
        (k₂ ζ (hζ.trans (min_le_right _ _)) hζ'))⟩
  have hsub : ∀ δ > 0, ∃ u₁ : ℝ, ∀ ζ : ℂ, u₁ ≤ ζ.re → |ζ.im| ≤ π →
      ‖(fun ζ => f₁ ζ - f₂ ζ) ζ‖ ≤ δ * Real.exp ζ.re := by
    intro δ hδ
    obtain ⟨v₁, k₁⟩ := H₁.sublinear (δ / 2) (by positivity)
    obtain ⟨v₂, k₂⟩ := H₂.sublinear (δ / 2) (by positivity)
    refine ⟨max v₁ v₂, fun ζ hζ hζ' => ?_⟩
    calc ‖f₁ ζ - f₂ ζ‖ ≤ ‖f₁ ζ‖ + ‖f₂ ζ‖ := norm_sub_le _ _
      _ ≤ δ / 2 * Real.exp ζ.re + δ / 2 * Real.exp ζ.re :=
          add_le_add (k₁ ζ ((le_max_left _ _).trans hζ) hζ')
            (k₂ ζ ((le_max_right _ _).trans hζ) hζ')
      _ = δ * Real.exp ζ.re := by ring
  obtain ⟨c, hc⟩ := const_of_no_decay ha hF ⟨u0, u1, hu, hmono⟩ hbd hsub
  have hmem : ∀ u : ℝ, (u : ℂ) ∈ strip (π + min ε₁ ε₂) := by
    intro u
    show |((u : ℝ) : ℂ).im| < _
    rw [Complex.ofReal_im, abs_zero]
    exact ha0
  have hcr : ∀ u : ℝ, (f₁ (u : ℂ)).re = (f₂ (u : ℂ)).re + c.re := by
    intro u
    have h := congrArg Complex.re (hc _ (hmem u))
    simp only [Complex.sub_re] at h
    linarith
  -- compare the two expansions at large field
  obtain ⟨l₁, n₁⟩ := large_field hΔ₁ H₁
  obtain ⟨l₂, n₂⟩ := large_field hΔ₂ H₂
  have hexp : ∀ x : ℝ, Real.exp x ≠ 0 := fun x => (Real.exp_pos x).ne'
  obtain ⟨e1, e2, e3⟩ := same_expansion (div_pos hβ₁ hΔ₁) (div_pos hβ₂ hΔ₂)
    ((div_lt_div_iff_of_pos_right hΔ₁).2 hβ₁') ((div_lt_div_iff_of_pos_right hΔ₂).2 hβ₂')
    (mul_ne_zero (hexp _) hM₁) (mul_ne_zero (hexp _) hM₂)
    (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (hexp _) (hexp _)) hD₁))
    (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (hexp _) (hexp _)) hD₂)) l₁ l₂ n₁ n₂ hcr
  have hΔ : Δ₁ = Δ₂ := by
    rw [one_div, one_div] at e2
    exact inv_injective e2
  have hβ : β₁ = β₂ := by
    rw [hΔ] at e1
    exact (div_left_inj₀ hΔ₂.ne').1 e1
  refine ⟨hβ, hΔ, fun t h ht hh => ?_⟩
  rw [H₁.scaling t h ht hh, H₂.scaling t h ht hh, hβ, hΔ, hcr, e3, add_zero]

end EquationOfState
