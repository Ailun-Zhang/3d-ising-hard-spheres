import CriticalDroplets.FalseVacuum
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Consequences of Theorems 2 and 3: the variable `b`, the critical coupling, weak and strong coupling, the fastest decay

The theorems of this file hold for every function `Φ` (or `E₀`) and every real number `lam₀` with the properties that Theorem 3 (b) (or Theorem 2 (a)) states: analytic in the plane without `(-∞, lam₀]`, and without
analytic continuation from the right to `lam₀`. The premises are therefore the conclusions of `OscillatorTheorem.lean` and `WeakCouplingTheorem.lean`.

* `singular_comp`: a change of the variable keeps a singular point;
* `one_dim_in_b`: **one dimension.** As a function of `b` the energy of the metastable state is analytic for `|arg b| < 5π/4` at every `|b|`; in the directions `arg b = ± 5π/4` it is analytic for `|b| > (3 |lam₀|)^(-5/4)` and singular at this point;
* `critical_coupling`: **two dimensions.** With imaginary coupling the energy density continues analytically up to one coupling, at which `λ(b) = lam₀`, and it is singular there;
* `dual`, `exists_weak_description`: Eq. (4.22). Two couplings with the same `ℓ` give the same rate of decay in units of the coupling, and every false vacuum has a description with `|b| ≤ 2π/9`;
* `im_energyW_false`, `hasDerivAt_rate`, `rate_stationary`: the rate in units of the coupling, Eq. (5.1), is stationary at `|b| = 2π/9`, Eq. (5.3).
-/

set_option linter.style.longLine false

open Filter Topology Set Metric
open FreeEnergy (cutPlane isOpen_cutPlane)

namespace FalseVacuum

/-! ### A change of the variable keeps a singular point -/

section Compose

/-- **A change of the variable keeps a singular point.** Let `Φ` have no analytic continuation from the right to the real point `lam₀`, and let `φ` be analytic at `a` with `φ a = lam₀` and `φ' a ≠ 0`. Then
`A * (Φ ∘ φ) + B`, with `A`, `B` analytic at `a` and `A a ≠ 0`, does not agree with a function that is analytic at `a` on a set `P` on which `φ` takes all real values slightly above `lam₀`. -/
theorem singular_comp {Φ φ A B G : ℂ → ℂ} {lam₀ : ℝ} {a : ℂ} {P : Set ℂ}
    (hs : ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G lam₀ ∧ ∀ᶠ x : ℝ in 𝓝[>] lam₀, G x = Φ x)
    (hφ : AnalyticAt ℂ φ a) (hφa : φ a = lam₀) (hφ' : deriv φ a ≠ 0)
    (hP : ∀ U ∈ 𝓝 a, ∀ᶠ x : ℝ in 𝓝[>] lam₀, ∃ w ∈ U, w ∈ P ∧ φ w = x)
    (hA : AnalyticAt ℂ A a) (hA0 : A a ≠ 0) (hB : AnalyticAt ℂ B a) (hG : AnalyticAt ℂ G a)
    (h : ∀ᶠ w in 𝓝 a, w ∈ P → G w = A w * Φ (φ w) + B w) : False := by
  obtain ⟨ψ, h1, h2⟩ : ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ lam₀ ∧ ∀ᶠ w in 𝓝 a, ψ (φ w) = w := by
    refine ⟨hφ.hasStrictDerivAt.localInverse φ (deriv φ a) a hφ', ?_, hφ.hasStrictDerivAt.eventually_left_inverse hφ'⟩
    have := hφ.analyticAt_localInverse hφ'
    rwa [hφa] at this
  have h3 : ψ lam₀ = a := by rw [← hφa]; exact h2.self_of_nhds
  refine hs ⟨fun z => (G (ψ z) - B (ψ z)) / A (ψ z), ?_, ?_⟩
  · have hG' : AnalyticAt ℂ G (ψ lam₀) := by rw [h3]; exact hG
    have hA' : AnalyticAt ℂ A (ψ lam₀) := by rw [h3]; exact hA
    have hB' : AnalyticAt ℂ B (ψ lam₀) := by rw [h3]; exact hB
    exact ((hG'.comp h1).sub (hB'.comp h1)).div (hA'.comp h1) (by rw [h3]; exact hA0)
  · filter_upwards [hP _ (h2.and (h.and (hA.continuousAt.eventually_ne hA0)))] with x hx
    obtain ⟨w, ⟨h5, h6, h7⟩, h8, h9⟩ := hx
    have h10 : ψ x = w := by rw [← h9]; exact h5
    change (G (ψ x) - B (ψ x)) / A (ψ x) = Φ x
    rw [h10, h6 h8, h9, add_sub_cancel_right, mul_div_cancel_left₀ _ h7]

/-- Values slightly above `f t₀ = lam₀` are taken to the left of `t₀`. -/
lemma exists_preimage_left {f : ℝ → ℝ} {t₀ lam₀ ε : ℝ} (hf : Continuous f) (h0 : f t₀ = lam₀) (hlt : ∀ t, t < t₀ → lam₀ < f t) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in 𝓝[>] lam₀, ∃ t, t₀ - ε < t ∧ t < t₀ ∧ f t = x := by
  have h1 : lam₀ < f (t₀ - ε) := hlt _ (by linarith)
  filter_upwards [Ioo_mem_nhdsGT h1] with x hx
  obtain ⟨t, ht, htx⟩ := intermediate_value_Ioo' (by linarith : t₀ - ε ≤ t₀) hf.continuousOn (by rw [h0]; exact hx)
  exact ⟨t, ht.1, ht.2, htx⟩

/-- Values slightly above `f t₀ = lam₀` are taken to the right of `t₀`. -/
lemma exists_preimage_right {f : ℝ → ℝ} {t₀ lam₀ ε : ℝ} (hf : Continuous f) (h0 : f t₀ = lam₀) (hlt : ∀ t, t₀ < t → lam₀ < f t) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in 𝓝[>] lam₀, ∃ t, t₀ < t ∧ t < t₀ + ε ∧ f t = x := by
  have h1 : lam₀ < f (t₀ + ε) := hlt _ (by linarith)
  filter_upwards [Ioo_mem_nhdsGT h1] with x hx
  obtain ⟨t, ht, htx⟩ := intermediate_value_Ioo (by linarith : t₀ ≤ t₀ + ε) hf.continuousOn (by rw [h0]; exact hx)
  exact ⟨t, ht.1, ht.2, htx⟩

end Compose

/-! ### Two dimensions: the critical coupling of the theory with imaginary coupling -/

section Critical

/-- `λ(b) → -∞` for `b → ∞`. -/
lemma tendsto_lamR_atTop : Tendsto lamR atTop atBot := by
  have h1 : Tendsto (fun b : ℝ => 1 / (12 * b)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
  have h2 : Tendsto (fun b : ℝ => -(3 / (8 * Real.pi) * Real.log b)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.const_mul_atTop (by have := Real.pi_pos; positivity))
  exact (h1.add_atBot h2).congr fun b => by rw [lamR]; ring

/-- On the positive axis `λ(b)` decreases from `∞` to `-∞`. So it takes every value at one coupling. -/
theorem exists_lamR_eq (lam₀ : ℝ) : ∃ bc : ℝ, 0 < bc ∧ lamR bc = lam₀ ∧ ∀ b : ℝ, 0 < b → (lam₀ < lamR b ↔ b < bc) := by
  obtain ⟨a, ha1, ha0⟩ := ((tendsto_lamR_zero.eventually (eventually_gt_atTop lam₀)).and self_mem_nhdsWithin).exists
  obtain ⟨c, hc1, hc0⟩ := ((tendsto_lamR_atTop.eventually (eventually_lt_atBot lam₀)).and (eventually_gt_atTop a)).exists
  have ha : (0 : ℝ) < a := ha0
  obtain ⟨b, hb, hbl⟩ := intermediate_value_Ioo' hc0.le (continuousOn_lamR.mono fun x hx => ha.trans_le hx.1) ⟨hc1, ha1⟩
  have hb0 : 0 < b := ha.trans hb.1
  refine ⟨b, hb0, hbl, fun x hx => ?_⟩
  rw [← hbl]
  exact lamR_strictAnti.lt_iff_gt hb0 hx

lemma lamW_ofReal (t : ℝ) : lamW (t : ℂ) = (lamR (Real.exp t) : ℂ) := by
  have h2 := lamW_eq (Real.exp t) 0 (Real.exp_pos t)
  rw [Complex.ofReal_zero, zero_mul, add_zero, lam_zero (Real.exp_pos t), Real.log_exp] at h2
  exact h2

lemma hasDerivAt_lamW (w : ℂ) : HasDerivAt lamW (-Complex.exp (-w) / 12 - (3 / (8 * Real.pi) : ℝ)) w := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (-Complex.exp (-w)) w := by
    simpa using (hasDerivAt_neg w).cexp
  have h2 : HasDerivAt (fun w : ℂ => ((3 / (8 * Real.pi) : ℝ) : ℂ) * w) ((3 / (8 * Real.pi) : ℝ) : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul ((3 / (8 * Real.pi) : ℝ) : ℂ)
  exact (h1.div_const 12).sub h2

/-- **The critical coupling of the theory with imaginary coupling** (after Eq. (4.20)). On the positive axis the energy density `e(b)`, continued from weak coupling, is analytic up to one coupling `bc`, at which `λ(bc) = lam₀`, and it is
singular there. The hypotheses on `Φ` and `lam₀` are parts of the conclusion of Theorem 3 (b). The energy is written as a function of `w = log b`. -/
theorem critical_coupling {Φ : ℂ → ℂ} {lam₀ : ℝ} (hΦ : DifferentiableOn ℂ Φ (cutPlane lam₀))
    (hs : ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G lam₀ ∧ ∀ᶠ x : ℝ in 𝓝[>] lam₀, G x = Φ x) :
    ∃ bc : ℝ, 0 < bc ∧ lamR bc = lam₀ ∧ (∀ b : ℝ, 0 < b → b < bc → AnalyticAt ℂ (energyW Φ) (Real.log b : ℝ)) ∧
      ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G (Real.log bc : ℝ) ∧ ∀ᶠ t : ℝ in 𝓝[<] Real.log bc, G t = energyW Φ t := by
  obtain ⟨bc, h0, h1, h2⟩ := exists_lamR_eq lam₀
  have hB : ∀ w : ℂ, AnalyticAt ℂ (fun w : ℂ => -(Complex.exp (-w) / 108) - ((1 / (8 * Real.pi) : ℝ) : ℂ)) w := fun w =>
    ((analyticAt_id.neg.cexp).div_const.neg).sub analyticAt_const
  have hA : ∀ w : ℂ, AnalyticAt ℂ (fun w : ℂ => Complex.exp (w / 2)) w := fun w => (analyticAt_id.div_const).cexp
  have hE : energyW Φ = fun w => Complex.exp (w / 2) * Φ (lamW w) + (-(Complex.exp (-w) / 108) - ((1 / (8 * Real.pi) : ℝ) : ℂ)) := by
    funext w; rw [energyW]; ring
  refine ⟨bc, h0, h1, fun b hb hbc => ?_, ?_⟩
  · have h3 : lamW (Real.log b : ℝ) ∈ cutPlane lam₀ := by
      rw [lamW_ofReal, Real.exp_log hb]
      exact Or.inr (by rw [Complex.ofReal_re]; exact (h2 b hb).2 hbc)
    have h4 : AnalyticAt ℂ Φ (lamW (Real.log b : ℝ)) := hΦ.analyticAt ((isOpen_cutPlane lam₀).mem_nhds h3)
    rw [hE]
    exact ((hA _).mul (h4.comp (differentiable_lamW.analyticAt _))).add (hB _)
  · rintro ⟨G, hG, hGe⟩
    have hd : deriv lamW ((Real.log bc : ℝ) : ℂ) ≠ 0 := by
      rw [(hasDerivAt_lamW _).deriv, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      have h3 : -Real.exp (-Real.log bc) / 12 - 3 / (8 * Real.pi) < 0 := by
        have h4 := Real.exp_pos (-Real.log bc)
        have h5 : 0 < 3 / (8 * Real.pi) := by have := Real.pi_pos; positivity
        linarith
      have h6 := h3.ne
      exact_mod_cast h6
    obtain ⟨ε, hε, hεG⟩ : ∃ ε > 0, ∀ t : ℝ, Real.log bc - ε < t → t < Real.log bc → G t = energyW Φ t := by
      obtain ⟨u, hu, hu'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hGe
      exact ⟨Real.log bc - u, sub_pos.2 hu, fun t h3 h4 => hu' ⟨by linarith, h4⟩⟩
    refine singular_comp (P := {w | ∃ t : ℝ, Real.log bc - ε < t ∧ t < Real.log bc ∧ w = t}) hs (differentiable_lamW.analyticAt _) ?_ hd ?_ (hA _) (Complex.exp_ne_zero _) (hB _) hG ?_
    · rw [lamW_ofReal, Real.exp_log h0, h1]
    · intro U hU
      have h3 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 (Real.log bc)) (𝓝 ((Real.log bc : ℝ) : ℂ)) := Complex.continuous_ofReal.tendsto _
      obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (h3 hU)
      have h4 : Continuous fun t : ℝ => lamR (Real.exp t) := continuousOn_lamR.comp_continuous Real.continuous_exp fun t => Real.exp_pos t
      have h5 : ∀ t, t < Real.log bc → lam₀ < lamR (Real.exp t) := fun t ht => (h2 _ (Real.exp_pos t)).2 ((Real.lt_log_iff_exp_lt h0).1 ht)
      filter_upwards [exists_preimage_left h4 (by rw [Real.exp_log h0, h1]) h5 (lt_min hε hδ)] with x hx
      obtain ⟨t, k1, k2, k3⟩ := hx
      have k4 : Real.log bc - ε < t := lt_of_le_of_lt (by linarith [min_le_left ε δ]) k1
      have k5 : t ∈ ball (Real.log bc) δ := by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_right ε δ]
      exact ⟨t, hδU k5, ⟨t, k4, k2, rfl⟩, by rw [lamW_ofReal, k3]⟩
    · refine Eventually.of_forall ?_
      rintro w ⟨t, k1, k2, rfl⟩
      rw [hεG t k1 k2, hE]

end Critical

/-! ### Two dimensions: weak and strong coupling, and the fastest decay -/

section Rate

/-- The value at real coupling, Eq. (4.9), for any function `Φ`. -/
lemma energyW_false (Φ : ℂ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) : energyW Φ ((Real.log ρ : ℝ) - Real.pi * Complex.I) =
    1 / (108 * ρ) - 1 / (8 * Real.pi) - Complex.I * Real.sqrt ρ * Φ (ell ρ + 3 / 8 * Complex.I) := by
  have h0 : ((Real.log ρ : ℝ) : ℂ) - Real.pi * Complex.I = ((Real.log ρ : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h1 : lamW (((Real.log ρ : ℝ) : ℂ) - Real.pi * Complex.I) = ell ρ + 3 / 8 * Complex.I := by
    rw [h0, lamW_eq ρ _ hρ, lam_neg_pi ρ hρ]; push_cast; ring
  have h2 : Complex.exp ((((Real.log ρ : ℝ) : ℂ) - Real.pi * Complex.I) / 2) = -(Complex.I * Real.sqrt ρ) := by
    rw [show (((Real.log ρ : ℝ) : ℂ) - Real.pi * Complex.I) / 2 =
        ((Real.log ρ / 2 : ℝ) : ℂ) + -((Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp,
      ← Real.log_sqrt hρ.le, Real.exp_log (Real.sqrt_pos.2 hρ), Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]; ring
  have h3 : Complex.exp (-(((Real.log ρ : ℝ) : ℂ) - Real.pi * Complex.I)) = -(ρ : ℂ)⁻¹ := by
    rw [neg_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hρ]
    ring
  rw [energyW, h1, h2, h3]
  push_cast
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  field_simp; ring

/-- **The imaginary part of the energy density in units of the coupling**, `Im e/|b|^(1/2) = -Re Φ(ℓ(|b|) + 3i/8)`: Eqs. (4.22) and (5.1). The decay rate is `Γ = 2 m² |Im e|`, and `m² = G/|b|^(1/2)`. -/
theorem im_energyW_false (Φ : ℂ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    (energyW Φ ((Real.log ρ : ℝ) - Real.pi * Complex.I)).im / Real.sqrt ρ = -(Φ (ell ρ + 3 / 8 * Complex.I)).re := by
  have h1 : (1 / (108 * (ρ : ℂ)) - 1 / (8 * (Real.pi : ℂ))) = ((1 / (108 * ρ) - 1 / (8 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  have h2 : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  rw [energyW_false Φ hρ, h1, Complex.sub_im, Complex.ofReal_im, zero_sub, mul_assoc, Complex.I_mul_im, Complex.re_ofReal_mul, neg_div, mul_div_cancel_left₀ _ h2.ne']

/-- **Weak and strong coupling**, Eq. (4.22): two false vacua with the same `ℓ` have the same rate of decay in units of the coupling. -/
theorem dual (Φ : ℂ → ℂ) {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) (h : ell ρ₁ = ell ρ₂) :
    (energyW Φ ((Real.log ρ₁ : ℝ) - Real.pi * Complex.I)).im / Real.sqrt ρ₁ = (energyW Φ ((Real.log ρ₂ : ℝ) - Real.pi * Complex.I)).im / Real.sqrt ρ₂ := by
  rw [im_energyW_false Φ h₁, im_energyW_false Φ h₂, h]

/-- Every false vacuum with `|b| > 2π/9` has exactly one description with `|b| < 2π/9`. -/
theorem exists_weak_description {ρ₂ : ℝ} (h : 2 * Real.pi / 9 < ρ₂) : ∃! ρ₁ : ℝ, (0 < ρ₁ ∧ ρ₁ < 2 * Real.pi / 9) ∧ ell ρ₁ = ell ρ₂ := by
  have hpi : 0 < 2 * Real.pi / 9 := by have := Real.pi_pos; positivity
  obtain ⟨r₁, r₂, h1, h2, h3, h4⟩ := ell_two_solutions (ell_lt_max (hpi.trans h) h.ne')
  have h5 : ell r₁ = ell ρ₂ := ((Set.ext_iff.1 h4 r₁).2 (Or.inl rfl)).2
  refine ⟨r₁, ⟨⟨h1, h2⟩, h5⟩, fun r hr => ?_⟩
  rcases (Set.ext_iff.1 h4 r).1 ⟨hr.1.1, hr.2⟩ with h6 | h6
  · exact h6
  · have h7 : r = r₂ := h6
    linarith [hr.1.2]

/-- The derivative of the rate in units of the coupling. -/
theorem hasDerivAt_rate {Φ : ℂ → ℂ} {lam₀ : ℝ} (hΦ : DifferentiableOn ℂ Φ (cutPlane lam₀)) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun ρ : ℝ => (energyW Φ ((Real.log ρ : ℝ) - Real.pi * Complex.I)).im / Real.sqrt ρ)
      (-(3 / (8 * Real.pi) / ρ ^ 2 * (2 * Real.pi / 9 - ρ) * (deriv Φ (ell ρ + 3 / 8 * Complex.I)).re)) ρ := by
  have him : ((ell ρ : ℂ) + 3 / 8 * Complex.I).im = 3 / 8 := by
    rw [show (3 / 8 : ℂ) = ((3 / 8 : ℝ) : ℂ) by push_cast; ring, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring
  have hmem : (ell ρ : ℂ) + 3 / 8 * Complex.I ∈ cutPlane lam₀ := Or.inl (by rw [him]; norm_num)
  have h1 : HasDerivAt Φ (deriv Φ (ell ρ + 3 / 8 * Complex.I)) (ell ρ + 3 / 8 * Complex.I) :=
    (hΦ.differentiableAt ((isOpen_cutPlane lam₀).mem_nhds hmem)).hasDerivAt
  have h2 : HasDerivAt ell (3 / (8 * Real.pi) / ρ ^ 2 * (2 * Real.pi / 9 - ρ)) ρ := by
    rw [← deriv_ell hρ]; exact (hasDerivAt_ell hρ).differentiableAt.hasDerivAt
  have h3 : HasDerivAt (fun ρ : ℝ => (ell ρ : ℂ) + 3 / 8 * Complex.I) ((3 / (8 * Real.pi) / ρ ^ 2 * (2 * Real.pi / 9 - ρ) : ℝ) : ℂ) ρ := h2.ofReal_comp.add_const _
  have h4 : HasDerivAt (fun ρ : ℝ => Φ ((ell ρ : ℂ) + 3 / 8 * Complex.I))
      (((3 / (8 * Real.pi) / ρ ^ 2 * (2 * Real.pi / 9 - ρ) : ℝ) : ℂ) * deriv Φ (ell ρ + 3 / 8 * Complex.I)) ρ := by
    have h5 := HasDerivAt.scomp ρ h1 h3
    simpa [smul_eq_mul, Function.comp_def] using h5
  have h6 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ρ h4).neg
  refine (h6.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact im_energyW_false Φ hr
  · rw [Complex.reCLM_apply, Complex.re_ofReal_mul]

/-- **The fastest decay.** In units of the coupling the rate is stationary at `|b| = 2π/9`. -/
theorem rate_stationary {Φ : ℂ → ℂ} {lam₀ : ℝ} (hΦ : DifferentiableOn ℂ Φ (cutPlane lam₀)) :
    HasDerivAt (fun ρ : ℝ => (energyW Φ ((Real.log ρ : ℝ) - Real.pi * Complex.I)).im / Real.sqrt ρ) 0 (2 * Real.pi / 9) := by
  have h1 := hasDerivAt_rate hΦ (show 0 < 2 * Real.pi / 9 by have := Real.pi_pos; positivity)
  rwa [sub_self, mul_zero, zero_mul, neg_zero] at h1

end Rate

/-! ### One dimension: the energy as a function of the coupling -/

section OneDimension

/-- The energy of the metastable state in the units of Eq. (3.2), as a function of `w = log b`: `b^(1/5) E₀(λ) - 2/(27 b)` with `λ = b^(-4/5)/3`. -/
noncomputable def oscW (E₀ : ℂ → ℂ) (w : ℂ) : ℂ := Complex.exp (w / 5) * E₀ (Complex.exp (-(4 * w / 5)) / 3) - 2 / 27 * Complex.exp (-w)

/-- `λ = b^(-4/5)/3` for `b = e^t e^{iθ}`. -/
lemma lam_one_dim (t θ : ℝ) : Complex.exp (-(4 * ((t : ℂ) + θ * Complex.I) / 5)) / 3 = ((Real.exp (-(4 * t / 5)) / 3 : ℝ) : ℂ) * Complex.exp (((-(4 * θ / 5) : ℝ) : ℂ) * Complex.I) := by
  rw [show -(4 * ((t : ℂ) + θ * Complex.I) / 5) = ((-(4 * t / 5) : ℝ) : ℂ) + ((-(4 * θ / 5) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp]
  push_cast; ring

/-- **The energy of the metastable state in one dimension as a function of the coupling** (after Theorem 2). `E₀` and `lam₀ < 0` have the properties of Theorem 2 (a). As a function of `b` the energy is analytic for `|arg b| < 5π/4` at every
`|b|`. In the directions `arg b = ±5π/4` it is analytic for `|b| > (3 |lam₀|)^(-5/4)`, and the point `|b| = (3 |lam₀|)^(-5/4)` is singular. -/
theorem one_dim_in_b {E₀ : ℂ → ℂ} {lam₀ : ℝ} (h0 : lam₀ < 0) (hE : DifferentiableOn ℂ E₀ (cutPlane lam₀))
    (hs : ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G lam₀ ∧ ∀ᶠ x : ℝ in 𝓝[>] lam₀, G x = E₀ x) :
    (∀ w : ℂ, |w.im| < 5 * Real.pi / 4 → AnalyticAt ℂ (oscW E₀) w) ∧
      ∀ θ : ℝ, (θ = 5 * Real.pi / 4 ∨ θ = -(5 * Real.pi / 4)) →
        (∀ ρ : ℝ, (3 * |lam₀|) ^ (-(5 / 4) : ℝ) < ρ → AnalyticAt ℂ (oscW E₀) ((Real.log ρ : ℝ) + θ * Complex.I)) ∧
        ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G ((Real.log ((3 * |lam₀|) ^ (-(5 / 4) : ℝ)) : ℝ) + θ * Complex.I) ∧
          ∀ᶠ t : ℝ in 𝓝[>] Real.log ((3 * |lam₀|) ^ (-(5 / 4) : ℝ)), G (t + θ * Complex.I) = oscW E₀ (t + θ * Complex.I) := by
  have hpi := Real.pi_pos
  have hl : 0 < |lam₀| := abs_pos.2 h0.ne
  have hφ : Differentiable ℂ fun w : ℂ => Complex.exp (-(4 * w / 5)) / 3 := by fun_prop
  have hA : ∀ w : ℂ, AnalyticAt ℂ (fun w : ℂ => Complex.exp (w / 5)) w := fun w => (by fun_prop : Differentiable ℂ fun w : ℂ => Complex.exp (w / 5)).analyticAt w
  have hB : ∀ w : ℂ, AnalyticAt ℂ (fun w : ℂ => -(2 / 27 * Complex.exp (-w))) w := fun w => (by fun_prop : Differentiable ℂ fun w : ℂ => -(2 / 27 * Complex.exp (-w))).analyticAt w
  have hosc : oscW E₀ = fun w => Complex.exp (w / 5) * E₀ (Complex.exp (-(4 * w / 5)) / 3) + -(2 / 27 * Complex.exp (-w)) := by
    funext w; rw [oscW]; ring
  have key : ∀ w : ℂ, Complex.exp (-(4 * w / 5)) / 3 ∈ cutPlane lam₀ → AnalyticAt ℂ (oscW E₀) w := fun w hw => by
    have h1 : AnalyticAt ℂ E₀ (Complex.exp (-(4 * w / 5)) / 3) := hE.analyticAt ((isOpen_cutPlane lam₀).mem_nhds hw)
    have h2 : AnalyticAt ℂ (fun w : ℂ => E₀ (Complex.exp (-(4 * w / 5)) / 3)) w := AnalyticAt.comp (g := E₀) (f := fun w : ℂ => Complex.exp (-(4 * w / 5)) / 3) h1 (hφ.analyticAt w)
    rw [hosc]
    exact ((hA w).mul h2).add (hB w)
  set t₀ : ℝ := Real.log ((3 * |lam₀|) ^ (-(5 / 4) : ℝ)) with ht₀
  have ht₀' : t₀ = -(5 / 4) * Real.log (3 * |lam₀|) := by rw [ht₀, Real.log_rpow (by positivity)]
  have hexp : Real.exp (-(4 * t₀ / 5)) / 3 = |lam₀| := by
    rw [ht₀', show -(4 * (-(5 / 4) * Real.log (3 * |lam₀|)) / 5) = Real.log (3 * |lam₀|) by ring, Real.exp_log (by positivity)]; ring
  have hval : ∀ t : ℝ, t₀ < t → lam₀ < -(Real.exp (-(4 * t / 5)) / 3) := fun t ht => by
    have h1 : Real.exp (-(4 * t / 5)) < Real.exp (-(4 * t₀ / 5)) := Real.exp_lt_exp.2 (by linarith)
    have h2 : |lam₀| = -lam₀ := abs_of_neg h0
    linarith
  refine ⟨fun w hw => key w ?_, fun θ hθ => ?_⟩
  · -- inside the sector
    have h1 := lam_one_dim w.re w.im
    rw [Complex.re_add_im] at h1
    rw [h1]
    have hr : 0 < Real.exp (-(4 * w.re / 5)) / 3 := by positivity
    have h2 := abs_lt.1 hw
    by_cases h3 : w.im = 0
    · right
      rw [h3, Complex.re_ofReal_mul]
      simp only [mul_zero, zero_div, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.one_re, mul_one]
      linarith
    · left
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      refine mul_ne_zero hr.ne' fun h4 => ?_
      rw [Real.sin_neg, neg_eq_zero] at h4
      have h5 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h4
      exact h3 (by linarith)
  · -- on the boundary of the sector
    have hexpθ : Complex.exp (((-(4 * θ / 5) : ℝ) : ℂ) * Complex.I) = -1 := by
      rcases hθ with rfl | rfl
      · rw [show ((-(4 * (5 * Real.pi / 4) / 5) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      · rw [show ((-(4 * -(5 * Real.pi / 4) / 5) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    have hlam : ∀ t : ℝ, Complex.exp (-(4 * ((t : ℂ) + θ * Complex.I) / 5)) / 3 = ((-(Real.exp (-(4 * t / 5)) / 3) : ℝ) : ℂ) := fun t => by
      rw [lam_one_dim, hexpθ]; push_cast; ring
    refine ⟨fun ρ hρ => key _ ?_, ?_⟩
    · rw [hlam]
      have h1 : 0 < (3 * |lam₀|) ^ (-(5 / 4) : ℝ) := by positivity
      exact Or.inr (by rw [Complex.ofReal_re]; exact hval _ (Real.log_lt_log h1 hρ))
    · rintro ⟨G, hG, hGe⟩
      obtain ⟨ε, hε, hεG⟩ : ∃ ε > 0, ∀ t : ℝ, t₀ < t → t < t₀ + ε → G (t + θ * Complex.I) = oscW E₀ (t + θ * Complex.I) := by
        obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hGe
        exact ⟨u - t₀, sub_pos.2 hu, fun t h3 h4 => hu' ⟨h3, by linarith⟩⟩
      refine singular_comp (φ := fun w : ℂ => Complex.exp (-(4 * w / 5)) / 3) (P := {w | ∃ t : ℝ, t₀ < t ∧ t < t₀ + ε ∧ w = t + θ * Complex.I}) hs (hφ.analyticAt _) ?_ ?_ ?_ (hA _)
        (Complex.exp_ne_zero _) (hB _) hG ?_
      · rw [hlam, hexp, abs_of_neg h0, neg_neg]
      · have h1 : ∀ w : ℂ, HasDerivAt (fun w : ℂ => Complex.exp (-(4 * w / 5)) / 3) (Complex.exp (-(4 * w / 5)) * (-(4 / 5)) / 3) w := fun w => by
          have h2 : HasDerivAt (fun w : ℂ => -(4 * w / 5)) (-(4 / 5)) w := by
            have h3 : HasDerivAt (fun w : ℂ => 4 * w / 5) (4 * 1 / 5) w := ((hasDerivAt_id w).const_mul (4 : ℂ)).div_const 5
            have h4 : HasDerivAt (fun w : ℂ => -(4 * w / 5)) (-(4 * 1 / 5)) w := h3.neg
            rwa [mul_one] at h4
          exact h2.cexp.div_const 3
        rw [(h1 _).deriv]
        exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by norm_num)) (by norm_num)
      · intro U hU
        have h3 : Tendsto (fun t : ℝ => (t : ℂ) + θ * Complex.I) (𝓝 t₀) (𝓝 ((t₀ : ℂ) + θ * Complex.I)) :=
          (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + θ * Complex.I).tendsto _
        obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (h3 hU)
        have h4 : Continuous fun t : ℝ => -(Real.exp (-(4 * t / 5)) / 3) := by fun_prop
        filter_upwards [exists_preimage_right h4 (by rw [hexp, abs_of_neg h0, neg_neg]) hval (lt_min hε hδ)] with x hx
        obtain ⟨t, k1, k2, k3⟩ := hx
        have k4 : t < t₀ + ε := lt_of_lt_of_le k2 (by linarith [min_le_left ε δ])
        have k5 : t ∈ ball t₀ δ := by
          rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_right ε δ]
        exact ⟨t + θ * Complex.I, hδU k5, ⟨t, k1, k4, rfl⟩, by rw [hlam, k3]⟩
      · refine Eventually.of_forall ?_
        rintro w ⟨t, k1, k2, rfl⟩
        rw [hεG t k1 k2, hosc]

end OneDimension

end FalseVacuum
