import CriticalDroplets.HeatTrace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.Deriv.Star
import CriticalDroplets.CompactSpectrum
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Eigenvalues of the cubic oscillator as a differential operator

`H = -d²/du² + i (u³ + λ u)` on a line `u = x + p` with `Im p < 0` (`Vp p λ` is the potential). An eigenvalue is a number `E` for which `H ψ = E ψ` has a square integrable solution `ψ ≠ 0` (`LevelOf`); it is algebraically simple if these
solutions form a space of dimension one and `H χ = E χ + ψ` has no square integrable solution (`SimpleLevel`).

* `sol_exp`, `Solves.nice`: square integrable solutions decay exponentially and are smooth.
* `one_step`: one step of the discretization is `1 - ε H + O(ε²)` on smooth functions that decay. `heatOp_chain`: `H ψ = E ψ` and `H χ = E χ + ψ` give `exp (-t H) χ = e^(-tE) (χ - t ψ)`. `heatOp_generator`: `exp (-t H) f = f - t H f + O(t²)`.
* `weak_classical`, `classical_of_weak`: **weak solutions of the differential equation are classical solutions.** With them `OscillatorTrace` shows that the eigenvectors of the operators `exp (-t H)` are solutions of the differential equation.
-/

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

/-! ### Square integrable solutions decay faster than every power -/

section Decay

/-- A function with a local maximum has no positive second derivative there. -/
lemma second_deriv_nonpos {f f1 : ℝ → ℝ} {f2 x : ℝ} (h1 : ∀ t, HasDerivAt f (f1 t) t) (h2 : HasDerivAt f1 f2 x) (hmax : IsLocalMax f x) : f2 ≤ 0 := by
  by_contra h
  rw [not_le] at h
  have e1 : deriv f = f1 := funext fun t => (h1 t).deriv
  have e2 : deriv f x = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin f x := isLocalMin_of_deriv_deriv_pos (by rw [e1, h2.deriv]; exact h) e2 (h1 x).continuousAt
  have h3 : f =ᶠ[𝓝 x] fun _ => f x := by filter_upwards [hmin, hmax] with t ht ht' using le_antisymm ht' ht
  have h4 : f1 =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h3.eventuallyEq_nhds] with t ht
    have h5 := (h1 t).deriv
    rw [ht.deriv_eq, deriv_const] at h5; exact h5.symm
  have h5 := h2.deriv
  rw [h4.deriv_eq, deriv_const] at h5
  linarith

/-- **Comparison with an exponential.** A nonnegative integrable function with `u'' ≥ 4 u - C e^(-x)` for `x ≥ R` is at most a constant times `e^(-x)`. -/
theorem le_exp_of_ineq {u u1 u2 : ℝ → ℝ} {R C : ℝ} (hC : 0 ≤ C) (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, HasDerivAt u (u1 x) x) (h2 : ∀ x, HasDerivAt u1 (u2 x) x)
    (hint : IntegrableOn u (Ioi R)) (hin : ∀ x, R ≤ x → 4 * u x - C * Real.exp (-x) ≤ u2 x) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, R ≤ x → u x ≤ A * Real.exp (-x) := by
  set A : ℝ := u R * Real.exp R + C with hA
  have hA0 : 0 ≤ A := by have := h0 R; positivity
  have huc : Continuous u := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  refine ⟨A, hA0, fun x hx => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- a point far away at which `u` is small
  obtain ⟨y, hxy, hy⟩ : ∃ y, x < y ∧ u y < ε := by
    by_contra hcon
    push Not at hcon
    have h3 : IntegrableOn (fun _ : ℝ => ε) (Ioi x) := by
      refine (hint.mono_set (Ioi_subset_Ioi hx)).mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_pos hε]; exact hcon t ht
    rw [integrableOn_const_iff] at h3
    rcases h3 with h3 | h3
    · exact hε.ne' (eNorm_eq_zero.1 h3)
    · rw [Real.volume_Ioi] at h3; exact lt_irrefl _ h3
  set g : ℝ → ℝ := fun t => u t - A * Real.exp (-t) with hg
  have hexp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := fun t => by simpa using (hasDerivAt_neg t).exp
  have hg1 : ∀ t, HasDerivAt g (u1 t + A * Real.exp (-t)) t := fun t => by
    have h3 := (h1 t).sub ((hexp t).const_mul A)
    refine h3.congr_deriv ?_; ring
  have hg2 : ∀ t, HasDerivAt (fun t => u1 t + A * Real.exp (-t)) (u2 t - A * Real.exp (-t)) t := fun t => by
    have h3 := (h2 t).add ((hexp t).const_mul A)
    refine h3.congr_deriv ?_; ring
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg1 t).continuousAt
  have hRy : R ≤ y := hx.trans hxy.le
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hRy) hgc.continuousOn
  have hxt : g x ≤ g t₀ := hmax ⟨hx, hxy.le⟩
  suffices h3 : g t₀ ≤ ε by
    have h4 : u x - A * Real.exp (-x) ≤ g t₀ := hxt
    linarith
  by_contra hcon
  rw [not_le] at hcon
  have h4 : g R ≤ 0 := by
    rw [hg]; beta_reduce
    have h5 : A * Real.exp (-R) = u R + C * Real.exp (-R) := by
      rw [hA, add_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h6 : 0 ≤ C * Real.exp (-R) := by positivity
    linarith
  have h5 : g y ≤ ε := by
    rw [hg]; beta_reduce
    have h6 : 0 ≤ A * Real.exp (-y) := by positivity
    linarith
  have h6 : t₀ ∈ Ioo R y := by
    refine ⟨lt_of_le_of_ne ht₀.1 fun h => ?_, lt_of_le_of_ne ht₀.2 fun h => ?_⟩
    · rw [← h] at hcon; linarith
    · rw [h] at hcon; linarith
  have h7 : IsLocalMax g t₀ := by
    filter_upwards [Ioo_mem_nhds h6.1 h6.2] with t ht using hmax ⟨ht.1.le, ht.2.le⟩
  have h8 := second_deriv_nonpos hg1 (hg2 t₀) h7
  have h9 := hin t₀ ht₀.1
  have h10 : ε < u t₀ - A * Real.exp (-t₀) := hcon
  have h11 : C ≤ A := by have := h0 R; rw [hA]; have := Real.exp_pos R; nlinarith
  have h12 := Real.exp_pos (-t₀)
  have h13 : C * Real.exp (-t₀) ≤ A * Real.exp (-t₀) := by gcongr
  have h14 : 0 ≤ A * Real.exp (-t₀) := by positivity
  linarith

/-- A function that decays faster than every power. -/
def Dec (f : ℝ → ℂ) : Prop := ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (om x)⁻¹ ^ k

lemma Dec.zero : Dec fun _ => 0 := fun k => ⟨0, le_rfl, fun x => by simp⟩

lemma Dec.add {f g : ℝ → ℂ} (hf : Dec f) (hg : Dec g) : Dec fun x => f x + g x := fun k => by
  obtain ⟨C, hC, h1⟩ := hf k
  obtain ⟨D, hD, h2⟩ := hg k
  exact ⟨C + D, by positivity, fun x => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h1 x) (h2 x))⟩

lemma Dec.const_mul {f : ℝ → ℂ} (hf : Dec f) (c : ℂ) : Dec fun x => c * f x := fun k => by
  obtain ⟨C, hC, h1⟩ := hf k
  exact ⟨‖c‖ * C, by positivity, fun x => by rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg c)⟩

lemma Dec.neg {f : ℝ → ℂ} (hf : Dec f) : Dec fun x => -f x := by simpa using hf.const_mul (-1)

lemma Dec.sub {f g : ℝ → ℂ} (hf : Dec f) (hg : Dec g) : Dec fun x => f x - g x := by simpa [sub_eq_add_neg] using hf.add hg.neg

/-- A polynomial bound. -/
def Poly (p : ℝ → ℂ) : Prop := ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖p x‖ ≤ C * om x ^ n

lemma Poly.const (c : ℂ) : Poly fun _ => c := ⟨0, ‖c‖, norm_nonneg c, fun x => by simp⟩

lemma Poly.add {p q : ℝ → ℂ} (hp : Poly p) (hq : Poly q) : Poly fun x => p x + q x := by
  obtain ⟨n, C, hC, h1⟩ := hp
  obtain ⟨m, D, hD, h2⟩ := hq
  refine ⟨max n m, C + D, by positivity, fun x => (norm_add_le _ _).trans ?_⟩
  have h3 := one_le_om x
  rw [add_mul]
  exact add_le_add ((h1 x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (le_max_left _ _)) hC)) ((h2 x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (le_max_right _ _)) hD))

lemma Poly.mul {p q : ℝ → ℂ} (hp : Poly p) (hq : Poly q) : Poly fun x => p x * q x := by
  obtain ⟨n, C, hC, h1⟩ := hp
  obtain ⟨m, D, hD, h2⟩ := hq
  refine ⟨n + m, C * D, by positivity, fun x => ?_⟩
  have h3 := om_pos x
  calc ‖p x * q x‖ = ‖p x‖ * ‖q x‖ := norm_mul _ _
    _ ≤ (C * om x ^ n) * (D * om x ^ m) := mul_le_mul (h1 x) (h2 x) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma Poly.id : Poly fun x : ℝ => (x : ℂ) := ⟨1, 1, zero_le_one, fun x => by
  rw [Complex.norm_real, Real.norm_eq_abs, pow_one, one_mul, om]; nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]⟩

lemma Dec.poly_mul {p f : ℝ → ℂ} (hp : Poly p) (hf : Dec f) : Dec fun x => p x * f x := fun k => by
  obtain ⟨n, C, hC, h1⟩ := hp
  obtain ⟨D, hD, h2⟩ := hf (n + k)
  refine ⟨C * D, by positivity, fun x => ?_⟩
  have h3 := om_pos x
  have h4 : om x ^ n * (om x)⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ h3.ne', one_pow]
  calc ‖p x * f x‖ = ‖p x‖ * ‖f x‖ := norm_mul _ _
    _ ≤ (C * om x ^ n) * (D * (om x)⁻¹ ^ (n + k)) := mul_le_mul (h1 x) (h2 x) (norm_nonneg _) (by positivity)
    _ = C * D * (om x ^ n * (om x)⁻¹ ^ n) * (om x)⁻¹ ^ k := by rw [pow_add]; ring
    _ = _ := by rw [h4, mul_one]

/-- Exponential decay is faster than every power. -/
lemma Dec.of_exp {f : ℝ → ℂ} {A : ℝ} (hA : 0 ≤ A) (h : ∀ x, ‖f x‖ ^ 2 ≤ A * Real.exp (-|x|)) : Dec f := fun k => by
  have hf : (0 : ℝ) < ((4 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  -- `om x ^ (2k) ≤ C e^|x|`
  have h1 : ∀ x : ℝ, om x ^ (2 * k) ≤ Real.exp 1 * (4 * k).factorial * Real.exp |x| := fun x => by
    have h2 := Real.pow_div_factorial_le_exp (1 + |x|) (by positivity) (4 * k)
    rw [div_le_iff₀ hf, Real.exp_add] at h2
    have h3 : om x ≤ (1 + |x|) ^ 2 := by rw [om]; nlinarith [sq_abs x, abs_nonneg x]
    calc om x ^ (2 * k) ≤ ((1 + |x|) ^ 2) ^ (2 * k) := pow_le_pow_left₀ (om_pos x).le h3 _
      _ = (1 + |x|) ^ (4 * k) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := h2.trans (le_of_eq (by ring))
  refine ⟨Real.sqrt (A * (Real.exp 1 * (4 * k).factorial)), Real.sqrt_nonneg _, fun x => ?_⟩
  have ho := om_pos x
  have hoi := inv_pos.2 ho
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h4 : 1 ≤ Real.exp 1 * (4 * k).factorial * Real.exp |x| * (om x)⁻¹ ^ (2 * k) := by
    calc (1 : ℝ) = om x ^ (2 * k) * (om x)⁻¹ ^ (2 * k) := by rw [← mul_pow, mul_inv_cancel₀ ho.ne', one_pow]
      _ ≤ _ := by gcongr; exact h1 x
  calc ‖f x‖ ^ 2 ≤ A * Real.exp (-|x|) := h x
    _ = A * Real.exp (-|x|) * 1 := by ring
    _ ≤ A * Real.exp (-|x|) * (Real.exp 1 * (4 * k).factorial * Real.exp |x| * (om x)⁻¹ ^ (2 * k)) := by gcongr
    _ = A * (Real.exp 1 * (4 * k).factorial) * (Real.exp (-|x|) * Real.exp |x|) * (om x)⁻¹ ^ (2 * k) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← pow_mul, mul_comm k 2]

/-- A function that decays is bounded. -/
lemma Dec.continuous_bound {f : ℝ → ℂ} (hf : Dec f) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := hf 0
  exact ⟨C, fun x => by simpa using h x⟩

/-- The inequality for `|ψ|²` at a point where the real part of the potential is large. -/
lemma sol_ineq {v E ψ ψ1 r : ℂ} {b : ℝ} (hv : 5 / 2 ≤ v.re - E.re) (hr : ‖r‖ ^ 2 ≤ b) : 4 * ‖ψ‖ ^ 2 - b ≤ 2 * (inner ℝ ψ ((v - E) * ψ - r) + inner ℝ ψ1 ψ1) := by
  have e1 : inner ℝ ψ ((v - E) * ψ - r) = (v.re - E.re) * ‖ψ‖ ^ 2 - inner ℝ ψ r := by
    rw [inner_sub_right]
    congr 1
    rw [Complex.inner, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have e2 : inner ℝ ψ r ≤ ‖ψ‖ * ‖r‖ := real_inner_le_norm _ _
  have e3 : 0 ≤ inner ℝ ψ1 ψ1 := real_inner_self_nonneg
  have e8 : 2 * ‖ψ‖ * ‖r‖ ≤ ‖ψ‖ ^ 2 + ‖r‖ ^ 2 := two_mul_le_add_sq _ _
  have e10 : 5 / 2 * ‖ψ‖ ^ 2 ≤ (v.re - E.re) * ‖ψ‖ ^ 2 := mul_le_mul_of_nonneg_right hv (sq_nonneg _)
  rw [e1]
  linarith

/-- The decay on one side. -/
lemma sol_exp_right {V : ℝ → ℂ} {w C₀ : ℝ} (hw : 0 < w) (hC₀ : 0 ≤ C₀) (hlow : ∀ x, w ^ 2 * x ^ 2 - C₀ ≤ (V x).re) (E : ℂ) {ψ ψ1 r : ℝ → ℂ} (h1 : ∀ x, HasDerivAt ψ (ψ1 x) x)
    (h2 : ∀ x, HasDerivAt ψ1 ((V x - E) * ψ x - r x) x) (hL2 : Integrable fun x => ‖ψ x‖ ^ 2) {B : ℝ} (hB : 0 ≤ B) (hr : ∀ x, ‖r x‖ ^ 2 ≤ B * Real.exp (-|x|)) :
    ∃ (A R : ℝ), 0 ≤ A ∧ ∀ x, R ≤ x → ‖ψ x‖ ^ 2 ≤ A * Real.exp (-x) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (C₀ + ‖E‖ + 5 / 2) / w ^ 2 + 1 := ⟨_, rfl⟩
  have hR2 : 0 ≤ (C₀ + ‖E‖ + 5 / 2) / w ^ 2 := by positivity
  have hu1 : ∀ x, HasDerivAt (fun x => ‖ψ x‖ ^ 2) (2 * inner ℝ (ψ x) (ψ1 x)) x := fun x => (h1 x).norm_sq
  have hu2 : ∀ x, HasDerivAt (fun x => 2 * inner ℝ (ψ x) (ψ1 x)) (2 * (inner ℝ (ψ x) ((V x - E) * ψ x - r x) + inner ℝ (ψ1 x) (ψ1 x))) x := fun x =>
    ((h1 x).inner ℝ (h2 x)).const_mul 2
  have hin : ∀ x, R ≤ x → 4 * ‖ψ x‖ ^ 2 - B * Real.exp (-x) ≤ 2 * (inner ℝ (ψ x) ((V x - E) * ψ x - r x) + inner ℝ (ψ1 x) (ψ1 x)) := fun x hx => by
    have hx0 : 0 ≤ x := by linarith
    have e6 := hr x
    rw [abs_of_nonneg hx0] at e6
    refine sol_ineq ?_ e6
    have e4 : E.re ≤ ‖E‖ := Complex.re_le_norm E
    have e5 : C₀ + ‖E‖ + 5 / 2 ≤ w ^ 2 * x ^ 2 := by
      have e6 : (C₀ + ‖E‖ + 5 / 2) / w ^ 2 ≤ x ^ 2 := by nlinarith
      rwa [div_le_iff₀ (by positivity), mul_comm] at e6
    have e7 := hlow x
    linarith
  obtain ⟨A, hA, h3⟩ := le_exp_of_ineq (R := R) hB (fun x => sq_nonneg ‖ψ x‖) hu1 hu2 hL2.integrableOn hin
  exact ⟨A, R, hA, h3⟩

lemma hasDerivAt_refl {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' (-x)) : HasDerivAt (fun x => f (-x)) (-f') x := by
  have h1 := h.scomp x (hasDerivAt_neg x)
  rw [neg_one_smul] at h1
  exact h1

/-- **A square integrable solution of `-ψ'' + V ψ - E ψ = r` with an exponentially small right side decays exponentially.** -/
theorem sol_exp {V : ℝ → ℂ} {w C₀ L : ℝ} (hV : Pot V w C₀ L) (E : ℂ) {ψ ψ1 r : ℝ → ℂ} (h1 : ∀ x, HasDerivAt ψ (ψ1 x) x) (h2 : ∀ x, HasDerivAt ψ1 ((V x - E) * ψ x - r x) x)
    (hL2 : Integrable fun x => ‖ψ x‖ ^ 2) {B : ℝ} (hB : 0 ≤ B) (hr : ∀ x, ‖r x‖ ^ 2 ≤ B * Real.exp (-|x|)) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖ψ x‖ ^ 2 ≤ A * Real.exp (-|x|) := by
  obtain ⟨A₁, R₁, hA₁, k1⟩ := sol_exp_right hV.hw hV.hC₀ hV.lower E h1 h2 hL2 hB hr
  have g1 : ∀ x, w ^ 2 * x ^ 2 - C₀ ≤ (V (-x)).re := fun x => by have := hV.lower (-x); rwa [neg_sq] at this
  have g2 : ∀ x, HasDerivAt (fun x => ψ (-x)) (-ψ1 (-x)) x := fun x => hasDerivAt_refl (h1 (-x))
  have g3 : ∀ x, HasDerivAt (fun x => -ψ1 (-x)) ((V (-x) - E) * ψ (-x) - r (-x)) x := fun x => by
    have h := (hasDerivAt_refl (h2 (-x))).neg
    rw [neg_neg] at h
    exact h
  have g4 : ∀ x, ‖r (-x)‖ ^ 2 ≤ B * Real.exp (-|x|) := fun x => by have := hr (-x); rwa [abs_neg] at this
  obtain ⟨A₂, R₂, hA₂, k2⟩ := sol_exp_right (V := fun x => V (-x)) hV.hw hV.hC₀ g1 E g2 g3 hL2.comp_neg hB g4
  -- the middle part
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  set R : ℝ := max (max R₁ R₂) 0 with hR
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn (f := fun x => ‖ψ x‖ ^ 2) (hψc.norm.pow 2).continuousOn
  have hR0 : 0 ≤ R := le_max_right _ _
  refine ⟨A₁ + A₂ + |M| * Real.exp R, by positivity, fun x => ?_⟩
  have p1 := Real.exp_pos (-|x|)
  have p2 : 0 ≤ |M| * Real.exp R * Real.exp (-|x|) := by positivity
  have p3 : 0 ≤ A₁ * Real.exp (-|x|) := by positivity
  have p4 : 0 ≤ A₂ * Real.exp (-|x|) := by positivity
  rw [add_mul, add_mul]
  rcases le_or_gt |x| R with h3 | h3
  · have h4 := hM x (abs_le.1 h3)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h4
    have h5 : 1 ≤ Real.exp R * Real.exp (-|x|) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h6 : |M| ≤ |M| * (Real.exp R * Real.exp (-|x|)) := le_mul_of_one_le_right (abs_nonneg M) h5
    have h7 := le_abs_self M
    rw [← mul_assoc] at h6
    linarith
  · rcases le_or_gt 0 x with h4 | h4
    · rw [abs_of_nonneg h4] at h3 p1 p2 p3 p4 ⊢
      have := k1 x ((le_max_left _ _).trans ((le_max_left _ _).trans h3.le))
      linarith
    · rw [abs_of_neg h4] at h3 p1 p2 p3 p4 ⊢
      have h5 := k2 (-x) ((le_max_right _ _).trans ((le_max_left _ _).trans h3.le))
      rw [neg_neg] at h5 p2 p3 p4 ⊢
      linarith

/-- The derivative decays as well. -/
lemma dec_deriv {ψ ψ1 ψ2 : ℝ → ℂ} (h1 : ∀ x, HasDerivAt ψ (ψ1 x) x) (h2 : ∀ x, HasDerivAt ψ1 (ψ2 x) x) (hψ : Dec ψ) (hψ2 : Dec ψ2) : Dec ψ1 := fun k => by
  obtain ⟨C, hC, k1⟩ := hψ k
  obtain ⟨D, hD, k2⟩ := hψ2 k
  -- the weight changes at most by a constant on an interval of length one
  have hw : ∀ x t : ℝ, t ∈ Icc x (x + 1) → (om t)⁻¹ ^ k ≤ 4 ^ k * (om x)⁻¹ ^ k := fun x t ht => by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (inv_pos.2 (om_pos t)).le ?_ k
    refine (inv_om_le t x).trans ?_
    have h3 : om (t - x) ≤ 2 := by unfold om; nlinarith [ht.1, ht.2]
    have h4 := inv_pos.2 (om_pos x)
    nlinarith
  refine ⟨C * 4 ^ k + C + D * 4 ^ k, by positivity, fun x => ?_⟩
  have ho := inv_pos.2 (om_pos x)
  have hx1 : x ∈ Icc x (x + 1) := ⟨le_rfl, by linarith⟩
  have hx2 : x + 1 ∈ Icc x (x + 1) := ⟨by linarith, le_rfl⟩
  -- the first derivative changes little
  have h3 : ∀ t ∈ Icc x (x + 1), ‖ψ1 t - ψ1 x‖ ≤ D * 4 ^ k * (om x)⁻¹ ^ k := fun t ht => by
    have h4 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc x (x + 1)) (C := D * 4 ^ k * (om x)⁻¹ ^ k) (fun s _ => (h2 s).hasDerivWithinAt)
      (fun s hs => (k2 s).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw x s hs) hD)) (convex_Icc _ _) hx1 ht
    refine h4.trans (mul_le_of_le_one_right (by positivity) ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have h5 : ‖(ψ (x + 1) - ((x + 1 : ℝ) : ℂ) * ψ1 x) - (ψ x - (x : ℂ) * ψ1 x)‖ ≤ D * 4 ^ k * (om x)⁻¹ ^ k * ‖(x + 1) - x‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc x (x + 1)) (f := fun t : ℝ => ψ t - (t : ℂ) * ψ1 x) (f' := fun t => ψ1 t - ψ1 x) (fun t _ => ?_) h3 (convex_Icc _ _) hx1 hx2
    have h6 : HasDerivAt (fun t : ℝ => (t : ℂ) * ψ1 x) (1 * ψ1 x) t := (HasDerivAt.ofReal_comp (hasDerivAt_id t)).mul_const (ψ1 x)
    rw [one_mul] at h6
    exact ((h1 t).sub h6).hasDerivWithinAt
  rw [add_sub_cancel_left, norm_one, mul_one] at h5
  have h6 : ψ1 x = ψ (x + 1) - ψ x - ((ψ (x + 1) - ((x + 1 : ℝ) : ℂ) * ψ1 x) - (ψ x - (x : ℂ) * ψ1 x)) := by push_cast; ring
  rw [h6]
  refine (norm_sub_le _ _).trans ?_
  have h7 : ‖ψ (x + 1) - ψ x‖ ≤ C * 4 ^ k * (om x)⁻¹ ^ k + C * (om x)⁻¹ ^ k := by
    refine (norm_sub_le _ _).trans (add_le_add ((k1 _).trans ?_) (k1 x))
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw x _ hx2) hC
  calc ‖ψ (x + 1) - ψ x‖ + ‖(ψ (x + 1) - ((x + 1 : ℝ) : ℂ) * ψ1 x) - (ψ x - (x : ℂ) * ψ1 x)‖ ≤ (C * 4 ^ k * (om x)⁻¹ ^ k + C * (om x)⁻¹ ^ k) + D * 4 ^ k * (om x)⁻¹ ^ k := add_le_add h7 h5
    _ = _ := by ring

end Decay

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

/-! ### One step on smooth functions that decay -/

section Classes

/-- `n` times differentiable functions that decay, with their derivatives, faster than every power. -/
def Nic : ℕ → (ℝ → ℂ) → Prop
  | 0, f => Dec f ∧ Continuous f
  | n + 1, f => Dec f ∧ ∃ f' : ℝ → ℂ, (∀ x, HasDerivAt f (f' x) x) ∧ Nic n f'

/-- `n` times differentiable functions with polynomial bounds. -/
def Pc : ℕ → (ℝ → ℂ) → Prop
  | 0, p => Poly p ∧ Continuous p
  | n + 1, p => Poly p ∧ ∃ p' : ℝ → ℂ, (∀ x, HasDerivAt p (p' x) x) ∧ Pc n p'

lemma Nic.dec {n : ℕ} {f : ℝ → ℂ} (h : Nic n f) : Dec f := by cases n <;> exact h.1

lemma Nic.continuous {n : ℕ} {f : ℝ → ℂ} (h : Nic n f) : Continuous f := by
  cases n with
  | zero => exact h.2
  | succ n => obtain ⟨-, f', h1, -⟩ := h; exact continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt

lemma Pc.poly {n : ℕ} {p : ℝ → ℂ} (h : Pc n p) : Poly p := by cases n <;> exact h.1

lemma Pc.continuous {n : ℕ} {f : ℝ → ℂ} (h : Pc n f) : Continuous f := by
  cases n with
  | zero => exact h.2
  | succ n => obtain ⟨-, f', h1, -⟩ := h; exact continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt

lemma Nic.pred {n : ℕ} : ∀ {f : ℝ → ℂ}, Nic (n + 1) f → Nic n f := by
  induction n with
  | zero => intro f h; exact ⟨h.dec, h.continuous⟩
  | succ n ih => intro f h; obtain ⟨h0, f', h1, h2⟩ := h; exact ⟨h0, f', h1, ih h2⟩

lemma Pc.pred {n : ℕ} : ∀ {p : ℝ → ℂ}, Pc (n + 1) p → Pc n p := by
  induction n with
  | zero => intro f h; exact ⟨h.poly, h.continuous⟩
  | succ n ih => intro f h; obtain ⟨h0, f', h1, h2⟩ := h; exact ⟨h0, f', h1, ih h2⟩

lemma Nic.add {n : ℕ} : ∀ {f g : ℝ → ℂ}, Nic n f → Nic n g → Nic n fun x => f x + g x := by
  induction n with
  | zero => intro f g hf hg; exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  | succ n ih =>
    intro f g hf hg
    obtain ⟨h0, f', h1, h2⟩ := hf
    obtain ⟨k0, g', k1, k2⟩ := hg
    exact ⟨h0.add k0, _, fun x => (h1 x).add (k1 x), ih h2 k2⟩

lemma Nic.mul {n : ℕ} : ∀ {p f : ℝ → ℂ}, Pc n p → Nic n f → Nic n fun x => p x * f x := by
  induction n with
  | zero => intro p f hp hf; exact ⟨hf.1.poly_mul hp.1, hp.2.mul hf.2⟩
  | succ n ih =>
    intro p f hp hf
    have hp' := hp.pred
    have hf' := hf.pred
    obtain ⟨h0, p', h1, h2⟩ := hp
    obtain ⟨k0, f', k1, k2⟩ := hf
    exact ⟨k0.poly_mul h0, _, fun x => (h1 x).mul (k1 x), (ih h2 hf').add (ih hp' k2)⟩

lemma Pc.const (n : ℕ) : ∀ c : ℂ, Pc n fun _ => c := by
  induction n with
  | zero => intro c; exact ⟨Poly.const c, continuous_const⟩
  | succ n ih => intro c; exact ⟨Poly.const c, fun _ => 0, fun x => hasDerivAt_const x c, ih 0⟩

lemma Pc.add {n : ℕ} : ∀ {f g : ℝ → ℂ}, Pc n f → Pc n g → Pc n fun x => f x + g x := by
  induction n with
  | zero => intro f g hf hg; exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  | succ n ih =>
    intro f g hf hg
    obtain ⟨h0, f', h1, h2⟩ := hf
    obtain ⟨k0, g', k1, k2⟩ := hg
    exact ⟨h0.add k0, _, fun x => (h1 x).add (k1 x), ih h2 k2⟩

lemma Pc.mul {n : ℕ} : ∀ {p f : ℝ → ℂ}, Pc n p → Pc n f → Pc n fun x => p x * f x := by
  induction n with
  | zero => intro p f hp hf; exact ⟨hp.1.mul hf.1, hp.2.mul hf.2⟩
  | succ n ih =>
    intro p f hp hf
    have hp' := hp.pred
    have hf' := hf.pred
    obtain ⟨h0, p', h1, h2⟩ := hp
    obtain ⟨k0, f', k1, k2⟩ := hf
    exact ⟨h0.mul k0, _, fun x => (h1 x).mul (k1 x), (ih h2 hf').add (ih hp' k2)⟩

lemma Pc.id (n : ℕ) : Pc n fun x : ℝ => (x : ℂ) := by
  cases n with
  | zero => exact ⟨Poly.id, Complex.continuous_ofReal⟩
  | succ n => exact ⟨Poly.id, fun _ => 1, fun x => HasDerivAt.ofReal_comp (hasDerivAt_id x), Pc.const n 1⟩

lemma Nic.const_mul {n : ℕ} {f : ℝ → ℂ} (hf : Nic n f) (c : ℂ) : Nic n fun x => c * f x := Nic.mul (Pc.const n c) hf

lemma Nic.neg {n : ℕ} {f : ℝ → ℂ} (hf : Nic n f) : Nic n fun x => -f x := by simpa using hf.const_mul (-1)

lemma Nic.sub {n : ℕ} {f g : ℝ → ℂ} (hf : Nic n f) (hg : Nic n g) : Nic n fun x => f x - g x := by simpa [sub_eq_add_neg] using hf.add hg.neg

lemma Nic.zero (n : ℕ) : Nic n fun _ => 0 := by
  induction n with
  | zero => exact ⟨Dec.zero, continuous_const⟩
  | succ n ih => exact ⟨Dec.zero, fun _ => 0, fun x => hasDerivAt_const x 0, ih⟩

/-- Solutions of the equation `ψ'' = p ψ - r` are smooth if `ψ` and `ψ'` decay. -/
lemma nic_of_ode {p ψ ψ1 r : ℝ → ℂ} (hp : ∀ n, Pc n p) (hr : ∀ n, Nic n r) (h0 : Dec ψ) (h1 : Dec ψ1) (d0 : ∀ x, HasDerivAt ψ (ψ1 x) x) (d1 : ∀ x, HasDerivAt ψ1 (p x * ψ x - r x) x) (n : ℕ) :
    Nic n ψ ∧ Nic n ψ1 := by
  induction n with
  | zero => exact ⟨⟨h0, continuous_iff_continuousAt.2 fun x => (d0 x).continuousAt⟩, ⟨h1, continuous_iff_continuousAt.2 fun x => (d1 x).continuousAt⟩⟩
  | succ n ih => exact ⟨⟨h0, ψ1, d0, ih.2⟩, ⟨h1, _, d1, (Nic.mul (hp n) ih.1).sub (hr n)⟩⟩

end Classes

section Taylor

/-- A function that vanishes at `x` is bounded by the distance times the bound of its derivative. -/
lemma mvt_step {f f' : ℝ → ℂ} {x y c : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : f x = 0) (hb : ∀ t ∈ uIcc x y, ‖f' t‖ ≤ c) : ‖f y‖ ≤ c * |y - x| := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc x y) (fun t _ => (hf t).hasDerivWithinAt) hb (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rwa [h0, sub_zero, Real.norm_eq_abs] at h1

/-- The formula of Taylor with two terms. -/
lemma taylor_two {f f1 f2 : ℝ → ℂ} {x y M : ℝ} (h1 : ∀ t, HasDerivAt f (f1 t) t) (h2 : ∀ t, HasDerivAt f1 (f2 t) t) (hM : ∀ t ∈ uIcc x y, ‖f2 t‖ ≤ M) :
    ‖f y - f x - ((y - x : ℝ) : ℂ) * f1 x‖ ≤ M * |y - x| ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x left_mem_uIcc)
  have hle : ∀ t ∈ uIcc x y, |t - x| ≤ |y - x| := fun t ht => abs_sub_left_of_mem_uIcc ht
  have e1 : ∀ t ∈ uIcc x y, ‖f1 t - f1 x‖ ≤ M * |y - x| := fun t ht => by
    have h3 := mvt_step (f := fun s => f1 s - f1 x) (x := x) (y := t) (c := M) (fun s => (h2 s).sub_const _) (sub_self _) fun s hs => hM s (uIcc_subset_uIcc left_mem_uIcc ht hs)
    exact h3.trans (mul_le_mul_of_nonneg_left (hle t ht) hM0)
  have h3 := mvt_step (f := fun s => f s - f x - ((s - x : ℝ) : ℂ) * f1 x) (f' := fun s => f1 s - f1 x) (x := x) (y := y) (fun s => ?_) (by simp) e1
  · refine h3.trans (le_of_eq (by ring))
  · have h4 : HasDerivAt (fun s : ℝ => ((s - x : ℝ) : ℂ) * f1 x) (1 * f1 x) s := (HasDerivAt.ofReal_comp ((hasDerivAt_id s).sub_const x)).mul_const _
    rw [one_mul] at h4
    exact ((h1 s).sub_const _).sub h4

/-- The formula of Taylor with four terms. -/
lemma taylor_four {f f1 f2 f3 f4 : ℝ → ℂ} {x y M : ℝ} (h1 : ∀ t, HasDerivAt f (f1 t) t) (h2 : ∀ t, HasDerivAt f1 (f2 t) t) (h3 : ∀ t, HasDerivAt f2 (f3 t) t) (h4 : ∀ t, HasDerivAt f3 (f4 t) t)
    (hM : ∀ t ∈ uIcc x y, ‖f4 t‖ ≤ M) :
    ‖f y - f x - ((y - x : ℝ) : ℂ) * f1 x - (((y - x) ^ 2 / 2 : ℝ) : ℂ) * f2 x - (((y - x) ^ 3 / 6 : ℝ) : ℂ) * f3 x‖ ≤ M * |y - x| ^ 4 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x left_mem_uIcc)
  have hle : ∀ t ∈ uIcc x y, |t - x| ≤ |y - x| := fun t ht => abs_sub_left_of_mem_uIcc ht
  have hsub : ∀ t ∈ uIcc x y, uIcc x t ⊆ uIcc x y := fun t ht => uIcc_subset_uIcc left_mem_uIcc ht
  have d1 : ∀ (c : ℂ) (s : ℝ), HasDerivAt (fun s : ℝ => ((s - x : ℝ) : ℂ) * c) c s := fun c s => by
    have h := (HasDerivAt.ofReal_comp ((hasDerivAt_id s).sub_const x)).mul_const c
    simpa using h
  have d2 : ∀ (c : ℂ) (s : ℝ), HasDerivAt (fun s : ℝ => (((s - x) ^ 2 / 2 : ℝ) : ℂ) * c) (((s - x : ℝ) : ℂ) * c) s := fun c s => by
    have h0 : HasDerivAt (fun s : ℝ => (s - x) ^ 2 / 2) (s - x) s := by
      have h := (((hasDerivAt_id s).sub_const x).pow 2).div_const 2
      refine h.congr_deriv ?_; simp
    exact (HasDerivAt.ofReal_comp h0).mul_const c
  have d3 : ∀ (c : ℂ) (s : ℝ), HasDerivAt (fun s : ℝ => (((s - x) ^ 3 / 6 : ℝ) : ℂ) * c) ((((s - x) ^ 2 / 2 : ℝ) : ℂ) * c) s := fun c s => by
    have h0 : HasDerivAt (fun s : ℝ => (s - x) ^ 3 / 6) ((s - x) ^ 2 / 2) s := by
      have h := (((hasDerivAt_id s).sub_const x).pow 3).div_const 6
      refine h.congr_deriv ?_; simp; ring
    exact (HasDerivAt.ofReal_comp h0).mul_const c
  have e3 : ∀ t ∈ uIcc x y, ‖f3 t - f3 x‖ ≤ M * |y - x| := fun t ht => by
    have h := mvt_step (f := fun s => f3 s - f3 x) (x := x) (y := t) (c := M) (fun s => (h4 s).sub_const _) (sub_self _) fun s hs => hM s (hsub t ht hs)
    exact h.trans (mul_le_mul_of_nonneg_left (hle t ht) hM0)
  have e2 : ∀ t ∈ uIcc x y, ‖f2 t - f2 x - ((t - x : ℝ) : ℂ) * f3 x‖ ≤ M * |y - x| * |y - x| := fun t ht => by
    have h := mvt_step (f := fun s => f2 s - f2 x - ((s - x : ℝ) : ℂ) * f3 x) (f' := fun s => f3 s - f3 x) (x := x) (y := t) (c := M * |y - x|) (fun s => ((h3 s).sub_const _).sub (d1 _ s)) (by simp)
      fun s hs => e3 s (hsub t ht hs)
    exact h.trans (mul_le_mul_of_nonneg_left (hle t ht) (by positivity))
  have e1 : ∀ t ∈ uIcc x y, ‖f1 t - f1 x - ((t - x : ℝ) : ℂ) * f2 x - (((t - x) ^ 2 / 2 : ℝ) : ℂ) * f3 x‖ ≤ M * |y - x| * |y - x| * |y - x| := fun t ht => by
    have h := mvt_step (f := fun s => f1 s - f1 x - ((s - x : ℝ) : ℂ) * f2 x - (((s - x) ^ 2 / 2 : ℝ) : ℂ) * f3 x) (f' := fun s => f2 s - f2 x - ((s - x : ℝ) : ℂ) * f3 x) (x := x) (y := t) (c := M * |y - x| * |y - x|)
      (fun s => (((h2 s).sub_const _).sub (d1 _ s)).sub (d2 _ s)) (by simp) fun s hs => e2 s (hsub t ht hs)
    exact h.trans (mul_le_mul_of_nonneg_left (hle t ht) (by positivity))
  have h := mvt_step (f := fun s => f s - f x - ((s - x : ℝ) : ℂ) * f1 x - (((s - x) ^ 2 / 2 : ℝ) : ℂ) * f2 x - (((s - x) ^ 3 / 6 : ℝ) : ℂ) * f3 x)
    (f' := fun s => f1 s - f1 x - ((s - x : ℝ) : ℂ) * f2 x - (((s - x) ^ 2 / 2 : ℝ) : ℂ) * f3 x) (x := x) (y := y) (c := M * |y - x| * |y - x| * |y - x|)
    (fun s => ((((h1 s).sub_const _).sub (d1 _ s)).sub (d2 _ s)).sub (d3 _ s)) (by simp) e1
  exact h.trans (le_of_eq (by ring))

end Taylor

section Moments

/-- Second and fourth moments of the heat kernel with a weight. -/
lemma heat_moment_even {T : ℝ} (hT : 0 < T) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ T → ∀ δ : ℝ,
    heat s δ * |δ| ^ 2 * om δ ^ k ≤ C * s * heat (4 * s) δ ∧ heat s δ * |δ| ^ 4 * om δ ^ k ≤ C * s ^ 2 * heat (4 * s) δ := by
  obtain ⟨C, hC, h⟩ := exp_weight (c := 1 / (16 * T)) (by positivity) k
  refine ⟨2048 * C, by positivity, fun s hs hsT δ => ?_⟩
  have h0 := heat_nonneg (4 * s) δ
  have ho := om_pos δ
  have e0 : 1 / (16 * T) * δ ^ 2 ≤ δ ^ 2 / (16 * s) := by rw [one_div_mul_eq_div]; gcongr
  have e1 : om δ ^ k * Real.exp (-(2 * δ ^ 2 / (16 * s))) ≤ C := by
    refine le_trans ?_ (h δ)
    gcongr
    have : 0 ≤ δ ^ 2 / (16 * s) := by positivity
    calc 1 / (16 * T) * δ ^ 2 ≤ δ ^ 2 / (16 * s) := e0
      _ ≤ 2 * δ ^ 2 / (16 * s) := by rw [mul_div_assoc]; linarith
  -- `u ≤ e^u`
  have hexp : ∀ c : ℝ, 0 < c → δ ^ 2 * Real.exp (-(δ ^ 2 / c)) ≤ c := fun c hc => by
    have h1 : δ ^ 2 / c ≤ Real.exp (δ ^ 2 / c) := by linarith [Real.add_one_le_exp (δ ^ 2 / c)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hc] at h1; linarith
  have a1 := hexp (16 * s) (by positivity)
  have a2 : δ ^ 4 * Real.exp (-(δ ^ 2 / (16 * s))) ≤ (32 * s) ^ 2 := by
    have h1 := hexp (32 * s) (by positivity)
    have h2 : δ ^ 4 * Real.exp (-(δ ^ 2 / (16 * s))) = (δ ^ 2 * Real.exp (-(δ ^ 2 / (32 * s)))) ^ 2 := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 1; · ring
      · congr 1; field_simp; ring
    rw [h2]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hsplit : Real.exp (-(3 * δ ^ 2 / (16 * s))) = Real.exp (-(δ ^ 2 / (16 * s))) * Real.exp (-(2 * δ ^ 2 / (16 * s))) := by
    rw [← Real.exp_add]; congr 1; ring
  have p1 := Real.exp_pos (-(δ ^ 2 / (16 * s)))
  have p2 := Real.exp_pos (-(2 * δ ^ 2 / (16 * s)))
  have a4 : |δ| ^ 4 = δ ^ 4 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
  rw [heat_four hs, hsplit, a4, sq_abs]
  constructor
  · calc 2 * heat (4 * s) δ * (Real.exp (-(δ ^ 2 / (16 * s))) * Real.exp (-(2 * δ ^ 2 / (16 * s)))) * δ ^ 2 * om δ ^ k
        = 2 * heat (4 * s) δ * ((δ ^ 2 * Real.exp (-(δ ^ 2 / (16 * s)))) * (om δ ^ k * Real.exp (-(2 * δ ^ 2 / (16 * s))))) := by ring
      _ ≤ 2 * heat (4 * s) δ * ((16 * s) * C) := by gcongr
      _ ≤ 2048 * C * s * heat (4 * s) δ := by nlinarith [mul_nonneg (mul_nonneg h0 hC) hs.le]
  · calc 2 * heat (4 * s) δ * (Real.exp (-(δ ^ 2 / (16 * s))) * Real.exp (-(2 * δ ^ 2 / (16 * s)))) * δ ^ 4 * om δ ^ k
        = 2 * heat (4 * s) δ * ((δ ^ 4 * Real.exp (-(δ ^ 2 / (16 * s)))) * (om δ ^ k * Real.exp (-(2 * δ ^ 2 / (16 * s))))) := by ring
      _ ≤ 2 * heat (4 * s) δ * ((32 * s) ^ 2 * C) := by gcongr
      _ = _ := by ring

lemma integrable_heat {s : ℝ} (hs : 0 < s) (x : ℝ) : Integrable fun y => heat s (y - x) := by
  refine ⟨((continuous_heat s).comp (continuous_id.sub continuous_const)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h1 : ∀ y, ‖heat s (y - x)‖ₑ = ENNReal.ofReal (heat s (y - x)) := fun y => by rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (heat_nonneg _ _)]
  simp only [h1]
  rw [lintegral_heat_sub hs]; exact ENNReal.one_lt_top

lemma integral_heat {s : ℝ} (hs : 0 < s) (x : ℝ) : ∫ y, heat s (y - x) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => heat_nonneg _ _) (integrable_heat hs x).aestronglyMeasurable, lintegral_heat_sub hs, ENNReal.toReal_one]

/-- An integral with a heat kernel as majorant. -/
lemma norm_integral_le_heat {F : ℝ → ℂ} {s x c : ℝ} (hs : 0 < s) (h : ∀ y, ‖F y‖ ≤ c * heat s (y - x)) : ‖∫ y, F y‖ ≤ c := by
  have h1 := norm_integral_le_of_norm_le ((integrable_heat hs x).const_mul c) (Eventually.of_forall h)
  rwa [integral_const_mul, integral_heat hs, mul_one] at h1

/-- The moments of the heat kernel. -/
lemma heat_moments {s : ℝ} (hs : 0 < s) (x : ℝ) : (∀ j : ℕ, j ≤ 4 → Integrable fun y => heat s (y - x) * (y - x) ^ j) ∧ ∫ y, heat s (y - x) * (y - x) = 0 ∧ ∫ y, heat s (y - x) * (y - x) ^ 3 = 0 ∧
    ∫ y, heat s (y - x) * (y - x) ^ 2 = 2 * s := by
  obtain ⟨C, hC, h1⟩ := heat_moment hs 2
  have hint0 : ∀ j : ℕ, j ≤ 4 → Integrable fun δ => heat s δ * δ ^ j := fun j hj => by
    have h2 : Integrable fun δ => heat (4 * s) δ := by simpa using integrable_heat (show 0 < 4 * s by positivity) 0
    refine (h2.const_mul C).mono' ((continuous_heat s).mul (continuous_id.pow j)).aestronglyMeasurable (Eventually.of_forall fun δ => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (heat_nonneg _ _), norm_pow, Real.norm_eq_abs]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (heat_nonneg _ _)) (h1 s hs le_rfl δ).1
    have h3 : |δ| ≤ om δ := by rw [om]; nlinarith [sq_abs δ, sq_nonneg (|δ| - 1), abs_nonneg δ]
    have h4 : 1 ≤ om δ := one_le_om δ
    have h5 : δ ^ 2 ≤ om δ := by rw [om]; linarith
    interval_cases j
    · rw [pow_zero]; exact one_le_pow₀ h4
    · rw [pow_one]; nlinarith
    · rw [sq_abs]; nlinarith
    · calc |δ| ^ 3 = |δ| * δ ^ 2 := by rw [pow_succ', sq_abs]
        _ ≤ om δ * om δ := mul_le_mul h3 h5 (sq_nonneg _) (om_pos δ).le
        _ = _ := by ring
    · calc |δ| ^ 4 = δ ^ 2 * δ ^ 2 := by rw [show 4 = 2 + 2 by norm_num, pow_add, sq_abs]
        _ ≤ om δ * om δ := mul_le_mul h5 h5 (sq_nonneg _) (om_pos δ).le
        _ = _ := by ring
  have hshift : ∀ j : ℕ, ∫ y, heat s (y - x) * (y - x) ^ j = ∫ δ, heat s δ * δ ^ j := fun j => integral_sub_right_eq_self (fun δ => heat s δ * δ ^ j) x
  have hodd : ∀ j : ℕ, Odd j → ∫ δ, heat s δ * δ ^ j = 0 := fun j hj => by
    have h2 := integral_neg_eq_self (fun δ => heat s δ * δ ^ j) volume
    have h3 : ∀ δ, heat s (-δ) * (-δ) ^ j = -(heat s δ * δ ^ j) := fun δ => by rw [heat_neg, hj.neg_pow]; ring
    simp only [h3, integral_neg] at h2
    linarith
  refine ⟨fun j hj => (hint0 j hj).comp_sub_right x, ?_, ?_, ?_⟩
  · have h2 := hshift 1
    simp only [pow_one] at h2
    rw [h2]; simpa using hodd 1 odd_one
  · rw [hshift 3]; exact hodd 3 (by decide)
  · rw [hshift 2]
    -- the derivative of `δ heat s δ`
    have h2 : ∀ δ, HasDerivAt (fun δ => δ * heat s δ) (heat s δ - 1 / (2 * s) * (heat s δ * δ ^ 2)) δ := fun δ => by
      have e1 : HasDerivAt (fun δ : ℝ => -(δ ^ 2 / (4 * s))) (-(2 * δ / (4 * s))) δ := by
        have := (((hasDerivAt_id δ).pow 2).div_const (4 * s)).neg
        refine this.congr_deriv ?_; simp
      have e2 : HasDerivAt (heat s) (heat s δ * -(2 * δ / (4 * s))) δ := by
        have := e1.exp.const_mul (Real.sqrt (1 / (4 * Real.pi * s)))
        refine this.congr_deriv ?_
        rw [heat]; ring
      refine ((hasDerivAt_id δ).mul e2).congr_deriv ?_
      simp only [id]; field_simp; ring
    have i0 := hint0 0 (by norm_num)
    have i1 := hint0 1 (by norm_num)
    have i2 := hint0 2 (by norm_num)
    simp only [pow_zero, mul_one, pow_one] at i0 i1
    have h3 := integral_eq_zero_of_hasDerivAt_of_integrable h2 (i0.sub (i2.const_mul _)) (by simpa [mul_comm] using i1)
    rw [integral_sub i0 (i2.const_mul _), integral_const_mul] at h3
    have h4 : ∫ δ, heat s δ = 1 := by simpa using integral_heat hs 0
    rw [h4] at h3
    field_simp at h3
    linarith

end Moments

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

/-! ### One step is `1 - ε H` up to second order -/

section Average

lemma int_sub3 {a b c : ℝ → ℂ} (ha : Integrable a) (hb : Integrable b) (hc : Integrable c) : ∫ y, (a y - b y - c y) = (∫ y, a y) - (∫ y, b y) - ∫ y, c y := by
  have h1 : Integrable fun y => a y - b y := ha.sub hb
  rw [integral_sub h1 hc, integral_sub ha hb]

lemma int_sub5 {a b c d e : ℝ → ℂ} (ha : Integrable a) (hb : Integrable b) (hc : Integrable c) (hd : Integrable d) (he : Integrable e) :
    ∫ y, (a y - b y - c y - d y - e y) = (∫ y, a y) - (∫ y, b y) - (∫ y, c y) - (∫ y, d y) - ∫ y, e y := by
  have h1 : Integrable fun y => a y - b y - c y := (ha.sub hb).sub hc
  have h2 : Integrable fun y => a y - b y - c y - d y := h1.sub hd
  rw [integral_sub h2 he, integral_sub h1 hd, int_sub3 ha hb hc]

lemma int_sub_add {a b c : ℝ → ℂ} (ha : Integrable a) (hb : Integrable b) (hc : Integrable c) : ∫ y, (a y - b y + c y) = (∫ y, a y) - (∫ y, b y) + ∫ y, c y := by
  have h1 : Integrable fun y => a y - b y := ha.sub hb
  rw [integral_add h1 hc, integral_sub ha hb]

/-- The weight between two points. -/
lemma weight_segment {x y t : ℝ} (ht : t ∈ uIcc x y) (k : ℕ) : (om t)⁻¹ ^ k ≤ 2 ^ k * om (y - x) ^ k * (om x)⁻¹ ^ k := by
  rw [← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (inv_pos.2 (om_pos t)).le ((inv_om_le t x).trans ?_) k
  have h1 := abs_sub_left_of_mem_uIcc ht
  have h2 : om (t - x) ≤ om (y - x) := by
    unfold om; have := sq_le_sq.2 h1; linarith
  have h3 := inv_pos.2 (om_pos x)
  gcongr

lemma integrable_heat_mul {g : ℝ → ℂ} (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) {s : ℝ} (hs : 0 < s) (x : ℝ) : Integrable fun y => (heat s (y - x) : ℂ) * g y := by
  refine ((integrable_heat hs x).mul_const M).mono' ((Complex.continuous_ofReal.comp ((continuous_heat s).comp (continuous_id.sub continuous_const))).mul hg).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heat_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hM y) (heat_nonneg _ _)

/-- An average with the heat kernel keeps the decay. -/
lemma avg_weight {T : ℝ} (hT : 0 < T) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ T → ∀ (g : ℝ → ℂ) (c : ℝ), 0 ≤ c → (∀ y, ‖g y‖ ≤ c * (om y)⁻¹ ^ k) → ∀ x,
    ‖∫ y, (heat s (y - x) : ℂ) * g y‖ ≤ C * c * (om x)⁻¹ ^ k := by
  obtain ⟨C, hC, h1⟩ := heat_moment hT k
  refine ⟨2 ^ k * C, by positivity, fun s hs hsT g c hc hg x => ?_⟩
  refine norm_integral_le_heat (s := 4 * s) (x := x) (by positivity) fun y => ?_
  have ho := inv_pos.2 (om_pos x)
  have h2 := heat_nonneg s (y - x)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2]
  calc heat s (y - x) * ‖g y‖ ≤ heat s (y - x) * (c * (2 ^ k * om (y - x) ^ k * (om x)⁻¹ ^ k)) := by
        gcongr; exact (hg y).trans (mul_le_mul_of_nonneg_left (weight_segment right_mem_uIcc k) hc)
    _ = 2 ^ k * c * (om x)⁻¹ ^ k * (heat s (y - x) * om (y - x) ^ k) := by ring
    _ ≤ 2 ^ k * c * (om x)⁻¹ ^ k * (C * heat (4 * s) (y - x)) := mul_le_mul_of_nonneg_left (h1 s hs hsT _).1 (by positivity)
    _ = _ := by ring

/-- The average of a function with a second derivative. -/
lemma heat_second {T : ℝ} (hT : 0 < T) {f f1 f2 : ℝ → ℂ} (h1 : ∀ t, HasDerivAt f (f1 t) t) (h2 : ∀ t, HasDerivAt f1 (f2 t) t) (hf : Dec f) (hf2 : Dec f2) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ T → ∀ x, ‖(∫ y, (heat s (y - x) : ℂ) * f y) - f x‖ ≤ C * s * (om x)⁻¹ ^ k := by
  obtain ⟨C, hC, m1⟩ := heat_moment_even hT k
  obtain ⟨D, hD, m2⟩ := hf2 k
  obtain ⟨M, hM⟩ := hf.continuous_bound
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  refine ⟨D * 2 ^ k * C, by positivity, fun s hs hsT x => ?_⟩
  obtain ⟨i0, i1, -, -⟩ := heat_moments hs x
  have ho := inv_pos.2 (om_pos x)
  -- the linear term has no average
  have e1 : (∫ y, (heat s (y - x) : ℂ) * f y) - f x = ∫ y, (heat s (y - x) : ℂ) * (f y - f x - ((y - x : ℝ) : ℂ) * f1 x) := by
    have j0 := integrable_heat_mul hfc hM hs x
    have j1 : Integrable fun y => ((heat s (y - x) : ℝ) : ℂ) * f x := (integrable_heat hs x).ofReal.mul_const _
    have j2 : Integrable fun y => ((heat s (y - x) * (y - x) : ℝ) : ℂ) * f1 x := by
      have := (i0 1 (by norm_num)).ofReal (𝕜 := ℂ)
      simp only [pow_one] at this
      exact this.mul_const _
    have e2 : (fun y => (heat s (y - x) : ℂ) * (f y - f x - ((y - x : ℝ) : ℂ) * f1 x)) = fun y => (heat s (y - x) : ℂ) * f y - ((heat s (y - x) : ℝ) : ℂ) * f x - ((heat s (y - x) * (y - x) : ℝ) : ℂ) * f1 x := by
      funext y; push_cast; ring
    rw [e2, int_sub3 j0 j1 j2, integral_mul_const, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, integral_heat hs, i1]
    simp
  rw [e1]
  refine norm_integral_le_heat (s := 4 * s) (x := x) (by positivity) fun y => ?_
  have h3 := heat_nonneg s (y - x)
  have hod := om_pos (y - x)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3]
  have h4 := taylor_two (x := x) (y := y) h1 h2 (M := D * (2 ^ k * om (y - x) ^ k * (om x)⁻¹ ^ k)) fun t ht => (m2 t).trans (mul_le_mul_of_nonneg_left (weight_segment ht k) hD)
  calc heat s (y - x) * ‖f y - f x - ((y - x : ℝ) : ℂ) * f1 x‖ ≤ heat s (y - x) * (D * (2 ^ k * om (y - x) ^ k * (om x)⁻¹ ^ k) * |y - x| ^ 2) := by gcongr
    _ = D * 2 ^ k * (om x)⁻¹ ^ k * (heat s (y - x) * |y - x| ^ 2 * om (y - x) ^ k) := by ring
    _ ≤ D * 2 ^ k * (om x)⁻¹ ^ k * (C * s * heat (4 * s) (y - x)) := mul_le_mul_of_nonneg_left (m1 s hs hsT _).1 (by positivity)
    _ = _ := by ring

/-- The average of a function with four derivatives. -/
lemma heat_fourth {T : ℝ} (hT : 0 < T) {f f1 f2 f3 f4 : ℝ → ℂ} (h1 : ∀ t, HasDerivAt f (f1 t) t) (h2 : ∀ t, HasDerivAt f1 (f2 t) t) (h3 : ∀ t, HasDerivAt f2 (f3 t) t) (h4 : ∀ t, HasDerivAt f3 (f4 t) t)
    (hf : Dec f) (hf4 : Dec f4) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ T → ∀ x, ‖(∫ y, (heat s (y - x) : ℂ) * f y) - f x - (s : ℂ) * f2 x‖ ≤ C * s ^ 2 * (om x)⁻¹ ^ k := by
  obtain ⟨C, hC, m1⟩ := heat_moment_even hT k
  obtain ⟨D, hD, m2⟩ := hf4 k
  obtain ⟨M, hM⟩ := hf.continuous_bound
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  refine ⟨D * 2 ^ k * C, by positivity, fun s hs hsT x => ?_⟩
  obtain ⟨i0, i1, i3, i2⟩ := heat_moments hs x
  have ho := inv_pos.2 (om_pos x)
  have e1 : (∫ y, (heat s (y - x) : ℂ) * f y) - f x - (s : ℂ) * f2 x = ∫ y, (heat s (y - x) : ℂ) * (f y - f x - ((y - x : ℝ) : ℂ) * f1 x - (((y - x) ^ 2 / 2 : ℝ) : ℂ) * f2 x - (((y - x) ^ 3 / 6 : ℝ) : ℂ) * f3 x) := by
    have j0 := integrable_heat_mul hfc hM hs x
    have j1 : Integrable fun y => ((heat s (y - x) : ℝ) : ℂ) * f x := (integrable_heat hs x).ofReal.mul_const _
    have j2 : Integrable fun y => ((heat s (y - x) * (y - x) : ℝ) : ℂ) * f1 x := by
      have := (i0 1 (by norm_num)).ofReal (𝕜 := ℂ)
      simp only [pow_one] at this
      exact this.mul_const _
    have j3 : Integrable fun y => ((heat s (y - x) * (y - x) ^ 2 : ℝ) : ℂ) * (f2 x / 2) := (i0 2 (by norm_num)).ofReal.mul_const _
    have j4 : Integrable fun y => ((heat s (y - x) * (y - x) ^ 3 : ℝ) : ℂ) * (f3 x / 6) := (i0 3 (by norm_num)).ofReal.mul_const _
    have e2 : (fun y => (heat s (y - x) : ℂ) * (f y - f x - ((y - x : ℝ) : ℂ) * f1 x - (((y - x) ^ 2 / 2 : ℝ) : ℂ) * f2 x - (((y - x) ^ 3 / 6 : ℝ) : ℂ) * f3 x)) =
        fun y => (heat s (y - x) : ℂ) * f y - ((heat s (y - x) : ℝ) : ℂ) * f x - ((heat s (y - x) * (y - x) : ℝ) : ℂ) * f1 x - ((heat s (y - x) * (y - x) ^ 2 : ℝ) : ℂ) * (f2 x / 2) -
          ((heat s (y - x) * (y - x) ^ 3 : ℝ) : ℂ) * (f3 x / 6) := by
      funext y; push_cast; ring
    rw [e2, int_sub5 j0 j1 j2 j3 j4, integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal, integral_heat hs, i1, i2, i3]
    push_cast; ring
  rw [e1]
  refine norm_integral_le_heat (s := 4 * s) (x := x) (by positivity) fun y => ?_
  have h5 := heat_nonneg s (y - x)
  have hod := om_pos (y - x)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h5]
  have h6 := taylor_four (x := x) (y := y) h1 h2 h3 h4 (M := D * (2 ^ k * om (y - x) ^ k * (om x)⁻¹ ^ k)) fun t ht => (m2 t).trans (mul_le_mul_of_nonneg_left (weight_segment ht k) hD)
  calc _ ≤ heat s (y - x) * (D * (2 ^ k * om (y - x) ^ k * (om x)⁻¹ ^ k) * |y - x| ^ 4) := mul_le_mul_of_nonneg_left h6 h5
    _ = D * 2 ^ k * (om x)⁻¹ ^ k * (heat s (y - x) * |y - x| ^ 4 * om (y - x) ^ k) := by ring
    _ ≤ D * 2 ^ k * (om x)⁻¹ ^ k * (C * s ^ 2 * heat (4 * s) (y - x)) := mul_le_mul_of_nonneg_left (m1 s hs hsT _).2 (by positivity)
    _ = _ := by ring

/-- The exponential function up to the second order. -/
lemma norm_exp_sub_one_sub {z : ℂ} {M : ℝ} (hM : 0 ≤ M) (hz : z.re ≤ M) : ‖Complex.exp z - 1‖ ≤ Real.exp M * ‖z‖ ∧ ‖Complex.exp z - 1 - z‖ ≤ Real.exp M * ‖z‖ ^ 2 := by
  have h1 : ∀ v : ℂ, v.re ≤ M → ‖Complex.exp v - 1‖ ≤ Real.exp M * ‖v‖ := fun v hv => by
    have h := norm_exp_sub_le (a := v) (b := 0) hv (by simpa using hM)
    rwa [Complex.exp_zero, sub_zero] at h
  refine ⟨h1 z hz, ?_⟩
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := segment ℝ (0 : ℂ) z) (f := fun v => Complex.exp v - v) (f' := fun v => Complex.exp v - 1) (C := Real.exp M * ‖z‖)
    (fun v _ => ((Complex.hasDerivAt_exp v).sub (hasDerivAt_id v)).hasDerivWithinAt) (fun v hv => ?_) (convex_segment 0 z) (left_mem_segment ℝ 0 z) (right_mem_segment ℝ 0 z)
  · have h3 : Complex.exp z - z - (Complex.exp 0 - 0) = Complex.exp z - 1 - z := by rw [Complex.exp_zero]; ring
    rw [h3, sub_zero] at h2
    exact h2.trans (le_of_eq (by ring))
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
    have hb1 : b ≤ 1 := by linarith
    have h4 : ‖a • (0 : ℂ) + b • z‖ ≤ ‖z‖ := by
      rw [smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]; exact mul_le_of_le_one_left (norm_nonneg z) hb1
    have h5 : (a • (0 : ℂ) + b • z).re ≤ M := by
      rw [smul_zero, zero_add, Complex.real_smul, Complex.re_ofReal_mul]
      rcases le_or_gt 0 z.re with h6 | h6
      · calc b * z.re ≤ 1 * z.re := by gcongr
          _ ≤ M := by linarith
      · nlinarith [mul_nonneg hb (neg_nonneg.2 h6.le)]
    exact (h1 _ h5).trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos M).le)

end Average

section OneStep

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

/-- The differential operator `-d²/dx² + V`. -/
noncomputable def Hop (V : ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ := -deriv (deriv f) x + V x * f x

lemma Nic.chain {f : ℝ → ℂ} {n : ℕ} (h : Nic (n + 1) f) : (∀ x, HasDerivAt f (deriv f x) x) ∧ Nic n (deriv f) := by
  obtain ⟨-, f', h1, h2⟩ := h
  have h3 : deriv f = f' := funext fun x => (h1 x).deriv
  rw [h3]; exact ⟨h1, h2⟩

lemma nic_Hop {n : ℕ} (hV : ∀ n, Pc n V) {f : ℝ → ℂ} (h : Nic (n + 2) f) : Nic n (Hop V f) :=
  h.chain.2.chain.2.neg.add (Nic.mul (hV n) h.pred.pred)

/-- **One step of the discretized path integral is `1 - ε H` up to second order**, on smooth functions that decay. -/
theorem one_step (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : Nic 4 f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ T → ∀ x,
    ‖(∫ y, bk V ε x y * f y) - (f x - (ε : ℂ) * Hop V f x)‖ ≤ C * ε ^ 2 * (om x)⁻¹ ^ 2 := by
  have hC₀ := h.hC₀
  -- the derivatives
  obtain ⟨d1, n1⟩ := hf.chain
  obtain ⟨d2, n2⟩ := n1.chain
  obtain ⟨d3, n3⟩ := n2.chain
  obtain ⟨d4, n4⟩ := n3.chain
  have hVf : Nic 2 fun x => V x * f x := Nic.mul (hV 2) hf.pred.pred
  obtain ⟨g1, m1⟩ := hVf.chain
  obtain ⟨g2, m2⟩ := m1.chain
  obtain ⟨A₁, hA₁, a1⟩ := heat_fourth hT d1 d2 d3 d4 hf.dec n4.dec 2
  obtain ⟨A₂, hA₂, a2⟩ := heat_second hT g1 g2 hVf.dec m2.dec 2
  obtain ⟨A₃, hA₃, a3⟩ := avg_weight hT 2
  -- functions that enter the errors
  have hV2f : Dec fun x => V x * (V x * f x) := (hVf.dec).poly_mul (hV 0).poly
  obtain ⟨D₁, hD₁, b1⟩ := hV2f 2
  obtain ⟨D₂, hD₂, b2⟩ := (n2.dec.poly_mul (hV 0).poly) 2
  set c := Real.exp (T * C₀) with hc
  have hc0 : 0 < c := Real.exp_pos _
  refine ⟨c * (A₁ + A₂ + A₃ * (c * D₁)) + c * D₁ + c * (D₂ + D₁), by positivity, fun ε hε hεT x => ?_⟩
  have ho := inv_pos.2 (om_pos x)
  set z : ℝ → ℂ := fun y => -((ε / 2 : ℝ) * V y) with hz
  have hzre : ∀ y, (z y).re ≤ T * C₀ := fun y => by
    rw [hz]; beta_reduce
    rw [Complex.neg_re, Complex.re_ofReal_mul]
    have l1 := h.lower y
    have l2 : 0 ≤ w ^ 2 * y ^ 2 := by positivity
    have l3 : ε / 2 * C₀ ≤ T * C₀ := by gcongr; linarith
    nlinarith
  have hTC : 0 ≤ T * C₀ := by positivity
  have hzn : ∀ y, ‖z y‖ = ε / 2 * ‖V y‖ := fun y => by
    rw [hz]; beta_reduce
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  -- the remainder of the inner exponential
  set ρ : ℝ → ℂ := fun y => (Complex.exp (z y) - 1 - z y) * f y with hρ
  have hρb : ∀ y, ‖ρ y‖ ≤ (ε ^ 2 * (c * D₁)) * (om y)⁻¹ ^ 2 := fun y => by
    rw [hρ]; beta_reduce
    rw [norm_mul]
    have e1 := (norm_exp_sub_one_sub hTC (hzre y)).2
    have e2 := b1 y
    rw [norm_mul, norm_mul] at e2
    calc ‖Complex.exp (z y) - 1 - z y‖ * ‖f y‖ ≤ (c * ‖z y‖ ^ 2) * ‖f y‖ := by gcongr
      _ = ε ^ 2 / 4 * c * (‖V y‖ * (‖V y‖ * ‖f y‖)) := by rw [hzn]; ring
      _ ≤ ε ^ 2 / 4 * c * (D₁ * (om y)⁻¹ ^ 2) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ ε ^ 2 * c * (D₁ * (om y)⁻¹ ^ 2) := by have := inv_pos.2 (om_pos y); positivity
          linarith
  have hVc : Continuous V := h.cont
  have hfc := hf.continuous
  obtain ⟨M₁, hM₁⟩ := hf.dec.continuous_bound
  obtain ⟨M₂, hM₂⟩ := hVf.dec.continuous_bound
  have hρc : Continuous ρ := by
    have hzc : Continuous z := (continuous_const.mul hVc).neg
    exact ((Complex.continuous_exp.comp hzc).sub continuous_const |>.sub hzc).mul hfc
  have hρM : ∀ y, ‖ρ y‖ ≤ ε ^ 2 * (c * D₁) := fun y => (hρb y).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (inv_pos.2 (om_pos y)).le (inv_le_one_of_one_le₀ (one_le_om y))))
  -- the inner average
  set I : ℂ := ∫ y, (heat ε (y - x) : ℂ) * (Complex.exp (z y) * f y) with hI
  have hIe : I = (∫ y, (heat ε (y - x) : ℂ) * f y) - ((ε / 2 : ℝ) : ℂ) * (∫ y, (heat ε (y - x) : ℂ) * (V y * f y)) + ∫ y, (heat ε (y - x) : ℂ) * ρ y := by
    have j1 := integrable_heat_mul hfc hM₁ hε x
    have hVfc : Continuous fun y => V y * f y := hVc.mul hfc
    have j2 : Integrable fun y => ((ε / 2 : ℝ) : ℂ) * ((heat ε (y - x) : ℂ) * (V y * f y)) := (integrable_heat_mul hVfc hM₂ hε x).const_mul (((ε / 2 : ℝ) : ℂ))
    have j3 := integrable_heat_mul hρc hρM hε x
    rw [← integral_const_mul, ← int_sub_add j1 j2 j3, hI]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [hρ, hz]; beta_reduce; ring
  set P : ℂ := f x + (ε : ℂ) * deriv (deriv f) x - ((ε / 2 : ℝ) : ℂ) * (V x * f x) with hP
  have hIP : ‖I - P‖ ≤ (A₁ + A₂ + A₃ * (c * D₁)) * ε ^ 2 * (om x)⁻¹ ^ 2 := by
    have e1 := a1 ε hε hεT x
    have e2 := a2 ε hε hεT x
    have e3 := a3 ε hε hεT ρ _ (by positivity) hρb x
    have e4 : I - P = ((∫ y, (heat ε (y - x) : ℂ) * f y) - f x - (ε : ℂ) * deriv (deriv f) x) - ((ε / 2 : ℝ) : ℂ) * ((∫ y, (heat ε (y - x) : ℂ) * (V y * f y)) - V x * f x) + ∫ y, (heat ε (y - x) : ℂ) * ρ y := by
      rw [hIe, hP]; ring
    rw [e4]
    refine (norm_add_le _ _).trans ?_
    have e5 : ‖((ε / 2 : ℝ) : ℂ) * ((∫ y, (heat ε (y - x) : ℂ) * (V y * f y)) - V x * f x)‖ ≤ ε / 2 * (A₂ * ε * (om x)⁻¹ ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left e2 (by positivity)
    have e6 : 0 ≤ A₂ * ε ^ 2 * (om x)⁻¹ ^ 2 := by positivity
    calc _ ≤ (A₁ * ε ^ 2 * (om x)⁻¹ ^ 2 + ε / 2 * (A₂ * ε * (om x)⁻¹ ^ 2)) + A₃ * (ε ^ 2 * (c * D₁)) * (om x)⁻¹ ^ 2 := add_le_add ((norm_sub_le _ _).trans (add_le_add e1 e5)) e3
      _ ≤ _ := by nlinarith
  -- the outer exponential
  have hfac : ∫ y, bk V ε x y * f y = Complex.exp (z x) * I := by
    rw [hI, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    have e1 : -((ε / 2 : ℝ) * (V x + V y)) = z x + z y := by rw [hz]; beta_reduce; ring
    rw [bk, e1, Complex.exp_add]; ring
  have q1 := norm_exp_sub_one_sub hTC (hzre x)
  have q2 : ‖Complex.exp (z x)‖ ≤ c := by rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (hzre x)
  have hfin : (∫ y, bk V ε x y * f y) - (f x - (ε : ℂ) * Hop V f x) = Complex.exp (z x) * (I - P) + (Complex.exp (z x) - 1 - z x) * f x +
      (Complex.exp (z x) - 1) * ((ε : ℂ) * deriv (deriv f) x - ((ε / 2 : ℝ) : ℂ) * (V x * f x)) := by
    have e1 : z x = -(((ε / 2 : ℝ) : ℂ) * V x) := rfl
    rw [hfac, Hop, hP]
    generalize Complex.exp (z x) = e
    rw [e1]; push_cast; ring
  rw [hfin]
  have t1 : ‖Complex.exp (z x) * (I - P)‖ ≤ c * ((A₁ + A₂ + A₃ * (c * D₁)) * ε ^ 2 * (om x)⁻¹ ^ 2) := by rw [norm_mul]; exact mul_le_mul q2 hIP (norm_nonneg _) hc0.le
  have b1' := b1 x
  have b2' := b2 x
  rw [norm_mul, norm_mul] at b1'
  rw [norm_mul] at b2'
  have t2 : ‖(Complex.exp (z x) - 1 - z x) * f x‖ ≤ c * D₁ * ε ^ 2 * (om x)⁻¹ ^ 2 := by
    refine (hρb x).trans (le_of_eq (by ring))
  have t3 : ‖(Complex.exp (z x) - 1) * ((ε : ℂ) * deriv (deriv f) x - ((ε / 2 : ℝ) : ℂ) * (V x * f x))‖ ≤ c * (D₂ + D₁) * ε ^ 2 * (om x)⁻¹ ^ 2 := by
    rw [norm_mul]
    have e1 : ‖(ε : ℂ) * deriv (deriv f) x - ((ε / 2 : ℝ) : ℂ) * (V x * f x)‖ ≤ ε * ‖deriv (deriv f) x‖ + ε / 2 * (‖V x‖ * ‖f x‖) := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε, abs_of_pos (show 0 < ε / 2 by positivity)]
    calc ‖Complex.exp (z x) - 1‖ * _ ≤ (c * (ε / 2 * ‖V x‖)) * (ε * ‖deriv (deriv f) x‖ + ε / 2 * (‖V x‖ * ‖f x‖)) := by
          refine mul_le_mul ?_ e1 (norm_nonneg _) (by positivity)
          rw [← hzn]; exact q1.1
      _ = c * ε ^ 2 * (1 / 2 * (‖V x‖ * ‖deriv (deriv f) x‖) + 1 / 4 * (‖V x‖ * (‖V x‖ * ‖f x‖))) := by ring
      _ ≤ c * ε ^ 2 * (1 / 2 * (D₂ * (om x)⁻¹ ^ 2) + 1 / 4 * (D₁ * (om x)⁻¹ ^ 2)) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ c * ε ^ 2 * (D₂ * (om x)⁻¹ ^ 2) := by positivity
          have : 0 ≤ c * ε ^ 2 * (D₁ * (om x)⁻¹ ^ 2) := by positivity
          nlinarith
  calc _ ≤ c * ((A₁ + A₂ + A₃ * (c * D₁)) * ε ^ 2 * (om x)⁻¹ ^ 2) + c * D₁ * ε ^ 2 * (om x)⁻¹ ^ 2 + c * (D₂ + D₁) * ε ^ 2 * (om x)⁻¹ ^ 2 :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)
    _ = _ := by ring

end OneStep

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped Convolution ContDiff

namespace KernelOp

/-! ### Weak solutions are classical solutions -/

section Weak

/-- The mollifiers. -/
noncomputable def mol (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    gcongr; linarith

/-- The double primitive of a bounded function. -/
noncomputable def dbl (F : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * (∫ t in (0 : ℝ)..x, F t) - ∫ t in (0 : ℝ)..x, (t : ℂ) * F t

lemma hasDerivAt_dbl {F : ℝ → ℂ} (hF : Continuous F) (x : ℝ) : HasDerivAt (dbl F) (∫ t in (0 : ℝ)..x, F t) x ∧ HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, F t) (F x) x := by
  have h1 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, F t) (F x) x := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _) (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
  have hF' : Continuous fun t : ℝ => (t : ℂ) * F t := Complex.continuous_ofReal.mul hF
  have h2 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, (t : ℂ) * F t) ((x : ℂ) * F x) x := intervalIntegral.integral_hasDerivAt_right (hF'.intervalIntegrable _ _) (hF'.stronglyMeasurableAtFilter _ _) hF'.continuousAt
  have h3 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := HasDerivAt.ofReal_comp (hasDerivAt_id x)
  refine ⟨((h3.mul h1).sub h2).congr_deriv ?_, h1⟩
  ring

/-- The formula of Taylor with an integral. -/
lemma taylor_dbl {g g1 F : ℝ → ℂ} (h1 : ∀ x, HasDerivAt g (g1 x) x) (h2 : ∀ x, HasDerivAt g1 (F x) x) (hF : Continuous F) (x : ℝ) : g x = g 0 + (x : ℂ) * g1 0 + dbl F x := by
  have h3 : ∀ x, g1 x = g1 0 + ∫ t in (0 : ℝ)..x, F t := fun x => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h2 t) (hF.intervalIntegrable _ _)]; ring
  have h4 : ∀ x, HasDerivAt (fun x => g x - (g 0 + (x : ℂ) * g1 0 + dbl F x)) 0 x := fun x => by
    have h5 : HasDerivAt (fun x : ℝ => (x : ℂ) * g1 0) (1 * g1 0) x := (HasDerivAt.ofReal_comp (hasDerivAt_id x)).mul_const _
    have h6 := (h1 x).sub (((h5.const_add (g 0))).add (hasDerivAt_dbl hF x).1)
    refine h6.congr_deriv ?_
    rw [h3 x]; ring
  have h5 := is_const_of_deriv_eq_zero (fun x => (h4 x).differentiableAt) (fun x => (h4 x).deriv) x 0
  have h6 : dbl F 0 = 0 := by simp [dbl]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, h6, sub_self] at h5
  exact sub_eq_zero.1 h5

lemma hcs_refl {ρ : ℝ → ℝ} (h : HasCompactSupport ρ) (x : ℝ) : HasCompactSupport fun t => ρ (x - t) := h.comp_homeomorph (Homeomorph.subLeft x)

lemma smooth_refl {ρ : ℝ → ℝ} (h : ContDiff ℝ ∞ ρ) (x : ℝ) : ContDiff ℝ ∞ fun t => ρ (x - t) := h.comp (contDiff_const.sub contDiff_id)

lemma deriv_refl (ρ : ℝ → ℝ) (x t : ℝ) : deriv (deriv fun t => ρ (x - t)) t = deriv (deriv ρ) (x - t) := by
  have h4 : (deriv fun t => ρ (x - t)) = fun t => -deriv ρ (x - t) := funext fun t => deriv_comp_const_sub ρ x t
  rw [h4, deriv.fun_neg, deriv_comp_const_sub (deriv ρ) x t, neg_neg]

/-- The second derivative of a mollified weak solution. -/
lemma conv_second {f F : ℝ → ℂ} (hf : LocallyIntegrable f) (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, deriv (deriv φ) x • f x = ∫ x, φ x • F x)
    {ρ : ℝ → ℝ} (hρs : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (x : ℝ) : HasDerivAt (deriv ρ ⋆[lsmul ℝ ℝ, volume] f) ((ρ ⋆[lsmul ℝ ℝ, volume] F) x) x := by
  have hone : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h1 := hρc.deriv.hasDerivAt_convolution_left (lsmul ℝ ℝ) ((contDiff_infty_iff_deriv.1 hρs).2.of_le hone) hf x
  refine h1.congr_deriv ?_
  have h2 := hweak (fun t => ρ (x - t)) (smooth_refl hρs x) (hcs_refl hρc x)
  simp only [deriv_refl] at h2
  rw [convolution_eq_swap, convolution_eq_swap]
  exact h2

lemma ae_refl {F : ℝ → ℂ} {M : ℝ} (h : ∀ᵐ x, ‖F x‖ ≤ M) (x : ℝ) : ∀ᵐ t, ‖F (x - t)‖ ≤ M := by
  have h1 := (quasiMeasurePreserving_sub_left (volume : Measure ℝ) x).ae (p := fun y => ‖F y‖ ≤ M) h
  exact h1

/-- A mean value of a bounded function is bounded. -/
lemma conv_bound {F : ℝ → ℂ} {M : ℝ} (hM : ∀ᵐ x, ‖F x‖ ≤ M) {ρ : ℝ → ℝ} (hρi : Integrable ρ) (hρ0 : ∀ t, 0 ≤ ρ t) (hρ1 : ∫ t, ρ t = 1) (x : ℝ) : ‖(ρ ⋆[lsmul ℝ ℝ, volume] F) x‖ ≤ M := by
  rw [convolution_def]
  refine (norm_integral_le_of_norm_le (hρi.mul_const M) ?_).trans (le_of_eq ?_)
  · filter_upwards [ae_refl hM x] with t ht
    rw [lsmul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 t)]
    exact mul_le_mul_of_nonneg_left ht (hρ0 t)
  · rw [integral_mul_const, hρ1, one_mul]

/-- The mollified functions of a weak solution. -/
lemma mollified {f F : ℝ → ℂ} (hf : LocallyIntegrable f) (hF : LocallyIntegrable F) {M : ℝ} (hM : ∀ᵐ x, ‖F x‖ ≤ M)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, deriv (deriv φ) x • f x = ∫ x, φ x • F x) :
    ∃ g g1 Fn : ℕ → ℝ → ℂ, (∀ n x, HasDerivAt (g n) (g1 n x) x) ∧ (∀ n x, HasDerivAt (g1 n) (Fn n x) x) ∧ (∀ n, Continuous (Fn n)) ∧ (∀ n x, ‖Fn n x‖ ≤ M) ∧
      (∀ᵐ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧ ∀ᵐ x, Tendsto (fun n => Fn n x) atTop (𝓝 (F x)) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ → ℝ, ρ = fun n => (mol n).normed volume := ⟨_, rfl⟩
  have hρs : ∀ n, ContDiff ℝ ∞ (ρ n) := fun n => by rw [hρ]; exact (mol n).contDiff_normed
  have hρc : ∀ n, HasCompactSupport (ρ n) := fun n => by rw [hρ]; exact (mol n).hasCompactSupport_normed
  have hρ0 : ∀ n t, 0 ≤ ρ n t := fun n t => by rw [hρ]; exact (mol n).nonneg_normed t
  have hρi : ∀ n, ∫ t, ρ n t = 1 := fun n => by rw [hρ]; exact (mol n).integral_normed
  have hone : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hr : Tendsto (fun n => (mol n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hr' : ∀ᶠ n in atTop, (mol n).rOut ≤ 2 * (mol n).rIn := Eventually.of_forall fun n => by
    change 1 / ((n : ℝ) + 1) ≤ 2 * (1 / (2 * ((n : ℝ) + 1)))
    refine le_of_eq ?_; field_simp
  refine ⟨fun n => ρ n ⋆[lsmul ℝ ℝ, volume] f, fun n => deriv (ρ n) ⋆[lsmul ℝ ℝ, volume] f, fun n => ρ n ⋆[lsmul ℝ ℝ, volume] F, fun n x => ?_, fun n x => ?_, fun n => ?_, fun n x => ?_, ?_, ?_⟩
  · exact (hρc n).hasDerivAt_convolution_left (lsmul ℝ ℝ) ((hρs n).of_le hone) hf x
  · exact conv_second hf hweak (hρs n) (hρc n) x
  · exact (hρc n).continuous_convolution_left (lsmul ℝ ℝ) (hρs n).continuous hF
  · exact conv_bound hM ((hρs n).continuous.integrable_of_hasCompactSupport (hρc n)) (hρ0 n) (hρi n) x
  · rw [hρ]; exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hr' hf
  · rw [hρ]; exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hr' hF

/-- The double primitives converge. -/
lemma tendsto_dbl {F : ℝ → ℂ} {Fn : ℕ → ℝ → ℂ} {M : ℝ} (hFc : ∀ n, Continuous (Fn n)) (hFb : ∀ n x, ‖Fn n x‖ ≤ M) (h : ∀ᵐ x, Tendsto (fun n => Fn n x) atTop (𝓝 (F x))) (x : ℝ) :
    Tendsto (fun n => dbl (Fn n) x) atTop (𝓝 (dbl F x)) := by
  have h1 : Tendsto (fun n => ∫ t in (0 : ℝ)..x, Fn n t) atTop (𝓝 (∫ t in (0 : ℝ)..x, F t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) (Eventually.of_forall fun n => (hFc n).aestronglyMeasurable) (Eventually.of_forall fun n => Eventually.of_forall fun t _ => hFb n t)
      intervalIntegrable_const ?_
    filter_upwards [h] with t ht _ using ht
  have h2 : Tendsto (fun n => ∫ t in (0 : ℝ)..x, (t : ℂ) * Fn n t) atTop (𝓝 (∫ t in (0 : ℝ)..x, (t : ℂ) * F t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => |t| * M) (Eventually.of_forall fun n => (Complex.continuous_ofReal.mul (hFc n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun t _ => ?_) ((continuous_abs.mul continuous_const).intervalIntegrable _ _) ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hFb n t) (abs_nonneg t)
    · filter_upwards [h] with t ht _ using ht.const_mul _
  exact (h1.const_mul _).sub h2

/-- A limit of functions `a n + x b n` that exists almost everywhere has this form. -/
lemma linear_limit {a b : ℕ → ℂ} {h : ℝ → ℂ} (hl : ∀ᵐ x : ℝ, Tendsto (fun n => a n + (x : ℂ) * b n) atTop (𝓝 (h x))) : ∃ a' b' : ℂ, ∀ᵐ x : ℝ, h x = a' + (x : ℂ) * b' := by
  obtain ⟨x₁, hx₁, t1⟩ : ∃ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => a n + (x : ℂ) * b n) atTop (𝓝 (h x)) :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (by rw [Real.volume_Ioo]; simp) (ae_restrict_of_ae hl)
  obtain ⟨x₂, hx₂, t2⟩ : ∃ x ∈ Ioo (2 : ℝ) 3, Tendsto (fun n => a n + (x : ℂ) * b n) atTop (𝓝 (h x)) :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (by rw [Real.volume_Ioo]; norm_num) (ae_restrict_of_ae hl)
  have hne : ((x₂ : ℂ) - x₁) ≠ 0 := by
    have h1 : x₂ - x₁ ≠ 0 := by have := hx₁.2; have := hx₂.1; linarith
    exact_mod_cast h1
  obtain ⟨b', tb⟩ : ∃ b', Tendsto b atTop (𝓝 b') := ⟨_, ((t2.sub t1).div_const ((x₂ : ℂ) - x₁)).congr fun n => by field_simp; ring⟩
  obtain ⟨a', ta⟩ : ∃ a', Tendsto a atTop (𝓝 a') := ⟨_, (t1.sub (tb.const_mul (x₁ : ℂ))).congr fun n => by ring⟩
  refine ⟨a', b', ?_⟩
  filter_upwards [hl] with x hx
  exact tendsto_nhds_unique hx (ta.add (tb.const_mul (x : ℂ)))

/-- **Weak solutions are classical solutions.** Let `f` be measurable and locally integrable, `F` measurable and bounded, and `∫ φ'' f = ∫ φ F` for all smooth functions `φ` with compact support. If `F` agrees almost everywhere with a
continuous function `G ψ` of any continuous version `ψ` of `f`, then `f` has a version that solves `ψ'' = G ψ`. -/
theorem weak_classical {f F : ℝ → ℂ} (hf : LocallyIntegrable f) (hF : LocallyIntegrable F) {M : ℝ} (hM : ∀ᵐ x, ‖F x‖ ≤ M)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, deriv (deriv φ) x • f x = ∫ x, φ x • F x)
    (G : (ℝ → ℂ) → ℝ → ℂ) (hG : ∀ ψ : ℝ → ℂ, Continuous ψ → f =ᵐ[volume] ψ → Continuous (G ψ) ∧ F =ᵐ[volume] G ψ) :
    ∃ ψ ψ1 : ℝ → ℂ, f =ᵐ[volume] ψ ∧ (∀ x, HasDerivAt ψ (ψ1 x) x) ∧ ∀ x, HasDerivAt ψ1 (G ψ x) x := by
  obtain ⟨g, g1, Fn, d1, d2, hFc, hFb, a1, a2⟩ := mollified hf hF hM hweak
  obtain ⟨a, b, hab⟩ := linear_limit (a := fun n => g n 0) (b := fun n => g1 n 0) (h := fun x => f x - dbl F x) (by
    filter_upwards [a1] with x hx
    refine (hx.sub (tendsto_dbl hFc hFb a2 x)).congr fun n => ?_
    rw [taylor_dbl (d1 n) (d2 n) (hFc n) x]; ring)
  -- the continuous version
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℂ, ψ = fun x : ℝ => a + (x : ℂ) * b + dbl F x := ⟨_, rfl⟩
  have hfψ : f =ᵐ[volume] ψ := by
    filter_upwards [hab] with x hx
    rw [hψ]; beta_reduce; rw [← hx]; ring
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v => (hF.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hFi1 : ∀ u v, IntervalIntegrable (fun t : ℝ => (t : ℂ) * F t) volume u v := fun u v => (hFi u v).continuousOn_mul Complex.continuous_ofReal.continuousOn
  have hψc : Continuous ψ := by
    rw [hψ]
    refine (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add ?_
    exact (Complex.continuous_ofReal.mul (intervalIntegral.continuous_primitive hFi 0)).sub (intervalIntegral.continuous_primitive hFi1 0)
  obtain ⟨hGc, hFG⟩ := hG ψ hψc hfψ
  have hdbl : ∀ x, dbl F x = dbl (G ψ) x := fun x => by
    have e1 : ∫ t in (0 : ℝ)..x, F t = ∫ t in (0 : ℝ)..x, G ψ t := intervalIntegral.integral_congr_ae (by filter_upwards [hFG] with t ht _ using ht)
    have e2 : ∫ t in (0 : ℝ)..x, (t : ℂ) * F t = ∫ t in (0 : ℝ)..x, (t : ℂ) * G ψ t := intervalIntegral.integral_congr_ae (by filter_upwards [hFG] with t ht _; rw [ht])
    rw [dbl, dbl, e1, e2]
  refine ⟨ψ, fun x => b + ∫ t in (0 : ℝ)..x, G ψ t, hfψ, fun x => ?_, fun x => (hasDerivAt_dbl hGc x).2.const_add b⟩
  have h1 : ψ = fun x : ℝ => a + (x : ℂ) * b + dbl (G ψ) x := by
    funext x; rw [← hdbl x, hψ]
  have h2 : HasDerivAt (fun x : ℝ => a + (x : ℂ) * b) (1 * b) x := ((HasDerivAt.ofReal_comp (hasDerivAt_id x)).mul_const b).const_add a
  have h3 : HasDerivAt (fun x : ℝ => a + (x : ℂ) * b + dbl (G ψ) x) (b + ∫ t in (0 : ℝ)..x, G ψ t) x := (h2.add (hasDerivAt_dbl hGc x).1).congr_deriv (by rw [one_mul])
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun y => congrFun h1 y)

end Weak

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

/-! ### The operator `exp (-t H)` on smooth functions that decay -/

section Vectors

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

lemma Dec.memLp {f : ℝ → ℂ} (h : Dec f) (hc : Continuous f) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  obtain ⟨C, hC, h1⟩ := h 1
  refine (integrable_inv_one_add_sq.const_mul (C ^ 2)).mono' (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h2 := inv_pos.2 (om_pos x)
  have h3 : (om x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_om x)
  calc ‖f x‖ ^ 2 ≤ (C * (om x)⁻¹ ^ 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h1 x) 2
    _ = C ^ 2 * ((om x)⁻¹ * (om x)⁻¹) := by ring
    _ ≤ C ^ 2 * ((om x)⁻¹ * 1) := by gcongr
    _ = _ := by rw [mul_one]; rfl

/-- A smooth function that decays as an element of `L²`. -/
noncomputable def vec {n : ℕ} {f : ℝ → ℂ} (h : Nic n f) : L2R := (h.dec.memLp h.continuous).toLp f

lemma vec_ae {n : ℕ} {f : ℝ → ℂ} (h : Nic n f) : ∀ᵐ x, vec h x = f x := (h.dec.memLp h.continuous).coeFn_toLp

/-- One step in the norm of `L²`. -/
theorem norm_one_step (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : ∀ n, Nic n f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ T →
    ‖B h ε (vec (hf 4)) - (vec (hf 4) - (ε : ℂ) • vec (nic_Hop hV (hf 2)))‖ ≤ C * ε ^ 2 := by
  obtain ⟨C, hC, h1⟩ := one_step h hV hT (hf 4)
  refine ⟨C * Real.sqrt Real.pi, by positivity, fun ε hε hεT => ?_⟩
  refine (norm_le_of_weight (c := C * ε ^ 2) (by positivity) ?_).trans (le_of_eq (by ring))
  rw [B_eq h hε]
  filter_upwards [Op_ae (adm_bk h hε) (vec (hf 4)), vec_ae (hf 4), vec_ae (nic_Hop hV (hf 2)), Lp.coeFn_sub (Op (adm_bk h hε) (vec (hf 4))) (vec (hf 4) - (ε : ℂ) • vec (nic_Hop hV (hf 2))),
    Lp.coeFn_sub (vec (hf 4)) ((ε : ℂ) • vec (nic_Hop hV (hf 2))), Lp.coeFn_smul (ε : ℂ) (vec (nic_Hop hV (hf 2)))] with x e1 e2 e3 e4 e5 e6
  rw [e4, Pi.sub_apply, e5, Pi.sub_apply, e6, Pi.smul_apply, smul_eq_mul, e1, e2, e3]
  have e7 : ∫ y, bk V ε x y * vec (hf 4) y = ∫ y, bk V ε x y * f y := by
    refine integral_congr_ae ?_
    filter_upwards [vec_ae (hf 4)] with y hy
    rw [hy]
  rw [e7]
  exact h1 ε hε hεT x

/-- The error of many steps. -/
lemma iterated_steps {X : L2R →L[ℂ] L2R} {v : ℕ → L2R} {N : ℕ} {b δ : ℝ} (hb : ∀ i ≤ N, ‖X ^ i‖ ≤ b) (h : ∀ n < N, ‖X (v n) - v (n + 1)‖ ≤ δ) :
    ‖(X ^ N) (v 0) - v N‖ ≤ N * (b * δ) := by
  have h1 := dist_le_range_sum_of_dist_le (f := fun i => (X ^ (N - i)) (v i)) N (d := fun _ => b * δ) fun {k} hk => by
    rw [dist_eq_norm]
    have e1 : N - k = (N - (k + 1)) + 1 := by omega
    have e2 : (X ^ (N - k)) (v k) - (X ^ (N - (k + 1))) (v (k + 1)) = (X ^ (N - (k + 1))) (X (v k) - v (k + 1)) := by
      rw [e1, pow_succ, mul_apply_eq_comp, map_sub]
    rw [e2]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (Nat.zero_le _))
    exact mul_le_mul (hb _ (by omega)) (h k hk) (norm_nonneg _) h0
  rw [dist_eq_norm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  simpa using h1

lemma dya_pow_bound (h : Pot V w C₀ L) {t : ℝ} (ht : 0 < t) (k i : ℕ) (hi : i ≤ 2 ^ k) : ‖B h (t / 2 ^ k) ^ i‖ ≤ Real.exp (t * C₀) := by
  have hC₀ := h.hC₀
  refine (norm_B_pow_le h (by positivity) _).trans (Real.exp_le_exp.2 ?_)
  have h1 : (i : ℝ) ≤ 2 ^ k := by exact_mod_cast hi
  calc (i : ℝ) * (t / 2 ^ k) * C₀ ≤ 2 ^ k * (t / 2 ^ k) * C₀ := by gcongr
    _ = t * C₀ := by field_simp

lemma tendsto_step_zero (t : ℝ) : Tendsto (fun k : ℕ => t / 2 ^ k) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul t
  rw [mul_zero] at h1
  refine h1.congr fun k => ?_
  rw [one_div, inv_pow, div_eq_mul_inv]

/-- **The operator on a chain of solutions.** If `H χ = E χ + ψ` and `H ψ = E ψ`, then `exp (-t H) χ = e^(-tE) (χ - t ψ)`. With `ψ = 0`: an eigenfunction. -/
theorem heatOp_chain (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {χ ψ : ℝ → ℂ} (hχ : ∀ n, Nic n χ) (hψ : ∀ n, Nic n ψ) {E : ℂ} (e1 : ∀ x, Hop V χ x = E * χ x + ψ x) (e2 : ∀ x, Hop V ψ x = E * ψ x)
    {t : ℝ} (ht : 0 < t) : heatOp h t (vec (hχ 4)) = Complex.exp (-(t * E)) • (vec (hχ 4) - (t : ℂ) • vec (hψ 4)) := by
  obtain ⟨A₁, hA₁, a1⟩ := norm_one_step h hV ht hχ
  obtain ⟨A₂, hA₂, a2⟩ := norm_one_step h hV ht hψ
  set X := vec (hχ 4) with hX
  set Ψ := vec (hψ 4) with hΨ
  have f1 : vec (nic_Hop hV (hχ 2)) = E • X + Ψ := by
    refine Lp.ext ?_
    filter_upwards [vec_ae (nic_Hop hV (hχ 2)), vec_ae (hχ 4), vec_ae (hψ 4), Lp.coeFn_add (E • X) Ψ, Lp.coeFn_smul E X] with x g1 g2 g3 g4 g5
    rw [g1, g4, Pi.add_apply, g5, Pi.smul_apply, g2, g3, e1 x, smul_eq_mul]
  have f2 : vec (nic_Hop hV (hψ 2)) = E • Ψ := by
    refine Lp.ext ?_
    filter_upwards [vec_ae (nic_Hop hV (hψ 2)), vec_ae (hψ 4), Lp.coeFn_smul E Ψ] with x g1 g3 g5
    rw [g1, g5, Pi.smul_apply, g3, e2 x, smul_eq_mul]
  rw [f1] at a1
  rw [f2] at a2
  -- the exact solution at the times `n ε`
  set M : ℝ := ‖X‖ + 2 * t * ‖Ψ‖ with hM
  set c : ℝ := Real.exp (t * ‖E‖) with hc
  have hc0 : 0 < c := Real.exp_pos _
  set D : ℝ := c * (A₁ + t * A₂ + ‖E‖ * ‖Ψ‖ + c * ‖E‖ ^ 2 * M) with hD
  have hstep : ∀ k n : ℕ, n < 2 ^ k → ‖B h (t / 2 ^ k) (Complex.exp (-((n * (t / 2 ^ k) : ℝ) * E)) • (X - ((n * (t / 2 ^ k) : ℝ) : ℂ) • Ψ)) -
      Complex.exp (-(((n + 1 : ℕ) * (t / 2 ^ k) : ℝ) * E)) • (X - (((n + 1 : ℕ) * (t / 2 ^ k) : ℝ) : ℂ) • Ψ)‖ ≤ D * (t / 2 ^ k) ^ 2 := fun k n hn => by
    set ε : ℝ := t / 2 ^ k with hε
    have hε0 : 0 < ε := by positivity
    have hεt : ε ≤ t := div_le_self ht.le (one_le_pow₀ (by norm_num))
    set s : ℝ := n * ε with hs
    have hs0 : 0 ≤ s := by positivity
    have hst : s ≤ t := by
      have h1 : (n : ℝ) ≤ 2 ^ k := by exact_mod_cast hn.le
      calc s ≤ 2 ^ k * ε := by rw [hs]; gcongr
        _ = t := by rw [hε]; field_simp
    have hs1 : ((n + 1 : ℕ) : ℝ) * ε = s + ε := by rw [hs]; push_cast; ring
    rw [hs1]
    set r₁ := B h ε X - (X - (ε : ℂ) • (E • X + Ψ)) with hr₁
    set r₂ := B h ε Ψ - (Ψ - (ε : ℂ) • (E • Ψ)) with hr₂
    set r₃ : ℂ := Complex.exp (-(ε * E)) - 1 - -(ε * E) with hr₃
    have b1 : ‖r₁‖ ≤ A₁ * ε ^ 2 := a1 ε hε0 hεt
    have b2 : ‖r₂‖ ≤ A₂ * ε ^ 2 := a2 ε hε0 hεt
    have b3 : ‖r₃‖ ≤ c * (ε * ‖E‖) ^ 2 := by
      have hz : ‖-((ε : ℂ) * E)‖ = ε * ‖E‖ := by rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      have h1 := (norm_exp_sub_one_sub (z := -((ε : ℂ) * E)) (M := t * ‖E‖) (by positivity) (by
        refine (Complex.re_le_norm _).trans ?_
        rw [hz]; gcongr)).2
      rwa [hz] at h1
    have e3 : Complex.exp (-(((s + ε : ℝ) : ℂ) * E)) = Complex.exp (-((s : ℂ) * E)) * (1 - ε * E + r₃) := by
      rw [hr₃, show 1 - (ε : ℂ) * E + (Complex.exp (-(ε * E)) - 1 - -(ε * E)) = Complex.exp (-(ε * E)) by ring, ← Complex.exp_add]
      congr 1; push_cast; ring
    have e4 : B h ε (Complex.exp (-((s : ℂ) * E)) • (X - (s : ℂ) • Ψ)) - Complex.exp (-(((s + ε : ℝ) : ℂ) * E)) • (X - ((s + ε : ℝ) : ℂ) • Ψ) =
        Complex.exp (-((s : ℂ) * E)) • (r₁ - (s : ℂ) • r₂ - ((ε : ℂ) ^ 2 * E) • Ψ - r₃ • (X - ((s + ε : ℝ) : ℂ) • Ψ)) := by
      have g1 : B h ε X = r₁ + (X - (ε : ℂ) • (E • X + Ψ)) := by rw [hr₁]; abel
      have g2 : B h ε Ψ = r₂ + (Ψ - (ε : ℂ) • (E • Ψ)) := by rw [hr₂]; abel
      rw [map_smul, map_sub, map_smul, g1, g2, e3, mul_smul, ← smul_sub]
      congr 1
      push_cast
      module
    rw [e4, norm_smul]
    have b4 : ‖Complex.exp (-((s : ℂ) * E))‖ ≤ c := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]; gcongr
    have b5 : ‖X - ((s + ε : ℝ) : ℂ) • Ψ‖ ≤ M := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hM]
      gcongr; linarith
    have b6 : ‖(s : ℂ) • r₂‖ ≤ t * (A₂ * ε ^ 2) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]; gcongr
    have b7 : ‖((ε : ℂ) ^ 2 * E) • Ψ‖ = ε ^ 2 * ‖E‖ * ‖Ψ‖ := by
      rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    have b8 : ‖r₃ • (X - ((s + ε : ℝ) : ℂ) • Ψ)‖ ≤ (c * (ε * ‖E‖) ^ 2) * M := by
      rw [norm_smul]; exact mul_le_mul b3 b5 (norm_nonneg _) (by positivity)
    calc _ ≤ c * ((A₁ * ε ^ 2 + t * (A₂ * ε ^ 2) + ε ^ 2 * ‖E‖ * ‖Ψ‖) + (c * (ε * ‖E‖) ^ 2) * M) := by
          refine mul_le_mul b4 ?_ (norm_nonneg _) hc0.le
          exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b1 b6)) b7.le)) b8)
      _ = _ := by rw [hD]; ring
  have hD0 : 0 ≤ D := by positivity
  -- the limit
  have h1 : Tendsto (fun k => dya h t k X) atTop (𝓝 (heatOp h t X)) := by
    have h2 : Continuous fun K : L2R →L[ℂ] L2R => K X := (ContinuousLinearMap.apply ℂ L2R X).continuous
    exact (h2.tendsto _).comp (tendsto_dya h ht)
  have h2 : Tendsto (fun k => dya h t k X) atTop (𝓝 (Complex.exp (-(t * E)) • (X - (t : ℂ) • Ψ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun k : ℕ => (Real.exp (t * C₀) * D * t) * (t / 2 ^ k)) atTop (𝓝 0) := by
      have := (tendsto_step_zero t).const_mul (Real.exp (t * C₀) * D * t)
      rwa [mul_zero] at this
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h3
    have h4 := iterated_steps (X := B h (t / 2 ^ k)) (v := fun n => Complex.exp (-((n * (t / 2 ^ k) : ℝ) * E)) • (X - ((n * (t / 2 ^ k) : ℝ) : ℂ) • Ψ)) (N := 2 ^ k)
      (fun i hi => dya_pow_bound h ht k i hi) (fun n hn => hstep k n hn)
    have h5 : ((2 ^ k : ℕ) : ℝ) * (t / 2 ^ k) = t := by push_cast; field_simp
    beta_reduce at h4
    rw [h5] at h4
    simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, zero_smul, sub_zero, one_smul] at h4
    refine h4.trans (le_of_eq ?_)
    push_cast; field_simp
  exact tendsto_nhds_unique h1 h2

/-- **The generator.** On smooth functions that decay `exp (-t H) f = f - t H f + O(t²)`. -/
theorem heatOp_generator (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : ∀ n, Nic n f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ T →
    ‖heatOp h t (vec (hf 4)) - (vec (hf 4) - (t : ℂ) • vec (nic_Hop hV (hf 2)))‖ ≤ C * t ^ 2 := by
  have hHf : ∀ n, Nic n (Hop V f) := fun n => nic_Hop hV (hf (n + 2))
  have hC₀ := h.hC₀
  obtain ⟨A₁, hA₁, a1⟩ := norm_one_step h hV hT hf
  obtain ⟨A₂, hA₂, a2⟩ := norm_one_step h hV hT hHf
  set F := vec (hf 4) with hF
  set G := vec (nic_Hop hV (hf 2)) with hG
  have hG' : vec (hHf 4) = G := by
    refine Lp.ext ?_
    filter_upwards [vec_ae (hHf 4), vec_ae (nic_Hop hV (hf 2))] with x g1 g2
    rw [g1, g2]
  set G₂ := vec (nic_Hop hV (hHf 2)) with hG₂
  rw [hG'] at a2
  set D : ℝ := T * A₂ + ‖G₂‖ with hD
  refine ⟨Real.exp (T * C₀) * D, by positivity, fun t ht htT => ?_⟩
  have h1 : Tendsto (fun k => dya h t k F) atTop (𝓝 (heatOp h t F)) := by
    have h2 : Continuous fun K : L2R →L[ℂ] L2R => K F := (ContinuousLinearMap.apply ℂ L2R F).continuous
    exact (h2.tendsto _).comp (tendsto_dya h ht)
  have h2 : ∀ k : ℕ, ‖dya h t k F - (F - (t : ℂ) • G)‖ ≤ Real.exp (T * C₀) * (A₁ * t * (t / 2 ^ k) + D * t ^ 2) := fun k => by
    set ε : ℝ := t / 2 ^ k with hε
    have hε0 : 0 < ε := by positivity
    have hεt : ε ≤ t := div_le_self ht.le (one_le_pow₀ (by norm_num))
    have hNε : (2 : ℝ) ^ k * ε = t := by rw [hε]; field_simp
    have hstep : ∀ n : ℕ, n < 2 ^ k → ‖B h ε (F - ((n * ε : ℝ) : ℂ) • G) - (F - (((n + 1 : ℕ) * ε : ℝ) : ℂ) • G)‖ ≤ A₁ * ε ^ 2 + t * (D * ε) := fun n hn => by
      have hn' : (n : ℝ) ≤ 2 ^ k := by exact_mod_cast hn.le
      have hnε : (n : ℝ) * ε ≤ t := by rw [← hNε]; gcongr
      have e1 : B h ε (F - ((n * ε : ℝ) : ℂ) • G) - (F - (((n + 1 : ℕ) * ε : ℝ) : ℂ) • G) = (B h ε F - (F - (ε : ℂ) • G)) - ((n * ε : ℝ) : ℂ) • (B h ε G - G) := by
        rw [map_sub, map_smul]; push_cast; module
      have e2 : ‖B h ε G - G‖ ≤ D * ε := by
        have e3 : B h ε G - G = (B h ε G - (G - (ε : ℂ) • G₂)) - (ε : ℂ) • G₂ := by module
        rw [e3]
        refine (norm_sub_le _ _).trans ?_
        have e4 := a2 ε hε0 (hεt.trans htT)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0, hD]
        have e5 : A₂ * ε ^ 2 ≤ T * A₂ * ε := by
          have : ε ≤ T := hεt.trans htT
          calc A₂ * ε ^ 2 = ε * A₂ * ε := by ring
            _ ≤ T * A₂ * ε := by gcongr
        linarith
      rw [e1]
      refine (norm_sub_le _ _).trans (add_le_add (a1 ε hε0 (hεt.trans htT)) ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : 0 ≤ D * ε := by positivity
      exact mul_le_mul hnε e2 (norm_nonneg _) ht.le
    have h4 := iterated_steps (X := B h ε) (v := fun n => F - ((n * ε : ℝ) : ℂ) • G) (N := 2 ^ k) (fun i hi => dya_pow_bound h ht k i hi) (fun n hn => hstep n hn)
    beta_reduce at h4
    rw [show ((2 ^ k : ℕ) : ℝ) * ε = t by push_cast; exact hNε] at h4
    simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, zero_smul, sub_zero] at h4
    refine h4.trans ?_
    have h5 : Real.exp (t * C₀) ≤ Real.exp (T * C₀) := Real.exp_le_exp.2 (by gcongr)
    have hD0 : 0 ≤ D := by positivity
    calc ((2 ^ k : ℕ) : ℝ) * (Real.exp (t * C₀) * (A₁ * ε ^ 2 + t * (D * ε))) = Real.exp (t * C₀) * (A₁ * (2 ^ k * ε) * ε + D * t * (2 ^ k * ε)) := by push_cast; ring
      _ = Real.exp (t * C₀) * (A₁ * t * ε + D * t ^ 2) := by rw [hNε]; ring
      _ ≤ _ := by gcongr
  have h3 : Tendsto (fun k : ℕ => Real.exp (T * C₀) * (A₁ * t * (t / 2 ^ k) + D * t ^ 2)) atTop (𝓝 (Real.exp (T * C₀) * (A₁ * t * 0 + D * t ^ 2))) :=
    (((tendsto_step_zero t).const_mul _).add_const _).const_mul _
  refine (le_of_tendsto_of_tendsto (h1.sub_const _).norm h3 (Eventually.of_forall h2)).trans (le_of_eq (by ring))

end Vectors

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate ContDiff

namespace KernelOp

/-! ### Eigenvectors of `exp (-t H)` are solutions of the differential equation -/

section Classical

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

/-- The functions `exp (-t H) f` decay. -/
theorem heatOp_decay (h : Pot V w C₀ L) {t : ℝ} (ht : 0 < t) : ∃ A : ℝ, 0 ≤ A ∧ ∀ f : L2R, ∀ᵐ x, ‖heatOp h t f x‖ ≤ A * ‖f‖ * (om x)⁻¹ ^ 4 := by
  obtain ⟨A, hA, h1⟩ := pow_decay h ht
  refine ⟨A, hA, fun f => ?_⟩
  have h2 : Tendsto (fun k => dya h t k f) atTop (𝓝 (heatOp h t f)) := by
    have h3 : Continuous fun K : L2R →L[ℂ] L2R => K f := (ContinuousLinearMap.apply ℂ L2R f).continuous
    exact (h3.tendsto _).comp (tendsto_dya h ht)
  obtain ⟨ns, -, h4⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  have h5 : ∀ k : ℕ, ∀ᵐ x, ‖dya h t k f x‖ ≤ A * ‖f‖ * (om x)⁻¹ ^ 4 := fun k => by
    have e1 : ((2 ^ k : ℕ) : ℝ) * (t / 2 ^ k) = t := by push_cast; field_simp
    exact h1 (t / 2 ^ k) (by positivity) (div_le_self ht.le (one_le_pow₀ (by norm_num))) (2 ^ k) Nat.one_le_two_pow (by rw [e1]; linarith) (by rw [e1]) f
  filter_upwards [h4, ae_all_iff.2 h5] with x hx hx'
  exact le_of_tendsto hx.norm (Eventually.of_forall fun i => hx' _)

/-- The adjoint operator belongs to the complex conjugate potential. -/
theorem adjoint_heatOp (h : Pot V w C₀ L) {t : ℝ} (ht : 0 < t) : ContinuousLinearMap.adjoint (heatOp h t) = heatOp h.conj t := by
  have h1 := (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := L2R) (F := L2R)).continuous.tendsto (heatOp h t) |>.comp (tendsto_dya h ht)
  refine tendsto_nhds_unique h1 ((tendsto_dya h.conj ht).congr fun k => ?_)
  rw [Function.comp_apply, dya, dya, ← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint, adjoint_B h (by positivity)]

/-- Smooth functions with compact support are smooth functions that decay. -/
lemma nic_of_compact (n : ℕ) : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → HasCompactSupport φ → Nic n fun x => (φ x : ℂ) := by
  have hdec : ∀ {φ : ℝ → ℝ}, Continuous φ → HasCompactSupport φ → Dec fun x => (φ x : ℂ) := fun {φ} h1 h2 k => by
    have h3 : Continuous fun x => φ x * om x ^ k := h1.mul (by unfold om; fun_prop)
    obtain ⟨C, hC⟩ := h3.bounded_above_of_compact_support h2.mul_right
    refine ⟨|C|, abs_nonneg C, fun x => ?_⟩
    have h4 := (hC x).trans (le_abs_self C)
    have ho := om_pos x
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ho] at h4
    rw [Complex.norm_real, Real.norm_eq_abs, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos ho k)]
    exact h4
  induction n with
  | zero => intro φ h1 h2; exact ⟨hdec h1.continuous h2, Complex.continuous_ofReal.comp h1.continuous⟩
  | succ n ih =>
    intro φ h1 h2
    have h3 := contDiff_infty_iff_deriv.1 h1
    exact ⟨hdec h1.continuous h2, _, fun x => (h3.1 x).hasDerivAt.ofReal_comp, ih h3.2 h2.deriv⟩

lemma pot_growth (h : Pot V w C₀ L) (x : ℝ) : ‖V x‖ ≤ (‖V 0‖ + L) * om x ^ 2 := by
  have h1 := h.lip x 0
  have h2 : ‖V x‖ ≤ ‖V x - V 0‖ + ‖V 0‖ := by simpa using norm_add_le (V x - V 0) (V 0)
  have h3 : |x| ≤ om x := by rw [om]; nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
  have h4 := one_le_om x
  have hL := h.hL
  have h5 : L * |x - 0| * ((1 + x ^ 2) * (1 + 0 ^ 2)) ≤ L * om x ^ 2 := by
    rw [sub_zero]
    calc L * |x| * ((1 + x ^ 2) * (1 + 0 ^ 2)) = L * (|x| * om x) := by rw [om]; ring
      _ ≤ L * (om x * om x) := by gcongr
      _ = _ := by ring
  have h6 : ‖V 0‖ ≤ ‖V 0‖ * om x ^ 2 := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ h4)
  rw [add_mul]
  linarith

lemma pc_conj {n : ℕ} : ∀ {p : ℝ → ℂ}, Pc n p → Pc n fun x => conj (p x) := by
  have hpol : ∀ {p : ℝ → ℂ}, Poly p → Poly fun x => conj (p x) := fun {p} hp => by
    obtain ⟨m, C, hC, h1⟩ := hp
    exact ⟨m, C, hC, fun x => by rw [Complex.norm_conj]; exact h1 x⟩
  induction n with
  | zero => intro p hp; exact ⟨hpol hp.1, Complex.continuous_conj.comp hp.2⟩
  | succ n ih =>
    intro p hp
    obtain ⟨h0, p', h1, h2⟩ := hp
    exact ⟨hpol h0, _, fun x => (h1 x).star, ih h2⟩

/-- A smooth function with compact support as a vector, and the image under the operator with the complex conjugate potential. -/
noncomputable def tst {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) : L2R := vec (nic_of_compact 4 hφ hφc)

noncomputable def Htst (hV : ∀ n, Pc n V) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) : L2R := vec (nic_Hop (fun n => pc_conj (hV n)) (nic_of_compact 2 hφ hφc))

/-- The operators for short times in the weak sense. -/
lemma tst_heat (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → t ≤ τ → ∀ f : L2R,
    ‖inner ℂ (tst hφ hφc) (heatOp h t f) - (inner ℂ (tst hφ hφc) f - t * inner ℂ (Htst hV hφ hφc) f)‖ ≤ C * ‖f‖ * t ^ 2 := by
  obtain ⟨C, hC, h1⟩ := heatOp_generator h.conj (fun n => pc_conj (hV n)) hτ fun n => nic_of_compact n hφ hφc
  refine ⟨C, hC, fun t ht0 htτ f => ?_⟩
  have e2 : inner ℂ (tst hφ hφc) (heatOp h t f) = inner ℂ (heatOp h.conj t (tst hφ hφc)) f := by
    rw [← adjoint_heatOp h ht0, ContinuousLinearMap.adjoint_inner_left]
  have e3 : inner ℂ (tst hφ hφc - (t : ℂ) • Htst hV hφ hφc) f = inner ℂ (tst hφ hφc) f - t * inner ℂ (Htst hV hφ hφc) f := by
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
  rw [e2, ← e3, ← inner_sub_left]
  calc ‖inner ℂ (heatOp h.conj t (tst hφ hφc) - (tst hφ hφc - (t : ℂ) • Htst hV hφ hφc)) f‖ ≤ ‖heatOp h.conj t (tst hφ hφc) - (tst hφ hφc - (t : ℂ) • Htst hV hφ hφc)‖ * ‖f‖ := norm_inner_le_norm _ _
    _ ≤ (C * t ^ 2) * ‖f‖ := by gcongr; exact h1 t ht0 htτ
    _ = _ := by ring

/-- **Weak solutions are classical solutions**, for functions in `L²` that decay. -/
theorem classical_of_weak (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {f : L2R} {A : ℝ} (hdec : ∀ᵐ x, ‖f x‖ ≤ A * (om x)⁻¹ ^ 2) {r : ℝ → ℂ} (hr : ∀ n, Nic n r) {E : ℂ}
    (hw : ∀ (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ), inner ℂ (Htst hV hφ hφc) f = E * inner ℂ (tst hφ hφc) f + inner ℂ (tst hφ hφc) (vec (hr 4))) :
    ∃ ψ ψ1 : ℝ → ℂ, f =ᵐ[volume] ψ ∧ (∀ x, HasDerivAt ψ (ψ1 x) x) ∧ ∀ x, HasDerivAt ψ1 ((V x - E) * ψ x - r x) x := by
  set F : ℝ → ℂ := fun x => (V x - E) * f x - r x with hF
  have hrc := (hr 0).continuous
  have hFm : AEStronglyMeasurable F volume := ((h.cont.sub continuous_const).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).sub hrc.aestronglyMeasurable
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᵐ x, ‖F x‖ ≤ M := by
    obtain ⟨D, hD⟩ := (hr 4).dec.continuous_bound
    refine ⟨((‖V 0‖ + L) + ‖E‖) * A + D, ?_⟩
    filter_upwards [hdec] with x hx
    have ho := om_pos x
    have ho1 := one_le_om x
    have hL := h.hL
    rw [hF]; beta_reduce
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hD x))
    rw [norm_mul]
    have e1 : ‖V x - E‖ ≤ ((‖V 0‖ + L) + ‖E‖) * om x ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      exact add_le_add (pot_growth h x) (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ho1))
    calc ‖V x - E‖ * ‖f x‖ ≤ (((‖V 0‖ + L) + ‖E‖) * om x ^ 2) * (A * (om x)⁻¹ ^ 2) := mul_le_mul e1 hx (norm_nonneg _) (by positivity)
      _ = ((‖V 0‖ + L) + ‖E‖) * A * (om x * (om x)⁻¹) ^ 2 := by ring
      _ = _ := by rw [mul_inv_cancel₀ ho.ne', one_pow, mul_one]
  have hfl : LocallyIntegrable f volume := (Lp.memLp f).locallyIntegrable one_le_two
  have hFl : LocallyIntegrable F volume := by
    refine (locallyIntegrable_const (M : ℝ)).mono hFm ?_
    filter_upwards [hM] with x hx
    exact hx.trans (le_abs_self M)
  -- the weak equation
  have hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, deriv (deriv φ) x • f x = ∫ x, φ x • F x := fun φ hφ hφc => by
    have h2 := hw φ hφ hφc
    -- the inner products as integrals
    have hd1 : ∀ x, deriv (fun x => (φ x : ℂ)) x = ((deriv φ x : ℝ) : ℂ) := fun x => ((contDiff_infty_iff_deriv.1 hφ).1 x).hasDerivAt.ofReal_comp.deriv
    have hφ1 := (contDiff_infty_iff_deriv.1 hφ).2
    have hd2 : ∀ x, deriv (deriv fun x => (φ x : ℂ)) x = ((deriv (deriv φ) x : ℝ) : ℂ) := fun x => by
      rw [show (deriv fun x => (φ x : ℂ)) = fun x => ((deriv φ x : ℝ) : ℂ) from funext hd1]
      exact ((contDiff_infty_iff_deriv.1 hφ1).1 x).hasDerivAt.ofReal_comp.deriv
    have i1 : inner ℂ (tst hφ hφc) f = ∫ x, φ x • f x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [vec_ae (nic_of_compact 4 hφ hφc)] with x hx
      rw [tst, hx, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
    have i2 : inner ℂ (tst hφ hφc) (vec (hr 4)) = ∫ x, φ x • r x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [vec_ae (nic_of_compact 4 hφ hφc), vec_ae (hr 4)] with x hx hx'
      rw [tst, hx, hx', RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
    have i3 : inner ℂ (Htst hV hφ hφc) f = ∫ x, (φ x • (V x * f x) - deriv (deriv φ) x • f x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [vec_ae (nic_Hop (fun n => pc_conj (hV n)) (nic_of_compact 2 hφ hφc))] with x hx
      rw [Htst, hx, RCLike.inner_apply, Hop, hd2 x, map_add, map_neg, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_ofReal, Complex.real_smul, Complex.real_smul]
      ring
    have hVf : LocallyIntegrable (fun x => V x * f x) volume := by
      have h3 : LocallyIntegrable (fun x => F x + E * f x + r x) volume := (hFl.add (hfl.smul E)).add hrc.locallyIntegrable
      refine h3.congr (Eventually.of_forall fun x => ?_)
      rw [hF]; beta_reduce; ring
    have j1 : Integrable fun x => φ x • f x := hfl.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have j2 : Integrable fun x => φ x • r x := hrc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have j3 : Integrable fun x => φ x • (V x * f x) := hVf.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have j4 : Integrable fun x => deriv (deriv φ) x • f x := hfl.integrable_smul_left_of_hasCompactSupport (contDiff_infty_iff_deriv.1 hφ1).2.continuous hφc.deriv.deriv
    rw [i1, i2, i3, integral_sub j3 j4] at h2
    have h3 : ∫ x, φ x • F x = (∫ x, φ x • (V x * f x)) - E * (∫ x, φ x • f x) - ∫ x, φ x • r x := by
      rw [← integral_const_mul, ← int_sub3 j3 (j1.const_mul E) j2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      rw [hF]; beta_reduce
      simp only [Complex.real_smul]; ring
    rw [h3]
    linear_combination -h2
  -- the classical solution
  obtain ⟨ψ, ψ1, e1, e2, e3⟩ := weak_classical hfl hFl hM hweak (fun ψ x => (V x - E) * ψ x - r x) fun ψ hψ hfψ =>
    ⟨((h.cont.sub continuous_const).mul hψ).sub hrc, by filter_upwards [hfψ] with x hx; rw [hF]; beta_reduce; rw [hx]⟩
  exact ⟨ψ, ψ1, e1, e2, e3⟩

end Classical

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate ContDiff

namespace KernelOp

/-! ### Solutions of the differential equation and eigenvectors -/

section Solutions

/-- `ψ` is a square integrable solution of `-ψ'' + V ψ = E ψ + r`. -/
structure Solves (V : ℝ → ℂ) (E : ℂ) (r ψ : ℝ → ℂ) : Prop where
  sq : Integrable fun x => ‖ψ x‖ ^ 2
  ode : ∃ ψ1 : ℝ → ℂ, (∀ x, HasDerivAt ψ (ψ1 x) x) ∧ ∀ x, HasDerivAt ψ1 ((V x - E) * ψ x - r x) x

variable {V : ℝ → ℂ} {w C₀ L : ℝ} {E : ℂ} {r ψ : ℝ → ℂ}

lemma Solves.continuous (hs : Solves V E r ψ) : Continuous ψ := by
  obtain ⟨ψ1, h1, -⟩ := hs.ode
  exact continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt

/-- The right side is exponentially small. -/
def Small (r : ℝ → ℂ) : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖r x‖ ^ 2 ≤ B * Real.exp (-|x|)

lemma small_zero : Small fun _ => 0 := ⟨0, le_rfl, fun x => by simp⟩

/-- **Solutions are smooth and decay.** -/
theorem Solves.nice (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) (hs : Solves V E r ψ) (hr : Small r) (hrn : ∀ n, Nic n r) : Small ψ ∧ (∀ n, Nic n ψ) ∧ ∀ x, Hop V ψ x = E * ψ x + r x := by
  obtain ⟨ψ1, h1, h2⟩ := hs.ode
  obtain ⟨B, hB, h3⟩ := hr
  obtain ⟨A, hA, h4⟩ := sol_exp h E h1 h2 hs.sq hB h3
  have hd : Dec ψ := Dec.of_exp hA h4
  have hp : ∀ n, Pc n fun x => V x - E := fun n => by simpa [sub_eq_add_neg] using (hV n).add (Pc.const n (-E))
  have hd2 : Dec fun x => (V x - E) * ψ x - r x := (hd.poly_mul (hp 0).poly).sub (hrn 0).dec
  have hd1 : Dec ψ1 := dec_deriv h1 h2 hd hd2
  refine ⟨⟨A, hA, h4⟩, fun n => (nic_of_ode hp hrn hd hd1 h1 h2 n).1, fun x => ?_⟩
  have e1 : deriv ψ = ψ1 := funext fun x => (h1 x).deriv
  rw [Hop, e1, (h2 x).deriv]; ring

/-- Continuous functions that agree almost everywhere agree. -/
lemma eq_of_ae {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (h : f =ᵐ[volume] g) : f = g := (Continuous.ae_eq_iff_eq volume hf hg).1 h

lemma vec_eq_zero {f : ℝ → ℂ} (hf : Nic 4 f) (h : vec hf = 0) : f = 0 := by
  refine eq_of_ae hf.continuous continuous_const ?_
  filter_upwards [vec_ae hf, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h2
  rw [← h1, h, h2]

/-- An eigenfunction is an eigenvector of all operators `exp (-t H)`. -/
theorem heatOp_eigen (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) (hψ : ∀ n, Nic n ψ) (hH : ∀ x, Hop V ψ x = E * ψ x) {t : ℝ} (ht : 0 < t) :
    heatOp h t (vec (hψ 4)) = Complex.exp (-(t * E)) • vec (hψ 4) := by
  have h1 := heatOp_chain h hV hψ (fun n => Nic.zero n) (E := E) (fun x => by rw [hH x, add_zero]) (fun x => by simp [Hop]) ht
  have h2 : vec (Nic.zero 4) = 0 := by
    refine Lp.ext ?_
    filter_upwards [vec_ae (Nic.zero 4), Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x e1 e2
    rw [e1, e2]; rfl
  rwa [h2, smul_zero, sub_zero] at h1

/-- The powers of the operators with half of the time. -/
lemma heatOp_pow (h : Pot V w C₀ L) {τ : ℝ} (hτ : 0 < τ) (i m : ℕ) : heatOp h (τ / 2 ^ (i + m)) ^ 2 ^ m = heatOp h (τ / 2 ^ i) := by
  induction m with
  | zero => rw [pow_zero, pow_one, add_zero]
  | succ m ih =>
    rw [pow_succ 2 m, mul_comm, pow_mul]
    have h1 := heatOp_half h (T := τ / 2 ^ (i + m)) (by positivity)
    rw [show τ / 2 ^ (i + (m + 1)) = τ / 2 ^ (i + m) / 2 by rw [← add_assoc, pow_succ]; field_simp, h1, ih]

lemma heatOp_comm (h : Pot V w C₀ L) {τ : ℝ} (hτ : 0 < τ) (i j : ℕ) : Commute (heatOp h (τ / 2 ^ i)) (heatOp h (τ / 2 ^ j)) := by
  rcases le_total i j with hij | hij
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [← heatOp_pow h hτ i m]; exact Commute.pow_self _ _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [← heatOp_pow h hτ j m]; exact Commute.self_pow _ _

end Solutions

section Simple

/-- `E` is an algebraically simple eigenvalue: the square integrable solutions of `H ψ = E ψ` form a space of dimension one, and `H χ = E χ + ψ` has no square integrable solution. -/
def SimpleLevel (V : ℝ → ℂ) (E : ℂ) : Prop := ∃ ψ : ℝ → ℂ, ψ ≠ 0 ∧ Solves V E 0 ψ ∧ (∀ φ, Solves V E 0 φ → ∃ c : ℂ, φ = fun x => c * ψ x) ∧ ¬ ∃ χ, Solves V E ψ χ

/-- `E` is an eigenvalue. -/
def LevelOf (V : ℝ → ℂ) (E : ℂ) : Prop := ∃ ψ : ℝ → ℂ, ψ ≠ 0 ∧ Solves V E 0 ψ

end Simple

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate ContDiff

namespace KernelOp

section Test

/-- For a vector `f ≠ 0` there is a smooth function with compact support that is not orthogonal to it. -/
lemma exists_test {f : L2R} (hf : f ≠ 0) : ∃ (φ : ℝ → ℝ) (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ), ∫ x, φ x • f x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hf (Lp.ext ?_)
  have h1 := ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp f).locallyIntegrable one_le_two) fun g hg hgc => hcon g hg hgc
  filter_upwards [h1, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x e1 e2
  rw [e1, e2]; rfl

end Test

/-! ### The lines `u = x + p` -/

section Lines

lemma pc_Vk (κ : ℝ) (l : ℂ) (n : ℕ) : Pc n (Vk κ l) := by
  have hu : Pc n fun x : ℝ => (x : ℂ) + -(κ * Complex.I) := (Pc.id n).add (Pc.const n _)
  have h1 := Pc.mul (Pc.const n Complex.I) (Pc.add (Pc.mul hu (Pc.mul hu hu)) (Pc.mul (Pc.const n l) hu))
  have h2 : (Vk κ l) = fun x : ℝ => Complex.I * (((x : ℂ) + -(κ * Complex.I)) * (((x : ℂ) + -(κ * Complex.I)) * ((x : ℂ) + -(κ * Complex.I))) + l * ((x : ℂ) + -(κ * Complex.I))) := by
    funext x; rw [Vk]; ring
  rw [h2]; exact h1

/-- The potential `i (u³ + l u)` on the line `u = x + p`. -/
noncomputable def Vp (p l : ℂ) (x : ℝ) : ℂ := Complex.I * (((x : ℂ) + p) ^ 3 + l * ((x : ℂ) + p))

lemma Solves.shift {V V' : ℝ → ℂ} {E : ℂ} {r ψ : ℝ → ℂ} (a : ℝ) (hV : ∀ x, V' x = V (x + a)) (hs : Solves V E r ψ) : Solves V' E (fun x => r (x + a)) fun x => ψ (x + a) := by
  obtain ⟨ψ1, h1, h2⟩ := hs.ode
  refine ⟨hs.sq.comp_add_right a, fun x => ψ1 (x + a), fun x => (h1 (x + a)).comp_add_const x a, fun x => ?_⟩
  rw [hV x]; exact (h2 (x + a)).comp_add_const x a

lemma levelOf_shift {V V' : ℝ → ℂ} {E : ℂ} (a : ℝ) (hV : ∀ x, V' x = V (x + a)) (h : LevelOf V E) : LevelOf V' E := by
  obtain ⟨ψ, h0, h1⟩ := h
  refine ⟨fun x => ψ (x + a), fun h2 => h0 (funext fun x => ?_), h1.shift a hV⟩
  have h3 := congrFun h2 (x - a)
  simpa using h3

lemma simpleLevel_shift {V V' : ℝ → ℂ} {E : ℂ} (a : ℝ) (hV : ∀ x, V' x = V (x + a)) (h : SimpleLevel V E) : SimpleLevel V' E := by
  have hV' : ∀ x, V x = V' (x + -a) := fun x => by rw [hV]; congr 1; ring
  obtain ⟨ψ, h0, h1, h2, h3⟩ := h
  refine ⟨fun x => ψ (x + a), fun h4 => h0 (funext fun x => ?_), h1.shift a hV, fun φ hφ => ?_, ?_⟩
  · have h5 := congrFun h4 (x - a)
    simpa using h5
  · obtain ⟨c, hc⟩ := h2 _ (hφ.shift (-a) hV')
    refine ⟨c, funext fun x => ?_⟩
    have h5 := congrFun hc (x + a)
    simpa using h5
  · rintro ⟨χ, hχ⟩
    refine h3 ⟨fun x => χ (x + -a), ?_⟩
    have h5 := hχ.shift (-a) hV'
    simpa using h5

lemma Vp_eq (p l : ℂ) (x : ℝ) : Vp p l x = Vk (-p.im) l (x + p.re) := by
  have h1 : (((x + p.re : ℝ) : ℂ) - ((-p.im : ℝ) : ℂ) * Complex.I) = (x : ℂ) + p := by
    nth_rw 3 [← Complex.re_add_im p]; push_cast; ring
  rw [Vp, Vk, h1]

lemma Vk_eq (p l : ℂ) (x : ℝ) : Vk (-p.im) l x = Vp p l (x + -p.re) := by rw [Vp_eq]; congr 1; ring

end Lines

end KernelOp

end
