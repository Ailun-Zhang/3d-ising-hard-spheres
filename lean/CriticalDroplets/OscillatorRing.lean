import CriticalDroplets.LeeYangCubic
import CriticalDroplets.TorusFieldLimit
import CriticalDroplets.FalseVacuum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The integrals over closed paths of the cubic oscillator

`FalseVacuum.ringZ n T κ λ` is the integral (3.10) over closed paths of the length `T` with `n` steps on the line `ℝ - i κ`. No fact about the operator is used.

* `gauss_transfer`: a Gaussian integral is an expectation over independent standard normal variables.
* `inverse_osc`, `norm0_osc`: the harmonic oscillator on `n` points. With `sinh s = w ε` its covariance is `cosh (s (n - 2j))/(2 w cosh s sinh (n s))`, and its partition function is `1/(2 sinh (n s))`,
  exactly, for every `n`.
* `ringZ_expect`: **Eq. (A.2)** for every `n`; `act_sq`, `msq_zero`: **Eq. (A.3)**; `ring_lower`: **the lower bound (A.4)** in the limit `n → ∞`, with a free choice of `y = wT`.
* `lintegral_meh_mul`: the kernels `meh` of the oscillator form a semigroup.
-/

section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal NNReal
open LeeYangCubic

set_option linter.unusedSectionVars false

namespace RingLaw

/-! ### Gaussian integrals as expectations over independent normal variables -/

section Law

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M C : ι → ι → ℝ} {ε : ℝ}

/-- `C` is the inverse matrix of `M`, both symmetric. -/
structure Inverse (M C : ι → ι → ℝ) : Prop where
  symmM : ∀ x y, M x y = M y x
  symmC : ∀ x y, C x y = C y x
  mul : ∀ x z, ∑ y, M x y * C y z = if x = z then 1 else 0

lemma Inverse.mul' (h : Inverse M C) (x z : ι) : ∑ y, C x y * M y z = if x = z then 1 else 0 := by
  have h1 := h.mul z x
  rw [show (if x = z then (1 : ℝ) else 0) = if z = x then 1 else 0 by simp only [eq_comm], ← h1]
  exact Finset.sum_congr rfl fun y _ => by rw [h.symmC x y, h.symmM y z, mul_comm]

/-- The first moment, by integration by parts. -/
lemma moment_first (hi : Inverse M C) (hε : 0 < ε) (hpos : ∀ χ, ε * LeeYangCubic.sq χ ≤ quadR M χ) (h : ι → ℂ) (z : ι) :
    moment M 0 h 0 (LeeYangCubic.up 0 z) = (∑ x, (C z x : ℂ) * h x) * moment M 0 h 0 0 := by
  have h1 : ∀ x, h x * moment M 0 h 0 0 = ∑ y, (M x y : ℂ) * moment M 0 h 0 (LeeYangCubic.up 0 y) := fun x => by
    have h2 := moment_identity hi.symmM hε hpos 0 h 0 0 x
    simpa using h2
  calc moment M 0 h 0 (LeeYangCubic.up 0 z) = ∑ y, (if z = y then (1 : ℂ) else 0) * moment M 0 h 0 (LeeYangCubic.up 0 y) := by simp
    _ = ∑ y, (∑ x, (C z x : ℂ) * (M x y : ℂ)) * moment M 0 h 0 (LeeYangCubic.up 0 y) := Finset.sum_congr rfl fun y _ => by
        have h2 := hi.mul' z y
        have h3 : (∑ x, (C z x : ℂ) * (M x y : ℂ)) = ((∑ x, C z x * M x y : ℝ) : ℂ) := by push_cast; rfl
        rw [h3, h2]; split_ifs <;> simp
    _ = ∑ x, (C z x : ℂ) * (h x * moment M 0 h 0 0) := by
        simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring

lemma up_zero_prod (z : ι) (φ : ι → ℂ) : ∏ x, (φ x + (0 : ι → ℂ) x) ^ (LeeYangCubic.up (0 : ι → ℕ) z x) = φ z := by
  rw [Finset.prod_eq_single z]
  · simp [LeeYangCubic.up]
  · intro x _ hx; simp [LeeYangCubic.up, Function.update_of_ne hx]
  · intro h; exact absurd (Finset.mem_univ z) h

lemma gauss_scaled (M : ι → ι → ℝ) (h : ι → ℂ) (ζ : ℂ) (χ : ι → ℝ) :
    gauss M (fun x => ζ * h x) (shift 0 χ) = gauss M 0 (shift 0 χ) * Complex.exp (ζ * src 0 h χ) := by
  rw [gauss, gauss, ← Complex.exp_add]
  congr 1
  rw [src, Finset.mul_sum]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

lemma moment_scaled (M : ι → ι → ℝ) (h : ι → ℂ) (ζ : ℂ) :
    moment M 0 (fun x => ζ * h x) 0 0 = ∫ χ, gauss M 0 (shift 0 χ) * Complex.exp (ζ * src 0 h χ) := by
  rw [moment]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  rw [integrand, gauss_scaled]; simp

lemma source_integral (hε : 0 < ε) (hpos : ∀ χ, ε * LeeYangCubic.sq χ ≤ quadR M χ) (h : ι → ℂ) (ζ : ℂ) :
    ∫ χ, gauss M 0 (shift 0 χ) * (src 0 h χ * Complex.exp (ζ * src 0 h χ)) = ∑ z, h z * moment M 0 (fun x => ζ * h x) 0 (LeeYangCubic.up 0 z) := by
  have h3 : ∀ z, h z * moment M 0 (fun x => ζ * h x) 0 (LeeYangCubic.up 0 z) = ∫ χ, h z * integrand M 0 (fun x => ζ * h x) 0 (LeeYangCubic.up 0 z) χ := fun z => by
    rw [integral_const_mul]; rfl
  simp_rw [h3]
  rw [← integral_finsetSum _ fun z _ => (integrable_integrand hε hpos 0 _ 0 (LeeYangCubic.up 0 z)).const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  have h4 : ∀ z, integrand M 0 (fun x => ζ * h x) 0 (LeeYangCubic.up 0 z) χ = shift 0 χ z * (gauss M 0 (shift 0 χ) * Complex.exp (ζ * src 0 h χ)) := fun z => by
    rw [integrand, up_zero_prod, gauss_scaled]
  simp_rw [h4]
  rw [src, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

lemma hasDerivAt_scaled (hi : Inverse M C) (hε : 0 < ε) (hpos : ∀ χ, ε * LeeYangCubic.sq χ ≤ quadR M χ) (h : ι → ℂ) (ζ : ℂ) :
    HasDerivAt (fun ζ : ℂ => moment M 0 (fun x => ζ * h x) 0 0) (ζ * (∑ x, ∑ y, h x * (C x y : ℂ) * h y) * moment M 0 (fun x => ζ * h x) 0 0) ζ := by
  have hwb : ∀ χ, ‖gauss M 0 (shift 0 χ)‖ ≤ 1 * Real.exp (-(ε * LeeYangCubic.sq χ) + 0 * ab χ) := fun χ => by
    have h1 := norm_gauss_le (M := M) (h := 0) (b := 0) (fun x => by simp) 0 χ
    refine h1.trans ?_
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, abs_zero, mul_zero, add_zero, Real.exp_zero, one_mul]
    exact Real.exp_le_exp.2 (by linarith [hpos χ])
  have h1 := hasDerivAt_source (continuous_gauss M 0 0) hε hwb 0 h ζ
  simp_rw [moment_scaled M h]
  refine h1.congr_deriv ?_
  rw [source_integral hε hpos, ← moment_scaled]
  simp_rw [moment_first hi hε hpos]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **The Gaussian integral with a source.** -/
theorem gauss_source (hi : Inverse M C) (hε : 0 < ε) (hpos : ∀ χ, ε * LeeYangCubic.sq χ ≤ quadR M χ) (h : ι → ℂ) :
    moment M 0 h 0 0 = Complex.exp (1 / 2 * ∑ x, ∑ y, h x * (C x y : ℂ) * h y) * moment M 0 0 0 0 := by
  have hder := hasDerivAt_scaled hi hε hpos h
  generalize (∑ x, ∑ y, h x * (C x y : ℂ) * h y) = q at *
  have hGd : ∀ ζ, HasDerivAt (fun ζ => moment M 0 (fun x => ζ * h x) 0 0 * Complex.exp (-(1 / 2 * q * ζ ^ 2))) 0 ζ := fun ζ => by
    have h1 : HasDerivAt (fun ζ : ℂ => -(1 / 2 * q * ζ ^ 2)) (-(1 / 2 * q * (2 * ζ))) ζ := by
      have h2 : HasDerivAt (fun ζ : ℂ => ζ ^ 2) (2 * ζ) ζ := by simpa using hasDerivAt_pow 2 ζ
      exact (h2.const_mul _).fun_neg
    have h3 := (hder ζ).fun_mul h1.cexp
    refine h3.congr_deriv ?_
    ring
  have h1 := is_const_of_deriv_eq_zero (fun ζ => (hGd ζ).differentiableAt) (fun ζ => (hGd ζ).deriv) 1 0
  have h3 : (fun x => (0 : ℂ) * h x) = 0 := by ext x; simp
  simp only [one_mul, h3, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, Complex.exp_zero] at h1
  rw [← h1, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- The normalization of the Gaussian weight. -/
noncomputable def norm0 (M : ι → ι → ℝ) : ℝ := ∫ χ : ι → ℝ, Real.exp (-quadR M χ)

lemma integrable_weight (hε : 0 < ε) (hpos : ∀ χ, ε * LeeYangCubic.sq χ ≤ quadR M χ) : Integrable fun χ : ι → ℝ => Real.exp (-quadR M χ) := by
  refine (integrable_dom hε 0).mono' ?_ (Eventually.of_forall fun χ => ?_)
  · refine Continuous.aestronglyMeasurable (Real.continuous_exp.comp ?_)
    unfold quadR; fun_prop
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith [hpos χ])

lemma norm0_pos (hε : 0 < ε) (hpos : ∀ χ, ε * LeeYangCubic.sq χ ≤ quadR M χ) : 0 < norm0 M :=
  integral_exp_pos (integrable_weight hε hpos)

lemma moment_real (h : ι → ℝ) : moment M 0 (fun x => Complex.I * h x) 0 0 =
    ∫ χ : ι → ℝ, (Real.exp (-quadR M χ) : ℂ) * Complex.exp (Complex.I * ((∑ x, h x * χ x : ℝ) : ℂ)) := by
  rw [moment]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  have h1 : shift 0 χ = fun x => (χ x : ℂ) := by ext x; simp [shift]
  have h2 : quad M (shift 0 χ) = ((quadR M χ : ℝ) : ℂ) := by rw [h1, quad, quadR]; push_cast; rfl
  rw [integrand, gauss, h2, h1, Complex.ofReal_exp, ← Complex.exp_add]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The normalized Gaussian measure. -/
noncomputable def law (M : ι → ι → ℝ) : Measure (ι → ℝ) := volume.withDensity fun χ => ENNReal.ofReal ((norm0 M)⁻¹ * Real.exp (-quadR M χ))

lemma measurable_density : Measurable fun χ : ι → ℝ => (norm0 M)⁻¹ * Real.exp (-quadR M χ) := by
  refine Continuous.measurable (continuous_const.mul (Real.continuous_exp.comp ?_))
  unfold quadR; fun_prop

lemma integral_law (hε : 0 < ε) (hpos : ∀ χ, ε * LeeYangCubic.sq χ ≤ quadR M χ) (F : (ι → ℝ) → ℂ) :
    ∫ χ, F χ ∂law M = ((norm0 M)⁻¹ : ℝ) * ∫ χ, (Real.exp (-quadR M χ) : ℂ) * F χ := by
  have h0 := norm0_pos hε hpos
  rw [law, integral_withDensity_eq_integral_toReal_smul₀ (measurable_density (M := M)).ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun χ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]; push_cast; ring

/-- The normalized Gaussian measure has the covariance `C`. -/
lemma isGaussianCov_law (hi : Inverse M C) (hε : 0 < ε) (hpos : ∀ χ, ε * LeeYangCubic.sq χ ≤ quadR M χ) : TorusField.IsGaussianCov (law M) C where
  isProbabilityMeasure := by
    have h0 := norm0_pos hε hpos
    refine ⟨?_⟩
    rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_weight hε hpos).const_mul _) (Eventually.of_forall fun χ => by positivity), integral_const_mul]
    have h1 : (norm0 M)⁻¹ * ∫ χ : ι → ℝ, Real.exp (-quadR M χ) = 1 := inv_mul_cancel₀ h0.ne'
    rw [h1, ENNReal.ofReal_one]
  charFun_eq t := by
    have h0 := norm0_pos hε hpos
    rw [integral_law hε hpos, ← moment_real, gauss_source hi hε hpos]
    have h1 : moment M 0 0 0 0 = ((norm0 M : ℝ) : ℂ) := by
      have h2 := moment_real (M := M) (0 : ι → ℝ)
      have h3 : (fun x : ι => Complex.I * ((0 : ι → ℝ) x : ℂ)) = 0 := by ext x; simp
      rw [h3] at h2
      rw [h2, norm0, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
      simp
    rw [h1]
    have h4 : (((norm0 M)⁻¹ : ℝ) : ℂ) * (Complex.exp (1 / 2 * ∑ x, ∑ y, Complex.I * (t x : ℂ) * (C x y : ℂ) * (Complex.I * (t y : ℂ))) * ((norm0 M : ℝ) : ℂ)) =
        Complex.exp (1 / 2 * ∑ x, ∑ y, Complex.I * (t x : ℂ) * (C x y : ℂ) * (Complex.I * (t y : ℂ))) := by
      have h5 : ((norm0 M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      push_cast; field_simp
    rw [h4]
    congr 1
    push_cast
    rw [show -(1 / 2 : ℂ) = 1 / 2 * (-1) by ring, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    linear_combination (t x : ℂ) * (C x y : ℂ) * (t y : ℂ) * Complex.I_mul_I

/-- The coefficients of the field in independent variables, for a factorization `M = Bᵀ B`. -/
noncomputable def coef {κ : Type*} (B : κ → ι → ℝ) (C : ι → ι → ℝ) (x : ι) (k : κ) : ℝ := ∑ y, B k y * C y x

lemma dotp_coef {κ : Type*} [Fintype κ] {B : κ → ι → ℝ} (hi : Inverse M C) (hB : ∀ x y, M x y = ∑ k, B k x * B k y) (x y : ι) :
    TorusField.dotp Finset.univ (coef B C x) (coef B C y) = C x y := by
  have h1 : TorusField.dotp Finset.univ (coef B C x) (coef B C y) = ∑ u, C x u * ∑ v, M u v * C v y := by
    simp only [TorusField.dotp, coef, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hB u v, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hi.symmC x u]; ring
  rw [h1]
  simp_rw [hi.mul]
  simp

/-- **A Gaussian integral is an expectation over independent standard normal variables.** -/
theorem gauss_transfer {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {η : κ → Ω → ℝ} (hη : TorusField.StdNormal η P)
    {B : κ → ι → ℝ} (hi : Inverse M C) (hε : 0 < ε) (hpos : ∀ χ, ε * LeeYangCubic.sq χ ≤ quadR M χ) (hB : ∀ x y, M x y = ∑ k, B k x * B k y)
    {F : (ι → ℝ) → ℂ} (hF : Continuous F) :
    ∫ χ, (Real.exp (-quadR M χ) : ℂ) * F χ = (norm0 M : ℂ) * ∫ ω, F (fun x => TorusField.lin η Finset.univ (coef B C x) ω) ∂P := by
  have hP := hη.prob
  have hm : Measurable fun (ω : Ω) (x : ι) => TorusField.lin η Finset.univ (coef B C x) ω :=
    Measurable.of_eval fun x => hη.measurable_lin Finset.univ (coef B C x)
  have h1 : TorusField.IsGaussianCov (P.map fun (ω : Ω) (x : ι) => TorusField.lin η Finset.univ (coef B C x) ω) C := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun t => ?_⟩
    have hc : Continuous fun φ : ι → ℝ => Complex.exp (Complex.I * ((∑ x, t x * φ x : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x))))
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
    have h2 : ∀ ω, ∑ x, t x * TorusField.lin η Finset.univ (coef B C x) ω = TorusField.lin η Finset.univ (fun k => ∑ x, t x * coef B C x k) ω := fun ω => by
      simp only [TorusField.lin, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
    simp_rw [h2]
    rw [hη.integral_cexp_lin]
    congr 3
    simp_rw [← dotp_coef hi hB, TorusField.dotp, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring
  have h2 := (isGaussianCov_law hi hε hpos).unique h1
  have h3 := integral_law hε hpos F
  rw [h2, integral_map hm.aemeasurable hF.aestronglyMeasurable] at h3
  have h0 : ((norm0 M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm0_pos hε hpos).ne'
  rw [h3]; push_cast; field_simp

end Law

end RingLaw

end

section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate
open LeeYangCubic FalseVacuum

set_option linter.unusedSectionVars false

namespace RingLaw

/-! ### The oscillator on a ring of `n` points -/

section Oscillator

variable (n : ℕ) [NeZero n]

/-- The matrix of the quadratic form `∑ [(χ_{j+1} - χ_j)²/(4ε) + ε w² χ_j²]`. -/
noncomputable def oscM (ε w : ℝ) (x y : ZMod n) : ℝ := ringM n ε x y + if x = y then 2 * w ^ 2 * ε else 0

lemma quadR_oscM {ε : ℝ} (hε : 0 < ε) (w : ℝ) (χ : ZMod n → ℝ) :
    quadR (oscM n ε w) χ = ∑ j, ((χ (j + 1) - χ j) ^ 2 / (4 * ε) + ε * (w ^ 2 * χ j ^ 2)) := by
  have h1 := quad_ringM n hε fun x => (χ x : ℂ)
  have h2 : quad (ringM n ε) (fun x => (χ x : ℂ)) = ((quadR (ringM n ε) χ : ℝ) : ℂ) := by rw [quad, quadR]; push_cast; rfl
  have h3 : ∑ j, ((χ (j + 1) : ℂ) - χ j) ^ 2 / (4 * (ε : ℂ)) = ((∑ j, (χ (j + 1) - χ j) ^ 2 / (4 * ε) : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, h3] at h1
  have h4 : quadR (ringM n ε) χ = ∑ j, (χ (j + 1) - χ j) ^ 2 / (4 * ε) := by exact_mod_cast h1
  have h5 : quadR (oscM n ε w) χ = quadR (ringM n ε) χ + ∑ j, ε * (w ^ 2 * χ j ^ 2) := by
    rw [quadR, quadR]
    have h6 : ∀ x y, oscM n ε w x y * (χ x * χ y) = ringM n ε x y * (χ x * χ y) + if x = y then 2 * w ^ 2 * ε * χ x ^ 2 else 0 := fun x y => by
      rw [oscM]; split_ifs with h
      · subst h; ring
      · ring
    simp_rw [h6, Finset.sum_add_distrib]
    rw [mul_add, Finset.mul_sum (s := Finset.univ) (f := fun x => ∑ y, if x = y then 2 * w ^ 2 * ε * χ x ^ 2 else 0)]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]; simp; ring
  rw [h5, h4, ← Finset.sum_add_distrib]

lemma oscM_pos {ε w : ℝ} (hε : 0 < ε) (χ : ZMod n → ℝ) : ε * w ^ 2 * LeeYangCubic.sq χ ≤ quadR (oscM n ε w) χ := by
  rw [quadR_oscM n hε, LeeYangCubic.sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have : 0 ≤ (χ (j + 1) - χ j) ^ 2 / (4 * ε) := by positivity
  linarith

/-- The profile `cosh (s (n - 2k))`. -/
noncomputable def prof (s k : ℝ) : ℝ := Real.cosh (s * ((n : ℝ) - 2 * k))

lemma prof_symm (s k : ℝ) : prof n s (n - k) = prof n s k := by
  rw [prof, prof, ← Real.cosh_neg]; congr 1; ring

lemma prof_add_sub (s k : ℝ) : prof n s (k + 1) + prof n s (k - 1) = 2 * Real.cosh (2 * s) * prof n s k := by
  rw [prof, prof, prof, show s * ((n : ℝ) - 2 * (k + 1)) = s * ((n : ℝ) - 2 * k) - 2 * s by ring,
    show s * ((n : ℝ) - 2 * (k - 1)) = s * ((n : ℝ) - 2 * k) + 2 * s by ring, Real.cosh_add, Real.cosh_sub]
  ring

lemma prof_val_add_one (s : ℝ) (j : ZMod n) : prof n s ((j + 1).val : ℝ) = prof n s ((j.val : ℝ) + 1) := by
  have h1 : (j + 1).val = (j.val + 1) % n := by
    have h2 : j + 1 = ((j.val + 1 : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [h2, ZMod.val_natCast]
  have h3 := ZMod.val_lt j
  rcases Nat.lt_or_ge (j.val + 1) n with h | h
  · rw [h1, Nat.mod_eq_of_lt h]; push_cast; rfl
  · have h4 : j.val + 1 = n := by omega
    rw [h1, h4, Nat.mod_self]
    have h5 : (j.val : ℝ) + 1 = n := by exact_mod_cast h4
    rw [h5, Nat.cast_zero, ← prof_symm n s 0, sub_zero]

lemma prof_val_sub_one (s : ℝ) (j : ZMod n) : prof n s ((j - 1).val : ℝ) = if j = 0 then prof n s 1 else prof n s ((j.val : ℝ) - 1) := by
  set i := j - 1 with hi
  have hj : j = i + 1 := by rw [hi]; ring
  have h1 : (i + 1).val = (i.val + 1) % n := by
    have h2 : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [h2, ZMod.val_natCast]
  have h3 := ZMod.val_lt i
  rcases Nat.lt_or_ge (i.val + 1) n with h | h
  · have h4 : j.val = i.val + 1 := by rw [hj, h1, Nat.mod_eq_of_lt h]
    have h5 : j ≠ 0 := fun h6 => by rw [h6, ZMod.val_zero] at h4; omega
    simp only [h5, ite_false]
    rw [h4]; push_cast; congr 1; ring
  · have h4 : i.val + 1 = n := by omega
    have h5 : j = 0 := by
      rw [← ZMod.val_eq_zero, hj, h1, h4, Nat.mod_self]
    simp only [h5, ite_true]
    have h6 : (i.val : ℝ) = n - 1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast h4
    rw [h6, prof_symm]

/-- The covariance of the oscillator on the ring, `cosh (s (n - 2j)) / (2 w cosh s · sinh (n s))`, where `sinh s = w ε`. -/
noncomputable def cov (w s : ℝ) (j : ZMod n) : ℝ := prof n s (j.val : ℝ) / (2 * w * Real.cosh s * Real.sinh (n * s))

lemma cov_neg (w s : ℝ) (j : ZMod n) : cov n w s (-j) = cov n w s j := by
  have h1 : prof n s ((-j).val : ℝ) = prof n s (j.val : ℝ) := by
    by_cases h : j = 0
    · rw [h, neg_zero]
    · have h2 : (-j).val = n - j.val := by rw [ZMod.neg_val]; simp only [h, ite_false]
      rw [h2, Nat.cast_sub (ZMod.val_lt j).le, prof_symm]
  unfold cov
  rw [h1]

lemma algebra_zero {w ε c S C : ℝ} (hw : w ≠ 0) (hε : ε ≠ 0) (hc : c ≠ 0) (hS : S ≠ 0) :
    (1 / ε + 2 * w ^ 2 * ε) * (C / (2 * w * c * S)) - 1 / (2 * ε) *
      ((C * (1 + 2 * (w * ε) ^ 2) - S * (2 * (w * ε) * c)) / (2 * w * c * S) + (C * (1 + 2 * (w * ε) ^ 2) - S * (2 * (w * ε) * c)) / (2 * w * c * S)) = 1 := by
  field_simp
  ring

lemma algebra_ne {w ε D P P₁ P₂ : ℝ} (hε : ε ≠ 0) (h : P₁ + P₂ = 2 * (1 + 2 * (w * ε) ^ 2) * P) :
    (1 / ε + 2 * w ^ 2 * ε) * (P / D) - 1 / (2 * ε) * (P₁ / D + P₂ / D) = 0 := by
  rw [← add_div, h]
  field_simp
  ring

/-- The difference equation of the covariance. -/
lemma cov_equation {w s ε : ℝ} (hw : 0 < w) (hs : 0 < s) (hε : 0 < ε) (hsε : Real.sinh s = w * ε) (j : ZMod n) :
    (1 / ε + 2 * w ^ 2 * ε) * cov n w s j - 1 / (2 * ε) * (cov n w s (j + 1) + cov n w s (j - 1)) = if j = 0 then 1 else 0 := by
  have h1 : 0 < Real.sinh (n * s) := Real.sinh_pos_iff.2 (by have := NeZero.ne n; positivity)
  have h2 := Real.cosh_pos s
  have h3 : Real.cosh (2 * s) = 1 + 2 * (w * ε) ^ 2 := by rw [Real.cosh_two_mul, Real.cosh_sq, hsε]; ring
  rw [cov, cov, cov, prof_val_add_one, prof_val_sub_one]
  by_cases h : j = 0
  · have h4 : prof n s 1 = Real.cosh (n * s) * (1 + 2 * (w * ε) ^ 2) - Real.sinh (n * s) * (2 * (w * ε) * Real.cosh s) := by
      rw [prof, show s * ((n : ℝ) - 2 * 1) = n * s - 2 * s by ring, Real.cosh_sub, Real.sinh_two_mul, hsε, h3]
    have h6 : prof n s 0 = Real.cosh (n * s) := by rw [prof]; congr 1; ring
    simp only [h, ite_true, ZMod.val_zero, Nat.cast_zero, zero_add]
    rw [h4, h6]
    exact algebra_zero hw.ne' hε.ne' h2.ne' h1.ne'
  · simp only [h, ite_false]
    refine algebra_ne hε.ne' ?_
    rw [prof_add_sub, h3]

/-- The covariance is the inverse of the matrix of the oscillator. -/
theorem inverse_osc {w s ε : ℝ} (hw : 0 < w) (hs : 0 < s) (hε : 0 < ε) (hsε : Real.sinh s = w * ε) :
    Inverse (oscM n ε w) fun x y => cov n w s (x - y) where
  symmM x y := by
    rw [oscM, oscM, ringM_symm n ε x y]
    congr 1
    simp only [eq_comm]
  symmC x y := by rw [← cov_neg, neg_sub]
  mul x z := by
    have h1 : ∀ y, oscM n ε w x y * cov n w s (y - z) = (1 / ε + 2 * w ^ 2 * ε) * (if x = y then cov n w s (y - z) else 0) -
        1 / (2 * ε) * ((if y = x + 1 then cov n w s (y - z) else 0) + if y = x - 1 then cov n w s (y - z) else 0) := fun y => by
      have h2 : (x = y + 1) ↔ (y = x - 1) := ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
      rw [oscM, ringM]
      simp only [h2]
      split_ifs <;> field_simp <;> ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h3 := cov_equation n hw hs hε hsε (x - z)
    rw [show x + 1 - z = x - z + 1 by ring, show x - 1 - z = x - z - 1 by ring, h3]
    simp only [sub_eq_zero]

/-- A factorization of the matrix of the oscillator. -/
noncomputable def oscB (ε w : ℝ) : ZMod n ⊕ ZMod n → ZMod n → ℝ
  | Sum.inl j, x => ((if x = j + 1 then 1 else 0) - (if x = j then 1 else 0)) / Real.sqrt (2 * ε)
  | Sum.inr j, x => if x = j then Real.sqrt (2 * w ^ 2 * ε) else 0

lemma sum_delta (x : ZMod n) (f : ZMod n → ℝ) : ∑ j, (if x = j then (1 : ℝ) else 0) * f j = f x := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma sum_delta_shift (x : ZMod n) (f : ZMod n → ℝ) : ∑ j, (if x = j + 1 then (1 : ℝ) else 0) * f j = f (x - 1) := by
  have h5 : ∀ j, (x = j + 1) ↔ (x - 1 = j) := fun j => ⟨fun h => by rw [h]; ring, fun h => by rw [← h]; ring⟩
  simp only [h5]
  exact sum_delta n (x - 1) f

lemma oscB_mul {ε : ℝ} (hε : 0 < ε) (w : ℝ) (x y : ZMod n) : oscM n ε w x y = ∑ k, oscB n ε w k x * oscB n ε w k y := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ j, oscB n ε w (Sum.inr j) x * oscB n ε w (Sum.inr j) y = if x = y then 2 * w ^ 2 * ε else 0 := by
    have h2 : ∀ j, oscB n ε w (Sum.inr j) x * oscB n ε w (Sum.inr j) y = (if x = j then (1 : ℝ) else 0) * (2 * w ^ 2 * ε * if y = j then 1 else 0) := fun j => by
      have h3 : Real.sqrt (2 * w ^ 2 * ε) * Real.sqrt (2 * w ^ 2 * ε) = 2 * w ^ 2 * ε := Real.mul_self_sqrt (by positivity)
      change (if x = j then Real.sqrt (2 * w ^ 2 * ε) else 0) * (if y = j then Real.sqrt (2 * w ^ 2 * ε) else 0) = _
      split_ifs <;> simp [h3]
    simp_rw [h2]
    rw [sum_delta]
    simp only [mul_ite, mul_one, mul_zero, eq_comm]
  have h3 : ∑ j, oscB n ε w (Sum.inl j) x * oscB n ε w (Sum.inl j) y = ringM n ε x y := by
    have h4 : ∀ j, oscB n ε w (Sum.inl j) x * oscB n ε w (Sum.inl j) y = 1 / (2 * ε) *
        ((if x = j + 1 then (1 : ℝ) else 0) * ((if y = j + 1 then (1 : ℝ) else 0) - if y = j then 1 else 0) -
          (if x = j then (1 : ℝ) else 0) * ((if y = j + 1 then (1 : ℝ) else 0) - if y = j then 1 else 0)) := fun j => by
      have h6 : Real.sqrt (2 * ε) * Real.sqrt (2 * ε) = 2 * ε := Real.mul_self_sqrt (by positivity)
      change ((if x = j + 1 then (1 : ℝ) else 0) - (if x = j then 1 else 0)) / Real.sqrt (2 * ε) *
        (((if y = j + 1 then (1 : ℝ) else 0) - (if y = j then 1 else 0)) / Real.sqrt (2 * ε)) = _
      rw [div_mul_div_comm, h6]; ring
    simp_rw [h4]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_delta, sum_delta_shift, ringM]
    have h7 : (x = y + 1) ↔ (y = x - 1) := ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
    have h8 : (y = x) ↔ (x = y) := eq_comm
    simp only [sub_add_cancel, h7, h8]
    split_ifs <;> ring
  rw [h1, h3, oscM, add_comm]

/-- The sum of the covariance over the ring. -/
lemma sum_cov {w s ε : ℝ} (hw : 0 < w) (hs : 0 < s) (hε : 0 < ε) (hsε : Real.sinh s = w * ε) : ∑ j, cov n w s j = 1 / (2 * w ^ 2 * ε) := by
  have h1 : ∑ j, ((1 / ε + 2 * w ^ 2 * ε) * cov n w s j - 1 / (2 * ε) * (cov n w s (j + 1) + cov n w s (j - 1))) = 1 := by
    simp_rw [cov_equation n hw hs hε hsε]
    simp
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at h1
  have h2 : ∑ j, cov n w s (j + 1) = ∑ j, cov n w s j := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (cov n w s)
  have h3 : ∑ j, cov n w s (j - 1) = ∑ j, cov n w s j := Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) (cov n w s)
  rw [h2, h3] at h1
  rw [eq_div_iff (by positivity)]
  field_simp at h1
  have h4 : (∑ j, cov n w s j) * (2 * w ^ 2 * ε) * (2 * ε) = 1 * (2 * ε) := by linarith
  exact mul_right_cancel₀ (by positivity) h4

/-- `∑ cosh (a (n - 2j)) = sinh (n a) cosh a / sinh a`. -/
lemma sum_prof {a : ℝ} (ha : 0 < a) : ∑ j : ZMod n, prof n a (j.val : ℝ) = Real.sinh (n * a) * Real.cosh a / Real.sinh a := by
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha
  have key : ∀ m : ℕ, ∑ k ∈ Finset.range m, prof n a (k : ℝ) = (Real.sinh (a * (n + 1)) - Real.sinh (a * (n + 1 - 2 * m))) / (2 * Real.sinh a) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, prof, eq_div_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
      have h1 : a * ((n : ℝ) + 1 - 2 * m) = a * ((n : ℝ) - 2 * m) + a := by ring
      have h2 : a * ((n : ℝ) + 1 - 2 * ((m + 1 : ℕ) : ℝ)) = a * ((n : ℝ) - 2 * m) - a := by push_cast; ring
      rw [h1, h2, Real.sinh_add, Real.sinh_sub]; ring
  have h1 : ∑ j : ZMod n, prof n a (j.val : ℝ) = ∑ k ∈ Finset.range n, prof n a (k : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
    exact Fin.sum_univ_eq_sum_range (fun k => prof (m + 1) a (k : ℝ)) (m + 1)
  rw [h1, key n, div_eq_div_iff (by positivity) hsa.ne']
  have h3 : a * ((n : ℝ) + 1 - 2 * n) = -(n * a - a) := by ring
  have h4 : a * ((n : ℝ) + 1) = n * a + a := by ring
  rw [h3, h4, Real.sinh_neg, Real.sinh_sub, Real.sinh_add]; ring

/-- The sum of the third power of the covariance. -/
lemma sum_cov_cube {w s : ℝ} (hs : 0 < s) : ∑ j, cov n w s j ^ 3 =
    (Real.sinh (n * (3 * s)) * Real.cosh (3 * s) / Real.sinh (3 * s) + 3 * (Real.sinh (n * s) * Real.cosh s / Real.sinh s)) /
      (4 * (2 * w * Real.cosh s * Real.sinh (n * s)) ^ 3) := by
  have h1 : ∀ j : ZMod n, cov n w s j ^ 3 = (prof n (3 * s) (j.val : ℝ) + 3 * prof n s (j.val : ℝ)) / (4 * (2 * w * Real.cosh s * Real.sinh (n * s)) ^ 3) := fun j => by
    have h2 : prof n (3 * s) (j.val : ℝ) = 4 * prof n s (j.val : ℝ) ^ 3 - 3 * prof n s (j.val : ℝ) := by
      rw [prof, prof, show 3 * s * ((n : ℝ) - 2 * (j.val : ℝ)) = 3 * (s * ((n : ℝ) - 2 * (j.val : ℝ))) by ring, Real.cosh_three_mul]
    rw [cov, h2, div_pow, sub_add_cancel, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  simp_rw [h1]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_prof n hs, sum_prof n (by positivity : 0 < 3 * s)]

end Oscillator

end RingLaw

end

section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
open LeeYangCubic FalseVacuum

set_option linter.unusedSectionVars false

namespace RingLaw

/-! ### The normalization of the oscillator on the ring -/

section Peel

/-- The weight of a closed path with the points `v 0, …, v k` for a family of kernels: `k` steps of the length `τ`, a last step of the length `t`, a factor at `v 0`. -/
noncomputable def pathK (K : ℝ → ℝ → ℝ → ℝ≥0∞) (τ t : ℝ) (w : ℝ → ℝ≥0∞) (k : ℕ) (v : Fin (k + 1) → ℝ) : ℝ≥0∞ :=
  (∏ j : Fin k, K τ (v j.castSucc) (v j.succ)) * K t (v (Fin.last k)) (v 0) * w (v 0)

variable {K : ℝ → ℝ → ℝ → ℝ≥0∞}

lemma measurable_pathK (hKm : ∀ t, Measurable fun p : ℝ × ℝ => K t p.1 p.2) (τ t : ℝ) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (k : ℕ) :
    Measurable (pathK K τ t w k) := by
  have h1 : ∀ i j : Fin (k + 1), ∀ s : ℝ, Measurable fun v : Fin (k + 1) → ℝ => K s (v i) (v j) :=
    fun i j s => by
      have hp : Measurable fun v : Fin (k + 1) → ℝ => (v i, v j) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact (hKm s).comp hp
  exact ((Finset.measurable_fun_prod _ fun j _ => h1 _ _ τ).mul (h1 _ _ t)).mul (hw.comp (measurable_pi_apply 0))

/-- The integral over all closed paths: the inner points are integrated out one by one. -/
lemma lintegral_pathK (hKm : ∀ t, Measurable fun p : ℝ × ℝ => K t p.1 p.2)
    (hK : ∀ s t, 0 < s → 0 < t → ∀ u v, ∫⁻ x, K s u x * K t x v = K (s + t) u v) {τ : ℝ} (hτ : 0 < τ) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (k : ℕ) :
    ∀ t : ℝ, 0 < t → ∫⁻ v, pathK K τ t w k v = ∫⁻ x, K (k * τ + t) x x * w x := by
  induction k with
  | zero =>
    intro t _
    have hm : Measurable fun x => K t x x * w x := ((hKm t).comp (measurable_id.prodMk measurable_id)).mul hw
    have h1 := (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp (f := fun x => K t x x * w x) hm
    rw [show ((0 : ℕ) : ℝ) * τ + t = t by simp, ← h1]
    refine lintegral_congr fun v => ?_
    simp [pathK, MeasurableEquiv.funUnique]
  | succ k ih =>
    intro t ht
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))).symm
    have h0 := lintegral_prod_symm' (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin (k + 1) → ℝ)))
      (fun z => pathK K τ t w (k + 1) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))).symm z))
      ((measurable_pathK hKm τ t hw (k + 1)).comp hmp.measurable)
    rw [← hmp.lintegral_comp (measurable_pathK hKm τ t hw (k + 1)), Measure.volume_eq_prod, h0]
    have h1 : ∀ (u : Fin (k + 1) → ℝ) (x : ℝ), pathK K τ t w (k + 1)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))).symm (x, u)) =
        (∏ j : Fin k, K τ (u j.castSucc) (u j.succ)) * w (u 0) * (K τ (u (Fin.last k)) x * K t x (u 0)) := by
      intro u x
      set v := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))).symm (x, u) with hv
      have hv1 : v (Fin.last (k + 1)) = x := by
        rw [hv]; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      have hv2 : ∀ j : Fin (k + 1), v j.castSucc = u j := fun j => by
        rw [hv]; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      have hv0 : v 0 = u 0 := hv2 0
      rw [pathK, Fin.prod_univ_castSucc, hv0, hv1]
      have h2 : ∀ j : Fin k, v j.castSucc.succ = u j.succ := fun j => by rw [← hv2 j.succ, Fin.succ_castSucc]
      have h3 : v (Fin.last k).succ = x := by rw [Fin.succ_last]; exact hv1
      simp_rw [h2, hv2, h3]
      ring
    simp_rw [h1]
    have h2 : ∀ u : Fin (k + 1) → ℝ, ∫⁻ x : ℝ, (∏ j : Fin k, K τ (u j.castSucc) (u j.succ)) * w (u 0) * (K τ (u (Fin.last k)) x * K t x (u 0)) =
        pathK K τ (τ + t) w k u := fun u => by
      have hm1 : Measurable fun x : ℝ => K τ (u (Fin.last k)) x := (hKm τ).comp (measurable_const.prodMk measurable_id)
      have hm2 : Measurable fun x : ℝ => K t x (u 0) := (hKm t).comp (measurable_id.prodMk measurable_const)
      have hm3 : Measurable fun x : ℝ => K τ (u (Fin.last k)) x * K t x (u 0) := hm1.mul hm2
      rw [lintegral_const_mul _ hm3, hK τ t hτ ht, pathK]
      ring
    simp_rw [h2]
    rw [ih (τ + t) (by positivity)]
    refine lintegral_congr fun x => ?_
    congr 2
    push_cast; ring

lemma prod_fin_ringK (k : ℕ) (h : ℝ → ℝ → ℝ≥0∞) (v : Fin (k + 1) → ℝ) : ∏ j : Fin (k + 1), h (v j) (v (j + 1)) =
    (∏ j : Fin k, h (v j.castSucc) (v j.succ)) * h (v (Fin.last k)) (v 0) := by
  rw [Fin.prod_univ_castSucc, Fin.last_add_one]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [Fin.coeSucc_eq_succ]

lemma ring_eq_pathK (k : ℕ) [NeZero (k + 1)] (τ : ℝ) (v : ZMod (k + 1) → ℝ) :
    ∏ j : ZMod (k + 1), K τ (v j) (v (j + 1)) = pathK K τ τ (fun _ => 1) k v :=
  (prod_fin_ringK k (K τ) v).trans (mul_one _).symm

/-- The integral over a ring of `n` points. -/
lemma lintegral_ringK (hKm : ∀ t, Measurable fun p : ℝ × ℝ => K t p.1 p.2)
    (hK : ∀ s t, 0 < s → 0 < t → ∀ u v, ∫⁻ x, K s u x * K t x v = K (s + t) u v) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) [NeZero n] :
    ∫⁻ v : ZMod n → ℝ, ∏ j, K τ (v j) (v (j + 1)) = ∫⁻ x, K (n * τ) x x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  have h3 := lintegral_pathK hKm hK hτ (w := fun _ => 1) measurable_const k τ hτ
  simp only [mul_one] at h3
  rw [show ((k + 1 : ℕ) : ℝ) * τ = k * τ + τ by push_cast; ring, ← h3]
  exact lintegral_congr fun v => ring_eq_pathK k τ v

end Peel

section Mehler

/-- The kernel of the oscillator. -/
noncomputable def meh (σ t u v : ℝ) : ℝ :=
  Real.sqrt (σ / (2 * Real.pi * Real.sinh t)) * Real.exp (-(σ * (((u ^ 2 + v ^ 2) * Real.cosh t - 2 * u * v) / (2 * Real.sinh t))))

lemma meh_nonneg (σ t u v : ℝ) : 0 ≤ meh σ t u v := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

lemma continuous_meh (σ t : ℝ) : Continuous fun p : ℝ × ℝ => meh σ t p.1 p.2 := by
  unfold meh; fun_prop

lemma meh_exponent {sa sb ca cb : ℝ} (hsa : 0 < sa) (hsb : 0 < sb) (hca : 0 < ca) (hcb : 0 < cb) (ha : ca ^ 2 = 1 + sa ^ 2) (hb : cb ^ 2 = 1 + sb ^ 2) (u v x : ℝ) :
    ((u ^ 2 + x ^ 2) * ca - 2 * u * x) / (2 * sa) + ((x ^ 2 + v ^ 2) * cb - 2 * x * v) / (2 * sb) =
      ((u ^ 2 + v ^ 2) * (ca * cb + sa * sb) - 2 * u * v) / (2 * (sa * cb + ca * sb)) +
        (sa * cb + ca * sb) / (2 * sa * sb) * (x - (u * sb + v * sa) / (sa * cb + ca * sb)) ^ 2 := by
  have hS : 0 < sa * cb + ca * sb := by positivity
  have h1 : ((u ^ 2 + x ^ 2) * ca - 2 * u * x) / (2 * sa) + ((x ^ 2 + v ^ 2) * cb - 2 * x * v) / (2 * sb) -
      (((u ^ 2 + v ^ 2) * (ca * cb + sa * sb) - 2 * u * v) / (2 * (sa * cb + ca * sb)) +
        (sa * cb + ca * sb) / (2 * sa * sb) * (x - (u * sb + v * sa) / (sa * cb + ca * sb)) ^ 2) =
      (sb ^ 2 * u ^ 2 * (ca ^ 2 - 1 - sa ^ 2) + sa ^ 2 * v ^ 2 * (cb ^ 2 - 1 - sb ^ 2)) / (2 * sa * sb * (sa * cb + ca * sb)) := by
    field_simp
    ring
  have h2 : ca ^ 2 - 1 - sa ^ 2 = 0 := by rw [ha]; ring
  have h3 : cb ^ 2 - 1 - sb ^ 2 = 0 := by rw [hb]; ring
  rw [h2, h3, mul_zero, mul_zero, add_zero, zero_div] at h1
  linarith

/-- The kernels form a semigroup. -/
lemma lintegral_meh_mul {σ : ℝ} (hσ : 0 < σ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    ∫⁻ x, ENNReal.ofReal (meh σ a u x) * ENNReal.ofReal (meh σ b x v) = ENNReal.ofReal (meh σ (a + b) u v) := by
  have hpi := Real.pi_pos
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.2 hb
  have hca := Real.cosh_pos a
  have hcb := Real.cosh_pos b
  have hS : 0 < Real.sinh (a + b) := Real.sinh_pos_iff.2 (by linarith)
  have hSe : Real.sinh (a + b) = Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b := Real.sinh_add a b
  set A : ℝ := σ * (Real.sinh (a + b) / (2 * Real.sinh a * Real.sinh b)) with hA
  set m : ℝ := (u * Real.sinh b + v * Real.sinh a) / Real.sinh (a + b) with hm
  set E : ℝ := Real.exp (-(σ * (((u ^ 2 + v ^ 2) * Real.cosh (a + b) - 2 * u * v) / (2 * Real.sinh (a + b))))) with hE
  set K : ℝ := Real.sqrt (σ / (2 * Real.pi * Real.sinh a)) * Real.sqrt (σ / (2 * Real.pi * Real.sinh b)) * E with hK
  have hA0 : 0 < A := by positivity
  have h1 : ∀ x, meh σ a u x * meh σ b x v = K * Real.exp (-A * (x - m) ^ 2) := fun x => by
    have h2 := meh_exponent hsa hsb hca hcb (by rw [Real.cosh_sq]; ring) (by rw [Real.cosh_sq]; ring) u v x
    rw [← hSe, ← Real.cosh_add, ← hm] at h2
    have h3 : -(σ * (((u ^ 2 + x ^ 2) * Real.cosh a - 2 * u * x) / (2 * Real.sinh a))) + -(σ * (((x ^ 2 + v ^ 2) * Real.cosh b - 2 * x * v) / (2 * Real.sinh b))) =
        -(σ * (((u ^ 2 + v ^ 2) * Real.cosh (a + b) - 2 * u * v) / (2 * Real.sinh (a + b)))) + -A * (x - m) ^ 2 := by
      rw [hA]; linear_combination -σ * h2
    calc meh σ a u x * meh σ b x v = Real.sqrt (σ / (2 * Real.pi * Real.sinh a)) * Real.sqrt (σ / (2 * Real.pi * Real.sinh b)) *
          (Real.exp (-(σ * (((u ^ 2 + x ^ 2) * Real.cosh a - 2 * u * x) / (2 * Real.sinh a)))) *
            Real.exp (-(σ * (((x ^ 2 + v ^ 2) * Real.cosh b - 2 * x * v) / (2 * Real.sinh b))))) := by rw [meh, meh]; ring
      _ = _ := by rw [← Real.exp_add, h3, Real.exp_add, hK, hE]; ring
  have h2 : ∫ x, Real.exp (-A * (x - m) ^ 2) = Real.sqrt (Real.pi / A) := by
    rw [integral_sub_right_eq_self (fun x => Real.exp (-A * x ^ 2)) m, integral_gaussian]
  have hint : Integrable fun x => K * Real.exp (-A * (x - m) ^ 2) := ((integrable_exp_neg_mul_sq hA0).comp_sub_right m).const_mul K
  have h3 : K * Real.sqrt (Real.pi / A) = meh σ (a + b) u v := by
    have h4 : Real.sqrt (σ / (2 * Real.pi * Real.sinh a)) * Real.sqrt (σ / (2 * Real.pi * Real.sinh b)) * Real.sqrt (Real.pi / A) =
        Real.sqrt (σ / (2 * Real.pi * Real.sinh (a + b))) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; rw [hA]; field_simp
    rw [meh, hK, ← h4]; ring
  have h7 : ∀ x, ENNReal.ofReal (meh σ a u x) * ENNReal.ofReal (meh σ b x v) = ENNReal.ofReal (K * Real.exp (-A * (x - m) ^ 2)) := fun x => by
    rw [← ENNReal.ofReal_mul (meh_nonneg _ _ _ _), h1]
  simp_rw [h7]
  have h8 : 0 ≤ᵐ[volume] fun x => K * Real.exp (-A * (x - m) ^ 2) := Eventually.of_forall fun x => by
    change 0 ≤ K * Real.exp (-A * (x - m) ^ 2)
    rw [← h1]; exact mul_nonneg (meh_nonneg _ _ _ _) (meh_nonneg _ _ _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint h8, integral_const_mul, h2, h3]

/-- The trace of the kernel. -/
lemma lintegral_meh_diag {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) : ∫⁻ x, ENNReal.ofReal (meh σ t x x) = ENNReal.ofReal (1 / (2 * Real.sinh (t / 2))) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sinh (t / 2) := Real.sinh_pos_iff.2 (by linarith)
  have hst : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
  have hc : Real.cosh t = 1 + 2 * Real.sinh (t / 2) ^ 2 := by
    rw [show t = 2 * (t / 2) by ring, Real.cosh_two_mul, Real.cosh_sq]
    rw [show 2 * (t / 2) / 2 = t / 2 by ring]; ring
  set A : ℝ := σ * (2 * Real.sinh (t / 2) ^ 2) / Real.sinh t with hA
  have hA0 : 0 < A := by positivity
  have h1 : ∀ x, meh σ t x x = Real.sqrt (σ / (2 * Real.pi * Real.sinh t)) * Real.exp (-A * x ^ 2) := fun x => by
    rw [meh, hc, hA]
    congr 2
    field_simp; ring
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hA0).const_mul _) (Eventually.of_forall fun x => by positivity),
    integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), hA]
  field_simp

variable (n : ℕ) [NeZero n]

/-- The weight of the oscillator on the ring as a product of kernels. -/
lemma prod_meh {w s ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (hsε : Real.sinh s = w * ε) (χ : ZMod n → ℝ) :
    ∏ j, meh (w * Real.cosh s) (2 * s) (χ j) (χ (j + 1)) = (4 * Real.pi * ε) ^ (-(n : ℝ) / 2) * Real.exp (-quadR (oscM n ε w) χ) := by
  have hpi := Real.pi_pos
  have hc := Real.cosh_pos s
  have hc2 : Real.cosh (2 * s) = 1 + 2 * (w * ε) ^ 2 := by rw [Real.cosh_two_mul, Real.cosh_sq, hsε]; ring
  have hs2 : Real.sinh (2 * s) = 2 * (w * ε) * Real.cosh s := by rw [Real.sinh_two_mul, hsε]
  have h1 : ∀ j, meh (w * Real.cosh s) (2 * s) (χ j) (χ (j + 1)) =
      Real.sqrt (1 / (4 * Real.pi * ε)) * Real.exp (-((χ (j + 1) - χ j) ^ 2 / (4 * ε) + ε * w ^ 2 / 2 * (χ j ^ 2 + χ (j + 1) ^ 2))) := fun j => by
    rw [meh, hc2, hs2]
    congr 2
    · field_simp; ring
    · field_simp; ring
  have h2 : ∑ j, ((χ (j + 1) - χ j) ^ 2 / (4 * ε) + ε * w ^ 2 / 2 * (χ j ^ 2 + χ (j + 1) ^ 2)) = quadR (oscM n ε w) χ := by
    rw [quadR_oscM n hε, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    have h3 : ∑ j, χ (j + 1) ^ 2 = ∑ j, χ j ^ 2 := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun j => χ j ^ 2
    rw [← Finset.mul_sum, Finset.sum_add_distrib, h3, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, h2, Finset.prod_const, Finset.card_univ, ZMod.card]
  congr 1
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1; ring

/-- **The partition function of the oscillator on a ring of `n` points** is `1/(2 sinh (n s))`. -/
theorem norm0_osc {w s ε : ℝ} (hw : 0 < w) (hs : 0 < s) (hε : 0 < ε) (hsε : Real.sinh s = w * ε) :
    (4 * Real.pi * ε) ^ (-(n : ℝ) / 2) * norm0 (oscM n ε w) = 1 / (2 * Real.sinh (n * s)) := by
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hσ : 0 < w * Real.cosh s := mul_pos hw (Real.cosh_pos s)
  have hsn : 0 < Real.sinh (n * s) := Real.sinh_pos_iff.2 (by positivity)
  have h1 := lintegral_ringK (K := fun t u v => ENNReal.ofReal (meh (w * Real.cosh s) t u v))
    (fun t => ENNReal.measurable_ofReal.comp (continuous_meh _ t).measurable) (fun a b ha hb u v => lintegral_meh_mul hσ ha hb u v) (show 0 < 2 * s by linarith) n
  have h2 : ∀ χ : ZMod n → ℝ, ∏ j, ENNReal.ofReal (meh (w * Real.cosh s) (2 * s) (χ j) (χ (j + 1))) =
      ENNReal.ofReal ((4 * Real.pi * ε) ^ (-(n : ℝ) / 2) * Real.exp (-quadR (oscM n ε w) χ)) := fun χ => by
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => meh_nonneg _ _ _ _, prod_meh n hw hε hsε]
  simp_rw [h2] at h1
  have h3 : ∀ χ : ZMod n → ℝ, (ε * w ^ 2) * LeeYangCubic.sq χ ≤ quadR (oscM n ε w) χ := oscM_pos n hε
  have hint := (integrable_weight (M := oscM n ε w) (by positivity) h3).const_mul ((4 * Real.pi * ε) ^ (-(n : ℝ) / 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun χ => by positivity), integral_const_mul,
    lintegral_meh_diag hσ (by positivity), show (n : ℝ) * (2 * s) / 2 = n * s by ring] at h1
  have h4 := norm0_pos (M := oscM n ε w) (by positivity) h3
  have h5 : ∫ χ : ZMod n → ℝ, Real.exp (-quadR (oscM n ε w) χ) = norm0 (oscM n ε w) := rfl
  rw [h5] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h1

end Mehler

end RingLaw

end

section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
open LeeYangCubic FalseVacuum TorusField

set_option linter.unusedSectionVars false

namespace RingLaw

/-! ### The cosine: a lower bound of the partition function at real `λ` -/

section Second

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ ι : Type*} {η : κ → Ω → ℝ}

lemma cubic_expand (h : StdNormal η P) (T : Finset κ) (a b : κ → ℝ) (β : ℝ) :
    Integrable (fun ω => (lin η T a ω ^ 3 - β * lin η T a ω) * (lin η T b ω ^ 3 - β * lin η T b ω)) P ∧
    ∫ ω, (lin η T a ω ^ 3 - β * lin η T a ω) * (lin η T b ω ^ 3 - β * lin η T b ω) ∂P =
      9 * dotp T a a * dotp T a b * dotp T b b + 6 * dotp T a b ^ 3 - β * (3 * dotp T a a * dotp T a b) - β * (3 * dotp T b b * dotp T a b) + β ^ 2 * dotp T a b := by
  have i1 : Integrable (fun ω => lin η T a ω ^ 3 * lin η T b ω ^ 3) P := h.integrable_mono T a b 3 3
  have i2 : Integrable (fun ω => β * (lin η T a ω ^ 3 * lin η T b ω)) P := by
    simpa only [pow_one] using (h.integrable_mono T a b 3 1).const_mul β
  have i3 : Integrable (fun ω => β * (lin η T b ω ^ 3 * lin η T a ω)) P := by
    simpa only [pow_one] using (h.integrable_mono T b a 3 1).const_mul β
  have i4 : Integrable (fun ω => β ^ 2 * (lin η T a ω * lin η T b ω)) P := by
    simpa only [pow_one] using (h.integrable_mono T a b 1 1).const_mul (β ^ 2)
  have h1 : ∀ ω, (lin η T a ω ^ 3 - β * lin η T a ω) * (lin η T b ω ^ 3 - β * lin η T b ω) =
      lin η T a ω ^ 3 * lin η T b ω ^ 3 - β * (lin η T a ω ^ 3 * lin η T b ω) - β * (lin η T b ω ^ 3 * lin η T a ω) + β ^ 2 * (lin η T a ω * lin η T b ω) := fun ω => by ring
  simp_rw [h1]
  have j1 : Integrable (fun ω => lin η T a ω ^ 3 * lin η T b ω ^ 3 - β * (lin η T a ω ^ 3 * lin η T b ω)) P := i1.sub i2
  have j2 : Integrable (fun ω => lin η T a ω ^ 3 * lin η T b ω ^ 3 - β * (lin η T a ω ^ 3 * lin η T b ω) - β * (lin η T b ω ^ 3 * lin η T a ω)) P := j1.sub i3
  refine ⟨j2.add i4, ?_⟩
  rw [integral_add j2 i4, integral_sub j1 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    h.integral_cube_mul_cube, h.integral_cube_mul, h.integral_cube_mul, h.integral_mul, dotp_comm T b a]

/-- **Wick's theorem** for the second moment of `∑ (X³ - β X)`, where all variables `X` have the variance `c`. -/
theorem second_moment [Fintype ι] (h : StdNormal η P) (T : Finset κ) (a : ι → κ → ℝ) {c : ℝ} (hc : ∀ x, dotp T (a x) (a x) = c) (β : ℝ) :
    Integrable (fun ω => (∑ x, (lin η T (a x) ω ^ 3 - β * lin η T (a x) ω)) ^ 2) P ∧
    ∫ ω, (∑ x, (lin η T (a x) ω ^ 3 - β * lin η T (a x) ω)) ^ 2 ∂P = 6 * ∑ x, ∑ y, dotp T (a x) (a y) ^ 3 + (3 * c - β) ^ 2 * ∑ x, ∑ y, dotp T (a x) (a y) := by
  have h1 : ∀ ω, (∑ x, (lin η T (a x) ω ^ 3 - β * lin η T (a x) ω)) ^ 2 =
      ∑ x, ∑ y, (lin η T (a x) ω ^ 3 - β * lin η T (a x) ω) * (lin η T (a y) ω ^ 3 - β * lin η T (a y) ω) := fun ω => by rw [pow_two, Finset.sum_mul_sum]
  simp_rw [h1]
  have h2 := fun x y => cubic_expand h T (a x) (a y) β
  refine ⟨integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (h2 x y).1, ?_⟩
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (h2 x y).1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (h2 x y).1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(h2 x y).2, hc x, hc y]; ring

end Second

section Cosine

variable (n : ℕ) [NeZero n]

/-- The index of the independent variables. -/
def idx : ZMod n ⊕ ZMod n → ℤ × ℤ
  | Sum.inl j => ((j.val : ℤ), 0)
  | Sum.inr j => ((j.val : ℤ), 1)

lemma idx_injective : Function.Injective (idx n) := by
  rintro (i | i) (j | j) h
  · have h1 := congrArg Prod.fst h
    simp only [idx, Nat.cast_inj] at h1
    rw [ZMod.val_injective n h1]
  · have h1 := congrArg Prod.snd h; simp [idx] at h1
  · have h1 := congrArg Prod.snd h; simp [idx] at h1
  · have h1 := congrArg Prod.fst h
    simp only [idx, Nat.cast_inj] at h1
    rw [ZMod.val_injective n h1]

/-- The action `ε ∑ (χ³ - β χ)`. -/
noncomputable def act (ε β : ℝ) (χ : ZMod n → ℝ) : ℝ := ε * ∑ j, (χ j ^ 3 - β * χ j)

lemma continuous_act (ε β : ℝ) : Continuous (act n ε β) := by unfold act; fun_prop

/-- **At real `λ` the integral over closed paths is the integral over the oscillator of a phase**, on the line `u = v - i κ` with `w² = 3κ`: the potential is
`κλ - κ³ + w² v² + i (v³ - β v)`, `β = 3κ² - λ`. -/
lemma ringZ_real {T : ℝ} (hT : 0 < T) (w lam : ℝ) : ringZ n T (w ^ 2 / 3) lam =
    ((Real.exp (-(T * (w ^ 2 / 3 * lam - (w ^ 2 / 3) ^ 3))) * (4 * Real.pi * (T / n)) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      ∫ χ : ZMod n → ℝ, (Real.exp (-quadR (oscM n (T / n) w) χ) : ℂ) * Complex.exp (-(Complex.I * (act n (T / n) (3 * (w ^ 2 / 3) ^ 2 - lam) χ : ℂ))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hε : 0 < T / n := by positivity
  have key : ∀ χ : ZMod n → ℝ, Complex.exp (-∑ j,
      ((((χ (j + 1) : ℂ) - ((w ^ 2 / 3 : ℝ) : ℂ) * Complex.I) - ((χ j : ℂ) - ((w ^ 2 / 3 : ℝ) : ℂ) * Complex.I)) ^ 2 / (4 * (T / n : ℝ)) +
        Complex.I * (T / n : ℝ) * (((χ j : ℂ) - ((w ^ 2 / 3 : ℝ) : ℂ) * Complex.I) ^ 3 + (lam : ℂ) * ((χ j : ℂ) - ((w ^ 2 / 3 : ℝ) : ℂ) * Complex.I)))) =
      (Real.exp (-(T * (w ^ 2 / 3 * lam - (w ^ 2 / 3) ^ 3))) : ℂ) *
        ((Real.exp (-quadR (oscM n (T / n) w) χ) : ℂ) * Complex.exp (-(Complex.I * (act n (T / n) (3 * (w ^ 2 / 3) ^ 2 - lam) χ : ℂ)))) := fun χ => by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, quadR_oscM n hε, act]
    congr 1
    have hT' : (T : ℂ) = ∑ _j : ZMod n, ((T / n : ℝ) : ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast; field_simp
    push_cast
    rw [show -((T : ℂ) * ((w : ℂ) ^ 2 / 3 * lam - ((w : ℂ) ^ 2 / 3) ^ 3)) = ∑ _j : ZMod n, -(((T / n : ℝ) : ℂ) * ((w : ℂ) ^ 2 / 3 * lam - ((w : ℂ) ^ 2 / 3) ^ 3)) by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← hT'], ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    linear_combination ((T : ℂ) / n * (3 * (χ j : ℂ) ^ 2 * ((w : ℂ) ^ 2 / 3) + ((w : ℂ) ^ 2 / 3) * lam - 3 * Complex.I * (χ j : ℂ) * ((w : ℂ) ^ 2 / 3) ^ 2 -
      ((w : ℂ) ^ 2 / 3) ^ 3 + ((w : ℂ) ^ 2 / 3) ^ 3 * Complex.I ^ 2)) * Complex.I_sq
  rw [ringZ]
  simp_rw [key]
  rw [integral_const_mul]
  push_cast; ring

/-- The frequency for which `n` points on the ring of the length `T` give `n s = y` exactly. -/
noncomputable def freq (T y : ℝ) : ℝ := (n : ℝ) / T * Real.sinh (y / n)

lemma freq_pos {T y : ℝ} (hT : 0 < T) (hy : 0 < y) : 0 < freq n T y := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact mul_pos (by positivity) (Real.sinh_pos_iff.2 (by positivity))

lemma sinh_freq {T y : ℝ} (hT : 0 < T) : Real.sinh (y / n) = freq n T y * (T / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [freq]; field_simp

/-- The field at the point `x` as a linear function of independent normal variables. -/
noncomputable def fld (T y : ℝ) (ξ : Noise) (x : ZMod n) : ℝ :=
  lin (fun k (ξ : Noise) => ξ (idx n k)) Finset.univ (coef (oscB n (T / n) (freq n T y)) (fun x y' => cov n (freq n T y) (y / n) (x - y')) x) ξ

lemma dotp_fld {T y : ℝ} (hT : 0 < T) (hy : 0 < y) (x x' : ZMod n) :
    dotp Finset.univ (coef (oscB n (T / n) (freq n T y)) (fun x y' => cov n (freq n T y) (y / n) (x - y')) x)
      (coef (oscB n (T / n) (freq n T y)) (fun x y' => cov n (freq n T y) (y / n) (x - y')) x') = cov n (freq n T y) (y / n) (x - x') := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact dotp_coef (inverse_osc n (freq_pos n hT hy) (by positivity) (by positivity) (sinh_freq n hT)) (oscB_mul n (by positivity) _) x x'

/-- **Eq. (A.2) on the lattice**: the integral over closed paths is the partition function of the oscillator times the average of a phase. -/
theorem ringZ_expect {T y κ : ℝ} (hT : 0 < T) (hy : 0 < y) (hκ : 0 < κ) (lam : ℝ) : ringZ n T κ lam =
    ((Real.exp (-(T * (freq n T y ^ 2 / 3 * lam - (freq n T y ^ 2 / 3) ^ 3))) / (2 * Real.sinh y) : ℝ) : ℂ) *
      ∫ ξ, Complex.exp (-(Complex.I * (act n (T / n) (3 * (freq n T y ^ 2 / 3) ^ 2 - lam) (fld n T y ξ) : ℂ))) ∂noise := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hw := freq_pos n hT hy
  have hs : 0 < y / n := by positivity
  have hε : 0 < T / n := by positivity
  have hsε := sinh_freq n (y := y) hT
  rw [ringZ_indep n hT hκ (show 0 < freq n T y ^ 2 / 3 by positivity), ringZ_real n hT]
  have hc : Continuous fun χ : ZMod n → ℝ => Complex.exp (-(Complex.I * (act n (T / n) (3 * (freq n T y ^ 2 / 3) ^ 2 - lam) χ : ℂ))) :=
    Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_act n _ _))).neg)
  rw [gauss_transfer (stdNormal_noise (idx_injective n)) (inverse_osc n hw hs hε hsε) (show 0 < T / n * freq n T y ^ 2 by positivity) (oscM_pos n hε)
    (oscB_mul n hε _) hc, ← mul_assoc, ← Complex.ofReal_mul, mul_assoc, norm0_osc n hw hs hε hsε, show (n : ℝ) * (y / n) = y by field_simp, mul_one_div]
  rfl

/-- The second moment of the action. -/
lemma act_sq {T y : ℝ} (hT : 0 < T) (hy : 0 < y) (β : ℝ) :
    Integrable (fun ξ => act n (T / n) β (fld n T y ξ) ^ 2) noise ∧
    ∫ ξ, act n (T / n) β (fld n T y ξ) ^ 2 ∂noise =
      T * (T / n) * (6 * ∑ j, cov n (freq n T y) (y / n) j ^ 3 + (3 * cov n (freq n T y) (y / n) 0 - β) ^ 2 * ∑ j, cov n (freq n T y) (y / n) j) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 := second_moment (stdNormal_noise (idx_injective n)) Finset.univ
    (coef (oscB n (T / n) (freq n T y)) (fun x y' => cov n (freq n T y) (y / n) (x - y'))) (c := cov n (freq n T y) (y / n) 0)
    (fun x => by rw [dotp_fld n hT hy, sub_self]) β
  have h2 : ∀ ξ, act n (T / n) β (fld n T y ξ) ^ 2 = (T / n) ^ 2 * (∑ x, (fld n T y ξ x ^ 3 - β * fld n T y ξ x)) ^ 2 := fun ξ => by rw [act, mul_pow]
  simp_rw [h2]
  refine ⟨h1.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  have h3 : ∀ f : ZMod n → ℝ, ∑ x, ∑ x', f (x - x') = n * ∑ j, f j := fun f => by
    have h4 : ∀ x, ∑ x', f (x - x') = ∑ j, f j := fun x => Equiv.sum_comp (Equiv.subLeft x) f
    simp_rw [h4]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h5 : ∫ ξ, (∑ x, (fld n T y ξ x ^ 3 - β * fld n T y ξ x)) ^ 2 ∂noise =
      6 * ∑ x, ∑ x', cov n (freq n T y) (y / n) (x - x') ^ 3 + (3 * cov n (freq n T y) (y / n) 0 - β) ^ 2 * ∑ x, ∑ x', cov n (freq n T y) (y / n) (x - x') := by
    refine h1.2.trans ?_
    simp_rw [dotp_fld n hT hy]
  rw [h5, h3 fun j => cov n (freq n T y) (y / n) j ^ 3, h3 (cov n (freq n T y) (y / n))]
  field_simp

/-- The lower bound for a finite number of points. -/
lemma re_ringZ_ge {T y κ : ℝ} (hT : 0 < T) (hy : 0 < y) (hκ : 0 < κ) (lam : ℝ) :
    Real.exp (-(T * (freq n T y ^ 2 / 3 * lam - (freq n T y ^ 2 / 3) ^ 3))) / (2 * Real.sinh y) *
      (1 - 1 / 2 * (T * (T / n) * (6 * ∑ j, cov n (freq n T y) (y / n) j ^ 3 +
        (3 * cov n (freq n T y) (y / n) 0 - (3 * (freq n T y ^ 2 / 3) ^ 2 - lam)) ^ 2 * ∑ j, cov n (freq n T y) (y / n) j))) ≤ (ringZ n T κ lam).re := by
  have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
  rw [ringZ_expect n hT hy hκ lam, Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set β := 3 * (freq n T y ^ 2 / 3) ^ 2 - lam with hβ
  obtain ⟨h1, h2⟩ := act_sq n hT hy β
  have hm : Measurable fun ξ => act n (T / n) β (fld n T y ξ) := by
    refine (continuous_act n (T / n) β).measurable.comp (Measurable.of_eval fun x => ?_)
    exact (stdNormal_noise (idx_injective n)).measurable_lin _ _
  have hcosm : Measurable fun ξ => Real.cos (act n (T / n) β (fld n T y ξ)) := Real.measurable_cos.comp hm
  have hcos : Integrable (fun ξ => Real.cos (act n (T / n) β (fld n T y ξ))) noise :=
    Integrable.mono' (integrable_const 1) hcosm.aestronglyMeasurable (Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hexp : Integrable (fun ξ => Complex.exp (-(Complex.I * (act n (T / n) β (fld n T y ξ) : ℂ)))) noise := by
    refine Integrable.mono' (integrable_const 1) ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (Complex.measurable_exp.comp ((measurable_const.mul (Complex.measurable_ofReal.comp hm)).neg)).aestronglyMeasurable
    · rw [Complex.norm_exp]; simp
  have h3 : (∫ ξ, Complex.exp (-(Complex.I * (act n (T / n) β (fld n T y ξ) : ℂ))) ∂noise).re = ∫ ξ, Real.cos (act n (T / n) β (fld n T y ξ)) ∂noise := by
    have h4 := (Complex.reCLM.integral_comp_comm hexp).symm
    refine h4.trans (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
    beta_reduce
    rw [Complex.reCLM_apply, show -(Complex.I * (act n (T / n) β (fld n T y ξ) : ℂ)) = ((-act n (T / n) β (fld n T y ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [h3, ← h2]
  have h5 : ∫ ξ, (1 - 1 / 2 * act n (T / n) β (fld n T y ξ) ^ 2) ∂noise = 1 - 1 / 2 * ∫ ξ, act n (T / n) β (fld n T y ξ) ^ 2 ∂noise := by
    rw [integral_sub (integrable_const 1) (h1.const_mul _), integral_const_mul, integral_const]; simp
  rw [← h5]
  refine integral_mono ((integrable_const 1).sub (h1.const_mul _)) hcos fun ξ => ?_
  have h6 := Real.one_sub_sq_div_two_le_cos (x := act n (T / n) β (fld n T y ξ))
  beta_reduce
  linarith

end Cosine

end RingLaw

end

section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
open LeeYangCubic FalseVacuum TorusField

set_option linter.unusedSectionVars false

namespace RingLaw

/-! ### The limit of a large number of points: mean square and lower bound -/

section Limits

/-- `n sinh (y/n) → y`. -/
lemma tendsto_freq (T y : ℝ) : Tendsto (fun n : ℕ => freq (n + 1) T y) atTop (𝓝 (y / T)) := by
  have h1 : HasDerivAt (fun t : ℝ => Real.sinh (y * t)) y 0 := by
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul y).sinh
    simpa using h2
  have h2 := h1.tendsto_slope_zero
  have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), Eventually.of_forall fun n => ?_⟩
    exact ne_of_gt (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have h4 := (h2.comp h3).mul_const (1 / T)
  rw [mul_one_div] at h4
  refine h4.congr fun n => ?_
  simp only [Function.comp_apply, zero_add, mul_zero, Real.sinh_zero, sub_zero, smul_eq_mul, freq]
  rw [one_div, inv_inv]; push_cast
  rw [mul_one_div, div_eq_mul_inv y, div_mul_eq_mul_div]

lemma tendsto_step (y : ℝ) : Tendsto (fun n : ℕ => y / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul y
  rw [mul_zero] at h1
  refine h1.congr fun n => ?_
  push_cast; ring

/-- The mean square of the action, as a function of `β`, the step `s = y/n`, and the frequency `w`. -/
noncomputable def msq (T y β s w : ℝ) : ℝ :=
  6 * T * (Real.sinh (3 * y) * Real.cosh (3 * s) / (3 + 4 * Real.sinh s ^ 2) + 3 * Real.sinh y * Real.cosh s) / (4 * w * (2 * w * Real.cosh s * Real.sinh y) ^ 3) +
    T * (3 * Real.cosh y / (2 * w * Real.cosh s * Real.sinh y) - β) ^ 2 / (2 * w ^ 2)

lemma msq_eq (n : ℕ) [NeZero n] {T y : ℝ} (hT : 0 < T) (hy : 0 < y) (β : ℝ) :
    T * (T / n) * (6 * ∑ j, cov n (freq n T y) (y / n) j ^ 3 + (3 * cov n (freq n T y) (y / n) 0 - β) ^ 2 * ∑ j, cov n (freq n T y) (y / n) j) =
      msq T y β (y / n) (freq n T y) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hw := freq_pos n hT hy
  have hs : 0 < y / n := by positivity
  have hε : 0 < T / n := by positivity
  have hsε := sinh_freq n (y := y) hT
  have hny : (n : ℝ) * (y / n) = y := by field_simp
  have hny3 : (n : ℝ) * (3 * (y / n)) = 3 * y := by field_simp
  have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
  have h0 : cov n (freq n T y) (y / n) 0 = Real.cosh y / (2 * freq n T y * Real.cosh (y / n) * Real.sinh y) := by
    rw [cov, prof, ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero, mul_comm (y / n), hny]
  rw [sum_cov n hw hs hε hsε, sum_cov_cube n hs, h0, hny, hny3, Real.sinh_three_mul (y / n)]
  have hT' : T / n = Real.sinh (y / n) / freq n T y := by rw [hsε]; field_simp
  have hss : 0 < Real.sinh (y / n) := Real.sinh_pos_iff.2 hs
  have hc := Real.cosh_pos (y / n)
  rw [hT', msq]
  generalize Real.sinh (3 * y) = S3
  generalize Real.cosh (3 * (y / n)) = C3
  generalize Real.sinh (y / n) = σ at *
  generalize Real.cosh (y / n) = c at *
  generalize Real.cosh y = Cy
  generalize Real.sinh y = Sy at *
  generalize freq n T y = w at *
  have h3 : 4 * σ ^ 3 + 3 * σ = σ * (3 + 4 * σ ^ 2) := by ring
  rw [h3]
  have h4 : 0 < 3 + 4 * σ ^ 2 := by positivity
  field_simp

lemma tendsto_msq {T y β : ℝ} {βn wn : ℕ → ℝ} {w : ℝ} (hw : 0 < w) (hy : 0 < y) (hβ : Tendsto βn atTop (𝓝 β)) (hwn : Tendsto wn atTop (𝓝 w)) :
    Tendsto (fun n : ℕ => msq T y (βn n) (y / ((n + 1 : ℕ) : ℝ)) (wn n)) atTop (𝓝 (msq T y β 0 w)) := by
  have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
  have hs := tendsto_step y
  have c1 : Tendsto (fun n : ℕ => Real.cosh (3 * (y / ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 (Real.cosh (3 * 0))) := (Real.continuous_cosh.tendsto _).comp (hs.const_mul 3)
  have c2 : Tendsto (fun n : ℕ => Real.cosh (y / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (Real.cosh 0)) := (Real.continuous_cosh.tendsto _).comp hs
  have c3 : Tendsto (fun n : ℕ => Real.sinh (y / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (Real.sinh 0)) := (Real.continuous_sinh.tendsto _).comp hs
  have hc := Real.cosh_pos (0 : ℝ)
  have d1 : Tendsto (fun n : ℕ => 2 * wn n * Real.cosh (y / ((n + 1 : ℕ) : ℝ)) * Real.sinh y) atTop (𝓝 (2 * w * Real.cosh 0 * Real.sinh y)) :=
    ((hwn.const_mul 2).mul c2).mul_const _
  have e1 := (((c1.const_mul (Real.sinh (3 * y))).div (((c3.pow 2).const_mul 4).const_add 3) (by positivity)).add (c2.const_mul (3 * Real.sinh y))).const_mul (6 * T)
  have e2 := (hwn.const_mul 4).mul (d1.pow 3)
  have e3 := (((tendsto_const_nhds (x := 3 * Real.cosh y)).div d1 (by positivity)).sub hβ).pow 2
  have f1 := e1.div e2 (by positivity)
  have f2 := (e3.const_mul T).div ((hwn.pow 2).const_mul 2) (by positivity)
  exact f1.add f2

/-- Eq. (A.3): the mean square in the limit. -/
lemma msq_zero {T y w : ℝ} (hy : 0 < y) (hw : 0 < w) (β : ℝ) :
    msq T y β 0 w = T / (4 * w ^ 4) * (1 + 3 / Real.sinh y ^ 2) + T * (3 * Real.cosh y / (2 * w * Real.sinh y) - β) ^ 2 / (2 * w ^ 2) := by
  have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
  rw [msq, Real.sinh_three_mul]
  simp only [mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one]
  congr 1
  field_simp
  ring

/-- The energy `κλ - κ³` with `κ = w²/3`. -/
noncomputable def V0 (w lam : ℝ) : ℝ := w ^ 2 / 3 * lam - (w ^ 2 / 3) ^ 3

/-- **The lower bound (A.4) of the partition function at real `λ`**, for the limit of many points, with a free choice of `y = wT`. -/
theorem ring_lower {T y κ : ℝ} (hT : 0 < T) (hy : 0 < y) (hκ : 0 < κ) (lam : ℝ) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (Real.exp (-(T * V0 (y / T) lam)) / (2 * Real.sinh y) *
      (1 - 1 / 2 * msq T y (3 * ((y / T) ^ 2 / 3) ^ 2 - lam) 0 (y / T)))) ∧ ∀ n : ℕ, b n ≤ (ringZ (n + 1) T κ lam).re := by
  refine ⟨fun n => Real.exp (-(T * V0 (freq (n + 1) T y) lam)) / (2 * Real.sinh y) *
    (1 - 1 / 2 * msq T y (3 * (freq (n + 1) T y ^ 2 / 3) ^ 2 - lam) (y / ((n + 1 : ℕ) : ℝ)) (freq (n + 1) T y)), ?_, fun n => ?_⟩
  · have h1 := tendsto_freq T y
    have h2 : Tendsto (fun n : ℕ => 3 * (freq (n + 1) T y ^ 2 / 3) ^ 2 - lam) atTop (𝓝 (3 * ((y / T) ^ 2 / 3) ^ 2 - lam)) :=
      ((((h1.pow 2).div_const 3).pow 2).const_mul 3).sub_const lam
    have h3 : Tendsto (fun n : ℕ => Real.exp (-(T * V0 (freq (n + 1) T y) lam)) / (2 * Real.sinh y)) atTop (𝓝 (Real.exp (-(T * V0 (y / T) lam)) / (2 * Real.sinh y))) := by
      have h4 : Continuous fun w : ℝ => Real.exp (-(T * V0 w lam)) / (2 * Real.sinh y) := by unfold V0; fun_prop
      exact (h4.tendsto _).comp h1
    exact h3.mul (tendsto_const_nhds.sub ((tendsto_msq (by positivity) hy h2 h1).const_mul _))
  · have h1 := re_ringZ_ge (n + 1) hT hy hκ lam
    rw [msq_eq (n + 1) hT hy] at h1
    exact h1

end Limits

end RingLaw

end
