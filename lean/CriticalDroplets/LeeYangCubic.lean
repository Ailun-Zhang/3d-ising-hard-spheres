import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The theorem of Lee and Yang for a cubic potential with imaginary coupling

Spins `φ x` on a finite set of sites interact through `Q(φ) = ∑ A x (φ x)² - ∑_{x<y} J x y φ x φ y` with `J x y ≥ 0`, and the
partition function is

`Z(λ) = ∫ ∏ dφ x exp {-Q(φ) - i g ∑ x [(φ x)³ + (r x + λ x) φ x]}`,  `φ x ∈ ℝ - i κ`.

If `Q` is positive semidefinite, `g > 0`, `r x` is real and `κ > 0`, then for `Im λ x > 0` at all sites

* `Z(λ) ≠ 0`, and `Im ∂ log Z/∂ λ x ≤ 0` for every single site `x` (`lee_yang_cubic`);
* if all `λ x` are equal, the zeros of `Z` are real (`zeros_real`).

`Z` does not depend on `κ` (`Z_indep`), and `κ = 0` is allowed if `Q` is positive definite. Nothing is assumed: neither the
theorem of Lee and Yang for magnets, nor facts about the Airy function, nor that `Z` does not vanish identically. The file
`LeeYangWeights` contains the same theorem with an additional quartic term `ε ∑ (φ x)⁴`, and for a general class of weights.

## The proof

1. *Polynomials times Gaussian functions.* Let `⟨F⟩ = ∫ F exp (-½ φ·Mφ + h·φ)` with a positive definite matrix `M` whose
   off-diagonal elements are not positive, and let `F` be a product of factors `φ x + c x` with `Re c x ≥ 0`. Integration by
   parts gives a linear system for `u x = ⟨φ x F⟩/⟨F⟩`, Eq. (2.5): `∑ y, M x y u y = h x + ∑ 1/(u' x + c x)`, where the sum runs over the
   factors of `F` at the site `x` and `u'` belongs to the product without this factor (`moment_identity`). If `Re h x > 0`, the
   right side has a positive real part by induction, and so has `u x` (`pos_of_mulVec_pos`), because `M⁻¹ = ∫₀^∞ exp (-t M) dt`
   has nonnegative elements and positive diagonal elements (`inv_eq_integral_expM`, `inv_nonneg_of_offDiag_nonpos`). So `⟨F⟩ ≠ 0` and `Re u x > 0`
   for every site (`moment_ne_zero_and_pos`). For real `h` this is the recursion of Heilmann and Lieb for dimers.
2. *The cubic weight is a limit of such weights:* `(1 + i δ φ)^N exp (-i N δ φ - N δ² φ²/2) → exp (-i g φ³)` with `N δ³ = 3 g`,
   with a Gaussian bound on the line `ℝ - i κ` that does not depend on `N` (`norm_wt_le`, `tendsto_wt`). The inequality
   `Re (⟨φ x⟩ conj Z) ≥ 0` survives the limit (`re_mul_conj_nonneg`).
3. *No zeros.* So `|Z|` does not decrease when nonnegative numbers are added to the fields `h x` (`normSq_mono`). A zero at fields
   with positive real parts would be a zero on whole complex lines, hence for all imaginary changes of the fields, against the
   inversion of the Fourier transform (`Zc_ne_zero`).

| symbol | meaning |
|---|---|
| `Q`, `QR` | the quadratic form for complex and for real spins, Eq. (2.1) |
| `Z A J g r κ λ` | the partition function, Eq. (2.2) with `ε = 0` |
| `Admissible A J κ` | `κ > 0` and `Q ≥ 0`, or `κ ≥ 0` and `Q ≥ ε |χ|²` with `ε > 0` |
| `Zc M g κ h` | the general form: `Q = ½ φ·Mφ`, couplings `g x > 0` that depend on the site, fields `h x` |
| `Zc₁ M g κ h x` | the same integral with the factor `φ x`, equal to `∂Zc/∂h x` (`hasDerivAt_Zc`) |
| `Stable M g κ ε` | the condition of absolute convergence, `Q(χ) + 3 κ ∑ g x (χ x)² ≥ ε |χ|²` |
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

set_option linter.unusedSectionVars false

namespace LeeYangCubic

/-! ### Gaussian weights on a shifted line -/

section Basic

variable {ι : Type*} [Fintype ι]

/-- The quadratic form `½ ∑ M x y φ x φ y` for complex spins. -/
noncomputable def quad (M : ι → ι → ℝ) (φ : ι → ℂ) : ℂ := 1 / 2 * ∑ x, ∑ y, (M x y : ℂ) * (φ x * φ y)

/-- The quadratic form for real spins. -/
noncomputable def quadR (M : ι → ι → ℝ) (χ : ι → ℝ) : ℝ := 1 / 2 * ∑ x, ∑ y, M x y * (χ x * χ y)

/-- The spins on the line at the distance `κ` below the real axis: `φ x = χ x - i κ`. -/
noncomputable def shift (κ : ℝ) (χ : ι → ℝ) (x : ι) : ℂ := (χ x : ℂ) - κ * Complex.I

/-- `∑ (χ x)²` -/
noncomputable def sq (χ : ι → ℝ) : ℝ := ∑ x, χ x ^ 2

/-- `∑ |χ x|` -/
noncomputable def ab (χ : ι → ℝ) : ℝ := ∑ x, |χ x|

lemma sq_nonneg' (χ : ι → ℝ) : 0 ≤ sq χ := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma ab_nonneg (χ : ι → ℝ) : 0 ≤ ab χ := Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The Gaussian weight `exp (-½ φ·Mφ + h·φ)`. -/
noncomputable def gauss (M : ι → ι → ℝ) (h φ : ι → ℂ) : ℂ := Complex.exp (-quad M φ + ∑ x, h x * φ x)

lemma quad_shift_re (M : ι → ι → ℝ) (κ : ℝ) (χ : ι → ℝ) :
    (quad M (shift κ χ)).re = quadR M χ - κ ^ 2 * quadR M 1 := by
  have h1 : quad M (shift κ χ) = ((1 / 2 : ℝ) : ℂ) * ∑ x, ∑ y, (M x y : ℂ) * (shift κ χ x * shift κ χ y) := by
    rw [quad]; push_cast; ring
  rw [h1, Complex.re_ofReal_mul, Complex.re_sum]
  have h2 : ∀ x, (∑ y, (M x y : ℂ) * (shift κ χ x * shift κ χ y)).re =
      ∑ y, (M x y * (χ x * χ y) - κ ^ 2 * M x y) := fun x => by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.re_ofReal_mul, Complex.mul_re, shift, shift]
    simp; ring
  simp_rw [h2, Finset.sum_sub_distrib]
  rw [quadR, quadR]
  simp only [Pi.one_apply, mul_one]
  rw [mul_sub]
  congr 1
  simp_rw [← Finset.mul_sum]; ring

lemma norm_gauss (M : ι → ι → ℝ) (h : ι → ℂ) (κ : ℝ) (χ : ι → ℝ) :
    ‖gauss M h (shift κ χ)‖ =
      Real.exp (-quadR M χ + κ ^ 2 * quadR M 1 + ∑ x, ((h x).re * χ x + κ * (h x).im)) := by
  rw [gauss, Complex.norm_exp]
  congr 1
  rw [Complex.add_re, Complex.neg_re, quad_shift_re, Complex.re_sum]
  have h2 : ∀ x, (h x * shift κ χ x).re = (h x).re * χ x + κ * (h x).im := fun x => by
    rw [Complex.mul_re, shift]; simp; ring
  simp_rw [h2]; ring

lemma norm_gauss_le {M : ι → ι → ℝ} {h : ι → ℂ} {b : ℝ} (hb : ∀ x, ‖h x‖ ≤ b) (κ : ℝ) (χ : ι → ℝ) :
    ‖gauss M h (shift κ χ)‖ ≤
      Real.exp (κ ^ 2 * quadR M 1 + Fintype.card ι * (|κ| * b)) * Real.exp (-quadR M χ + b * ab χ) := by
  rw [norm_gauss, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : ∑ x, ((h x).re * χ x + κ * (h x).im) ≤ ∑ x, (b * |χ x| + |κ| * b) := by
    refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_
    · calc (h x).re * χ x ≤ |(h x).re * χ x| := le_abs_self _
        _ = |(h x).re| * |χ x| := abs_mul _ _
        _ ≤ b * |χ x| := by gcongr; exact (Complex.abs_re_le_norm _).trans (hb x)
    · calc κ * (h x).im ≤ |κ * (h x).im| := le_abs_self _
        _ = |κ| * |(h x).im| := abs_mul _ _
        _ ≤ |κ| * b := by gcongr; exact (Complex.abs_im_le_norm _).trans (hb x)
  have h2 : ∑ x, (b * |χ x| + |κ| * b) = b * ab χ + Fintype.card ι * (|κ| * b) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ab]
  linarith

lemma continuous_shift (κ : ℝ) : Continuous (shift κ : (ι → ℝ) → ι → ℂ) := by
  unfold shift
  fun_prop

lemma continuous_quad (M : ι → ι → ℝ) : Continuous (quad M) := by
  unfold quad
  fun_prop

lemma continuous_gauss (M : ι → ι → ℝ) (h : ι → ℂ) (κ : ℝ) :
    Continuous fun χ : ι → ℝ => gauss M h (shift κ χ) := by
  unfold gauss
  have h1 := (continuous_quad M).comp (continuous_shift (ι := ι) κ)
  have h2 : Continuous fun χ : ι → ℝ => ∑ x, h x * shift κ χ x :=
    continuous_finsetSum _ fun x _ => continuous_const.mul ((continuous_apply x).comp (continuous_shift κ))
  exact Complex.continuous_exp.comp (h1.neg.add h2)

/-- A Gaussian bound with a linear term is integrable. -/
lemma integrable_dom {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    Integrable fun χ : ι → ℝ => Real.exp (-(ε * sq χ) + b * ab χ) := by
  have h1 : Integrable fun χ : ι → ℝ => Real.exp (Fintype.card ι * (b ^ 2 / (2 * ε))) * Real.exp (-(ε / 2 * sq χ)) := by
    refine Integrable.const_mul ?_ _
    have h2 := (GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := ι) (b := ((ε / 2 : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity) 0).norm
    refine h2.congr (Eventually.of_forall fun χ => ?_)
    beta_reduce
    rw [Complex.norm_exp]
    congr 1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [show -((ε / 2 : ℝ) : ℂ) * ∑ i, (χ i : ℂ) ^ 2 = ((-(ε / 2 * sq χ) : ℝ) : ℂ) by rw [sq]; push_cast; ring,
      Complex.ofReal_re]
  refine h1.mono' ?_ (Eventually.of_forall fun χ => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    unfold sq ab
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : ∀ x, -(ε * χ x ^ 2) + b * |χ x| ≤ b ^ 2 / (2 * ε) - ε / 2 * χ x ^ 2 := fun x => by
      have h4 : 0 ≤ (ε * |χ x| - b) ^ 2 / (2 * ε) := by positivity
      have h5 : (ε * |χ x| - b) ^ 2 / (2 * ε) = ε / 2 * χ x ^ 2 - b * |χ x| + b ^ 2 / (2 * ε) := by
        rw [← sq_abs (χ x)]; field_simp; ring
      linarith
    have h6 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h3 x
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Finset.mul_sum] at h6
    rw [sq, ab]; linarith

lemma integrable_of_bound {F : (ι → ℝ) → ℂ} (hF : Continuous F) {ε b C : ℝ} (hε : 0 < ε)
    (h : ∀ χ, ‖F χ‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ)) : Integrable F :=
  ((integrable_dom hε b).const_mul C).mono' hF.aestronglyMeasurable (Eventually.of_forall h)

/-- The integral of a derivative along a coordinate vanishes. -/
lemma integral_lineDeriv_eq_zero [DecidableEq ι] {F F' : (ι → ℝ) → ℂ} (x : ι) (hF : Integrable F)
    (hF' : Integrable F')
    (h : ∀ χ, HasDerivAt (fun t : ℝ => F (χ + t • Pi.single x (1 : ℝ))) (F' χ) 0) : ∫ χ, F' χ = 0 := by
  have h1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (ι → ℝ)))
    (f := fun _ => (1 : ℂ)) (f' := fun _ => (0 : ℂ)) (g := F) (g' := F') (v := Pi.single x (1 : ℝ))
    (B := ContinuousLinearMap.mul ℝ ℂ) (by simp) (by simpa using hF') (by simpa using hF)
    (fun _ _ => hasDerivAt_const (0 : ℝ) (1 : ℂ)) (fun χ _ => h χ)
  simpa using h1

end Basic

/-! ### Matrices with nonpositive elements outside the diagonal: `M⁻¹ = ∫₀^∞ exp (-t M) dt` has nonnegative elements -/

section MMatrix

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι]

/-- A positive definite form is at least a multiple of `|χ|²`. -/
lemma exists_lower_bound {M : ι → ι → ℝ} (hpos : ∀ χ : ι → ℝ, χ ≠ 0 → 0 < quadR M χ) : ∃ ε : ℝ, 0 < ε ∧ ∀ χ, ε * sq χ ≤ quadR M χ := by
  have hc : Continuous (quadR M) := by unfold quadR; fun_prop
  have hhom : ∀ (r : ℝ) (χ : ι → ℝ), quadR M (r • χ) = r ^ 2 * quadR M χ := fun r χ => by
    simp only [quadR, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rcases (Metric.sphere (0 : ι → ℝ) 1).eq_empty_or_nonempty with he | hne
  · -- no sites
    refine ⟨1, one_pos, fun χ => ?_⟩
    have h1 : χ = 0 := by
      by_contra h2
      have h3 : 0 < ‖χ‖ := norm_pos_iff.2 h2
      have h4 : ‖χ‖⁻¹ • χ ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3.ne']
      rw [he] at h4; exact h4
    rw [h1]; simp [sq, quadR]
  · obtain ⟨χ₀, h1, h2⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hne hc.continuousOn
    have h3 : 0 < quadR M χ₀ := hpos χ₀ fun h => by rw [h] at h1; simp at h1
    refine ⟨quadR M χ₀ / (Fintype.card ι + 1), by positivity, fun χ => ?_⟩
    have h4 : quadR M χ₀ * ‖χ‖ ^ 2 ≤ quadR M χ := by
      by_cases hχ : χ = 0
      · rw [hχ]; simp [quadR]
      · have h5 : 0 < ‖χ‖ := norm_pos_iff.2 hχ
        have h6 : ‖χ‖⁻¹ • χ ∈ Metric.sphere (0 : ι → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h5.ne']
        have h7 := h2 h6
        rw [Set.mem_ofPred_eq, hhom, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h7
        exact h7
    have h5 : sq χ ≤ (Fintype.card ι + 1) * ‖χ‖ ^ 2 := by
      calc sq χ ≤ ∑ _x : ι, ‖χ‖ ^ 2 := Finset.sum_le_sum fun x _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm χ x) 2
        _ = Fintype.card ι * ‖χ‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        _ ≤ _ := by gcongr; linarith
    calc quadR M χ₀ / (Fintype.card ι + 1) * sq χ ≤ quadR M χ₀ / (Fintype.card ι + 1) * ((Fintype.card ι + 1) * ‖χ‖ ^ 2) := by gcongr
      _ = quadR M χ₀ * ‖χ‖ ^ 2 := by field_simp
      _ ≤ _ := h4

variable [DecidableEq ι]

/-- `exp (-t M)`. -/
noncomputable def expM (M : ι → ι → ℝ) (t : ℝ) : Matrix ι ι ℝ := NormedSpace.exp (t • -Matrix.of M)

/-- The exponential of a matrix with nonnegative elements has nonnegative elements, and diagonal elements at least one. -/
lemma exp_nonneg_of_nonneg {B : Matrix ι ι ℝ} (hB : ∀ x y, 0 ≤ B x y) (x y : ι) : 0 ≤ NormedSpace.exp B x y ∧ 1 ≤ NormedSpace.exp B x x := by
  have hpow : ∀ (n : ℕ) (x y : ι), 0 ≤ (B ^ n) x y := fun n => by
    induction n with
    | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih => intro x y; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hB z y)
  have hs : ∀ x y, HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * (B ^ n) x y) (NormedSpace.exp B x y) := fun x y =>
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).map (Matrix.entryLinearMap ℝ ℝ x y) (Matrix.entryLinearMap ℝ ℝ x y).continuous_of_finiteDimensional
  refine ⟨(hs x y).nonneg fun n => mul_nonneg (by positivity) (hpow n x y), ?_⟩
  have h1 := le_hasSum (hs x x) 0 fun n _ => mul_nonneg (by positivity) (hpow n x x)
  simpa using h1

/-- **`exp (-t M) = e^(-ct) exp (t (c - M))` has nonnegative elements** for `t ≥ 0`, if the elements of `M` outside the diagonal are not positive. Its diagonal elements are positive. -/
lemma expM_nonneg {M : ι → ι → ℝ} (hoff : ∀ x y, x ≠ y → M x y ≤ 0) {t : ℝ} (ht : 0 ≤ t) (x y : ι) : 0 ≤ expM M t x y ∧ 0 < expM M t x x := by
  set c : ℝ := ∑ z, |M z z| with hc
  set B : Matrix ι ι ℝ := t • (Matrix.diagonal (fun _ => c) - Matrix.of M) with hB
  have hB0 : ∀ x y, 0 ≤ B x y := fun x y => by
    rw [hB, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.of_apply]
    refine mul_nonneg ht ?_
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.diagonal_apply_eq, sub_nonneg]
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun z => |M z z|) (fun z _ => abs_nonneg _) (Finset.mem_univ x))
    · rw [Matrix.diagonal_apply_ne _ hxy]; linarith [hoff x y hxy]
  have h1 : t • -Matrix.of M = Matrix.diagonal (fun _ => -(c * t)) + B := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [hB]; ring
    · simp [hB, Matrix.diagonal_apply_ne _ hxy]
  have hcomm : Commute (Matrix.diagonal fun _ : ι => -(c * t)) B := by
    have h2 : (Matrix.diagonal fun _ : ι => -(c * t)) = (-(c * t)) • (1 : Matrix ι ι ℝ) := by ext x y; simp [Matrix.diagonal, Matrix.one_apply]
    rw [h2]; exact (Commute.one_left B).smul_left _
  have h3 : ∀ x y, expM M t x y = Real.exp (-(c * t)) * NormedSpace.exp B x y := fun x y => by
    rw [expM, h1, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_diagonal, Matrix.diagonal_mul, Pi.coe_exp, Real.exp_eq_exp_ℝ]
  obtain ⟨h4, h5⟩ := exp_nonneg_of_nonneg hB0 x y
  rw [h3, h3]
  exact ⟨mul_nonneg (Real.exp_pos _).le h4, mul_pos (Real.exp_pos _) (by linarith)⟩

lemma expM_zero (M : ι → ι → ℝ) : expM M 0 = 1 := by rw [expM, zero_smul, NormedSpace.exp_zero]

lemma hasDerivAt_expM (M : ι → ι → ℝ) (t : ℝ) (x y : ι) : HasDerivAt (fun t => expM M t x y) (-∑ z, M x z * expM M t z y) t := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Matrix.of M) t
  have h2 := (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  change (-Matrix.of M * NormedSpace.exp (t • -Matrix.of M)) x y = _
  rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]; rfl

/-- For a positive definite form `exp (-t M)` decays exponentially. -/
lemma abs_expM_le {M : ι → ι → ℝ} {ε : ℝ} (hpos : ∀ χ, ε * sq χ ≤ quadR M χ) {t : ℝ} (ht : 0 ≤ t) (x y : ι) : |expM M t x y| ≤ Real.exp (-(2 * ε) * t) := by
  set N : ℝ → ℝ := fun t => sq fun x => expM M t x y with hN
  have hder : ∀ t, HasDerivAt N (-(4 * quadR M fun x => expM M t x y)) t := fun t => by
    have h1 : HasDerivAt N (∑ x, 2 * expM M t x y * -∑ z, M x z * expM M t z y) t := by
      refine HasDerivAt.fun_sum fun x _ => ?_
      simpa using (hasDerivAt_expM M t x y).fun_pow 2
    refine h1.congr_deriv ?_
    simp only [quadR, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have hder2 : ∀ t, HasDerivAt (fun t => Real.exp (4 * ε * t) * N t) (Real.exp (4 * ε * t) * (4 * ε * N t - 4 * quadR M fun x => expM M t x y)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (4 * ε * t)) (Real.exp (4 * ε * t) * (4 * ε)) t := by
      simpa using ((hasDerivAt_id t).const_mul (4 * ε)).exp
    refine (h1.mul (hder t)).congr_deriv ?_
    ring
  have hanti : Antitone fun t => Real.exp (4 * ε * t) * N t := by
    refine antitone_of_deriv_nonpos (fun t => (hder2 t).differentiableAt) fun t => ?_
    rw [(hder2 t).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have h1 := hpos fun x => expM M t x y
    rw [hN]; dsimp only; linarith
  have h0 : N 0 = 1 := by
    rw [hN]; dsimp only
    rw [expM_zero, sq, Finset.sum_eq_single y (fun x _ hx => by rw [Matrix.one_apply_ne hx]; norm_num) (fun h => absurd (Finset.mem_univ y) h), Matrix.one_apply_eq]
    norm_num
  have h1 := hanti ht
  dsimp only at h1
  rw [mul_zero, Real.exp_zero, one_mul, h0] at h1
  have h2 : |expM M t x y| ^ 2 ≤ Real.exp (-(2 * ε) * t) ^ 2 := by
    have h3 : Real.exp (-(2 * ε) * t) ^ 2 = (Real.exp (4 * ε * t))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h3, sq_abs, ← one_div, le_div_iff₀' (Real.exp_pos _)]
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact Finset.single_le_sum (f := fun x => expM M t x y ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ x)
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h2

lemma integrableOn_expM {M : ι → ι → ℝ} (hpos : ∀ χ : ι → ℝ, χ ≠ 0 → 0 < quadR M χ) (x y : ι) : IntegrableOn (fun t => expM M t x y) (Set.Ioi 0) := by
  obtain ⟨ε, hε, h⟩ := exists_lower_bound hpos
  have hc : Continuous fun t => expM M t x y := continuous_iff_continuousAt.2 fun t => (hasDerivAt_expM M t x y).continuousAt
  refine Integrable.mono' (integrableOn_exp_mul_Ioi (a := -(2 * ε)) (by linarith) 0) hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact abs_expM_le h (Set.mem_Ioi.1 ht).le x y

/-- **The inverse of a positive definite matrix is the integral of `exp (-t M)` over `t > 0`.** -/
theorem inv_eq_integral_expM {M : ι → ι → ℝ} (hpos : ∀ χ : ι → ℝ, χ ≠ 0 → 0 < quadR M χ) :
    (Matrix.of M)⁻¹ = Matrix.of fun x y => ∫ t in Set.Ioi (0 : ℝ), expM M t x y := by
  obtain ⟨ε, hε, h⟩ := exists_lower_bound hpos
  refine Matrix.inv_eq_right_inv ?_
  ext x y
  have hi : ∀ z, Integrable (fun t => M x z * expM M t z y) (volume.restrict (Set.Ioi 0)) := fun z => (integrableOn_expM hpos z y).const_mul _
  have hlim : Tendsto (fun t => expM M t x y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => Real.exp (-(2 * ε) * t)) ?_ (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith)))
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact abs_expM_le h ht x y
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hasDerivAt_expM M t x y) (integrable_finsetSum _ fun z _ => hi z).neg hlim
  rw [integral_neg, integral_finsetSum _ fun z _ => hi z, zero_sub, neg_inj, expM_zero] at h1
  rw [Matrix.mul_apply, ← h1]
  exact Finset.sum_congr rfl fun z _ => by rw [integral_const_mul]; rfl

/-- **The inverse has nonnegative elements, and its diagonal elements are positive**, if the elements of `M` outside the diagonal are not positive. -/
theorem inv_nonneg_of_offDiag_nonpos {M : ι → ι → ℝ} (hoff : ∀ x y, x ≠ y → M x y ≤ 0) (hpos : ∀ χ : ι → ℝ, χ ≠ 0 → 0 < quadR M χ) (x y : ι) :
    0 ≤ (Matrix.of M)⁻¹ x y ∧ 0 < (Matrix.of M)⁻¹ x x := by
  rw [inv_eq_integral_expM hpos, Matrix.of_apply, Matrix.of_apply]
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun t ht => (expM_nonneg hoff (Set.mem_Ioi.1 ht).le x y).1, ?_⟩
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_expM hpos x x)).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (expM_nonneg hoff (Set.mem_Ioi.1 ht).le x x).1
  · have h1 : Set.Ioi (0 : ℝ) ⊆ Function.support (fun t => expM M t x x) ∩ Set.Ioi 0 := fun t ht =>
      ⟨(expM_nonneg hoff (Set.mem_Ioi.1 ht).le x x).2.ne', ht⟩
    refine lt_of_lt_of_le ?_ (measure_mono h1)
    rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top

omit [DecidableEq ι] in
/-- **Ferromagnetic response.** `M` is positive definite, and its elements outside the diagonal are not positive. If all components of `M ρ` are positive, all components of `ρ` are positive, because `M⁻¹` has
nonnegative elements and positive diagonal elements. -/
lemma pos_of_mulVec_pos {M : ι → ι → ℝ} (hoff : ∀ x y, x ≠ y → M x y ≤ 0)
    (hpos : ∀ χ : ι → ℝ, χ ≠ 0 → 0 < quadR M χ) {ρ : ι → ℝ} (h : ∀ x, 0 < ∑ y, M x y * ρ y) (x : ι) : 0 < ρ x := by
  classical
  have h0 : Matrix.of M * (Matrix.of M)⁻¹ = 1 := by
    have h1 := inv_eq_integral_expM hpos
    have h2 : IsUnit (Matrix.of M).det := by
      refine isUnit_iff_ne_zero.2 fun hd => ?_
      obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
      have h3 := hpos v hv
      have h4 : quadR M v = 1 / 2 * ∑ x, v x * (Matrix.of M).mulVec v x := by
        rw [quadR]; congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [Matrix.of_apply]; ring
      rw [h4, hv0] at h3; simp at h3
    exact Matrix.mul_nonsing_inv _ h2
  have h1 : ρ = (Matrix.of M)⁻¹.mulVec ((Matrix.of M).mulVec ρ) := by
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 h0, Matrix.one_mulVec]
  have h2 : ∀ y, (Matrix.of M).mulVec ρ y = ∑ z, M y z * ρ z := fun y => rfl
  rw [h1, Matrix.mulVec, dotProduct]
  have h3 : ∀ y, 0 ≤ (Matrix.of M)⁻¹ x y * (Matrix.of M).mulVec ρ y := fun y =>
    mul_nonneg (inv_nonneg_of_offDiag_nonpos hoff hpos x y).1 (by rw [h2]; exact (h y).le)
  exact Finset.sum_pos' (fun y _ => h3 y) ⟨x, Finset.mem_univ x, mul_pos (inv_nonneg_of_offDiag_nonpos hoff hpos x x).2 (by rw [h2]; exact h x)⟩

omit [DecidableEq ι] in
/-- A positive definite system can be solved, also for a complex right side. -/
lemma exists_solution {M : ι → ι → ℝ} (hpos : ∀ χ : ι → ℝ, χ ≠ 0 → 0 < quadR M χ) (h : ι → ℂ) :
    ∃ u : ι → ℂ, ∀ x, ∑ y, (M x y : ℂ) * u y = h x := by
  set T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun u x => ∑ y, M x y * u y
      map_add' := fun u v => by
        ext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring } with hT
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra h1
    have h2 := hpos u h1
    have h3 : quadR M u = 1 / 2 * ∑ x, u x * T u x := by
      rw [quadR]; congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hT]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h3, hu] at h2
    simp at h2
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨a, ha⟩ := hsurj fun x => (h x).re
  obtain ⟨b, hb⟩ := hsurj fun x => (h x).im
  refine ⟨fun x => (a x : ℂ) + b x * Complex.I, fun x => ?_⟩
  have ha' : ∑ y, M x y * a y = (h x).re := congrFun ha x
  have hb' : ∑ y, M x y * b y = (h x).im := congrFun hb x
  have h4 : ∑ y, (M x y : ℂ) * ((a y : ℂ) + b y * Complex.I) =
      ((∑ y, M x y * a y : ℝ) : ℂ) + ((∑ y, M x y * b y : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h4, ha', hb', Complex.re_add_im]

end MMatrix


/-! ### Moments of a ferromagnetic Gaussian weight -/

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The integrand `∏ (φ x + c x)^(n x) · exp (-½ φ·Mφ + h·φ)` on the line `φ = χ - i κ`. -/
noncomputable def integrand (M : ι → ι → ℝ) (κ : ℝ) (h c : ι → ℂ) (n : ι → ℕ) (χ : ι → ℝ) : ℂ :=
  (∏ x, (shift κ χ x + c x) ^ n x) * gauss M h (shift κ χ)

/-- The moment `∫ ∏ (φ x + c x)^(n x) exp (-½ φ·Mφ + h·φ)`. -/
noncomputable def moment (M : ι → ι → ℝ) (κ : ℝ) (h c : ι → ℂ) (n : ι → ℕ) : ℂ :=
  ∫ χ : ι → ℝ, integrand M κ h c n χ

lemma continuous_integrand (M : ι → ι → ℝ) (κ : ℝ) (h c : ι → ℂ) (n : ι → ℕ) :
    Continuous (integrand M κ h c n) := by
  refine Continuous.mul ?_ (continuous_gauss M h κ)
  exact continuous_finsetProd _ fun x _ => (((continuous_apply x).comp (continuous_shift κ)).add continuous_const).pow _

/-- A power is at most a multiple of the exponential function. -/
lemma pow_le_exp {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : t ^ n ≤ n.factorial * Real.exp t := by
  have h1 := Real.pow_div_factorial_le_exp t ht n
  rwa [div_le_iff₀ (by exact_mod_cast n.factorial_pos), mul_comm] at h1

lemma norm_shift_le (κ : ℝ) (χ : ι → ℝ) (x : ι) : ‖shift κ χ x‖ ≤ |χ x| + |κ| := by
  rw [shift]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

lemma norm_prod_le (κ : ℝ) (c : ι → ℂ) (n : ι → ℕ) (χ : ι → ℝ) :
    ‖∏ x, (shift κ χ x + c x) ^ n x‖ ≤
      (∏ x, ((n x).factorial * Real.exp (|κ| + ‖c x‖))) * Real.exp (ab χ) := by
  rw [norm_prod, ab, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun x _ => norm_nonneg _) fun x _ => ?_
  rw [norm_pow]
  calc ‖shift κ χ x + c x‖ ^ n x ≤ (|χ x| + |κ| + ‖c x‖) ^ n x := by
        gcongr; exact (norm_add_le _ _).trans (by gcongr; exact norm_shift_le κ χ x)
    _ ≤ (n x).factorial * Real.exp (|χ x| + |κ| + ‖c x‖) := pow_le_exp (by positivity) _
    _ = (n x).factorial * Real.exp (|κ| + ‖c x‖) * Real.exp |χ x| := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

lemma integrable_integrand {M : ι → ι → ℝ} {ε : ℝ} (hε : 0 < ε) (hpos : ∀ χ, ε * sq χ ≤ quadR M χ) (κ : ℝ)
    (h c : ι → ℂ) (n : ι → ℕ) : Integrable (integrand M κ h c n) := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ x, ‖h x‖ ≤ b := ⟨∑ x, ‖h x‖, fun x =>
    Finset.single_le_sum (f := fun x => ‖h x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x)⟩
  refine integrable_of_bound (continuous_integrand M κ h c n) hε (b := b + 1)
    (C := (∏ x, ((n x).factorial * Real.exp (|κ| + ‖c x‖))) *
      Real.exp (κ ^ 2 * quadR M 1 + Fintype.card ι * (|κ| * b))) fun χ => ?_
  rw [integrand, norm_mul]
  refine (mul_le_mul (norm_prod_le κ c n χ) (norm_gauss_le hb κ χ) (norm_nonneg _) (by positivity)).trans ?_
  have h1 : Real.exp (ab χ) * Real.exp (-quadR M χ + b * ab χ) ≤ Real.exp (-(ε * sq χ) + (b + 1) * ab χ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hpos χ])
  have h2 : 0 ≤ (∏ x, (((n x).factorial : ℝ) * Real.exp (|κ| + ‖c x‖))) *
      Real.exp (κ ^ 2 * quadR M 1 + Fintype.card ι * (|κ| * b)) := by positivity
  calc _ = (∏ x, (((n x).factorial : ℝ) * Real.exp (|κ| + ‖c x‖))) *
      Real.exp (κ ^ 2 * quadR M 1 + Fintype.card ι * (|κ| * b)) *
        (Real.exp (ab χ) * Real.exp (-quadR M χ + b * ab χ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2

/-- `n + e_y` -/
def up (n : ι → ℕ) (y : ι) : ι → ℕ := Function.update n y (n y + 1)

/-- `n - e_y` -/
def down (n : ι → ℕ) (y : ι) : ι → ℕ := Function.update n y (n y - 1)

lemma integrand_up (M : ι → ι → ℝ) (κ : ℝ) (h c : ι → ℂ) (n : ι → ℕ) (y : ι) (χ : ι → ℝ) :
    integrand M κ h c (up n y) χ = (shift κ χ y + c y) * integrand M κ h c n χ := by
  rw [integrand, integrand, ← mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y), ← Finset.mul_prod_erase _ _ (Finset.mem_univ y), ← mul_assoc]
  congr 1
  · rw [up, Function.update_self, pow_succ, mul_comm]
  · refine Finset.prod_congr rfl fun z hz => ?_
    rw [up, Function.update_of_ne (Finset.ne_of_mem_erase hz)]

lemma hasDerivAt_shift (κ : ℝ) (χ : ι → ℝ) (x y : ι) :
    HasDerivAt (fun t : ℝ => shift κ (χ + t • Pi.single x (1 : ℝ)) y) (if y = x then 1 else 0) 0 := by
  unfold shift
  have h1 : HasDerivAt (fun t : ℝ => (((χ + t • (Pi.single x (1 : ℝ) : ι → ℝ) : ι → ℝ) y : ℝ) : ℂ))
      (((Pi.single x (1 : ℝ) : ι → ℝ) y : ℝ) : ℂ) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => χ y + t * (Pi.single x (1 : ℝ) : ι → ℝ) y) ((Pi.single x (1 : ℝ) : ι → ℝ) y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single x (1 : ℝ) : ι → ℝ) y)).const_add (χ y)
    exact h2.ofReal_comp
  refine (h1.sub_const _).congr_deriv ?_
  rw [Pi.single_apply]; split_ifs <;> simp

lemma shift_zero (κ : ℝ) (χ : ι → ℝ) (x : ι) : shift κ (χ + (0 : ℝ) • Pi.single x (1 : ℝ)) = shift κ χ := by
  rw [zero_smul, add_zero]

lemma hasDerivAt_quad {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (κ : ℝ) (χ : ι → ℝ) (x : ι) :
    HasDerivAt (fun t : ℝ => quad M (shift κ (χ + t • Pi.single x (1 : ℝ)))) (∑ y, (M x y : ℂ) * shift κ χ y) 0 := by
  unfold quad
  have h1 : ∀ y z, HasDerivAt (fun t : ℝ => (M y z : ℂ) * (shift κ (χ + t • Pi.single x (1 : ℝ)) y *
      shift κ (χ + t • Pi.single x (1 : ℝ)) z))
      ((M y z : ℂ) * ((if y = x then 1 else 0) * shift κ χ z + shift κ χ y * (if z = x then 1 else 0))) 0 := by
    intro y z
    have h2 := ((hasDerivAt_shift κ χ x y).mul (hasDerivAt_shift κ χ x z)).const_mul (M y z : ℂ)
    simp only [shift_zero] at h2
    exact h2
  have h3 := (HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun z (_ : z ∈ Finset.univ) => h1 y z).const_mul (1 / 2 : ℂ)
  refine h3.congr_deriv ?_
  simp only [mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h4 : ∑ y, ∑ z, (if y = x then (M y z : ℂ) * shift κ χ z else 0) = ∑ z, (M x z : ℂ) * shift κ χ z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_ite_eq' Finset.univ x]; simp
  rw [h4]
  have h5 : ∑ y, (M y x : ℂ) * shift κ χ y = ∑ z, (M x z : ℂ) * shift κ χ z :=
    Finset.sum_congr rfl fun y _ => by rw [hM]
  rw [h5]; ring

lemma hasDerivAt_gauss {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (h : ι → ℂ) (κ : ℝ) (χ : ι → ℝ) (x : ι) :
    HasDerivAt (fun t : ℝ => gauss M h (shift κ (χ + t • Pi.single x (1 : ℝ))))
      ((h x - ∑ y, (M x y : ℂ) * shift κ χ y) * gauss M h (shift κ χ)) 0 := by
  unfold gauss
  have h1 : HasDerivAt (fun t : ℝ => ∑ y, h y * shift κ (χ + t • Pi.single x (1 : ℝ)) y) (h x) 0 := by
    have h2 := HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => (hasDerivAt_shift κ χ x y).const_mul (h y)
    refine h2.congr_deriv ?_
    simp
  have h3 := ((hasDerivAt_quad hM κ χ x).neg.add h1).cexp
  refine h3.congr_deriv ?_
  simp only [Pi.add_apply, Pi.neg_apply, shift_zero]
  ring

lemma hasDerivAt_prod (κ : ℝ) (c : ι → ℂ) (n : ι → ℕ) (χ : ι → ℝ) (x : ι) :
    HasDerivAt (fun t : ℝ => ∏ y, (shift κ (χ + t • Pi.single x (1 : ℝ)) y + c y) ^ n y)
      (n x * ∏ y, (shift κ χ y + c y) ^ down n x y) 0 := by
  have h1 : ∀ t : ℝ, ∏ y, (shift κ (χ + t • Pi.single x (1 : ℝ)) y + c y) ^ n y =
      (shift κ (χ + t • Pi.single x (1 : ℝ)) x + c x) ^ n x *
        ∏ y ∈ Finset.univ.erase x, (shift κ χ y + c y) ^ n y := fun t => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
    congr 1
    refine Finset.prod_congr rfl fun y hy => ?_
    have h2 : shift κ (χ + t • Pi.single x (1 : ℝ)) y = shift κ χ y := by
      rw [shift, shift, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hy), smul_zero, add_zero]
    rw [h2]
  simp_rw [h1]
  have h3 := (((hasDerivAt_shift κ χ x x).add_const (c x)).pow (n x)).mul_const
    (∏ y ∈ Finset.univ.erase x, (shift κ χ y + c y) ^ n y)
  refine h3.congr_deriv ?_
  rw [← Finset.mul_prod_erase _ (fun y => (shift κ χ y + c y) ^ down n x y) (Finset.mem_univ x), shift_zero]
  have h4 : ∏ y ∈ Finset.univ.erase x, (shift κ χ y + c y) ^ down n x y =
      ∏ y ∈ Finset.univ.erase x, (shift κ χ y + c y) ^ n y :=
    Finset.prod_congr rfl fun y hy => by rw [down, Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  rw [h4, down, Function.update_self]
  simp
  ring

lemma hasDerivAt_integrand {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (κ : ℝ) (h c : ι → ℂ) (n : ι → ℕ)
    (χ : ι → ℝ) (x : ι) :
    HasDerivAt (fun t : ℝ => integrand M κ h c n (χ + t • Pi.single x (1 : ℝ)))
      (n x * integrand M κ h c (down n x) χ + h x * integrand M κ h c n χ -
        ∑ y, (M x y : ℂ) * (integrand M κ h c (up n y) χ - c y * integrand M κ h c n χ)) 0 := by
  have h1 := (hasDerivAt_prod κ c n χ x).mul (hasDerivAt_gauss hM h κ χ x)
  refine h1.congr_deriv ?_
  simp only [shift_zero, integrand_up]
  have h2 : ∑ y, (M x y : ℂ) * ((shift κ χ y + c y) * integrand M κ h c n χ - c y * integrand M κ h c n χ) =
      (∑ y, (M x y : ℂ) * shift κ χ y) * integrand M κ h c n χ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h2, integrand, integrand]
  ring

/-- **Integration by parts.** `n_x ⟨F_{n-e_x}⟩ + h_x ⟨F_n⟩ = ∑ M_xy ⟨φ_y F_n⟩`, where `F_n = ∏ (φ + c)^n`. -/
lemma moment_identity {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ χ, ε * sq χ ≤ quadR M χ) (κ : ℝ) (h c : ι → ℂ) (n : ι → ℕ) (x : ι) :
    n x * moment M κ h c (down n x) + h x * moment M κ h c n =
      ∑ y, (M x y : ℂ) * (moment M κ h c (up n y) - c y * moment M κ h c n) := by
  have hi : ∀ n, Integrable (integrand M κ h c n) := fun n => integrable_integrand hε hpos κ h c n
  have hi1 : ∀ y, Integrable fun χ => (M x y : ℂ) * (integrand M κ h c (up n y) χ - c y * integrand M κ h c n χ) :=
    fun y => ((hi _).sub ((hi _).const_mul _)).const_mul _
  have hi2 : Integrable fun χ => ∑ y, (M x y : ℂ) * (integrand M κ h c (up n y) χ - c y * integrand M κ h c n χ) :=
    integrable_finsetSum _ fun y _ => hi1 y
  have hi3 : Integrable fun χ => (n x : ℂ) * integrand M κ h c (down n x) χ + h x * integrand M κ h c n χ :=
    ((hi _).const_mul _).add ((hi _).const_mul _)
  have h1 := integral_lineDeriv_eq_zero x (hi n) (hi3.sub hi2) fun χ => hasDerivAt_integrand hM κ h c n χ x
  have h2 : ∫ χ, ((n x : ℂ) * integrand M κ h c (down n x) χ + h x * integrand M κ h c n χ -
      ∑ y, (M x y : ℂ) * (integrand M κ h c (up n y) χ - c y * integrand M κ h c n χ)) = 0 := h1
  rw [integral_sub hi3 hi2, integral_add ((hi _).const_mul _) ((hi _).const_mul _), integral_finsetSum _ fun y _ => hi1 y,
    integral_const_mul, integral_const_mul, sub_eq_zero] at h2
  rw [moment, moment, h2]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_sub (hi _) ((hi _).const_mul _), integral_const_mul]
  rfl

end Moments


/-! ### Dependence on a source -/

section Source

variable {ι : Type*} [Fintype ι]

/-- The source term `∑ v x φ x`. -/
noncomputable def src (κ : ℝ) (v : ι → ℂ) (χ : ι → ℝ) : ℂ := ∑ x, v x * shift κ χ x

lemma continuous_src (κ : ℝ) (v : ι → ℂ) : Continuous (src κ v) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul ((continuous_apply x).comp (continuous_shift κ))

lemma norm_src_le (κ : ℝ) (v : ι → ℂ) (χ : ι → ℝ) :
    ‖src κ v χ‖ ≤ (∑ x, ‖v x‖) * ab χ + (∑ x, ‖v x‖) * |κ| := by
  rw [src, ← mul_add, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun x _ => ?_
  rw [norm_mul, shift]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr
  exact Finset.single_le_sum (f := fun x => |χ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

/-- **Derivative with respect to a source.** The weight `w` has a Gaussian bound. -/
lemma hasDerivAt_source {w : (ι → ℝ) → ℂ} (hw : Continuous w) {C ε b : ℝ} (hε : 0 < ε)
    (hb : ∀ χ, ‖w χ‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ)) (κ : ℝ) (v : ι → ℂ) (ζ₀ : ℂ) :
    HasDerivAt (fun ζ : ℂ => ∫ χ, w χ * Complex.exp (ζ * src κ v χ))
      (∫ χ, w χ * (src κ v χ * Complex.exp (ζ₀ * src κ v χ))) ζ₀ := by
  set B : ℝ := ∑ x, ‖v x‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hb 0)
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  -- the common bound
  have key : ∀ ζ : ℂ, ‖ζ‖ ≤ ‖ζ₀‖ + 1 → ∀ χ : ι → ℝ, ∀ a : ℂ, ‖a‖ ≤ Real.exp ‖src κ v χ‖ →
      ‖w χ * (a * Complex.exp (ζ * src κ v χ))‖ ≤ C * Real.exp ((‖ζ₀‖ + 2) * (B * |κ|)) *
        Real.exp (-(ε * sq χ) + (b + (‖ζ₀‖ + 2) * B) * ab χ) := by
    intro ζ hζ χ a ha
    have h1 : ‖Complex.exp (ζ * src κ v χ)‖ ≤ Real.exp ((‖ζ₀‖ + 1) * ‖src κ v χ‖) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul]; gcongr
    have h2 : ‖a * Complex.exp (ζ * src κ v χ)‖ ≤ Real.exp ((‖ζ₀‖ + 2) * (B * ab χ + B * |κ|)) := by
      rw [norm_mul]
      calc ‖a‖ * ‖Complex.exp (ζ * src κ v χ)‖ ≤ Real.exp ‖src κ v χ‖ * Real.exp ((‖ζ₀‖ + 1) * ‖src κ v χ‖) := by
            gcongr
        _ = Real.exp ((‖ζ₀‖ + 2) * ‖src κ v χ‖) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := by gcongr; exact norm_src_le κ v χ
    rw [norm_mul]
    calc ‖w χ‖ * ‖a * Complex.exp (ζ * src κ v χ)‖
        ≤ C * Real.exp (-(ε * sq χ) + b * ab χ) * Real.exp ((‖ζ₀‖ + 2) * (B * ab χ + B * |κ|)) := by
          gcongr; exact hb χ
      _ = _ := by rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hcont : ∀ ζ : ℂ, Continuous fun χ => w χ * Complex.exp (ζ * src κ v χ) := fun ζ =>
    hw.mul (Complex.continuous_exp.comp (continuous_const.mul (continuous_src κ v)))
  have hcont' : Continuous fun χ => w χ * (src κ v χ * Complex.exp (ζ₀ * src κ v χ)) :=
    hw.mul ((continuous_src κ v).mul (Complex.continuous_exp.comp (continuous_const.mul (continuous_src κ v))))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := fun ζ χ => w χ * Complex.exp (ζ * src κ v χ))
    (F' := fun ζ χ => w χ * (src κ v χ * Complex.exp (ζ * src κ v χ)))
    (bound := fun χ => C * Real.exp ((‖ζ₀‖ + 2) * (B * |κ|)) *
        Real.exp (-(ε * sq χ) + (b + (‖ζ₀‖ + 2) * B) * ab χ))
    (Metric.ball_mem_nhds ζ₀ one_pos) (Eventually.of_forall fun ζ => (hcont ζ).aestronglyMeasurable) ?_
    hcont'.aestronglyMeasurable ?_ ((integrable_dom hε _).const_mul _) ?_).2
  · refine integrable_of_bound (hcont ζ₀) hε (b := b + (‖ζ₀‖ + 2) * B) (C := C * Real.exp ((‖ζ₀‖ + 2) * (B * |κ|)))
      fun χ => ?_
    have h1 := key ζ₀ (by linarith) χ 1 (by rw [norm_one]; exact Real.one_le_exp (norm_nonneg _))
    rwa [one_mul] at h1
  · refine Eventually.of_forall fun χ ζ hζ => key ζ ?_ χ _ ?_
    · have h1 : ‖ζ - ζ₀‖ < 1 := by rwa [← dist_eq_norm]
      calc ‖ζ‖ = ‖ζ₀ + (ζ - ζ₀)‖ := by congr 1; ring
        _ ≤ ‖ζ₀‖ + ‖ζ - ζ₀‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    · linarith [Real.add_one_le_exp ‖src κ v χ‖]
  · refine Eventually.of_forall fun χ ζ _ => ?_
    have h1 := (((hasDerivAt_id ζ).mul_const (src κ v χ)).cexp).const_mul (w χ)
    refine h1.congr_deriv ?_
    simp only [id_eq, one_mul]
    ring

end Source

/-! ### The Gaussian integral does not vanish -/

section Base

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma quad_shift {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (κ : ℝ) (χ : ι → ℝ) :
    quad M (shift κ χ) = quad M (shift 0 χ) - κ * Complex.I * ∑ x, ((∑ y, M x y : ℝ) : ℂ) * shift 0 χ x -
      κ ^ 2 * ((quadR M 1 : ℝ) : ℂ) := by
  simp only [quad, quadR, shift, Pi.one_apply, mul_one, Complex.ofReal_zero, zero_mul, sub_zero]
  have h1 : ∀ x y, (M x y : ℂ) * (((χ x : ℂ) - κ * Complex.I) * ((χ y : ℂ) - κ * Complex.I)) =
      (M x y : ℂ) * ((χ x : ℂ) * χ y) - κ * Complex.I * ((M x y : ℂ) * χ x) - κ * Complex.I * ((M x y : ℂ) * χ y) -
        κ ^ 2 * (M x y : ℂ) := fun x y => by
    linear_combination (M x y : ℂ) * κ ^ 2 * Complex.I_sq
  have h2 : ∑ x, ∑ y, (M x y : ℂ) * (χ y : ℂ) = ∑ x, ∑ y, (M x y : ℂ) * (χ x : ℂ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hM]
  have h3 : ∑ x, ((∑ y, M x y : ℝ) : ℂ) * (χ x : ℂ) = ∑ x, ∑ y, (M x y : ℂ) * (χ x : ℂ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast; rw [Finset.sum_mul]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h2, h3]
  push_cast
  ring

lemma gauss_shift {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (h : ι → ℂ) (κ : ℝ) (χ : ι → ℝ) :
    gauss M h (shift κ χ) = Complex.exp (κ ^ 2 * ((quadR M 1 : ℝ) : ℂ) - κ * Complex.I * ∑ x, h x) *
      gauss M (fun x => h x + κ * Complex.I * ((∑ y, M x y : ℝ) : ℂ)) (shift 0 χ) := by
  rw [gauss, gauss, ← Complex.exp_add]
  congr 1
  rw [quad_shift hM]
  have h1 : ∑ x, h x * shift κ χ x = ∑ x, h x * shift 0 χ x - κ * Complex.I * ∑ x, h x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [shift]; push_cast; ring
  have h2 : ∑ x, (h x + κ * Complex.I * ((∑ y, M x y : ℝ) : ℂ)) * shift 0 χ x =
      ∑ x, h x * shift 0 χ x + κ * Complex.I * ∑ x, ((∑ y, M x y : ℝ) : ℂ) * shift 0 χ x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]; ring

/-- **The Gaussian integral with complex sources does not vanish.** -/
lemma moment_zero_ne_zero {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ χ, ε * sq χ ≤ quadR M χ) (κ : ℝ) (h c : ι → ℂ) : moment M κ h c 0 ≠ 0 := by
  set h' : ι → ℂ := fun x => h x + κ * Complex.I * ((∑ y, M x y : ℝ) : ℂ) with hh'
  have hpos' : ∀ χ : ι → ℝ, χ ≠ 0 → 0 < quadR M χ := fun χ hχ => by
    refine lt_of_lt_of_le (mul_pos hε ?_) (hpos χ)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hχ
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ x, by have : χ x ≠ 0 := hx; positivity⟩
  -- the integral with the source `t h'`
  set f : ℝ → ℂ := fun t => ∫ χ, gauss M 0 (shift 0 χ) * Complex.exp ((t : ℂ) * src 0 h' χ) with hf
  have hgauss : ∀ t : ℝ, ∀ χ : ι → ℝ, gauss M 0 (shift 0 χ) * Complex.exp ((t : ℂ) * src 0 h' χ) =
      gauss M (fun x => t * h' x) (shift 0 χ) := fun t χ => by
    rw [gauss, gauss, ← Complex.exp_add]
    congr 1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, src, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  have h1 : moment M κ h c 0 = Complex.exp (κ ^ 2 * ((quadR M 1 : ℝ) : ℂ) - κ * Complex.I * ∑ x, h x) * f 1 := by
    rw [moment, hf, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    beta_reduce
    rw [hgauss, integrand, gauss_shift hM]
    simp [hh']
  rw [h1]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  -- the bound of the weight
  have hbound : ∀ χ : ι → ℝ, ‖gauss M 0 (shift 0 χ)‖ ≤ 1 * Real.exp (-(ε * sq χ) + 0 * ab χ) := fun χ => by
    rw [norm_gauss]
    simp only [Pi.zero_apply, Complex.zero_re, zero_mul, Complex.zero_im, mul_zero, add_zero, Finset.sum_const_zero,
      one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Real.exp_le_exp.2 (neg_le_neg (hpos χ))
  obtain ⟨u, hu⟩ := exists_solution hpos' h'
  set s : ℂ := ∑ x, u x * h' x with hs
  -- the differential equation
  have hode : ∀ t : ℝ, HasDerivAt f (t * s * f t) t := by
    intro t
    have h2 := (hasDerivAt_source (continuous_gauss M 0 0) hε hbound 0 h' (t : ℂ)).comp_ofReal
    refine h2.congr_deriv ?_
    set k : ι → ℂ := fun x => t * h' x with hk
    have hi : ∀ n, Integrable (integrand M 0 k 0 n) := fun n => integrable_integrand hε hpos 0 k 0 n
    have h3 : ∀ χ, gauss M 0 (shift 0 χ) * (src 0 h' χ * Complex.exp ((t : ℂ) * src 0 h' χ)) =
        ∑ y, h' y * integrand M 0 k 0 (up 0 y) χ := fun χ => by
      rw [mul_left_comm, hgauss, src, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integrand_up, integrand]
      simp [hk]; ring
    have h4 : f t = moment M 0 k 0 0 := by
      rw [hf, moment]
      refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
      beta_reduce
      rw [hgauss, integrand]; simp [hk]
    simp_rw [h3]
    rw [integral_finsetSum _ fun y _ => (hi _).const_mul _]
    simp_rw [integral_const_mul]
    -- integration by parts, multiplied by `u`
    have h5 : ∀ x, k x * moment M 0 k 0 0 = ∑ y, (M x y : ℂ) * moment M 0 k 0 (up 0 y) := fun x => by
      have := moment_identity hM hε hpos 0 k 0 0 x
      simpa using this
    have h6 : ∑ x, u x * (k x * moment M 0 k 0 0) = ∑ y, h' y * moment M 0 k 0 (up 0 y) := by
      simp_rw [h5, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hu y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [hM y x]; ring
    rw [h4]
    change ∑ y, h' y * moment M 0 k 0 (up 0 y) = _
    rw [← h6, hs, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [hk]; ring
  -- its solution
  have hconst : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f t * Complex.exp (-(s * (t : ℂ) ^ 2 / 2))) 0 t := fun t => by
    have h2 : HasDerivAt (fun t : ℝ => -(s * (t : ℂ) ^ 2 / 2)) (-(s * t)) t := by
      have h3 : HasDerivAt (fun z : ℂ => -(s * z ^ 2 / 2)) (-(s * t)) (t : ℂ) := by
        refine ((((hasDerivAt_pow 2 (t : ℂ)).const_mul s).div_const 2).neg).congr_deriv ?_
        simp; ring
      exact h3.comp_ofReal
    refine ((hode t).mul h2.cexp).congr_deriv ?_
    ring
  have h2 := is_const_of_deriv_eq_zero (fun t => (hconst t).differentiableAt) (fun t => (hconst t).deriv) 1 0
  beta_reduce at h2
  have hf0 : f 0 ≠ 0 := by
    have h3 : f 0 = ((∫ χ : ι → ℝ, Real.exp (-quadR M χ) : ℝ) : ℂ) := by
      rw [hf]
      beta_reduce
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
      beta_reduce
      have h4 : quad M (shift 0 χ) = ((quadR M χ : ℝ) : ℂ) := by
        rw [quad, quadR]; push_cast; simp [shift]
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, gauss, h4]
      simp
    rw [h3]
    have h5 : Integrable fun χ : ι → ℝ => Real.exp (-quadR M χ) := by
      refine (integrable_dom hε 0).mono' ?_ (Eventually.of_forall fun χ => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        unfold quadR; fun_prop
      · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), zero_mul, add_zero]
        exact Real.exp_le_exp.2 (neg_le_neg (hpos χ))
    have h6 : 0 < ∫ χ : ι → ℝ, Real.exp (-quadR M χ) := integral_exp_pos h5
    exact_mod_cast h6.ne'
  intro h3
  rw [h3, zero_mul] at h2
  simp at h2
  exact hf0 h2.symm

end Base

/-! ### The sign of the magnetization for polynomial times Gaussian weights -/

section Induction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The magnetization has a positive real part.** For a positive definite form with nonpositive off-diagonal elements,
fields with positive real parts and constants `c x` with nonnegative real parts, no moment of the products
`F = ∏ (φ x + c x)^(n x)` vanishes, and `Re ⟨φ x F⟩/⟨F⟩ > 0` for every site `x`. -/
theorem moment_ne_zero_and_pos {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (hoff : ∀ x y, x ≠ y → M x y ≤ 0)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ χ, ε * sq χ ≤ quadR M χ) (κ : ℝ) {h c : ι → ℂ} (hh : ∀ x, 0 < (h x).re)
    (hc : ∀ x, 0 ≤ (c x).re) (n : ι → ℕ) :
    moment M κ h c n ≠ 0 ∧ ∀ x, 0 < (moment M κ h c (up n x) / moment M κ h c n - c x).re := by
  have hpos' : ∀ χ : ι → ℝ, χ ≠ 0 → 0 < quadR M χ := fun χ hχ => by
    refine lt_of_lt_of_le (mul_pos hε ?_) (hpos χ)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hχ
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ x, by have : χ x ≠ 0 := hx; positivity⟩
  -- induction on the number of factors
  induction hk : ∑ x, n x using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    have hdown : ∀ x, n x ≠ 0 → up (down n x) x = n := fun x hx => by
      ext y
      by_cases hy : y = x
      · rw [hy, up, Function.update_self, down, Function.update_self]; omega
      · rw [up, Function.update_of_ne hy, down, Function.update_of_ne hy]
    have hlt : ∀ x, n x ≠ 0 → ∑ y, down n x y < k := fun x hx => by
      rw [← hk]
      refine Finset.sum_lt_sum (fun y _ => ?_) ⟨x, Finset.mem_univ x, ?_⟩
      · by_cases hy : y = x
        · rw [hy, down, Function.update_self]; omega
        · rw [down, Function.update_of_ne hy]
      · rw [down, Function.update_self]; omega
    -- one factor less
    have hstep : ∀ x, n x ≠ 0 → moment M κ h c (down n x) ≠ 0 ∧
        0 < (moment M κ h c n / moment M κ h c (down n x)).re := fun x hx => by
      obtain ⟨h1, h2⟩ := ih _ (hlt x hx) (down n x) rfl
      refine ⟨h1, ?_⟩
      have h3 := h2 x
      rw [hdown x hx, Complex.sub_re] at h3
      linarith [hc x]
    have h0 : moment M κ h c n ≠ 0 := by
      by_cases hn : ∃ x, n x ≠ 0
      · obtain ⟨x, hx⟩ := hn
        intro h1
        have h2 := (hstep x hx).2
        rw [h1, zero_div, Complex.zero_re] at h2
        exact lt_irrefl _ h2
      · have h1 : n = 0 := by
          ext x; by_contra h2; exact hn ⟨x, h2⟩
        rw [h1]; exact moment_zero_ne_zero hM hε hpos κ h c
    refine ⟨h0, fun x => ?_⟩
    -- the linear system for the real parts
    set u : ι → ℂ := fun y => moment M κ h c (up n y) / moment M κ h c n - c y with hu
    have hsys : ∀ x, ∑ y, (M x y : ℂ) * u y = h x + n x * (moment M κ h c (down n x) / moment M κ h c n) := fun x => by
      have h1 := moment_identity hM hε hpos κ h c n x
      have h2 : ∑ y, (M x y : ℂ) * u y =
          (∑ y, (M x y : ℂ) * (moment M κ h c (up n y) - c y * moment M κ h c n)) / moment M κ h c n := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hu]; field_simp
      rw [h2, ← h1]; field_simp; ring
    refine pos_of_mulVec_pos hoff hpos' (ρ := fun y => (u y).re) (fun x => ?_) x
    have h1 : ∑ y, M x y * (u y).re = (∑ y, (M x y : ℂ) * u y).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_ofReal_mul]
    rw [h1, hsys, Complex.add_re]
    refine add_pos_of_pos_of_nonneg (hh x) ?_
    by_cases hx : n x = 0
    · rw [hx]; simp
    · have h2 := (hstep x hx).2
      have h3 : 0 < (moment M κ h c (down n x) / moment M κ h c n).re := by
        rw [← inv_div, Complex.inv_re]
        exact div_pos h2 (Complex.normSq_pos.2 (div_ne_zero h0 (hstep x hx).1))
      rw [show ((n x : ℕ) : ℂ) = (((n x : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
      positivity

end Induction


/-! ### The cubic weight as a limit of polynomials times Gaussian functions -/

section Weight

/-- `δ = (3 g/N)^(1/3)`, so that `N δ³ = 3 g`. -/
noncomputable def del (g : ℝ) (N : ℕ) : ℝ := (3 * g / N) ^ (1 / 3 : ℝ)

lemma del_pos {g : ℝ} (hg : 0 < g) {N : ℕ} (hN : 0 < N) : 0 < del g N :=
  Real.rpow_pos_of_pos (by positivity) _

lemma del_cube {g : ℝ} (hg : 0 < g) {N : ℕ} (hN : 0 < N) : N * del g N ^ 3 = 3 * g := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [del, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  field_simp

lemma tendsto_del (g : ℝ) : Tendsto (del g) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => 3 * g / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 := h1.rpow_const (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))
  rwa [Real.zero_rpow (by norm_num)] at h2

/-- The weight `(1 + i δ φ)^N exp (-i N δ φ - N δ² φ²/2)`: a polynomial with one zero of high order on the
imaginary axis, times a Gaussian function. -/
noncomputable def wt (g : ℝ) (N : ℕ) (φ : ℂ) : ℂ :=
  (1 + Complex.I * del g N * φ) ^ N * Complex.exp (-(Complex.I * N * del g N * φ) - N * del g N ^ 2 * φ ^ 2 / 2)

lemma one_add_le_exp_cubic {p : ℝ} (hp : 0 ≤ p) : 1 + p ≤ Real.exp (p - p ^ 2 / 2 + p ^ 3 / 3) := by
  have h1 : MonotoneOn (fun p : ℝ => p - p ^ 2 / 2 + p ^ 3 / 3 - Real.log (1 + p)) (Set.Ici 0) := by
    have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun p : ℝ => p - p ^ 2 / 2 + p ^ 3 / 3 - Real.log (1 + p))
        (x ^ 3 / (1 + x)) x := fun x hx => by
      have h2 : (1 : ℝ) + x ≠ 0 := by positivity
      have h3 := ((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 3))).sub (((hasDerivAt_id x).const_add 1).log h2)
      refine h3.congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' : 0 ≤ x := interior_subset hx
    rw [(hd x hx').deriv]; positivity
  have h2 := h1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hp) hp
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero, Real.log_one] at h2
  have h3 : 0 < 1 + p := by positivity
  rw [← Real.log_le_iff_le_exp h3]
  linarith

/-- **A Gaussian bound that does not depend on `N`.** On the line `φ = χ - i κ` the weight `wt g N` is at most
`exp (g κ³ - 3 g κ (1 - 3 δ κ/2) χ²)`. The limit `exp (-i g φ³)` has the modulus `exp (g κ³ - 3 g κ χ²)`. -/
lemma norm_wt_le {g κ : ℝ} (hg : 0 < g) (hκ : 0 ≤ κ) {N : ℕ} (hN : 0 < N) (χ : ℝ) :
    ‖wt g N ((χ : ℂ) - κ * Complex.I)‖ ≤ Real.exp (g * κ ^ 3 - 3 * g * κ * (1 - 3 / 2 * (del g N * κ)) * χ ^ 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ := del_pos hg hN
  have hδ3 := del_cube hg hN
  set δ := del g N with hδdef
  set p : ℝ := δ * κ with hp
  set q : ℝ := δ * χ with hq
  have hp0 : 0 ≤ p := by positivity
  have h1p : 0 < 1 + p := by positivity
  -- the polynomial factor
  have h1 : 1 + Complex.I * δ * ((χ : ℂ) - κ * Complex.I) = ((1 + p : ℝ) : ℂ) + (q : ℝ) * Complex.I := by
    rw [hp, hq]; push_cast
    linear_combination -((δ : ℂ) * κ) * Complex.I_sq
  have h2 : ‖1 + Complex.I * δ * ((χ : ℂ) - κ * Complex.I)‖ ≤
      Real.exp (p - p ^ 2 / 2 + p ^ 3 / 3 + q ^ 2 / (2 * (1 + p) ^ 2)) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I, ← Real.exp_nat_mul]
    have h3 : (1 + p) ^ 2 + q ^ 2 = (1 + p) ^ 2 * (q ^ 2 / (1 + p) ^ 2 + 1) := by field_simp; ring
    have h4 : ((2 : ℕ) : ℝ) * (p - p ^ 2 / 2 + p ^ 3 / 3 + q ^ 2 / (2 * (1 + p) ^ 2)) =
        ((2 : ℕ) : ℝ) * (p - p ^ 2 / 2 + p ^ 3 / 3) + q ^ 2 / (1 + p) ^ 2 := by push_cast; field_simp
    rw [h3, h4, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ h1p.le (one_add_le_exp_cubic hp0) 2) (Real.add_one_le_exp _) (by positivity)
      (by positivity)
  -- the Gaussian factor
  have h5 : (-(Complex.I * N * δ * ((χ : ℂ) - κ * Complex.I)) - N * (δ : ℂ) ^ 2 * ((χ : ℂ) - κ * Complex.I) ^ 2 / 2).re =
      -(N * (p + (q ^ 2 - p ^ 2) / 2)) := by
    have h6 : -(Complex.I * N * δ * ((χ : ℂ) - κ * Complex.I)) - N * (δ : ℂ) ^ 2 * ((χ : ℂ) - κ * Complex.I) ^ 2 / 2 =
        ((-(N * (p + (q ^ 2 - p ^ 2) / 2)) : ℝ) : ℂ) + ((N * (q * p - q) : ℝ) : ℂ) * Complex.I := by
      rw [hp, hq]; push_cast
      linear_combination ((N : ℂ) * δ * κ - N * (δ : ℂ) ^ 2 * (κ : ℂ) ^ 2 / 2) * Complex.I_sq
    rw [h6, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  rw [wt, norm_mul, norm_pow, Complex.norm_exp, h5]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 N) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  -- `1 - 1/(1+p)² ≥ 2p - 3p²`
  have h7 : 1 / (1 + p) ^ 2 ≤ 1 - 2 * p + 3 * p ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hp0 (mul_nonneg hp0 hp0), mul_nonneg (mul_nonneg hp0 hp0) (mul_nonneg hp0 hp0)]
  have h8 : q ^ 2 / (2 * (1 + p) ^ 2) = q ^ 2 / 2 * (1 / (1 + p) ^ 2) := by field_simp
  have h9 : q ^ 2 / 2 * (1 / (1 + p) ^ 2) ≤ q ^ 2 / 2 * (1 - 2 * p + 3 * p ^ 2) := by gcongr
  have h10 : N * (p ^ 3 / 3) = g * κ ^ 3 := by
    have h12 : N * (p ^ 3 / 3) = N * δ ^ 3 * κ ^ 3 / 3 := by rw [hp]; ring
    rw [h12, hδ3]; ring
  have h11 : N * (q ^ 2 / 2 * (2 * p - 3 * p ^ 2)) = 3 * g * κ * (1 - 3 / 2 * p) * χ ^ 2 := by
    have h12 : N * (q ^ 2 / 2 * (2 * p - 3 * p ^ 2)) = N * δ ^ 3 * κ * (1 - 3 / 2 * p) * χ ^ 2 := by
      rw [hq, hp]; ring
    rw [h12, hδ3]
  rw [← h10, ← h11, h8]
  have h13 := mul_le_mul_of_nonneg_left h9 hN'.le
  linarith

/-- The remainder of the logarithm after the cubic term. -/
lemma norm_log_remainder {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)‖ ≤ ‖u‖ ^ 4 := by
  have h1 := Complex.norm_log_sub_logTaylor_le 3 (z := u) (by linarith)
  have h2 : Complex.logTaylor (3 + 1) u = u - u ^ 2 / 2 + u ^ 3 / 3 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]; ring
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h4 : 0 ≤ ‖u‖ ^ 4 := by positivity
  rw [div_le_iff₀ (by norm_num)]
  have h5 : ‖u‖ ^ (3 + 1) * (1 - ‖u‖)⁻¹ ≤ ‖u‖ ^ (3 + 1) * 2 := by gcongr
  norm_num at h5 ⊢
  linarith

/-- **The limit of the weights is the cubic weight.** -/
lemma tendsto_wt {g : ℝ} (hg : 0 < g) (φ : ℂ) :
    Tendsto (fun N => wt g N φ) atTop (𝓝 (Complex.exp (-(Complex.I * g * φ ^ 3)))) := by
  -- `wt = exp (-i g φ³ + N r)`
  set r : ℕ → ℂ := fun N => Complex.log (1 + Complex.I * del g N * φ) -
    (Complex.I * del g N * φ - (Complex.I * del g N * φ) ^ 2 / 2 + (Complex.I * del g N * φ) ^ 3 / 3) with hr
  have hu : ∀ N, ‖Complex.I * del g N * φ‖ = |del g N| * ‖φ‖ := fun N => by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hlim : Tendsto (fun N => |del g N| * ‖φ‖) atTop (𝓝 0) := by
    have := (tendsto_del g).abs.mul_const ‖φ‖
    rwa [abs_zero, zero_mul] at this
  have hsmall : ∀ᶠ N in atTop, ‖Complex.I * del g N * φ‖ ≤ 1 / 2 := by
    filter_upwards [hlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with N hN
    rw [hu]; exact hN
  have h1 : ∀ᶠ N in atTop, wt g N φ = Complex.exp (-(Complex.I * g * φ ^ 3) + N * r N) := by
    filter_upwards [hsmall, eventually_gt_atTop 0] with N hN hN0
    have h2 : 1 + Complex.I * del g N * φ ≠ 0 := fun h => by
      have h3 : Complex.I * del g N * φ = -1 := by linear_combination h
      rw [h3, norm_neg, norm_one] at hN
      norm_num at hN
    have h4 : ((N : ℂ)) * (del g N : ℂ) ^ 3 = 3 * g := by exact_mod_cast del_cube hg hN0
    rw [wt]
    nth_rw 1 [← Complex.exp_log h2]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [hr]
    linear_combination (-(N : ℂ) * (del g N : ℂ) ^ 2 * φ ^ 2 / 2 + (N : ℂ) * (del g N : ℂ) ^ 3 * φ ^ 3 / 3 * Complex.I) *
      Complex.I_sq - Complex.I * φ ^ 3 / 3 * h4
  have h2 : Tendsto (fun N : ℕ => (N : ℂ) * r N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun N => 3 * g * ‖φ‖ ^ 4 * |del g N|) atTop (𝓝 0) := by
      have := (tendsto_del g).abs.const_mul (3 * g * ‖φ‖ ^ 4)
      rwa [abs_zero, mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ h3
    filter_upwards [hsmall, eventually_gt_atTop 0] with N hN hN0
    rw [norm_mul, Complex.norm_natCast]
    have h4 := norm_log_remainder hN
    have h5 : (N : ℝ) * |del g N| ^ 4 = 3 * g * |del g N| := by
      rw [abs_of_pos (del_pos hg hN0), ← del_cube hg hN0]; ring
    calc (N : ℝ) * ‖r N‖ ≤ N * (|del g N| * ‖φ‖) ^ 4 := by
          gcongr; rw [← hu]; exact h4
      _ = N * |del g N| ^ 4 * ‖φ‖ ^ 4 := by ring
      _ = _ := by rw [h5]; ring
  have h3 : Tendsto (fun N : ℕ => Complex.exp (-(Complex.I * g * φ ^ 3) + N * r N)) atTop
      (𝓝 (Complex.exp (-(Complex.I * g * φ ^ 3) + 0))) :=
    (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.add h2)
  rw [add_zero] at h3
  exact h3.congr' (h1.mono fun N hN => hN.symm)

lemma continuous_wt (g : ℝ) (N : ℕ) : Continuous (wt g N) := by
  unfold wt; fun_prop

end Weight


/-! ### The cubic partition function -/

section Cubic

variable {ι : Type*} [Fintype ι]

/-- The weight `exp (-½ φ·Mφ - i ∑ g x (φ x)³ + ∑ h x φ x)`. -/
noncomputable def cubic (M : ι → ι → ℝ) (g : ι → ℝ) (h φ : ι → ℂ) : ℂ :=
  gauss M h φ * Complex.exp (-(Complex.I * ∑ x, (g x : ℂ) * φ x ^ 3))

/-- The partition function `∫ exp (-½ φ·Mφ - i ∑ g x (φ x)³ + ∑ h x φ x)` over `φ x ∈ ℝ - i κ`. -/
noncomputable def Zc (M : ι → ι → ℝ) (g : ι → ℝ) (κ : ℝ) (h : ι → ℂ) : ℂ :=
  ∫ χ : ι → ℝ, cubic M g h (shift κ χ)

/-- The same integral with the additional factor `φ x`. -/
noncomputable def Zc₁ (M : ι → ι → ℝ) (g : ι → ℝ) (κ : ℝ) (h : ι → ℂ) (x : ι) : ℂ :=
  ∫ χ : ι → ℝ, shift κ χ x * cubic M g h (shift κ χ)

/-- The condition under which the integral converges absolutely: `Q(χ) + 3 κ ∑ g x (χ x)² ≥ ε ∑ (χ x)²` with `ε > 0`,
`Q = ½ χ·Mχ`. It holds for `κ > 0` if `Q` is positive semidefinite, and for `κ = 0` if `Q` is positive definite. -/
def Stable (M : ι → ι → ℝ) (g : ι → ℝ) (κ ε : ℝ) : Prop :=
  ∀ χ : ι → ℝ, ε * sq χ ≤ quadR M χ + 3 * κ * ∑ x, g x * χ x ^ 2

lemma continuous_cubic (M : ι → ι → ℝ) (g : ι → ℝ) (h : ι → ℂ) (κ : ℝ) :
    Continuous fun χ : ι → ℝ => cubic M g h (shift κ χ) := by
  refine (continuous_gauss M h κ).mul (Complex.continuous_exp.comp ?_)
  refine (continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul ?_)).neg
  exact ((continuous_apply x).comp (continuous_shift κ)).pow 3

/-- The modulus of the cubic factor on the line `φ = χ - i κ`: `|exp (-i g φ³)| = exp (g κ³ - 3 g κ χ²)`. -/
lemma norm_exp_cube (g : ι → ℝ) (κ : ℝ) (χ : ι → ℝ) :
    ‖Complex.exp (-(Complex.I * ∑ x, (g x : ℂ) * shift κ χ x ^ 3))‖ =
      Real.exp (κ ^ 3 * ∑ x, g x - 3 * κ * ∑ x, g x * χ x ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : -(Complex.I * ∑ x, (g x : ℂ) * shift κ χ x ^ 3) =
      ∑ x, (((g x * (κ ^ 3 - 3 * κ * χ x ^ 2) : ℝ) : ℂ) + ((g x * (3 * κ ^ 2 * χ x - χ x ^ 3) : ℝ) : ℂ) * Complex.I) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [shift]; push_cast
    linear_combination (3 * (g x : ℂ) * κ * (χ x : ℂ) ^ 2 - 3 * (g x : ℂ) * κ ^ 2 * (χ x : ℂ) * Complex.I +
      (g x : ℂ) * κ ^ 3 * (Complex.I ^ 2 - 1)) * Complex.I_sq
  rw [h1, Complex.re_sum]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The Gaussian bound of the cubic weight. -/
lemma norm_cubic_le {M : ι → ι → ℝ} {g : ι → ℝ} {κ ε : ℝ} (hs : Stable M g κ ε) {h : ι → ℂ} {b : ℝ}
    (hb : ∀ x, ‖h x‖ ≤ b) (χ : ι → ℝ) :
    ‖cubic M g h (shift κ χ)‖ ≤ Real.exp (κ ^ 2 * quadR M 1 + Fintype.card ι * (|κ| * b) + κ ^ 3 * ∑ x, g x) *
      Real.exp (-(ε * sq χ) + b * ab χ) := by
  rw [cubic, norm_mul, norm_exp_cube]
  refine (mul_le_mul_of_nonneg_right (norm_gauss_le hb κ χ) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hs χ])

lemma exists_bound (h : ι → ℂ) : ∃ b, 0 ≤ b ∧ ∀ x, ‖h x‖ ≤ b := ⟨∑ x, ‖h x‖,
  Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x =>
    Finset.single_le_sum (f := fun x => ‖h x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x)⟩

lemma integrable_cubic {M : ι → ι → ℝ} {g : ι → ℝ} {κ ε : ℝ} (hε : 0 < ε) (hs : Stable M g κ ε) (h : ι → ℂ) :
    Integrable fun χ : ι → ℝ => cubic M g h (shift κ χ) := by
  obtain ⟨b, -, hb⟩ := exists_bound h
  exact integrable_of_bound (continuous_cubic M g h κ) hε (norm_cubic_le hs hb)

end Cubic

/-! ### The limit `N → ∞` -/

section Limit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The form `½ φ·Mφ + ½ ∑ d x (φ x)²`. -/
def addDiag (M : ι → ι → ℝ) (d : ι → ℝ) (x y : ι) : ℝ := M x y + if x = y then d x else 0

lemma quad_addDiag (M : ι → ι → ℝ) (d : ι → ℝ) (φ : ι → ℂ) :
    quad (addDiag M d) φ = quad M φ + ∑ x, (d x : ℂ) * φ x ^ 2 / 2 := by
  have h1 : ∀ x, ∑ y, (addDiag M d x y : ℂ) * (φ x * φ y) = ∑ y, (M x y : ℂ) * (φ x * φ y) + (d x : ℂ) * φ x ^ 2 := by
    intro x
    have h2 : ∀ y, (addDiag M d x y : ℂ) * (φ x * φ y) =
        (M x y : ℂ) * (φ x * φ y) + if x = y then (d x : ℂ) * (φ x * φ y) else 0 := fun y => by
      rw [addDiag]; split_ifs <;> push_cast <;> ring
    simp_rw [h2, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq Finset.univ x, ite_eq_left (Finset.mem_univ x)]; ring
  rw [quad, quad]
  simp_rw [h1, Finset.sum_add_distrib]
  rw [mul_add, Finset.mul_sum (a := (1 / 2 : ℂ)) (f := fun x => (d x : ℂ) * φ x ^ 2)]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

lemma quadR_addDiag (M : ι → ι → ℝ) (d : ι → ℝ) (χ : ι → ℝ) :
    quadR (addDiag M d) χ = quadR M χ + ∑ x, d x * χ x ^ 2 / 2 := by
  have h1 := quad_addDiag M d fun x => (χ x : ℂ)
  have h2 : ∀ M : ι → ι → ℝ, quad M (fun x => (χ x : ℂ)) = ((quadR M χ : ℝ) : ℂ) := fun M => by
    rw [quad, quadR]; push_cast; rfl
  rw [h2, h2] at h1
  exact_mod_cast h1

/-- The approximating weight. -/
noncomputable def approx (M : ι → ι → ℝ) (g : ι → ℝ) (h : ι → ℂ) (N : ℕ) (φ : ι → ℂ) : ℂ :=
  gauss M h φ * ∏ x, wt (g x) N (φ x)

/-- The approximating weight is a product of linear factors times a Gaussian function. -/
lemma approx_eq (M : ι → ι → ℝ) {g : ι → ℝ} (hg : ∀ x, 0 < g x) (h : ι → ℂ) {N : ℕ} (hN : 0 < N) (κ : ℝ)
    (χ : ι → ℝ) :
    approx M g h N (shift κ χ) = (∏ x, (Complex.I * del (g x) N) ^ N) *
      integrand (addDiag M fun x => N * del (g x) N ^ 2) κ (fun x => h x - Complex.I * N * del (g x) N)
        (fun x => -(Complex.I / del (g x) N)) (fun _ => N) χ := by
  have h1 : ∀ x, wt (g x) N (shift κ χ x) = (Complex.I * del (g x) N) ^ N *
      (shift κ χ x + -(Complex.I / del (g x) N)) ^ N *
        Complex.exp (-(Complex.I * N * del (g x) N * shift κ χ x) - N * del (g x) N ^ 2 * shift κ χ x ^ 2 / 2) := by
    intro x
    have hδ : (del (g x) N : ℂ) ≠ 0 := by exact_mod_cast (del_pos (hg x) hN).ne'
    rw [wt, ← mul_pow]
    congr 2
    field_simp
    linear_combination Complex.I_sq
  rw [approx, integrand]
  simp_rw [h1, Finset.prod_mul_distrib]
  have h2 : gauss (addDiag M fun x => N * del (g x) N ^ 2) (fun x => h x - Complex.I * N * del (g x) N) (shift κ χ) =
      gauss M h (shift κ χ) * ∏ x, Complex.exp (-(Complex.I * N * del (g x) N * shift κ χ x) -
        N * del (g x) N ^ 2 * shift κ χ x ^ 2 / 2) := by
    rw [gauss, gauss, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [quad_addDiag]
    have h3 : ∑ x, (h x - Complex.I * N * del (g x) N) * shift κ χ x =
        ∑ x, h x * shift κ χ x - ∑ x, Complex.I * N * del (g x) N * shift κ χ x := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [h3, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    push_cast; ring
  rw [h2]; ring

lemma tendsto_diag {g : ℝ} (hg : 0 < g) : Tendsto (fun N : ℕ => (N : ℝ) * del g N ^ 2) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ => 3 * g * (del g N)⁻¹) atTop atTop := by
    refine Tendsto.const_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_del g, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact del_pos hg hN
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h2 := del_pos hg hN
  rw [← del_cube hg hN]; field_simp

/-- **The sign of every single derivative.** If all fields have positive real parts, then
`Re (⟨φ x⟩ conj Z) ≥ 0` for every site `x`, where `⟨φ x⟩ = ∂Z/∂h x`. -/
theorem re_mul_conj_nonneg {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (hoff : ∀ x y, x ≠ y → M x y ≤ 0)
    {g : ι → ℝ} (hg : ∀ x, 0 < g x) {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hs : Stable M g κ ε) {h : ι → ℂ}
    (hh : ∀ x, 0 < (h x).re) (x : ι) : 0 ≤ (Zc₁ M g κ h x * conj (Zc M g κ h)).re := by
  obtain ⟨b, hb0, hb⟩ := exists_bound h
  -- conditions that hold for large `N`
  have hev1 : ∀ᶠ N : ℕ in atTop, ∀ x, 9 / 2 * κ ^ 2 * g x * del (g x) N ≤ ε / 2 := by
    refine eventually_all.2 fun x => ?_
    have h1 := (tendsto_del (g x)).const_mul (9 / 2 * κ ^ 2 * g x)
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds (half_pos hε))
  have hev2 : ∀ᶠ N : ℕ in atTop, ∀ x, 2 * (3 * κ * g x + 1) ≤ N * del (g x) N ^ 2 :=
    eventually_all.2 fun x => (tendsto_diag (hg x)).eventually_ge_atTop _
  -- the common bound
  set C : ℝ := Real.exp (κ ^ 2 * quadR M 1 + Fintype.card ι * (|κ| * b)) * Real.exp (κ ^ 3 * ∑ x, g x) with hC
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ χ : ι → ℝ, ‖approx M g h N (shift κ χ)‖ ≤
      C * Real.exp (-(ε / 2 * sq χ) + b * ab χ) := by
    filter_upwards [hev1, eventually_gt_atTop 0] with N hN hN0 χ
    rw [approx, norm_mul, norm_prod]
    have h1 : ∏ x, ‖wt (g x) N (shift κ χ x)‖ ≤
        Real.exp (κ ^ 3 * ∑ x, g x - 3 * κ * ∑ x, g x * χ x ^ 2 + ε / 2 * sq χ) := by
      refine (Finset.prod_le_prod₀ (fun x _ => norm_nonneg _) fun x _ => norm_wt_le (hg x) hκ hN0 (χ x)).trans ?_
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.2 ?_
      rw [sq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have h2 := mul_le_mul_of_nonneg_right (hN x) (sq_nonneg (χ x))
      nlinarith
    refine (mul_le_mul (norm_gauss_le hb κ χ) h1 (Finset.prod_nonneg fun x _ => norm_nonneg _) (by positivity)).trans ?_
    rw [hC, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hs χ])
  have hcont : ∀ N, Continuous fun χ : ι → ℝ => approx M g h N (shift κ χ) := fun N => by
    refine (continuous_gauss M h κ).mul (continuous_finsetProd _ fun x _ => ?_)
    exact (continuous_wt (g x) N).comp ((continuous_apply x).comp (continuous_shift κ))
  have hpt : ∀ χ : ι → ℝ, Tendsto (fun N => approx M g h N (shift κ χ)) atTop (𝓝 (cubic M g h (shift κ χ))) := by
    intro χ
    refine Tendsto.const_mul _ ?_
    have h1 : Complex.exp (-(Complex.I * ∑ x, (g x : ℂ) * shift κ χ x ^ 3)) =
        ∏ x, Complex.exp (-(Complex.I * g x * shift κ χ x ^ 3)) := by
      rw [← Complex.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h1]
    exact tendsto_finsetProd _ fun x _ => tendsto_wt (hg x) _
  -- the two limits
  have hlim0 : Tendsto (fun N => ∫ χ : ι → ℝ, approx M g h N (shift κ χ)) atTop (𝓝 (Zc M g κ h)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun N => (hcont N).aestronglyMeasurable) (hbound.mono fun N hN => Eventually.of_forall hN)
      ((integrable_dom (half_pos hε) b).const_mul C) (Eventually.of_forall hpt)
  have hlim1 : Tendsto (fun N => ∫ χ : ι → ℝ, shift κ χ x * approx M g h N (shift κ χ)) atTop (𝓝 (Zc₁ M g κ h x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun χ => C * Real.exp |κ| * Real.exp (-(ε / 2 * sq χ) + (b + 1) * ab χ))
      (Eventually.of_forall fun N => (((continuous_apply x).comp (continuous_shift κ)).mul (hcont N)).aestronglyMeasurable)
      (hbound.mono fun N hN => Eventually.of_forall fun χ => ?_)
      ((integrable_dom (half_pos hε) (b + 1)).const_mul _) (Eventually.of_forall fun χ => (hpt χ).const_mul _)
    rw [norm_mul]
    have h1 : ‖shift κ χ x‖ ≤ Real.exp |κ| * Real.exp (ab χ) := by
      rw [← Real.exp_add]
      have h2 : |χ x| ≤ ab χ := Finset.single_le_sum (f := fun x => |χ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
      linarith [norm_shift_le κ χ x, Real.add_one_le_exp (|κ| + ab χ)]
    refine (mul_le_mul h1 (hN χ) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have h2 : Real.exp (-(ε / 2 * sq χ) + (b + 1) * ab χ) = Real.exp (ab χ) * Real.exp (-(ε / 2 * sq χ) + b * ab χ) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]; ring
  -- the sign for finite `N`
  have hlim2 := (Complex.continuous_re.tendsto _).comp (hlim1.mul ((Complex.continuous_conj.tendsto _).comp hlim0))
  refine ge_of_tendsto hlim2 ?_
  filter_upwards [hev2, eventually_gt_atTop 0] with N hN hN0
  set M' := addDiag M fun x => N * del (g x) N ^ 2 with hM'
  set h' : ι → ℂ := fun x => h x - Complex.I * N * del (g x) N with hh'
  set c : ι → ℂ := fun x => -(Complex.I / del (g x) N) with hc
  set K : ℂ := ∏ x, (Complex.I * del (g x) N) ^ N with hK
  have hM's : ∀ x y, M' x y = M' y x := fun x y => by
    rw [hM', addDiag, addDiag, hM x y]
    by_cases hxy : x = y
    · rw [hxy]
    · rw [ite_eq_right hxy, ite_eq_right fun h => hxy h.symm]
  have hoff' : ∀ x y, x ≠ y → M' x y ≤ 0 := fun x y hxy => by
    rw [hM', addDiag, ite_eq_right hxy, add_zero]; exact hoff x y hxy
  have hpos' : ∀ χ, 1 * sq χ ≤ quadR M' χ := fun χ => by
    rw [hM', quadR_addDiag]
    have h1 := hs χ
    have h2 : 0 ≤ ε * sq χ := mul_nonneg hε.le (sq_nonneg' χ)
    have h3 : 3 * κ * ∑ x, g x * χ x ^ 2 + sq χ ≤ ∑ x, N * del (g x) N ^ 2 * χ x ^ 2 / 2 := by
      rw [sq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have h4 := mul_le_mul_of_nonneg_right (hN x) (sq_nonneg (χ x))
      nlinarith
    linarith
  have hh'pos : ∀ x, 0 < (h' x).re := fun x => by
    have h1 : (Complex.I * N * del (g x) N).re = 0 := by simp
    rw [hh']; beta_reduce; rw [Complex.sub_re, h1, sub_zero]; exact hh x
  have hc0 : ∀ x, 0 ≤ (c x).re := fun x => by
    rw [hc]; beta_reduce; rw [Complex.neg_re, Complex.div_ofReal_re]; simp
  obtain ⟨h1, h2⟩ := moment_ne_zero_and_pos hM's hoff' one_pos hpos' κ hh'pos hc0 (fun _ => N)
  have h3 := h2 x
  have hint : ∀ n, Integrable (integrand M' κ h' c n) := fun n => integrable_integrand one_pos hpos' κ h' c n
  have h4 : ∫ χ : ι → ℝ, approx M g h N (shift κ χ) = K * moment M' κ h' c fun _ => N := by
    rw [moment, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun χ => approx_eq M hg h hN0 κ χ)
  have h5 : ∫ χ : ι → ℝ, shift κ χ x * approx M g h N (shift κ χ) =
      K * (moment M' κ h' c (up (fun _ => N) x) - c x * moment M' κ h' c fun _ => N) := by
    rw [moment, moment, ← integral_const_mul, ← integral_sub (hint _) ((hint _).const_mul _), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    beta_reduce
    rw [approx_eq M hg h hN0 κ χ, integrand_up]; ring
  rw [Function.comp_apply, Function.comp_apply, h4, h5]
  set m := moment M' κ h' c fun _ => N with hm
  have h6 : K * (moment M' κ h' c (up (fun _ => N) x) - c x * m) * conj (K * m) =
      ((Complex.normSq (K * m) : ℝ) : ℂ) * (moment M' κ h' c (up (fun _ => N) x) / m - c x) := by
    rw [← Complex.mul_conj]; field_simp
  rw [h6, Complex.re_ofReal_mul]
  exact mul_nonneg (Complex.normSq_nonneg _) h3.le

end Limit

end LeeYangCubic

open MeasureTheory Filter Topology FourierTransform
open scoped ComplexConjugate RealInnerProductSpace

namespace LeeYangCubic

/-! ### The partition function as an entire function of the fields -/

section Entire

variable {ι : Type*} [Fintype ι]

lemma cubic_source (M : ι → ι → ℝ) (g : ι → ℝ) (h v : ι → ℂ) (κ : ℝ) (χ : ι → ℝ) (ζ : ℂ) :
    cubic M g (fun x => h x + ζ * v x) (shift κ χ) = cubic M g h (shift κ χ) * Complex.exp (ζ * src κ v χ) := by
  have h1 : ∑ x, (h x + ζ * v x) * shift κ χ x = ∑ x, h x * shift κ χ x + ζ * src κ v χ := by
    rw [src, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [cubic, cubic, gauss, gauss, h1, ← add_assoc, Complex.exp_add]
  ring

lemma integrable_cubic₁ {M : ι → ι → ℝ} {g : ι → ℝ} {κ ε : ℝ} (hε : 0 < ε) (hs : Stable M g κ ε) (h : ι → ℂ)
    (x : ι) : Integrable fun χ : ι → ℝ => shift κ χ x * cubic M g h (shift κ χ) := by
  obtain ⟨b, hb0, hb⟩ := exists_bound h
  refine integrable_of_bound (((continuous_apply x).comp (continuous_shift κ)).mul (continuous_cubic M g h κ)) hε
    (b := b + 1) (C := Real.exp |κ| * Real.exp (κ ^ 2 * quadR M 1 + Fintype.card ι * (|κ| * b) + κ ^ 3 * ∑ x, g x))
    fun χ => ?_
  rw [norm_mul]
  have h1 : ‖shift κ χ x‖ ≤ Real.exp |κ| * Real.exp (ab χ) := by
    rw [← Real.exp_add]
    have h2 : |χ x| ≤ ab χ := Finset.single_le_sum (f := fun x => |χ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    have h3 : ‖shift κ χ x‖ ≤ |χ x| + |κ| := by
      rw [shift]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (|κ| + ab χ)]
  refine (mul_le_mul h1 (norm_cubic_le hs hb χ) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have h2 : Real.exp (-(ε * sq χ) + (b + 1) * ab χ) = Real.exp (ab χ) * Real.exp (-(ε * sq χ) + b * ab χ) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]; ring

/-- **The derivative with respect to the fields.** In every complex direction `v` the partition function is an entire
function, and its derivative is `∑ v x ⟨φ x⟩`. -/
theorem hasDerivAt_Zc {M : ι → ι → ℝ} {g : ι → ℝ} {κ ε : ℝ} (hε : 0 < ε) (hs : Stable M g κ ε) (h v : ι → ℂ)
    (ζ₀ : ℂ) : HasDerivAt (fun ζ : ℂ => Zc M g κ fun x => h x + ζ * v x)
      (∑ x, v x * Zc₁ M g κ (fun x => h x + ζ₀ * v x) x) ζ₀ := by
  obtain ⟨b, -, hb⟩ := exists_bound h
  have h1 := hasDerivAt_source (continuous_cubic M g h κ) hε (norm_cubic_le hs hb) κ v ζ₀
  have h2 : (fun ζ : ℂ => Zc M g κ fun x => h x + ζ * v x) =
      fun ζ : ℂ => ∫ χ, cubic M g h (shift κ χ) * Complex.exp (ζ * src κ v χ) := by
    ext ζ; rw [Zc]; simp_rw [cubic_source]
  rw [h2]
  refine h1.congr_deriv ?_
  have h3 : ∀ χ : ι → ℝ, cubic M g h (shift κ χ) * (src κ v χ * Complex.exp (ζ₀ * src κ v χ)) =
      ∑ x, v x * (shift κ χ x * cubic M g (fun x => h x + ζ₀ * v x) (shift κ χ)) := fun χ => by
    rw [cubic_source]
    have h4 : ∑ x, v x * (shift κ χ x * (cubic M g h (shift κ χ) * Complex.exp (ζ₀ * src κ v χ))) =
        src κ v χ * (cubic M g h (shift κ χ) * Complex.exp (ζ₀ * src κ v χ)) := by
      rw [src, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h4]; ring
  simp_rw [h3]
  rw [integral_finsetSum _ fun x _ => (integrable_cubic₁ hε hs _ x).const_mul _]
  exact Finset.sum_congr rfl fun x _ => by rw [integral_const_mul]; rfl

lemma differentiable_Zc {M : ι → ι → ℝ} {g : ι → ℝ} {κ ε : ℝ} (hε : 0 < ε) (hs : Stable M g κ ε) (h v : ι → ℂ) :
    Differentiable ℂ fun ζ : ℂ => Zc M g κ fun x => h x + ζ * v x := fun ζ =>
  (hasDerivAt_Zc hε hs h v ζ).differentiableAt

/-- **The partition function is not zero for all imaginary changes of the fields** (Fourier inversion). -/
lemma exists_ne_zero {M : ι → ι → ℝ} {g : ι → ℝ} {κ ε : ℝ} (hε : 0 < ε) (hs : Stable M g κ ε) (h : ι → ℂ) :
    ∃ w : ι → ℝ, Zc M g κ (fun x => h x + Complex.I * w x) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set f : EuclideanSpace ℝ ι → ℂ := fun y => cubic M g h (shift κ (WithLp.ofLp y)) with hf
  have hmp := PiLp.volume_preserving_ofLp ι
  have hemb : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding
  have hf_cont : Continuous f := (continuous_cubic M g h κ).comp (PiLp.continuous_ofLp 2 _)
  have hf_int : Integrable f :=
    (hmp.integrable_comp (continuous_cubic M g h κ).aestronglyMeasurable).2 (integrable_cubic hε hs h)
  have hF : 𝓕 f = 0 := by
    ext ξ
    rw [Real.fourier_eq', Pi.zero_apply]
    set w : ι → ℝ := fun x => -2 * Real.pi * ξ x with hw
    set G : (ι → ℝ) → ℂ := fun χ => Complex.exp (((-2 * Real.pi * ∑ x, χ x * ξ x : ℝ) : ℂ) * Complex.I) *
      cubic M g h (shift κ χ) with hG
    have h1 : ∀ y : EuclideanSpace ℝ ι, Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I) • f y =
        G (WithLp.ofLp y) := fun y => by
      have h2 : ⟪y, ξ⟫ = ∑ x, y x * ξ x := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun x _ => by simp [mul_comm]
      rw [hG, hf, h2, smul_eq_mul]
    have h3 : ∫ y : EuclideanSpace ℝ ι, G (WithLp.ofLp y) = ∫ χ : ι → ℝ, G χ := hmp.integral_comp hemb G
    simp_rw [h1]
    rw [h3]
    have h4 : ∀ χ, G χ = Complex.exp (-(κ * ∑ x, (w x : ℂ))) * cubic M g (fun x => h x + Complex.I * w x) (shift κ χ) := by
      intro χ
      rw [cubic_source M g h (fun x => (w x : ℂ)) κ χ Complex.I, hG]
      beta_reduce
      rw [mul_comm (cubic M g h (shift κ χ)), ← mul_assoc, ← Complex.exp_add]
      congr 2
      rw [src, hw]
      push_cast
      simp only [shift, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      linear_combination -(2 * (Real.pi : ℂ) * ξ x * κ) * Complex.I_sq
    simp_rw [h4]
    rw [integral_const_mul]
    have h5 := hcon w
    rw [Zc] at h5
    rw [h5, mul_zero]
  have h1 := hf_cont.fourierInv_fourier_eq hf_int (by rw [hF]; exact integrable_zero _ _ _)
  rw [hF] at h1
  have h2 := congrFun h1 0
  have h3 : (𝓕⁻ (0 : EuclideanSpace ℝ ι → ℂ)) 0 = 0 := by
    rw [Real.fourierInv_eq]; simp
  rw [h3, hf] at h2
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) h2.symm

lemma quad_neg_conj (M : ι → ι → ℝ) (φ : ι → ℂ) : quad M (fun x => -conj (φ x)) = conj (quad M φ) := by
  have h1 : ∀ x y, (M x y : ℂ) * (-conj (φ x) * -conj (φ y)) = conj ((M x y : ℂ) * (φ x * φ y)) := fun x y => by
    rw [map_mul, map_mul, Complex.conj_ofReal]; ring
  have h2 : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  rw [quad, quad, map_mul, h2, map_sum]
  simp_rw [map_sum, h1]

lemma cubic_neg_conj (M : ι → ι → ℝ) (g : ι → ℝ) (h φ : ι → ℂ) :
    cubic M g (fun x => -conj (h x)) (fun x => -conj (φ x)) = conj (cubic M g h φ) := by
  have h1 : ∑ x, -conj (h x) * -conj (φ x) = conj (∑ x, h x * φ x) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul]; ring
  have h2 : ∑ x, (g x : ℂ) * (-conj (φ x)) ^ 3 = -conj (∑ x, (g x : ℂ) * φ x ^ 3) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul, map_pow, Complex.conj_ofReal]; ring
  have h3 : gauss M (fun x => -conj (h x)) (fun x => -conj (φ x)) = conj (gauss M h φ) := by
    rw [gauss, gauss, quad_neg_conj, h1, ← Complex.exp_conj, map_add, map_neg]
  rw [cubic, cubic, h3, h2, map_mul, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I]
  congr 2
  ring

/-- **Symmetry.** `Z` at the fields `-conj h` is the complex conjugate of `Z` at the fields `h` (reflection `χ → -χ`). -/
theorem Zc_symm (M : ι → ι → ℝ) (g : ι → ℝ) (κ : ℝ) (h : ι → ℂ) :
    Zc M g κ (fun x => -conj (h x)) = conj (Zc M g κ h) := by
  have h0 : ∀ χ : ι → ℝ, shift κ (-χ) = fun x => -conj (shift κ χ x) := fun χ => by
    ext x
    rw [shift, shift, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Pi.neg_apply]
    push_cast; ring
  have h1 : ∀ χ : ι → ℝ, cubic M g (fun x => -conj (h x)) (shift κ (-χ)) = conj (cubic M g h (shift κ χ)) := fun χ => by
    rw [h0, cubic_neg_conj]
  have h2 : ∫ χ : ι → ℝ, cubic M g (fun x => -conj (h x)) (shift κ (-χ)) = Zc M g κ (fun x => -conj (h x)) :=
    integral_neg_eq_self (fun χ : ι → ℝ => cubic M g (fun x => -conj (h x)) (shift κ χ)) volume
  rw [← h2, Zc, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall h1)

end Entire

/-! ### The theorem -/

section Main

variable {ι : Type*} [Fintype ι]

/-- `|Z|²` does not decrease when real nonnegative numbers are added to fields with positive real parts. -/
lemma normSq_mono {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (hoff : ∀ x y, x ≠ y → M x y ≤ 0)
    {g : ι → ℝ} (hg : ∀ x, 0 < g x) {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hs : Stable M g κ ε) {h : ι → ℂ}
    (hh : ∀ x, 0 < (h x).re) {v : ι → ℝ} (hv : ∀ x, 0 ≤ v x) {t : ℝ} (ht : 0 ≤ t) :
    Complex.normSq (Zc M g κ h) ≤ Complex.normSq (Zc M g κ fun x => h x + t * v x) := by
  classical
  set F : ℝ → ℂ := fun t => Zc M g κ fun x => h x + (t : ℂ) * v x with hF
  have hd : ∀ t : ℝ, HasDerivAt F (∑ x, (v x : ℂ) * Zc₁ M g κ (fun x => h x + (t : ℂ) * v x) x) t := fun t =>
    (hasDerivAt_Zc hε hs h (fun x => (v x : ℂ)) (t : ℂ)).comp_ofReal
  have hd2 : ∀ t : ℝ, HasDerivAt (fun t => Complex.normSq (F t))
      (2 * ((∑ x, (v x : ℂ) * Zc₁ M g κ (fun x => h x + (t : ℂ) * v x) x) * conj (F t)).re) t := fun t => by
    have h3 : HasDerivAt (fun t : ℝ => (F t).re) _ t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t)
    have h4 : HasDerivAt (fun t : ℝ => (F t).im) _ t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t)
    refine (((h3.mul h3).add (h4.mul h4)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · rw [Complex.normSq_apply]; rfl
    · simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
  have hmono : MonotoneOn (fun t => Complex.normSq (F t)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (hd2 s).continuousAt.continuousWithinAt)
      (fun s _ => (hd2 s).differentiableAt.differentiableWithinAt) fun s hs' => ?_
    have hs0 : 0 ≤ s := interior_subset hs'
    rw [(hd2 s).deriv]
    refine mul_nonneg zero_le_two ?_
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_nonneg fun x _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul]
    refine mul_nonneg (hv x) (re_mul_conj_nonneg hM hoff hg hκ hε hs (fun y => ?_) x)
    rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg (hh y) (mul_nonneg hs0 (hv y))
  have h1 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  beta_reduce at h1
  have h2 : F 0 = Zc M g κ h := by rw [hF]; simp
  rwa [h2] at h1

/-- If `Z` vanishes at fields with positive real parts, it vanishes on whole complex lines through this point. -/
lemma eq_zero_on_line {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (hoff : ∀ x y, x ≠ y → M x y ≤ 0)
    {g : ι → ℝ} (hg : ∀ x, 0 < g x) {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hs : Stable M g κ ε) {h : ι → ℂ}
    (hh : ∀ x, 0 < (h x).re) (h0 : Zc M g κ h = 0) {v : ι → ℝ} (hv : ∀ x, 0 ≤ v x) (ζ : ℂ) :
    Zc M g κ (fun x => h x + ζ * v x) = 0 := by
  have h1 : AnalyticOnNhd ℂ (fun ζ : ℂ => Zc M g κ fun x => h x + ζ * v x) Set.univ := fun ζ _ =>
    (differentiable_Zc hε hs h fun x => (v x : ℂ)).analyticAt ζ
  refine h1.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0) ?_ (Set.mem_univ ζ)
  have h2 : Tendsto (fun s : ℝ => ((-s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun s : ℝ => ((-s : ℝ) : ℂ) := by fun_prop
      have h4 := h3.tendsto 0
      rw [neg_zero, Complex.ofReal_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs' h4
      have hs0 : (0 : ℝ) < s := hs'
      have h5 : ((-s : ℝ) : ℂ) = 0 := h4
      have h6 : -s = 0 := by exact_mod_cast h5
      linarith
  refine h2.frequently (Eventually.frequently ?_)
  -- the fields keep positive real parts for small `s`
  have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x, 0 < (h x).re - s * v x := by
    refine eventually_all.2 fun x => ?_
    have h4 : Continuous fun s : ℝ => (h x).re - s * v x := by fun_prop
    have h5 := (h4.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [zero_mul, sub_zero] at h5
    exact h5.eventually (lt_mem_nhds (hh x))
  filter_upwards [h3, self_mem_nhdsWithin] with s hs1 hs2
  have hs0 : (0 : ℝ) < s := hs2
  have h4 := normSq_mono hM hoff hg hκ hε hs (h := fun x => h x + ((-s : ℝ) : ℂ) * v x) (fun x => by
    rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]; linarith [hs1 x]) hv hs0.le
  have h5 : (fun x => h x + ((-s : ℝ) : ℂ) * v x + (s : ℂ) * v x) = h := by
    ext x; push_cast; ring
  rw [h5, h0, map_zero] at h4
  exact Complex.normSq_eq_zero.1 (le_antisymm h4 (Complex.normSq_nonneg _))

/-- **The theorem of Lee and Yang for cubic potentials.** `M` is symmetric with nonpositive off-diagonal elements, `g x > 0`,
and the integral over the line `ℝ - i κ` converges absolutely. If the fields `h x` have positive real parts, then
`Z ≠ 0`. There is no assumption that `Z` does not vanish identically. -/
theorem Zc_ne_zero {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (hoff : ∀ x y, x ≠ y → M x y ≤ 0)
    {g : ι → ℝ} (hg : ∀ x, 0 < g x) {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hs : Stable M g κ ε) {h : ι → ℂ}
    (hh : ∀ x, 0 < (h x).re) : Zc M g κ h ≠ 0 := by
  intro h0
  obtain ⟨w, hw⟩ := exists_ne_zero hε hs h
  apply hw
  -- positive and negative part of `w`
  have h1 := eq_zero_on_line hM hoff hg hκ hε hs hh h0 (v := fun x => max (w x) 0) (fun x => le_max_right _ _) Complex.I
  have h2 := eq_zero_on_line hM hoff hg hκ hε hs (h := fun x => h x + Complex.I * ((max (w x) 0 : ℝ) : ℂ)) (fun x => by
    rw [Complex.add_re, mul_comm, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]; exact hh x) h1
    (v := fun x => max (-w x) 0) (fun x => le_max_right _ _) (-Complex.I)
  rw [← h2]
  congr 1
  ext x
  have h3 : ((w x : ℝ) : ℂ) = ((max (w x) 0 : ℝ) : ℂ) - ((max (-w x) 0 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub]
    congr 1
    rcases le_total (w x) 0 with h4 | h4
    · rw [max_eq_right h4, max_eq_left (neg_nonneg.2 h4)]; ring
    · rw [max_eq_left h4, max_eq_right (neg_nonpos.2 h4)]; ring
  rw [h3]; ring

/-- **The sign of every single derivative**: `Re ∂ log Z/∂ h x ≥ 0` for every site `x`. -/
theorem re_Zc₁_div_nonneg {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (hoff : ∀ x y, x ≠ y → M x y ≤ 0)
    {g : ι → ℝ} (hg : ∀ x, 0 < g x) {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hs : Stable M g κ ε) {h : ι → ℂ}
    (hh : ∀ x, 0 < (h x).re) (x : ι) : 0 ≤ (Zc₁ M g κ h x / Zc M g κ h).re := by
  classical
  have h1 := re_mul_conj_nonneg hM hoff hg hκ hε hs hh x
  have h2 : Zc₁ M g κ h x / Zc M g κ h =
      (((Complex.normSq (Zc M g κ h))⁻¹ : ℝ) : ℂ) * (Zc₁ M g κ h x * conj (Zc M g κ h)) := by
    rw [div_eq_mul_inv, Complex.inv_def]; ring
  rw [h2, Complex.re_ofReal_mul]
  exact mul_nonneg (inv_nonneg.2 (Complex.normSq_nonneg _)) h1

end Main


/-! ### Independence of the line of integration -/

section Kappa

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Stable` persists for larger `κ`. -/
lemma Stable.mono {M : ι → ι → ℝ} {g : ι → ℝ} (hg : ∀ x, 0 < g x) {κ κ' ε : ℝ} (hs : Stable M g κ ε) (h : κ ≤ κ') :
    Stable M g κ' ε := fun χ => by
  refine (hs χ).trans ?_
  have h1 : 0 ≤ ∑ x, g x * χ x ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (hg x).le (sq_nonneg _)
  nlinarith

/-- The logarithmic derivative of the cubic weight with respect to `φ x`. -/
noncomputable def force (M : ι → ι → ℝ) (g : ι → ℝ) (h φ : ι → ℂ) (x : ι) : ℂ :=
  h x - ∑ y, (M x y : ℂ) * φ y - Complex.I * (3 * g x * φ x ^ 2)

lemma hasDerivAt_cubic_site {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (g : ι → ℝ) (h : ι → ℂ) (κ : ℝ) (χ : ι → ℝ)
    (x : ι) : HasDerivAt (fun t : ℝ => cubic M g h (shift κ (χ + t • Pi.single x (1 : ℝ))))
      (force M g h (shift κ χ) x * cubic M g h (shift κ χ)) 0 := by
  have h1 := hasDerivAt_gauss hM h κ χ x
  have h2 : HasDerivAt (fun t : ℝ => ∑ y, (g y : ℂ) * shift κ (χ + t • Pi.single x (1 : ℝ)) y ^ 3)
      (3 * g x * shift κ χ x ^ 2) 0 := by
    have h3 := HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => ((hasDerivAt_shift κ χ x y).pow 3).const_mul (g y : ℂ)
    refine h3.congr_deriv ?_
    simp only [shift_zero]
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hy; simp [hy]
    · simp
  have h3 := h1.mul ((h2.const_mul Complex.I).neg.cexp)
  refine h3.congr_deriv ?_
  simp only [Pi.neg_apply, shift_zero, cubic, force]
  ring

lemma hasDerivAt_cubic_kappa {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (g : ι → ℝ) (h : ι → ℂ) (κ : ℝ) (χ : ι → ℝ) :
    HasDerivAt (fun κ : ℝ => cubic M g h (shift κ χ))
      (∑ x, -Complex.I * (force M g h (shift κ χ) x * cubic M g h (shift κ χ))) κ := by
  have hs : ∀ x, HasDerivAt (fun κ : ℝ => shift κ χ x) (-Complex.I) κ := fun x => by
    unfold shift
    have h1 := (((hasDerivAt_id (κ : ℂ)).mul_const Complex.I).const_sub (χ x : ℂ)).comp_ofReal
    refine h1.congr_deriv ?_
    simp
  have h1 : HasDerivAt (fun κ : ℝ => quad M (shift κ χ)) (∑ x, -Complex.I * ∑ y, (M x y : ℂ) * shift κ χ y) κ := by
    unfold quad
    have h2 := (HasDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => ((hs x).mul (hs y)).const_mul (M x y : ℂ)).const_mul (1 / 2 : ℂ)
    refine h2.congr_deriv ?_
    have h3 : ∑ x, ∑ y, (M x y : ℂ) * (-Complex.I * shift κ χ y + shift κ χ x * -Complex.I) =
        ∑ x, ∑ y, (M x y : ℂ) * (-Complex.I * shift κ χ y) + ∑ x, ∑ y, (M x y : ℂ) * (-Complex.I * shift κ χ x) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have h4 : ∑ x, ∑ y, (M x y : ℂ) * (-Complex.I * shift κ χ x) = ∑ x, ∑ y, (M x y : ℂ) * (-Complex.I * shift κ χ y) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hM]
    rw [h3, h4, ← two_mul, ← mul_assoc]
    norm_num
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : HasDerivAt (fun κ : ℝ => ∑ x, h x * shift κ χ x) (∑ x, h x * -Complex.I) κ :=
    HasDerivAt.fun_sum fun x _ => (hs x).const_mul (h x)
  have h3 : HasDerivAt (fun κ : ℝ => ∑ x, (g x : ℂ) * shift κ χ x ^ 3) (∑ x, (g x : ℂ) * (3 * shift κ χ x ^ 2 * -Complex.I)) κ := by
    refine HasDerivAt.fun_sum fun x _ => ?_
    have h4 := ((hs x).pow 3).const_mul (g x : ℂ)
    refine h4.congr_deriv ?_
    norm_num
  have h4 := ((h1.neg.add h2).cexp).mul ((h3.const_mul Complex.I).neg.cexp)
  refine h4.congr_deriv ?_
  have h5 : ∑ x, -Complex.I * (force M g h (shift κ χ) x * cubic M g h (shift κ χ)) =
      (-(∑ x, -Complex.I * ∑ y, (M x y : ℂ) * shift κ χ y) + ∑ x, h x * -Complex.I -
        Complex.I * ∑ x, (g x : ℂ) * (3 * shift κ χ x ^ 2 * -Complex.I)) * cubic M g h (shift κ χ) := by
    rw [Finset.mul_sum (a := Complex.I), ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [force]; ring
  rw [h5, cubic, gauss]
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

lemma continuous_force (M : ι → ι → ℝ) (g : ι → ℝ) (h : ι → ℂ) (κ : ℝ) (x : ι) :
    Continuous fun χ : ι → ℝ => force M g h (shift κ χ) x := by
  unfold force
  have h1 : ∀ y, Continuous fun χ : ι → ℝ => shift κ χ y := fun y => (continuous_apply y).comp (continuous_shift κ)
  exact (continuous_const.sub (continuous_finsetSum _ fun y _ => continuous_const.mul (h1 y))).sub
    (continuous_const.mul (continuous_const.mul ((h1 x).pow 2)))

/-- The force times the weight has a Gaussian bound that is uniform for `κ` in a bounded interval. -/
lemma norm_force_cubic_le {M : ι → ι → ℝ} {g : ι → ℝ} (hg : ∀ x, 0 < g x) {κ₁ κ₂ ε : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hs : Stable M g κ₁ ε) (h : ι → ℂ) : ∃ C b : ℝ, ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ χ : ι → ℝ,
      ‖cubic M g h (shift κ χ)‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ) ∧
      ∀ x, ‖force M g h (shift κ χ) x * cubic M g h (shift κ χ)‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ) := by
  obtain ⟨b, hb0, hb⟩ := exists_bound h
  set C₀ : ℝ := Real.exp (κ₂ ^ 2 * |quadR M 1| + Fintype.card ι * (κ₂ * b) + κ₂ ^ 3 * ∑ x, g x) with hC₀
  set D : ℝ := b + ∑ x, ∑ y, |M x y| + ∑ x, 6 * g x with hD
  have hD0 : 0 ≤ D := by
    have h1 : 0 ≤ ∑ x, ∑ y, |M x y| := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _
    have h2 : 0 ≤ ∑ x, 6 * g x := Finset.sum_nonneg fun x _ => by have := (hg x).le; positivity
    positivity
  refine ⟨C₀ + D * Real.exp κ₂ * C₀, b + 1, fun κ hκ χ => ?_⟩
  have hκ0 : 0 ≤ κ := hκ₁.trans hκ.1
  have hκ2 : 0 ≤ κ₂ := hκ0.trans hκ.2
  have hG : 0 ≤ ∑ x, g x := Finset.sum_nonneg fun x _ => (hg x).le
  have hab := ab_nonneg χ
  -- the weight
  have h1 : ‖cubic M g h (shift κ χ)‖ ≤ C₀ * Real.exp (-(ε * sq χ) + b * ab χ) := by
    refine (norm_cubic_le (hs.mono hg hκ.1) hb χ).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    rw [abs_of_nonneg hκ0]
    have h2 : κ ^ 2 * quadR M 1 ≤ κ₂ ^ 2 * |quadR M 1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ0 hκ.2 2) (abs_nonneg _))
    have h3 : (Fintype.card ι : ℝ) * (κ * b) ≤ Fintype.card ι * (κ₂ * b) := by gcongr; exact hκ.2
    have h4 : κ ^ 3 * ∑ x, g x ≤ κ₂ ^ 3 * ∑ x, g x := by gcongr; exact hκ.2
    linarith
  have hexp : Real.exp (-(ε * sq χ) + b * ab χ) ≤ Real.exp (-(ε * sq χ) + (b + 1) * ab χ) :=
    Real.exp_le_exp.2 (by linarith)
  -- the force
  have hφ : ∀ y, ‖shift κ χ y‖ ≤ ab χ + κ₂ := fun y => by
    have h2 : |χ y| ≤ ab χ := Finset.single_le_sum (f := fun x => |χ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
    have h3 := norm_shift_le κ χ y
    rw [abs_of_nonneg hκ0] at h3
    linarith [hκ.2]
  have hC0 : 0 < C₀ := Real.exp_pos _
  refine ⟨h1.trans ?_, fun x => ?_⟩
  · refine (mul_le_mul_of_nonneg_left hexp hC0.le).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : 0 ≤ D * Real.exp κ₂ * C₀ := by positivity
    linarith
  · have hE : ab χ + κ₂ + 1 ≤ Real.exp (ab χ + κ₂) := Real.add_one_le_exp _
    have hE1 : 1 ≤ Real.exp (ab χ + κ₂) := Real.one_le_exp (by positivity)
    have hE2 : (ab χ + κ₂) ^ 2 ≤ 2 * Real.exp (ab χ + κ₂) := by
      have := pow_le_exp (t := ab χ + κ₂) (by positivity) 2
      simpa using this
    have hf : ‖force M g h (shift κ χ) x‖ ≤ D * Real.exp (ab χ + κ₂) := by
      rw [force]
      have h2 : ‖∑ y, (M x y : ℂ) * shift κ χ y‖ ≤ (∑ x, ∑ y, |M x y|) * Real.exp (ab χ + κ₂) := by
        have h3 : ‖∑ y, (M x y : ℂ) * shift κ χ y‖ ≤ (∑ y, |M x y|) * Real.exp (ab χ + κ₂) := by
          rw [Finset.sum_mul]
          refine norm_sum_le_of_le _ fun y _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
          linarith [hφ y]
        refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        exact Finset.single_le_sum (f := fun x => ∑ y, |M x y|)
          (fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _) (Finset.mem_univ x)
      have h4 : ‖Complex.I * (3 * g x * shift κ χ x ^ 2)‖ ≤ (∑ x, 6 * g x) * Real.exp (ab χ + κ₂) := by
        rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hg x)]
        have h5 : ‖shift κ χ x‖ ^ 2 ≤ 2 * Real.exp (ab χ + κ₂) :=
          (pow_le_pow_left₀ (norm_nonneg _) (hφ x) 2).trans hE2
        have h6 : 6 * g x ≤ ∑ x, 6 * g x := Finset.single_le_sum (f := fun x => 6 * g x)
          (fun x _ => by have := (hg x).le; positivity) (Finset.mem_univ x)
        have h7 : ‖(3 : ℂ)‖ = 3 := by norm_num
        rw [h7]
        have h8 := (hg x).le
        calc 3 * g x * ‖shift κ χ x‖ ^ 2 ≤ 3 * g x * (2 * Real.exp (ab χ + κ₂)) := by gcongr
          _ = 6 * g x * Real.exp (ab χ + κ₂) := by ring
          _ ≤ _ := by gcongr
      have h5 : ‖h x‖ ≤ b * Real.exp (ab χ + κ₂) := (hb x).trans (le_mul_of_one_le_right hb0 hE1)
      calc ‖h x - ∑ y, (M x y : ℂ) * shift κ χ y - Complex.I * (3 * g x * shift κ χ x ^ 2)‖
          ≤ ‖h x‖ + ‖∑ y, (M x y : ℂ) * shift κ χ y‖ + ‖Complex.I * (3 * g x * shift κ χ x ^ 2)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ D * Real.exp (ab χ + κ₂) := by rw [hD, add_mul, add_mul]; linarith
    rw [norm_mul]
    refine (mul_le_mul hf h1 (norm_nonneg _) (by positivity)).trans ?_
    have h2 : D * Real.exp (ab χ + κ₂) * (C₀ * Real.exp (-(ε * sq χ) + b * ab χ)) =
        D * Real.exp κ₂ * C₀ * Real.exp (-(ε * sq χ) + (b + 1) * ab χ) := by
      rw [show -(ε * sq χ) + (b + 1) * ab χ = (-(ε * sq χ) + b * ab χ) + ab χ by ring, Real.exp_add (_ + _) (ab χ),
        Real.exp_add (ab χ) κ₂]; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    linarith

/-- **Cauchy's theorem.** The partition function does not depend on the line of integration, as long as the integral
converges absolutely. (`κ₁ = 0` is allowed if `Q` is positive definite.) -/
theorem Zc_indep {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) {g : ι → ℝ} (hg : ∀ x, 0 < g x) {κ₁ κ₂ ε : ℝ}
    (hκ₁ : 0 ≤ κ₁) (h12 : κ₁ ≤ κ₂) (hε : 0 < ε) (hs : Stable M g κ₁ ε) (h : ι → ℂ) :
    Zc M g κ₁ h = Zc M g κ₂ h := by
  rcases h12.eq_or_lt with h12 | h12
  · rw [h12]
  obtain ⟨C, b, hC⟩ := norm_force_cubic_le (κ₂ := κ₂) hg hκ₁ hs h
  have hint := (integrable_dom (ι := ι) hε b).const_mul C
  -- the derivative with respect to `κ` vanishes
  have hd : ∀ κ ∈ Set.Ioo κ₁ κ₂, HasDerivAt (fun κ => Zc M g κ h) 0 κ := by
    intro κ hκ
    have hcont : ∀ x, Continuous fun χ : ι → ℝ => force M g h (shift κ χ) x * cubic M g h (shift κ χ) := fun x =>
      (continuous_force M g h κ x).mul (continuous_cubic M g h κ)
    have hintx : ∀ x, Integrable fun χ : ι → ℝ => force M g h (shift κ χ) x * cubic M g h (shift κ χ) := fun x =>
      hint.mono' (hcont x).aestronglyMeasurable (Eventually.of_forall fun χ => (hC κ (Set.Ioo_subset_Icc_self hκ) χ).2 x)
    have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := (volume : Measure (ι → ℝ)))
      (F := fun κ χ => cubic M g h (shift κ χ))
      (F' := fun κ χ => ∑ x, -Complex.I * (force M g h (shift κ χ) x * cubic M g h (shift κ χ)))
      (bound := fun χ => ∑ _x : ι, C * Real.exp (-(ε * sq χ) + b * ab χ))
      (Ioo_mem_nhds hκ.1 hκ.2) (Eventually.of_forall fun κ => (continuous_cubic M g h κ).aestronglyMeasurable)
      (integrable_cubic hε (hs.mono hg hκ.1.le) h)
      (continuous_finsetSum _ fun x _ => continuous_const.mul (hcont x)).aestronglyMeasurable
      (Eventually.of_forall fun χ κ' hκ' => norm_sum_le_of_le _ fun x _ => by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact (hC κ' (Set.Ioo_subset_Icc_self hκ') χ).2 x)
      (integrable_finsetSum _ fun x _ => hint)
      (Eventually.of_forall fun χ κ' _ => hasDerivAt_cubic_kappa hM g h κ' χ)).2
    refine h1.congr_deriv ?_
    rw [integral_finsetSum _ fun x _ => (hintx x).const_mul _]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [integral_const_mul, integral_lineDeriv_eq_zero x (integrable_cubic hε (hs.mono hg hκ.1.le) h) (hintx x)
      fun χ => hasDerivAt_cubic_site hM g h κ χ x, mul_zero]
  have hcont : ContinuousOn (fun κ => Zc M g κ h) (Set.Icc κ₁ κ₂) := by
    refine continuousOn_of_dominated (F := fun κ χ => cubic M g h (shift κ χ))
      (bound := fun χ => C * Real.exp (-(ε * sq χ) + b * ab χ))
      (fun κ _ => (continuous_cubic M g h κ).aestronglyMeasurable)
      (fun κ hκ => Eventually.of_forall fun χ => (hC κ hκ χ).1) hint
      (Eventually.of_forall fun χ => fun κ _ => (hasDerivAt_cubic_kappa hM g h κ χ).continuousAt.continuousWithinAt)
  -- mean value theorem for the real and the imaginary part
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (Zc M g κ₂ h) = L (Zc M g κ₁ h) := by
    intro L
    have hd' : ∀ κ ∈ Set.Ioo κ₁ κ₂, HasDerivAt (fun κ => L (Zc M g κ h)) 0 κ := fun κ hκ => by
      have := L.hasFDerivAt.comp_hasDerivAt κ (hd κ hκ)
      rwa [map_zero] at this
    obtain ⟨c, hc, h1⟩ := exists_deriv_eq_slope (fun κ => L (Zc M g κ h)) h12 (L.continuous.comp_continuousOn hcont)
      fun κ hκ => (hd' κ hκ).differentiableAt.differentiableWithinAt
    rw [(hd' c hc).deriv, eq_comm, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · linarith
    · exact absurd h1 (sub_pos.2 h12).ne'
  exact Complex.ext (key Complex.reCLM).symm (key Complex.imCLM).symm

end Kappa


/-! ### The theorem in the printed form -/

section Paper

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Eq. (2.1): `Q(φ) = ∑ A x (φ x)² - ∑_{x<y} J x y φ x φ y`, for complex spins. -/
noncomputable def Q (A : ι → ℝ) (J : ι → ι → ℝ) (φ : ι → ℂ) : ℂ :=
  ∑ x, (A x : ℂ) * φ x ^ 2 - ∑ x, ∑ y, if x < y then (J x y : ℂ) * φ x * φ y else 0

/-- The quadratic form for real spins. -/
noncomputable def QR (A : ι → ℝ) (J : ι → ι → ℝ) (χ : ι → ℝ) : ℝ :=
  ∑ x, A x * χ x ^ 2 - ∑ x, ∑ y, if x < y then J x y * χ x * χ y else 0

/-- Eq. (2.2) without the quartic term: the partition function with a cubic potential,
`Z(λ) = ∫ ∏ dφ x exp {-Q(φ) - i g ∑ x [(φ x)³ + (r x + λ x) φ x]}`, `φ x = χ x - i κ`, `χ x ∈ ℝ`. -/
noncomputable def Z (A : ι → ℝ) (J : ι → ι → ℝ) (g : ℝ) (r : ι → ℝ) (κ : ℝ) (lam : ι → ℂ) : ℂ :=
  ∫ χ : ι → ℝ, Complex.exp (-Q A J (fun x => (χ x : ℂ) - κ * Complex.I) - Complex.I * g *
    ∑ x, (((χ x : ℂ) - κ * Complex.I) ^ 3 + (r x + lam x) * ((χ x : ℂ) - κ * Complex.I)))

/-- The symmetric matrix of the form `Q = ½ φ·Mφ`. -/
def mat (A : ι → ℝ) (J : ι → ι → ℝ) (x y : ι) : ℝ :=
  (if x = y then 2 * A x else 0) - (if x < y then J x y else 0) - (if y < x then J y x else 0)

lemma mat_symm (A : ι → ℝ) (J : ι → ι → ℝ) (x y : ι) : mat A J x y = mat A J y x := by
  rw [mat, mat]
  by_cases h : x = y
  · rw [h]
  · have h' : ¬ y = x := fun h1 => h h1.symm
    simp only [h, h', ite_false]; ring

lemma mat_nonpos {A : ι → ℝ} {J : ι → ι → ℝ} (hJ : ∀ x y, x < y → 0 ≤ J x y) (x y : ι) (h : x ≠ y) :
    mat A J x y ≤ 0 := by
  rw [mat]
  simp only [h, ite_false]
  have h1 : 0 ≤ if x < y then J x y else 0 := by split_ifs with h2; exacts [hJ _ _ h2, le_rfl]
  have h2 : 0 ≤ if y < x then J y x else 0 := by split_ifs with h2; exacts [hJ _ _ h2, le_rfl]
  linarith

lemma quad_mat (A : ι → ℝ) (J : ι → ι → ℝ) (φ : ι → ℂ) : quad (mat A J) φ = Q A J φ := by
  have h1 : ∀ x y, (mat A J x y : ℂ) * (φ x * φ y) = (if x = y then 2 * ((A x : ℂ) * φ x ^ 2) else 0) -
      (if x < y then (J x y : ℂ) * φ x * φ y else 0) - (if y < x then (J y x : ℂ) * φ y * φ x else 0) := fun x y => by
    rw [mat]
    by_cases h : x = y
    · subst h; simp; ring
    · rcases lt_or_gt_of_ne h with h2 | h2
      · simp only [h, h2, h2.not_gt, ite_true, ite_false]; push_cast; ring
      · simp only [h, h2, h2.not_gt, ite_true, ite_false]; push_cast; ring
  rw [quad, Q]
  simp_rw [h1, Finset.sum_sub_distrib]
  have h2 : ∑ x, ∑ y, (if y < x then (J y x : ℂ) * φ y * φ x else 0) =
      ∑ x, ∑ y, (if x < y then (J x y : ℂ) * φ x * φ y else 0) := Finset.sum_comm
  have h3 : ∑ x, ∑ y, (if x = y then 2 * ((A x : ℂ) * φ x ^ 2) else 0) = 2 * ∑ x, (A x : ℂ) * φ x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp
  rw [h2, h3]; ring

lemma quadR_mat (A : ι → ℝ) (J : ι → ι → ℝ) (χ : ι → ℝ) : quadR (mat A J) χ = QR A J χ := by
  have h1 := quad_mat A J fun x => (χ x : ℂ)
  have h2 : quad (mat A J) (fun x => (χ x : ℂ)) = ((quadR (mat A J) χ : ℝ) : ℂ) := by
    rw [quad, quadR]; push_cast; rfl
  have h3 : Q A J (fun x => (χ x : ℂ)) = ((QR A J χ : ℝ) : ℂ) := by
    rw [Q, QR]; push_cast
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> push_cast <;> rfl
  rw [h2, h3] at h1
  exact_mod_cast h1

/-- The fields `h x = -i g (r x + λ x)`. -/
noncomputable def field (g : ℝ) (r : ι → ℝ) (lam : ι → ℂ) (x : ι) : ℂ := -(Complex.I * g * (r x + lam x))

lemma Z_eq (A : ι → ℝ) (J : ι → ι → ℝ) (g : ℝ) (r : ι → ℝ) (κ : ℝ) (lam : ι → ℂ) :
    Z A J g r κ lam = Zc (mat A J) (fun _ => g) κ (field g r lam) := by
  rw [Z, Zc]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  change Complex.exp (-Q A J (shift κ χ) - Complex.I * g * ∑ x, (shift κ χ x ^ 3 + (r x + lam x) * shift κ χ x)) =
    cubic (mat A J) (fun _ => g) (field g r lam) (shift κ χ)
  rw [cubic, gauss, ← Complex.exp_add, quad_mat]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ x, field g r lam x * shift κ χ x = -(Complex.I * g * ∑ x, (r x + lam x) * shift κ χ x) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [field]; ring
  rw [h1]; ring

/-- The real part of the field is `g Im λ x`. -/
lemma field_re (g : ℝ) (r : ι → ℝ) (lam : ι → ℂ) (x : ι) : (field g r lam x).re = g * (lam x).im := by
  rw [field, Complex.neg_re, mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul]
  simp

/-- The condition of convergence in the two cases of the text: `κ > 0` and `Q` positive semidefinite, or `κ ≥ 0` and `Q`
positive definite. -/
def Admissible (A : ι → ℝ) (J : ι → ι → ℝ) (κ : ℝ) : Prop :=
  (0 < κ ∧ ∀ χ : ι → ℝ, 0 ≤ QR A J χ) ∨ (0 ≤ κ ∧ ∃ ε > 0, ∀ χ : ι → ℝ, ε * ∑ x, χ x ^ 2 ≤ QR A J χ)

lemma Admissible.nonneg {A : ι → ℝ} {J : ι → ι → ℝ} {κ : ℝ} (h : Admissible A J κ) : 0 ≤ κ :=
  h.elim (fun h => h.1.le) fun h => h.1

lemma Admissible.stable {A : ι → ℝ} {J : ι → ι → ℝ} {κ : ℝ} (h : Admissible A J κ) {g : ℝ} (hg : 0 < g) :
    ∃ ε > 0, Stable (mat A J) (fun _ => g) κ ε := by
  rcases h with ⟨hκ, hQ⟩ | ⟨hκ, ε, hε, hQ⟩
  · refine ⟨3 * κ * g, by positivity, fun χ => ?_⟩
    rw [quadR_mat, sq, ← Finset.mul_sum]
    nlinarith [hQ χ]
  · refine ⟨ε, hε, fun χ => ?_⟩
    rw [quadR_mat, sq]
    have h1 : 0 ≤ 3 * κ * ∑ x, g * χ x ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by positivity)
    linarith [hQ χ]

/-- **The derivative with respect to one field** is `-i g` times the integral with the additional factor `φ x`. -/
lemma hasDerivAt_Z {A : ι → ℝ} {J : ι → ι → ℝ} {g : ℝ} (hg : 0 < g) (r : ι → ℝ) {κ : ℝ} (h : Admissible A J κ)
    (lam : ι → ℂ) (x : ι) (t : ℂ) : HasDerivAt (fun t => Z A J g r κ (Function.update lam x t))
      (-(Complex.I * g) * Zc₁ (mat A J) (fun _ => g) κ (field g r (Function.update lam x t)) x) t := by
  obtain ⟨ε, hε, hs⟩ := h.stable hg
  have h1 := hasDerivAt_Zc hε hs (field g r (Function.update lam x t)) (fun y => if y = x then -(Complex.I * g) else 0) 0
  have h2 : ∀ s : ℂ, (fun y => field g r (Function.update lam x t) y + s * (if y = x then -(Complex.I * g) else 0)) =
      field g r (Function.update lam x (t + s)) := fun s => by
    ext y
    by_cases hy : y = x
    · subst hy; simp [field]; ring
    · simp [field, hy]
  simp only [h2, add_zero] at h1
  have h3 : HasDerivAt (fun t' : ℂ => t' - t) 1 t := (hasDerivAt_id t).sub_const t
  have h4 := HasDerivAt.comp_of_eq t h1 h3 (sub_self t).symm
  refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun t' => ?_)).congr_deriv ?_
  · simp only [Function.comp_apply]; rw [Z_eq, add_sub_cancel]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · simp

/-- **Theorem 1 (a) for the cubic theory** (`theorem_one` in `LeeYangWeights` contains the quartic term). `J x y ≥ 0`, `Q` is positive semidefinite, `g > 0`, `r x` is real, and `φ x` runs over `ℝ - i κ` with
`κ > 0` (or `κ ≥ 0` if `Q` is positive definite). If `Im λ x > 0` for all `x`, then `Z(λ) ≠ 0`, and
`Im ∂ log Z/∂ λ x ≤ 0` for every single site `x`. No further hypothesis is used. -/
theorem lee_yang_cubic {A : ι → ℝ} {J : ι → ι → ℝ} (hJ : ∀ x y, x < y → 0 ≤ J x y) {g : ℝ} (hg : 0 < g)
    (r : ι → ℝ) {κ : ℝ} (h : Admissible A J κ) {lam : ι → ℂ} (hlam : ∀ x, 0 < (lam x).im) :
    Z A J g r κ lam ≠ 0 ∧
      ∀ x, (deriv (fun t => Z A J g r κ (Function.update lam x t)) (lam x) / Z A J g r κ lam).im ≤ 0 := by
  obtain ⟨ε, hε, hs⟩ := h.stable hg
  have hh : ∀ x, 0 < (field g r lam x).re := fun x => by rw [field_re]; exact mul_pos hg (hlam x)
  have hM := mat_symm A J
  have hoff := mat_nonpos (A := A) hJ
  refine ⟨by rw [Z_eq]; exact Zc_ne_zero hM hoff (fun _ => hg) h.nonneg hε hs hh, fun x => ?_⟩
  rw [(hasDerivAt_Z hg r h lam x (lam x)).deriv, Function.update_eq_self, Z_eq, mul_div_assoc]
  have h1 := re_Zc₁_div_nonneg hM hoff (fun _ => hg) h.nonneg hε hs hh x
  rw [neg_mul, Complex.neg_im, mul_assoc, Complex.I_mul_im, Complex.re_ofReal_mul]
  have := mul_nonneg hg.le h1
  linarith

/-- `Z` is real for real fields: `Z(conj λ) = conj Z(λ)`. -/
theorem Z_conj (A : ι → ℝ) (J : ι → ι → ℝ) (g : ℝ) (r : ι → ℝ) (κ : ℝ) (lam : ι → ℂ) :
    Z A J g r κ (fun x => conj (lam x)) = conj (Z A J g r κ lam) := by
  rw [Z_eq, Z_eq, ← Zc_symm]
  congr 1
  ext x
  rw [field, field, map_neg, map_mul, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  ring

/-- **Theorem 1 (b) for the cubic theory.** If all `λ x` have the same value, the zeros of `Z` in this variable are real. -/
theorem zeros_real {A : ι → ℝ} {J : ι → ι → ℝ} (hJ : ∀ x y, x < y → 0 ≤ J x y) {g : ℝ} (hg : 0 < g)
    (r : ι → ℝ) {κ : ℝ} (h : Admissible A J κ) {z : ℂ} (hz : Z A J g r κ (fun _ => z) = 0) : z.im = 0 := by
  by_contra h1
  rcases lt_or_gt_of_ne h1 with h2 | h2
  · have h3 := (lee_yang_cubic hJ hg r h (lam := fun _ => conj z) fun _ => by rw [Complex.conj_im]; linarith).1
    rw [Z_conj A J g r κ fun _ => z, hz, map_zero] at h3
    exact h3 rfl
  · exact (lee_yang_cubic hJ hg r h (lam := fun _ => z) fun _ => h2).1 hz

/-- **Cauchy's theorem**: `Z` does not depend on `κ`. -/
theorem Z_indep {A : ι → ℝ} {J : ι → ι → ℝ} {g : ℝ} (hg : 0 < g) (r : ι → ℝ) {κ₁ κ₂ : ℝ} (h1 : Admissible A J κ₁)
    (h2 : Admissible A J κ₂) (lam : ι → ℂ) : Z A J g r κ₁ lam = Z A J g r κ₂ lam := by
  obtain ⟨ε₁, hε₁, hs₁⟩ := h1.stable hg
  obtain ⟨ε₂, hε₂, hs₂⟩ := h2.stable hg
  rw [Z_eq, Z_eq]
  rcases le_total κ₁ κ₂ with h12 | h12
  · exact Zc_indep (mat_symm A J) (fun _ => hg) h1.nonneg h12 hε₁ hs₁ _
  · exact (Zc_indep (mat_symm A J) (fun _ => hg) h2.nonneg h12 hε₂ hs₂ _).symm

end Paper

end LeeYangCubic
