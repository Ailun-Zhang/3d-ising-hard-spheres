import CriticalDroplets.TorusField
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.PSeries
import Mathlib.Order.Interval.Finset.Box
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Eq. (4.13): the cubic term on the lattice against the cubic term in the continuum

Definitions: `TorusField.lean`. The paper, Section 4.2, Step 2, writes the field on the lattice and the field in the continuum as Fourier series with the same Gaussian coefficients for the momenta inside the
Brillouin zone and independent ones for all others. This file contains the tools and the variance of the difference of the two cubic terms. The number `N` of lattice points per direction is arbitrary, even or odd.

* `StdNormal.integral_herm_mul_herm`, `StdNormal.integral_sq_sum_herm`: Wick's theorem for the third Hermite polynomials of linear functions of independent normal variables;
* `young`: **the inequality of Young on the group `(ℤ/N)²`**: a convolution of three functions, taken at momentum zero, is at most the product of their norms in `ℓ^(3/2)`; `triple_sub_cut_le`: for sequences that are at most
  `K/(|p|² + 1)` large momenta contribute little, uniformly in `N`. Momenta are added modulo `N`, so that the umklapp processes are included;
* `quad_pcubic`: a lattice with more than `3 M` points per direction is exact for the momenta `|k₁|, |k₂| ≤ M`; `cubicT_spec`: the cubic term in the continuum exists as a limit in `L²`;
* `zvar`, `lfieldC`, `lcubicC`: the coupled fields; `isGaussianCov_lfieldC`: the coupled lattice field has the law of the lattice field; `integral_lfieldC_mul_field`: `C_a0` is the covariance between the two fields;
* `variance_identity`: **Eq. (4.13)**, `E (a² ∑:φ_a³: - ∫:φ_0³:)² = 6 L² [a² ∑ C_aa³ - 2 ∫ C_a0³ + ∫ C_00³]`, exact, with a cutoff in the continuum field; `variance_identity_limit`: the cutoff removed;
* `sum_covAA_cube`, `integral_covw_cube`: each of the three terms is a convolution of three sequences, taken at momentum zero;
* `tendsto_variance`: **the variance (4.13) tends to zero**, by `young` for large momenta and because the three terms have the same limit for the others;
* `triple_eq_add`, `umklapp_le`: the first term is a direct part plus an umklapp part, and **the umklapp part is at most `K_L a²`** for the lattice Laplacian.
-/

set_option linter.style.longLine false

/-! ### Gaussian algebra: the third Hermite polynomial of linear functions of independent normal variables -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace TorusField

/-! #### Moments of the normal law -/

section Moments

lemma hasDerivAt_exp_sq (v t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) (v * t * Real.exp (v * t ^ 2 / 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => v * t ^ 2 / 2) (v * t) t := by
    have h2 := (((hasDerivAt_id t).pow 2).const_mul v).div_const 2
    refine h2.congr_deriv ?_
    simp; ring
  have h2 := h1.exp
  rwa [mul_comm] at h2

/-- The derivative of a polynomial times the Gaussian function. -/
lemma deriv_poly_exp (v : ℝ) {p p' : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t => p t * Real.exp (v * t ^ 2 / 2)) = fun t => (p' t + v * t * p t) * Real.exp (v * t ^ 2 / 2) := by
  ext t
  have h : HasDerivAt (fun t => p t * Real.exp (v * t ^ 2 / 2)) (p' t * Real.exp (v * t ^ 2 / 2) + p t * (v * t * Real.exp (v * t ^ 2 / 2))) t :=
    (hp t).mul (hasDerivAt_exp_sq v t)
  rw [h.deriv]; ring

lemma mgf_gauss (v : ℝ≥0) : mgf (fun x : ℝ => x) (gaussianReal 0 v) = fun t => Real.exp (v * t ^ 2 / 2) := by
  rw [mgf_fun_id_gaussianReal]; ext t; simp

lemma moment_eq (v : ℝ≥0) (n : ℕ) : ∫ x, x ^ n ∂gaussianReal 0 v = iteratedDeriv n (fun t => Real.exp (v * t ^ 2 / 2)) 0 := by
  rw [← mgf_gauss, iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (by simp)]
  rfl

lemma iter_two (v : ℝ) : iteratedDeriv 2 (fun t => Real.exp (v * t ^ 2 / 2)) =
    fun t => (v + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun t => Real.exp (v * t ^ 2 / 2)) = fun t => (v * t) * Real.exp (v * t ^ 2 / 2) := by
    ext t; exact (hasDerivAt_exp_sq v t).deriv
  rw [h1, deriv_poly_exp v (p' := fun _ => v) fun t => by simpa using (hasDerivAt_id t).const_mul v]
  ext t; ring

lemma iter_four (v : ℝ) : iteratedDeriv 4 (fun t => Real.exp (v * t ^ 2 / 2)) =
    fun t => (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * Real.exp (v * t ^ 2 / 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iter_two]
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => v + v ^ 2 * t ^ 2) (2 * v ^ 2 * t) t := fun t => by
    refine (((hasDerivAt_pow 2 t).const_mul (v ^ 2)).const_add v).congr_deriv ?_
    simp; ring
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * v ^ 2 * t + v * t * (v + v ^ 2 * t ^ 2)) (3 * v ^ 2 + 3 * v ^ 3 * t ^ 2) t := fun t => by
    have h3 := ((hasDerivAt_id t).const_mul (2 * v ^ 2)).add (((hasDerivAt_id t).const_mul v).mul (h1 t))
    refine h3.congr_deriv ?_
    simp; ring
  rw [deriv_poly_exp v h1, deriv_poly_exp v h2]
  ext t; ring

lemma iter_six (v : ℝ) : iteratedDeriv 6 (fun t => Real.exp (v * t ^ 2 / 2)) =
    fun t => (15 * v ^ 3 + 45 * v ^ 4 * t ^ 2 + 15 * v ^ 5 * t ^ 4 + v ^ 6 * t ^ 6) * Real.exp (v * t ^ 2 / 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iter_four]
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) (12 * v ^ 3 * t + 4 * v ^ 4 * t ^ 3) t := fun t => by
    refine ((((hasDerivAt_pow 2 t).const_mul (6 * v ^ 3)).const_add (3 * v ^ 2)).add ((hasDerivAt_pow 4 t).const_mul (v ^ 4))).congr_deriv ?_
    simp; ring
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 12 * v ^ 3 * t + 4 * v ^ 4 * t ^ 3 + v * t * (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4))
      (15 * v ^ 3 + 30 * v ^ 4 * t ^ 2 + 5 * v ^ 5 * t ^ 4) t := fun t => by
    have h3 := (((hasDerivAt_id t).const_mul (12 * v ^ 3)).add ((hasDerivAt_pow 3 t).const_mul (4 * v ^ 4))).add
      (((hasDerivAt_id t).const_mul v).mul (h1 t))
    refine h3.congr_deriv ?_
    simp; ring
  rw [deriv_poly_exp v h1, deriv_poly_exp v h2]
  ext t; ring

lemma moment_two (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by rw [moment_eq, iter_two]; simp
lemma moment_four (v : ℝ≥0) : ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by rw [moment_eq, iter_four]; simp
lemma moment_six (v : ℝ≥0) : ∫ x, x ^ 6 ∂gaussianReal 0 v = 15 * (v : ℝ) ^ 3 := by rw [moment_eq, iter_six]; simp

lemma integrable_pow_gauss (v : ℝ≥0) (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) n

end Moments

/-! #### Linear functions of independent standard normal variables -/

section Linear

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : Type*}

/-- The variables `η k` are independent and standard normal. -/
structure StdNormal (η : κ → Ω → ℝ) (P : Measure Ω) : Prop where
  indep : iIndepFun η P
  meas : ∀ k, Measurable (η k)
  law : ∀ k, P.map (η k) = gaussianReal 0 1

lemma StdNormal.prob {η : κ → Ω → ℝ} (h : StdNormal η P) : IsProbabilityMeasure P := h.indep.isProbabilityMeasure

/-- A linear function of the variables. -/
def lin (η : κ → Ω → ℝ) (T : Finset κ) (a : κ → ℝ) (ω : Ω) : ℝ := ∑ k ∈ T, a k * η k ω

variable {η : κ → Ω → ℝ} {T : Finset κ}

lemma StdNormal.measurable_lin (h : StdNormal η P) (T : Finset κ) (a : κ → ℝ) : Measurable (lin η T a) :=
  Finset.measurable_sum _ fun k _ => (h.meas k).const_mul (a k)

lemma lin_add_mul (T : Finset κ) (a b : κ → ℝ) (t : ℝ) (ω : Ω) : lin η T (fun k => a k + t * b k) ω = lin η T a ω + t * lin η T b ω := by
  rw [lin, lin, lin, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The scalar product `∑ a k b k`, the covariance of two linear functions. -/
def dotp (T : Finset κ) (a b : κ → ℝ) : ℝ := ∑ k ∈ T, a k * b k

lemma dotp_self_nonneg (T : Finset κ) (a : κ → ℝ) : 0 ≤ dotp T a a := Finset.sum_nonneg fun k _ => mul_self_nonneg (a k)

lemma dotp_add_mul (T : Finset κ) (a b : κ → ℝ) (t : ℝ) : dotp T (fun k => a k + t * b k) (fun k => a k + t * b k) =
    dotp T a a + 2 * t * dotp T a b + t ^ 2 * dotp T b b := by
  simp only [dotp, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma dotp_comm (T : Finset κ) (a b : κ → ℝ) : dotp T a b = dotp T b a := Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The variance `∑ (a k)²` as a nonnegative number. -/
noncomputable def varN (T : Finset κ) (a : κ → ℝ) : ℝ≥0 := (dotp T a a).toNNReal

lemma coe_varN (T : Finset κ) (a : κ → ℝ) : (varN T a : ℝ) = dotp T a a := Real.coe_toNNReal _ (dotp_self_nonneg T a)

/-- The law of a linear function is normal, with the variance `∑ (a k)²`. -/
lemma StdNormal.map_lin (h : StdNormal η P) (T : Finset κ) (a : κ → ℝ) :
    P.map (lin η T a) = gaussianReal 0 (varN T a) := by
  have := h.prob
  have hi : iIndepFun (fun k ω => a k * η k ω) P := h.indep.comp (fun k x => a k * x) fun k => measurable_const_mul (a k)
  have hm : ∀ k, Measurable fun ω => a k * η k ω := fun k => (h.meas k).const_mul (a k)
  refine Measure.ext_of_charFun ?_
  have h1 : charFun (P.map (lin η T a)) = ∏ k ∈ T, charFun (P.map fun ω => a k * η k ω) :=
    iIndepFun.charFun_map_fun_finsetSum_eq_prod (X := fun k ω => a k * η k ω) (fun k _ => (hm k).aemeasurable) (hi.restrict _)
  rw [h1]
  ext t
  have h2 : ∀ k, charFun (P.map fun ω => a k * η k ω) t = Complex.exp (-(((a k * a k : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := fun k => by
    have h3 : P.map (fun ω => a k * η k ω) = (P.map (η k)).map (fun x => a k * x) := by
      rw [Measure.map_map (measurable_const_mul _) (h.meas k)]; rfl
    rw [h3, h.law, gaussianReal_map_const_mul, charFun_gaussianReal]
    congr 1
    simp [sq]
  rw [Finset.prod_apply, Finset.prod_congr rfl fun k _ => h2 k, ← Complex.exp_sum, charFun_gaussianReal]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have h4 : (((varN T a : ℝ≥0) : ℝ) : ℂ) = ((∑ k ∈ T, a k * a k : ℝ) : ℂ) := by rw [coe_varN, dotp]
  rw [h4]
  simp

/-- Moments of a linear function. -/
lemma StdNormal.integral_lin_pow (h : StdNormal η P) (T : Finset κ) (a : κ → ℝ) (n : ℕ) :
    ∫ ω, lin η T a ω ^ n ∂P = ∫ x, x ^ n ∂gaussianReal 0 (varN T a) := by
  rw [← h.map_lin T a, integral_map (h.measurable_lin T a).aemeasurable (by fun_prop)]

lemma StdNormal.integrable_lin_pow (h : StdNormal η P) (T : Finset κ) (a : κ → ℝ) (n : ℕ) : Integrable (fun ω => lin η T a ω ^ n) P := by
  have h1 := integrable_pow_gauss (varN T a) n
  rw [← h.map_lin T a] at h1
  exact h1.comp_measurable (h.measurable_lin T a)

lemma StdNormal.memLp_lin_pow (h : StdNormal η P) (T : Finset κ) (a : κ → ℝ) (n : ℕ) : MemLp (fun ω => lin η T a ω ^ n) 2 P := by
  refine (memLp_two_iff_integrable_sq ((h.measurable_lin T a).pow_const n).aestronglyMeasurable).2 ?_
  refine (h.integrable_lin_pow T a (n * 2)).congr (Eventually.of_forall fun ω => ?_)
  simp only [pow_mul]

lemma StdNormal.integrable_mono (h : StdNormal η P) (T : Finset κ) (a b : κ → ℝ) (m n : ℕ) :
    Integrable (fun ω => lin η T a ω ^ m * lin η T b ω ^ n) P :=
  (h.memLp_lin_pow T a m).integrable_mul (h.memLp_lin_pow T b n)

/-- Moments of `X + t Y`, expanded in `t`. -/
lemma StdNormal.expand (h : StdNormal η P) (T : Finset κ) (a b : κ → ℝ) (t : ℝ) (n : ℕ) :
    ∫ ω, (lin η T a ω + t * lin η T b ω) ^ n ∂P =
      ∑ j ∈ Finset.range (n + 1), (n.choose j * t ^ (n - j)) * ∫ ω, lin η T a ω ^ j * lin η T b ω ^ (n - j) ∂P := by
  have h1 : ∀ ω, (lin η T a ω + t * lin η T b ω) ^ n =
      ∑ j ∈ Finset.range (n + 1), (n.choose j * t ^ (n - j)) * (lin η T a ω ^ j * lin η T b ω ^ (n - j)) := fun ω => by
    rw [add_pow]; exact Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun j _ => (h.integrable_mono T a b j (n - j)).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- `E X Y = B`. -/
lemma StdNormal.integral_mul (h : StdNormal η P) (T : Finset κ) (a b : κ → ℝ) :
    ∫ ω, lin η T a ω * lin η T b ω ∂P = dotp T a b := by
  have key : ∀ t : ℝ, ∫ ω, (lin η T a ω + t * lin η T b ω) ^ 2 ∂P = dotp T a a + 2 * t * dotp T a b + t ^ 2 * dotp T b b := fun t => by
    have h1 := h.integral_lin_pow T (fun k => a k + t * b k) 2
    rw [moment_two, coe_varN, dotp_add_mul] at h1
    simpa only [lin_add_mul] using h1
  have e1 := key 1
  have e2 := key (-1)
  rw [h.expand] at e1 e2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, pow_zero, pow_one, one_mul, mul_one] at e1 e2
  norm_num at e1 e2
  linarith

/-- `E X³ Y = 3 A B`. -/
lemma StdNormal.integral_cube_mul (h : StdNormal η P) (T : Finset κ) (a b : κ → ℝ) :
    ∫ ω, lin η T a ω ^ 3 * lin η T b ω ∂P = 3 * dotp T a a * dotp T a b := by
  have key : ∀ t : ℝ, ∫ ω, (lin η T a ω + t * lin η T b ω) ^ 4 ∂P =
      3 * (dotp T a a + 2 * t * dotp T a b + t ^ 2 * dotp T b b) ^ 2 := fun t => by
    have h1 := h.integral_lin_pow T (fun k => a k + t * b k) 4
    rw [moment_four, coe_varN, dotp_add_mul] at h1
    simpa only [lin_add_mul] using h1
  have e1 := key 1
  have e2 := key (-1)
  have e3 := key 2
  have e4 := key (-2)
  rw [h.expand] at e1 e2 e3 e4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, pow_zero, pow_one, one_mul, mul_one] at e1 e2 e3 e4
  norm_num at e1 e2 e3 e4
  ring_nf at e1 e2 e3 e4 ⊢
  linarith

/-- `E X³ Y³ = 9 A B D + 6 B³`. -/
lemma StdNormal.integral_cube_mul_cube (h : StdNormal η P) (T : Finset κ) (a b : κ → ℝ) :
    ∫ ω, lin η T a ω ^ 3 * lin η T b ω ^ 3 ∂P = 9 * dotp T a a * dotp T a b * dotp T b b + 6 * dotp T a b ^ 3 := by
  have key : ∀ t : ℝ, ∫ ω, (lin η T a ω + t * lin η T b ω) ^ 6 ∂P =
      15 * (dotp T a a + 2 * t * dotp T a b + t ^ 2 * dotp T b b) ^ 3 := fun t => by
    have h1 := h.integral_lin_pow T (fun k => a k + t * b k) 6
    rw [moment_six, coe_varN, dotp_add_mul] at h1
    simpa only [lin_add_mul] using h1
  have e1 := key 1
  have e2 := key (-1)
  have e3 := key 2
  have e4 := key (-2)
  have e5 := key 3
  have e6 := key (-3)
  rw [h.expand] at e1 e2 e3 e4 e5 e6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, pow_zero, pow_one, one_mul, mul_one] at e1 e2 e3 e4 e5 e6
  norm_num at e1 e2 e3 e4 e5 e6
  ring_nf at e1 e2 e3 e4 e5 e6 ⊢
  linarith

/-- The third Hermite polynomial `:X³: = X³ - 3 (E X²) X` of a linear function. -/
def herm (η : κ → Ω → ℝ) (T : Finset κ) (a : κ → ℝ) (ω : Ω) : ℝ := lin η T a ω ^ 3 - 3 * dotp T a a * lin η T a ω

lemma StdNormal.memLp_herm (h : StdNormal η P) (T : Finset κ) (a : κ → ℝ) : MemLp (herm η T a) 2 P := by
  have h1 := h.memLp_lin_pow T a 1
  simp only [pow_one] at h1
  exact (h.memLp_lin_pow T a 3).sub (h1.const_mul (3 * dotp T a a))

/-- **`E :X³: :Y³: = 6 (E X Y)³`.** -/
theorem StdNormal.integral_herm_mul_herm (h : StdNormal η P) (T : Finset κ) (a b : κ → ℝ) :
    ∫ ω, herm η T a ω * herm η T b ω ∂P = 6 * dotp T a b ^ 3 := by
  set X := lin η T a with hX
  set Y := lin η T b with hY
  have i1 : Integrable (fun ω => X ω ^ 3 * Y ω ^ 3) P := h.integrable_mono T a b 3 3
  have i2 : Integrable (fun ω => 3 * dotp T b b * (X ω ^ 3 * Y ω)) P := by
    simpa only [pow_one] using (h.integrable_mono T a b 3 1).const_mul (3 * dotp T b b)
  have i3 : Integrable (fun ω => 3 * dotp T a a * (Y ω ^ 3 * X ω)) P := by
    simpa only [pow_one] using (h.integrable_mono T b a 3 1).const_mul (3 * dotp T a a)
  have i4 : Integrable (fun ω => 9 * dotp T a a * dotp T b b * (X ω * Y ω)) P := by
    simpa only [pow_one] using (h.integrable_mono T a b 1 1).const_mul (9 * dotp T a a * dotp T b b)
  have j1 : Integrable (fun ω => X ω ^ 3 * Y ω ^ 3 - 3 * dotp T b b * (X ω ^ 3 * Y ω)) P := i1.sub i2
  have j2 : Integrable (fun ω => X ω ^ 3 * Y ω ^ 3 - 3 * dotp T b b * (X ω ^ 3 * Y ω) - 3 * dotp T a a * (Y ω ^ 3 * X ω)) P := j1.sub i3
  have h1 : ∀ ω, herm η T a ω * herm η T b ω = X ω ^ 3 * Y ω ^ 3 - 3 * dotp T b b * (X ω ^ 3 * Y ω) - 3 * dotp T a a * (Y ω ^ 3 * X ω) +
      9 * dotp T a a * dotp T b b * (X ω * Y ω) := fun ω => by rw [herm, herm, ← hX, ← hY]; ring
  simp_rw [h1]
  rw [integral_add j2 i4, integral_sub j1 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    h.integral_cube_mul_cube, h.integral_cube_mul, h.integral_cube_mul, h.integral_mul, dotp_comm T b a]
  ring

/-- **The second moment of a difference of two sums of third Hermite polynomials.** -/
theorem StdNormal.integral_sq_sum_herm {ι : Type*} (h : StdNormal η P) (T : Finset κ) (X : Finset ι) (a b : ι → κ → ℝ) :
    ∫ ω, (∑ x ∈ X, herm η T (a x) ω - ∑ x ∈ X, herm η T (b x) ω) ^ 2 ∂P =
      6 * (∑ x ∈ X, ∑ y ∈ X, dotp T (a x) (a y) ^ 3 - 2 * ∑ x ∈ X, ∑ y ∈ X, dotp T (a x) (b y) ^ 3 + ∑ x ∈ X, ∑ y ∈ X, dotp T (b x) (b y) ^ 3) := by
  have hint : ∀ u w : κ → ℝ, Integrable (fun ω => herm η T u ω * herm η T w ω) P := fun u w =>
    (h.memLp_herm T u).integrable_mul (h.memLp_herm T w)
  have h1 : ∀ u w : ι → κ → ℝ, ∫ ω, (∑ x ∈ X, herm η T (u x) ω) * (∑ y ∈ X, herm η T (w y) ω) ∂P = 6 * ∑ x ∈ X, ∑ y ∈ X, dotp T (u x) (w y) ^ 3 :=
    fun u w => by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint _ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ fun y _ => hint _ _, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => h.integral_herm_mul_herm T _ _
  have h2 : ∀ u w : ι → κ → ℝ, Integrable (fun ω => (∑ x ∈ X, herm η T (u x) ω) * (∑ y ∈ X, herm η T (w y) ω)) P := fun u w => by
    simp_rw [Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint _ _
  have i2 : Integrable (fun ω => 2 * ((∑ x ∈ X, herm η T (a x) ω) * (∑ y ∈ X, herm η T (b y) ω))) P := (h2 a b).const_mul 2
  have j1 : Integrable (fun ω => (∑ x ∈ X, herm η T (a x) ω) * (∑ y ∈ X, herm η T (a y) ω) -
      2 * ((∑ x ∈ X, herm η T (a x) ω) * (∑ y ∈ X, herm η T (b y) ω))) P := (h2 a a).sub i2
  have h3 : ∀ ω, (∑ x ∈ X, herm η T (a x) ω - ∑ x ∈ X, herm η T (b x) ω) ^ 2 =
      (∑ x ∈ X, herm η T (a x) ω) * (∑ y ∈ X, herm η T (a y) ω) - 2 * ((∑ x ∈ X, herm η T (a x) ω) * (∑ y ∈ X, herm η T (b y) ω)) +
        (∑ x ∈ X, herm η T (b x) ω) * (∑ y ∈ X, herm η T (b y) ω) := fun ω => by ring
  simp_rw [h3]
  rw [integral_add j1 (h2 b b), integral_sub (h2 a a) i2, integral_const_mul, h1, h1, h1]
  ring

end Linear

/-- The variables `ξ_k` of the sample space, and any subfamily of them, are independent and standard normal. -/
lemma stdNormal_noise {κ : Type*} {r : κ → ℤ × ℤ} (hr : Function.Injective r) : StdNormal (fun k (ξ : Noise) => ξ (r k)) noise where
  indep := by
    have h1 : iIndepFun (fun k (ξ : Noise) => ξ k) noise :=
      iIndepFun_infinitePi (P := fun _ : ℤ × ℤ => gaussianReal 0 1) (X := fun _ x => x) fun _ => measurable_id
    exact h1.precomp hr
  meas k := measurable_pi_apply _
  law k := Measure.infinitePi_map_eval (fun _ : ℤ × ℤ => gaussianReal 0 1) (r k)

end TorusField

/-! ### Fourier analysis on the lattice `(ℤ/N)²` and the second moment of the cubic term -/

open scoped NNReal ENNReal ComplexConjugate

namespace TorusField

section Characters

variable {N : ℕ} [NeZero N]

/-- The character `exp (2π i k·x/N)` of the lattice. -/
noncomputable def ec (k x : Site N) : ℂ := ZMod.stdAddChar (k.1 * x.1 + k.2 * x.2)

lemma ec_add_left (k l x : Site N) : ec (k + l) x = ec k x * ec l x := by
  rw [ec, ec, ec, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]; ring

lemma ec_comm (k x : Site N) : ec k x = ec x k := by rw [ec, ec, mul_comm k.1, mul_comm k.2]

lemma ec_add_right (k x y : Site N) : ec k (x + y) = ec k x * ec k y := by
  rw [ec_comm, ec_add_left, ec_comm x, ec_comm y]

lemma ec_zero_left (x : Site N) : ec 0 x = 1 := by simp [ec]

lemma ec_neg_left (k x : Site N) : ec (-k) x = conj (ec k x) := by
  have h1 : -k.1 * x.1 + -k.2 * x.2 = -(k.1 * x.1 + k.2 * x.2) := by ring
  rw [ec, ec, Prod.fst_neg, Prod.snd_neg, h1, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

lemma ec_neg_right (k x : Site N) : ec k (-x) = conj (ec k x) := by rw [ec_comm, ec_neg_left, ec_comm]

lemma ec_sub_right (k x y : Site N) : ec k (x - y) = ec k x * conj (ec k y) := by rw [sub_eq_add_neg, ec_add_right, ec_neg_right]

/-- Orthogonality of the characters. -/
lemma sum_ec (k : Site N) : ∑ x, ec k x = if k = 0 then (N : ℂ) ^ 2 else 0 := by
  have h1 : ∀ b : ZMod N, ∑ x : ZMod N, (ZMod.stdAddChar (b * x) : ℂ) = if b = 0 then (N : ℂ) else 0 := fun b => by
    have h2 := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N)
    simp only [mul_comm b]
    rw [h2, ZMod.card]
    split_ifs <;> simp
  have h3 : ∑ x, ec k x = (∑ x : ZMod N, (ZMod.stdAddChar (k.1 * x) : ℂ)) * ∑ x : ZMod N, (ZMod.stdAddChar (k.2 * x) : ℂ) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [ec, AddChar.map_add_eq_mul]
  rw [h3, h1, h1]
  by_cases h4 : k.1 = 0 <;> by_cases h5 : k.2 = 0 <;> simp [h4, h5, Prod.ext_iff, sq]

/-- The real function `cas (2π k·x/N)` on the lattice. -/
noncomputable def lm (k x : Site N) : ℝ := (ec k x).re + (ec k x).im

lemma lm_mul (k x y : Site N) : lm k x * lm k y = (ec k (x - y)).re + (ec k (x + y)).im := by
  rw [lm, lm, ec_sub_right, ec_add_right, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- For an even spectrum the sums over sines vanish. -/
lemma sum_im_zero {s : Site N → ℝ} (hs : ∀ k, s (-k) = s k) (z : Site N) : ∑ k, s k * (ec k z).im = 0 := by
  have h1 : ∑ k, s k * (ec k z).im = ∑ k, s (-k) * (ec (-k) z).im := (Equiv.sum_comp (Equiv.neg (Site N)) fun k => s k * (ec k z).im).symm
  have h2 : ∑ k, s (-k) * (ec (-k) z).im = -∑ k, s k * (ec k z).im := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hs, ec_neg_left, Complex.conj_im]; ring
  linarith

/-- The covariance of a field with an even spectrum is a function of the difference. -/
lemma sum_lm_mul {s : Site N → ℝ} (hs : ∀ k, s (-k) = s k) (x y : Site N) :
    ∑ k, s k * (lm k x * lm k y) = ∑ k, s k * (ec k (x - y)).re := by
  simp_rw [lm_mul, mul_add, Finset.sum_add_distrib]
  rw [sum_im_zero hs, add_zero]

lemma sum_ec_real {s : Site N → ℝ} (hs : ∀ k, s (-k) = s k) (z : Site N) :
    ((∑ k, s k * (ec k z).re : ℝ) : ℂ) = ∑ k, (s k : ℂ) * ec k z := by
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.re_sum]; exact Finset.sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul]
  · rw [Complex.ofReal_im, Complex.im_sum, ← sum_im_zero hs z]; exact Finset.sum_congr rfl fun k _ => by rw [Complex.im_ofReal_mul]

/-- The sum over the momenta with `k₁ + k₂ + k₃ = 0` in `(ℤ/N)²`, that is, modulo `N`. -/
def triple (f g h : Site N → ℝ) : ℝ := ∑ k, ∑ l, f k * g l * h (-(k + l))

/-- **The sum of the cube of the covariance over all pairs of points** is the sum over the momenta with `k₁ + k₂ + k₃ = 0 mod N`. -/
theorem sum_cube {s : Site N → ℝ} (hs : ∀ k, s (-k) = s k) :
    ∑ x : Site N, ∑ y : Site N, (∑ k, s k * (lm k x * lm k y)) ^ 3 = (N : ℝ) ^ 4 * triple s s s := by
  have hcard : (Fintype.card (Site N) : ℂ) = (N : ℂ) ^ 2 := by rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  have h1 : ∀ z : Site N, ((∑ k, (s k : ℂ) * ec k z) ^ 3) = ∑ k, ∑ l, ∑ m, (s k * s l * s m : ℂ) * ec (k + l + m) z := fun z => by
    rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [ec_add_left, ec_add_left]; ring
  have h2 : ∑ z : Site N, ((∑ k, (s k : ℂ) * ec k z) ^ 3) = (N : ℂ) ^ 2 * (triple s s s : ℝ) := by
    simp_rw [h1]
    rw [Finset.sum_comm, triple, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_ec]
    rw [Finset.sum_eq_single (-(k + l))]
    · rw [add_neg_cancel, ite_eq_left rfl]; push_cast; ring
    · intro m _ hm
      rw [ite_eq_right, mul_zero]
      intro h3
      exact hm (neg_eq_of_add_eq_zero_right h3).symm
    · intro h3; exact absurd (Finset.mem_univ _) h3
  have h3 : ∀ x y : Site N, (((∑ k, s k * (lm k x * lm k y)) ^ 3 : ℝ) : ℂ) = (∑ k, (s k : ℂ) * ec k (x - y)) ^ 3 := fun x y => by
    rw [sum_lm_mul hs, Complex.ofReal_pow, sum_ec_real hs]
  have h4 : ((∑ x : Site N, ∑ y : Site N, (∑ k, s k * (lm k x * lm k y)) ^ 3 : ℝ) : ℂ) = (((N : ℝ) ^ 4 * triple s s s : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, h3]
    have h5 : ∀ x : Site N, ∑ y : Site N, (∑ k, (s k : ℂ) * ec k (x - y)) ^ 3 = (N : ℂ) ^ 2 * (triple s s s : ℝ) := fun x => by
      rw [← h2]
      exact Equiv.sum_comp (Equiv.subLeft x) fun z => (∑ k, (s k : ℂ) * ec k z) ^ 3
    rw [Finset.sum_congr rfl fun x _ => h5 x, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
    push_cast; ring
  exact_mod_cast h4

end Characters

/-! #### The cubic term on the lattice -/

section LatticeCubic

variable {N : ℕ} [NeZero N]

/-- The integer representative of a lattice momentum, in `(-N/2, N/2]²`. -/
def rep (k : Site N) : ℤ × ℤ := (k.1.valMinAbs, k.2.valMinAbs)

omit [NeZero N] in
lemma rep_injective : Function.Injective (rep : Site N → ℤ × ℤ) := fun k l h => by
  rw [rep, rep, Prod.mk.injEq] at h
  exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)

/-- The coefficients of the lattice field with the spectrum `s` at the point `x`. -/
noncomputable def lcoef (L : ℝ) (s : Site N → ℝ) (x k : Site N) : ℝ := Real.sqrt (s k) * lm k x / L

/-- The lattice field with the spectrum `s`: `φ(x) = ∑_k s_k^(1/2) ξ_k cas (2π k·x/N)/L`. -/
noncomputable def lfield (L : ℝ) (s : Site N → ℝ) (ξ : Noise) (x : Site N) : ℝ :=
  lin (fun k (ξ : Noise) => ξ (rep k)) Finset.univ (lcoef L s x) ξ

/-- The variance `L⁻² ∑_k s_k` of the lattice field. -/
noncomputable def lvar (L : ℝ) (s : Site N → ℝ) : ℝ := (∑ k, s k) / L ^ 2

/-- The cubic term `a² ∑_x (φ_x³ - 3 E φ² φ_x)`, `a = L/N`, on the lattice, normal ordering with the variance of the field. -/
noncomputable def lcubic (L : ℝ) (s : Site N → ℝ) (ξ : Noise) : ℝ :=
  (L / N) ^ 2 * ∑ x : Site N, (lfield L s ξ x ^ 3 - 3 * lvar L s * lfield L s ξ x)

/-- The covariance of two lattice fields with the spectra `s` and `t`, where `t` is the part of `s` in a set of momenta. -/
lemma dotp_lcoef (L : ℝ) {s t : Site N → ℝ} (hst : ∀ k, Real.sqrt (s k) * Real.sqrt (t k) = t k) (x y : Site N) :
    dotp Finset.univ (lcoef L s x) (lcoef L t y) = (∑ k, t k * (lm k x * lm k y)) / L ^ 2 := by
  rw [dotp, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : lcoef L s x k * lcoef L t y k = Real.sqrt (s k) * Real.sqrt (t k) * (lm k x * lm k y) / L ^ 2 := by
    rw [lcoef, lcoef, div_mul_div_comm, ← sq]; congr 1; ring
  rw [h1, hst]

lemma dotp_self_lcoef (L : ℝ) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) (x : Site N) :
    dotp Finset.univ (lcoef L s x) (lcoef L s x) = lvar L s := by
  rw [dotp_lcoef L (fun k => Real.mul_self_sqrt (h0 k)), sum_lm_mul hs, sub_self, lvar]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [ec_comm, ec_zero_left, Complex.one_re, mul_one]

lemma lcubic_eq (L : ℝ) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) (ξ : Noise) :
    lcubic L s ξ = (L / N) ^ 2 * ∑ x : Site N, herm (fun k (ξ : Noise) => ξ (rep k)) Finset.univ (lcoef L s x) ξ := by
  rw [lcubic]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [herm, dotp_self_lcoef L h0 hs, lfield]

/-- **The second moment of the difference of two cubic terms on the lattice.** The spectrum `t` is the part of the even spectrum `s ≥ 0` in
a symmetric set of momenta. Then `E (∫:φ_s³: - ∫:φ_t³:)² = (6/L²) [T(s) - T(t)]`, where `T(s) = ∑ s(k₁) s(k₂) s(k₃)` over the momenta with
`k₁ + k₂ + k₃ = 0` modulo `N`. -/
theorem integral_lcubic_sub_sq {L : ℝ} (hL : L ≠ 0) {s t : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k)
    (ht0 : ∀ k, 0 ≤ t k) (ht : ∀ k, t (-k) = t k) (hst : ∀ k, Real.sqrt (s k) * Real.sqrt (t k) = t k) :
    ∫ ξ, (lcubic L s ξ - lcubic L t ξ) ^ 2 ∂noise = 6 / L ^ 2 * (triple s s s - triple t t t) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hstd := stdNormal_noise (rep_injective (N := N))
  have h1 : ∀ ξ, (lcubic L s ξ - lcubic L t ξ) ^ 2 = (L / N) ^ 4 *
      (∑ x : Site N, herm (fun k (ξ : Noise) => ξ (rep k)) Finset.univ (lcoef L s x) ξ -
        ∑ x : Site N, herm (fun k (ξ : Noise) => ξ (rep k)) Finset.univ (lcoef L t x) ξ) ^ 2 := fun ξ => by
    rw [lcubic_eq L h0 hs, lcubic_eq L ht0 ht]; ring
  simp_rw [h1]
  rw [integral_const_mul, hstd.integral_sq_sum_herm]
  have h2 : ∀ (u w : Site N → ℝ), (∀ k, w (-k) = w k) → (∀ k, Real.sqrt (u k) * Real.sqrt (w k) = w k) →
      ∑ x : Site N, ∑ y : Site N, dotp Finset.univ (lcoef L u x) (lcoef L w y) ^ 3 = (N : ℝ) ^ 4 * triple w w w / L ^ 6 := fun u w hw huw => by
    simp_rw [dotp_lcoef L huw, div_pow]
    simp_rw [← Finset.sum_div]
    rw [sum_cube hw]; congr 1; ring
  rw [h2 s s hs fun k => Real.mul_self_sqrt (h0 k), h2 s t ht hst, h2 t t ht fun k => Real.mul_self_sqrt (ht0 k)]
  field_simp
  ring

end LatticeCubic

end TorusField

/-! ### The sum over three momenta, uniformly in the number of lattice points -/

namespace TorusField

section Momenta

/-- The larger one of `|k₁|`, `|k₂|`. -/
def sup (k : ℤ × ℤ) : ℕ := max k.1.natAbs k.2.natAbs

lemma mem_cube {M : ℕ} {k : ℤ × ℤ} : k ∈ cube M ↔ sup k ≤ M := by
  rw [cube, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, sup, max_le_iff]; omega

/-- The coefficients `c_k = (|p_k|² + 1)^(-1/2)`. -/
noncomputable def cc (L : ℝ) (k : ℤ × ℤ) : ℝ := Real.sqrt (spec L k)

lemma psq_nonneg (L : ℝ) (k : ℤ × ℤ) : 0 ≤ psq L k := by unfold psq; positivity
lemma spec_pos (L : ℝ) (k : ℤ × ℤ) : 0 < spec L k := inv_pos.2 (by have := psq_nonneg L k; linarith)
lemma spec_le_one (L : ℝ) (k : ℤ × ℤ) : spec L k ≤ 1 := inv_le_one_of_one_le₀ (by have := psq_nonneg L k; linarith)
lemma cc_nonneg (L : ℝ) (k : ℤ × ℤ) : 0 ≤ cc L k := Real.sqrt_nonneg _
lemma cc_sq (L : ℝ) (k : ℤ × ℤ) : cc L k ^ 2 = spec L k := Real.sq_sqrt (spec_pos L k).le

/-- The constant in `c_k ≤ A_L/(|k| + 1)`. -/
noncomputable def cA (L : ℝ) : ℝ := Real.sqrt (2 * (1 + (L / (2 * Real.pi)) ^ 2))

lemma cA_nonneg (L : ℝ) : 0 ≤ cA L := Real.sqrt_nonneg _

lemma sup_sq_le (k : ℤ × ℤ) : (sup k : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
  have h1 : ((k.1.natAbs : ℕ) : ℝ) ^ 2 = (k.1 : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h2 : ((k.2.natAbs : ℕ) : ℝ) ^ 2 = (k.2 : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rcases max_choice k.1.natAbs k.2.natAbs with h | h
  · rw [sup, h, h1]; nlinarith [sq_nonneg (k.2 : ℝ)]
  · rw [sup, h, h2]; nlinarith [sq_nonneg (k.1 : ℝ)]

lemma spec_le {L : ℝ} (hL : 0 < L) (k : ℤ × ℤ) : spec L k ≤ cA L ^ 2 * (((sup k : ℝ) + 1)⁻¹) ^ 2 := by
  have hpi := Real.pi_pos
  have h1 : 0 < psq L k + 1 := by have := psq_nonneg L k; linarith
  rw [spec, cA, Real.sq_sqrt (by positivity), inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h1 (by positivity), one_mul, psq]
  have h2 := sup_sq_le k
  set n : ℝ := (sup k : ℝ)
  set r : ℝ := (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2
  have h3 : (1 + (L / (2 * Real.pi)) ^ 2) * ((2 * Real.pi / L) ^ 2 * r + 1) = (2 * Real.pi / L) ^ 2 * r + 1 + r + (L / (2 * Real.pi)) ^ 2 := by
    field_simp; ring
  have h4 : 0 ≤ (2 * Real.pi / L) ^ 2 * r := mul_nonneg (sq_nonneg _) ((sq_nonneg n).trans h2)
  nlinarith [sq_nonneg (n - 1), sq_nonneg (L / (2 * Real.pi))]

lemma cc_le {L : ℝ} (hL : 0 < L) (k : ℤ × ℤ) : cc L k ≤ cA L * ((sup k : ℝ) + 1)⁻¹ := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (cA_nonneg L) (by positivity), ?_⟩
  rw [mul_pow]; exact spec_le hL k

/-- `∑_k (|k| + 1)⁻³` over `ℤ²` is finite. -/
lemma summable_sup_cube : Summable fun k : ℤ × ℤ => (((sup k : ℝ) + 1)⁻¹) ^ 3 := by
  rw [summable_partition (fun k => by positivity) Int.existsUnique_mem_box]
  refine ⟨fun n => (hasSum_fintype (β := Finset.box (α := ℤ × ℤ) n) _).summable, ?_⟩
  have h1 : ∀ n : ℕ, ∑' k : Finset.box (α := ℤ × ℤ) n, (((sup (k : ℤ × ℤ) : ℝ) + 1)⁻¹) ^ 3 =
      (Finset.box (α := ℤ × ℤ) n).card * (((n : ℝ) + 1)⁻¹) ^ 3 := fun n => by
    have h2 : ∀ k : Finset.box (α := ℤ × ℤ) n, (((sup (k : ℤ × ℤ) : ℝ) + 1)⁻¹) ^ 3 = (((n : ℝ) + 1)⁻¹) ^ 3 := fun k => by
      rw [show sup (k : ℤ × ℤ) = n from Int.mem_box.1 k.2]
    simp only [h2, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  suffices h : Summable fun n : ℕ => ((Finset.box (α := ℤ × ℤ) n).card : ℝ) * (((n : ℝ) + 1)⁻¹) ^ 3 from h.congr fun n => (h1 n).symm
  have h3 : Summable fun n : ℕ => 8 * (1 / ((n : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left 8 ?_
    have h4 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
    exact h4.congr fun n => by push_cast; rfl
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h3
  have h5 : ((Finset.box (α := ℤ × ℤ) n).card : ℝ) ≤ 8 * ((n : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [Int.card_box h.ne']; push_cast; linarith
  have h6 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc ((Finset.box (α := ℤ × ℤ) n).card : ℝ) * (((n : ℝ) + 1)⁻¹) ^ 3 ≤ 8 * ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹) ^ 3 := by gcongr
    _ = 8 * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp

/-- `∑_k c_k³ = ∑_k (|p_k|² + 1)^(-3/2)` is finite in two dimensions. -/
lemma summable_cc_cube {L : ℝ} (hL : 0 < L) : Summable fun k => cc L k ^ 3 := by
  refine Summable.of_nonneg_of_le (fun k => pow_nonneg (cc_nonneg L k) 3) (fun k => ?_) (summable_sup_cube.mul_left (cA L ^ 3))
  rw [← mul_pow]; exact pow_le_pow_left₀ (cc_nonneg L k) (cc_le hL k) 3

/-- The part of `∑ c_k³` outside of the momenta with `|k₁|, |k₂| ≤ M`. -/
noncomputable def tailc (L : ℝ) (M : ℕ) : ℝ := ∑' k, cc L k ^ 3 - ∑ k ∈ cube M, cc L k ^ 3

lemma cube_mono : Monotone cube := fun _ _ h _ hk => mem_cube.2 ((mem_cube.1 hk).trans h)

lemma tendsto_cube : Tendsto cube atTop atTop :=
  tendsto_atTop_finset_of_monotone cube_mono fun k => ⟨sup k, mem_cube.2 le_rfl⟩

lemma tendsto_tailc {L : ℝ} (hL : 0 < L) : Tendsto (tailc L) atTop (𝓝 0) := by
  have h1 : Tendsto (fun M => ∑ k ∈ cube M, cc L k ^ 3) atTop (𝓝 (∑' k, cc L k ^ 3)) := (summable_cc_cube hL).hasSum.comp tendsto_cube
  have h2 := h1.const_sub (∑' k, cc L k ^ 3)
  rwa [sub_self] at h2

end Momenta

/-! #### The inequality of Young on the group `(ℤ/N)²` -/

section Young

variable {N : ℕ} [NeZero N]

lemma triple_comm₁ (f g h : Site N → ℝ) : triple f g h = triple g f h := by
  rw [triple, triple, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [add_comm k l, mul_comm (f l)]

lemma triple_comm₂ (f g h : Site N → ℝ) : triple f g h = triple h g f := by
  rw [triple, triple, Finset.sum_comm, Finset.sum_comm (f := fun k l => h k * g l * f (-(k + l)))]
  refine Finset.sum_congr rfl fun l _ => ?_
  let e : Site N ≃ Site N := (Equiv.addRight l).trans (Equiv.neg _)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : e k = -(k + l) := rfl
  have h2 : -(-(k + l) + l) = k := by abel
  rw [h1, h2]; ring

lemma sum_shift (h : Site N → ℝ) (k : Site N) : ∑ l, h (-(k + l)) = ∑ l, h l :=
  Equiv.sum_comp ((Equiv.addLeft k).trans (Equiv.neg _)) h

lemma sum_shift' (h : Site N → ℝ) (l : Site N) : ∑ k, h (-(k + l)) = ∑ k, h k :=
  Equiv.sum_comp ((Equiv.addRight l).trans (Equiv.neg _)) h

lemma three_mul_le {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) : p * q * r ≤ (p ^ 3 + q ^ 3 + r ^ 3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hp hq) hr) (add_nonneg (add_nonneg (sq_nonneg (p - q)) (sq_nonneg (q - r))) (sq_nonneg (p - r)))]

/-- The norm in `ℓ^(3/2)` of a function on the group `(ℤ/N)²`: `(∑ |f_k|^(3/2))^(2/3)`. -/
noncomputable def norm32 (f : Site N → ℝ) : ℝ := (∑ k, |f k| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)

lemma norm32_nonneg (f : Site N → ℝ) : 0 ≤ norm32 f := Real.rpow_nonneg (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _) _

/-- `‖a²‖ = (∑ a³)^(2/3)` for `a ≥ 0`. -/
lemma norm32_sq {a : Site N → ℝ} (ha : ∀ k, 0 ≤ a k) : norm32 (fun k => a k ^ 2) = (∑ k, a k ^ 3) ^ (2 / 3 : ℝ) := by
  rw [norm32]; congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (ha k), ← Real.rpow_natCast]; norm_num

/-- **The inequality of Young**: a convolution of three nonnegative functions on the group, taken at momentum zero, is at most the product of their norms in `ℓ^(3/2)`. -/
theorem young {f g h : Site N → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) (hh : ∀ k, 0 ≤ h k) : triple f g h ≤ norm32 f * norm32 g * norm32 h := by
  -- the square roots
  have key : ∀ {f : Site N → ℝ}, (∀ k, 0 ≤ f k) → ∃ (a : Site N → ℝ) (α : ℝ), (∀ k, 0 ≤ a k) ∧ 0 ≤ α ∧ (∀ k, f k = a k ^ 2) ∧ ∑ k, a k ^ 3 = α ^ 3 ∧ norm32 f = α ^ 2 := by
    intro f hf
    have hS : 0 ≤ ∑ k, Real.sqrt (f k) ^ 3 := Finset.sum_nonneg fun k _ => pow_nonneg (Real.sqrt_nonneg _) 3
    refine ⟨fun k => Real.sqrt (f k), (∑ k, Real.sqrt (f k) ^ 3) ^ (1 / 3 : ℝ), fun k => Real.sqrt_nonneg _, Real.rpow_nonneg hS _, fun k => (Real.sq_sqrt (hf k)).symm, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
    · have h1 : f = fun k => Real.sqrt (f k) ^ 2 := funext fun k => (Real.sq_sqrt (hf k)).symm
      have h2 := norm32_sq fun k => Real.sqrt_nonneg (f k)
      rw [← h1] at h2
      rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  obtain ⟨a, α, ha, hα, hfa, hA, hn1⟩ := key hf
  obtain ⟨b, β, hb, hβ, hgb, hB, hn2⟩ := key hg
  obtain ⟨c, γ, hc, hγ, hhc, hC, hn3⟩ := key hh
  -- a function with the norm zero vanishes
  have hzero : ∀ {a : Site N → ℝ} {α : ℝ}, (∀ k, 0 ≤ a k) → ∑ k, a k ^ 3 = α ^ 3 → α = 0 → ∀ k, a k = 0 := fun {a α} ha hA h0 k => by
    rw [h0, zero_pow three_ne_zero] at hA
    exact pow_eq_zero_iff three_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => pow_nonneg (ha k) 3).1 hA k (Finset.mem_univ k))
  have hrhs : 0 ≤ norm32 f * norm32 g * norm32 h := mul_nonneg (mul_nonneg (norm32_nonneg _) (norm32_nonneg _)) (norm32_nonneg _)
  rcases hα.eq_or_lt with h0 | hα
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_) hrhs
    rw [hfa, hzero ha hA h0.symm]; ring
  rcases hβ.eq_or_lt with h0 | hβ
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_) hrhs
    rw [hgb, hzero hb hB h0.symm]; ring
  rcases hγ.eq_or_lt with h0 | hγ
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_) hrhs
    rw [hhc, hzero hc hC h0.symm]; ring
  -- the arithmetic and the geometric mean for every pair of momenta
  have h1 : ∀ k l : Site N, f k * g l * h (-(k + l)) ≤ (α * β * γ) ^ 2 / 3 * (a k ^ 3 * b l ^ 3 / (α * β) ^ 3 + b l ^ 3 * c (-(k + l)) ^ 3 / (β * γ) ^ 3 + a k ^ 3 * c (-(k + l)) ^ 3 / (α * γ) ^ 3) := fun k l => by
    set m := -(k + l)
    have h2 := three_mul_le (p := a k * b l / (α * β)) (q := b l * c m / (β * γ)) (r := a k * c m / (α * γ)) (div_nonneg (mul_nonneg (ha _) (hb _)) (by positivity))
      (div_nonneg (mul_nonneg (hb _) (hc _)) (by positivity)) (div_nonneg (mul_nonneg (ha _) (hc _)) (by positivity))
    have h3 : f k * g l * h m = (α * β * γ) ^ 2 * (a k * b l / (α * β) * (b l * c m / (β * γ)) * (a k * c m / (α * γ))) := by rw [hfa, hgb, hhc]; field_simp
    rw [h3]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (le_of_eq ?_)
    simp only [div_pow, mul_pow]; ring
  have h4 : ∑ k, ∑ l, a k ^ 3 * b l ^ 3 = α ^ 3 * β ^ 3 := by rw [← hA, ← hB, Finset.sum_mul_sum]
  have h5 : ∑ k, ∑ l, b l ^ 3 * c (-(k + l)) ^ 3 = β ^ 3 * γ ^ 3 := by
    rw [Finset.sum_comm, ← hB, ← hC, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum, sum_shift' (fun k => c k ^ 3)]
  have h6 : ∑ k, ∑ l, a k ^ 3 * c (-(k + l)) ^ 3 = α ^ 3 * γ ^ 3 := by
    rw [← hA, ← hC, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, sum_shift (fun k => c k ^ 3)]
  calc triple f g h ≤ ∑ k, ∑ l, (α * β * γ) ^ 2 / 3 * (a k ^ 3 * b l ^ 3 / (α * β) ^ 3 + b l ^ 3 * c (-(k + l)) ^ 3 / (β * γ) ^ 3 + a k ^ 3 * c (-(k + l)) ^ 3 / (α * γ) ^ 3) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h1 k l
    _ = (α * β * γ) ^ 2 / 3 * ((∑ k, ∑ l, a k ^ 3 * b l ^ 3) / (α * β) ^ 3 + (∑ k, ∑ l, b l ^ 3 * c (-(k + l)) ^ 3) / (β * γ) ^ 3 + (∑ k, ∑ l, a k ^ 3 * c (-(k + l)) ^ 3) / (α * γ) ^ 3) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
    _ = norm32 f * norm32 g * norm32 h := by rw [h4, h5, h6, hn1, hn2, hn3]; field_simp; ring

/-- The part of a lattice spectrum in the momenta `|k₁|, |k₂| ≤ M`. -/
def cut (M : ℕ) (s : Site N → ℝ) (k : Site N) : ℝ := if rep k ∈ cube M then s k else 0

omit [NeZero N] in
lemma sup_rep_neg (k : Site N) : sup (rep (-k)) = sup (rep k) := by
  rw [sup, sup, rep, rep]
  simp only [Prod.fst_neg, Prod.snd_neg, ZMod.natAbs_valMinAbs_neg]

omit [NeZero N] in
lemma cut_neg {s : Site N → ℝ} (hs : ∀ k, s (-k) = s k) (M : ℕ) (k : Site N) : cut M s (-k) = cut M s k := by
  rw [cut, cut, hs]; simp only [mem_cube, sup_rep_neg]

omit [NeZero N] in
lemma cut_nonneg {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (M : ℕ) (k : Site N) : 0 ≤ cut M s k := by
  rw [cut]; split_ifs; exacts [h0 k, le_rfl]

omit [NeZero N] in
lemma sqrt_mul_cut {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (M : ℕ) (k : Site N) : Real.sqrt (s k) * Real.sqrt (cut M s k) = cut M s k := by
  rw [cut]; split_ifs
  · exact Real.mul_self_sqrt (h0 k)
  · simp

lemma sum_cc_le {L : ℝ} (hL : 0 < L) : ∑ k : Site N, cc L (rep k) ^ 3 ≤ ∑' k, cc L k ^ 3 := by
  have h1 : ∑ k : Site N, cc L (rep k) ^ 3 = ∑ k ∈ Finset.univ.map ⟨rep, rep_injective (N := N)⟩, cc L k ^ 3 := by
    rw [Finset.sum_map]; rfl
  rw [h1]
  exact (summable_cc_cube hL).sum_le_tsum _ fun k _ => pow_nonneg (cc_nonneg L k) 3

lemma sum_cc_tail_le {L : ℝ} (hL : 0 < L) (M : ℕ) :
    ∑ k : Site N, (if rep k ∈ cube M then 0 else cc L (rep k)) ^ 3 ≤ tailc L M := by
  set T := (Finset.univ.filter fun k : Site N => rep k ∉ cube M).map ⟨rep, rep_injective (N := N)⟩ with hT
  have h1 : ∑ k : Site N, (if rep k ∈ cube M then 0 else cc L (rep k)) ^ 3 = ∑ k ∈ T, cc L k ^ 3 := by
    rw [hT, Finset.sum_map, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : rep k ∈ cube M <;> simp [h]
  have h2 : Disjoint (cube M) T := by
    rw [Finset.disjoint_right, hT]
    intro k hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hk
    exact (Finset.mem_filter.1 hl).2
  rw [h1, tailc, le_sub_iff_add_le', ← Finset.sum_union h2]
  exact (summable_cc_cube hL).sum_le_tsum _ fun k _ => pow_nonneg (cc_nonneg L k) 3

/-- **The momenta outside of a large square contribute little, uniformly in the number of lattice points.** The spectra are at most `K/(|p|² + 1)`, a sequence in `ℓ^(3/2)`, so that the inequality of Young
applies. The terms with `k₁ + k₂ + k₃ = N j`, `j ≠ 0`, are included. -/
theorem triple_sub_cut_le {L : ℝ} (hL : 0 < L) {K : ℝ} (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ (N : ℕ) [NeZero N] (s : Site N → ℝ), (∀ k, 0 ≤ s k) → (∀ k, s k ≤ K * spec L (rep k)) →
      triple s s s - triple (cut M s) (cut M s) (cut M s) ≤ ε := by
  set A : ℝ := ∑' k, cc L k ^ 3 with hA
  have hA0 : 0 ≤ A := tsum_nonneg fun k => pow_nonneg (cc_nonneg L k) 3
  -- the product of the norms, one factor with the large momenta only
  have h2 : Tendsto (fun M => K ^ 3 * (3 * (tailc L M ^ (2 / 3 : ℝ) * A ^ (2 / 3 : ℝ) * A ^ (2 / 3 : ℝ)))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun M => tailc L M ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
      have h4 := (Real.continuousAt_rpow_const (0 : ℝ) (2 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp (tendsto_tailc hL)
      rwa [Real.zero_rpow (by norm_num)] at h4
    have h5 := (((h3.mul_const (A ^ (2 / 3 : ℝ))).mul_const (A ^ (2 / 3 : ℝ))).const_mul 3).const_mul (K ^ 3)
    simpa using h5
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds hε))
  refine ⟨M₀, fun M hM N _ s h0 hs => ?_⟩
  set C : Site N → ℝ := fun k => cc L (rep k) with hC
  set C' : Site N → ℝ := fun k => if rep k ∈ cube M then 0 else cc L (rep k) with hC'
  have hC0 : ∀ k, 0 ≤ C k := fun k => cc_nonneg L _
  have hC'0 : ∀ k, 0 ≤ C' k := fun k => by rw [hC']; dsimp only; split_ifs; exacts [le_rfl, cc_nonneg L _]
  have hsC : ∀ k, s k ≤ K * C k ^ 2 := fun k => by rw [hC]; dsimp only; rw [cc_sq]; exact hs k
  have hKC : ∀ k, 0 ≤ K * C k ^ 2 := fun k => mul_nonneg hK (sq_nonneg _)
  -- the summands
  have h3 : ∀ k l m : Site N, s k * s l * s m - cut M s k * cut M s l * cut M s m ≤
      K ^ 3 * (C' k ^ 2 * C l ^ 2 * C m ^ 2 + C k ^ 2 * C' l ^ 2 * C m ^ 2 + C k ^ 2 * C l ^ 2 * C' m ^ 2) := fun k l m => by
    have h4 : s k * s l * s m ≤ K ^ 3 * (C k ^ 2 * C l ^ 2 * C m ^ 2) := by
      calc s k * s l * s m ≤ (K * C k ^ 2) * (K * C l ^ 2) * (K * C m ^ 2) :=
            mul_le_mul (mul_le_mul (hsC k) (hsC l) (h0 l) (hKC k)) (hsC m) (h0 m) (mul_nonneg (hKC k) (hKC l))
        _ = K ^ 3 * (C k ^ 2 * C l ^ 2 * C m ^ 2) := by ring
    have h5 : 0 ≤ K ^ 3 := by positivity
    have p1 : 0 ≤ C' k ^ 2 * C l ^ 2 * C m ^ 2 := by positivity
    have p2 : 0 ≤ C k ^ 2 * C' l ^ 2 * C m ^ 2 := by positivity
    have p3 : 0 ≤ C k ^ 2 * C l ^ 2 * C' m ^ 2 := by positivity
    by_cases hk : rep k ∈ cube M
    · by_cases hl : rep l ∈ cube M
      · by_cases hm : rep m ∈ cube M
        · simp only [cut, hk, hl, hm, ite_true, sub_self]; positivity
        · have h6 : C' m = C m := by simp only [hC, hC', hm, ite_false]
          simp only [cut, hm, ite_false, mul_zero, sub_zero]
          refine h4.trans (mul_le_mul_of_nonneg_left ?_ h5); rw [h6]; linarith
      · have h6 : C' l = C l := by simp only [hC, hC', hl, ite_false]
        simp only [cut, hl, ite_false, mul_zero, zero_mul, sub_zero]
        refine h4.trans (mul_le_mul_of_nonneg_left ?_ h5); rw [h6]; linarith
    · have h6 : C' k = C k := by simp only [hC, hC', hk, ite_false]
      simp only [cut, hk, ite_false, zero_mul, sub_zero]
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ h5); rw [h6]; linarith
  -- the sums
  have hsumC : ∑ k, C k ^ 3 ≤ A := sum_cc_le hL
  have hsumC' : ∑ k, C' k ^ 3 ≤ tailc L M := sum_cc_tail_le hL M
  have hsum0 : 0 ≤ ∑ k, C k ^ 3 := Finset.sum_nonneg fun k _ => pow_nonneg (hC0 k) 3
  have hsum0' : 0 ≤ ∑ k, C' k ^ 3 := Finset.sum_nonneg fun k _ => pow_nonneg (hC'0 k) 3
  -- the inequality of Young
  have h7 : triple (fun k => C' k ^ 2) (fun k => C k ^ 2) (fun k => C k ^ 2) ≤ tailc L M ^ (2 / 3 : ℝ) * A ^ (2 / 3 : ℝ) * A ^ (2 / 3 : ℝ) := by
    refine (young (fun k => sq_nonneg _) (fun k => sq_nonneg _) fun k => sq_nonneg _).trans ?_
    rw [norm32_sq hC'0, norm32_sq hC0]
    have h8 : 0 ≤ tailc L M := hsum0'.trans hsumC'
    gcongr
  have h9 : triple s s s - triple (cut M s) (cut M s) (cut M s) ≤ K ^ 3 * (3 * triple (fun k => C' k ^ 2) (fun k => C k ^ 2) (fun k => C k ^ 2)) := by
    have e1 : triple (fun k => C k ^ 2) (fun k => C' k ^ 2) (fun k => C k ^ 2) = triple (fun k => C' k ^ 2) (fun k => C k ^ 2) (fun k => C k ^ 2) :=
      triple_comm₁ _ _ _
    have e2 : triple (fun k => C k ^ 2) (fun k => C k ^ 2) (fun k => C' k ^ 2) = triple (fun k => C' k ^ 2) (fun k => C k ^ 2) (fun k => C k ^ 2) :=
      triple_comm₂ _ _ _
    calc triple s s s - triple (cut M s) (cut M s) (cut M s)
        = ∑ k, ∑ l, (s k * s l * s (-(k + l)) - cut M s k * cut M s l * cut M s (-(k + l))) := by
          rw [triple, triple, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ k, ∑ l, K ^ 3 * (C' k ^ 2 * C l ^ 2 * C (-(k + l)) ^ 2 + C k ^ 2 * C' l ^ 2 * C (-(k + l)) ^ 2 + C k ^ 2 * C l ^ 2 * C' (-(k + l)) ^ 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h3 _ _ _
      _ = K ^ 3 * (triple (fun k => C' k ^ 2) (fun k => C k ^ 2) (fun k => C k ^ 2) + triple (fun k => C k ^ 2) (fun k => C' k ^ 2) (fun k => C k ^ 2) +
            triple (fun k => C k ^ 2) (fun k => C k ^ 2) (fun k => C' k ^ 2)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]; rfl
      _ = _ := by rw [e1, e2]; ring
  refine h9.trans (le_trans ?_ (hM₀ M hM).le)
  gcongr

end Young

end TorusField

/-! ### Finitely many modes: a lattice with more than `3M` points per direction is exact. Existence of the cubic term -/

namespace TorusField

/-! #### Plane waves on the torus and on the lattice -/

section Waves

/-- `cas (p_q·x)`. -/
noncomputable def wave (L : ℝ) (q : ℤ × ℤ) (x : ℝ × ℝ) : ℝ := cas (2 * Real.pi / L * (q.1 * x.1 + q.2 * x.2))

lemma mode_eq (L : ℝ) (k : ℤ × ℤ) (x : ℝ × ℝ) : mode L k x = wave L k x / L := rfl

lemma continuous_cas : Continuous cas := Real.continuous_cos.add Real.continuous_sin

lemma continuous_wave (L : ℝ) (q : ℤ × ℤ) : Continuous (wave L q) := by
  unfold wave; exact continuous_cas.comp (by fun_prop)

lemma continuous_mode (L : ℝ) (q : ℤ × ℤ) : Continuous (mode L q) := (continuous_wave L q).div_const L

/-- An integer momentum as a momentum of the lattice. -/
def red (N : ℕ) (q : ℤ × ℤ) : Site N := ((q.1 : ZMod N), (q.2 : ZMod N))

lemma red_rep {N : ℕ} (k : Site N) : red N (rep k) = k := Prod.ext (ZMod.coe_valMinAbs _) (ZMod.coe_valMinAbs _)

lemma rep_red {N : ℕ} [NeZero N] {q : ℤ × ℤ} (h : 2 * sup q < N) : rep (red N q) = q := by
  have h1 : q.1.natAbs ≤ sup q := le_max_left _ _
  have h2 : q.2.natAbs ≤ sup q := le_max_right _ _
  refine Prod.ext ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩) ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩) <;>
    · constructor <;> omega

lemma wave_pos {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N] (q : ℤ × ℤ) (x : Site N) : wave L q (pos L x) = lm (red N q) x := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : (q.1 : ZMod N) * x.1 + (q.2 : ZMod N) * x.2 = ((q.1 * x.1.valMinAbs + q.2 * x.2.valMinAbs : ℤ) : ZMod N) := by
    simp [ZMod.coe_valMinAbs]
  have h2 : ec (red N q) x = Complex.exp (((2 * Real.pi / L * (q.1 * (pos L x).1 + q.2 * (pos L x).2) : ℝ) : ℂ) * Complex.I) := by
    rw [ec, red, h1, ZMod.stdAddChar_coe]
    congr 1
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    simp only [pos]
    push_cast
    field_simp
  rw [lm, h2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, wave, cas]

lemma sum_wave {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N] (q : ℤ × ℤ) :
    (L / N) ^ 2 * ∑ x : Site N, wave L q (pos L x) = if red N q = 0 then L ^ 2 else 0 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : ∑ x : Site N, wave L q (pos L x) = (∑ x, ec (red N q) x).re + (∑ x, ec (red N q) x).im := by
    rw [Complex.re_sum, Complex.im_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => wave_pos hL q x
  rw [h1, sum_ec]
  split_ifs
  · have h2 : ((N : ℂ) ^ 2).re = (N : ℝ) ^ 2 := by exact_mod_cast Complex.ofReal_re ((N : ℝ) ^ 2)
    have h3 : ((N : ℂ) ^ 2).im = 0 := by exact_mod_cast Complex.ofReal_im ((N : ℝ) ^ 2)
    rw [h2, h3]; field_simp; ring
  · simp

lemma int_cos {L : ℝ} (hL : 0 < L) (q : ℤ) : ∫ x in Ioc (-(L / 2)) (L / 2), Real.cos (2 * Real.pi / L * (q * x)) = if q = 0 then L else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with h
  · subst h; simp
  · have hq : (q : ℝ) ≠ 0 := by exact_mod_cast h
    have hc : 2 * Real.pi / L * q ≠ 0 := by have := Real.pi_ne_zero; positivity
    have h1 : ∀ x : ℝ, Real.cos (2 * Real.pi / L * (q * x)) = Real.cos (2 * Real.pi / L * q * x) := fun x => by rw [mul_assoc]
    simp_rw [h1]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
    have h2 : 2 * Real.pi / L * q * (L / 2) = q * Real.pi := by field_simp
    rw [mul_neg, h2, Real.sin_neg, Real.sin_int_mul_pi]; simp

lemma int_sin {L : ℝ} (hL : 0 < L) (q : ℤ) : ∫ x in Ioc (-(L / 2)) (L / 2), Real.sin (2 * Real.pi / L * (q * x)) = 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  by_cases h : q = 0
  · subst h; simp
  · have hq : (q : ℝ) ≠ 0 := by exact_mod_cast h
    have hc : 2 * Real.pi / L * q ≠ 0 := by have := Real.pi_ne_zero; positivity
    have h1 : ∀ x : ℝ, Real.sin (2 * Real.pi / L * (q * x)) = Real.sin (2 * Real.pi / L * q * x) := fun x => by rw [mul_assoc]
    simp_rw [h1]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hc, integral_sin, mul_neg, Real.cos_neg, sub_self, smul_zero]

lemma box_subset (L : ℝ) : box L ⊆ Icc (-(L / 2)) (L / 2) ×ˢ Icc (-(L / 2)) (L / 2) := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

lemma integrableOn_box {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E} (hf : Continuous f) (L : ℝ) : IntegrableOn f (box L) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (box_subset L)

lemma measurableSet_box (L : ℝ) : MeasurableSet (box L) := measurableSet_Ioc.prod measurableSet_Ioc

lemma int_wave {L : ℝ} (hL : 0 < L) (q : ℤ × ℤ) : ∫ x in box L, wave L q x = if q = 0 then L ^ 2 else 0 := by
  have h1 : ∀ x : ℝ × ℝ, wave L q x = Real.cos (2 * Real.pi / L * (q.1 * x.1)) * Real.cos (2 * Real.pi / L * (q.2 * x.2)) -
      Real.sin (2 * Real.pi / L * (q.1 * x.1)) * Real.sin (2 * Real.pi / L * (q.2 * x.2)) +
      (Real.sin (2 * Real.pi / L * (q.1 * x.1)) * Real.cos (2 * Real.pi / L * (q.2 * x.2)) +
        Real.cos (2 * Real.pi / L * (q.1 * x.1)) * Real.sin (2 * Real.pi / L * (q.2 * x.2))) := fun x => by
    rw [wave, cas, mul_add, Real.cos_add, Real.sin_add]
  have hi : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → IntegrableOn (fun x : ℝ × ℝ => f x.1 * g x.2) (box L) := fun f g hf hg =>
    integrableOn_box ((hf.comp continuous_fst).mul (hg.comp continuous_snd)) L
  have hcos : ∀ q : ℤ, Continuous fun x : ℝ => Real.cos (2 * Real.pi / L * (q * x)) := fun q => by fun_prop
  have hsin : ∀ q : ℤ, Continuous fun x : ℝ => Real.sin (2 * Real.pi / L * (q * x)) := fun q => by fun_prop
  have hprod : ∀ f g : ℝ → ℝ, ∫ x in box L, f x.1 * g x.2 = (∫ x in Ioc (-(L / 2)) (L / 2), f x) * ∫ x in Ioc (-(L / 2)) (L / 2), g x := fun f g => by
    rw [box, Measure.volume_eq_prod]; exact setIntegral_prod_mul f g _ _
  have i1 := hi _ _ (hcos q.1) (hcos q.2)
  have i2 := hi _ _ (hsin q.1) (hsin q.2)
  have i3 := hi _ _ (hsin q.1) (hcos q.2)
  have i4 := hi _ _ (hcos q.1) (hsin q.2)
  have j1 : IntegrableOn (fun x : ℝ × ℝ => Real.cos (2 * Real.pi / L * (q.1 * x.1)) * Real.cos (2 * Real.pi / L * (q.2 * x.2)) -
      Real.sin (2 * Real.pi / L * (q.1 * x.1)) * Real.sin (2 * Real.pi / L * (q.2 * x.2))) (box L) := i1.sub i2
  have j2 : IntegrableOn (fun x : ℝ × ℝ => Real.sin (2 * Real.pi / L * (q.1 * x.1)) * Real.cos (2 * Real.pi / L * (q.2 * x.2)) +
      Real.cos (2 * Real.pi / L * (q.1 * x.1)) * Real.sin (2 * Real.pi / L * (q.2 * x.2))) (box L) := i3.add i4
  simp_rw [h1]
  rw [integral_add j1 j2, integral_sub i1 i2, integral_add i3 i4, hprod (fun x => Real.cos (2 * Real.pi / L * (q.1 * x))) fun x => Real.cos (2 * Real.pi / L * (q.2 * x)),
    hprod (fun x => Real.sin (2 * Real.pi / L * (q.1 * x))) fun x => Real.sin (2 * Real.pi / L * (q.2 * x)),
    hprod (fun x => Real.sin (2 * Real.pi / L * (q.1 * x))) fun x => Real.cos (2 * Real.pi / L * (q.2 * x)),
    hprod (fun x => Real.cos (2 * Real.pi / L * (q.1 * x))) fun x => Real.sin (2 * Real.pi / L * (q.2 * x)),
    int_cos hL, int_cos hL, int_sin hL, int_sin hL]
  by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0 <;> simp [h2, h3, Prod.ext_iff, sq]

end Waves

/-! #### Exact quadrature -/

section Quadrature

/-- The sum over the lattice points is equal to the integral over the torus. -/
structure Quad (L : ℝ) (N : ℕ) [NeZero N] (f : ℝ × ℝ → ℝ) : Prop where
  int : IntegrableOn f (box L)
  eq : (L / N) ^ 2 * ∑ x : Site N, f (pos L x) = ∫ x in box L, f x

variable {L : ℝ} {N : ℕ} [NeZero N]

lemma Quad.add {f g : ℝ × ℝ → ℝ} (hf : Quad L N f) (hg : Quad L N g) : Quad L N fun x => f x + g x where
  int := hf.int.add hg.int
  eq := by rw [integral_add hf.int hg.int, ← hf.eq, ← hg.eq, Finset.sum_add_distrib, mul_add]

lemma Quad.const_mul {f : ℝ × ℝ → ℝ} (hf : Quad L N f) (c : ℝ) : Quad L N fun x => c * f x where
  int := hf.int.const_mul c
  eq := by rw [integral_const_mul, ← hf.eq, ← Finset.mul_sum]; ring

lemma Quad.sum {ι : Type*} {T : Finset ι} {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i ∈ T, Quad L N (f i)) : Quad L N fun x => ∑ i ∈ T, f i x where
  int := integrable_finsetSum _ fun i hi => (hf i hi).int
  eq := by
    rw [integral_finsetSum _ fun i hi => (hf i hi).int, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).eq

lemma Quad.congr {f g : ℝ × ℝ → ℝ} (hf : Quad L N f) (h : ∀ x, f x = g x) : Quad L N g := by
  have : f = g := funext h
  rwa [← this]

omit [NeZero N] in
lemma red_eq_zero_iff {q : ℤ × ℤ} (h : sup q < N) : red N q = 0 ↔ q = 0 := by
  have h1 : ∀ a : ℤ, a.natAbs < N → ((a : ZMod N) = 0 ↔ a = 0) := fun a ha => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun h2 => ?_, fun h2 => h2 ▸ dvd_zero _⟩
    refine Int.eq_zero_of_abs_lt_dvd h2 ?_
    rw [Int.abs_eq_natAbs]; exact_mod_cast ha
  have h2 : q.1.natAbs ≤ sup q := le_max_left _ _
  have h3 : q.2.natAbs ≤ sup q := le_max_right _ _
  rw [red, Prod.ext_iff, Prod.ext_iff]
  exact and_congr (h1 _ (h2.trans_lt h)) (h1 _ (h3.trans_lt h))

/-- Plane waves with `|q₁|, |q₂| < N` are integrated exactly. -/
lemma quad_wave (hL : 0 < L) {q : ℤ × ℤ} (h : sup q < N) : Quad L N (wave L q) where
  int := integrableOn_box (continuous_wave L q) L
  eq := by rw [sum_wave hL, int_wave hL]; simp only [red_eq_zero_iff h]

lemma cas_mul_three (a b c : ℝ) : cas a * cas b * cas c = (cas (-a + b + c) + cas (a - b + c) + cas (a + b - c) + -1 * cas (-(a + b + c))) / 2 := by
  simp only [cas, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub, Real.cos_neg, Real.sin_neg]; ring

lemma wave_mul_three (L : ℝ) (k l m : ℤ × ℤ) (x : ℝ × ℝ) : wave L k x * wave L l x * wave L m x =
    1 / 2 * (wave L (-k + l + m) x + wave L (k - l + m) x + wave L (k + l - m) x + -1 * wave L (-(k + l + m)) x) := by
  rw [wave, wave, wave, cas_mul_three, wave, wave, wave, wave]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Int.cast_add, Int.cast_sub, Int.cast_neg]
  ring_nf

lemma quad_mode_three (hL : 0 < L) {M : ℕ} (hM : 3 * M < N) {k l m : ℤ × ℤ} (hk : k ∈ cube M) (hl : l ∈ cube M) (hm : m ∈ cube M) :
    Quad L N fun x => mode L k x * mode L l x * mode L m x := by
  have hs : ∀ q ∈ cube M, q.1.natAbs ≤ M ∧ q.2.natAbs ≤ M := fun q hq => max_le_iff.1 (mem_cube.1 hq)
  have h1 := hs k hk
  have h2 := hs l hl
  have h3 := hs m hm
  have w1 : Quad L N (wave L (-k + l + m)) := quad_wave hL (max_lt (by simp only [Prod.fst_add, Prod.fst_neg]; omega) (by simp only [Prod.snd_add, Prod.snd_neg]; omega))
  have w2 : Quad L N (wave L (k - l + m)) := quad_wave hL (max_lt (by simp only [Prod.fst_add, Prod.fst_sub]; omega) (by simp only [Prod.snd_add, Prod.snd_sub]; omega))
  have w3 : Quad L N (wave L (k + l - m)) := quad_wave hL (max_lt (by simp only [Prod.fst_add, Prod.fst_sub]; omega) (by simp only [Prod.snd_add, Prod.snd_sub]; omega))
  have w4 : Quad L N (wave L (-(k + l + m))) := quad_wave hL (max_lt (by simp only [Prod.fst_add, Prod.fst_neg]; omega) (by simp only [Prod.snd_add, Prod.snd_neg]; omega))
  refine ((((w1.add w2).add w3).add (w4.const_mul (-1))).const_mul (1 / 2 / L ^ 3)).congr fun x => ?_
  have h4 := wave_mul_three L k l m x
  rw [mode_eq, mode_eq, mode_eq, div_mul_div_comm, div_mul_div_comm, h4]
  ring

lemma quad_mode (hL : 0 < L) {M : ℕ} (hM : 3 * M < N) {k : ℤ × ℤ} (hk : k ∈ cube M) : Quad L N (mode L k) :=
  ((quad_wave hL (N := N) (q := k) (by have := mem_cube.1 hk; omega)).const_mul L⁻¹).congr fun x => by rw [mode_eq]; ring

end Quadrature

/-! #### The cubic term of a field with finitely many modes and arbitrary coefficients -/

section Polynomials

/-- The field `∑_k a_k ξ_k e_k(x)` with the momenta `|k₁|, |k₂| ≤ M`. -/
noncomputable def pfield (L : ℝ) (M : ℕ) (a : ℤ × ℤ → ℝ) (ξ : Noise) (x : ℝ × ℝ) : ℝ := ∑ k ∈ cube M, a k * ξ k * mode L k x

/-- Its variance. -/
noncomputable def pvar (L : ℝ) (M : ℕ) (a : ℤ × ℤ → ℝ) : ℝ := (∑ k ∈ cube M, a k ^ 2) / L ^ 2

/-- Its cubic term. -/
noncomputable def pcubic (L : ℝ) (M : ℕ) (a : ℤ × ℤ → ℝ) (ξ : Noise) : ℝ :=
  ∫ x in box L, (pfield L M a ξ x ^ 3 + -(3 * pvar L M a) * pfield L M a ξ x)

lemma cubicTM_eq (L : ℝ) (M : ℕ) (ξ : Noise) : cubicTM L M ξ = pcubic L M (cc L) ξ := by
  have h1 : torusVar L M = pvar L M (cc L) := by
    rw [torusVar, pvar]; congr 1; exact Finset.sum_congr rfl fun k _ => (cc_sq L k).symm
  rw [cubicTM, pcubic, h1]
  refine setIntegral_congr_fun (measurableSet_box L) fun x _ => ?_
  change field L M ξ x ^ 3 - 3 * pvar L M (cc L) * field L M ξ x = field L M ξ x ^ 3 + -(3 * pvar L M (cc L)) * field L M ξ x
  ring

variable {L : ℝ} {N : ℕ} [NeZero N]

/-- **A lattice with more than `3M` points per direction is exact for the cubic term.** -/
lemma quad_pcubic (hL : 0 < L) {M : ℕ} (hM : 3 * M < N) (a : ℤ × ℤ → ℝ) (ξ : Noise) :
    Quad L N fun x => pfield L M a ξ x ^ 3 + -(3 * pvar L M a) * pfield L M a ξ x := by
  have h1 : Quad L N (pfield L M a ξ) := Quad.sum fun k hk => (quad_mode hL hM hk).const_mul (a k * ξ k)
  have h2 : Quad L N fun x => ∑ k ∈ cube M, ∑ l ∈ cube M, ∑ m ∈ cube M, (a k * ξ k * (a l * ξ l) * (a m * ξ m)) * (mode L k x * mode L l x * mode L m x) :=
    Quad.sum fun k hk => Quad.sum fun l hl => Quad.sum fun m hm => (quad_mode_three hL hM hk hl hm).const_mul _
  refine (h2.congr fun x => ?_).add (h1.const_mul _)
  rw [pfield, pow_three, Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- Sums over the lattice momenta with `|k₁|, |k₂| ≤ M`. -/
lemma sum_rep {E : Type*} [AddCommMonoid E] {M : ℕ} (hM : 2 * M < N) (F : ℤ × ℤ → E) :
    ∑ k : Site N, (if rep k ∈ cube M then F (rep k) else 0) = ∑ q ∈ cube M, F q := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij rep (fun k hk => (Finset.mem_filter.1 hk).2) (rep_injective.injOn) (fun q hq => ?_) fun k _ => rfl
  have h1 : rep (red N q) = q := rep_red (by have := mem_cube.1 (Finset.mem_coe.1 hq); omega)
  exact ⟨red N q, by rw [Finset.mem_coe, Finset.mem_filter, h1]; exact ⟨Finset.mem_univ _, hq⟩, h1⟩

lemma lfield_cut (hL : 0 < L) {M : ℕ} (hM : 2 * M < N) (s : Site N → ℝ) (ξ : Noise) (x : Site N) :
    lfield L (cut M s) ξ x = pfield L M (fun q => Real.sqrt (s (red N q))) ξ (pos L x) := by
  rw [pfield, ← sum_rep hM, lfield, lin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lcoef, cut, red_rep, mode_eq, wave_pos hL, red_rep]
  split_ifs
  · ring
  · simp

lemma lvar_cut {M : ℕ} (hM : 2 * M < N) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) : lvar L (cut M s) = pvar L M fun q => Real.sqrt (s (red N q)) := by
  rw [pvar, ← sum_rep hM, lvar]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cut, red_rep, Real.sq_sqrt (h0 k)]

/-- The cubic term of the low momenta on the lattice is an integral over the torus. -/
theorem lcubic_cut (hL : 0 < L) {M : ℕ} (hM : 3 * M < N) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (ξ : Noise) :
    lcubic L (cut M s) ξ = pcubic L M (fun q => Real.sqrt (s (red N q))) ξ := by
  rw [pcubic, ← (quad_pcubic hL hM _ ξ).eq, lcubic]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lfield_cut hL (by omega), lvar_cut (by omega) h0]; ring

end Polynomials

/-! #### The limit in `L²` -/

section Limit

lemma toReal_eLpNorm_two {E : Type*} [NormedAddCommGroup E] {f : Noise → E} (hf : MemLp f 2 noise) :
    (eLpNorm f 2 noise).toReal = Real.sqrt (∫ ξ, ‖f ξ‖ ^ 2 ∂noise) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  simp

/-- If the sequence is a Cauchy sequence, the limit in `L²` exists and `L2lim` is this limit. -/
theorem L2lim_spec {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → Noise → E} (hf : ∀ n, MemLp (f n) 2 noise)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ M₀, ∀ M M', M₀ ≤ M → M ≤ M' → ∫ ξ, ‖f M' ξ - f M ξ‖ ^ 2 ∂noise ≤ ε) :
    MemLp (L2lim f) 2 noise ∧ Tendsto (fun n => eLpNorm (f n - L2lim f) 2 noise) atTop (𝓝 0) := by
  have hex : ∃ F : Noise → E, MemLp F 2 noise ∧ Tendsto (fun n => eLpNorm (f n - F) 2 noise) atTop (𝓝 0) := by
    have h1 : CauchySeq fun n => (hf n).toLp (f n) := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨M₀, hM₀⟩ := hc (ε ^ 2 / 2) (by positivity)
      refine ⟨M₀, fun n hn => ?_⟩
      rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm_two ((hf n).sub (hf M₀))]
      refine (Real.sqrt_lt' hε).2 ?_
      have h2 := hM₀ M₀ n le_rfl hn
      simp only [Pi.sub_apply]
      have h3 : 0 < ε ^ 2 := by positivity
      linarith
    obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete h1
    refine ⟨G, Lp.memLp G, ?_⟩
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf G (Lp.memLp G)).1 ?_
    rwa [Lp.toLp_coeFn]
  have h1 : L2lim f = hex.choose := by
    unfold L2lim; exact dite_eq_left hex
  rw [h1]
  exact hex.choose_spec

lemma spec_rep_neg {N : ℕ} (L : ℝ) (k : Site N) : spec L (rep (-k)) = spec L (rep k) := by
  have h1 : ∀ a : ZMod N, (((-a).valMinAbs : ℤ) : ℝ) ^ 2 = ((a.valMinAbs : ℤ) : ℝ) ^ 2 := fun a => by
    have h2 : (-a).valMinAbs ^ 2 = a.valMinAbs ^ 2 := by rw [← Int.natAbs_sq, ← Int.natAbs_sq a.valMinAbs, ZMod.natAbs_valMinAbs_neg]
    exact_mod_cast h2
  rw [spec, spec, psq, psq, rep, rep]
  simp only [Prod.fst_neg, Prod.snd_neg, h1]

variable {L : ℝ}

/-- The cubic term with cutoff is the cubic term of a lattice theory with sufficiently many points. -/
lemma cubicTM_eq_lcubic (hL : 0 < L) {M N : ℕ} [NeZero N] (hM : 3 * M < N) : cubicTM L M = lcubic L (cut M fun k : Site N => spec L (rep k)) := by
  ext ξ
  rw [cubicTM_eq, lcubic_cut hL hM fun k => (spec_pos L _).le, pcubic, pcubic]
  have h1 : ∀ q ∈ cube M, Real.sqrt (spec L (rep (red N q))) = cc L q := fun q hq => by
    rw [rep_red (by have := mem_cube.1 hq; omega), cc]
  have h2 : ∀ x, pfield L M (cc L) ξ x = pfield L M (fun q => Real.sqrt (spec L (rep (red N q)))) ξ x := fun x =>
    Finset.sum_congr rfl fun q hq => by simp only [h1 q hq]
  have h3 : pvar L M (cc L) = pvar L M fun q => Real.sqrt (spec L (rep (red N q))) := by
    rw [pvar, pvar]; congr 1; exact Finset.sum_congr rfl fun q hq => by simp only [h1 q hq]
  simp_rw [h2, h3]

lemma memLp_lcubic {N : ℕ} [NeZero N] (L : ℝ) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) : MemLp (lcubic L s) 2 noise := by
  have h1 : lcubic L s = fun ξ => (L / N) ^ 2 * ∑ x : Site N, herm (fun k (ξ : Noise) => ξ (rep k)) Finset.univ (lcoef L s x) ξ :=
    funext fun ξ => lcubic_eq L h0 hs ξ
  rw [h1]
  exact (memLp_finsetSum _ fun x _ => (stdNormal_noise rep_injective).memLp_herm _ _).const_mul _

lemma memLp_cubicTM (hL : 0 < L) (M : ℕ) : MemLp (cubicTM L M) 2 noise := by
  rw [cubicTM_eq_lcubic hL (M := M) (N := 3 * M + 1) (by omega)]
  exact memLp_lcubic L (cut_nonneg (fun k => (spec_pos L _).le) M) (cut_neg (fun k => spec_rep_neg L k) M)

/-- The cubic terms with cutoff form a Cauchy sequence in `L²`. -/
theorem cubicTM_cauchy (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀, ∀ M M', M₀ ≤ M → M ≤ M' → ∫ ξ, (cubicTM L M' ξ - cubicTM L M ξ) ^ 2 ∂noise ≤ ε := by
  obtain ⟨M₀, hM₀⟩ := triple_sub_cut_le hL zero_le_one (ε := L ^ 2 / 6 * ε) (by positivity)
  refine ⟨M₀, fun M M' h1 h2 => ?_⟩
  set w : Site (3 * M' + 1) → ℝ := fun k => spec L (rep k) with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => (spec_pos L _).le
  have hwe : ∀ k, w (-k) = w k := fun k => spec_rep_neg L k
  have h3 : cut M w = cut M (cut M' w) := by
    ext k
    rw [cut, cut, cut]
    by_cases h4 : rep k ∈ cube M
    · simp only [h4, cube_mono h2 h4, ite_true]
    · simp only [h4, ite_false]
  rw [cubicTM_eq_lcubic hL (M := M') (N := 3 * M' + 1) (by omega), cubicTM_eq_lcubic hL (M := M) (N := 3 * M' + 1) (by omega), ← hw, h3,
    integral_lcubic_sub_sq hL.ne' (cut_nonneg hw0 M') (cut_neg hwe M') (cut_nonneg (cut_nonneg hw0 M') M) (cut_neg (cut_neg hwe M') M)
      (sqrt_mul_cut (cut_nonneg hw0 M') M)]
  have h5 := hM₀ M h1 (3 * M' + 1) (cut M' w) (cut_nonneg hw0 M') fun k => by
    rw [cut, one_mul]; split_ifs
    · exact le_rfl
    · exact (spec_pos L _).le
  calc 6 / L ^ 2 * (triple (cut M' w) (cut M' w) (cut M' w) - triple (cut M (cut M' w)) (cut M (cut M' w)) (cut M (cut M' w)))
      ≤ 6 / L ^ 2 * (L ^ 2 / 6 * ε) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = ε := by field_simp

/-- **The cubic term exists**: the integrals of `:φ³:` with cutoff converge in `L²` (normal ordering with the variance of the torus). -/
theorem cubicT_spec (hL : 0 < L) : MemLp (cubicT L) 2 noise ∧ Tendsto (fun M => eLpNorm (cubicTM L M - cubicT L) 2 noise) atTop (𝓝 0) :=
  L2lim_spec (memLp_cubicTM hL) fun ε hε => by
    obtain ⟨M₀, h⟩ := cubicTM_cauchy hL hε
    exact ⟨M₀, fun M M' h1 h2 => by simpa only [Real.norm_eq_abs, sq_abs] using h M M' h1 h2⟩

end Limit

end TorusField

/-! ### Laws of linear functions of the Gaussian variables -/

namespace TorusField

section LinearLaws

/-- The variables `ξ_k` themselves. -/
def xi (k : ℤ × ℤ) (ξ : Noise) : ℝ := ξ k

lemma stdNormal_xi : StdNormal xi noise := stdNormal_noise (r := fun k => k) Function.injective_id

/-- The characteristic function of a linear function of independent standard normal variables. -/
lemma StdNormal.integral_cexp_lin {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {η : κ → Ω → ℝ} (h : StdNormal η P) (T : Finset κ) (a : κ → ℝ) :
    ∫ ω, Complex.exp (Complex.I * (lin η T a ω : ℂ)) ∂P = Complex.exp ((-(1 / 2) * dotp T a a : ℝ) : ℂ) := by
  have h1 : ∫ ω, Complex.exp (Complex.I * (lin η T a ω : ℂ)) ∂P = ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) ∂gaussianReal 0 (varN T a) := by
    rw [← h.map_lin T a, integral_map (h.measurable_lin T a).aemeasurable (by fun_prop)]
  have h2 := charFun_gaussianReal (μ := 0) (v := varN T a) 1
  rw [charFun_apply_real] at h2
  have h3 : ∀ x : ℝ, Complex.exp (((1 : ℝ) : ℂ) * (x : ℂ) * Complex.I) = Complex.exp (Complex.I * (x : ℂ)) := fun x => by congr 1; push_cast; ring
  simp_rw [h3] at h2
  have h4 : (((varN T a : ℝ≥0) : ℝ) : ℂ) = (dotp T a a : ℂ) := by rw [coe_varN]
  rw [h1, h2, h4]
  congr 1; push_cast; ring

variable {N : ℕ} [NeZero N]

lemma ec_re (k z : Site N) : (ec k z).re = Real.cos (2 * Real.pi / N * (k.1.valMinAbs * z.1.valMinAbs + k.2.valMinAbs * z.2.valMinAbs)) := by
  have h1 : k.1 * z.1 + k.2 * z.2 = ((k.1.valMinAbs * z.1.valMinAbs + k.2.valMinAbs * z.2.valMinAbs : ℤ) : ZMod N) := by simp [ZMod.coe_valMinAbs]
  have h2 : ec k z = Complex.exp (((2 * Real.pi / N * (k.1.valMinAbs * z.1.valMinAbs + k.2.valMinAbs * z.2.valMinAbs) : ℝ) : ℂ) * Complex.I) := by
    rw [ec, h1, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  rw [h2, Complex.exp_ofReal_mul_I_re]

lemma dotp_eq_specCov (L : ℝ) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) (x y : Site N) :
    dotp Finset.univ (lcoef L s x) (lcoef L s y) = specCov L s x y := by
  rw [dotp_lcoef L (fun k => Real.mul_self_sqrt (h0 k)), sum_lm_mul hs, specCov]
  simp_rw [ec_re]

end LinearLaws

end TorusField

/-! ### Eq. (4.13): the variance of the difference of the two cubic terms in position space -/

namespace TorusField

attribute [local irreducible] pos

/-! #### Covariances as functions of the difference of two points -/

section Covariances

/-- `cos (p_q·x)`. -/
noncomputable def wcos (L : ℝ) (q : ℤ × ℤ) (x : ℝ × ℝ) : ℝ := Real.cos (2 * Real.pi / L * (q.1 * x.1 + q.2 * x.2))

/-- The covariance `L⁻² ∑_q w_q cos (p_q·x)` with the momenta `|q₁|, |q₂| ≤ m`. -/
noncomputable def covw (L : ℝ) (m : ℕ) (w : ℤ × ℤ → ℝ) (x : ℝ × ℝ) : ℝ := (∑ q ∈ cube m, w q * wcos L q x) / L ^ 2

lemma neg_mem_cube {m : ℕ} {q : ℤ × ℤ} : -q ∈ cube m ↔ q ∈ cube m := by
  rw [mem_cube, mem_cube, sup, sup, Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg, Int.natAbs_neg]

lemma sum_cube_neg (m : ℕ) (f : ℤ × ℤ → ℝ) : ∑ q ∈ cube m, f (-q) = ∑ q ∈ cube m, f q :=
  Finset.sum_equiv (Equiv.neg _) (fun q => by rw [Equiv.neg_apply, neg_mem_cube]) fun q _ => rfl

lemma sum_mode_mode (L : ℝ) (m : ℕ) {w : ℤ × ℤ → ℝ} (hw : ∀ q, w (-q) = w q) (x y : ℝ × ℝ) :
    ∑ q ∈ cube m, w q * (mode L q x * mode L q y) = covw L m w (x - y) := by
  have h1 : ∀ q : ℤ × ℤ, mode L q x * mode L q y = (wcos L q (x - y) + Real.sin (2 * Real.pi / L * (q.1 * (x.1 + y.1) + q.2 * (x.2 + y.2)))) / L ^ 2 := fun q => by
    have e1 : 2 * Real.pi / L * (q.1 * (x - y).1 + q.2 * (x - y).2) = 2 * Real.pi / L * (q.1 * x.1 + q.2 * x.2) - 2 * Real.pi / L * (q.1 * y.1 + q.2 * y.2) := by
      simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have e2 : 2 * Real.pi / L * (q.1 * (x.1 + y.1) + q.2 * (x.2 + y.2)) = 2 * Real.pi / L * (q.1 * x.1 + q.2 * x.2) + 2 * Real.pi / L * (q.1 * y.1 + q.2 * y.2) := by ring
    rw [mode, mode, div_mul_div_comm, ← sq, wcos, e1, e2, cas, cas, Real.cos_sub, Real.sin_add]; congr 1; ring
  have h2 : ∑ q ∈ cube m, w q * Real.sin (2 * Real.pi / L * (q.1 * (x.1 + y.1) + q.2 * (x.2 + y.2))) = 0 := by
    have h3 := sum_cube_neg m fun q => w q * Real.sin (2 * Real.pi / L * (q.1 * (x.1 + y.1) + q.2 * (x.2 + y.2)))
    have h4 : ∀ q : ℤ × ℤ, w (-q) * Real.sin (2 * Real.pi / L * ((-q).1 * (x.1 + y.1) + (-q).2 * (x.2 + y.2))) =
        -(w q * Real.sin (2 * Real.pi / L * (q.1 * (x.1 + y.1) + q.2 * (x.2 + y.2)))) := fun q => by
      have e3 : 2 * Real.pi / L * ((-q).1 * (x.1 + y.1) + (-q).2 * (x.2 + y.2)) = -(2 * Real.pi / L * (q.1 * (x.1 + y.1) + q.2 * (x.2 + y.2))) := by
        simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
      rw [hw, e3, Real.sin_neg, mul_neg]
    simp only [h4, Finset.sum_neg_distrib] at h3
    linarith
  have h5 : ∑ q ∈ cube m, w q * (mode L q x * mode L q y) =
      (∑ q ∈ cube m, w q * wcos L q (x - y) + ∑ q ∈ cube m, w q * Real.sin (2 * Real.pi / L * (q.1 * (x.1 + y.1) + q.2 * (x.2 + y.2)))) / L ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by rw [h1]; ring
  rw [h5, h2, add_zero, covw]

lemma covw_eq_pfield (L : ℝ) (m : ℕ) {w : ℤ × ℤ → ℝ} (hw : ∀ q, w (-q) = w q) (x : ℝ × ℝ) : covw L m w x = pfield L m (fun q => w q / L) (fun _ => 1) x := by
  have h1 := sum_mode_mode L m hw x 0
  rw [sub_zero] at h1
  rw [← h1, pfield]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h2 : mode L q 0 = 1 / L := by simp [mode, cas]
  rw [h2]; ring

variable {L : ℝ} {N : ℕ} [NeZero N]

/-- The integral of the cube of a covariance over the torus is a sum over a lattice with more than `3 m` points per direction. -/
lemma quad_covw_cube (hL : 0 < L) {m : ℕ} (hm : 3 * m < N) {w : ℤ × ℤ → ℝ} (hw : ∀ q, w (-q) = w q) : Quad L N fun x => covw L m w x ^ 3 := by
  set a : ℤ × ℤ → ℝ := fun q => w q / L with ha
  have h1 := quad_pcubic hL hm a (fun _ => 1)
  have h2 : Quad L N (pfield L m a fun _ => 1) := Quad.sum fun k hk => (quad_mode hL hm hk).const_mul (a k * 1)
  refine (h1.add (h2.const_mul (3 * pvar L m a))).congr fun x => ?_
  rw [covw_eq_pfield L m hw]; ring

/-- The waves on the lattice are characters. -/
lemma ec_red (hL : 0 < L) (q : ℤ × ℤ) (x : Site N) : ec (red N q) x = Complex.exp (((2 * Real.pi / L * (q.1 * (pos L x).1 + q.2 * (pos L x).2) : ℝ) : ℂ) * Complex.I) := by
  have h1 : (q.1 : ZMod N) * x.1 + (q.2 : ZMod N) * x.2 = ((q.1 * x.1.valMinAbs + q.2 * x.2.valMinAbs : ℤ) : ZMod N) := by simp [ZMod.coe_valMinAbs]
  rw [ec, red, h1, ZMod.stdAddChar_coe]
  congr 1
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [pos]
  push_cast
  field_simp

lemma wcos_pos (hL : 0 < L) (q : ℤ × ℤ) (z : Site N) : wcos L q (pos L z) = (ec (red N q) z).re := by
  rw [ec_red hL, Complex.exp_ofReal_mul_I_re, wcos]

/-- The difference of a point `p` and a lattice point, if `p` is a lattice point up to periods. -/
lemma wcos_sub (hL : 0 < L) {p : ℝ × ℝ} {x : Site N} (hp : ∀ q : ℤ × ℤ, ec (red N q) x = Complex.exp (((2 * Real.pi / L * (q.1 * p.1 + q.2 * p.2) : ℝ) : ℂ) * Complex.I))
    (q : ℤ × ℤ) (y : Site N) : wcos L q (p - pos L y) = wcos L q (pos L (x - y)) := by
  rw [wcos_pos hL, ec_sub_right, hp, ec_red hL, ← Complex.exp_conj, ← Complex.exp_add, wcos]
  have h1 : (((2 * Real.pi / L * (q.1 * p.1 + q.2 * p.2) : ℝ) : ℂ) * Complex.I) +
      conj (((2 * Real.pi / L * (q.1 * (pos L y).1 + q.2 * (pos L y).2) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi / L * (q.1 * (p - pos L y).1 + q.2 * (p - pos L y).2) : ℝ) : ℂ) * Complex.I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  rw [h1, Complex.exp_ofReal_mul_I_re]

/-- Sums over a finite group are invariant under `y ↦ x - y`. -/
lemma sum_sub_left {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) (x : G) : ∑ y, f (x - y) = ∑ z, f z := Equiv.sum_comp (Equiv.subLeft x) f

/-- Translation invariance on the lattice. -/
lemma sum_covw_sub (hL : 0 < L) (m : ℕ) (w : ℤ × ℤ → ℝ) {p : ℝ × ℝ} {x : Site N}
    (hp : ∀ q : ℤ × ℤ, ec (red N q) x = Complex.exp (((2 * Real.pi / L * (q.1 * p.1 + q.2 * p.2) : ℝ) : ℂ) * Complex.I)) :
    ∑ y : Site N, covw L m w (p - pos L y) ^ 3 = ∑ z : Site N, covw L m w (pos L z) ^ 3 := by
  have h1 : ∀ y : Site N, covw L m w (p - pos L y) = covw L m w (pos L (x - y)) := fun y => by
    have h2 : ∀ q : ℤ × ℤ, w q * wcos L q (p - pos L y) = w q * wcos L q (pos L (x - y)) := fun q => by rw [wcos_sub hL hp]
    rw [covw, covw, Finset.sum_congr rfl fun q _ => h2 q]
  rw [Finset.sum_congr rfl fun y _ => congrArg (fun t : ℝ => t ^ 3) (h1 y)]
  exact sum_sub_left (fun z : Site N => covw L m w (pos L z) ^ 3) x

/-- A lattice point is a point of every finer lattice whose number of points is a multiple. -/
lemma exists_fine (hL : 0 < L) (j : ℕ) [NeZero (N * j)] (x : Site N) :
    ∃ x' : Site (N * j), ∀ q : ℤ × ℤ, ec (red (N * j) q) x' = Complex.exp (((2 * Real.pi / L * (q.1 * (pos L x).1 + q.2 * (pos L x).2) : ℝ) : ℂ) * Complex.I) := by
  refine ⟨red (N * j) (j * x.1.valMinAbs, j * x.2.valMinAbs), fun q => ?_⟩
  have h1 : (q.1 : ZMod (N * j)) * ((j * x.1.valMinAbs : ℤ) : ZMod (N * j)) + (q.2 : ZMod (N * j)) * ((j * x.2.valMinAbs : ℤ) : ZMod (N * j)) =
      ((j * (q.1 * x.1.valMinAbs + q.2 * x.2.valMinAbs) : ℤ) : ZMod (N * j)) := by push_cast; ring
  have hj : (j : ℂ) ≠ 0 := by
    have : N * j ≠ 0 := NeZero.ne _
    exact_mod_cast (Nat.mul_ne_zero_iff.1 this).2
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [ec, red, red, h1, ZMod.stdAddChar_coe]
  congr 1
  simp only [pos]
  push_cast
  field_simp

end Covariances

/-! #### Moments of cubic terms with finitely many modes -/

section Moments2

lemma StdNormal.integral_sum_herm_mul {Ω κ ι ι' : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {η : κ → Ω → ℝ} (h : StdNormal η P) (T : Finset κ) (X : Finset ι) (Y : Finset ι')
    (a : ι → κ → ℝ) (b : ι' → κ → ℝ) :
    Integrable (fun ω => (∑ x ∈ X, herm η T (a x) ω) * ∑ y ∈ Y, herm η T (b y) ω) P ∧
      ∫ ω, (∑ x ∈ X, herm η T (a x) ω) * (∑ y ∈ Y, herm η T (b y) ω) ∂P = 6 * ∑ x ∈ X, ∑ y ∈ Y, dotp T (a x) (b y) ^ 3 := by
  have hint : ∀ u w : κ → ℝ, Integrable (fun ω => herm η T u ω * herm η T w ω) P := fun u w => (h.memLp_herm T u).integrable_mul (h.memLp_herm T w)
  simp_rw [Finset.sum_mul_sum]
  refine ⟨integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint _ _, ?_⟩
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hint _ _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => h.integral_herm_mul_herm T _ _

/-- The coefficients of the field with the amplitudes `a` at the point `x`. -/
noncomputable def avec (L : ℝ) (a : ℤ × ℤ → ℝ) (x : ℝ × ℝ) (q : ℤ × ℤ) : ℝ := a q * mode L q x

variable {L : ℝ} {m : ℕ} {a b : ℤ × ℤ → ℝ}

lemma dotp_avec (L : ℝ) (m : ℕ) (ha : ∀ q, a (-q) = a q) (hb : ∀ q, b (-q) = b q) (x y : ℝ × ℝ) :
    dotp (cube m) (avec L a x) (avec L b y) = covw L m (fun q => a q * b q) (x - y) := by
  rw [← sum_mode_mode L m (w := fun q => a q * b q) (fun q => by rw [ha, hb]), dotp]
  exact Finset.sum_congr rfl fun q _ => by rw [avec, avec]; ring

/-- The amplitudes `s_q^(1/2)` of the lattice field in the momenta `|q₁|, |q₂| ≤ n`, as a function on `ℤ²`. -/
noncomputable def latAmp {N : ℕ} (n : ℕ) (s : Site N → ℝ) (q : ℤ × ℤ) : ℝ := if q ∈ cube n then Real.sqrt (s (red N q)) else 0

/-- The amplitudes of the continuum field with the momenta `|q₁|, |q₂| ≤ M`. -/
noncomputable def contAmp (L : ℝ) (M : ℕ) (q : ℤ × ℤ) : ℝ := if q ∈ cube M then cc L q else 0

lemma latAmp_neg {N : ℕ} (n : ℕ) {s : Site N → ℝ} (hs : ∀ k, s (-k) = s k) (q : ℤ × ℤ) : latAmp n s (-q) = latAmp n s q := by
  have h1 : red N (-q) = -red N q := Prod.ext (by simp [red]) (by simp [red])
  rw [latAmp, latAmp, h1, hs]; simp only [neg_mem_cube]

lemma contAmp_neg (L : ℝ) (M : ℕ) (q : ℤ × ℤ) : contAmp L M (-q) = contAmp L M q := by
  rw [contAmp, contAmp, cc, cc, show spec L (-q) = spec L q by simp only [spec, psq, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq]]; simp only [neg_mem_cube]

lemma pfield_contAmp (L : ℝ) {M m : ℕ} (h : M ≤ m) (ξ : Noise) (x : ℝ × ℝ) : pfield L m (contAmp L M) ξ x = field L M ξ x := by
  rw [pfield, field, ← Finset.sum_subset (cube_mono h)]
  · exact Finset.sum_congr rfl fun q hq => by rw [contAmp, ite_eq_left hq, cc]
  · intro q _ hq; rw [contAmp, ite_eq_right hq]; ring

lemma cubicTM_eq_contAmp (L : ℝ) {M m : ℕ} (h : M ≤ m) (ξ : Noise) : cubicTM L M ξ = pcubic L m (contAmp L M) ξ := by
  have e2 : pvar L m (contAmp L M) = pvar L M (cc L) := by
    rw [pvar, pvar, ← Finset.sum_subset (cube_mono h)]
    · congr 1; exact Finset.sum_congr rfl fun q hq => by rw [contAmp, ite_eq_left hq]
    · intro q _ hq; rw [contAmp, ite_eq_right hq]; ring
  rw [cubicTM_eq, pcubic, pcubic, e2]
  simp_rw [pfield_contAmp L h]; rfl

end Moments2

/-! #### The coupling of the two fields -/

section Coupling

/-- The sample space of the coupled fields: two families of variables labelled by `ℤ²`. -/
abbrev Noise₂ : Type := (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℝ

/-- All variables are independent and standard normal. -/
noncomputable def noise₂ : Measure Noise₂ := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure noise₂ := by unfold noise₂; infer_instance

/-- The variables themselves. -/
def xi₂ (j : (ℤ × ℤ) ⊕ (ℤ × ℤ)) (ω : Noise₂) : ℝ := ω j

lemma stdNormal_xi₂ : StdNormal xi₂ noise₂ where
  indep := iIndepFun_infinitePi (P := fun _ : (ℤ × ℤ) ⊕ (ℤ × ℤ) => gaussianReal 0 1) (X := fun _ x => x) fun _ => measurable_id
  meas _ := measurable_pi_apply _
  law j := Measure.infinitePi_map_eval (fun _ : (ℤ × ℤ) ⊕ (ℤ × ℤ) => gaussianReal 0 1) j

lemma StdNormal.precomp {Ω κ κ' : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {η : κ → Ω → ℝ} (h : StdNormal η P) {r : κ' → κ} (hr : Function.Injective r) :
    StdNormal (fun k => η (r k)) P := ⟨h.indep.precomp hr, fun _ => h.meas _, fun _ => h.law _⟩

/-- The first family, from which the continuum field is built. -/
def fam₁ (ω : Noise₂) : Noise := fun q => ω (Sum.inl q)

lemma measurable_fam₁ : Measurable fam₁ := Measurable.of_eval fun q => measurable_pi_apply (Sum.inl q)

/-- It has the law of the sample space of the continuum field. -/
lemma map_fam₁ : noise₂.map fam₁ = noise :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : (ℤ × ℤ) ⊕ (ℤ × ℤ) => gaussianReal 0 1) Sum.inl_injective

variable {N : ℕ} [NeZero N]

/-- The variable of a lattice mode: the one of the continuum mode with the same momentum if the momentum lies **inside** the Brillouin zone, `|k₁|, |k₂| < N/2`, and an independent one
of the second family if it lies on the boundary (a component equal to `N/2`, only for even `N`). -/
def zvar (k : Site N) : (ℤ × ℤ) ⊕ (ℤ × ℤ) := if rep k ∈ cube ((N - 1) / 2) then Sum.inl (rep k) else Sum.inr (rep k)

omit [NeZero N] in
lemma zvar_injective : Function.Injective (zvar : Site N → (ℤ × ℤ) ⊕ (ℤ × ℤ)) := fun k l h => by
  rw [zvar, zvar] at h
  split_ifs at h with h1 h2 h2
  · exact rep_injective (Sum.inl_injective h)
  · exact rep_injective (Sum.inr_injective h)

/-- The lattice field, coupled to the continuum field. -/
noncomputable def lfieldC (L : ℝ) (s : Site N → ℝ) (ω : Noise₂) (x : Site N) : ℝ := lin (fun k => xi₂ (zvar k)) Finset.univ (lcoef L s x) ω

/-- Its cubic term `a² ∑_x :φ_a³:`, normal ordering with the variance of the field. -/
noncomputable def lcubicC (L : ℝ) (s : Site N → ℝ) (ω : Noise₂) : ℝ :=
  (L / N) ^ 2 * ∑ x : Site N, (lfieldC L s ω x ^ 3 - 3 * lvar L s * lfieldC L s ω x)

lemma measurable_lfieldC (L : ℝ) (s : Site N → ℝ) : Measurable fun (ω : Noise₂) (x : Site N) => lfieldC L s ω x :=
  Measurable.of_eval fun x => (stdNormal_xi₂.precomp zvar_injective).measurable_lin Finset.univ (lcoef L s x)

/-- **The coupled lattice field has the law of the lattice field.** -/
theorem isGaussianCov_lfieldC (L : ℝ) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) :
    IsGaussianCov (noise₂.map fun (ω : Noise₂) (x : Site N) => lfieldC L s ω x) (specCov L s) where
  isProbabilityMeasure := (Measure.isProbabilityMeasure_map_iff (measurable_lfieldC L s).aemeasurable).2 inferInstance
  charFun_eq t := by
    have h1 : ∀ ω : Noise₂, ∑ x, t x * lfieldC L s ω x = lin (fun k => xi₂ (zvar k)) Finset.univ (fun k => ∑ x, t x * lcoef L s x k) ω := fun ω => by
      simp only [lfieldC, lin, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
    have hc : Continuous fun φ : Site N → ℝ => Complex.exp (Complex.I * ((∑ x, t x * φ x : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x))))
    rw [integral_map (measurable_lfieldC L s).aemeasurable hc.aestronglyMeasurable]
    simp_rw [h1]
    rw [(stdNormal_xi₂.precomp zvar_injective).integral_cexp_lin]
    congr 3
    simp_rw [← dotp_eq_specCov L h0 hs, dotp, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring

lemma lcubicC_eq (L : ℝ) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) (ω : Noise₂) :
    lcubicC L s ω = (L / N) ^ 2 * ∑ x : Site N, herm (fun k => xi₂ (zvar k)) Finset.univ (lcoef L s x) ω := by
  rw [lcubicC]; congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [herm, dotp_self_lcoef L h0 hs, lfieldC]

/-- Coefficients with respect to a larger family of variables. -/
def push {κ κ' : Type*} [DecidableEq κ] [Fintype κ'] (r : κ' → κ) (a : κ' → ℝ) (j : κ) : ℝ := ∑ k, if r k = j then a k else 0

lemma lin_push {Ω κ κ' : Type*} [DecidableEq κ] [Fintype κ'] (η : κ → Ω → ℝ) {T : Finset κ} {r : κ' → κ} (hr : ∀ k, r k ∈ T) (a : κ' → ℝ) (ω : Ω) :
    lin η T (push r a) ω = lin (fun k => η (r k)) Finset.univ a ω := by
  simp only [lin, push, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, hr k, ite_true]

lemma dotp_push {κ κ' : Type*} [DecidableEq κ] [Fintype κ'] {T : Finset κ} {r : κ' → κ} (hr : ∀ k, r k ∈ T) (a : κ' → ℝ) (b : κ → ℝ) :
    dotp T (push r a) b = ∑ k, a k * b (r k) := by
  simp only [dotp, push, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, hr k, ite_true]

lemma push_apply {κ κ' : Type*} [DecidableEq κ] [Fintype κ'] {r : κ' → κ} (hr : Function.Injective r) (a : κ' → ℝ) (k : κ') : push r a (r k) = a k := by
  rw [push, Finset.sum_eq_single k]
  · rw [ite_eq_left rfl]
  · intro l _ hl; exact ite_eq_right fun h => hl (hr h)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma herm_push {Ω κ κ' : Type*} [DecidableEq κ] [Fintype κ'] (η : κ → Ω → ℝ) {T : Finset κ} {r : κ' → κ} (hr : ∀ k, r k ∈ T) (hinj : Function.Injective r) (a : κ' → ℝ) (ω : Ω) :
    herm η T (push r a) ω = herm (fun k => η (r k)) Finset.univ a ω := by
  rw [herm, herm, lin_push η hr, dotp_push hr]
  simp_rw [push_apply hinj]; rfl

end Coupling

/-! #### The identity -/

section Identity

variable {L : ℝ} {N : ℕ} [NeZero N]

/-- The covariance `C_aa` of the lattice field as a function of the difference of two points. -/
noncomputable def covAA (L : ℝ) (s : Site N → ℝ) (x : ℝ × ℝ) : ℝ := (∑ k, s k * wcos L (rep k) x) / L ^ 2

/-- The covariance `C_a0` between the lattice field and the continuum field with cutoff `M`: the momenta inside the Brillouin zone. -/
noncomputable def covA0 (L : ℝ) (s : Site N → ℝ) (M : ℕ) (x : ℝ × ℝ) : ℝ :=
  (∑ k, if rep k ∈ cube ((N - 1) / 2) then (if rep k ∈ cube M then Real.sqrt (s k) * Real.sqrt (spec L (rep k)) * wcos L (rep k) x else 0) else 0) / L ^ 2

/-- The covariance `C_00` of the continuum field with cutoff `M`. -/
noncomputable def cov00 (L : ℝ) (M : ℕ) (x : ℝ × ℝ) : ℝ := (∑ q ∈ cube M, spec L q * wcos L q x) / L ^ 2

lemma two_mul_half_lt (N : ℕ) [NeZero N] : 2 * ((N - 1) / 2) < N := by have := Nat.pos_of_ne_zero (NeZero.ne N); omega

lemma covw_cross (s : Site N → ℝ) (M : ℕ) (x : ℝ × ℝ) : covw L ((N - 1) / 2) (fun q => latAmp ((N - 1) / 2) s q * contAmp L M q) x = covA0 L s M x := by
  rw [covw, covA0, ← sum_rep (two_mul_half_lt N)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : rep k ∈ cube ((N - 1) / 2)
  · rw [ite_eq_left h, ite_eq_left h, latAmp, ite_eq_left h, red_rep, contAmp]
    split_ifs
    · rw [cc]
    · ring
  · rw [ite_eq_right h, ite_eq_right h]

lemma covw_contAmp {m M : ℕ} (h : M ≤ m) (x : ℝ × ℝ) : covw L m (fun q => contAmp L M q * contAmp L M q) x = cov00 L M x := by
  rw [covw, cov00, ← Finset.sum_subset (cube_mono h)]
  · congr 1; exact Finset.sum_congr rfl fun q hq => by rw [contAmp, ite_eq_left hq, ← sq, cc_sq]
  · intro q _ hq; rw [contAmp, ite_eq_right hq]; ring

/-- The coefficients of the continuum field at the point `y` with respect to both families of variables. -/
noncomputable def bvec (L : ℝ) (M : ℕ) (y : ℝ × ℝ) : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℝ := Sum.elim (avec L (contAmp L M) y) fun _ => 0

/-- The scalar product of the coefficients of the two fields. -/
lemma sum_lcoef_bvec (hL : 0 < L) {s : Site N → ℝ} (hs : ∀ k, s (-k) = s k) (M : ℕ) (x : Site N) (y : ℝ × ℝ) :
    ∑ k, lcoef L s x k * bvec L M y (zvar k) = covA0 L s M (pos L x - y) := by
  rw [← covw_cross, ← sum_mode_mode L ((N - 1) / 2) (w := fun q => latAmp ((N - 1) / 2) s q * contAmp L M q) (fun q => by rw [latAmp_neg _ hs, contAmp_neg]),
    ← sum_rep (two_mul_half_lt N)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : rep k ∈ cube ((N - 1) / 2)
  · rw [ite_eq_left h, zvar, ite_eq_left h, bvec, Sum.elim_inl, avec, latAmp, ite_eq_left h, red_rep, lcoef, mode_eq L (rep k) (pos L x), wave_pos hL, red_rep]; ring
  · rw [ite_eq_right h, zvar, ite_eq_right h, bvec, Sum.elim_inr, mul_zero]

/-- A finite set of variables that contains those of both fields. -/
noncomputable def allVar (N : ℕ) [NeZero N] (m : ℕ) : Finset ((ℤ × ℤ) ⊕ (ℤ × ℤ)) := Finset.univ.image (zvar : Site N → _) ∪ (cube m).image Sum.inl

lemma zvar_mem (m : ℕ) (k : Site N) : zvar k ∈ allVar N m := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

lemma lin_bvec {m M : ℕ} (h : M ≤ m) (y : ℝ × ℝ) (ω : Noise₂) : lin xi₂ (allVar N m) (bvec L M y) ω = pfield L m (contAmp L M) (fam₁ ω) y := by
  have h1 : (cube m).image Sum.inl ⊆ allVar N m := Finset.subset_union_right
  rw [lin, ← Finset.sum_subset h1, Finset.sum_image fun a _ b _ h => Sum.inl_injective h, pfield]
  · exact Finset.sum_congr rfl fun q _ => by rw [bvec, Sum.elim_inl, avec, xi₂, fam₁]; ring
  · intro j _ hj
    rcases j with q | q
    · have h2 : q ∉ cube M := fun h3 => hj (Finset.mem_image_of_mem _ (cube_mono h h3))
      rw [bvec, Sum.elim_inl, avec, contAmp, ite_eq_right h2]; ring
    · rw [bvec, Sum.elim_inr, zero_mul]

lemma dotp_bvec {m M : ℕ} (h : M ≤ m) (y y' : ℝ × ℝ) : dotp (allVar N m) (bvec L M y) (bvec L M y') = dotp (cube m) (avec L (contAmp L M) y) (avec L (contAmp L M) y') := by
  have h1 : (cube m).image Sum.inl ⊆ allVar N m := Finset.subset_union_right
  rw [dotp, ← Finset.sum_subset h1, Finset.sum_image fun a _ b _ h => Sum.inl_injective h, dotp]
  · exact Finset.sum_congr rfl fun q _ => by rw [bvec, bvec, Sum.elim_inl, Sum.elim_inl]
  · intro j _ hj
    rcases j with q | q
    · have h2 : q ∉ cube M := fun h3 => hj (Finset.mem_image_of_mem _ (cube_mono h h3))
      rw [bvec, Sum.elim_inl, avec, contAmp, ite_eq_right h2]; ring
    · rw [bvec, Sum.elim_inr, zero_mul]

/-- The cubic term of the continuum field with cutoff as a sum of Hermite polynomials in both families. -/
lemma cubicTM_eq_sum_herm (hL : 0 < L) {m M N' : ℕ} [NeZero N'] (h : M ≤ m) (hm : 3 * m < N') (ω : Noise₂) :
    cubicTM L M (fam₁ ω) = (L / (N' : ℝ)) ^ 2 * ∑ y : Site N', herm xi₂ (allVar N m) (bvec L M (pos L y)) ω := by
  rw [cubicTM_eq_contAmp L h, pcubic, ← (quad_pcubic hL hm (contAmp L M) (fam₁ ω)).eq]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 : dotp (allVar N m) (bvec L M (pos L y)) (bvec L M (pos L y)) = pvar L m (contAmp L M) := by
    rw [dotp_bvec h, dotp_avec L m (contAmp_neg L M) (contAmp_neg L M), sub_self, covw, pvar]; congr 1
    exact Finset.sum_congr rfl fun q _ => by simp [wcos, sq]
  rw [herm, lin_bvec h, h2]; ring

/-- `C_a0` is the covariance between the two fields: `E φ_a(x) φ_0(y) = C_a0(x - y)`. -/
theorem integral_lfieldC_mul_field (hL : 0 < L) {s : Site N → ℝ} (hs : ∀ k, s (-k) = s k) (M : ℕ) (x : Site N) (y : ℝ × ℝ) :
    ∫ ω, lfieldC L s ω x * field L M (fam₁ ω) y ∂noise₂ = covA0 L s M (pos L x - y) := by
  have h1 : ∀ ω, lfieldC L s ω x = lin xi₂ (allVar N M) (push zvar (lcoef L s x)) ω := fun ω => (lin_push xi₂ (zvar_mem M) _ ω).symm
  have h2 : ∀ ω, field L M (fam₁ ω) y = lin xi₂ (allVar N M) (bvec L M y) ω := fun ω => by rw [lin_bvec le_rfl, pfield_contAmp L le_rfl]
  simp_rw [h1, h2]
  rw [stdNormal_xi₂.integral_mul, dotp_push (zvar_mem M), sum_lcoef_bvec hL hs]

/-- The first term of Eq. (4.13) in momentum space: `a² ∑_x C_aa(x)³ = L⁻⁴ (direct + umklapp)`. -/
theorem sum_covAA_cube (hL : 0 < L) {s : Site N → ℝ} (hs : ∀ k, s (-k) = s k) : (L / (N : ℝ)) ^ 2 * ∑ x : Site N, covAA L s (pos L x) ^ 3 = triple s s s / L ^ 4 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 := sum_cube hs
  have h2 : ∀ x y : Site N, ∑ k, s k * (lm k x * lm k y) = L ^ 2 * covAA L s (pos L (x - y)) := fun x y => by
    rw [sum_lm_mul hs, covAA, mul_div_cancel₀ _ (by positivity)]
    exact Finset.sum_congr rfl fun k _ => by rw [wcos_pos hL, red_rep]
  simp_rw [h2] at h1
  have h3 : ∀ x : Site N, ∑ y : Site N, (L ^ 2 * covAA L s (pos L (x - y))) ^ 3 = L ^ 6 * ∑ z : Site N, covAA L s (pos L z) ^ 3 := fun x => by
    refine (sum_sub_left (fun z : Site N => (L ^ 2 * covAA L s (pos L z)) ^ 3) x).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl fun x _ => h3 x, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card] at h1
  push_cast at h1
  have h4 : L ^ 6 * ∑ z : Site N, covAA L s (pos L z) ^ 3 = (N : ℝ) ^ 2 * triple s s s := by
    have h5 : (N : ℝ) ^ 2 ≠ 0 := by positivity
    refine mul_left_cancel₀ h5 ?_
    linear_combination h1
  field_simp
  linear_combination h4

/-- **Eq. (4.13), for every number `N` of lattice points per direction.** Even spectrum `s ≥ 0` on the lattice; continuum field with the momenta `|q₁|, |q₂| ≤ M`. The two fields have the same
Gaussian coefficients for the momenta inside the Brillouin zone and independent ones for all others (`zvar`). Normal ordering with the variance of each field. Then
`E (a² ∑:φ_a³: - ∫:φ_0³:)² = 6 L² [a² ∑_x C_aa(x)³ - 2 ∫ C_a0(x)³ d²x + ∫ C_00(x)³ d²x]`. -/
theorem variance_identity (hL : 0 < L) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) (M : ℕ) :
    ∫ ω, (lcubicC L s ω - cubicTM L M (fam₁ ω)) ^ 2 ∂noise₂ =
      6 * L ^ 2 * ((L / (N : ℝ)) ^ 2 * ∑ x : Site N, covAA L s (pos L x) ^ 3 - 2 * (∫ x in box L, covA0 L s M x ^ 3) + ∫ x in box L, cov00 L M x ^ 3) := by
  set n := (N - 1) / 2 with hn
  set m := max n M with hm
  have hnm : n ≤ m := le_max_left n M
  have hMm : M ≤ m := le_max_right n M
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have eb := contAmp_neg L M
  -- a common finer lattice
  set j := 3 * m + 1 with hj
  have hNj : NeZero (N * j) := ⟨Nat.mul_ne_zero (NeZero.ne N) (by rw [hj]; omega)⟩
  have hNj0 : ((N * j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hNj.ne
  have hfine : 3 * m < N * j := by
    have h1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
    rw [hj]; nlinarith
  set A : Site N → (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℝ := fun x => push zvar (lcoef L s x) with hA
  set Bv : Site (N * j) → (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℝ := fun y => bvec L M (pos L y) with hBv
  set XA : Noise₂ → ℝ := fun ω => ∑ x : Site N, herm xi₂ (allVar N m) (A x) ω with hXA
  set XB : Noise₂ → ℝ := fun ω => ∑ y : Site (N * j), herm xi₂ (allVar N m) (Bv y) ω with hXB
  obtain ⟨i1, e1⟩ := stdNormal_xi₂.integral_sum_herm_mul (allVar N m) Finset.univ Finset.univ A A
  obtain ⟨i2, e2⟩ := stdNormal_xi₂.integral_sum_herm_mul (allVar N m) Finset.univ Finset.univ A Bv
  obtain ⟨i3, e3⟩ := stdNormal_xi₂.integral_sum_herm_mul (allVar N m) Finset.univ Finset.univ Bv Bv
  have h1 : ∀ ω, lcubicC L s ω = (L / (N : ℝ)) ^ 2 * XA ω := fun ω => by
    rw [lcubicC_eq L h0 hs, hXA]; congr 1
    exact Finset.sum_congr rfl fun x _ => (herm_push xi₂ (zvar_mem m) zvar_injective _ ω).symm
  have h2 : ∀ ω, cubicTM L M (fam₁ ω) = (L / ((N * j : ℕ) : ℝ)) ^ 2 * XB ω := fun ω => cubicTM_eq_sum_herm (N := N) hL hMm hfine ω
  have h3 : ∀ ω, (lcubicC L s ω - cubicTM L M (fam₁ ω)) ^ 2 =
      (L / (N : ℝ)) ^ 4 * (XA ω * XA ω) - 2 * (L / (N : ℝ)) ^ 2 * (L / ((N * j : ℕ) : ℝ)) ^ 2 * (XA ω * XB ω) + (L / ((N * j : ℕ) : ℝ)) ^ 4 * (XB ω * XB ω) := fun ω => by
    rw [h1, h2]; ring
  -- the three double sums
  have s1 : ∑ x : Site N, ∑ y : Site N, dotp (allVar N m) (A x) (A y) ^ 3 = (N : ℝ) ^ 4 * triple s s s / L ^ 6 := by
    have h4 : ∀ x y : Site N, dotp (allVar N m) (A x) (A y) = (∑ k, s k * (lm k x * lm k y)) / L ^ 2 := fun x y => by
      rw [hA]; dsimp only
      rw [dotp_push (zvar_mem m), ← dotp_lcoef L (fun k => Real.mul_self_sqrt (h0 k)), dotp]
      exact Finset.sum_congr rfl fun k _ => by rw [push_apply zvar_injective]
    simp_rw [h4, div_pow, ← Finset.sum_div]
    rw [sum_cube hs]; congr 1; ring
  have s2 : (L / ((N * j : ℕ) : ℝ)) ^ 2 * ∑ x : Site N, ∑ y : Site (N * j), dotp (allVar N m) (A x) (Bv y) ^ 3 = (N : ℝ) ^ 2 * ∫ x in box L, covA0 L s M x ^ 3 := by
    have h4 : ∀ (x : Site N) (y : Site (N * j)), dotp (allVar N m) (A x) (Bv y) = covw L n (fun q => latAmp n s q * contAmp L M q) (pos L x - pos L y) := fun x y => by
      rw [hA, hBv]; dsimp only
      rw [dotp_push (zvar_mem m), sum_lcoef_bvec hL hs, ← covw_cross]
    have h5 : ∀ x : Site N, ∑ y : Site (N * j), covw L n (fun q => latAmp n s q * contAmp L M q) (pos L x - pos L y) ^ 3 =
        ∑ z : Site (N * j), covw L n (fun q => latAmp n s q * contAmp L M q) (pos L z) ^ 3 := fun x => by
      obtain ⟨x', hx'⟩ := exists_fine hL j x
      exact sum_covw_sub hL n _ hx'
    have h6 := (quad_covw_cube hL (N := N * j) (m := n) (by omega) (w := fun q => latAmp n s q * contAmp L M q) fun q => by rw [latAmp_neg n hs, eb]).eq
    simp_rw [h4]
    rw [Finset.sum_congr rfl fun x _ => h5 x, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card, mul_left_comm, h6]
    simp_rw [hn, covw_cross]
    push_cast; ring
  have s3 : (L / ((N * j : ℕ) : ℝ)) ^ 2 * ∑ x : Site (N * j), ∑ y : Site (N * j), dotp (allVar N m) (Bv x) (Bv y) ^ 3 = ((N * j : ℕ) : ℝ) ^ 2 * ∫ x in box L, cov00 L M x ^ 3 := by
    have h4 : ∀ x y : Site (N * j), dotp (allVar N m) (Bv x) (Bv y) = covw L m (fun q => contAmp L M q * contAmp L M q) (pos L x - pos L y) := fun x y => by
      rw [hBv]; dsimp only
      rw [dotp_bvec hMm, dotp_avec L m eb eb]
    have h6 := (quad_covw_cube hL (N := N * j) (m := m) hfine (w := fun q => contAmp L M q * contAmp L M q) fun q => by rw [eb]).eq
    simp_rw [h4]
    rw [Finset.sum_congr rfl fun x _ => sum_covw_sub hL m (fun q => contAmp L M q * contAmp L M q) (p := pos L x) (x := x) fun q => ec_red hL q x, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_prod, ZMod.card, mul_left_comm, h6]
    simp_rw [covw_contAmp hMm]
    push_cast; ring
  -- the integral
  have j1 : Integrable (fun ω => (L / (N : ℝ)) ^ 4 * (XA ω * XA ω)) noise₂ := i1.const_mul _
  have j2 : Integrable (fun ω => 2 * (L / (N : ℝ)) ^ 2 * (L / ((N * j : ℕ) : ℝ)) ^ 2 * (XA ω * XB ω)) noise₂ := i2.const_mul _
  have j3 : Integrable (fun ω => (L / ((N * j : ℕ) : ℝ)) ^ 4 * (XB ω * XB ω)) noise₂ := i3.const_mul _
  have j12 : Integrable (fun ω => (L / (N : ℝ)) ^ 4 * (XA ω * XA ω) - 2 * (L / (N : ℝ)) ^ 2 * (L / ((N * j : ℕ) : ℝ)) ^ 2 * (XA ω * XB ω)) noise₂ := j1.sub j2
  have f1 : ∫ ω, XA ω * XA ω ∂noise₂ = 6 * ((N : ℝ) ^ 4 * triple s s s / L ^ 6) := by rw [← s1]; exact e1
  have f2 : (L / ((N * j : ℕ) : ℝ)) ^ 2 * ∫ ω, XA ω * XB ω ∂noise₂ = 6 * ((N : ℝ) ^ 2 * ∫ x in box L, covA0 L s M x ^ 3) := by
    rw [← s2, show ∫ ω, XA ω * XB ω ∂noise₂ = _ from e2]; ring
  have f3 : (L / ((N * j : ℕ) : ℝ)) ^ 2 * ∫ ω, XB ω * XB ω ∂noise₂ = 6 * (((N * j : ℕ) : ℝ) ^ 2 * ∫ x in box L, cov00 L M x ^ 3) := by
    rw [← s3, show ∫ ω, XB ω * XB ω ∂noise₂ = _ from e3]; ring
  simp_rw [h3]
  rw [integral_add j12 j3, integral_sub j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, sum_covAA_cube hL hs, f1]
  have f4 : 2 * (L / (N : ℝ)) ^ 2 * (L / ((N * j : ℕ) : ℝ)) ^ 2 * ∫ ω, XA ω * XB ω ∂noise₂ = 2 * (L / (N : ℝ)) ^ 2 * (6 * ((N : ℝ) ^ 2 * ∫ x in box L, covA0 L s M x ^ 3)) := by
    rw [← f2]; ring
  have f5 : (L / ((N * j : ℕ) : ℝ)) ^ 4 * ∫ ω, XB ω * XB ω ∂noise₂ = (L / ((N * j : ℕ) : ℝ)) ^ 2 * (6 * (((N * j : ℕ) : ℝ) ^ 2 * ∫ x in box L, cov00 L M x ^ 3)) := by
    rw [← f3]; ring
  rw [f4, f5]
  field_simp

end Identity

end TorusField

/-! ### The variance (4.13) of the difference of the cubic terms tends to zero -/

namespace TorusField

section Convergence

variable {L : ℝ}

/-- The second moment of a random variable of the continuum field on the sample space of both fields. -/
lemma measurePreserving_fam₁ : MeasurePreserving fam₁ noise₂ noise := ⟨measurable_fam₁, map_fam₁⟩

lemma memLp_comp_fam₁ {f : Noise → ℝ} (hf : MemLp f 2 noise) : MemLp (fun ω => f (fam₁ ω)) 2 noise₂ := hf.comp_measurePreserving measurePreserving_fam₁

lemma eLpNorm_comp_fam₁ {f : Noise → ℝ} (hf : MemLp f 2 noise) : eLpNorm (fun ω => f (fam₁ ω)) 2 noise₂ = eLpNorm f 2 noise :=
  eLpNorm_comp_measurePreserving hf.aestronglyMeasurable measurePreserving_fam₁

lemma toReal_eLpNorm_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) : (eLpNorm f 2 P).toReal ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  have h1 : (eLpNorm f 2 P).toReal = Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]; simp
  rw [h1, Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)]
  simp_rw [Real.norm_eq_abs, sq_abs]

/-- If `Y_i → Y` in `L²`, then `E (X - Y_i)² → E (X - Y)²`. -/
lemma tendsto_integral_sub_sq {Ω α : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {l : Filter α} {X Y : Ω → ℝ} {Yi : α → Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hYi : ∀ i, MemLp (Yi i) 2 P) (h : Tendsto (fun i => eLpNorm (Yi i - Y) 2 P) l (𝓝 0)) : Tendsto (fun i => ∫ ω, (X ω - Yi i ω) ^ 2 ∂P) l (𝓝 (∫ ω, (X ω - Y ω) ^ 2 ∂P)) := by
  have h1 : Tendsto (fun i => (eLpNorm (X - Yi i) 2 P).toReal) l (𝓝 (eLpNorm (X - Y) 2 P).toReal) := by
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h2
    have f1 := (hX.sub (hYi i)).ne
    have f2 := (hX.sub hY).ne
    have f3 := ((hYi i).sub hY).ne
    have h3 : eLpNorm (X - Yi i) 2 P ≤ eLpNorm (X - Y) 2 P + eLpNorm (Yi i - Y) 2 P := by
      have h4 : X - Yi i = (X - Y) + -(Yi i - Y) := by abel
      rw [h4]; refine (eLpNorm_add_le one_le_two).trans (le_of_eq ?_); rw [eLpNorm_neg]
    have h5 : eLpNorm (X - Y) 2 P ≤ eLpNorm (X - Yi i) 2 P + eLpNorm (Yi i - Y) 2 P := by
      have h4 : X - Y = (X - Yi i) + (Yi i - Y) := by abel
      rw [h4]; exact eLpNorm_add_le one_le_two
    have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f2, f3⟩) h3
    have h7 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, f3⟩) h5
    rw [ENNReal.toReal_add f2 f3] at h6
    rw [ENNReal.toReal_add f1 f3] at h7
    rw [Real.norm_eq_abs, abs_le, Function.comp_apply]
    exact ⟨by linarith, by linarith⟩
  have h2 := h1.pow 2
  rw [toReal_eLpNorm_sq (hX.sub hY)] at h2
  exact h2.congr fun i => toReal_eLpNorm_sq (hX.sub (hYi i))

variable {N : ℕ} [NeZero N]

lemma memLp_lcubicC (L : ℝ) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) : MemLp (lcubicC L s) 2 noise₂ := by
  have h1 : lcubicC L s = fun ω => (L / N) ^ 2 * ∑ x : Site N, herm (fun k => xi₂ (zvar k)) Finset.univ (lcoef L s x) ω := funext fun ω => lcubicC_eq L h0 hs ω
  rw [h1]
  exact (memLp_finsetSum _ fun x _ => (stdNormal_xi₂.precomp zvar_injective).memLp_herm _ _).const_mul _

/-- **Eq. (4.13) without cutoff**: its right side converges for `M → ∞`, and the limit is `E (a² ∑:φ_a³: - ∫:φ³:)²` with the cubic term of the continuum. -/
theorem variance_identity_limit (hL : 0 < L) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) :
    Tendsto (fun M => 6 * L ^ 2 * ((L / (N : ℝ)) ^ 2 * ∑ x : Site N, covAA L s (pos L x) ^ 3 - 2 * (∫ x in box L, covA0 L s M x ^ 3) + ∫ x in box L, cov00 L M x ^ 3)) atTop
      (𝓝 (∫ ω, (lcubicC L s ω - cubicT L (fam₁ ω)) ^ 2 ∂noise₂)) := by
  simp_rw [← variance_identity hL h0 hs]
  obtain ⟨c1, c2⟩ := cubicT_spec hL
  refine tendsto_integral_sub_sq (memLp_lcubicC L h0 hs) (memLp_comp_fam₁ c1) (fun M => memLp_comp_fam₁ (memLp_cubicTM hL M)) (c2.congr fun M => ?_)
  exact (eLpNorm_comp_fam₁ ((memLp_cubicTM hL M).sub c1)).symm

end Convergence

/-! #### The three terms of Eq. (4.13) as convolutions at momentum zero -/

section ThreeTerms

variable {L : ℝ}

lemma red_neg (N : ℕ) (q : ℤ × ℤ) : red N (-q) = -red N q := Prod.ext (by simp [red]) (by simp [red])

lemma sup_neg (q : ℤ × ℤ) : sup (-q) = sup q := by rw [sup, sup, Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg, Int.natAbs_neg]

/-- Inside the Brillouin zone the representative of `-k` is the negative one. -/
lemma rep_neg_of_lt {N : ℕ} [NeZero N] {k : Site N} (h : 2 * sup (rep k) < N) : rep (-k) = -rep k := by
  have h1 : -k = red N (-rep k) := by rw [red_neg, red_rep]
  rw [h1, rep_red (by rwa [sup_neg])]

lemma cut_rep_neg {N : ℕ} [NeZero N] {m : ℕ} (hm : 2 * m < N) {w : ℤ × ℤ → ℝ} (hw : ∀ q, w (-q) = w q) (k : Site N) : cut m (fun k => w (rep k)) (-k) = cut m (fun k => w (rep k)) k := by
  by_cases h : rep k ∈ cube m
  · have h1 : rep (-k) = -rep k := rep_neg_of_lt (by have := mem_cube.1 h; omega)
    rw [cut, cut, h1, hw]; simp only [neg_mem_cube]
  · have h1 : rep (-k) ∉ cube m := by rwa [mem_cube, sup_rep_neg, ← mem_cube]
    rw [cut, cut, ite_eq_right h, ite_eq_right h1]

/-- `∫ C(x)³ d²x` over the torus for the covariance `C(x) = L⁻² ∑_q w_q cos (p_q·x)` with the momenta `|q₁|, |q₂| ≤ m`. -/
noncomputable def cubeInt (L : ℝ) (m : ℕ) (w : ℤ × ℤ → ℝ) : ℝ := ∫ x in box L, covw L m w x ^ 3

/-- **`∫ C(x)³ d²x` for a covariance with finitely many momenta is a convolution of its three Fourier sequences, taken at momentum zero.** (On a lattice with more than `3 m` points per side there are no umklapp
processes for the momenta `|q₁|, |q₂| ≤ m`.) -/
theorem integral_covw_cube (hL : 0 < L) {m N : ℕ} [NeZero N] (hm : 3 * m < N) {w : ℤ × ℤ → ℝ} (hw : ∀ q, w (-q) = w q) :
    cubeInt L m w = triple (cut m fun k : Site N => w (rep k)) (cut m fun k : Site N => w (rep k)) (cut m fun k : Site N => w (rep k)) / L ^ 4 := by
  rw [cubeInt, ← sum_covAA_cube hL (cut_rep_neg (by omega) hw), ← (quad_covw_cube hL hm hw).eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [covw, covAA, ← sum_rep (N := N) (M := m) (by omega)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [cut]; split_ifs <;> simp

lemma triple_mono {N : ℕ} [NeZero N] {f h : Site N → ℝ} (hf : ∀ k, 0 ≤ f k) (hfh : ∀ k, f k ≤ h k) : triple f f f ≤ triple h h h :=
  Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => mul_le_mul (mul_le_mul (hfh k) (hfh l) (hf l) ((hf k).trans (hfh k))) (hfh _) (hf _) (mul_nonneg ((hf k).trans (hfh k)) ((hf l).trans (hfh l)))

lemma cut_cut {N : ℕ} {m M : ℕ} (h : m ≤ M) (s : Site N → ℝ) : cut m (cut M s) = cut m s := by
  ext k; rw [cut, cut, cut]
  by_cases h1 : rep k ∈ cube m
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (cube_mono h h1)]
  · rw [ite_eq_right h1, ite_eq_right h1]

/-- More momenta make the term larger, if the Fourier coefficients are nonnegative. -/
lemma integral_covw_cube_mono (hL : 0 < L) {m M : ℕ} (h : m ≤ M) {w : ℤ × ℤ → ℝ} (hw : ∀ q, w (-q) = w q) (h0 : ∀ q, 0 ≤ w q) : cubeInt L m w ≤ cubeInt L M w := by
  rw [integral_covw_cube hL (N := 3 * M + 1) (by omega) hw, integral_covw_cube hL (N := 3 * M + 1) (by omega) hw]
  refine div_le_div_of_nonneg_right (triple_mono (cut_nonneg (fun k => h0 _) m) fun k => ?_) (by positivity)
  rw [cut, cut]
  by_cases h1 : rep k ∈ cube m
  · rw [ite_eq_left h1, ite_eq_left (cube_mono h h1)]
  · rw [ite_eq_right h1]; split_ifs; exacts [h0 _, le_rfl]

/-- **Large momenta contribute little** (inequality of Young): uniformly for all sequences `0 ≤ w ≤ K/(|p|² + 1)` and all larger cutoffs `M`. -/
theorem integral_covw_cube_le (hL : 0 < L) {K : ℝ} (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ M, m ≤ M → ∀ w : ℤ × ℤ → ℝ, (∀ q, w (-q) = w q) → (∀ q, 0 ≤ w q) → (∀ q, w q ≤ K * spec L q) →
      cubeInt L M w ≤ cubeInt L m w + ε := by
  obtain ⟨m₀, h1⟩ := triple_sub_cut_le hL hK (ε := ε * L ^ 4) (by positivity)
  refine ⟨m₀, fun m hm M hM w hw h0 hwK => ?_⟩
  have h2 := h1 m hm (3 * M + 1) (cut M fun k => w (rep k)) (cut_nonneg (fun k => h0 _) M) fun k => by
    rw [cut]; split_ifs
    · exact hwK _
    · exact mul_nonneg hK (spec_pos L _).le
  rw [cut_cut hM] at h2
  rw [integral_covw_cube hL (N := 3 * M + 1) (by omega) hw, integral_covw_cube hL (N := 3 * M + 1) (by omega) hw, div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- For a fixed finite set of momenta the term depends continuously on the Fourier coefficients. -/
lemma tendsto_integral_covw_cube (hL : 0 < L) {α : Type*} {l : Filter α} (m : ℕ) {w : α → ℤ × ℤ → ℝ} {w' : ℤ × ℤ → ℝ} (hw : ∀ i q, w i (-q) = w i q) (hw' : ∀ q, w' (-q) = w' q)
    (h : ∀ q, Tendsto (fun i => w i q) l (𝓝 (w' q))) : Tendsto (fun i => cubeInt L m (w i)) l (𝓝 (cubeInt L m w')) := by
  have e1 : ∀ {w : ℤ × ℤ → ℝ}, (∀ q, w (-q) = w q) → cubeInt L m w = (L / ((3 * m + 1 : ℕ) : ℝ)) ^ 2 * ∑ x : Site (3 * m + 1), covw L m w (pos L x) ^ 3 := fun {w} hw =>
    (quad_covw_cube hL (N := 3 * m + 1) (m := m) (by omega) hw).eq.symm
  simp_rw [e1 (hw _)]
  rw [e1 hw']
  refine (tendsto_finsetSum _ fun x _ => Tendsto.pow ?_ 3).const_mul _
  exact (tendsto_finsetSum _ fun q _ => (h q).mul_const _).div_const _

lemma covw_congr {m : ℕ} {w w' : ℤ × ℤ → ℝ} (h : ∀ q ∈ cube m, w q = w' q) (x : ℝ × ℝ) : covw L m w x = covw L m w' x := by
  rw [covw, covw]; congr 1; exact Finset.sum_congr rfl fun q hq => by rw [h q hq]

lemma spec_neg (L : ℝ) (q : ℤ × ℤ) : spec L (-q) = spec L q := by simp only [spec, psq, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq]

variable {N : ℕ} [NeZero N]

/-- **The variance (4.13) up to large momenta.** Let the momenta `|q₁|, |q₂| > m` contribute at most `δ` to the first and to the third term. The second term enters with a negative sign and is nonnegative, so that its
large momenta may be omitted. -/
theorem variance_le (hL : 0 < L) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) {m M : ℕ} (hmN : 3 * m < N) (hmM : m ≤ M) {δ : ℝ}
    (h1 : triple s s s - triple (cut m s) (cut m s) (cut m s) ≤ δ * L ^ 4) (h3 : cubeInt L M (spec L) ≤ cubeInt L m (spec L) + δ) :
    ∫ ω, (lcubicC L s ω - cubicTM L M (fam₁ ω)) ^ 2 ∂noise₂ ≤
      6 * L ^ 2 * (cubeInt L m (fun q => s (red N q)) - 2 * cubeInt L m (fun q => Real.sqrt (s (red N q)) * cc L q) +
        cubeInt L m (spec L) + 2 * δ) := by
  have hL4 : (0 : ℝ) < L ^ 4 := by positivity
  rw [variance_identity hL h0 hs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- the first term, umklapp processes included
  have t1 : (L / (N : ℝ)) ^ 2 * ∑ x : Site N, covAA L s (pos L x) ^ 3 ≤ cubeInt L m (fun q => s (red N q)) + δ := by
    rw [sum_covAA_cube hL hs, integral_covw_cube hL hmN fun q => by rw [red_neg, hs]]
    simp only [red_rep]
    rw [div_add' _ _ _ hL4.ne']
    exact div_le_div_of_nonneg_right (by linarith) hL4.le
  -- the second term
  have hneg : ∀ q, latAmp ((N - 1) / 2) s (-q) * contAmp L M (-q) = latAmp ((N - 1) / 2) s q * contAmp L M q := fun q => by rw [latAmp_neg _ hs, contAmp_neg]
  have t2 : cubeInt L m (fun q => Real.sqrt (s (red N q)) * cc L q) ≤ ∫ x in box L, covA0 L s M x ^ 3 := by
    simp_rw [← covw_cross]
    have hmn : m ≤ (N - 1) / 2 := by omega
    refine le_trans (le_of_eq ?_) (integral_covw_cube_mono hL hmn hneg fun q => mul_nonneg ?_ ?_)
    · rw [cubeInt, cubeInt]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [covw_congr fun q hq => ?_]
      rw [latAmp, contAmp, ite_eq_left (cube_mono hmn hq), ite_eq_left (cube_mono hmM hq)]
    · rw [latAmp]; split_ifs; exacts [Real.sqrt_nonneg _, le_rfl]
    · rw [contAmp]; split_ifs; exacts [cc_nonneg L _, le_rfl]
  -- the third term
  have t3 : ∫ x in box L, cov00 L M x ^ 3 ≤ cubeInt L m (spec L) + δ := h3
  linarith

end ThreeTerms

section Limit3

variable {L : ℝ} {α : Type*} {l : Filter α}

/-- **The variance (4.13) tends to zero**: the cubic term of the lattice field converges in `L²` to the cubic term of the continuum field with the same Gaussian coefficients. Any even spectra
`0 ≤ s_i ≤ K/(|p|² + 1)` that converge to `1/(|p_k|² + 1)` for every fixed momentum; `N_i → ∞` points per direction, even or odd.

Proof: Eq. (4.13). Its three terms are convolutions of sequences that are at most a constant times `1/(|p|² + 1)`, a sequence in `ℓ^(3/2)`. By the inequality of Young large momenta contribute little, uniformly in the
lattice (`triple_sub_cut_le`, `integral_covw_cube_le`). For the other momenta the three terms have the same limit (`tendsto_integral_covw_cube`). -/
theorem tendsto_variance (hL : 0 < L) {N : α → ℕ} [∀ i, NeZero (N i)] (hN : Tendsto N l atTop) {s : ∀ i, Site (N i) → ℝ} (hs0 : ∀ i k, 0 ≤ s i k) (hse : ∀ i k, s i (-k) = s i k)
    {K : ℝ} (hK : 0 ≤ K) (hsK : ∀ᶠ i in l, ∀ k, s i k ≤ K * spec L (rep k)) (hs : ∀ k : ℤ × ℤ, Tendsto (fun i => s i (red (N i) k)) l (𝓝 (spec L k))) :
    Tendsto (fun i => ∫ ω, (lcubicC L (s i) ω - cubicT L (fam₁ ω)) ^ 2 ∂noise₂) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (6 * L ^ 2) / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  -- large momenta
  obtain ⟨m₁, hm₁⟩ := triple_sub_cut_le hL hK (ε := δ * L ^ 4) (by positivity)
  obtain ⟨m₂, hm₂⟩ := integral_covw_cube_le hL zero_le_one hδ0
  set m := max m₁ m₂ with hm
  -- the other momenta: the three terms have the same limit
  have e1 : ∀ i q, s i (red (N i) (-q)) = s i (red (N i) q) := fun i q => by rw [red_neg, hse]
  have e2 : ∀ q, cc L (-q) = cc L q := fun q => by rw [cc, cc, spec_neg]
  have hsq : ∀ q, Tendsto (fun i => Real.sqrt (s i (red (N i) q))) l (𝓝 (cc L q)) := fun q => (Real.continuous_sqrt.tendsto _).comp (hs q)
  have a1 := tendsto_integral_covw_cube hL m e1 (spec_neg L) hs
  have a2 := tendsto_integral_covw_cube hL m (w := fun i q => Real.sqrt (s i (red (N i) q)) * cc L q) (w' := spec L) (fun i q => by rw [e1, e2]) (spec_neg L) fun q => by
    have h1 := (hsq q).mul_const (cc L q)
    rwa [← sq, cc_sq] at h1
  have a3 : Tendsto (fun i => cubeInt L m (fun q => s i (red (N i) q)) - 2 * cubeInt L m (fun q => Real.sqrt (s i (red (N i) q)) * cc L q) +
      cubeInt L m (spec L)) l (𝓝 0) := by
    have h1 := (a1.sub (a2.const_mul 2)).add_const (cubeInt L m (spec L))
    have h2 : cubeInt L m (spec L) - 2 * cubeInt L m (spec L) + cubeInt L m (spec L) = 0 := by ring
    rwa [h2] at h1
  filter_upwards [a3.eventually (gt_mem_nhds hδ0), hsK, hN.eventually (eventually_gt_atTop (3 * m))] with i b1 b2 b3
  -- all cutoffs `M ≥ m` in the continuum, then `M → ∞`
  have b4 : ∫ ω, (lcubicC L (s i) ω - cubicT L (fam₁ ω)) ^ 2 ∂noise₂ ≤ 6 * L ^ 2 * (3 * δ) := by
    refine le_of_tendsto (variance_identity_limit hL (hs0 i) (hse i)) ?_
    filter_upwards [eventually_ge_atTop m] with M hM
    rw [← variance_identity hL (hs0 i) (hse i)]
    refine (variance_le hL (hs0 i) (hse i) b3 hM (hm₁ m (le_max_left _ _) (N i) (s i) (hs0 i) b2)
      (hm₂ m (le_max_right _ _) M hM (spec L) (spec_neg L) (fun q => (spec_pos L q).le) fun q => by rw [one_mul])).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have b5 : 6 * L ^ 2 * (3 * δ) < ε := by
    have h1 : 6 * L ^ 2 * (3 * δ) = 3 / 4 * ε := by rw [hδ]; field_simp
    rw [h1]; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
  exact b4.trans_lt b5

end Limit3

end TorusField

/-! ### The lattice Laplacian; umklapp processes -/

namespace TorusField

/-! #### The lattice Laplacian -/

section Laplacian

/-- The spectrum `1/(k̂² + 1)` of the lattice Laplacian with mass one, `k̂² = (4/a²) [sin² (π k₁/N) + sin² (π k₂/N)]`, `a = L/N`. -/
noncomputable def lapSpec (L : ℝ) {N : ℕ} (k : Site N) : ℝ :=
  (4 * (N / L) ^ 2 * (Real.sin (Real.pi * k.1.valMinAbs / N) ^ 2 + Real.sin (Real.pi * k.2.valMinAbs / N) ^ 2) + 1)⁻¹

lemma lapSpec_nonneg (L : ℝ) {N : ℕ} (k : Site N) : 0 ≤ lapSpec L k := by unfold lapSpec; positivity

lemma lapSpec_neg (L : ℝ) {N : ℕ} (k : Site N) : lapSpec L (-k) = lapSpec L k := by
  have h1 : ∀ a : ZMod N, Real.sin (Real.pi * ((-a).valMinAbs : ℤ) / N) ^ 2 = Real.sin (Real.pi * (a.valMinAbs : ℤ) / N) ^ 2 := fun a => by
    rcases Int.natAbs_eq_natAbs_iff.1 (ZMod.natAbs_valMinAbs_neg a) with h | h
    · rw [h]
    · rw [h]
      have h2 : Real.pi * ((-a.valMinAbs : ℤ) : ℝ) / N = -(Real.pi * (a.valMinAbs : ℤ) / N) := by push_cast; ring
      rw [h2, Real.sin_neg, neg_sq]
  rw [lapSpec, lapSpec, Prod.fst_neg, Prod.snd_neg, h1, h1]

/-- `N |sin (π n/N)| ≥ 2 |n|` for `|n| ≤ N/2`. -/
lemma sin_sq_ge {N : ℕ} [NeZero N] (a : ZMod N) : 4 * (a.valMinAbs : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * Real.sin (Real.pi * a.valMinAbs / N) ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpi := Real.pi_pos
  set n : ℝ := |(a.valMinAbs : ℝ)| with hn
  have h1 : n ≤ N / 2 := by
    have h2 := ZMod.natAbs_valMinAbs_le a
    have h3 : (a.valMinAbs.natAbs : ℝ) ≤ N / 2 := by
      rw [le_div_iff₀ two_pos]; exact_mod_cast (Nat.le_div_iff_mul_le two_pos).1 h2
    rwa [Nat.cast_natAbs, Int.cast_abs] at h3
  have h2 : Real.sin (Real.pi * a.valMinAbs / N) ^ 2 = Real.sin (Real.pi * n / N) ^ 2 := by
    rcases abs_choice (a.valMinAbs : ℝ) with h | h
    · rw [hn, h]
    · rw [hn, h, mul_neg, neg_div, Real.sin_neg, neg_sq]
  have h3 : 2 / Real.pi * (Real.pi * n / N) ≤ Real.sin (Real.pi * n / N) :=
    Real.mul_le_sin (by positivity) (by rw [div_le_div_iff₀ hN two_pos]; nlinarith)
  have h4 : 2 / Real.pi * (Real.pi * n / N) = 2 * n / N := by field_simp
  rw [h4] at h3
  have h5 : (2 * n / N) ^ 2 ≤ Real.sin (Real.pi * n / N) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have h6 : (a.valMinAbs : ℝ) ^ 2 = n ^ 2 := (sq_abs _).symm
  rw [h2, h6]
  calc 4 * n ^ 2 = (N : ℝ) ^ 2 * (2 * n / N) ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr

/-- `1/(k̂² + 1) ≤ π²/(|p_k|² + 1)`, uniformly in the number of points and for sides `L' ≤ 2 L`. -/
lemma lapSpec_le {L L' : ℝ} (hL : 0 < L) (hL' : 0 < L') (h : L' ≤ 2 * L) {N : ℕ} [NeZero N] (k : Site N) :
    lapSpec L' k ≤ Real.pi ^ 2 * spec L (rep k) := by
  have hpi := Real.pi_pos
  have hpi1 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have h1 := sin_sq_ge k.1
  have h2 := sin_sq_ge k.2
  set r : ℝ := (k.1.valMinAbs : ℝ) ^ 2 + (k.2.valMinAbs : ℝ) ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have h3 : psq L (rep k) = (2 * Real.pi / L) ^ 2 * r := rfl
  have h4 : 4 * r / L ^ 2 ≤ 4 * ((N : ℝ) / L') ^ 2 * (Real.sin (Real.pi * k.1.valMinAbs / N) ^ 2 + Real.sin (Real.pi * k.2.valMinAbs / N) ^ 2) := by
    have h5 : 4 * r ≤ (N : ℝ) ^ 2 * (Real.sin (Real.pi * k.1.valMinAbs / N) ^ 2 + Real.sin (Real.pi * k.2.valMinAbs / N) ^ 2) := by rw [hr]; linarith
    have h6 : L' ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    calc 4 * r / L ^ 2 = 4 * (4 * r) / (4 * L ^ 2) := by field_simp
      _ ≤ 4 * (4 * r) / L' ^ 2 := by gcongr
      _ ≤ 4 * ((N : ℝ) ^ 2 * (Real.sin (Real.pi * k.1.valMinAbs / N) ^ 2 + Real.sin (Real.pi * k.2.valMinAbs / N) ^ 2)) / L' ^ 2 := by gcongr
      _ = _ := by field_simp
  have h7 : 0 < psq L (rep k) + 1 := by have := psq_nonneg L (rep k); linarith
  rw [lapSpec, spec, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) h7, one_mul]
  have h8 : Real.pi ^ 2 * (4 * r / L ^ 2) = psq L (rep k) := by rw [h3]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg Real.pi)]

lemma tendsto_mul_sin {α : Type*} {l : Filter α} {N : α → ℕ} (hN : Tendsto N l atTop) (c : ℝ) : Tendsto (fun i => (N i : ℝ) * Real.sin (c / N i)) l (𝓝 c) := by
  have h1 : HasDerivAt (fun t : ℝ => Real.sin (c * t)) c 0 := by
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul c).sin
    simpa using h2
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1 h1
  have h3 : Tendsto (fun i => ((N i : ℝ))⁻¹) l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN), ?_⟩
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
    have : (0 : ℝ) < N i := by exact_mod_cast hi
    exact (inv_pos.2 this).ne'
  refine (h2.comp h3).congr fun i => ?_
  simp [div_eq_mul_inv]

lemma tendsto_lapSpec {α : Type*} {l : Filter α} {L : ℝ} (hL : 0 < L) {Li : α → ℝ} (hLi : Tendsto Li l (𝓝 L)) {N : α → ℕ} [∀ i, NeZero (N i)]
    (hN : Tendsto N l atTop) (k : ℤ × ℤ) : Tendsto (fun i => lapSpec (Li i) (red (N i) k)) l (𝓝 (spec L k)) := by
  have h1 : Tendsto (fun i => 4 * (((N i : ℝ) * Real.sin (Real.pi * k.1 / N i)) ^ 2 + ((N i : ℝ) * Real.sin (Real.pi * k.2 / N i)) ^ 2) / Li i ^ 2 + 1) l
      (𝓝 (4 * ((Real.pi * k.1) ^ 2 + (Real.pi * k.2) ^ 2) / L ^ 2 + 1)) :=
    (((((tendsto_mul_sin hN _).pow 2).add ((tendsto_mul_sin hN _).pow 2)).const_mul 4).div (hLi.pow 2) (by positivity)).add_const 1
  have h2 : spec L k = (4 * ((Real.pi * k.1) ^ 2 + (Real.pi * k.2) ^ 2) / L ^ 2 + 1)⁻¹ := by rw [spec, psq]; congr 2; field_simp; ring
  rw [h2]
  refine (h1.inv₀ (by positivity)).congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop (2 * sup k))] with i hi
  have h3 := rep_red (N := N i) hi
  rw [rep, Prod.ext_iff] at h3
  dsimp only at h3
  rw [lapSpec, h3.1, h3.2]
  congr 2
  rw [div_pow]; ring

end Laplacian
section Umklapp

variable {N : ℕ} [NeZero N]

/-- The part of the sum over three lattice momenta with `k₁ + k₂ + k₃ = 0` modulo `N` in which the sum of the representatives in `(-N/2, N/2]²` is not zero,
that is, a nonzero multiple of `N`. In units of `2π/L` these are the umklapp processes: the momenta add up to a nonzero multiple of `2π/a`. -/
noncomputable def umklapp (s : Site N → ℝ) : ℝ := ∑ k, ∑ l, if rep k + rep l + rep (-(k + l)) = 0 then 0 else s k * s l * s (-(k + l))

/-- The other part, `k₁ + k₂ + k₃ = 0` in `ℤ²`. -/
noncomputable def direct (s : Site N → ℝ) : ℝ := ∑ k, ∑ l, if rep k + rep l + rep (-(k + l)) = 0 then s k * s l * s (-(k + l)) else 0

lemma triple_eq_add (s : Site N → ℝ) : triple s s s = direct s + umklapp s := by
  rw [triple, direct, umklapp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring

/-- At most `2 (a + 1)` values `n` of one component satisfy `N ≤ 2 a + 2 |n|`: a strip at the boundary of the zone. -/
lemma card_strip (a : ℕ) : (Finset.univ.filter fun n : ZMod N => N ≤ 2 * a + 2 * n.valMinAbs.natAbs).card ≤ 2 * (a + 1) := by
  have h1 : (Finset.univ.filter fun n : ZMod N => N ≤ 2 * a + 2 * n.valMinAbs.natAbs).card ≤ ((Finset.univ : Finset Bool) ×ˢ Finset.range (a + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun n => (decide (0 ≤ n.valMinAbs), N / 2 - n.valMinAbs.natAbs)) (fun n hn => ?_) (fun n hn m hm h => ?_)
    · have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn)).2
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by dsimp only; omega)⟩)
    · have h2 := ZMod.natAbs_valMinAbs_le n
      have h3 := ZMod.natAbs_valMinAbs_le m
      simp only [Prod.mk.injEq, decide_eq_decide] at h
      refine ZMod.injective_valMinAbs ?_
      obtain ⟨h4, h5⟩ := h
      by_cases h6 : 0 ≤ n.valMinAbs
      · have h7 := h4.1 h6; omega
      · have h7 : ¬ 0 ≤ m.valMinAbs := fun h8 => h6 (h4.2 h8)
        omega
  refine h1.trans (le_of_eq ?_)
  rw [Finset.card_product, Finset.card_range]; rfl

/-- The pair `(k, l)` is close to the boundary of the zone in one component. -/
def Strip (k l : Site N) : Prop := N ≤ 2 * (rep k).1.natAbs + 2 * (rep l).1.natAbs ∨ N ≤ 2 * (rep k).2.natAbs + 2 * (rep l).2.natAbs

instance (k l : Site N) : Decidable (Strip k l) := by unfold Strip; infer_instance

/-- For given `k` at most `4 (|k| + 1) N` momenta `l` lie in the strip. -/
lemma card_Strip (k : Site N) : (Finset.univ.filter fun l : Site N => Strip k l).card ≤ 4 * (sup (rep k) + 1) * N := by
  have h1 : (Finset.univ.filter fun l : Site N => Strip k l) ⊆
      (Finset.univ.filter fun n : ZMod N => N ≤ 2 * (rep k).1.natAbs + 2 * n.valMinAbs.natAbs) ×ˢ Finset.univ ∪
        Finset.univ ×ˢ (Finset.univ.filter fun n : ZMod N => N ≤ 2 * (rep k).2.natAbs + 2 * n.valMinAbs.natAbs) := fun l hl => by
    rcases (Finset.mem_filter.1 hl).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, ZMod.card]
  have h2 := card_strip (N := N) (rep k).1.natAbs
  have h3 := card_strip (N := N) (rep k).2.natAbs
  have h4 : (rep k).1.natAbs ≤ sup (rep k) := le_max_left _ _
  have h5 : (rep k).2.natAbs ≤ sup (rep k) := le_max_right _ _
  nlinarith [Nat.zero_le N]

/-- **The momenta of an umklapp process**: at least two of the three have a component of size `≥ N/4`, and the third one together with either of them lies in the strip. -/
lemma umklapp_cases {k l m : Site N} (h0 : k + l + m = 0) (h : rep k + rep l + rep m ≠ 0) :
    (N ≤ 4 * sup (rep l) ∧ N ≤ 4 * sup (rep m) ∧ Strip k l) ∨ (N ≤ 4 * sup (rep k) ∧ N ≤ 4 * sup (rep m) ∧ Strip l k) ∨
      (N ≤ 4 * sup (rep k) ∧ N ≤ 4 * sup (rep l) ∧ Strip m k) := by
  -- one component
  have key : ∀ a b c : ZMod N, a + b + c = 0 → a.valMinAbs + b.valMinAbs + c.valMinAbs ≠ 0 →
      N ≤ a.valMinAbs.natAbs + b.valMinAbs.natAbs + c.valMinAbs.natAbs := fun a b c h1 h2 => by
    have h3 : (N : ℤ) ∣ a.valMinAbs + b.valMinAbs + c.valMinAbs := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simpa using h1
    have h4 := Int.le_of_dvd (Int.natAbs_pos.2 h2 |> fun h => by exact_mod_cast h : (0 : ℤ) < ((a.valMinAbs + b.valMinAbs + c.valMinAbs).natAbs : ℤ)) (Int.dvd_natAbs.2 h3)
    omega
  have hs : ∀ q : Site N, (rep q).1.natAbs ≤ sup (rep q) ∧ (rep q).2.natAbs ≤ sup (rep q) := fun q => ⟨le_max_left _ _, le_max_right _ _⟩
  have hb : ∀ q : Site N, 2 * (rep q).1.natAbs ≤ N ∧ 2 * (rep q).2.natAbs ≤ N := fun q => by
    have h1 := ZMod.natAbs_valMinAbs_le q.1
    have h2 := ZMod.natAbs_valMinAbs_le q.2
    simp only [rep]; omega
  have e1 : k.1 + l.1 + m.1 = 0 := congrArg Prod.fst h0
  have e2 : k.2 + l.2 + m.2 = 0 := congrArg Prod.snd h0
  have hk := hs k
  have hl := hs l
  have hm := hs m
  have bk := hb k
  have bl := hb l
  have bm := hb m
  have h1 : (rep k).1 + (rep l).1 + (rep m).1 ≠ 0 ∨ (rep k).2 + (rep l).2 + (rep m).2 ≠ 0 := by
    by_contra h2; rw [not_or, not_not, not_not] at h2; exact h (Prod.ext h2.1 h2.2)
  simp only [Strip]
  rcases h1 with h1 | h1
  · have h2 : N ≤ (rep k).1.natAbs + (rep l).1.natAbs + (rep m).1.natAbs := key _ _ _ e1 h1
    omega
  · have h2 : N ≤ (rep k).2.natAbs + (rep l).2.natAbs + (rep m).2.natAbs := key _ _ _ e2 h1
    omega

/-- `∑_k 1/(|k| + 1) ≤ 12 N` over the lattice momenta. -/
lemma sum_inv_sup_le : ∑ k : Site N, ((sup (rep k) : ℝ) + 1)⁻¹ ≤ 12 * N := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : Site N => sup (rep k)) (t := Finset.range (N / 2 + 1)) fun k _ => by
    have h1 := ZMod.natAbs_valMinAbs_le k.1
    have h2 := ZMod.natAbs_valMinAbs_le k.2
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (max_le h1 h2))]
  have h1 : ∀ n ∈ Finset.range (N / 2 + 1), ∑ k : Site N with sup (rep k) = n, ((sup (rep k) : ℝ) + 1)⁻¹ ≤ 8 := fun n _ => by
    have h2 : ∑ k : Site N with sup (rep k) = n, ((sup (rep k) : ℝ) + 1)⁻¹ = (Finset.univ.filter fun k : Site N => sup (rep k) = n).card * ((n : ℝ) + 1)⁻¹ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
    have h3 : (Finset.univ.filter fun k : Site N => sup (rep k) = n).card ≤ (Finset.box (α := ℤ × ℤ) n).card :=
      Finset.card_le_card_of_injOn rep (fun k hk => Finset.mem_coe.2 (Int.mem_box.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2)) rep_injective.injOn
    have h4 : ((Finset.box (α := ℤ × ℤ) n).card : ℝ) ≤ 8 * ((n : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · rw [Int.card_box h.ne']; push_cast; linarith
    have h5 : ((Finset.univ.filter fun k : Site N => sup (rep k) = n).card : ℝ) ≤ 8 * ((n : ℝ) + 1) := (by exact_mod_cast h3 : _ ≤ ((Finset.box (α := ℤ × ℤ) n).card : ℝ)).trans h4
    rw [h2, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact h5
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : N / 2 + 1 ≤ N + 1 - N / 2 := by omega
  have h3 : ((N / 2 + 1 : ℕ) : ℝ) ≤ 3 / 2 * N := by
    have h4 : ((N / 2 : ℕ) : ℝ) ≤ N / 2 := Nat.cast_div_le
    have h5 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast; linarith
  linarith

/-- **The umklapp part of the cubic term vanishes like `a²`** for the lattice Laplacian: at least two of the momenta are of the order `1/a`, which gives `a⁴`, and for given
`k₁` the other two lie in a strip of width `|k₁|` at the boundary of the zone, which leaves of the order of `a⁻²` pairs. -/
theorem umklapp_le {L : ℝ} (hL : 0 < L) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N], umklapp (lapSpec L : Site N → ℝ) ≤ K * (L / N) ^ 2 := by
  set D : ℝ := Real.pi ^ 2 * cA L ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨36864 * D ^ 3 / L ^ 2, by positivity, fun N _ => ?_⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set s : Site N → ℝ := lapSpec L with hs
  have hs0 : ∀ k, 0 ≤ s k := fun k => lapSpec_nonneg L k
  have hsD : ∀ k, s k ≤ D * (((sup (rep k) : ℝ) + 1)⁻¹) ^ 2 := fun k => by
    refine (lapSpec_le hL hL (by linarith) k).trans ?_
    rw [hD, mul_assoc]; exact mul_le_mul_of_nonneg_left (spec_le hL _) (by positivity)
  -- a momentum of the order `1/a`
  have hlarge : ∀ k : Site N, N ≤ 4 * sup (rep k) → s k ≤ 16 * D / (N : ℝ) ^ 2 := fun k hk => by
    have h1 : (N : ℝ) ≤ 4 * sup (rep k) := by exact_mod_cast hk
    refine (hsD k).trans ?_
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (N : ℝ) ^ 2 ≤ 16 * ((sup (rep k) : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg (sup (rep k)) : (0 : ℝ) ≤ _)]
    nlinarith
  set E : ℝ := (16 * D / (N : ℝ) ^ 2) ^ 2 with hE
  have hE0 : 0 ≤ E := sq_nonneg _
  set W : Site N → Site N → ℝ := fun k l => if Strip k l then s k else 0 with hW
  have hW0 : ∀ k l, 0 ≤ W k l := fun k l => by rw [hW]; dsimp only; split_ifs; exacts [hs0 k, le_rfl]
  -- one process
  have h1 : ∀ k l : Site N, (if rep k + rep l + rep (-(k + l)) = 0 then 0 else s k * s l * s (-(k + l))) ≤ E * (W k l + W l k + W (-(k + l)) k) := fun k l => by
    have p1 := hW0 k l
    have p2 := hW0 l k
    have p3 := hW0 (-(k + l)) k
    split_ifs with h
    · positivity
    · have two : ∀ {a b c : Site N}, N ≤ 4 * sup (rep b) → N ≤ 4 * sup (rep c) → s a * (s b * s c) ≤ E * s a := fun {a b c} hb hc => by
        rw [mul_comm E]
        refine mul_le_mul_of_nonneg_left ?_ (hs0 a)
        rw [hE, sq]; exact mul_le_mul (hlarge b hb) (hlarge c hc) (hs0 c) (by positivity)
      rcases umklapp_cases (add_neg_cancel (k + l)) h with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
      · have h5 : W k l = s k := by rw [hW]; exact ite_eq_left h4
        calc s k * s l * s (-(k + l)) = s k * (s l * s (-(k + l))) := by ring
          _ ≤ E * s k := two h2 h3
          _ ≤ E * (W k l + W l k + W (-(k + l)) k) := mul_le_mul_of_nonneg_left (by linarith) hE0
      · have h5 : W l k = s l := by rw [hW]; exact ite_eq_left h4
        calc s k * s l * s (-(k + l)) = s l * (s k * s (-(k + l))) := by ring
          _ ≤ E * s l := two h2 h3
          _ ≤ E * (W k l + W l k + W (-(k + l)) k) := mul_le_mul_of_nonneg_left (by linarith) hE0
      · have h5 : W (-(k + l)) k = s (-(k + l)) := by rw [hW]; exact ite_eq_left h4
        calc s k * s l * s (-(k + l)) = s (-(k + l)) * (s k * s l) := by ring
          _ ≤ E * s (-(k + l)) := two h2 h3
          _ ≤ E * (W k l + W l k + W (-(k + l)) k) := mul_le_mul_of_nonneg_left (by linarith) hE0
  -- the number of processes
  have h2 : ∑ k, ∑ l, W k l ≤ 48 * D * (N : ℝ) ^ 2 := by
    have h3 : ∀ k, ∑ l, W k l ≤ 4 * D * N * ((sup (rep k) : ℝ) + 1)⁻¹ := fun k => by
      have h4 : ∑ l, W k l = (Finset.univ.filter fun l : Site N => Strip k l).card * s k := by
        rw [hW]; dsimp only; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h5 : ((Finset.univ.filter fun l : Site N => Strip k l).card : ℝ) ≤ 4 * ((sup (rep k) : ℝ) + 1) * N := by exact_mod_cast card_Strip k
      rw [h4]
      calc ((Finset.univ.filter fun l : Site N => Strip k l).card : ℝ) * s k ≤ 4 * ((sup (rep k) : ℝ) + 1) * N * (D * (((sup (rep k) : ℝ) + 1)⁻¹) ^ 2) :=
            mul_le_mul h5 (hsD k) (hs0 k) (by positivity)
        _ = 4 * D * N * ((sup (rep k) : ℝ) + 1)⁻¹ := by field_simp
    calc ∑ k, ∑ l, W k l ≤ ∑ k : Site N, 4 * D * N * ((sup (rep k) : ℝ) + 1)⁻¹ := Finset.sum_le_sum fun k _ => h3 k
      _ = 4 * D * N * ∑ k : Site N, ((sup (rep k) : ℝ) + 1)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 4 * D * N * (12 * N) := mul_le_mul_of_nonneg_left sum_inv_sup_le (by positivity)
      _ = 48 * D * (N : ℝ) ^ 2 := by ring
  have h3 : ∑ k, ∑ l, W l k = ∑ k, ∑ l, W k l := Finset.sum_comm
  have h4 : ∑ k, ∑ l, W (-(k + l)) k = ∑ k, ∑ l, W k l := by
    rw [Finset.sum_comm (f := fun k l => W k l)]
    exact Finset.sum_congr rfl fun k _ => Equiv.sum_comp ((Equiv.addLeft k).trans (Equiv.neg _)) fun l => W l k
  calc umklapp s ≤ ∑ k, ∑ l, E * (W k l + W l k + W (-(k + l)) k) := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h1 k l
    _ = E * (3 * ∑ k, ∑ l, W k l) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [h3, h4]; ring
    _ ≤ E * (3 * (48 * D * (N : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) hE0
    _ = 36864 * D ^ 3 / L ^ 2 * (L / N) ^ 2 := by rw [hE]; field_simp; ring

end Umklapp

end TorusField
