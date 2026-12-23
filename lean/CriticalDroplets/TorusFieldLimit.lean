import CriticalDroplets.TorusFieldVariance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The `φ³` theory on a two-dimensional torus as the limit of lattice theories

Definitions: `TorusField.lean`. This file proves that the partition functions of lattice theories converge to the partition function on the torus when the spacing tends to zero, Section 4.2, Step 2, of the paper, for
every regularization with a Gaussian lattice field. The proof is the one of the paper. The two fields are coupled as in `TorusFieldVariance.lean`.

* `smeared_spec`: the integral of `ζ φ` exists as a limit in `L²`; `tendsto_linear`: **the integrals of `ζ φ` converge in `L²`** for the coupled fields;
* `exp_im_llin_le`, `exp_im_smeared_le`: the moments of `exp (g ∫ φ Im ζ)`, the modulus of the exponential, are bounded;
* `norm_latZ_sub_ZT_le`: **the difference of the two partition functions** is at most `|g|` times the distance of the exponents in `L²` times a bound of these moments (inequality of Schwarz);
* `tendsto_coupled`: the limit, from `tendsto_variance` (Eq. (4.13) and Young's inequality), `tendsto_linear` and the bounded moments;
* `latZ_scale`: a theory on a torus with the side `L'` is a theory on the torus with the side `L` in another unit of the field;
* `tendsto_latZ`: **the limit theorem**, for tori whose sides `L_i → L` may vary; `tendsto_latZ_lap`: the lattice Laplacian of Theorem 1, any bounded measurable function `ζ`;
* `tendstoLocallyUniformly_latZ_lap`: the convergence is locally uniform in the parameters of `ζ`; `continuousOn_side`: continuity in the side;
* `isGaussianCov_lapLaw`, `log_lapN`: law and normalization of the free lattice field.
-/

set_option linter.style.longLine false

/-! ### The linear term, exponential moments, and the comparison of two partition functions -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ComplexConjugate

namespace TorusField

/-! #### Complex linear functions and exponential moments -/

section ComplexLinear

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : Type*} {η : κ → Ω → ℝ}

/-- A complex linear function `∑ k ∈ T, b_k η_k` of the variables. -/
noncomputable def clin (η : κ → Ω → ℝ) (T : Finset κ) (b : κ → ℂ) (ω : Ω) : ℂ := ∑ k ∈ T, b k * (η k ω : ℂ)

lemma clin_re (T : Finset κ) (b : κ → ℂ) (ω : Ω) : (clin η T b ω).re = lin η T (fun k => (b k).re) ω := by
  rw [clin, Complex.re_sum, lin]; exact Finset.sum_congr rfl fun k _ => Complex.re_mul_ofReal _ _

lemma clin_im (T : Finset κ) (b : κ → ℂ) (ω : Ω) : (clin η T b ω).im = lin η T (fun k => (b k).im) ω := by
  rw [clin, Complex.im_sum, lin]; exact Finset.sum_congr rfl fun k _ => Complex.im_mul_ofReal _ _

lemma clin_sub (T : Finset κ) (b b' : κ → ℂ) (ω : Ω) : clin η T b ω - clin η T b' ω = clin η T (fun k => b k - b' k) ω := by
  rw [clin, clin, clin, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring

lemma StdNormal.memLp_clin (h : StdNormal η P) (T : Finset κ) (b : κ → ℂ) : MemLp (clin η T b) 2 P := by
  have h1 := h.memLp_lin_pow T (fun k => (b k).re) 1
  have h2 := h.memLp_lin_pow T (fun k => (b k).im) 1
  simp only [pow_one] at h1 h2
  have h3 : clin η T b = fun ω => ((lin η T (fun k => (b k).re) ω : ℝ) : ℂ) + ((lin η T (fun k => (b k).im) ω : ℝ) : ℂ) * Complex.I :=
    funext fun ω => by rw [← clin_re, ← clin_im, Complex.re_add_im]
  rw [h3]
  exact (h1.ofReal (K := ℂ)).add ((h2.ofReal (K := ℂ)).mul_const Complex.I)

/-- `E |∑ b_k η_k|² = ∑ |b_k|²`. -/
lemma StdNormal.integral_norm_sq_clin (h : StdNormal η P) (T : Finset κ) (b : κ → ℂ) : ∫ ω, ‖clin η T b ω‖ ^ 2 ∂P = ∑ k ∈ T, ‖b k‖ ^ 2 := by
  have h1 : ∀ ω, ‖clin η T b ω‖ ^ 2 = lin η T (fun k => (b k).re) ω * lin η T (fun k => (b k).re) ω +
      lin η T (fun k => (b k).im) ω * lin η T (fun k => (b k).im) ω := fun ω => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, clin_re, clin_im]
  have h2 : ∀ a : κ → ℝ, Integrable (fun ω => lin η T a ω * lin η T a ω) P := fun a => by
    simpa only [pow_one] using h.integrable_mono T a a 1 1
  simp_rw [h1]
  rw [integral_add (h2 _) (h2 _), h.integral_mul, h.integral_mul, dotp, dotp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

lemma StdNormal.integrable_exp_lin (h : StdNormal η P) (T : Finset κ) (a : κ → ℝ) (t : ℝ) : Integrable (fun ω => Real.exp (t * lin η T a ω)) P := by
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := varN T a) t
  rw [← h.map_lin T a] at h1
  exact h1.comp_measurable (h.measurable_lin T a)

lemma StdNormal.integral_exp_lin (h : StdNormal η P) (T : Finset κ) (a : κ → ℝ) (t : ℝ) :
    ∫ ω, Real.exp (t * lin η T a ω) ∂P = Real.exp (dotp T a a * t ^ 2 / 2) := by
  have h1 : ∫ ω, Real.exp (t * lin η T a ω) ∂P = ∫ x, Real.exp (t * x) ∂gaussianReal 0 (varN T a) := by
    rw [← h.map_lin T a, integral_map (h.measurable_lin T a).aemeasurable (by fun_prop)]
  have h2 := congrFun (mgf_gauss (varN T a)) t
  rw [mgf] at h2
  rw [h1, h2, coe_varN]

/-- Exponential moments of the imaginary part of a complex linear function. -/
lemma StdNormal.exp_im_clin_le (h : StdNormal η P) (T : Finset κ) (b : κ → ℂ) (t : ℝ) {V : ℝ} (hV : ∑ k ∈ T, ‖b k‖ ^ 2 ≤ V) :
    Integrable (fun ω => Real.exp (t * (clin η T b ω).im)) P ∧ ∫ ω, Real.exp (t * (clin η T b ω).im) ∂P ≤ Real.exp (V * t ^ 2 / 2) := by
  simp_rw [clin_im]
  refine ⟨h.integrable_exp_lin T _ t, ?_⟩
  rw [h.integral_exp_lin]
  have h1 : dotp T (fun k => (b k).im) (fun k => (b k).im) ≤ V := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hV
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (b k)) 2
  gcongr

end ComplexLinear

/-! #### Comparison of two partition functions -/

section Comparison

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

lemma norm_exp_sub_exp_le (z w : ℂ) : ‖Complex.exp z - Complex.exp w‖ ≤ ‖z - w‖ * (Real.exp z.re + Real.exp w.re) := by
  set c := max z.re w.re with hc
  have h1 : Convex ℝ {u : ℂ | u.re ≤ c} := convex_halfSpace_re_le c
  have h2 : ‖Complex.exp z - Complex.exp w‖ ≤ Real.exp c * ‖z - w‖ :=
    h1.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (fun u _ => Complex.differentiableAt_exp)
      (fun u hu => by rw [Complex.deriv_exp, Complex.norm_exp]; exact Real.exp_le_exp.2 hu)
      (show w.re ≤ c from le_max_right _ _) (show z.re ≤ c from le_max_left _ _)
  have h3 : Real.exp c ≤ Real.exp z.re + Real.exp w.re := by
    rcases max_choice z.re w.re with h | h <;> rw [hc, h] <;> linarith [Real.exp_pos z.re, Real.exp_pos w.re]
  calc ‖Complex.exp z - Complex.exp w‖ ≤ Real.exp c * ‖z - w‖ := h2
    _ ≤ (Real.exp z.re + Real.exp w.re) * ‖z - w‖ := by gcongr
    _ = _ := mul_comm _ _

/-- The inequality of Schwarz. -/
lemma integral_mul_le_sqrt {f h : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hh0 : ∀ ω, 0 ≤ h ω) (hf : MemLp f 2 P) (hh : MemLp h 2 P) :
    ∫ ω, f ω * h ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, h ω ^ 2 ∂P) := by
  have e : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two (Eventually.of_forall hf0) (Eventually.of_forall hh0)
    (by rwa [e]) (by rwa [e])
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h1

lemma re_exponent_eq (g : ℝ) (w : ℂ) : (-(Complex.I * g * w)).re = g * w.im := by
  simp [Complex.mul_re, Complex.mul_im]

lemma norm_boltzmann (g : ℝ) (w : ℂ) : ‖Complex.exp (-(Complex.I * g * w))‖ = Real.exp (g * w.im) := by
  rw [Complex.norm_exp, re_exponent_eq]

lemma aesm_boltzmann {W : Ω → ℂ} (hW : AEStronglyMeasurable W P) (g : ℝ) : AEStronglyMeasurable (fun ω => Complex.exp (-(Complex.I * g * W ω))) P :=
  (Complex.continuous_exp.comp (continuous_const.mul continuous_id).neg).comp_aestronglyMeasurable hW

/-- **The difference of two partition functions** is at most the distance of the exponents in `L²` times a bound of the exponential moments. -/
theorem norm_expect_sub_le [IsProbabilityMeasure P] {W W' : Ω → ℂ} (hW : MemLp W 2 P) (hW' : MemLp W' 2 P) (g : ℝ) {B D : ℝ} (hB0 : 0 ≤ B)
    (h1 : Integrable (fun ω => Real.exp (2 * g * (W ω).im)) P) (h1' : Integrable (fun ω => Real.exp (2 * g * (W' ω).im)) P)
    (hB : ∫ ω, Real.exp (2 * g * (W ω).im) ∂P ≤ B ^ 2) (hB' : ∫ ω, Real.exp (2 * g * (W' ω).im) ∂P ≤ B ^ 2)
    (hD : ∫ ω, ‖W ω - W' ω‖ ^ 2 ∂P ≤ D) :
    ‖∫ ω, Complex.exp (-(Complex.I * g * W ω)) ∂P - ∫ ω, Complex.exp (-(Complex.I * g * W' ω)) ∂P‖ ≤ |g| * (Real.sqrt D * (2 * B)) := by
  -- the moduli of the exponentials
  have hexp : ∀ {V : Ω → ℂ}, MemLp V 2 P → Integrable (fun ω => Real.exp (2 * g * (V ω).im)) P → MemLp (fun ω => Real.exp (g * (V ω).im)) 2 P := by
    intro V hV h
    refine (memLp_two_iff_integrable_sq ?_).2 (h.congr (Eventually.of_forall fun ω => ?_))
    · exact (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_im)).comp_aestronglyMeasurable hV.aestronglyMeasurable
    · beta_reduce; rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq : ∀ (V : Ω → ℂ) (ω : Ω), Real.exp (g * (V ω).im) ^ 2 = Real.exp (2 * g * (V ω).im) := fun V ω => by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have m1 := hexp hW h1
  have m2 := hexp hW' h1'
  have i1 : Integrable (fun ω => Complex.exp (-(Complex.I * g * W ω))) P :=
    (m1.integrable one_le_two).mono' (aesm_boltzmann hW.aestronglyMeasurable g) (Eventually.of_forall fun ω => (norm_boltzmann g _).le)
  have i2 : Integrable (fun ω => Complex.exp (-(Complex.I * g * W' ω))) P :=
    (m2.integrable one_le_two).mono' (aesm_boltzmann hW'.aestronglyMeasurable g) (Eventually.of_forall fun ω => (norm_boltzmann g _).le)
  have hd : MemLp (fun ω => ‖W ω - W' ω‖) 2 P := (hW.sub hW').norm
  have i3 : Integrable (fun ω => ‖W ω - W' ω‖ * Real.exp (g * (W ω).im)) P := hd.integrable_mul m1
  have i4 : Integrable (fun ω => ‖W ω - W' ω‖ * Real.exp (g * (W' ω).im)) P := hd.integrable_mul m2
  have hpt : ∀ ω, ‖Complex.exp (-(Complex.I * g * W ω)) - Complex.exp (-(Complex.I * g * W' ω))‖ ≤
      |g| * (‖W ω - W' ω‖ * Real.exp (g * (W ω).im) + ‖W ω - W' ω‖ * Real.exp (g * (W' ω).im)) := fun ω => by
    refine (norm_exp_sub_exp_le _ _).trans (le_of_eq ?_)
    have h2 : -(Complex.I * g * W ω) - -(Complex.I * g * W' ω) = -(Complex.I * g) * (W ω - W' ω) := by ring
    rw [re_exponent_eq, re_exponent_eq, h2, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hS : ∀ {V : Ω → ℂ}, MemLp (fun ω => Real.exp (g * (V ω).im)) 2 P → ∫ ω, Real.exp (2 * g * (V ω).im) ∂P ≤ B ^ 2 →
      ∫ ω, ‖W ω - W' ω‖ * Real.exp (g * (V ω).im) ∂P ≤ Real.sqrt D * B := by
    intro V hV h
    refine (integral_mul_le_sqrt (fun ω => norm_nonneg _) (fun ω => (Real.exp_pos _).le) hd hV).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt hD) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left hB0]
    simp_rw [hsq V]; exact h
  rw [← integral_sub i1 i2]
  calc ‖∫ ω, (Complex.exp (-(Complex.I * g * W ω)) - Complex.exp (-(Complex.I * g * W' ω))) ∂P‖
      ≤ ∫ ω, ‖Complex.exp (-(Complex.I * g * W ω)) - Complex.exp (-(Complex.I * g * W' ω))‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, |g| * (‖W ω - W' ω‖ * Real.exp (g * (W ω).im) + ‖W ω - W' ω‖ * Real.exp (g * (W' ω).im)) ∂P :=
        integral_mono (i1.sub i2).norm ((i3.add i4).const_mul _) hpt
    _ = |g| * (∫ ω, ‖W ω - W' ω‖ * Real.exp (g * (W ω).im) ∂P + ∫ ω, ‖W ω - W' ω‖ * Real.exp (g * (W' ω).im) ∂P) := by
        rw [integral_const_mul, integral_add i3 i4]
    _ ≤ |g| * (Real.sqrt D * B + Real.sqrt D * B) := mul_le_mul_of_nonneg_left (add_le_add (hS m1 hB) (hS m2 hB')) (abs_nonneg g)
    _ = |g| * (Real.sqrt D * (2 * B)) := by ring

/-- Exponential moments of a limit in `L²` (lemma of Fatou). -/
theorem exp_moment_limit {f : ℕ → Ω → ℝ} {F : Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) P) (hF : AEStronglyMeasurable F P)
    (h : Tendsto (fun n => eLpNorm (f n - F) 2 P) atTop (𝓝 0)) (t : ℝ) {C : ℝ}
    (hC : ∀ n, Integrable (fun ω => Real.exp (t * f n ω)) P ∧ ∫ ω, Real.exp (t * f n ω) ∂P ≤ C) :
    Integrable (fun ω => Real.exp (t * F ω)) P ∧ ∫ ω, Real.exp (t * F ω) ∂P ≤ C := by
  have hcont : Continuous fun x : ℝ => ENNReal.ofReal (Real.exp (t * x)) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hle : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * f n ω)) ∂P ≤ ENNReal.ofReal C := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hC n).1 (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (hC n).2
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h).exists_seq_tendsto_ae
  have h1 : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (t * F ω)) = liminf (fun n => ENNReal.ofReal (Real.exp (t * f (ns n) ω))) atTop := by
    filter_upwards [hns] with ω hω
    exact ((hcont.tendsto _).comp hω).liminf_eq.symm
  have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * F ω)) ∂P ≤ ENNReal.ofReal C := by
    rw [lintegral_congr_ae h1]
    refine (lintegral_liminf_le' fun n => (hcont.comp_aestronglyMeasurable (hf (ns n))).aemeasurable).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall fun n => hle (ns n))).trans (le_of_eq ?_)
    exact liminf_const _
  have hm : AEStronglyMeasurable (fun ω => Real.exp (t * F ω)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hF
  have h0 : 0 ≤ᵐ[P] fun ω => Real.exp (t * F ω) := Eventually.of_forall fun ω => (Real.exp_pos _).le
  have hC0 : 0 ≤ C := (integral_nonneg fun ω => (Real.exp_pos _).le).trans (hC 0).2
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (h2.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans (le_of_eq (ENNReal.toReal_ofReal hC0))

end Comparison

/-! #### The linear term on the lattice -/

section LatticeLinear

variable {N : ℕ} [NeZero N]

/-- The linear term `a² ∑_x ζ_x φ_x`, `a = L/N`, on the lattice. -/
noncomputable def llin (L : ℝ) (s : Site N → ℝ) (ζ : Site N → ℂ) (ξ : Noise) : ℂ := ((L / N : ℝ) : ℂ) ^ 2 * ∑ x, ζ x * (lfield L s ξ x : ℂ)

/-- The coefficient `a² ∑_x ζ_x cas (2π k·x/N)/L` of a lattice function. -/
noncomputable def lfc (L : ℝ) (ζ : Site N → ℂ) (k : Site N) : ℂ := ((L / N : ℝ) : ℂ) ^ 2 * ∑ x, ζ x * ((lm k x / L : ℝ) : ℂ)

lemma llin_eq (L : ℝ) (s : Site N → ℝ) (ζ : Site N → ℂ) (ξ : Noise) :
    llin L s ζ ξ = clin (fun k (ξ : Noise) => ξ (rep k)) Finset.univ (fun k => (Real.sqrt (s k) : ℂ) * lfc L ζ k) ξ := by
  have h1 : ∀ x, ζ x * (lfield L s ξ x : ℂ) = ∑ k, ζ x * ((lm k x / L : ℝ) : ℂ) * (Real.sqrt (s k) * (ξ (rep k) : ℂ)) := fun x => by
    rw [lfield, lin, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [lcoef]; push_cast; ring
  rw [llin, clin, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lfc, ← Finset.sum_mul]; ring

/-- Orthogonality of the functions `cas (2π k·x/N)` in the momentum. -/
lemma sum_lm_lm (x y : Site N) : ∑ k, lm k x * lm k y = if x = y then (N : ℝ) ^ 2 else 0 := by
  have h1 : ∀ z : Site N, ∑ k, ec k z = if z = 0 then (N : ℂ) ^ 2 else 0 := fun z => by
    rw [← sum_ec z]; exact Finset.sum_congr rfl fun k _ => ec_comm k z
  have h2 : ∀ z : Site N, (∑ k, ec k z).re = if z = 0 then (N : ℝ) ^ 2 else 0 := fun z => by
    rw [h1]; split_ifs
    · exact_mod_cast Complex.ofReal_re ((N : ℝ) ^ 2)
    · rfl
  have h3 : ∀ z : Site N, (∑ k, ec k z).im = 0 := fun z => by
    rw [h1]; split_ifs
    · exact_mod_cast Complex.ofReal_im ((N : ℝ) ^ 2)
    · rfl
  simp_rw [lm_mul]
  rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.im_sum, h2, h3, add_zero]
  simp only [sub_eq_zero]

lemma parseval_real (f : Site N → ℝ) : ∑ k, (∑ x, f x * lm k x) ^ 2 = (N : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h1 : ∀ k : Site N, (∑ x, f x * lm k x) ^ 2 = ∑ x, ∑ y, f x * f y * (lm k x * lm k y) := fun k => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_lm_lm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Identity of Parseval on the lattice: `∑_k |ζ̂_k|² = a² ∑_x |ζ_x|²`. -/
lemma sum_norm_sq_lfc {L : ℝ} (hL : L ≠ 0) (ζ : Site N → ℂ) : ∑ k, ‖lfc L ζ k‖ ^ 2 = (L / N) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : ∀ k, ‖lfc L ζ k‖ ^ 2 = L ^ 2 / (N : ℝ) ^ 4 * ((∑ x, (ζ x).re * lm k x) ^ 2 + (∑ x, (ζ x).im * lm k x) ^ 2) := fun k => by
    have h2 : lfc L ζ k = ((L / (N : ℝ) ^ 2 : ℝ) : ℂ) * ∑ x, ζ x * (lm k x : ℂ) := by
      rw [lfc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      push_cast; field_simp
    have h3 : ‖∑ x, ζ x * (lm k x : ℂ)‖ ^ 2 = (∑ x, (ζ x).re * lm k x) ^ 2 + (∑ x, (ζ x).im * lm k x) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
      simp only [Complex.re_mul_ofReal, Complex.im_mul_ofReal]; ring
    rw [h2, norm_mul, mul_pow, h3, Complex.norm_real, Real.norm_eq_abs, sq_abs]; field_simp
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, parseval_real, parseval_real, ← mul_add, ← Finset.sum_add_distrib]
  have h4 : ∀ x, (ζ x).re ^ 2 + (ζ x).im ^ 2 = ‖ζ x‖ ^ 2 := fun x => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp_rw [h4]
  field_simp

lemma sum_norm_sq_lfc_le {L : ℝ} (hL : L ≠ 0) {ζ : Site N → ℂ} {B : ℝ} (hB : ∀ x, ‖ζ x‖ ≤ B) : ∑ k, ‖lfc L ζ k‖ ^ 2 ≤ L ^ 2 * B ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [sum_norm_sq_lfc hL]
  have h1 : ∑ x : Site N, ‖ζ x‖ ^ 2 ≤ (N : ℝ) ^ 2 * B ^ 2 := by
    refine (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hB x) 2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card]; push_cast; ring
  calc (L / N) ^ 2 * ∑ x : Site N, ‖ζ x‖ ^ 2 ≤ (L / N) ^ 2 * ((N : ℝ) ^ 2 * B ^ 2) := by gcongr
    _ = L ^ 2 * B ^ 2 := by field_simp

/-- Exponential moments of a linear term with the coefficients `√s_k ζ̂_k`, for any independent standard normal variables. -/
lemma StdNormal.exp_im_linear_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {η : Site N → Ω → ℝ} (h : StdNormal η P) {L : ℝ} (hL : L ≠ 0) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) {K : ℝ}
    (hK : ∀ k, s k ≤ K) {ζ : Site N → ℂ} {B : ℝ} (hB : ∀ x, ‖ζ x‖ ≤ B) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * (clin η Finset.univ (fun k => (Real.sqrt (s k) : ℂ) * lfc L ζ k) ω).im)) P ∧
      ∫ ω, Real.exp (t * (clin η Finset.univ (fun k => (Real.sqrt (s k) : ℂ) * lfc L ζ k) ω).im) ∂P ≤ Real.exp (K * (L ^ 2 * B ^ 2) * t ^ 2 / 2) := by
  refine h.exp_im_clin_le _ _ t ?_
  have hK0 : 0 ≤ K := (h0 0).trans (hK 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_norm_sq_lfc_le hL hB) hK0)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h0 k)]
  exact mul_le_mul_of_nonneg_right (hK k) (sq_nonneg _)

/-- Exponential moments of the linear term, uniformly in the lattice. -/
lemma exp_im_llin_le {L : ℝ} (hL : L ≠ 0) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) {K : ℝ} (hK : ∀ k, s k ≤ K) {ζ : Site N → ℂ} {B : ℝ} (hB : ∀ x, ‖ζ x‖ ≤ B)
    (t : ℝ) : Integrable (fun ξ => Real.exp (t * (llin L s ζ ξ).im)) noise ∧ ∫ ξ, Real.exp (t * (llin L s ζ ξ).im) ∂noise ≤ Real.exp (K * (L ^ 2 * B ^ 2) * t ^ 2 / 2) := by
  simp_rw [llin_eq]
  exact (stdNormal_noise rep_injective).exp_im_linear_le hL h0 hK hB t

lemma lfc_red {L : ℝ} (hL : 0 < L) (ζ : Site N → ℂ) (q : ℤ × ℤ) : lfc L ζ (red N q) = ((L / N : ℝ) : ℂ) ^ 2 * ∑ x, ζ x * (mode L q (pos L x) : ℂ) := by
  rw [lfc]; congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [mode_eq, wave_pos hL]

end LatticeLinear

end TorusField

/-! ### The coupled fields: the linear term, and the limit theorem on the common probability space -/

namespace TorusField

/-! #### The linear term on the torus -/

section Smeared

/-- The coefficient `∫ ζ e_k` of a function on the torus. -/
noncomputable def fc (L : ℝ) (ζ : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ := ∫ x in box L, ζ x * (mode L k x : ℂ)

lemma abs_cas_le (t : ℝ) : |cas t| ≤ 2 := by
  have h1 := Real.abs_cos_le_one t
  have h2 := Real.abs_sin_le_one t
  calc |cas t| ≤ |Real.cos t| + |Real.sin t| := abs_add_le _ _
    _ ≤ 2 := by linarith

lemma integrable_mul_mode {L : ℝ} {ζ : ℝ × ℝ → ℂ} (hζ : IntegrableOn ζ (box L)) (k : ℤ × ℤ) :
    IntegrableOn (fun x => ζ x * (mode L k x : ℂ)) (box L) := by
  refine (hζ.norm.mul_const (2 / |L|)).mono' (hζ.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp (continuous_mode L k)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mode, abs_div]
  gcongr
  exact abs_cas_le _

variable {L : ℝ} {ζ : ℝ × ℝ → ℂ}

lemma smearedM_eq (hζ : IntegrableOn ζ (box L)) (M : ℕ) (ξ : Noise) :
    smearedM L ζ M ξ = clin xi (cube M) (fun k => (cc L k : ℂ) * fc L ζ k) ξ := by
  have h1 : ∀ x, ζ x * (field L M ξ x : ℂ) = ∑ k ∈ cube M, (cc L k * ξ k : ℂ) * (ζ x * (mode L k x : ℂ)) := fun x => by
    rw [field, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [cc]; push_cast; ring
  rw [smearedM, clin]
  simp_rw [h1]
  rw [integral_finsetSum _ fun k _ => (integrable_mul_mode hζ k).const_mul _]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, fc, xi]; ring

lemma smearedM_fun (hζ : IntegrableOn ζ (box L)) (M : ℕ) : smearedM L ζ M = clin xi (cube M) fun k => (cc L k : ℂ) * fc L ζ k :=
  funext fun ξ => smearedM_eq hζ M ξ

/-- `s_k ≤ δ_M` for the momenta outside of the square `|k₁|, |k₂| ≤ M`. -/
lemma spec_le_of_notMem (hL : 0 < L) {M : ℕ} {k : ℤ × ℤ} (h : k ∉ cube M) : spec L k ≤ cA L ^ 2 * (((M : ℝ) + 1)⁻¹) ^ 2 := by
  refine (spec_le hL k).trans ?_
  have h1 : (M : ℝ) ≤ sup k := by exact_mod_cast (not_le.1 fun h1 => h (mem_cube.2 h1)).le
  gcongr

lemma tendsto_delta (c : ℝ) : Tendsto (fun M : ℕ => c * (((M : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun M : ℕ => ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  simpa using (h1.pow 2).const_mul c

lemma norm_coef_sq (k : ℤ × ℤ) : ‖(cc L k : ℂ) * fc L ζ k‖ ^ 2 = spec L k * ‖fc L ζ k‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, cc_sq]

/-- **The linear term exists**: if `∑ |ζ̂_k|²` is bounded, the integrals of `ζ φ` with cutoff converge in `L²`. -/
theorem smeared_spec (hL : 0 < L) (hζ : IntegrableOn ζ (box L)) {C : ℝ} (hC : ∀ M, ∑ k ∈ cube M, ‖fc L ζ k‖ ^ 2 ≤ C) :
    MemLp (smeared L ζ) 2 noise ∧ Tendsto (fun M => eLpNorm (smearedM L ζ M - smeared L ζ) 2 noise) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun k _ => sq_nonneg _).trans (hC 0)
  refine L2lim_spec (fun M => by rw [smearedM_fun hζ]; exact stdNormal_xi.memLp_clin _ _) fun ε hε => ?_
  have h1 := (tendsto_delta (cA L ^ 2)).mul_const C
  rw [zero_mul] at h1
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨M₀, fun M M' h2 h3 => le_trans ?_ (hM₀ M h2).le⟩
  -- both functions as linear functions of the modes up to `M'`
  have h4 : ∀ ξ, smearedM L ζ M ξ = clin xi (cube M') (fun k => if k ∈ cube M then (cc L k : ℂ) * fc L ζ k else 0) ξ := fun ξ => by
    rw [smearedM_eq hζ, clin, clin, ← Finset.sum_subset (cube_mono h3)]
    · exact Finset.sum_congr rfl fun k hk => by simp only [hk, ite_true]
    · intro k _ hk; simp only [hk, ite_false, zero_mul]
  simp_rw [h4, smearedM_eq hζ, clin_sub]
  rw [stdNormal_xi.integral_norm_sq_clin]
  refine le_trans (Finset.sum_le_sum (g := fun k => cA L ^ 2 * (((M : ℝ) + 1)⁻¹) ^ 2 * ‖fc L ζ k‖ ^ 2) fun k _ => ?_) ?_
  · by_cases hk : k ∈ cube M
    · simp only [hk, ite_true, sub_self, norm_zero]; rw [zero_pow two_ne_zero]; positivity
    · simp only [hk, ite_false, sub_zero, norm_coef_sq]
      exact mul_le_mul_of_nonneg_right (spec_le_of_notMem hL hk) (sq_nonneg _)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hC M') (by positivity)

lemma eLpNorm_im_le {f F : Noise → ℂ} (hf : AEStronglyMeasurable f noise) (hF : AEStronglyMeasurable F noise) :
    eLpNorm ((fun ξ => (f ξ).im) - fun ξ => (F ξ).im) 2 noise ≤ eLpNorm (f - F) 2 noise := by
  refine eLpNorm_mono ((Complex.continuous_im.comp_aestronglyMeasurable hf).sub (Complex.continuous_im.comp_aestronglyMeasurable hF)) fun ξ => ?_
  simp only [Pi.sub_apply, ← Complex.sub_im, Real.norm_eq_abs]
  exact Complex.abs_im_le_norm _

lemma exp_im_smearedM_le (hζ : IntegrableOn ζ (box L)) {C : ℝ} (hC : ∀ M, ∑ k ∈ cube M, ‖fc L ζ k‖ ^ 2 ≤ C) (t : ℝ) (M : ℕ) :
    Integrable (fun ξ => Real.exp (t * (smearedM L ζ M ξ).im)) noise ∧ ∫ ξ, Real.exp (t * (smearedM L ζ M ξ).im) ∂noise ≤ Real.exp (C * t ^ 2 / 2) := by
  rw [smearedM_fun hζ]
  refine stdNormal_xi.exp_im_clin_le _ _ t (le_trans (Finset.sum_le_sum fun k _ => ?_) (hC M))
  rw [norm_coef_sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (spec_le_one L k)

lemma exp_im_smeared_le (hL : 0 < L) (hζ : IntegrableOn ζ (box L)) {C : ℝ} (hC : ∀ M, ∑ k ∈ cube M, ‖fc L ζ k‖ ^ 2 ≤ C) (t : ℝ) :
    Integrable (fun ξ => Real.exp (t * (smeared L ζ ξ).im)) noise ∧ ∫ ξ, Real.exp (t * (smeared L ζ ξ).im) ∂noise ≤ Real.exp (C * t ^ 2 / 2) := by
  have h1 := smeared_spec hL hζ hC
  have h2 : ∀ M, AEStronglyMeasurable (smearedM L ζ M) noise := fun M => by
    rw [smearedM_fun hζ]; exact (stdNormal_xi.memLp_clin _ _).aestronglyMeasurable
  refine exp_moment_limit (f := fun M ξ => (smearedM L ζ M ξ).im) (fun M => Complex.continuous_im.comp_aestronglyMeasurable (h2 M))
    (Complex.continuous_im.comp_aestronglyMeasurable h1.1.aestronglyMeasurable) ?_ t (exp_im_smearedM_le hζ hC t)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1.2 (fun _ => bot_le) fun M => eLpNorm_im_le (h2 M) h1.1.aestronglyMeasurable

lemma im_add_ofReal (x : ℝ) (z : ℂ) : ((x : ℂ) + z).im = z.im := by simp

end Smeared

/-! #### The linear term of the coupled fields -/

section CoupledLinear

variable {α : Type*} {l : Filter α} {L : ℝ}

/-- The Fourier coefficients of the limit function are square summable, because this holds uniformly on the lattices. -/
lemma bessel_of_tendsto [l.NeBot] (hL : 0 < L) {Li : α → ℝ} (hLi : Tendsto Li l (𝓝 L)) {N : α → ℕ} [∀ i, NeZero (N i)] (hN : Tendsto N l atTop)
    {ζ : ℝ × ℝ → ℂ} {ζi : ∀ i, Site (N i) → ℂ} {B : ℝ} (hB : ∀ᶠ i in l, ∀ x, ‖ζi i x‖ ≤ B)
    (hζ : ∀ k : ℤ × ℤ, Tendsto (fun i => lfc (Li i) (ζi i) (red (N i) k)) l (𝓝 (fc L ζ k))) (M : ℕ) : ∑ k ∈ cube M, ‖fc L ζ k‖ ^ 2 ≤ L ^ 2 * B ^ 2 := by
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun k _ => (hζ k).norm.pow 2) ((hLi.pow 2).mul_const (B ^ 2)) ?_
  filter_upwards [hB, hN.eventually (eventually_gt_atTop (2 * M)), hLi.eventually (lt_mem_nhds hL)] with i h1 h2 h3
  refine le_trans ?_ (sum_norm_sq_lfc_le h3.ne' h1)
  rw [← sum_rep h2 fun k => ‖lfc (Li i) (ζi i) (red (N i) k)‖ ^ 2]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · rw [red_rep]
  · positivity

variable {N : ℕ} [NeZero N]

/-- The linear term `a² ∑_x ζ_x φ_a(x)` of the lattice field that is coupled to the continuum field. -/
noncomputable def llinC (L : ℝ) (s : Site N → ℝ) (ζ : Site N → ℂ) (ω : Noise₂) : ℂ := ((L / N : ℝ) : ℂ) ^ 2 * ∑ x, ζ x * (lfieldC L s ω x : ℂ)

lemma llinC_eq (L : ℝ) (s : Site N → ℝ) (ζ : Site N → ℂ) (ω : Noise₂) :
    llinC L s ζ ω = clin (fun k => xi₂ (zvar k)) Finset.univ (fun k => (Real.sqrt (s k) : ℂ) * lfc L ζ k) ω := by
  have h1 : ∀ x, ζ x * (lfieldC L s ω x : ℂ) = ∑ k, ζ x * ((lm k x / L : ℝ) : ℂ) * (Real.sqrt (s k) * (xi₂ (zvar k) ω : ℂ)) := fun x => by
    rw [lfieldC, lin, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [lcoef]; push_cast; ring
  rw [llinC, clin, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lfc, ← Finset.sum_mul]; ring

lemma memLp_llinC (L : ℝ) (s : Site N → ℝ) (ζ : Site N → ℂ) : MemLp (llinC L s ζ) 2 noise₂ := by
  have h1 : llinC L s ζ = clin (fun k => xi₂ (zvar k)) Finset.univ (fun k => (Real.sqrt (s k) : ℂ) * lfc L ζ k) := funext fun ω => llinC_eq L s ζ ω
  rw [h1]; exact (stdNormal_xi₂.precomp zvar_injective).memLp_clin _ _

/-- The low momenta of the lattice field are those of the continuum field, because they lie inside the Brillouin zone. -/
lemma clin_low (m : ℕ) (hm : 2 * m < N) (b : Site N → ℂ) (ω : Noise₂) :
    clin (fun k : Site N => xi₂ (zvar k)) Finset.univ (fun k => if rep k ∈ cube m then b k else 0) ω = clin xi (cube m) (fun q => b (red N q)) (fam₁ ω) := by
  rw [clin, clin, ← sum_rep hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : rep k ∈ cube m
  · have h1 : rep k ∈ cube ((N - 1) / 2) := cube_mono (by omega) h
    rw [ite_eq_left h, ite_eq_left h, red_rep, zvar, ite_eq_left h1]; rfl
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

lemma norm_add_three_sq_le (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

/-- Change of variables: the first family of `Noise₂` has the law of the variables of the continuum field. -/
lemma integral_norm_sq_fam₁ {G : Noise → ℂ} (hG : MemLp G 2 noise) : ∫ ω, ‖G (fam₁ ω)‖ ^ 2 ∂noise₂ = ∫ ξ, ‖G ξ‖ ^ 2 ∂noise := by
  have h := integral_map (μ := noise₂) measurable_fam₁.aemeasurable (f := fun ξ => ‖G ξ‖ ^ 2) (by rw [map_fam₁]; exact hG.norm.integrable_sq.aestronglyMeasurable)
  rw [map_fam₁] at h; exact h.symm

/-- **The linear terms of the coupled fields on one lattice.** `E |a² ∑_x ζ_x φ_a(x) - ∫ ζ φ|²` is at most three times the sum of three parts: the momenta outside of the square `|k₁|, |k₂| ≤ m` on the lattice, the
differences of the coefficients inside of this square, and the momenta outside in the continuum. -/
theorem integral_linear_sub_le (hL : 0 < L) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) {K : ℝ} (hK : 0 ≤ K) (hsK : ∀ k, s k ≤ K * spec L (rep k)) {ζ : ℝ × ℝ → ℂ} (hζL : IntegrableOn ζ (box L))
    {C : ℝ} (hC : ∀ M, ∑ k ∈ cube M, ‖fc L ζ k‖ ^ 2 ≤ C) {ζa : Site N → ℂ} {B : ℝ} (hB : ∀ x, ‖ζa x‖ ≤ B) {m : ℕ} (hm : 2 * m < N) :
    ∫ ω, ‖llinC L s ζa ω - smeared L ζ (fam₁ ω)‖ ^ 2 ∂noise₂ ≤ 3 * (K * cA L ^ 2 * (((m : ℝ) + 1)⁻¹) ^ 2 * (L ^ 2 * B ^ 2)) +
      3 * ∑ q ∈ cube m, ‖(Real.sqrt (s (red N q)) : ℂ) * lfc L ζa (red N q) - (cc L q : ℂ) * fc L ζ q‖ ^ 2 + 3 * ∫ ξ, ‖smearedM L ζ m ξ - smeared L ζ ξ‖ ^ 2 ∂noise := by
  obtain ⟨s1, -⟩ := smeared_spec hL hζL hC
  have hsM : MemLp (smearedM L ζ m) 2 noise := by rw [smearedM_fun hζL]; exact stdNormal_xi.memLp_clin _ _
  have hη := stdNormal_xi₂.precomp (zvar_injective (N := N))
  -- the three parts of the difference
  let b : Site N → ℂ := fun k => (Real.sqrt (s k) : ℂ) * lfc L ζa k
  let T1 : Noise₂ → ℂ := clin (fun k : Site N => xi₂ (zvar k)) Finset.univ fun k => if rep k ∈ cube m then 0 else b k
  let G2 : Noise → ℂ := clin xi (cube m) fun q => b (red N q) - (cc L q : ℂ) * fc L ζ q
  let G3 : Noise → ℂ := smearedM L ζ m - smeared L ζ
  have g2 : MemLp G2 2 noise := stdNormal_xi.memLp_clin _ _
  have g3 : MemLp G3 2 noise := hsM.sub s1
  have m1 : MemLp T1 2 noise₂ := hη.memLp_clin _ _
  have m2 : MemLp (fun ω => G2 (fam₁ ω)) 2 noise₂ := g2.comp_measurePreserving measurePreserving_fam₁
  have m3 : MemLp (fun ω => G3 (fam₁ ω)) 2 noise₂ := g3.comp_measurePreserving measurePreserving_fam₁
  have hsum : ∀ ω, llinC L s ζa ω - smeared L ζ (fam₁ ω) = T1 ω + G2 (fam₁ ω) + G3 (fam₁ ω) := fun ω => by
    have e1 : llinC L s ζa ω = T1 ω + clin xi (cube m) (fun q => b (red N q)) (fam₁ ω) := by
      rw [llinC_eq, ← clin_low m hm b ω]
      change clin _ _ _ ω = clin _ _ _ ω + _
      rw [clin, clin, clin, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : rep k ∈ cube m
      · rw [ite_eq_left h, ite_eq_left h, zero_mul, zero_add]
      · rw [ite_eq_right h, ite_eq_right h, zero_mul, add_zero]
    have e2 : G2 (fam₁ ω) = clin xi (cube m) (fun q => b (red N q)) (fam₁ ω) - smearedM L ζ m (fam₁ ω) := by rw [smearedM_eq hζL, clin_sub]
    have e3 : G3 (fam₁ ω) = smearedM L ζ m (fam₁ ω) - smeared L ζ (fam₁ ω) := rfl
    rw [e1, e2, e3]; ring
  have p1 : ∫ ω, ‖T1 ω‖ ^ 2 ∂noise₂ ≤ K * cA L ^ 2 * (((m : ℝ) + 1)⁻¹) ^ 2 * (L ^ 2 * B ^ 2) := by
    refine (hη.integral_norm_sq_clin _ _).le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (sum_norm_sq_lfc_le hL.ne' hB) (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : rep k ∈ cube m
    · rw [ite_eq_left h, norm_zero, zero_pow two_ne_zero]; positivity
    · rw [ite_eq_right h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h0 k)]
      refine mul_le_mul_of_nonneg_right ((hsK k).trans ?_) (sq_nonneg _)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (spec_le_of_notMem hL h) hK
  have p2 : ∫ ω, ‖G2 (fam₁ ω)‖ ^ 2 ∂noise₂ = ∑ q ∈ cube m, ‖b (red N q) - (cc L q : ℂ) * fc L ζ q‖ ^ 2 := by
    rw [integral_norm_sq_fam₁ g2]; exact stdNormal_xi.integral_norm_sq_clin _ _
  have p3 : ∫ ω, ‖G3 (fam₁ ω)‖ ^ 2 ∂noise₂ = ∫ ξ, ‖smearedM L ζ m ξ - smeared L ζ ξ‖ ^ 2 ∂noise := integral_norm_sq_fam₁ g3
  have j1 : Integrable (fun ω => 3 * ‖T1 ω‖ ^ 2) noise₂ := m1.norm.integrable_sq.const_mul 3
  have j2 : Integrable (fun ω => 3 * ‖G2 (fam₁ ω)‖ ^ 2) noise₂ := m2.norm.integrable_sq.const_mul 3
  have j3 : Integrable (fun ω => 3 * ‖G3 (fam₁ ω)‖ ^ 2) noise₂ := m3.norm.integrable_sq.const_mul 3
  have j12 : Integrable (fun ω => 3 * ‖T1 ω‖ ^ 2 + 3 * ‖G2 (fam₁ ω)‖ ^ 2) noise₂ := j1.add j2
  have hle : ∫ ω, ‖llinC L s ζa ω - smeared L ζ (fam₁ ω)‖ ^ 2 ∂noise₂ ≤ 3 * ∫ ω, ‖T1 ω‖ ^ 2 ∂noise₂ + 3 * ∫ ω, ‖G2 (fam₁ ω)‖ ^ 2 ∂noise₂ + 3 * ∫ ω, ‖G3 (fam₁ ω)‖ ^ 2 ∂noise₂ := by
    simp_rw [hsum]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2, ← integral_add j12 j3]
    exact integral_mono (((m1.add m2).add m3).norm.integrable_sq) (j12.add j3) fun ω => norm_add_three_sq_le _ _ _
  rw [p2, p3] at hle
  linarith

omit [NeZero N] in
/-- **The integrals of `ζ φ` converge in `L²`** for the coupled fields: `E |a² ∑_x ζ_x φ_a(x) - ∫ ζ φ|² → 0`. -/
theorem tendsto_linear [l.NeBot] (hL : 0 < L) {N : α → ℕ} [∀ i, NeZero (N i)] (hN : Tendsto N l atTop) {s : ∀ i, Site (N i) → ℝ} (hs0 : ∀ i k, 0 ≤ s i k)
    {K : ℝ} (hK : 0 ≤ K) (hsK : ∀ᶠ i in l, ∀ k, s i k ≤ K * spec L (rep k)) (hs : ∀ k : ℤ × ℤ, Tendsto (fun i => s i (red (N i) k)) l (𝓝 (spec L k)))
    {ζ : ℝ × ℝ → ℂ} (hζL : IntegrableOn ζ (box L)) {ζi : ∀ i, Site (N i) → ℂ} {B : ℝ} (hB : ∀ᶠ i in l, ∀ x, ‖ζi i x‖ ≤ B)
    (hζ : ∀ k : ℤ × ℤ, Tendsto (fun i => lfc L (ζi i) (red (N i) k)) l (𝓝 (fc L ζ k))) :
    Tendsto (fun i => ∫ ω, ‖llinC L (s i) (ζi i) ω - smeared L ζ (fam₁ ω)‖ ^ 2 ∂noise₂) l (𝓝 0) := by
  have hBes := bessel_of_tendsto hL (Li := fun _ => L) tendsto_const_nhds hN hB hζ
  obtain ⟨s1, s2⟩ := smeared_spec hL hζL hBes
  have hsM : ∀ M, MemLp (smearedM L ζ M) 2 noise := fun M => by rw [smearedM_fun hζL]; exact stdNormal_xi.memLp_clin _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- large momenta in the continuum and on the lattice
  have h1 : Tendsto (fun M => ∫ ξ, ‖smearedM L ζ M ξ - smeared L ζ ξ‖ ^ 2 ∂noise) atTop (𝓝 0) := by
    have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp s2).pow 2
    simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
    refine h2.congr fun M => ?_
    have h3 := toReal_eLpNorm_two ((hsM M).sub s1)
    simp only [Function.comp_apply]
    rw [h3, Real.sq_sqrt (integral_nonneg fun ξ => sq_nonneg _)]; rfl
  have h2 : Tendsto (fun M : ℕ => K * cA L ^ 2 * (((M : ℝ) + 1)⁻¹) ^ 2 * (L ^ 2 * B ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_delta (K * cA L ^ 2)).mul_const (L ^ 2 * B ^ 2)
  obtain ⟨m, hm1, hm2⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 12 by positivity))).and (h2.eventually (gt_mem_nhds (show 0 < ε / 12 by positivity)))).exists
  -- the other momenta: the coefficients converge
  have h3 : Tendsto (fun i => ∑ q ∈ cube m, ‖(Real.sqrt (s i (red (N i) q)) : ℂ) * lfc L (ζi i) (red (N i) q) - (cc L q : ℂ) * fc L ζ q‖ ^ 2) l (𝓝 0) := by
    have h4 : ∀ q ∈ cube m, Tendsto (fun i => ‖(Real.sqrt (s i (red (N i) q)) : ℂ) * lfc L (ζi i) (red (N i) q) - (cc L q : ℂ) * fc L ζ q‖ ^ 2) l (𝓝 0) := fun q _ => by
      have h5 : Tendsto (fun i => (Real.sqrt (s i (red (N i) q)) : ℂ) * lfc L (ζi i) (red (N i) q)) l (𝓝 ((cc L q : ℂ) * fc L ζ q)) :=
        ((Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp (hs q))).mul (hζ q)
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 h5).pow 2)
    simpa using tendsto_finsetSum _ h4
  filter_upwards [h3.eventually (gt_mem_nhds (show 0 < ε / 12 by positivity)), hsK, hB, hN.eventually (eventually_gt_atTop (2 * m))] with i i1 i2 i3 i4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
  refine (integral_linear_sub_le hL (hs0 i) hK i2 hζL hBes i3 i4).trans_lt ?_
  linarith

end CoupledLinear

/-! #### The limit theorem on the common probability space -/

section Main

variable {α : Type*} {l : Filter α} {L : ℝ}

/-- The partition function of the continuum theory on the common probability space. -/
lemma ZT_eq_fam₁ (hL : 0 < L) {ζ : ℝ × ℝ → ℂ} (hζL : IntegrableOn ζ (box L)) {C : ℝ} (hC : ∀ M, ∑ k ∈ cube M, ‖fc L ζ k‖ ^ 2 ≤ C) (g : ℝ) :
    ZT g L ζ = ∫ ω, Complex.exp (-(Complex.I * g * ((cubicT L (fam₁ ω) : ℂ) + smeared L ζ (fam₁ ω)))) ∂noise₂ := by
  have hW0 : MemLp (fun ξ => (cubicT L ξ : ℂ) + smeared L ζ ξ) 2 noise := ((cubicT_spec hL).1.ofReal (K := ℂ)).add (smeared_spec hL hζL hC).1
  have h1 := integral_map (μ := noise₂) measurable_fam₁.aemeasurable (f := fun ξ => Complex.exp (-(Complex.I * g * ((cubicT L ξ : ℂ) + smeared L ζ ξ))))
    (by rw [map_fam₁]; exact aesm_boltzmann hW0.aestronglyMeasurable g)
  rw [map_fam₁] at h1; exact h1

/-- **All moments of `exp (g ∫ φ Im ζ)` are bounded** in the continuum. -/
lemma exp_im_smeared_fam₁_le (hL : 0 < L) {ζ : ℝ × ℝ → ℂ} (hζL : IntegrableOn ζ (box L)) {C : ℝ} (hC : ∀ M, ∑ k ∈ cube M, ‖fc L ζ k‖ ^ 2 ≤ C) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * (smeared L ζ (fam₁ ω)).im)) noise₂ ∧ ∫ ω, Real.exp (t * (smeared L ζ (fam₁ ω)).im) ∂noise₂ ≤ Real.exp (C * t ^ 2 / 2) := by
  obtain ⟨h1, h2⟩ := exp_im_smeared_le hL hζL hC t
  refine ⟨measurePreserving_fam₁.integrable_comp_of_integrable h1, le_trans (le_of_eq ?_) h2⟩
  have h3 := integral_map (μ := noise₂) measurable_fam₁.aemeasurable (f := fun ξ => Real.exp (t * (smeared L ζ ξ).im)) (by rw [map_fam₁]; exact h1.aestronglyMeasurable)
  rw [map_fam₁] at h3; exact h3.symm

lemma integral_norm_sq_add_le {P : Measure Noise₂} {X X' : Noise₂ → ℝ} {A A' : Noise₂ → ℂ} (hX : MemLp X 2 P) (hX' : MemLp X' 2 P) (hA : MemLp A 2 P) (hA' : MemLp A' 2 P) :
    ∫ ω, ‖((X ω : ℂ) + A ω) - ((X' ω : ℂ) + A' ω)‖ ^ 2 ∂P ≤ 2 * ∫ ω, (X ω - X' ω) ^ 2 ∂P + 2 * ∫ ω, ‖A ω - A' ω‖ ^ 2 ∂P := by
  have j1 : Integrable (fun ω => 2 * (X ω - X' ω) ^ 2) P := (hX.sub hX').integrable_sq.const_mul 2
  have j2 : Integrable (fun ω => 2 * ‖A ω - A' ω‖ ^ 2) P := (hA.sub hA').norm.integrable_sq.const_mul 2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2]
  refine integral_mono ((((hX.ofReal (K := ℂ)).add hA).sub ((hX'.ofReal (K := ℂ)).add hA')).norm.integrable_sq) (j1.add j2) fun ω => ?_
  have h2 : ((X ω : ℂ) + A ω) - ((X' ω : ℂ) + A' ω) = ((X ω - X' ω : ℝ) : ℂ) + (A ω - A' ω) := by push_cast; ring
  beta_reduce
  rw [h2]
  have h3 := norm_add_le ((X ω - X' ω : ℝ) : ℂ) (A ω - A' ω)
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h5 := sq_abs (X ω - X' ω)
  nlinarith [sq_nonneg (|X ω - X' ω| - ‖A ω - A' ω‖)]

/-- **The two partition functions of the coupled fields**, for one lattice: `|E exp (-i g (X_a + A_a)) - E exp (-i g (X + A))|` is at most `|g| E (|X_a - X| + |A_a - A|) (…)`, and by the inequality of Schwarz at most
the distance in `L²` times a bound of the moments of `exp (g ∫ φ Im ζ)`. `X` is the cubic, `A` the linear term. -/
theorem norm_latZ_sub_ZT_le (hL : 0 < L) {N : ℕ} [NeZero N] {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) {K : ℝ} (hK : 0 ≤ K) (hsK : ∀ k, s k ≤ K)
    {ζ : ℝ × ℝ → ℂ} (hζL : IntegrableOn ζ (box L)) {B : ℝ} (hBes : ∀ M, ∑ k ∈ cube M, ‖fc L ζ k‖ ^ 2 ≤ L ^ 2 * B ^ 2) {ζa : Site N → ℂ} (hB : ∀ x, ‖ζa x‖ ≤ B) (g : ℝ) :
    ‖∫ ω, Complex.exp (-(Complex.I * g * ((lcubicC L s ω : ℂ) + llinC L s ζa ω))) ∂noise₂ - ZT g L ζ‖ ≤
      |g| * (Real.sqrt (2 * ∫ ω, (lcubicC L s ω - cubicT L (fam₁ ω)) ^ 2 ∂noise₂ + 2 * ∫ ω, ‖llinC L s ζa ω - smeared L ζ (fam₁ ω)‖ ^ 2 ∂noise₂) *
        (2 * Real.exp ((K + 1) * (L ^ 2 * B ^ 2) * g ^ 2))) := by
  set E : ℝ := Real.exp ((K + 1) * (L ^ 2 * B ^ 2) * g ^ 2) with hE
  have hE2 : ∀ c : ℝ, c ≤ K + 1 → Real.exp (c * (L ^ 2 * B ^ 2) * (2 * g) ^ 2 / 2) ≤ E ^ 2 := fun c hc => by
    rw [hE, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 ≤ L ^ 2 * B ^ 2 * g ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_right hc h1
    push_cast
    linarith
  have mX : MemLp (fun ω => cubicT L (fam₁ ω)) 2 noise₂ := memLp_comp_fam₁ (cubicT_spec hL).1
  have mA : MemLp (fun ω => smeared L ζ (fam₁ ω)) 2 noise₂ := (smeared_spec hL hζL hBes).1.comp_measurePreserving measurePreserving_fam₁
  have mXi : MemLp (lcubicC L s) 2 noise₂ := memLp_lcubicC L h0 hs
  have mAi : MemLp (llinC L s ζa) 2 noise₂ := memLp_llinC L s ζa
  -- the moments of the modulus
  have e1 := exp_im_smeared_fam₁_le hL hζL hBes (2 * g)
  have e1' : ∫ ω, Real.exp (2 * g * (smeared L ζ (fam₁ ω)).im) ∂noise₂ ≤ E ^ 2 := e1.2.trans (by simpa only [one_mul] using hE2 1 (by linarith))
  have e2 := (stdNormal_xi₂.precomp (zvar_injective (N := N))).exp_im_linear_le hL.ne' h0 hsK hB (2 * g)
  simp_rw [← llinC_eq] at e2
  have e2' := e2.2.trans (hE2 K (by linarith))
  rw [ZT_eq_fam₁ hL hζL hBes g]
  refine norm_expect_sub_le (W := fun ω => (lcubicC L s ω : ℂ) + llinC L s ζa ω) (W' := fun ω => (cubicT L (fam₁ ω) : ℂ) + smeared L ζ (fam₁ ω)) ((mXi.ofReal (K := ℂ)).add mAi)
    ((mX.ofReal (K := ℂ)).add mA) g (Real.exp_pos _).le ?_ ?_ ?_ ?_ (integral_norm_sq_add_le mXi mX mAi mA)
  · simpa only [im_add_ofReal] using e2.1
  · simpa only [im_add_ofReal] using e1.1
  · simpa only [im_add_ofReal] using e2'
  · simpa only [im_add_ofReal] using e1'

/-- **The limit theorem for the coupled fields.** Lattices with `N_i²` points on the same torus, `N_i → ∞`; even spectra `0 ≤ s_i ≤ K/(|p|² + 1)` that converge for every fixed momentum; normal ordering with the variance
of the lattice field; bounded functions `ζ_i` on the lattice whose Fourier coefficients converge to those of `ζ`.

Proof: the estimate `norm_latZ_sub_ZT_le`. The variance of the difference of the cubic terms is Eq. (4.13), which tends to zero (`tendsto_variance`); the integrals of `ζ φ` converge in `L²` (`tendsto_linear`); the
moments of the modulus of the exponential are bounded. -/
theorem tendsto_coupled (hL : 0 < L) {N : α → ℕ} [∀ i, NeZero (N i)] (hN : Tendsto N l atTop)
    {s : ∀ i, Site (N i) → ℝ} (hs0 : ∀ i k, 0 ≤ s i k) (hse : ∀ i k, s i (-k) = s i k) {K : ℝ} (hsK : ∀ᶠ i in l, ∀ k, s i k ≤ K * spec L (rep k))
    (hs : ∀ k : ℤ × ℤ, Tendsto (fun i => s i (red (N i) k)) l (𝓝 (spec L k)))
    {ζ : ℝ × ℝ → ℂ} (hζL : IntegrableOn ζ (box L)) {ζi : ∀ i, Site (N i) → ℂ} {B : ℝ} (hB : ∀ᶠ i in l, ∀ x, ‖ζi i x‖ ≤ B)
    (hζ : ∀ k : ℤ × ℤ, Tendsto (fun i => lfc L (ζi i) (red (N i) k)) l (𝓝 (fc L ζ k))) (g : ℝ) :
    Tendsto (fun i => ∫ ω, Complex.exp (-(Complex.I * g * ((lcubicC L (s i) ω : ℂ) + llinC L (s i) (ζi i) ω))) ∂noise₂) l (𝓝 (ZT g L ζ)) := by
  rcases l.eq_or_neBot with hbot | hbot
  · rw [hbot]; exact tendsto_bot
  have hBes := bessel_of_tendsto hL (Li := fun _ => L) tendsto_const_nhds hN hB hζ
  have hK0 : 0 ≤ K := by
    obtain ⟨i, hi⟩ := hsK.exists
    exact nonneg_of_mul_nonneg_left ((hs0 i 0).trans (hi 0)) (spec_pos L _)
  -- the distance of the exponents in `L²`
  have hV := tendsto_variance hL hN hs0 hse hK0 hsK hs
  have hA := tendsto_linear hL hN hs0 hK0 hsK hs hζL hB hζ
  have h1 := (hV.const_mul 2).add (hA.const_mul 2)
  rw [mul_zero, add_zero] at h1
  have h2 := (((Real.continuous_sqrt.tendsto _).comp h1).mul_const (2 * Real.exp ((K + 1) * (L ^ 2 * B ^ 2) * g ^ 2))).const_mul |g|
  rw [Real.sqrt_zero, zero_mul, mul_zero] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [hsK, hB] with i i1 i2
  exact norm_latZ_sub_ZT_le hL (hs0 i) (hse i) hK0 (fun k => (i1 k).trans (mul_le_of_le_one_right hK0 (spec_le_one L _))) hζL hBes i2 g

end Main

end TorusField

/-! ### Gaussian laws on the lattice, tori with different sides, the general limit theorem -/

namespace TorusField

/-! #### Laws -/

section Laws

/-- **A centred Gaussian law is determined by its covariance matrix.** -/
theorem IsGaussianCov.unique {ι : Type*} [Fintype ι] {μ ν : Measure (ι → ℝ)} {C : ι → ι → ℝ} (hμ : IsGaussianCov μ C) (hν : IsGaussianCov ν C) : μ = ν := by
  classical
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  refine Measure.ext_of_charFunDual ?_
  ext Λ
  set t : ι → ℝ := fun x => Λ fun j => if x = j then 1 else 0 with ht
  have h1 : ∀ φ : ι → ℝ, Λ φ = ∑ x, t x * φ x := fun φ => by
    have h2 := (Λ : (ι → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ φ
    rw [ContinuousLinearMap.coe_coe] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun x _ => by rw [smul_eq_mul, mul_comm]
  have h2 : ∀ ρ : Measure (ι → ℝ), charFunDual ρ Λ = ∫ φ, Complex.exp (Complex.I * ((∑ x, t x * φ x : ℝ) : ℂ)) ∂ρ := fun ρ => by
    rw [charFunDual_apply]
    exact integral_congr_ae (Eventually.of_forall fun φ => by beta_reduce; rw [h1 φ, mul_comm])
  rw [h2, h2, hμ.charFun_eq, hν.charFun_eq]

variable {N : ℕ} [NeZero N]

lemma measurable_lfield (L : ℝ) (s : Site N → ℝ) : Measurable fun (ξ : Noise) (x : Site N) => lfield L s ξ x :=
  Measurable.of_eval fun x => (stdNormal_noise rep_injective).measurable_lin Finset.univ (lcoef L s x)

/-- **The lattice field is Gaussian with the covariance `L⁻² ∑_k s_k cos (2π k·(x - y)/N)`.** -/
theorem isGaussianCov_lfield (L : ℝ) {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) :
    IsGaussianCov (noise.map fun (ξ : Noise) (x : Site N) => lfield L s ξ x) (specCov L s) where
  isProbabilityMeasure := (Measure.isProbabilityMeasure_map_iff (measurable_lfield L s).aemeasurable).2 inferInstance
  charFun_eq t := by
    have h1 : ∀ ξ : Noise, ∑ x, t x * lfield L s ξ x = lin (fun k (ξ : Noise) => ξ (rep k)) Finset.univ (fun k => ∑ x, t x * lcoef L s x k) ξ := fun ξ => by
      simp only [lfield, lin, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
    have hc : Continuous fun φ : Site N → ℝ => Complex.exp (Complex.I * ((∑ x, t x * φ x : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x))))
    rw [integral_map (measurable_lfield L s).aemeasurable hc.aestronglyMeasurable]
    simp_rw [h1]
    rw [(stdNormal_noise rep_injective).integral_cexp_lin]
    congr 3
    simp_rw [← dotp_eq_specCov L h0 hs, dotp, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring

/-- The partition function of a lattice theory as an expectation of the coupled field. The normal ordering with the number `v` instead of the variance of the field adds a multiple of the integral of the field:
it shifts `ζ` by `-3 (v - variance)`. -/
theorem latZ_eq (g : ℝ) {L : ℝ} {s : Site N → ℝ} (h0 : ∀ k, 0 ≤ s k) (hs : ∀ k, s (-k) = s k) {μ : Measure (Site N → ℝ)} (hμ : IsGaussianCov μ (specCov L s))
    (v : ℝ) (ζ : Site N → ℂ) : latZ g L μ v ζ =
      ∫ ω, Complex.exp (-(Complex.I * g * ((lcubicC L s ω : ℂ) + llinC L s (fun x => ζ x - 3 * ((v - lvar L s : ℝ) : ℂ)) ω))) ∂noise₂ := by
  rw [hμ.unique (isGaussianCov_lfieldC L h0 hs), latZ, integral_map (measurable_lfieldC L s).aemeasurable]
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce
    congr 3
    rw [lcubicC, llinC]
    push_cast
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  · have h1 : ∀ x : Site N, Continuous fun φ : Site N → ℝ => (φ x : ℂ) := fun x => Complex.continuous_ofReal.comp (continuous_apply x)
    refine Continuous.aestronglyMeasurable (Complex.continuous_exp.comp ((continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun x _ => ?_))).neg))
    exact (((h1 x).pow 3).sub (continuous_const.mul (h1 x))).add (continuous_const.mul (h1 x))

omit [NeZero N] in
lemma measurable_const_mul_pi {ι : Type*} (t : ℝ) : Measurable fun (φ : ι → ℝ) (x : ι) => t * φ x :=
  Measurable.of_eval fun x => (measurable_const (a := t)).mul (measurable_pi_apply (X := fun _ : ι => ℝ) x)

/-- A multiple of a Gaussian field is Gaussian. -/
lemma IsGaussianCov.const_mul {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)} {C : ι → ι → ℝ} (h : IsGaussianCov μ C) (t : ℝ) :
    IsGaussianCov (μ.map fun φ x => t * φ x) (fun x y => t ^ 2 * C x y) where
  isProbabilityMeasure := by
    have := h.isProbabilityMeasure
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const_mul_pi t).aemeasurable).2 inferInstance
  charFun_eq u := by
    have hc : Continuous fun φ : ι → ℝ => Complex.exp (Complex.I * ((∑ x, u x * φ x : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x))))
    rw [integral_map (measurable_const_mul_pi t).aemeasurable hc.aestronglyMeasurable]
    have h1 := h.charFun_eq fun x => t * u x
    have h2 : ∀ φ : ι → ℝ, ∑ x, t * u x * φ x = ∑ x, u x * (t * φ x) := fun φ => Finset.sum_congr rfl fun x _ => by ring
    simp_rw [h2] at h1
    rw [h1]
    congr 3
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- **Lattice theories with the same number of points on tori with the sides `L'` and `L`** differ only in the unit of the field: let `t³ = (L'/L)²`. The theory of `φ` on the torus with the side `L'` is the theory
of `t φ` on the torus with the side `L`. -/
lemma latZ_scale (g : ℝ) {L L' t : ℝ} (hL : L ≠ 0) (ht : t ^ 3 = (L' / L) ^ 2) (μ : Measure (Site N → ℝ)) (v : ℝ) (ζ : Site N → ℂ) :
    latZ g L' μ v ζ = latZ g L (μ.map fun φ x => t * φ x) (t ^ 2 * v) (fun x => (t : ℂ) ^ 2 * ζ x) := by
  have h1 : ∀ x : Site N, Continuous fun φ : Site N → ℝ => (φ x : ℂ) := fun x => Complex.continuous_ofReal.comp (continuous_apply x)
  rw [latZ, latZ, integral_map (measurable_const_mul_pi t).aemeasurable]
  · refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    beta_reduce
    congr 3
    have h2 : (t : ℂ) ^ 3 * (L : ℂ) ^ 2 = (L' : ℂ) ^ 2 := by
      have h3 : t ^ 3 * L ^ 2 = L' ^ 2 := by rw [ht]; field_simp
      exact_mod_cast h3
    have h4 : ∑ x : Site N, (((t * φ x : ℝ) : ℂ) ^ 3 - 3 * ((t ^ 2 * v : ℝ) : ℂ) * ((t * φ x : ℝ) : ℂ) + (t : ℂ) ^ 2 * ζ x * ((t * φ x : ℝ) : ℂ)) =
        (t : ℂ) ^ 3 * ∑ x : Site N, ((φ x : ℂ) ^ 3 - 3 * v * φ x + ζ x * φ x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by push_cast; ring
    rw [h4, div_pow, div_pow, ← h2]; ring
  · refine Continuous.aestronglyMeasurable (Complex.continuous_exp.comp ((continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun x _ => ?_))).neg))
    exact (((h1 x).pow 3).sub (continuous_const.mul (h1 x))).add (continuous_const.mul (h1 x))

lemma specCov_scale {L L' t : ℝ} (hL : L ≠ 0) (hL' : L' ≠ 0) (ht0 : t ≠ 0) (ht : t ^ 3 = (L' / L) ^ 2) (s : Site N → ℝ) (x y : Site N) :
    t ^ 2 * specCov L' s x y = specCov L (fun k => s k / t) x y := by
  have h3 : t ^ 3 * L ^ 2 = L' ^ 2 := by rw [ht]; field_simp
  have hL2 : t ^ 3 * L ^ 2 ≠ 0 := by positivity
  rw [specCov, specCov, ← h3]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [mul_div_assoc', div_div, div_eq_div_iff hL2 (by positivity)]
  ring

end Laws

/-! #### The general limit theorem -/

section General

variable {α : Type*} {l : Filter α} {L : ℝ}

/-- The coefficients of a constant function. -/
lemma tendsto_lfc_one (hL : 0 < L) {Li : α → ℝ} (hLi : Tendsto Li l (𝓝 L)) {N : α → ℕ} [∀ i, NeZero (N i)] (hN : Tendsto N l atTop) (k : ℤ × ℤ) :
    Tendsto (fun i => lfc (Li i) (fun _ : Site (N i) => (1 : ℂ)) (red (N i) k)) l (𝓝 (fc L (fun _ => 1) k)) := by
  have h1 : fc L (fun _ => 1) k = (((if k = 0 then L ^ 2 else 0) / L : ℝ) : ℂ) := by
    rw [fc, ← int_wave hL k, ← integral_div, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; rw [one_mul, mode_eq])
  have h0 : Tendsto (fun i => (if k = 0 then Li i ^ 2 else 0) / Li i) l (𝓝 ((if k = 0 then L ^ 2 else 0) / L)) := by
    by_cases hk : k = 0
    · simp only [hk, ite_true]; exact (hLi.pow 2).div hLi hL.ne'
    · simp only [hk, ite_false]; exact tendsto_const_nhds.div hLi hL.ne'
  have h2 : Tendsto (fun i => (((if k = 0 then Li i ^ 2 else 0) / Li i : ℝ) : ℂ)) l (𝓝 (fc L (fun _ => 1) k)) := by
    rw [h1]; exact (Complex.continuous_ofReal.tendsto _).comp h0
  refine h2.congr' ?_
  filter_upwards [hLi.eventually (lt_mem_nhds hL), hN.eventually (eventually_gt_atTop (sup k))] with i i1 i2
  rw [lfc_red i1]
  simp only [one_mul]
  have h3 := sum_wave i1 (N := N i) k
  simp only [red_eq_zero_iff i2] at h3
  rw [← h3, ← Complex.ofReal_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  simp_rw [mode_eq]
  rw [← Finset.sum_div]; ring

lemma lfc_sub_const {N : ℕ} [NeZero N] (L : ℝ) (ζ : Site N → ℂ) (c : ℂ) (k : Site N) :
    lfc L (fun x => ζ x - c) k = lfc L ζ k - c * lfc L (fun _ => 1) k := by
  simp only [lfc, sub_mul, Finset.sum_sub_distrib, one_mul, Finset.mul_sum, mul_sub]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

lemma volume_box_lt_top (L : ℝ) : volume (box L) < ⊤ := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top

lemma fc_sub_const {ζ : ℝ × ℝ → ℂ} (hζ : IntegrableOn ζ (box L)) (c : ℂ) (k : ℤ × ℤ) : fc L (fun x => ζ x - c) k = fc L ζ k - c * fc L (fun _ => 1) k := by
  have h1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℂ)) (box L) := integrableOn_const (volume_box_lt_top L).ne
  rw [fc, fc, fc, ← integral_const_mul, ← integral_sub (integrable_mul_mode hζ k) ((integrable_mul_mode h1 k).const_mul c)]
  exact integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; ring)

/-- **The lattice theories converge to the theory on the same torus.** `N_i²` points, `N_i → ∞`. The lattice field is Gaussian with an even spectrum `0 ≤ s_i ≤ K/(|p|² + 1)` that converges to `1/(|p_k|² + 1)` for every
fixed momentum `k`. The number `v_i` in the normal ordering is the variance of the field plus `d_i → d`; the term `-3 d_i ∫ φ` belongs to the linear term. The functions `ζ_i` on the lattice are bounded, and their
coefficients converge to those of `ζ`. -/
theorem tendsto_latZ_same (hL : 0 < L) {N : α → ℕ} [∀ i, NeZero (N i)] (hN : Tendsto N l atTop)
    {s : ∀ i, Site (N i) → ℝ} (hs0 : ∀ i k, 0 ≤ s i k) (hse : ∀ i k, s i (-k) = s i k) {K : ℝ} (hsK : ∀ᶠ i in l, ∀ k, s i k ≤ K * spec L (rep k))
    (hs : ∀ k : ℤ × ℤ, Tendsto (fun i => s i (red (N i) k)) l (𝓝 (spec L k)))
    {μ : ∀ i, Measure (Site (N i) → ℝ)} (hμ : ∀ᶠ i in l, IsGaussianCov (μ i) (specCov L (s i)))
    {v : α → ℝ} {d : ℝ} (hv : Tendsto (fun i => v i - (∑ k, s i k) / L ^ 2) l (𝓝 d))
    {ζ : ℝ × ℝ → ℂ} (hζL : IntegrableOn ζ (box L)) {ζi : ∀ i, Site (N i) → ℂ} {B : ℝ} (hB : ∀ᶠ i in l, ∀ x, ‖ζi i x‖ ≤ B)
    (hζ : ∀ k : ℤ × ℤ, Tendsto (fun i => lfc L (ζi i) (red (N i) k)) l (𝓝 (fc L ζ k))) (g : ℝ) :
    Tendsto (fun i => latZ g L (μ i) (v i) (ζi i)) l (𝓝 (ZT g L fun x => ζ x - 3 * (d : ℂ))) := by
  have hconst : IntegrableOn (fun _ : ℝ × ℝ => (3 * (d : ℂ))) (box L) := integrableOn_const (volume_box_lt_top L).ne
  have hd : Tendsto (fun i => 3 * ((v i - lvar L (s i) : ℝ) : ℂ)) l (𝓝 (3 * (d : ℂ))) := ((Complex.continuous_ofReal.tendsto _).comp hv).const_mul 3
  have hmain := tendsto_coupled hL hN hs0 hse hsK hs (ζ := fun x => ζ x - 3 * (d : ℂ)) (hζL.sub hconst)
    (ζi := fun i x => ζi i x - 3 * ((v i - lvar L (s i) : ℝ) : ℂ)) (B := B + (‖3 * (d : ℂ)‖ + 1)) ?_ (fun k => ?_) g
  · refine hmain.congr' ?_
    filter_upwards [hμ] with i hi
    exact (latZ_eq g (hs0 i) (hse i) hi (v i) (ζi i)).symm
  · filter_upwards [hB, hd.norm.eventually (gt_mem_nhds (lt_add_one ‖3 * (d : ℂ)‖))] with i i1 i2 x
    exact (norm_sub_le _ _).trans (add_le_add (i1 x) i2.le)
  · rw [fc_sub_const hζL]
    simp_rw [lfc_sub_const]
    exact (hζ k).sub (hd.mul (tendsto_lfc_one hL (Li := fun _ => L) tendsto_const_nhds hN k))

/-- **THE LIMIT THEOREM.** Lattice theories with `N_i²` points on tori with the sides `L_i → L`. The lattice field is Gaussian with an even spectrum
`0 ≤ s_i ≤ K/(|p|² + 1)` that converges to `1/(|p_k|² + 1)` for every fixed momentum `k`. The number `v_i` in the normal ordering is the variance of the
field plus `d_i → d`. The functions `ζ_i` on the lattice are bounded, and their coefficients converge to those of `ζ`. Then
`E exp {-i g a² ∑ (φ³ - 3 v_i φ + ζ_i φ)}` converges to the partition function `ZT g L (ζ - 3 d)` on the torus.

Proof: in the unit `t_i`, `t_i³ = (L_i/L)²`, of the field all theories live on the torus with the side `L` (`latZ_scale`), and `t_i → 1`. There the theorem is `tendsto_latZ_same`: coupled fields, Eq. (4.13), the
inequality of Young, bounded moments. No condition on the umklapp processes `k₁ + k₂ + k₃ = N j`, `j ≠ 0`, is necessary: the inequality of Young on the group `(ℤ/N)²` bounds them together with
the terms with `k₁ + k₂ + k₃ = 0`. -/
theorem tendsto_latZ (hL : 0 < L) {Li : α → ℝ} (hLi : Tendsto Li l (𝓝 L)) {N : α → ℕ} [∀ i, NeZero (N i)] (hN : Tendsto N l atTop)
    {s : ∀ i, Site (N i) → ℝ} (hs0 : ∀ i k, 0 ≤ s i k) (hse : ∀ i k, s i (-k) = s i k) {K : ℝ} (hsK : ∀ᶠ i in l, ∀ k, s i k ≤ K * spec L (rep k))
    (hs : ∀ k : ℤ × ℤ, Tendsto (fun i => s i (red (N i) k)) l (𝓝 (spec L k)))
    {μ : ∀ i, Measure (Site (N i) → ℝ)} (hμ : ∀ i, IsGaussianCov (μ i) (specCov (Li i) (s i)))
    {v : α → ℝ} {d : ℝ} (hv : Tendsto (fun i => v i - (∑ k, s i k) / Li i ^ 2) l (𝓝 d))
    {ζ : ℝ × ℝ → ℂ} (hζL : IntegrableOn ζ (box L)) {ζi : ∀ i, Site (N i) → ℂ} {B : ℝ} (hB : ∀ᶠ i in l, ∀ x, ‖ζi i x‖ ≤ B)
    (hζ : ∀ k : ℤ × ℤ, Tendsto (fun i => ((Li i / N i : ℝ) : ℂ) ^ 2 * ∑ x, ζi i x * (mode (Li i) k (pos (Li i) x) : ℂ)) l
      (𝓝 (∫ x in box L, ζ x * (mode L k x : ℂ)))) (g : ℝ) :
    Tendsto (fun i => latZ g (Li i) (μ i) (v i) (ζi i)) l (𝓝 (ZT g L fun x => ζ x - 3 * (d : ℂ))) := by
  -- the unit of the field
  set t : α → ℝ := fun i => ((Li i / L) ^ 2) ^ (1 / 3 : ℝ) with ht
  have ht0 : ∀ i, 0 ≤ t i := fun i => Real.rpow_nonneg (sq_nonneg _) _
  have ht3 : ∀ i, t i ^ 3 = (Li i / L) ^ 2 := fun i => by
    rw [ht]; dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _)]; norm_num
  have ht1 : Tendsto t l (𝓝 1) := by
    have h1 : Tendsto (fun i => (Li i / L) ^ 2) l (𝓝 1) := by simpa [div_self hL.ne'] using (hLi.div_const L).pow 2
    have h2 := (Real.continuousAt_rpow_const (1 : ℝ) (1 / 3 : ℝ) (Or.inl one_ne_zero)).tendsto.comp h1
    rwa [Real.one_rpow] at h2
  have hLp : ∀ᶠ i in l, 0 < Li i := hLi.eventually (lt_mem_nhds hL)
  have htp : ∀ᶠ i in l, 1 / 2 < t i := ht1.eventually (lt_mem_nhds (by norm_num))
  have ht2 : ∀ᶠ i in l, t i < 2 := ht1.eventually (gt_mem_nhds (by norm_num))
  have hr : Tendsto (fun i => L / Li i) l (𝓝 1) := by
    have h1 : Tendsto (fun i => L / Li i) l (𝓝 (L / L)) := tendsto_const_nhds.div hLi hL.ne'
    rwa [div_self hL.ne'] at h1
  refine Tendsto.congr (fun i => (latZ_scale g hL.ne' (ht3 i) (μ i) (v i) (ζi i)).symm) ?_
  refine tendsto_latZ_same hL hN (s := fun i k => s i k / t i) (fun i k => div_nonneg (hs0 i k) (ht0 i)) (fun i k => by rw [hse]) (K := 2 * K) ?_ (fun k => ?_) ?_ ?_ hζL
    (B := 4 * B) ?_ (fun k => ?_) g
  · filter_upwards [hsK, htp] with i i1 i2 k
    have h1 : 0 ≤ K * spec L (rep k) := (hs0 i k).trans (i1 k)
    rw [div_le_iff₀ (by linarith)]
    nlinarith [i1 k, mul_le_mul_of_nonneg_left i2.le h1]
  · have h1 : Tendsto (fun i => s i (red (N i) k) / t i) l (𝓝 (spec L k / 1)) := (hs k).div ht1 one_ne_zero
    rwa [div_one] at h1
  · filter_upwards [hLp, htp] with i i1 i2
    have h1 := (hμ i).const_mul (t i)
    have h2 : (fun x y => t i ^ 2 * specCov (Li i) (s i) x y) = specCov L fun k => s i k / t i := by
      ext x y; exact specCov_scale hL.ne' i1.ne' (by linarith) (ht3 i) (s i) x y
    rwa [h2] at h1
  · have h1 : Tendsto (fun i => t i ^ 2 * (v i - (∑ k, s i k) / Li i ^ 2)) l (𝓝 d) := by simpa using (ht1.pow 2).mul hv
    refine h1.congr' ?_
    filter_upwards [hLp, htp] with i i1 i2
    have h3 : t i ^ 3 * L ^ 2 = Li i ^ 2 := by rw [ht3]; field_simp
    have h4 : t i ≠ 0 := by linarith
    rw [← Finset.sum_div, ← h3]; field_simp
  · filter_upwards [hB, ht2] with i i1 i2 x
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul (by nlinarith [ht0 i]) (i1 x) (norm_nonneg _) (by norm_num)
  · have h1 : Tendsto (fun i => ((t i ^ 2 * (L / Li i) : ℝ) : ℂ) * lfc (Li i) (ζi i) (red (N i) k)) l (𝓝 (fc L ζ k)) := by
      have h2 : Tendsto (fun i => ((t i ^ 2 * (L / Li i) : ℝ) : ℂ)) l (𝓝 1) := by
        have h3 : Tendsto (fun i => t i ^ 2 * (L / Li i)) l (𝓝 1) := by simpa using (ht1.pow 2).mul hr
        exact_mod_cast (Complex.continuous_ofReal.tendsto _).comp h3
      have h4 : Tendsto (fun i => lfc (Li i) (ζi i) (red (N i) k)) l (𝓝 (fc L ζ k)) := by
        refine (hζ k).congr' ?_
        filter_upwards [hLp] with i hi
        exact (lfc_red hi _ _).symm
      simpa using h2.mul h4
    refine h1.congr' ?_
    filter_upwards [hLp] with i hi
    have hN0 : ((N i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (N i)
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hLic : (Li i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
    rw [lfc, lfc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast; field_simp

end General

end TorusField

/-! ### Cell means, the limit theorem for the lattice Laplacian, continuity in the side of the torus -/

namespace TorusField

/-! #### The cells of the lattice -/

section Cells

/-- One component of `nearest`. -/
noncomputable def near1 (L : ℝ) (N : ℕ) (y : ℝ) : ZMod N := ((round (y * N / L) : ℤ) : ZMod N)

lemma nearest_eq (L : ℝ) (N : ℕ) (y : ℝ × ℝ) : nearest L N y = (near1 L N y.1, near1 L N y.2) := rfl

lemma measurable_round' : Measurable (fun y : ℝ => round y) := by
  have h1 : (fun y : ℝ => round y) = fun y : ℝ => ⌊y + 1 / 2⌋ := funext fun y => round_eq y
  rw [h1]; exact Int.measurable_floor.comp (measurable_id.add_const _)

lemma measurableSet_near1 (L : ℝ) (N : ℕ) (n : ZMod N) : MeasurableSet {y | near1 L N y = n} := by
  have h1 : Measurable fun y : ℝ => round (y * N / L) := measurable_round'.comp ((measurable_id.mul_const _).div_const _)
  exact h1 (MeasurableSet.of_discrete (s := {m : ℤ | (m : ZMod N) = n}))

lemma near1_add {L : ℝ} (hL : 0 < L) (N : ℕ) (j : ℤ) (y : ℝ) : near1 L N (j * L + y) = near1 L N y := by
  have h1 : (j * L + y) * N / L = y * N / L + ((j * N : ℤ) : ℝ) := by push_cast; field_simp; ring
  rw [near1, near1, h1, round_add_intCast]; push_cast; simp

/-- A cell has at most the length `L/N` in every direction. -/
lemma volume_cell1_le {L : ℝ} (hL : 0 < L) (N : ℕ) [NeZero N] (n : ZMod N) :
    volume (Ioc (-(L / 2)) (L / 2) ∩ {y | near1 L N y = n}) ≤ ENNReal.ofReal (L / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set A : Set ℝ := {y | near1 L N y = n} with hA
  set m : ℤ := n.valMinAbs with hm
  set t : ℝ := (m - 1 / 2) * (L / N) with ht
  have hinv : ∀ g : AddSubgroup.zmultiples L, (fun x => g +ᵥ x) ⁻¹' A = A := by
    rintro ⟨g, hg⟩
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
    ext y
    change near1 L N (j • L + y) = n ↔ near1 L N y = n
    rw [zsmul_eq_mul, near1_add hL]
  have h1 := (isAddFundamentalDomain_Ioc hL (-(L / 2))).measure_set_eq (isAddFundamentalDomain_Ioc hL t) (measurableSet_near1 L N n) hinv
  have h2 : -(L / 2) + L = L / 2 := by ring
  rw [h2] at h1
  rw [inter_comm, h1]
  have h3 : A ∩ Ioc t (t + L) ⊆ Ioc t (t + L / N) ∪ {t + L} := by
    rintro y ⟨hy1, hy2, hy3⟩
    set u : ℝ := y * N / L with hu
    have e1 : y = u * (L / N) := by rw [hu]; field_simp
    have e2 : (m : ℝ) - 1 / 2 < u := by
      rw [ht, e1] at hy2; exact lt_of_mul_lt_mul_right hy2 (by positivity)
    have e3 : u ≤ m - 1 / 2 + N := by
      rw [ht, e1] at hy3
      have h4 : (m - 1 / 2) * (L / N) + L = (m - 1 / 2 + N) * (L / N) := by field_simp
      rw [h4] at hy3; exact le_of_mul_le_mul_right hy3 (by positivity)
    obtain ⟨r1, r2⟩ := round_eq_iff.1 (rfl : round u = round u)
    set r : ℤ := round u with hr
    have e4 : m ≤ r := by
      have h4 : (m : ℝ) - 1 < r := by linarith
      have h5 : (m : ℝ) < ((r + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.lt_add_one_iff.1 (by exact_mod_cast h5)
    have e5 : r ≤ m + N := by
      have h4 : (r : ℝ) ≤ ((m + N : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h4
    have e6 : (N : ℤ) ∣ r - m := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hm, ZMod.coe_valMinAbs, sub_eq_zero]
      exact hy1
    obtain ⟨c, hc⟩ := e6
    have hN' : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have c0 : 0 ≤ c := by by_contra h; nlinarith [not_le.1 h]
    have c1 : c ≤ 1 := by by_contra h; nlinarith [not_le.1 h]
    rcases (by omega : c = 0 ∨ c = 1) with h | h
    · left
      have h4 : r = m := by rw [h, mul_zero] at hc; omega
      refine ⟨hy2, ?_⟩
      have h5 : t + L / N = (m + 1 / 2) * (L / N) := by rw [ht]; ring
      rw [h5, e1]
      rw [h4] at r2
      exact mul_le_mul_of_nonneg_right r2.le (by positivity)
    · right
      have h4 : r = m + N := by rw [h, mul_one] at hc; omega
      have h5 : t + L = (m + N - 1 / 2) * (L / N) := by rw [ht]; field_simp; ring
      rw [mem_singleton_iff]
      refine le_antisymm hy3 ?_
      rw [h5, e1]
      rw [h4] at r1; push_cast at r1
      exact mul_le_mul_of_nonneg_right r1 (by positivity)
  calc volume (A ∩ Ioc t (t + L)) ≤ volume (Ioc t (t + L / N) ∪ {t + L}) := measure_mono h3
    _ ≤ volume (Ioc t (t + L / N)) + volume {t + L} := measure_union_le _ _
    _ = ENNReal.ofReal (L / N) := by rw [Real.volume_Ioc, Real.volume_singleton, add_zero, add_sub_cancel_left]

lemma box_inter_nearest (L : ℝ) (N : ℕ) (x : Site N) : box L ∩ {y | nearest L N y = x} =
    (Ioc (-(L / 2)) (L / 2) ∩ {y | near1 L N y = x.1}) ×ˢ (Ioc (-(L / 2)) (L / 2) ∩ {y | near1 L N y = x.2}) := by
  ext y
  simp only [box, mem_inter_iff, mem_prod, mem_ofPred_eq, nearest_eq, Prod.ext_iff]; tauto

lemma measurableSet_nearest (L : ℝ) (N : ℕ) (x : Site N) : MeasurableSet {y | nearest L N y = x} := by
  have h1 : {y | nearest L N y = x} = {y | near1 L N y = x.1} ×ˢ {y | near1 L N y = x.2} := by
    ext y; simp only [mem_prod, mem_ofPred_eq, nearest_eq, Prod.ext_iff]
  rw [h1]; exact (measurableSet_near1 L N _).prod (measurableSet_near1 L N _)

lemma volume_cell_le {L : ℝ} (hL : 0 < L) (N : ℕ) [NeZero N] (x : Site N) :
    volume (box L ∩ {y | nearest L N y = x}) ≤ ENNReal.ofReal ((L / N) ^ 2) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [box_inter_nearest, Measure.volume_eq_prod, Measure.prod_prod, sq, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (volume_cell1_le hL N _) (volume_cell1_le hL N _)

variable {L : ℝ} {ζ : ℝ × ℝ → ℂ} {B : ℝ}

/-- The cell means of a bounded function have the same bound. -/
lemma norm_cellMean_le (hL : 0 < L) (hB : ∀ y, ‖ζ y‖ ≤ B) {N : ℕ} [NeZero N] (x : Site N) : ‖cellMean L ζ x‖ ≤ B := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1 := volume_cell_le hL N x
  have h2 : ‖∫ y in box L ∩ {y | nearest L N y = x}, ζ y‖ ≤ B * (L / N) ^ 2 := by
    refine (norm_setIntegral_le_of_norm_le_const (h1.trans_lt ENNReal.ofReal_lt_top) fun y _ => hB y).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hB0
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have h3 : ‖((N : ℂ) / L) ^ 2‖ = ((N : ℝ) / L) ^ 2 := by
    rw [norm_pow, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  rw [cellMean, norm_mul, h3]
  calc ((N : ℝ) / L) ^ 2 * ‖∫ y in box L ∩ {y | nearest L N y = x}, ζ y‖ ≤ ((N : ℝ) / L) ^ 2 * (B * (L / N) ^ 2) := by gcongr
    _ = B := by field_simp

/-- Sums with cell means are integrals over the torus. -/
lemma sum_cellMean (hL : 0 < L) (hζ : IntegrableOn ζ (box L)) {N : ℕ} [NeZero N] (ψ : Site N → ℂ) :
    ((L / N : ℝ) : ℂ) ^ 2 * ∑ x, cellMean L ζ x * ψ x = ∫ y in box L, ζ y * ψ (nearest L N y) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have h1 : ∀ y, ζ y * ψ (nearest L N y) = ∑ x : Site N, {y | nearest L N y = x}.indicator (fun y => ζ y * ψ x) y := fun y => by
    rw [Finset.sum_eq_single (nearest L N y)]
    · rw [indicator_of_mem]; rfl
    · intro x _ hx; exact indicator_of_notMem (fun h => hx (Eq.symm h)) _
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [integral_finsetSum _ fun x _ => (hζ.mul_const (ψ x)).indicator (measurableSet_nearest L N x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [setIntegral_indicator (measurableSet_nearest L N x), integral_mul_const, cellMean]
  push_cast; field_simp

/-- The value of `e_k` at the lattice point next to `y`. -/
lemma mode_nearest (hL : 0 < L) {N : ℕ} [NeZero N] (k : ℤ × ℤ) (y : ℝ × ℝ) : mode L k (pos L (nearest L N y)) =
    cas (2 * Real.pi * (k.1 * (round (y.1 * N / L) / N) + k.2 * (round (y.2 * N / L) / N))) / L := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : ec (red N k) (nearest L N y) =
      Complex.exp (((2 * Real.pi * (k.1 * (round (y.1 * N / L) / N) + k.2 * (round (y.2 * N / L) / N)) : ℝ) : ℂ) * Complex.I) := by
    have h2 : (red N k).1 * (nearest L N y).1 + (red N k).2 * (nearest L N y).2 = ((k.1 * round (y.1 * N / L) + k.2 * round (y.2 * N / L) : ℤ) : ZMod N) := by
      push_cast; rfl
    rw [ec, h2, ZMod.stdAddChar_coe]
    congr 1
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    push_cast; field_simp
  rw [mode_eq, wave_pos hL, lm, h1, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cas]

lemma tendsto_round_div {α : Type*} {l : Filter α} (hL : 0 < L) {Li : α → ℝ} (hLi : Tendsto Li l (𝓝 L)) {N : α → ℕ} (hN : Tendsto N l atTop) (y : ℝ) :
    Tendsto (fun i => (round (y * N i / Li i) : ℝ) / N i) l (𝓝 (y / L)) := by
  have h1 : Tendsto (fun i => ((N i : ℝ))⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have h2 : Tendsto (fun i => (round (y * N i / Li i) : ℝ) / N i - y / Li i) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using h1.const_mul (1 / 2))
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
    have hi' : (0 : ℝ) < N i := by exact_mod_cast hi
    have h3 : (round (y * N i / Li i) : ℝ) / N i - y / Li i = -((y * N i / Li i - round (y * N i / Li i)) * (N i : ℝ)⁻¹) := by field_simp; ring
    rw [h3, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hi')]
    exact mul_le_mul_of_nonneg_right (abs_sub_round _) (inv_pos.2 hi').le
  have h5 : Tendsto (fun i => y / Li i) l (𝓝 (y / L)) := tendsto_const_nhds.div hLi hL.ne'
  have h4 := h2.add h5
  rw [zero_add] at h4
  exact h4.congr fun i => by ring

/-- Membership in the box, away from the boundary, does not change under a small change of the side. -/
lemma eventually_mem_box {α : Type*} {l : Filter α} {Li : α → ℝ} (hLi : Tendsto Li l (𝓝 L)) {y : ℝ × ℝ} (h1 : |y.1| ≠ L / 2) (h2 : |y.2| ≠ L / 2) :
    ∀ᶠ i in l, (y ∈ box (Li i) ↔ y ∈ box L) := by
  have key : ∀ c : ℝ, |c| ≠ L / 2 → ∀ᶠ i in l, (c ∈ Ioc (-(Li i / 2)) (Li i / 2) ↔ c ∈ Ioc (-(L / 2)) (L / 2)) := fun c hc => by
    rcases lt_or_gt_of_ne hc with h | h
    · filter_upwards [(hLi.div_const 2).eventually (lt_mem_nhds h)] with i hi
      have h3 := abs_lt.1 h
      have h4 := abs_lt.1 hi
      exact ⟨fun _ => ⟨h3.1, h3.2.le⟩, fun _ => ⟨h4.1, h4.2.le⟩⟩
    · filter_upwards [(hLi.div_const 2).eventually (gt_mem_nhds h)] with i hi
      refine ⟨fun h3 => absurd (abs_le.2 ⟨h3.1.le, h3.2⟩) (not_le.2 hi), fun h3 => absurd (abs_le.2 ⟨h3.1.le, h3.2⟩) (not_le.2 h)⟩
  filter_upwards [key _ h1, key _ h2] with i i1 i2
  rw [box, box, mem_prod, mem_prod, i1, i2]

lemma ae_not_boundary (c : ℝ) : ∀ᵐ y : ℝ × ℝ, |y.1| ≠ c ∧ |y.2| ≠ c := by
  have h1 : ∀ d : ℝ, volume ({d} ×ˢ (univ : Set ℝ)) = 0 := fun d => by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h2 : ∀ d : ℝ, volume ((univ : Set ℝ) ×ˢ {d}) = 0 := fun d => by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have h3 : volume (({c} ×ˢ univ ∪ {-c} ×ˢ univ) ∪ (univ ×ˢ {c} ∪ univ ×ˢ {-c}) : Set (ℝ × ℝ)) = 0 :=
    measure_union_null (measure_union_null (h1 c) (h1 (-c))) (measure_union_null (h2 c) (h2 (-c)))
  refine measure_mono_null (fun y hy => ?_) h3
  simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_not] at hy
  rcases hy with h | h
  · left
    rcases abs_choice y.1 with h4 | h4
    · left; exact ⟨by rw [mem_singleton_iff, ← h, h4], mem_univ _⟩
    · right; exact ⟨by rw [mem_singleton_iff, ← h, h4, neg_neg], mem_univ _⟩
  · right
    rcases abs_choice y.2 with h4 | h4
    · left; exact ⟨mem_univ _, by rw [mem_singleton_iff, ← h, h4]⟩
    · right; exact ⟨mem_univ _, by rw [mem_singleton_iff, ← h, h4, neg_neg]⟩

lemma integrableOn_of_bounded (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (L : ℝ) : IntegrableOn ζ (box L) :=
  Measure.integrableOn_of_bounded (volume_box_lt_top L).ne hm.aestronglyMeasurable (Eventually.of_forall hB)

/-- **The coefficients of the cell means converge**, also if the side of the torus varies. -/
theorem tendsto_coef_cellMean {α : Type*} {l : Filter α} [l.IsCountablyGenerated] (hL : 0 < L) {Li : α → ℝ} (hLi : Tendsto Li l (𝓝 L)) {N : α → ℕ}
    [∀ i, NeZero (N i)] (hN : Tendsto N l atTop) (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (k : ℤ × ℤ) :
    Tendsto (fun i => ((Li i / N i : ℝ) : ℂ) ^ 2 * ∑ x : Site (N i), cellMean (Li i) ζ x * (mode (Li i) k (pos (Li i) x) : ℂ)) l
      (𝓝 (∫ x in box L, ζ x * (mode L k x : ℂ))) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set F : α → ℝ × ℝ → ℂ := fun i => (box (Li i)).indicator fun y => ζ y * ((cas (2 * Real.pi * (k.1 * (round (y.1 * N i / Li i) / N i) +
    k.2 * (round (y.2 * N i / Li i) / N i))) / Li i : ℝ) : ℂ) with hF
  have h1 : ∀ᶠ i in l, ∫ y, F i y = ((Li i / N i : ℝ) : ℂ) ^ 2 * ∑ x : Site (N i), cellMean (Li i) ζ x * (mode (Li i) k (pos (Li i) x) : ℂ) := by
    filter_upwards [hLi.eventually (lt_mem_nhds hL)] with i hi
    rw [sum_cellMean hi (integrableOn_of_bounded hm hB _) fun x => (mode (Li i) k (pos (Li i) x) : ℂ), hF]
    dsimp only
    rw [integral_indicator (measurableSet_box _)]
    exact integral_congr_ae (Eventually.of_forall fun y => by beta_reduce; rw [mode_nearest hi])
  refine Tendsto.congr' h1 ?_
  rw [← integral_indicator (measurableSet_box L)]
  have hmeas : ∀ i, Measurable (F i) := fun i => by
    refine Measurable.indicator (hm.mul (Complex.measurable_ofReal.comp ?_)) (measurableSet_box _)
    have h2 : ∀ {f : ℝ × ℝ → ℝ}, Measurable f → Measurable fun y => ((round (f y * N i / Li i) : ℤ) : ℝ) / N i := fun {f} hf =>
      ((measurable_from_top (f := fun m : ℤ => (m : ℝ))).comp (measurable_round'.comp ((hf.mul_const _).div_const _))).div_const _
    exact (continuous_cas.measurable.comp ((((h2 measurable_fst).const_mul _).add ((h2 measurable_snd).const_mul _)).const_mul _)).div_const _
  refine tendsto_integral_filter_of_dominated_convergence ((box (2 * L)).indicator fun _ => B * (4 / L)) (Eventually.of_forall fun i => (hmeas i).aestronglyMeasurable)
    ?_ ((integrableOn_const (volume_box_lt_top _).ne).integrable_indicator (measurableSet_box _)) ?_
  · filter_upwards [hLi.eventually (lt_mem_nhds (half_lt_self hL)), hLi.eventually (gt_mem_nhds (show L < 2 * L by linarith))] with i i1 i2
    refine Eventually.of_forall fun y => ?_
    have hi0 : 0 < Li i := lt_trans (by positivity) i1
    by_cases hy : y ∈ box (Li i)
    · have h2 : y ∈ box (2 * L) := by
        rw [box, mem_prod, mem_Ioc, mem_Ioc] at hy ⊢
        refine ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
      rw [hF]; dsimp only
      rw [indicator_of_mem hy, indicator_of_mem h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hi0]
      refine mul_le_mul (hB y) ?_ (by positivity) hB0
      rw [div_le_div_iff₀ hi0 hL]
      have h3 := abs_cas_le (2 * Real.pi * (k.1 * (round (y.1 * N i / Li i) / N i) + k.2 * (round (y.2 * N i / Li i) / N i)))
      nlinarith
    · rw [hF]; dsimp only
      rw [indicator_of_notMem hy, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  · filter_upwards [ae_not_boundary (L / 2)] with y hy
    have h2 : Tendsto (fun i => ζ y * ((cas (2 * Real.pi * (k.1 * (round (y.1 * N i / Li i) / N i) + k.2 * (round (y.2 * N i / Li i) / N i))) / Li i : ℝ) : ℂ)) l
        (𝓝 (ζ y * (mode L k y : ℂ))) := by
      refine ((Complex.continuous_ofReal.tendsto _).comp (Tendsto.div ?_ hLi hL.ne')).const_mul _
      have h3 : 2 * Real.pi / L * (k.1 * y.1 + k.2 * y.2) = 2 * Real.pi * (k.1 * (y.1 / L) + k.2 * (y.2 / L)) := by field_simp
      rw [h3]
      exact (continuous_cas.tendsto _).comp ((((tendsto_round_div hL hLi hN _).const_mul _).add ((tendsto_round_div hL hLi hN _).const_mul _)).const_mul _)
    by_cases hyL : y ∈ box L
    · rw [indicator_of_mem hyL]
      refine h2.congr' ?_
      filter_upwards [eventually_mem_box hLi hy.1 hy.2] with i hi
      rw [hF]; dsimp only; rw [indicator_of_mem (hi.2 hyL)]
    · rw [indicator_of_notMem hyL]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_box hLi hy.1 hy.2] with i hi
      rw [hF]; dsimp only; rw [indicator_of_notMem fun h => hyL (hi.1 h)]

/-- The coefficients of a constant. -/
theorem tendsto_coef_const {α : Type*} {l : Filter α} (hL : 0 < L) {Li : α → ℝ} (hLi : Tendsto Li l (𝓝 L)) {N : α → ℕ} [∀ i, NeZero (N i)]
    (hN : Tendsto N l atTop) (c : ℂ) (k : ℤ × ℤ) :
    Tendsto (fun i => ((Li i / N i : ℝ) : ℂ) ^ 2 * ∑ x : Site (N i), c * (mode (Li i) k (pos (Li i) x) : ℂ)) l (𝓝 (∫ x in box L, c * (mode L k x : ℂ))) := by
  have h1 := (tendsto_lfc_one hL hLi hN k).const_mul c
  have h2 : ∫ x in box L, c * (mode L k x : ℂ) = c * fc L (fun _ => 1) k := by
    rw [fc, ← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; rw [one_mul])
  rw [h2]
  refine h1.congr' ?_
  filter_upwards [hLi.eventually (lt_mem_nhds hL)] with i hi
  rw [lfc_red hi]
  simp only [one_mul]
  rw [← Finset.mul_sum]; ring

end Cells

/-! #### The limit theorem for the lattice Laplacian -/

section LaplacianLimit

variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {L : ℝ} {ζ : ℝ × ℝ → ℂ} {B : ℝ}

/-- **The limit theorem for the lattice Laplacian of Theorem 1, for tori with the sides `L_i → L`.** The function `ζ` on the plane is bounded and
measurable; it enters the lattice theory by its cell means. The normal ordering uses the variance of the lattice field, and the limit
the one of the torus. -/
theorem tendsto_latZ_lap (hL : 0 < L) {Li : α → ℝ} (hLi : Tendsto Li l (𝓝 L)) {N : α → ℕ} [∀ i, NeZero (N i)] (hN : Tendsto N l atTop)
    {μ : ∀ i, Measure (Site (N i) → ℝ)} (hμ : ∀ i, IsGaussianCov (μ i) (specCov (Li i) (lapSpec (Li i))))
    (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (g : ℝ) :
    Tendsto (fun i => latZ g (Li i) (μ i) ((∑ k : Site (N i), lapSpec (Li i) k) / Li i ^ 2) (cellMean (Li i) ζ)) l (𝓝 (ZT g L ζ)) := by
  have h1 := tendsto_latZ hL hLi hN (fun i k => lapSpec_nonneg (Li i) k) (fun i k => lapSpec_neg (Li i) k) (K := Real.pi ^ 2) ?_
    (tendsto_lapSpec hL hLi hN) hμ (v := fun i => (∑ k : Site (N i), lapSpec (Li i) k) / Li i ^ 2) (d := 0) (by simp only [sub_self]; exact tendsto_const_nhds)
    (integrableOn_of_bounded hm hB L) (ζi := fun i => cellMean (Li i) ζ) (B := B) ?_ (tendsto_coef_cellMean hL hLi hN hm hB) g
  · simpa only [Complex.ofReal_zero, mul_zero, sub_zero] using h1
  · filter_upwards [hLi.eventually (lt_mem_nhds hL), hLi.eventually (gt_mem_nhds (show L < 2 * L by linarith))] with i i1 i2 k
    exact lapSpec_le hL i1 i2.le k
  · filter_upwards [hLi.eventually (lt_mem_nhds hL)] with i i1 x
    exact norm_cellMean_le i1 hB x

/-- **The convergence is locally uniform in the parameters of `ζ`.** Let `ζ_z` depend continuously on the parameters `z`, in the supremum norm, for example `ζ_z = ζ₀ + ∑_j z_j f_j` with bounded measurable functions
`f_j`. Then the partition functions on the lattice converge locally uniformly in `z`. -/
theorem tendstoLocallyUniformly_latZ_lap {E : Type*} [TopologicalSpace E] (hL : 0 < L) {N : α → ℕ} [∀ i, NeZero (N i)] (hN : Tendsto N l atTop)
    {μ : ∀ i, Measure (Site (N i) → ℝ)} (hμ : ∀ i, IsGaussianCov (μ i) (specCov L (lapSpec L))) {ζ : E → ℝ × ℝ → ℂ} (hm : ∀ z, Measurable (ζ z)) {B : E → ℝ} (hB : ∀ z y, ‖ζ z y‖ ≤ B z)
    (hζ : ∀ z₀, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 z₀, ∀ y, ‖ζ z y - ζ z₀ y‖ ≤ ε) (g : ℝ) :
    TendstoLocallyUniformly (fun i z => latZ g L (μ i) ((∑ k : Site (N i), lapSpec L k) / L ^ 2) (cellMean L (ζ z))) (fun z => ZT g L (ζ z)) l := by
  rcases l.eq_or_neBot with hbot | hbot
  · rw [hbot]; intro u _ x; exact ⟨univ, univ_mem, by simp⟩
  -- the limit in the lattice and in the parameters together
  have key : ∀ z₀, Tendsto (fun q : E × α => latZ g L (μ q.2) ((∑ k : Site (N q.2), lapSpec L k) / L ^ 2) (cellMean L (ζ q.1))) (𝓝 z₀ ×ˢ l) (𝓝 (ZT g L (ζ z₀))) := by
    intro z₀
    have hB0 : ∀ᶠ q : E × α in 𝓝 z₀ ×ˢ l, ∀ y, ‖ζ q.1 y‖ ≤ B z₀ + 1 := by
      filter_upwards [tendsto_fst.eventually (hζ z₀ 1 one_pos)] with q hq y
      calc ‖ζ q.1 y‖ = ‖ζ z₀ y + (ζ q.1 y - ζ z₀ y)‖ := by congr 1; ring
        _ ≤ B z₀ + 1 := (norm_add_le _ _).trans (add_le_add (hB z₀ y) (hq y))
    have h1 := tendsto_latZ (l := 𝓝 z₀ ×ˢ l) hL (Li := fun _ => L) tendsto_const_nhds (N := fun q => N q.2) (hN.comp tendsto_snd) (fun i k => lapSpec_nonneg L k) (fun i k => lapSpec_neg L k)
      (K := Real.pi ^ 2) (Eventually.of_forall fun i k => lapSpec_le hL hL (by linarith) k) (fun k => (tendsto_lapSpec hL (Li := fun _ : α => L) tendsto_const_nhds hN k).comp tendsto_snd)
      (μ := fun q => μ q.2) (fun q => hμ q.2) (v := fun q => (∑ k : Site (N q.2), lapSpec L k) / L ^ 2) (d := 0) (by simp only [sub_self]; exact tendsto_const_nhds)
      (integrableOn_of_bounded (hm z₀) (hB z₀) L) (ζi := fun q => cellMean L (ζ q.1)) (B := B z₀ + 1) (hB0.mono fun q hq x => norm_cellMean_le hL hq x) (fun k => ?_) g
    · simpa only [Complex.ofReal_zero, mul_zero, sub_zero] using h1
    -- the coefficients
    have h2 := (tendsto_coef_cellMean hL (Li := fun _ : α => L) tendsto_const_nhds hN (hm z₀) (hB z₀) k).comp (tendsto_snd (f := 𝓝 z₀) (g := l))
    refine (tendsto_iff_of_dist ?_).1 h2
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tendsto_fst.eventually (hζ z₀ (ε / (4 * L)) (by positivity)), hB0] with q hq hqB
    have hN0 : (0 : ℝ) < N q.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N q.2))
    have h3 : ∀ x : Site (N q.2), ‖cellMean L (ζ z₀) x - cellMean L (ζ q.1) x‖ ≤ ε / (4 * L) := fun x => by
      have h4 : cellMean L (ζ z₀) x - cellMean L (ζ q.1) x = cellMean L (fun y => ζ z₀ y - ζ q.1 y) x := by
        rw [cellMean, cellMean, cellMean, ← mul_sub, ← integral_sub ((integrableOn_of_bounded (hm z₀) (hB z₀) L).mono_set inter_subset_left) ((integrableOn_of_bounded (hm q.1) hqB L).mono_set inter_subset_left)]
      rw [h4]
      exact norm_cellMean_le hL (fun y => by rw [norm_sub_rev]; exact hq y) x
    have h5 : ∀ x : Site (N q.2), ‖(mode L k (pos L x) : ℂ)‖ ≤ 2 / L := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, mode, abs_div, abs_of_pos hL]
      exact div_le_div_of_nonneg_right (abs_cas_le _) hL.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    simp only [Function.comp_apply]
    rw [dist_eq_norm, ← mul_sub, ← Finset.sum_sub_distrib]
    calc ‖((L / N q.2 : ℝ) : ℂ) ^ 2 * ∑ x : Site (N q.2), (cellMean L (ζ z₀) x * (mode L k (pos L x) : ℂ) - cellMean L (ζ q.1) x * (mode L k (pos L x) : ℂ))‖
        ≤ (L / N q.2) ^ 2 * ∑ _x : Site (N q.2), ε / (4 * L) * (2 / L) := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun x _ => ?_) (sq_nonneg _)
          rw [← sub_mul, norm_mul]
          exact mul_le_mul (h3 x) (h5 x) (norm_nonneg _) (by positivity)
      _ = ε / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card]; push_cast; field_simp; norm_num
      _ < ε := half_lt_self hε
  -- continuity of the limit
  have hcont : ∀ z₀, Tendsto (fun z => ZT g L (ζ z)) (𝓝 z₀) (𝓝 (ZT g L (ζ z₀))) := by
    intro z₀
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 (key z₀) (ε / 2) (by positivity)).curry] with z hz
    have h1 : Tendsto (fun i => latZ g L (μ i) ((∑ k : Site (N i), lapSpec L k) / L ^ 2) (cellMean L (ζ z))) l (𝓝 (ZT g L (ζ z))) :=
      (key z).comp (tendsto_const_nhds.prodMk tendsto_id)
    exact (le_of_tendsto (h1.dist tendsto_const_nhds) (hz.mono fun i hi => hi.le)).trans_lt (half_lt_self hε)
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z₀
  have h1 : Tendsto (fun q : α × E => (ZT g L (ζ q.2), latZ g L (μ q.1) ((∑ k : Site (N q.1), lapSpec L k) / L ^ 2) (cellMean L (ζ q.2)))) (l ×ˢ 𝓝 z₀) (𝓝 (ZT g L (ζ z₀), ZT g L (ζ z₀))) :=
    ((hcont z₀).comp tendsto_snd).prodMk_nhds ((key z₀).comp (tendsto_snd.prodMk tendsto_fst))
  exact h1.mono_right (nhds_le_uniformity _)

/-- **The partition function is a continuous function of the side of the torus**, for a fixed bounded measurable function `ζ` on the plane, for
example a constant plus finitely many bounded functions with compact support. -/
theorem continuousOn_side (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (g : ℝ) : ContinuousOn (fun L => ZT g L ζ) (Ioi 0) := by
  intro L hL
  refine ContinuousAt.continuousWithinAt ?_
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hL' : (0 : ℝ) < L := hL
  -- lattice approximations with a fixed side
  have h1 : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ (0 < u n → dist (latZ g (u n) (noise.map fun (ξ : Noise) (x : Site (m + 1)) => lfield (u n) (lapSpec (u n)) ξ x)
      ((∑ k : Site (m + 1), lapSpec (u n) k) / u n ^ 2) (cellMean (u n) ζ)) (ZT g (u n) ζ) < 1 / ((n : ℝ) + 1)) := by
    intro n
    by_cases hn : 0 < u n
    · have h2 := tendsto_latZ_lap (α := ℕ) (l := atTop) hn (Li := fun _ => u n) tendsto_const_nhds (N := fun m => m + 1) (tendsto_add_atTop_nat 1)
        (μ := fun m => noise.map fun (ξ : Noise) (x : Site (m + 1)) => lfield (u n) (lapSpec (u n)) ξ x)
        (fun m => isGaussianCov_lfield (u n) (fun k => lapSpec_nonneg _ k) fun k => lapSpec_neg _ k) hm hB g
      obtain ⟨m, hm1, hm2⟩ := ((eventually_ge_atTop n).and (Metric.tendsto_nhds.1 h2 (1 / ((n : ℝ) + 1)) (by positivity))).exists
      exact ⟨m, hm1, fun _ => hm2⟩
    · exact ⟨n, le_rfl, fun h => absurd h hn⟩
  choose m hm1 hm2 using h1
  have h3 := tendsto_latZ_lap (α := ℕ) (l := atTop) hL' hu (N := fun n => m n + 1)
    ((tendsto_add_atTop_nat 1).comp (tendsto_atTop_mono hm1 tendsto_id))
    (μ := fun n => noise.map fun (ξ : Noise) (x : Site (m n + 1)) => lfield (u n) (lapSpec (u n)) ξ x)
    (fun n => isGaussianCov_lfield (u n) (fun k => lapSpec_nonneg _ k) fun k => lapSpec_neg _ k) hm hB g
  refine (tendsto_iff_of_dist ?_).1 h3
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hu.eventually (lt_mem_nhds hL')] with n hn
  exact (hm2 n hn).le

end LaplacianLimit

end TorusField

/-! ### Diagonalization of the lattice Laplacian: law and normalization of the free lattice field -/

namespace TorusField

section Diagonal

variable {N : ℕ} [NeZero N]

/-- The form `½ ∑ x [(χ (x + e₁) - χ x)² + (χ (x + e₂) - χ x)² + μ (χ x)²]` of the lattice Laplacian. -/
noncomputable def lapQ (μ : ℝ) (χ : Site N → ℝ) : ℝ :=
  1 / 2 * ∑ x, ((χ (x + (1, 0)) - χ x) ^ 2 + (χ (x + (0, 1)) - χ x) ^ 2 + μ * χ x ^ 2)

omit [NeZero N] in
lemma lm_comm [NeZero N] (k x : Site N) : lm k x = lm x k := by rw [lm, lm, ec_comm]

lemma sum_lm_lm' (k l : Site N) : ∑ x, lm k x * lm l x = if k = l then (N : ℝ) ^ 2 else 0 := by
  rw [← sum_lm_lm k l]; exact Finset.sum_congr rfl fun x _ => by rw [lm_comm k, lm_comm l]

lemma lm_shift (k x e : Site N) : lm k (x + e) = (ec k e).re * lm k x + (ec k e).im * lm (-k) x := by
  rw [lm, lm, lm, ec_add_right, ec_neg_left, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- The lattice function with the coefficients `b`. -/
noncomputable def comb (b : Site N → ℝ) (x : Site N) : ℝ := ∑ k, b k * lm k x

lemma sum_comb_mul (b c : Site N → ℝ) : ∑ x, comb b x * comb c x = (N : ℝ) ^ 2 * ∑ k, b k * c k := by
  have h1 : ∀ x, comb b x * comb c x = ∑ k, ∑ l, b k * c l * (lm k x * lm l x) := fun x => by
    rw [comb, comb, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_lm_lm']
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

lemma comb_shift (b : Site N → ℝ) (x e : Site N) :
    comb b (x + e) = comb (fun k => b k * (ec k e).re) x + comb (fun k => b (-k) * (ec (-k) e).im) x := by
  have h1 : comb (fun k => b (-k) * (ec (-k) e).im) x = ∑ k, b k * (ec k e).im * lm (-k) x := by
    rw [comb, ← Equiv.sum_comp (Equiv.neg (Site N))]
    exact Finset.sum_congr rfl fun k _ => by simp only [Equiv.neg_apply, neg_neg]
  rw [h1, comb, comb, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [lm_shift]; ring

/-- The square of a lattice derivative. -/
lemma sum_sq_diff (b : Site N → ℝ) (e : Site N) : ∑ x, (comb b (x + e) - comb b x) ^ 2 = (N : ℝ) ^ 2 * ∑ k, b k ^ 2 * (2 - 2 * (ec k e).re) := by
  have h1 : ∑ x, comb b (x + e) ^ 2 = ∑ x, comb b x ^ 2 := Equiv.sum_comp (Equiv.addRight e) fun x => comb b x ^ 2
  have h2 : ∑ x, comb b x ^ 2 = (N : ℝ) ^ 2 * ∑ k, b k * b k := by rw [← sum_comb_mul]; exact Finset.sum_congr rfl fun x _ => sq _
  have h3 : ∑ k, b (-k) * (ec (-k) e).im * b k = 0 := by
    have h4 : ∑ k, b (-k) * (ec (-k) e).im * b k = ∑ k, b k * (ec k e).im * b (-k) := by
      rw [← Equiv.sum_comp (Equiv.neg (Site N))]
      exact Finset.sum_congr rfl fun k _ => by simp only [Equiv.neg_apply, neg_neg]
    have h5 : ∑ k, b k * (ec k e).im * b (-k) = -∑ k, b (-k) * (ec (-k) e).im * b k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [ec_neg_left, Complex.conj_im]; ring
    linarith
  have h6 : ∑ x, comb b (x + e) * comb b x = (N : ℝ) ^ 2 * ∑ k, b k * (ec k e).re * b k := by
    simp_rw [comb_shift b _ e, add_mul]
    rw [Finset.sum_add_distrib, sum_comb_mul, sum_comb_mul, h3, mul_zero, add_zero]
  have h7 : ∀ x, (comb b (x + e) - comb b x) ^ 2 = comb b (x + e) ^ 2 - 2 * (comb b (x + e) * comb b x) + comb b x ^ 2 := fun x => by ring
  simp_rw [h7]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h6]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The eigenvalue `4 sin² (π k₁/N) + 4 sin² (π k₂/N)` of the lattice Laplacian. -/
noncomputable def eig (k : Site N) : ℝ := 4 * (Real.sin (Real.pi * k.1.valMinAbs / N) ^ 2 + Real.sin (Real.pi * k.2.valMinAbs / N) ^ 2)

omit [NeZero N] in
lemma eig_nonneg (k : Site N) : 0 ≤ eig k := by unfold eig; positivity

lemma two_sub_ec (a : ZMod N) : 2 - 2 * (ZMod.stdAddChar a : ℂ).re = 4 * Real.sin (Real.pi * a.valMinAbs / N) ^ 2 := by
  have h1 : (ZMod.stdAddChar a : ℂ) = Complex.exp (((2 * (Real.pi * a.valMinAbs / N) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs a]
    rw [ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  rw [h1, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
  linear_combination -4 * Real.sin_sq_add_cos_sq (Real.pi * a.valMinAbs / N)

lemma lapQ_comb (μ : ℝ) (b : Site N → ℝ) : lapQ μ (comb b) = 1 / 2 * ((N : ℝ) ^ 2 * ∑ k, b k ^ 2 * (eig k + μ)) := by
  have h1 : ∀ k : Site N, 2 - 2 * (ec k (1, 0)).re = 4 * Real.sin (Real.pi * k.1.valMinAbs / N) ^ 2 := fun k => by
    rw [ec]; simp only [mul_one, mul_zero, add_zero]; exact two_sub_ec _
  have h2 : ∀ k : Site N, 2 - 2 * (ec k (0, 1)).re = 4 * Real.sin (Real.pi * k.2.valMinAbs / N) ^ 2 := fun k => by
    rw [ec]; simp only [mul_one, mul_zero, zero_add]; exact two_sub_ec _
  have h3 : ∑ x, comb b x ^ 2 = (N : ℝ) ^ 2 * ∑ k, b k * b k := by rw [← sum_comb_mul]; exact Finset.sum_congr rfl fun x _ => sq _
  rw [lapQ, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_sq_diff, sum_sq_diff, ← Finset.mul_sum, h3]
  simp_rw [h1, h2]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [eig]; ring

/-- The matrix that maps independent standard normal variables to the lattice field. -/
noncomputable def Amat (L : ℝ) : Matrix (Site N) (Site N) ℝ := Matrix.of fun x k => lcoef L (lapSpec L) x k

lemma Amat_mulVec (L : ℝ) (η : Site N → ℝ) (x : Site N) : (Amat L).mulVec η x = comb (fun k => Real.sqrt (lapSpec L k) / L * η k) x := by
  rw [show (Amat L).mulVec η x = ∑ k, lcoef L (lapSpec L) x k * η k from rfl, comb]
  exact Finset.sum_congr rfl fun k _ => by rw [lcoef]; ring

lemma lapSpec_eq {L : ℝ} (hL : 0 < L) (k : Site N) : lapSpec L k = (L / N) ^ 2 * (eig k + (L / N) ^ 2)⁻¹ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 := eig_nonneg k
  have h2 : lapSpec L k = (((N : ℝ) / L) ^ 2 * eig k + 1)⁻¹ := by rw [lapSpec, eig]; congr 1; ring
  rw [h2]
  have h3 : ((N : ℝ) / L) ^ 2 * eig k + 1 = ((L / N) ^ 2)⁻¹ * (eig k + (L / N) ^ 2) := by field_simp
  rw [h3, mul_inv, inv_inv]

/-- **The lattice form is diagonal**: `Q(A η) = ½ ∑ η_k²`. -/
theorem lapQ_Amat {L : ℝ} (hL : 0 < L) (η : Site N → ℝ) : lapQ ((L / N) ^ 2) ((Amat L).mulVec η) = 1 / 2 * ∑ k, η k ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : (Amat L).mulVec η = comb fun k => Real.sqrt (lapSpec L k) / L * η k := funext fun x => Amat_mulVec L η x
  rw [h1, lapQ_comb, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : 0 < eig k + (L / N) ^ 2 := by have := eig_nonneg k; positivity
  have h3 : (N : ℝ) ^ 2 * eig k + L ^ 2 ≠ 0 := by have := eig_nonneg k; positivity
  rw [mul_pow, div_pow, Real.sq_sqrt (lapSpec_nonneg L k), lapSpec_eq hL]
  field_simp

lemma det_Amat_ne_zero {L : ℝ} (hL : 0 < L) : (Amat (N := N) L).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 := lapQ_Amat hL v
  rw [hv0] at h1
  have h2 : lapQ ((L / N) ^ 2) (0 : Site N → ℝ) = 0 := by simp [lapQ]
  rw [h2] at h1
  have h3 : ∑ k, v k ^ 2 = 0 := by linarith
  refine hv (funext fun k => ?_)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (v k)).1 h3 k (Finset.mem_univ k)
  exact pow_eq_zero_iff two_ne_zero |>.1 h4

/-- The square of the determinant. -/
lemma det_Amat_sq {L : ℝ} (hL : 0 < L) : (Amat (N := N) L).det ^ 2 = ∏ k : Site N, (eig k + (L / N) ^ 2)⁻¹ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : (Amat (N := N) L).transpose * Amat L = Matrix.diagonal fun k : Site N => (eig k + (L / N) ^ 2)⁻¹ := by
    ext k l
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have h2 : ∀ x : Site N, (Amat L).transpose k x * Amat L x l = Real.sqrt (lapSpec L k) * Real.sqrt (lapSpec L l) / L ^ 2 * (lm k x * lm l x) := fun x => by
      rw [Matrix.transpose_apply, Amat, Matrix.of_apply, Matrix.of_apply, lcoef, lcoef]; ring
    simp_rw [h2]
    rw [← Finset.mul_sum, sum_lm_lm']
    by_cases h : k = l
    · subst h
      simp only [ite_true]
      rw [Real.mul_self_sqrt (lapSpec_nonneg L k), lapSpec_eq hL]; field_simp
    · simp only [h, ite_false, mul_zero]
  have h3 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h3
  rw [sq, h3]

/-- Change of variables. -/
lemma integral_eq_Amat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ} (hL : 0 < L) {f : (Site N → ℝ) → E} (hf : Continuous f) :
    ∫ χ, f χ = |(Amat (N := N) L).det| • ∫ η, f ((Amat L).mulVec η) := by
  have hd := det_Amat_ne_zero (N := N) hL
  have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi hd
  have hc : Continuous (Matrix.toLin' (Amat (N := N) L)) := LinearMap.continuous_of_finiteDimensional _
  have h2 : ∫ η, f ((Amat L).mulVec η) = ∫ χ, f χ ∂(Measure.map (Matrix.toLin' (Amat (N := N) L)) volume) := by
    rw [integral_map hc.aemeasurable hf.aestronglyMeasurable]; rfl
  rw [h2, h1, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_smul, abs_inv, mul_inv_cancel₀ (abs_ne_zero.2 hd), one_smul]

/-- The Gaussian integral with an imaginary source in one variable. -/
lemma integral_gauss_one (c : ℝ) : ∫ x : ℝ, Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * ((Real.exp (-(1 / 2 * x ^ 2)) : ℝ) : ℂ) =
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.exp (-(1 / 2 * c ^ 2)) : ℝ) : ℂ) := by
  have h1 := charFun_gaussianReal (μ := 0) (v := 1) c
  rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul one_ne_zero] at h1
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  have h2 : ∀ x : ℝ, gaussianPDFReal 0 1 x • Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I) =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * ((Real.exp (-(1 / 2 * x ^ 2)) : ℝ) : ℂ)) := fun x => by
    have h3 : gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 * x ^ 2)) := by
      rw [gaussianPDFReal]; simp only [NNReal.coe_one, mul_one, sub_zero]; congr 2; ring
    have h4 : (c : ℂ) * (x : ℂ) * Complex.I = Complex.I * ((c * x : ℝ) : ℂ) := by push_cast; ring
    rw [h3, h4, Complex.real_smul, Complex.ofReal_mul]; ring
  simp_rw [h2] at h1
  rw [integral_const_mul] at h1
  have h5 : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hpos).ne'
  have h6 : Complex.exp ((c : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((1 : ℝ≥0) : ℝ) * (c : ℂ) ^ 2 / 2) = ((Real.exp (-(1 / 2 * c ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [h6] at h1
  rw [← h1, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]

/-- The Gaussian integral with an imaginary source. -/
lemma integral_gauss_pi (c : Site N → ℝ) : ∫ η : Site N → ℝ, Complex.exp (Complex.I * ((∑ k, c k * η k : ℝ) : ℂ)) * ((Real.exp (-(1 / 2 * ∑ k, η k ^ 2)) : ℝ) : ℂ) =
    ((Real.sqrt (2 * Real.pi) ^ (N ^ 2) : ℝ) : ℂ) * ((Real.exp (-(1 / 2 * ∑ k, c k ^ 2)) : ℝ) : ℂ) := by
  have h1 : ∀ η : Site N → ℝ, Complex.exp (Complex.I * ((∑ k, c k * η k : ℝ) : ℂ)) * ((Real.exp (-(1 / 2 * ∑ k, η k ^ 2)) : ℝ) : ℂ) =
      ∏ k, Complex.exp (Complex.I * ((c k * η k : ℝ) : ℂ)) * ((Real.exp (-(1 / 2 * η k ^ 2)) : ℝ) : ℂ) := fun η => by
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Complex.ofReal_sum]
  simp_rw [h1]
  rw [integral_fintype_prod_volume_eq_prod (fun (k : Site N) (x : ℝ) => Complex.exp (Complex.I * ((c k * x : ℝ) : ℂ)) * ((Real.exp (-(1 / 2 * x ^ 2)) : ℝ) : ℂ))]
  simp_rw [integral_gauss_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.card_univ, Fintype.card_prod,
    ZMod.card, ← sq, ← Complex.ofReal_pow]

lemma continuous_lapQ (μ : ℝ) : Continuous (lapQ (N := N) μ) := by
  have h : ∀ y : Site N, Continuous fun χ : Site N → ℝ => χ y := fun y => continuous_apply y
  unfold lapQ
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)
  exact ((((h _).sub (h x)).pow 2).add (((h _).sub (h x)).pow 2)).add (continuous_const.mul ((h x).pow 2))

/-- The normalization `∫ exp (-Q)` of the free lattice field. -/
noncomputable def lapN (N : ℕ) [NeZero N] (L : ℝ) : ℝ := ∫ χ : Site N → ℝ, Real.exp (-lapQ ((L / N) ^ 2) χ)

/-- The characteristic function of the free lattice field. -/
theorem integral_lapQ_source {L : ℝ} (hL : 0 < L) (t : Site N → ℝ) :
    ∫ χ : Site N → ℝ, Complex.exp (Complex.I * ((∑ x, t x * χ x : ℝ) : ℂ)) * ((Real.exp (-lapQ ((L / N) ^ 2) χ) : ℝ) : ℂ) =
      ((|(Amat (N := N) L).det| * Real.sqrt (2 * Real.pi) ^ (N ^ 2) : ℝ) : ℂ) *
        ((Real.exp (-(1 / 2) * ∑ x, ∑ y, t x * specCov L (lapSpec L) x y * t y) : ℝ) : ℂ) := by
  have hc : Continuous fun χ : Site N → ℝ => Complex.exp (Complex.I * ((∑ x, t x * χ x : ℝ) : ℂ)) * ((Real.exp (-lapQ ((L / N) ^ 2) χ) : ℝ) : ℂ) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x))))).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_lapQ _).neg))
  rw [integral_eq_Amat hL hc]
  have h1 : ∀ η : Site N → ℝ, ∑ x, t x * (Amat L).mulVec η x = ∑ k, (∑ x, t x * lcoef L (lapSpec L) x k) * η k := fun η => by
    have h2 : ∀ x, t x * (Amat L).mulVec η x = ∑ k, t x * lcoef L (lapSpec L) x k * η k := fun x => by
      rw [show (Amat L).mulVec η x = ∑ k, lcoef L (lapSpec L) x k * η k from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
  simp_rw [h1, lapQ_Amat hL]
  rw [integral_gauss_pi, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  congr 4
  have h3 : ∑ k, (∑ x, t x * lcoef L (lapSpec L) x k) ^ 2 = ∑ x, ∑ y, t x * specCov L (lapSpec L) x y * t y := by
    simp_rw [← dotp_eq_specCov L (fun k => lapSpec_nonneg L k) (fun k => lapSpec_neg L k), dotp, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h3]; ring

/-- **The normalization of the free lattice field.** -/
theorem lapN_eq {L : ℝ} (hL : 0 < L) : lapN N L = |(Amat (N := N) L).det| * Real.sqrt (2 * Real.pi) ^ (N ^ 2) := by
  have h1 := integral_lapQ_source (N := N) hL 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, Real.exp_zero, Complex.ofReal_one, mul_one] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1

lemma lapN_pos {L : ℝ} (hL : 0 < L) : 0 < lapN N L := by
  rw [lapN_eq hL]
  have h1 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  exact mul_pos (abs_pos.2 (det_Amat_ne_zero hL)) (pow_pos h1 _)

/-- `log ∫ exp (-Q) = (N²/2) log (2π) - ½ ∑_k log (4 sin² (π k₁/N) + 4 sin² (π k₂/N) + a²)`, `a = L/N`. -/
theorem log_lapN {L : ℝ} (hL : 0 < L) :
    Real.log (lapN N L) = (N : ℝ) ^ 2 / 2 * Real.log (2 * Real.pi) - 1 / 2 * ∑ k : Site N, Real.log (eig k + (L / N) ^ 2) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpi : 0 < 2 * Real.pi := by have := Real.pi_pos; positivity
  have h0 : ∀ k : Site N, eig k + (L / N) ^ 2 ≠ 0 := fun k => by have := eig_nonneg k; positivity
  have h1 : 0 < |(Amat (N := N) L).det| := abs_pos.2 (det_Amat_ne_zero hL)
  have h2 : 2 * Real.log |(Amat (N := N) L).det| = -∑ k : Site N, Real.log (eig k + (L / N) ^ 2) := by
    have h3 := congrArg Real.log (det_Amat_sq (N := N) hL)
    rw [← sq_abs, Real.log_pow, Real.log_prod fun k _ => inv_ne_zero (h0 k)] at h3
    simp only [Real.log_inv, Finset.sum_neg_distrib] at h3
    exact_mod_cast h3
  rw [lapN_eq hL, Real.log_mul h1.ne' (pow_pos (Real.sqrt_pos.2 hpi) _).ne', Real.log_pow, Real.log_sqrt hpi.le]
  push_cast
  linarith

/-- The law of the free lattice field: the density `exp (-Q)/∫ exp (-Q)`. -/
noncomputable def lapLaw (N : ℕ) [NeZero N] (L : ℝ) : Measure (Site N → ℝ) :=
  (ENNReal.ofReal (lapN N L))⁻¹ • volume.withDensity fun χ => ENNReal.ofReal (Real.exp (-lapQ ((L / N) ^ 2) χ))

/-- Expectations in the free lattice field as integrals over all fields. -/
theorem integral_lapLaw {L : ℝ} (hL : 0 < L) (F : (Site N → ℝ) → ℂ) :
    ∫ φ, F φ ∂lapLaw N L = (∫ χ : Site N → ℝ, ((Real.exp (-lapQ ((L / N) ^ 2) χ) : ℝ) : ℂ) * F χ) / (lapN N L : ℂ) := by
  have hm : Measurable fun χ : Site N → ℝ => ENNReal.ofReal (Real.exp (-lapQ ((L / N) ^ 2) χ)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_lapQ _).neg).measurable
  have h1 : ∫ φ, F φ ∂(volume.withDensity fun χ : Site N → ℝ => ENNReal.ofReal (Real.exp (-lapQ ((L / N) ^ 2) χ))) =
      ∫ χ : Site N → ℝ, ((Real.exp (-lapQ ((L / N) ^ 2) χ) : ℝ) : ℂ) * F χ := by
    rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  rw [lapLaw, integral_smul_measure, h1, ENNReal.toReal_inv, ENNReal.toReal_ofReal (lapN_pos hL).le, Complex.real_smul, Complex.ofReal_inv]
  exact (div_eq_inv_mul _ _).symm

/-- **The free lattice field with the action `½ a² (φ, (-Δ + 1) φ)` is Gaussian with the spectrum `1/(k̂² + 1)`.** -/
theorem isGaussianCov_lapLaw {L : ℝ} (hL : 0 < L) : IsGaussianCov (lapLaw N L) (specCov L (lapSpec L)) where
  isProbabilityMeasure := by
    have hpos := lapN_pos (N := N) hL
    have h1 : Integrable fun χ : Site N → ℝ => Real.exp (-lapQ ((L / N) ^ 2) χ) := by
      by_contra h
      have h2 : lapN N L = 0 := integral_undef h
      exact hpos.ne' h2
    refine ⟨?_⟩
    rw [lapLaw, _root_.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun χ => (Real.exp_pos _).le), smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top
  charFun_eq t := by
    have hpos := lapN_pos (N := N) hL
    have h1 : (lapN N L : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [integral_lapLaw hL]
    simp_rw [mul_comm (((Real.exp (-lapQ ((L / N) ^ 2) _) : ℝ)) : ℂ)]
    rw [integral_lapQ_source hL, ← lapN_eq hL, mul_div_cancel_left₀ _ h1, Complex.ofReal_exp]

end Diagonal

end TorusField
