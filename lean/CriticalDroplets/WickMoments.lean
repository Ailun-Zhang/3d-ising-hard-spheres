import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Cluster expansion, 3: moments of normal-ordered polynomials

Eqs. (B.8) and (B.9) of Appendix B: the norm in `L^p` of a normal-ordered polynomial of degree at most three in independent normal variables is bounded by the sum of the squares of
its coefficients, whatever the number of the variables. `N2 p f μ` is the square of the norm of `f`.
-/

section Part1

/-!
## Moments of multilinear forms in independent normal variables

`gam T` is the law of independent standard normal variables `ξ t`, `t ∈ T`. `N2 p f μ` is the square of the norm of `f` in `L^p(μ)`.
A multilinear form in independent copies is estimated one copy at a time: for fixed values of the other copies it is a normal
variable, and the inequality of Minkowski in `L^(p/2)` does the rest.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

section Basic

variable (T : Type*) [Fintype T]

/-- The law of independent standard normal variables `ξ t`, `t ∈ T`. -/
noncomputable def gam : Measure (T → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (gam T) := by unfold gam; infer_instance

lemma indep_coord : iIndepFun (fun (t : T) (ξ : T → ℝ) => ξ t) (gam T) :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

variable {T}

lemma mp_coord (t : T) : MeasurePreserving (fun ξ : T → ℝ => ξ t) (gam T) (gaussianReal 0 1) :=
  measurePreserving_eval _ t

lemma map_coord (t : T) : (gam T).map (fun ξ : T → ℝ => ξ t) = gaussianReal 0 1 := (mp_coord t).map_eq

variable (T) in
lemma hasGaussianLaw_gam : HasGaussianLaw (fun ξ : T → ℝ => ξ) (gam T) :=
  iIndepFun.hasGaussianLaw (X := fun (t : T) (ξ : T → ℝ) => ξ t)
    (fun t => ⟨(measurable_pi_apply t).aemeasurable, by rw [map_coord]; infer_instance⟩) (indep_coord T)

instance : IsGaussian (gam T) := by
  have h := (hasGaussianLaw_gam T).isGaussian_map
  rwa [show (fun ξ : T → ℝ => ξ) = id from rfl, Measure.map_id] at h

/-- The law of a linear form is normal with the variance `∑ t, (l t)²`. (Compare `StdNormal.map_lin` in `TorusField`.) -/
lemma map_lin (l : T → ℝ) : (gam T).map (fun ξ => ∑ t, l t * ξ t) = gaussianReal 0 (∑ t, l t ^ 2).toNNReal := by
  have hi : iIndepFun (fun (t : T) (ξ : T → ℝ) => l t * ξ t) (gam T) :=
    (indep_coord T).comp (fun t x => l t * x) fun t => measurable_const_mul (l t)
  have hm : ∀ t : T, Measurable fun ξ : T → ℝ => l t * ξ t := fun t => by fun_prop
  refine Measure.ext_of_charFun ?_
  have h1 : charFun ((gam T).map fun ξ => ∑ t, l t * ξ t) = ∏ t, charFun ((gam T).map fun ξ : T → ℝ => l t * ξ t) :=
    iIndepFun.charFun_map_fun_finsetSum_eq_prod (X := fun (t : T) (ξ : T → ℝ) => l t * ξ t) (s := univ)
      (fun t _ => (hm t).aemeasurable) (hi.restrict _)
  rw [h1]
  ext x
  have h2 : ∀ t, charFun ((gam T).map fun ξ : T → ℝ => l t * ξ t) x = Complex.exp (-(((l t ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 / 2)) := fun t => by
    have h3 : (gam T).map (fun ξ : T → ℝ => l t * ξ t) = ((gam T).map fun ξ : T → ℝ => ξ t).map fun x => l t * x := by
      have hmt : Measurable fun ξ : T → ℝ => ξ t := measurable_pi_apply t
      exact (Measure.map_map (measurable_const_mul (l t)) hmt).symm
    rw [h3, map_coord, gaussianReal_map_const_mul, charFun_gaussianReal]
    congr 1
    simp
  rw [Finset.prod_apply, Finset.prod_congr rfl fun t _ => h2 t, ← Complex.exp_sum, charFun_gaussianReal]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have h4 : (((∑ t, l t ^ 2).toNNReal : ℝ) : ℂ) = ((∑ t, l t ^ 2 : ℝ) : ℂ) := by
    rw [Real.coe_toNNReal _ (sum_nonneg fun t _ => sq_nonneg _)]
  rw [h4]
  simp

end Basic

/-! ### Absolute moments -/

/-- The absolute moment of order `p` of the standard normal law. -/
noncomputable def mom (p : ℝ) : ℝ≥0∞ := ∫⁻ x, ‖x‖ₑ ^ p ∂gaussianReal 0 1

lemma enorm_sq_eq (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  congr 1
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- `E |∑ l t ξ t| ^ p = (∑ (l t)²) ^ (p/2) E |ξ| ^ p`. -/
lemma lintegral_lin {T : Type*} [Fintype T] (l : T → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ ξ, ‖∑ t, l t * ξ t‖ₑ ^ p ∂gam T = (∑ t, ‖l t‖ₑ ^ (2 : ℝ)) ^ (p / 2) * mom p := by
  have hm : Measurable fun ξ : T → ℝ => ∑ t, l t * ξ t := by fun_prop
  have hmp : Measurable fun x : ℝ => ‖x‖ₑ ^ p := by fun_prop
  have h1 : ∫⁻ ξ, ‖∑ t, l t * ξ t‖ₑ ^ p ∂gam T = ∫⁻ x, ‖x‖ₑ ^ p ∂((gam T).map fun ξ => ∑ t, l t * ξ t) :=
    (lintegral_map hmp hm).symm
  set v : ℝ := ∑ t, l t ^ 2 with hv
  have hv0 : 0 ≤ v := sum_nonneg fun t _ => sq_nonneg _
  have h2 : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map fun x => Real.sqrt v * x := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hv0, Real.coe_toNNReal _ hv0]
  have h3 : ∀ x : ℝ, ‖Real.sqrt v * x‖ₑ ^ p = ‖Real.sqrt v‖ₑ ^ p * ‖x‖ₑ ^ p := fun x => by
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp]
  have h4 : ‖Real.sqrt v‖ₑ ^ p = (∑ t, ‖l t‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
    have h5 : ∑ t, ‖l t‖ₑ ^ (2 : ℝ) = ‖Real.sqrt v‖ₑ ^ (2 : ℝ) := by
      simp_rw [enorm_sq_eq]
      rw [Real.sq_sqrt hv0, hv, ENNReal.ofReal_sum_of_nonneg fun t _ => sq_nonneg _]
    rw [h5, ← ENNReal.rpow_mul]
    congr 1; ring
  rw [h1, map_lin, h2, lintegral_map hmp (by fun_prop)]
  simp_rw [h3]
  rw [lintegral_const_mul _ hmp, h4, mom]

/-- `E |ξ| ^ (2 q) ≤ (4 q) ^ (2 q)`. -/
lemma mom_le {q : ℕ} (hq : 1 ≤ q) : mom ((2 * q : ℕ) : ℝ) ≤ ENNReal.ofReal ((4 * q) ^ (2 * q)) := by
  have h1 : ∀ x : ℝ, ‖x‖ₑ ^ ((2 * q : ℕ) : ℝ) ≤
      ENNReal.ofReal ((2 * q).factorial * (Real.exp (1 * x) + Real.exp (-1 * x))) := fun x => by
    rw [ENNReal.rpow_natCast, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) (2 * q)
    have h3 : (0 : ℝ) < (2 * q).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [div_le_iff₀ h3] at h2
    have h4 : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp (-1 * x) := by
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [one_mul]; linarith [Real.exp_pos (-1 * x)]
      · rw [neg_one_mul]; linarith [Real.exp_pos (1 * x)]
    rw [Real.norm_eq_abs]
    calc |x| ^ (2 * q) ≤ Real.exp |x| * (2 * q).factorial := h2
      _ ≤ (Real.exp (1 * x) + Real.exp (-1 * x)) * (2 * q).factorial := by gcongr
      _ = _ := mul_comm _ _
  have hint : ∀ t : ℝ, Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 1) := fun t => integrable_exp_mul_gaussianReal t
  have hval : ∀ t : ℝ, ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := fun t => by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
    simpa [mgf] using h
  have h5 : mom ((2 * q : ℕ) : ℝ) ≤ ENNReal.ofReal ((2 * q).factorial * (2 * Real.exp (1 / 2))) := by
    refine (lintegral_mono h1).trans ?_
    have hint2 : Integrable (fun x : ℝ => ((2 * q).factorial : ℝ) * (Real.exp (1 * x) + Real.exp (-1 * x))) (gaussianReal 0 1) :=
      ((hint 1).add (hint (-1))).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (Filter.Eventually.of_forall fun x => by
      have := Real.exp_pos (1 * x)
      have := Real.exp_pos (-1 * x)
      simp only [Pi.zero_apply]
      positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [integral_const_mul, integral_add (hint 1) (hint (-1)), hval, hval, show ((1 : ℝ) ^ 2 / 2) = 1 / 2 by norm_num,
      show ((-1 : ℝ) ^ 2 / 2) = 1 / 2 by norm_num]
    ring
  refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
  have h6 : Real.exp (1 / 2) ≤ 2 := by
    have h7 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have h8 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h9 : ((2 * q).factorial : ℝ) ≤ (2 * q) ^ (2 * q) := by exact_mod_cast Nat.factorial_le_pow (2 * q)
  have h10 : (4 : ℝ) ≤ 2 ^ (2 * q) := by
    calc (4 : ℝ) = 2 ^ (2 * 1) := by norm_num
      _ ≤ 2 ^ (2 * q) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc ((2 * q).factorial : ℝ) * (2 * Real.exp (1 / 2)) ≤ (2 * q) ^ (2 * q) * 4 := by
        apply mul_le_mul h9 (by linarith) (by positivity) (by positivity)
    _ ≤ (2 * q) ^ (2 * q) * 2 ^ (2 * q) := by gcongr
    _ = (4 * q) ^ (2 * q) := by rw [← mul_pow]; congr 1; ring

/-! ### One independent copy at a time -/

/-- Minkowski's inequality for finite sums. -/
lemma Lp_sum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ a, (∑ i ∈ s, f i a) ^ q ∂μ) ^ (1 / q) ≤ ∑ i ∈ s, (∫⁻ a, f i a ^ q ∂μ) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := by linarith
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hq0, hq0]
  | insert i s hi ih =>
    rw [sum_insert hi]
    have h1 := ENNReal.lintegral_Lp_add_le (μ := μ) (f := f i) (g := fun a => ∑ j ∈ s, f j a) (hf i).aemeasurable
      (Finset.measurable_sum s fun j _ => hf j).aemeasurable hq
    calc (∫⁻ a, (∑ j ∈ insert i s, f j a) ^ q ∂μ) ^ (1 / q)
        = (∫⁻ a, (f i + fun a => ∑ j ∈ s, f j a) a ^ q ∂μ) ^ (1 / q) := by
          congr 2; ext a; rw [sum_insert hi]; rfl
      _ ≤ _ := h1
      _ ≤ _ := by gcongr

/-- The square of the norm in `L^p`. -/
noncomputable def N2 {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (f : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  (∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ) ^ (2 / p)

lemma N2_lin {T : Type*} [Fintype T] (l : T → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    N2 p (fun ξ => ∑ t, l t * ξ t) (gam T) = mom p ^ (2 / p) * ∑ t, ‖l t‖ₑ ^ (2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  rw [N2, lintegral_lin l hp0.le, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show p / 2 * (2 / p) = 1 by field_simp, ENNReal.rpow_one, mul_comm]

/-- **One independent copy.** If `ξ` is independent of `ω`, then `‖∑ t, S t ω ξ t‖_p² ≤ c_p² ∑ t, ‖S t‖_p²`. -/
lemma N2_step {Ω T : Type*} [MeasurableSpace Ω] [Fintype T] {ν : Measure Ω} [SFinite ν] {S : T → Ω → ℝ}
    (hS : ∀ t, Measurable (S t)) {p : ℝ} (hp : 2 ≤ p) :
    N2 p (fun z : Ω × (T → ℝ) => ∑ t, S t z.1 * z.2 t) (ν.prod (gam T)) ≤ mom p ^ (2 / p) * ∑ t, N2 p (S t) ν := by
  have hp0 : 0 < p := by linarith
  have hm : Measurable fun z : Ω × (T → ℝ) => ‖∑ t, S t z.1 * z.2 t‖ₑ ^ p := by
    have : Measurable fun z : Ω × (T → ℝ) => ∑ t, S t z.1 * z.2 t :=
      Finset.measurable_sum _ fun t _ => ((hS t).comp measurable_fst).mul ((measurable_pi_apply t).comp measurable_snd)
    exact this.eNorm.pow_const p
  have hSe : ∀ t, Measurable fun ω => ‖S t ω‖ₑ ^ (2 : ℝ) := fun t => (hS t).eNorm.pow_const _
  rw [N2, lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_lin (fun t => S t _) hp0.le]
  rw [lintegral_mul_const _ ((Finset.measurable_sum _ fun t _ => hSe t).pow_const _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm]
  gcongr
  have h1 := Lp_sum_le (μ := ν) univ hSe (q := p / 2) (by linarith)
  have h2 : 1 / (p / 2) = 2 / p := by field_simp
  rw [h2] at h1
  refine h1.trans (le_of_eq (sum_congr rfl fun t _ => ?_))
  rw [N2]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.rpow_mul]
  congr 1; ring

section Forms

variable {T : Type*} [Fintype T]

/-- The trilinear form in three independent copies. -/
def tri (c : T → T → T → ℝ) (z : ((T → ℝ) × (T → ℝ)) × (T → ℝ)) : ℝ :=
  ∑ e, (∑ b, (∑ a, c a b e * z.1.1 a) * z.1.2 b) * z.2 e

/-- The bilinear form in two independent copies. -/
def bil (c : T → T → ℝ) (z : (T → ℝ) × (T → ℝ)) : ℝ := ∑ b, (∑ a, c a b * z.1 a) * z.2 b

lemma measurable_bil (c : T → T → ℝ) : Measurable (bil c) := by unfold bil; fun_prop

lemma measurable_tri (c : T → T → T → ℝ) : Measurable (tri c) := by unfold tri; fun_prop

lemma N2_bil (c : T → T → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    N2 p (bil c) ((gam T).prod (gam T)) ≤ (mom p ^ (2 / p)) ^ 2 * ∑ a, ∑ b, ‖c a b‖ₑ ^ (2 : ℝ) := by
  have h1 := N2_step (ν := gam T) (S := fun (b : T) (x : T → ℝ) => ∑ a, c a b * x a) (fun b => by fun_prop) hp
  refine h1.trans ?_
  simp_rw [N2_lin _ hp]
  rw [← mul_sum, sum_comm, ← mul_assoc, sq]

lemma N2_tri (c : T → T → T → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    N2 p (tri c) (((gam T).prod (gam T)).prod (gam T)) ≤ (mom p ^ (2 / p)) ^ 3 * ∑ a, ∑ b, ∑ e, ‖c a b e‖ₑ ^ (2 : ℝ) := by
  have h1 := N2_step (ν := (gam T).prod (gam T)) (S := fun (e : T) => bil fun a b => c a b e)
    (fun e => measurable_bil _) hp
  refine h1.trans ?_
  calc mom p ^ (2 / p) * ∑ e, N2 p (bil fun a b => c a b e) ((gam T).prod (gam T))
      ≤ mom p ^ (2 / p) * ∑ e, (mom p ^ (2 / p)) ^ 2 * ∑ a, ∑ b, ‖c a b e‖ₑ ^ (2 : ℝ) := by
        gcongr with e; exact N2_bil _ hp
    _ = (mom p ^ (2 / p)) ^ 3 * ∑ a, ∑ b, ∑ e, ‖c a b e‖ₑ ^ (2 : ℝ) := by
        rw [← mul_sum, ← mul_assoc, sum_comm]
        congr 1
        · ring
        · exact sum_congr rfl fun a _ => sum_comm

end Forms

end ClusterExpansion

end Part1

section Part2

/-!
## Moments of Wick polynomials of degree at most three

`Q2 c`, `Q3 c` are the normal-ordered quadratic and cubic polynomials with the coefficients `c`. With an independent copy `w` of
`x`, the variables `u = (x + w)/√2` and `v = (w - x)/√2` are again independent standard normal families, and
`Q2 c x = -2 E_w ∑ c a b u_a v_b`,  `Q3 c x = -2√2 E_w ∑ c a b e (u_a u_b - δ_ab) v_e`.
By the inequality of Jensen the norms are bounded by those of multilinear forms in independent copies. The bounds do not depend on
the number of variables. No hypercontractivity is used.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

variable {T : Type*} [Fintype T] [DecidableEq T]

/-! ### Integrals of monomials -/

section Monomials

omit [DecidableEq T] in
lemma mp_neg : MeasurePreserving (fun ξ : T → ℝ => -ξ) (gam T) (gam T) := by
  have h : ∀ _ : T, MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := fun _ =>
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  exact measurePreserving_pi _ _ h

omit [DecidableEq T] in
/-- Odd functions have the expectation zero. -/
lemma integral_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (T → ℝ) → E} (hf : ∀ ξ, f (-ξ) = -f ξ) :
    ∫ ξ, f ξ ∂gam T = 0 := by
  have h1 : ∫ ξ, f (-ξ) ∂gam T = ∫ ξ, f ξ ∂gam T :=
    (mp_neg (T := T)).integral_comp (MeasurableEquiv.neg (T → ℝ)).measurableEmbedding f
  simp_rw [hf, integral_neg] at h1
  have h2 : (2 : ℝ) • ∫ ξ, f ξ ∂gam T = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

omit [DecidableEq T] in
lemma memLp_coord (a : T) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (fun ξ : T → ℝ => ξ a) p (gam T) :=
  (memLp_id_gaussianReal' p hp).comp_measurePreserving (mp_coord a)

omit [DecidableEq T] in
lemma integrable_coord (a : T) : Integrable (fun ξ : T → ℝ => ξ a) (gam T) :=
  memLp_one_iff_integrable.1 (memLp_coord a (by simp))

omit [DecidableEq T] in
lemma integrable_coord2 (a b : T) : Integrable (fun ξ : T → ℝ => ξ a * ξ b) (gam T) :=
  (memLp_coord a (p := 2) (by simp)).integrable_mul (memLp_coord b (p := 2) (by simp))

omit [DecidableEq T] in
lemma integrable_coord3 (a b e : T) : Integrable (fun ξ : T → ℝ => ξ a * ξ b * ξ e) (gam T) := by
  have h : ∀ t : T, Integrable (fun ξ : T → ℝ => ‖ξ t‖ ^ 3) (gam T) := fun t =>
    (memLp_coord t (p := ((3 : ℕ) : ℝ≥0∞)) (by simp)).integrable_norm_pow (by norm_num)
  refine (((h a).add (h b)).add (h e)).mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_mul]
  simp only [Pi.add_apply]
  have hx := norm_nonneg (ξ a)
  have hy := norm_nonneg (ξ b)
  have hz := norm_nonneg (ξ e)
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hz) (sq_nonneg (‖ξ a‖ - ‖ξ b‖)),
    mul_nonneg (add_nonneg (add_nonneg hx hy) hz) (sq_nonneg (‖ξ b‖ - ‖ξ e‖)),
    mul_nonneg (add_nonneg (add_nonneg hx hy) hz) (sq_nonneg (‖ξ a‖ - ‖ξ e‖)), mul_nonneg (mul_nonneg hx hy) hz]

lemma integral_coord2 (a b : T) : ∫ ξ, ξ a * ξ b ∂gam T = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    rw [ite_eq_left rfl]
    have h1 : ∫ ξ : T → ℝ, ξ a * ξ a ∂gam T = ∫ x, x * x ∂gaussianReal 0 1 := by
      rw [← map_coord a, integral_map (measurable_pi_apply a).aemeasurable (by fun_prop)]
    have h2 : Var[id; gaussianReal 0 1] = 1 := by rw [variance_id_gaussianReal]; rfl
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h2
    rw [h1, ← h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [sq])
  · rw [ite_eq_right h]
    have h1 := ((indep_coord T).indepFun h).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply a).aestronglyMeasurable (measurable_pi_apply b).aestronglyMeasurable
    rw [h1, integral_odd fun ξ => by simp, zero_mul]

omit [DecidableEq T] in
lemma integrable_poly3 (a b e : T) (A B C D E F G H : ℝ) : Integrable (fun ξ : T → ℝ => A + B * ξ a + C * ξ b + D * ξ e +
    E * (ξ a * ξ b) + F * (ξ a * ξ e) + G * (ξ b * ξ e) + H * (ξ a * ξ b * ξ e)) (gam T) :=
  (((((((integrable_const A).add ((integrable_coord a).const_mul B)).add ((integrable_coord b).const_mul C)).add
    ((integrable_coord e).const_mul D)).add ((integrable_coord2 a b).const_mul E)).add
    ((integrable_coord2 a e).const_mul F)).add ((integrable_coord2 b e).const_mul G)).add ((integrable_coord3 a b e).const_mul H)

/-- The expectation of a polynomial of degree one in each of three variables. -/
lemma integral_poly3 (a b e : T) (A B C D E F G H : ℝ) : ∫ ξ, (A + B * ξ a + C * ξ b + D * ξ e +
    E * (ξ a * ξ b) + F * (ξ a * ξ e) + G * (ξ b * ξ e) + H * (ξ a * ξ b * ξ e)) ∂gam T =
    A + E * (if a = b then 1 else 0) + F * (if a = e then 1 else 0) + G * (if b = e then 1 else 0) := by
  have i0 : Integrable (fun _ : T → ℝ => A) (gam T) := integrable_const A
  have i1 := (integrable_coord (T := T) a).const_mul B
  have i2 := (integrable_coord (T := T) b).const_mul C
  have i3 := (integrable_coord (T := T) e).const_mul D
  have i4 := (integrable_coord2 a b).const_mul E
  have i5 := (integrable_coord2 a e).const_mul F
  have i6 := (integrable_coord2 b e).const_mul G
  have i7 := (integrable_coord3 a b e).const_mul H
  have j1 : Integrable (fun ξ : T → ℝ => A + B * ξ a) (gam T) := i0.add i1
  have j2 : Integrable (fun ξ : T → ℝ => A + B * ξ a + C * ξ b) (gam T) := j1.add i2
  have j3 : Integrable (fun ξ : T → ℝ => A + B * ξ a + C * ξ b + D * ξ e) (gam T) := j2.add i3
  have j4 : Integrable (fun ξ : T → ℝ => A + B * ξ a + C * ξ b + D * ξ e + E * (ξ a * ξ b)) (gam T) := j3.add i4
  have j5 : Integrable (fun ξ : T → ℝ => A + B * ξ a + C * ξ b + D * ξ e + E * (ξ a * ξ b) + F * (ξ a * ξ e)) (gam T) := j4.add i5
  have j6 : Integrable (fun ξ : T → ℝ => A + B * ξ a + C * ξ b + D * ξ e + E * (ξ a * ξ b) + F * (ξ a * ξ e) +
    G * (ξ b * ξ e)) (gam T) := j5.add i6
  rw [integral_add j6 i7, integral_add j5 i6, integral_add j4 i5, integral_add j3 i4, integral_add j2 i3, integral_add j1 i2,
    integral_add i0 i1]
  simp only [integral_const_mul, integral_coord2]
  have o1 : ∀ t : T, ∫ ξ : T → ℝ, ξ t ∂gam T = 0 := fun t => integral_odd fun ξ => by simp
  have o3 : ∫ ξ : T → ℝ, ξ a * ξ b * ξ e ∂gam T = 0 := integral_odd fun ξ => by simp only [Pi.neg_apply]; ring
  rw [o1, o1, o1, o3]
  simp

end Monomials

/-! ### The rotation -/

/-- `(x, w) ↦ ((x + w)/√2, (w - x)/√2)`. -/
noncomputable def rot (z : (T → ℝ) × (T → ℝ)) : (T → ℝ) × (T → ℝ) :=
  (fun t => Real.sqrt 2 / 2 * (z.1 t + z.2 t), fun t => Real.sqrt 2 / 2 * (z.2 t - z.1 t))

omit [DecidableEq T] in
/-- Two independent standard normal families remain such under a rotation. -/
lemma mp_rot : MeasurePreserving (rot (T := T)) ((gam T).prod (gam T)) ((gam T).prod (gam T)) := by
  have h0 : (gam T)[id] = 0 := integral_odd (f := fun ξ : T → ℝ => ξ) fun _ => rfl
  have h1 := IsGaussian.map_rotation_eq_self (μ := gam T) h0 (Real.pi / 4)
  have h2 : (rot (T := T)) = ContinuousLinearMap.rotation (E := T → ℝ) (Real.pi / 4) := by
    ext z t
    · simp only [rot, ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four, Real.sin_pi_div_four, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [rot, ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four, Real.sin_pi_div_four, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
  refine ⟨?_, ?_⟩
  · rw [h2]; exact (ContinuousLinearMap.continuous _).measurable
  · rw [h2]; exact h1

/-! ### Jensen's inequality for the average over the second copy -/

lemma rpow_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) : (∫⁻ ω, ‖f ω‖ₑ ∂μ) ^ p ≤ ∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ := by
  have h1 := eLpNorm'_le_eLpNorm'_of_exponent_le (p := 1) (q := p) one_pos hp μ hf.aestronglyMeasurable
  have h2 : eLpNorm' f 1 μ = ∫⁻ ω, ‖f ω‖ₑ ∂μ := by simp [eLpNorm']
  rw [h2, eLpNorm'] at h1
  have hp0 : 0 < p := by linarith
  calc (∫⁻ ω, ‖f ω‖ₑ ∂μ) ^ p ≤ ((∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ) ^ (1 / p)) ^ p := by gcongr
    _ = ∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ := by rw [← ENNReal.rpow_mul]; simp [hp0.ne']

omit [DecidableEq T] in
/-- If `f x = k E_w G (rot (x, w))`, then `E |f| ^ p ≤ |k| ^ p E |G| ^ p`. -/
lemma lintegral_average_le {f : (T → ℝ) → ℝ} {G : (T → ℝ) × (T → ℝ) → ℝ} (hG : Measurable G) (k : ℝ)
    (hf : ∀ x, f x = k * ∫ w, G (rot (x, w)) ∂gam T) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂gam T ≤ ‖k‖ₑ ^ p * ∫⁻ z, ‖G z‖ₑ ^ p ∂(gam T).prod (gam T) := by
  have hp0 : 0 ≤ p := by linarith
  have hr : Measurable (rot (T := T)) := mp_rot.measurable
  have hGr : Measurable fun z => ‖G (rot z)‖ₑ ^ p := (hG.comp hr).eNorm.pow_const p
  have h1 : ∀ x, ‖f x‖ₑ ^ p ≤ ‖k‖ₑ ^ p * ∫⁻ w, ‖G (rot (x, w))‖ₑ ^ p ∂gam T := fun x => by
    have hx : Measurable fun w => G (rot (x, w)) := (hG.comp hr).comp measurable_prodMk_left
    rw [hf x, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0]
    gcongr
    calc ‖∫ w, G (rot (x, w)) ∂gam T‖ₑ ^ p ≤ (∫⁻ w, ‖G (rot (x, w))‖ₑ ∂gam T) ^ p := by
          gcongr; exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ _ := rpow_lintegral_le hx hp
  calc ∫⁻ x, ‖f x‖ₑ ^ p ∂gam T ≤ ∫⁻ x, ‖k‖ₑ ^ p * ∫⁻ w, ‖G (rot (x, w))‖ₑ ^ p ∂gam T ∂gam T := lintegral_mono h1
    _ = ‖k‖ₑ ^ p * ∫⁻ x, ∫⁻ w, ‖G (rot (x, w))‖ₑ ^ p ∂gam T ∂gam T := lintegral_const_mul _ hGr.lintegral_prod_right'
    _ = ‖k‖ₑ ^ p * ∫⁻ z, ‖G (rot z)‖ₑ ^ p ∂(gam T).prod (gam T) := by rw [lintegral_prod _ hGr.aemeasurable]
    _ = ‖k‖ₑ ^ p * ∫⁻ z, ‖G z‖ₑ ^ p ∂(gam T).prod (gam T) := by
        rw [← lintegral_map (hG.eNorm.pow_const p) hr, mp_rot.map_eq]

/-! ### The Wick polynomials -/

/-- `∑ c a b :ξ_a ξ_b:` -/
def Q2 (c : T → T → ℝ) (ξ : T → ℝ) : ℝ := ∑ b, ∑ a, c a b * (ξ a * ξ b - if a = b then 1 else 0)

/-- `∑ c a b e :ξ_a ξ_b ξ_e:` -/
def Q3 (c : T → T → T → ℝ) (ξ : T → ℝ) : ℝ := ∑ e, ∑ b, ∑ a, c a b e *
  (ξ a * ξ b * ξ e - (if a = b then 1 else 0) * ξ e - (if a = e then 1 else 0) * ξ b - (if b = e then 1 else 0) * ξ a)

lemma measurable_Q2 (c : T → T → ℝ) : Measurable (Q2 c) := by unfold Q2; fun_prop

lemma measurable_Q3 (c : T → T → T → ℝ) : Measurable (Q3 c) := by unfold Q3; fun_prop

private lemma half_sq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination this / 4

/-- `Q2 c x = -2 E_w ∑ c a b u_a v_b`. -/
lemma Q2_eq (c : T → T → ℝ) (x : T → ℝ) : Q2 c x = -2 * ∫ w, bil c (rot (x, w)) ∂gam T := by
  have h1 : ∀ w : T → ℝ, bil c (rot (x, w)) = ∑ b, ∑ a, c a b * (-(1 / 2) * (x a * x b) + -(1 / 2) * x b * w a +
      1 / 2 * x a * w b + 0 * w b + 1 / 2 * (w a * w b) + 0 * (w a * w b) + 0 * (w b * w b) + 0 * (w a * w b * w b)) := by
    intro w
    unfold bil rot
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    linear_combination (c a b * (x a + w a) * (w b - x b)) * half_sq
  simp_rw [h1]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => (integrable_poly3 a b b _ _ _ _ _ _ _ _).const_mul _,
    Q2, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun a _ => (integrable_poly3 a b b _ _ _ _ _ _ _ _).const_mul _, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, integral_poly3]
  ring

/-- The form `∑ c a b e (u_a u_b - δ_ab) v_e`. -/
def mix (c : T → T → T → ℝ) (z : (T → ℝ) × (T → ℝ)) : ℝ := ∑ e, Q2 (fun a b => c a b e) z.1 * z.2 e

lemma measurable_mix (c : T → T → T → ℝ) : Measurable (mix c) := by
  unfold mix
  exact Finset.measurable_sum _ fun e _ => ((measurable_Q2 _).comp measurable_fst).mul
    ((measurable_pi_apply e).comp measurable_snd)

/-- `Q3 c x = -2√2 E_w ∑ c a b e (u_a u_b - δ_ab) v_e`. -/
lemma Q3_eq (c : T → T → T → ℝ) (x : T → ℝ) : Q3 c x = -(2 * Real.sqrt 2) * ∫ w, mix c (rot (x, w)) ∂gam T := by
  set h : ℝ := Real.sqrt 2 / 2 with hh
  have h1 : ∀ w : T → ℝ, mix c (rot (x, w)) = ∑ e, ∑ b, ∑ a, c a b e * h * (
      (-(1 / 2) * (x a * x b) + (if a = b then 1 else 0)) * x e + -(1 / 2) * (x b * x e) * w a + -(1 / 2) * (x a * x e) * w b +
      (1 / 2 * (x a * x b) - (if a = b then 1 else 0)) * w e + -(1 / 2) * x e * (w a * w b) + 1 / 2 * x b * (w a * w e) +
      1 / 2 * x a * (w b * w e) + 1 / 2 * (w a * w b * w e)) := by
    intro w
    unfold mix Q2 rot
    refine sum_congr rfl fun e _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    simp only [← hh]
    have h2 : h * h = 1 / 2 := half_sq
    linear_combination (c a b e * (x a + w a) * (x b + w b) * h * (w e - x e)) * h2
  have h3 : 2 * Real.sqrt 2 * h = 2 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [hh]; linear_combination this
  simp_rw [h1]
  rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ =>
    (integrable_poly3 a b e _ _ _ _ _ _ _ _).const_mul _, Q3, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => (integrable_poly3 a b e _ _ _ _ _ _ _ _).const_mul _,
    mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun a _ => (integrable_poly3 a b e _ _ _ _ _ _ _ _).const_mul _, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, integral_poly3]
  generalize (if a = b then (1 : ℝ) else 0) = d1
  generalize (if a = e then (1 : ℝ) else 0) = d2
  generalize (if b = e then (1 : ℝ) else 0) = d3
  linear_combination (c a b e * ((-(1 / 2) * (x a * x b) + d1) * x e + -(1 / 2) * x e * d1 + 1 / 2 * x b * d2 + 1 / 2 * x a * d3)) * h3

/-! ### The bounds -/

lemma lintegral_Q2_le (c : T → T → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ‖Q2 c x‖ₑ ^ p ∂gam T ≤ ‖(-2 : ℝ)‖ₑ ^ p * ∫⁻ z, ‖bil c z‖ₑ ^ p ∂(gam T).prod (gam T) :=
  lintegral_average_le (measurable_bil c) (-2) (Q2_eq c) hp

lemma mix_eq (c : T → T → T → ℝ) (u v : T → ℝ) : mix c (u, v) = Q2 (fun a b => ∑ e, c a b e * v e) u := by
  unfold mix Q2
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun e _ => by ring

omit [DecidableEq T] in
lemma tri_eq (c : T → T → T → ℝ) (z : (T → ℝ) × (T → ℝ)) (v : T → ℝ) : tri c (z, v) = bil (fun a b => ∑ e, c a b e * v e) z := by
  unfold tri bil
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun e _ => by ring

lemma lintegral_Q3_le (c : T → T → T → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ‖Q3 c x‖ₑ ^ p ∂gam T ≤ ‖-(2 * Real.sqrt 2)‖ₑ ^ p * (‖(-2 : ℝ)‖ₑ ^ p *
      ∫⁻ z, ‖tri c z‖ₑ ^ p ∂((gam T).prod (gam T)).prod (gam T)) := by
  refine (lintegral_average_le (measurable_mix c) _ (Q3_eq c) hp).trans ?_
  gcongr
  have hm : Measurable fun z => ‖mix c z‖ₑ ^ p := (measurable_mix c).eNorm.pow_const p
  have ht : Measurable fun z => ‖tri c z‖ₑ ^ p := (measurable_tri c).eNorm.pow_const p
  rw [lintegral_prod_symm _ hm.aemeasurable, lintegral_prod_symm _ ht.aemeasurable, ← lintegral_const_mul _ ht.lintegral_prod_left']
  refine lintegral_mono fun v => ?_
  simp_rw [mix_eq, tri_eq]
  exact lintegral_Q2_le _ hp

lemma N2_le_of {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → ℝ} {g : Ω' → ℝ}
    {p : ℝ} (hp : 0 < p) (k : ℝ) (h : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ ‖k‖ₑ ^ p * ∫⁻ y, ‖g y‖ₑ ^ p ∂ν) :
    N2 p f μ ≤ ENNReal.ofReal (k ^ 2) * N2 p g ν := by
  unfold N2
  calc (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (2 / p) ≤ (‖k‖ₑ ^ p * ∫⁻ y, ‖g y‖ₑ ^ p ∂ν) ^ (2 / p) := by gcongr
    _ = ENNReal.ofReal (k ^ 2) * (∫⁻ y, ‖g y‖ₑ ^ p ∂ν) ^ (2 / p) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, show p * (2 / p) = 2 by field_simp, enorm_sq_eq]

/-- **The quadratic Wick polynomial:** `‖∑ c a b :ξ_a ξ_b:‖_p² ≤ 4 m² ∑ (c a b)²`, `m = (E |ξ|^p)^(2/p)`. -/
theorem N2_Q2 (c : T → T → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    N2 p (Q2 c) (gam T) ≤ 4 * (mom p ^ (2 / p)) ^ 2 * ∑ a, ∑ b, ‖c a b‖ₑ ^ (2 : ℝ) := by
  have h1 := N2_le_of (by linarith) (-2) (lintegral_Q2_le c (p := p) (by linarith))
  refine h1.trans ?_
  rw [show ENNReal.ofReal ((-2) ^ 2) = 4 by norm_num, mul_assoc]
  gcongr
  exact N2_bil c hp

/-- **The cubic Wick polynomial:** `‖∑ c a b e :ξ_a ξ_b ξ_e:‖_p² ≤ 32 m³ ∑ (c a b e)²`, `m = (E |ξ|^p)^(2/p)`. -/
theorem N2_Q3 (c : T → T → T → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    N2 p (Q3 c) (gam T) ≤ 32 * (mom p ^ (2 / p)) ^ 3 * ∑ a, ∑ b, ∑ e, ‖c a b e‖ₑ ^ (2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have h1 := N2_le_of (f := Q3 c) (g := tri c) (μ := gam T) (ν := ((gam T).prod (gam T)).prod (gam T)) hp0
    (2 * Real.sqrt 2 * 2) (by
      refine (lintegral_Q3_le c (by linarith)).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← eNorm_mul]
      congr 3; ring)
  refine h1.trans ?_
  have h2 : (2 * Real.sqrt 2 * 2) ^ 2 = 32 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linear_combination 16 * this
  rw [h2, show ENNReal.ofReal 32 = 32 by norm_num, mul_assoc]
  gcongr
  exact N2_tri c hp

end ClusterExpansion

end Part2
