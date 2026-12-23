import CriticalDroplets.DropletTheorem
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# Critical droplets of fluctuating shape

The shape of a droplet depends on parameters `γ = (γ_1, …, γ_m)`. In units in which the critical droplet is `K = K(0)`
a droplet has the energy `w e(γ)`, a surface energy minus a volume energy with `e(0) = 1` and `∇ e(0) = 0`, and the
statistical weight `f_w(γ) = A w^β e^(-w e(γ)) a(γ) χ(γ/ε)`. Droplets may not overlap. The saddle point `γ = 0`
contributes `Y(w) = A w^β e^(-w) ∏ (2π/(μ_j w))^(1/2)` to the integral of the weights, where `μ_j` are the eigenvalues of
the second derivatives of `e`. This is the activity of the critical droplets. For large complex `w` and in the window
`ε ~ |w|^(-ϑ)` the droplets have the partition function of equal bodies `K` with the activity `Y(w)`, although the integral
of the modulus of the weights is much larger, and near every large solution of `Y(w) = -yc` the partition function has
a positive density of zeros in the plane of `w`. Two cases are treated in `d ≥ 2` dimensions.

* Boxes with independent sides `1 + γ_j`, `m = d`, for `1/3 ≤ ϑ < 1/2`. The norm of the space is the maximum norm.
* Ellipsoids `(1 + γ) K`, where `K` is the ball of unit diameter and `γ` a symmetric matrix, `m = d (d+1)/2`, for
  `m/(2m+1) < ϑ < 1/2`.

The last two sections contain the general theorem for bodies given as sets `x + K(γ)`, where the assumptions are the ones on
the sets, the weights and the test functions, and the oscillatory integrals with a general quadratic form.

There are no physical premises beyond the weights: all statements are proved.

| theorem | content |
|---|---|
| `boxes_gas_law`, `boxes_zeros` | boxes with independent sides |
| `ellipsoids_gas_law`, `ellipsoids_zeros` | ellipsoids |
| `shape_gas_law`, `shape_zeros_sequence` | the same for any gas of bodies near a saddle point |
| `several_parameters` | oscillatory integrals with a general nondegenerate quadratic form: plane waves, value, products of intervals |
| `Shape.weights` | integrals of the weights with plane waves, and the contribution of the saddle point |
| `box_hyp`, `ell_hyp` | boxes and ellipsoids satisfy the conditions of the general theorem |
| `ell_C3` | condition (C3) for ellipsoids, from the lemma on linear inequalities |
| `box_product` | the overlap of two boxes is a product of a function of one box and one of the other |
| `overlap_iff_supp` | two convex bodies overlap if and only if the sum of their support functions is large enough in every direction |
| `ell_overlap`, `ell_apart` | the overlap of two ellipsoids is decided by a linear function of the parameters |
| `general_upper` | bound for the partition function of bodies given as sets beyond the radius of convergence |
| `eBox_expand`, `exists_boxBasis` | the energy of a box to second order, eigenvalues `1 - d` and `1` |
| `eD_expand`, `exists_ellBasis` | the energy of an ellipsoid to second order, eigenvalues `1 - d` and `2 (d+1)/(d+2)` |
| `sphere_expand` | the surface of an ellipsoid to second order |
| `perimeter_ellipK`, `eEll_eq_perimeter` | the surface area by Nanson's formula is the perimeter in the sense of De Giorgi |
| `general_gas_law`, `general_zeros` | the general theorem for bodies given as sets |
| `GeneralLaw.hyp` | its assumptions imply the ones of `gas_law_log` and `zeros_in_activity` |

| symbol | meaning |
|---|---|
| `XiK ν K f Λ z` | partition function of bodies `x + K(γ)` with the weights `z f(γ)`; overlap means an intersection of positive volume |
| `fsh e a χ A β ε w` | the weights `f_w` |
| `Ysh μ A β w` | the activity `Y(w)` of the critical droplets |
| `Shape b μ e a χ R` | the energy `e` has a nondegenerate saddle point with the eigenvalues `μ` in the basis `b` |
| `boxK`, `eBox`, `boxEig` | the boxes, their energy and its eigenvalues |
| `supp K` | the support function of the body `K` |
| `SymV d`, `symT` | coordinates of the symmetric matrices, and their action on vectors |
| `ellipK`, `eEll`, `ellEig` | the ellipsoids, their energy and its eigenvalues |
| `surfE` | the surface area of an ellipsoid by Nanson's formula |
| `ShapeGas` | the gas in the window is close to equal bodies at the activity `Y(w)` |
| `RefBody K` | a convex body that contains the origin, where `K - K` is the unit ball of the norm |
| `GeneralLaw` | the assumptions of the general theorem on the bodies, the weights and the test functions |
-/

set_option linter.unusedSectionVars false

namespace Droplets

section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

/-! ## 1. Oscillatory integrals in several parameters -/

section Fresnel

variable {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X] {m : Measure X} [SFinite m] {k : X → ι → ℝ}

/-- `b` is a superposition of the plane waves with the frequencies `k x`, with the integrable amplitude `B x`. -/
structure IsFourier (m : Measure X) (k : X → ι → ℝ) (b : (ι → ℝ) → ℂ) (B : X → ℂ) : Prop where
  int : Integrable B m
  meas : ∀ i, Measurable fun x => k x i
  cont : Continuous b
  intb : Integrable b
  rep : ∀ v, b v = ∫ x, B x * Complex.exp (Complex.I * ((∑ i, k x i * v i : ℝ) : ℂ)) ∂m

/-- The product of the roots `(2π/z_i)^(1/2)`, principal values. -/
noncomputable def roots (z : ι → ℂ) : ℂ := ∏ i, (2 * Real.pi / z i) ^ (1 / 2 : ℂ)

lemma norm_dual_le {z : ι → ℂ} (hz : ∀ i, 0 ≤ (z i).re) (x : ι → ℝ) :
    ‖Complex.exp (-∑ i, ((x i : ℝ) : ℂ) ^ 2 / (2 * z i))‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.neg_re, Complex.re_sum]
  refine Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun i _ => ?_))
  have h1 : ((x i : ℝ) : ℂ) ^ 2 / (2 * z i) = ((x i ^ 2 / 2 : ℝ) : ℂ) * (z i)⁻¹ := by
    push_cast; rw [div_eq_mul_inv, mul_inv]; ring
  rw [h1, Complex.re_ofReal_mul, Complex.inv_re]
  exact mul_nonneg (by positivity) (div_nonneg (hz i) (Complex.normSq_nonneg _))

/-- The formula for a positive real part of all `z_i`: Fubini and the Gaussian integral. -/
lemma fresnel_pos {b : (ι → ℝ) → ℂ} {B : X → ℂ} (h : IsFourier m k b B) {z : ι → ℂ} (hz : ∀ i, 0 < (z i).re) (η : ι → ℝ) :
    ∫ v : ι → ℝ, b v * Complex.exp (-∑ i, z i / 2 * ((v i : ℝ) : ℂ) ^ 2 + Complex.I * ((∑ i, η i * v i : ℝ) : ℂ)) =
      roots z * ∫ ξ, B ξ * Complex.exp (-∑ i, ((η i + k ξ i : ℝ) : ℂ) ^ 2 / (2 * z i)) ∂m := by
  have hz2 : ∀ i, 0 < (z i / 2).re := fun i => by
    have h1 : (z i / 2).re = (z i).re / 2 := by
      simp
    rw [h1]; linarith [hz i]
  have hg := GaussianFourier.integrable_cexp_neg_sum_mul_add hz2 (fun _ => 0)
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at hg
  -- the function of both variables
  set F : (ι → ℝ) × X → ℂ := fun p => Complex.exp (-∑ i, z i / 2 * ((p.1 i : ℝ) : ℂ) ^ 2) * B p.2 *
    Complex.exp (Complex.I * ((∑ i, (η i + k p.2 i) * p.1 i : ℝ) : ℂ)) with hF
  have hFi : Integrable F ((volume : Measure (ι → ℝ)).prod m) := by
    have h1 := hg.mul_prod h.int
    refine h1.mul_bdd (c := 1) ?_ (Eventually.of_forall fun p => (norm_osc _).le)
    have h2 : Measurable fun p : (ι → ℝ) × X => ∑ i, (η i + k p.2 i) * p.1 i :=
      Finset.measurable_sum _ fun i _ => (measurable_const.add ((h.meas i).comp measurable_snd)).mul
        ((measurable_pi_apply i).comp measurable_fst)
    exact ((Complex.measurable_ofReal.comp h2).const_mul Complex.I).cexp.aestronglyMeasurable
  have h1 : ∀ v : ι → ℝ, b v * Complex.exp (-∑ i, z i / 2 * ((v i : ℝ) : ℂ) ^ 2 +
      Complex.I * ((∑ i, η i * v i : ℝ) : ℂ)) = ∫ ξ, F (v, ξ) ∂m := fun v => by
    rw [h.rep, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [hF]
    have h2 : ((∑ i, (η i + k ξ i) * v i : ℝ) : ℂ) = ((∑ i, k ξ i * v i : ℝ) : ℂ) + ((∑ i, η i * v i : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, mul_add, Complex.exp_add, Complex.exp_add]; ring
  have h2 : ∀ ξ : X, ∫ v, F (v, ξ) = roots z * (B ξ * Complex.exp (-∑ i, ((η i + k ξ i : ℝ) : ℂ) ^ 2 / (2 * z i))) := by
    intro ξ
    have h3 := GaussianFourier.integral_cexp_neg_sum_mul_add hz2 (fun i => Complex.I * ((η i + k ξ i : ℝ) : ℂ))
    have h4 : ∀ v : ι → ℝ, F (v, ξ) = B ξ * Complex.exp (-∑ i, z i / 2 * ((v i : ℝ) : ℂ) ^ 2 +
        ∑ i, Complex.I * ((η i + k ξ i : ℝ) : ℂ) * ((v i : ℝ) : ℂ)) := fun v => by
      simp only [hF]
      have h5 : Complex.I * ((∑ i, (η i + k ξ i) * v i : ℝ) : ℂ) =
          ∑ i, Complex.I * ((η i + k ξ i : ℝ) : ℂ) * ((v i : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul]; ring
      rw [h5, Complex.exp_add]; ring
    simp only [h4]
    rw [integral_const_mul, h3, Finset.prod_mul_distrib, ← Complex.exp_sum, roots]
    have h6 : ∀ i, (Real.pi : ℂ) / (z i / 2) = 2 * Real.pi / z i := fun i => by
      rw [div_div_eq_mul_div]; ring
    have h7 : ∑ i, (Complex.I * ((η i + k ξ i : ℝ) : ℂ)) ^ 2 / (4 * (z i / 2)) =
        -∑ i, ((η i + k ξ i : ℝ) : ℂ) ^ 2 / (2 * z i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Complex.I_sq]
      have h8 : (4 : ℂ) * (z i / 2) = 2 * z i := by ring
      rw [h8]; ring
    simp only [h6]
    rw [h7]; ring
  simp only [h1]
  rw [integral_integral_swap hFi]
  simp only [h2]
  rw [integral_const_mul]

/-- A quotient with a shifted denominator. -/
lemma continuousAt_quot (c : ℂ) {z : ℂ} (hz0 : z ≠ 0) : ContinuousAt (fun δ : ℝ => c / (z + (δ : ℂ))) 0 := by
  have h0 : z + ((0 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_zero, add_zero]; exact hz0
  have h1 : ContinuousAt (fun δ : ℝ => z + (δ : ℂ)) 0 := by fun_prop
  have h2 : ContinuousAt (fun δ : ℝ => (z + (δ : ℂ))⁻¹) 0 := h1.inv₀ h0
  have h3 : (fun δ : ℝ => c / (z + (δ : ℂ))) = fun δ : ℝ => c * (z + (δ : ℂ))⁻¹ := by
    funext δ; rw [div_eq_mul_inv]
  rw [h3]; exact h2.const_mul c

/-- One root. -/
lemma continuousAt_root {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ContinuousAt (fun δ : ℝ => (2 * (Real.pi : ℂ) / (z + δ)) ^ (1 / 2 : ℂ)) 0 := by
  have h1 : ContinuousAt (fun δ : ℝ => 2 * (Real.pi : ℂ) / (z + δ)) 0 := continuousAt_quot (2 * (Real.pi : ℂ)) hz0
  refine ContinuousAt.cpow h1 continuousAt_const ?_
  have h2 : 2 * (Real.pi : ℂ) / (z + ((0 : ℝ) : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) * z⁻¹ := by
    push_cast; rw [add_zero, div_eq_mul_inv]
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  rw [h2, Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.inv_re, Complex.inv_im]
  have hπ := Real.pi_pos
  rcases hz.eq_or_lt with h3 | h3
  · right
    have h4 : z.im ≠ 0 := fun h => hz0 (Complex.ext h3.symm h)
    exact mul_ne_zero (by positivity) (div_ne_zero (neg_ne_zero.2 h4) hn.ne')
  · left; positivity

lemma tendsto_roots {z : ι → ℂ} (hz : ∀ i, 0 ≤ (z i).re) (hz0 : ∀ i, z i ≠ 0) :
    Tendsto (fun δ : ℝ => roots fun i => z i + δ) (𝓝[>] 0) (𝓝 (roots z)) := by
  have h1 : Tendsto (fun δ : ℝ => ∏ i, (2 * (Real.pi : ℂ) / (z i + δ)) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 (∏ i, (2 * (Real.pi : ℂ) / (z i + ((0 : ℝ) : ℂ))) ^ (1 / 2 : ℂ))) :=
    tendsto_finsetProd _ fun i _ => (continuousAt_root (hz i) (hz0 i)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : ∏ i, (2 * (Real.pi : ℂ) / (z i + ((0 : ℝ) : ℂ))) ^ (1 / 2 : ℂ) = roots z := by
    rw [roots]; exact Finset.prod_congr rfl fun i _ => by rw [Complex.ofReal_zero, add_zero]
  rw [← h2]; exact h1

/-- The integrand of the oscillatory integral. -/
noncomputable def oscI (b : (ι → ℝ) → ℂ) (z : ι → ℂ) (η v : ι → ℝ) : ℂ :=
  b v * Complex.exp (-∑ i, z i / 2 * ((v i : ℝ) : ℂ) ^ 2 + Complex.I * ((∑ i, η i * v i : ℝ) : ℂ))

/-- The integrand of the dual integral. -/
noncomputable def dualI (k : X → ι → ℝ) (B : X → ℂ) (z : ι → ℂ) (η : ι → ℝ) (ξ : X) : ℂ :=
  B ξ * Complex.exp (-∑ i, ((η i + k ξ i : ℝ) : ℂ) ^ 2 / (2 * z i))

lemma norm_oscI_le (b : (ι → ℝ) → ℂ) {z : ι → ℂ} (hz : ∀ i, 0 ≤ (z i).re) (η v : ι → ℝ) : ‖oscI b z η v‖ ≤ ‖b v‖ := by
  rw [oscI, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Complex.exp_add, norm_mul, norm_osc, mul_one, Complex.norm_exp, Complex.neg_re, Complex.re_sum]
  refine Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun i _ => ?_))
  have h1 : z i / 2 * ((v i : ℝ) : ℂ) ^ 2 = ((v i ^ 2 / 2 : ℝ) : ℂ) * z i := by push_cast; ring
  rw [h1, Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (hz i)

lemma continuous_oscI {b : (ι → ℝ) → ℂ} (hb : Continuous b) (z : ι → ℂ) (η : ι → ℝ) : Continuous (oscI b z η) := by
  unfold oscI; exact hb.mul (by fun_prop)

lemma oscI_shift (b : (ι → ℝ) → ℂ) (z : ι → ℂ) (η v : ι → ℝ) (δ : ℝ) : oscI b (fun i => z i + δ) η v =
    oscI b z η v * Complex.exp (((-(∑ i, v i ^ 2 / 2) * δ : ℝ) : ℂ)) := by
  have h1 : ∑ i, (z i + (δ : ℂ)) / 2 * ((v i : ℝ) : ℂ) ^ 2 =
      ∑ i, z i / 2 * ((v i : ℝ) : ℂ) ^ 2 + (((∑ i, v i ^ 2 / 2) * δ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [oscI, oscI, h1, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma tendsto_oscI (b : (ι → ℝ) → ℂ) (z : ι → ℂ) (η v : ι → ℝ) :
    Tendsto (fun δ : ℝ => oscI b (fun i => z i + δ) η v) (𝓝[>] 0) (𝓝 (oscI b z η v)) := by
  simp only [oscI_shift]
  generalize -(∑ i, v i ^ 2 / 2) = c
  have h1 : Continuous fun δ : ℝ => Complex.exp (((c * δ : ℝ) : ℂ)) := by fun_prop
  have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h3 : Complex.exp (((c * 0 : ℝ) : ℂ)) = 1 := by simp
  rw [h3] at h2
  have h4 := h2.const_mul (oscI b z η v)
  rwa [mul_one] at h4

lemma norm_dualI_le (B : X → ℂ) {z : ι → ℂ} (hz : ∀ i, 0 ≤ (z i).re) (η : ι → ℝ) (ξ : X) :
    ‖dualI k B z η ξ‖ ≤ ‖B ξ‖ := by
  rw [dualI, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_dual_le hz fun i => η i + k ξ i)

lemma aesm_dualI {B : X → ℂ} (hB : Integrable B m) (hk : ∀ i, Measurable fun x => k x i) (z : ι → ℂ) (η : ι → ℝ) :
    AEStronglyMeasurable (dualI k B z η) m := by
  refine hB.aestronglyMeasurable.mul ?_
  have h1 : Measurable fun ξ : X => ∑ i, ((η i + k ξ i : ℝ) : ℂ) ^ 2 / (2 * z i) :=
    Finset.measurable_sum _ fun i _ => ((Complex.measurable_ofReal.comp (measurable_const.add (hk i))).pow_const 2).div_const _
  exact h1.neg.cexp.aestronglyMeasurable

lemma tendsto_dualI (B : X → ℂ) {z : ι → ℂ} (hz0 : ∀ i, z i ≠ 0) (η : ι → ℝ) (ξ : X) :
    Tendsto (fun δ : ℝ => dualI k B (fun i => z i + δ) η ξ) (𝓝[>] 0) (𝓝 (dualI k B z η ξ)) := by
  have h0 : ∀ i, ContinuousAt (fun δ : ℝ => ((η i + k ξ i : ℝ) : ℂ) ^ 2 / (2 * (z i + δ))) 0 := fun i => by
    have h1 : (fun δ : ℝ => ((η i + k ξ i : ℝ) : ℂ) ^ 2 / (2 * (z i + δ))) =
        fun δ : ℝ => ((η i + k ξ i : ℝ) : ℂ) ^ 2 / 2 / (z i + δ) := by
      funext δ; rw [div_div]
    rw [h1]; exact continuousAt_quot _ (hz0 i)
  have h1 : Tendsto (fun δ : ℝ => ∑ i, ((η i + k ξ i : ℝ) : ℂ) ^ 2 / (2 * (z i + δ))) (𝓝[>] 0)
      (𝓝 (∑ i, ((η i + k ξ i : ℝ) : ℂ) ^ 2 / (2 * (z i + ((0 : ℝ) : ℂ))))) :=
    tendsto_finsetSum _ fun i _ => (h0 i).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : ∑ i, ((η i + k ξ i : ℝ) : ℂ) ^ 2 / (2 * (z i + ((0 : ℝ) : ℂ))) =
      ∑ i, ((η i + k ξ i : ℝ) : ℂ) ^ 2 / (2 * z i) :=
    Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_zero, add_zero]
  rw [h2] at h1
  have h3 := ((Complex.continuous_exp.tendsto _).comp h1.neg).const_mul (B ξ)
  exact h3

/-- **The oscillatory integral of a Fourier integral.** For `Re z_i ≥ 0`, `z_i ≠ 0`, the integral of `b` against
`exp (-∑ z_i v_i² / 2 + i η·v)` is `∏ (2π/z_i)^(1/2)` times the integral of `B` against the dual Gaussian function. -/
theorem fresnel {b : (ι → ℝ) → ℂ} {B : X → ℂ} (h : IsFourier m k b B) {z : ι → ℂ} (hz : ∀ i, 0 ≤ (z i).re) (hz0 : ∀ i, z i ≠ 0)
    (η : ι → ℝ) : ∫ v, oscI b z η v = roots z * ∫ ξ, dualI k B z η ξ ∂m := by
  have hre : ∀ δ : ℝ, 0 < δ → ∀ i, 0 < (z i + (δ : ℂ)).re := fun δ hδ i => by
    rw [Complex.add_re, Complex.ofReal_re]; linarith [hz i]
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hL : Tendsto (fun δ : ℝ => ∫ v, oscI b (fun i => z i + δ) η v) (𝓝[>] 0) (𝓝 (∫ v, oscI b z η v)) :=
    tendsto_integral_filter_of_dominated_convergence (fun v => ‖b v‖)
      (Eventually.of_forall fun δ => (continuous_oscI h.cont _ η).aestronglyMeasurable)
      (hev.mono fun δ hδ => Eventually.of_forall fun v => norm_oscI_le b (fun i => (hre δ hδ i).le) η v)
      h.intb.norm (Eventually.of_forall fun v => tendsto_oscI b z η v)
  have hR : Tendsto (fun δ : ℝ => ∫ ξ, dualI k B (fun i => z i + δ) η ξ ∂m) (𝓝[>] 0) (𝓝 (∫ ξ, dualI k B z η ξ ∂m)) :=
    tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖B ξ‖)
      (Eventually.of_forall fun δ => aesm_dualI h.int h.meas _ η)
      (hev.mono fun δ hδ => Eventually.of_forall fun ξ => norm_dualI_le B (fun i => (hre δ hδ i).le) η ξ)
      h.int.norm (Eventually.of_forall fun ξ => tendsto_dualI B hz0 η ξ)
  refine tendsto_nhds_unique hL (((tendsto_roots hz hz0).mul hR).congr' ?_)
  filter_upwards [hev] with δ hδ
  exact (fresnel_pos h (hre δ hδ) η).symm

/-- **The bound for all plane waves.** -/
theorem fresnel_le {b : (ι → ℝ) → ℂ} {B : X → ℂ} (h : IsFourier m k b B) {z : ι → ℂ} (hz : ∀ i, 0 ≤ (z i).re) (hz0 : ∀ i, z i ≠ 0)
    (η : ι → ℝ) : ‖∫ v, oscI b z η v‖ ≤ ‖roots z‖ * ∫ ξ, ‖B ξ‖ ∂m := by
  rw [fresnel h hz hz0, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le h.int.norm (Eventually.of_forall fun ξ =>
    norm_dualI_le B hz η ξ)) (norm_nonneg _)

/-- `|e^(-u) - 1| ≤ 2 |u|` if `|e^(-u)| ≤ 1`. -/
lemma norm_exp_neg_sub_one_le {u : ℂ} (h : ‖Complex.exp (-u)‖ ≤ 1) : ‖Complex.exp (-u) - 1‖ ≤ 2 * ‖u‖ := by
  rcases le_or_gt ‖u‖ 1 with h9 | h9
  · have := Complex.norm_exp_sub_one_le (x := -u) (by rwa [norm_neg]); rwa [norm_neg] at this
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one]; linarith

/-- **The leading term.** It differs from the integral by a relative error of the order `1 / min |z_i|`. -/
theorem fresnel_value {b : (ι → ℝ) → ℂ} {B : X → ℂ} (h : IsFourier m k b B) (h2 : Integrable (fun ξ => ‖B ξ‖ * ∑ i, k ξ i ^ 2) m)
    {z : ι → ℂ} (hz : ∀ i, 0 ≤ (z i).re) {N : ℝ} (hN : 0 < N) (hzN : ∀ i, N ≤ ‖z i‖) :
    ‖(∫ v, oscI b z (fun _ => 0) v) - roots z * b 0‖ ≤ ‖roots z‖ * ((∫ ξ, ‖B ξ‖ * ∑ i, k ξ i ^ 2 ∂m) / N) := by
  have hz0 : ∀ i, z i ≠ 0 := fun i => norm_pos_iff.1 (hN.trans_le (hzN i))
  have h4 : b 0 = ∫ ξ, B ξ ∂m := by
    rw [h.rep]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp
  have i1 : Integrable (dualI k B z fun _ => 0) m :=
    h.int.norm.mono' (aesm_dualI h.int h.meas z _) (Eventually.of_forall fun ξ => norm_dualI_le B hz _ ξ)
  rw [fresnel h hz hz0, h4, ← mul_sub, ← integral_sub i1 h.int, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← integral_div]
  refine norm_integral_le_of_norm_le (h2.div_const N) (Eventually.of_forall fun ξ => ?_)
  set u : ℂ := ∑ i, ((k ξ i : ℝ) : ℂ) ^ 2 / (2 * z i) with hu
  have h5 : dualI k B z (fun _ => 0) ξ - B ξ = B ξ * (Complex.exp (-u) - 1) := by
    rw [dualI, hu]; simp only [zero_add]; ring
  rw [h5, norm_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h6 : ‖u‖ ≤ (∑ i, k ξ i ^ 2) / (2 * N) := by
    rw [hu, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, Complex.norm_ofNat]
    have := hzN i
    gcongr
  refine (norm_exp_neg_sub_one_le (norm_dual_le hz (k ξ))).trans
    ((mul_le_mul_of_nonneg_left h6 zero_le_two).trans (le_of_eq ?_))
  field_simp

end Fresnel

end

section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff FourierTransform InnerProductSpace

/-! ## 2. Functions with bounded derivatives, and their Fourier transforms -/

section Derivatives

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives of `f` up to the order `N` are bounded by `D` in the ball of radius `R`. -/
structure BdDer (N : ℕ) (R D : ℝ) (f : V → F) : Prop where
  smooth : ContDiff ℝ N f
  bd : ∀ j ≤ N, ∀ v, ‖v‖ ≤ R → ‖iteratedFDeriv ℝ j f v‖ ≤ D

variable {N : ℕ} {R D D₁ D₂ : ℝ}

lemma BdDer.mono {f : V → F} (h : BdDer N R D₁ f) (hD : D₁ ≤ D₂) : BdDer N R D₂ f :=
  ⟨h.smooth, fun j hj v hv => (h.bd j hj v hv).trans hD⟩

lemma BdDer.mul {f g : V → ℂ} (hf : BdDer N R D₁ f) (hg : BdDer N R D₂ g) (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂) :
    BdDer N R (2 ^ N * (D₁ * D₂)) fun v => f v * g v := by
  refine ⟨hf.smooth.mul hg.smooth, fun j hj v hv => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth v (by exact_mod_cast hj)).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (D₁ * D₂) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (hf.bd i (hi'.trans hj) v hv) (hg.bd (j - i) ((Nat.sub_le _ _).trans hj) v hv)
          (norm_nonneg _) h1
    _ = 2 ^ j * (D₁ * D₂) := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)

lemma BdDer.add {f g : V → F} (hf : BdDer N R D₁ f) (hg : BdDer N R D₂ g) : BdDer N R (D₁ + D₂) fun v => f v + g v := by
  refine ⟨hf.smooth.add hg.smooth, fun j hj v hv => ?_⟩
  have hj' : ((j : ℕ) : ℕ∞ω) ≤ (N : ℕ∞ω) := by exact_mod_cast hj
  have h1 : iteratedFDeriv ℝ j (fun v => f v + g v) v = iteratedFDeriv ℝ j f v + iteratedFDeriv ℝ j g v :=
    iteratedFDeriv_add_apply (hf.smooth.of_le hj').contDiffAt (hg.smooth.of_le hj').contDiffAt
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add (hf.bd j hj v hv) (hg.bd j hj v hv))

lemma BdDer.const_smul {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    {f : V → F} (hf : BdDer N R D f) (c : 𝕜) : BdDer N R (‖c‖ * D) fun v => c • f v := by
  refine ⟨hf.smooth.const_smul c, fun j hj v hv => ?_⟩
  have hj' : ((j : ℕ) : ℕ∞ω) ≤ (N : ℕ∞ω) := by exact_mod_cast hj
  have h1 : iteratedFDeriv ℝ j (fun v => c • f v) v = c • iteratedFDeriv ℝ j f v :=
    iteratedFDeriv_const_smul_apply' (hf.smooth.of_le hj').contDiffAt
  rw [h1, norm_smul]
  exact mul_le_mul_of_nonneg_left (hf.bd j hj v hv) (norm_nonneg _)

/-- The derivatives of `f (s v)`. -/
lemma norm_iteratedFDeriv_scale {f : V → F} {j : ℕ} (hf : ContDiff ℝ j f) {s : ℝ} (h0 : 0 ≤ s) (v : V) :
    ‖iteratedFDeriv ℝ j (fun v => f (s • v)) v‖ = s ^ j * ‖iteratedFDeriv ℝ j f (s • v)‖ := by
  rw [iteratedFDeriv_comp_const_smul s hf]
  show ‖s ^ j • iteratedFDeriv ℝ j f (s • v)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 j)]

lemma BdDer.scale {f : V → F} (hf : BdDer N R D f) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    BdDer N R D fun v => f (s • v) := by
  refine ⟨hf.smooth.comp (contDiff_const_smul s), fun j hj v hv => ?_⟩
  have hj' : ((j : ℕ) : ℕ∞ω) ≤ (N : ℕ∞ω) := by exact_mod_cast hj
  rw [norm_iteratedFDeriv_scale (hf.smooth.of_le hj') h0]
  have h2 : ‖s • v‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans hv
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1)).trans (hf.bd j hj _ h2)

/-- A finite number of continuous functions on a compact set has a common bound. -/
lemma exists_common_bound {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) (N : ℕ) {G : ℕ → Type}
    [∀ j, NormedAddCommGroup (G j)] (g : ∀ j, X → G j) (hg : ∀ j ≤ N, ContinuousOn (g j) K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j ≤ N, ∀ x ∈ K, ‖g j x‖ ≤ D := by
  induction N with
  | zero =>
    obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (hg 0 le_rfl)
    refine ⟨max D 0, le_max_right _ _, fun j hj x hx => ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    exact (hD x hx).trans (le_max_left _ _)
  | succ N ih =>
    obtain ⟨D, hD0, hD⟩ := ih fun j hj => hg j (hj.trans (Nat.le_succ N))
    obtain ⟨D', hD'⟩ := hK.exists_bound_of_continuousOn (hg (N + 1) le_rfl)
    refine ⟨max D D', hD0.trans (le_max_left _ _), fun j hj x hx => ?_⟩
    rcases Nat.lt_or_ge j (N + 1) with h | h
    · exact (hD j (Nat.lt_succ_iff.1 h) x hx).trans (le_max_left _ _)
    · obtain rfl : j = N + 1 := le_antisymm hj h
      exact (hD' x hx).trans (le_max_right _ _)

/-- Every smooth function has bounded derivatives. -/
lemma exists_bdDer [FiniteDimensional ℝ V] {f : V → F} (N : ℕ) (R : ℝ) (hf : ContDiff ℝ N f) : ∃ D : ℝ, 0 ≤ D ∧ BdDer N R D f := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨D, hD, h⟩ := exists_common_bound (isCompact_closedBall (0 : V) R) N (fun j => iteratedFDeriv ℝ j f)
    fun j hj => (hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn
  exact ⟨D, hD, hf, fun j hj v hv => h j hj v (mem_closedBall_zero_iff.2 hv)⟩

/-- **The exponential function** of a function with bounded derivatives. -/
lemma BdDer.cexp (N : ℕ) (R D₁ : ℝ) : ∃ D₂ : ℝ, 0 ≤ D₂ ∧ ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : V → ℂ}, BdDer N R D₁ u → BdDer N R D₂ fun v => Complex.exp (u v) := by
  have hexp : ContDiff ℝ N Complex.exp := (Complex.contDiff_exp (𝕜 := ℂ) (n := N)).restrict_scalars ℝ
  obtain ⟨C, hC0, hC⟩ := exists_common_bound (isCompact_closedBall (0 : ℂ) D₁) N (fun j => iteratedFDeriv ℝ j Complex.exp)
    fun j hj => (hexp.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn
  set D := max 1 D₁ with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨N.factorial * C * D ^ N, by positivity, fun {V} _ _ {u} hu => ⟨hexp.comp hu.smooth, fun j hj v hv => ?_⟩⟩
  have h0 : ‖u v‖ ≤ D₁ := by
    have := hu.bd 0 (Nat.zero_le _) v hv; rwa [norm_iteratedFDeriv_zero] at this
  have h1 := norm_iteratedFDeriv_comp_le hexp hu.smooth (n := j) (by exact_mod_cast hj) v (C := C) (D := D)
    (fun i hi => hC i (hi.trans hj) _ (mem_closedBall_zero_iff.2 h0)) (fun i hi1 hi => by
      refine (hu.bd i (hi.trans hj) v hv).trans ((le_max_right 1 D₁).trans ?_)
      exact le_self_pow₀ hD1 (by omega))
  refine h1.trans ?_
  have h2 : (j.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hj
  have h3 : D ^ j ≤ D ^ N := pow_le_pow_right₀ hD1 hj
  gcongr

/-- **Functions that vanish to third order.** If the derivatives up to the order two vanish at the origin, then those of
`f (s v)` are of the order `s³`. -/
lemma cubic_scale [FiniteDimensional ℝ V] {f : V → F} (N : ℕ) (R : ℝ) (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ j ≤ 2, iteratedFDeriv ℝ j f 0 = 0) : ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      BdDer N R (D * s ^ 3) fun v => f (s • v) := by
  have hfn : ∀ n : ℕ, ContDiff ℝ n f := fun n => contDiff_infty.1 hf n
  obtain ⟨D, hD0, hD⟩ := exists_bdDer (N + 3) R (hfn (N + 3))
  -- the derivatives of lower order
  have hdiff : ∀ j, Differentiable ℝ (iteratedFDeriv ℝ j f) := fun j =>
    (hfn (j + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
  have step : ∀ j k : ℕ, j ≤ 2 → (∀ v, ‖v‖ ≤ R → ‖iteratedFDeriv ℝ (j + 1) f v‖ ≤ D * ‖v‖ ^ k) →
      ∀ v, ‖v‖ ≤ R → ‖iteratedFDeriv ℝ j f v‖ ≤ D * ‖v‖ ^ (k + 1) := by
    intro j k hj h v hv
    have h1 := (convex_closedBall (0 : V) ‖v‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ j f)
      (C := D * ‖v‖ ^ k) (fun x _ => hdiff j x) (fun x hx => by
        have hx' : ‖x‖ ≤ ‖v‖ := mem_closedBall_zero_iff.1 hx
        rw [norm_fderiv_iteratedFDeriv]
        exact (h x (hx'.trans hv)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' k) hD0))
      (mem_closedBall_self (norm_nonneg v)) (mem_closedBall_zero_iff.2 le_rfl)
    rw [h0 j hj, sub_zero, sub_zero] at h1
    calc _ ≤ D * ‖v‖ ^ k * ‖v‖ := h1
      _ = _ := by ring
  have h3 : ∀ v, ‖v‖ ≤ R → ‖iteratedFDeriv ℝ 3 f v‖ ≤ D * ‖v‖ ^ 0 := fun v hv => by
    rw [pow_zero, mul_one]; exact hD.bd 3 (by omega) v hv
  have h2 := step 2 0 le_rfl h3
  have h1 := step 1 1 (by norm_num) h2
  have h00 := step 0 2 (by norm_num) h1
  have hR1 : (1 : ℝ) ≤ max 1 R := le_max_left _ _
  refine ⟨D * max 1 R ^ 3, by positivity, fun s hs0 hs1 => ⟨(hfn N).comp (contDiff_const_smul s), fun j hj v hv => ?_⟩⟩
  rw [norm_iteratedFDeriv_scale (hfn j) hs0]
  have hsv : ‖s • v‖ = s * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
  have hsR : ‖s • v‖ ≤ R := by rw [hsv]; exact (mul_le_of_le_one_left (norm_nonneg v) hs1).trans hv
  have hvR : ‖v‖ ≤ max 1 R := hv.trans (le_max_right _ _)
  have key : ∀ i k : ℕ, i + k = 3 → ‖iteratedFDeriv ℝ i f (s • v)‖ ≤ D * ‖s • v‖ ^ k →
      s ^ i * ‖iteratedFDeriv ℝ i f (s • v)‖ ≤ D * max 1 R ^ 3 * s ^ 3 := by
    intro i k hik h
    calc _ ≤ s ^ i * (D * (s * ‖v‖) ^ k) := by rw [← hsv]; exact mul_le_mul_of_nonneg_left h (pow_nonneg hs0 i)
      _ = D * ‖v‖ ^ k * s ^ (i + k) := by rw [mul_pow, pow_add]; ring
      _ ≤ D * max 1 R ^ 3 * s ^ 3 := by
          rw [hik]
          have h4 : ‖v‖ ^ k ≤ max 1 R ^ 3 := (pow_le_pow_left₀ (norm_nonneg _) hvR k).trans
            (pow_le_pow_right₀ hR1 (by omega))
          gcongr
  match j, hj with
  | 0, _ => exact key 0 3 rfl (h00 _ hsR)
  | 1, _ => exact key 1 2 rfl (h1 _ hsR)
  | 2, _ => exact key 2 1 rfl (h2 _ hsR)
  | (i + 3), hj =>
    have h4 := hD.bd (i + 3) (by omega) (s • v) hsR
    have h5 : s ^ (i + 3) ≤ s ^ 3 := pow_le_pow_of_le_one hs0 hs1 (by omega)
    calc _ ≤ s ^ 3 * D := mul_le_mul h5 h4 (norm_nonneg _) (pow_nonneg hs0 3)
      _ = D * 1 * s ^ 3 := by ring
      _ ≤ D * max 1 R ^ 3 * s ^ 3 := by gcongr; exact one_le_pow₀ hR1

/-- A polynomial of degree two that is `o(x²)` vanishes. -/
lemma quad_zero {c₀ c₁ c₂ : ℝ} (h : (fun x : ℝ => c₀ + c₁ * x + c₂ * x ^ 2) =o[𝓝 0] fun x : ℝ => x ^ 2) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h0 : c₀ = 0 := by
    have h1 := (h.def one_pos).self_of_nhds
    simpa using h1
  have key : ∀ δ > 0, |c₁| ≤ δ ∧ |c₂| ≤ δ := by
    intro δ hδ
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 (h.def hδ)
    set x := min (r / 2) 1 with hx
    have hx0 : 0 < x := lt_min (by positivity) one_pos
    have hx1 : x ≤ 1 := min_le_right _ _
    have hxr : x < r := (min_le_left _ _).trans_lt (by linarith)
    have a1 := h1 (y := x) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx0]; exact hxr)
    have a2 := h1 (y := -x) (by rw [dist_zero_right, norm_neg, Real.norm_eq_abs, abs_of_pos hx0]; exact hxr)
    rw [h0, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)] at a1
    rw [h0, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (-x))] at a2
    obtain ⟨b1, b2⟩ := abs_le.1 a1
    obtain ⟨b3, b4⟩ := abs_le.1 a2
    have hxx : 0 < x ^ 2 := by positivity
    constructor
    · have d1 : c₁ * x ≤ δ * x * x := by nlinarith
      have d2 : -(δ * x * x) ≤ c₁ * x := by nlinarith
      have d3 : c₁ ≤ δ * x := le_of_mul_le_mul_right d1 hx0
      have d4 : -(δ * x) ≤ c₁ := le_of_mul_le_mul_right (by linarith) hx0
      have d5 : δ * x ≤ δ := mul_le_of_le_one_right hδ.le hx1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · refine abs_le.2 ⟨le_of_mul_le_mul_right (a := x ^ 2) ?_ hxx, le_of_mul_le_mul_right (a := x ^ 2) ?_ hxx⟩ <;> nlinarith
  have h1 : |c₁| ≤ 0 := le_of_forall_pos_le_add fun δ hδ => by rw [zero_add]; exact (key δ hδ).1
  have h2 : |c₂| ≤ 0 := le_of_forall_pos_le_add fun δ hδ => by rw [zero_add]; exact (key δ hδ).2
  exact ⟨h0, abs_nonpos_iff.1 h1, abs_nonpos_iff.1 h2⟩

/-- **The derivatives up to the order two vanish** if the function is `o(t²)` along every line through the origin. -/
lemma vanish_of_lines {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ v, (fun t : ℝ => f (t • v)) =o[𝓝 0] fun t : ℝ => t ^ 2) :
    ∀ j ≤ 2, iteratedFDeriv ℝ j f 0 = 0 := by
  have hf2 : ContDiff ℝ 2 f := by exact_mod_cast contDiff_infty.1 hf 2
  -- the derivatives along a line
  have line : ∀ (v : V) (j : ℕ), j ≤ 2 → iteratedDeriv j (fun t : ℝ => f (t • v)) 0 = iteratedFDeriv ℝ j f 0 fun _ => v := by
    intro v j hj
    have h1 := (ContinuousLinearMap.toSpanSingleton ℝ v).iteratedFDeriv_comp_right hf2 (0 : ℝ) (i := j)
      (by exact_mod_cast hj)
    have h2 : (f ∘ (ContinuousLinearMap.toSpanSingleton ℝ v)) = fun t : ℝ => f (t • v) := by
      funext t; simp [ContinuousLinearMap.toSpanSingleton_apply]
    rw [h2] at h1
    rw [iteratedDeriv_eq_iteratedFDeriv, h1]
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.toSpanSingleton_apply]
  -- they vanish
  have van : ∀ v : V, iteratedDeriv 0 (fun t : ℝ => f (t • v)) 0 = 0 ∧ iteratedDeriv 1 (fun t : ℝ => f (t • v)) 0 = 0 ∧
      iteratedDeriv 2 (fun t : ℝ => f (t • v)) 0 = 0 := by
    intro v
    set φ : ℝ → ℝ := fun t => f (t • v) with hφ
    have hφ2 : ContDiff ℝ 2 φ := hf2.comp (contDiff_id.smul contDiff_const)
    have h1 := taylor_isLittleO_univ (x₀ := 0) (n := 2) hφ2
    have h2 : (fun x => taylorWithinEval φ 2 univ 0 x) =o[𝓝 0] fun x : ℝ => x ^ 2 := by
      have h3 := (h v).sub (by simpa using h1)
      simpa [hφ] using h3
    have h3 : ∀ x, taylorWithinEval φ 2 univ 0 x = iteratedDeriv 0 φ 0 + iteratedDeriv 1 φ 0 * x +
        iteratedDeriv 2 φ 0 / 2 * x ^ 2 := by
      intro x
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
      simp only [iteratedDerivWithin_univ, sub_zero, smul_eq_mul, iteratedDeriv_zero]
      norm_num
      ring
    simp only [h3] at h2
    obtain ⟨c0, c1, c2⟩ := quad_zero h2
    exact ⟨c0, c1, by linarith⟩
  intro j hj
  match j, hj with
  | 0, _ =>
    ext m
    have h1 := line 0 0 (by norm_num)
    rw [(van 0).1] at h1
    have h2 : m = fun _ => 0 := Subsingleton.elim _ _
    rw [h2, ← h1]; rfl
  | 1, _ =>
    ext m
    have h1 := line (m 0) 1 (by norm_num)
    rw [(van (m 0)).2.1] at h1
    have h2 : m = fun _ => m 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [h2, ← h1]; rfl
  | 2, _ =>
    ext m
    have hd : ∀ v, fderiv ℝ (fderiv ℝ f) 0 v v = 0 := fun v => by
      have h1 := line v 2 le_rfl
      rw [(van v).2.2, iteratedFDeriv_two_apply] at h1
      exact h1.symm
    have hsymm : IsSymmSndFDerivAt ℝ f 0 := hf2.contDiffAt.isSymmSndFDerivAt (by simp)
    have h1 := hd (m 0 + m 1)
    simp only [map_add, add_apply] at h1
    have h2 := hsymm.eq (m 0) (m 1)
    rw [hd, hd] at h1
    rw [iteratedFDeriv_two_apply]
    show fderiv ℝ (fderiv ℝ f) 0 (m 0) (m 1) = 0
    linarith

end Derivatives

end

section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal ContDiff FourierTransform InnerProductSpace

section FourierBound

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Fourier transforms of smooth functions with a fixed support.** Let `b` vanish outside the ball of radius `R` and
let its derivatives up to the order `m + 3` be bounded by `D`, where `m` is the dimension. Then `b` is the Fourier
integral of its Fourier transform, and the integral of the modulus of the latter, also with a factor `|ξ|²`, is at most
`C D`. -/
theorem fourier_bound (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 0 < C ∧ ∀ (b : V → ℂ) (D : ℝ), BdDer (finrank ℝ V + 3) R D b →
      (∀ v, R < ‖v‖ → b v = 0) → Integrable b ∧ Integrable (𝓕 b) ∧ Integrable (fun ξ => ‖𝓕 b ξ‖ * ‖ξ‖ ^ 2) ∧
        ∫ ξ, ‖𝓕 b ξ‖ ≤ C * D ∧ ∫ ξ, ‖𝓕 b ξ‖ * ‖ξ‖ ^ 2 ≤ C * D ∧
          ∀ v, b v = ∫ ξ, 𝓕 b ξ * Complex.exp (Complex.I * ((2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ)) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  set m := finrank ℝ V with hm
  set N := m + 3 with hN
  set V₀ := volume.real (closedBall (0 : V) R) with hV₀
  have hV₀0 : 0 ≤ V₀ := measureReal_nonneg
  -- the majorant
  have hj1 : Integrable (fun ξ : V => (1 + ‖ξ‖) ^ (-((m : ℝ) + 3))) := integrable_one_add_norm (by rw [← hm]; linarith)
  have hj2 : Integrable (fun ξ : V => (1 + ‖ξ‖) ^ (-((m : ℝ) + 1))) := integrable_one_add_norm (by rw [← hm]; linarith)
  set J := (∫ ξ : V, (1 + ‖ξ‖) ^ (-((m : ℝ) + 3))) + ∫ ξ : V, (1 + ‖ξ‖) ^ (-((m : ℝ) + 1)) with hJ
  have hpos : ∀ (r : ℝ) (ξ : V), 0 ≤ (1 + ‖ξ‖) ^ (-r) := fun r ξ => Real.rpow_nonneg (by positivity) _
  have hJ1 : ∫ ξ : V, (1 + ‖ξ‖) ^ (-((m : ℝ) + 3)) ≤ J := le_add_of_nonneg_right (integral_nonneg fun ξ => hpos _ ξ)
  have hJ2 : ∫ ξ : V, (1 + ‖ξ‖) ^ (-((m : ℝ) + 1)) ≤ J := le_add_of_nonneg_left (integral_nonneg fun ξ => hpos _ ξ)
  have hJ0 : 0 ≤ J := (integral_nonneg fun ξ => hpos _ ξ).trans hJ1
  set C₁ := (2 : ℝ) ^ N * (1 + 2 ^ N * (N + 1)) * V₀ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨C₁ * J + 1, by positivity, fun b D hb hsupp => ?_⟩
  have hD : 0 ≤ D := (norm_nonneg _).trans (hb.bd 0 (Nat.zero_le _) 0 (by rwa [norm_zero]))
  -- all derivatives
  have htsupp : tsupport b ⊆ closedBall (0 : V) R := by
    refine closure_minimal (fun v hv => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hv (hsupp v (not_le.1 h))
  have hcs : HasCompactSupport b := (isCompact_closedBall (0 : V) R).of_isClosed_subset (isClosed_tsupport b) htsupp
  have hcont : ∀ j ≤ N, Continuous (iteratedFDeriv ℝ j b) := fun j hj =>
    hb.smooth.continuous_iteratedFDeriv (by exact_mod_cast hj)
  have hzero : ∀ j v, v ∉ closedBall (0 : V) R → iteratedFDeriv ℝ j b v = 0 := fun j v hv => by
    by_contra h
    exact hv (htsupp (support_iteratedFDeriv_subset j (Function.mem_support.2 h)))
  have hbint : Integrable b := hb.smooth.continuous.integrable_of_hasCompactSupport hcs
  have hint : ∀ k j : ℕ, j ≤ N → Integrable (fun v => ‖v‖ ^ k * ‖iteratedFDeriv ℝ j b v‖) := fun k j hj => by
    refine ((continuous_norm.pow k).mul (hcont j hj).norm).integrable_of_hasCompactSupport ?_
    exact (hcs.iteratedFDeriv j).norm.mul_left
  have hintle : ∀ j ≤ N, ∫ v, ‖v‖ ^ 0 * ‖iteratedFDeriv ℝ j b v‖ ≤ V₀ * D := fun j hj => by
    have h1 : ∀ v, ‖v‖ ^ 0 * ‖iteratedFDeriv ℝ j b v‖ ≤ (closedBall (0 : V) R).indicator (fun _ => D) v := fun v => by
      rw [pow_zero, one_mul]
      by_cases hv : v ∈ closedBall (0 : V) R
      · rw [indicator_of_mem hv]; exact hb.bd j hj v (mem_closedBall_zero_iff.1 hv)
      · rw [indicator_of_notMem hv, hzero j v hv, norm_zero]
    refine (integral_mono (hint 0 j hj) ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)) h1).trans (le_of_eq ?_)
    rw [integral_indicator measurableSet_closedBall, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  have hVD : 0 ≤ V₀ * D := (integral_nonneg fun v => by positivity).trans (hintle 0 (Nat.zero_le _))
  -- the decay
  have hdec : ∀ n ≤ N, ∀ ξ : V, ‖ξ‖ ^ n * ‖𝓕 b ξ‖ ≤ 2 ^ N * (N + 1) * (V₀ * D) := by
    intro n hn ξ
    have h1 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := (N : ℕ∞)) (f := b) (by exact_mod_cast hb.smooth)
      (fun k n hk hn => hint k n (by exact_mod_cast hn)) (k := 0) (n := n) le_rfl (by exact_mod_cast hn) ξ
    rw [norm_iteratedFDeriv_zero] at h1
    refine h1.trans ?_
    have h2 : ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1), ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 b v‖ ≤
        (N + 1) * (V₀ * D) := by
      refine (Finset.sum_le_sum (g := fun _ => V₀ * D) fun p hp => ?_).trans ?_
      · obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
        have e1 : p.1 = 0 := by have := Finset.mem_range.1 hp1; omega
        rw [e1]; exact hintle p.2 ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hp2)).trans hn)
      · rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hVD
        push_cast
        have : (n : ℝ) ≤ N := by exact_mod_cast hn
        linarith
    calc _ ≤ 1 * 2 ^ N * ((N + 1) * (V₀ * D)) := by
          refine mul_le_mul ?_ h2 (Finset.sum_nonneg fun p _ => integral_nonneg fun v => by positivity) (by positivity)
          rw [pow_zero]
          refine mul_le_mul_of_nonneg_left ?_ zero_le_one
          have e1 : (2 * ((0 : ℕ) : ℝ) + 2) = 2 := by norm_num
          rw [e1]; exact pow_le_pow_right₀ (by norm_num) hn
      _ = _ := by ring
  have hdec0 : ∀ ξ : V, ‖𝓕 b ξ‖ ≤ V₀ * D := fun ξ => by
    refine (Real.norm_fourier_le_integral_norm b ξ).trans (le_trans (le_of_eq ?_) (hintle 0 (Nat.zero_le _)))
    exact integral_congr_ae (Eventually.of_forall fun v => by simp [norm_iteratedFDeriv_zero])
  have hmaj : ∀ ξ : V, ‖𝓕 b ξ‖ ≤ C₁ * D * (1 + ‖ξ‖) ^ (-((m : ℝ) + 3)) := by
    intro ξ
    have h1 : 0 < 1 + ‖ξ‖ := by positivity
    have h2 : (1 + ‖ξ‖) ^ (-((m : ℝ) + 3)) = ((1 + ‖ξ‖) ^ N)⁻¹ := by
      rw [Real.rpow_neg h1.le, hN]; congr 1
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [h2, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h3 : (1 + ‖ξ‖) ^ N ≤ 2 ^ N * (1 + ‖ξ‖ ^ N) := by
      have h4 := add_pow_le (zero_le_one (α := ℝ)) (norm_nonneg ξ) N
      rw [one_pow] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity))
    calc ‖𝓕 b ξ‖ * (1 + ‖ξ‖) ^ N ≤ ‖𝓕 b ξ‖ * (2 ^ N * (1 + ‖ξ‖ ^ N)) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = 2 ^ N * (‖𝓕 b ξ‖ + ‖ξ‖ ^ N * ‖𝓕 b ξ‖) := by ring
      _ ≤ 2 ^ N * (V₀ * D + 2 ^ N * (N + 1) * (V₀ * D)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (hdec0 ξ) (hdec N le_rfl ξ)) (by positivity)
      _ = C₁ * D := by rw [hC₁]; ring
  have hCD : 0 ≤ C₁ * D := by
    have : C₁ * D = 2 ^ N * (1 + 2 ^ N * (N + 1)) * (V₀ * D) := by rw [hC₁]; ring
    rw [this]; positivity
  have hmaj2 : ∀ ξ : V, ‖𝓕 b ξ‖ * ‖ξ‖ ^ 2 ≤ C₁ * D * (1 + ‖ξ‖) ^ (-((m : ℝ) + 1)) := by
    intro ξ
    have h1 : 0 < 1 + ‖ξ‖ := by positivity
    have h2 : (1 + ‖ξ‖) ^ (-((m : ℝ) + 1)) = (1 + ‖ξ‖) ^ (-((m : ℝ) + 3)) * (1 + ‖ξ‖) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add h1]; congr 1; push_cast; ring
    have h3 : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    rw [h2, ← mul_assoc]
    exact mul_le_mul (hmaj ξ) h3 (by positivity) (mul_nonneg hCD (hpos _ ξ))
  have hFc : Continuous (𝓕 b) := (Real.contDiff_fourier (N := 0) (f := b) fun n hn => by
    have h1 := hint n 0 (Nat.zero_le _)
    simpa [norm_iteratedFDeriv_zero] using h1).continuous
  have i1 : Integrable (𝓕 b) := (hj1.const_mul (C₁ * D)).mono' hFc.aestronglyMeasurable (Eventually.of_forall hmaj)
  have i2 : Integrable (fun ξ => ‖𝓕 b ξ‖ * ‖ξ‖ ^ 2) := by
    refine (hj2.const_mul (C₁ * D)).mono' (hFc.norm.mul (continuous_norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hmaj2 ξ
  have hDJ : C₁ * D * J ≤ (C₁ * J + 1) * D := by linarith
  refine ⟨hbint, i1, i2, ?_, ?_, fun v => ?_⟩
  · refine (integral_mono i1.norm (hj1.const_mul _) hmaj).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hJ1 hCD).trans hDJ
  · refine (integral_mono i2 (hj2.const_mul _) hmaj2).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hJ2 hCD).trans hDJ
  · have h1 := congrFun (hb.smooth.continuous.fourierInv_fourier_eq hbint i1) v
    rw [← h1, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    show Complex.exp (((2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 b ξ =
      𝓕 b ξ * Complex.exp (Complex.I * ((2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ))
    rw [smul_eq_mul, mul_comm Complex.I, mul_comm]

end FourierBound

/-! ## 3. Weights with a saddle point in several parameters -/

section Shape

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type} [Fintype ι]

/-- The quadratic form with the eigenvalues `μ` in the orthonormal basis `b`. -/
noncomputable def qf (b : OrthonormalBasis ι ℝ V) (μ : ι → ℝ) (v : V) : ℝ := ∑ j, μ j * ⟪b j, v⟫_ℝ ^ 2

/-- **The data of a droplet of fluctuating shape.** The energy `e`, in units of its value at the critical shape
`γ = 0`, has a nondegenerate saddle point there, where the second derivatives have the eigenvalues `μ`. The functions
`a` and `χ` are smooth and equal to one at the origin, and `χ` vanishes outside the ball of radius `R`. -/
structure Shape (b : OrthonormalBasis ι ℝ V) (μ : ι → ℝ) (e : V → ℝ) (a χ : V → ℂ) (R : ℝ) : Prop where
  R0 : 0 ≤ R
  μ0 : ∀ j, μ j ≠ 0
  e_smooth : ContDiff ℝ ∞ e
  e_saddle : ∀ v, (fun t : ℝ => e (t • v) - 1 - t ^ 2 / 2 * qf b μ v) =o[𝓝 0] fun t : ℝ => t ^ 2
  a_smooth : ContDiff ℝ ∞ a
  a_one : a 0 = 1
  χ_smooth : ContDiff ℝ ∞ χ
  χ_one : χ 0 = 1
  χ_supp : ∀ v, R < ‖v‖ → χ v = 0

/-- **The weights** `A w^β e^(-w e(γ)) a(γ) χ(γ/ε)` of the shapes. -/
noncomputable def fsh (e : V → ℝ) (a χ : V → ℂ) (A : ℂ) (β : ℝ) (ε : ℝ) (w : ℂ) (γ : V) : ℂ :=
  A * w ^ (β : ℂ) * Complex.exp (-w * (e γ : ℂ)) * a γ * χ (ε⁻¹ • γ)

/-- **The activity of the critical droplets**, the contribution of the saddle point,
`A w^β e^(-w) ∏ (2π/(μ_j w))^(1/2)` with principal values of the roots. -/
noncomputable def Ysh (μ : ι → ℝ) (A : ℂ) (β : ℝ) (w : ℂ) : ℂ :=
  A * w ^ (β : ℂ) * Complex.exp (-w) * ∏ j, (2 * Real.pi / (μ j * w)) ^ (1 / 2 : ℂ)

/-- The amplitude as a function of the scaled parameters. -/
noncomputable def amp (b : OrthonormalBasis ι ℝ V) (μ : ι → ℝ) (e : V → ℝ) (a χ : V → ℂ) (w : ℂ) (ε : ℝ) (v : V) : ℂ :=
  a (ε • v) * χ v * Complex.exp (-(((w.re * ε ^ 2 / 2 : ℝ) : ℂ)) • ((qf b μ v : ℝ) : ℂ) +
    -w • ((e (ε • v) - 1 - qf b μ (ε • v) / 2 : ℝ) : ℂ))

variable {b : OrthonormalBasis ι ℝ V} {μ : ι → ℝ} {e : V → ℝ} {a χ : V → ℂ} {R : ℝ}

lemma qf_smul (b : OrthonormalBasis ι ℝ V) (μ : ι → ℝ) (s : ℝ) (v : V) : qf b μ (s • v) = s ^ 2 * qf b μ v := by
  rw [qf, qf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right]; ring

lemma contDiff_qf (b : OrthonormalBasis ι ℝ V) (μ : ι → ℝ) : ContDiff ℝ ∞ (qf b μ) := by
  unfold qf
  exact ContDiff.sum fun j _ => contDiff_const.mul ((contDiff_const.inner ℝ contDiff_id).pow 2)

/-- The weight in terms of the amplitude. -/
lemma fsh_eq (b : OrthonormalBasis ι ℝ V) (μ : ι → ℝ) (e : V → ℝ) (a χ : V → ℂ) (A : ℂ) (β : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (w : ℂ) (γ : V) : fsh e a χ A β ε w γ = A * w ^ (β : ℂ) * Complex.exp (-w) *
      (amp b μ e a χ w ε (ε⁻¹ • γ) * Complex.exp (-(Complex.I * (w.im : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2))) := by
  have h1 : ε • ε⁻¹ • γ = γ := by rw [smul_smul, mul_inv_cancel₀ hε, one_smul]
  have h2 : (w : ℂ) = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  have h3 : -w * (e γ : ℂ) = -w + (-(((w.re * ε ^ 2 / 2 : ℝ) : ℂ)) • ((qf b μ (ε⁻¹ • γ) : ℝ) : ℂ) +
      -w • ((e γ - 1 - qf b μ γ / 2 : ℝ) : ℂ)) + -(Complex.I * (w.im : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2) := by
    rw [qf_smul]
    simp only [smul_eq_mul]
    push_cast
    have h4 : (w.re : ℂ) * (ε : ℂ) ^ 2 / 2 * (((ε : ℂ)⁻¹) ^ 2 * (qf b μ γ : ℂ)) = (w.re : ℂ) / 2 * (qf b μ γ : ℂ) := by
      field_simp
    linear_combination h4 - ((qf b μ γ : ℂ) / 2) * h2
  rw [fsh, amp, h1, h3, Complex.exp_add, Complex.exp_add]; ring

/-- The energy of the critical shape. -/
lemma Shape.e_zero (h : Shape b μ e a χ R) : e 0 = 1 := by
  have h1 := ((h.e_saddle 0).def one_pos).self_of_nhds
  simp only [smul_zero] at h1
  have h2 : qf b μ 0 = 0 := by simp [qf]
  rw [h2] at h1
  have h3 : ‖e 0 - 1‖ ≤ 0 := by simpa using h1
  linarith [norm_le_zero_iff.1 h3]

lemma Shape.amp_zero (h : Shape b μ e a χ R) (w : ℂ) (ε : ℝ) : amp b μ e a χ w ε 0 = 1 := by
  have h2 : qf b μ 0 = 0 := by simp [qf]
  rw [amp, smul_zero, h2, h.e_zero, h.a_one, h.χ_one]; simp

lemma Shape.amp_supp (h : Shape b μ e a χ R) (w : ℂ) (ε : ℝ) {v : V} (hv : R < ‖v‖) : amp b μ e a χ w ε v = 0 := by
  rw [amp, h.χ_supp v hv]; simp

/-- **Uniform bounds for the derivatives of the amplitude**, as long as `|Re w| ε²` and `|w| ε³` are bounded. -/
theorem Shape.amp_bd (h : Shape b μ e a χ R) (N : ℕ) (K : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (w : ℂ) (ε : ℝ), 0 ≤ ε →
    ε ≤ 1 → |w.re| * ε ^ 2 ≤ K → ‖w‖ * ε ^ 3 ≤ K → BdDer N R D (amp b μ e a χ w ε) := by
  -- the quadratic form
  have s1 : ContDiff ℝ ∞ fun v => ((qf b μ v : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (contDiff_qf b μ)
  obtain ⟨Dq, hDq0, hDq⟩ := exists_bdDer N R (contDiff_infty.1 s1 N)
  -- the remainder of the energy
  have s2 : ContDiff ℝ ∞ fun γ => e γ - 1 - qf b μ γ / 2 :=
    (h.e_smooth.sub contDiff_const).sub ((contDiff_qf b μ).div_const 2)
  have v2 := vanish_of_lines s2 fun v => by
    refine (h.e_saddle v).congr_left fun t => ?_
    rw [qf_smul]; ring
  have s3 : ContDiff ℝ ∞ fun γ => ((e γ - 1 - qf b μ γ / 2 : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp s2
  obtain ⟨Dr, hDr0, hDr⟩ := cubic_scale N R s3 fun j hj => by
    have h1 := Complex.ofRealCLM.iteratedFDeriv_comp_left (f := fun γ => e γ - 1 - qf b μ γ / 2) (x := (0 : V))
      (contDiff_infty.1 s2 j).contDiffAt (i := j) le_rfl
    have h2 : (Complex.ofRealCLM ∘ fun γ => e γ - 1 - qf b μ γ / 2) = fun γ => ((e γ - 1 - qf b μ γ / 2 : ℝ) : ℂ) := rfl
    rw [h2, v2 j hj] at h1
    rw [h1]; ext m; simp
  obtain ⟨Da, hDa0, hDa⟩ := exists_bdDer N R (contDiff_infty.1 h.a_smooth N)
  obtain ⟨Dχ, hDχ0, hDχ⟩ := exists_bdDer N R (contDiff_infty.1 h.χ_smooth N)
  obtain ⟨D₂, hD₂0, hD₂⟩ := BdDer.cexp N R (K / 2 * Dq + K * Dr)
  refine ⟨2 ^ N * (2 ^ N * (Da * Dχ) * D₂), by positivity, fun w ε h0 h1 hX hw => ?_⟩
  have h2 := (hDq.const_smul (-(((w.re * ε ^ 2 / 2 : ℝ) : ℂ)))).add ((hDr ε h0 h1).const_smul (-w))
  have h3 := h2.mono (D₂ := K / 2 * Dq + K * Dr) (by
    refine add_le_add ?_ ?_
    · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_two]
      exact mul_le_mul_of_nonneg_right (by linarith) hDq0
    · rw [norm_neg]
      calc ‖w‖ * (Dr * ε ^ 3) = ‖w‖ * ε ^ 3 * Dr := by ring
        _ ≤ K * Dr := mul_le_mul_of_nonneg_right hw hDr0)
  exact ((hDa.scale h0 h1).mul hDχ hDa0 hDχ0).mul (hD₂ h3) (by positivity) hD₂0

lemma inner_crd' (b : OrthonormalBasis ι ℝ V) (ξ : V) (v : ι → ℝ) : ⟪ξ, crd b v⟫_ℝ = ∑ j, ⟪b j, ξ⟫_ℝ * v j := by
  rw [← b.sum_inner_mul_inner ξ (crd b v)]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_crd, real_inner_comm]

lemma qf_crd (b : OrthonormalBasis ι ℝ V) (μ : ι → ℝ) (v : ι → ℝ) : qf b μ (crd b v) = ∑ j, μ j * v j ^ 2 := by
  rw [qf]; exact Finset.sum_congr rfl fun j _ => by rw [inner_crd]

lemma integral_crd (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) : ∫ v, g (crd b v) = ∫ γ, g γ :=
  (crd_preserving b).integral_comp (crd_embedding b) g

lemma continuous_scaled (b : OrthonormalBasis ι ℝ V) {g : V → ℂ} (hgc : Continuous g) (s : ℝ) :
    Continuous fun v => g (s • crd b v) := by
  have h1 : Continuous fun v => s • crd b v := (continuous_crd b).const_smul s
  exact hgc.comp h1

lemma integrable_scaled (b : OrthonormalBasis ι ℝ V) {g : V → ℂ} (i1 : Integrable g) {s : ℝ} (hs : s ≠ 0) :
    Integrable fun v => g (s • crd b v) := by
  have h1 : Integrable (fun γ : V => g (s • γ)) := i1.comp_smul hs
  have h2 : Integrable ((fun γ : V => g (s • γ)) ∘ crd b) := (crd_preserving b).integrable_comp_of_integrable h1
  exact h2

lemma measurable_freq (b : OrthonormalBasis ι ℝ V) (c : ℝ) (j : ι) : Measurable fun ξ : V => c * ⟪b j, ξ⟫_ℝ := by
  have h1 : Continuous fun ξ : V => ⟪b j, ξ⟫_ℝ := continuous_const.inner continuous_id
  exact h1.measurable.const_mul c

lemma phase_scaled (b : OrthonormalBasis ι ℝ V) (s : ℝ) (ξ : V) (v : ι → ℝ) :
    2 * Real.pi * ⟪ξ, s • crd b v⟫_ℝ = ∑ j, 2 * Real.pi * s * ⟪b j, ξ⟫_ℝ * v j := by
  rw [real_inner_smul_right, inner_crd', Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The function `g (s γ)` in coordinates as a Fourier integral. -/
lemma isFourier_crd (b : OrthonormalBasis ι ℝ V) {g B : V → ℂ} {s : ℝ} (hs : s ≠ 0) (hgc : Continuous g) (i1 : Integrable g)
    (i2 : Integrable B) (hrep : ∀ v, g v = ∫ ξ, B ξ * Complex.exp (Complex.I * ((2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ))) :
    IsFourier (volume : Measure V) (fun ξ j => 2 * Real.pi * s * ⟪b j, ξ⟫_ℝ) (fun v => g (s • crd b v)) B := by
  refine ⟨i2, fun j => measurable_freq b _ j, continuous_scaled b hgc s, integrable_scaled b i1 hs, fun v => ?_⟩
  rw [hrep]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by simp only [phase_scaled])

/-- The numbers `i u μ_j`. -/
noncomputable def zim (μ : ι → ℝ) (u : ℝ) (j : ι) : ℂ := Complex.I * (u : ℂ) * (μ j : ℂ)

/-- The oscillatory integral in coordinates. -/
lemma integral_coords (b : OrthonormalBasis ι ℝ V) (μ : ι → ℝ) (g : V → ℂ) (s u : ℝ) (η : V) :
    ∫ γ, g (s • γ) * Complex.exp (-(Complex.I * (u : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2)) *
      Complex.exp (Complex.I * ((⟪η, γ⟫_ℝ : ℝ) : ℂ)) =
        ∫ v, oscI (fun v => g (s • crd b v)) (zim μ u) (fun j => ⟪b j, η⟫_ℝ) v := by
  rw [← integral_crd b]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h1 : Complex.I * (u : ℂ) * ((qf b μ (crd b v) : ℝ) : ℂ) / 2 = ∑ j, zim μ u j / 2 * ((v j : ℝ) : ℂ) ^ 2 := by
    rw [qf_crd, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zim]; push_cast; ring
  show g (s • crd b v) * Complex.exp (-(Complex.I * (u : ℂ) * ((qf b μ (crd b v) : ℝ) : ℂ) / 2)) *
    Complex.exp (Complex.I * ((⟪η, crd b v⟫_ℝ : ℝ) : ℂ)) = _
  rw [oscI, mul_assoc, ← Complex.exp_add, h1, inner_crd']

/-- The bounds for a function `g` and its Fourier transform. -/
lemma osc_general (b : OrthonormalBasis ι ℝ V) (μ : ι → ℝ) {g : V → ℂ} {ε u m₀ C : ℝ} (hε : 0 < ε) (hu : u ≠ 0)
    (hm₀ : 0 < m₀) (hm : ∀ j, m₀ ≤ |μ j|) (hgc : Continuous g) (g0 : g 0 = 1) (i1 : Integrable g) (i2 : Integrable (𝓕 g))
    (i3 : Integrable fun ξ => ‖𝓕 g ξ‖ * ‖ξ‖ ^ 2) (b1 : ∫ ξ, ‖𝓕 g ξ‖ ≤ C) (b2 : ∫ ξ, ‖𝓕 g ξ‖ * ‖ξ‖ ^ 2 ≤ C)
    (hrep : ∀ v, g v = ∫ ξ, 𝓕 g ξ * Complex.exp (Complex.I * ((2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ))) :
    (∀ η : V, ‖∫ γ, g (ε⁻¹ • γ) * Complex.exp (-(Complex.I * (u : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2)) *
        Complex.exp (Complex.I * ((⟪η, γ⟫_ℝ : ℝ) : ℂ))‖ ≤ C * ‖roots (zim μ u)‖) ∧
      ‖(∫ γ, g (ε⁻¹ • γ) * Complex.exp (-(Complex.I * (u : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2))) - roots (zim μ u)‖ ≤
          (2 * Real.pi) ^ 2 * C / m₀ * ‖roots (zim μ u)‖ / (|u| * ε ^ 2) := by
  have hεi : ε⁻¹ ≠ 0 := inv_ne_zero hε.ne'
  have hIF := isFourier_crd b hεi hgc i1 i2 hrep
  have hzre : ∀ j, 0 ≤ (zim μ u j).re := fun j => by
    have : zim μ u j = ((u * μ j : ℝ) : ℂ) * Complex.I := by rw [zim]; push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have hzn : ∀ j, ‖zim μ u j‖ = |u| * |μ j| := fun j => by
    rw [zim, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  have hu0 : 0 < |u| := abs_pos.2 hu
  have hzN : ∀ j, |u| * m₀ ≤ ‖zim μ u j‖ := fun j => by
    rw [hzn]; exact mul_le_mul_of_nonneg_left (hm j) hu0.le
  have hz0 : ∀ j, zim μ u j ≠ 0 := fun j => norm_pos_iff.1 ((mul_pos hu0 hm₀).trans_le (hzN j))
  refine ⟨fun η => ?_, ?_⟩
  · rw [integral_coords]
    refine (fresnel_le hIF hzre hz0 _).trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right b1 (norm_nonneg _)
  · have hsum : ∀ ξ : V, ∑ j, (2 * Real.pi * ε⁻¹ * ⟪b j, ξ⟫_ℝ) ^ 2 = (2 * Real.pi * ε⁻¹) ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
      simp only [mul_pow (2 * Real.pi * ε⁻¹)]
      rw [← Finset.mul_sum, ← b.sum_sq_inner_right ξ]
    have i4 : Integrable (fun ξ : V => ‖𝓕 g ξ‖ * ∑ j, (2 * Real.pi * ε⁻¹ * ⟪b j, ξ⟫_ℝ) ^ 2) := by
      refine (i3.const_mul ((2 * Real.pi * ε⁻¹) ^ 2)).congr (Eventually.of_forall fun ξ => ?_)
      simp only [hsum]; ring
    have h2 := fresnel_value hIF i4 hzre (mul_pos hu0 hm₀) hzN
    have h3 := integral_coords b μ g ε⁻¹ u 0
    simp only [inner_zero_left, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h3
    have h4 : g (ε⁻¹ • crd b 0) = 1 := by
      have h5 : crd b 0 = 0 := by rw [crd]; simp
      rw [h5, smul_zero, g0]
    rw [h4, mul_one] at h2
    rw [h3]
    refine h2.trans ?_
    have h5 : ∫ ξ : V, ‖𝓕 g ξ‖ * ∑ j, (2 * Real.pi * ε⁻¹ * ⟪b j, ξ⟫_ℝ) ^ 2 =
        (2 * Real.pi * ε⁻¹) ^ 2 * ∫ ξ, ‖𝓕 g ξ‖ * ‖ξ‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ξ => by simp only [hsum]; ring)
    rw [h5]
    have hC : 0 ≤ C := (integral_nonneg fun ξ => norm_nonneg _).trans b1
    calc _ ≤ ‖roots (zim μ u)‖ * ((2 * Real.pi * ε⁻¹) ^ 2 * C / (|u| * m₀)) := by gcongr
      _ = _ := by field_simp

/-- **The oscillatory integrals of the amplitude**: a bound for all plane waves, and the leading term. -/
theorem Shape.osc (h : Shape b μ e a χ R) (K : ℝ) : ∃ W : ℝ, 0 < W ∧ ∀ (w : ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    |w.re| * ε ^ 2 ≤ K → ‖w‖ * ε ^ 3 ≤ K → w.im ≠ 0 →
      Continuous (amp b μ e a χ w ε) ∧ Integrable (fun γ => amp b μ e a χ w ε (ε⁻¹ • γ)) ∧
      (∀ v, ‖amp b μ e a χ w ε v‖ ≤ W) ∧
      (∀ η : V, ‖∫ γ, amp b μ e a χ w ε (ε⁻¹ • γ) * Complex.exp (-(Complex.I * (w.im : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2)) *
        Complex.exp (Complex.I * ((⟪η, γ⟫_ℝ : ℝ) : ℂ))‖ ≤ W * ‖roots (zim μ w.im)‖) ∧
      ‖(∫ γ, amp b μ e a χ w ε (ε⁻¹ • γ) * Complex.exp (-(Complex.I * (w.im : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2))) -
        roots (zim μ w.im)‖ ≤ W * ‖roots (zim μ w.im)‖ / (|w.im| * ε ^ 2) := by
  obtain ⟨D, hD0, hD⟩ := h.amp_bd (finrank ℝ V + 3) K
  obtain ⟨C, hC, hF⟩ := fourier_bound V h.R0
  -- the smallest eigenvalue
  obtain ⟨m₀, hm₀, hm⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ j, m₀ ≤ |μ j| := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun j => (hι.false j).elim⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j => |μ j|
      exact ⟨|μ j₀|, abs_pos.2 (h.μ0 j₀), hj₀⟩
  set W := max (max (D + 1) (C * D)) ((2 * Real.pi) ^ 2 * (C * D) / m₀) with hW
  have hW1 : D + 1 ≤ W := (le_max_left _ _).trans (le_max_left _ _)
  have hW2 : C * D ≤ W := (le_max_right _ _).trans (le_max_left _ _)
  have hW3 : (2 * Real.pi) ^ 2 * (C * D) / m₀ ≤ W := le_max_right _ _
  refine ⟨W, by linarith, fun w ε h0 h1 hX hw hl0 => ?_⟩
  have hbd := hD w ε h0.le h1 hX hw
  obtain ⟨i1, i2, i3, b1, b2, hrep⟩ := hF _ D hbd fun v hv => h.amp_supp w ε hv
  have hgc := hbd.smooth.continuous
  obtain ⟨r1, r2⟩ := osc_general b μ h0 hl0 hm₀ hm hgc (h.amp_zero w ε) i1 i2 i3 b1 b2 hrep
  refine ⟨hgc, i1.comp_smul (inv_ne_zero h0.ne'), fun v => ?_, fun η => (r1 η).trans ?_, r2.trans ?_⟩
  · by_cases hv : ‖v‖ ≤ R
    · have h2 := hbd.bd 0 (Nat.zero_le _) v hv
      rw [norm_iteratedFDeriv_zero] at h2; linarith
    · rw [h.amp_supp w ε (not_le.1 hv), norm_zero]; linarith
  · exact mul_le_mul_of_nonneg_right hW2 (norm_nonneg _)
  · gcongr

end Shape

/-! ### The weights for large `|w|` -/

section Roots

/-- The square root of a number near one. -/
lemma root_near_one {δ : ℂ} (h : ‖δ‖ ≤ 1 / 2) : ‖(1 - δ) ^ (1 / 2 : ℂ) - 1‖ ≤ ‖δ‖ := by
  set x : ℂ := 1 - δ with hx
  have hx0 : x ≠ 0 := fun h0 => by
    have : δ = 1 := by rw [hx] at h0; linear_combination -h0
    rw [this, norm_one] at h; norm_num at h
  set q := x ^ (1 / 2 : ℂ) with hq
  have h1 : q ^ 2 = x := by
    have := Complex.cpow_nat_inv_pow x (n := 2) two_ne_zero
    rw [hq, one_div]; exact_mod_cast this
  have h2 : 0 ≤ q.re := by
    rw [hq, Complex.cpow_def_of_ne_zero hx0, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    have h3 : (Complex.log x * (1 / 2 : ℂ)).im = x.arg / 2 := by
      have : Complex.log x * (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * Complex.log x := by push_cast; ring
      rw [this, Complex.im_ofReal_mul, Complex.log_im]; ring
    rw [h3]
    have h4 := abs_le.1 (Complex.abs_arg_le_pi x)
    constructor <;> linarith [h4.1, h4.2]
  have h3 : (q - 1) * (q + 1) = -δ := by
    have : (q - 1) * (q + 1) = q ^ 2 - 1 := by ring
    rw [this, h1, hx]; ring
  have h4 : 1 ≤ ‖q + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re]; linarith
  have h5 : ‖q - 1‖ * ‖q + 1‖ = ‖δ‖ := by rw [← norm_mul, h3, norm_neg]
  nlinarith [norm_nonneg (q - 1)]

lemma pow_near_one {q : ℂ} {s : ℝ} (hs : ‖q - 1‖ ≤ s) (hs1 : s ≤ 1 / 2) (n : ℕ) : ‖q ^ n - 1‖ ≤ n * 2 ^ n * s ∧
    (1 : ℝ) / 2 ^ n ≤ ‖q ^ n‖ := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have h1 : ‖q‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' q 1; rw [norm_one] at this; linarith
  have h2 : 1 / 2 ≤ ‖q‖ := by
    have := norm_sub_norm_le 1 q; rw [norm_one, norm_sub_rev] at this; linarith
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      have h3 : q ^ (n + 1) - 1 = q * (q ^ n - 1) + (q - 1) := by ring
      rw [h3]
      calc _ ≤ ‖q‖ * ‖q ^ n - 1‖ + ‖q - 1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ 2 * (n * 2 ^ n * s) + s := by gcongr
        _ ≤ ((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1) * s := by
            have h4 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
            have h5 : s ≤ 2 ^ (n + 1) * s := le_mul_of_one_le_left hs0 h4
            push_cast; rw [pow_succ] at *; nlinarith
  · rw [norm_pow, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by rw [← one_div]; exact h2) n

variable {ι : Type} [Fintype ι]

/-- **The roots at `w` and at `i Im w`.** -/
lemma roots_compare {μ : ι → ℝ} (hμ : ∀ j, μ j ≠ 0) {w : ℂ} (hl0 : w.im ≠ 0) (h : |w.re| ≤ ‖w‖ / 2) :
    ∏ j, (2 * Real.pi / ((μ j : ℂ) * w)) ^ (1 / 2 : ℂ) = roots (zim μ w.im) *
      ((1 - (w.re : ℂ) / w) ^ (1 / 2 : ℂ)) ^ Fintype.card ι := by
  have hw0 : w ≠ 0 := fun h0 => hl0 (by rw [h0, Complex.zero_im])
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hl0c : (w.im : ℂ) ≠ 0 := by exact_mod_cast hl0
  rw [roots, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hμc : (μ j : ℂ) ≠ 0 := by exact_mod_cast hμ j
  have h2 : (w : ℂ) = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have h1 : 2 * Real.pi / ((μ j : ℂ) * w) = 2 * Real.pi / (Complex.I * (w.im : ℂ) * (μ j : ℂ)) * (1 - (w.re : ℂ) / w) := by
    have hI := Complex.I_ne_zero
    field_simp
    linear_combination -h2
  rw [h1]
  refine Complex.mul_cpow ?_ _
  have e1 : 2 * (Real.pi : ℂ) / (Complex.I * (w.im : ℂ) * (μ j : ℂ)) = ((-(2 * Real.pi / (w.im * μ j)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    have hI := Complex.I_ne_zero
    field_simp
    rw [Complex.I_sq]; ring
  have e2 : |(2 * (Real.pi : ℂ) / (Complex.I * (w.im : ℂ) * (μ j : ℂ))).arg| ≤ Real.pi / 2 := by
    rw [Complex.abs_arg_le_pi_div_two_iff, e1, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have e3 : |(1 - (w.re : ℂ) / w).arg| < Real.pi / 2 := by
    rw [Complex.abs_arg_lt_pi_div_two_iff]
    left
    have e4 : ((w.re : ℂ) / w).re ≤ 1 / 2 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hwn]; linarith
    rw [Complex.sub_re, Complex.one_re]; linarith
  have e5 := abs_le.1 e2
  have e6 := abs_lt.1 e3
  constructor <;> linarith [e5.1, e5.2, e6.1, e6.2]

end Roots

section Weights

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type} [Fintype ι] {b : OrthonormalBasis ι ℝ V} {μ : ι → ℝ} {e : V → ℝ} {a χ : V → ℂ} {R : ℝ}

/-- **The weights for large `|w|`** in the window `c⁻¹ |w|^(-ϑ) ≤ ε ≤ c |w|^(-ϑ)` with `1/3 ≤ ϑ < 1/2`, for
`|Re w| ≤ c ln |w|`: their integrals with all plane waves are bounded by a multiple of `Y`, their integral is `Y` up to a
relative error of the order `|w|^(2ϑ-1)`, and their modulus is at most of the order `|w|^(m/2) |Y|`. -/
theorem Shape.weights (h : Shape b μ e a χ R) {ϑ : ℝ} (h1 : 1 / 3 ≤ ϑ) (h2 : ϑ < 1 / 2) {c : ℝ} (hc : 1 ≤ c) :
    ∃ W w₀ : ℝ, 1 ≤ W ∧ 1 ≤ w₀ ∧ ∀ w : ℂ, w₀ ≤ ‖w‖ → |w.re| ≤ c * Real.log ‖w‖ → ∀ ε : ℝ, c⁻¹ * ‖w‖ ^ (-ϑ) ≤ ε →
      ε ≤ c * ‖w‖ ^ (-ϑ) → 0 < ε ∧ ε ≤ 1 / 20 ∧ ‖w‖ / 2 ≤ |w.im| ∧ ∀ (A : ℂ) (β : ℝ),
        Act volume (fsh e a χ A β ε w) ∧
        (∀ η : V, ‖∫ γ, fsh e a χ A β ε w γ * Complex.exp (Complex.I * ((⟪η, γ⟫_ℝ : ℝ) : ℂ))‖ ≤ W * ‖Ysh μ A β w‖) ∧
        ‖(∫ γ, fsh e a χ A β ε w γ) - Ysh μ A β w‖ ≤ W * ‖w‖ ^ (2 * ϑ - 1) * ‖Ysh μ A β w‖ ∧
        ∀ γ, ‖fsh e a χ A β ε w γ‖ ≤ W * ‖w‖ ^ ((Fintype.card ι : ℝ) / 2) * ‖Ysh μ A β w‖ := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hϑ0 : 0 < ϑ := by linarith
  set n := Fintype.card ι with hn
  obtain ⟨W₀, hW₀, hosc⟩ := h.osc (c ^ 3)
  -- the largest eigenvalue
  obtain ⟨m₁, hm₁, hm⟩ : ∃ m₁ : ℝ, 1 ≤ m₁ ∧ ∀ j, |μ j| ≤ m₁ :=
    ⟨1 + ∑ j, |μ j|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun j =>
      (Finset.single_le_sum (f := fun j => |μ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left zero_le_one)⟩
  set W := max 1 (max (W₀ * 2 ^ n) (max (W₀ * 2 ^ n * (2 * c ^ 2) + 2 ^ n * (n * 2 ^ n)) (W₀ * m₁ ^ ((n : ℝ) / 2)))) with hW
  have hWa : W₀ * 2 ^ n ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hWb : W₀ * 2 ^ n * (2 * c ^ 2) + 2 ^ n * (n * 2 ^ n) ≤ W :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hWc : W₀ * m₁ ^ ((n : ℝ) / 2) ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- large `|w|`
  have t1 := (tendsto_log_pow 1 (a := 2 * ϑ) (by linarith)).const_mul (c ^ 3)
  have t2 := (tendsto_log_pow 1 (a := 1) one_pos).const_mul c
  have t3 : Tendsto (fun N : ℝ => c * N ^ (-ϑ)) atTop (𝓝 (c * 0)) := (tendsto_rpow_neg_atTop hϑ0).const_mul c
  rw [mul_zero] at t1 t2 t3
  obtain ⟨w₀, hw₀⟩ := eventually_atTop.1 (((t1.eventually (gt_mem_nhds one_pos)).and
    (t2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))).and
      ((t3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num))).and (eventually_ge_atTop (1 : ℝ))))
  refine ⟨W, max 1 w₀, le_max_left _ _, le_max_left _ _, fun w hw hre ε hε1 hε2 => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hw₀ ‖w‖ ((le_max_right _ _).trans hw)
  rw [pow_one] at g1 g2
  set N := ‖w‖ with hN
  have hN0 : 0 < N := by linarith
  have hlog := Real.log_nonneg g4
  have hr := Real.rpow_pos_of_pos hN0 (-ϑ)
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε1
  have hε20 : ε ≤ 1 / 20 := hε2.trans g3.le
  -- the real part is small
  have hX : |w.re| ≤ N / 4 := by
    refine hre.trans ?_
    rw [Real.rpow_neg_one] at g2
    have : c * (Real.log N * N⁻¹) * N = c * Real.log N := by field_simp
    rw [← this]; nlinarith
  have him : N / 2 ≤ |w.im| := by
    have := Complex.norm_le_abs_re_add_abs_im w; linarith
  have hl0 : w.im ≠ 0 := abs_pos.1 (by linarith)
  -- the two conditions
  have hε2' : ε ^ 2 ≤ c ^ 2 * N ^ (-(2 * ϑ)) := by
    calc ε ^ 2 ≤ (c * N ^ (-ϑ)) ^ 2 := pow_le_pow_left₀ hε0.le hε2 2
      _ = c ^ 2 * N ^ (-(2 * ϑ)) := by
          rw [mul_pow, ← Real.rpow_natCast (N ^ (-ϑ)), ← Real.rpow_mul hN0.le]; congr 2; push_cast; ring
  have hc3 : (1 : ℝ) ≤ c ^ 3 := one_le_pow₀ hc
  have k1 : |w.re| * ε ^ 2 ≤ c ^ 3 := by
    calc _ ≤ c * Real.log N * (c ^ 2 * N ^ (-(2 * ϑ))) := by gcongr
      _ = c ^ 3 * (Real.log N * N ^ (-(2 * ϑ))) := by ring
      _ ≤ 1 := g1.le
      _ ≤ _ := hc3
  have k2 : N * ε ^ 3 ≤ c ^ 3 := by
    calc N * ε ^ 3 ≤ N * (c * N ^ (-ϑ)) ^ 3 := by gcongr
      _ = c ^ 3 * (N ^ (1 : ℝ) * N ^ (-(3 * ϑ))) := by
          have : (N ^ (-ϑ)) ^ 3 = N ^ (-(3 * ϑ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
          rw [mul_pow, this, Real.rpow_one]; ring
      _ ≤ c ^ 3 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_add hN0]
          exact Real.rpow_le_one_of_one_le_of_nonpos g4 (by linarith)
      _ = _ := mul_one _
  obtain ⟨o1, o2, o3, o4, o5⟩ := hosc w ε hε0 (by linarith) k1 k2 hl0
  refine ⟨hε0, hε20, him, fun A β => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = A * w ^ (β : ℂ) * Complex.exp (-w) := ⟨_, rfl⟩
  set z : ι → ℂ := zim μ w.im with hz
  set r := ‖roots z‖ with hrdef
  have hr0 : 0 ≤ r := norm_nonneg _
  -- the activity
  set δ : ℂ := (w.re : ℂ) / w with hδ
  have hδn : ‖δ‖ = |w.re| / N := by rw [hδ, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hδ4 : ‖δ‖ ≤ 1 / 2 := by rw [hδn, div_le_iff₀ hN0]; linarith
  set q := (1 - δ) ^ (1 / 2 : ℂ) with hq
  obtain ⟨q1, q2⟩ := pow_near_one (root_near_one hδ4) hδ4 n
  have hY : Ysh μ A β w = p * (roots z * q ^ n) := by
    rw [Ysh, roots_compare h.μ0 hl0 (by linarith), hp]
  have hYn : ‖p‖ * r ≤ 2 ^ n * ‖Ysh μ A β w‖ := by
    rw [hY, norm_mul p, norm_mul (roots z), ← hrdef]
    have h3 : 1 ≤ 2 ^ n * ‖q ^ n‖ := by
      rw [div_le_iff₀ (by positivity)] at q2; linarith
    calc ‖p‖ * r = ‖p‖ * r * 1 := (mul_one _).symm
      _ ≤ ‖p‖ * r * (2 ^ n * ‖q ^ n‖) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hf : ∀ γ, fsh e a χ A β ε w γ = p * (amp b μ e a χ w ε (ε⁻¹ • γ) *
      Complex.exp (-(Complex.I * (w.im : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2))) := fun γ => by
    rw [hp]; exact fsh_eq b μ e a χ A β hε0.ne' w γ
  have hph : ∀ γ, ‖Complex.exp (-(Complex.I * (w.im : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2))‖ = 1 := fun γ => by
    have : -(Complex.I * (w.im : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2) = Complex.I * ((-(w.im * qf b μ γ / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]; exact norm_osc _
  have hqc : Continuous fun γ => Complex.exp (-(Complex.I * (w.im : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2)) := by
    have := (contDiff_qf b μ).continuous
    fun_prop
  refine ⟨⟨?_, ?_⟩, fun η => ?_, ?_, fun γ => ?_⟩
  · have : fsh e a χ A β ε w = fun γ => p * (amp b μ e a χ w ε (ε⁻¹ • γ) *
        Complex.exp (-(Complex.I * (w.im : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2))) := funext hf
    rw [this]
    exact (continuous_const.mul ((o1.comp (continuous_const_smul _)).mul hqc)).measurable
  · refine (o2.norm.const_mul ‖p‖).mono' ?_ (Eventually.of_forall fun γ => ?_)
    · have : fsh e a χ A β ε w = fun γ => p * (amp b μ e a χ w ε (ε⁻¹ • γ) *
          Complex.exp (-(Complex.I * (w.im : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2))) := funext hf
      rw [this]
      exact (continuous_const.mul ((o1.comp (continuous_const_smul _)).mul hqc)).aestronglyMeasurable
    · rw [hf, norm_mul, norm_mul, hph, mul_one]
  · simp only [hf, mul_assoc p]
    rw [integral_const_mul, norm_mul]
    calc _ ≤ ‖p‖ * (W₀ * r) := mul_le_mul_of_nonneg_left (o4 η) (norm_nonneg _)
      _ = W₀ * (‖p‖ * r) := by ring
      _ ≤ W₀ * (2 ^ n * ‖Ysh μ A β w‖) := mul_le_mul_of_nonneg_left hYn hW₀.le
      _ = W₀ * 2 ^ n * ‖Ysh μ A β w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hWa (norm_nonneg _)
  · simp only [hf]
    rw [integral_const_mul]
    have h3 : p * (∫ γ, amp b μ e a χ w ε (ε⁻¹ • γ) * Complex.exp (-(Complex.I * (w.im : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2))) -
        Ysh μ A β w = p * ((∫ γ, amp b μ e a χ w ε (ε⁻¹ • γ) *
          Complex.exp (-(Complex.I * (w.im : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2))) - roots z) - p * roots z * (q ^ n - 1) := by
      rw [hY]; ring
    -- the two errors
    have h4 : 1 / (|w.im| * ε ^ 2) ≤ 2 * c ^ 2 * N ^ (2 * ϑ - 1) := by
      have h5 : c⁻¹ ^ 2 * N ^ (-(2 * ϑ)) ≤ ε ^ 2 := by
        calc _ = (c⁻¹ * N ^ (-ϑ)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast (N ^ (-ϑ)), ← Real.rpow_mul hN0.le]; congr 2; push_cast; ring
          _ ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hε1 2
      rw [div_le_iff₀ (by positivity)]
      have h6 : N ^ (2 * ϑ - 1) * N * N ^ (-(2 * ϑ)) = 1 := by
        rw [← Real.rpow_add_one hN0.ne', ← Real.rpow_add hN0]
        have : 2 * ϑ - 1 + 1 + -(2 * ϑ) = 0 := by ring
        rw [this, Real.rpow_zero]
      have h7 := Real.rpow_pos_of_pos hN0 (2 * ϑ - 1)
      have h8 := Real.rpow_pos_of_pos hN0 (-(2 * ϑ))
      calc 1 = 2 * c ^ 2 * N ^ (2 * ϑ - 1) * (N / 2 * (c⁻¹ ^ 2 * N ^ (-(2 * ϑ)))) := by
            have : 2 * c ^ 2 * N ^ (2 * ϑ - 1) * (N / 2 * (c⁻¹ ^ 2 * N ^ (-(2 * ϑ)))) =
              c ^ 2 * c⁻¹ ^ 2 * (N ^ (2 * ϑ - 1) * N * N ^ (-(2 * ϑ))) := by ring
            rw [this, h6, mul_one, ← mul_pow, mul_inv_cancel₀ hc0.ne', one_pow]
        _ ≤ _ := by gcongr
    have h5 : ‖δ‖ ≤ N ^ (2 * ϑ - 1) := by
      rw [hδn, div_le_iff₀ hN0, ← Real.rpow_add_one hN0.ne']
      have h6 : 2 * ϑ - 1 + 1 = 2 * ϑ := by ring
      rw [h6]
      refine hre.trans ?_
      have h7 : Real.log N * N ^ (-(2 * ϑ)) * N ^ (2 * ϑ) = Real.log N := by
        rw [mul_assoc, ← Real.rpow_add hN0, neg_add_cancel, Real.rpow_zero, mul_one]
      have h8 := Real.rpow_pos_of_pos hN0 (2 * ϑ)
      have h9 : c * (Real.log N * N ^ (-(2 * ϑ))) ≤ 1 := by
        refine le_trans ?_ g1.le
        refine mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by norm_num)) ?_
        exact mul_nonneg hlog (Real.rpow_nonneg hN0.le _)
      calc c * Real.log N = c * (Real.log N * N ^ (-(2 * ϑ))) * N ^ (2 * ϑ) := by rw [mul_assoc, h7]
        _ ≤ 1 * N ^ (2 * ϑ) := mul_le_mul_of_nonneg_right h9 h8.le
        _ = _ := one_mul _
    rw [h3]
    have h6 := Real.rpow_pos_of_pos hN0 (2 * ϑ - 1)
    calc _ ≤ ‖p‖ * (W₀ * r / (|w.im| * ε ^ 2)) + ‖p‖ * r * (n * 2 ^ n * ‖δ‖) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left o5 (norm_nonneg _)) (mul_le_mul_of_nonneg_left q1 (by positivity))
      _ = ‖p‖ * r * (W₀ * (1 / (|w.im| * ε ^ 2)) + n * 2 ^ n * ‖δ‖) := by ring
      _ ≤ 2 ^ n * ‖Ysh μ A β w‖ * (W₀ * (2 * c ^ 2 * N ^ (2 * ϑ - 1)) + n * 2 ^ n * N ^ (2 * ϑ - 1)) := by gcongr
      _ = (W₀ * 2 ^ n * (2 * c ^ 2) + 2 ^ n * (n * 2 ^ n)) * N ^ (2 * ϑ - 1) * ‖Ysh μ A β w‖ := by ring
      _ ≤ _ := by gcongr
  · rw [hf, norm_mul, norm_mul, hph, mul_one]
    -- the prefactor in terms of the activity
    have hm₁0 : 0 < m₁ := zero_lt_one.trans_le hm₁
    have h3 : ‖p‖ ≤ (m₁ * N) ^ ((n : ℝ) / 2) * ‖Ysh μ A β w‖ := by
      have h4 : ∀ j, (m₁ * N) ^ (-(1 / 2) : ℝ) ≤ ‖(2 * Real.pi / ((μ j : ℂ) * w)) ^ (1 / 2 : ℂ)‖ := fun j => by
        have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
        have hμj : 0 < |μ j| := abs_pos.2 (h.μ0 j)
        rw [e2, Complex.norm_cpow_real, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← hN, inv_eq_one_div]
        have hπ := Real.pi_gt_three
        exact div_le_div₀ (by positivity) (by linarith) (by positivity) (mul_le_mul_of_nonneg_right (hm j) hN0.le)
      have h5 : (m₁ * N) ^ (-((n : ℝ) / 2)) ≤ ‖∏ j, (2 * Real.pi / ((μ j : ℂ) * w)) ^ (1 / 2 : ℂ)‖ := by
        rw [norm_prod]
        calc _ = ∏ _j : ι, (m₁ * N) ^ (-(1 / 2) : ℝ) := by
              rw [Finset.prod_const, Finset.card_univ, ← hn, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              congr 1; ring
          _ ≤ _ := Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (by positivity) _) fun j _ => h4 j
      have h6 : (m₁ * N) ^ ((n : ℝ) / 2) * (m₁ * N) ^ (-((n : ℝ) / 2)) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      have h7 : 0 < (m₁ * N) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      have h8 : ‖Ysh μ A β w‖ = ‖p‖ * ‖∏ j, (2 * Real.pi / ((μ j : ℂ) * w)) ^ (1 / 2 : ℂ)‖ := by
        rw [Ysh, ← hp, norm_mul]
      rw [h8]
      calc ‖p‖ = (m₁ * N) ^ ((n : ℝ) / 2) * (‖p‖ * (m₁ * N) ^ (-((n : ℝ) / 2))) := by
            rw [mul_left_comm, h6, mul_one]
        _ ≤ _ := by gcongr
    calc _ ≤ (m₁ * N) ^ ((n : ℝ) / 2) * ‖Ysh μ A β w‖ * W₀ := mul_le_mul h3 (o3 _) (norm_nonneg _) (by
            have := Real.rpow_nonneg (show 0 ≤ m₁ * N by positivity) ((n : ℝ) / 2); positivity)
      _ = W₀ * m₁ ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2) * ‖Ysh μ A β w‖ := by
          rw [Real.mul_rpow hm₁0.le hN0.le]; ring
      _ ≤ _ := by
          have := Real.rpow_nonneg hN0.le ((n : ℝ) / 2)
          gcongr

end Weights

end

section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal

/-! ## 4. Gases that are close to equal bodies at a given activity -/

section CritGas

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- All bodies are main bodies, their total activity is `Y` up to the relative error `η`, and the error of the gas law
is at most `η`. -/
structure Crit {P : Type} [MeasurableSpace P] (M : Model E P) (ν : Measure P) (Y : ℂ) (κ₀ ε G η : ℝ) : Prop where
  G1 : 1 ≤ G
  hyp : M.Hyp ν ‖∫ p, M.f₁ p ∂ν‖ κ₀ ε G
  rest : ∀ p, M.f₂ p = 0
  small : BB E κ₀ G * ε ≤ η
  act : ‖(∫ p, M.f₁ p ∂ν) - Y‖ ≤ η * ‖Y‖

lemma err_of_rest {P : Type} [MeasurableSpace P] {M : Model E P} {ν : Measure P} (h : ∀ p, M.f₂ p = 0) (κ₀ ε G C : ℝ) :
    Integrable (fun p => ‖M.f₂ p‖ * Real.exp (C * κ₀ * gr M p)) ν ∧ err M ν κ₀ ε G C = BB E κ₀ G * ε := by
  have h1 : (fun p => ‖M.f₂ p‖ * Real.exp (C * κ₀ * gr M p)) = fun _ => 0 := by funext p; rw [h p]; simp
  constructor
  · rw [h1]; exact integrable_zero _ _ _
  · rw [err, tail, h1]; simp

/-- **The gas law.** For every `ρ` below the critical activity there are `C` and `η₀`, which depend on the norm and on `ρ`
only. If the gas is close to equal bodies at the activity `Y` with the error `η ≤ η₀` and if `|Y| ≤ ρ`, then the
partition function has no zeros for `|z| ≤ 1`, and its logarithm differs from the one of the equal bodies by at most
`C |Λ| η` in every bounded region. -/
theorem crit_gas_law {ρ : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc E) : ∃ C η₀ : ℝ, 0 < C ∧ 0 < η₀ ∧
    ∀ {P : Type} [MeasurableSpace P] (M : Model E P) (ν : Measure P) [SigmaFinite ν] {Y : ℂ} {κ₀ ε G η : ℝ},
      Crit M ν Y κ₀ ε G η → η ≤ η₀ → ‖Y‖ ≤ ρ → ∀ {Λ : Set E}, MeasurableSet Λ → Bornology.IsBounded Λ →
        ∃ ℓ : ℂ → ℂ, IsLog (ZZ M ν Λ) ℓ ∧ ‖ℓ 1 - HardSpheres.logXi 1 Λ Y‖ ≤ C * volume.real Λ * η := by
  set ρ₁ := (ρ + yc E) / 2 with hρ₁
  have hρρ₁ : ρ < ρ₁ := by rw [hρ₁]; linarith
  have hρ₁y : ρ₁ < yc E := by rw [hρ₁]; linarith
  have hρ₁0 : 0 < ρ₁ := hρ.trans hρρ₁
  obtain ⟨C₂, C, δ, _, hC0, hδ0, hgas⟩ := gas_law_log (E := E) hρ₁0 hρ₁y
  set CL := refC E ρ₁ with hCL
  have hCL0 : 0 < CL := zero_lt_one.trans_le (one_le_refC (below_of_lt hρ₁0.le hρ₁y) hρ₁0.le)
  have hgap : 0 < ρ₁ - ρ := by linarith
  refine ⟨C + CL * ρ, min δ ((ρ₁ - ρ) / ρ), by positivity, by positivity, fun {P} _ M ν _ {Y κ₀ ε G η} h hη hY {Λ} hΛ hΛb => ?_⟩
  obtain ⟨e1, e2⟩ := err_of_rest (M := M) (ν := ν) h.rest κ₀ ε G C₂
  have hη0 : 0 ≤ η := (mul_nonneg (BB_pos h.hyp.κ1 h.G1).le h.hyp.ε0).trans h.small
  have hv := measureReal_nonneg (μ := (volume : Measure E)) (s := Λ)
  set I := ∫ p, M.f₁ p ∂ν with hI
  have h3 : ‖I - Y‖ ≤ η * ρ := h.act.trans (mul_le_mul_of_nonneg_left hY hη0)
  have h4 : ‖I‖ ≤ ρ₁ := by
    have h5 := norm_le_norm_add_norm_sub' I Y
    have h6 : η * ρ ≤ ρ₁ - ρ := by
      have h7 := hη.trans (min_le_right _ _)
      rwa [le_div_iff₀ hρ] at h7
    linarith
  obtain ⟨ℓ, h5, h6⟩ := hgas M ν (hyp_mono h.hyp h4) h.G1 e1 (by rw [e2]; exact h.small.trans (hη.trans (min_le_left _ _))) hΛ hΛb
  have h7 := h6 1 (mem_closedBall_zero_iff.2 (by simp))
  rw [one_mul, e2] at h7
  have h8 := logXi_lipschitz hΛ hΛb hρ₁0.le hρ₁y (hY.trans hρρ₁.le) h4
  refine ⟨ℓ, h5, ?_⟩
  calc _ ≤ ‖ℓ 1 - HardSpheres.logXi 1 Λ I‖ + ‖HardSpheres.logXi 1 Λ I - HardSpheres.logXi 1 Λ Y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * volume.real Λ * η + volume.real Λ * CL * (η * ρ) :=
        add_le_add (h7.trans (mul_le_mul_of_nonneg_left h.small (by positivity)))
          (h8.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    _ = _ := by ring

/-- **Zeros near a solution of `Y(w) = -yc`.** For every `δ ≤ 1/2` there are `κ > 0`, `η₀ > 0`, and a set `𝓛` of regions
that contains all sufficiently large ones. They depend on the norm and on `δ` only. Let the gases `M_w` be close to equal
bodies at the activity `Y(w) = C_Y (-w)^b e^(-w)` with the error `η₀`, for all `w` with `|w - w₁| ≤ 1/2`, where
`Y(w₁) = -yc` and `|w₁| ≥ 8 |b|`. If the partition function is analytic in `w`, then it has
more than `κ |Λ|` zeros with `|w - w₁| < δ`, for every `Λ ∈ 𝓛`. -/
theorem crit_zeros {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) : ∃ κ η₀ : ℝ, 0 < κ ∧ 0 < η₀ ∧ ∃ 𝓛 ∈ vanHove E,
    (∀ Λ ∈ 𝓛, MeasurableSet Λ ∧ Bornology.IsBounded Λ) ∧
    ∀ {P : Type} [MeasurableSpace P] (ν : Measure P) [SigmaFinite ν] (M : ℂ → Model E P) (b : ℝ) (CY w₁ : ℂ) {κ₀ ε G : ℝ},
      Yl b CY w₁ = -(yc E : ℂ) → 4 ≤ ‖w₁‖ → 8 * |b| ≤ ‖w₁‖ → ‖w₁‖ / 2 < |w₁.im| → (∀ v : ℂ, ‖v‖ ≤ 1 / 2 → Crit (M (w₁ + v)) ν (Yl b CY (w₁ + v)) κ₀ ε G η₀) →
          ∀ Λ ∈ 𝓛, DifferentiableOn ℂ (fun w => ZZ (M w) ν Λ 1) (ball w₁ δ) →
            ManyZeros (fun w => ZZ (M w) ν Λ 1) (ball w₁ δ) (ball w₁ δ) (κ * volume.real Λ) := by
  set v₀ := δ / 8 with hv₀
  have hv₀0 : 0 < v₀ := by positivity
  obtain ⟨C₂, δ₁, κ, _, hδ₁, hκ, hfam⟩ := zeros_of_family (E := E) hv₀0 (by linarith)
  set y := yc E with hy
  have hy0 : 0 < y := yc_pos
  have he := Real.exp_pos 1
  set B := y * Real.exp 1 with hB
  have hB0 : 0 < B := by positivity
  set η₀ := min δ₁ (δ₁ / B) with hη₀
  have hη2 : η₀ ≤ δ₁ := min_le_left _ _
  have hη3 : η₀ ≤ δ₁ / B := min_le_right _ _
  have hη00 : 0 < η₀ := by positivity
  refine ⟨κ, η₀, hκ, hη00, _, hfam.and vanHove_region, fun Λ h => ⟨h.2.1, h.2.2.1⟩,
    fun {P} _ ν _ M b CY w₁ {κ₀ ε G} hsol hN4 hbN him hcrit Λ hΛ hF => ?_⟩
  obtain ⟨hfam, _⟩ := hΛ
  -- the coordinate at the solution
  obtain ⟨φ, hφd, hφi, hφ', _, _, hφn, hφY⟩ := exists_coord b hN4 hbN fun z hz => by
    have e1 := mem_closedBall.1 hz
    rw [dist_eq_norm, sub_neg_eq_add] at e1
    have e2 := (Complex.abs_im_le_norm (z + w₁)).trans e1
    rw [Complex.add_im] at e2
    have e3 := abs_sub_abs_le_abs_sub w₁.im (-z.im)
    rw [abs_neg, sub_neg_eq_add, add_comm w₁.im] at e3
    exact Complex.mem_slitPlane_iff.2 (Or.inr (abs_pos.1 (by linarith)))
  have hball : ∀ v ∈ ball (v₀ : ℂ) (3 * v₀), ‖v‖ < δ / 2 := by
    intro v hv
    have e1 := dist_triangle v (v₀ : ℂ) 0
    rw [dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv₀0] at e1
    have e2 := mem_ball.1 hv
    rw [hv₀] at *; linarith
  have hsub : ball (v₀ : ℂ) (3 * v₀) ⊆ ball 0 (1 / 2) := fun v hv => mem_ball_zero_iff.2 (by linarith [hball v hv])
  have hmaps : MapsTo φ (ball (v₀ : ℂ) (3 * v₀)) (ball w₁ δ) := fun v hv => by
    rw [mem_ball, dist_eq_norm]; linarith [hφn v (hsub hv), hball v hv]
  have hG1 : 1 ≤ G := (hcrit 0 (by simp)).G1
  have key := hfam ν (fun v => M (φ v)) hG1 (fun v hv => by
    have hv' : v ∈ ball (v₀ : ℂ) (3 * v₀) := closedBall_subset_ball (by linarith) hv
    have hv1 := hball v hv'
    have hc := hcrit (φ v - w₁) (by linarith [hφn v (hsub hv')])
    rw [add_sub_cancel] at hc
    obtain ⟨e1, e2⟩ := err_of_rest (M := M (φ v)) (ν := ν) hc.rest κ₀ ε G C₂
    refine ⟨hc.hyp, e1, by rw [e2]; exact hc.small.trans hη2, ?_⟩
    -- the activity is `-yc e^(-v)`
    have e3 := hc.act
    rw [hφY CY v (hsub hv'), hsol] at e3
    have e5 : ‖-(y : ℂ) * Complex.exp (-v)‖ ≤ B := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)) hy0.le
      rw [norm_neg]; linarith
    refine e3.trans ?_
    calc _ ≤ δ₁ / B * B := mul_le_mul hη3 e5 (norm_nonneg _) (by positivity)
      _ = δ₁ := by field_simp) (hF.comp (hφd.mono hsub) hmaps)
  have hres := key.comp (φ := φ) (F := fun w => ZZ (M w) ν Λ 1) (W := ball w₁ δ) isOpen_ball isOpen_ball
    (hφd.mono hsub) (hφi.mono hsub) (fun v hv => hφ' v (hsub hv)) hmaps hF (ball_subset_ball (by linarith))
      (fun v _ => rfl)
  obtain ⟨s, hs, hsU, F, hF', hfF⟩ := hres
  refine ⟨s, hs, fun w hw => ?_, F, hF', hfF⟩
  obtain ⟨v, hv, rfl⟩ := hsU w hw
  exact hmaps (ball_subset_ball (by linarith) hv)

end CritGas

/-! ### The activity of the critical droplets in the two half-planes -/

section HalfPlanes

variable {ι : Type} [Fintype ι]

/-- The constant in `Y(w) = C_Y (-w)^(β - m/2) e^(-w)` in the upper (`s = 1`) or lower (`s = -1`) half-plane. -/
noncomputable def CYs (μ : ι → ℝ) (A : ℂ) (β s : ℝ) : ℂ :=
  A * Complex.exp (Complex.I * ((s * Real.pi * β : ℝ) : ℂ)) *
    ∏ j, ((2 * Real.pi / |μ j| : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (if 0 < μ j then Complex.exp (-(Complex.I * ((s * Real.pi / 2 : ℝ) : ℂ))) else 1)

lemma CYs_ne_zero {μ : ι → ℝ} (hμ : ∀ j, μ j ≠ 0) {A : ℂ} (hA : A ≠ 0) (β s : ℝ) : CYs μ A β s ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero hA (Complex.exp_ne_zero _)) (Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero ?_ ?_)
  · have h1 : (2 * Real.pi / |μ j| : ℝ) ≠ 0 := by have := abs_pos.2 (hμ j); positivity
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h1)]; exact Complex.exp_ne_zero _
  · split_ifs
    · exact Complex.exp_ne_zero _
    · exact one_ne_zero

/-- A positive factor in a complex power. -/
lemma ofReal_mul_cpow' {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z ≠ 0) (s : ℂ) : ((x : ℂ) * z) ^ s = (x : ℂ) ^ s * z ^ s := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [ofReal_mul_cpow hx hz, Complex.cpow_def_of_ne_zero hx', Complex.ofReal_log hx.le]

/-- One root in a half-plane. -/
lemma root_half {m : ℝ} (hm : m ≠ 0) {w : ℂ} {s : ℝ} (hs : s = 1 ∧ 0 < w.im ∨ s = -1 ∧ w.im < 0) :
    (2 * Real.pi / ((m : ℂ) * w)) ^ (1 / 2 : ℂ) = ((2 * Real.pi / |m| : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      (if 0 < m then Complex.exp (-(Complex.I * ((s * Real.pi / 2 : ℝ) : ℂ))) else 1) *
        Complex.exp (-(Complex.log (-w) / 2)) := by
  have him : w.im ≠ 0 := by
    rcases hs with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact h1.ne'
    · exact h1.ne
  have hw0 : w ≠ 0 := fun h => him (by rw [h, Complex.zero_im])
  have hx : 0 < 2 * Real.pi / |m| := by have := abs_pos.2 hm; positivity
  have harg : w.arg ≠ Real.pi := fun h => him (Complex.arg_eq_pi_iff.1 h).2
  have harg' : (-w).arg ≠ Real.pi := fun h => him (by
    have := (Complex.arg_eq_pi_iff.1 h).2; rwa [Complex.neg_im, neg_eq_zero] at this)
  have hlog := log_eq_log_neg hs
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  by_cases h : 0 < m
  · have h1 : 2 * (Real.pi : ℂ) / ((m : ℂ) * w) = ((2 * Real.pi / |m| : ℝ) : ℂ) * w⁻¹ := by
      rw [abs_of_pos h]; push_cast; field_simp
    rw [h1, ofReal_mul_cpow' hx (inv_ne_zero hw0), ite_eq_left h, mul_assoc, ← Complex.exp_add]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hw0), Complex.log_inv _ harg, hlog]
    congr 1; push_cast; ring
  · have hneg : m < 0 := lt_of_le_of_ne (not_lt.1 h) hm
    have h1 : 2 * (Real.pi : ℂ) / ((m : ℂ) * w) = ((2 * Real.pi / |m| : ℝ) : ℂ) * (-w)⁻¹ := by
      rw [abs_of_neg hneg]; push_cast; field_simp
    rw [h1, ofReal_mul_cpow' hx (inv_ne_zero (neg_ne_zero.2 hw0)), ite_eq_right h, mul_one]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (inv_ne_zero (neg_ne_zero.2 hw0)), Complex.log_inv _ harg']
    congr 1; ring

/-- **The activity of the critical droplets in a half-plane.** -/
lemma Ysh_half {μ : ι → ℝ} (hμ : ∀ j, μ j ≠ 0) (A : ℂ) (β : ℝ) {w : ℂ} {s : ℝ}
    (hs : s = 1 ∧ 0 < w.im ∨ s = -1 ∧ w.im < 0) :
    Ysh μ A β w = Yl (β - (Fintype.card ι : ℝ) / 2) (CYs μ A β s) w := by
  have hw0 : w ≠ 0 := fun h => by
    rcases hs with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h, Complex.zero_im] at h1 <;> exact lt_irrefl _ h1
  have hnw : -w ≠ 0 := neg_ne_zero.2 hw0
  have hlog := log_eq_log_neg hs
  have h1 : ∏ j, (2 * Real.pi / ((μ j : ℂ) * w)) ^ (1 / 2 : ℂ) =
      (∏ j, ((2 * Real.pi / |μ j| : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        (if 0 < μ j then Complex.exp (-(Complex.I * ((s * Real.pi / 2 : ℝ) : ℂ))) else 1)) *
          Complex.exp (-(Complex.log (-w) / 2)) ^ Fintype.card ι := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => root_half (hμ j) hs
  have h2 : w ^ (β : ℂ) = Complex.exp (Complex.I * ((s * Real.pi * β : ℝ) : ℂ)) * Complex.exp (Complex.log (-w) * β) := by
    rw [Complex.cpow_def_of_ne_zero hw0, hlog, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h3 : (-w) ^ (((β - (Fintype.card ι : ℝ) / 2 : ℝ)) : ℂ) =
      Complex.exp (Complex.log (-w) * β) * Complex.exp (-(Complex.log (-w) / 2)) ^ Fintype.card ι := by
    rw [Complex.cpow_def_of_ne_zero hnw, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [Ysh, Yl, CYs, h1, h2, h3]; ring

end HalfPlanes

end

section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal InnerProductSpace

/-! ## 5. Products of intervals as test functions -/

section Intervals

/-- The waves of two steps together. -/
lemma sum_elim_waves {ι : Type} [Fintype ι] (c : ι → ℂ) (k : ι → ℝ) (α β y : ℝ) :
    ∑ i, Sum.elim (fun i => c i * Complex.exp (Complex.I * (k i * ((-α : ℝ) : ℂ))))
        (fun i => -(c i * Complex.exp (Complex.I * (k i * ((-β : ℝ) : ℂ))))) i *
          Complex.exp (Complex.I * ((Sum.elim k k i : ℝ) * (y : ℂ))) =
      ∑ i, c i * Complex.exp (Complex.I * (k i * ((y - α : ℝ) : ℂ))) -
        ∑ i, c i * Complex.exp (Complex.I * (k i * ((y - β : ℝ) : ℂ))) := by
  have h1 : ∀ (i : ι) (x : ℝ), Complex.exp (Complex.I * (k i * ((-x : ℝ) : ℂ))) * Complex.exp (Complex.I * (k i * (y : ℂ))) =
      Complex.exp (Complex.I * (k i * ((y - x : ℝ) : ℂ))) := fun i x => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [Sum.elim_inl, Sum.elim_inl, mul_assoc, h1]
  · rw [Sum.elim_inr, Sum.elim_inr, neg_mul, mul_assoc, h1]

/-- **The indicator function of an interval** is a finite sum of plane waves of logarithmic total weight, up to a small
error and outside a small set. -/
lemma interval_waves {J : Set ℝ} (hJ : J.OrdConnected) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 4) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → ℂ) (k : κ → ℝ) (S : Set ℝ), MeasurableSet S ∧ volume S ≠ ∞ ∧
      volume.real S ≤ 32 * η ∧ ∑ i, ‖c i‖ ≤ 6 + 4 * Real.log (1 / η) ∧ ∀ y : ℝ, |y| ≤ 1 → y ∉ S →
        ‖J.indicator (fun _ => (1 : ℂ)) y - ∑ i, c i * Complex.exp (Complex.I * (k i * y))‖ ≤ 2 * η := by
  have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  set K := J ∩ Icc (-1) 1 with hK
  rcases K.eq_empty_or_nonempty with h | hne
  · refine ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, ∅, MeasurableSet.empty, by simp,
      by rw [measureReal_empty]; positivity, by rw [Finset.univ_eq_empty, Finset.sum_empty]; positivity, fun y hy _ => ?_⟩
    have h2 : y ∉ J := fun h3 => by
      have h4 : y ∈ K := ⟨h3, abs_le.1 hy⟩
      rw [h] at h4; exact h4
    rw [indicator_of_notMem h2, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, norm_zero]; positivity
  have hKc : K.OrdConnected := hJ.inter ordConnected_Icc
  have hbb : BddBelow K := ⟨-1, fun x hx => hx.2.1⟩
  have hba : BddAbove K := ⟨1, fun x hx => hx.2.2⟩
  set α := sInf K with hα
  set β := sSup K with hβ
  have g1 : -1 ≤ α := le_csInf hne fun x hx => hx.2.1
  have g2 : β ≤ 1 := csSup_le hne fun x hx => hx.2.2
  have g3 : α ≤ β := csInf_le_csSup hne hbb hba
  obtain ⟨ι, hι, c, k, hc, hst⟩ := step_waves h0 h1
  set θ : ℝ → ℂ := fun y => ((if 0 ≤ y then 1 else 0 : ℝ) : ℂ) with hθ
  refine ⟨ι ⊕ ι, inferInstance, Sum.elim (fun i => c i * Complex.exp (Complex.I * (k i * ((-α : ℝ) : ℂ))))
    (fun i => -(c i * Complex.exp (Complex.I * (k i * ((-β : ℝ) : ℂ))))), Sum.elim k k, ball α (8 * η) ∪ ball β (8 * η),
    measurableSet_ball.union measurableSet_ball, (measure_union_lt_top measure_ball_lt_top measure_ball_lt_top).ne, ?_, ?_,
    fun y hy hyS => ?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [Real.volume_real_ball (by positivity), Real.volume_real_ball (by positivity)]; linarith
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, norm_neg, norm_mul]
    have h2 : ∀ (i : ι) (x : ℝ), ‖Complex.exp (Complex.I * ((k i : ℂ) * (x : ℂ)))‖ = 1 := fun i x => by
      rw [← Complex.ofReal_mul]; exact norm_osc _
    simp only [h2, mul_one]; linarith
  · simp only [mem_union, mem_ball, Real.dist_eq, not_or, not_lt] at hyS
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    have h2 : J.indicator (fun _ => (1 : ℂ)) y = θ (y - α) - θ (y - β) := by
      have hyα : y ≠ α := fun h => by rw [h, sub_self, abs_zero] at hyS; linarith [hyS.1]
      have hyβ : y ≠ β := fun h => by rw [h, sub_self, abs_zero] at hyS; linarith [hyS.2]
      rcases lt_or_gt_of_ne hyα with h3 | h3
      · have h4 : y ∉ J := fun h5 => absurd (csInf_le hbb (show y ∈ K from ⟨h5, hy1, hy2⟩)) (not_le.2 h3)
        rw [indicator_of_notMem h4]
        simp only [hθ]
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; simp
      · rcases lt_or_gt_of_ne hyβ with h4 | h4
        · obtain ⟨u, hu, hu1⟩ := exists_lt_of_csInf_lt hne h3
          obtain ⟨v, hv, hv1⟩ := exists_lt_of_lt_csSup hne h4
          have h5 : y ∈ J := (hKc.out hu hv ⟨hu1.le, hv1.le⟩).1
          rw [indicator_of_mem h5]
          simp only [hθ]
          rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; simp
        · have h5 : y ∉ J := fun h5 => absurd (le_csSup hba (show y ∈ K from ⟨h5, hy1, hy2⟩)) (not_le.2 h4)
          rw [indicator_of_notMem h5]
          simp only [hθ]
          rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]; simp
    have h3 := hst (y - α) (by rw [abs_le]; constructor <;> linarith) hyS.1
    have h4 := hst (y - β) (by rw [abs_le]; constructor <;> linarith) hyS.2
    have h5 := sum_elim_waves c k α β y
    rw [h2, h5]
    have h6 : θ (y - α) - θ (y - β) - (∑ i, c i * Complex.exp (Complex.I * (k i * ((y - α : ℝ) : ℂ))) -
        ∑ i, c i * Complex.exp (Complex.I * (k i * ((y - β : ℝ) : ℂ)))) =
        (θ (y - α) - ∑ i, c i * Complex.exp (Complex.I * (k i * ((y - α : ℝ) : ℂ)))) -
          (θ (y - β) - ∑ i, c i * Complex.exp (Complex.I * (k i * ((y - β : ℝ) : ℂ)))) := by ring
    rw [h6]
    refine (norm_sub_le _ _).trans ?_
    simp only [hθ]; linarith

variable {ι : Type} [Fintype ι]

/-- An integral over a product of sets in the coordinates. -/
lemma integral_boxset (s : ι → Set ℝ) (hs : ∀ j, MeasurableSet (s j)) (hf : ∀ j, volume (s j) ≠ ∞) :
    Integrable (fun γ : EuclideanSpace ℝ ι => ∏ j, (s j).indicator (fun _ => (1 : ℝ)) (γ j)) ∧
      ∫ γ : EuclideanSpace ℝ ι, ∏ j, (s j).indicator (fun _ => (1 : ℝ)) (γ j) = ∏ j, volume.real (s j) := by
  have hp := PiLp.volume_preserving_toLp ι
  have he : MeasurableEmbedding (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
  have h1 : ∀ j, Integrable ((s j).indicator fun _ => (1 : ℝ)) := fun j =>
    (integrable_indicator_iff (hs j)).2 (integrableOn_const (hf j))
  have h2 : Integrable fun v : ι → ℝ => ∏ j, (s j).indicator (fun _ => (1 : ℝ)) (v j) := Integrable.fintype_prod h1
  constructor
  · rw [← hp.integrable_comp_emb he]; exact h2
  · rw [← hp.integral_comp he]
    show ∫ v : ι → ℝ, ∏ j, (s j).indicator (fun _ => (1 : ℝ)) (v j) = _
    rw [integral_fintype_prod_volume_eq_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [integral_indicator (hs j), integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]

/-- **Products of intervals.** Let `f` vanish outside the cube `|γ_j| ≤ 1`, let its modulus be at most `κ₁ Y₀`, and let its
integrals with all plane waves be at most `κ_c Y₀`. Then its integral over any product of intervals is at most `Y₀`
times `κ_c G^n + 66 n 2^n κ₁ G^(n+1) η`, where `G = 6 + 4 ln (1/η)` and `η` is any number up to `1/4`. -/
theorem interval_bound {f : EuclideanSpace ℝ ι → ℂ} (hf : Act volume f) (hsupp : ∀ γ, (∃ j, 1 < |γ j|) → f γ = 0)
    {κ₁ κc Y₀ : ℝ} (h1 : ∀ γ, ‖f γ‖ ≤ κ₁ * Y₀)
    (h2 : ∀ k : EuclideanSpace ℝ ι, ‖∫ γ, f γ * Complex.exp (Complex.I * ((⟪k, γ⟫_ℝ : ℝ) : ℂ))‖ ≤ κc * Y₀)
    {η : ℝ} (h0 : 0 < η) (h14 : η ≤ 1 / 4) (J : ι → Set ℝ) (hJ : ∀ j, (J j).OrdConnected) :
    ‖∫ γ, (∏ j, (J j).indicator (fun _ => (1 : ℂ)) (γ j)) * f γ‖ ≤
      (κc * (6 + 4 * Real.log (1 / η)) ^ Fintype.card ι + 66 * Fintype.card ι * 2 ^ Fintype.card ι * κ₁ *
        (6 + 4 * Real.log (1 / η)) ^ (Fintype.card ι + 1) * η) * Y₀ := by
  classical
  have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  set G := 6 + 4 * Real.log (1 / η) with hG
  have hG1 : 1 ≤ G := by rw [hG]; linarith
  have hG0 : 0 ≤ G := zero_le_one.trans hG1
  set n := Fintype.card ι with hn
  choose κ inst c k S hSm hSf hSv hc hap using fun j => interval_waves (hJ j) h0 h14
  have hKY : 0 ≤ κ₁ * Y₀ := (norm_nonneg _).trans (h1 0)
  have hKY' : 0 ≤ κc * Y₀ := (norm_nonneg _).trans (h2 0)
  -- the sums of waves
  set a : ι → EuclideanSpace ℝ ι → ℂ := fun j γ => (J j).indicator (fun _ => (1 : ℂ)) (γ j) with ha
  set b : ι → EuclideanSpace ℝ ι → ℂ := fun j γ => ∑ i, c j i * Complex.exp (Complex.I * (k j i * (γ j : ℂ))) with hb
  have hwave : ∀ x y : ℝ, ‖Complex.exp (Complex.I * ((x : ℂ) * (y : ℂ)))‖ = 1 := fun x y => by
    rw [← Complex.ofReal_mul]; exact norm_osc _
  have ha1 : ∀ j γ, ‖a j γ‖ ≤ 1 := fun j γ => by
    simp only [ha]
    by_cases h : γ j ∈ J j
    · rw [indicator_of_mem h, norm_one]
    · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one
  have hb1 : ∀ j γ, ‖b j γ‖ ≤ G := fun j γ => by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (hc j))
    rw [norm_mul, hwave, mul_one]
  have hcoord : ∀ j, Continuous fun γ : EuclideanSpace ℝ ι => γ j := fun j => by fun_prop
  have hbc : ∀ j, Continuous (b j) := fun j => by
    have := hcoord j
    simp only [hb]; fun_prop
  -- the main term
  have m1 : ‖∫ γ, (∏ j, b j γ) * f γ‖ ≤ G ^ n * (κc * Y₀) := by
    have e1 : ∀ γ, (∏ j, b j γ) * f γ = ∑ p : ∀ j, κ j, (∏ j, c j (p j)) *
        (f γ * Complex.exp (Complex.I * ((⟪(WithLp.toLp 2 fun j => k j (p j) : EuclideanSpace ℝ ι), γ⟫_ℝ : ℝ) : ℂ))) := by
      intro γ
      simp only [hb]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      have e2 : ∑ j, Complex.I * ((k j (p j) : ℂ) * (γ j : ℂ)) =
          Complex.I * ((⟪(WithLp.toLp 2 fun j => k j (p j) : EuclideanSpace ℝ ι), γ⟫_ℝ : ℝ) : ℂ) := by
        rw [← Finset.mul_sum, PiLp.inner_apply, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_comm]
      rw [e2]; ring
    have e3 : ∀ p : ∀ j, κ j, Integrable fun γ => (∏ j, c j (p j)) *
        (f γ * Complex.exp (Complex.I * ((⟪(WithLp.toLp 2 fun j => k j (p j) : EuclideanSpace ℝ ι), γ⟫_ℝ : ℝ) : ℂ))) := by
      intro p
      refine (hf.int.mul_bdd (c := 1) ?_ (Eventually.of_forall fun γ => (norm_osc _).le)).const_mul _
      have : Continuous fun γ : EuclideanSpace ℝ ι => Complex.exp (Complex.I *
          ((⟪(WithLp.toLp 2 fun j => k j (p j) : EuclideanSpace ℝ ι), γ⟫_ℝ : ℝ) : ℂ)) := by
        have : Continuous fun γ : EuclideanSpace ℝ ι => ⟪(WithLp.toLp 2 fun j => k j (p j) : EuclideanSpace ℝ ι), γ⟫_ℝ :=
          continuous_const.inner continuous_id
        fun_prop
      exact this.aestronglyMeasurable
    simp only [e1]
    rw [integral_finsetSum _ fun p _ => e3 p]
    calc _ ≤ ∑ p : ∀ j, κ j, (∏ j, ‖c j (p j)‖) * (κc * Y₀) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          rw [integral_const_mul, norm_mul, norm_prod]
          exact mul_le_mul_of_nonneg_left (h2 _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = (∏ j, ∑ i, ‖c j i‖) * (κc * Y₀) := by
          rw [← Finset.sum_mul, Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ ≤ G ^ n * (κc * Y₀) := by
          refine mul_le_mul_of_nonneg_right ?_ hKY'
          refine (Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun j _ => hc j).trans ?_
          rw [Finset.prod_const, Finset.card_univ]
  -- the error
  set Q : Set ℝ := Icc (-1) 1 with hQ
  have hQv : volume.real Q = 2 := by rw [hQ, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have hQf : volume Q ≠ ∞ := by rw [hQ, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  obtain ⟨i1, v1⟩ := integral_boxset (ι := ι) (fun _ => Q) (fun _ => measurableSet_Icc) fun _ => hQf
  have hslab : ∀ j, Integrable (fun γ : EuclideanSpace ℝ ι => ∏ i, (if i = j then S j else Q).indicator (fun _ => (1 : ℝ)) (γ i)) ∧
      ∫ γ : EuclideanSpace ℝ ι, ∏ i, (if i = j then S j else Q).indicator (fun _ => (1 : ℝ)) (γ i) ≤ 2 ^ n * (32 * η) := by
    intro j
    obtain ⟨i2, v2⟩ := integral_boxset (ι := ι) (fun i => if i = j then S j else Q)
      (fun i => by split_ifs; exacts [hSm j, measurableSet_Icc]) (fun i => by split_ifs; exacts [hSf j, hQf])
    refine ⟨i2, ?_⟩
    rw [v2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl]
    have e1 : ∏ i ∈ Finset.univ.erase j, volume.real (if i = j then S j else Q) ≤ 2 ^ n := by
      have e2 : ∏ i ∈ Finset.univ.erase j, volume.real (if i = j then S j else Q) = ∏ _i ∈ Finset.univ.erase j, (2 : ℝ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hi), hQv]
      rw [e2, Finset.prod_const]
      exact pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card (Finset.erase_subset _ _)).trans (by rw [Finset.card_univ]))
    calc _ ≤ 32 * η * 2 ^ n := mul_le_mul (hSv j) e1 (Finset.prod_nonneg fun _ _ => measureReal_nonneg) (by positivity)
      _ = _ := by ring
  set maj : EuclideanSpace ℝ ι → ℝ := fun γ => κ₁ * Y₀ * (G ^ n * ∑ j, (2 * η * ∏ i, Q.indicator (fun _ => (1 : ℝ)) (γ i) +
    (1 + G) * ∏ i, (if i = j then S j else Q).indicator (fun _ => (1 : ℝ)) (γ i))) with hmaj
  have imaj : Integrable maj := by
    refine (Integrable.const_mul ?_ _).const_mul _
    exact integrable_finsetSum _ fun j _ => (i1.const_mul _).add ((hslab j).1.const_mul _)
  have hptw : ∀ γ, ‖(∏ j, a j γ) * f γ - (∏ j, b j γ) * f γ‖ ≤ maj γ := by
    intro γ
    have hnn : ∀ (s : ι → Set ℝ), 0 ≤ ∏ i, (s i).indicator (fun _ => (1 : ℝ)) (γ i) := fun s =>
      Finset.prod_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
    have hS0 : 0 ≤ ∑ j, (2 * η * ∏ i, Q.indicator (fun _ => (1 : ℝ)) (γ i) +
        (1 + G) * ∏ i, (if i = j then S j else Q).indicator (fun _ => (1 : ℝ)) (γ i)) :=
      Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (by positivity) (hnn fun _ => Q))
        (mul_nonneg (by positivity) (hnn fun i => if i = j then S j else Q))
    by_cases hγ : ∃ j, 1 < |γ j|
    · rw [hsupp γ hγ, mul_zero, mul_zero, sub_zero, norm_zero]
      exact mul_nonneg hKY (mul_nonneg (by positivity) hS0)
    push Not at hγ
    have hγQ : ∀ i, γ i ∈ Q := fun i => abs_le.1 (hγ i)
    have e1 : ∏ i, Q.indicator (fun _ => (1 : ℝ)) (γ i) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [indicator_of_mem (hγQ i)]
    rw [← sub_mul, norm_mul, mul_comm]
    refine mul_le_mul (h1 γ) ?_ (norm_nonneg _) hKY
    have e2 := prod_diff_le Finset.univ hG1 (fun j => ha1 j γ) (fun j => hb1 j γ)
    rw [Finset.card_univ, ← hn] at e2
    refine e2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
    rw [e1, mul_one]
    by_cases hS : γ j ∈ S j
    · have e3 : ∏ i, (if i = j then S j else Q).indicator (fun _ => (1 : ℝ)) (γ i) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hij : i = j
        · rw [ite_eq_left hij, hij, indicator_of_mem hS]
        · rw [ite_eq_right hij, indicator_of_mem (hγQ i)]
      rw [e3, mul_one]
      have := norm_sub_le (a j γ) (b j γ)
      linarith [ha1 j γ, hb1 j γ]
    · have e3 := hap j (γ j) (hγ j) hS
      have e4 := mul_nonneg (show 0 ≤ 1 + G by positivity) (hnn fun i => if i = j then S j else Q)
      exact e3.trans (le_add_of_nonneg_right e4)
  have hmajle : ∫ γ, maj γ ≤ 66 * n * 2 ^ n * κ₁ * G ^ (n + 1) * η * Y₀ := by
    simp only [hmaj]
    have e0 : ∫ γ : EuclideanSpace ℝ ι, ∑ j, (2 * η * ∏ i, Q.indicator (fun _ => (1 : ℝ)) (γ i) +
        (1 + G) * ∏ i, (if i = j then S j else Q).indicator (fun _ => (1 : ℝ)) (γ i)) =
        ∑ j, ∫ γ : EuclideanSpace ℝ ι, (2 * η * ∏ i, Q.indicator (fun _ => (1 : ℝ)) (γ i) +
          (1 + G) * ∏ i, (if i = j then S j else Q).indicator (fun _ => (1 : ℝ)) (γ i)) :=
      integral_finsetSum _ fun j _ => (i1.const_mul _).add ((hslab j).1.const_mul _)
    rw [integral_const_mul, integral_const_mul, e0]
    have e1 : ∀ j ∈ Finset.univ, ∫ γ : EuclideanSpace ℝ ι, (2 * η * ∏ i, Q.indicator (fun _ => (1 : ℝ)) (γ i) +
        (1 + G) * ∏ i, (if i = j then S j else Q).indicator (fun _ => (1 : ℝ)) (γ i)) ≤ 66 * G * 2 ^ n * η := by
      intro j _
      rw [integral_add (i1.const_mul _) ((hslab j).1.const_mul _), integral_const_mul, integral_const_mul, v1,
        Finset.prod_const, Finset.card_univ, hQv, ← hn]
      calc _ ≤ 2 * η * 2 ^ n + (1 + G) * (2 ^ n * (32 * η)) := by
            have := (hslab j).2; gcongr
        _ = (2 + 32 * (1 + G)) * 2 ^ n * η := by ring
        _ ≤ _ := by gcongr; linarith
    calc _ ≤ κ₁ * Y₀ * (G ^ n * ∑ _j : ι, 66 * G * 2 ^ n * η) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum e1) (by positivity)) hKY
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, ← hn, nsmul_eq_mul]; ring
  have ib : Integrable fun γ => (∏ j, b j γ) * f γ := by
    refine hf.int.bdd_mul (c := G ^ n) (continuous_finsetProd _ fun j _ => hbc j).aestronglyMeasurable
      (Eventually.of_forall fun γ => ?_)
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hb1 j γ).trans (by
      rw [Finset.prod_const, Finset.card_univ])
  have ham : AEStronglyMeasurable (fun γ => ∏ j, a j γ) (volume : Measure (EuclideanSpace ℝ ι)) := by
    refine Measurable.aestronglyMeasurable (Finset.measurable_prod _ fun j _ => ?_)
    exact (measurable_const.indicator (hJ j).measurableSet).comp (hcoord j).measurable
  have ia : Integrable fun γ => (∏ j, a j γ) * f γ := by
    refine hf.int.bdd_mul (c := 1) ham (Eventually.of_forall fun γ => ?_)
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ha1 j γ
  have e1 : ∫ γ, (∏ j, a j γ) * f γ = (∫ γ, (∏ j, b j γ) * f γ) + ∫ γ, ((∏ j, a j γ) * f γ - (∏ j, b j γ) * f γ) := by
    rw [integral_sub ia ib]; ring
  show ‖∫ γ, (∏ j, a j γ) * f γ‖ ≤ _
  rw [e1]
  calc _ ≤ G ^ n * (κc * Y₀) + 66 * n * 2 ^ n * κ₁ * G ^ (n + 1) * η * Y₀ :=
        (norm_add_le _ _).trans (add_le_add m1 ((norm_integral_le_of_norm_le imaj (Eventually.of_forall hptw)).trans hmajle))
    _ = _ := by ring

end Intervals

end

section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal InnerProductSpace Pointwise

/-! ## 6. Bodies given as sets -/

section Bodies

variable {E P : Type} [NormedAddCommGroup E] [MeasureSpace E] [MeasurableSpace P]

/-- **The partition function of bodies `x + K(γ)`** with the weights `f(γ)` of the labels and the overall activity `z`:
the sum over `N` of `z^N / N!` times the integral over the positions in `Λ` and over the labels, of the product of the
weights, over the configurations in which no two bodies overlap. Two bodies overlap if their intersection has a positive
volume. -/
noncomputable def XiK (ν : Measure P) (K : P → Set E) (f : P → ℂ) (Λ : Set E) (z : ℂ) : ℂ :=
  Z ((volume : Measure E).prod ν) (fun X X' => 0 < volume ((X.1 +ᵥ K X.2) ∩ (X'.1 +ᵥ K X'.2)))
    fun X => z * (ind Λ X.1 * f X.2)

/-- The rule of overlap matters only where the weights do not vanish. -/
lemma Z_congr_rel {𝒳 : Type} [MeasurableSpace 𝒳] (μ : Measure 𝒳) {o o' : 𝒳 → 𝒳 → Prop} {H : 𝒳 → ℂ} {A : Set 𝒳}
    (hH : ∀ X, X ∉ A → H X = 0) (ho : ∀ X ∈ A, ∀ Y ∈ A, (o X Y ↔ o' X Y)) : Z μ o H = Z μ o' H := by
  classical
  have h1 : ∀ (k : ℕ) (x : Fin k → 𝒳), wt o H x = wt o' H x := by
    intro k x
    by_cases hx : ∀ i, x i ∈ A
    · have h2 : Compat o x ↔ Compat o' x := by
        refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => not_congr (ho _ (hx i) _ (hx j))
      rw [wt, wt]
      by_cases h3 : Compat o x
      · rw [ite_eq_left h3, ite_eq_left (h2.1 h3)]
      · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (h2.2 h4)]
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      have h2 : ∏ i, H (x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hH _ hi)
      rw [wt, wt, h2]; simp
  have h2 : ∀ k, cfg μ o H k = cfg μ o' H k := fun k => integral_congr_ae (Eventually.of_forall fun x => h1 k x)
  rw [Z, Z]; simp only [h2]

/-- A model with main bodies only describes these bodies if its rule of overlap is the one of the sets. -/
lemma ZZ_eq_XiK (ν : Measure P) {M : Model E P} {K : P → Set E} (h2 : ∀ p, M.f₂ p = 0) (h1 : ∀ p, p ∉ M.main → M.f₁ p = 0)
    (ho : ∀ x x' p p', p ∈ M.main → p' ∈ M.main → (M.o (x, p) (x', p') ↔ 0 < volume ((x +ᵥ K p) ∩ (x' +ᵥ K p'))))
    (Λ : Set E) (z : ℂ) : ZZ M ν Λ z = XiK ν K M.f₁ Λ z := by
  have h3 : act₀ M Λ z = fun X => z * (ind Λ X.1 * M.f₁ X.2) := by
    funext X; rw [act₀, h2, add_zero]
  rw [ZZ, XiK, h3]
  refine Z_congr_rel _ (A := {X | X.2 ∈ M.main}) (fun X hX => ?_) fun X hX Y hY => ?_
  · rw [h1 X.2 hX, mul_zero, mul_zero]
  · exact ho X.1 Y.1 X.2 Y.2 hX hY

end Bodies

/-! ### Boxes -/

section Boxes

variable {ι : Type} [Fintype ι]

/-- **The box** `∏ [0, 1 + γ_j)`. -/
def boxK (γ : EuclideanSpace ℝ ι) : Set (ι → ℝ) := Set.univ.pi fun j => Ico 0 (1 + γ j)

/-- The rule of overlap for boxes at `x` and `x'`. -/
def boxOv (X X' : (ι → ℝ) × EuclideanSpace ℝ ι) : Prop :=
  ∀ j, X.1 j < X'.1 j + (1 + X'.2 j) ∧ X'.1 j < X.1 j + (1 + X.2 j)

/-- Two boxes with positive sides have an intersection of positive volume if and only if `boxOv` holds. -/
lemma box_overlap {γ γ' : EuclideanSpace ℝ ι} (h : ∀ j, 0 < 1 + γ j) (h' : ∀ j, 0 < 1 + γ' j) (x x' : ι → ℝ) :
    boxOv (x, γ) (x', γ') ↔ 0 < volume ((x +ᵥ boxK γ) ∩ (x' +ᵥ boxK γ')) := by
  have h1 : ∀ (y : ι → ℝ) (δ : EuclideanSpace ℝ ι), y +ᵥ boxK δ = Set.univ.pi fun j => Ico (y j) (y j + (1 + δ j)) := by
    intro y δ
    ext u
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, boxK, Set.mem_pi, Set.mem_univ, true_implies, vadd_eq_add,
      Pi.add_apply, Pi.neg_apply, mem_Ico]
    refine forall_congr' fun j => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have h2 : (x +ᵥ boxK γ) ∩ (x' +ᵥ boxK γ') = Set.univ.pi fun j =>
      Ico (max (x j) (x' j)) (min (x j + (1 + γ j)) (x' j + (1 + γ' j))) := by
    rw [h1, h1, ← Set.pi_inter_distrib]
    refine Set.pi_congr rfl fun j _ => ?_
    rw [Ico_inter_Ico]
  rw [h2, volume_pi_pi]
  simp only [Real.volume_Ico]
  rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  refine forall_congr' fun j => ?_
  simp only [Finset.mem_univ, true_implies, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  rw [max_lt_iff, lt_min_iff, lt_min_iff]
  constructor
  · intro ⟨h3, h4⟩
    exact ⟨⟨by linarith [h j], h3⟩, ⟨h4, by linarith [h' j]⟩⟩
  · intro ⟨⟨_, h3⟩, ⟨h4, _⟩⟩
    exact ⟨h3, h4⟩

/-- **The gas of boxes** with the weights `f`. The test functions are the indicator functions of products of intervals. -/
noncomputable def boxM (ε : ℝ) (f : EuclideanSpace ℝ ι → ℂ) : Model (ι → ℝ) (EuclideanSpace ℝ ι) where
  o := fun X X' => (∀ j, |X.2 j| ≤ ε) ∧ (∀ j, |X'.2 j| ≤ ε) ∧ boxOv X X'
  rad := fun _ => 1
  main := {γ | ∀ j, |γ j| ≤ ε}
  f₁ := f
  f₂ := fun _ => 0
  test := {φ | ∃ (c : ℂ) (J : ι → Set ℝ), ‖c‖ ≤ 1 ∧ (∀ j, (J j).OrdConnected) ∧
    φ = fun γ => c * ∏ j, (J j).indicator (fun _ => (1 : ℂ)) (γ j)}

/-- A product of indicator functions. -/
lemma prod_indicator (J : ι → Set ℝ) (γ : EuclideanSpace ℝ ι) [Decidable (∀ j, γ j ∈ J j)] :
    ∏ j, (J j).indicator (fun _ => (1 : ℂ)) (γ j) = if ∀ j, γ j ∈ J j then 1 else 0 := by
  by_cases h : ∀ j, γ j ∈ J j
  · rw [ite_eq_left h]; exact Finset.prod_eq_one fun j _ => indicator_of_mem (h j) _
  · rw [ite_eq_right h]; push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)

/-- **The overlap of boxes with nearly unit sides is a product** of a test function of one label and one of the other:
each condition concerns one side of one of the boxes. -/
lemma box_product {ε : ℝ} (hε : ε ≤ 1 / 10) (x x' : ι → ℝ) {γ γ' : EuclideanSpace ℝ ι} (h : ∀ j, |γ j| ≤ ε)
    (h' : ∀ j, |γ' j| ≤ ε) (f : EuclideanSpace ℝ ι → ℂ) : ((ov (boxM ε f).o (x, γ) (x', γ') : ℝ) : ℂ) =
      (∏ j, (if x j ≤ x' j then Ioi (x' j - x j - 1) else univ).indicator (fun _ => (1 : ℂ)) (γ j)) *
        ∏ j, (if x j ≤ x' j then univ else Ioi (x j - x' j - 1)).indicator (fun _ => (1 : ℂ)) (γ' j) := by
  classical
  have h1 : (boxM ε f).o (x, γ) (x', γ') ↔ (∀ j, γ j ∈ (if x j ≤ x' j then Ioi (x' j - x j - 1) else univ)) ∧
      ∀ j, γ' j ∈ (if x j ≤ x' j then univ else Ioi (x j - x' j - 1)) := by
    have e1 : (boxM ε f).o (x, γ) (x', γ') ↔ boxOv (x, γ) (x', γ') := ⟨fun h2 => h2.2.2, fun h2 => ⟨h, h', h2⟩⟩
    rw [e1, ← forall_and]
    refine forall_congr' fun j => ?_
    have g1 := abs_le.1 (h j)
    have g2 := abs_le.1 (h' j)
    show x j < x' j + (1 + γ' j) ∧ x' j < x j + (1 + γ j) ↔ _
    by_cases hj : x j ≤ x' j
    · rw [ite_eq_left hj, ite_eq_left hj, mem_Ioi]
      exact ⟨fun h2 => ⟨by linarith [h2.2], mem_univ _⟩, fun h2 => ⟨by linarith [g2.1], by linarith [h2.1]⟩⟩
    · rw [ite_eq_right hj, ite_eq_right hj, mem_Ioi]
      rw [not_le] at hj
      exact ⟨fun h2 => ⟨mem_univ _, by linarith [h2.1]⟩, fun h2 => ⟨by linarith [h2.2], by linarith [g1.1]⟩⟩
  rw [prod_indicator, prod_indicator]
  by_cases h2 : (boxM ε f).o (x, γ) (x', γ')
  · obtain ⟨h3, h4⟩ := h1.1 h2
    rw [ov_of h2, ite_eq_left h3, ite_eq_left h4]; simp
  · rw [ov_of_not h2]
    by_cases h3 : ∀ j, γ j ∈ (if x j ≤ x' j then Ioi (x' j - x j - 1) else univ)
    · have h4 : ¬ ∀ j, γ' j ∈ (if x j ≤ x' j then univ else Ioi (x j - x' j - 1)) := fun h4 => h2 (h1.2 ⟨h3, h4⟩)
      rw [ite_eq_right h4]; simp
    · rw [ite_eq_right h3]; simp

lemma measurable_boxTest (c : ℂ) {J : ι → Set ℝ} (hJ : ∀ j, (J j).OrdConnected) :
    Measurable fun γ : EuclideanSpace ℝ ι => c * ∏ j, (J j).indicator (fun _ => (1 : ℂ)) (γ j) := by
  refine (Finset.measurable_prod _ fun j _ => ?_).const_mul c
  have h1 : Continuous fun γ : EuclideanSpace ℝ ι => γ j := by fun_prop
  exact (measurable_const.indicator (hJ j).measurableSet).comp h1.measurable

/-- **Boxes satisfy the assumptions of the general theorem** if the integrals over products of intervals show the
cancellation. The overlap is exactly a product, so that `G = 1` and the remainder vanishes. -/
theorem box_hyp {f : EuclideanSpace ℝ ι → ℂ} (hf : Act volume f) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 10)
    (hsupp : ∀ γ, (∃ j, ε < |γ j|) → f γ = 0) {κ₀ : ℝ} (hκ : 1 ≤ κ₀)
    (hint : ∀ J : ι → Set ℝ, (∀ j, (J j).OrdConnected) →
      ‖∫ γ, (∏ j, (J j).indicator (fun _ => (1 : ℂ)) (γ j)) * f γ‖ ≤ κ₀ * ‖∫ γ, f γ‖) :
    (boxM ε f).Hyp volume ‖∫ γ, f γ‖ κ₀ ε 1 := by
  have hmain : ∀ γ, γ ∉ (boxM ε f).main → f γ = 0 := fun γ hγ => hsupp γ (by
    by_contra h; push Not at h; exact hγ h)
  have hdist : ∀ x γ x' γ', (boxM ε f).o (x, γ) (x', γ') → dist x x' ≤ 1 + ε := fun x γ x' γ' h => by
    refine (dist_pi_le_iff (by linarith)).2 fun j => ?_
    have g1 := abs_le.1 (h.1 j)
    have g2 := abs_le.1 (h.2.1 j)
    obtain ⟨g3, g4⟩ := h.2.2 j
    simp only at g1 g2 g3 g4
    rw [Real.dist_eq, abs_le]; constructor <;> linarith
  have hcoord : ∀ j, Measurable fun γ : EuclideanSpace ℝ ι => γ j := fun j => by
    have : Continuous fun γ : EuclideanSpace ℝ ι => γ j := by fun_prop
    exact this.measurable
  have hrem : ∀ x x' γ γ', γ ∈ (boxM ε f).main → ‖((ov (boxM ε f).o (x, γ) (x', γ') : ℝ) : ℂ) - ∑ _i : Unit, (1 : ℂ) *
      (∏ j, (if x j ≤ x' j then Ioi (x' j - x j - 1) else univ).indicator (fun _ => (1 : ℂ)) (γ j)) *
        ∏ j, (if x j ≤ x' j then univ else Ioi (x j - x' j - 1)).indicator (fun _ => (1 : ℂ)) (γ' j)‖ * ‖f γ'‖ = 0 := by
    intro x x' γ γ' hγ
    by_cases hγ' : γ' ∈ (boxM ε f).main
    · rw [box_product h1 x x' hγ hγ' f]; simp
    · rw [hmain γ' hγ', norm_zero, mul_zero]
  have hrem' : ∀ x x' γ γ', γ' ∈ (boxM ε f).main → ‖((ov (boxM ε f).o (x, γ) (x', γ') : ℝ) : ℂ) - ∑ _i : Unit, (1 : ℂ) *
      (∏ j, (if x j ≤ x' j then Ioi (x' j - x j - 1) else univ).indicator (fun _ => (1 : ℂ)) (γ j)) *
        ∏ j, (if x j ≤ x' j then univ else Ioi (x j - x' j - 1)).indicator (fun _ => (1 : ℂ)) (γ' j)‖ * ‖f γ‖ = 0 := by
    intro x x' γ γ' hγ'
    by_cases hγ : γ ∈ (boxM ε f).main
    · rw [box_product h1 x x' hγ hγ' f]; simp
    · rw [hmain γ hγ, norm_zero, mul_zero]
  exact {
    ρ0 := norm_nonneg _
    κ1 := hκ
    ε0 := h0
    ε1 := h1
    G0 := zero_le_one
    symm := fun X Y h => ⟨h.2.1, h.1, fun j => ⟨(h.2.2 j).2, (h.2.2 j).1⟩⟩
    meas_o := by
      have e1 : ∀ j, Measurable fun p : ((ι → ℝ) × EuclideanSpace ℝ ι) × ((ι → ℝ) × EuclideanSpace ℝ ι) => p.1.2 j := fun j =>
        (hcoord j).comp measurable_fst.snd
      have e2 : ∀ j, Measurable fun p : ((ι → ℝ) × EuclideanSpace ℝ ι) × ((ι → ℝ) × EuclideanSpace ℝ ι) => p.2.2 j := fun j =>
        (hcoord j).comp measurable_snd.snd
      have e3 : ∀ j, Measurable fun p : ((ι → ℝ) × EuclideanSpace ℝ ι) × ((ι → ℝ) × EuclideanSpace ℝ ι) => p.1.1 j := fun j =>
        (measurable_pi_apply j).comp measurable_fst.fst
      have e4 : ∀ j, Measurable fun p : ((ι → ℝ) × EuclideanSpace ℝ ι) × ((ι → ℝ) × EuclideanSpace ℝ ι) => p.2.1 j := fun j =>
        (measurable_pi_apply j).comp measurable_snd.fst
      have e5 : {p : ((ι → ℝ) × EuclideanSpace ℝ ι) × ((ι → ℝ) × EuclideanSpace ℝ ι) | (boxM ε f).o p.1 p.2} =
          (⋂ j, {p | |p.1.2 j| ≤ ε}) ∩ ((⋂ j, {p | |p.2.2 j| ≤ ε}) ∩
            ⋂ j, ({p | p.1.1 j < p.2.1 j + (1 + p.2.2 j)} ∩ {p | p.2.1 j < p.1.1 j + (1 + p.1.2 j)})) := by
        ext p; simp [boxM, boxOv]
      rw [e5]
      refine (MeasurableSet.iInter fun j => measurableSet_le (e1 j).abs measurable_const).inter
        ((MeasurableSet.iInter fun j => measurableSet_le (e2 j).abs measurable_const).inter
          (MeasurableSet.iInter fun j => (measurableSet_lt (e3 j) ((e4 j).add ((e2 j).const_add 1))).inter
            (measurableSet_lt (e4 j) ((e3 j).add ((e1 j).const_add 1)))))
    rad_nonneg := fun _ => zero_le_one
    rad_meas := measurable_const
    rad_main := fun _ _ => le_rfl
    range := fun x γ x' γ' h => by
      have := hdist x γ x' γ' h
      show dist x x' ≤ 1 + 1
      linarith
    core := fun γ hγ γ' hγ' x x' h => ⟨hγ, hγ', fun j => by
      have g1 := abs_le.1 (hγ j)
      have g2 := abs_le.1 (hγ' j)
      have g3 := (dist_pi_lt_iff (by linarith)).1 h j
      rw [Real.dist_eq, abs_lt] at g3
      show x j < x' j + (1 + γ' j) ∧ x' j < x j + (1 + γ j)
      constructor <;> linarith [g3.1, g3.2, g1.1, g2.1]⟩
    shell := fun γ _ γ' _ x x' h => hdist x γ x' γ' h
    act₁ := hf
    main_meas := by
      have e1 : (boxM ε f).main = ⋂ j, {γ : EuclideanSpace ℝ ι | |γ j| ≤ ε} := by ext γ; simp [boxM]
      rw [e1]; exact MeasurableSet.iInter fun j => measurableSet_le (hcoord j).abs measurable_const
    supp₁ := hmain
    act₂ := ⟨measurable_const, integrable_zero _ _ _⟩
    supp₂ := fun _ _ => rfl
    test_meas := fun φ hφ => by
      obtain ⟨c, J, _, hJ, rfl⟩ := hφ
      exact measurable_boxTest c hJ
    test_norm := fun φ hφ γ => by
      obtain ⟨c, J, hc, _, rfl⟩ := hφ
      rw [norm_mul, norm_prod]
      refine mul_le_one_aux hc (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun j _ => ?_)
      by_cases h : γ j ∈ J j
      · rw [indicator_of_mem h, norm_one]
      · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one
    test_one := ⟨1, fun _ => univ, by simp, fun _ => ordConnected_univ, by funext γ; simp⟩
    test_mul := fun φ hφ φ' hφ' => by
      obtain ⟨c, J, hc, hJ, rfl⟩ := hφ
      obtain ⟨c', J', hc', hJ', rfl⟩ := hφ'
      refine ⟨c * c', fun j => J j ∩ J' j, by rw [norm_mul]; exact mul_le_one_aux hc (norm_nonneg _) hc',
        fun j => (hJ j).inter (hJ' j), ?_⟩
      funext γ
      have e1 : ∏ j, (J j ∩ J' j).indicator (fun _ => (1 : ℂ)) (γ j) =
          (∏ j, (J j).indicator (fun _ => (1 : ℂ)) (γ j)) * ∏ j, (J' j).indicator (fun _ => (1 : ℂ)) (γ j) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases h : γ j ∈ J j <;> by_cases h' : γ j ∈ J' j <;> simp [h, h']
      rw [e1]; ring
    test_ov := fun x X hX => ⟨0, fun _ => univ, by simp, fun _ => ordConnected_univ, by
      funext γ
      rw [ov_of_not fun h : (boxM ε f).o (x, γ) X => hX h.2.1]; simp⟩
    test_no := fun x X hX => ⟨1, fun _ => univ, by simp, fun _ => ordConnected_univ, by
      funext γ
      rw [ov_of_not fun h : (boxM ε f).o (x, γ) X => hX h.2.1]; simp⟩
    int_le := le_rfl
    test_int := fun φ hφ => by
      obtain ⟨c, J, hc, hJ, rfl⟩ := hφ
      show ‖∫ γ, c * (∏ j, (J j).indicator (fun _ => (1 : ℂ)) (γ j)) * f γ‖ ≤ _
      simp only [mul_assoc c]
      rw [integral_const_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hint J hJ)
    split := fun x x' _ => by
      refine ⟨Unit, inferInstance, fun _ => 1,
        fun _ γ => ∏ j, (if x j ≤ x' j then Ioi (x' j - x j - 1) else univ).indicator (fun _ => (1 : ℂ)) (γ j),
        fun _ γ' => ∏ j, (if x j ≤ x' j then univ else Ioi (x j - x' j - 1)).indicator (fun _ => (1 : ℂ)) (γ' j),
        fun _ => ⟨1, _, by simp, fun j => ?_, by funext γ; rw [one_mul]⟩,
        fun _ => ⟨1, _, by simp, fun j => ?_, by funext γ; rw [one_mul]⟩, by simp, fun γ hγ => ?_, fun γ' hγ' => ?_, ?_⟩
      · split_ifs
        · exact ordConnected_Ioi
        · exact ordConnected_univ
      · split_ifs
        · exact ordConnected_univ
        · exact ordConnected_Ioi
      · have e1 := fun γ' => hrem x x' γ γ' hγ
        show ∫ γ', _ * ‖f γ'‖ ≤ _
        simp only [e1, integral_zero]; exact norm_nonneg _
      · have e1 := fun γ => hrem' x x' γ γ' hγ'
        show ∫ γ, _ * ‖f γ‖ ≤ _
        simp only [e1, integral_zero]; exact norm_nonneg _
      · have e1 : ∀ r : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ‖((ov (boxM ε f).o (x, r.1) (x', r.2) : ℝ) : ℂ) -
            ∑ _i : Unit, (1 : ℂ) *
              (∏ j, (if x j ≤ x' j then Ioi (x' j - x j - 1) else univ).indicator (fun _ => (1 : ℂ)) (r.1 j)) *
                ∏ j, (if x j ≤ x' j then univ else Ioi (x j - x' j - 1)).indicator (fun _ => (1 : ℂ)) (r.2 j)‖ *
              (‖f r.1‖ * ‖f r.2‖) = 0 := fun r => by
          by_cases h : r.1 ∈ (boxM ε f).main
          · rw [mul_comm ‖f r.1‖, ← mul_assoc, hrem x x' r.1 r.2 h, zero_mul]
          · rw [hmain r.1 h, norm_zero, zero_mul, mul_zero]
        show ∫ r : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, _ * (‖f r.1‖ * ‖f r.2‖) ∂_ ≤ _
        simp only [e1, integral_zero]; positivity }

/-- **The partition function of the boxes** is the one of the model. -/
lemma ZZ_box {f : EuclideanSpace ℝ ι → ℂ} {ε : ℝ} (h1 : ε ≤ 1 / 10) (hsupp : ∀ γ, (∃ j, ε < |γ j|) → f γ = 0)
    (Λ : Set (ι → ℝ)) (z : ℂ) : ZZ (boxM ε f) volume Λ z = XiK volume boxK f Λ z := by
  refine ZZ_eq_XiK volume (M := boxM ε f) (fun _ => rfl) (fun γ hγ => hsupp γ (by
    by_contra h; push Not at h; exact hγ h)) (fun x x' γ γ' hγ hγ' => ?_) Λ z
  have g : ∀ {δ : EuclideanSpace ℝ ι}, δ ∈ (boxM ε f).main → ∀ j, 0 < 1 + δ j := fun hδ j => by
    have := abs_le.1 (hδ j); linarith
  rw [← box_overlap (g hγ) (g hγ')]
  exact ⟨fun h => h.2.2, fun h => ⟨hγ, hγ', h⟩⟩

end Boxes

end

section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal InnerProductSpace ContDiff

/-! ## 7. Boxes near a saddle point -/

/-- **A gas of droplets of fluctuating shape near a saddle point.** The shapes are the sets `K(γ)`, and `M ε f` is the model
for the weights `f` in the window of width `ε`. For every `c ≥ 1` and all large `|w|` with `|Re w| ≤ c ln |w|` the gas in the
window `c⁻¹ |w|^(-ϑ) ≤ ε ≤ c |w|^(-ϑ)` is close to equal bodies at the activity `Y(w)`, up to an error of the order
`|w|^(-(1-2ϑ)/2)`. -/
structure ShapeGas {V E ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [Fintype ι] (μ : ι → ℝ) (e : V → ℝ) (a χ : V → ℂ) (K : V → Set E)
    (M : ℝ → (V → ℂ) → Model E V) (ϑ : ℝ) : Prop where
  o_eq : ∀ ε f f', (M ε f).o = (M ε f').o
  f₁_eq : ∀ ε f, (M ε f).f₁ = f
  f₂_eq : ∀ ε f p, (M ε f).f₂ p = 0
  part : ∀ (A : ℂ) (β ε : ℝ) (w : ℂ), 0 < ε → ε ≤ 1 / 20 → ∀ Λ z,
    ZZ (M ε (fsh e a χ A β ε w)) volume Λ z = XiK volume K (fsh e a χ A β ε w) Λ z
  crit : ∀ c : ℝ, 1 ≤ c → ∃ (C w₀ : ℝ) (κ G : ℝ → ℝ), 0 < C ∧ 1 ≤ w₀ ∧ ∀ (w : ℂ) (N : ℝ), w₀ ≤ ‖w‖ → ‖w‖ ≤ N →
    N ≤ 4 * ‖w‖ → |w.re| ≤ c * Real.log ‖w‖ → ∀ ε : ℝ, c⁻¹ * ‖w‖ ^ (-ϑ) ≤ ε → ε ≤ c * ‖w‖ ^ (-ϑ) →
      0 < ε ∧ ε ≤ 1 / 20 ∧ ∀ (A : ℂ) (β : ℝ), Crit (M ε (fsh e a χ A β ε w)) volume (Ysh μ A β w) (κ N) ε (G ε)
        (C * ‖w‖ ^ (-((1 - 2 * ϑ) / 2)))

section BoxCrit

variable {ι : Type} [Fintype ι] {b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)} {μ : ι → ℝ} {e : EuclideanSpace ℝ ι → ℝ}
  {a χ : EuclideanSpace ℝ ι → ℂ} {R : ℝ}

/-- The logarithm that enters the price of contact. -/
noncomputable def GN (n : ℕ) (N : ℝ) : ℝ := 6 + 4 * ((n : ℝ) + 1) * Real.log N

lemma dm_pi (ι : Type) [Fintype ι] : dm (ι → ℝ) = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℝ

/-- **Boxes near a saddle point are close to equal bodies** at the activity `Y(w)`. The constant for the cancellation is a
power of `ln |w|`, and the error is a power of `1/|w|`. The number `N` can be any number with `|w| ≤ N ≤ 4 |w|`. -/
theorem box_crit (h : Shape b μ e a χ R) (hbox : ∀ v, (∃ j, 1 < |v j|) → χ v = 0) {ϑ : ℝ} (h1 : 1 / 3 ≤ ϑ)
    (h2 : ϑ < 1 / 2) {c : ℝ} (hc : 1 ≤ c) :
    ∃ K κ₁ w₀ : ℝ, 0 < K ∧ 1 ≤ w₀ ∧ ∀ (w : ℂ) (N : ℝ), w₀ ≤ ‖w‖ → ‖w‖ ≤ N → N ≤ 4 * ‖w‖ → |w.re| ≤ c * Real.log ‖w‖ →
      ∀ ε : ℝ, c⁻¹ * ‖w‖ ^ (-ϑ) ≤ ε → ε ≤ c * ‖w‖ ^ (-ϑ) → 0 < ε ∧ ε ≤ 1 / 20 ∧ ‖w‖ / 2 ≤ |w.im| ∧ ∀ (A : ℂ) (β : ℝ),
        Crit (boxM ε (fsh e a χ A β ε w)) volume (Ysh μ A β w) (κ₁ * GN (Fintype.card ι) N ^ Fintype.card ι) ε 1
          (K * ‖w‖ ^ (-((1 - 2 * ϑ) / 2))) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  set n := Fintype.card ι with hn
  obtain ⟨W, w₁, hW, hw₁, hwt⟩ := h.weights h1 h2 hc
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  set c₀ := (1 - 2 * ϑ) / 2 with hc₀
  have hc₀0 : 0 < c₀ := by rw [hc₀]; linarith
  -- the constants
  set κ' := W * (1 + 66 * n * 2 ^ n) with hκ'
  have hκ'1 : 1 ≤ κ' := one_le_mul_of_one_le_of_one_le hW (le_add_of_nonneg_right (by positivity))
  set κ₁ := 2 * κ' with hκ₁
  have hκ₁1 : 1 ≤ κ₁ := by rw [hκ₁]; linarith
  set M := 4 ^ dm (ι → ℝ) + 1 with hM
  set g₁ := 6 + 12 * ((n : ℝ) + 1) with hg₁
  have hg₁0 : 0 < g₁ := by positivity
  set K := (2 * (1 + 1) : ℝ) ^ M * (κ₁ * g₁ ^ n) ^ (M + 1) * c + W + 1 with hK
  have hK0 : 0 < K := by positivity
  -- large `|w|`
  have t1 : Tendsto (fun x : ℝ => (6 + 4 * ((n : ℝ) + 1) * Real.log x) ^ (n + 1) * x ^ (-1 : ℝ)) atTop (𝓝 0) := by
    have e1 := (tendsto_log_pow (n + 1) (a := 1) one_pos).const_mul (g₁ ^ (n + 1))
    rw [mul_zero] at e1
    refine squeeze_zero' ?_ ?_ e1
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have := Real.log_nonneg hx
      have := Real.rpow_nonneg (zero_le_one.trans hx) (-1 : ℝ)
      positivity
    · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have h3 := Real.rpow_nonneg (zero_le_one.trans hx1) (-1 : ℝ)
      rw [← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) h3
      rw [hg₁]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ 8 * (n + 1) by positivity) (show 0 ≤ Real.log x by linarith)]
  have t2 := tendsto_log_pow (n * (M + 1)) (a := ϑ - c₀) (by rw [hc₀]; linarith)
  have t3 : Tendsto (fun x : ℝ => W * x ^ (-(1 - 2 * ϑ))) atTop (𝓝 (W * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith)).const_mul W
  rw [mul_zero] at t3
  obtain ⟨w₂, hw₂⟩ := eventually_atTop.1 ((t1.eventually (gt_mem_nhds one_pos)).and
    ((t2.eventually (gt_mem_nhds one_pos)).and ((t3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
      ((eventually_ge_atTop (4 : ℝ)).and (Real.tendsto_log_atTop.eventually_ge_atTop 1)))))
  refine ⟨K, κ₁, max w₁ w₂, hK0, hw₁.trans (le_max_left _ _), fun w N hw hwN hNw hre ε hε1 hε2 => ?_⟩
  obtain ⟨hε0, hε20, him, hAβ⟩ := hwt w ((le_max_left _ _).trans hw) hre ε hε1 hε2
  refine ⟨hε0, hε20, him, fun A β => ?_⟩
  obtain ⟨hact, hpl, hval, hsup⟩ := hAβ A β
  have hwW : w₂ ≤ ‖w‖ := (le_max_right _ _).trans hw
  obtain ⟨g1, _, _, _, _⟩ := hw₂ N (hwW.trans hwN)
  obtain ⟨_, g2, g3, g4, g5⟩ := hw₂ ‖w‖ hwW
  set x := ‖w‖ with hx
  have hx0 : 0 < x := by linarith
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  set f := fsh e a χ A β ε w with hf
  set Y := Ysh μ A β w with hY
  -- the integral is comparable with the activity
  have k1 : ‖(∫ γ, f γ) - Y‖ ≤ 1 / 2 * ‖Y‖ := by
    refine hval.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have e1 : 2 * ϑ - 1 = -(1 - 2 * ϑ) := by ring
    rw [e1]; exact g3.le
  have k2 : ‖Y‖ ≤ 2 * ‖∫ γ, f γ‖ := by
    have := norm_le_norm_add_norm_sub' Y (∫ γ, f γ)
    rw [norm_sub_rev] at this; linarith
  -- the support
  have hsupp : ∀ γ, (∃ j, ε < |γ j|) → f γ = 0 := fun γ hγ => by
    obtain ⟨j, hj⟩ := hγ
    have e1 : χ (ε⁻¹ • γ) = 0 := hbox _ ⟨j, by
      show 1 < |(ε⁻¹ • γ) j|
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hε0), inv_mul_eq_div, lt_div_iff₀ hε0, one_mul]
      exact hj⟩
    rw [hf, fsh, e1, mul_zero]
  have hsupp1 : ∀ γ, (∃ j, 1 < |γ j|) → f γ = 0 := fun γ hγ => by
    obtain ⟨j, hj⟩ := hγ
    exact hsupp γ ⟨j, by linarith⟩
  -- products of intervals
  set G := GN n N with hG
  have hG1 : 1 ≤ G := by rw [hG, GN]; have : 0 ≤ 4 * ((n : ℝ) + 1) * Real.log N := by positivity
                         linarith
  have hprod : ∀ J : ι → Set ℝ, (∀ j, (J j).OrdConnected) →
      ‖∫ γ, (∏ j, (J j).indicator (fun _ => (1 : ℂ)) (γ j)) * f γ‖ ≤ κ₁ * G ^ n * ‖∫ γ, f γ‖ := by
    intro J hJ
    set η := N ^ (-((n : ℝ) + 1)) with hη
    have hη0 : 0 < η := Real.rpow_pos_of_pos hN0 _
    have hη4 : η ≤ 1 / 4 := by
      calc η ≤ N ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [Nat.cast_nonneg (α := ℝ) n])
        _ = N⁻¹ := Real.rpow_neg_one N
        _ ≤ 1 / 4 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hlogη : 6 + 4 * Real.log (1 / η) = G := by
      rw [hη, one_div, Real.log_inv, Real.log_rpow hN0, hG, GN]; ring
    have e1 := interval_bound hact hsupp1 (κ₁ := W * N ^ ((n : ℝ) / 2)) (κc := W) (Y₀ := ‖Y‖) (fun γ => (hsup γ).trans (by
      have : x ^ ((n : ℝ) / 2) ≤ N ^ ((n : ℝ) / 2) := Real.rpow_le_rpow hx0.le hwN (by positivity)
      gcongr)) hpl hη0 hη4 J hJ
    rw [hlogη, ← hn] at e1
    -- the second term is small
    have e2 : N ^ ((n : ℝ) / 2) * G ^ (n + 1) * η ≤ 1 := by
      have e3 : N ^ ((n : ℝ) / 2) * η ≤ N ^ (-1 : ℝ) := by
        rw [hη, ← Real.rpow_add hN0]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      calc _ = G ^ (n + 1) * (N ^ ((n : ℝ) / 2) * η) := by ring
        _ ≤ G ^ (n + 1) * N ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left e3 (by positivity)
        _ ≤ 1 := g1.le
    have e4 : 1 ≤ G ^ n := one_le_pow₀ hG1
    calc _ ≤ (W * G ^ n + 66 * n * 2 ^ n * (W * N ^ ((n : ℝ) / 2)) * G ^ (n + 1) * η) * ‖Y‖ := e1
      _ = (W * G ^ n + 66 * n * 2 ^ n * W * (N ^ ((n : ℝ) / 2) * G ^ (n + 1) * η)) * ‖Y‖ := by ring
      _ ≤ (W * G ^ n + 66 * n * 2 ^ n * W * G ^ n) * ‖Y‖ := by
          refine mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left (e2.trans e4) (by positivity)))
            (norm_nonneg _)
      _ = κ' * G ^ n * ‖Y‖ := by rw [hκ']; ring
      _ ≤ κ' * G ^ n * (2 * ‖∫ γ, f γ‖) := mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = _ := by rw [hκ₁]; ring
  have hκG : 1 ≤ κ₁ * G ^ n := one_le_mul_of_one_le_of_one_le hκ₁1 (one_le_pow₀ hG1)
  refine ⟨le_rfl, box_hyp hact hε0.le (by linarith) hsupp hκG hprod, fun _ => rfl, ?_, ?_⟩
  · -- the price of contact
    have e1 : G ≤ g₁ * Real.log x := by
      have e2 : Real.log N ≤ 2 * Real.log x + Real.log 4 - Real.log x := by
        have := Real.log_le_log hN0 hNw
        rw [Real.log_mul (by norm_num) hx0.ne'] at this; linarith
      have e3 : Real.log 4 ≤ 2 * Real.log x := by
        have := Real.log_le_log (by norm_num) g4; linarith
      have e4 : Real.log N ≤ 3 * Real.log x := by linarith
      rw [hG, GN, hg₁]
      have e5 : 4 * ((n : ℝ) + 1) * Real.log N ≤ 4 * ((n : ℝ) + 1) * (3 * Real.log x) :=
        mul_le_mul_of_nonneg_left e4 (by positivity)
      linarith
    have hlogx : 0 ≤ Real.log x := by linarith
    have e6 : BB (ι → ℝ) (κ₁ * G ^ n) 1 ≤ (2 * (1 + 1) : ℝ) ^ M * (κ₁ * g₁ ^ n) ^ (M + 1) * Real.log x ^ (n * (M + 1)) := by
      rw [BB]
      have e7 : κ₁ * G ^ n ≤ κ₁ * g₁ ^ n * Real.log x ^ n := by
        rw [mul_assoc κ₁, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hG1) e1 n) (by linarith)
      have e8 : 4 ^ dm (ι → ℝ) + 2 = M + 1 := by rw [hM]
      have e12 : (κ₁ * G ^ n) ^ (M + 1) ≤ (κ₁ * g₁ ^ n) ^ (M + 1) * Real.log x ^ (n * (M + 1)) := by
        calc (κ₁ * G ^ n) ^ (M + 1) ≤ (κ₁ * g₁ ^ n * Real.log x ^ n) ^ (M + 1) := pow_le_pow_left₀ (by linarith) e7 _
          _ = _ := by rw [mul_pow (κ₁ * g₁ ^ n), ← pow_mul]
      have e13 : (0 : ℝ) ≤ (2 * (1 + 1)) ^ M := by positivity
      rw [e8]
      calc (2 * (1 + 1) : ℝ) ^ M * (κ₁ * G ^ n) ^ (M + 1) ≤
            (2 * (1 + 1) : ℝ) ^ M * ((κ₁ * g₁ ^ n) ^ (M + 1) * Real.log x ^ (n * (M + 1))) :=
            mul_le_mul_of_nonneg_left e12 e13
        _ = _ := by ring
    have e9 : Real.log x ^ (n * (M + 1)) * x ^ (-ϑ) ≤ x ^ (-c₀) := by
      have e10 : x ^ (-ϑ) = x ^ (-(ϑ - c₀)) * x ^ (-c₀) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      rw [e10, ← mul_assoc]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) g2.le
    have e11 := Real.rpow_nonneg hx0.le (-c₀)
    have hBB := BB_pos (E := ι → ℝ) hκG le_rfl
    calc _ ≤ (2 * (1 + 1) : ℝ) ^ M * (κ₁ * g₁ ^ n) ^ (M + 1) * Real.log x ^ (n * (M + 1)) * (c * x ^ (-ϑ)) :=
          mul_le_mul e6 hε2 hε0.le (by positivity)
      _ = (2 * (1 + 1) : ℝ) ^ M * (κ₁ * g₁ ^ n) ^ (M + 1) * c * (Real.log x ^ (n * (M + 1)) * x ^ (-ϑ)) := by ring
      _ ≤ (2 * (1 + 1) : ℝ) ^ M * (κ₁ * g₁ ^ n) ^ (M + 1) * c * x ^ (-c₀) := mul_le_mul_of_nonneg_left e9 (by positivity)
      _ ≤ K * x ^ (-c₀) := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) e11
  · -- the activity
    refine hval.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have e1 : x ^ (2 * ϑ - 1) ≤ x ^ (-c₀) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hc₀]; linarith)
    have e2 : W ≤ K := by
      rw [hK]
      have : 0 ≤ (2 * (1 + 1) : ℝ) ^ M * (κ₁ * g₁ ^ n) ^ (M + 1) * c := by positivity
      linarith
    exact mul_le_mul e2 e1 (Real.rpow_nonneg hx0.le _) hK0.le

/-- **Boxes near a saddle point.** -/
theorem box_shapeGas (h : Shape b μ e a χ R) (hbox : ∀ v, (∃ j, 1 < |v j|) → χ v = 0) {ϑ : ℝ} (h1 : 1 / 3 ≤ ϑ)
    (h2 : ϑ < 1 / 2) : ShapeGas μ e a χ boxK boxM ϑ where
  o_eq := fun _ _ _ => rfl
  f₁_eq := fun _ _ => rfl
  f₂_eq := fun _ _ _ => rfl
  part := fun A β ε w hε0 hε20 Λ z => by
    refine ZZ_box (by linarith) (fun γ hγ => ?_) Λ z
    obtain ⟨j, hj⟩ := hγ
    have e1 : χ (ε⁻¹ • γ) = 0 := hbox _ ⟨j, by
      show 1 < |(ε⁻¹ • γ) j|
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hε0), inv_mul_eq_div, lt_div_iff₀ hε0, one_mul]
      exact hj⟩
    rw [fsh, e1, mul_zero]
  crit := fun c hc => by
    obtain ⟨K, κ₁, w₀, hK, hw₀, hcrit⟩ := box_crit h hbox h1 h2 hc
    refine ⟨K, w₀, fun N => κ₁ * GN (Fintype.card ι) N ^ Fintype.card ι, fun _ => 1, hK, hw₀,
      fun w N hw hwN hNw hre ε hε1 hε2 => ?_⟩
    obtain ⟨q1, q2, _, q3⟩ := hcrit w N hw hwN hNw hre ε hε1 hε2
    exact ⟨q1, q2, q3⟩

end BoxCrit

/-! ### Analyticity in `w` -/

section Analytic

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type} [Fintype ι] {b : OrthonormalBasis ι ℝ V} {μ : ι → ℝ} {e : V → ℝ} {a χ : V → ℂ} {R : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

lemma Shape.fsh_supp (h : Shape b μ e a χ R) (A : ℂ) (β : ℝ) {ε : ℝ} (hε : 0 < ε) (w : ℂ) {γ : V} (hγ : ε * R < ‖γ‖) :
    fsh e a χ A β ε w γ = 0 := by
  have h1 : χ (ε⁻¹ • γ) = 0 := h.χ_supp _ (by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε, inv_mul_eq_div, lt_div_iff₀ hε, mul_comm]; exact hγ)
  rw [fsh, h1, mul_zero]

lemma continuousOn_fsh (h : Shape b μ e a χ R) (A : ℂ) (β ε : ℝ) :
    ContinuousOn (fun p : ℂ × V => fsh e a χ A β ε p.1 p.2) (Complex.slitPlane ×ˢ univ) := by
  have c1 : Continuous fun p : ℂ × V => Complex.exp (-p.1 * ((e p.2 : ℝ) : ℂ)) := by
    have := h.e_smooth.continuous; fun_prop
  have c2 : Continuous fun p : ℂ × V => a p.2 := h.a_smooth.continuous.comp continuous_snd
  have c3 : Continuous fun p : ℂ × V => χ (ε⁻¹ • p.2) := h.χ_smooth.continuous.comp (continuous_snd.const_smul _)
  have c4 : ContinuousOn (fun p : ℂ × V => p.1 ^ (β : ℂ)) (Complex.slitPlane ×ˢ univ) := fun p hp =>
    ((continuous_fst.continuousAt (x := p)).cpow continuousAt_const hp.1).continuousWithinAt
  unfold fsh
  exact (((continuousOn_const.mul c4).mul c1.continuousOn).mul c2.continuousOn).mul c3.continuousOn

/-- **The partition function is analytic in `w`**, away from the negative axis. -/
theorem Shape.analytic (h : Shape b μ e a χ R) (A : ℂ) (β : ℝ) {ε : ℝ} (hε : 0 < ε) {M : ℂ → Model E V}
    {o : E × V → E × V → Prop} (hoM : ∀ w, (M w).o = o) (ho : MeasurableSet {p : (E × V) × (E × V) | o p.1 p.2})
    (hsy : ∀ X Y, o X Y → o Y X) (hf₁ : ∀ w, (M w).f₁ = fsh e a χ A β ε w) (hf₂ : ∀ w p, (M w).f₂ p = 0) {w₁ : ℂ} {r : ℝ}
    (hr : ∀ w ∈ closedBall w₁ r, w ∈ Complex.slitPlane) {Λ : Set E} (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) :
    DifferentiableOn ℂ (fun w => ZZ (M w) volume Λ 1) (ball w₁ r) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hsum : ∀ w γ, (M w).f₁ γ + (M w).f₂ γ = fsh e a χ A β ε w γ := fun w γ => by rw [hf₁, hf₂, add_zero]
  -- a common bound
  have hK : IsCompact (closedBall w₁ r ×ˢ closedBall (0 : V) (ε * R)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((continuousOn_fsh h A β ε).mono
    (prod_mono (fun w hw => hr w hw) (subset_univ _)))
  refine ZZ_analytic (ν := (volume : Measure V)) isOpen_ball hoM ho hsy hΛ hΛb (fun γ => ?_) (fun w hw => ?_)
    (H := (closedBall (0 : V) (ε * R)).indicator fun _ => C)
    ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne))
    fun w hw γ => ?_
  · simp only [hsum]
    intro w hw
    have hws := hr w (ball_subset_closedBall hw)
    have d1 : DifferentiableAt ℂ (fun w : ℂ => w ^ (β : ℂ)) w := differentiableAt_id.cpow (differentiableAt_const _) hws
    have d2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-w * ((e γ : ℝ) : ℂ))) w := by fun_prop
    unfold fsh
    exact ((((d1.const_mul A).mul d2).mul_const _).mul_const _).differentiableWithinAt
  · simp only [hsum]
    have h1 : Continuous fun γ => fsh e a χ A β ε w γ := by
      have := h.e_smooth.continuous
      have := h.a_smooth.continuous
      have := h.χ_smooth.continuous
      unfold fsh; fun_prop
    exact h1.measurable
  · rw [hsum]
    by_cases hγ : γ ∈ closedBall (0 : V) (ε * R)
    · rw [indicator_of_mem hγ]; exact hC (w, γ) ⟨ball_subset_closedBall hw, hγ⟩
    · rw [indicator_of_notMem hγ, h.fsh_supp A β hε w (by rwa [mem_closedBall_zero_iff, not_le] at hγ), norm_zero]

end Analytic

lemma Crit.mono {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [MeasurableSpace P] {M : Model E P} {ν : Measure P} {Y : ℂ} {κ₀ ε G η η' : ℝ} (h : Crit M ν Y κ₀ ε G η) (hη : η ≤ η') :
    Crit M ν Y κ₀ ε G η' :=
  ⟨h.G1, h.hyp, h.rest, h.small.trans hη, h.act.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))⟩

/-! ### The surroundings of a large solution -/

section Near

/-- **Points near a large `w₁`** with `|Re w₁| ≤ c ln |w₁|`: they satisfy the conditions of the gas law with `4 c`. -/
lemma near_solution {ϑ c : ℝ} (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1) (hc : 1 ≤ c) : ∃ R₀ : ℝ, 8 ≤ R₀ ∧ ∀ w₁ : ℂ, R₀ ≤ ‖w₁‖ →
    |w₁.re| ≤ c * Real.log ‖w₁‖ → ‖w₁‖ / 2 < |w₁.im| ∧ (∀ v : ℂ, ‖v‖ ≤ 1 / 2 → ‖w₁‖ / 2 ≤ ‖w₁ + v‖ ∧
      ‖w₁ + v‖ ≤ 2 * ‖w₁‖ ∧ |(w₁ + v).re| ≤ 4 * c * Real.log ‖w₁ + v‖) ∧
      ∀ ε : ℝ, c⁻¹ * ‖w₁‖ ^ (-ϑ) ≤ ε → ε ≤ c * ‖w₁‖ ^ (-ϑ) → ∀ v : ℂ, ‖v‖ ≤ 1 / 2 →
        (4 * c)⁻¹ * ‖w₁ + v‖ ^ (-ϑ) ≤ ε ∧ ε ≤ 4 * c * ‖w₁ + v‖ ^ (-ϑ) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_log_le hc0)
  refine ⟨max 8 N₁, le_max_left _ _, fun w₁ hw₁ hre => ?_⟩
  set N := ‖w₁‖ with hN
  have hN8 : 8 ≤ N := (le_max_left _ _).trans hw₁
  have hN0 : 0 < N := by linarith
  have hX : |w₁.re| ≤ N / 4 := hre.trans (hN₁ N ((le_max_right _ _).trans hw₁))
  have him : N / 2 < |w₁.im| := by
    have := Complex.norm_le_abs_re_add_abs_im w₁; linarith
  have hpt : ∀ v : ℂ, ‖v‖ ≤ 1 / 2 → N / 2 ≤ ‖w₁ + v‖ ∧ ‖w₁ + v‖ ≤ 2 * N := fun v hv => by
    have e1 := norm_sub_le (w₁ + v) v
    rw [add_sub_cancel_right] at e1
    have e2 := norm_add_le w₁ v
    constructor <;> linarith
  have hlog2 : 1 ≤ Real.log (N / 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith
  have hlogN : Real.log N ≤ 2 * Real.log (N / 2) := by
    have e1 : N ≤ (N / 2) ^ 2 := by nlinarith
    have e2 := Real.log_le_log hN0 e1
    rw [Real.log_pow] at e2; push_cast at e2; exact e2
  refine ⟨him, fun v hv => ⟨(hpt v hv).1, (hpt v hv).2, ?_⟩, fun ε hε1 hε2 v hv => ?_⟩
  · have e1 : Real.log (N / 2) ≤ Real.log ‖w₁ + v‖ := Real.log_le_log (by positivity) (hpt v hv).1
    rw [Complex.add_re]
    have e2 := (Complex.abs_re_le_norm v).trans hv
    refine (abs_add_le _ _).trans ?_
    have e3 : c * Real.log N ≤ 2 * c * Real.log ‖w₁ + v‖ := by
      calc c * Real.log N ≤ c * (2 * Real.log ‖w₁ + v‖) := mul_le_mul_of_nonneg_left (by linarith) hc0.le
        _ = _ := by ring
    have e4 : 1 / 2 ≤ 2 * c * Real.log ‖w₁ + v‖ := by nlinarith
    linarith
  · obtain ⟨p1, p2⟩ := hpt v hv
    have hv0 : 0 < ‖w₁ + v‖ := by linarith
    -- powers of comparable numbers
    have cmp : ∀ x y : ℝ, 0 < x → 0 < y → x / 2 ≤ y → y ^ (-ϑ) ≤ 2 * x ^ (-ϑ) := fun x y hx hy hxy => by
      have e1 : y ^ (-ϑ) ≤ (x / 2) ^ (-ϑ) := Real.rpow_le_rpow_of_nonpos (by positivity) hxy (by linarith)
      refine e1.trans ?_
      rw [Real.div_rpow hx.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.le _)
      calc (2 : ℝ) ^ ϑ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = 2 := Real.rpow_one 2
    have q1 := cmp N ‖w₁ + v‖ hN0 hv0 p1
    have q2 := cmp ‖w₁ + v‖ N hv0 hN0 (by linarith)
    have r1 := Real.rpow_nonneg hN0.le (-ϑ)
    have r2 := Real.rpow_nonneg hv0.le (-ϑ)
    constructor
    · refine le_trans ?_ hε1
      rw [mul_inv]
      have hci : 0 < c⁻¹ := inv_pos.2 hc0
      calc 4⁻¹ * c⁻¹ * ‖w₁ + v‖ ^ (-ϑ) ≤ 4⁻¹ * c⁻¹ * (2 * N ^ (-ϑ)) := by gcongr
        _ ≤ c⁻¹ * N ^ (-ϑ) := by
            have : 0 ≤ c⁻¹ * N ^ (-ϑ) := by positivity
            linarith
    · refine hε2.trans ?_
      calc c * N ^ (-ϑ) ≤ c * (2 * ‖w₁ + v‖ ^ (-ϑ)) := by gcongr
        _ ≤ _ := by
            have : 0 ≤ c * ‖w₁ + v‖ ^ (-ϑ) := by positivity
            linarith

/-- The sign of the imaginary part near `w₁`. -/
lemma sign_near {w₁ : ℂ} (h : 1 < |w₁.im|) : ∃ s : ℝ, ∀ v : ℂ, ‖v‖ ≤ 1 / 2 →
    (s = 1 ∧ 0 < (w₁ + v).im ∨ s = -1 ∧ (w₁ + v).im < 0) := by
  have h1 : ∀ v : ℂ, ‖v‖ ≤ 1 / 2 → |v.im| ≤ 1 / 2 := fun v hv => (Complex.abs_im_le_norm v).trans hv
  rcases lt_or_ge 0 w₁.im with h2 | h2
  · refine ⟨1, fun v hv => Or.inl ⟨rfl, ?_⟩⟩
    rw [abs_of_pos h2] at h
    rw [Complex.add_im]; linarith [(abs_le.1 (h1 v hv)).1]
  · refine ⟨-1, fun v hv => Or.inr ⟨rfl, ?_⟩⟩
    rw [abs_of_nonpos h2] at h
    rw [Complex.add_im]; linarith [(abs_le.1 (h1 v hv)).2]

end Near

section ShapeTheorems

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- **Droplets of fluctuating shape: the gas law**, for any gas near a saddle point. -/
theorem shape_gas_law {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι] {μ : ι → ℝ} {e : V → ℝ} {a χ : V → ℂ} {K : V → Set E} {M : ℝ → (V → ℂ) → Model E V} {ϑ : ℝ}
    (h : ShapeGas μ e a χ K M ϑ) (h2 : ϑ < 1 / 2) {ρ c : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc E) (hc : 1 ≤ c) :
    ∃ C w₀ : ℝ, 0 < C ∧ ∀ (A : ℂ) (β : ℝ) (w : ℂ), w₀ ≤ ‖w‖ → |w.re| ≤ c * Real.log ‖w‖ → ‖Ysh μ A β w‖ ≤ ρ →
      ∀ ε : ℝ, c⁻¹ * ‖w‖ ^ (-ϑ) ≤ ε → ε ≤ c * ‖w‖ ^ (-ϑ) → ∀ {Λ : Set E}, MeasurableSet Λ → Bornology.IsBounded Λ →
        ∃ ℓ : ℂ → ℂ, IsLog (XiK volume K (fsh e a χ A β ε w) Λ) ℓ ∧
          ‖ℓ 1 - HardSpheres.logXi 1 Λ (Ysh μ A β w)‖ ≤ C * volume.real Λ * ‖w‖ ^ (-((1 - 2 * ϑ) / 2)) := by
  obtain ⟨C, η₀, hC, hη₀, hgas⟩ := crit_gas_law (E := E) hρ hρy
  obtain ⟨K', w₁, κ, G, hK, hw₁, hcrit⟩ := h.crit c hc
  have hc₀ : 0 < (1 - 2 * ϑ) / 2 := by linarith
  have t1 : Tendsto (fun x : ℝ => K' * x ^ (-((1 - 2 * ϑ) / 2))) atTop (𝓝 (K' * 0)) := (tendsto_rpow_neg_atTop hc₀).const_mul K'
  rw [mul_zero] at t1
  obtain ⟨w₂, hw₂⟩ := eventually_atTop.1 (t1.eventually (gt_mem_nhds hη₀))
  refine ⟨C * K', max w₁ w₂, by positivity, fun A β w hw hre hY ε hε1 hε2 {Λ} hΛ hΛb => ?_⟩
  have hwn := norm_nonneg w
  obtain ⟨hε0, hε20, hcr⟩ := hcrit w ‖w‖ ((le_max_left _ _).trans hw) le_rfl (by linarith) hre ε hε1 hε2
  obtain ⟨ℓ, h3, h4⟩ := hgas _ volume (hcr A β) (hw₂ _ ((le_max_right _ _).trans hw)).le hY hΛ hΛb
  have h5 : ZZ (M ε (fsh e a χ A β ε w)) volume Λ = XiK volume K (fsh e a χ A β ε w) Λ :=
    funext fun z => h.part A β ε w hε0 hε20 Λ z
  rw [h5] at h3
  exact ⟨ℓ, h3, h4.trans (le_of_eq (by ring))⟩

/-- **Droplets of fluctuating shape: zeros** near every large solution of `Y(w) = -yc`, for any gas near a saddle point.
The number `κ` and the set `𝓛` of regions, which contains all sufficiently large ones, depend on the norm and on `δ`
only. -/
theorem shape_zeros {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ 𝓛 ∈ vanHove E, ∀ {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V] [Fintype ι] {b : OrthonormalBasis ι ℝ V} {μ : ι → ℝ} {e : V → ℝ} {a χ : V → ℂ}
      {R : ℝ} {K : V → Set E} {M : ℝ → (V → ℂ) → Model E V} {ϑ : ℝ}, Shape b μ e a χ R → ShapeGas μ e a χ K M ϑ →
      0 ≤ ϑ → ϑ < 1 / 2 → ∀ {c : ℝ}, 1 ≤ c → ∀ β : ℝ, ∃ R₀ : ℝ,
        ∀ Λ ∈ 𝓛, ∀ A : ℂ, A ≠ 0 → ∀ w₁ : ℂ, R₀ ≤ ‖w₁‖ → |w₁.re| ≤ c * Real.log ‖w₁‖ →
          Ysh μ A β w₁ = -(yc E : ℂ) → ∀ ε : ℝ, c⁻¹ * ‖w₁‖ ^ (-ϑ) ≤ ε → ε ≤ c * ‖w₁‖ ^ (-ϑ) →
            ManyZeros (fun w => XiK volume K (fsh e a χ A β ε w) Λ 1) (ball w₁ δ) (ball w₁ δ) (κ * volume.real Λ) := by
  obtain ⟨κ, η₀, hκ, hη₀, 𝓛, h𝓛, hreg, hz⟩ := crit_zeros (E := E) hδ hδ1
  refine ⟨κ, hκ, 𝓛, h𝓛, fun {V ι} _ _ _ _ _ _ {b μ e a χ R K M ϑ} h hg h1 h2 {c} hc β => ?_⟩
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨K', w₀, κ', G, hK, hw₀, hcrit⟩ := hg.crit (4 * c) (by linarith)
  obtain ⟨R₁, hR₁, hnear⟩ := near_solution (ϑ := ϑ) (c := c) h1 (by linarith) hc
  set b' := β - (Fintype.card ι : ℝ) / 2 with hb'
  have hc₀ : 0 < (1 - 2 * ϑ) / 2 := by linarith
  have t1 : Tendsto (fun x : ℝ => K' * (x / 2) ^ (-((1 - 2 * ϑ) / 2))) atTop (𝓝 (K' * 0)) :=
    ((tendsto_rpow_neg_atTop hc₀).comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul K'
  rw [mul_zero] at t1
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 ((t1.eventually (gt_mem_nhds hη₀)).and (eventually_ge_atTop (8 * |b'|)))
  refine ⟨max R₁ (max R₂ (2 * w₀)), fun Λ hΛ A hA w₁ hw₁ hre hsol ε hε1 hε2 => ?_⟩
  have hw₁1 : R₁ ≤ ‖w₁‖ := (le_max_left _ _).trans hw₁
  have hw₁2 : R₂ ≤ ‖w₁‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hw₁)
  have hw₁3 : 2 * w₀ ≤ ‖w₁‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hw₁)
  obtain ⟨g1, g3⟩ := hR₂ _ hw₁2
  obtain ⟨him, hpt, hwin⟩ := hnear w₁ hw₁1 hre
  have hN8 : 8 ≤ ‖w₁‖ := hR₁.trans hw₁1
  obtain ⟨s, hs⟩ := sign_near (w₁ := w₁) (by linarith)
  -- the points of the disc
  have hcr : ∀ v : ℂ, ‖v‖ ≤ 1 / 2 → 0 < ε ∧ ε ≤ 1 / 20 ∧ Crit (M ε (fsh e a χ A β ε (w₁ + v))) volume
      (Ysh μ A β (w₁ + v)) (κ' (2 * ‖w₁‖)) ε (G ε) η₀ := fun v hv => by
    obtain ⟨p1, p2, p3⟩ := hpt v hv
    obtain ⟨p4, p5⟩ := hwin ε hε1 hε2 v hv
    obtain ⟨q1, q2, q3⟩ := hcrit (w₁ + v) (2 * ‖w₁‖) (by linarith) p2 (by linarith) p3 ε p4 p5
    refine ⟨q1, q2, (q3 A β).mono ?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hK.le) g1.le
    exact Real.rpow_le_rpow_of_nonpos (by linarith) p1 (by linarith)
  obtain ⟨hε0, hε20, _⟩ := hcr 0 (by simp)
  have hY : ∀ v : ℂ, ‖v‖ ≤ 1 / 2 → Ysh μ A β (w₁ + v) = Yl b' (CYs μ A β s) (w₁ + v) := fun v hv => Ysh_half h.μ0 A β (hs v hv)
  have hsol' : Yl b' (CYs μ A β s) w₁ = -(yc E : ℂ) := by
    have := hY 0 (by simp)
    rw [add_zero] at this
    rw [← this]; exact hsol
  -- analyticity
  have hball : ∀ w ∈ closedBall w₁ δ, ‖w - w₁‖ ≤ 1 / 2 := fun w hw => by
    rw [← dist_eq_norm]; exact (mem_closedBall.1 hw).trans hδ1
  have hsl : ∀ w ∈ closedBall w₁ δ, w ∈ Complex.slitPlane := fun w hw => by
    have := hs (w - w₁) (hball w hw)
    rw [add_sub_cancel] at this
    refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    rcases this with ⟨_, h3⟩ | ⟨_, h3⟩
    · exact h3.ne'
    · exact h3.ne
  have hhyp := (hcr 0 (by simp)).2.2.hyp
  have hF : DifferentiableOn ℂ (fun w => ZZ (M ε (fsh e a χ A β ε w)) volume Λ 1) (ball w₁ δ) :=
    h.analytic A β hε0 (M := fun w => M ε (fsh e a χ A β ε w)) (fun w => hg.o_eq ε _ _) hhyp.meas_o hhyp.symm
      (fun _ => hg.f₁_eq ε _) (fun _ p => hg.f₂_eq ε _ p) hsl (hreg Λ hΛ).1 (hreg Λ hΛ).2
  have key := hz volume (fun w => M ε (fsh e a χ A β ε w)) b' (CYs μ A β s) w₁ hsol' (by linarith) g3 him
    (fun v hv => by rw [← hY v hv]; exact (hcr v hv).2.2) Λ hΛ hF
  have h5 : (fun w => ZZ (M ε (fsh e a χ A β ε w)) volume Λ 1) = fun w => XiK volume K (fsh e a χ A β ε w) Λ 1 :=
    funext fun w => hg.part A β ε w hε0 hε20 Λ 1
  rw [h5] at key
  exact key

/-- **The sequence of the solutions**: `Y(w) = -yc` has the solutions
`w_k = 2 π i k + (β - m/2) ln (2 π k) + O(1)`, where `m` is the number of the parameters of the shape. -/
theorem shape_solutions {ι : Type} [Fintype ι] {μ : ι → ℝ} (hμ : ∀ j, μ j ≠ 0) {A : ℂ} (hA : A ≠ 0) (β : ℝ)
    {y : ℝ} (hy : 0 < y) : ∃ (wk : ℕ → ℂ) (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
      ‖wk k - (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I +
        (((β - (Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi * k) : ℝ) : ℂ))‖ ≤ C ∧ Ysh μ A β (wk k) = -(y : ℂ) := by
  have hyc : -(y : ℂ) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast hy.ne')
  set b := β - (Fintype.card ι : ℝ) / 2 with hb
  obtain ⟨C, k₀, hk₀, hsol⟩ := exists_solution (b := b) (CYs_ne_zero hμ hA β 1) hyc
  have h1 : ∀ k : ℕ, ∃ w : ℂ, k₀ ≤ k → ‖w - (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I +
      ((b * Real.log (2 * Real.pi * k) : ℝ) : ℂ))‖ ≤ C ∧ 0 < w.im ∧ Yl b (CYs μ A β 1) w = -(y : ℂ) := fun k => by
    by_cases hk : k₀ ≤ k
    · obtain ⟨w, hw1, hw2⟩ := hsol k hk
      refine ⟨w, fun _ => ⟨?_, hw2⟩⟩
      have e1 : ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I = 2 * Real.pi * k * Complex.I := by push_cast; ring
      rw [e1]; exact hw1
    · exact ⟨0, fun h => absurd h hk⟩
  choose wk hwk using h1
  refine ⟨wk, C, k₀, fun k hk => ⟨(hwk k hk).1, ?_⟩⟩
  obtain ⟨_, h2, h3⟩ := hwk k hk
  rw [Ysh_half hμ A β (s := 1) (Or.inl ⟨rfl, h2⟩)]; exact h3

/-- **Droplets of fluctuating shape: zeros at the solutions `w_k`.** -/
theorem shape_zeros_sequence {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ 𝓛 ∈ vanHove E, ∀ {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V] [Fintype ι] {b : OrthonormalBasis ι ℝ V} {μ : ι → ℝ} {e : V → ℝ} {a χ : V → ℂ}
      {R : ℝ} {K : V → Set E} {M : ℝ → (V → ℂ) → Model E V} {ϑ : ℝ}, Shape b μ e a χ R → ShapeGas μ e a χ K M ϑ →
      0 ≤ ϑ → ϑ < 1 / 2 → ∀ (β : ℝ) {A : ℂ}, A ≠ 0 → ∃ (wk : ℕ → ℂ) (C : ℝ) (k₁ : ℕ),
          (∀ k ≥ k₁, ‖wk k - (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I +
            (((β - (Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi * k) : ℝ) : ℂ))‖ ≤ C ∧
              Ysh μ A β (wk k) = -(yc E : ℂ)) ∧
          ∀ Λ ∈ 𝓛, ∀ k ≥ k₁, ManyZeros (fun w => XiK volume K (fsh e a χ A β (‖wk k‖ ^ (-ϑ)) w) Λ 1)
            (ball (wk k) δ) (ball (wk k) δ) (κ * volume.real Λ) := by
  obtain ⟨κ, hκ, 𝓛, h𝓛, hz⟩ := shape_zeros (E := E) hδ hδ1
  refine ⟨κ, hκ, 𝓛, h𝓛, fun {V ι} _ _ _ _ _ _ {b μ e a χ R K M ϑ} h hg h1 h2 β {A} hA => ?_⟩
  obtain ⟨wk, C, k₀, hwk⟩ := shape_solutions h.μ0 hA β (yc_pos (E := E))
  set b' := β - (Fintype.card ι : ℝ) / 2 with hb'
  have hc1 : 1 ≤ |b'| + 1 := by linarith [abs_nonneg b']
  obtain ⟨R₀, hR₀⟩ := hz h hg h1 h2 hc1 β
  obtain ⟨x₀, hx₀1, hx₀⟩ := sequence_size b' C R₀
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge x₀
  refine ⟨wk, C, max k₀ k₁, fun k hk => hwk k ((le_max_left _ _).trans hk), fun Λ hΛ k hk => ?_⟩
  have hkk₀ : k₀ ≤ k := (le_max_left _ _).trans hk
  have hkk₁ : (k₁ : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  have hk1 : (1 : ℝ) ≤ k := hx₀1.trans (hk₁.trans hkk₁)
  have hπ := Real.pi_gt_three
  have hxk : (k : ℝ) ≤ 2 * Real.pi * k := by nlinarith
  obtain ⟨g1, g2, g3⟩ := hx₀ (2 * Real.pi * k) (hk₁.trans (hkk₁.trans hxk)) (wk k) (hwk k hkk₀).1
  have hw0 : 0 ≤ ‖wk k‖ ^ (-ϑ) := Real.rpow_nonneg (norm_nonneg _) _
  exact hR₀ Λ hΛ A hA (wk k) g1 g2 (hwk k hkk₀).2 _ (mul_le_of_le_one_left hw0 (inv_le_one_of_one_le₀ hc1))
    (le_mul_of_one_le_left hw0 hc1)

end ShapeTheorems

/-! ## 8. The energy of a box, gas law and zeros for boxes -/

section BoxEnergy

/-- **The energy of a box** with the sides `1 + γ_j`, in units of the energy of the critical cube: the surface term
`∑_j ∏_{i ≠ j} (1 + γ_i)` minus `d - 1` times the volume. -/
noncomputable def eBox {ι : Type} [Fintype ι] [DecidableEq ι] (γ : EuclideanSpace ℝ ι) : ℝ :=
  (∑ j, ∏ i ∈ Finset.univ.erase j, (1 + γ i)) - ((Fintype.card ι : ℝ) - 1) * ∏ i, (1 + γ i)

/-- **The eigenvalues of the second derivatives** at the cube: `1 - d` for the change of the size, and `1` for the
`d - 1` changes of the shape. -/
noncomputable def boxEig (d : ℕ) (j : Fin d) : ℝ := if (j : ℕ) = 0 then 1 - d else 1

lemma boxEig_ne_zero {d : ℕ} (hd : 2 ≤ d) (j : Fin d) : boxEig d j ≠ 0 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [boxEig]; split_ifs
  · linarith
  · exact one_ne_zero

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma contDiff_eBox : ContDiff ℝ ∞ (eBox (ι := ι)) := by
  have h1 : ∀ i, ContDiff ℝ ∞ fun γ : EuclideanSpace ℝ ι => 1 + γ i := fun i => by fun_prop
  unfold eBox
  exact (ContDiff.sum fun j _ => contDiff_prod fun i _ => h1 i).sub (contDiff_const.mul (contDiff_prod fun i _ => h1 i))

/-- The expansion of a product. -/
lemma prod_expand (s : Finset ι) (v : ι → ℝ) : ∃ r : ℝ → ℝ, Continuous r ∧ ∀ t : ℝ, ∏ i ∈ s, (1 + t * v i) =
    1 + t * ∑ i ∈ s, v i + t ^ 2 / 2 * ((∑ i ∈ s, v i) ^ 2 - ∑ i ∈ s, v i ^ 2) + t ^ 3 * r t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, continuous_const, fun t => by simp⟩
  | insert j s hj ih =>
    obtain ⟨r, hr, h1⟩ := ih
    refine ⟨fun t => r t + v j * ((∑ i ∈ s, v i) ^ 2 - ∑ i ∈ s, v i ^ 2) / 2 + t * v j * r t, by fun_prop, fun t => ?_⟩
    rw [Finset.prod_insert hj, h1, Finset.sum_insert hj, Finset.sum_insert hj]; ring

/-- **The expansion of the energy of a box** at the cube, along any direction. -/
lemma eBox_expand (v : EuclideanSpace ℝ ι) : ∃ r : ℝ → ℝ, Continuous r ∧ ∀ t : ℝ,
    eBox (t • v) = 1 + t ^ 2 / 2 * (∑ i, v i ^ 2 - (∑ i, v i) ^ 2) + t ^ 3 * r t := by
  obtain ⟨r₀, hr₀, h0⟩ := prod_expand Finset.univ (v : ι → ℝ)
  choose r hr h1 using fun j => prod_expand (Finset.univ.erase j) (v : ι → ℝ)
  refine ⟨fun t => ∑ j, r j t - ((Fintype.card ι : ℝ) - 1) * r₀ t, by
    have := continuous_finsetSum Finset.univ fun j _ => hr j
    fun_prop, fun t => ?_⟩
  have e1 : ∀ i, 1 + (t • v) i = 1 + t * v i := fun i => by rw [PiLp.smul_apply, smul_eq_mul]
  rw [eBox]
  simp only [e1, h0, h1]
  have e2 : ∀ j, ∑ i ∈ Finset.univ.erase j, v i = ∑ i, v i - v j := fun j => by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]; ring
  have e3 : ∀ j, ∑ i ∈ Finset.univ.erase j, v i ^ 2 = ∑ i, v i ^ 2 - v j ^ 2 := fun j => by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]; ring
  simp only [e2, e3]
  set a := ∑ i, v i with ha
  set q := ∑ i, v i ^ 2 with hq
  have e4 : ∑ j, (1 + t * (a - v j) + t ^ 2 / 2 * ((a - v j) ^ 2 - (q - v j ^ 2)) + t ^ 3 * r j t) =
      (Fintype.card ι : ℝ) * (1 + t * a + t ^ 2 / 2 * (a ^ 2 - q)) - t * a - t ^ 2 * a * a + t ^ 2 * q + t ^ 3 * ∑ j, r j t := by
    have e5 : ∀ j, 1 + t * (a - v j) + t ^ 2 / 2 * ((a - v j) ^ 2 - (q - v j ^ 2)) + t ^ 3 * r j t =
        (1 + t * a + t ^ 2 / 2 * (a ^ 2 - q)) - t * v j - t ^ 2 * a * v j + t ^ 2 * v j ^ 2 + t ^ 3 * r j t := fun j => by ring
    simp only [e5]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
  rw [e4]; ring

/-- **The basis in which the second derivatives are diagonal**: the first vector is the change of the size. -/
lemma exists_boxBasis {d : ℕ} (hd : 2 ≤ d) : ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
    ∀ v, qf b (boxEig d) v = ∑ i, v i ^ 2 - (∑ i, v i) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  set j₀ : Fin d := ⟨0, hd0⟩ with hj₀
  set u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ => (Real.sqrt d)⁻¹ with hu
  have hun : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have e1 : ∑ i : Fin d, ‖u i‖ ^ 2 = 1 := by
      simp only [hu, Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt hdr.le]
      field_simp
    rw [e1, Real.sqrt_one]
  have horth : Orthonormal ℝ (({j₀} : Set (Fin d)).domRestrict fun _ => u) := by
    refine ⟨fun i => hun, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b j₀ = u := hb j₀ rfl
  refine ⟨b, fun v => ?_⟩
  have e1 : ⟪b j₀, v⟫_ℝ = (Real.sqrt d)⁻¹ * ∑ i, v i := by
    rw [hb0, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hu, mul_comm]
  have e2 : ∑ i, v i ^ 2 = ∑ j, ⟪b j, v⟫_ℝ ^ 2 := by
    rw [b.sum_sq_inner_right v, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have e3 : qf b (boxEig d) v = ∑ j, ⟪b j, v⟫_ℝ ^ 2 - d * ⟪b j₀, v⟫_ℝ ^ 2 := by
    rw [qf, ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀), ← Finset.sum_erase_add Finset.univ (fun j => ⟪b j, v⟫_ℝ ^ 2)
      (Finset.mem_univ j₀)]
    have e4 : ∑ j ∈ Finset.univ.erase j₀, boxEig d j * ⟪b j, v⟫_ℝ ^ 2 = ∑ j ∈ Finset.univ.erase j₀, ⟪b j, v⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have : (j : ℕ) ≠ 0 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
      rw [boxEig, ite_eq_right this, one_mul]
    have e5 : boxEig d j₀ = 1 - d := by rw [boxEig, ite_eq_left rfl]
    rw [e4, e5]; ring
  rw [e3, ← e2, e1, mul_pow, inv_pow, Real.sq_sqrt hdr.le]
  field_simp

/-- **The boxes have a nondegenerate saddle point** at the cube. -/
theorem box_shape {d : ℕ} (hd : 2 ≤ d) {a χ : EuclideanSpace ℝ (Fin d) → ℂ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0 = 1)
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : χ 0 = 1) (hχ0 : ∀ γ, (∃ j, 1 < |γ j|) → χ γ = 0) :
    ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)), Shape b (boxEig d) eBox a χ d := by
  obtain ⟨b, hb⟩ := exists_boxBasis hd
  refine ⟨b, ⟨by positivity, boxEig_ne_zero hd, contDiff_eBox, fun v => ?_, ha, ha0, hχ, hχ1, fun v hv => hχ0 v ?_⟩⟩
  · obtain ⟨r, hr, h1⟩ := eBox_expand v
    have h2 : (fun t : ℝ => eBox (t • v) - 1 - t ^ 2 / 2 * qf b (boxEig d) v) = fun t : ℝ => t ^ 2 * (t * r t) := by
      funext t; rw [h1, hb]; ring
    rw [h2]
    have h3 : (fun t : ℝ => t * r t) =o[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      have : Continuous fun t : ℝ => t * r t := by fun_prop
      have h4 := this.tendsto 0
      rwa [zero_mul] at h4
    have h5 := (Asymptotics.isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0)).mul_isLittleO h3
    simpa using h5
  · by_contra h
    push Not at h
    have h1 : ‖v‖ ≤ d := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
      have h2 : ∑ i : Fin d, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) (h i)
      refine h2.trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      nlinarith
    linarith

/-- **The activity of the critical cubes** in explicit form:
`Y(w) = A w^β e^(-w) (2π/((1-d) w))^(1/2) (2π/w)^((d-1)/2)`. -/
lemma Ysh_box {d : ℕ} (hd : 2 ≤ d) (A : ℂ) (β : ℝ) (w : ℂ) : Ysh (boxEig d) A β w = A * w ^ (β : ℂ) * Complex.exp (-w) *
    ((2 * Real.pi / ((1 - d) * w)) ^ (1 / 2 : ℂ) * ((2 * Real.pi / w) ^ (1 / 2 : ℂ)) ^ (d - 1)) := by
  have hd0 : 0 < d := by omega
  set j₀ : Fin d := ⟨0, hd0⟩ with hj₀
  rw [Ysh, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have e1 : boxEig d j₀ = 1 - d := by rw [boxEig, ite_eq_left rfl]
  have e2 : ∏ j ∈ Finset.univ.erase j₀, (2 * Real.pi / ((boxEig d j : ℂ) * w)) ^ (1 / 2 : ℂ) =
      ((2 * Real.pi / w) ^ (1 / 2 : ℂ)) ^ (d - 1) := by
    have e3 : ∏ j ∈ Finset.univ.erase j₀, (2 * Real.pi / ((boxEig d j : ℂ) * w)) ^ (1 / 2 : ℂ) =
        ∏ _j ∈ Finset.univ.erase j₀, (2 * Real.pi / w) ^ (1 / 2 : ℂ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have : (j : ℕ) ≠ 0 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
      rw [boxEig, ite_eq_right this, Complex.ofReal_one, one_mul]
    rw [e3, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [e2, e1]; push_cast; rfl

/-- **Droplets of fluctuating shape, boxes: the gas law.** Boxes `x + ∏ [0, 1 + γ_j)` in `d ≥ 2` dimensions with
independent sides have the weights `f_w(γ) = A w^β e^(-w e(γ)) a(γ) χ(γ/ε)`, where `e` is the energy of a box in units of
the one of the critical cube, `a` and `χ` are smooth with `a(0) = χ(0) = 1`, and `χ(γ) = 0` if some `|γ_j| > 1`. Let
`1/3 ≤ ϑ < 1/2`. For every `ρ` below the critical activity and every `c ≥ 1` there are `w₀` and `C`, which depend on `d`,
`a`, `χ`, `ϑ`, `ρ` and `c` only. If `|w| ≥ w₀`, `|Re w| ≤ c ln |w|`, `|Y(w)| ≤ ρ` and `c⁻¹ |w|^(-ϑ) ≤ ε ≤ c |w|^(-ϑ)`, then
the partition function has no zeros for `|z| ≤ 1`, and its logarithm differs from the one of the unit cubes at the
activity `Y(w)` by at most `C |Λ| |w|^(-c₀)` with `c₀ = (1 - 2 ϑ)/2`, in every bounded region. -/
theorem boxes_gas_law {d : ℕ} (hd : 2 ≤ d) {a χ : EuclideanSpace ℝ (Fin d) → ℂ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0 = 1)
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : χ 0 = 1) (hχ0 : ∀ γ, (∃ j, 1 < |γ j|) → χ γ = 0) {ϑ : ℝ} (h1 : 1 / 3 ≤ ϑ) (h2 : ϑ < 1 / 2)
    {ρ c : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc (Fin d → ℝ)) (hc : 1 ≤ c) :
    ∃ C w₀ : ℝ, 0 < C ∧ ∀ (A : ℂ) (β : ℝ) (w : ℂ), w₀ ≤ ‖w‖ → |w.re| ≤ c * Real.log ‖w‖ → ‖Ysh (boxEig d) A β w‖ ≤ ρ →
      ∀ ε : ℝ, c⁻¹ * ‖w‖ ^ (-ϑ) ≤ ε → ε ≤ c * ‖w‖ ^ (-ϑ) → ∀ {Λ : Set (Fin d → ℝ)}, MeasurableSet Λ → Bornology.IsBounded Λ →
        ∃ ℓ : ℂ → ℂ, IsLog (XiK volume boxK (fsh eBox a χ A β ε w) Λ) ℓ ∧
          ‖ℓ 1 - HardSpheres.logXi 1 Λ (Ysh (boxEig d) A β w)‖ ≤ C * volume.real Λ * ‖w‖ ^ (-((1 - 2 * ϑ) / 2)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨b, h⟩ := box_shape hd ha ha0 hχ hχ1 hχ0
  exact shape_gas_law (box_shapeGas h hχ0 h1 h2) h2 hρ hρy hc

/-- **Droplets of fluctuating shape, boxes: zeros.** For every `δ ≤ 1/2` there are `κ > 0` and a set `𝓛` of regions that
contains all sufficiently large ones. Both depend on `d` and `δ` only. For all `a`, `χ`, `ϑ`, `β` and `A ≠ 0` as in the gas
law, the equation `Y(w) = -yc` has the solutions `w_k = 2 π i k + (β - d/2) ln (2 π k) + O(1)`, and there is `k₁` with the
following property. For `k ≥ k₁`, `ε = |w_k|^(-ϑ)` and every `Λ ∈ 𝓛` the function `w ↦ Ξ_Λ[f_w]` has more than `κ |Λ|` zeros
with `|w - w_k| < δ`. -/
theorem boxes_zeros {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ 𝓛 ∈ vanHove (Fin d → ℝ), ∀ {a χ : EuclideanSpace ℝ (Fin d) → ℂ}, ContDiff ℝ ∞ a → a 0 = 1 →
      ContDiff ℝ ∞ χ → χ 0 = 1 → (∀ γ, (∃ j, 1 < |γ j|) → χ γ = 0) → ∀ {ϑ : ℝ}, 1 / 3 ≤ ϑ → ϑ < 1 / 2 →
        ∀ (β : ℝ) {A : ℂ}, A ≠ 0 → ∃ (wk : ℕ → ℂ) (C : ℝ) (k₁ : ℕ),
          (∀ k ≥ k₁, ‖wk k - (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I +
            (((β - (d : ℝ) / 2) * Real.log (2 * Real.pi * k) : ℝ) : ℂ))‖ ≤ C ∧
              Ysh (boxEig d) A β (wk k) = -(yc (Fin d → ℝ) : ℂ)) ∧
          ∀ Λ ∈ 𝓛, ∀ k ≥ k₁, ManyZeros (fun w => XiK volume boxK (fsh eBox a χ A β (‖wk k‖ ^ (-ϑ)) w) Λ 1)
            (ball (wk k) δ) (ball (wk k) δ) (κ * volume.real Λ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨κ, hκ, 𝓛, h𝓛, hz⟩ := shape_zeros_sequence (E := Fin d → ℝ) hδ hδ1
  refine ⟨κ, hκ, 𝓛, h𝓛, fun {a χ} ha ha0 hχ hχ1 hχ0 {ϑ} h1 h2 β {A} hA => ?_⟩
  obtain ⟨b, h⟩ := box_shape hd ha ha0 hχ hχ1 hχ0
  have key := hz h (box_shapeGas h hχ0 h1 h2) (by linarith) h2 β hA
  simp only [Fintype.card_fin] at key
  exact key

end BoxEnergy

end

section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal InnerProductSpace ContDiff Pointwise

/-! ## 9. Symmetric matrices as parameters -/

section SymMat

variable {d : ℕ}

/-- The parameters of an ellipsoid: the coordinates of a symmetric matrix in an orthonormal basis for the scalar product
`tr γ γ'`. The coordinates are labelled by the unordered pairs `s(i, j)`. -/
abbrev SymV (d : ℕ) : Type := EuclideanSpace ℝ (Sym2 (Fin d))

/-- The normalization of the elements: `1` on the diagonal and `1/√2` elsewhere. -/
noncomputable def cof (i j : Fin d) : ℝ := if i = j then 1 else (Real.sqrt 2)⁻¹

/-- **The symmetric matrix** with the coordinates `γ`. -/
noncomputable def symM (γ : SymV d) (i j : Fin d) : ℝ := cof i j * γ s(i, j)

lemma cof_comm (i j : Fin d) : cof i j = cof j i := by
  rw [cof, cof]; simp only [eq_comm]

lemma symM_comm (γ : SymV d) (i j : Fin d) : symM γ i j = symM γ j i := by
  rw [symM, symM, cof_comm, Sym2.eq_swap]

lemma symM_add (γ γ' : SymV d) (i j : Fin d) : symM (γ + γ') i j = symM γ i j + symM γ' i j := by
  rw [symM, symM, symM, PiLp.add_apply]; ring

lemma symM_smul (c : ℝ) (γ : SymV d) (i j : Fin d) : symM (c • γ) i j = c * symM γ i j := by
  rw [symM, symM, PiLp.smul_apply, smul_eq_mul]; ring

/-- **The scalar product of the coordinates is the trace of the product of the matrices.** -/
lemma sum_symM_mul (γ γ' : SymV d) : ∑ i, ∑ j, symM γ i j * symM γ' i j = ⟪γ, γ'⟫_ℝ := by
  classical
  have h1 : ∑ i, ∑ j, symM γ i j * symM γ' i j = ∑ q : Fin d × Fin d, symM γ q.1 q.2 * symM γ' q.1 q.2 := by
    rw [Fintype.sum_prod_type]
  rw [h1, ← Finset.sum_fiberwise (s := Finset.univ) (g := fun q : Fin d × Fin d => s(q.1, q.2)), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  induction p using Sym2.ind with
  | _ a b =>
    have h2 : ⟪γ s(a, b), γ' s(a, b)⟫_ℝ = γ s(a, b) * γ' s(a, b) := by simp [mul_comm]
    rw [h2]
    by_cases hab : a = b
    · subst hab
      have h3 : Finset.univ.filter (fun q : Fin d × Fin d => s(q.1, q.2) = s(a, a)) = {(a, a)} := by
        ext q; simp [Prod.ext_iff]
      rw [h3, Finset.sum_singleton]; simp [symM, cof]
    · have h3 : Finset.univ.filter (fun q : Fin d × Fin d => s(q.1, q.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext q; simp [Prod.ext_iff]
      have h4 : ((a, b) : Fin d × Fin d) ≠ (b, a) := fun h => hab (Prod.ext_iff.1 h).1
      rw [h3, Finset.sum_pair h4]
      have h5 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hba : b ≠ a := fun h => hab h.symm
      have e1 : (s(b, a) : Sym2 (Fin d)) = s(a, b) := Sym2.eq_swap
      simp only [symM, cof, hab, hba, ite_false, e1]
      linear_combination (2 * γ s(a, b) * γ' s(a, b)) * h5

/-- The matrix with the elements `n_i n_j`. -/
noncomputable def nnV (n : EuclideanSpace ℝ (Fin d)) : SymV d :=
  WithLp.toLp 2 (Sym2.lift ⟨fun i j => n i * n j * (if i = j then 1 else Real.sqrt 2), fun i j => by
    simp only [eq_comm (a := i), mul_comm (n i)]⟩)

lemma symM_nnV (n : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : symM (nnV n) i j = n i * n j := by
  have h1 : nnV n s(i, j) = n i * n j * (if i = j then 1 else Real.sqrt 2) := rfl
  rw [symM, h1, cof]
  split_ifs
  · ring
  · have : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 := inv_mul_cancel₀ (by positivity)
    linear_combination (n i * n j) * this

/-- The unit matrix. -/
noncomputable def oneV (d : ℕ) : SymV d :=
  WithLp.toLp 2 (Sym2.lift ⟨fun i j => if i = j then 1 else 0, fun i j => by simp only [eq_comm]⟩)

lemma symM_oneV (i j : Fin d) : symM (oneV d) i j = if i = j then 1 else 0 := by
  have h1 : oneV d s(i, j) = if i = j then 1 else 0 := rfl
  rw [symM, h1, cof]
  split_ifs <;> simp

/-- **The linear map** with the matrix `γ`. -/
noncomputable def symT (d : ℕ) : SymV d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mk₂ ℝ (fun γ x => WithLp.toLp 2 fun i => ∑ j, symM γ i j * x j)
    (fun γ γ' x => by
      ext i
      show ∑ j, symM (γ + γ') i j * x j = ∑ j, symM γ i j * x j + ∑ j, symM γ' i j * x j
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [symM_add]; ring)
    (fun c γ x => by
      ext i
      show ∑ j, symM (c • γ) i j * x j = c * ∑ j, symM γ i j * x j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [symM_smul]; ring)
    (fun γ x y => by
      ext i
      show ∑ j, symM γ i j * (x j + y j) = ∑ j, symM γ i j * x j + ∑ j, symM γ i j * y j
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring)
    (fun c γ x => by
      ext i
      show ∑ j, symM γ i j * (c * x j) = c * ∑ j, symM γ i j * x j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)

lemma symT_apply (γ : SymV d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : symT d γ x i = ∑ j, symM γ i j * x j := rfl

lemma inner_symT (γ : SymV d) (x y : EuclideanSpace ℝ (Fin d)) : ⟪x, symT d γ y⟫_ℝ = ∑ i, ∑ j, symM γ i j * (x i * y j) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ⟪x i, symT d γ y i⟫_ℝ = x i * symT d γ y i := by simp [mul_comm]
  rw [h1, symT_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The map is symmetric. -/
lemma symT_symm (γ : SymV d) (x y : EuclideanSpace ℝ (Fin d)) : ⟪symT d γ x, y⟫_ℝ = ⟪x, symT d γ y⟫_ℝ := by
  rw [real_inner_comm, inner_symT, inner_symT, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [symM_comm]; ring

/-- **The diagonal element** `n·γn` is the scalar product with the matrix `n n`. -/
lemma inner_nnV (γ : SymV d) (n : EuclideanSpace ℝ (Fin d)) : ⟪γ, nnV n⟫_ℝ = ⟪n, symT d γ n⟫_ℝ := by
  rw [← sum_symM_mul, inner_symT]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [symM_nnV]

lemma norm_nnV (n : EuclideanSpace ℝ (Fin d)) : ‖nnV n‖ = ‖n‖ ^ 2 := by
  have h1 : ‖nnV n‖ ^ 2 = (‖n‖ ^ 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← sum_symM_mul]
    have h2 : ‖n‖ ^ 2 = ∑ i, n i ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [h2, sq (∑ i, n i ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [symM_nnV]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).1 h1

/-- The operator norm is at most the norm of the parameters. -/
lemma norm_symT_le (γ : SymV d) (x : EuclideanSpace ℝ (Fin d)) : ‖symT d γ x‖ ≤ ‖γ‖ * ‖x‖ := by
  have hsq : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 = ∑ i, y i ^ 2 := fun y => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have h1 : ‖symT d γ x‖ ^ 2 ≤ (‖γ‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, hsq, ← real_inner_self_eq_norm_sq γ, ← sum_symM_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [symT_apply]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => symM γ i j) (fun j => x j)
    rw [← hsq x] at h2
    refine h2.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1

end SymMat

/-! ### Ellipsoids near the unit ball -/

section EllGeometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A A' : E →ₗ[ℝ] E} {ε : ℝ}

/-- The map `1 + A`. -/
def onePlus (A : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := LinearMap.id + A

lemma onePlus_apply (A : E →ₗ[ℝ] E) (u : E) : onePlus A u = u + A u := rfl

lemma onePlus_surjective (hA : ∀ x, ‖A x‖ ≤ ε * ‖x‖) (h1 : ε < 1) : Function.Surjective (onePlus A) := by
  refine (LinearMap.injective_iff_surjective).1 ((injective_iff_map_eq_zero _).2 fun u hu => ?_)
  have h2 : u = -A u := eq_neg_of_add_eq_zero_left hu
  have h3 : ‖u‖ ≤ ε * ‖u‖ := by
    calc ‖u‖ = ‖A u‖ := by conv_lhs => rw [h2, norm_neg]
      _ ≤ _ := hA u
  have h4 : ‖u‖ ≤ 0 := by nlinarith [norm_nonneg u]
  exact norm_le_zero_iff.1 h4

/-- The length of `n + A n` to second order. -/
lemma norm_onePlus_le (hA : ∀ x, ‖A x‖ ≤ ε * ‖x‖) (h1 : ε ≤ 1 / 10) {n : E} (hn : ‖n‖ = 1) :
    ‖n + A n‖ ≤ 1 + ⟪n, A n⟫_ℝ + ε ^ 2 / 2 := by
  have h2 : ‖A n‖ ≤ ε := by have := hA n; rwa [hn, mul_one] at this
  have h3 : |⟪n, A n⟫_ℝ| ≤ ε := by
    refine (abs_real_inner_le_norm _ _).trans ?_; rw [hn, one_mul]; exact h2
  have h4 := abs_le.1 h3
  have h5 : ‖n + A n‖ ^ 2 ≤ (1 + ⟪n, A n⟫_ℝ + ε ^ 2 / 2) ^ 2 := by
    rw [norm_add_sq_real, hn]
    have h6 : ‖A n‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (⟪n, A n⟫_ℝ + ε ^ 2 / 2)]
  exact (sq_le_sq₀ (norm_nonneg _) (by nlinarith [h4.1])).1 h5

variable [MeasurableSpace E] [BorelSpace E]

/-- **The ellipsoid** `(1 + A) K`, where `K` is the ball of unit diameter. -/
noncomputable def ellK (A : E →ₗ[ℝ] E) : Set E := onePlus A '' closedBall 0 (1 / 2)

/-- The function that decides whether two ellipsoids at the distance `y` overlap, up to terms of second order. -/
noncomputable def ellF (A A' : E →ₗ[ℝ] E) (y : E) : ℝ :=
  1 - ‖y‖ + ⟪‖y‖⁻¹ • y, A (‖y‖⁻¹ • y)⟫_ℝ / 2 + ⟪‖y‖⁻¹ • y, A' (‖y‖⁻¹ • y)⟫_ℝ / 2

lemma mem_vadd_ellK (A : E →ₗ[ℝ] E) (x p : E) : p ∈ x +ᵥ ellK A ↔ ∃ u, ‖u‖ ≤ 1 / 2 ∧ p = x + (u + A u) := by
  constructor
  · rintro ⟨q, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, mem_closedBall_zero_iff.1 hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, mem_closedBall_zero_iff.2 hu, rfl⟩, rfl⟩

/-! ### Convex bodies and their support functions -/

section Support

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The support function** `h_K(n) = max_{p ∈ K} n·p` of a body. -/
noncomputable def supp (K : Set F) (n : F) : ℝ := sSup ((fun p => ⟪n, p⟫_ℝ) '' K)

lemma supp_bdd {K : Set F} (hK : IsCompact K) (n : F) : BddAbove ((fun p => ⟪n, p⟫_ℝ) '' K) :=
  (hK.image (by fun_prop)).bddAbove

lemma le_supp {K : Set F} (hK : IsCompact K) (n : F) {p : F} (hp : p ∈ K) : ⟪n, p⟫_ℝ ≤ supp K n :=
  le_csSup (supp_bdd hK n) ⟨p, hp, rfl⟩

lemma supp_le {K : Set F} (hne : K.Nonempty) {n : F} {c : ℝ} (h : ∀ p ∈ K, ⟪n, p⟫_ℝ ≤ c) : supp K n ≤ c := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨p, hp, rfl⟩; exact h p hp

/-- The support function of the translated body `x + K`. -/
lemma supp_vadd {K : Set F} (hK : IsCompact K) (hne : K.Nonempty) (x n : F) : supp (x +ᵥ K) n = ⟪n, x⟫_ℝ + supp K n := by
  have hK' : IsCompact (x +ᵥ K) := hK.vadd x
  refine le_antisymm (supp_le hne.vadd_set ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    show ⟪n, x + p⟫_ℝ ≤ _
    rw [inner_add_right]; exact add_le_add le_rfl (le_supp hK n hp)
  · have h1 : supp K n ≤ supp (x +ᵥ K) n - ⟪n, x⟫_ℝ := supp_le hne fun p hp => by
      have h2 : ⟪n, x + p⟫_ℝ ≤ supp (x +ᵥ K) n := le_supp hK' n ⟨p, hp, rfl⟩
      rw [inner_add_right] at h2; linarith
    linarith

variable [CompleteSpace F]

/-- **The criterion of overlap for convex bodies.** The interiors of two convex bodies `K` and `K'` have no common point if and
only if a hyperplane separates the bodies: there is a unit vector `n` with `h_K(n) + h_(K')(-n) ≤ 0`. -/
theorem disjoint_iff_supp {K K' : Set F} (hK : Convex ℝ K) (hK' : Convex ℝ K') (cK : IsCompact K) (cK' : IsCompact K')
    (iK : (interior K).Nonempty) (iK' : (interior K').Nonempty) :
    interior K ∩ interior K' = ∅ ↔ ∃ n : F, ‖n‖ = 1 ∧ supp K n + supp K' (-n) ≤ 0 := by
  have hne := iK.mono interior_subset
  have hne' := iK'.mono interior_subset
  constructor
  · intro h
    have hd : Disjoint (interior K) K' := by
      -- an interior point of `K` in `K'` is a limit of interior points of `K'`
      rw [Set.disjoint_left]
      intro p hp hp'
      have h1 : p ∈ closure (interior K') := by
        rw [hK'.closure_interior_eq_closure_of_nonempty_interior iK']; exact subset_closure hp'
      obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 h1 _ isOpen_interior hp
      have h2 : q ∈ interior K ∩ interior K' := ⟨hq, hq'⟩
      rw [h] at h2; exact h2
    obtain ⟨f, u, hf, h1, h2⟩ := geometric_hahn_banach_of_nonempty_interior hK hK' hd iK hne'
    -- the linear function is a scalar product
    set m := (InnerProductSpace.toDual ℝ F).symm f with hm
    have hfm : ∀ p, f p = ⟪m, p⟫_ℝ := fun p => (InnerProductSpace.toDual_symm_apply).symm
    have hm0 : 0 < ‖m‖ := norm_pos_iff.2 fun h0 => hf (by
      ext p; rw [hfm, h0, inner_zero_left]; rfl)
    refine ⟨‖m‖⁻¹ • m, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm0.ne'], ?_⟩
    have h3 : supp K (‖m‖⁻¹ • m) ≤ ‖m‖⁻¹ * u := supp_le hne fun p hp => by
      rw [real_inner_smul_left, ← hfm]; exact mul_le_mul_of_nonneg_left (h1 p hp) (by positivity)
    have h4 : supp K' (-(‖m‖⁻¹ • m)) ≤ -(‖m‖⁻¹ * u) := supp_le hne' fun p hp => by
      rw [inner_neg_left, real_inner_smul_left, ← hfm]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (h2 p hp) (by positivity))
    linarith
  · rintro ⟨n, hn, h⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨hp, hp'⟩
    -- a common interior point can be moved in the direction of `n`
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
    have h1 : p + (r / 2) • n ∈ K := interior_subset (hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith))
    have h2 := le_supp cK n h1
    have h3 := le_supp cK' (-n) (interior_subset hp')
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at h2
    rw [inner_neg_left] at h3
    linarith

/-- **The criterion of overlap**: two convex bodies at the positions `x` and `x'` overlap if and only if `h_K(n) + h_(K')(-n) > n·(x' - x)`
for every direction `n`. -/
theorem overlap_iff_supp {K K' : Set F} (hK : Convex ℝ K) (hK' : Convex ℝ K') (cK : IsCompact K) (cK' : IsCompact K')
    (iK : (interior K).Nonempty) (iK' : (interior K').Nonempty) (x x' : F) :
    (interior (x +ᵥ K) ∩ interior (x' +ᵥ K')).Nonempty ↔ ∀ n : F, ‖n‖ = 1 → ⟪n, x' - x⟫_ℝ < supp K n + supp K' (-n) := by
  have hne := iK.mono interior_subset
  have hne' := iK'.mono interior_subset
  rw [Set.nonempty_iff_ne_empty, Ne, disjoint_iff_supp (hK.vadd x) (hK'.vadd x') (cK.vadd x) (cK'.vadd x')
    (by rw [interior_vadd]; exact iK.vadd_set) (by rw [interior_vadd]; exact iK'.vadd_set)]
  push Not
  refine forall₂_congr fun n _ => ?_
  rw [supp_vadd cK hne, supp_vadd cK' hne', inner_neg_left, inner_sub_right]
  constructor <;> intro h <;> linarith

end Support

/-! ### The support function of an ellipsoid -/

/-- An ellipsoid is convex. -/
lemma convex_ellK (A : E →ₗ[ℝ] E) : Convex ℝ (ellK A) := (convex_closedBall _ _).linear_image _

lemma compact_ellK (A : E →ₗ[ℝ] E) : IsCompact (ellK A) :=
  (isCompact_closedBall _ _).image (onePlus A).continuous_of_finiteDimensional

lemma interior_ellK (hA : ∀ x, ‖A x‖ ≤ ε * ‖x‖) (h1 : ε < 1) : (interior (ellK A)).Nonempty := by
  have h2 : IsOpen (onePlus A '' ball 0 (1 / 2)) :=
    (onePlus A).isOpenMap_of_finiteDimensional (onePlus_surjective hA h1) _ isOpen_ball
  have h3 : onePlus A '' ball 0 (1 / 2) ⊆ interior (ellK A) := h2.subset_interior_iff.2 (image_mono ball_subset_closedBall)
  exact ⟨onePlus A 0, h3 ⟨0, by simp, rfl⟩⟩

/-- **The support function of `(1 + A) K`** is `½ |(1 + A) n|` for a symmetric map `A`. -/
lemma supp_ellK (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (n : E) : supp (ellK A) n = ‖n + A n‖ / 2 := by
  have hne : (ellK A).Nonempty := ⟨_, ⟨0, by simp, rfl⟩⟩
  have h1 : ∀ u, ⟪n, onePlus A u⟫_ℝ = ⟪n + A n, u⟫_ℝ := fun u => by
    rw [onePlus_apply, inner_add_right, inner_add_left, hs]
  refine le_antisymm (supp_le hne ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩
    rw [h1]
    refine (real_inner_le_norm _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hu) (norm_nonneg (n + A n))
    linarith
  · rcases (norm_nonneg (n + A n)).eq_or_lt with h0 | h0
    · rw [← h0, zero_div]
      have h2 := le_supp (compact_ellK A) n (p := onePlus A 0) ⟨0, by simp, rfl⟩
      rwa [map_zero, inner_zero_right] at h2
    · have h2 := le_supp (compact_ellK A) n (p := onePlus A ((2 * ‖n + A n‖)⁻¹ • (n + A n))) ⟨_, by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_mul, norm_norm, Real.norm_ofNat]
        refine le_of_eq ?_; field_simp, rfl⟩
      rw [h1, real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
      refine le_trans (le_of_eq ?_) h2
      field_simp

/-- **The criterion of overlap for ellipsoids.** -/
theorem ell_contact (hA : ∀ x, ‖A x‖ ≤ ε * ‖x‖) (hA' : ∀ x, ‖A' x‖ ≤ ε * ‖x‖) (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hs' : ∀ x y, ⟪A' x, y⟫_ℝ = ⟪x, A' y⟫_ℝ) (h1 : ε < 1) (x x' : E) :
    (interior (x +ᵥ ellK A) ∩ interior (x' +ᵥ ellK A')).Nonempty ↔
      ∀ n : E, ‖n‖ = 1 → 0 < ‖n + A n‖ / 2 + ‖n + A' n‖ / 2 - ⟪n, x' - x⟫_ℝ := by
  rw [overlap_iff_supp (convex_ellK A) (convex_ellK A') (compact_ellK A) (compact_ellK A') (interior_ellK hA h1)
    (interior_ellK hA' h1)]
  refine forall₂_congr fun n _ => ?_
  rw [supp_ellK hs, supp_ellK hs', map_neg, ← neg_add, norm_neg]
  constructor <;> intro h <;> linarith

/-- The length of `n + A n` from below, to second order. -/
lemma le_norm_onePlus {n : E} (hn : ‖n‖ = 1) (A : E →ₗ[ℝ] E) : 1 + ⟪n, A n⟫_ℝ ≤ ‖n + A n‖ := by
  have h1 := real_inner_le_norm n (n + A n)
  rw [inner_add_right, real_inner_self_eq_norm_sq, hn] at h1
  linarith

/-- **The estimate for all directions**: the bracket in `ell_contact` is at least `ℓ - 4 ε²` for every direction
`n`. With `m = n - ŷ` one has `n·y = |y| - ½ |y| |m|²`, and the terms with `A` change by at most `2 ε |m|`. -/
lemma ell_bracket (hA : ∀ x, ‖A x‖ ≤ ε * ‖x‖) (hA' : ∀ x, ‖A' x‖ ≤ ε * ‖x‖) {y : E} (hy : 1 / 2 ≤ ‖y‖)
    {n : E} (hn : ‖n‖ = 1) : ellF A A' y - 4 * ε ^ 2 ≤ ‖n + A n‖ / 2 + ‖n + A' n‖ / 2 - ⟪n, y⟫_ℝ := by
  have hy0 : 0 < ‖y‖ := by linarith
  set e := ‖y‖⁻¹ • y with he
  have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
  have hey : ‖y‖ • e = y := by rw [he, smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
  set m := n - e with hm
  set t := ‖m‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  -- `n·y = |y| - ½ |y| |n - ŷ|²`
  have h2 : ⟪n, y⟫_ℝ = ‖y‖ - ‖y‖ * t ^ 2 / 2 := by
    have h3 : t ^ 2 = 2 - 2 * ⟪n, e⟫_ℝ := by rw [ht, hm, norm_sub_sq_real, hn, hen]; ring
    rw [← hey, real_inner_smul_right, hey, h3]; ring
  -- the terms with the matrices
  have h4 : ∀ {B : E →ₗ[ℝ] E}, (∀ x, ‖B x‖ ≤ ε * ‖x‖) → ⟪e, B e⟫_ℝ - 2 * ε * t ≤ ⟪n, B n⟫_ℝ := fun {B} hB => by
    have h5 : ⟪n, B n⟫_ℝ - ⟪e, B e⟫_ℝ = ⟪m, B n⟫_ℝ + ⟪e, B m⟫_ℝ := by
      rw [hm, map_sub, inner_sub_left, inner_sub_right]; ring
    have h6 : -(ε * t) ≤ ⟪m, B n⟫_ℝ := by
      have h7 := (abs_real_inner_le_norm m (B n)).trans (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _))
      rw [hn, mul_one] at h7; linarith [neg_abs_le ⟪m, B n⟫_ℝ]
    have h8 : -(ε * t) ≤ ⟪e, B m⟫_ℝ := by
      have h7 := (abs_real_inner_le_norm e (B m)).trans (mul_le_mul_of_nonneg_left (hB m) (norm_nonneg _))
      rw [hen, one_mul] at h7; linarith [neg_abs_le ⟪e, B m⟫_ℝ]
    linarith
  have h5 := le_norm_onePlus hn A
  have h6 := le_norm_onePlus hn A'
  have h7 := h4 hA
  have h8 := h4 hA'
  have h9 : 0 ≤ ‖y‖ * t ^ 2 / 2 - 2 * ε * t + 4 * ε ^ 2 := by
    have h10 : 1 / 2 * t ^ 2 / 2 ≤ ‖y‖ * t ^ 2 / 2 := by have := mul_le_mul_of_nonneg_right hy (sq_nonneg t); linarith
    nlinarith [sq_nonneg (t / 2 - 2 * ε)]
  rw [ellF, ← he, h2]; linarith

/-- **Ellipsoids that overlap**: if `ellF > 4 ε²`, the bracket in `ell_contact` is positive for all directions. -/
lemma ell_overlap {μ : Measure E} [μ.IsOpenPosMeasure] (hA : ∀ x, ‖A x‖ ≤ ε * ‖x‖) (hA' : ∀ x, ‖A' x‖ ≤ ε * ‖x‖)
    (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (hs' : ∀ x y, ⟪A' x, y⟫_ℝ = ⟪x, A' y⟫_ℝ) (h1 : ε ≤ 1 / 10)
    {x x' : E} (hx : 1 / 2 ≤ ‖x' - x‖) (h : 4 * ε ^ 2 < ellF A A' (x' - x)) :
    0 < μ ((x +ᵥ ellK A) ∩ (x' +ᵥ ellK A')) := by
  refine lt_of_lt_of_le ((isOpen_interior.inter isOpen_interior).measure_pos μ
    ((ell_contact hA hA' hs hs' (by linarith) x x').2 fun n hn => ?_))
    (measure_mono (inter_subset_inter interior_subset interior_subset))
  linarith [ell_bracket hA hA' hx hn]

/-- **Ellipsoids that do not overlap**: if `ellF < -ε²/2`, the bracket in `ell_contact` is negative for `n = y/|y|`. -/
lemma ell_apart {μ : Measure E} [μ.IsAddHaarMeasure] (hA : ∀ x, ‖A x‖ ≤ ε * ‖x‖) (hA' : ∀ x, ‖A' x‖ ≤ ε * ‖x‖)
    (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (hs' : ∀ x y, ⟪A' x, y⟫_ℝ = ⟪x, A' y⟫_ℝ) (h1 : ε ≤ 1 / 10)
    {x x' : E} (hx : x' - x ≠ 0) (h : ellF A A' (x' - x) < -(ε ^ 2 / 2)) :
    μ ((x +ᵥ ellK A) ∩ (x' +ᵥ ellK A')) = 0 := by
  have hint : interior (x +ᵥ ellK A) ∩ interior (x' +ᵥ ellK A') = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, ell_contact hA hA' hs hs' (by linarith)]
    push Not
    set y := x' - x with hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hx
    set n := ‖y‖⁻¹ • y with hn
    have hnn : ‖n‖ = 1 := by rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
    refine ⟨n, hnn, ?_⟩
    have h4 : ⟪n, y⟫_ℝ = ‖y‖ := by rw [hn, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
    have h8 := norm_onePlus_le hA h1 hnn
    have h9 := norm_onePlus_le hA' h1 hnn
    rw [ellF, ← hn] at h
    rw [h4]; linarith
  -- the boundary of a convex body has measure zero
  have hb : ∀ {B : E →ₗ[ℝ] E} (z : E), μ ((z +ᵥ ellK B) \ interior (z +ᵥ ellK B)) = 0 := fun {B} z => by
    have h2 := ((convex_ellK B).vadd z).addHaar_frontier μ
    exact measure_mono_null (show (z +ᵥ ellK B) \ interior (z +ᵥ ellK B) ⊆ frontier (z +ᵥ ellK B) from
      fun p hp => ⟨subset_closure hp.1, hp.2⟩) h2
  refine measure_mono_null (t := ((x +ᵥ ellK A) \ interior (x +ᵥ ellK A)) ∪ ((x' +ᵥ ellK A') \ interior (x' +ᵥ ellK A')))
    (fun p hp => ?_) (measure_union_null (hb x) (hb x'))
  by_cases h2 : p ∈ interior (x +ᵥ ellK A)
  · refine Or.inr ⟨hp.2, fun h3 => ?_⟩
    have h4 : p ∈ interior (x +ᵥ ellK A) ∩ interior (x' +ᵥ ellK A') := ⟨h2, h3⟩
    rw [hint] at h4; exact h4
  · exact Or.inl ⟨hp.1, h2⟩

end EllGeometry

/-! ### The rule of overlap is measurable -/

section MeasOverlap

/-- For bodies `K(γ)` such that the set of all `(γ, y)` with `y ∈ K(γ)` is measurable, the rule of overlap is
measurable. -/
lemma measurableSet_bodies {E P : Type} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [SFinite (volume : Measure E)] [MeasurableSpace P] {K : P → Set E} (hK : MeasurableSet {q : P × E | q.2 ∈ K q.1}) :
    MeasurableSet {p : (E × P) × (E × P) | 0 < volume ((p.1.1 +ᵥ K p.1.2) ∩ (p.2.1 +ᵥ K p.2.2))} := by
  set s : Set (((E × P) × (E × P)) × E) := {q | -q.1.1.1 + q.2 ∈ K q.1.1.2 ∧ -q.1.2.1 + q.2 ∈ K q.1.2.2} with hs
  have h1 : MeasurableSet s := by
    have e1 : Measurable fun q : ((E × P) × (E × P)) × E => (q.1.1.2, -q.1.1.1 + q.2) :=
      measurable_fst.fst.snd.prodMk (measurable_fst.fst.fst.neg.add measurable_snd)
    have e2 : Measurable fun q : ((E × P) × (E × P)) × E => (q.1.2.2, -q.1.2.1 + q.2) :=
      measurable_fst.snd.snd.prodMk (measurable_fst.snd.fst.neg.add measurable_snd)
    exact (e1 hK).inter (e2 hK)
  have h2 : Measurable fun p : (E × P) × (E × P) => (volume : Measure E) (Prod.mk p ⁻¹' s) := measurable_measure_prodMk_left h1
  have h3 : {p : (E × P) × (E × P) | 0 < volume ((p.1.1 +ᵥ K p.1.2) ∩ (p.2.1 +ᵥ K p.2.2))} =
      (fun p : (E × P) × (E × P) => (volume : Measure E) (Prod.mk p ⁻¹' s)) ⁻¹' Ioi 0 := by
    ext p
    have e1 : Prod.mk p ⁻¹' s = (p.1.1 +ᵥ K p.1.2) ∩ (p.2.1 +ᵥ K p.2.2) := by
      ext u
      simp only [hs, mem_preimage, mem_ofPred_eq, mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    show 0 < volume _ ↔ 0 < volume _
    rw [e1]
  rw [h3]; exact h2 measurableSet_Ioi

variable {d : ℕ}

lemma continuous_symT : Continuous fun q : SymV d × EuclideanSpace ℝ (Fin d) => symT d q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous fun q : SymV d × EuclideanSpace ℝ (Fin d) => q.1 s(i, j) := by fun_prop
  have h2 : Continuous fun q : SymV d × EuclideanSpace ℝ (Fin d) => q.2 j := by fun_prop
  exact (continuous_const.mul h1).mul h2

/-- **The ellipsoid** `(1 + γ) K` for a symmetric matrix `γ`, where `K` is the ball of unit diameter. -/
noncomputable def ellipK (d : ℕ) (γ : SymV d) : Set (EuclideanSpace ℝ (Fin d)) := ellK (symT d γ)

lemma measurableSet_ellipK : MeasurableSet {q : SymV d × EuclideanSpace ℝ (Fin d) | q.2 ∈ ellipK d q.1} := by
  have hc : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set C : Set ((SymV d × EuclideanSpace ℝ (Fin d)) × closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
    {q | (q.2 : EuclideanSpace ℝ (Fin d)) + symT d q.1.1 q.2 = q.1.2} with hC
  have h1 : IsClosed C := by
    have e1 : Continuous fun q : (SymV d × EuclideanSpace ℝ (Fin d)) × closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) =>
        (q.2 : EuclideanSpace ℝ (Fin d)) + symT d q.1.1 q.2 := by
      have e2 : Continuous fun q : (SymV d × EuclideanSpace ℝ (Fin d)) × closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) =>
          (q.1.1, (q.2 : EuclideanSpace ℝ (Fin d))) := by fun_prop
      exact (continuous_subtype_val.comp continuous_snd).add (continuous_symT.comp e2)
    exact isClosed_eq e1 (continuous_snd.comp continuous_fst)
  have h2 : {q : SymV d × EuclideanSpace ℝ (Fin d) | q.2 ∈ ellipK d q.1} = Prod.fst '' C := by
    ext q
    constructor
    · rintro ⟨u, hu, h3⟩
      exact ⟨(q, ⟨u, hu⟩), h3, rfl⟩
    · rintro ⟨⟨q', u⟩, h3, rfl⟩
      exact ⟨u, u.2, h3⟩
  rw [h2]; exact (isClosedMap_fst_of_compactSpace C h1).measurableSet

end MeasOverlap

/-! ### Ellipsoids and balls -/

section EllBalls

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {A A' : E →ₗ[ℝ] E} {ε : ℝ}

/-- Ellipsoids contain a ball of radius `(1 - ε)/2`. -/
lemma closedBall_subset_ell (hA : ∀ x, ‖A x‖ ≤ ε * ‖x‖) (h1 : ε ≤ 1 / 10) (x : E) :
    closedBall x ((1 - ε) / 2) ⊆ x +ᵥ ellK A := by
  intro p hp
  obtain ⟨u, hu⟩ := onePlus_surjective hA (by linarith) (p - x)
  rw [onePlus_apply] at hu
  refine (mem_vadd_ellK A x p).2 ⟨u, ?_, by rw [hu]; abel⟩
  have h2 : ‖u + A u‖ ≤ (1 - ε) / 2 := by rw [hu, ← dist_eq_norm]; exact hp
  have h3 := norm_sub_le (u + A u) (A u)
  rw [add_sub_cancel_right] at h3
  have h4 := hA u
  nlinarith

/-- Overlap at a distance below `1 - ε`. -/
lemma ell_core {μ : Measure E} [μ.IsOpenPosMeasure] (hA : ∀ x, ‖A x‖ ≤ ε * ‖x‖) (hA' : ∀ x, ‖A' x‖ ≤ ε * ‖x‖)
    (h1 : ε ≤ 1 / 10) {x x' : E} (h : dist x x' < 1 - ε) : 0 < μ ((x +ᵥ ellK A) ∩ (x' +ᵥ ellK A')) := by
  have h2 : (ball x ((1 - ε) / 2) ∩ ball x' ((1 - ε) / 2)).Nonempty := by
    refine ⟨midpoint ℝ x x', ?_, ?_⟩
    · rw [mem_ball, dist_midpoint_left, Real.norm_eq_abs]
      norm_num; linarith
    · rw [mem_ball, dist_midpoint_right, Real.norm_eq_abs]
      norm_num; linarith
  refine lt_of_lt_of_le ((isOpen_ball.inter isOpen_ball).measure_pos μ h2) (measure_mono (inter_subset_inter ?_ ?_))
  · exact ball_subset_closedBall.trans (closedBall_subset_ell hA h1 x)
  · exact ball_subset_closedBall.trans (closedBall_subset_ell hA' h1 x')

/-- No common point at a distance above `1 + ε`. -/
lemma ell_shell (hA : ∀ x, ‖A x‖ ≤ ε * ‖x‖) (hA' : ∀ x, ‖A' x‖ ≤ ε * ‖x‖) (h0 : 0 ≤ ε) {x x' p : E} (hp : p ∈ x +ᵥ ellK A)
    (hp' : p ∈ x' +ᵥ ellK A') : dist x x' ≤ 1 + ε := by
  have h2 : ∀ {B : E →ₗ[ℝ] E} {z : E}, (∀ x, ‖B x‖ ≤ ε * ‖x‖) → p ∈ z +ᵥ ellK B → dist p z ≤ (1 + ε) / 2 := fun {B z} hB hz => by
    obtain ⟨u, hu, rfl⟩ := (mem_vadd_ellK B z p).1 hz
    rw [dist_eq_norm, add_sub_cancel_left]
    have h3 := norm_add_le u (B u)
    have h4 := hB u
    nlinarith [norm_nonneg u]
  have h3 := h2 hA hp
  have h4 := h2 hA' hp'
  have h5 := dist_triangle x p x'
  rw [dist_comm x p] at h5
  linarith

end EllBalls

/-! ### The gas of ellipsoids -/

section EllModel

variable {d : ℕ}

/-- **The gas of ellipsoids** with the weights `f`. The test functions are the plane waves. -/
noncomputable def ellM (ε : ℝ) (f : SymV d → ℂ) : Model (EuclideanSpace ℝ (Fin d)) (SymV d) where
  o := fun X X' => ‖X.2‖ ≤ ε ∧ ‖X'.2‖ ≤ ε ∧ 0 < volume ((X.1 +ᵥ ellipK d X.2) ∩ (X'.1 +ᵥ ellipK d X'.2))
  rad := fun _ => 1
  main := {γ | ‖γ‖ ≤ ε}
  f₁ := f
  f₂ := fun _ => 0
  test := {φ | ∃ (c : ℂ) (k : SymV d), ‖c‖ ≤ 1 ∧ φ = fun γ => c * Complex.exp (Complex.I * ((⟪k, γ⟫_ℝ : ℝ) : ℂ))}

/-- The linear function of the parameters that decides about overlap. -/
noncomputable def ellL (y : EuclideanSpace ℝ (Fin d)) (γ γ' : SymV d) : ℝ :=
  1 - ‖y‖ + ⟪nnV (‖y‖⁻¹ • y), γ⟫_ℝ / 2 + ⟪nnV (‖y‖⁻¹ • y), γ'⟫_ℝ / 2

lemma ellF_eq (y : EuclideanSpace ℝ (Fin d)) (γ γ' : SymV d) : ellF (symT d γ) (symT d γ') y = ellL y γ γ' := by
  rw [ellF, ellL, real_inner_comm γ, real_inner_comm γ', inner_nnV, inner_nnV]

/-- **The rule of overlap**: the ellipsoids overlap if `ellL > 4 ε²`, and do not if `ellL < -4 ε²`. -/
lemma ell_rule {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) {x x' : EuclideanSpace ℝ (Fin d)} (hx : 1 - ε ≤ dist x x')
    {γ γ' : SymV d} (hγ : ‖γ‖ ≤ ε) (hγ' : ‖γ'‖ ≤ ε) (f : SymV d → ℂ) :
    (4 * ε ^ 2 < ellL (x' - x) γ γ' → (ellM ε f).o (x, γ) (x', γ')) ∧
      (ellL (x' - x) γ γ' < -(4 * ε ^ 2) → ¬ (ellM ε f).o (x, γ) (x', γ')) := by
  have hA : ∀ {δ : SymV d}, ‖δ‖ ≤ ε → ∀ x, ‖symT d δ x‖ ≤ ε * ‖x‖ := fun hδ x =>
    (norm_symT_le _ x).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  have hd : ‖x' - x‖ = dist x x' := by rw [dist_comm, dist_eq_norm]
  have hy : 1 / 2 ≤ ‖x' - x‖ := by rw [hd]; linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  constructor
  · exact fun hs => ⟨hγ, hγ', ell_overlap (hA hγ) (hA hγ') (symT_symm γ) (symT_symm γ') h1 hy
      (by rw [ellF_eq]; exact hs)⟩
  · intro hs h
    refine h.2.2.ne' (ell_apart (hA hγ) (hA hγ') (symT_symm γ) (symT_symm γ') h1
      (norm_pos_iff.1 (by linarith)) (by rw [ellF_eq]; linarith))

lemma norm_unit_nnV {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) : ‖nnV (‖y‖⁻¹ • y)‖ = 1 := by
  rw [norm_nnV, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy), one_pow]

lemma abs_ellL_le {ε : ℝ} {x x' : EuclideanSpace ℝ (Fin d)} (hn : Near ε x x') (hxx : x' - x ≠ 0) {γ γ' : SymV d}
    (hγ : ‖γ‖ ≤ ε) (hγ' : ‖γ'‖ ≤ ε) : |ellL (x' - x) γ γ'| ≤ 2 * ε := by
  have h1 : ∀ {δ : SymV d}, ‖δ‖ ≤ ε → |⟪nnV (‖x' - x‖⁻¹ • (x' - x)), δ⟫_ℝ| ≤ ε := fun hδ => by
    refine (abs_real_inner_le_norm _ _).trans ?_; rw [norm_unit_nnV hxx, one_mul]; exact hδ
  have h2 : ‖x' - x‖ = dist x x' := by rw [dist_comm, dist_eq_norm]
  have h3 := abs_le.1 (h1 hγ)
  have h4 := abs_le.1 (h1 hγ')
  obtain ⟨h5, h6⟩ := hn
  rw [← h2] at h5 h6
  rw [ellL, abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- There is at least one parameter. -/
lemma nontrivial_symV [NeZero d] : Nontrivial (SymV d) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨⟨nnV (WithLp.toLp 2 fun _ => 1), 0, fun h0 => ?_⟩⟩
  have h3 := congrArg norm h0
  rw [norm_nnV, norm_zero] at h3
  have h4 : (WithLp.toLp 2 fun _ => 1 : EuclideanSpace ℝ (Fin d)) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  have h5 := congrFun (congrArg WithLp.ofLp h4) ⟨0, hd⟩
  exact one_ne_zero h5

/-- The bound for the total weight of the waves. -/
noncomputable def Gε (ε : ℝ) : ℝ := linC 1 * Real.log (1 / (4 * ε ^ 2))

/-- **Condition (C3) for ellipsoids**, from the lemma on linear inequalities with one inequality, `η = 4 ε²` and slopes of the
modulus `1/2`. -/
theorem ell_C3 [NeZero d] {f : SymV d → ℂ} {ε κ₁ ρ : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) (hsupp : ∀ γ, ε < ‖γ‖ → f γ = 0)
    (hκ : 0 ≤ κ₁) (hρ : 0 ≤ ρ) (hf : ∀ γ, ‖f γ‖ ≤ κ₁ * ρ)
    (hsmall : κ₁ ^ 2 * ε ^ (2 * finrank ℝ (SymV d) - 1) * (4 * ε ^ 2) ≤ linc (finrank ℝ (SymV d)) 1 (1 / 2)) :
    (ellM ε f).C3 volume ρ ε (Gε ε) := by
  have := nontrivial_symV (d := d)
  have hε2 : 0 < ε ^ 2 := by positivity
  obtain ⟨om, a1, a2, a3, a4⟩ := linear_inequalities (V := SymV d) 1 (by norm_num : (0 : ℝ) < 1 / 2) h0.le (by linarith)
    (show 0 < 4 * ε ^ 2 by positivity) (by nlinarith) hκ hρ (S := {γ : SymV d | ‖γ‖ ≤ ε}) (γ₀ := 0) (f := f)
    (fun γ hγ => mem_closedBall_zero_iff.2 hγ) (fun γ hγ => hsupp γ (not_le.1 hγ)) (fun γ _ => hf γ)
    (T := (ellM ε f).test) (fun k => ⟨1, k, by simp, by funext γ; rw [one_mul]; rfl⟩) hsmall
  refine ⟨om, a1, a2, a3, fun x x' hn => ?_⟩
  have hyd : ‖x' - x‖ = dist x x' := by rw [dist_comm, dist_eq_norm]
  have hy0 : x' - x ≠ 0 := norm_pos_iff.1 (by rw [hyd]; linarith [hn.1])
  set N := nnV (‖x' - x‖⁻¹ • (x' - x)) with hN
  have hhalf : ‖(1 / 2 : ℝ) • N‖ = 1 / 2 := by
    rw [norm_smul, hN, norm_unit_nnV hy0, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h5 := a4 (fun γ γ' => (ellM ε f).o (x, γ) (x', γ')) ⟨1, le_rfl, fun _ => (1 / 2 : ℝ) • N, fun _ => (1 / 2 : ℝ) • N,
    fun _ => 1 - ‖x' - x‖, fun _ => ⟨hhalf.ge, hhalf.ge⟩, fun γ hγ γ' hγ' => ?_⟩
  · rw [pow_one] at h5; exact h5
  · have e1 : ⟪(1 / 2 : ℝ) • N, γ⟫_ℝ + ⟪(1 / 2 : ℝ) • N, γ'⟫_ℝ + (1 - ‖x' - x‖) = ellL (x' - x) γ γ' := by
      rw [ellL, ← hN, real_inner_smul_left, real_inner_smul_left]; ring
    simp only [e1]
    obtain ⟨b1, b2⟩ := ell_rule h0 h1 hn.1 hγ hγ' f
    exact ⟨fun _ => (abs_ellL_le hn hy0 hγ hγ').trans (by linarith), fun h => b1 (h 0), fun ⟨_, h⟩ => b2 h⟩

end EllModel

section EllHyp

variable {d : ℕ}

lemma measurable_ellTest (c : ℂ) (k : SymV d) :
    Measurable fun γ : SymV d => c * Complex.exp (Complex.I * ((⟪k, γ⟫_ℝ : ℝ) : ℂ)) := by
  have h1 : Continuous fun γ : SymV d => ⟪k, γ⟫_ℝ := continuous_const.inner continuous_id
  have h2 : Continuous fun γ : SymV d => c * Complex.exp (Complex.I * ((⟪k, γ⟫_ℝ : ℝ) : ℂ)) := by fun_prop
  exact h2.measurable

lemma measurable_ov_ell {ε : ℝ} (f : SymV d → ℂ) :
    MeasurableSet {p : (EuclideanSpace ℝ (Fin d) × SymV d) × (EuclideanSpace ℝ (Fin d) × SymV d) | (ellM ε f).o p.1 p.2} := by
  have e1 : {p : (EuclideanSpace ℝ (Fin d) × SymV d) × (EuclideanSpace ℝ (Fin d) × SymV d) | (ellM ε f).o p.1 p.2} =
      {p | ‖p.1.2‖ ≤ ε} ∩ ({p | ‖p.2.2‖ ≤ ε} ∩
        {p | 0 < volume ((p.1.1 +ᵥ ellipK d p.1.2) ∩ (p.2.1 +ᵥ ellipK d p.2.2))}) := by
    ext p; rfl
  rw [e1]
  exact (measurableSet_le measurable_fst.snd.norm measurable_const).inter
    ((measurableSet_le measurable_snd.snd.norm measurable_const).inter (measurableSet_bodies measurableSet_ellipK))

/-- **Ellipsoids satisfy the assumptions of the general theorem** if the integrals with plane waves show the cancellation
and if the condition of the lemma on linear inequalities holds with `η = 4 ε²`. -/
theorem ell_hyp [NeZero d] {f : SymV d → ℂ} (hf : Act volume f) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10)
    (hsupp : ∀ γ, ε < ‖γ‖ → f γ = 0) {κ₀ κ₁ : ℝ} (hκ : 1 ≤ κ₀) (hκ₁ : 0 ≤ κ₁)
    (hfF : ∀ γ, ‖f γ‖ ≤ κ₁ * ‖∫ γ, f γ‖)
    (hint : ∀ k : SymV d, ‖∫ γ, f γ * Complex.exp (Complex.I * ((⟪k, γ⟫_ℝ : ℝ) : ℂ))‖ ≤ κ₀ * ‖∫ γ, f γ‖)
    (hsmall : κ₁ ^ 2 * ε ^ (2 * finrank ℝ (SymV d) - 1) * (4 * ε ^ 2) ≤ linc (finrank ℝ (SymV d)) 1 (1 / 2)) :
    (ellM ε f).Hyp volume ‖∫ γ, f γ‖ κ₀ ε (Gε ε) := by
  have hA : ∀ {δ : SymV d}, ‖δ‖ ≤ ε → ∀ x, ‖symT d δ x‖ ≤ ε * ‖x‖ := fun hδ x =>
    (norm_symT_le _ x).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  have hmain : ∀ γ, γ ∉ (ellM ε f).main → f γ = 0 := fun γ hγ => hsupp γ (not_le.1 hγ)
  have hdist : ∀ x γ x' γ', (ellM ε f).o (x, γ) (x', γ') → dist x x' ≤ 1 + ε := fun x γ x' γ' h => by
    obtain ⟨p, hp, hp'⟩ := nonempty_of_measure_ne_zero h.2.2.ne'
    exact ell_shell (hA h.1) (hA h.2.1) h0.le hp hp'
  have hG0 : 0 ≤ Gε ε := by
    have h2 : 0 ≤ Real.log (1 / (4 * ε ^ 2)) := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
    exact mul_nonneg (zero_le_one.trans (one_le_linC 1)) h2
  have htm : ∀ φ ∈ (ellM ε f).test, Measurable φ := fun φ hφ => by
    obtain ⟨c, k, _, rfl⟩ := hφ
    exact measurable_ellTest c k
  have htn : ∀ φ ∈ (ellM ε f).test, ∀ γ, ‖φ γ‖ ≤ 1 := fun φ hφ γ => by
    obtain ⟨c, k, hc, rfl⟩ := hφ
    rw [norm_mul, norm_osc, mul_one]; exact hc
  exact {
    ρ0 := norm_nonneg _
    κ1 := hκ
    ε0 := h0.le
    ε1 := h1
    G0 := hG0
    symm := fun X Y h => ⟨h.2.1, h.1, by rw [inter_comm]; exact h.2.2⟩
    meas_o := measurable_ov_ell f
    rad_nonneg := fun _ => zero_le_one
    rad_meas := measurable_const
    rad_main := fun _ _ => le_rfl
    range := fun x γ x' γ' h => by
      have := hdist x γ x' γ' h
      show dist x x' ≤ 1 + 1
      linarith
    core := fun γ hγ γ' hγ' x x' h => ⟨hγ, hγ', ell_core (hA hγ) (hA hγ') h1 h⟩
    shell := fun γ _ γ' _ x x' h => hdist x γ x' γ' h
    act₁ := hf
    main_meas := measurableSet_le measurable_norm measurable_const
    supp₁ := hmain
    act₂ := ⟨measurable_const, integrable_zero _ _ _⟩
    supp₂ := fun _ _ => rfl
    test_meas := htm
    test_norm := htn
    test_one := ⟨1, 0, by simp, by funext γ; simp⟩
    test_mul := fun φ hφ φ' hφ' => by
      obtain ⟨c, k, hc, rfl⟩ := hφ
      obtain ⟨c', k', hc', rfl⟩ := hφ'
      refine ⟨c * c', k + k', by rw [norm_mul]; exact mul_le_one_aux hc (norm_nonneg _) hc', ?_⟩
      funext γ
      have e1 : Complex.exp (Complex.I * ((⟪k + k', γ⟫_ℝ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((⟪k, γ⟫_ℝ : ℝ) : ℂ)) * Complex.exp (Complex.I * ((⟪k', γ⟫_ℝ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, inner_add_left]; congr 1; push_cast; ring
      rw [e1]; ring
    test_ov := fun x X hX => ⟨0, 0, by simp, by
      funext γ
      rw [ov_of_not fun h : (ellM ε f).o (x, γ) X => hX h.2.1]; simp⟩
    test_no := fun x X hX => ⟨1, 0, by simp, by
      funext γ
      rw [ov_of_not fun h : (ellM ε f).o (x, γ) X => hX h.2.1]; simp⟩
    int_le := le_rfl
    test_int := fun φ hφ => by
      obtain ⟨c, k, hc, rfl⟩ := hφ
      have e1 : ∀ γ, c * Complex.exp (Complex.I * ((⟪k, γ⟫_ℝ : ℝ) : ℂ)) * f γ =
          c * (f γ * Complex.exp (Complex.I * ((⟪k, γ⟫_ℝ : ℝ) : ℂ))) := fun γ => by ring
      show ‖∫ γ, c * Complex.exp (Complex.I * ((⟪k, γ⟫_ℝ : ℝ) : ℂ)) * f γ‖ ≤ _
      simp only [e1]
      rw [integral_const_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hint k)
    split := (ell_C3 h0 h1 hsupp hκ₁ (norm_nonneg _) hfF hsmall).split (norm_nonneg _) hf hmain (measurable_ov_ell f) htm htn }

/-- **The partition function of the ellipsoids** is the one of the model. -/
lemma ZZ_ell {f : SymV d → ℂ} {ε : ℝ} (hsupp : ∀ γ, ε < ‖γ‖ → f γ = 0)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (z : ℂ) : ZZ (ellM ε f) volume Λ z = XiK volume (ellipK d) f Λ z :=
  ZZ_eq_XiK volume (M := ellM ε f) (fun _ => rfl) (fun γ hγ => hsupp γ (not_le.1 hγ))
    (fun _ _ _ _ hγ hγ' => ⟨fun h => h.2.2, fun h => ⟨hγ, hγ', h⟩⟩) Λ z

end EllHyp

section EllCrit

variable {d : ℕ} {ι : Type} [Fintype ι] {b : OrthonormalBasis ι ℝ (SymV d)} {μ : ι → ℝ} {e : SymV d → ℝ}
  {a χ : SymV d → ℂ}

/-- The number of the parameters. -/
lemma finrank_symV (d : ℕ) : finrank ℝ (SymV d) = d * (d + 1) / 2 := by
  rw [finrank_euclideanSpace, Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Orders of magnitude in the window: the total weight of the waves, and the condition of the lemma on linear inequalities, for
which `m/(2m+1) < ϑ` is needed. -/
lemma window_orders {ϑ c : ℝ} (hc : 1 ≤ c) (hϑ1 : ϑ < 1) (m : ℕ) (hm : 1 ≤ m) (hϑm : (m : ℝ) < ϑ * (2 * m + 1)) :
    ∃ g₂ : ℝ, 1 ≤ g₂ ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧ ∀ ε : ℝ, c⁻¹ * x ^ (-ϑ) ≤ ε → ε ≤ c * x ^ (-ϑ) →
      0 < ε → ε ≤ 1 / 20 → 1 ≤ Gε ε ∧ 1 + Gε ε ≤ g₂ * Real.log x ∧
        (x ^ ((m : ℝ) / 2)) ^ 2 * ε ^ (2 * m - 1) * (4 * ε ^ 2) ≤ δ := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hL := one_le_linC 1
  set g₂ := 1 + linC 1 * (2 * Real.log c + 2) with hg₂
  have hg₂1 : 1 ≤ g₂ := by rw [hg₂]; nlinarith
  refine ⟨g₂, hg₂1, fun δ hδ => ?_⟩
  set s₂ := ϑ * (2 * m + 1) - m with hs₂
  have hs₂0 : 0 < s₂ := by rw [hs₂]; linarith
  have t2 := (tendsto_rpow_neg_atTop hs₂0).const_mul (4 * c ^ (2 * m + 1))
  rw [mul_zero] at t2
  filter_upwards [t2.eventually (gt_mem_nhds hδ), eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x h2 h3 h4
  refine ⟨h4, fun ε hε1 hε2 hε0 hε20 => ?_⟩
  have hx0 : 0 < x := by linarith
  have hr : 0 < x ^ (-ϑ) := Real.rpow_pos_of_pos hx0 _
  -- the weight of the waves
  have e1 : Real.log (1 / (4 * ε ^ 2)) = -Real.log 4 - 2 * Real.log ε := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have e2 : -Real.log ε ≤ Real.log c + Real.log x := by
    have e3 := Real.log_le_log (by positivity) hε1
    rw [Real.log_mul (by positivity) hr.ne', Real.log_inv, Real.log_rpow hx0] at e3
    have e4 : ϑ * Real.log x ≤ Real.log x := by nlinarith
    linarith
  have hG1 : 1 ≤ Gε ε := by
    have e5 : 1 ≤ Real.log (1 / (4 * ε ^ 2)) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have e6 : (3 : ℝ) ≤ 1 / (4 * ε ^ 2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith [Real.exp_one_lt_d9]
    rw [Gε]; nlinarith
  have hG2 : 1 + Gε ε ≤ g₂ * Real.log x := by
    have e5 : Real.log (1 / (4 * ε ^ 2)) ≤ (2 * Real.log c + 2) * Real.log x := by
      have e6 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      rw [e1]; nlinarith
    calc 1 + Gε ε ≤ 1 * Real.log x + linC 1 * ((2 * Real.log c + 2) * Real.log x) := by
          rw [Gε]
          exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left e5 (by linarith))
      _ = _ := by rw [hg₂]; ring
  refine ⟨hG1, hG2, ?_⟩
  have hk : ε ^ (2 * m + 1) ≤ c ^ (2 * m + 1) * x ^ (-(ϑ * ((2 * m + 1 : ℕ) : ℝ))) := by
    calc ε ^ (2 * m + 1) ≤ (c * x ^ (-ϑ)) ^ (2 * m + 1) := pow_le_pow_left₀ hε0.le hε2 _
      _ = _ := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ (-ϑ)), ← Real.rpow_mul hx0.le]; congr 2; ring
  have e7 : ε ^ (2 * m - 1) * ε ^ 2 = ε ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega
  have e8 : (x ^ ((m : ℝ) / 2)) ^ 2 * x ^ (-(ϑ * ((2 * m + 1 : ℕ) : ℝ))) = x ^ (-s₂) := by
    rw [← Real.rpow_natCast (x ^ ((m : ℝ) / 2)), ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1; rw [hs₂]; push_cast; ring
  calc (x ^ ((m : ℝ) / 2)) ^ 2 * ε ^ (2 * m - 1) * (4 * ε ^ 2) = 4 * (x ^ ((m : ℝ) / 2)) ^ 2 * ε ^ (2 * m + 1) := by
        rw [← e7]; ring
    _ ≤ 4 * (x ^ ((m : ℝ) / 2)) ^ 2 * (c ^ (2 * m + 1) * x ^ (-(ϑ * ((2 * m + 1 : ℕ) : ℝ)))) := by gcongr
    _ = 4 * c ^ (2 * m + 1) * x ^ (-s₂) := by rw [← e8]; ring
    _ ≤ δ := h2.le

/-- **Ellipsoids near a saddle point**, for `m/(2m+1) < ϑ < 1/2`, where `m = d(d+1)/2` is the number of the
parameters. -/
theorem ell_shapeGas [NeZero d] (h : Shape b μ e a χ 1) {ϑ : ℝ} (h1 : (finrank ℝ (SymV d) : ℝ) / (2 * finrank ℝ (SymV d) + 1) < ϑ)
    (h2 : ϑ < 1 / 2) : ShapeGas μ e a χ (ellipK d) ellM ϑ where
  o_eq := fun _ _ _ => rfl
  f₁_eq := fun _ _ => rfl
  f₂_eq := fun _ _ _ => rfl
  part := fun A β ε w hε0 _ Λ z => ZZ_ell (fun γ hγ => h.fsh_supp A β hε0 w (by rwa [mul_one])) Λ z
  crit := fun c hc => by
    have hc0 : 0 < c := zero_lt_one.trans_le hc
    set m := finrank ℝ (SymV d) with hm
    have hm1 : 1 ≤ m := by
      have := nontrivial_symV (d := d)
      exact Module.finrank_pos
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hϑm : (m : ℝ) < ϑ * (2 * m + 1) := by rwa [div_lt_iff₀ (by positivity)] at h1
    have hϑ3 : 1 / 3 ≤ ϑ := by
      refine le_trans ?_ h1.le
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hcard : Fintype.card ι = m := by rw [hm, Module.finrank_eq_card_basis b.toBasis]
    obtain ⟨W, w₁, hW, hw₁, hwt⟩ := h.weights hϑ3 h2 hc
    rw [hcard] at hwt
    have hW0 : 0 < W := zero_lt_one.trans_le hW
    obtain ⟨g₂, hg₂, hord⟩ := window_orders hc (by linarith) m hm1 hϑm
    set c₀ := (1 - 2 * ϑ) / 2 with hc₀
    have hc₀0 : 0 < c₀ := by rw [hc₀]; linarith
    set M := 4 ^ dm (EuclideanSpace ℝ (Fin d)) + 1 with hM
    set K := (2 * g₂) ^ M * (2 * W) ^ (M + 1) * c + W + 1 with hK
    have hK0 : 0 < K := by positivity
    have t2 := tendsto_log_pow M (a := ϑ - c₀) (by rw [hc₀]; linarith)
    have t3 : Tendsto (fun x : ℝ => W * x ^ (-(1 - 2 * ϑ))) atTop (𝓝 (W * 0)) :=
      (tendsto_rpow_neg_atTop (by linarith)).const_mul W
    rw [mul_zero] at t3
    have hlin := linc_pos m 1 (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨w₂, hw₂⟩ := eventually_atTop.1 ((hord (linc m 1 (1 / 2) / (4 * W ^ 2)) (by positivity)).and
      ((t2.eventually (gt_mem_nhds one_pos)).and ((t3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
        (eventually_ge_atTop (1 : ℝ)))))
    refine ⟨K, max w₁ w₂, fun _ => 2 * W, Gε, hK0, hw₁.trans (le_max_left _ _), fun w _ hw _ _ hre ε hε1 hε2 => ?_⟩
    obtain ⟨hε0, hε20, _, hAβ⟩ := hwt w ((le_max_left _ _).trans hw) hre ε hε1 hε2
    refine ⟨hε0, hε20, fun A β => ?_⟩
    obtain ⟨hact, hpl, hval, hsup⟩ := hAβ A β
    obtain ⟨⟨g1, g2⟩, g3, g4, g5⟩ := hw₂ ‖w‖ ((le_max_right _ _).trans hw)
    obtain ⟨q1, q2, q3⟩ := g2 ε hε1 hε2 hε0 hε20
    set x := ‖w‖ with hx
    have hx0 : 0 < x := by linarith
    set f := fsh e a χ A β ε w with hf
    set Y := Ysh μ A β w with hY
    have k1 : ‖(∫ γ, f γ) - Y‖ ≤ 1 / 2 * ‖Y‖ := by
      refine hval.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have e1 : 2 * ϑ - 1 = -(1 - 2 * ϑ) := by ring
      rw [e1]; exact g4.le
    have k2 : ‖Y‖ ≤ 2 * ‖∫ γ, f γ‖ := by
      have := norm_le_norm_add_norm_sub' Y (∫ γ, f γ)
      rw [norm_sub_rev] at this; linarith
    have hYn := norm_nonneg Y
    have hp2 : 0 ≤ x ^ ((m : ℝ) / 2) := Real.rpow_nonneg hx0.le _
    refine ⟨q1, ell_hyp hact hε0 (by linarith) (fun γ hγ => h.fsh_supp A β hε0 w (by rwa [mul_one])) (κ₁ := 2 * W * x ^ ((m : ℝ) / 2))
      (by linarith) (by positivity) (fun γ => (hsup γ).trans ?_) (fun k => (hpl k).trans ?_) ?_, fun _ => rfl, ?_, ?_⟩
    · calc W * x ^ ((m : ℝ) / 2) * ‖Y‖ ≤ W * x ^ ((m : ℝ) / 2) * (2 * ‖∫ γ, f γ‖) := mul_le_mul_of_nonneg_left k2 (by positivity)
        _ = _ := by ring
    · calc W * ‖Y‖ ≤ W * (2 * ‖∫ γ, f γ‖) := mul_le_mul_of_nonneg_left k2 hW0.le
        _ = _ := by ring
    · calc _ = 4 * W ^ 2 * ((x ^ ((m : ℝ) / 2)) ^ 2 * ε ^ (2 * m - 1) * (4 * ε ^ 2)) := by ring
        _ ≤ 4 * W ^ 2 * (linc m 1 (1 / 2) / (4 * W ^ 2)) := mul_le_mul_of_nonneg_left q3 (by positivity)
        _ = linc m 1 (1 / 2) := mul_div_cancel₀ _ (by positivity)
    · -- the price of contact
      have hlogx : 0 ≤ Real.log x := by linarith
      have e6 : BB (EuclideanSpace ℝ (Fin d)) (2 * W) (Gε ε) ≤ (2 * g₂) ^ M * (2 * W) ^ (M + 1) * Real.log x ^ M := by
        have e8 : 4 ^ dm (EuclideanSpace ℝ (Fin d)) + 2 = M + 1 := by rw [hM]
        rw [BB, e8, ← hM]
        have e9 : (2 * (1 + Gε ε)) ^ M ≤ (2 * (g₂ * Real.log x)) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
        calc _ ≤ (2 * (g₂ * Real.log x)) ^ M * (2 * W) ^ (M + 1) := mul_le_mul_of_nonneg_right e9 (by positivity)
          _ = _ := by rw [← mul_assoc, mul_pow (2 * g₂)]; ring
      have e9 : Real.log x ^ M * x ^ (-ϑ) ≤ x ^ (-c₀) := by
        have e10 : x ^ (-ϑ) = x ^ (-(ϑ - c₀)) * x ^ (-c₀) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
        rw [e10, ← mul_assoc]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) g3.le
      have e11 := Real.rpow_nonneg hx0.le (-c₀)
      calc _ ≤ (2 * g₂) ^ M * (2 * W) ^ (M + 1) * Real.log x ^ M * (c * x ^ (-ϑ)) :=
            mul_le_mul e6 hε2 hε0.le (by positivity)
        _ = (2 * g₂) ^ M * (2 * W) ^ (M + 1) * c * (Real.log x ^ M * x ^ (-ϑ)) := by ring
        _ ≤ (2 * g₂) ^ M * (2 * W) ^ (M + 1) * c * x ^ (-c₀) := mul_le_mul_of_nonneg_left e9 (by positivity)
        _ ≤ K * x ^ (-c₀) := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) e11
    · refine hval.trans (mul_le_mul_of_nonneg_right ?_ hYn)
      have e1 : x ^ (2 * ϑ - 1) ≤ x ^ (-c₀) := Real.rpow_le_rpow_of_exponent_le g5 (by rw [hc₀]; linarith)
      have e2 : W ≤ K := by
        rw [hK]
        have : 0 ≤ (2 * g₂) ^ M * (2 * W) ^ (M + 1) * c := by positivity
        linarith
      exact mul_le_mul e2 e1 (Real.rpow_nonneg hx0.le _) hK0.le

end EllCrit

/-! ## 10. Averages over the unit sphere -/

section Sphere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The surface measure of the unit sphere. -/
noncomputable def sph (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere

instance : IsFiniteMeasure (sph E) := by unfold sph; infer_instance

lemma norm_sph (n : sphere (0 : E) 1) : ‖(n : E)‖ = 1 := mem_sphere_zero_iff_norm.1 n.2

/-- An isometry of the space as a map of the unit sphere. -/
def rotS (T : E ≃ₗᵢ[ℝ] E) (n : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨T n, by rw [mem_sphere_zero_iff_norm, T.norm_map, norm_sph]⟩

lemma continuous_rotS (T : E ≃ₗᵢ[ℝ] E) : Continuous (rotS T) :=
  (T.continuous.comp continuous_subtype_val).subtype_mk _

/-- **The surface measure is invariant under isometries.** -/
lemma rotS_preserving (T : E ≃ₗᵢ[ℝ] E) : MeasurePreserving (rotS T) (sph E) (sph E) := by
  refine ⟨(continuous_rotS T).measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (continuous_rotS T).measurable hs, sph, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((continuous_rotS T).measurable hs)]
  congr 1
  have h1 : Ioo (0 : ℝ) 1 • ((fun n : sphere (0 : E) 1 => (n : E)) '' (rotS T ⁻¹' s)) =
      T ⁻¹' (Ioo (0 : ℝ) 1 • ((fun n : sphere (0 : E) 1 => (n : E)) '' s)) := by
    ext x
    constructor
    · rintro ⟨c, hc, _, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨c, hc, _, ⟨rotS T n, hn, rfl⟩, (T.map_smul c n).symm⟩
    · rintro ⟨c, hc, _, ⟨n, hn, rfl⟩, h2⟩
      refine ⟨c, hc, _, ⟨rotS T.symm n, ?_, rfl⟩, ?_⟩
      · show rotS T (rotS T.symm n) ∈ s
        have : rotS T (rotS T.symm n) = n := Subtype.ext (T.apply_symm_apply n)
        rw [this]; exact hn
      · show c • T.symm (n : E) = x
        rw [← T.symm.map_smul]
        have h3 : c • (n : E) = T x := h2
        rw [h3, T.symm_apply_apply]
  rw [h1]
  exact T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding _

lemma integral_rotS (T : E ≃ₗᵢ[ℝ] E) (G : E → ℝ) : ∫ n, G (T n) ∂(sph E) = ∫ n, G n ∂(sph E) := by
  have he : MeasurableEmbedding (rotS T) := by
    refine Homeomorph.measurableEmbedding (h := ⟨⟨rotS T, rotS T.symm, fun n => ?_, fun n => ?_⟩, ?_, ?_⟩)
    · exact Subtype.ext (T.symm_apply_apply n)
    · exact Subtype.ext (T.apply_symm_apply n)
    · exact continuous_rotS T
    · exact continuous_rotS T.symm
  exact (rotS_preserving T).integral_comp he fun n => G n

/-- The total surface of the unit sphere. -/
noncomputable def ωS (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : ℝ := (sph E).real univ

lemma ωS_pos [Nontrivial E] : 0 < ωS E := by
  rw [ωS, sph, Measure.toSphere_real_apply_univ]
  have h1 : 0 < (volume : Measure E).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h2 : 0 < finrank ℝ E := Module.finrank_pos
  positivity

lemma continuous_integrable_sph {G : E → ℝ} (hG : Continuous G) : Integrable (fun n : sphere (0 : E) 1 => G n) (sph E) := by
  have hc : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have h1 : Continuous fun n : sphere (0 : E) 1 => G n := hG.comp continuous_subtype_val
  obtain ⟨C, hC⟩ := (isCompact_univ (X := sphere (0 : E) 1)).exists_bound_of_continuousOn h1.continuousOn
  exact Integrable.of_bound h1.aestronglyMeasurable C
    (Eventually.of_forall fun n => hC n (mem_univ n))

/-- The average over the unit sphere of a function of one component is the same for all directions. -/
lemma integral_component (φ : ℝ → ℝ) {u u' : E} (h : ‖u‖ = ‖u'‖) :
    ∫ n, φ ⟪u, (n : E)⟫_ℝ ∂(sph E) = ∫ n, φ ⟪u', (n : E)⟫_ℝ ∂(sph E) := by
  set T : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (u - u'))ᗮ with hT
  have h1 : T u = u' := Submodule.reflection_sub h
  rw [← integral_rotS T fun x => φ ⟪u', x⟫_ℝ]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  show φ ⟪u, (n : E)⟫_ℝ = φ ⟪u', T n⟫_ℝ
  rw [← h1, T.inner_map_map]

/-! ### The second and the fourth moments -/

variable {κ : Type} [Fintype κ]

/-- **The second moments**: `d ⟨n_i²⟩ = 1`. -/
lemma moment_two (b : OrthonormalBasis κ ℝ E) (i : κ) :
    (Fintype.card κ : ℝ) * ∫ n, ⟪b i, (n : E)⟫_ℝ ^ 2 ∂(sph E) = ωS E := by
  have h1 : ∀ j, ∫ n, ⟪b j, (n : E)⟫_ℝ ^ 2 ∂(sph E) = ∫ n, ⟪b i, (n : E)⟫_ℝ ^ 2 ∂(sph E) := fun j =>
    integral_component (fun x => x ^ 2) (by rw [b.norm_eq_one, b.norm_eq_one])
  have h2 : ∑ j, ∫ n, ⟪b j, (n : E)⟫_ℝ ^ 2 ∂(sph E) = ωS E := by
    rw [← integral_finsetSum _ fun j _ => continuous_integrable_sph (G := fun x => ⟪b j, x⟫_ℝ ^ 2)
      ((continuous_const.inner continuous_id).pow 2)]
    have h3 : ∀ n : sphere (0 : E) 1, ∑ j, ⟪b j, (n : E)⟫_ℝ ^ 2 = 1 := fun n => by
      rw [b.sum_sq_inner_right, norm_sph, one_pow]
    simp only [h3]
    rw [integral_const, smul_eq_mul, mul_one]; rfl
  simp only [h1] at h2
  rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2

/-- The mixed fourth moment is one third of the pure one. -/
lemma moment_mixed (b : OrthonormalBasis κ ℝ E) {i j : κ} (hij : i ≠ j) :
    3 * ∫ n, ⟪b i, (n : E)⟫_ℝ ^ 2 * ⟪b j, (n : E)⟫_ℝ ^ 2 ∂(sph E) = ∫ n, ⟪b i, (n : E)⟫_ℝ ^ 4 ∂(sph E) := by
  have hci : Continuous fun x : E => ⟪b i, x⟫_ℝ := continuous_const.inner continuous_id
  have hcj : Continuous fun x : E => ⟪b j, x⟫_ℝ := continuous_const.inner continuous_id
  have ho : ⟪b i, b j⟫_ℝ = 0 := b.orthonormal.2 hij
  have hni := b.norm_eq_one i
  have hnj := b.norm_eq_one j
  -- the fourth moments in the directions `(b_i ± b_j)/√2`
  have hd : ∀ s : ℝ, s ^ 2 = 1 → ∫ n, ⟪b i + s • b j, (n : E)⟫_ℝ ^ 4 ∂(sph E) = 4 * ∫ n, ⟪b i, (n : E)⟫_ℝ ^ 4 ∂(sph E) := by
    intro s hs
    have h1 : ‖b i + s • b j‖ = ‖Real.sqrt 2 • b i‖ := by
      have h2 : ‖b i + s • b j‖ ^ 2 = 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, ho, norm_smul, hni, hnj, Real.norm_eq_abs, mul_one, sq_abs, hs]; norm_num
      have h3 : ‖Real.sqrt 2 • b i‖ ^ 2 = 2 := by
        rw [norm_smul, hni, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h2.trans h3.symm)
    rw [integral_component (fun x => x ^ 4) h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    show ⟪Real.sqrt 2 • b i, (n : E)⟫_ℝ ^ 4 = 4 * ⟪b i, (n : E)⟫_ℝ ^ 4
    rw [real_inner_smul_left, mul_pow]
    have h4 : Real.sqrt 2 ^ 4 = 4 := by
      have : Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h4]
  have h1 := hd 1 (by norm_num)
  have h2 := hd (-1) (by norm_num)
  have h3 : ∫ n, ⟪b j, (n : E)⟫_ℝ ^ 4 ∂(sph E) = ∫ n, ⟪b i, (n : E)⟫_ℝ ^ 4 ∂(sph E) :=
    integral_component (fun x => x ^ 4) (by rw [hni, hnj])
  have j1 : Integrable (fun n : sphere (0 : E) 1 => ⟪b i + (1 : ℝ) • b j, (n : E)⟫_ℝ ^ 4) (sph E) :=
    continuous_integrable_sph (G := fun x => ⟪b i + (1 : ℝ) • b j, x⟫_ℝ ^ 4) ((continuous_const.inner continuous_id).pow 4)
  have j2 : Integrable (fun n : sphere (0 : E) 1 => ⟪b i + (-1 : ℝ) • b j, (n : E)⟫_ℝ ^ 4) (sph E) :=
    continuous_integrable_sph (G := fun x => ⟪b i + (-1 : ℝ) • b j, x⟫_ℝ ^ 4) ((continuous_const.inner continuous_id).pow 4)
  have j3 : Integrable (fun n : sphere (0 : E) 1 => ⟪b i, (n : E)⟫_ℝ ^ 4) (sph E) :=
    continuous_integrable_sph (G := fun x => ⟪b i, x⟫_ℝ ^ 4) (hci.pow 4)
  have j4 : Integrable (fun n : sphere (0 : E) 1 => ⟪b j, (n : E)⟫_ℝ ^ 4) (sph E) :=
    continuous_integrable_sph (G := fun x => ⟪b j, x⟫_ℝ ^ 4) (hcj.pow 4)
  have j5 : Integrable (fun n : sphere (0 : E) 1 => ⟪b i, (n : E)⟫_ℝ ^ 2 * ⟪b j, (n : E)⟫_ℝ ^ 2) (sph E) :=
    continuous_integrable_sph (G := fun x => ⟪b i, x⟫_ℝ ^ 2 * ⟪b j, x⟫_ℝ ^ 2) ((hci.pow 2).mul (hcj.pow 2))
  have h4 : ∫ n, (⟪b i + (1 : ℝ) • b j, (n : E)⟫_ℝ ^ 4 + ⟪b i + (-1 : ℝ) • b j, (n : E)⟫_ℝ ^ 4) ∂(sph E) =
      ∫ n, (2 * ⟪b i, (n : E)⟫_ℝ ^ 4 + 2 * ⟪b j, (n : E)⟫_ℝ ^ 4 + 12 * (⟪b i, (n : E)⟫_ℝ ^ 2 * ⟪b j, (n : E)⟫_ℝ ^ 2)) ∂(sph E) := by
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    show ⟪b i + (1 : ℝ) • b j, (n : E)⟫_ℝ ^ 4 + ⟪b i + (-1 : ℝ) • b j, (n : E)⟫_ℝ ^ 4 = _
    simp only [inner_add_left, real_inner_smul_left]; ring
  have j34 : Integrable (fun n : sphere (0 : E) 1 => 2 * ⟪b i, (n : E)⟫_ℝ ^ 4 + 2 * ⟪b j, (n : E)⟫_ℝ ^ 4) (sph E) :=
    (j3.const_mul 2).add (j4.const_mul 2)
  rw [integral_add j1 j2, h1, h2, integral_add j34 (j5.const_mul 12),
    integral_add (j3.const_mul 2) (j4.const_mul 2), integral_const_mul, integral_const_mul, integral_const_mul, h3] at h4
  linarith

/-- **The fourth moments**: `d (d + 2) ⟨n_i⁴⟩ = 3`. -/
lemma moment_four (b : OrthonormalBasis κ ℝ E) (i : κ) :
    (Fintype.card κ : ℝ) * (Fintype.card κ + 2) * ∫ n, ⟪b i, (n : E)⟫_ℝ ^ 4 ∂(sph E) = 3 * ωS E := by
  classical
  set a₄ := ∫ n, ⟪b i, (n : E)⟫_ℝ ^ 4 ∂(sph E) with ha₄
  have h1 : ∀ j, ∫ n, ⟪b j, (n : E)⟫_ℝ ^ 4 ∂(sph E) = a₄ := fun j =>
    integral_component (fun x => x ^ 4) (by rw [b.norm_eq_one, b.norm_eq_one])
  have hc : ∀ j, Continuous fun x : E => ⟪b j, x⟫_ℝ := fun j => continuous_const.inner continuous_id
  have h2 : ∑ j, ∑ k, ∫ n, ⟪b j, (n : E)⟫_ℝ ^ 2 * ⟪b k, (n : E)⟫_ℝ ^ 2 ∂(sph E) = ωS E := by
    have h3 : ∀ j k, Integrable (fun n : sphere (0 : E) 1 => ⟪b j, (n : E)⟫_ℝ ^ 2 * ⟪b k, (n : E)⟫_ℝ ^ 2) (sph E) := fun j k =>
      continuous_integrable_sph (G := fun x => ⟪b j, x⟫_ℝ ^ 2 * ⟪b k, x⟫_ℝ ^ 2) (((hc j).pow 2).mul ((hc k).pow 2))
    have h4 : ∀ j, ∑ k, ∫ n, ⟪b j, (n : E)⟫_ℝ ^ 2 * ⟪b k, (n : E)⟫_ℝ ^ 2 ∂(sph E) = ∫ n, ⟪b j, (n : E)⟫_ℝ ^ 2 ∂(sph E) := fun j => by
      rw [← integral_finsetSum _ fun k _ => h3 j k]
      refine integral_congr_ae (Eventually.of_forall fun n => ?_)
      show ∑ k, ⟪b j, (n : E)⟫_ℝ ^ 2 * ⟪b k, (n : E)⟫_ℝ ^ 2 = ⟪b j, (n : E)⟫_ℝ ^ 2
      rw [← Finset.mul_sum, b.sum_sq_inner_right, norm_sph, one_pow, mul_one]
    simp only [h4]
    have h5 : ∀ j, ∫ n, ⟪b j, (n : E)⟫_ℝ ^ 2 ∂(sph E) = ∫ n, ⟪b i, (n : E)⟫_ℝ ^ 2 ∂(sph E) := fun j =>
      integral_component (fun x => x ^ 2) (by rw [b.norm_eq_one, b.norm_eq_one])
    simp only [h5]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, moment_two b i]
  have h3 : ∀ j k, ∫ n, ⟪b j, (n : E)⟫_ℝ ^ 2 * ⟪b k, (n : E)⟫_ℝ ^ 2 ∂(sph E) = if j = k then a₄ else a₄ / 3 := fun j k => by
    split_ifs with hjk
    · subst hjk
      rw [← h1 j]
      exact integral_congr_ae (Eventually.of_forall fun n => by ring)
    · have := moment_mixed b hjk
      rw [h1 j] at this; linarith
  simp only [h3] at h2
  have h4 : ∀ j : κ, ∑ k, (if j = k then a₄ else a₄ / 3) = (Fintype.card κ : ℝ) * (a₄ / 3) + 2 / 3 * a₄ := fun j => by
    have h5 : ∀ k : κ, (if j = k then a₄ else a₄ / 3) = a₄ / 3 + (if j = k then 2 / 3 * a₄ else 0) := fun k => by
      split_ifs <;> ring
    simp only [h5]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ j)]
  simp only [h4] at h2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

end Sphere

/-! ## 11. The surface and the volume of an ellipsoid to second order -/

section Expansions

/-- The square root to second order. -/
lemma sqrt_expand {z : ℝ} (hz : |z| ≤ 1 / 2) : |Real.sqrt (1 + z) - (1 + z / 2 - z ^ 2 / 8)| ≤ |z| ^ 3 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have h3 : 0 ≤ 1 + z := by linarith
  set a := Real.sqrt (1 + z) with ha
  set b := 1 + z / 2 - z ^ 2 / 8 with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 1 + z := Real.sq_sqrt h3
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith
  have hb1 : 1 / 2 ≤ b := by rw [hb]; linarith
  have h4 : (a - b) * (a + b) = z ^ 3 / 8 - z ^ 4 / 64 := by
    have : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    rw [this, ha2, hb]; ring
  have h5 : |a - b| * (a + b) ≤ |z| ^ 3 / 2 := by
    have h6 : |a - b| * (a + b) = |z ^ 3 / 8 - z ^ 4 / 64| := by
      rw [← h4, abs_mul, abs_of_nonneg (show 0 ≤ a + b by linarith)]
    rw [h6]
    have h7 : z ^ 3 / 8 - z ^ 4 / 64 = z ^ 3 * (1 / 8 - z / 64) := by ring
    rw [h7, abs_mul, abs_pow]
    have h8 : |1 / 8 - z / 64| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    calc |z| ^ 3 * |1 / 8 - z / 64| ≤ |z| ^ 3 * (1 / 2) := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = _ := by ring
  have h6 : |a - b| * (1 / 2) ≤ |a - b| * (a + b) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

/-- The inverse square to second order. -/
lemma inv_sq_expand {x : ℝ} (hx : |x| ≤ 1 / 8) : |(1 / (1 + x)) ^ 2 - (1 - 2 * x + 3 * x ^ 2)| ≤ 10 * |x| ^ 3 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have h3 : 0 < 1 + x := by linarith
  have h4 : (1 / (1 + x)) ^ 2 - (1 - 2 * x + 3 * x ^ 2) = -(x ^ 3 * ((4 + 3 * x) / (1 + x) ^ 2)) := by field_simp; ring
  rw [h4, abs_neg, abs_mul, abs_pow]
  have h5 : |(4 + 3 * x) / (1 + x) ^ 2| ≤ 10 := by
    rw [abs_of_nonneg (by have : 0 ≤ 4 + 3 * x := by linarith
                          positivity), div_le_iff₀ (by positivity)]
    nlinarith
  calc |x| ^ 3 * |(4 + 3 * x) / (1 + x) ^ 2| ≤ |x| ^ 3 * 10 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- The root of a weighted mean of inverse squares to second order. -/
lemma mean_expand {κ : Type} [Fintype κ] {p l : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {Λ t : ℝ} (hl : ∀ i, |l i| ≤ Λ)
    (ht : |t| * Λ ≤ 1 / 8) : |Real.sqrt (∑ i, p i * (1 / (1 + t * l i)) ^ 2) -
      (1 - t * ∑ i, p i * l i + t ^ 2 / 2 * (3 * ∑ i, p i * l i ^ 2 - (∑ i, p i * l i) ^ 2))| ≤ 40 * (|t| * Λ) ^ 3 := by
  have hne : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hp1; norm_num at hp1
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hl (Classical.arbitrary κ))
  set A := |t| * Λ with hA
  have hA0 : 0 ≤ A := by positivity
  set g := ∑ i, p i * l i with hg
  set q := ∑ i, p i * l i ^ 2 with hq
  have htl : ∀ i, |t * l i| ≤ A := fun i => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hl i) (abs_nonneg _)
  -- the means
  have wm : ∀ {F : κ → ℝ} {B : ℝ}, (∀ i, |F i| ≤ B) → |∑ i, p i * F i| ≤ B := fun {F B} hF => by
    calc |∑ i, p i * F i| ≤ ∑ i, |p i * F i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, p i * B := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hp i)]; exact mul_le_mul_of_nonneg_left (hF i) (hp i)
      _ = B := by rw [← Finset.sum_mul, hp1, one_mul]
  have g1 : |t * g| ≤ A := by
    have : t * g = ∑ i, p i * (t * l i) := by rw [hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; exact wm htl
  have q1 : |t ^ 2 * q| ≤ A ^ 2 := by
    have : t ^ 2 * q = ∑ i, p i * (t * l i) ^ 2 := by rw [hq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; exact wm fun i => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (htl i) 2
  -- the sum of the inverse squares
  set r := ∑ i, p i * ((1 / (1 + t * l i)) ^ 2 - (1 - 2 * (t * l i) + 3 * (t * l i) ^ 2)) with hr
  have r1 : |r| ≤ 10 * A ^ 3 := wm fun i => (inv_sq_expand ((htl i).trans ht)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (htl i) 3) (by norm_num))
  have hs : ∑ i, p i * (1 / (1 + t * l i)) ^ 2 = 1 + (-(2 * (t * g)) + 3 * (t ^ 2 * q) + r) := by
    have e1 : r = ∑ i, p i * (1 / (1 + t * l i)) ^ 2 - (∑ i, p i - 2 * (t * g) + 3 * (t ^ 2 * q)) := by
      rw [hr, hg, hq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, hp1]; ring
  set w := 3 * (t ^ 2 * q) + r with hw
  set z := -(2 * (t * g)) + 3 * (t ^ 2 * q) + r with hz
  have hA2 : A ^ 2 ≤ A / 8 := by nlinarith
  have hA3 : A ^ 3 ≤ A ^ 2 / 8 := by nlinarith [sq_nonneg A]
  have w1 : |w| ≤ 5 * A ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)]
    linarith [sq_nonneg A]
  have z1 : |z| ≤ 3 * A := by
    have e1 : z = -(2 * (t * g)) + w := by rw [hz, hw]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_two]; linarith
  rw [hs]
  have h1 := sqrt_expand (z := z) (by linarith)
  have h2 : |z| ^ 3 ≤ 27 * A ^ 3 := by
    calc |z| ^ 3 ≤ (3 * A) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) z1 3
      _ = _ := by ring
  -- the remaining terms
  have h3 : 1 + z / 2 - z ^ 2 / 8 - (1 - t * g + t ^ 2 / 2 * (3 * q - g ^ 2)) = r / 2 - w * (w - 4 * (t * g)) / 8 := by
    rw [hz, hw]; ring
  have h4 : |w * (w - 4 * (t * g))| ≤ 25 * A ^ 3 := by
    rw [abs_mul]
    have e1 : |w - 4 * (t * g)| ≤ 5 * A := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)]; linarith
    calc |w| * |w - 4 * (t * g)| ≤ 5 * A ^ 2 * (5 * A) := mul_le_mul w1 e1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h5 : |r / 2 - w * (w - 4 * (t * g)) / 8| ≤ 9 * A ^ 3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_two, abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num)]
    have : 0 ≤ A ^ 3 := by positivity
    linarith
  have h6 : Real.sqrt (1 + z) - (1 - t * g + t ^ 2 / 2 * (3 * q - g ^ 2)) =
      (Real.sqrt (1 + z) - (1 + z / 2 - z ^ 2 / 8)) + (1 + z / 2 - z ^ 2 / 8 - (1 - t * g + t ^ 2 / 2 * (3 * q - g ^ 2))) := by ring
  rw [h6, h3]
  refine (abs_add_le _ _).trans ?_
  have : 0 ≤ A ^ 3 := by positivity
  linarith

/-- The integral of a combination of three functions. -/
lemma integral_quad {X : Type} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f₁ f₂ f₃ : X → ℝ}
    (h1 : Integrable f₁ m) (h2 : Integrable f₂ m) (h3 : Integrable f₃ m) (t s : ℝ) :
    ∫ x, (1 - t * f₁ x + s * (3 * f₂ x - f₃ x)) ∂m = m.real univ - t * ∫ x, f₁ x ∂m + s * (3 * ∫ x, f₂ x ∂m - ∫ x, f₃ x ∂m) := by
  have k0 : Integrable (fun _ : X => (1 : ℝ)) m := integrable_const _
  have k1 : Integrable (fun x => (1 : ℝ) - t * f₁ x) m := k0.sub (h1.const_mul t)
  have k2 : Integrable (fun x => 3 * f₂ x - f₃ x) m := (h2.const_mul 3).sub h3
  rw [integral_add k1 (k2.const_mul s), integral_sub k0 (h1.const_mul t), integral_const_mul, integral_const_mul,
    integral_sub (h2.const_mul 3) h3, integral_const_mul, integral_const, smul_eq_mul, mul_one]

end Expansions

section Diagonal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {κ : Type} [Fintype κ] {u : OrthonormalBasis κ ℝ E} {l : κ → ℝ} {A : E →ₗ[ℝ] E}

/-- The inverse of `1 + A`. -/
noncomputable def invL (A : E →ₗ[ℝ] E) : E →L[ℝ] E := Ring.inverse (1 + LinearMap.toContinuousLinearMap A)

lemma isUnit_onePlus (h : Function.Surjective (onePlus A)) : IsUnit (1 + LinearMap.toContinuousLinearMap A) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨LinearMap.injective_iff_surjective.2 h, h⟩

lemma invL_apply (h : Function.Surjective (onePlus A)) {x y : E} (hy : y + A y = x) : invL A x = y := by
  have h1 : (1 + LinearMap.toContinuousLinearMap A) y = x := hy
  have h2 : (invL A * (1 + LinearMap.toContinuousLinearMap A)) y = y := by
    rw [invL, Ring.inverse_mul_cancel _ (isUnit_onePlus h)]; rfl
  rw [← h1]; exact h2

lemma onePlus_invL (h : Function.Surjective (onePlus A)) (x : E) : invL A x + A (invL A x) = x := by
  obtain ⟨y, hy⟩ := h x
  rw [invL_apply h hy]; exact hy

/-- **The determinant** of `1 + t A` in terms of the eigenvalues. -/
lemma det_diag (hA : ∀ i, A (u i) = l i • u i) (t : ℝ) : LinearMap.det (onePlus (t • A)) = ∏ i, (1 + t * l i) := by
  classical
  rw [← LinearMap.det_toMatrix u.toBasis]
  have h1 : LinearMap.toMatrix u.toBasis u.toBasis (onePlus (t • A)) = Matrix.diagonal fun i => 1 + t * l i := by
    ext i j
    rw [LinearMap.toMatrix_apply, u.coe_toBasis, u.coe_toBasis_repr_apply, u.repr_apply_apply, onePlus_apply,
      LinearMap.smul_apply, hA, inner_add_right, real_inner_smul_right, real_inner_smul_right, u.inner_eq_ite,
      Matrix.diagonal_apply]
    split_ifs with hij
    · rw [hij]; ring
    · ring
  rw [h1, Matrix.det_diagonal]

/-- **The length of `(1 + t A)⁻¹ x`** in terms of the eigenvalues. -/
lemma norm_invL_diag (hA : ∀ i, A (u i) = l i • u i) {t : ℝ} (ht : ∀ i, 1 + t * l i ≠ 0) :
    Function.Surjective (onePlus (t • A)) ∧
      ∀ x, ‖invL (t • A) x‖ = Real.sqrt (∑ i, ⟪u i, x⟫_ℝ ^ 2 * (1 / (1 + t * l i)) ^ 2) := by
  have h1 : ∀ x : E, (∑ i, (⟪u i, x⟫_ℝ * (1 / (1 + t * l i))) • u i) + (t • A) (∑ i, (⟪u i, x⟫_ℝ * (1 / (1 + t * l i))) • u i) = x := by
    intro x
    rw [map_sum, ← Finset.sum_add_distrib]
    conv_rhs => rw [← u.sum_repr' x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, hA, smul_smul, smul_smul, ← add_smul]
    congr 1
    have := ht i
    field_simp
  have h2 : Function.Surjective (onePlus (t • A)) := fun x => ⟨_, h1 x⟩
  refine ⟨h2, fun x => ?_⟩
  rw [invL_apply h2 (h1 x), ← Real.sqrt_sq (norm_nonneg _), ← u.sum_sq_inner_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [u.orthonormal.inner_right_fintype]; ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **The surface to second order**: the integral of `|(1 + t A)⁻¹ n|` over the unit sphere. With `τ = tr A` and
`q = tr A²` it is `ω [1 - t τ/d + (t²/2)(3 q/d - (2 q + τ²)/(d (d+2)))]` up to terms of third order. -/
lemma sphere_expand (hA : ∀ i, A (u i) = l i • u i) {Λ : ℝ} (hl : ∀ i, |l i| ≤ Λ) {t : ℝ} (ht : |t| * Λ ≤ 1 / 8)
    [Nonempty κ] : |∫ n, ‖invL (t • A) (n : E)‖ ∂(sph E) - ωS E * (1 - t * (∑ i, l i) / Fintype.card κ +
      t ^ 2 / 2 * (3 * (∑ i, l i ^ 2) / Fintype.card κ -
        (2 * (∑ i, l i ^ 2) + (∑ i, l i) ^ 2) / (Fintype.card κ * (Fintype.card κ + 2))))| ≤ 40 * (|t| * Λ) ^ 3 * ωS E := by
  classical
  set d : ℝ := (Fintype.card κ : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hne : ∀ i, 1 + t * l i ≠ 0 := fun i => by
    have h1 : |t * l i| ≤ 1 / 8 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hl i) (abs_nonneg _)).trans ht
    have := (abs_le.1 h1).1
    linarith
  obtain ⟨_, hinv⟩ := norm_invL_diag hA hne
  have hc : ∀ i, Continuous fun x : E => ⟪u i, x⟫_ℝ := fun i => continuous_const.inner continuous_id
  -- the integrals of the terms
  have m2 : ∀ i, ∫ n, ⟪u i, (n : E)⟫_ℝ ^ 2 ∂(sph E) = ωS E / d := fun i => by
    rw [eq_div_iff hd0.ne', mul_comm]; exact moment_two u i
  have m4 : ∀ i j, ∫ n, ⟪u i, (n : E)⟫_ℝ ^ 2 * ⟪u j, (n : E)⟫_ℝ ^ 2 ∂(sph E) =
      ωS E / (d * (d + 2)) * (1 + if i = j then 2 else 0) := fun i j => by
    have h4 := moment_four u i
    split_ifs with hij
    · subst hij
      have e1 : ∫ n, ⟪u i, (n : E)⟫_ℝ ^ 2 * ⟪u i, (n : E)⟫_ℝ ^ 2 ∂(sph E) = ∫ n, ⟪u i, (n : E)⟫_ℝ ^ 4 ∂(sph E) :=
        integral_congr_ae (Eventually.of_forall fun n => by ring)
      rw [e1]; field_simp; rw [← hd] at h4; linarith
    · have h5 := moment_mixed u hij
      field_simp; rw [← hd] at h4
      have h6 : d * (d + 2) * (3 * ∫ n, ⟪u i, (n : E)⟫_ℝ ^ 2 * ⟪u j, (n : E)⟫_ℝ ^ 2 ∂(sph E)) = 3 * ωS E := by rw [h5]; exact h4
      linarith
  have i1 : ∀ i, Integrable (fun n : sphere (0 : E) 1 => ⟪u i, (n : E)⟫_ℝ ^ 2 * l i) (sph E) := fun i =>
    continuous_integrable_sph (G := fun x => ⟪u i, x⟫_ℝ ^ 2 * l i) (((hc i).pow 2).mul continuous_const)
  have i2 : ∀ i, Integrable (fun n : sphere (0 : E) 1 => ⟪u i, (n : E)⟫_ℝ ^ 2 * l i ^ 2) (sph E) := fun i =>
    continuous_integrable_sph (G := fun x => ⟪u i, x⟫_ℝ ^ 2 * l i ^ 2) (((hc i).pow 2).mul continuous_const)
  have i3 : ∀ i j, Integrable (fun n : sphere (0 : E) 1 => l i * l j * (⟪u i, (n : E)⟫_ℝ ^ 2 * ⟪u j, (n : E)⟫_ℝ ^ 2)) (sph E) :=
    fun i j => continuous_integrable_sph (G := fun x => l i * l j * (⟪u i, x⟫_ℝ ^ 2 * ⟪u j, x⟫_ℝ ^ 2))
      (continuous_const.mul (((hc i).pow 2).mul ((hc j).pow 2)))
  have a1 : ∫ n, (∑ i, ⟪u i, (n : E)⟫_ℝ ^ 2 * l i) ∂(sph E) = ωS E / d * ∑ i, l i := by
    rw [integral_finsetSum _ fun i _ => i1 i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_mul_const, m2]
  have a2 : ∫ n, (∑ i, ⟪u i, (n : E)⟫_ℝ ^ 2 * l i ^ 2) ∂(sph E) = ωS E / d * ∑ i, l i ^ 2 := by
    rw [integral_finsetSum _ fun i _ => i2 i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_mul_const, m2]
  have a3 : ∫ n, (∑ i, ⟪u i, (n : E)⟫_ℝ ^ 2 * l i) ^ 2 ∂(sph E) =
      ωS E / (d * (d + 2)) * (2 * ∑ i, l i ^ 2 + (∑ i, l i) ^ 2) := by
    have e1 : ∀ n : sphere (0 : E) 1, (∑ i, ⟪u i, (n : E)⟫_ℝ ^ 2 * l i) ^ 2 =
        ∑ i, ∑ j, l i * l j * (⟪u i, (n : E)⟫_ℝ ^ 2 * ⟪u j, (n : E)⟫_ℝ ^ 2) := fun n => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i3 i j]
    have e2 : ∀ i, ∫ n, ∑ j, l i * l j * (⟪u i, (n : E)⟫_ℝ ^ 2 * ⟪u j, (n : E)⟫_ℝ ^ 2) ∂(sph E) =
        ωS E / (d * (d + 2)) * (l i * ∑ j, l j + 2 * l i ^ 2) := fun i => by
      rw [integral_finsetSum _ fun j _ => i3 i j]
      have e3 : ∀ j, ∫ n, l i * l j * (⟪u i, (n : E)⟫_ℝ ^ 2 * ⟪u j, (n : E)⟫_ℝ ^ 2) ∂(sph E) =
          ωS E / (d * (d + 2)) * (l i * l j) + (if i = j then ωS E / (d * (d + 2)) * (2 * (l i * l j)) else 0) := fun j => by
        rw [integral_const_mul, m4]; split_ifs <;> ring
      simp only [e3]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    simp only [e2]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  -- the integrand to second order
  set Q : E → ℝ := fun x => 1 - t * ∑ i, ⟪u i, x⟫_ℝ ^ 2 * l i + t ^ 2 / 2 * (3 * ∑ i, ⟪u i, x⟫_ℝ ^ 2 * l i ^ 2 -
    (∑ i, ⟪u i, x⟫_ℝ ^ 2 * l i) ^ 2) with hQ
  have c1 : Continuous fun x : E => ∑ i, ⟪u i, x⟫_ℝ ^ 2 * l i := continuous_finsetSum _ fun i _ => ((hc i).pow 2).mul continuous_const
  have c2 : Continuous fun x : E => ∑ i, ⟪u i, x⟫_ℝ ^ 2 * l i ^ 2 := continuous_finsetSum _ fun i _ => ((hc i).pow 2).mul continuous_const
  have hQi : ∫ n, Q n ∂(sph E) = ωS E * (1 - t * (∑ i, l i) / d + t ^ 2 / 2 * (3 * (∑ i, l i ^ 2) / d -
      (2 * (∑ i, l i ^ 2) + (∑ i, l i) ^ 2) / (d * (d + 2)))) := by
    have j1 := continuous_integrable_sph (E := E) c1
    have j2 := continuous_integrable_sph (E := E) c2
    have j3 : Integrable (fun n : sphere (0 : E) 1 => (∑ i, ⟪u i, (n : E)⟫_ℝ ^ 2 * l i) ^ 2) (sph E) :=
      continuous_integrable_sph (G := fun x => (∑ i, ⟪u i, x⟫_ℝ ^ 2 * l i) ^ 2) (c1.pow 2)
    have e1 := integral_quad j1 j2 j3 t (t ^ 2 / 2)
    rw [a1, a2, a3] at e1
    refine e1.trans ?_
    show ωS E - _ + _ = _
    field_simp
  have hinvc : Continuous fun x : E => ‖invL (t • A) x‖ := (invL (t • A)).continuous.norm
  have hQc : Continuous Q := by simp only [hQ]; fun_prop
  rw [← hQi, ← integral_sub (continuous_integrable_sph hinvc) (continuous_integrable_sph hQc), ← Real.norm_eq_abs]
  have j0 : Integrable (fun _ : sphere (0 : E) 1 => 40 * (|t| * Λ) ^ 3) (sph E) := integrable_const _
  refine (norm_integral_le_of_norm_le j0 (Eventually.of_forall fun n => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs, hinv]
    refine mean_expand (p := fun i => ⟪u i, (n : E)⟫_ℝ ^ 2) (fun i => sq_nonneg _) ?_ hl ht
    rw [u.sum_sq_inner_right, norm_sph, one_pow]
  · rw [integral_const, smul_eq_mul, mul_comm]; rfl

end Diagonal

end

section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal InnerProductSpace ContDiff Pointwise Convolution

/-! ## 12. The surface and the volume are smooth functions of the parameters -/

section Smooth

variable {d : ℕ}

/-- The matrix as a continuous linear map, depending linearly on the parameters. -/
noncomputable def symCL (d : ℕ) : SymV d →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap : (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ]
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))).toLinearMap ∘ₗ symT d)

lemma symCL_eq (γ : SymV d) : symCL d γ = LinearMap.toContinuousLinearMap (symT d γ) := rfl

lemma onePlus_symT_surjective {γ : SymV d} (hγ : ‖γ‖ < 1) : Function.Surjective (onePlus (symT d γ)) :=
  onePlus_surjective (norm_symT_le γ) hγ

set_option synthInstance.maxHeartbeats 200000 in
/-- The inverse of `1 + γ` is a smooth function of `γ`. -/
lemma contDiffAt_invL {γ : SymV d} (hγ : ‖γ‖ < 1) : ContDiffAt ℝ ∞ (fun γ : SymV d => invL (symT d γ)) γ := by
  obtain ⟨x, hx⟩ := isUnit_onePlus (onePlus_symT_surjective hγ)
  have h1 : ContDiffAt ℝ ∞ (Ring.inverse : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) → _) (1 + symCL d γ) := by
    rw [symCL_eq, ← hx]; exact contDiffAt_ringInverse ℝ x
  have h2 : ContDiffAt ℝ ∞ (fun γ : SymV d => 1 + symCL d γ) γ := contDiffAt_const.add (symCL d).contDiff.contDiffAt
  exact h1.comp γ h2

/-- A smooth function that is one on the unit sphere and vanishes near the origin and far away. -/
noncomputable def cutS (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (1 : ℝ)) (‖x‖ ^ 2)

lemma contDiff_cutS : ContDiff ℝ ∞ (cutS (d := d)) := by
  unfold cutS
  exact (ContDiffBump.contDiff _).comp (contDiff_norm_sq ℝ)

lemma cutS_one {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) : cutS x = 1 := by
  rw [cutS, hx, one_pow]
  exact ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_self (by norm_num))

lemma cutS_zero {x : EuclideanSpace ℝ (Fin d)} (hx : 1 / 2 ≤ |‖x‖ ^ 2 - 1|) : cutS x = 0 := by
  rw [cutS]
  exact ContDiffBump.zero_of_le_dist _ (by rw [Real.dist_eq]; exact hx)

/-- The length of `(1 + γ)⁻¹ x` with a cut-off is smooth in both variables. -/
lemma contDiffOn_len : ContDiffOn ℝ ∞ (fun p : SymV d × EuclideanSpace ℝ (Fin d) => cutS p.2 * ‖invL (symT d p.1) p.2‖)
    (ball (0 : SymV d) 1 ×ˢ univ) := by
  intro p hp
  have hγ : ‖p.1‖ < 1 := mem_ball_zero_iff.1 hp.1
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hx : p.2 = 0
  · -- near the origin the cut-off vanishes
    have h1 : (fun p : SymV d × EuclideanSpace ℝ (Fin d) => cutS p.2 * ‖invL (symT d p.1) p.2‖) =ᶠ[𝓝 p] fun _ => 0 := by
      have h2 : ∀ᶠ q : SymV d × EuclideanSpace ℝ (Fin d) in 𝓝 p, ‖q.2‖ ^ 2 < 1 / 2 := by
        have h3 : Continuous fun q : SymV d × EuclideanSpace ℝ (Fin d) => ‖q.2‖ ^ 2 := continuous_snd.norm.pow 2
        exact h3.continuousAt.eventually_lt continuousAt_const (by rw [hx, norm_zero]; norm_num)
      filter_upwards [h2] with q hq
      have h4 : 0 ≤ ‖q.2‖ ^ 2 := by positivity
      rw [cutS_zero (by rw [abs_of_nonpos (by linarith)]; linarith), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · have h1 : ContDiffAt ℝ ∞ (fun p : SymV d × EuclideanSpace ℝ (Fin d) => invL (symT d p.1)) p :=
      (contDiffAt_invL hγ).comp p contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun p : SymV d × EuclideanSpace ℝ (Fin d) => invL (symT d p.1) p.2) p := h1.clm_apply contDiffAt_snd
    have h3 : invL (symT d p.1) p.2 ≠ 0 := fun h => by
      have h4 := onePlus_invL (onePlus_symT_surjective hγ) p.2
      rw [h, map_zero, add_zero] at h4; exact hx h4.symm
    exact (contDiff_cutS.contDiffAt.comp p contDiffAt_snd).mul (h2.norm ℝ h3)

/-- The integral of the length of `(1 + γ)⁻¹ n` over the unit sphere. -/
noncomputable def lenI (d : ℕ) (γ : SymV d) : ℝ := ∫ n, ‖invL (symT d γ) (n : EuclideanSpace ℝ (Fin d))‖ ∂(sph (EuclideanSpace ℝ (Fin d)))

/-- **The integral over the sphere is smooth.** -/
lemma contDiffOn_lenI : ContDiffOn ℝ ∞ (lenI d) (ball (0 : SymV d) 1) := by
  set m : Measure (EuclideanSpace ℝ (Fin d)) := (sph (EuclideanSpace ℝ (Fin d))).map Subtype.val with hm
  have hmf : IsFiniteMeasure m := by rw [hm]; infer_instance
  set g : SymV d → EuclideanSpace ℝ (Fin d) → ℝ := fun γ x => cutS x * ‖invL (symT d γ) x‖ with hg
  have h1 := contDiffOn_convolution_right_with_param_comp (𝕜 := ℝ) (n := (⊤ : ℕ∞)) (μ := m) (ContinuousLinearMap.mul ℝ ℝ)
    (s := ball (0 : SymV d) 1) (v := fun _ => (0 : EuclideanSpace ℝ (Fin d))) contDiffOn_const (f := fun _ => (1 : ℝ)) (g := g)
    (k := closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) isOpen_ball (isCompact_closedBall _ _) (fun γ x _ hx => by
      rw [mem_closedBall_zero_iff, not_le] at hx
      have h2 : 1 / 2 ≤ |‖x‖ ^ 2 - 1| := by
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
      simp only [hg]; rw [cutS_zero h2, zero_mul]) (locallyIntegrable_const _) contDiffOn_len
  refine h1.congr fun γ _ => ?_
  show lenI d γ = ∫ x, (1 : ℝ) * g γ (0 - x) ∂m
  rw [hm, (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map, lenI]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  show _ = (1 : ℝ) * (cutS (0 - (n : EuclideanSpace ℝ (Fin d))) * ‖invL (symT d γ) (0 - (n : EuclideanSpace ℝ (Fin d)))‖)
  rw [zero_sub, map_neg, norm_neg, cutS_one (by rw [norm_neg]; exact norm_sph n), one_mul, one_mul]

/-- **The determinant is smooth.** -/
lemma contDiff_det : ContDiff ℝ ∞ fun γ : SymV d => LinearMap.det (onePlus (symT d γ)) := by
  classical
  set b := (EuclideanSpace.basisFun (Fin d) ℝ) with hb
  have h1 : ∀ γ : SymV d, LinearMap.det (onePlus (symT d γ)) =
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, ((if σ i = i then 1 else 0) + symM γ (σ i) i) := by
    intro γ
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply, onePlus_apply, inner_add_right,
      b.inner_eq_ite, inner_symT]
    congr 1
    have h2 : ∀ (j k : Fin d), b j k = if k = j then 1 else 0 := fun j k => by
      rw [hb, EuclideanSpace.basisFun_apply]; simp
    simp only [h2]
    rw [Finset.sum_eq_single (σ i)]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [h1]
  have h2 : ∀ i j : Fin d, ContDiff ℝ ∞ fun γ : SymV d => symM γ i j := fun i j => by
    unfold symM; fun_prop
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => contDiff_const.add (h2 _ _))

end Smooth

end

section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal InnerProductSpace ContDiff Pointwise

/-! ## 13. The energy of an ellipsoid -/

section EllEnergy

variable {d : ℕ}

/-- **The surface area of the ellipsoid** `(1 + γ) K`, where `K` is the ball of unit diameter: by Nanson's formula the
surface element `dσ` with the normal `n` becomes `|det (1 + γ)| |(1 + γ)⁻¹ n| dσ` (the matrix is symmetric). -/
noncomputable def surfE (d : ℕ) (γ : SymV d) : ℝ := (1 / 2) ^ (d - 1) * (|LinearMap.det (onePlus (symT d γ))| * lenI d γ)

/-- **The energy of an ellipsoid** in units of the energy of the critical ball: `d S(γ)/S(0) - (d-1) |K(γ)|/|K|`. -/
noncomputable def eEll (d : ℕ) (γ : SymV d) : ℝ :=
  d * (surfE d γ / surfE d 0) - ((d : ℝ) - 1) * (volume.real (ellipK d γ) / volume.real (ellipK d 0))

/-- **The eigenvalues of the second derivatives** at the ball: `1 - d` for the change of the size, and
`2 (d + 1)/(d + 2)` for the other changes of the shape. -/
noncomputable def ellEig (d : ℕ) (j : Fin (d * (d + 1) / 2)) : ℝ := if (j : ℕ) = 0 then 1 - d else 2 * (d + 1) / (d + 2)

lemma ellEig_ne_zero (hd : 2 ≤ d) (j : Fin (d * (d + 1) / 2)) : ellEig d j ≠ 0 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [ellEig]; split_ifs
  · linarith
  · positivity

/-- The eigenvalues and the eigenvectors of the matrix with the coordinates `v`. -/
lemma exists_eigen (v : SymV d) : ∃ (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (l : Fin d → ℝ),
    (∀ i, symT d v (u i) = l i • u i) ∧ (∀ i, |l i| ≤ ‖v‖) ∧ ∑ i, l i = ⟪v, oneV d⟫_ℝ ∧ ∑ i, l i ^ 2 = ‖v‖ ^ 2 := by
  classical
  have hs : (symT d v).IsSymmetric := fun x y => symT_symm v x y
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  set u := hs.eigenvectorBasis hn with hu
  set l := hs.eigenvalues hn with hl
  have h1 : ∀ i, symT d v (u i) = l i • u i := fun i => hs.apply_eigenvectorBasis hn i
  set e := EuclideanSpace.basisFun (Fin d) ℝ with he
  have he1 : ∀ (j k : Fin d), e j k = if k = j then 1 else 0 := fun j k => by
    rw [he, EuclideanSpace.basisFun_apply]; simp
  have hrow : ∀ i k : Fin d, symT d v (e i) k = symM v k i := fun i k => by
    rw [symT_apply]; simp only [he1]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hdiag : ∀ i : Fin d, ∀ x : EuclideanSpace ℝ (Fin d), ⟪e i, x⟫_ℝ = x i := fun i x => by
    rw [← e.repr_apply_apply, he, EuclideanSpace.basisFun_repr]
  refine ⟨u, l, h1, fun i => ?_, ?_, ?_⟩
  · have h2 := norm_symT_le v (u i)
    rwa [h1, norm_smul, u.norm_eq_one, mul_one, mul_one, Real.norm_eq_abs] at h2
  · have h2 := (symT d v).trace_eq_sum_inner u
    have h3 := (symT d v).trace_eq_sum_inner e
    have h4 : ∑ i, l i = ∑ i, ⟪u i, symT d v (u i)⟫_ℝ := Finset.sum_congr rfl fun i _ => by
      rw [h1, real_inner_smul_right, real_inner_self_eq_norm_sq, u.norm_eq_one]; ring
    rw [h4, ← h2, h3, ← sum_symM_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdiag, hrow]
    simp [symM_oneV]
  · have h2 := (symT d v ∘ₗ symT d v).trace_eq_sum_inner u
    have h3 := (symT d v ∘ₗ symT d v).trace_eq_sum_inner e
    have h4 : ∑ i, l i ^ 2 = ∑ i, ⟪u i, (symT d v ∘ₗ symT d v) (u i)⟫_ℝ := Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.comp_apply, h1, map_smul, h1, smul_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, u.norm_eq_one]; ring
    rw [h4, ← h2, h3, ← real_inner_self_eq_norm_sq, ← sum_symM_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.comp_apply, ← symT_symm, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrow, symM_comm v k i]; simp [sq]

/-- The determinant is positive near the unit matrix. -/
lemma det_pos {γ : SymV d} (hγ : ‖γ‖ < 1) : 0 < LinearMap.det (onePlus (symT d γ)) := by
  obtain ⟨u, l, h1, h2, _, _⟩ := exists_eigen γ
  have h3 := det_diag h1 1
  rw [one_smul] at h3
  rw [h3]
  refine Finset.prod_pos fun i _ => ?_
  have := (abs_le.1 (h2 i)).1
  linarith

/-- The volume of an ellipsoid. -/
lemma volume_ellipK (γ : SymV d) : volume.real (ellipK d γ) =
    |LinearMap.det (onePlus (symT d γ))| * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
  rw [ellipK, ellK, measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- The part of the energy that is a function of the matrix. -/
noncomputable def eD (d : ℕ) (γ : SymV d) : ℝ :=
  LinearMap.det (onePlus (symT d γ)) * (d * (lenI d γ / ωS (EuclideanSpace ℝ (Fin d))) - ((d : ℝ) - 1))

lemma onePlus_zero : onePlus (symT d 0) = LinearMap.id := by
  rw [map_zero, onePlus, add_zero]

lemma lenI_zero : lenI d 0 = ωS (EuclideanSpace ℝ (Fin d)) := by
  have h1 : ∀ n : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ‖invL (symT d 0) (n : EuclideanSpace ℝ (Fin d))‖ = 1 := fun n => by
    rw [invL_apply (x := (n : EuclideanSpace ℝ (Fin d))) (onePlus_symT_surjective (by simp)) (y := n) (by rw [map_zero]; simp)]
    exact norm_sph n
  rw [lenI]; simp only [h1]
  rw [integral_const, smul_eq_mul, mul_one]; rfl

lemma eEll_eq [NeZero d] {γ : SymV d} (hγ : ‖γ‖ < 1) : eEll d γ = eD d γ := by
  have hω := ωS_pos (E := EuclideanSpace ℝ (Fin d))
  have hv : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ (by norm_num)).ne' measure_closedBall_lt_top.ne
  have hD := det_pos hγ
  have h1 : surfE d γ / surfE d 0 = LinearMap.det (onePlus (symT d γ)) * (lenI d γ / ωS (EuclideanSpace ℝ (Fin d))) := by
    rw [surfE, surfE, onePlus_zero, LinearMap.det_id, abs_one, one_mul, lenI_zero, abs_of_pos hD]
    field_simp
  have h2 : volume.real (ellipK d γ) / volume.real (ellipK d 0) = LinearMap.det (onePlus (symT d γ)) := by
    rw [volume_ellipK, volume_ellipK, onePlus_zero, LinearMap.det_id, abs_one, one_mul, abs_of_pos hD]
    field_simp
  rw [eEll, h1, h2, eD]; ring

lemma contDiffOn_eD : ContDiffOn ℝ ∞ (eD d) (ball 0 1) := by
  unfold eD
  exact contDiff_det.contDiffOn.mul ((contDiffOn_const.mul (contDiffOn_lenI.div_const _)).sub contDiffOn_const)

/-- **The energy of an ellipsoid to second order**, along any direction `v`. -/
lemma eD_expand [NeZero d] (v : SymV d) : (fun t : ℝ => eD d (t • v) - 1 - t ^ 2 / 2 *
    (-(((d : ℝ) + 3) / (d + 2)) * ⟪v, oneV d⟫_ℝ ^ 2 + 2 * (d + 1) / (d + 2) * ‖v‖ ^ 2)) =o[𝓝 0] fun t : ℝ => t ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hω := ωS_pos (E := EuclideanSpace ℝ (Fin d))
  obtain ⟨u, l, h1, h2, hτ, hq⟩ := exists_eigen v
  set τ := ⟪v, oneV d⟫_ℝ with hτd
  set q := ‖v‖ ^ 2 with hqd
  set Λ := ‖v‖ with hΛ
  set om := ωS (EuclideanSpace ℝ (Fin d)) with homd
  obtain ⟨r, hr, hprod⟩ := prod_expand Finset.univ l
  rw [hτ, hq] at hprod
  have hdet : ∀ t : ℝ, LinearMap.det (onePlus (symT d (t • v))) = 1 + t * τ + t ^ 2 / 2 * (τ ^ 2 - q) + t ^ 3 * r t := fun t => by
    rw [map_smul, det_diag h1, hprod]
  -- the surface
  set N : ℝ → ℝ := fun t => 1 - t * τ / d + t ^ 2 / 2 * (3 * q / d - (2 * q + τ ^ 2) / (d * (d + 2))) with hN
  set Er : ℝ → ℝ := fun t => lenI d (t • v) / om - N t with hEr
  have hErb : ∀ᶠ t : ℝ in 𝓝 0, ‖Er t‖ ≤ 40 * Λ ^ 3 * ‖t ^ 3‖ := by
    have h3 : ∀ᶠ t : ℝ in 𝓝 0, |t| * Λ < 1 / 8 := by
      have : Continuous fun t : ℝ => |t| * Λ := by fun_prop
      exact this.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [h3] with t ht
    have h4 := sphere_expand h1 h2 ht.le
    rw [hτ, hq, Fintype.card_fin, ← homd, ← map_smul] at h4
    have h5 : Er t = (lenI d (t • v) - om * N t) / om := by simp only [hEr]; field_simp
    rw [h5, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hω, div_le_iff₀ hω, Real.norm_eq_abs, abs_pow]
    refine h4.trans (le_of_eq ?_)
    rw [mul_pow]; ring
  -- everything together
  have key : ∀ t : ℝ, eD d (t • v) - 1 - t ^ 2 / 2 * (-(((d : ℝ) + 3) / (d + 2)) * τ ^ 2 + 2 * (d + 1) / (d + 2) * q) =
      t ^ 3 * (r t * (1 - t * τ + t ^ 2 / 2 * (3 * q - (2 * q + τ ^ 2) / (d + 2))) +
        (τ / 2 * (3 * q - (2 * q + τ ^ 2) / (d + 2)) - (τ ^ 2 - q) / 2 * τ) +
          t * ((τ ^ 2 - q) / 2 * ((3 * q - (2 * q + τ ^ 2) / (d + 2)) / 2))) +
        (1 + t * τ + t ^ 2 / 2 * (τ ^ 2 - q) + t ^ 3 * r t) * (d * Er t) := fun t => by
    have h3 : lenI d (t • v) / om = N t + Er t := by simp only [hEr]; ring
    rw [eD, hdet, ← homd, h3]
    simp only [hN]
    field_simp
    ring
  simp only [key]
  have b1 : (fun t : ℝ => t ^ 3) =o[𝓝 0] fun t : ℝ => t ^ 2 := by
    have := Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (show 2 < 3 by norm_num)
    exact this
  have b2 : (fun t : ℝ => Er t) =O[𝓝 0] fun t : ℝ => t ^ 3 := Asymptotics.IsBigO.of_bound _ hErb
  have bdd : ∀ {F : ℝ → ℝ}, Continuous F → F =O[𝓝 0] fun _ : ℝ => (1 : ℝ) := fun {F} hF =>
    (hF.tendsto 0).isBigO_one ℝ
  have b3 : (fun t : ℝ => t ^ 3 * (r t * (1 - t * τ + t ^ 2 / 2 * (3 * q - (2 * q + τ ^ 2) / (d + 2))) +
        (τ / 2 * (3 * q - (2 * q + τ ^ 2) / (d + 2)) - (τ ^ 2 - q) / 2 * τ) +
          t * ((τ ^ 2 - q) / 2 * ((3 * q - (2 * q + τ ^ 2) / (d + 2)) / 2)))) =O[𝓝 0] fun t : ℝ => t ^ 3 := by
    have := (Asymptotics.isBigO_refl (fun t : ℝ => t ^ 3) (𝓝 0)).mul (bdd (F := fun t => r t * (1 - t * τ + t ^ 2 / 2 *
      (3 * q - (2 * q + τ ^ 2) / (d + 2))) + (τ / 2 * (3 * q - (2 * q + τ ^ 2) / (d + 2)) - (τ ^ 2 - q) / 2 * τ) +
        t * ((τ ^ 2 - q) / 2 * ((3 * q - (2 * q + τ ^ 2) / (d + 2)) / 2))) (by fun_prop))
    simpa using this
  have b4 : (fun t : ℝ => (1 + t * τ + t ^ 2 / 2 * (τ ^ 2 - q) + t ^ 3 * r t) * (d * Er t)) =O[𝓝 0] fun t : ℝ => t ^ 3 := by
    have := (bdd (F := fun t => 1 + t * τ + t ^ 2 / 2 * (τ ^ 2 - q) + t ^ 3 * r t) (by fun_prop)).mul (b2.const_mul_left (d : ℝ))
    simpa using this
  exact (b3.add b4).trans_isLittleO b1

end EllEnergy

/-! ## 14. Gas law and zeros for ellipsoids -/

section EllTheorem

variable {d : ℕ}

/-- **The basis in which the second derivatives are diagonal**: the first vector is the unit matrix divided by `√d`. -/
lemma exists_ellBasis [NeZero d] : ∃ b : OrthonormalBasis (Fin (d * (d + 1) / 2)) ℝ (SymV d), ∀ v, qf b (ellEig d) v =
    -(((d : ℝ) + 3) / (d + 2)) * ⟪v, oneV d⟫_ℝ ^ 2 + 2 * (d + 1) / (d + 2) * ‖v‖ ^ 2 := by
  classical
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
  have hm : 0 < d * (d + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  set j₀ : Fin (d * (d + 1) / 2) := ⟨0, hm⟩ with hj₀
  have hone : ‖oneV d‖ ^ 2 = d := by
    rw [← real_inner_self_eq_norm_sq, ← sum_symM_mul]
    simp [symM_oneV]
  set N : SymV d := (Real.sqrt d)⁻¹ • oneV d with hN
  have hN1 : ‖N‖ = 1 := by
    have h1 : ‖N‖ ^ 2 = 1 ^ 2 := by
      rw [hN, norm_smul, mul_pow, hone, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hdr.le, one_pow]
      field_simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h1
  have horth : Orthonormal ℝ (({j₀} : Set (Fin (d * (d + 1) / 2))).domRestrict fun _ => N) :=
    ⟨fun i => hN1, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by rw [finrank_symV, Fintype.card_fin])
  have hb0 : b j₀ = N := hb j₀ rfl
  refine ⟨b, fun v => ?_⟩
  have e1 : ⟪b j₀, v⟫_ℝ ^ 2 = ⟪v, oneV d⟫_ℝ ^ 2 / d := by
    rw [hb0, hN, real_inner_smul_left, mul_pow, inv_pow, Real.sq_sqrt hdr.le, real_inner_comm]; field_simp
  have e2 : ‖v‖ ^ 2 = ∑ j, ⟪b j, v⟫_ℝ ^ 2 := (b.sum_sq_inner_right v).symm
  have e3 : qf b (ellEig d) v = 2 * (d + 1) / (d + 2) * ∑ j, ⟪b j, v⟫_ℝ ^ 2 +
      ((1 - d) - 2 * (d + 1) / (d + 2)) * ⟪b j₀, v⟫_ℝ ^ 2 := by
    rw [qf, ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀), ← Finset.sum_erase_add Finset.univ (fun j => ⟪b j, v⟫_ℝ ^ 2)
      (Finset.mem_univ j₀)]
    have e4 : ∑ j ∈ Finset.univ.erase j₀, ellEig d j * ⟪b j, v⟫_ℝ ^ 2 =
        2 * (d + 1) / (d + 2) * ∑ j ∈ Finset.univ.erase j₀, ⟪b j, v⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : (j : ℕ) ≠ 0 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
      rw [ellEig, ite_eq_right this]
    have e5 : ellEig d j₀ = 1 - d := by rw [ellEig, ite_eq_left rfl]
    rw [e4, e5]; ring
  rw [e3, ← e2, e1]
  field_simp
  ring

/-- A smooth function that is one for `|γ| ≤ 1/2` and vanishes for `|γ| ≥ 3/4`. -/
noncomputable def cutV (d : ℕ) : ContDiffBump (0 : SymV d) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- The energy with a cut-off, which is smooth everywhere. -/
noncomputable def eCut (d : ℕ) (γ : SymV d) : ℝ := cutV d γ * eD d γ

lemma contDiff_eCut : ContDiff ℝ ∞ (eCut d) := by
  rw [contDiff_iff_contDiffAt]
  intro γ
  by_cases hγ : γ ∈ ball (0 : SymV d) 1
  · exact (cutV d).contDiff.contDiffAt.mul (contDiffOn_eD.contDiffAt (isOpen_ball.mem_nhds hγ))
  · have h1 : eCut d =ᶠ[𝓝 γ] fun _ => 0 := by
      have h2 : ∀ᶠ δ in 𝓝 γ, 3 / 4 < ‖δ‖ := by
        rw [mem_ball_zero_iff, not_lt] at hγ
        exact continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith)
      filter_upwards [h2] with δ hδ
      rw [eCut, (cutV d).zero_of_le_dist (by rw [dist_zero_right]; exact hδ.le), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h1

lemma eCut_eq [NeZero d] {γ : SymV d} (hγ : ‖γ‖ ≤ 1 / 2) : eCut d γ = eEll d γ := by
  rw [eCut, (cutV d).one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hγ), one_mul, eEll_eq (by linarith)]

/-- **The ellipsoids have a nondegenerate saddle point** at the ball. -/
theorem ell_shape (hd : 2 ≤ d) {a χ : SymV d → ℂ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0 = 1) (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : χ 0 = 1) (hχ0 : ∀ γ, 1 < ‖γ‖ → χ γ = 0) :
    ∃ b : OrthonormalBasis (Fin (d * (d + 1) / 2)) ℝ (SymV d), Shape b (ellEig d) (eCut d) a χ 1 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨b, hb⟩ := exists_ellBasis (d := d)
  refine ⟨b, ⟨zero_le_one, ellEig_ne_zero hd, contDiff_eCut, fun v => ?_, ha, ha0, hχ, hχ1, hχ0⟩⟩
  refine (eD_expand v).congr' ?_ (Eventually.of_forall fun _ => rfl)
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ‖t • v‖ < 1 / 2 := by
    have : Continuous fun t : ℝ => ‖t • v‖ := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [h1] with t ht
  rw [hb, eCut_eq ht.le, eEll_eq (by linarith)]

/-- In the window the cut-off is not visible. -/
lemma fsh_cut [NeZero d] {a χ : SymV d → ℂ} (hχ0 : ∀ γ, 1 < ‖γ‖ → χ γ = 0) (A : ℂ) (β : ℝ) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1 / 2) (w : ℂ) : fsh (eCut d) a χ A β ε w = fsh (eEll d) a χ A β ε w := by
  funext γ
  by_cases hγ : ‖γ‖ ≤ 1 / 2
  · rw [fsh, fsh, eCut_eq hγ]
  · have h2 : χ (ε⁻¹ • γ) = 0 := hχ0 _ (by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0, inv_mul_eq_div, lt_div_iff₀ h0, one_mul]
      linarith [not_le.1 hγ])
    rw [fsh, fsh, h2, mul_zero, mul_zero]

/-- **The activity of the critical balls** in explicit form, `m = d (d+1)/2`:
`Y(w) = A w^β e^(-w) (2π/((1-d) w))^(1/2) (2π (d+2)/(2 (d+1) w))^((m-1)/2)`. -/
lemma Ysh_ell (hd : 2 ≤ d) (A : ℂ) (β : ℝ) (w : ℂ) : Ysh (ellEig d) A β w = A * w ^ (β : ℂ) * Complex.exp (-w) *
    ((2 * Real.pi / ((1 - d) * w)) ^ (1 / 2 : ℂ) *
      ((2 * Real.pi / (((2 * ((d : ℝ) + 1) / (d + 2) : ℝ) : ℂ) * w)) ^ (1 / 2 : ℂ)) ^ (d * (d + 1) / 2 - 1)) := by
  have hm : 0 < d * (d + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  set j₀ : Fin (d * (d + 1) / 2) := ⟨0, hm⟩ with hj₀
  rw [Ysh, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have e1 : ellEig d j₀ = 1 - d := by rw [ellEig, ite_eq_left rfl]
  have e2 : ∏ j ∈ Finset.univ.erase j₀, (2 * Real.pi / ((ellEig d j : ℂ) * w)) ^ (1 / 2 : ℂ) =
      ((2 * Real.pi / (((2 * ((d : ℝ) + 1) / (d + 2) : ℝ) : ℂ) * w)) ^ (1 / 2 : ℂ)) ^ (d * (d + 1) / 2 - 1) := by
    have e3 : ∏ j ∈ Finset.univ.erase j₀, (2 * Real.pi / ((ellEig d j : ℂ) * w)) ^ (1 / 2 : ℂ) =
        ∏ _j ∈ Finset.univ.erase j₀, (2 * Real.pi / (((2 * ((d : ℝ) + 1) / (d + 2) : ℝ) : ℂ) * w)) ^ (1 / 2 : ℂ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have : (j : ℕ) ≠ 0 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
      rw [ellEig, ite_eq_right this]
    rw [e3, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [e2, e1]; push_cast; rfl

/-- **Droplets of fluctuating shape, ellipsoids: the gas law.** Ellipsoids `x + (1 + γ) K` in `d ≥ 2` dimensions, where `K`
is the ball of unit diameter and `γ` a symmetric matrix with the coordinates in an orthonormal basis for `tr γ γ'`, have
the weights `f_w(γ) = A w^β e^(-w e(γ)) a(γ) χ(γ/ε)`, where `e` is the energy of an ellipsoid in units of the one of the
critical ball, `a` and `χ` are smooth with `a(0) = χ(0) = 1`, and `χ(γ) = 0` if `|γ| > 1`. Let `m = d (d+1)/2` and
`m/(2m+1) < ϑ < 1/2`. For every `ρ` below the critical activity and every `c ≥ 1` there are `w₀` and `C`, which depend on
`d`, `a`, `χ`, `ϑ`, `ρ` and `c` only. If `|w| ≥ w₀`, `|Re w| ≤ c ln |w|`, `|Y(w)| ≤ ρ` and
`c⁻¹ |w|^(-ϑ) ≤ ε ≤ c |w|^(-ϑ)`, then the partition function has no zeros for `|z| ≤ 1`, and its logarithm differs from
the one of the balls of unit diameter at the activity `Y(w)` by at most `C |Λ| |w|^(-c₀)` with `c₀ = (1 - 2 ϑ)/2`, in
every bounded region. -/
theorem ellipsoids_gas_law (hd : 2 ≤ d) {a χ : SymV d → ℂ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0 = 1) (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : χ 0 = 1) (hχ0 : ∀ γ, 1 < ‖γ‖ → χ γ = 0) {ϑ : ℝ}
    (h1 : ((d * (d + 1) / 2 : ℕ) : ℝ) / (2 * ((d * (d + 1) / 2 : ℕ) : ℝ) + 1) < ϑ) (h2 : ϑ < 1 / 2)
    {ρ c : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc (EuclideanSpace ℝ (Fin d))) (hc : 1 ≤ c) :
    ∃ C w₀ : ℝ, 0 < C ∧ ∀ (A : ℂ) (β : ℝ) (w : ℂ), w₀ ≤ ‖w‖ → |w.re| ≤ c * Real.log ‖w‖ → ‖Ysh (ellEig d) A β w‖ ≤ ρ →
      ∀ ε : ℝ, c⁻¹ * ‖w‖ ^ (-ϑ) ≤ ε → ε ≤ c * ‖w‖ ^ (-ϑ) → ∀ {Λ : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet Λ →
        Bornology.IsBounded Λ → ∃ ℓ : ℂ → ℂ, IsLog (XiK volume (ellipK d) (fsh (eEll d) a χ A β ε w) Λ) ℓ ∧
          ‖ℓ 1 - HardSpheres.logXi 1 Λ (Ysh (ellEig d) A β w)‖ ≤ C * volume.real Λ * ‖w‖ ^ (-((1 - 2 * ϑ) / 2)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨b, h⟩ := ell_shape hd ha ha0 hχ hχ1 hχ0
  have hϑ0 : 0 < ϑ := lt_of_le_of_lt (by positivity) h1
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨C, w₀, hC, hlaw⟩ := shape_gas_law (ell_shapeGas h (by rw [finrank_symV]; exact h1) h2) h2 hρ hρy hc
  have t1 : Tendsto (fun N : ℝ => c * N ^ (-ϑ)) atTop (𝓝 (c * 0)) := (tendsto_rpow_neg_atTop hϑ0).const_mul c
  rw [mul_zero] at t1
  obtain ⟨w₁, hw₁⟩ := eventually_atTop.1 ((t1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
    (eventually_gt_atTop (0 : ℝ)))
  refine ⟨C, max w₀ w₁, hC, fun A β w hw hre hY ε hε1 hε2 {Λ} hΛ hΛb => ?_⟩
  obtain ⟨g1, g2⟩ := hw₁ ‖w‖ ((le_max_right _ _).trans hw)
  have hε0 : 0 < ε := lt_of_lt_of_le (mul_pos (inv_pos.2 hc0) (Real.rpow_pos_of_pos g2 _)) hε1
  rw [← fsh_cut hχ0 A β hε0 (hε2.trans g1.le) w]
  exact hlaw A β w ((le_max_left _ _).trans hw) hre hY ε hε1 hε2 hΛ hΛb

/-- **Droplets of fluctuating shape, ellipsoids: zeros.** For every `δ ≤ 1/2` there are `κ > 0` and a set `𝓛` of regions
that contains all sufficiently large ones. Both depend on `d` and `δ` only. For all `a`, `χ`, `ϑ`, `β` and `A ≠ 0` as in
the gas law, the equation `Y(w) = -yc` has the solutions `w_k = 2 π i k + (β - m/2) ln (2 π k) + O(1)`, `m = d (d+1)/2`, and
there is `k₁` with the following property. For `k ≥ k₁`, `ε = |w_k|^(-ϑ)` and every `Λ ∈ 𝓛` the function
`w ↦ Ξ_Λ[f_w]` has more than `κ |Λ|` zeros with `|w - w_k| < δ`. -/
theorem ellipsoids_zeros (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ 𝓛 ∈ vanHove (EuclideanSpace ℝ (Fin d)), ∀ {a χ : SymV d → ℂ}, ContDiff ℝ ∞ a → a 0 = 1 →
      ContDiff ℝ ∞ χ → χ 0 = 1 → (∀ γ, 1 < ‖γ‖ → χ γ = 0) →
        ∀ {ϑ : ℝ}, ((d * (d + 1) / 2 : ℕ) : ℝ) / (2 * ((d * (d + 1) / 2 : ℕ) : ℝ) + 1) < ϑ → ϑ < 1 / 2 →
        ∀ (β : ℝ) {A : ℂ}, A ≠ 0 → ∃ (wk : ℕ → ℂ) (C : ℝ) (k₁ : ℕ),
          (∀ k ≥ k₁, ‖wk k - (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I +
            (((β - ((d * (d + 1) / 2 : ℕ) : ℝ) / 2) * Real.log (2 * Real.pi * k) : ℝ) : ℂ))‖ ≤ C ∧
              Ysh (ellEig d) A β (wk k) = -(yc (EuclideanSpace ℝ (Fin d)) : ℂ)) ∧
          ∀ Λ ∈ 𝓛, ∀ k ≥ k₁, ManyZeros (fun w => XiK volume (ellipK d) (fsh (eEll d) a χ A β (‖wk k‖ ^ (-ϑ)) w) Λ 1)
            (ball (wk k) δ) (ball (wk k) δ) (κ * volume.real Λ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨κ, hκ, 𝓛, h𝓛, hz⟩ := shape_zeros_sequence (E := EuclideanSpace ℝ (Fin d)) hδ hδ1
  refine ⟨κ, hκ, 𝓛, h𝓛, fun {a χ} ha ha0 hχ hχ1 hχ0 {ϑ} h1 h2 β {A} hA => ?_⟩
  obtain ⟨b, h⟩ := ell_shape hd ha ha0 hχ hχ1 hχ0
  have hϑ0 : 0 < ϑ := lt_of_le_of_lt (by positivity) h1
  obtain ⟨wk, C, k₁, hwk, hzk⟩ := hz h (ell_shapeGas h (by rw [finrank_symV]; exact h1) h2) hϑ0.le h2 β hA
  simp only [Fintype.card_fin] at hwk
  -- large solutions
  have t1 : Tendsto (fun N : ℝ => N ^ (-ϑ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hϑ0
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 ((t1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
    (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨x₀, _, hx₀⟩ := sequence_size (β - ((d * (d + 1) / 2 : ℕ) : ℝ) / 2) C R₀
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge x₀
  refine ⟨wk, C, max k₁ k₂, fun k hk => hwk k ((le_max_left _ _).trans hk), fun Λ hΛ k hk => ?_⟩
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : (k₂ : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  have hπ := Real.pi_gt_three
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨g1, _⟩ := hx₀ (2 * Real.pi * k) (hk₂.trans (hk2.trans (by nlinarith))) (wk k) (hwk k hk1).1
  obtain ⟨g2, g3⟩ := hR₀ _ g1
  have key := hzk Λ hΛ k hk1
  simp only [fsh_cut hχ0 A β (Real.rpow_pos_of_pos g3 (-ϑ)) g2.le] at key
  exact key

end EllTheorem

/-! ## 15. The surface area of an ellipsoid is its perimeter -/

section Perimeter

open HardSpheres (divergence IsTestField perimeter cutoff)

variable {d : ℕ}

/-! ### Polar coordinates for a radial function times a homogeneous one -/

/-- The integral of `G(|y|) h(y)`, where `h` is homogeneous of degree one, is the integral of `h` over the unit sphere
times a number that does not depend on `h`. -/
lemma integral_radial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] (G : ℝ → ℝ) {h : E → ℝ} (hh : ∀ (c : ℝ) x, 0 < c → h (c • x) = c * h x) :
    ∫ y, G ‖y‖ * h y = (∫ n, h n ∂(sph E)) *
      ∫ s : Ioi (0 : ℝ), G s * s ∂(Measure.volumeIoiPow (finrank ℝ E - 1)) := by
  have h1 := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (homeomorphUnitSphereProd E).measurableEmbedding (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => h p.1 * (G p.2 * p.2))
  have h2 : ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), h p.1 * (G p.2 * p.2) ∂((sph E).prod
      (Measure.volumeIoiPow (finrank ℝ E - 1))) = (∫ n, h n ∂(sph E)) *
        ∫ s : Ioi (0 : ℝ), G s * s ∂(Measure.volumeIoiPow (finrank ℝ E - 1)) :=
    integral_prod_mul (fun n : sphere (0 : E) 1 => h n) (fun s : Ioi (0 : ℝ) => G s * s)
  rw [← h2]
  refine Eq.trans ?_ h1
  have h3 : ∀ x : ({0}ᶜ : Set E), h ((homeomorphUnitSphereProd E x).1 : E) * (G (homeomorphUnitSphereProd E x).2 *
      (homeomorphUnitSphereProd E x).2) = G ‖(x : E)‖ * h x := fun x => by
    have hx : 0 < ‖(x : E)‖ := norm_pos_iff.2 x.2
    have e1 : ((homeomorphUnitSphereProd E x).2 : ℝ) = ‖(x : E)‖ := homeomorphUnitSphereProd_apply_snd_coe E x
    have e2 : ((homeomorphUnitSphereProd E x).1 : E) = ‖(x : E)‖⁻¹ • (x : E) := homeomorphUnitSphereProd_apply_fst_coe E x
    rw [e1, e2, hh _ _ (inv_pos.2 hx)]; field_simp
  simp only [h3]
  rw [integral_subtype_comap (measurableSet_singleton (0 : E)).compl (fun x : E => G ‖x‖ * h x), restrict_compl_singleton]

/-! ### The gradient of the radial cut-off -/

/-- The gradient of the cut-off is radial, points towards the centre and vanishes for `|x| < s`. -/
lemma cutoff_radial {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) : ∃ G : ℝ → ℝ, (∀ t, 0 ≤ G t) ∧
    (∀ t, 0 ≤ t → t < s → G t = 0) ∧
      ∀ x v : EuclideanSpace ℝ (Fin d), fderiv ℝ (cutoff (0 : EuclideanSpace ℝ (Fin d)) s r) x v = -(G ‖x‖ * ⟪x, v⟫_ℝ) := by
  have h0 : 0 < r ^ 2 - s ^ 2 := HardSpheres.sq_sub_pos hs hsr
  refine ⟨fun t => deriv Real.smoothTransition ((r ^ 2 - t ^ 2) / (r ^ 2 - s ^ 2)) * (2 / (r ^ 2 - s ^ 2)),
    fun t => ?_, fun t ht0 ht => ?_, fun x v => ?_⟩
  · exact mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg) (by positivity)
  · have h1 : 1 < (r ^ 2 - t ^ 2) / (r ^ 2 - s ^ 2) := by
      rw [lt_div_iff₀ h0, one_mul]
      have := pow_lt_pow_left₀ ht ht0 two_ne_zero
      linarith
    have h2 : Real.smoothTransition =ᶠ[𝓝 ((r ^ 2 - t ^ 2) / (r ^ 2 - s ^ 2))] fun _ => 1 := by
      filter_upwards [lt_mem_nhds h1] with u hu
      exact Real.smoothTransition.one_of_one_le hu.le
    beta_reduce
    rw [h2.deriv_eq, deriv_const, zero_mul]
  · have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (r ^ 2 - ‖y - 0‖ ^ 2) / (r ^ 2 - s ^ 2))
        (((r ^ 2 - s ^ 2)⁻¹ : ℝ) • (-(2 • innerSL ℝ (x - 0)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
      have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y - 0‖ ^ 2)
          (2 • innerSL ℝ (x - 0) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x := by
        simpa using ((hasFDerivAt_id x).sub_const 0).norm_sq
      simpa [div_eq_mul_inv] using (h2.const_sub (r ^ 2)).mul_const ((r ^ 2 - s ^ 2)⁻¹)
    have h3 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((r ^ 2 - ‖x - 0‖ ^ 2) / (r ^ 2 - s ^ 2)))
        ((r ^ 2 - ‖x - 0‖ ^ 2) / (r ^ 2 - s ^ 2)) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h4 := HasDerivAt.comp_hasFDerivAt_of_eq x h3 h1 rfl
    have h5 : cutoff (0 : EuclideanSpace ℝ (Fin d)) s r =
        Real.smoothTransition ∘ fun y => (r ^ 2 - ‖y - 0‖ ^ 2) / (r ^ 2 - s ^ 2) := rfl
    rw [h5, h4.fderiv]
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, sub_zero]
    ring

/-- **The integral of a divergence over a ball** is the limit of radial means of the flux. -/
lemma tendsto_flux {r : ℝ} (hr : 0 < r) {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hY : IsTestField Y) :
    Tendsto (fun s => -∫ x, fderiv ℝ (cutoff (0 : EuclideanSpace ℝ (Fin d)) s r) x (Y x)) (𝓝[<] r)
      (𝓝 (∫ x in ball 0 r, divergence Y x)) := by
  have h1 : Tendsto (fun s => ∫ x, cutoff (0 : EuclideanSpace ℝ (Fin d)) s r x * divergence Y x) (𝓝[<] r)
      (𝓝 (∫ x in ball 0 r, divergence Y x)) := by
    rw [← integral_indicator measurableSet_ball]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖divergence Y x‖) ?_ ?_
      (HardSpheres.integrable_divergence hY).norm ?_
    · exact Eventually.of_forall fun s =>
        ((HardSpheres.cutoff_contDiff (n := 1)).continuous.mul (HardSpheres.continuous_divergence hY.1)).aestronglyMeasurable
    · refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (HardSpheres.cutoff_nonneg x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (HardSpheres.cutoff_le_one x)
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r
      · rw [indicator_of_mem hx]
        refine tendsto_const_nhds.congr' ?_
        have hx' : max ‖x - 0‖ 0 < r := by
          rw [mem_ball, dist_eq_norm] at hx
          exact max_lt hx hr
        filter_upwards [Ioo_mem_nhdsLT hx'] with s hs
        rw [HardSpheres.cutoff_eq_one ((le_max_right _ _).trans hs.1.le) hs.2 ((le_max_left _ _).trans hs.1.le), one_mul]
      · rw [indicator_of_notMem hx]
        refine tendsto_const_nhds.congr' ?_
        rw [mem_ball, dist_eq_norm, not_lt] at hx
        filter_upwards [Ioo_mem_nhdsLT hr] with s hs
        rw [HardSpheres.cutoff_eq_zero hs.1.le hs.2 hx, zero_mul]
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs
  exact HardSpheres.integral_mul_divergence (HardSpheres.cutoff_contDiff (n := 1))
    (HardSpheres.cutoff_hasCompactSupport hs.1.le hs.2) hY.1

/-! ### Linear changes of variables -/

/-- The divergence is the trace of the derivative. -/
lemma divergence_eq_trace (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    divergence X x = LinearMap.trace ℝ _ (fderiv ℝ X x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ), divergence]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).repr_apply_apply, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rfl

variable {A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}

/-- The field in the coordinates of the ball. -/
noncomputable def pull (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  invL A (X (onePlus A y))

lemma invL_onePlus (h : Function.Surjective (onePlus A)) (y : EuclideanSpace ℝ (Fin d)) : invL A (onePlus A y) = y :=
  invL_apply h rfl

lemma onePlus_invL' (h : Function.Surjective (onePlus A)) (y : EuclideanSpace ℝ (Fin d)) : onePlus A (invL A y) = y :=
  onePlus_invL h y

lemma pull_isTestField (h : Function.Surjective (onePlus A)) {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsTestField X) : IsTestField (pull A X) := by
  have hc : ContDiff ℝ 1 (onePlus A) := (LinearMap.toContinuousLinearMap (onePlus A)).contDiff
  have hh : IsClosedEmbedding (onePlus A) := by
    refine LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 (LinearMap.injective_iff_surjective.2 h))
  refine ⟨(invL A).contDiff.comp (hX.1.comp hc), ?_⟩
  exact (hX.2.comp_isClosedEmbedding hh).comp_left (map_zero _)

lemma divergence_pull (h : Function.Surjective (onePlus A)) {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : ContDiff ℝ 1 X) (y : EuclideanSpace ℝ (Fin d)) : divergence (pull A X) y = divergence X (onePlus A y) := by
  set B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := LinearMap.toContinuousLinearMap (onePlus A) with hB
  have h1 : HasFDerivAt (pull A X) ((invL A).comp ((fderiv ℝ X (B y)).comp B)) y :=
    (invL A).hasFDerivAt.comp y (((hX.differentiable one_ne_zero (B y)).hasFDerivAt).comp y B.hasFDerivAt)
  rw [divergence_eq_trace, divergence_eq_trace, h1.fderiv]
  have h2 : (((invL A).comp ((fderiv ℝ X (B y)).comp B) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (invL A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) *
          ((fderiv ℝ X (B y) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) * onePlus A) := rfl
  have h3 : onePlus A * (invL A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 1 :=
    LinearMap.ext fun x => onePlus_invL' h x
  rw [h2, LinearMap.trace_mul_comm, mul_assoc, h3, mul_one]; rfl

/-- **The flux through an ellipsoid** in the coordinates of the ball. -/
lemma integral_divergence_image (h : Function.Surjective (onePlus A)) {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsTestField X) (r : ℝ) : ∫ x in onePlus A '' ball 0 r, divergence X x =
      |LinearMap.det (onePlus A)| * ∫ y in ball 0 r, divergence (pull A X) y := by
  set B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := LinearMap.toContinuousLinearMap (onePlus A) with hB
  have hinj : Function.Injective (onePlus A) := LinearMap.injective_iff_surjective.2 h
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume (s := ball (0 : EuclideanSpace ℝ (Fin d)) r) (f := onePlus A)
    (f' := fun _ => B) measurableSet_ball (fun x _ => B.hasFDerivAt.hasFDerivWithinAt) hinj.injOn (divergence X)
  have h2 : B.det = LinearMap.det (onePlus A) := rfl
  rw [h1, h2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show |LinearMap.det (onePlus A)| • divergence X (onePlus A y) = |LinearMap.det (onePlus A)| * divergence (pull A X) y
  rw [smul_eq_mul, divergence_pull h hX.1]

/-! ### The calibrating field -/

/-- The inverse of a symmetric matrix is symmetric. -/
lemma invL_symm (h : Function.Surjective (onePlus A)) (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪invL A x, y⟫_ℝ = ⟪x, invL A y⟫_ℝ := by
  have h1 : ∀ u v, ⟪onePlus A u, v⟫_ℝ = ⟪u, onePlus A v⟫_ℝ := fun u v => by
    rw [onePlus_apply, onePlus_apply, inner_add_left, inner_add_right, hs]
  conv_lhs => rw [← onePlus_invL' h y, ← h1, onePlus_invL' h]

/-- The cut-off of the calibrating field: one for `r/2 ≤ |y| ≤ r`, zero for `|y| ≤ r/4` and for `|y| ≥ 2 r`. -/
noncomputable def cutC (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cutoff (0 : EuclideanSpace ℝ (Fin d)) r (2 * r) y * (1 - cutoff (0 : EuclideanSpace ℝ (Fin d)) (r / 4) (r / 2) y)

lemma cutC_mem {r : ℝ} (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ cutC r y ∧ cutC r y ≤ 1 := by
  have h1 := HardSpheres.cutoff_nonneg (c := (0 : EuclideanSpace ℝ (Fin d))) (s := r) (r := 2 * r) y
  have h2 := HardSpheres.cutoff_le_one (c := (0 : EuclideanSpace ℝ (Fin d))) (s := r) (r := 2 * r) y
  have h3 := HardSpheres.cutoff_nonneg (c := (0 : EuclideanSpace ℝ (Fin d))) (s := r / 4) (r := r / 2) y
  have h4 := HardSpheres.cutoff_le_one (c := (0 : EuclideanSpace ℝ (Fin d))) (s := r / 4) (r := r / 2) y
  exact ⟨mul_nonneg h1 (by linarith), mul_le_one_aux h2 (by linarith) (by linarith)⟩

lemma cutC_one {r : ℝ} (hr : 0 < r) {y : EuclideanSpace ℝ (Fin d)} (h1 : r / 2 ≤ ‖y‖) (h2 : ‖y‖ ≤ r) : cutC r y = 1 := by
  rw [cutC, HardSpheres.cutoff_eq_one hr.le (by linarith) (by rwa [sub_zero]),
    HardSpheres.cutoff_eq_zero (by positivity) (by linarith) (by rwa [sub_zero]), sub_zero, one_mul]

lemma cutC_near {r : ℝ} (hr : 0 < r) {y : EuclideanSpace ℝ (Fin d)} (h1 : ‖y‖ ≤ r / 4) : cutC r y = 0 := by
  rw [cutC, HardSpheres.cutoff_eq_one (s := r / 4) (by positivity) (by linarith) (by rwa [sub_zero]), sub_self, mul_zero]

/-- The field whose flux through the ellipsoid is the largest one. -/
noncomputable def calib (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := cutC r (invL A x) • (‖invL A (invL A x)‖⁻¹ • invL A (invL A x))

lemma calib_norm (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ‖calib A r x‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := cutC_mem (r := r) (invL A x)
  rw [calib, norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs, abs_of_nonneg h1]
  refine mul_le_one_aux h2 (by positivity) ?_
  rcases eq_or_ne ‖invL A (invL A x)‖ 0 with h | h
  · rw [h, mul_zero]; exact zero_le_one
  · rw [inv_mul_cancel₀ h]

lemma calib_isTestField (h : Function.Surjective (onePlus A)) {r : ℝ} (hr : 0 < r) : IsTestField (calib A r) := by
  have hinv0 : ∀ {x}, invL A x = 0 → x = 0 := fun {x} hx => by
    rw [← onePlus_invL' h x, hx, map_zero]
  have hcut : ContDiff ℝ 1 (cutC (d := d) r) :=
    (HardSpheres.cutoff_contDiff (n := 1)).mul (contDiff_const.sub (HardSpheres.cutoff_contDiff (n := 1)))
  have hh : IsClosedEmbedding (invL A) := by
    refine LinearMap.isClosedEmbedding_of_injective (f := ((invL A) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
      (LinearMap.ker_eq_bot'.2 fun x hx => hinv0 hx)
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    have h0 : ContDiff ℝ 1 fun x => invL A (invL A x) := (invL A).contDiff.comp (invL A).contDiff
    by_cases hx : x = 0
    · have h1 : calib A r =ᶠ[𝓝 x] fun _ => 0 := by
        have h2 : ∀ᶠ z in 𝓝 x, ‖invL A z‖ < r / 4 :=
          (invL A).continuous.norm.continuousAt.eventually_lt continuousAt_const (by rw [hx, map_zero, norm_zero]; positivity)
        filter_upwards [h2] with z hz
        rw [calib, cutC_near hr hz.le, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h1
    · have h1 : invL A (invL A x) ≠ 0 := fun h2 => hx (hinv0 (hinv0 h2))
      have h2 : ContDiffAt ℝ 1 (fun x => ‖invL A (invL A x)‖⁻¹) x := (h0.contDiffAt.norm ℝ h1).inv (norm_ne_zero_iff.2 h1)
      exact (hcut.comp (invL A).contDiff).contDiffAt.smul (h2.smul h0.contDiffAt)
  · have h1 : HasCompactSupport (cutC (d := d) r) :=
      (HardSpheres.cutoff_hasCompactSupport hr.le (by linarith)).mul_right
    exact (h1.comp_isClosedEmbedding hh).smul_right

/-! ### The perimeter -/

/-- The mean flux of the calibrating field. -/
noncomputable def meanF (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (G : ℝ → ℝ) : ℝ := ∫ y, G ‖y‖ * ‖invL A y‖

lemma meanF_eq [NeZero d] (G : ℝ → ℝ) : meanF A G = (∫ n, ‖invL A (n : EuclideanSpace ℝ (Fin d))‖ ∂(sph (EuclideanSpace ℝ (Fin d)))) *
    ∫ s : Ioi (0 : ℝ), G s * s ∂(Measure.volumeIoiPow (finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)) :=
  integral_radial G fun c x hc => by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc]

/-- **The largest flux through an ellipsoid** is the one of the calibrating field. -/
lemma flux_le (h : Function.Surjective (onePlus A)) (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) {r : ℝ} (hr : 0 < r)
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hX : IsTestField X) (hX1 : ∀ x, ‖X x‖ ≤ 1) :
    ∫ y in ball 0 r, divergence (pull A X) y ≤ ∫ y in ball 0 r, divergence (pull A (calib A r)) y := by
  refine le_of_tendsto_of_tendsto (tendsto_flux hr (pull_isTestField h hX))
    (tendsto_flux hr (pull_isTestField h (calib_isTestField h hr))) ?_
  filter_upwards [Ioo_mem_nhdsLT (show r / 2 < r by linarith)] with s hs1
  have hs0 : 0 < s := by linarith [hs1.1]
  obtain ⟨G, hG0, hGs, hG⟩ := cutoff_radial (d := d) hs0.le hs1.2
  have hcs := HardSpheres.cutoff_hasCompactSupport (c := (0 : EuclideanSpace ℝ (Fin d))) hs0.le hs1.2
  have hcd : ContDiff ℝ 1 (cutoff (0 : EuclideanSpace ℝ (Fin d)) s r) := HardSpheres.cutoff_contDiff (n := 1)
  have hint : ∀ {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}, Continuous Y →
      Integrable fun x => -fderiv ℝ (cutoff (0 : EuclideanSpace ℝ (Fin d)) s r) x (Y x) := fun {Y} hY =>
    (((hcd.continuous_fderiv one_ne_zero).clm_apply hY).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hcs fun x hx => by rw [HardSpheres.fderiv_eq_zero_of_notMem hx]; rfl)).neg
  rw [← integral_neg, ← integral_neg]
  refine integral_mono (hint (pull_isTestField h hX).1.continuous)
    (hint (pull_isTestField h (calib_isTestField h hr)).1.continuous) fun y => ?_
  show -fderiv ℝ (cutoff (0 : EuclideanSpace ℝ (Fin d)) s r) y (pull A X y) ≤
    -fderiv ℝ (cutoff (0 : EuclideanSpace ℝ (Fin d)) s r) y (pull A (calib A r) y)
  rw [hG, hG, neg_neg, neg_neg]
  by_cases hy : ‖y‖ < s
  · rw [hGs _ (norm_nonneg _) hy, zero_mul, zero_mul]
  by_cases hyr : r < ‖y‖
  · -- outside the ball the gradient vanishes
    have h1 : G ‖y‖ * ⟪y, y⟫_ℝ = 0 := by
      have h2 := hG y y
      have h3 : y ∉ tsupport (cutoff (0 : EuclideanSpace ℝ (Fin d)) s r) := by
        have h4 : tsupport (cutoff (0 : EuclideanSpace ℝ (Fin d)) s r) ⊆ closedBall 0 r :=
          closure_minimal (fun z hz => by
            rw [mem_closedBall_zero_iff]
            by_contra h5
            exact hz (HardSpheres.cutoff_eq_zero hs0.le hs1.2 (by rw [sub_zero]; exact (not_le.1 h5).le))) isClosed_closedBall
        exact fun h5 => absurd (mem_closedBall_zero_iff.1 (h4 h5)) (not_le.2 hyr)
      rw [HardSpheres.fderiv_eq_zero_of_notMem h3] at h2
      have h5 : (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y = 0 := rfl
      rw [h5] at h2; linarith
    have h2 : G ‖y‖ = 0 := by
      rcases mul_eq_zero.1 h1 with h3 | h3
      · exact h3
      · exact absurd (inner_self_eq_zero.1 h3) (norm_pos_iff.1 (hr.trans hyr))
    rw [h2, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (hG0 _)
    rw [not_lt] at hy hyr
    have h1 : ⟪y, pull A X y⟫_ℝ ≤ ‖invL A y‖ := by
      rw [pull, ← invL_symm h hs]
      refine (real_inner_le_norm _ _).trans ?_
      exact mul_le_of_le_one_right (norm_nonneg _) (hX1 _)
    refine h1.trans (le_of_eq ?_)
    rw [pull, calib, invL_onePlus h, cutC_one hr (by linarith [hs1.1]) hyr, one_smul, ← invL_symm h hs, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖invL A y‖ 0 with h2 | h2
    · rw [h2]; simp
    · field_simp

/-- **The perimeter of an ellipsoid** is the flux of the calibrating field. -/
lemma perimeter_image (h : Function.Surjective (onePlus A)) (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) {r : ℝ} (hr : 0 < r) :
    perimeter (onePlus A '' ball 0 r) = ENNReal.ofReal (|LinearMap.det (onePlus A)| *
      ∫ y in ball 0 r, divergence (pull A (calib A r)) y) := by
  refine le_antisymm (iSup₂_le fun X hX => ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [integral_divergence_image h hX.1]
    exact mul_le_mul_of_nonneg_left (flux_le h hs hr hX.1 hX.2) (abs_nonneg _)
  · rw [← integral_divergence_image h (calib_isTestField h hr)]
    exact HardSpheres.le_perimeter _ (calib_isTestField h hr) (calib_norm r)

/-- The flux of the calibrating field in terms of the integral over the sphere, up to a factor that is the same for all
ellipsoids. -/
lemma calib_flux [NeZero d] (h : Function.Surjective (onePlus A)) (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) r, divergence (pull A (calib A r)) y) * ωS (EuclideanSpace ℝ (Fin d)) =
      (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) r, divergence (pull (d := d) 0 (calib 0 r)) y) *
        ∫ n, ‖invL A (n : EuclideanSpace ℝ (Fin d))‖ ∂(sph (EuclideanSpace ℝ (Fin d))) := by
  have h0 : Function.Surjective (onePlus (0 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) := fun x => ⟨x, by
    rw [onePlus_apply]; simp⟩
  have hs0 : ∀ x y, ⟪(0 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) x, y⟫_ℝ =
      ⟪x, (0 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) y⟫_ℝ := fun x y => by simp
  have t1 := (tendsto_flux hr (pull_isTestField h (calib_isTestField h hr))).mul_const (ωS (EuclideanSpace ℝ (Fin d)))
  have t2 := (tendsto_flux hr (pull_isTestField h0 (calib_isTestField h0 hr))).mul_const
    (∫ n, ‖invL A (n : EuclideanSpace ℝ (Fin d))‖ ∂(sph (EuclideanSpace ℝ (Fin d))))
  refine tendsto_nhds_unique (t1.congr' ?_) t2
  filter_upwards [Ioo_mem_nhdsLT (show r / 2 < r by linarith)] with s hs1
  have hs2 : 0 < s := by linarith [hs1.1]
  obtain ⟨G, hG0, hGs, hG⟩ := cutoff_radial (d := d) hs2.le hs1.2
  -- the flux is a radial mean
  have key : ∀ {A' : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}, Function.Surjective (onePlus A') →
      (∀ x y, ⟪A' x, y⟫_ℝ = ⟪x, A' y⟫_ℝ) →
        -∫ x, fderiv ℝ (cutoff (0 : EuclideanSpace ℝ (Fin d)) s r) x (pull A' (calib A' r) x) = meanF A' G := by
    intro A' h' hs'
    rw [← integral_neg, meanF]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show -fderiv ℝ (cutoff (0 : EuclideanSpace ℝ (Fin d)) s r) y (pull A' (calib A' r) y) = G ‖y‖ * ‖invL A' y‖
    rw [hG, neg_neg]
    by_cases hy : ‖y‖ < s
    · rw [hGs _ (norm_nonneg _) hy, zero_mul, zero_mul]
    by_cases hyr : r < ‖y‖
    · have h1 : G ‖y‖ * ⟪y, y⟫_ℝ = 0 := by
        have h2 := hG y y
        have h3 : y ∉ tsupport (cutoff (0 : EuclideanSpace ℝ (Fin d)) s r) := by
          have h4 : tsupport (cutoff (0 : EuclideanSpace ℝ (Fin d)) s r) ⊆ closedBall 0 r :=
            closure_minimal (fun z hz => by
              rw [mem_closedBall_zero_iff]
              by_contra h5
              exact hz (HardSpheres.cutoff_eq_zero hs2.le hs1.2 (by rw [sub_zero]; exact (not_le.1 h5).le))) isClosed_closedBall
          exact fun h5 => absurd (mem_closedBall_zero_iff.1 (h4 h5)) (not_le.2 hyr)
        rw [HardSpheres.fderiv_eq_zero_of_notMem h3] at h2
        have h5 : (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y = 0 := rfl
        rw [h5] at h2; linarith
      have h2 : G ‖y‖ = 0 := by
        rcases mul_eq_zero.1 h1 with h3 | h3
        · exact h3
        · exact absurd (inner_self_eq_zero.1 h3) (norm_pos_iff.1 (hr.trans hyr))
      rw [h2, zero_mul, zero_mul]
    · rw [not_lt] at hy hyr
      congr 1
      rw [pull, calib, invL_onePlus h', cutC_one hr (by linarith [hs1.1]) hyr, one_smul, ← invL_symm h' hs', real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      rcases eq_or_ne ‖invL A' y‖ 0 with h2 | h2
      · rw [h2]; simp
      · field_simp
  rw [key h hs, key h0 hs0, meanF_eq, meanF_eq]
  have h3 : ∫ n, ‖invL (0 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (n : EuclideanSpace ℝ (Fin d))‖
      ∂(sph (EuclideanSpace ℝ (Fin d))) = ωS (EuclideanSpace ℝ (Fin d)) := by
    have h4 : ∀ n : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖invL (0 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (n : EuclideanSpace ℝ (Fin d))‖ = 1 := fun n => by
      rw [invL_apply h0 (y := (n : EuclideanSpace ℝ (Fin d))) (by simp)]; exact norm_sph n
    simp only [h4]
    rw [integral_const, smul_eq_mul, mul_one]; rfl
  rw [h3]; ring

/-- **The surface area of an ellipsoid by Nanson's formula is its perimeter** in the sense of De Giorgi. -/
theorem perimeter_ellipK (hd : 2 ≤ d) {γ : SymV d} (hγ : ‖γ‖ < 1) : perimeter (ellipK d γ) = ENNReal.ofReal (surfE d γ) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hω := ωS_pos (E := EuclideanSpace ℝ (Fin d))
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have h := onePlus_symT_surjective hγ
  have hs := symT_symm γ
  have h0 : Function.Surjective (onePlus (0 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) := fun x => ⟨x, by
    rw [onePlus_apply]; simp⟩
  have hs0 : ∀ x y, ⟪(0 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) x, y⟫_ℝ =
      ⟪x, (0 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) y⟫_ℝ := fun x y => by simp
  -- the closed and the open ellipsoid differ by a null set
  have h1 : perimeter (ellipK d γ) = perimeter (onePlus (symT d γ) '' ball 0 (1 / 2)) := by
    refine HardSpheres.perimeter_congr ?_
    have h2 : (onePlus (symT d γ) '' sphere (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) =ᵐ[volume] (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [ae_eq_empty, Measure.addHaar_image_linearMap, Measure.addHaar_sphere, mul_zero]
    rw [ellipK, ellK, ← ball_union_sphere, image_union]
    exact union_ae_eq_left_of_ae_eq_empty h2
  -- the flux for the ball
  have h2 : perimeter (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) =
      ENNReal.ofReal (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), divergence (pull (d := d) 0 (calib 0 (1 / 2))) y) := by
    have h3 := perimeter_image h0 hs0 hr
    have h4 : onePlus (0 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = LinearMap.id := by rw [onePlus, add_zero]
    rw [h4, LinearMap.det_id, abs_one, one_mul] at h3
    simpa using h3
  have h3 : perimeter (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) =
      ENNReal.ofReal (d / (1 / 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) := by
    have h4 := HardSpheres.perimeter_balls hd (k := 1) (c := fun _ => (0 : EuclideanSpace ℝ (Fin d))) hr
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
    have e1 : (⋃ _i : Fin 1, ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) = ball 0 (1 / 2) := iUnion_const _
    rw [e1] at h4; exact h4
  have h4 : (d : ℝ) / (1 / 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) =
      (1 / 2) ^ (d - 1) * ωS (EuclideanSpace ℝ (Fin d)) := by
    have h5 : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) =
        (1 / 2) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ hr, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr.le _), finrank_euclideanSpace_fin, measureReal_def]
    have h6 : ωS (EuclideanSpace ℝ (Fin d)) = d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [ωS, sph, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [h5, h6, Nat.add_sub_cancel, pow_succ]; ring
  have h5 : 0 ≤ (1 / 2 : ℝ) ^ (d - 1) * ωS (EuclideanSpace ℝ (Fin d)) := by positivity
  have h6 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), divergence (pull (d := d) 0 (calib 0 (1 / 2))) y = (1 / 2) ^ (d - 1) * ωS (EuclideanSpace ℝ (Fin d)) := by
    have h7 : 0 < (1 / 2 : ℝ) ^ (d - 1) * ωS (EuclideanSpace ℝ (Fin d)) := by positivity
    have h8 := h2.symm.trans h3
    rw [h4] at h8
    have h9 : 0 < ENNReal.ofReal (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), divergence (pull (d := d) 0 (calib 0 (1 / 2))) y) := by
      rw [h8]; exact ENNReal.ofReal_pos.2 h7
    exact (ENNReal.ofReal_eq_ofReal_iff (ENNReal.ofReal_pos.1 h9).le h7.le).1 h8
  have h7 := calib_flux h hs hr
  rw [h6] at h7
  have h8 : ∫ y in ball 0 (1 / 2), divergence (pull (symT d γ) (calib (symT d γ) (1 / 2))) y = (1 / 2) ^ (d - 1) * lenI d γ := by
    have h9 : (∫ y in ball 0 (1 / 2), divergence (pull (symT d γ) (calib (symT d γ) (1 / 2))) y) * ωS (EuclideanSpace ℝ (Fin d)) =
        (1 / 2) ^ (d - 1) * lenI d γ * ωS (EuclideanSpace ℝ (Fin d)) := by
      rw [h7, lenI]; ring
    exact mul_right_cancel₀ hω.ne' h9
  rw [h1, perimeter_image h hs hr, h8, surfE]
  congr 1; ring

/-- **The energy of an ellipsoid** in terms of the perimeter and the volume. -/
theorem eEll_eq_perimeter (hd : 2 ≤ d) {γ : SymV d} (hγ : ‖γ‖ < 1) : eEll d γ =
    d * ((perimeter (ellipK d γ)).toReal / (perimeter (ellipK d 0)).toReal) -
      ((d : ℝ) - 1) * (volume.real (ellipK d γ) / volume.real (ellipK d 0)) := by
  have h1 : ∀ δ : SymV d, 0 ≤ surfE d δ := fun δ =>
    mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
  rw [perimeter_ellipK hd hγ, perimeter_ellipK hd (by simp), ENNReal.toReal_ofReal (h1 _), ENNReal.toReal_ofReal (h1 _), eEll]

end Perimeter

end

section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal Pointwise

/-! ## 16. The general theorem for bodies given as sets -/

section Printed

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [MeasurableSpace P]

/-- **The reference body** `K`: convex with interior points, it contains the origin, and the norm of the space is the one
with the unit ball `K - K` (up to the boundary of this ball). -/
structure RefBody (K : Set E) : Prop where
  convex : Convex ℝ K
  zero_mem : (0 : E) ∈ K
  interior_nonempty : (interior K).Nonempty
  sub_le : ∀ k ∈ K, ∀ k' ∈ K, ‖k - k'‖ ≤ 1
  ball_le : ∀ v : E, ‖v‖ < 1 → ∃ k ∈ K, ∃ k' ∈ K, k - k' = v

/-- Every vector shorter than one is a difference of two interior points. -/
lemma RefBody.exists_interior {K : Set E} (h : RefBody K) {v : E} (hv : ‖v‖ < 1) :
    ∃ k ∈ interior K, ∃ k' ∈ interior K, k - k' = v := by
  obtain ⟨c, hc⟩ := h.interior_nonempty
  obtain ⟨t, ht1, ht2⟩ := exists_between hv
  have ht0 : 0 < t := (norm_nonneg v).trans_lt ht1
  obtain ⟨k, hk, k', hk', hkk⟩ := h.ball_le (t⁻¹ • v) (by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht0, inv_mul_lt_iff₀ ht0, mul_one]; exact ht1)
  have hmem : ∀ x ∈ K, t • x + (1 - t) • c ∈ interior K := fun x hx =>
    h.convex.combo_self_interior_mem_interior hx hc ht0.le (by linarith) (by ring)
  refine ⟨_, hmem k hk, _, hmem k' hk', ?_⟩
  have h1 : t • k + (1 - t) • c - (t • k' + (1 - t) • c) = t • (k - k') := by rw [smul_sub]; abel
  rw [h1, hkk, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]

/-- Two scaled copies of the body: the difference of two points is at most as long as the larger factor. -/
lemma RefBody.scaled_sub_le {K : Set E} (h : RefBody K) {s s' m : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (hm : s ≤ m) (hm' : s' ≤ m)
    {x x' : E} (hx : x ∈ s • K) (hx' : x' ∈ s' • K) : ‖x - x'‖ ≤ m := by
  obtain ⟨k, hk, rfl⟩ := hx
  obtain ⟨k', hk', rfl⟩ := hx'
  have hm0 : 0 ≤ m := hs.trans hm
  rcases hm0.eq_or_lt with h0 | h0
  · have e1 : s = 0 := le_antisymm (by linarith) hs
    have e2 : s' = 0 := le_antisymm (by linarith) hs'
    simp [e1, e2, ← h0]
  have hmem : ∀ {r : ℝ} {y : E}, 0 ≤ r → r ≤ m → y ∈ K → (r / m) • y ∈ K := fun {r y} hr hrm hy =>
    h.convex.smul_mem_of_zero_mem h.zero_mem hy ⟨div_nonneg hr h0.le, (div_le_one h0).2 hrm⟩
  have h1 : s • k - s' • k' = m • ((s / m) • k - (s' / m) • k') := by
    rw [smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne']
  show ‖s • k - s' • k'‖ ≤ m
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos h0]
  exact mul_le_of_le_one_right h0.le (h.sub_le _ (hmem hs hm hk) _ (hmem hs' hm' hk'))

/-- Two copies of the body, scaled by `s`, whose distance is at least `s` have an intersection of volume zero. -/
lemma RefBody.no_overlap {K : Set E} (h : RefBody K) {s : ℝ} (hs : 0 < s) {x x' : E} (hx : s ≤ ‖x - x'‖) :
    volume ((x +ᵥ s • K) ∩ (x' +ᵥ s • K)) = 0 := by
  have hc : Convex ℝ ((x +ᵥ s • K) ∩ (x' +ᵥ s • K)) := ((h.convex.smul s).vadd x).inter ((h.convex.smul s).vadd x')
  by_contra hne
  -- a convex set of positive volume has an interior point
  have h1 : (interior ((x +ᵥ s • K) ∩ (x' +ᵥ s • K))).Nonempty := by
    by_contra h2
    rw [not_nonempty_iff_eq_empty] at h2
    have h3 : (x +ᵥ s • K) ∩ (x' +ᵥ s • K) ⊆ frontier ((x +ᵥ s • K) ∩ (x' +ᵥ s • K)) := fun y hy =>
      ⟨subset_closure hy, by rw [h2]; exact notMem_empty y⟩
    exact hne (measure_mono_null h3 (hc.addHaar_frontier volume))
  obtain ⟨p, hp⟩ := h1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  -- the point moved in the direction of `x' - x`
  set v := x' - x with hv
  have hv0 : 0 < ‖v‖ := by rw [hv, norm_sub_rev]; exact hs.trans_le hx
  set t := r / (2 * ‖v‖) with ht
  have ht0 : 0 < t := by positivity
  have hmem : ∀ c : ℝ, |c| ≤ t → p + c • v ∈ (x +ᵥ s • K) ∩ (x' +ᵥ s • K) := fun c hc' => by
    refine interior_subset (hball ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖v‖ ≤ t * ‖v‖ := mul_le_mul_of_nonneg_right hc' (norm_nonneg _)
      _ = r / 2 := by rw [ht]; field_simp
      _ < r := by linarith
  obtain ⟨⟨a, ⟨k, hk, rfl⟩, h4⟩, _⟩ := hmem t (abs_of_pos ht0).le
  obtain ⟨_, ⟨b, ⟨k', hk', rfl⟩, h5⟩⟩ := hmem (-t) (by rw [abs_neg]; exact (abs_of_pos ht0).le)
  have h4' : x + s • k = p + t • v := h4
  have h5' : x' + s • k' = p + (-t) • v := h5
  have h6 : s • (k - k') = (1 + 2 * t) • v := by
    have e1 : s • k = p + t • v - x := by rw [← h4']; abel
    have e2 : s • k' = p + (-t) • v - x' := by rw [← h5']; abel
    rw [smul_sub, e1, e2, hv]; module
  have h7 : ‖s • (k - k')‖ ≤ s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]; exact mul_le_of_le_one_right hs.le (h.sub_le k hk k' hk')
  rw [h6, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h7
  have h8 : s ≤ ‖v‖ := by rw [hv, norm_sub_rev]; exact hx
  nlinarith

/-- The ball of unit diameter is a reference body. -/
lemma refBody_ball : RefBody (closedBall (0 : E) (1 / 2)) where
  convex := convex_closedBall _ _
  zero_mem := mem_closedBall_self (by norm_num)
  interior_nonempty := ⟨0, ball_subset_interior_closedBall (mem_ball_self (by norm_num))⟩
  sub_le := fun k hk k' hk' => by
    rw [mem_closedBall_zero_iff] at hk hk'
    exact (norm_sub_le _ _).trans (by linarith)
  ball_le := fun v hv => by
    refine ⟨(1 / 2 : ℝ) • v, ?_, -((1 / 2 : ℝ) • v), ?_, by module⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    · rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith

/-- The cube `[0, 1)^d` is a reference body for the maximum norm. -/
lemma refBody_cube (ι : Type) [Fintype ι] : RefBody (Set.univ.pi fun _ : ι => Ico (0 : ℝ) 1) where
  convex := convex_pi fun _ _ => convex_Ico _ _
  zero_mem := fun _ _ => ⟨le_rfl, zero_lt_one⟩
  interior_nonempty := by
    refine ⟨fun _ => 1 / 2, ?_⟩
    rw [interior_pi_set Set.finite_univ]
    intro _ _
    show (1 / 2 : ℝ) ∈ interior (Ico (0 : ℝ) 1)
    rw [interior_Ico]; constructor <;> norm_num
  sub_le := fun k hk k' hk' => by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    have h1 := hk j (mem_univ j)
    have h2 := hk' j (mem_univ j)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  ball_le := fun v hv => by
    have h1 : ∀ j, |v j| < 1 := fun j => (norm_le_pi_norm v j).trans_lt hv
    refine ⟨fun j => max (v j) 0, fun j _ => ⟨le_max_right _ _, max_lt (abs_lt.1 (h1 j)).2 one_pos⟩,
      fun j => max (-v j) 0, fun j _ => ⟨le_max_right _ _, max_lt (by linarith [(abs_lt.1 (h1 j)).1]) one_pos⟩, ?_⟩
    funext j
    show max (v j) 0 - max (-v j) 0 = v j
    rcases le_total 0 (v j) with h2 | h2
    · rw [max_eq_left h2, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h2, max_eq_left (by linarith)]; ring

open Classical in
/-- `1` if the bodies `x + K(γ)` and `x' + K(γ')` overlap, that is if their intersection has a positive volume, and `0` if
not. -/
noncomputable def ovK (KK : P → Set E) (x : E) (γ : P) (x' : E) (γ' : P) : ℂ :=
  if 0 < volume ((x +ᵥ KK γ) ∩ (x' +ᵥ KK γ')) then 1 else 0

/-- **The assumptions (C1) to (C4)** on the bodies `x + K(γ)` with the weights `f(γ) ν(dγ)`. The main labels are `Γ₁`, their
total activity is `Y = ∫_{Γ₁} f`, and `T` is the set of test functions, of which only the values on `Γ₁` matter. -/
structure GeneralLaw (K : Set E) (KK : P → Set E) (ν : Measure P) (f : P → ℂ) (Γ₁ : Set P) (T : Set (P → ℂ)) (l : P → ℝ)
    (Y : ℂ) (ε κ₀ G : ℝ) : Prop where
  /-- The weights have a finite total variation. -/
  weights : Act ν f
  /-- The set of all `(γ, y)` with `y ∈ K(γ)` is measurable. -/
  bodies : MeasurableSet {q : P × E | q.2 ∈ KK q.1}
  main : MeasurableSet Γ₁
  total : Y = ∫ γ in Γ₁, f γ ∂ν
  eps_pos : 0 < ε
  eps_le : ε ≤ 1 / 10
  /-- (C1) `(1 - ε) K ⊂ K(γ) ⊂ (1 + ε) K` for the main labels. -/
  C1 : ∀ γ ∈ Γ₁, (1 - ε) • K ⊆ KK γ ∧ KK γ ⊆ (1 + ε) • K
  /-- (C2) The test functions are bounded by one, contain the constant `1` and are closed under multiplication, and the
  weights cancel against each of them as they do in their total. -/
  C2_kappa : 1 ≤ κ₀
  C2_meas : ∀ φ ∈ T, Measurable φ
  C2_norm : ∀ φ ∈ T, ∀ γ, ‖φ γ‖ ≤ 1
  C2_one : (fun _ => 1) ∈ T
  C2_mul : ∀ φ ∈ T, ∀ φ' ∈ T, (fun γ => φ γ * φ' γ) ∈ T
  C2 : ∀ φ ∈ T, ‖∫ γ in Γ₁, φ γ * f γ ∂ν‖ ≤ κ₀ * ‖Y‖
  /-- (C3) The overlap of near bodies is a finite sum of products of test functions of the total weight `G`, up to a
  remainder that is small in the mean. -/
  C3_G : 1 ≤ G
  C3 : ∀ x x' : E, 1 - ε ≤ ‖x - x'‖ → ‖x - x'‖ < 1 + ε → ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (φ φ' : ι → P → ℂ) (om : ℝ),
    (∀ i, φ i ∈ T) ∧ (∀ i, φ' i ∈ T) ∧ ∑ i, ‖c i‖ ≤ G ∧ om ≤ 1 ∧ (∫ γ in Γ₁, ‖f γ‖ ∂ν) * om ≤ ‖Y‖ ∧
      (∀ γ ∈ Γ₁, ∫ γ' in Γ₁, ‖ovK KK x γ x' γ' - ∑ i, c i * φ i γ * φ' i γ'‖ * ‖f γ'‖ ∂ν ≤ om * ‖Y‖) ∧
      ∀ γ' ∈ Γ₁, ∫ γ in Γ₁, ‖ovK KK x γ x' γ' - ∑ i, c i * φ i γ * φ' i γ'‖ * ‖f γ‖ ∂ν ≤ om * ‖Y‖
  /-- (C4) The other bodies have a size `l(γ')`, and overlap with one of them, and its absence, are test functions. -/
  C4_meas : Measurable l
  C4_size : ∀ γ' ∉ Γ₁, 0 ≤ l γ' ∧ KK γ' ⊆ l γ' • K
  C4 : ∀ (x x' : E), ∀ γ' ∉ Γ₁, (∃ φ ∈ T, ∀ γ ∈ Γ₁, φ γ = ovK KK x γ x' γ') ∧ ∃ φ ∈ T, ∀ γ ∈ Γ₁, φ γ = 1 - ovK KK x γ x' γ'

open Classical in
/-- The model that belongs to the bodies. -/
noncomputable def setM (KK : P → Set E) (f : P → ℂ) (Γ₁ : Set P) (T : Set (P → ℂ)) (l : P → ℝ) : Model E P where
  o := fun X X' => 0 < volume ((X.1 +ᵥ KK X.2) ∩ (X'.1 +ᵥ KK X'.2))
  rad := fun γ => if γ ∈ Γ₁ then 1 else l γ + 1 / 10
  main := Γ₁
  f₁ := Γ₁.indicator f
  f₂ := Γ₁ᶜ.indicator f
  test := {φ | Measurable φ ∧ (∀ γ, ‖φ γ‖ ≤ 1) ∧ ∃ φ₀ ∈ T, ∀ γ ∈ Γ₁, φ γ = φ₀ γ}

lemma ov_setM (KK : P → Set E) (f : P → ℂ) (Γ₁ : Set P) (T : Set (P → ℂ)) (l : P → ℝ) (x : E) (γ : P) (x' : E) (γ' : P) :
    ((ov (setM KK f Γ₁ T l).o (x, γ) (x', γ') : ℝ) : ℂ) = ovK KK x γ x' γ' := by
  classical
  by_cases h : 0 < volume ((x +ᵥ KK γ) ∩ (x' +ᵥ KK γ'))
  · rw [ov_of (show (setM KK f Γ₁ T l).o (x, γ) (x', γ') from h), ovK, ite_eq_left h]; simp
  · rw [ov_of_not (show ¬ (setM KK f Γ₁ T l).o (x, γ) (x', γ') from h), ovK, ite_eq_right h]; simp

variable {K : Set E} {KK : P → Set E} {ν : Measure P} [SigmaFinite ν] {f : P → ℂ} {Γ₁ : Set P} {T : Set (P → ℂ)} {l : P → ℝ}
  {Y : ℂ} {ε κ₀ G : ℝ}

/-- **The printed assumptions imply the ones of the general theorem.** -/
theorem GeneralLaw.hyp (hK : RefBody K) (h : GeneralLaw K KK ν f Γ₁ T l Y ε κ₀ G) :
    (setM KK f Γ₁ T l).Hyp ν ‖Y‖ κ₀ ε G := by
  classical
  have h0 := h.eps_pos.le
  have h1 := h.eps_le
  -- a common point of two bodies
  have common : ∀ {x x' : E} {γ γ' : P}, (setM KK f Γ₁ T l).o (x, γ) (x', γ') →
      ∃ k ∈ KK γ, ∃ k' ∈ KK γ', x - x' = k' - k := fun {x x' γ γ'} ho => by
    obtain ⟨p, ⟨k, hk, rfl⟩, ⟨k', hk', h2⟩⟩ := nonempty_of_measure_ne_zero (show
      volume ((x +ᵥ KK γ) ∩ (x' +ᵥ KK γ')) ≠ 0 from (show 0 < volume ((x +ᵥ KK γ) ∩ (x' +ᵥ KK γ')) from ho).ne')
    refine ⟨k, hk, k', hk', ?_⟩
    have h3 : x' + k' = x + k := h2
    calc x - x' = (x + k) - k - x' := by abel
      _ = (x' + k') - k - x' := by rw [← h3]
      _ = _ := by abel
  have hsize : ∀ γ, ∃ s : ℝ, 0 ≤ s ∧ KK γ ⊆ s • K ∧ (γ ∈ Γ₁ → s = 1 + ε) ∧ (γ ∉ Γ₁ → s = l γ) := fun γ => by
    by_cases hγ : γ ∈ Γ₁
    · exact ⟨1 + ε, by linarith, (h.C1 γ hγ).2, fun _ => rfl, fun h2 => absurd hγ h2⟩
    · exact ⟨l γ, (h.C4_size γ hγ).1, (h.C4_size γ hγ).2, fun h2 => absurd h2 hγ, fun _ => rfl⟩
  have hf₁ : Act ν (Γ₁.indicator f) := ⟨h.weights.meas.indicator h.main, h.weights.int.indicator h.main⟩
  have hint : ∀ φ : P → ℂ, ∫ p, φ p * Γ₁.indicator f p ∂ν = ∫ p in Γ₁, φ p * f p ∂ν := fun φ => by
    rw [← integral_indicator h.main]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ Γ₁
    · simp only [indicator_of_mem hp]
    · simp only [indicator_of_notMem hp, mul_zero]
  have hintn : ∀ φ : P → ℂ, ∫ p, ‖φ p‖ * ‖Γ₁.indicator f p‖ ∂ν = ∫ p in Γ₁, ‖φ p‖ * ‖f p‖ ∂ν := fun φ => by
    rw [← integral_indicator h.main]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ Γ₁
    · simp only [indicator_of_mem hp]
    · simp only [indicator_of_notMem hp, norm_zero, mul_zero]
  have hoM := measurableSet_bodies h.bodies
  have hovm : ∀ x x' : E, Measurable fun r : P × P => ovK KK x r.1 x' r.2 := fun x x' => by
    have h2 := Complex.measurable_ofReal.comp (measurable_ov (o := (setM KK f Γ₁ T l).o) hoM
      ((measurable_const (a := x)).prodMk measurable_fst) ((measurable_const (a := x')).prodMk (measurable_snd (α := P))))
    have h3 : (fun r : P × P => ovK KK x r.1 x' r.2) =
        fun r => ((ov (setM KK f Γ₁ T l).o (x, r.1) (x', r.2) : ℝ) : ℂ) := funext fun r => (ov_setM KK f Γ₁ T l x r.1 x' r.2).symm
    rw [h3]; exact h2
  have hovn : ∀ x γ x' γ', ‖ovK KK x γ x' γ'‖ ≤ 1 := fun x γ x' γ' => by
    rw [← ov_setM KK f Γ₁ T l]; exact norm_ov_le _ _
  refine {
    ρ0 := norm_nonneg _
    κ1 := h.C2_kappa
    ε0 := h0
    ε1 := h1
    G0 := zero_le_one.trans h.C3_G
    symm := fun X X' ho => by
      show 0 < volume ((X'.1 +ᵥ KK X'.2) ∩ (X.1 +ᵥ KK X.2))
      rw [inter_comm]; exact ho
    meas_o := hoM
    rad_nonneg := fun γ => ?_
    rad_meas := Measurable.ite h.main measurable_const (h.C4_meas.add_const _)
    rad_main := fun γ hγ => by
      show (if γ ∈ Γ₁ then (1 : ℝ) else l γ + 1 / 10) ≤ 1
      rw [ite_eq_left (show γ ∈ Γ₁ from hγ)]
    range := fun x γ x' γ' ho => ?_
    core := fun γ hγ γ' hγ' x x' hd => ?_
    shell := fun γ hγ γ' hγ' x x' ho => ?_
    act₁ := hf₁
    main_meas := h.main
    supp₁ := fun γ hγ => indicator_of_notMem hγ _
    act₂ := ⟨h.weights.meas.indicator h.main.compl, h.weights.int.indicator h.main.compl⟩
    supp₂ := fun γ hγ => indicator_of_notMem (fun h2 : γ ∈ Γ₁ᶜ => h2 hγ) _
    test_meas := fun φ hφ => hφ.1
    test_norm := fun φ hφ => hφ.2.1
    test_one := ⟨measurable_const, fun _ => by simp, _, h.C2_one, fun _ _ => rfl⟩
    test_mul := fun φ hφ φ' hφ' => ?_
    test_ov := fun x X hX => ?_
    test_no := fun x X hX => ?_
    int_le := by
      show ‖∫ p, Γ₁.indicator f p ∂ν‖ ≤ ‖Y‖
      rw [integral_indicator h.main, h.total]
    test_int := fun φ hφ => ?_
    split := fun x x' hn => ?_ }
  · show 0 ≤ if γ ∈ Γ₁ then (1 : ℝ) else l γ + 1 / 10
    by_cases hγ : γ ∈ Γ₁
    · rw [ite_eq_left hγ]; exact zero_le_one
    · rw [ite_eq_right hγ]; linarith [(h.C4_size γ hγ).1]
  · -- the range
    obtain ⟨k, hk, k', hk', h2⟩ := common ho
    obtain ⟨s, hs0, hs, hs1, hs2⟩ := hsize γ
    obtain ⟨s', hs0', hs', hs1', hs2'⟩ := hsize γ'
    have h3 : ‖k' - k‖ ≤ max s s' := hK.scaled_sub_le hs0' hs0 (le_max_right _ _) (le_max_left _ _) (hs' hk') (hs hk)
    rw [dist_eq_norm, h2]
    refine h3.trans ?_
    show max s s' ≤ (if γ ∈ Γ₁ then (1 : ℝ) else l γ + 1 / 10) + if γ' ∈ Γ₁ then (1 : ℝ) else l γ' + 1 / 10
    by_cases hγ : γ ∈ Γ₁
    · by_cases hγ' : γ' ∈ Γ₁
      · rw [ite_eq_left hγ, ite_eq_left hγ', hs1 hγ, hs1' hγ']; exact max_le (by linarith) (by linarith)
      · rw [ite_eq_left hγ, ite_eq_right hγ', hs1 hγ, hs2' hγ']
        have := (h.C4_size γ' hγ').1
        exact max_le (by linarith) (by linarith)
    · by_cases hγ' : γ' ∈ Γ₁
      · rw [ite_eq_right hγ, ite_eq_left hγ', hs2 hγ, hs1' hγ']
        have := (h.C4_size γ hγ).1
        exact max_le (by linarith) (by linarith)
      · rw [ite_eq_right hγ, ite_eq_right hγ', hs2 hγ, hs2' hγ']
        have := (h.C4_size γ hγ).1
        have := (h.C4_size γ' hγ').1
        exact max_le (by linarith) (by linarith)
  · -- overlap at a small distance
    have hp : 0 < 1 - ε := by linarith
    obtain ⟨k, hk, k', hk', h2⟩ := hK.exists_interior (v := (1 - ε)⁻¹ • (x' - x)) (by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp, inv_mul_lt_iff₀ hp, mul_one, ← dist_eq_norm, dist_comm]; exact hd)
    have h3 : x + (1 - ε) • k = x' + (1 - ε) • k' := by
      have h4 : (1 - ε) • (k - k') = x' - x := by rw [h2, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
      rw [smul_sub] at h4
      calc x + (1 - ε) • k = x + ((1 - ε) • k - (1 - ε) • k') + (1 - ε) • k' := by abel
        _ = _ := by rw [h4]; abel
    have hop : ∀ z : E, IsOpen (z +ᵥ (1 - ε) • interior K) := fun z => (isOpen_interior.smul₀ hp.ne').vadd z
    show 0 < volume ((x +ᵥ KK γ) ∩ (x' +ᵥ KK γ'))
    have hsub : ∀ (z : E) {δ : P}, δ ∈ Γ₁ → z +ᵥ (1 - ε) • interior K ⊆ z +ᵥ KK δ := fun z δ hδ =>
      Set.vadd_set_mono ((Set.smul_set_mono interior_subset).trans (h.C1 δ hδ).1)
    refine lt_of_lt_of_le (((hop x).inter (hop x')).measure_pos volume ⟨x + (1 - ε) • k, ⟨_, ⟨k, hk, rfl⟩, rfl⟩,
      ⟨_, ⟨k', hk', rfl⟩, h3.symm⟩⟩) (measure_mono (inter_subset_inter (hsub x hγ) (hsub x' hγ')))
  · obtain ⟨k, hk, k', hk', h2⟩ := common ho
    rw [dist_eq_norm, h2]
    exact hK.scaled_sub_le (by linarith) (by linarith) le_rfl le_rfl ((h.C1 γ' hγ').2 hk') ((h.C1 γ hγ).2 hk)
  · obtain ⟨a1, a2, φ₀, a3, a4⟩ := hφ
    obtain ⟨b1, b2, φ₀', b3, b4⟩ := hφ'
    exact ⟨a1.mul b1, fun γ => by rw [norm_mul]; exact mul_le_one_aux (a2 γ) (norm_nonneg _) (b2 γ), _, h.C2_mul _ a3 _ b3,
      fun γ hγ => by show φ γ * φ' γ = φ₀ γ * φ₀' γ; rw [a4 γ hγ, b4 γ hγ]⟩
  · obtain ⟨φ₀, a1, a2⟩ := (h.C4 x X.1 X.2 hX).1
    refine ⟨?_, fun γ => norm_ov_le _ _, φ₀, a1, fun γ hγ => ?_⟩
    · exact Complex.measurable_ofReal.comp (measurable_ov hoM (measurable_const.prodMk measurable_id) measurable_const)
    · rw [a2 γ hγ]; exact ov_setM KK f Γ₁ T l x γ X.1 X.2
  · obtain ⟨φ₀, a1, a2⟩ := (h.C4 x X.1 X.2 hX).2
    refine ⟨?_, fun γ => ?_, φ₀, a1, fun γ hγ => ?_⟩
    · exact measurable_const.sub (Complex.measurable_ofReal.comp
        (measurable_ov hoM (measurable_const.prodMk measurable_id) measurable_const))
    · have e1 := ov_nonneg (o := (setM KK f Γ₁ T l).o) (x, γ) X
      have e2 := ov_le_one (o := (setM KK f Γ₁ T l).o) (x, γ) X
      have e3 : (1 : ℂ) - ((ov (setM KK f Γ₁ T l).o (x, γ) X : ℝ) : ℂ) = ((1 - ov (setM KK f Γ₁ T l).o (x, γ) X : ℝ) : ℂ) := by
        push_cast; ring
      show ‖(1 : ℂ) - ((ov (setM KK f Γ₁ T l).o (x, γ) X : ℝ) : ℂ)‖ ≤ 1
      rw [e3, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    · rw [a2 γ hγ, ← ov_setM KK f Γ₁ T l x γ X.1 X.2]
  · obtain ⟨a1, a2, φ₀, a3, a4⟩ := hφ
    show ‖∫ p, φ p * Γ₁.indicator f p ∂ν‖ ≤ κ₀ * ‖Y‖
    rw [hint]
    refine le_trans (le_of_eq ?_) (h.C2 φ₀ a3)
    congr 1
    exact setIntegral_congr_fun h.main fun γ hγ => by simp only [a4 γ hγ]
  · -- the overlap of near bodies
    rcases hn.2.eq_or_lt with hn2 | hn2
    · -- at the distance `1 + ε` main bodies do not overlap
      have hov : ∀ γ ∈ Γ₁, ∀ γ' ∈ Γ₁, ovK KK x γ x' γ' = 0 := fun γ hγ γ' hγ' => by
        rw [ovK, ite_eq_right]
        rw [not_lt, nonpos_iff_eq_zero]
        exact measure_mono_null (inter_subset_inter (Set.vadd_set_mono (h.C1 γ hγ).2) (Set.vadd_set_mono (h.C1 γ' hγ').2))
          (hK.no_overlap (by linarith) (by rw [← dist_eq_norm, hn2]))
      have hz : ∀ p ∉ Γ₁, ‖Γ₁.indicator f p‖ = 0 := fun p hp => by rw [indicator_of_notMem hp, norm_zero]
      refine ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
        by simpa using zero_le_one.trans h.C3_G, fun γ hγ => ?_, fun γ' hγ' => ?_, ?_⟩
      · refine le_trans (le_of_eq (integral_eq_zero_of_ae (Eventually.of_forall fun γ' => ?_))) (norm_nonneg _)
        show ‖_ - _‖ * ‖Γ₁.indicator f γ'‖ = 0
        by_cases hγ' : γ' ∈ Γ₁
        · rw [ov_setM, hov γ hγ γ' hγ']; simp
        · rw [hz γ' hγ', mul_zero]
      · refine le_trans (le_of_eq (integral_eq_zero_of_ae (Eventually.of_forall fun γ => ?_))) (norm_nonneg _)
        show ‖_ - _‖ * ‖Γ₁.indicator f γ‖ = 0
        by_cases hγ : γ ∈ Γ₁
        · rw [ov_setM, hov γ hγ γ' hγ']; simp
        · rw [hz γ hγ, mul_zero]
      · refine le_trans (le_of_eq (integral_eq_zero_of_ae (Eventually.of_forall fun q => ?_))) (sq_nonneg _)
        show ‖_ - _‖ * (‖Γ₁.indicator f q.1‖ * ‖Γ₁.indicator f q.2‖) = 0
        by_cases h1' : q.1 ∈ Γ₁
        · by_cases h2' : q.2 ∈ Γ₁
          · rw [ov_setM, hov q.1 h1' q.2 h2']; simp
          · rw [hz q.2 h2', mul_zero, mul_zero]
        · rw [hz q.1 h1', zero_mul, mul_zero]
    obtain ⟨ι, hι, c, φ, φ', om, b1, b2, b3, b4, b5, b6, b7⟩ := h.C3 x x' (by rw [← dist_eq_norm]; exact hn.1)
      (by rw [← dist_eq_norm]; exact hn2)
    have hT : ∀ ψ ∈ T, ψ ∈ (setM KK f Γ₁ T l).test := fun ψ hψ => ⟨h.C2_meas ψ hψ, h.C2_norm ψ hψ, ψ, hψ, fun _ _ => rfl⟩
    have hY : om * ‖Y‖ ≤ ‖Y‖ := mul_le_of_le_one_left (norm_nonneg _) b4
    set r : P × P → ℂ := fun q => ovK KK x q.1 x' q.2 - ∑ i, c i * φ i q.1 * φ' i q.2 with hr
    have hrm : Measurable r := (hovm x x').sub (Finset.measurable_sum _ fun i _ =>
      (((h.C2_meas _ (b1 i)).comp measurable_fst).const_mul (c i)).mul ((h.C2_meas _ (b2 i)).comp measurable_snd))
    have hrn : ∀ q, ‖r q‖ ≤ 1 + G := fun q => by
      refine (norm_sub_le _ _).trans (add_le_add (hovn _ _ _ _) ?_)
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) b3)
      rw [norm_mul, norm_mul]
      calc ‖c i‖ * ‖φ i q.1‖ * ‖φ' i q.2‖ ≤ ‖c i‖ * 1 * 1 := by
            have := h.C2_norm _ (b1 i) q.1
            have := h.C2_norm _ (b2 i) q.2
            gcongr
        _ = ‖c i‖ := by ring
    have hG0 : 0 ≤ 1 + G := by linarith [h.C3_G]
    refine ⟨ι, hι, c, φ, φ', fun i => hT _ (b1 i), fun i => hT _ (b2 i), b3, fun γ hγ => ?_, fun γ' hγ' => ?_, ?_⟩
    · simp only [ov_setM]
      show ∫ p', ‖r (γ, p')‖ * ‖Γ₁.indicator f p'‖ ∂ν ≤ ‖Y‖
      rw [hintn fun p' => r (γ, p')]
      exact (b6 γ hγ).trans hY
    · simp only [ov_setM]
      show ∫ p, ‖r (p, γ')‖ * ‖Γ₁.indicator f p‖ ∂ν ≤ ‖Y‖
      rw [hintn fun p => r (p, γ')]
      exact (b7 γ' hγ').trans hY
    · simp only [ov_setM]
      show ∫ q, ‖r q‖ * (‖Γ₁.indicator f q.1‖ * ‖Γ₁.indicator f q.2‖) ∂(ν.prod ν) ≤ ‖Y‖ ^ 2
      have i1 : Integrable (fun q : P × P => ‖r q‖ * (‖Γ₁.indicator f q.1‖ * ‖Γ₁.indicator f q.2‖)) (ν.prod ν) := by
        refine ((hf₁.int.norm.mul_prod hf₁.int.norm).const_mul (1 + G)).mono' (hrm.norm.mul
          ((hf₁.meas.norm.comp measurable_fst).mul (hf₁.meas.norm.comp measurable_snd))).aestronglyMeasurable
          (Eventually.of_forall fun q => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hrn q) (by positivity)
      rw [integral_prod _ i1]
      have e1 : ∀ p, ∫ p', ‖r (p, p')‖ * (‖Γ₁.indicator f p‖ * ‖Γ₁.indicator f p'‖) ∂ν =
          ‖Γ₁.indicator f p‖ * ∫ p', ‖r (p, p')‖ * ‖Γ₁.indicator f p'‖ ∂ν := fun p => by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun p' => by ring)
      simp only [e1]
      have hnn : ∀ p, 0 ≤ ∫ p', ‖r (p, p')‖ * ‖Γ₁.indicator f p'‖ ∂ν := fun p => integral_nonneg fun p' => by positivity
      refine (integral_mono_of_nonneg (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _) (hnn p))
        (hf₁.int.norm.mul_const (om * ‖Y‖)) (Eventually.of_forall fun p => ?_)).trans ?_
      · show ‖Γ₁.indicator f p‖ * ∫ p', ‖r (p, p')‖ * ‖Γ₁.indicator f p'‖ ∂ν ≤ ‖Γ₁.indicator f p‖ * (om * ‖Y‖)
        by_cases hp : p ∈ Γ₁
        · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [hintn fun p' => r (p, p')]; exact b6 p hp
        · rw [indicator_of_notMem hp, norm_zero, zero_mul, zero_mul]
      · rw [integral_mul_const]
        have e2 : ∫ p, ‖Γ₁.indicator f p‖ ∂ν = ∫ p in Γ₁, ‖f p‖ ∂ν := by
          have := hintn fun _ => 1
          simpa using this
        rw [e2, ← mul_assoc, sq]
        exact mul_le_mul_of_nonneg_right b5 (norm_nonneg _)

/-- The partition function of the bodies is the one of the model. -/
lemma ZZ_setM (KK : P → Set E) (ν : Measure P) (f : P → ℂ) (Γ₁ : Set P) (T : Set (P → ℂ)) (l : P → ℝ) (Λ : Set E) (z : ℂ) :
    ZZ (setM KK f Γ₁ T l) ν Λ z = XiK ν KK f Λ z := by
  have h1 : act₀ (setM KK f Γ₁ T l) Λ z = fun X => z * (ind Λ X.1 * f X.2) := by
    funext X
    have h2 : (setM KK f Γ₁ T l).f₁ X.2 + (setM KK f Γ₁ T l).f₂ X.2 = f X.2 := Set.indicator_self_add_compl_apply Γ₁ f X.2
    rw [act₀, h2]
  rw [ZZ, h1]; rfl

/-- The weight of the bodies that are not main bodies. -/
lemma tail_setM (h : GeneralLaw K KK ν f Γ₁ T l Y ε κ₀ G) {C : ℝ} (hC : 0 ≤ C)
    (hτ : IntegrableOn (fun γ => ‖f γ‖ * Real.exp (2 ^ dm E * C * κ₀ * (1 + l γ) ^ dm E)) Γ₁ᶜ ν) :
    Integrable (fun p => ‖(setM KK f Γ₁ T l).f₂ p‖ * Real.exp (C * κ₀ * gr (setM KK f Γ₁ T l) p)) ν ∧
      tail (setM KK f Γ₁ T l) ν κ₀ C ≤ ∫ γ in Γ₁ᶜ, ‖f γ‖ * Real.exp (2 ^ dm E * C * κ₀ * (1 + l γ) ^ dm E) ∂ν := by
  classical
  have hκ : 0 ≤ κ₀ := zero_le_one.trans h.C2_kappa
  have hm : Measurable fun p => ‖(setM KK f Γ₁ T l).f₂ p‖ * Real.exp (C * κ₀ * gr (setM KK f Γ₁ T l) p) := by
    have h1 : Measurable (setM KK f Γ₁ T l).f₂ := h.weights.meas.indicator h.main.compl
    have h2 : Measurable (gr (setM KK f Γ₁ T l)) :=
      (measurable_const.add (Measurable.ite h.main measurable_const (h.C4_meas.add_const _))).pow_const _
    exact h1.norm.mul ((h2.const_mul _).exp)
  have hle : ∀ p, ‖(setM KK f Γ₁ T l).f₂ p‖ * Real.exp (C * κ₀ * gr (setM KK f Γ₁ T l) p) ≤
      Γ₁ᶜ.indicator (fun γ => ‖f γ‖ * Real.exp (2 ^ dm E * C * κ₀ * (1 + l γ) ^ dm E)) p := by
    intro p
    have e0 : (setM KK f Γ₁ T l).f₂ p = Γ₁ᶜ.indicator f p := rfl
    by_cases hp : p ∈ Γ₁
    · have hp' : p ∉ Γ₁ᶜ := fun h2 => h2 hp
      rw [e0, indicator_of_notMem hp', indicator_of_notMem hp', norm_zero, zero_mul]
    · rw [e0, indicator_of_mem (show p ∈ Γ₁ᶜ from hp), indicator_of_mem (show p ∈ Γ₁ᶜ from hp)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have h1 := (h.C4_size p hp).1
      have e1 : gr (setM KK f Γ₁ T l) p = (1 + (l p + 1 / 10)) ^ dm E := by
        show (1 + (if p ∈ Γ₁ then (1 : ℝ) else l p + 1 / 10)) ^ dm E = _
        rw [ite_eq_right hp]
      have e2 : (1 + (l p + 1 / 10)) ^ dm E ≤ 2 ^ dm E * (1 + l p) ^ dm E := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
      rw [e1]
      calc C * κ₀ * (1 + (l p + 1 / 10)) ^ dm E ≤ C * κ₀ * (2 ^ dm E * (1 + l p) ^ dm E) := by gcongr
        _ = _ := by ring
  have hi := (integrable_indicator_iff h.main.compl).2 hτ
  have hi2 : Integrable (fun p => ‖(setM KK f Γ₁ T l).f₂ p‖ * Real.exp (C * κ₀ * gr (setM KK f Γ₁ T l) p)) ν := by
    refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle p
  refine ⟨hi2, ?_⟩
  rw [tail, ← integral_indicator h.main.compl]
  exact integral_mono hi2 hi hle

/-- **The general theorem, part (a).** Let `K` be the reference body, and let `ρ` be below the critical activity `yc` of the
equal bodies `K`. There are `C₂`, `C` and `ε₀ > 0`, which depend on the norm and on `ρ` only, with the following property.
Let the bodies `x + K(γ)` with the weights `f` satisfy (C1) to (C4), and let `|Y| ≤ ρ` and `B ε + τ ≤ ε₀` with
`B = [2(1+G)]^M κ₀^(M+1)`, `M = 4^d + 1`, and `τ = ∫_{Γ₂} |f| exp (C₂ κ₀ (1 + l)^d)`. Then the partition function has no zeros
for `|z| ≤ 1`, and its logarithm differs from the one of the equal bodies at the activity `Y` by at most
`C |Λ| (B ε + τ)`, in every bounded region. -/
theorem general_gas_law [Nontrivial E] {K : Set E} (hK : RefBody K) {ρ : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc E) :
    ∃ C₂ C ε₀ : ℝ, 0 < C₂ ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ {P : Type} [MeasurableSpace P] {KK : P → Set E} {ν : Measure P} [SigmaFinite ν]
      {f : P → ℂ} {Γ₁ : Set P} {T : Set (P → ℂ)} {l : P → ℝ} {Y : ℂ} {ε κ₀ G : ℝ}, GeneralLaw K KK ν f Γ₁ T l Y ε κ₀ G →
        ‖Y‖ ≤ ρ → IntegrableOn (fun γ => ‖f γ‖ * Real.exp (C₂ * κ₀ * (1 + l γ) ^ dm E)) Γ₁ᶜ ν →
          BB E κ₀ G * ε + ∫ γ in Γ₁ᶜ, ‖f γ‖ * Real.exp (C₂ * κ₀ * (1 + l γ) ^ dm E) ∂ν ≤ ε₀ →
            ∀ {Λ : Set E}, MeasurableSet Λ → Bornology.IsBounded Λ → ∃ ℓ : ℂ → ℂ, IsLog (XiK ν KK f Λ) ℓ ∧
              ‖ℓ 1 - HardSpheres.logXi 1 Λ Y‖ ≤
                C * volume.real Λ * (BB E κ₀ G * ε + ∫ γ in Γ₁ᶜ, ‖f γ‖ * Real.exp (C₂ * κ₀ * (1 + l γ) ^ dm E) ∂ν) := by
  obtain ⟨C₂, C, δ, h1, h2, h3, h4⟩ := gas_law_log (E := E) hρ hρy
  refine ⟨2 ^ dm E * C₂, C, δ, by positivity, h2, h3, fun {P} _ {KK ν} _ {f Γ₁ T l Y ε κ₀ G} h hY hτ hsm {Λ} hΛ hΛb => ?_⟩
  obtain ⟨e1, e2⟩ := tail_setM h h1.le hτ
  have hle : err (setM KK f Γ₁ T l) ν κ₀ ε G C₂ ≤ BB E κ₀ G * ε +
      ∫ γ in Γ₁ᶜ, ‖f γ‖ * Real.exp (2 ^ dm E * C₂ * κ₀ * (1 + l γ) ^ dm E) ∂ν := by rw [err]; exact add_le_add le_rfl e2
  obtain ⟨ℓ, h5, h6⟩ := h4 _ ν (hyp_mono (h.hyp hK) hY) h.C3_G e1 (hle.trans hsm) hΛ hΛb
  have h7 := h6 1 (mem_closedBall_zero_iff.2 (by simp))
  have h8 : ∫ p, (setM KK f Γ₁ T l).f₁ p ∂ν = Y := by
    show ∫ p, Γ₁.indicator f p ∂ν = Y
    rw [integral_indicator h.main, h.total]
  rw [one_mul, h8] at h7
  have h9 : ZZ (setM KK f Γ₁ T l) ν Λ = XiK ν KK f Λ := funext fun z => ZZ_setM KK ν f Γ₁ T l Λ z
  rw [h9] at h5
  exact ⟨ℓ, h5, h7.trans (mul_le_mul_of_nonneg_left hle (by positivity))⟩

/-- **A bound beyond the radius of convergence, for bodies given as sets.** Let the assumptions of the general theorem hold,
for any value of `Y`. For every `L`-large region with `L ≥ 1`
`|Ξ_Λ[f]| ≤ exp {|Λ| [|Y| (1 + C B ε) + τ]}`, where `C` and the constant `C₂` in `τ` depend on the norm only. -/
theorem general_upper [Nontrivial E] {K : Set E} (hK : RefBody K) :
    ∃ C₂ C : ℝ, 0 < C₂ ∧ 0 ≤ C ∧ ∀ {P : Type} [MeasurableSpace P] {KK : P → Set E} {ν : Measure P} [SigmaFinite ν]
      {f : P → ℂ} {Γ₁ : Set P} {T : Set (P → ℂ)} {l : P → ℝ} {Y : ℂ} {ε κ₀ G : ℝ}, GeneralLaw K KK ν f Γ₁ T l Y ε κ₀ G →
        IntegrableOn (fun γ => ‖f γ‖ * Real.exp (C₂ * κ₀ * (1 + l γ) ^ dm E)) Γ₁ᶜ ν → ∀ {L : ℝ}, 1 ≤ L → ∀ {Λ : Set E},
          MeasurableSet Λ → Bornology.IsBounded Λ → volume.real {x | infDist x (frontier Λ) ≤ L} ≤ volume.real Λ / L →
            ‖XiK ν KK f Λ 1‖ ≤ Real.exp (volume.real Λ * (‖Y‖ * (1 + C * BB E κ₀ G * ε) +
              ∫ γ in Γ₁ᶜ, ‖f γ‖ * Real.exp (C₂ * κ₀ * (1 + l γ) ^ dm E) ∂ν)) := by
  have h5 : (0 : ℝ) < 5 ^ dm E + 1 := by positivity
  refine ⟨2 ^ dm E * (5 ^ dm E + 1), CU E, by positivity, CU_nonneg,
    fun {P} _ {KK ν} _ {f Γ₁ T l Y ε κ₀ G} h hτ {L} hL {Λ} hΛ hΛb hlarge => ?_⟩
  obtain ⟨e1, e2⟩ := tail_setM h h5.le hτ
  have h1 := ZZ_upper (h.hyp hK) h.C3_G hΛ hΛb (layer_le_of_large hΛb hL hlarge) le_rfl e1 (z := 1) (by simp)
  rw [ZZ_setM KK ν f Γ₁ T l Λ 1] at h1
  exact h1.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (add_le_add le_rfl e2) measureReal_nonneg))

/-- No zeros before the critical activity, for weights with the total activity one. -/
lemma no_zeros_before [Nontrivial E] {ρ : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc E) : ∃ C₂ δ₁ : ℝ, 0 < C₂ ∧ 0 < δ₁ ∧
    ∀ {P : Type} [MeasurableSpace P] (M : Model E P) (ν : Measure P) [SigmaFinite ν] {κ₀ ε G : ℝ}, M.Hyp ν 1 κ₀ ε G → 1 ≤ G →
      Integrable (fun p => ‖M.f₂ p‖ * Real.exp (C₂ * κ₀ * gr M p)) ν → err M ν κ₀ ε G C₂ ≤ δ₁ →
        ∀ {Λ : Set E}, MeasurableSet Λ → Bornology.IsBounded Λ → ∀ z : ℂ, ‖z‖ ≤ ρ → ZZ M ν Λ z ≠ 0 := by
  obtain ⟨C₂, C, δ, h1, h2, h3, h4⟩ := gas_law_log (E := E) hρ hρy
  refine ⟨C₂, δ / max 1 ρ, h1, by positivity, fun {P} _ M ν _ {κ₀ ε G} hM hG hT herr {Λ} hΛ hΛb z hz => ?_⟩
  have hm : 1 ≤ max 1 ρ := le_max_left _ _
  have hm0 : 0 < max 1 ρ := zero_lt_one.trans_le hm
  have hgr : gr (M.scale z) = gr M := rfl
  have hf₂ : ∀ p, ‖(M.scale z).f₂ p‖ = ‖z‖ * ‖M.f₂ p‖ := fun p => norm_mul _ _
  have hyp : (M.scale z).Hyp ν ρ κ₀ ε G := hyp_mono (hyp_scale hM z) (by rwa [mul_one])
  have hT' : Integrable (fun p => ‖(M.scale z).f₂ p‖ * Real.exp (C₂ * κ₀ * gr (M.scale z) p)) ν := by
    refine (hT.const_mul ‖z‖).congr (Eventually.of_forall fun p => ?_)
    beta_reduce; rw [hf₂, hgr]; ring
  have h5 : tail (M.scale z) ν κ₀ C₂ = ‖z‖ * tail M ν κ₀ C₂ := by
    rw [tail, tail, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => by beta_reduce; rw [hf₂, hgr]; ring)
  have h6 : 0 ≤ tail M ν κ₀ C₂ := integral_nonneg fun p => by positivity
  have h7 : 0 ≤ BB E κ₀ G * ε := mul_nonneg (BB_pos hM.κ1 hG).le hM.ε0
  have h8 : err (M.scale z) ν κ₀ ε G C₂ ≤ δ := by
    rw [err, h5]
    rw [err, le_div_iff₀ hm0] at herr
    calc _ ≤ max 1 ρ * (BB E κ₀ G * ε) + max 1 ρ * tail M ν κ₀ C₂ :=
          add_le_add (le_mul_of_one_le_left h7 hm) (mul_le_mul_of_nonneg_right (hz.trans (le_max_right _ _)) h6)
      _ = (BB E κ₀ G * ε + tail M ν κ₀ C₂) * max 1 ρ := by ring
      _ ≤ δ := herr
  obtain ⟨ℓ, h9, _⟩ := h4 (M.scale z) ν hyp hG hT' h8 hΛ hΛb
  have h10 := h9.exp 1 (mem_closedBall_zero_iff.2 (by simp))
  rw [ZZ_scale, mul_one] at h10
  rw [← h10]; exact Complex.exp_ne_zero _

lemma ManyZeros.mono {F : ℂ → ℂ} {V U U' : Set ℂ} {N : ℝ} (h : ManyZeros F V U N) (hU : U ⊆ U') : ManyZeros F V U' N := by
  obtain ⟨s, h1, h2, h3⟩ := h
  exact ⟨s, h1, fun w hw => hU (h2 w hw), h3⟩

/-- **The general theorem, part (b).** Let `Y = 1`. For every `δ > 0` there are `C₂`, `ε₁` and `κ > 0`, which depend on the
norm and on `δ` only, such that every sufficiently large region `Λ` has the following property for all bodies that satisfy
(C1) to (C4) with `B ε + τ ≤ ε₁`: the function `z ↦ Ξ_Λ[z f]` has no zeros with `|z| ≤ yc - δ`, and more than `κ |Λ|` zeros
with `|z + yc| < δ`. -/
theorem general_zeros [Nontrivial E] {K : Set E} (hK : RefBody K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₂ ε₁ κ : ℝ, 0 < C₂ ∧ 0 < ε₁ ∧ 0 < κ ∧ ∀ᶠ Λ in vanHove E, ∀ {P : Type} [MeasurableSpace P] {KK : P → Set E} {ν : Measure P}
      [SigmaFinite ν] {f : P → ℂ} {Γ₁ : Set P} {T : Set (P → ℂ)} {l : P → ℝ} {ε κ₀ G : ℝ}, GeneralLaw K KK ν f Γ₁ T l 1 ε κ₀ G →
        IntegrableOn (fun γ => ‖f γ‖ * Real.exp (C₂ * κ₀ * (1 + l γ) ^ dm E)) Γ₁ᶜ ν →
          BB E κ₀ G * ε + ∫ γ in Γ₁ᶜ, ‖f γ‖ * Real.exp (C₂ * κ₀ * (1 + l γ) ^ dm E) ∂ν ≤ ε₁ →
            (∀ z : ℂ, ‖z‖ ≤ yc E - δ → XiK ν KK f Λ z ≠ 0) ∧
              ManyZeros (XiK ν KK f Λ) univ (ball (-(yc E : ℂ)) δ) (κ * volume.real Λ) := by
  have hy := yc_pos (E := E)
  set δ' := min δ (yc E / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  have hδ'1 : δ' ≤ δ := min_le_left _ _
  have hδ'2 : δ' ≤ yc E / 2 := min_le_right _ _
  obtain ⟨C₂, δ₁, κ, h1, h2, h3, h4⟩ := zeros_in_activity (E := E) hδ'0
  obtain ⟨C₂', δ₁', h1', h2', h4'⟩ := no_zeros_before (E := E) (ρ := yc E - δ') (by linarith) (by linarith)
  set C := max C₂ C₂' with hC
  have hC0 : 0 < C := lt_max_of_lt_left h1
  refine ⟨2 ^ dm E * C, min δ₁ δ₁', κ, by positivity, by positivity, h3, ?_⟩
  filter_upwards [h4, vanHove_region] with Λ h4 hreg P _ KK ν _ f Γ₁ T l ε κ₀ G h hτ hsm
  obtain ⟨hΛ, hΛb, _⟩ := hreg
  obtain ⟨e1, e2⟩ := tail_setM h hC0.le hτ
  have hyp := h.hyp hK
  rw [norm_one] at hyp
  have hle : err (setM KK f Γ₁ T l) ν κ₀ ε G C ≤ min δ₁ δ₁' := le_trans (by rw [err]; exact add_le_add le_rfl e2) hsm
  have h8 : ∫ p, (setM KK f Γ₁ T l).f₁ p ∂ν = 1 := by
    show ∫ p, Γ₁.indicator f p ∂ν = 1
    rw [integral_indicator h.main, ← h.total]
  have h9 : ZZ (setM KK f Γ₁ T l) ν Λ = XiK ν KK f Λ := funext fun z => ZZ_setM KK ν f Γ₁ T l Λ z
  obtain ⟨a1, a2⟩ := integrable_exp_mono hyp (le_max_left C₂ C₂') e1
  obtain ⟨b1, b2⟩ := integrable_exp_mono hyp (le_max_right C₂ C₂') e1
  constructor
  · intro z hz
    rw [← h9]
    refine h4' _ ν hyp h.C3_G b1 (le_trans ?_ (hle.trans (min_le_right _ _))) hΛ hΛb z (by linarith)
    rw [err, err]; exact add_le_add le_rfl b2
  · rw [← h9]
    refine (h4 ν _ h.C3_G hyp h8 a1 (le_trans ?_ (hle.trans (min_le_left _ _)))).mono (ball_subset_ball hδ'1)
    rw [err, err]; exact add_le_add le_rfl a2

/-- **Equal bodies satisfy the assumptions**: one label, the body `K` itself, and any activity `Y`. -/
theorem generalLaw_equal {K : Set E} (hK : RefBody K) (hKm : MeasurableSet K) (Y : ℂ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) :
    GeneralLaw K (fun _ : Unit => K) (Measure.dirac ()) (fun _ => Y) univ {φ | ∀ γ, ‖φ γ‖ ≤ 1} (fun _ => 0) Y ε 1 1 where
  weights := ⟨measurable_const, integrable_const _⟩
  bodies := measurable_snd hKm
  main := MeasurableSet.univ
  total := by simp
  eps_pos := h0
  eps_le := h1
  C1 := fun _ _ => by
    constructor
    · rintro _ ⟨k, hk, rfl⟩
      exact hK.convex.smul_mem_of_zero_mem hK.zero_mem hk ⟨by linarith, by linarith⟩
    · intro k hk
      refine ⟨(1 + ε)⁻¹ • k, hK.convex.smul_mem_of_zero_mem hK.zero_mem hk
        ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
      show (1 + ε) • (1 + ε)⁻¹ • k = k
      rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  C2_kappa := le_rfl
  C2_meas := fun φ _ => measurable_of_finite φ
  C2_norm := fun φ hφ => hφ
  C2_one := fun _ => by simp
  C2_mul := fun φ hφ φ' hφ' γ => by rw [norm_mul]; exact mul_le_one_aux (hφ γ) (norm_nonneg _) (hφ' γ)
  C2 := fun φ hφ => by
    rw [setIntegral_univ, integral_dirac, norm_mul]
    exact mul_le_mul_of_nonneg_right (hφ ()) (norm_nonneg _)
  C3_G := le_rfl
  C3 := fun x x' _ _ => by
    have h2 : ‖ovK (fun _ : Unit => K) x () x' ()‖ ≤ 1 := by rw [ovK]; split_ifs <;> simp
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ _ => ovK (fun _ : Unit => K) x () x' (), fun _ _ => 1, 1, fun _ _ => h2,
      fun _ _ => by simp, by simp, le_rfl, by simp, fun γ _ => ?_, fun γ _ => ?_⟩ <;> simp
  C4_meas := measurable_const
  C4_size := fun γ hγ => absurd (mem_univ γ) hγ
  C4 := fun _ _ γ hγ => absurd (mem_univ γ) hγ

end Printed

end

section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal ContDiff FourierTransform InnerProductSpace Matrix

/-! ## 17. Oscillatory integrals with a general quadratic form -/

section Several

variable {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}

/-- The weight `a₀ a(γ/ε) e^(-(i/2) u γ·Hγ)`. -/
noncomputable def gaussW (H : Matrix (Fin m) (Fin m) ℝ) (a : EuclideanSpace ℝ (Fin m) → ℂ) (a₀ : ℂ) (u ε : ℝ)
    (γ : EuclideanSpace ℝ (Fin m)) : ℂ :=
  a₀ * a (ε⁻¹ • γ) * Complex.exp (-(Complex.I / 2 * u * ((⇑γ ⬝ᵥ H *ᵥ ⇑γ : ℝ) : ℂ)))

/-- The quadratic form in the basis of the eigenvectors. -/
lemma qf_eigen (hH : H.IsHermitian) (γ : EuclideanSpace ℝ (Fin m)) :
    qf hH.eigenvectorBasis hH.eigenvalues γ = ⇑γ ⬝ᵥ H *ᵥ ⇑γ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have h1 : ∀ j, Matrix.toEuclideanLin H (hH.eigenvectorBasis j) = hH.eigenvalues j • hH.eigenvectorBasis j := fun j => by
    ext i
    exact congrFun (hH.mulVec_eigenvectorBasis j) i
  have h2 : ⟪γ, Matrix.toEuclideanLin H γ⟫_ℝ = ⇑γ ⬝ᵥ H *ᵥ ⇑γ := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_comm _ _
  rw [← h2, ← hH.eigenvectorBasis.sum_inner_mul_inner, qf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hT, h1, real_inner_smul_left, real_inner_comm γ]; ring

lemma gaussW_eq (hH : H.IsHermitian) (a : EuclideanSpace ℝ (Fin m) → ℂ) (a₀ : ℂ) (u ε : ℝ) (γ : EuclideanSpace ℝ (Fin m)) :
    gaussW H a a₀ u ε γ = a₀ * (a (ε⁻¹ • γ) *
      Complex.exp (-(Complex.I * (u : ℂ) * ((qf hH.eigenvectorBasis hH.eigenvalues γ : ℝ) : ℂ) / 2))) := by
  rw [gaussW, qf_eigen hH, mul_assoc]; congr 3; ring

/-- The modulus of the product of the roots. -/
lemma norm_roots_zim (μ : Fin m → ℝ) {u : ℝ} (hu : u ≠ 0) :
    ‖roots (zim μ u)‖ = (∏ j, (2 * Real.pi / |μ j|) ^ (1 / 2 : ℝ)) * |u| ^ (-((m : ℝ) / 2)) := by
  have hu0 : 0 < |u| := abs_pos.2 hu
  have h1 : ∀ j, ‖(2 * (Real.pi : ℂ) / zim μ u j) ^ (1 / 2 : ℂ)‖ = (2 * Real.pi / |μ j|) ^ (1 / 2 : ℝ) * |u| ^ (-(1 / 2 : ℝ)) :=
    fun j => by
      have e1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      have e2 : ‖2 * (Real.pi : ℂ) / zim μ u j‖ = 2 * Real.pi / |μ j| * |u|⁻¹ := by
        rw [zim, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two, one_mul,
          mul_comm |u|, div_mul_eq_div_div, div_eq_mul_inv (2 * Real.pi / |μ j|)]
      rw [e1, Complex.norm_cpow_real, e2, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hu0.le,
        Real.rpow_neg hu0.le]
  rw [roots, norm_prod, Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
  congr 2; ring

/-- The elementary estimate for products of intervals. -/
lemma log_estimate (m : ℕ) {κ u : ℝ} (hκ : 0 ≤ κ) (hu : 4 ≤ u) :
    κ * (6 + 4 * Real.log (1 / (1 / 4 * u ^ (-(m : ℝ))))) ^ m + 66 * m * 2 ^ m * u ^ ((m : ℝ) / 2) *
      (6 + 4 * Real.log (1 / (1 / 4 * u ^ (-(m : ℝ))))) ^ (m + 1) * (1 / 4 * u ^ (-(m : ℝ))) ≤
        (κ * (4 * m + 10) ^ m + 33 * m * 2 ^ m * (4 * m + 10) ^ (m + 1)) * Real.log u ^ m := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hl4 : Real.log 4 ≤ Real.log u := Real.log_le_log (by norm_num) hu
  have hl1 : 1 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hL : 1 ≤ Real.log u := hl1.trans hl4
  set g : ℝ := 4 * m + 10 with hg
  have hg0 : 0 < g := by positivity
  have hp : 0 < u ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hu0 _
  have h1 : Real.log (1 / (1 / 4 * u ^ (-(m : ℝ)))) = Real.log 4 + m * Real.log u := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp.ne', Real.log_rpow hu0, one_div, Real.log_inv]; ring
  have h2 : 6 + 4 * Real.log (1 / (1 / 4 * u ^ (-(m : ℝ)))) ≤ g * Real.log u := by
    rw [h1, hg]
    have : (4 * (m : ℝ) + 10) * Real.log u = 6 * Real.log u + 4 * Real.log u + 4 * (m * Real.log u) := by ring
    linarith
  have h3 : 0 ≤ 6 + 4 * Real.log (1 / (1 / 4 * u ^ (-(m : ℝ)))) := by
    rw [h1]
    have : 0 ≤ (m : ℝ) * Real.log u := by positivity
    linarith
  -- the logarithm against the power
  have h4 : (m : ℝ) * (Real.log u * u ^ (-((m : ℝ) / 2))) ≤ m * 2 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]; simp
    · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
      have e1 : u ^ (-((m : ℝ) / 2)) ≤ u ^ (-(1 / 2 : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hu1 (neg_le_neg ?_)
        have : (1 : ℝ) ≤ m := by exact_mod_cast h0
        linarith
      have e2 : Real.log u ≤ u ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div hu0.le (by norm_num)
      calc Real.log u * u ^ (-((m : ℝ) / 2)) ≤ u ^ (1 / 2 : ℝ) / (1 / 2) * u ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul e2 e1 (Real.rpow_pos_of_pos hu0 _).le (by positivity)
        _ = 2 * (u ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ))) := by ring
        _ = 2 := by rw [← Real.rpow_add hu0]; norm_num
  have h5 : u ^ ((m : ℝ) / 2) * u ^ (-(m : ℝ)) = u ^ (-((m : ℝ) / 2)) := by
    rw [← Real.rpow_add hu0]; congr 1; ring
  have h6 : κ * (6 + 4 * Real.log (1 / (1 / 4 * u ^ (-(m : ℝ))))) ^ m ≤ κ * (g * Real.log u) ^ m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 m) hκ
  have h7 : 66 * m * 2 ^ m * u ^ ((m : ℝ) / 2) * (6 + 4 * Real.log (1 / (1 / 4 * u ^ (-(m : ℝ))))) ^ (m + 1) *
      (1 / 4 * u ^ (-(m : ℝ))) ≤ 66 * m * 2 ^ m * u ^ ((m : ℝ) / 2) * (g * Real.log u) ^ (m + 1) * (1 / 4 * u ^ (-(m : ℝ))) := by
    have := pow_le_pow_left₀ h3 h2 (m + 1)
    have : 0 < u ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hu0 _
    gcongr
  have h8 : 66 * m * 2 ^ m * u ^ ((m : ℝ) / 2) * (g * Real.log u) ^ (m + 1) * (1 / 4 * u ^ (-(m : ℝ))) =
      66 / 4 * 2 ^ m * g ^ (m + 1) * Real.log u ^ m * (m * (Real.log u * u ^ (-((m : ℝ) / 2)))) := by
    rw [← h5, mul_pow, pow_succ (Real.log u)]; ring
  have h9 : 66 / 4 * 2 ^ m * g ^ (m + 1) * Real.log u ^ m * (m * (Real.log u * u ^ (-((m : ℝ) / 2)))) ≤
      66 / 4 * 2 ^ m * g ^ (m + 1) * Real.log u ^ m * (m * 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
  calc _ ≤ κ * (g * Real.log u) ^ m + 66 / 4 * 2 ^ m * g ^ (m + 1) * Real.log u ^ m * (m * 2) :=
        add_le_add h6 (h7.trans (h8.le.trans h9))
    _ = _ := by rw [mul_pow]; ring

/-- **Several parameters.** Let `H` be a real symmetric `m × m` matrix with the eigenvalues `μ_j ≠ 0`. There is a constant `C`,
which depends on `H` only, with the following property. Let `a` be a function on `ℝ^m` with `a(0) = 1` and with `a(γ) = 0` if
`|γ_j| > 1` for some `j`, whose derivatives up to the order `m + 3` are bounded by `D`. Let `0 < ε ≤ 1/2` and `|u| ε² ≥ 1`, and
let `f(γ) = a₀ a(γ/ε) exp(-(i/2) u γ·Hγ)`. Then for all `ξ`

* `|∫ f(γ) e^(i ξ·γ) dγ| ≤ C D |a₀| |u|^(-m/2)`,
* `∫ f(γ) dγ = a₀ ∏_j (2π/(i u μ_j))^(1/2) (1 + θ)` with `|θ| ≤ C D / (|u| ε²)`,
* over any product of intervals the modulus of the integral of `f` is at most `C D |a₀| |u|^(-m/2) (ln |u|)^m`. -/
theorem several_parameters (hH : H.IsHermitian) (hμ : ∀ j, hH.eigenvalues j ≠ 0) : ∃ C : ℝ, 0 < C ∧
    ∀ {a : EuclideanSpace ℝ (Fin m) → ℂ} {D : ℝ}, ContDiff ℝ (m + 3 : ℕ) a →
      (∀ j ≤ m + 3, ∀ v, ‖iteratedFDeriv ℝ j a v‖ ≤ D) → a 0 = 1 → (∀ v, (∃ j, 1 < |v j|) → a v = 0) →
        ∀ (a₀ : ℂ) {u ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → 1 ≤ |u| * ε ^ 2 →
          (∀ ξ, ‖∫ γ, gaussW H a a₀ u ε γ * Complex.exp (Complex.I * ((⟪ξ, γ⟫_ℝ : ℝ) : ℂ))‖ ≤
              C * D * ‖a₀‖ * |u| ^ (-((m : ℝ) / 2))) ∧
            (∃ θ : ℂ, ‖θ‖ ≤ C * D / (|u| * ε ^ 2) ∧ ∫ γ, gaussW H a a₀ u ε γ =
              a₀ * (∏ j, (2 * Real.pi / (Complex.I * u * hH.eigenvalues j)) ^ (1 / 2 : ℂ)) * (1 + θ)) ∧
            ∀ J : Fin m → Set ℝ, (∀ j, (J j).OrdConnected) → ‖∫ γ in {γ | ∀ j, γ j ∈ J j}, gaussW H a a₀ u ε γ‖ ≤
              C * D * ‖a₀‖ * |u| ^ (-((m : ℝ) / 2)) * Real.log |u| ^ m := by
  set μ := hH.eigenvalues with hμdef
  set b := hH.eigenvectorBasis with hb
  obtain ⟨CF, hCF, hF⟩ := fourier_bound (EuclideanSpace ℝ (Fin m)) (Real.sqrt_nonneg (m : ℝ))
  -- the smallest eigenvalue
  obtain ⟨m₀, hm₀, hm⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ j, m₀ ≤ |μ j| := by
    rcases isEmpty_or_nonempty (Fin m) with hι | hι
    · exact ⟨1, one_pos, fun j => (hι.false j).elim⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j => |μ j|
      exact ⟨|μ j₀|, abs_pos.2 (hμ j₀), hj₀⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ j, (2 * Real.pi / |μ j|) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact Finset.prod_nonneg fun j _ => by positivity
  set C₁ := CF * P with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set C₂ := (2 * Real.pi) ^ 2 * CF / m₀ with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set C₃ := C₁ * (4 * m + 10) ^ m + 33 * m * 2 ^ m * (4 * m + 10) ^ (m + 1) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨C₁ + C₂ + C₃ + 1, by positivity, fun {a D} ha hD ha0 hsupp a₀ {u ε} h0 h1 hu => ?_⟩
  have hD1 : 1 ≤ D := by
    have := hD 0 (Nat.zero_le _) 0
    rwa [norm_iteratedFDeriv_zero, ha0, norm_one] at this
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hu4 : 4 ≤ |u| := by
    have e1 : ε ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [abs_nonneg u]
  have hu0 : 0 < |u| := by linarith
  have hune : u ≠ 0 := abs_pos.1 hu0
  have hzero : ∀ v : EuclideanSpace ℝ (Fin m), Real.sqrt m < ‖v‖ → a v = 0 := fun v hv => by
    refine hsupp v ?_
    by_contra hcon
    push Not at hcon
    refine absurd hv (not_lt.2 ?_)
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ j, ‖v j‖ ^ 2 ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          rw [Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) (hcon j)
      _ = m := by simp
  have hbd : BdDer (finrank ℝ (EuclideanSpace ℝ (Fin m)) + 3) (Real.sqrt m) D a := by
    rw [finrank_euclideanSpace_fin]; exact ⟨ha, fun j hj v _ => hD j hj v⟩
  obtain ⟨i1, i2, i3, b1, b2, hrep⟩ := hF a D hbd hzero
  have hgc : Continuous a := ha.continuous
  obtain ⟨r1, r2⟩ := osc_general b μ h0 hune hm₀ hm hgc ha0 i1 i2 i3 b1 b2 hrep
  have hroots : ‖roots (zim μ u)‖ = P * |u| ^ (-((m : ℝ) / 2)) := by rw [norm_roots_zim μ hune, hP]
  have hY0 : 0 ≤ |u| ^ (-((m : ℝ) / 2)) := (Real.rpow_pos_of_pos hu0 _).le
  have hEq := gaussW_eq hH a a₀ u ε
  -- the plane waves
  have hw : ∀ ξ : EuclideanSpace ℝ (Fin m), ‖∫ γ, gaussW H a a₀ u ε γ * Complex.exp (Complex.I * ((⟪ξ, γ⟫_ℝ : ℝ) : ℂ))‖ ≤
      C₁ * (D * ‖a₀‖ * |u| ^ (-((m : ℝ) / 2))) := fun ξ => by
    have e1 : ∀ γ, gaussW H a a₀ u ε γ * Complex.exp (Complex.I * ((⟪ξ, γ⟫_ℝ : ℝ) : ℂ)) = a₀ * (a (ε⁻¹ • γ) *
        Complex.exp (-(Complex.I * (u : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2)) * Complex.exp (Complex.I * ((⟪ξ, γ⟫_ℝ : ℝ) : ℂ))) :=
      fun γ => by rw [hEq, mul_assoc]
    simp only [e1]
    rw [integral_const_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (r1 ξ) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [hroots, hC₁]; ring
  have hint : Integrable (gaussW H a a₀ u ε) := by
    have e1 : Continuous fun γ : EuclideanSpace ℝ (Fin m) =>
        Complex.exp (-(Complex.I * (u : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2)) := by
      have := (contDiff_qf b μ).continuous
      fun_prop
    have e2 : Integrable fun γ => a (ε⁻¹ • γ) := i1.comp_smul (inv_ne_zero h0.ne')
    have e3 : Integrable fun γ => a (ε⁻¹ • γ) * Complex.exp (-(Complex.I * (u : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2)) := by
      refine e2.norm.mono' (e2.aestronglyMeasurable.mul e1.aestronglyMeasurable) (Eventually.of_forall fun γ => ?_)
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) (le_of_eq ?_)
      have e4 : -(Complex.I * (u : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2) = Complex.I * ((-(u * qf b μ γ / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [e4, norm_osc]
    exact (e3.const_mul a₀).congr (Eventually.of_forall fun γ => (hEq γ).symm)
  have hnorm : ∀ γ, ‖gaussW H a a₀ u ε γ‖ ≤ |u| ^ ((m : ℝ) / 2) * (D * ‖a₀‖ * |u| ^ (-((m : ℝ) / 2))) := fun γ => by
    have e4 : -(Complex.I / 2 * (u : ℂ) * ((⇑γ ⬝ᵥ H *ᵥ ⇑γ : ℝ) : ℂ)) = Complex.I * ((-(u * (⇑γ ⬝ᵥ H *ᵥ ⇑γ) / 2) : ℝ) : ℂ) := by
      push_cast; ring
    have e5 : ‖a (ε⁻¹ • γ)‖ ≤ D := by
      have := hD 0 (Nat.zero_le _) (ε⁻¹ • γ)
      rwa [norm_iteratedFDeriv_zero] at this
    have e6 : |u| ^ ((m : ℝ) / 2) * |u| ^ (-((m : ℝ) / 2)) = 1 := by rw [← Real.rpow_add hu0]; simp
    rw [gaussW, norm_mul, norm_mul, e4, norm_osc, mul_one]
    calc ‖a₀‖ * ‖a (ε⁻¹ • γ)‖ ≤ ‖a₀‖ * D := mul_le_mul_of_nonneg_left e5 (norm_nonneg _)
      _ = |u| ^ ((m : ℝ) / 2) * |u| ^ (-((m : ℝ) / 2)) * (D * ‖a₀‖) := by rw [e6]; ring
      _ = _ := by ring
  refine ⟨fun ξ => (hw ξ).trans ?_, ?_, fun J hJ => ?_⟩
  · have : C₁ * (D * ‖a₀‖ * |u| ^ (-((m : ℝ) / 2))) = C₁ * D * ‖a₀‖ * |u| ^ (-((m : ℝ) / 2)) := by ring
    rw [this]; gcongr; linarith
  · -- the value of the integral
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, I₀ = ∫ γ, a (ε⁻¹ • γ) * Complex.exp (-(Complex.I * (u : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2)) := ⟨_, rfl⟩
    rw [← hI₀] at r2
    have e1 : ∫ γ, gaussW H a a₀ u ε γ = a₀ * I₀ := by
      rw [hI₀, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall hEq)
    have e2 : roots (zim μ u) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
      refine (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 (div_ne_zero ?_ ?_)
      · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
      · exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hune)) (Complex.ofReal_ne_zero.2 (hμ j))
    have e3 : ∏ j, (2 * (Real.pi : ℂ) / (Complex.I * u * μ j)) ^ (1 / 2 : ℂ) = roots (zim μ u) := rfl
    refine ⟨(I₀ - roots (zim μ u)) / roots (zim μ u), ?_, ?_⟩
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 e2)]
      refine r2.trans (le_of_eq_of_le (b := C₂ * D / (|u| * ε ^ 2) * ‖roots (zim μ u)‖) (by rw [hC₂]; ring) ?_)
      have : 0 < |u| * ε ^ 2 := by linarith
      gcongr; linarith
    · rw [e1, e3]; field_simp; ring
  · -- products of intervals
    have hset : MeasurableSet {γ : EuclideanSpace ℝ (Fin m) | ∀ j, γ j ∈ J j} := by
      have : {γ : EuclideanSpace ℝ (Fin m) | ∀ j, γ j ∈ J j} = ⋂ j, (fun γ : EuclideanSpace ℝ (Fin m) => γ j) ⁻¹' J j := by
        ext γ; simp
      rw [this]
      exact MeasurableSet.iInter fun j => (hJ j).measurableSet.preimage (by fun_prop)
    have e1 : ∫ γ in {γ | ∀ j, γ j ∈ J j}, gaussW H a a₀ u ε γ =
        ∫ γ, (∏ j, (J j).indicator (fun _ => (1 : ℂ)) (γ j)) * gaussW H a a₀ u ε γ := by
      rw [← integral_indicator hset]
      refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
      by_cases hγ : ∀ j, γ j ∈ J j
      · have : ∏ j, (J j).indicator (fun _ => (1 : ℂ)) (γ j) = 1 :=
          Finset.prod_eq_one fun j _ => indicator_of_mem (hγ j) _
        beta_reduce
        rw [indicator_of_mem (show γ ∈ {γ : EuclideanSpace ℝ (Fin m) | ∀ j, γ j ∈ J j} from hγ), this, one_mul]
      · obtain ⟨j, hj⟩ := not_forall.1 hγ
        have : ∏ j, (J j).indicator (fun _ => (1 : ℂ)) (γ j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)
        beta_reduce
        rw [indicator_of_notMem (show γ ∉ {γ : EuclideanSpace ℝ (Fin m) | ∀ j, γ j ∈ J j} from hγ), this, zero_mul]
    have hact : Act volume (gaussW H a a₀ u ε) := by
      refine ⟨?_, hint⟩
      have e2 : Continuous (gaussW H a a₀ u ε) := by
        have e3 : gaussW H a a₀ u ε = fun γ => a₀ * (a (ε⁻¹ • γ) *
            Complex.exp (-(Complex.I * (u : ℂ) * ((qf b μ γ : ℝ) : ℂ) / 2))) := funext hEq
        have := (contDiff_qf b μ).continuous
        rw [e3]; fun_prop
      exact e2.measurable
    have hsupp' : ∀ γ : EuclideanSpace ℝ (Fin m), (∃ j, 1 < |γ j|) → gaussW H a a₀ u ε γ = 0 := fun γ ⟨j, hj⟩ => by
      have e2 : 1 < |(ε⁻¹ • γ) j| := by
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h0)]
        exact one_lt_mul_of_le_of_lt ((one_le_inv₀ h0).2 (by linarith)) hj
      rw [gaussW, hsupp _ ⟨j, e2⟩, mul_zero, zero_mul]
    have hp : 0 < |u| ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hu0 _
    have hp1 : |u| ^ (-(m : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp)
    have key := interval_bound hact hsupp' hnorm hw (η := 1 / 4 * |u| ^ (-(m : ℝ))) (by positivity) (by linarith) J hJ
    rw [Fintype.card_fin] at key
    rw [e1]
    have hlog : 0 ≤ Real.log |u| := Real.log_nonneg (by linarith)
    refine key.trans ((mul_le_mul_of_nonneg_right (log_estimate m hC₁0 hu4) (by positivity)).trans ?_)
    have : C₃ * Real.log |u| ^ m * (D * ‖a₀‖ * |u| ^ (-((m : ℝ) / 2))) =
        C₃ * D * ‖a₀‖ * |u| ^ (-((m : ℝ) / 2)) * Real.log |u| ^ m := by ring
    rw [← hC₃, this]; gcongr; linarith

end Several

end

end Droplets
