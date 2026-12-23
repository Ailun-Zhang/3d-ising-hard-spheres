import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Alexandrov's theorem and the stationary regions of `σ · surface - μ · volume`

`E` is a real inner product space of finite dimension `d ≥ 2`, for example `EuclideanSpace ℝ (Fin d)`.

## Main results

* `stationary_regions`: let `σ, μ > 0`. The bounded open sets with boundary of class `C²` that are
  stationary for `σ · perimeter - μ · volume` are exactly the unions of finitely many balls of radius
  `R = (d - 1) σ / μ` whose closures are disjoint. The perimeter is that of De Giorgi, the deformations
  are `x ↦ x + t X(x)` with any vector field `X` of class `C¹` and compact support.
* `IsC2Region.alexandrov`: a nonempty bounded open set with boundary of class `C²` and constant mean
  curvature `H` has `H > 0` and is a union of finitely many balls of radius `(d - 1) / H` with disjoint
  closures. `alexandrov`, `alexandrov_radius`: the same for `{ρ < 0}`, `ρ` of class `C²`, `∇ρ ≠ 0` on
  `{ρ = 0}`. `alexandrov_iff`: equivalence. `alexandrov_plane`: dimension two, elementary proof.
* `isStationary_iff_meanCurvature`: stationary if and only if `H = μ / σ` at every boundary point.
* `HS.isDroplets_iff`, `HS.positions_eq`, `HS.alexandrov_C2`: the same in the notation of
  `HardSpheres.lean`; the positions of the `k` components of the stationary regions are the
  configurations of `k` hard spheres of diameter `2R`.
* `range_eq_circle`: a plane curve of class `C²` with constant signed curvature is a circle.
* `balls_of_umbilic`: if `A v = v / R` for all tangent vectors at all boundary points, the region is a
  union of balls of radius `R` with disjoint closures.

## Notation

* `∇ ρ` gradient; `normal ρ x` is `N = ∇ρ / |∇ρ|`, the outer unit normal of `{ρ < 0}`;
  `A = fderiv ℝ (normal ρ) x` its derivative (shape operator); `meanCurvature ρ x` is
  `H = div N = tr A`, the sum of the principal curvatures, `(d - 1) / R` for a ball of radius `R`.
* `shell ρ ε` is `{-ε < ρ < 0}`. There is no surface measure in this file: the integral of `f` over the
  boundary is the limit of `(1/ε) ∫ |∇ρ| f` over the shell.
* `curvatureCentre ρ R x` is `x - R N(x)`; `theta ρ (w, t)` is `(w - t N(w), ρ(w))`.

## The proof

Alexandrov's theorem is proved after Montiel and Ros, without surface measure, distance function or
divergence theorem.

1. Covering. If `ρ(z) < r`, let `w` be a point of `{ρ ≥ r}` nearest to `z` and `t = |z - w|`. Then
   `(z, r) = Θ(w, t)`, and `t ⟨A v, v⟩ ≤ |v|²` for tangent vectors `v` (`exists_nearest`).
2. The Jacobian of `Θ` is `|∇ρ| det (1 - t A) ≤ |∇ρ| (1 - t H / (d-1))^(d-1)`
   (`det_dtheta`, `det_one_sub_le`). Hence `∫_{-ε}^0 |{ρ < r}| dr ≤ (R/d) (1 + o(1)) ∫ |∇ρ|` over the
   shell, with a deficit if a boundary point is not umbilic (`volume_inequality`).
3. Integration by parts with cut-off functions gives Minkowski's formula for the shell and
   `R ∫ |∇ρ| ≤ (1 + o(1)) ε d |Ω|` (`shell_minkowski`, `shell_volume`, `surface_le`).
4. `ε → 0`: there is no room for a deficit, every boundary point is umbilic
   (`umbilic_of_meanCurvature_eq`).
5. Then `c(x) = x - R N(x)` is locally constant on the boundary (implicit function theorem), the
   boundary consists of whole spheres, and the region of the balls inside (`balls_of_umbilic`).

The first variation of the perimeter uses the same integrals over shells: `ρ ∘ (1 + t X)⁻¹` defines the
deformed region, and the surface element changes by the factor `1 + t (div X - ⟨N, DX N⟩) + o(t)`.
-/

set_option linter.unusedSectionVars false

section

/-! # Part 1. Plane curves of constant curvature -/

open Metric Set Filter Topology Module Complex
open scoped ComplexConjugate

namespace Alexandrov

/-- A plane curve of class `C²`, parametrised by arc length, whose signed curvature is the constant
`1/R`, runs along a circle of radius `R`: the centre is `c = γ + i R γ'` and
`γ(s) = c - i R γ'(0) exp(i s / R)`. -/
theorem curve_eq {γ : ℝ → ℂ} (hγ : ContDiff ℝ 2 γ) (hs : ∀ s, ‖deriv γ s‖ = 1) {R : ℝ}
    (hR : R ≠ 0) (hκ : ∀ s, (conj (deriv γ s) * deriv (deriv γ) s).im = 1 / R) :
    ∃ c : ℂ, ∀ s, γ s = c - I * R * deriv γ 0 * cexp (I * (s / R)) := by
  have hd : ∀ s, HasDerivAt γ (deriv γ s) s := fun s =>
    (hγ.differentiable (by norm_num) s).hasDerivAt
  have hγ' : ContDiff ℝ 1 (deriv γ) := by
    have h : ContDiff ℝ (1 + 1) γ := by simpa [one_add_one_eq_two] using hγ
    exact (contDiff_succ_iff_deriv.1 h).2.2
  have hdd : ∀ s, HasDerivAt (deriv γ) (deriv (deriv γ) s) s := fun s =>
    (hγ'.differentiable one_ne_zero s).hasDerivAt
  -- `|γ'| = 1` gives `Re (conj γ' γ'') = 0`
  have hre : ∀ s, (conj (deriv γ s) * deriv (deriv γ) s).re = 0 := by
    intro s
    have h1 : HasDerivAt (fun t => conj (deriv γ t) * deriv γ t)
        (conj (deriv (deriv γ) s) * deriv γ s + conj (deriv γ s) * deriv (deriv γ) s) s :=
      ((hdd s).star).mul (hdd s)
    have h2 : (fun t => conj (deriv γ t) * deriv γ t) = fun _ => (1 : ℂ) := by
      funext t
      rw [mul_comm, mul_conj, normSq_eq_norm_sq, hs t]; simp
    rw [h2] at h1
    have h3 := congrArg Complex.re (h1.unique (hasDerivAt_const s (1 : ℂ)))
    simp only [add_re, mul_re, conj_re, conj_im, zero_re] at h3
    simp only [mul_re, conj_re, conj_im]
    linarith
  -- hence `γ'' = (i / R) γ'`
  have hode : ∀ s, deriv (deriv γ) s = I / R * deriv γ s := by
    intro s
    have h1 : conj (deriv γ s) * deriv (deriv γ) s = I / R := by
      apply Complex.ext
      · rw [hre s]; simp
      · rw [hκ s]; simp [div_eq_mul_inv, ← ofReal_inv]
    have h2 : deriv γ s * conj (deriv γ s) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, hs s]; simp
    calc deriv (deriv γ) s = (deriv γ s * conj (deriv γ s)) * deriv (deriv γ) s := by rw [h2, one_mul]
      _ = deriv γ s * (conj (deriv γ s) * deriv (deriv γ) s) := by ring
      _ = I / R * deriv γ s := by rw [h1]; ring
  -- the centre `c = γ + i R γ'` does not move
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  have hc : ∀ s, HasDerivAt (fun t => γ t + I * R * deriv γ t) 0 s := by
    intro s
    have h := (hd s).add ((hdd s).const_mul (I * R))
    rw [hode s] at h
    convert! h using 1
    field_simp
    rw [I_sq]; ring
  have hcc : ∀ s, γ s + I * R * deriv γ s = γ 0 + I * R * deriv γ 0 := fun s =>
    is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt) (fun t => (hc t).deriv) s 0
  -- the tangent turns uniformly
  have hu : ∀ s : ℝ, HasDerivAt (fun t : ℝ => cexp (-(I * (t / R)))) (cexp (-(I * (s / R))) * (-(I / R))) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => -(I * ((t : ℂ) / R))) (-(I / R)) s := by
      have h := (((hasDerivAt_id s).ofReal_comp).div_const (R : ℂ)).const_mul I
      convert! h.neg using 1
      simp [div_eq_mul_inv]
    exact h1.cexp
  have hw : ∀ s, HasDerivAt (fun t : ℝ => deriv γ t * cexp (-(I * (t / R)))) 0 s := by
    intro s
    have h := (hdd s).mul (hu s)
    rw [hode s] at h
    convert! h using 1
    ring
  have hww : ∀ s : ℝ, deriv γ s * cexp (-(I * (s / R))) = deriv γ 0 := by
    intro s
    have h := is_const_of_deriv_eq_zero (fun t => (hw t).differentiableAt) (fun t => (hw t).deriv) s 0
    simpa using h
  refine ⟨γ 0 + I * R * deriv γ 0, fun s => ?_⟩
  have h1 : deriv γ s = deriv γ 0 * cexp (I * (s / R)) := by
    rw [← hww s, mul_assoc, ← Complex.exp_add]; simp
  have h2 := hcc s
  rw [h1] at h2
  linear_combination h2

/-- **Circles.** A plane curve of class `C²`, parametrised by arc length, of constant signed
curvature `1/R` is a circle of radius `R`: it runs through the whole circle, and it is periodic with
period `2πR`. (No assumption that the curve is closed is needed.) -/
theorem range_eq_circle {γ : ℝ → ℂ} (hγ : ContDiff ℝ 2 γ) (hs : ∀ s, ‖deriv γ s‖ = 1) {R : ℝ}
    (hR : 0 < R) (hκ : ∀ s, (conj (deriv γ s) * deriv (deriv γ) s).im = 1 / R) :
    ∃ c : ℂ, range γ = sphere c R ∧ Function.Periodic γ (2 * Real.pi * R) := by
  obtain ⟨c, hc⟩ := curve_eq hγ hs hR.ne' hκ
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hn : ‖I * R * deriv γ 0‖ = R := by
    rw [norm_mul, norm_mul, hs 0, norm_I, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
  refine ⟨c, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨s, rfl⟩
      rw [mem_sphere_iff_norm, hc s, sub_sub_cancel_left, norm_neg, norm_mul, hn]
      have : I * ((s : ℂ) / R) = ((s / R : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, norm_exp_ofReal_mul_I, mul_one]
    · intro hz
      have h0 : I * R * deriv γ 0 ≠ 0 := by rw [← norm_pos_iff, hn]; exact hR
      have h1 : ‖(c - z) / (I * R * deriv γ 0)‖ = 1 := by
        rw [norm_div, hn, ← dist_eq_norm, dist_comm, mem_sphere.1 hz, div_self hR.ne']
      obtain ⟨θ, hθ⟩ := (norm_eq_one_iff _).1 h1
      refine ⟨R * θ, ?_⟩
      have h2 : I * (((R * θ : ℝ) : ℂ) / R) = θ * I := by push_cast; field_simp
      rw [hc, h2, hθ, mul_div_cancel₀ _ h0]; ring
  · intro s
    rw [hc, hc]
    have : I * (((s + 2 * Real.pi * R : ℝ) : ℂ) / R) = I * (s / R) + 2 * Real.pi * I := by
      push_cast; field_simp
    rw [this, exp_periodic]

end Alexandrov

end

section

/-! # Part 2. Regions defined by a function: normal and mean curvature -/

open Metric Set Filter Topology Module
open scoped Gradient RealInnerProductSpace

namespace Alexandrov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Definitions -/

/-- Outer unit normal `N = ∇ρ / |∇ρ|` of the region `{ρ < 0}` (and of all other level sets). -/
noncomputable def normal (ρ : E → ℝ) (x : E) : E := ‖∇ ρ x‖⁻¹ • ∇ ρ x

/-- Mean curvature of the level sets of `ρ`: `H = div (∇ρ / |∇ρ|)`, the sum of the principal
curvatures, positive for a ball. -/
noncomputable def meanCurvature (ρ : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ (normal ρ) x : E →ₗ[ℝ] E)

/-- `ρ` defines a bounded region `{ρ < 0}` with boundary `{ρ = 0}` of class `C²`. -/
structure IsDefining (ρ : E → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 ρ
  bounded : Bornology.IsBounded {x | ρ x < 0}
  regular : ∀ x, ρ x = 0 → ∇ ρ x ≠ 0

/-! ### Gradient and normal -/

variable {ρ : E → ℝ} {x : E}

lemma fderiv_apply_eq_inner (ρ : E → ℝ) (x v : E) : fderiv ℝ ρ x v = ⟪∇ ρ x, v⟫ :=
  (inner_gradient_left).symm

lemma contDiffAt_gradient (h : ContDiffAt ℝ 2 ρ x) : ContDiffAt ℝ 1 (∇ ρ) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ ρ) x := h.fderiv_right (by norm_num [one_add_one_eq_two])
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x h1

lemma contDiffAt_normal (h : ContDiffAt ℝ 2 ρ x) (hx : ∇ ρ x ≠ 0) :
    ContDiffAt ℝ 1 (normal ρ) x :=
  (((contDiffAt_gradient h).norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul (contDiffAt_gradient h)

lemma norm_normal (hx : ∇ ρ x ≠ 0) : ‖normal ρ x‖ = 1 := by
  rw [normal, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

lemma gradient_eq_smul_normal (ρ : E → ℝ) (x : E) : ∇ ρ x = ‖∇ ρ x‖ • normal ρ x := by
  by_cases hx : ∇ ρ x = 0
  · simp [hx]
  · rw [normal, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

lemma inner_normal (ρ : E → ℝ) (x v : E) : ⟪normal ρ x, v⟫ = ‖∇ ρ x‖⁻¹ * ⟪∇ ρ x, v⟫ := by
  rw [normal, real_inner_smul_left]

lemma inner_normal_eq_zero (hx : ∇ ρ x ≠ 0) {v : E} : ⟪normal ρ x, v⟫ = 0 ↔ ⟪∇ ρ x, v⟫ = 0 := by
  rw [inner_normal, mul_eq_zero, inv_eq_zero, norm_eq_zero, or_iff_right hx]

lemma inner_gradient_normal (ρ : E → ℝ) (x : E) : ⟪∇ ρ x, normal ρ x⟫ = ‖∇ ρ x‖ := by
  by_cases hx : ∇ ρ x = 0
  · simp [hx]
  · rw [normal, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hx)]

lemma eventually_gradient_ne_zero (h : ContDiffAt ℝ 2 ρ x) (hx : ∇ ρ x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∇ ρ y ≠ 0 :=
  (contDiffAt_gradient h).continuousAt.eventually_ne hx

/-- The derivative of the unit normal is tangential. -/
lemma inner_normal_fderiv_normal (h : ContDiffAt ℝ 2 ρ x) (hx : ∇ ρ x ≠ 0) (v : E) :
    ⟪normal ρ x, fderiv ℝ (normal ρ) x v⟫ = 0 := by
  have h1 : HasFDerivAt (normal ρ) (fderiv ℝ (normal ρ) x) x :=
    ((contDiffAt_normal h hx).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := h1.norm_sq
  have h3 : (fun y => ‖normal ρ y‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [eventually_gradient_ne_zero h hx] with y hy
    rw [norm_normal hy, one_pow]
  have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasFDerivAt_const (1 : ℝ) x)
  have h5 := congrArg (fun L : E →L[ℝ] ℝ => L v) h4
  simpa using h5

/-- A unit vector is determined by its half space. -/
lemma unit_eq_of_halfspace {u n : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (h : ∀ v, ⟪n, v⟫ < 0 → ⟪u, v⟫ ≤ 0) : u = n := by
  by_contra hne
  have h1 : ⟪u, n⟫ < 1 := (inner_lt_one_iff_real_of_norm_eq_one hu hn).2 hne
  have h2 := h (u - n) (by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hn, real_inner_comm]; linarith)
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hu] at h2
  linarith

/-- Moving from a boundary point against the gradient enters the region. -/
lemma eventually_neg_of_inner_neg (h : DifferentiableAt ℝ ρ x) (h0 : ρ x = 0) {v : E}
    (hv : ⟪∇ ρ x, v⟫ < 0) : ∀ᶠ s : ℝ in 𝓝[>] 0, ρ (x + s • v) < 0 := by
  have h2 : HasDerivAt (fun s : ℝ => ρ (x + s • v)) ⟪∇ ρ x, v⟫ 0 := by
    have h3 : HasFDerivAt ρ (fderiv ℝ ρ x) (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact h.hasFDerivAt
    have h4 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h5 := h3.comp_hasDerivAt (0 : ℝ) h4
    rwa [fderiv_apply_eq_inner] at h5
  have h5 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (h2.hasDerivWithinAt (s := Ioi 0))
  filter_upwards [h5.eventually (gt_mem_nhds hv),
    (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0)] with s hs1 hs2
  have hs0 : (0 : ℝ) < s := hs2
  rw [slope_def_field, zero_smul, add_zero, h0, sub_zero, sub_zero, div_lt_iff₀ hs0,
    zero_mul] at hs1
  exact hs1

lemma tendsto_add_smul (x v : E) : Tendsto (fun s : ℝ => x + s • v) (𝓝[>] 0) (𝓝 x) := by
  have : ContinuousAt (fun s : ℝ => x + s • v) 0 := by fun_prop
  have h2 := this.tendsto
  simp only [zero_smul, add_zero] at h2
  exact h2.mono_left nhdsWithin_le_nhds

end Alexandrov

end

section

/-! # Part 3. Umbilic boundaries: the centre is locally constant -/

open Metric Set Filter Topology Module
open scoped Gradient RealInnerProductSpace

namespace Alexandrov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ρ : E → ℝ} {x₀ : E}

/-- Centre of curvature that belongs to the radius of curvature `R`. -/
noncomputable def curvatureCentre (ρ : E → ℝ) (R : ℝ) (x : E) : E := x - R • normal ρ x

/-- Data for the implicit function theorem: the level set of `ρ` through `x₀` is a graph over the
tangent plane at `x₀`. -/
noncomputable def graphData (h : ContDiffAt ℝ 2 ρ x₀) (hx : ∇ ρ x₀ ≠ 0) :
    ImplicitFunctionData ℝ E ℝ (ℝ ∙ ∇ ρ x₀)ᗮ where
  leftFun := ρ
  leftDeriv := fderiv ℝ ρ x₀
  rightFun := (ℝ ∙ ∇ ρ x₀)ᗮ.orthogonalProjectionOnto
  rightDeriv := (ℝ ∙ ∇ ρ x₀)ᗮ.orthogonalProjectionOnto
  pt := x₀
  hasStrictFDerivAt_leftFun := h.hasStrictFDerivAt_fderiv two_ne_zero
  hasStrictFDerivAt_rightFun := ((ℝ ∙ ∇ ρ x₀)ᗮ.orthogonalProjectionOnto).hasStrictFDerivAt
  range_leftDeriv := by
    rw [LinearMap.range_eq_top]
    intro t
    refine ⟨(t / ‖∇ ρ x₀‖ ^ 2) • ∇ ρ x₀, ?_⟩
    have h0 : ‖∇ ρ x₀‖ ≠ 0 := norm_ne_zero_iff.2 hx
    show fderiv ℝ ρ x₀ _ = t
    rw [fderiv_apply_eq_inner, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  range_rightDeriv := by
    rw [LinearMap.range_eq_top]
    exact fun v => ⟨v, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v⟩
  isCompl_ker := by
    have h1 : (fderiv ℝ ρ x₀).ker = (ℝ ∙ ∇ ρ x₀)ᗮ := by
      ext v
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      show fderiv ℝ ρ x₀ v = 0 ↔ _
      rw [fderiv_apply_eq_inner]
    have h2 : ((ℝ ∙ ∇ ρ x₀)ᗮ.orthogonalProjectionOnto).ker = (ℝ ∙ ∇ ρ x₀)ᗮᗮ :=
      Submodule.ker_orthogonalProjectionOnto
    rw [h1, h2]
    exact Submodule.isCompl_orthogonal _

/-- **The centre does not move along the boundary.** If the level set `{ρ = 0}` is umbilic near `x₀`
with radius of curvature `R`, then `c(x) = x - R N(x)` is constant on `{ρ = 0}` near `x₀`. -/
theorem centre_locally_const (h : ContDiffAt ℝ 2 ρ x₀) (h0 : ρ x₀ = 0) (hx : ∇ ρ x₀ ≠ 0) {R : ℝ}
    (hR : R ≠ 0) (hu : ∀ᶠ y in 𝓝 x₀, ρ y = 0 → ∀ v, ⟪∇ ρ y, v⟫ = 0 →
      fderiv ℝ (normal ρ) y v = R⁻¹ • v) :
    ∀ᶠ y in 𝓝 x₀, ρ y = 0 → curvatureCentre ρ R y = curvatureCentre ρ R x₀ := by
  set φ := graphData h hx with hφ
  set K := (ℝ ∙ ∇ ρ x₀)ᗮ with hK
  set P : E →L[ℝ] K := K.orthogonalProjectionOnto with hP
  set ψ : K → E := φ.implicitFunction 0 with hψ
  have hpt : φ.pt = x₀ := rfl
  have hlf : φ.leftFun = ρ := rfl
  have hrf : φ.rightFun = P := rfl
  have hlf0 : φ.leftFun φ.pt = 0 := h0
  -- `ψ` is `C²` near `P x₀`
  have hψc : ContDiffAt ℝ 2 ψ (P x₀) := by
    have h1 : ContDiffAt ℝ 2 φ.implicitFunction.uncurry (φ.prodFun φ.pt) :=
      φ.contDiffAt_implicitFunction h
        (K.orthogonalProjectionOnto.contDiff.contDiffAt) two_ne_zero
    have h2 : φ.prodFun φ.pt = ((0 : ℝ), P x₀) := by
      rw [ImplicitFunctionData.prodFun_apply, hlf0]; rfl
    rw [h2] at h1
    exact h1.comp (P x₀) (contDiffAt_const.prodMk contDiffAt_id)
  have hψ0 : ψ (P x₀) = x₀ := by
    have h1 := φ.implicitFunction_apply_image.self_of_nhds
    rwa [hlf0] at h1
  -- `ρ ∘ ψ = 0`
  have hρψ : ∀ᶠ u in 𝓝 (P x₀), ρ (ψ u) = 0 := by
    have h1 := φ.leftFun_implicitFunction
    have h2 : φ.prodFun φ.pt = ((0 : ℝ), P x₀) := by
      rw [ImplicitFunctionData.prodFun_apply, hlf0]; rfl
    rw [h2] at h1
    exact h1.curry_nhds.self_of_nhds
  have hψt : Tendsto ψ (𝓝 (P x₀)) (𝓝 x₀) := by
    have := hψc.continuousAt
    rwa [ContinuousAt, hψ0] at this
  -- the derivative of the centre vanishes
  have hev : ∀ᶠ u in 𝓝 (P x₀), HasFDerivAt (fun u => curvatureCentre ρ R (ψ u)) (0 : K →L[ℝ] E) u := by
    have a1 : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 ρ y := h.eventually (by simp)
    filter_upwards [hρψ.eventually_nhds, hψc.eventually (by simp), hψt.eventually a1,
      hψt.eventually hu, hψt.eventually (eventually_gradient_ne_zero h hx), hρψ]
      with u u1 u2 u3 u4 u5 u6
    have d1 : HasFDerivAt ψ (fderiv ℝ ψ u) u := (u2.differentiableAt two_ne_zero).hasFDerivAt
    have d2 : HasFDerivAt ρ (fderiv ℝ ρ (ψ u)) (ψ u) :=
      (u3.differentiableAt two_ne_zero).hasFDerivAt
    have d3 : HasFDerivAt (normal ρ) (fderiv ℝ (normal ρ) (ψ u)) (ψ u) :=
      ((contDiffAt_normal u3 u5).differentiableAt one_ne_zero).hasFDerivAt
    have d4 : (fderiv ℝ ρ (ψ u)).comp (fderiv ℝ ψ u) = 0 :=
      (d2.comp u d1).unique ((hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq u1)
    have d5 := d1.sub ((d3.comp u d1).const_smul R)
    refine d5.congr_fderiv ?_
    ext v
    have d6 : ⟪∇ ρ (ψ u), fderiv ℝ ψ u v⟫ = 0 := by
      rw [← fderiv_apply_eq_inner]
      exact congrArg (fun L : K →L[ℝ] ℝ => L v) d4
    have d7 := u4 u6 _ d6
    simp [d7, hR]
  -- so the centre is constant along `ψ`
  have hcψ : ∀ᶠ u in 𝓝 (P x₀), curvatureCentre ρ R (ψ u) = curvatureCentre ρ R x₀ := by
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
    filter_upwards [ball_mem_nhds (P x₀) hr] with u hu'
    have h1 := (convex_ball (P x₀) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun u => curvatureCentre ρ R (ψ u))
      (fun v hv => (hb v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hb v hv).hasFDerivWithinAt.fderivWithin
        (isOpen_ball.uniqueDiffWithinAt hv)) hu' (mem_ball_self hr)
    simpa only [hψ0] using h1
  have hPc : Tendsto P (𝓝 x₀) (𝓝 (P x₀)) := K.orthogonalProjectionOnto.continuous.continuousAt
  filter_upwards [φ.leftFun_eq_iff_implicitFunction, hPc.eventually hcψ] with y hy1 hy2 hy3
  have h1 : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun y) = y := hy1.1 (by rw [hlf0]; exact hy3)
  rw [hlf0] at h1
  rw [← hy2]
  exact congrArg _ h1.symm

end Alexandrov

end

section

open Metric Set Filter Topology Module
open scoped Gradient RealInnerProductSpace

namespace Alexandrov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ρ : E → ℝ} {x₀ : E}

lemma norm_sub_centre {R : ℝ} (hR : 0 < R) {x : E} (hx : ∇ ρ x ≠ 0) : ‖x - curvatureCentre ρ R x‖ = R := by
  rw [curvatureCentre, sub_sub_cancel, norm_smul, norm_normal hx, mul_one, Real.norm_eq_abs, abs_of_pos hR]

/-- Near a boundary point where the centre is locally constant the region `{ρ < 0}` coincides with
the ball about this centre, and its boundary with the sphere. -/
theorem region_eq_ball_near (h : ContDiffAt ℝ 2 ρ x₀) (h0 : ρ x₀ = 0) (hx : ∇ ρ x₀ ≠ 0) {R : ℝ}
    (hR : 0 < R) (hc : ∀ᶠ y in 𝓝 x₀, ρ y = 0 → curvatureCentre ρ R y = curvatureCentre ρ R x₀) :
    ∀ᶠ y in 𝓝 x₀, (ρ y < 0 ↔ ‖y - curvatureCentre ρ R x₀‖ < R) ∧ (ρ y = 0 ↔ ‖y - curvatureCentre ρ R x₀‖ = R) := by
  set n := normal ρ x₀ with hn
  set c₀ := curvatureCentre ρ R x₀ with hc₀
  set G := ‖∇ ρ x₀‖ with hG
  have hGpos : 0 < G := norm_pos_iff.2 hx
  have hn1 : ‖n‖ = 1 := norm_normal hx
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn1, one_pow]
  -- `ρ` increases along `n`, uniformly near `x₀`
  have hstrict : ∀ᶠ p : E × E in 𝓝 (x₀, x₀), ‖ρ p.1 - ρ p.2 - fderiv ℝ ρ x₀ (p.1 - p.2)‖ ≤
      G / 2 * ‖p.1 - p.2‖ :=
    (h.hasStrictFDerivAt_fderiv two_ne_zero).isLittleO.def (half_pos hGpos)
  have hcont : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 ρ y := h.eventually (by simp)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hstrict.curry_nhds.and (hc.and (hcont.and (eventually_gradient_ne_zero h hx)))))
  obtain ⟨r', hr', hb'⟩ := Metric.eventually_nhds_iff_ball.1 hstrict
  set δ := min (min r r' / 2) (R / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδR : δ ≤ R / 2 := min_le_right _ _
  have hδr : δ ≤ r / 2 := (min_le_left _ _).trans (by linarith [min_le_left r r'])
  have hδr' : δ ≤ r' / 2 := (min_le_left _ _).trans (by linarith [min_le_right r r'])
  have hmove : ∀ y ∈ ball x₀ δ, ∀ s : ℝ, |s| ≤ δ → dist (y + s • n) x₀ < 2 * δ := by
    intro y hy s hs
    have h1 : dist (y + s • n) y = |s| := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hn1, mul_one, Real.norm_eq_abs]
    calc dist (y + s • n) x₀ ≤ dist (y + s • n) y + dist y x₀ := dist_triangle _ _ _
      _ < 2 * δ := by rw [h1]; linarith [mem_ball.1 hy]
  have hincr : ∀ y ∈ ball x₀ δ, ∀ s : ℝ, |s| ≤ δ → |ρ (y + s • n) - ρ y - s * G| ≤ G / 2 * |s| := by
    intro y hy s hs
    have h1 := hb' (y + s • n, y) (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(hmove y hy s hs).trans_le (by linarith),
        (mem_ball.1 hy).trans_le (by linarith)⟩)
    simp only [add_sub_cancel_left] at h1
    rwa [fderiv_apply_eq_inner, real_inner_smul_right, inner_gradient_normal, norm_smul, hn1, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have hm : ∀ᶠ y in 𝓝 x₀, 3 / 4 * R < ⟪y - c₀, n⟫ := by
    have h1 : Tendsto (fun y => ⟪y - c₀, n⟫) (𝓝 x₀) (𝓝 ⟪x₀ - c₀, n⟫) :=
      (((continuous_id.sub continuous_const).inner continuous_const).tendsto x₀)
    have h2 : ⟪x₀ - c₀, n⟫ = R := by
      rw [hc₀, curvatureCentre, sub_sub_cancel, real_inner_smul_left, hnn, mul_one]
    rw [h2] at h1
    exact h1.eventually (lt_mem_nhds (by linarith))
  have hsmall : ∀ᶠ y in 𝓝 x₀, |ρ y| < δ * G / 2 := by
    have h1 : Tendsto (fun y => |ρ y|) (𝓝 x₀) (𝓝 0) := by
      have := h.continuousAt.abs
      rwa [ContinuousAt, h0, abs_zero] at this
    exact h1.eventually (gt_mem_nhds (by positivity))
  filter_upwards [ball_mem_nhds x₀ hδ0, hm, hsmall] with y hy hym hys
  -- the point of the boundary on the line `y + s n`
  have hcts : ContinuousOn (fun s : ℝ => ρ (y + s • n)) (Icc (-δ) δ) := by
    intro s hs
    have h1 := (hb (y + s • n) (mem_ball.2 ((hmove y hy s (abs_le.2 hs)).trans_le (by linarith)))).2.2.1
    have h2 : ContinuousAt (fun s : ℝ => y + s • n) s := by fun_prop
    exact (ContinuousAt.comp (f := fun s : ℝ => y + s • n) h1.continuousAt h2).continuousWithinAt
  have hlow : ρ (y + (-δ) • n) ≤ 0 := by
    have h1 := (abs_le.1 (hincr y hy (-δ) (by rw [abs_neg, abs_of_pos hδ0]))).2
    rw [abs_neg, abs_of_pos hδ0] at h1
    nlinarith [(abs_lt.1 hys).2]
  have hupp : 0 ≤ ρ (y + δ • n) := by
    have h1 := (abs_le.1 (hincr y hy δ (by rw [abs_of_pos hδ0]))).1
    rw [abs_of_pos hδ0] at h1
    nlinarith [(abs_lt.1 hys).1]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (by linarith) hcts ⟨hlow, hupp⟩
  have hs0' : ρ (y + s • n) = 0 := hs0
  have hsδ : |s| ≤ δ := abs_le.2 hs
  have hw := hb (y + s • n) (mem_ball.2 ((hmove y hy s hsδ).trans_le (by linarith)))
  have hRw : ‖y + s • n - c₀‖ = R := by
    rw [← hw.2.1 hs0']; exact norm_sub_centre hR hw.2.2.2
  have hRw2 : ‖y - c₀‖ ^ 2 + s * (2 * ⟪y - c₀, n⟫ + s) = R ^ 2 := by
    have h1 : y + s • n - c₀ = (y - c₀) + s • n := by abel
    rw [h1] at hRw
    rw [← hRw, norm_add_sq_real, real_inner_smul_right, norm_smul, hn1, Real.norm_eq_abs, mul_one,
      sq_abs]
    ring
  have hpos : 0 < 2 * ⟪y - c₀, n⟫ + s := by linarith [hs.1]
  have hρs := hincr y hy s hsδ
  rw [hs0', abs_le] at hρs
  have hnn' := norm_nonneg (y - c₀)
  rcases lt_trichotomy s 0 with hs1 | hs1 | hs1
  · -- outside
    rw [abs_of_neg hs1] at hρs
    have h1 : 0 < ρ y := by nlinarith [hρs.2]
    have h2 : R ^ 2 < ‖y - c₀‖ ^ 2 := by nlinarith [mul_neg_of_neg_of_pos hs1 hpos]
    have h3 : R < ‖y - c₀‖ := lt_of_pow_lt_pow_left₀ 2 hnn' h2
    exact ⟨⟨fun h => absurd h (not_lt.2 h1.le), fun h => absurd h (not_lt.2 h3.le)⟩,
      ⟨fun h => absurd h h1.ne', fun h => absurd h h3.ne'⟩⟩
  · -- on the boundary
    subst hs1
    have h1 : ρ y = 0 := by simpa using hs0'
    have h2 : ‖y - c₀‖ = R := by simpa using hRw
    rw [h1, h2]; simp
  · -- inside
    rw [abs_of_pos hs1] at hρs
    have h1 : ρ y < 0 := by nlinarith [hρs.1]
    have h2 : ‖y - c₀‖ ^ 2 < R ^ 2 := by nlinarith [mul_pos hs1 hpos]
    have h3 : ‖y - c₀‖ < R := lt_of_pow_lt_pow_left₀ 2 hR.le h2
    exact ⟨⟨fun _ => h3, fun _ => h1⟩, ⟨fun h => absurd h h1.ne, fun h => absurd h h3.ne⟩⟩

end Alexandrov

end

section

/-! # Part 4. From local balls to disjoint balls; the plane -/

open Metric Set Filter Topology Module
open scoped Gradient RealInnerProductSpace

namespace Alexandrov

section Global

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two spheres of equal radius `R` intersect if their centres are at most `2R` apart. -/
lemma exists_mem_two_spheres (hd : 2 ≤ finrank ℝ E) {a b : E} (hab : a ≠ b) {R : ℝ} (hR : 0 < R)
    (h : dist a b ≤ 2 * R) : ∃ z, ‖z - a‖ = R ∧ ‖z - b‖ = R := by
  have hrank : 1 < Module.rank ℝ E := by
    rw [← finrank_eq_rank]; exact_mod_cast hd
  have hS := isPreconnected_sphere hrank a R
  set L := ‖b - a‖ with hL
  have hL0 : 0 < L := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  have hLR : L ≤ 2 * R := by rwa [hL, ← dist_eq_norm, dist_comm]
  have hu : ‖(R / L) • (b - a)‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← hL, div_mul_cancel₀ _ hL0.ne']
  have hp : a + (R / L) • (b - a) ∈ sphere a R := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, hu]
  have hq : a - (R / L) • (b - a) ∈ sphere a R := by
    rw [mem_sphere_iff_norm, sub_sub_cancel_left, norm_neg, hu]
  have hf : ContinuousOn (fun z => ‖z - b‖) (sphere a R) := by fun_prop
  have h1 : ‖a + (R / L) • (b - a) - b‖ ≤ R := by
    have e : a + (R / L) • (b - a) - b = (R / L - 1) • (b - a) := by module
    rw [e, norm_smul, Real.norm_eq_abs, ← hL, ← abs_of_pos hL0, ← abs_mul, abs_of_pos hL0, sub_mul,
      div_mul_cancel₀ _ hL0.ne', one_mul, abs_le]
    constructor <;> linarith
  have h2 : R ≤ ‖a - (R / L) • (b - a) - b‖ := by
    have e : a - (R / L) • (b - a) - b = -((R / L + 1) • (b - a)) := by module
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs, ← hL, abs_of_pos (by positivity), add_mul,
      div_mul_cancel₀ _ hL0.ne', one_mul]
    linarith
  obtain ⟨z, hz, hz'⟩ := hS.intermediate_value hp hq hf ⟨h1, h2⟩
  exact ⟨z, mem_sphere_iff_norm.1 hz, hz'⟩

/-- **From local to global.** `Ω` is open and bounded in dimension at least two. Near each boundary
point `x` it coincides with the ball of radius `R` about `c x`, and `c` is locally constant on the
boundary. Then `Ω` is the union of finitely many balls of radius `R` whose closures are disjoint. -/
theorem balls_of_local_balls (hd : 2 ≤ finrank ℝ E) {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R) (c : E → E)
    (H : ∀ x ∈ frontier Ω, ∀ᶠ y in 𝓝 x, (y ∈ Ω ↔ ‖y - c x‖ < R) ∧
      (y ∈ frontier Ω ↔ ‖y - c x‖ = R) ∧ (y ∈ frontier Ω → c y = c x)) :
    ∃ (k : ℕ) (a : Fin k → E), (∀ i j, i ≠ j → 2 * R < dist (a i) (a j)) ∧ Ω = ⋃ i, ball (a i) R := by
  have hrank : 1 < Module.rank ℝ E := by
    rw [← finrank_eq_rank]; exact_mod_cast hd
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set Γ := frontier Ω with hΓ
  have hΓc : IsClosed Γ := isClosed_frontier
  have hΓK : IsCompact Γ :=
    isCompact_of_isClosed_isBounded hΓc (hb.closure.subset frontier_subset_closure)
  have hΩΓ : Disjoint Ω Γ := by
    rw [hΓ, ho.frontier_eq]; exact disjoint_sdiff_right
  have hself : ∀ x ∈ Γ, ‖x - c x‖ = R := fun x hx => (H x hx).self_of_nhds.2.1.1 hx
  -- the whole sphere about `c x` belongs to the boundary
  have C1 : ∀ x ∈ Γ, ∀ y, ‖y - c x‖ = R → y ∈ Γ ∧ c y = c x := by
    intro x hx
    have : PreconnectedSpace (sphere (c x) R) :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank (c x) R)
    set Z : Set (sphere (c x) R) := {y | (y : E) ∈ Γ ∧ c y = c x} with hZ
    have hZo : IsOpen Z := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨hy1, hy2⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually (H y hy1)] with z hz
      have h1 : (z : E) ∈ Γ := hz.2.1.2 (by rw [hy2]; exact mem_sphere_iff_norm.1 z.2)
      exact ⟨h1, (hz.2.2 h1).trans hy2⟩
    have hZc : IsClosed Z := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro y hy
      by_cases hy1 : (y : E) ∈ Γ
      · have hy2 : c y ≠ c x := fun h => hy ⟨hy1, h⟩
        filter_upwards [continuous_subtype_val.continuousAt.eventually (H y hy1)] with z hz hz'
        exact hy2 ((hz.2.2 hz'.1).symm.trans hz'.2)
      · filter_upwards [continuous_subtype_val.continuousAt.eventually
          (hΓc.isOpen_compl.mem_nhds hy1)] with z hz hz'
        exact hz hz'.1
    have hZu : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩
      ⟨⟨x, mem_sphere_iff_norm.2 (hself x hx)⟩, hx, rfl⟩
    intro y hy
    have : (⟨y, mem_sphere_iff_norm.2 hy⟩ : sphere (c x) R) ∈ Z := by rw [hZu]; trivial
    exact this
  -- finitely many centres
  have C2 : (c '' Γ).Finite := by
    obtain ⟨t, -, ht⟩ := hΓK.elim_nhds_subcover (fun x => {y | y ∈ Γ → c y = c x})
      (fun x hx => (H x hx).mono fun y hy => hy.2.2)
    refine (t.finite_toSet.image c).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
    exact ⟨x, hx, (hxy hy).symm⟩
  -- the balls are disjoint
  have C3 : ∀ a ∈ c '' Γ, ∀ b ∈ c '' Γ, a ≠ b → 2 * R < dist a b := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hab
    by_contra h
    obtain ⟨z, hz1, hz2⟩ := exists_mem_two_spheres hd hab hR (not_lt.1 h)
    exact hab ((C1 x hx z hz1).2.symm.trans (C1 y hy z hz2).2)
  have C4 : ∀ a ∈ c '' Γ, Disjoint (ball a R) Γ := by
    intro a ha
    rw [Set.disjoint_left]
    intro z hz hzΓ
    have h1 := hself z hzΓ
    by_cases hab : a = c z
    · rw [mem_ball_iff_norm, hab, h1] at hz
      exact lt_irrefl _ hz
    · have h2 := C3 a ha (c z) ⟨z, hzΓ, rfl⟩ hab
      have h3 := dist_triangle_left a (c z) z
      rw [mem_ball] at hz
      rw [← dist_eq_norm] at h1
      linarith
  have C5 : ∀ a ∈ c '' Γ, ball a R ⊆ Ω := by
    rintro a ⟨x, hx, rfl⟩
    have hx' : x ∈ closure Ω := frontier_subset_closure hx
    obtain ⟨y, hy1, hy2⟩ := (mem_closure_iff_frequently.1 hx').and_eventually (H x hx) |>.exists
    refine (convex_ball (c x) R).isPreconnected.subset_left_of_subset_union ho
      isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure) ?_
      ⟨y, mem_ball_iff_norm.2 (hy2.1.1 hy1), hy1⟩
    intro z hz
    by_cases h1 : z ∈ closure Ω
    · left
      by_contra h2
      refine Set.disjoint_left.1 (C4 (c x) ⟨x, hx, rfl⟩) hz ?_
      rw [hΓ, ho.frontier_eq]; exact ⟨h1, h2⟩
    · exact Or.inr h1
  have C6 : Ω ⊆ ⋃ a ∈ c '' Γ, ball a R := by
    set Ω' := Ω \ ⋃ a ∈ c '' Γ, ball a R with hΩ'
    have hcl : IsClosed Ω' := by
      refine isClosed_of_closure_subset fun y hy => ?_
      have hyΩ : y ∈ closure Ω := closure_mono sdiff_subset hy
      have hyb : y ∉ ⋃ a ∈ c '' Γ, ball a R := by
        intro h1
        have h2 : IsOpen (⋃ a ∈ c '' Γ, ball a R) := isOpen_biUnion fun _ _ => isOpen_ball
        obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hy _ h2 h1
        exact hz2.2 hz1
      refine ⟨?_, hyb⟩
      by_contra hyn
      have hyΓ : y ∈ Γ := by rw [hΓ, ho.frontier_eq]; exact ⟨hyΩ, hyn⟩
      obtain ⟨z, hz1, hz2⟩ :=
        (mem_closure_iff_frequently.1 hy).and_eventually (H y hyΓ) |>.exists
      exact hz1.2 (mem_iUnion₂.2 ⟨c y, ⟨y, hyΓ, rfl⟩, mem_ball_iff_norm.2 (hz2.1.1 hz1.1)⟩)
    have hop : IsOpen Ω' := by
      have h1 : Ω' = Ω ∩ ⋂ a ∈ c '' Γ, (closedBall a R)ᶜ := by
        ext y
        simp only [hΩ', Set.mem_sdiff, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff,
          exists_prop, not_exists, not_and]
        refine and_congr_right fun hy => forall₂_congr fun a ha => ?_
        rw [mem_ball, mem_closedBall, not_lt, not_le]
        refine ⟨fun h => lt_of_le_of_ne h fun h' => ?_, le_of_lt⟩
        obtain ⟨x, hx, rfl⟩ := ha
        exact Set.disjoint_left.1 hΩΓ hy (C1 x hx y (by rw [← dist_eq_norm]; exact h'.symm)).1
      rw [h1]
      exact ho.inter (C2.isOpen_biInter fun a _ => isClosed_closedBall.isOpen_compl)
    rcases isClopen_iff.1 ⟨hcl, hop⟩ with h | h
    · exact sdiff_eq_empty.1 h
    · exact absurd (hb.subset (h ▸ sdiff_subset : univ ⊆ Ω)) (NormedSpace.unbounded_univ ℝ E)
  -- enumeration of the centres
  obtain ⟨k, e⟩ := Finite.exists_equiv_fin (c '' Γ) (h := C2.to_subtype)
  obtain ⟨e⟩ := e
  refine ⟨k, fun i => (e.symm i : E), fun i j hij => ?_, ?_⟩
  · exact C3 _ (e.symm i).2 _ (e.symm j).2 fun h => hij (e.symm.injective (Subtype.ext h))
  · refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun i => C5 _ (e.symm i).2)
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (C6 hy)
    exact mem_iUnion.2 ⟨e ⟨a, ha⟩, by simpa using hya⟩

end Global

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ρ : E → ℝ}

/-- The boundary of `{ρ < 0}` is `{ρ = 0}`. -/
lemma frontier_eq (hρ : IsDefining ρ) : frontier {x | ρ x < 0} = {x | ρ x = 0} := by
  have hc : Continuous ρ := hρ.contDiff.continuous
  have ho : IsOpen {x | ρ x < 0} := isOpen_lt hc continuous_const
  refine Subset.antisymm (frontier_lt_subset_eq hc continuous_const) fun x hx => ?_
  rw [ho.frontier_eq]
  refine ⟨?_, by simp only [mem_ofPred_eq] at hx ⊢; rw [hx]; exact lt_irrefl _⟩
  by_contra hx1
  have h1 : IsLocalMin ρ x := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx1] with y hy
    rw [show ρ x = 0 from hx]
    exact not_lt.1 fun h => hy (subset_closure h)
  refine hρ.regular x hx ?_
  rw [gradient, h1.fderiv_eq_zero, map_zero]

/-- **Umbilic boundary, every dimension `d ≥ 2`.** If `A v = v / R` for all tangent vectors at all
boundary points, `A` the derivative of the unit normal, then `{ρ < 0}` is a union of finitely many
balls of radius `R` whose closures are disjoint. -/
theorem balls_of_umbilic [FiniteDimensional ℝ E] (hd : 2 ≤ finrank ℝ E) (hρ : IsDefining ρ)
    {R : ℝ} (hR : 0 < R)
    (hu : ∀ x, ρ x = 0 → ∀ v, ⟪∇ ρ x, v⟫ = 0 → fderiv ℝ (normal ρ) x v = R⁻¹ • v) :
    ∃ (k : ℕ) (a : Fin k → E), (∀ i j, i ≠ j → 2 * R < dist (a i) (a j)) ∧
      {x | ρ x < 0} = ⋃ i, ball (a i) R := by
  refine balls_of_local_balls hd (isOpen_lt hρ.contDiff.continuous continuous_const) hρ.bounded hR
    (curvatureCentre ρ R) fun x hx => ?_
  rw [frontier_eq hρ] at hx ⊢
  have hx0 : ρ x = 0 := hx
  have hc := centre_locally_const hρ.contDiff.contDiffAt hx0 (hρ.regular x hx0) hR.ne'
    (Eventually.of_forall hu)
  filter_upwards [hc, region_eq_ball_near hρ.contDiff.contDiffAt hx0 (hρ.regular x hx0) hR hc]
    with y hy1 hy2
  exact ⟨hy2.1, hy2.2, hy1⟩

/-- In the plane every point of the boundary is umbilic: the curvature of the boundary curve is the
divergence of the normal. -/
lemma umbilic_of_finrank_two (hd : finrank ℝ E = 2) {x : E} (h : ContDiffAt ℝ 2 ρ x)
    (hx : ∇ ρ x ≠ 0) {v : E} (hv : ⟪∇ ρ x, v⟫ = 0) :
    fderiv ℝ (normal ρ) x v = meanCurvature ρ x • v := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  by_cases hv0 : v = 0
  · simp [hv0]
  set n := normal ρ x with hn
  set A := fderiv ℝ (normal ρ) x with hA
  set u := ‖v‖⁻¹ • v with hu
  have hn1 : ‖n‖ = 1 := norm_normal hx
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  have hnu : ⟪n, u⟫ = 0 := by
    rw [hu, real_inner_smul_right, (inner_normal_eq_zero hx).2 hv, mul_zero]
  have hon : Orthonormal ℝ ![n, u] := by
    rw [orthonormal_vecCons_iff]
    refine ⟨hn1, fun i => ?_, ?_⟩
    · fin_cases i; simpa using hnu
    · exact ⟨fun i => by fin_cases i; simpa using hu1, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hcard : Fintype.card (Fin 2) = finrank ℝ E := by simp [hd]
  set b : OrthonormalBasis (Fin 2) ℝ E := OrthonormalBasis.mk hon
    (by
      have := (basisOfOrthonormalOfCardEqFinrank hon hcard).span_eq
      rw [coe_basisOfOrthonormalOfCardEqFinrank] at this
      exact this.ge) with hb
  have hb0 : b 0 = n := by simp [hb]
  have hb1 : b 1 = u := by simp [hb]
  have hAn : ∀ w, ⟪n, A w⟫ = 0 := inner_normal_fderiv_normal h hx
  have htr : meanCurvature ρ x = ⟪u, A u⟫ := by
    rw [meanCurvature, LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two, hb0, hb1]
    show ⟪n, A n⟫ + ⟪u, A u⟫ = _
    rw [hAn, zero_add]
  have hAu : A u = ⟪u, A u⟫ • u := by
    have h1 := b.sum_repr' (A u)
    rw [Fin.sum_univ_two, hb0, hb1, hAn, zero_smul, zero_add] at h1
    exact h1.symm
  have hvu : v = ‖v‖ • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), one_smul]
  rw [htr]
  calc A v = A (‖v‖ • u) := by rw [← hvu]
    _ = ⟪u, A u⟫ • v := by rw [map_smul, hAu, smul_comm, ← hvu, ← hAu]

/-- **Alexandrov's theorem in the plane**, elementary proof. A bounded region `{ρ < 0}` of the plane with boundary of class `C²`
whose curvature is `1/R` everywhere is a union of finitely many discs of radius `R` whose closures
are disjoint. -/
theorem alexandrov_plane (hd : finrank ℝ E = 2) (hρ : IsDefining ρ) {R : ℝ} (hR : 0 < R)
    (hH : ∀ x, ρ x = 0 → meanCurvature ρ x = 1 / R) :
    ∃ (k : ℕ) (a : Fin k → E), (∀ i j, i ≠ j → 2 * R < dist (a i) (a j)) ∧
      {x | ρ x < 0} = ⋃ i, ball (a i) R := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  refine balls_of_umbilic hd.ge hρ hR fun x hx v hv => ?_
  rw [umbilic_of_finrank_two hd hρ.contDiff.contDiffAt (hρ.regular x hx) hv, hH x hx, one_div]

end Alexandrov

end

section

/-! # Part 5. Shape operator and determinant -/

open Metric Set Filter Topology Module
open scoped Gradient RealInnerProductSpace

namespace Alexandrov

section Shape

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ρ : E → ℝ} {x : E}

/-- The second derivative of `ρ` is symmetric. -/
lemma hessian_symm (h : ContDiffAt ℝ 2 ρ x) (u v : E) :
    ⟪fderiv ℝ (∇ ρ) x u, v⟫ = ⟪u, fderiv ℝ (∇ ρ) x v⟫ := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ ρ) x :=
    (h.fderiv_right (m := 1) (by norm_num [one_add_one_eq_two])).differentiableAt one_ne_zero
  have h0 : DifferentiableAt ℝ (∇ ρ) x := (contDiffAt_gradient h).differentiableAt one_ne_zero
  have h2 : ∀ u v, ⟪fderiv ℝ (∇ ρ) x u, v⟫ = fderiv ℝ (fderiv ℝ ρ) x u v := by
    intro u v
    have h3 : HasFDerivAt (fun y => ⟪∇ ρ y, v⟫) (((innerSL ℝ).flip v).comp (fderiv ℝ (∇ ρ) x)) x :=
      ((innerSL ℝ).flip v).hasFDerivAt.comp x h0.hasFDerivAt
    have h4 : HasFDerivAt (fun y => ⟪∇ ρ y, v⟫)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ ρ) x)) x := by
      have h5 : (fun y => ⟪∇ ρ y, v⟫) = fun y => fderiv ℝ ρ y v :=
        funext fun y => (fderiv_apply_eq_inner ρ y v).symm
      rw [h5]
      exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x h1.hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] ℝ => L u) (h3.unique h4)
  have h3 : IsSymmSndFDerivAt ℝ ρ x := h.isSymmSndFDerivAt (by simp)
  rw [h2, real_inner_comm, h2]
  exact h3 u v

/-- `D N = |∇ρ|⁻¹ (1 - N ⊗ N) Hess ρ` and `D |∇ρ| = ⟨N, Hess ρ ·⟩`. -/
lemma fderiv_normal_apply (h : ContDiffAt ℝ 2 ρ x) (hx : ∇ ρ x ≠ 0) (v : E) :
    fderiv ℝ (normal ρ) x v =
      ‖∇ ρ x‖⁻¹ • (fderiv ℝ (∇ ρ) x v - ⟪normal ρ x, fderiv ℝ (∇ ρ) x v⟫ • normal ρ x) ∧
    fderiv ℝ (fun y => ‖∇ ρ y‖) x v = ⟪normal ρ x, fderiv ℝ (∇ ρ) x v⟫ := by
  have h1 : DifferentiableAt ℝ (normal ρ) x := (contDiffAt_normal h hx).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fun y => ‖∇ ρ y‖) x :=
    ((contDiffAt_gradient h).norm ℝ hx).differentiableAt one_ne_zero
  have h3 : ∇ ρ = (fun y => ‖∇ ρ y‖) • normal ρ := funext fun y => gradient_eq_smul_normal ρ y
  have h4 : HasFDerivAt (∇ ρ) (‖∇ ρ x‖ • fderiv ℝ (normal ρ) x +
      (fderiv ℝ (fun y => ‖∇ ρ y‖) x).smulRight (normal ρ x)) x := by
    have := h2.hasFDerivAt.smul h1.hasFDerivAt
    rwa [← h3] at this
  have h5 : fderiv ℝ (∇ ρ) x v = ‖∇ ρ x‖ • fderiv ℝ (normal ρ) x v +
      fderiv ℝ (fun y => ‖∇ ρ y‖) x v • normal ρ x := by
    rw [h4.fderiv]; simp
  have h6 : ⟪normal ρ x, fderiv ℝ (∇ ρ) x v⟫ = fderiv ℝ (fun y => ‖∇ ρ y‖) x v := by
    rw [h5, inner_add_right, real_inner_smul_right, inner_normal_fderiv_normal h hx,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_normal hx]
    ring
  refine ⟨?_, h6.symm⟩
  rw [h6, h5, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

/-- The shape operator is symmetric on the tangent plane. -/
lemma shape_symm (h : ContDiffAt ℝ 2 ρ x) (hx : ∇ ρ x ≠ 0) {u v : E} (hu : ⟪normal ρ x, u⟫ = 0)
    (hv : ⟪normal ρ x, v⟫ = 0) :
    ⟪fderiv ℝ (normal ρ) x u, v⟫ = ⟪u, fderiv ℝ (normal ρ) x v⟫ := by
  have hu' : ⟪u, normal ρ x⟫ = 0 := by rw [real_inner_comm]; exact hu
  rw [(fderiv_normal_apply h hx u).1, (fderiv_normal_apply h hx v).1, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hv, hu', hessian_symm h u v, mul_zero, mul_zero]

/-- Second fundamental form and second derivative. -/
lemma inner_fderiv_normal (h : ContDiffAt ℝ 2 ρ x) (hx : ∇ ρ x ≠ 0) {v : E}
    (hv : ⟪normal ρ x, v⟫ = 0) :
    ⟪fderiv ℝ (normal ρ) x v, v⟫ = ‖∇ ρ x‖⁻¹ * ⟪fderiv ℝ (∇ ρ) x v, v⟫ := by
  rw [(fderiv_normal_apply h hx v).1, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hv,
    mul_zero, sub_zero]

end Shape

section Det

/-- Arithmetic-geometric mean with the case of equality. -/
lemma prod_le_mean_pow {m : ℕ} (hm : 0 < m) (l : Fin m → ℝ) (hl : ∀ i, 0 ≤ l i) :
    ∏ i, l i ≤ ((∑ i, l i) / m) ^ m ∧
      (∏ i, l i = ((∑ i, l i) / m) ^ m → ∀ i, l i = (∑ i, l i) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set μ := (∑ i, l i) / m with hμ
  have hs : ∑ i, l i = m * μ := by rw [hμ]; field_simp
  have hμ0 : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun i _ => hl i) hm'.le
  rcases hμ0.eq_or_lt with h0 | h0
  · have h1 : ∀ i, l i = 0 := by
      have h2 : ∑ i, l i = 0 := by rw [hs, ← h0, mul_zero]
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hl i).1 h2 i (Finset.mem_univ i)
    refine ⟨?_, fun _ i => by rw [h1 i, ← h0]⟩
    rw [← h0, zero_pow hm.ne', Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) (h1 _)]
  · have h1 : ∏ i, Real.exp (l i / μ - 1) = 1 := by
      rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.sum_div, hs]
      simp [h0.ne']
    have h2 : ∀ i, l i / μ ≤ Real.exp (l i / μ - 1) := fun i => by
      have := Real.add_one_le_exp (l i / μ - 1); linarith
    have h3 : ∏ i, l i / μ = (∏ i, l i) / μ ^ m := by
      rw [Finset.prod_div_distrib]; simp
    have h4 : ∏ i, l i / μ ≤ 1 := by
      rw [← h1]; exact Finset.prod_le_prod₀ (fun i _ => div_nonneg (hl i) h0.le) fun i _ => h2 i
    refine ⟨?_, fun he => ?_⟩
    · rwa [h3, div_le_one (pow_pos h0 m)] at h4
    · by_contra hne
      push Not at hne
      obtain ⟨j, hj⟩ := hne
      have h5 : ∏ i, l i / μ = 1 := by rw [h3, he, div_self (pow_pos h0 m).ne']
      have h6 : ∀ i, 0 < l i / μ := by
        intro i
        refine lt_of_le_of_ne (div_nonneg (hl i) h0.le) fun h => ?_
        rw [Finset.prod_eq_zero (Finset.mem_univ i) h.symm] at h5
        exact zero_ne_one h5
      have h7 : ∏ i, l i / μ < ∏ i, Real.exp (l i / μ - 1) := by
        refine Finset.prod_lt_prod₀ (fun i _ => h6 i) (fun i _ => h2 i) ⟨j, Finset.mem_univ j, ?_⟩
        have h8 : l j / μ - 1 ≠ 0 := by
          intro h9
          exact hj ((div_eq_one_iff_eq h0.ne').1 (by linarith))
        have := Real.add_one_lt_exp h8
        linarith
      rw [h1, h5] at h7
      exact lt_irrefl _ h7

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For a symmetric operator `T ≥ 0` in dimension `m`: `0 ≤ det T ≤ (tr T / m)^m`, with equality only
for multiples of the identity. -/
lemma det_le_trace_pow {m : ℕ} (hm : finrank ℝ V = m) (hm0 : 0 < m) {T : V →ₗ[ℝ] V}
    (hT : T.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪T v, v⟫) :
    0 ≤ T.det ∧ T.det ≤ (LinearMap.trace ℝ V T / m) ^ m ∧ 0 ≤ LinearMap.trace ℝ V T / m ∧
      (T.det = (LinearMap.trace ℝ V T / m) ^ m → ∀ v, T v = (LinearMap.trace ℝ V T / m) • v) := by
  have h1 : T.det = ∏ i, hT.eigenvalues hm i := by
    simpa using hT.det_eq_prod_eigenvalues hm
  have h2 : LinearMap.trace ℝ V T = ∑ i, hT.eigenvalues hm i := by
    simpa using hT.trace_eq_sum_eigenvalues hm
  have h3 : ∀ i, 0 ≤ hT.eigenvalues hm i := by
    intro i
    have h4 := hp (hT.eigenvectorBasis hm i)
    rw [hT.apply_eigenvectorBasis hm i] at h4
    simpa [real_inner_smul_left] using h4
  obtain ⟨h5, h6⟩ := prod_le_mean_pow hm0 _ h3
  rw [h1, h2]
  refine ⟨Finset.prod_nonneg fun i _ => h3 i, h5,
    div_nonneg (Finset.sum_nonneg fun i _ => h3 i) (Nat.cast_nonneg m), fun he v => ?_⟩
  have h7 := h6 he
  have h8 : T = ((∑ i, hT.eigenvalues hm i) / m) • (LinearMap.id : V →ₗ[ℝ] V) := by
    refine (hT.eigenvectorBasis hm).toBasis.ext fun i => ?_
    rw [OrthonormalBasis.coe_toBasis, hT.apply_eigenvectorBasis hm i, h7 i]
    simp
  conv_lhs => rw [h8]
  simp

/-- **Determinant of `1 - t A`** for an operator `A` with range in `n^⊥`, symmetric there, such that
`1 - t A ≥ 0` on `n^⊥`: with `H = tr A` and `m = d - 1`, `0 ≤ det (1 - t A) ≤ (1 - t H / m)^m`, and
for `t > 0` equality holds only if `A = (H / m)` on `n^⊥`. -/
theorem det_one_sub_le {m : ℕ} (hd : finrank ℝ V = m + 1) (hm : 0 < m) {n : V} (hn : ‖n‖ = 1)
    {A : V →L[ℝ] V} (hA : ∀ v, ⟪n, A v⟫ = 0)
    (hs : ∀ u v, ⟪n, u⟫ = 0 → ⟪n, v⟫ = 0 → ⟪A u, v⟫ = ⟪u, A v⟫) {t : ℝ}
    (hp : ∀ v, ⟪n, v⟫ = 0 → t * ⟪A v, v⟫ ≤ ‖v‖ ^ 2) :
    0 ≤ (1 - t • A).det ∧ (1 - t • A).det ≤ (1 - t * LinearMap.trace ℝ V A / m) ^ m ∧
      0 ≤ 1 - t * LinearMap.trace ℝ V A / m ∧
      (0 < t → (1 - t • A).det = (1 - t * LinearMap.trace ℝ V A / m) ^ m →
        ∀ v, ⟪n, v⟫ = 0 → A v = (LinearMap.trace ℝ V A / m) • v) := by
  set K : Submodule ℝ V := (ℝ ∙ n)ᗮ with hK
  have hmem : ∀ v, v ∈ K ↔ ⟪n, v⟫ = 0 := fun v => Submodule.mem_orthogonal_singleton_iff_inner_right
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hKd : finrank ℝ K = m := by
    have : Fact (finrank ℝ V = m + 1) := ⟨hd⟩
    exact Submodule.finrank_orthogonal_span_singleton hn0
  set e : V →ₗ[ℝ] V := ((1 - t • A : V →L[ℝ] V) : V →ₗ[ℝ] V) with he
  have heapp : ∀ v, e v = v - t • A v := fun v => rfl
  have hAK : ∀ v, (A : V →ₗ[ℝ] V) v ∈ K := fun v => (hmem _).2 (hA v)
  have heK : K ≤ K.comap e := fun v hv => by
    rw [Submodule.mem_comap, heapp]
    exact K.sub_mem hv (K.smul_mem t (hAK v))
  -- the determinant is that of the restriction to the tangent plane
  have hdet : (1 - t • A).det = (e.restrict heK).det := by
    have h1 : e.det = (e.restrict heK).det * (K.mapQ K e heK).det :=
      LinearMap.det_eq_det_mul_det K e heK
    have h2 : K.mapQ K e heK = LinearMap.id := by
      refine LinearMap.ext fun q => ?_
      obtain ⟨v, rfl⟩ := K.mkQ_surjective q
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.eq,
        heapp, sub_sub_cancel_left]
      exact K.neg_mem (K.smul_mem t (hAK v))
    rw [h2, LinearMap.det_id, mul_one] at h1
    exact h1
  -- and so is the trace of `A`
  set S : K →ₗ[ℝ] K := (A : V →ₗ[ℝ] V).restrict (fun v _ => hAK v) with hS
  have htrS : LinearMap.trace ℝ K S = LinearMap.trace ℝ V A :=
    LinearMap.trace_restrict_eq_of_forall_mem K _ hAK
  have heS : e.restrict heK = LinearMap.id - t • S := by
    ext v; simp [heapp, hS]
  have htr : LinearMap.trace ℝ K (e.restrict heK) / m = 1 - t * LinearMap.trace ℝ V A / m := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [heS, map_sub, map_smul, htrS, LinearMap.trace_id, hKd, smul_eq_mul]
    field_simp
  have hsym : (e.restrict heK).IsSymmetric := by
    intro u v
    have h1 := hs u v ((hmem _).1 u.2) ((hmem _).1 v.2)
    show ⟪(e u : V), (v : V)⟫ = ⟪(u : V), e v⟫
    rw [heapp, heapp, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h1]
  have hpos : ∀ v : K, 0 ≤ ⟪e.restrict heK v, v⟫ := by
    intro v
    show 0 ≤ ⟪(e v : V), (v : V)⟫
    rw [heapp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hp v ((hmem _).1 v.2)]
  obtain ⟨h1, h2, h3, h4⟩ := det_le_trace_pow hKd hm hsym hpos
  rw [htr] at h2 h3 h4
  rw [hdet]
  refine ⟨h1, h2, h3, fun ht heq v hv => ?_⟩
  have h5 := congrArg (fun w : K => (w : V)) (h4 heq ⟨v, (hmem v).2 hv⟩)
  have h6 : v - t • A v = (1 - t * LinearMap.trace ℝ V A / m) • v := by
    simpa [heapp] using h5
  have h7 : t • A v = t • ((LinearMap.trace ℝ V A / m) • v) := by
    rw [smul_smul, ← sub_eq_zero]
    have h8 : t • A v = v - (1 - t * LinearMap.trace ℝ V A / m) • v := by rw [← h6]; abel
    rw [h8, sub_smul, one_smul, mul_div_assoc]; abel
  exact smul_right_injective V ht.ne' h7

end Det

end Alexandrov

end

section

/-! # Part 6. Covering by inner normals -/

open Metric Set Filter Topology Module
open scoped Gradient RealInnerProductSpace

namespace Alexandrov

/-! ### The map `Θ(w, t) = (w - t N(w), ρ(w))` -/

section Theta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ρ : E → ℝ}

/-- `Θ(w, t) = (w - t N(w), ρ(w))`: start at `w` on the level set `{ρ = ρ(w)}` and go the distance
`t` along the inner normal. -/
noncomputable def theta (ρ : E → ℝ) (p : E × ℝ) : E × ℝ := (p.1 - p.2 • normal ρ p.1, ρ p.1)

/-- The derivative of `Θ`. -/
noncomputable def dtheta (ρ : E → ℝ) (p : E × ℝ) : E × ℝ →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.fst ℝ E ℝ - (p.2 • (fderiv ℝ (normal ρ) p.1).comp (ContinuousLinearMap.fst ℝ E ℝ)
    + (ContinuousLinearMap.snd ℝ E ℝ).smulRight (normal ρ p.1))).prod
    ((fderiv ℝ ρ p.1).comp (ContinuousLinearMap.fst ℝ E ℝ))

lemma contDiffAt_theta {p : E × ℝ} (h : ContDiffAt ℝ 2 ρ p.1) (hx : ∇ ρ p.1 ≠ 0) :
    ContDiffAt ℝ 1 (theta ρ) p := by
  have h1 : ContDiffAt ℝ 1 (fun q : E × ℝ => normal ρ q.1) p :=
    (contDiffAt_normal h hx).comp p contDiffAt_fst
  have h2 : ContDiffAt ℝ 1 (fun q : E × ℝ => ρ q.1) p :=
    (h.of_le (by norm_num)).comp p contDiffAt_fst
  exact (contDiffAt_fst.sub (contDiffAt_snd.smul h1)).prodMk h2

lemma hasFDerivAt_theta {p : E × ℝ} (h : ContDiffAt ℝ 2 ρ p.1) (hx : ∇ ρ p.1 ≠ 0) :
    HasFDerivAt (theta ρ) (dtheta ρ p) p := by
  have h1 : HasFDerivAt (fun q : E × ℝ => normal ρ q.1)
      ((fderiv ℝ (normal ρ) p.1).comp (ContinuousLinearMap.fst ℝ E ℝ)) p :=
    ((contDiffAt_normal h hx).differentiableAt one_ne_zero).hasFDerivAt.comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : E × ℝ => ρ q.1)
      ((fderiv ℝ ρ p.1).comp (ContinuousLinearMap.fst ℝ E ℝ)) p :=
    (h.differentiableAt two_ne_zero).hasFDerivAt.comp p hasFDerivAt_fst
  exact (hasFDerivAt_fst.sub (hasFDerivAt_snd.smul h1)).prodMk h2

/-- The Jacobian of `Θ` is `|∇ρ| det (1 - t A)`. -/
lemma det_dtheta [FiniteDimensional ℝ E] {p : E × ℝ} (h : ContDiffAt ℝ 2 ρ p.1)
    (hx : ∇ ρ p.1 ≠ 0) :
    (dtheta ρ p).det = ‖∇ ρ p.1‖ * (1 - p.2 • fderiv ℝ (normal ρ) p.1).det := by
  set n := normal ρ p.1 with hn
  set A := fderiv ℝ (normal ρ) p.1 with hA
  set G := ‖∇ ρ p.1‖ with hG
  have hn1 : ‖n‖ = 1 := norm_normal hx
  have hAn : ∀ v, ⟪n, A v⟫ = 0 := inner_normal_fderiv_normal h hx
  -- factorisation in two transvections and `(1 - t A) × 1`
  let f₁ : Dual ℝ (E × ℝ) := -LinearMap.snd ℝ E ℝ
  let f₂ : Dual ℝ (E × ℝ) := G • ((innerSL ℝ n : E →ₗ[ℝ] ℝ).comp (LinearMap.fst ℝ E ℝ)) +
    (G - 1) • LinearMap.snd ℝ E ℝ
  let M : E →ₗ[ℝ] E := ((1 - p.2 • A : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have h1 : (dtheta ρ p : E × ℝ →ₗ[ℝ] E × ℝ) =
      (LinearMap.transvection f₂ ((0 : E), (1 : ℝ))).comp
        ((LinearMap.transvection f₁ (n, (0 : ℝ))).comp (M.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))) := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨v, s⟩ := q
    have e1 : (dtheta ρ p : E × ℝ →ₗ[ℝ] E × ℝ) (v, s) =
        (v - (p.2 • A v + s • n), G * ⟪n, v⟫) := by
      show (v - (p.2 • A v + s • n), fderiv ℝ ρ p.1 v) = _
      rw [fderiv_apply_eq_inner, gradient_eq_smul_normal, real_inner_smul_left]
    have e2 : M v = v - p.2 • A v := rfl
    rw [e1]
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
      LinearMap.transvection.apply, e2]
    refine Prod.ext ?_ ?_
    · simp [f₁, f₂]; abel
    · simp [f₁, f₂, inner_sub_right, inner_add_right, real_inner_smul_right, hAn, hn1]
      ring
  rw [ContinuousLinearMap.det, h1, LinearMap.det_comp, LinearMap.det_comp, LinearMap.transvection.det,
    LinearMap.transvection.det, LinearMap.det_prodMap, LinearMap.det_id]
  simp [f₁, f₂, M, ContinuousLinearMap.det]

/-- `Θ` is open at the points where its Jacobian does not vanish. -/
lemma theta_image_mem_nhds [FiniteDimensional ℝ E] {p : E × ℝ} (h : ContDiffAt ℝ 2 ρ p.1)
    (hx : ∇ ρ p.1 ≠ 0) (hdet : (1 - p.2 • fderiv ℝ (normal ρ) p.1).det ≠ 0) {S : Set (E × ℝ)}
    (hS : S ∈ 𝓝 p) : theta ρ '' S ∈ 𝓝 (theta ρ p) := by
  have h1 : (dtheta ρ p).det ≠ 0 := by
    rw [det_dtheta h hx]; exact mul_ne_zero (norm_ne_zero_iff.2 hx) hdet
  have h2 : HasStrictFDerivAt (theta ρ)
      ((dtheta ρ p).toContinuousLinearEquivOfDetNeZero h1 : E × ℝ →L[ℝ] E × ℝ) p := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (contDiffAt_theta h hx).hasStrictFDerivAt (hasFDerivAt_theta h hx) one_ne_zero
  rw [← h2.map_nhds_eq_of_equiv]
  exact image_mem_map hS

end Theta

/-! ### Nearest points -/

section Nearest

/-- At a local maximum the second derivative is not positive. -/
lemma deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {a : ℝ} (hm : IsLocalMax g a)
    (hc : ContinuousAt g a) : deriv (deriv g) a ≤ 0 := by
  by_contra h
  push Not at h
  have hmin := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have h1 : g =ᶠ[𝓝 a] fun _ => g a := by
    filter_upwards [hm, hmin] with x h1 h2 using le_antisymm h1 h2
  have h2 : deriv g =ᶠ[𝓝 a] fun _ => 0 := by
    refine h1.deriv.trans (Eventually.of_forall fun x => ?_)
    simp
  rw [h2.deriv_eq] at h
  simp at h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ρ : E → ℝ}

/-- Second derivative of `ρ` along the circle of radius `t` through `w` about `z = w - t n`. -/
lemma deriv_deriv_circle {w n v : E} {t : ℝ} (h : ContDiffAt ℝ 2 ρ w) :
    deriv (deriv fun τ : ℝ => ρ (w - t • n + ((t * Real.cos τ) • n + (t * Real.sin τ) • v))) 0 =
      t ^ 2 * ⟪fderiv ℝ (∇ ρ) w v, v⟫ - t * ⟪∇ ρ w, n⟫ := by
  set y : ℝ → E := fun τ => w - t • n + ((t * Real.cos τ) • n + (t * Real.sin τ) • v) with hy
  set y' : ℝ → E := fun τ => (t * -Real.sin τ) • n + (t * Real.cos τ) • v with hy'
  have hy0 : y 0 = w := by simp [hy]
  have hy'0 : y' 0 = t • v := by simp [hy']
  have hd : ∀ τ, HasDerivAt y (y' τ) τ := by
    intro τ
    have h1 := (((Real.hasDerivAt_cos τ).const_mul t).smul_const n).add
      (((Real.hasDerivAt_sin τ).const_mul t).smul_const v)
    exact h1.const_add (w - t • n)
  have hd' : HasDerivAt y' (-(t • n)) 0 := by
    have h1 := ((((Real.hasDerivAt_sin 0).neg.const_mul t).smul_const n)).add
      (((Real.hasDerivAt_cos 0).const_mul t).smul_const v)
    convert! h1 using 1
    simp
  have hcont : Tendsto y (𝓝 0) (𝓝 w) := by
    have := (hd 0).continuousAt
    rwa [ContinuousAt, hy0] at this
  have h1 : deriv (fun τ => ρ (y τ)) =ᶠ[𝓝 0] fun τ => ⟪∇ ρ (y τ), y' τ⟫ := by
    filter_upwards [hcont.eventually (h.eventually (by simp))] with τ hτ
    have h2 := (hτ.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt τ (hd τ)
    rw [← fderiv_apply_eq_inner]
    exact h2.deriv
  rw [h1.deriv_eq]
  have h2 : HasFDerivAt (∇ ρ) (fderiv ℝ (∇ ρ) w) (y 0) := by
    rw [hy0]; exact ((contDiffAt_gradient h).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasDerivAt (fun τ => ∇ ρ (y τ)) (fderiv ℝ (∇ ρ) w (y' 0)) 0 :=
    h2.comp_hasDerivAt 0 (hd 0)
  have h4 := (h3.inner ℝ hd').deriv
  rw [h4, hy0, hy'0, map_smul, real_inner_smul_left, real_inner_smul_right, inner_neg_right,
    real_inner_smul_right]
  ring

/-- **Covering by inner normals.** Every point `z` of `{ρ < r}` is `w - t N(w)` for a point `w` of
`{ρ = r}` (a nearest point of `{ρ ≥ r}`), and `t` does not exceed the smallest radius of curvature:
`t ⟨A v, v⟩ ≤ |v|²` for the vectors `v` tangent to the level set at `w`. -/
theorem exists_nearest [FiniteDimensional ℝ E] (hρ : ContDiff ℝ 2 ρ) {r : ℝ} {z : E} (hz : ρ z < r)
    (hne : ∃ y, r ≤ ρ y) (hreg : ∀ w, ρ w = r → ∇ ρ w ≠ 0) :
    ∃ w t, 0 < t ∧ ρ w = r ∧ w - t • normal ρ w = z ∧
      ∀ v, ⟪normal ρ w, v⟫ = 0 → t * ⟪fderiv ℝ (normal ρ) w v, v⟫ ≤ ‖v‖ ^ 2 := by
  have hc : Continuous ρ := hρ.continuous
  have hcl : IsClosed {y | r ≤ ρ y} := isClosed_le continuous_const hc
  obtain ⟨w, hw, hwd⟩ := hcl.exists_infDist_eq_dist hne z
  have hwr : r ≤ ρ w := hw
  set t := dist z w with ht
  have hzw : z ≠ w := fun h => absurd hwr (not_le.2 (h ▸ hz))
  have ht0 : 0 < t := dist_pos.2 hzw
  -- `ρ ≤ r` on the closed ball about `z` through `w`
  have hball : ∀ y ∈ closedBall z t, ρ y ≤ r := by
    have h1 : ball z t ⊆ {y | ρ y ≤ r} := by
      intro y hy
      by_contra h
      have h2 : r ≤ ρ y := (not_le.1 h).le
      have h3 := infDist_le_dist_of_mem (x := z) (show y ∈ {y | r ≤ ρ y} from h2)
      rw [hwd, dist_comm] at h3
      exact absurd (mem_ball.1 hy) (not_lt.2 h3)
    have h2 := closure_minimal h1 (isClosed_le hc continuous_const)
    rw [closure_ball z ht0.ne'] at h2
    exact h2
  have hwball : w ∈ closedBall z t := by rw [mem_closedBall, dist_comm]
  have hρw : ρ w = r := le_antisymm (hball w hwball) hwr
  have hg : ∇ ρ w ≠ 0 := hreg w hρw
  have hG : 0 < ‖∇ ρ w‖ := norm_pos_iff.2 hg
  -- first order: the normal at `w` points away from `z`
  have hfirst : ∀ y ∈ closedBall z t, ⟪∇ ρ w, y - w⟫ ≤ 0 := by
    intro y hy
    have h1 : IsLocalMaxOn ρ (closedBall z t) w := by
      refine eventually_nhdsWithin_of_forall fun y hy => ?_
      show ρ y ≤ ρ w
      rw [hρw]; exact hball y hy
    have h2 : HasFDerivWithinAt ρ (fderiv ℝ ρ w) (closedBall z t) w :=
      (hρ.differentiable two_ne_zero w).hasFDerivAt.hasFDerivWithinAt
    have h3 := h1.hasFDerivWithinAt_nonpos h2
      (sub_mem_posTangentConeAt_of_segment_subset ((convex_closedBall z t).segment_subset hwball hy))
    rwa [fderiv_apply_eq_inner] at h3
  have hnormal : w - t • normal ρ w = z := by
    have h1 := hfirst (z + t • normal ρ w) (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_normal hg, mul_one,
        Real.norm_eq_abs, abs_of_pos ht0])
    have h2 : z + t • normal ρ w - w = t • normal ρ w - (w - z) := by abel
    have h3 : ‖w - z‖ = t := by rw [← dist_eq_norm, dist_comm]
    rw [h2, inner_sub_right, real_inner_smul_right, inner_gradient_normal] at h1
    have h4 : ⟪∇ ρ w, w - z⟫ = ‖∇ ρ w‖ * ‖w - z‖ := by
      refine le_antisymm (real_inner_le_norm _ _) ?_
      rw [h3]; linarith
    rw [inner_eq_norm_mul_iff_real, h3] at h4
    have h5 : t • normal ρ w = w - z := by
      rw [normal, smul_comm, h4, smul_smul, inv_mul_cancel₀ hG.ne', one_smul]
    rw [h5]; abel
  refine ⟨w, t, ht0, hρw, hnormal, ?_⟩
  -- second order, first for unit vectors
  have hsecond : ∀ v, ‖v‖ = 1 → ⟪normal ρ w, v⟫ = 0 →
      t * ⟪fderiv ℝ (normal ρ) w v, v⟫ ≤ 1 := by
    intro v hv1 hv
    set n := normal ρ w with hn
    have hn1 : ‖n‖ = 1 := norm_normal hg
    set y : ℝ → E := fun τ => w - t • n + ((t * Real.cos τ) • n + (t * Real.sin τ) • v) with hy
    have hy0 : y 0 = w := by simp [hy]
    have hyball : ∀ τ, y τ ∈ closedBall z t := by
      intro τ
      have h1 : ‖(t * Real.cos τ) • n + (t * Real.sin τ) • v‖ ^ 2 = t ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hv, norm_smul, norm_smul,
          hn1, hv1, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
        linear_combination t ^ 2 * Real.sin_sq_add_cos_sq τ
      have h2 : ‖(t * Real.cos τ) • n + (t * Real.sin τ) • v‖ = t :=
        (pow_left_inj₀ (norm_nonneg _) ht0.le two_ne_zero).1 h1
      rw [mem_closedBall, dist_eq_norm, hy]
      simp only
      rw [hnormal, add_sub_cancel_left, h2]
    have hmax : IsLocalMax (fun τ => ρ (y τ)) 0 := by
      refine Eventually.of_forall fun τ => ?_
      simp only [hy0, hρw]; exact hball _ (hyball τ)
    have hyc : Continuous y := by simp only [hy]; fun_prop
    have h1 := deriv_deriv_nonpos_of_isLocalMax hmax (hc.comp hyc).continuousAt
    rw [hy, deriv_deriv_circle hρ.contDiffAt, inner_gradient_normal] at h1
    rw [inner_fderiv_normal hρ.contDiffAt hg hv]
    have h2 : t * ⟪fderiv ℝ (∇ ρ) w v, v⟫ ≤ ‖∇ ρ w‖ := by
      have h3 : t * (t * ⟪fderiv ℝ (∇ ρ) w v, v⟫) ≤ t * ‖∇ ρ w‖ := by nlinarith
      exact le_of_mul_le_mul_left h3 ht0
    calc t * (‖∇ ρ w‖⁻¹ * ⟪fderiv ℝ (∇ ρ) w v, v⟫)
        = ‖∇ ρ w‖⁻¹ * (t * ⟪fderiv ℝ (∇ ρ) w v, v⟫) := by ring
      _ ≤ ‖∇ ρ w‖⁻¹ * ‖∇ ρ w‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ hG.ne'
  intro v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 := hsecond (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne'])
    (by rw [real_inner_smul_right, hv, mul_zero])
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h1
  have h2 : t * ⟪fderiv ℝ (normal ρ) w v, v⟫ =
      ‖v‖ ^ 2 * (t * (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪fderiv ℝ (normal ρ) w v, v⟫))) := by
    field_simp
  rw [h2]
  calc ‖v‖ ^ 2 * (t * (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪fderiv ℝ (normal ρ) w v, v⟫))) ≤ ‖v‖ ^ 2 * 1 := by gcongr
    _ = ‖v‖ ^ 2 := mul_one _

end Nearest

end Alexandrov

end

section

/-! # Part 7. Divergence and tangential divergence -/

open Metric Set Filter Topology Module MeasureTheory
open scoped Gradient RealInnerProductSpace

namespace Alexandrov

section Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {ρ : E → ℝ} {x : E}

/-- The divergence of a vector field. -/
noncomputable def divergence (X : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)

lemma meanCurvature_eq_divergence : meanCurvature ρ x = divergence (normal ρ) x := rfl

/-- `div (f X) = f div X + ⟨∇f, X⟩`. -/
lemma divergence_smul {f : E → ℝ} {X : E → E} (hf : DifferentiableAt ℝ f x)
    (hX : DifferentiableAt ℝ X x) :
    divergence (fun y => f y • X y) x = f x * divergence X x + fderiv ℝ f x (X x) := by
  have h := (hf.hasFDerivAt.smul hX.hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun y => f y • X y) x =
      f x • fderiv ℝ X x + (fderiv ℝ f x).smulRight (X x) := h
  rw [divergence, divergence, h', ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul,
    map_smul, smul_eq_mul]
  congr 1
  exact LinearMap.trace_smulRight (fderiv ℝ f x : E →ₗ[ℝ] ℝ) (X x)

lemma divergence_id : divergence (fun y : E => y) x = finrank ℝ E := by
  rw [divergence, fderiv_fun_id]
  exact LinearMap.trace_id ℝ E

/-- `|∇ρ| H = tr (Hess ρ) - ⟨N, Hess ρ N⟩`. -/
lemma norm_mul_meanCurvature (h : ContDiffAt ℝ 2 ρ x) (hx : ∇ ρ x ≠ 0) :
    ‖∇ ρ x‖ * meanCurvature ρ x =
      divergence (∇ ρ) x - ⟪normal ρ x, fderiv ℝ (∇ ρ) x (normal ρ x)⟫ := by
  have h1 : ∇ ρ = fun y => ‖∇ ρ y‖ • normal ρ y := funext fun y => gradient_eq_smul_normal ρ y
  have h2 := divergence_smul (((contDiffAt_gradient h).norm ℝ hx).differentiableAt one_ne_zero)
    ((contDiffAt_normal h hx).differentiableAt one_ne_zero)
  rw [← h1, (fderiv_normal_apply h hx _).2] at h2
  rw [h2, meanCurvature_eq_divergence]; ring

variable {X : E → E}

/-- Tangential divergence `tr DX - ⟨N, DX N⟩` of a vector field. -/
noncomputable def tdiv (ρ : E → ℝ) (X : E → E) (x : E) : ℝ :=
  divergence X x - ⟪normal ρ x, fderiv ℝ X x (normal ρ x)⟫

/-- `|∇ρ|` times the tangential part of the field `X`. -/
noncomputable def tangField (ρ : E → ℝ) (X : E → E) (x : E) : E :=
  ‖∇ ρ x‖ • X x - ⟪X x, normal ρ x⟫ • ∇ ρ x

lemma inner_gradient_tangField (ρ : E → ℝ) (X : E → E) (x : E) : ⟪∇ ρ x, tangField ρ X x⟫ = 0 := by
  by_cases hx : ∇ ρ x = 0
  · simp [hx]
  have h1 : ⟪X x, normal ρ x⟫ = ‖∇ ρ x‖⁻¹ * ⟪∇ ρ x, X x⟫ := by rw [real_inner_comm, inner_normal]
  rw [tangField, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h1,
    real_inner_self_eq_norm_sq]
  have h2 := norm_ne_zero_iff.2 hx
  field_simp
  ring

/-- `div (|∇ρ| X_tangential) = |∇ρ| (tdiv X - H ⟨X, N⟩)`. -/
lemma divergence_tangField (h : ContDiffAt ℝ 2 ρ x) (hx : ∇ ρ x ≠ 0) (hX : DifferentiableAt ℝ X x) :
    DifferentiableAt ℝ (tangField ρ X) x ∧ divergence (tangField ρ X) x =
      ‖∇ ρ x‖ * (tdiv ρ X x - meanCurvature ρ x * ⟪X x, normal ρ x⟫) := by
  have hg : DifferentiableAt ℝ (∇ ρ) x := (contDiffAt_gradient h).differentiableAt one_ne_zero
  have hN : DifferentiableAt ℝ (normal ρ) x := (contDiffAt_normal h hx).differentiableAt one_ne_zero
  have hν : DifferentiableAt ℝ (fun y => ‖∇ ρ y‖) x :=
    ((contDiffAt_gradient h).norm ℝ hx).differentiableAt one_ne_zero
  have hi : HasFDerivAt (fun y => ⟪X y, normal ρ y⟫)
      ((fderivInnerCLM ℝ (X x, normal ρ x)).comp
        ((fderiv ℝ X x).prod (fderiv ℝ (normal ρ) x))) x := hX.hasFDerivAt.inner ℝ hN.hasFDerivAt
  have h1 : DifferentiableAt ℝ (fun y => ⟪X y, normal ρ y⟫ • ∇ ρ y) x := hi.differentiableAt.smul hg
  have h2 : DifferentiableAt ℝ (fun y => ‖∇ ρ y‖ • X y) x := hν.smul hX
  refine ⟨h2.sub h1, ?_⟩
  have h3 : divergence (tangField ρ X) x = divergence (fun y => ‖∇ ρ y‖ • X y) x -
      divergence (fun y => ⟪X y, normal ρ y⟫ • ∇ ρ y) x := by
    have h4 : fderiv ℝ (tangField ρ X) x = fderiv ℝ (fun y => ‖∇ ρ y‖ • X y) x -
        fderiv ℝ (fun y => ⟪X y, normal ρ y⟫ • ∇ ρ y) x := fderiv_sub h2 h1
    rw [divergence, h4, ContinuousLinearMap.toLinearMap_sub, map_sub]; rfl
  have h5 : fderiv ℝ (fun y => ⟪X y, normal ρ y⟫) x (∇ ρ x) =
      ⟪X x, fderiv ℝ (normal ρ) x (∇ ρ x)⟫ +
        ‖∇ ρ x‖ * ⟪normal ρ x, fderiv ℝ X x (normal ρ x)⟫ := by
    rw [hi.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
    congr 1
    conv_lhs => rw [gradient_eq_smul_normal ρ x, map_smul, real_inner_smul_left, real_inner_comm]
  have h6 : ⟪X x, fderiv ℝ (normal ρ) x (∇ ρ x)⟫ = ⟪fderiv ℝ (∇ ρ) x (normal ρ x), X x⟫ -
      ⟪normal ρ x, fderiv ℝ (∇ ρ) x (normal ρ x)⟫ * ⟪X x, normal ρ x⟫ := by
    have h7 : fderiv ℝ (normal ρ) x (∇ ρ x) = fderiv ℝ (∇ ρ) x (normal ρ x) -
        ⟪normal ρ x, fderiv ℝ (∇ ρ) x (normal ρ x)⟫ • normal ρ x := by
      conv_lhs => rw [gradient_eq_smul_normal ρ x, map_smul, (fderiv_normal_apply h hx _).1]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
    rw [h7, inner_sub_right, real_inner_smul_right, real_inner_comm]
  have h8 := norm_mul_meanCurvature h hx
  have h9 := hessian_symm h (normal ρ x) (X x)
  rw [h3, divergence_smul hi.differentiableAt hg, divergence_smul hν hX, h5, h6,
    (fderiv_normal_apply h hx (X x)).2, tdiv]
  linear_combination ⟪X x, normal ρ x⟫ * h8 - h9

end Trace

section Integrals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The integral of a derivative of a `C¹` function with compact support vanishes. -/
lemma integral_fderiv_apply_eq_zero {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (v : E) : ∫ x, fderiv ℝ f x v = 0 := by
  have h1 : Integrable (fun x => fderiv ℝ f x v) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ v)
  have h2 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := fun _ : E => (1 : ℝ)) (g := f) (v := v) (by simp) (by simpa using h1) (by simpa using h2)
    (fun x _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using h

/-- **Divergence theorem without boundary.** -/
theorem integral_divergence_eq_zero {X : E → E} (hX : ContDiff ℝ 1 X) (hs : HasCompactSupport X) :
    ∫ x, divergence X x = 0 := by
  set b := stdOrthonormalBasis ℝ E with hb
  have h1 : ∀ x, divergence X x = ∑ i, fderiv ℝ (fun y => ⟪b i, X y⟫) x (b i) := by
    intro x
    rw [divergence, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : HasFDerivAt (fun y => ⟪b i, X y⟫) ((innerSL ℝ (b i)).comp (fderiv ℝ X x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x (hX.differentiable one_ne_zero x).hasFDerivAt
    rw [h2.fderiv]; rfl
  have h3 : ∀ i, ContDiff ℝ 1 fun y => ⟪b i, X y⟫ := fun i => contDiff_const.inner ℝ hX
  have h4 : ∀ i, HasCompactSupport fun y => ⟪b i, X y⟫ := fun i =>
    hs.comp_left (g := fun w => ⟪b i, w⟫) (inner_zero_right _)
  simp_rw [h1]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => integral_fderiv_apply_eq_zero (h3 i) (h4 i) (b i)
  · intro i _
    exact (((h3 i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((h4 i).fderiv_apply ℝ (b i))

end Integrals

end Alexandrov

end

section

/-! # Part 8. Integrals over shells -/

open Metric Set Filter Topology Module MeasureTheory
open scoped Gradient RealInnerProductSpace

namespace Alexandrov

/-! ### Cut-off functions -/

/-- Smooth functions that increase to the indicator function of `(-ε, 0)`. -/
noncomputable def cut (ε : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition (n * (r + ε)) * Real.smoothTransition (-(n * r))

lemma contDiff_cut (ε : ℝ) (n : ℕ) : ContDiff ℝ 1 (cut ε n) := by
  have h1 : ContDiff ℝ 1 fun r : ℝ => (n : ℝ) * (r + ε) := by fun_prop
  have h2 : ContDiff ℝ 1 fun r : ℝ => -((n : ℝ) * r) := by fun_prop
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

lemma cut_nonneg (ε : ℝ) (n : ℕ) (r : ℝ) : 0 ≤ cut ε n r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma cut_le_one (ε : ℝ) (n : ℕ) (r : ℝ) : cut ε n r ≤ 1 := by
  have h := mul_le_mul (Real.smoothTransition.le_one (n * (r + ε)))
    (Real.smoothTransition.le_one (-(n * r))) (Real.smoothTransition.nonneg _) zero_le_one
  rwa [one_mul] at h

lemma cut_eq_zero_of_nonneg (ε : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : cut ε n r = 0 := by
  rw [cut, Real.smoothTransition.zero_of_nonpos (x := -(n * r)) (by
    have : 0 ≤ (n : ℝ) * r := by positivity
    linarith), mul_zero]

lemma cut_eq_zero_of_le (ε : ℝ) (n : ℕ) {r : ℝ} (hr : r ≤ -ε) : cut ε n r = 0 := by
  rw [cut, Real.smoothTransition.zero_of_nonpos (x := n * (r + ε))
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)), zero_mul]

lemma tendsto_cut {ε r : ℝ} (h1 : -ε < r) (h2 : r < 0) :
    Tendsto (fun n => cut ε n r) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  have a1 : Tendsto (fun n : ℕ => (n : ℝ) * (r + ε)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)
  have a2 : Tendsto (fun n : ℕ => (n : ℝ) * (-r)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)
  filter_upwards [a1.eventually_ge_atTop 1, a2.eventually_ge_atTop 1] with n hn1 hn2
  rw [cut, Real.smoothTransition.one_of_one_le hn1,
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ -(n * r)), one_mul]

/-- Primitive of the cut-off function, decreasing from at most `ε` to `0`. -/
noncomputable def prim (ε : ℝ) (n : ℕ) (r : ℝ) : ℝ := ∫ s in r..0, cut ε n s

lemma hasDerivAt_prim (ε : ℝ) (n : ℕ) (r : ℝ) : HasDerivAt (prim ε n) (-cut ε n r) r := by
  have hc := (contDiff_cut ε n).continuous
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma contDiff_prim (ε : ℝ) (n : ℕ) : ContDiff ℝ 1 (prim ε n) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r => (hasDerivAt_prim ε n r).differentiableAt, ?_⟩
  have : deriv (prim ε n) = fun r => -cut ε n r := funext fun r => (hasDerivAt_prim ε n r).deriv
  rw [this]
  exact (contDiff_cut ε n).continuous.neg

lemma prim_eq_zero (ε : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : prim ε n r = 0 := by
  rw [prim, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro s hs
    rw [uIcc_of_ge hr] at hs
    exact cut_eq_zero_of_nonneg ε n hs.1

lemma prim_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) (r : ℝ) : prim ε n r ≤ ε := by
  have hc := (contDiff_cut ε n).continuous
  have h1 : ∀ r, -ε ≤ r → r ≤ 0 → prim ε n r ≤ ε := by
    intro r hr1 hr2
    calc prim ε n r ≤ ∫ _ in r..0, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hr2 (hc.intervalIntegrable _ _) (by simp)
            fun s _ => cut_le_one ε n s
      _ ≤ ε := by simp; linarith
  rcases le_total 0 r with hr | hr
  · rw [prim_eq_zero ε n hr]; exact hε.le
  rcases le_total (-ε) r with hr' | hr'
  · exact h1 r hr' hr
  · have h2 : prim ε n r = prim ε n (-ε) := by
      rw [prim, prim, ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable r (-ε)) (hc.intervalIntegrable (-ε) 0)]
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro s hs
        rw [uIcc_of_le hr'] at hs
        exact cut_eq_zero_of_le ε n hs.2
    rw [h2]; exact h1 _ le_rfl (by linarith)

/-! ### Regularity on the shell -/

section Shell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {ρ : E → ℝ} {x : E}

/-- The region between the level sets `{ρ = -ε}` and `{ρ = 0}`. -/
def shell (ρ : E → ℝ) (ε : ℝ) : Set E := {x | -ε < ρ x ∧ ρ x < 0}

lemma isOpen_shell (hρ : Continuous ρ) (ε : ℝ) : IsOpen (shell ρ ε) :=
  (isOpen_lt continuous_const hρ).inter (isOpen_lt hρ continuous_const)

lemma isCompact_nonpos (hρ : IsDefining ρ) : IsCompact {x | ρ x ≤ 0} := by
  have hc := hρ.contDiff.continuous
  refine isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const)
    (hρ.bounded.closure.subset fun x hx => ?_)
  rcases lt_or_eq_of_le (show ρ x ≤ 0 from hx) with h | h
  · exact subset_closure h
  · have : x ∈ frontier {x | ρ x < 0} := by rw [frontier_eq hρ]; exact h
    exact frontier_subset_closure this

lemma continuousAt_shape (h : ContDiffAt ℝ 2 ρ x) (hx : ∇ ρ x ≠ 0) :
    ContinuousAt (fderiv ℝ (normal ρ)) x :=
  ((contDiffAt_normal h hx).fderiv_right (m := 0) (by norm_num)).continuousAt

lemma continuous_trace : Continuous fun T : E →L[ℝ] E => LinearMap.trace ℝ E (T : E →ₗ[ℝ] E) := by
  let L : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    { toFun := fun T => LinearMap.trace ℝ E (T : E →ₗ[ℝ] E)
      map_add' := fun S T => by rw [ContinuousLinearMap.toLinearMap_add, map_add]
      map_smul' := fun c T => by rw [ContinuousLinearMap.toLinearMap_smul, map_smul]; rfl }
  exact L.continuous_of_finiteDimensional

lemma continuousAt_meanCurvature (h : ContDiffAt ℝ 2 ρ x) (hx : ∇ ρ x ≠ 0) :
    ContinuousAt (meanCurvature ρ) x :=
  continuous_trace.continuousAt.comp (continuousAt_shape h hx)

variable {X : E → E} in
lemma contDiffAt_tangField (h : ContDiffAt ℝ 2 ρ x) (hx : ∇ ρ x ≠ 0) (hX : ContDiffAt ℝ 1 X x) :
    ContDiffAt ℝ 1 (tangField ρ X) x :=
  (((contDiffAt_gradient h).norm ℝ hx).smul hX).sub
    ((hX.inner ℝ (contDiffAt_normal h hx)).smul (contDiffAt_gradient h))

variable {X : E → E} in
lemma continuousAt_tdiv (h : ContDiffAt ℝ 2 ρ x) (hx : ∇ ρ x ≠ 0) (hX : ContDiff ℝ 1 X) :
    ContinuousAt (tdiv ρ X) x := by
  have hN := (contDiffAt_normal h hx).continuousAt
  exact (continuous_trace.comp (hX.continuous_fderiv one_ne_zero)).continuousAt.sub
    (hN.inner (((hX.continuous_fderiv one_ne_zero).continuousAt).clm_apply hN))

variable [MeasurableSpace E] [BorelSpace E]

/-- The integrals with the cut-off functions tend to the integral over the shell. -/
lemma tendsto_integral_cut (hρ : Continuous ρ) {ε : ℝ} {F : E → ℝ}
    (hF : IntegrableOn F (shell ρ ε)) :
    Tendsto (fun n => ∫ x, cut ε n (ρ x) * F x) atTop (𝓝 (∫ x in shell ρ ε, F x)) := by
  have h1 : ∀ n, ∫ x, cut ε n (ρ x) * F x = ∫ x in shell ρ ε, cut ε n (ρ x) * F x := by
    intro n
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have h2 : cut ε n (ρ x) = 0 := by
      by_cases h3 : ρ x < 0
      · exact cut_eq_zero_of_le ε n (not_lt.1 fun h4 => hx ⟨h4, h3⟩)
      · exact cut_eq_zero_of_nonneg ε n (not_lt.1 h3)
    rw [h2, zero_mul]
  simp_rw [h1]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖) (fun n => ?_) hF.norm
    (fun n => Eventually.of_forall fun x => ?_) ?_
  · exact (((contDiff_cut ε n).continuous.comp hρ).aestronglyMeasurable).mul hF.aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_le_one _ _ _)
  · filter_upwards [ae_restrict_mem (isOpen_shell hρ ε).measurableSet] with x hx
    simpa using (tendsto_cut hx.1 hx.2).mul_const (F x)

variable {X : E → E} (hρ : IsDefining ρ) {ε : ℝ} (hreg : ∀ x, -ε ≤ ρ x → ρ x ≤ 0 → ∇ ρ x ≠ 0)

include hρ in
lemma isCompact_closedShell (ε : ℝ) : IsCompact {x | -ε ≤ ρ x ∧ ρ x ≤ 0} :=
  (isCompact_nonpos hρ).of_isClosed_subset
    ((isClosed_le continuous_const hρ.contDiff.continuous).inter
      (isClosed_le hρ.contDiff.continuous continuous_const)) fun _ h => h.2

include hρ in
/-- A function that is continuous at the points of the closed shell is integrable on the shell. -/
lemma integrableOn_shell {F : E → ℝ}
    (hF : ∀ x, -ε ≤ ρ x → ρ x ≤ 0 → ContinuousAt F x) : IntegrableOn F (shell ρ ε) := by
  have h1 : ContinuousOn F {x | -ε ≤ ρ x ∧ ρ x ≤ 0} := fun x hx =>
    (hF x hx.1 hx.2).continuousWithinAt
  exact (h1.integrableOn_compact (isCompact_closedShell hρ ε)).mono_set
    fun x hx => ⟨hx.1.le, hx.2.le⟩

include hρ in
/-- Volume of the region with a cut-off function. -/
lemma integral_cut_inner (hε : 0 < ε) (n : ℕ) :
    ∫ x, cut ε n (ρ x) * ⟪∇ ρ x, x⟫ ≤ finrank ℝ E * (ε * volume.real {x | ρ x < 0}) := by
  have hc := hρ.contDiff.continuous
  have hK := isCompact_nonpos hρ
  set X : E → E := fun x => prim ε n (ρ x) • x with hX
  have hp : ContDiff ℝ 1 fun y => prim ε n (ρ y) :=
    (contDiff_prim ε n).comp (hρ.contDiff.of_le (by norm_num))
  have hXc : ContDiff ℝ 1 X := hp.smul contDiff_id
  have hp0 : ∀ x, x ∉ {x | ρ x ≤ 0} → prim ε n (ρ x) = 0 := fun x hx =>
    prim_eq_zero ε n (not_le.1 hx).le
  have hXs : HasCompactSupport X := HasCompactSupport.intro hK fun x hx => by
    simp only [hX, hp0 x hx, zero_smul]
  have hps : HasCompactSupport fun x => prim ε n (ρ x) := HasCompactSupport.intro hK hp0
  have hgc : Continuous (∇ ρ) := continuous_iff_continuousAt.2 fun x =>
    (contDiffAt_gradient hρ.contDiff.contDiffAt).continuousAt
  have h1 : ∀ x, divergence X x =
      finrank ℝ E * prim ε n (ρ x) - cut ε n (ρ x) * ⟪∇ ρ x, x⟫ := by
    intro x
    have h3 : HasFDerivAt (fun y => prim ε n (ρ y)) ((-cut ε n (ρ x)) • fderiv ℝ ρ x) x :=
      (hasDerivAt_prim ε n (ρ x)).comp_hasFDerivAt x
        (hρ.contDiff.differentiable two_ne_zero x).hasFDerivAt
    simp only [hX]
    rw [divergence_smul (X := fun y : E => y) h3.differentiableAt differentiableAt_fun_id,
      divergence_id, h3.fderiv, smul_apply, fderiv_apply_eq_inner, smul_eq_mul]
    ring
  have h2 : Integrable fun x => (finrank ℝ E : ℝ) * prim ε n (ρ x) :=
    (hp.continuous.integrable_of_hasCompactSupport hps).const_mul _
  have h3 : Integrable fun x => cut ε n (ρ x) * ⟪∇ ρ x, x⟫ := by
    refine Continuous.integrable_of_hasCompactSupport
      (((contDiff_cut ε n).continuous.comp hc).mul (hgc.inner continuous_id))
      (HasCompactSupport.intro hK fun x hx => ?_)
    simp only [cut_eq_zero_of_nonneg ε n (not_le.1 hx).le, zero_mul]
  have h4 := integral_divergence_eq_zero hXc hXs
  simp_rw [h1] at h4
  rw [integral_sub h2 h3, sub_eq_zero, integral_const_mul] at h4
  rw [← h4]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hΩ : MeasurableSet {x | ρ x < 0} := (isOpen_lt hc continuous_const).measurableSet
  have hΩf : volume {x | ρ x < 0} ≠ ⊤ := hρ.bounded.measure_lt_top.ne
  calc ∫ x, prim ε n (ρ x) ≤ ∫ x, {x | ρ x < 0}.indicator (fun _ => ε) x := by
        refine integral_mono (hp.continuous.integrable_of_hasCompactSupport hps)
          ((integrable_indicator_iff hΩ).2 (integrableOn_const hΩf)) fun x => ?_
        by_cases hx : ρ x < 0
        · rw [indicator_of_mem (show x ∈ {x | ρ x < 0} from hx)]; exact prim_le hε n _
        · rw [indicator_of_notMem (show x ∉ {x | ρ x < 0} from hx), prim_eq_zero ε n (not_lt.1 hx)]
    _ = ε * volume.real {x | ρ x < 0} := by
        rw [integral_indicator hΩ, setIntegral_const, smul_eq_mul, mul_comm]

include hρ hreg in
/-- **Tangential divergence theorem for a shell**: `∫ |∇ρ| (tdiv X - H ⟨X, N⟩) = 0`. -/
theorem shell_tangential (hX : ContDiff ℝ 1 X) :
    ∫ x in shell ρ ε,
      ‖∇ ρ x‖ * (tdiv ρ X x - meanCurvature ρ x * ⟪X x, normal ρ x⟫) = 0 := by
  have hc := hρ.contDiff.continuous
  have hK := isCompact_closedShell hρ ε
  have hcut : ∀ n x, x ∉ {x | -ε ≤ ρ x ∧ ρ x ≤ 0} → cut ε n (ρ x) = 0 := by
    intro n x hx
    by_cases h3 : ρ x ≤ 0
    · exact cut_eq_zero_of_le ε n (not_le.1 fun h4 => hx ⟨h4, h3⟩).le
    · exact cut_eq_zero_of_nonneg ε n (not_le.1 h3).le
  have hzero : ∀ n : ℕ, ∫ x, cut ε n (ρ x) *
      (‖∇ ρ x‖ * (tdiv ρ X x - meanCurvature ρ x * ⟪X x, normal ρ x⟫)) = 0 := by
    intro n
    have hZ0 : ∀ x, x ∉ {x | -ε ≤ ρ x ∧ ρ x ≤ 0} →
        (fun x => cut ε n (ρ x) • tangField ρ X x) =ᶠ[𝓝 x] fun _ => 0 := by
      intro x hx
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [hcut n y hy, zero_smul]
    have hZc : ContDiff ℝ 1 fun x => cut ε n (ρ x) • tangField ρ X x := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ {x | -ε ≤ ρ x ∧ ρ x ≤ 0}
      · have h1 : ContDiffAt ℝ 1 (fun y => cut ε n (ρ y)) x :=
          ((contDiff_cut ε n).comp (hρ.contDiff.of_le (by norm_num))).contDiffAt
        exact h1.smul (contDiffAt_tangField hρ.contDiff.contDiffAt (hreg x hx.1 hx.2) hX.contDiffAt)
      · exact contDiffAt_const.congr_of_eventuallyEq (hZ0 x hx)
    have hZs : HasCompactSupport fun x => cut ε n (ρ x) • tangField ρ X x :=
      HasCompactSupport.intro hK fun x hx => (hZ0 x hx).self_of_nhds
    rw [← integral_divergence_eq_zero hZc hZs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show cut ε n (ρ x) * (‖∇ ρ x‖ * (tdiv ρ X x - meanCurvature ρ x * ⟪X x, normal ρ x⟫)) =
      divergence (fun x => cut ε n (ρ x) • tangField ρ X x) x
    by_cases hx : x ∈ {x | -ε ≤ ρ x ∧ ρ x ≤ 0}
    · obtain ⟨h1, h2⟩ := divergence_tangField hρ.contDiff.contDiffAt (hreg x hx.1 hx.2)
        (hX.differentiable one_ne_zero x)
      have h3 : HasFDerivAt (fun y => cut ε n (ρ y)) (deriv (cut ε n) (ρ x) • fderiv ℝ ρ x) x :=
        (((contDiff_cut ε n).differentiable one_ne_zero (ρ x)).hasDerivAt).comp_hasFDerivAt x
          (hρ.contDiff.differentiable two_ne_zero x).hasFDerivAt
      rw [divergence_smul h3.differentiableAt h1, h2, h3.fderiv, smul_apply, fderiv_apply_eq_inner,
        inner_gradient_tangField, smul_zero, add_zero]
    · rw [hcut n x hx, zero_mul, divergence, (hZ0 x hx).fderiv_eq]
      simp
  have h1 : IntegrableOn (fun x =>
      ‖∇ ρ x‖ * (tdiv ρ X x - meanCurvature ρ x * ⟪X x, normal ρ x⟫)) (shell ρ ε) := by
    refine integrableOn_shell hρ fun x hx1 hx2 => ?_
    have hg := hreg x hx1 hx2
    have h := hρ.contDiff.contDiffAt (x := x)
    exact (contDiffAt_gradient h).continuousAt.norm.mul ((continuousAt_tdiv h hg hX).sub
      ((continuousAt_meanCurvature h hg).mul
        (hX.continuous.continuousAt.inner (contDiffAt_normal h hg).continuousAt)))
  have h2 := tendsto_integral_cut hc h1
  simp_rw [hzero] at h2
  exact tendsto_nhds_unique h2 tendsto_const_nhds

include hρ hreg in
/-- **Minkowski's formula for a shell**: `∫ |∇ρ| (H ⟨x, N⟩ - (d - 1)) = 0` over `{-ε < ρ < 0}`. This is
the tangential divergence theorem for the position vector. -/
theorem shell_minkowski :
    ∫ x in shell ρ ε,
      ‖∇ ρ x‖ * (meanCurvature ρ x * ⟪x, normal ρ x⟫ - (finrank ℝ E - 1)) = 0 := by
  have h1 := shell_tangential hρ hreg (X := fun y : E => y) contDiff_id
  have h2 : ∫ x in shell ρ ε,
      ‖∇ ρ x‖ * (meanCurvature ρ x * ⟪x, normal ρ x⟫ - (finrank ℝ E - 1)) =
      ∫ x in shell ρ ε,
        -(‖∇ ρ x‖ * (tdiv ρ (fun y : E => y) x - meanCurvature ρ x * ⟪x, normal ρ x⟫)) := by
    refine setIntegral_congr_fun (isOpen_shell hρ.contDiff.continuous ε).measurableSet fun x hx => ?_
    have h3 : tdiv ρ (fun y : E => y) x = finrank ℝ E - 1 := by
      rw [tdiv, divergence_id, fderiv_fun_id, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
        norm_normal (hreg x hx.1.le hx.2.le), one_pow]
    show ‖∇ ρ x‖ * (meanCurvature ρ x * ⟪x, normal ρ x⟫ - (finrank ℝ E - 1)) =
      -(‖∇ ρ x‖ * (tdiv ρ (fun y : E => y) x - meanCurvature ρ x * ⟪x, normal ρ x⟫))
    rw [h3]; ring
  rw [h2, integral_neg, h1, neg_zero]

include hρ in
/-- **Volume formula for a shell**: `∫ ⟨∇ρ, x⟩ ≤ ε d |Ω|` over `{-ε < ρ < 0}`. -/
theorem shell_volume (hε : 0 < ε) :
    ∫ x in shell ρ ε, ⟪∇ ρ x, x⟫ ≤ finrank ℝ E * (ε * volume.real {x | ρ x < 0}) := by
  have h1 : IntegrableOn (fun x => ⟪∇ ρ x, x⟫) (shell ρ ε) :=
    integrableOn_shell hρ fun x _ _ =>
      (contDiffAt_gradient hρ.contDiff.contDiffAt).continuousAt.inner continuousAt_id
  exact le_of_tendsto' (tendsto_integral_cut hρ.contDiff.continuous h1)
    fun n => integral_cut_inner hρ hε n

end Shell

end Alexandrov

end

section

/-! # Part 9. The volume inequality -/

open Metric Set Filter Topology Module MeasureTheory
open scoped Gradient RealInnerProductSpace ENNReal

namespace Alexandrov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
variable {ρ : E → ℝ}

/-- The Jacobian factor `det (1 - t A(w))`. -/
noncomputable def jac (ρ : E → ℝ) (p : E × ℝ) : ℝ := (1 - p.2 • fderiv ℝ (normal ρ) p.1).det

lemma measurable_jac (ρ : E → ℝ) : Measurable (jac ρ) := by
  have h1 : Measurable fun p : E × ℝ => fderiv ℝ (normal ρ) p.1 :=
    (measurable_fderiv ℝ (normal ρ)).comp measurable_fst
  have h2 : Measurable fun p : E × ℝ => 1 - p.2 • fderiv ℝ (normal ρ) p.1 :=
    measurable_const.sub (measurable_snd.smul h1)
  exact ContinuousLinearMap.continuous_det.measurable.comp h2

/-- The image under `Θ` has at most the volume `∫ |∇ρ| |det (1 - t A)|`. -/
lemma volume_theta_image_le (hρ : ContDiff ℝ 2 ρ) {S : Set (E × ℝ)} (hS : MeasurableSet S)
    (hreg : ∀ p ∈ S, ∇ ρ p.1 ≠ 0) :
    (volume : Measure E).prod (volume : Measure ℝ) (theta ρ '' S) ≤
      ∫⁻ p in S, ENNReal.ofReal (‖∇ ρ p.1‖ * |jac ρ p|) ∂(volume : Measure E).prod volume := by
  refine (addHaar_image_le_lintegral_abs_det_fderiv _ hS fun p hp =>
    (hasFDerivAt_theta hρ.contDiffAt (hreg p hp)).hasFDerivWithinAt).trans (le_of_eq ?_)
  refine setLIntegral_congr_fun hS fun p hp => ?_
  rw [det_dtheta hρ.contDiffAt (hreg p hp), abs_mul, abs_norm]; rfl

/-- Integral over the radial variable. -/
lemma lintegral_pow_radial {R : ℝ} (hR : 0 < R) (m : ℕ) :
    ∫⁻ t in Ioc 0 R, ENNReal.ofReal ((1 - t / R) ^ m) = ENNReal.ofReal (R / (m + 1)) := by
  have hc : Continuous fun t : ℝ => (1 - t / R) ^ m := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hc.integrableOn_Icc (a := 0) (b := R)).mono_set Ioc_subset_Icc_self)]
  · congr 1
    rw [← intervalIntegral.integral_of_le hR.le]
    have h1 : ∀ t ∈ uIcc 0 R, HasDerivAt (fun t : ℝ => -(R / (m + 1)) * (1 - t / R) ^ (m + 1))
        ((1 - t / R) ^ m) t := by
      intro t _
      have h2 : HasDerivAt (fun t : ℝ => 1 - t / R) (-(1 / R)) t := by
        simpa using ((hasDerivAt_id t).div_const R).const_sub 1
      have h3 := (h2.pow (m + 1)).const_mul (-(R / (m + 1)))
      refine h3.congr_deriv ?_
      have : (m + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hc.intervalIntegrable _ _)]
    simp [hR.ne']
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact pow_nonneg (sub_nonneg.2 ((div_le_one hR).2 ht.2)) m

/-- **Volume inequality.** The covering by inner normals and the bound of the Jacobian, for all level
sets between `-ε` and `0` at once. `W` is a set where the bound of the Jacobian is strict, by the
amount `c`; its image contains a ball. -/
theorem volume_inequality {m : ℕ} (hd : finrank ℝ E = m + 1) (hm : 0 < m) (hρ : IsDefining ρ)
    {ε R R' c δ : ℝ} {W : Set (E × ℝ)} {z₀ : E} (hε : 0 < ε) (hR : 0 < R) (hRR' : R ≤ R')
    (hc : 0 < c) (hreg : ∀ x, -ε ≤ ρ x → ρ x ≤ 0 → ∇ ρ x ≠ 0)
    (hH : ∀ x ∈ shell ρ ε, m / R' ≤ meanCurvature ρ x) (hW : IsOpen W)
    (hW1 : ∀ p ∈ W, 0 < p.2 ∧ p.2 ≤ R ∧ |jac ρ p| + c ≤ (1 - p.2 / R) ^ m) (hδ : ε ≤ δ)
    (hcov : ball z₀ δ ×ˢ ball (0 : ℝ) δ ⊆ theta ρ '' W) :
    ε * volume.real {x | ρ x < -ε} + c * (ε * volume.real (ball z₀ δ)) ≤
      R' / (m + 1) * ∫ x in shell ρ ε, ‖∇ ρ x‖ := by
  have hρc := hρ.contDiff.continuous
  have hR' : 0 < R' := hR.trans_le hRR'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set μ : Measure (E × ℝ) := (volume : Measure E).prod (volume : Measure ℝ) with hμ
  set S := shell ρ ε with hS
  have hSo : IsOpen S := isOpen_shell hρc ε
  have hSreg : ∀ x ∈ S, ∇ ρ x ≠ 0 := fun x hx => hreg x hx.1.le hx.2.le
  set g : E × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ‖∇ ρ p.1‖ with hg
  have hgm : Measurable g := by
    have h1 : Continuous (∇ ρ) := continuous_iff_continuousAt.2 fun x =>
      (contDiffAt_gradient hρ.contDiff.contDiffAt).continuousAt
    exact (ENNReal.measurable_ofReal.comp (h1.norm.measurable)).comp measurable_fst
  -- the two sets of parameters
  set D : Set (E × ℝ) := {p | p.1 ∈ S ∧ p.2 ∈ Ioc 0 R' ∧
    |jac ρ p| + W.indicator (fun _ => c) p ≤ (1 - p.2 / R') ^ m} with hD
  set N : Set (E × ℝ) := W ∩ Prod.fst ⁻¹' S with hN
  have hDm : MeasurableSet D := by
    refine (measurable_fst hSo.measurableSet).inter
      ((measurable_snd (measurableSet_Ioc (a := (0 : ℝ)) (b := R'))).inter
      (measurableSet_le (f := fun p : E × ℝ => |jac ρ p| + W.indicator (fun _ => c) p)
        (g := fun p : E × ℝ => (1 - p.2 / R') ^ m) ?_ ?_))
    · exact (continuous_abs.measurable.comp (measurable_jac ρ)).add
        (measurable_const.indicator hW.measurableSet)
    · exact ((measurable_const.sub (measurable_snd.div_const R')).pow_const m)
  have hNm : MeasurableSet N := hW.measurableSet.inter (measurable_fst hSo.measurableSet)
  have hpow : ∀ p ∈ W, (1 - p.2 / R) ^ m ≤ (1 - p.2 / R') ^ m := by
    intro p hp
    obtain ⟨h1, h2, -⟩ := hW1 p hp
    have h3 : 0 ≤ 1 - p.2 / R := sub_nonneg.2 ((div_le_one hR).2 h2)
    have h4 : p.2 / R' ≤ p.2 / R := div_le_div_of_nonneg_left h1.le hR hRR'
    exact pow_le_pow_left₀ h3 (by linarith) m
  have hND : N ⊆ D := by
    rintro p ⟨hp1, hp2⟩
    obtain ⟨h1, h2, h3⟩ := hW1 p hp1
    refine ⟨hp2, ⟨h1, h2.trans hRR'⟩, ?_⟩
    rw [indicator_of_mem hp1]
    exact h3.trans (hpow p hp1)
  -- the image of `D` contains the region below each level
  have hcovD : {x | ρ x < -ε} ×ˢ Ioo (-ε) 0 ⊆ theta ρ '' D := by
    rintro ⟨z, r⟩ ⟨hz, hr1, hr2⟩
    have hz' : ρ z < r := lt_trans hz hr1
    have hne : ∃ y, r ≤ ρ y := by
      by_contra h
      push Not at h
      refine NormedSpace.unbounded_univ ℝ E (hρ.bounded.subset fun y _ => ?_)
      exact (h y).trans hr2
    obtain ⟨w, t, ht, hw, hwz, hsec⟩ := exists_nearest hρ.contDiff hz' hne
      fun w hw => hreg w (by rw [hw]; exact hr1.le) (by rw [hw]; exact hr2.le)
    have hwS : w ∈ S := ⟨by rw [hw]; exact hr1, by rw [hw]; exact hr2⟩
    have hgw := hSreg w hwS
    have hCw : ContDiffAt ℝ 2 ρ w := hρ.contDiff.contDiffAt
    obtain ⟨h1, h2, h3, -⟩ := det_one_sub_le hd hm (norm_normal hgw)
      (inner_normal_fderiv_normal hCw hgw)
      (fun u v hu hv => shape_symm hCw hgw hu hv) hsec
    have hHw : m / R' ≤ meanCurvature ρ w := hH w hwS
    have h4 : t / R' ≤ t * meanCurvature ρ w / m := by
      rw [div_le_div_iff₀ hR' hm']
      have h5 : (m : ℝ) ≤ meanCurvature ρ w * R' := (div_le_iff₀ hR').1 hHw
      nlinarith
    have h3' : 0 ≤ 1 - t * meanCurvature ρ w / m := h3
    have h2' : (1 - t • fderiv ℝ (normal ρ) w).det ≤ (1 - t * meanCurvature ρ w / m) ^ m := h2
    have h6 : jac ρ (w, t) ≤ (1 - t / R') ^ m :=
      h2'.trans (pow_le_pow_left₀ h3' (by linarith) m)
    have h7 : 0 ≤ jac ρ (w, t) := h1
    refine ⟨(w, t), ⟨hwS, ⟨ht, ?_⟩, ?_⟩, ?_⟩
    · have : 0 ≤ 1 - t / R' := by linarith
      exact (div_le_one hR').1 (by linarith)
    · by_cases hwW : (w, t) ∈ W
      · rw [indicator_of_mem hwW]
        exact (hW1 _ hwW).2.2.trans (hpow _ hwW)
      · rw [indicator_of_notMem hwW, add_zero, abs_of_nonneg h7]; exact h6
    · rw [theta]; exact Prod.ext hwz hw
  -- the image of `N` contains the ball
  have hcovN : ball z₀ δ ×ˢ Ioo (-ε) 0 ⊆ theta ρ '' N := by
    rintro ⟨z, r⟩ ⟨hz, hr1, hr2⟩
    have hrδ : r ∈ ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    obtain ⟨p, hp, hpe⟩ := hcov ⟨hz, hrδ⟩
    have h1 : ρ p.1 = r := congrArg Prod.snd hpe
    exact ⟨p, ⟨hp, by show p.1 ∈ S; exact ⟨by rw [h1]; exact hr1, by rw [h1]; exact hr2⟩⟩, hpe⟩
  -- volumes
  have hεI : volume (Ioo (-ε) (0 : ℝ)) = ENNReal.ofReal ε := by rw [Real.volume_Ioo]; simp
  have hV1 : volume {x | ρ x < -ε} * ENNReal.ofReal ε ≤
      ∫⁻ p in D, ENNReal.ofReal (‖∇ ρ p.1‖ * |jac ρ p|) ∂μ := by
    rw [← hεI, ← Measure.prod_prod]
    exact (measure_mono hcovD).trans
      (volume_theta_image_le hρ.contDiff hDm fun p hp => hSreg _ hp.1)
  have hV2 : volume (ball z₀ δ) * ENNReal.ofReal ε ≤ ∫⁻ p in N, g p ∂μ := by
    rw [← hεI, ← Measure.prod_prod]
    refine ((measure_mono hcovN).trans
      (volume_theta_image_le hρ.contDiff hNm fun p hp => hSreg _ hp.2)).trans ?_
    refine setLIntegral_mono hgm fun p hp => ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) ?_)
    obtain ⟨h1, h2, h3⟩ := hW1 p hp.1
    have h4 : (1 - p.2 / R) ^ m ≤ 1 :=
      pow_le_one₀ (sub_nonneg.2 ((div_le_one hR).2 h2)) (by
        have : 0 < p.2 / R := by positivity
        linarith)
    linarith
  -- sum of the two contributions
  have hsum : (∫⁻ p in D, ENNReal.ofReal (‖∇ ρ p.1‖ * |jac ρ p|) ∂μ) +
      ENNReal.ofReal c * ∫⁻ p in N, g p ∂μ ≤
      (∫⁻ x in S, ENNReal.ofReal ‖∇ ρ x‖) * ENNReal.ofReal (R' / (m + 1)) := by
    have h1 : ENNReal.ofReal c * ∫⁻ p in N, g p ∂μ =
        ∫⁻ p in D, N.indicator (fun p => ENNReal.ofReal c * g p) p ∂μ := by
      rw [lintegral_indicator hNm, Measure.restrict_restrict hNm, inter_eq_self_of_subset_left hND,
        lintegral_const_mul _ hgm]
    have hjm : Measurable fun p : E × ℝ => ENNReal.ofReal (‖∇ ρ p.1‖ * |jac ρ p|) := by
      have h2 : Measurable fun p : E × ℝ => g p * ENNReal.ofReal |jac ρ p| :=
        hgm.mul (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_jac ρ)))
      have h3 : (fun p : E × ℝ => ENNReal.ofReal (‖∇ ρ p.1‖ * |jac ρ p|)) =
          fun p => g p * ENNReal.ofReal |jac ρ p| := by
        funext p
        rw [hg, ← ENNReal.ofReal_mul (norm_nonneg _)]
      rw [h3]; exact h2
    rw [h1, ← lintegral_add_left hjm]
    have h2 : ∀ p ∈ D, ENNReal.ofReal (‖∇ ρ p.1‖ * |jac ρ p|) +
        N.indicator (fun p => ENNReal.ofReal c * g p) p ≤
        ENNReal.ofReal ‖∇ ρ p.1‖ * ENNReal.ofReal ((1 - p.2 / R') ^ m) := by
      rintro p ⟨hp1, hp2, hp3⟩
      have h3 : N.indicator (fun p => ENNReal.ofReal c * g p) p =
          ENNReal.ofReal (‖∇ ρ p.1‖ * W.indicator (fun _ => c) p) := by
        by_cases hpW : p ∈ W
        · rw [indicator_of_mem (show p ∈ N from ⟨hpW, hp1⟩), indicator_of_mem hpW, hg,
            ← ENNReal.ofReal_mul hc.le, mul_comm]
        · rw [indicator_of_notMem (show p ∉ N from fun h => hpW h.1), indicator_of_notMem hpW, mul_zero,
            ENNReal.ofReal_zero]
      have h4 : 0 ≤ W.indicator (fun _ => c) p := indicator_nonneg (fun _ _ => hc.le) p
      rw [h3, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp3 (norm_nonneg _))
    have hrm : Measurable fun p : E × ℝ => ENNReal.ofReal ‖∇ ρ p.1‖ *
        ENNReal.ofReal ((1 - p.2 / R') ^ m) :=
      hgm.mul (ENNReal.measurable_ofReal.comp
        ((measurable_const.sub (measurable_snd.div_const R')).pow_const m))
    have hDsub : D ⊆ S ×ˢ Ioc 0 R' := fun p hp => ⟨hp.1, hp.2.1⟩
    calc _ ≤ ∫⁻ p in D, ENNReal.ofReal ‖∇ ρ p.1‖ * ENNReal.ofReal ((1 - p.2 / R') ^ m) ∂μ :=
          setLIntegral_mono hrm h2
      _ ≤ ∫⁻ p in S ×ˢ Ioc 0 R', ENNReal.ofReal ‖∇ ρ p.1‖ *
            ENNReal.ofReal ((1 - p.2 / R') ^ m) ∂μ := lintegral_mono_set hDsub
      _ = _ := by
          rw [hμ, ← Measure.prod_restrict, ← lintegral_pow_radial hR' m]
          refine lintegral_prod_mul (f := fun x : E => ENNReal.ofReal ‖∇ ρ x‖)
            (g := fun t : ℝ => ENNReal.ofReal ((1 - t / R') ^ m)) ?_ ?_
          · have h1 : Continuous (∇ ρ) := continuous_iff_continuousAt.2 fun x =>
              (contDiffAt_gradient hρ.contDiff.contDiffAt).continuousAt
            exact (ENNReal.measurable_ofReal.comp h1.norm.measurable).aemeasurable
          · exact (ENNReal.measurable_ofReal.comp
              ((measurable_const.sub (measurable_id.div_const R')).pow_const m)).aemeasurable
  -- back to real numbers
  have hgi : IntegrableOn (fun x => ‖∇ ρ x‖) S := integrableOn_shell hρ fun x _ _ =>
    (contDiffAt_gradient hρ.contDiff.contDiffAt).continuousAt.norm
  have hQ : ∫⁻ x in S, ENNReal.ofReal ‖∇ ρ x‖ = ENNReal.ofReal (∫ x in S, ‖∇ ρ x‖) :=
    (ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun _ => norm_nonneg _)).symm
  have hQ0 : 0 ≤ ∫ x in S, ‖∇ ρ x‖ := integral_nonneg fun _ => norm_nonneg _
  have hsub : {x | ρ x < -ε} ⊆ {x | ρ x < 0} := by
    intro x hx
    have hx' : ρ x < -ε := hx
    show ρ x < 0
    linarith
  have hfin1 : volume {x | ρ x < -ε} ≠ ∞ := (hρ.bounded.subset hsub).measure_lt_top.ne
  have hfin2 : volume (ball z₀ δ) ≠ ∞ := measure_ball_lt_top.ne
  have htot : volume {x | ρ x < -ε} * ENNReal.ofReal ε +
      ENNReal.ofReal c * (volume (ball z₀ δ) * ENNReal.ofReal ε) ≤
      ENNReal.ofReal (∫ x in S, ‖∇ ρ x‖) * ENNReal.ofReal (R' / (m + 1)) := by
    rw [← hQ]
    exact (add_le_add hV1 (mul_le_mul_right hV2 _)).trans hsum
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) htot
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hfin1 ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hfin2 ENNReal.ofReal_ne_top)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal hQ0,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [measureReal_def, measureReal_def]
  linarith

end Alexandrov

end

section

/-! # Part 10. Constant mean curvature implies umbilic -/

open Metric Set Filter Topology Module MeasureTheory
open scoped Gradient RealInnerProductSpace ENNReal

namespace Alexandrov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {ρ : E → ℝ}

/-- A property that holds near every boundary point holds on a thin shell. -/
lemma exists_shell_forall (hρ : IsDefining ρ) {P : E → Prop}
    (hP : ∀ x, ρ x = 0 → ∀ᶠ y in 𝓝 x, P y) :
    ∃ ε₀ > 0, ∀ x, -ε₀ ≤ ρ x → ρ x ≤ 0 → P x := by
  have hc := hρ.contDiff.continuous
  set O : Set E := {x | ∀ᶠ y in 𝓝 x, P y} with hO
  have hOo : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hC : IsCompact ({x | ρ x ≤ 0} \ O) := (isCompact_nonpos hρ).diff hOo
  rcases ({x | ρ x ≤ 0} \ O).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x _ hx => ?_⟩
    have h1 : x ∈ O := by
      by_contra h2
      have h3 : x ∈ {x | ρ x ≤ 0} \ O := ⟨hx, h2⟩
      rw [h] at h3; exact h3
    exact Eventually.self_of_nhds h1
  · obtain ⟨y, hy, hymax⟩ := hC.exists_isMaxOn h hc.continuousOn
    have hy0 : ρ y < 0 := lt_of_le_of_ne hy.1 fun h1 => hy.2 (hP y h1)
    refine ⟨-ρ y / 2, by linarith, fun x hx1 hx2 => ?_⟩
    have h1 : x ∈ O := by
      by_contra h2
      have h3 : ρ x ≤ ρ y := hymax ⟨hx2, h2⟩
      linarith
    exact Eventually.self_of_nhds h1

variable [MeasurableSpace E] [BorelSpace E]

/-- **Surface bound.** If the mean curvature is close to `m / R` on the shell, `m = d - 1`, then the
surface is bounded by `d |Ω| / R`, up to a small factor. -/
lemma surface_le {m : ℕ} (hd : finrank ℝ E = m + 1) (hρ : IsDefining ρ) {ε R κ M : ℝ} (hε : 0 < ε)
    (hR : 0 < R) (hκ : 0 ≤ κ) (hreg : ∀ x, -ε ≤ ρ x → ρ x ≤ 0 → ∇ ρ x ≠ 0)
    (hH : ∀ x ∈ shell ρ ε, |meanCurvature ρ x - m / R| ≤ κ) (hM : ∀ x ∈ shell ρ ε, ‖x‖ ≤ M) :
    (m - κ * M) * ∫ x in shell ρ ε, ‖∇ ρ x‖ ≤
      m / R * ((m + 1) * (ε * volume.real {x | ρ x < 0})) := by
  have hc := hρ.contDiff.continuous
  have hSm : MeasurableSet (shell ρ ε) := (isOpen_shell hc ε).measurableSet
  have hgc : ∀ x, ContinuousAt (∇ ρ) x := fun x =>
    (contDiffAt_gradient hρ.contDiff.contDiffAt).continuousAt
  have hi1 : IntegrableOn (fun x => ‖∇ ρ x‖) (shell ρ ε) :=
    integrableOn_shell hρ fun x _ _ => (hgc x).norm
  have hi2 : IntegrableOn (fun x => ⟪∇ ρ x, x⟫) (shell ρ ε) :=
    integrableOn_shell hρ fun x _ _ => (hgc x).inner continuousAt_id
  have hi3 : IntegrableOn (fun x =>
      ‖∇ ρ x‖ * (meanCurvature ρ x * ⟪x, normal ρ x⟫ - (finrank ℝ E - 1))) (shell ρ ε) := by
    refine integrableOn_shell hρ fun x hx1 hx2 => ?_
    have hg := hreg x hx1 hx2
    have h := hρ.contDiff.contDiffAt (x := x)
    exact (hgc x).norm.mul (((continuousAt_meanCurvature h hg).mul
      (continuousAt_id.inner (contDiffAt_normal h hg).continuousAt)).sub continuousAt_const)
  have h1 : ∫ x in shell ρ ε,
      ‖∇ ρ x‖ * (meanCurvature ρ x * ⟪x, normal ρ x⟫ - (finrank ℝ E - 1)) ≤
      ∫ x in shell ρ ε, (m / R * ⟪∇ ρ x, x⟫ - (m - κ * M) * ‖∇ ρ x‖) := by
    refine setIntegral_mono_on hi3 ((hi2.const_mul _).sub (hi1.const_mul _)) hSm fun x hx => ?_
    have h2 : ‖∇ ρ x‖ * ⟪x, normal ρ x⟫ = ⟪∇ ρ x, x⟫ := by
      conv_rhs => rw [gradient_eq_smul_normal ρ x, real_inner_smul_left, real_inner_comm]
    have h3 : |⟪∇ ρ x, x⟫| ≤ ‖∇ ρ x‖ * M :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _))
    have h4 : (meanCurvature ρ x - m / R) * ⟪∇ ρ x, x⟫ ≤ κ * (‖∇ ρ x‖ * M) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hH x hx) h3 (abs_nonneg _) hκ
    have h5 : ((finrank ℝ E : ℝ) - 1) = m := by rw [hd]; push_cast; ring
    rw [h5]
    have h6 : ‖∇ ρ x‖ * (meanCurvature ρ x * ⟪x, normal ρ x⟫ - m) =
        meanCurvature ρ x * ⟪∇ ρ x, x⟫ - m * ‖∇ ρ x‖ := by rw [← h2]; ring
    rw [h6]
    linarith
  rw [shell_minkowski hρ hreg, integral_sub (hi2.const_mul _) (hi1.const_mul _), integral_const_mul,
    integral_const_mul] at h1
  have h2 := shell_volume hρ hε
  rw [hd] at h2
  push_cast at h2
  have h3 : (m : ℝ) / R * ∫ x in shell ρ ε, ⟪∇ ρ x, x⟫ ≤
      m / R * ((m + 1) * (ε * volume.real {x | ρ x < 0})) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- The volume of `{ρ < -ε}` tends to that of `{ρ < 0}`. -/
lemma exists_volume_gt (hρ : IsDefining ρ) {a : ℝ} (ha : a < volume.real {x | ρ x < 0}) :
    ∃ ε₁ > 0, ∀ ε, 0 < ε → ε ≤ ε₁ → a < volume.real {x | ρ x < -ε} := by
  have hmono : Monotone fun n : ℕ => {x | ρ x < -(1 / ((n : ℝ) + 1))} := by
    intro n k hnk x hx
    have h1 : (1 : ℝ) / (k + 1) ≤ 1 / (n + 1) := by
      have : (n : ℝ) ≤ k := by exact_mod_cast hnk
      gcongr
    have hx' : ρ x < -(1 / ((n : ℝ) + 1)) := hx
    show ρ x < -(1 / ((k : ℝ) + 1))
    linarith
  have hU : ⋃ n : ℕ, {x | ρ x < -(1 / ((n : ℝ) + 1))} = {x | ρ x < 0} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 hx)
      exact ⟨n, by linarith⟩
  have h1 := tendsto_measure_iUnion_atTop (μ := (volume : Measure E)) hmono
  rw [hU] at h1
  have hfin : volume {x | ρ x < 0} ≠ ∞ := hρ.bounded.measure_lt_top.ne
  have h2 := (ENNReal.tendsto_toReal hfin).comp h1
  obtain ⟨n, hn⟩ := (h2.eventually (lt_mem_nhds ha)).exists
  refine ⟨1 / (n + 1), by positivity, fun ε hε hε1 => lt_of_lt_of_le hn ?_⟩
  refine measureReal_mono (fun x hx => ?_) ((hρ.bounded.subset ?_).measure_lt_top.ne)
  · have hx' : ρ x < -(1 / ((n : ℝ) + 1)) := hx
    show ρ x < -ε
    linarith
  · intro x hx
    have hx' : ρ x < -ε := hx
    show ρ x < 0
    linarith

/-- `1 - T` is invertible if `|T| < 1`. -/
lemma det_one_sub_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : V →L[ℝ] V} (hT : ‖T‖ < 1) : (1 - T).det ≠ 0 := by
  intro h
  have h1 : LinearMap.det ((1 - T : V →L[ℝ] V) : V →ₗ[ℝ] V) = 0 := h
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h1).ne'
  have h2 : v - T v = 0 := hv
  have h3 : ‖v‖ ≤ ‖T‖ * ‖v‖ := by
    calc ‖v‖ = ‖T v‖ := by rw [← sub_eq_zero.1 h2]
      _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
  have h4 : 0 < ‖v‖ := norm_pos_iff.2 hv0
  nlinarith

lemma theta_of_boundary {x : E} (hx : ρ x = 0) (t : ℝ) :
    theta ρ (x, t) = (x - t • normal ρ x, (0 : ℝ)) := by
  rw [← hx]; rfl

/-- **Deficit.** At a boundary point that is not umbilic the bound of the Jacobian is strict: there
is an open set `W` of pairs `(w, t)` on which it holds with a margin `c > 0`, and the image of `W`
under `Θ` contains a ball. -/
lemma exists_deficit {m : ℕ} (hd : finrank ℝ E = m + 1) (hm : 0 < m)
    (hρ : IsDefining ρ) {R : ℝ} (hR : 0 < R) (hH : ∀ x, ρ x = 0 → meanCurvature ρ x = m / R)
    {x₀ : E} (hx₀ : ρ x₀ = 0) {v : E} (hv : ⟪∇ ρ x₀, v⟫ = 0)
    (hnot : fderiv ℝ (normal ρ) x₀ v ≠ R⁻¹ • v) :
    ∃ c > 0, ∃ δ > 0, ∃ (z₀ : E) (W : Set (E × ℝ)), IsOpen W ∧
      (∀ p ∈ W, 0 < p.2 ∧ p.2 ≤ R ∧ |jac ρ p| + c ≤ (1 - p.2 / R) ^ m) ∧
      ball z₀ δ ×ˢ ball (0 : ℝ) δ ⊆ theta ρ '' W := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hg₀ := hρ.regular x₀ hx₀
  have hC₀ : ContDiffAt ℝ 2 ρ x₀ := hρ.contDiff.contDiffAt
  set A := fderiv ℝ (normal ρ) x₀ with hA
  -- a short distance `t₀`
  obtain ⟨t₀, ht₀pos, ht₀R, ht₀A⟩ : ∃ t₀ > 0, t₀ < R ∧ t₀ * ‖A‖ ≤ 1 / 2 := by
    have hA0 := norm_nonneg A
    refine ⟨min (R / 2) (1 / (2 * (‖A‖ + 1))), by positivity,
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have h1 : min (R / 2) (1 / (2 * (‖A‖ + 1))) * (2 * (‖A‖ + 1)) ≤ 1 := by
      have := min_le_right (R / 2) (1 / (2 * (‖A‖ + 1)))
      rwa [le_div_iff₀ (by positivity)] at this
    have h2 : 0 < min (R / 2) (1 / (2 * (‖A‖ + 1))) := by positivity
    nlinarith
  have hsec : ∀ v, ⟪normal ρ x₀, v⟫ = 0 → t₀ * ⟪A v, v⟫ ≤ ‖v‖ ^ 2 := by
    intro v _
    have h1 : ⟪A v, v⟫ ≤ ‖A‖ * ‖v‖ * ‖v‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg v))
    have h2 : t₀ * ⟪A v, v⟫ ≤ t₀ * (‖A‖ * ‖v‖ * ‖v‖) := mul_le_mul_of_nonneg_left h1 ht₀pos.le
    nlinarith [sq_nonneg ‖v‖]
  -- the determinant inequality is strict at `(x₀, t₀)`
  have htr : LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) = m / R := hH x₀ hx₀
  obtain ⟨hdet0, hdet1, hdet2, hdet3⟩ := det_one_sub_le hd hm (norm_normal hg₀)
    (inner_normal_fderiv_normal hC₀ hg₀) (fun u v hu hv => shape_symm hC₀ hg₀ hu hv) hsec
  have htR : 1 - t₀ * LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) / m = 1 - t₀ / R := by
    rw [htr]; field_simp
  rw [htR] at hdet1 hdet2 hdet3
  have hlt : (1 - t₀ • A).det < (1 - t₀ / R) ^ m := by
    refine lt_of_le_of_ne hdet1 fun h => hnot ?_
    rw [hdet3 ht₀pos h v ((inner_normal_eq_zero hg₀).2 hv), htr]
    congr 1; field_simp
  have hunit : (1 - t₀ • A).det ≠ 0 := det_one_sub_ne_zero (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht₀pos]; linarith)
  have hj0 : jac ρ (x₀, t₀) = (1 - t₀ • A).det := rfl
  obtain ⟨c, hcpos, hc⟩ : ∃ c > 0, |jac ρ (x₀, t₀)| + c < (1 - t₀ / R) ^ m := by
    rw [hj0, abs_of_nonneg hdet0]
    exact ⟨((1 - t₀ / R) ^ m - (1 - t₀ • A).det) / 2, by linarith, by linarith⟩
  -- a neighbourhood with a uniform deficit
  have hnhds : ∀ᶠ p : E × ℝ in 𝓝 (x₀, t₀), 0 < p.2 ∧ p.2 ≤ R ∧
      |jac ρ p| + c ≤ (1 - p.2 / R) ^ m := by
    have h1 : ContinuousAt (fun p : E × ℝ => fderiv ℝ (normal ρ) p.1) (x₀, t₀) :=
      ContinuousAt.comp (f := Prod.fst) (g := fderiv ℝ (normal ρ)) (continuousAt_shape hC₀ hg₀)
        continuousAt_fst
    have h2 : ContinuousAt (jac ρ) (x₀, t₀) :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        (continuousAt_const.sub (continuousAt_snd.smul h1))
    have h3 : ContinuousAt (fun p : E × ℝ => (1 - p.2 / R) ^ m - |jac ρ p| - c) (x₀, t₀) :=
      (((continuousAt_const.sub (continuousAt_snd.div_const R)).pow m).sub h2.abs).sub
        continuousAt_const
    have h4 : 0 < (1 - t₀ / R) ^ m - |jac ρ (x₀, t₀)| - c := by linarith
    filter_upwards [h3.eventually (lt_mem_nhds h4),
      continuousAt_snd.eventually (lt_mem_nhds ht₀pos),
      continuousAt_snd.eventually (gt_mem_nhds ht₀R)] with p hp1 hp2 hp3
    exact ⟨hp2, hp3.le, by linarith⟩
  obtain ⟨W, hW1, hWo, hWmem⟩ := _root_.eventually_nhds_iff.1 hnhds
  -- its image contains a ball
  have himg : theta ρ '' W ∈ 𝓝 (theta ρ (x₀, t₀)) :=
    theta_image_mem_nhds (p := (x₀, t₀)) hC₀ hg₀ hunit (hWo.mem_nhds hWmem)
  rw [theta_of_boundary hx₀ t₀] at himg
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 himg
  rw [← ball_prod_same] at hball
  exact ⟨c, hcpos, δ, hδ, _, W, hWo, hW1, hball⟩

/-- Choice of the error of the mean curvature. -/
lemma exists_small_error {m R M θ : ℝ} (hm : 0 < m) (hR : 0 < R) (hθ : 0 < θ) :
    ∃ κ > 0, κ < m / R ∧ κ * M < m ∧ (m / (m / R - κ)) * (m / R) ≤ (1 + θ) * (m - κ * M) := by
  have h1 : ContinuousAt (fun κ : ℝ => (1 + θ) * (m - κ * M) - (m / (m / R - κ)) * (m / R)) 0 := by
    have h2 : m / R - 0 ≠ 0 := by rw [sub_zero]; positivity
    have h3 : ContinuousAt (fun κ : ℝ => m / (m / R - κ)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) h2
    exact (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.mul
      continuousAt_const))).sub (h3.mul continuousAt_const)
  have h4 : 0 < (1 + θ) * (m - 0 * M) - (m / (m / R - 0)) * (m / R) := by
    have h5 : m / (m / R - 0) * (m / R) = m := by rw [sub_zero]; field_simp
    rw [h5]; nlinarith
  have h6 : ∀ᶠ κ : ℝ in 𝓝 0, κ < m / R := gt_mem_nhds (by positivity)
  have h7 : ∀ᶠ κ : ℝ in 𝓝 0, κ * M < m := by
    have : ContinuousAt (fun κ : ℝ => κ * M) 0 := continuousAt_id.mul continuousAt_const
    exact this.eventually (gt_mem_nhds (by simpa using hm))
  obtain ⟨κ, ⟨hκ1, hκ2, hκ3⟩, hκ0⟩ := ((((h1.eventually (lt_mem_nhds h4)).and
    (h6.and h7)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ ∈ Ioi 0)).exists
  exact ⟨κ, hκ0, hκ2, hκ3, by linarith⟩

/-- **No deficit.** In the limit of thin shells the volume inequality and Minkowski's formula leave
no room for a deficit. -/
lemma no_deficit {m : ℕ} (hd : finrank ℝ E = m + 1) (hm : 0 < m)
    (hρ : IsDefining ρ) {R : ℝ} (hR : 0 < R) (hH : ∀ x, ρ x = 0 → meanCurvature ρ x = m / R)
    {c δ : ℝ} (hcpos : 0 < c) (hδ : 0 < δ) {z₀ : E} {W : Set (E × ℝ)} (hWo : IsOpen W)
    (hW1 : ∀ p ∈ W, 0 < p.2 ∧ p.2 ≤ R ∧ |jac ρ p| + c ≤ (1 - p.2 / R) ^ m)
    (hball : ball z₀ δ ×ˢ ball (0 : ℝ) δ ⊆ theta ρ '' W) : False := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨b, hb⟩ : ∃ b, b = volume.real (ball z₀ δ) := ⟨_, rfl⟩
  have hbpos : 0 < b := by
    rw [hb]
    exact ENNReal.toReal_pos (measure_ball_pos volume z₀ hδ).ne' measure_ball_lt_top.ne
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real {x | ρ x < 0} := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; exact measureReal_nonneg
  have hcb : 0 < c * b := by positivity
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ρ x < 0 → ‖x‖ ≤ M := by
    obtain ⟨M, hM⟩ := hρ.bounded.subset_closedBall 0
    exact ⟨M, fun x hx => mem_closedBall_zero_iff.1 (hM hx)⟩
  -- the size of the errors
  obtain ⟨θ, hθpos, hθV⟩ : ∃ θ > 0, θ * V < c * b / 2 := by
    refine ⟨c * b / (2 * (V + 1)), by positivity, ?_⟩
    have h1 : c * b / (2 * (V + 1)) * (V + 1) = c * b / 2 := by field_simp
    have h2 : 0 < c * b / (2 * (V + 1)) := by positivity
    linarith
  obtain ⟨κ, hκ0, hκR, hκM, hκθ⟩ := exists_small_error (M := M) hm' hR hθpos
  -- a thin shell
  obtain ⟨ε₀, hε₀, hshell⟩ := exists_shell_forall hρ
    (P := fun x => ∇ ρ x ≠ 0 ∧ |meanCurvature ρ x - m / R| < κ) (fun x hx => by
      have hCx : ContDiffAt ℝ 2 ρ x := hρ.contDiff.contDiffAt
      have hgx := hρ.regular x hx
      have h1 : ContinuousAt (fun y => |meanCurvature ρ y - m / R|) x :=
        ((continuousAt_meanCurvature hCx hgx).sub continuousAt_const).abs
      have h2 : |meanCurvature ρ x - m / R| < κ := by rw [hH x hx, sub_self, abs_zero]; exact hκ0
      exact (eventually_gradient_ne_zero hCx hgx).and (h1.eventually (gt_mem_nhds h2)))
  obtain ⟨ε₁, hε₁, hvol⟩ := exists_volume_gt hρ (a := V - c * b / 2) (by linarith)
  obtain ⟨ε, hεpos, hεε₀, hεε₁, hεδ⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ δ :=
    ⟨min (min ε₀ ε₁) δ, by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hreg : ∀ x, -ε ≤ ρ x → ρ x ≤ 0 → ∇ ρ x ≠ 0 := fun x h1 h2 => (hshell x (by linarith) h2).1
  have hHs : ∀ x ∈ shell ρ ε, |meanCurvature ρ x - m / R| ≤ κ := fun x hx =>
    (hshell x (by linarith [hx.1]) hx.2.le).2.le
  have hden : 0 < m / R - κ := by linarith
  obtain ⟨R', hR'⟩ : ∃ R', R' = m / (m / R - κ) := ⟨_, rfl⟩
  have hRR' : R ≤ R' := by
    rw [hR', le_div_iff₀ hden]
    have : R * (m / R) = m := by field_simp
    nlinarith
  have hR'pos : 0 < R' := hR.trans_le hRR'
  have hHR' : ∀ x ∈ shell ρ ε, m / R' ≤ meanCurvature ρ x := by
    intro x hx
    have h1 : (m : ℝ) / R' = m / R - κ := by rw [hR']; field_simp
    rw [h1]
    linarith [(abs_le.1 (hHs x hx)).1]
  have hI := volume_inequality hd hm hρ hεpos hR hRR' hcpos hreg hHR' hWo hW1 hεδ hball
  have hII := surface_le hd hρ hεpos hR hκ0.le hreg hHs (fun x hx => hM x hx.2)
  have hVε := hvol ε hεpos hεε₁
  have hQ0 : 0 ≤ ∫ x in shell ρ ε, ‖∇ ρ x‖ := integral_nonneg fun _ => norm_nonneg _
  rw [← hb] at hI
  rw [← hV] at hII
  rw [← hR'] at hκθ
  generalize (∫ x in shell ρ ε, ‖∇ ρ x‖) = Q at hI hII hQ0
  generalize volume.real {x | ρ x < -ε} = Vε at hI hVε
  have hmM : 0 < m - κ * M := by linarith
  -- `R' Q / d ≤ (1 + θ) ε V`
  have hIII : R' / (m + 1) * Q ≤ (1 + θ) * (ε * V) := by
    have h1 : R' * ((m - κ * M) * Q) ≤ R' * (m / R * ((m + 1) * (ε * V))) :=
      mul_le_mul_of_nonneg_left hII hR'pos.le
    have h2 : R' * (m / R * ((m + 1) * (ε * V))) = (R' * (m / R)) * ((m + 1) * (ε * V)) := by ring
    have h3 : (R' * (m / R)) * ((m + 1) * (ε * V)) ≤
        ((1 + θ) * (m - κ * M)) * ((m + 1) * (ε * V)) :=
      mul_le_mul_of_nonneg_right hκθ (by positivity)
    have h4 : (m - κ * M) * (R' * Q) ≤ (m - κ * M) * ((1 + θ) * ((m + 1) * (ε * V))) := by
      calc (m - κ * M) * (R' * Q) = R' * ((m - κ * M) * Q) := by ring
        _ ≤ ((1 + θ) * (m - κ * M)) * ((m + 1) * (ε * V)) := by rw [h2] at h1; exact h1.trans h3
        _ = _ := by ring
    have h5 := le_of_mul_le_mul_left h4 hmM
    have h6 : (0 : ℝ) < m + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ h6]
    calc R' * Q ≤ (1 + θ) * ((m + 1) * (ε * V)) := h5
      _ = (1 + θ) * (ε * V) * (m + 1) := by ring
  have hIV : ε * (Vε + c * b) ≤ ε * ((1 + θ) * V) := by
    calc ε * (Vε + c * b) = ε * Vε + c * (ε * b) := by ring
      _ ≤ (1 + θ) * (ε * V) := hI.trans hIII
      _ = ε * ((1 + θ) * V) := by ring
  have hV' := le_of_mul_le_mul_left hIV hεpos
  linarith

/-- **Constant mean curvature implies umbilic**, every dimension `d = m + 1 ≥ 2`. -/
theorem umbilic_of_meanCurvature_eq {m : ℕ} (hd : finrank ℝ E = m + 1) (hm : 0 < m)
    (hρ : IsDefining ρ) {R : ℝ} (hR : 0 < R) (hH : ∀ x, ρ x = 0 → meanCurvature ρ x = m / R)
    {x₀ : E} (hx₀ : ρ x₀ = 0) {v : E} (hv : ⟪∇ ρ x₀, v⟫ = 0) :
    fderiv ℝ (normal ρ) x₀ v = R⁻¹ • v := by
  by_contra hnot
  obtain ⟨c, hc, δ, hδ, z₀, W, hWo, hW1, hball⟩ := exists_deficit hd hm hρ hR hH hx₀ hv hnot
  exact no_deficit hd hm hρ hR hH hc hδ hWo hW1 hball

end Alexandrov

end

section

/-! # Part 11. Alexandrov's theorem -/

open Metric Set Filter Topology Module MeasureTheory
open scoped Gradient RealInnerProductSpace ENNReal

namespace Alexandrov

section Positive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {ρ : E → ℝ}

/-- At a local minimum the second derivative is not negative. -/
lemma deriv_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ} {a : ℝ} (hm : IsLocalMin g a)
    (hc : ContinuousAt g a) : 0 ≤ deriv (deriv g) a := by
  have h1 := deriv_deriv_nonpos_of_isLocalMax (g := fun x => -g x) hm.neg hc.neg
  have h2 : deriv (fun x => -g x) = fun x => -deriv g x := funext fun x => deriv.fun_neg
  rw [h2, deriv.fun_neg] at h1
  linarith

/-- **The farthest point.** If `{ρ < 0}` is not empty, there is a boundary point where the mean
curvature is at least that of a ball that contains the region. -/
theorem exists_meanCurvature_ge {m : ℕ} (hd : finrank ℝ E = m + 1) (hρ : IsDefining ρ)
    (hne : {x | ρ x < 0}.Nonempty) : ∃ w, ρ w = 0 ∧ ∃ t > 0, m / t ≤ meanCurvature ρ w := by
  have hc := hρ.contDiff.continuous
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hK := isCompact_nonpos hρ
  -- a point outside of the region and the farthest point of the region
  obtain ⟨a, ha⟩ : ∃ a, 0 < ρ a := by
    by_contra h
    push Not at h
    exact NormedSpace.unbounded_univ ℝ E (hK.isBounded.subset fun x _ => h x)
  obtain ⟨x₁, hx₁⟩ := hne
  have hne' : {x | ρ x ≤ 0}.Nonempty := ⟨x₁, show ρ x₁ ≤ 0 from le_of_lt hx₁⟩
  obtain ⟨w, hw, hwmax⟩ := hK.exists_isMaxOn hne' (f := fun x => ‖x - a‖) (by fun_prop)
  have hw0 : ρ w ≤ 0 := hw
  set t := ‖w - a‖ with ht
  have htpos : 0 < t := by
    rw [ht, norm_pos_iff, sub_ne_zero]
    rintro rfl
    linarith
  have hle : ∀ x, ρ x ≤ 0 → ‖x - a‖ ≤ t := fun x hx => hwmax hx
  -- the open region lies in the open ball
  have hlt : ∀ x, ρ x < 0 → ‖x - a‖ < t := by
    intro x hx
    refine lt_of_le_of_ne (hle x hx.le) fun h => ?_
    have h1 := tendsto_add_smul x (x - a)
    obtain ⟨s, hs1, hs2⟩ := ((h1.eventually ((isOpen_lt hc continuous_const).mem_nhds hx)).and
      (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0)).exists
    have hs0 : (0 : ℝ) < s := hs2
    have h3 := hle _ (le_of_lt hs1)
    have h4 : x + s • (x - a) - a = (1 + s) • (x - a) := by module
    rw [h4, norm_smul, h, Real.norm_eq_abs, abs_of_pos (by linarith)] at h3
    nlinarith
  have hρw : ρ w = 0 := by
    refine le_antisymm hw0 (not_lt.1 fun h => ?_)
    exact lt_irrefl _ (hlt w h)
  have hg := hρ.regular w hρw
  have hG : 0 < ‖∇ ρ w‖ := norm_pos_iff.2 hg
  have hC : ContDiffAt ℝ 2 ρ w := hρ.contDiff.contDiffAt
  set n := normal ρ w with hn
  have hn1 : ‖n‖ = 1 := norm_normal hg
  -- the normal is radial
  have hnormal : w - t • n = a := by
    set u := t⁻¹ • (w - a) with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htpos), ← ht,
        inv_mul_cancel₀ htpos.ne']
    have huw : w - a = t • u := by rw [hu, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
    have hun : u = n := unit_eq_of_halfspace hu1 hn1 fun v hv => by
      -- a small step along `v` enters the region, which lies in the ball
      have h1 : ⟪∇ ρ w, v⟫ < 0 := by
        rw [gradient_eq_smul_normal, real_inner_smul_left]; exact mul_neg_of_pos_of_neg hG hv
      obtain ⟨s, hs1, hs2⟩ := ((eventually_neg_of_inner_neg (hC.differentiableAt two_ne_zero) hρw
        h1).and (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0)).exists
      have hs0 : (0 : ℝ) < s := hs2
      by_contra h3
      have h4 : 0 < ⟪u, v⟫ := not_le.1 h3
      have h5 := hlt _ hs1
      have h6 : w + s • v - a = t • u + s • v := by rw [← huw]; abel
      have h7 : t ^ 2 < ‖t • u + s • v‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, hu1, real_inner_smul_left, real_inner_smul_right,
          Real.norm_eq_abs, mul_one, sq_abs]
        have h8 : 0 < t * (s * ⟪u, v⟫) := by positivity
        nlinarith [sq_nonneg ‖s • v‖]
      rw [← h6] at h7
      exact absurd (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h7) (not_lt.2 h5.le)
    rw [← hun, ← huw]; abel
  refine ⟨w, hρw, t, htpos, ?_⟩
  -- second order
  have hsecond : ∀ v, ‖v‖ = 1 → ⟪n, v⟫ = 0 → 1 / t ≤ ⟪fderiv ℝ (normal ρ) w v, v⟫ := by
    intro v hv1 hv
    set y : ℝ → E := fun τ => w - t • n + ((t * Real.cos τ) • n + (t * Real.sin τ) • v) with hy
    have hy0 : y 0 = w := by simp [hy]
    have hysph : ∀ τ, ‖y τ - a‖ = t := by
      intro τ
      have h1 : ‖(t * Real.cos τ) • n + (t * Real.sin τ) • v‖ ^ 2 = t ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hv, norm_smul, norm_smul,
          hn1, hv1, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
        linear_combination t ^ 2 * Real.sin_sq_add_cos_sq τ
      have h2 : ‖(t * Real.cos τ) • n + (t * Real.sin τ) • v‖ = t :=
        (pow_left_inj₀ (norm_nonneg _) htpos.le two_ne_zero).1 h1
      simp only [hy]
      rw [hnormal, add_sub_cancel_left, h2]
    have hmin : IsLocalMin (fun τ => ρ (y τ)) 0 := by
      refine Eventually.of_forall fun τ => ?_
      simp only [hy0, hρw]
      exact not_lt.1 fun h => absurd (hlt _ h) (not_lt.2 (hysph τ).ge)
    have hyc : Continuous y := by simp only [hy]; fun_prop
    have h1 := deriv_deriv_nonneg_of_isLocalMin hmin (hc.comp hyc).continuousAt
    rw [hy, deriv_deriv_circle hC, inner_gradient_normal] at h1
    rw [inner_fderiv_normal hC hg hv]
    have h2 : ‖∇ ρ w‖ ≤ t * ⟪fderiv ℝ (∇ ρ) w v, v⟫ := by
      have h3 : t * ‖∇ ρ w‖ ≤ t * (t * ⟪fderiv ℝ (∇ ρ) w v, v⟫) := by nlinarith
      exact le_of_mul_le_mul_left h3 htpos
    rw [div_le_iff₀ htpos]
    calc (1 : ℝ) = ‖∇ ρ w‖⁻¹ * ‖∇ ρ w‖ := (inv_mul_cancel₀ hG.ne').symm
      _ ≤ ‖∇ ρ w‖⁻¹ * (t * ⟪fderiv ℝ (∇ ρ) w v, v⟫) := by gcongr
      _ = ‖∇ ρ w‖⁻¹ * ⟪fderiv ℝ (∇ ρ) w v, v⟫ * t := by ring
  -- trace over the tangent plane
  set K : Submodule ℝ E := (ℝ ∙ n)ᗮ with hKdef
  have hmem : ∀ v, v ∈ K ↔ ⟪n, v⟫ = 0 := fun v => Submodule.mem_orthogonal_singleton_iff_inner_right
  have hKd : finrank ℝ K = m := by
    have : Fact (finrank ℝ E = m + 1) := ⟨hd⟩
    exact Submodule.finrank_orthogonal_span_singleton (by rintro h; simp [h] at hn1)
  set A := fderiv ℝ (normal ρ) w with hA
  have hAK : ∀ v, (A : E →ₗ[ℝ] E) v ∈ K := fun v =>
    (hmem _).2 (inner_normal_fderiv_normal hC hg v)
  have htr : LinearMap.trace ℝ K ((A : E →ₗ[ℝ] E).restrict (fun v _ => hAK v)) =
      meanCurvature ρ w := LinearMap.trace_restrict_eq_of_forall_mem K _ hAK
  rw [← htr, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ K)]
  have hterm : ∀ i, 1 / t ≤ ⟪stdOrthonormalBasis ℝ K i,
      (A : E →ₗ[ℝ] E).restrict (fun v _ => hAK v) (stdOrthonormalBasis ℝ K i)⟫ := by
    intro i
    set v := stdOrthonormalBasis ℝ K i with hv
    have h1 : ‖(v : E)‖ = 1 := (stdOrthonormalBasis ℝ K).orthonormal.1 i
    have h2 := hsecond v h1 ((hmem _).1 v.2)
    rw [real_inner_comm] at h2
    exact h2
  calc (m : ℝ) / t = ∑ _i : Fin (finrank ℝ K), 1 / t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hKd, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i

end Positive

section Theorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {ρ : E → ℝ}

/-- **Alexandrov's theorem, given radius.** Let `ρ` be of class `C²` on a Euclidean space of
dimension `d ≥ 2`, `{ρ < 0}` bounded and `∇ρ ≠ 0` on `{ρ = 0}`. If the mean curvature of the boundary
`{ρ = 0}` is `(d - 1) / R` everywhere, then `{ρ < 0}` is the union of finitely many balls of radius
`R` whose closures are disjoint. -/
theorem alexandrov_radius (hd : 2 ≤ finrank ℝ E) (hρ : IsDefining ρ) {R : ℝ} (hR : 0 < R)
    (hH : ∀ x, ρ x = 0 → meanCurvature ρ x = (finrank ℝ E - 1) / R) :
    ∃ (k : ℕ) (a : Fin k → E), (∀ i j, i ≠ j → 2 * R < dist (a i) (a j)) ∧
      {x | ρ x < 0} = ⋃ i, ball (a i) R := by
  borelize E
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 := ⟨finrank ℝ E - 1, by omega⟩
  have hH' : ∀ x, ρ x = 0 → meanCurvature ρ x = m / R := by
    intro x hx
    rw [hH x hx, hm]; push_cast; ring
  exact balls_of_umbilic hd hρ hR fun x hx v hv =>
    umbilic_of_meanCurvature_eq hm (by omega) hρ hR hH' hx hv

/-- **Alexandrov's theorem.** Let `ρ` be of class `C²` on a Euclidean space of dimension `d ≥ 2`,
`{ρ < 0}` bounded and not empty, and `∇ρ ≠ 0` on `{ρ = 0}`. If the mean curvature of the boundary
`{ρ = 0}` is a constant `H`, then `H > 0`, and `{ρ < 0}` is the union of finitely many balls of radius
`(d - 1) / H` whose closures are disjoint. -/
theorem alexandrov (hd : 2 ≤ finrank ℝ E) (hρ : IsDefining ρ) {H : ℝ}
    (hH : ∀ x, ρ x = 0 → meanCurvature ρ x = H) (hne : {x | ρ x < 0}.Nonempty) :
    0 < H ∧ ∃ (k : ℕ) (a : Fin k → E),
      (∀ i j, i ≠ j → 2 * ((finrank ℝ E - 1) / H) < dist (a i) (a j)) ∧
      {x | ρ x < 0} = ⋃ i, ball (a i) ((finrank ℝ E - 1) / H) := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 := ⟨finrank ℝ E - 1, by omega⟩
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hdm : (finrank ℝ E : ℝ) - 1 = m := by rw [hm]; push_cast; ring
  have hHpos : 0 < H := by
    obtain ⟨w, hw, t, ht, hwt⟩ := exists_meanCurvature_ge hm hρ hne
    rw [hH w hw] at hwt
    exact lt_of_lt_of_le (by positivity) hwt
  refine ⟨hHpos, alexandrov_radius hd hρ (by rw [hdm]; positivity) fun x hx => ?_⟩
  rw [hH x hx, hdm]; field_simp

end Theorem

end Alexandrov

end

section

/-! # Part 12. The mean curvature belongs to the region; converse -/

open Metric Set Filter Topology Module MeasureTheory
open scoped Gradient RealInnerProductSpace ENNReal ContDiff

namespace Alexandrov

section Independence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ρ ρ₁ ρ₂ : E → ℝ} {x x₀ : E}

/-- A function that is constant on the level set of `ρ` through `x₀` has vanishing derivative in the
directions tangent to the level set. -/
lemma fderiv_tangent_eq_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : ContDiffAt ℝ 2 ρ x₀) (h0 : ρ x₀ = 0) (hx : ∇ ρ x₀ ≠ 0) {F : E → G}
    (hF : DifferentiableAt ℝ F x₀) {c : G} (hc : ∀ᶠ y in 𝓝 x₀, ρ y = 0 → F y = c) {v : E}
    (hv : ⟪∇ ρ x₀, v⟫ = 0) : fderiv ℝ F x₀ v = 0 := by
  set φ := graphData h hx with hφ
  set K := (ℝ ∙ ∇ ρ x₀)ᗮ with hK
  set P : E →L[ℝ] K := K.orthogonalProjectionOnto with hP
  have hlf0 : φ.leftFun φ.pt = 0 := h0
  have hψ0 : φ.implicitFunction 0 (P x₀) = x₀ := by
    have h1 := φ.implicitFunction_apply_image.self_of_nhds
    rwa [hlf0] at h1
  have hd : HasFDerivAt (φ.implicitFunction 0) (fderiv ℝ (φ.implicitFunction 0) (P x₀)) (P x₀) := by
    have h1 := φ.hasStrictFDerivAt_implicitFunction_fderiv.hasFDerivAt
    rwa [hlf0] at h1
  have hρψ : ∀ᶠ u in 𝓝 (P x₀), ρ (φ.implicitFunction 0 u) = 0 := by
    have h1 := φ.leftFun_implicitFunction
    have h2 : φ.prodFun φ.pt = ((0 : ℝ), P x₀) := by
      rw [ImplicitFunctionData.prodFun_apply, hlf0]; rfl
    rw [h2] at h1
    exact h1.curry_nhds.self_of_nhds
  have hψt : Tendsto (φ.implicitFunction 0) (𝓝 (P x₀)) (𝓝 x₀) := by
    have := hd.continuousAt
    rwa [ContinuousAt, hψ0] at this
  have h1 : (fun u => F (φ.implicitFunction 0 u)) =ᶠ[𝓝 (P x₀)] fun _ => c := by
    filter_upwards [hρψ, hψt.eventually hc] with u hu1 hu2 using hu2 hu1
  have h2 : HasFDerivAt F (fderiv ℝ F x₀) (φ.implicitFunction 0 (P x₀)) := by
    rw [hψ0]; exact hF.hasFDerivAt
  have h3 := (h2.comp (P x₀) hd).unique ((hasFDerivAt_const c (P x₀)).congr_of_eventuallyEq h1)
  have hvK : v ∈ K := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hv
  have h4 : fderiv ℝ (φ.implicitFunction 0) (P x₀) ⟨v, hvK⟩ = v := by
    have h5 := (φ.fderiv_implicitFunction_apply_eq_iff (x := ⟨v, hvK⟩) (y := v)).2 ⟨?_, ?_⟩
    · rwa [hlf0] at h5
    · show fderiv ℝ ρ x₀ v = 0
      rw [fderiv_apply_eq_inner, hv]
    · exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨v, hvK⟩ : K)
  have h5 := congrArg (fun L : K →L[ℝ] G => L ⟨v, hvK⟩) h3
  simpa [h4] using h5

/-- The outer normal is determined by the region. -/
lemma normal_eq_of_same_region (h₁ : DifferentiableAt ℝ ρ₁ x) (h₂ : DifferentiableAt ℝ ρ₂ x)
    (h₁0 : ρ₁ x = 0) (h₂0 : ρ₂ x = 0) (hx₁ : ∇ ρ₁ x ≠ 0) (hx₂ : ∇ ρ₂ x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ρ₁ y < 0 → ρ₂ y < 0) : normal ρ₂ x = normal ρ₁ x := by
  refine unit_eq_of_halfspace (norm_normal hx₂) (norm_normal hx₁) fun v hv => ?_
  have hG₁ : 0 < ‖∇ ρ₁ x‖ := norm_pos_iff.2 hx₁
  have hG₂ : 0 < ‖∇ ρ₂ x‖ := norm_pos_iff.2 hx₂
  have h1 : ⟪∇ ρ₁ x, v⟫ < 0 := by
    rw [gradient_eq_smul_normal, real_inner_smul_left]; exact mul_neg_of_pos_of_neg hG₁ hv
  by_contra h2
  have h3 : ⟪∇ ρ₂ x, v⟫ > 0 := by
    rw [gradient_eq_smul_normal, real_inner_smul_left]; exact mul_pos hG₂ (not_le.1 h2)
  -- `ρ₂ > 0` along `v`
  have h4 : ∀ᶠ s : ℝ in 𝓝[>] 0, -ρ₂ (x + s • v) < 0 := by
    have hneg : DifferentiableAt ℝ (fun y => -ρ₂ y) x := h₂.neg
    refine eventually_neg_of_inner_neg (ρ := fun y => -ρ₂ y) hneg (by simp [h₂0]) ?_
    rw [← fderiv_apply_eq_inner, fderiv_fun_neg, neg_apply, fderiv_apply_eq_inner]
    linarith
  obtain ⟨s, hs1, hs2, hs3⟩ := ((eventually_neg_of_inner_neg h₁ h₁0 h1).and
    (h4.and ((tendsto_add_smul x v).eventually hs))).exists
  linarith [hs3 hs1]

variable [FiniteDimensional ℝ E]

/-- The trace of the shape operator is the trace over the tangent plane. -/
lemma meanCurvature_eq_of_tangent {m : ℕ} (_hd : finrank ℝ E = m + 1) (h₁ : ContDiffAt ℝ 2 ρ₁ x)
    (h₂ : ContDiffAt ℝ 2 ρ₂ x) (hx₁ : ∇ ρ₁ x ≠ 0) (hx₂ : ∇ ρ₂ x ≠ 0)
    (hn : normal ρ₂ x = normal ρ₁ x)
    (hA : ∀ v, ⟪∇ ρ₁ x, v⟫ = 0 → fderiv ℝ (normal ρ₂) x v = fderiv ℝ (normal ρ₁) x v) :
    meanCurvature ρ₂ x = meanCurvature ρ₁ x := by
  set K : Submodule ℝ E := (ℝ ∙ normal ρ₁ x)ᗮ with hKdef
  have hmem : ∀ v, v ∈ K ↔ ⟪normal ρ₁ x, v⟫ = 0 := fun v =>
    Submodule.mem_orthogonal_singleton_iff_inner_right
  have hK₁ : ∀ v, (fderiv ℝ (normal ρ₁) x : E →ₗ[ℝ] E) v ∈ K := fun v =>
    (hmem _).2 (inner_normal_fderiv_normal h₁ hx₁ v)
  have hK₂ : ∀ v, (fderiv ℝ (normal ρ₂) x : E →ₗ[ℝ] E) v ∈ K := fun v =>
    (hmem _).2 (by rw [← hn]; exact inner_normal_fderiv_normal h₂ hx₂ v)
  have ht₁ : LinearMap.trace ℝ K ((fderiv ℝ (normal ρ₁) x : E →ₗ[ℝ] E).restrict
      (fun v _ => hK₁ v)) = meanCurvature ρ₁ x := LinearMap.trace_restrict_eq_of_forall_mem K _ hK₁
  have ht₂ : LinearMap.trace ℝ K ((fderiv ℝ (normal ρ₂) x : E →ₗ[ℝ] E).restrict
      (fun v _ => hK₂ v)) = meanCurvature ρ₂ x := LinearMap.trace_restrict_eq_of_forall_mem K _ hK₂
  rw [← ht₁, ← ht₂]
  congr 1
  ext v
  exact hA v ((inner_normal_eq_zero hx₁).1 ((hmem _).1 v.2))

/-- **The mean curvature is a property of the region**, not of the function that defines it. -/
theorem meanCurvature_eq_of_same_region (h₁ : ContDiffAt ℝ 2 ρ₁ x) (h₂ : ContDiffAt ℝ 2 ρ₂ x)
    (h₁0 : ρ₁ x = 0) (h₂0 : ρ₂ x = 0) (hx₁ : ∇ ρ₁ x ≠ 0) (hx₂ : ∇ ρ₂ x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, (ρ₁ y < 0 ↔ ρ₂ y < 0)) : meanCurvature ρ₂ x = meanCurvature ρ₁ x := by
  have hnt : Nontrivial E := ⟨⟨_, _, hx₁⟩⟩
  have hpos : 0 < finrank ℝ E := Module.finrank_pos
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 := ⟨finrank ℝ E - 1, by omega⟩
  -- the two boundaries and the two normals coincide near `x`
  have hN : ∀ᶠ y in 𝓝 x, ρ₁ y = 0 → normal ρ₂ y - normal ρ₁ y = 0 := by
    filter_upwards [hs.eventually_nhds, h₁.eventually (by simp), h₂.eventually (by simp),
      eventually_gradient_ne_zero h₁ hx₁, eventually_gradient_ne_zero h₂ hx₂]
      with y y1 y2 y3 y4 y5 y6
    have hd₁ : DifferentiableAt ℝ ρ₁ y := y2.differentiableAt two_ne_zero
    have hd₂ : DifferentiableAt ℝ ρ₂ y := y3.differentiableAt two_ne_zero
    have h0 : ρ₂ y = 0 := by
      refine le_antisymm ?_ (not_lt.1 fun h => ?_)
      · have hG : ⟪∇ ρ₁ y, -∇ ρ₁ y⟫ < 0 := by
          rw [inner_neg_right, real_inner_self_eq_norm_sq]
          have := norm_pos_iff.2 y4
          have : 0 < ‖∇ ρ₁ y‖ ^ 2 := by positivity
          linarith
        have h1 := tendsto_add_smul y (-∇ ρ₁ y)
        refine le_of_tendsto (hd₂.continuousAt.tendsto.comp h1) ?_
        filter_upwards [eventually_neg_of_inner_neg hd₁ y6 hG, h1.eventually y1] with s hs1 hs2
        exact (hs2.1 hs1).le
      · have := y1.self_of_nhds.2 h
        linarith
    rw [normal_eq_of_same_region hd₁ hd₂ y6 h0 y4 y5 (y1.mono fun z hz => hz.1), sub_self]
  have hn := normal_eq_of_same_region (h₁.differentiableAt two_ne_zero)
    (h₂.differentiableAt two_ne_zero) h₁0 h₂0 hx₁ hx₂ (hs.mono fun z hz => hz.1)
  have hA₁ := (contDiffAt_normal h₁ hx₁).differentiableAt one_ne_zero
  have hA₂ := (contDiffAt_normal h₂ hx₂).differentiableAt one_ne_zero
  refine meanCurvature_eq_of_tangent hm h₁ h₂ hx₁ hx₂ hn fun v hv => ?_
  have h3 := fderiv_tangent_eq_zero h₁ h₁0 hx₁ (F := fun y => normal ρ₂ y - normal ρ₁ y)
    (hA₂.sub hA₁) hN hv
  rw [fderiv_fun_sub hA₂ hA₁, sub_apply, sub_eq_zero] at h3
  exact h3

end Independence

section Balls

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

/-- The function `|x - a|² - R²`. -/
noncomputable def ballFun (a : E) (R : ℝ) (x : E) : ℝ := ‖x - a‖ ^ 2 - R ^ 2

lemma contDiff_ballFun (a : E) (R : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (ballFun a R) :=
  ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const

lemma gradient_ballFun (a : E) (R : ℝ) (x : E) : ∇ (ballFun a R) x = (2 : ℝ) • (x - a) := by
  refine HasGradientAt.gradient ?_
  have h1 : HasFDerivAt (fun y : E => ‖y - a‖ ^ 2) (2 • (innerSL ℝ (x - a)).comp
      (ContinuousLinearMap.id ℝ E)) x := ((hasFDerivAt_id x).sub_const a).norm_sq
  have h2 : HasFDerivAt (ballFun a R) (2 • (innerSL ℝ (x - a)).comp
      (ContinuousLinearMap.id ℝ E)) x := h1.sub_const (R ^ 2)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h2.congr_fderiv ?_
  ext v
  simp [two_smul]

/-- **Mean curvature of a sphere of radius `R`: `(d - 1) / R`.** -/
theorem meanCurvature_ballFun (a : E) {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x - a‖ = R) :
    meanCurvature (ballFun a R) x = (finrank ℝ E - 1) / R := by
  have hxa : x - a ≠ 0 := by rw [← norm_pos_iff, hx]; exact hR
  have hg : ∇ (ballFun a R) x ≠ 0 := by
    rw [gradient_ballFun]; exact smul_ne_zero two_ne_zero hxa
  have h1 := norm_mul_meanCurvature (contDiff_ballFun a R (n := 2)).contDiffAt hg
  have h2 : ∇ (ballFun a R) = fun y => (2 : ℝ) • (y - a) := funext fun y => gradient_ballFun a R y
  have h3 : fderiv ℝ (∇ (ballFun a R)) x = (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
    rw [h2]
    exact (((hasFDerivAt_id x).sub_const a).const_smul (2 : ℝ)).fderiv
  have h4 : divergence (∇ (ballFun a R)) x = 2 * finrank ℝ E := by
    rw [divergence, h3, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
    congr 1
    exact LinearMap.trace_id ℝ E
  rw [h4, h3, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_normal hg, gradient_ballFun, norm_smul, hx] at h1
  rw [eq_div_iff hR.ne']
  simp at h1
  linarith

variable {k : ℕ} {a : Fin k → E} {R : ℝ}

/-- A function that defines the union of the balls of radius `R` about `a 0, …, a (k-1)`. -/
noncomputable def ballsFun (a : Fin k → E) (R : ℝ) (x : E) : ℝ := ∏ i, ballFun (a i) R x

lemma ballFun_neg_iff (a : E) (hR : 0 < R) {x : E} : ballFun a R x < 0 ↔ x ∈ ball a R := by
  rw [ballFun, sub_neg, mem_ball_iff_norm]
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero

lemma ballFun_pos_of_near (ha : ∀ i j, i ≠ j → 2 * R < dist (a i) (a j)) (hR : 0 < R) {i j : Fin k}
    (hij : i ≠ j) {x : E} (hx : ‖x - a i‖ ≤ R) : 0 < ballFun (a j) R x := by
  have h1 := ha i j hij
  have h2 := dist_triangle_left (a i) (a j) x
  rw [dist_eq_norm x (a i), dist_eq_norm x (a j)] at h2
  have h3 : R < ‖x - a j‖ := by linarith
  rw [ballFun, sub_pos]
  exact pow_lt_pow_left₀ h3 hR.le two_ne_zero

lemma ballsFun_eq (i : Fin k) (x : E) :
    ballsFun a R x = ballFun (a i) R x * ∏ j ∈ Finset.univ.erase i, ballFun (a j) R x :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

lemma rest_pos (ha : ∀ i j, i ≠ j → 2 * R < dist (a i) (a j)) (hR : 0 < R) (i : Fin k) {x : E}
    (hx : ‖x - a i‖ ≤ R) : 0 < ∏ j ∈ Finset.univ.erase i, ballFun (a j) R x :=
  Finset.prod_pos fun _ hj => ballFun_pos_of_near ha hR (Finset.ne_of_mem_erase hj).symm hx

lemma ballsFun_neg_iff (ha : ∀ i j, i ≠ j → 2 * R < dist (a i) (a j)) (hR : 0 < R) {x : E} :
    ballsFun a R x < 0 ↔ x ∈ ⋃ i, ball (a i) R := by
  constructor
  · intro h
    by_contra h1
    simp only [mem_iUnion, not_exists] at h1
    have h2 : 0 ≤ ballsFun a R x := Finset.prod_nonneg fun i _ =>
      not_lt.1 fun h3 => h1 i ((ballFun_neg_iff (a i) hR).1 h3)
    linarith
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [ballsFun_eq i]
    exact mul_neg_of_neg_of_pos ((ballFun_neg_iff (a i) hR).2 hi)
      (rest_pos ha hR i (mem_ball_iff_norm.1 hi).le)

lemma exists_of_ballsFun_eq_zero (hR : 0 < R) {x : E} (hx : ballsFun a R x = 0) :
    ∃ i, ‖x - a i‖ = R := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 hx
  refine ⟨i, ?_⟩
  rw [ballFun, sub_eq_zero] at hi
  exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 hi

lemma gradient_ballsFun_ne_zero (ha : ∀ i j, i ≠ j → 2 * R < dist (a i) (a j)) (hR : 0 < R)
    {i : Fin k} {x : E} (hx : ‖x - a i‖ = R) : ∇ (ballsFun a R) x ≠ 0 := by
  have h1 : ballsFun a R = fun y => ballFun (a i) R y *
      ∏ j ∈ Finset.univ.erase i, ballFun (a j) R y := funext fun y => ballsFun_eq i y
  have h2 : DifferentiableAt ℝ (ballFun (a i) R) x :=
    (contDiff_ballFun (a i) R (n := 1)).differentiable one_ne_zero x
  have h3 : DifferentiableAt ℝ (fun y => ∏ j ∈ Finset.univ.erase i, ballFun (a j) R y) x :=
    (contDiff_prod fun j _ => contDiff_ballFun (a j) R (n := 1)).differentiable one_ne_zero x
  have h4 : ballFun (a i) R x = 0 := by rw [ballFun, hx, sub_self]
  have h5 : fderiv ℝ (ballsFun a R) x (x - a i) =
      (∏ j ∈ Finset.univ.erase i, ballFun (a j) R x) * (2 * R ^ 2) := by
    rw [h1, fderiv_fun_mul h2 h3, h4, zero_smul, zero_add, smul_apply, fderiv_apply_eq_inner,
      gradient_ballFun, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, smul_eq_mul]
  intro h6
  rw [fderiv_apply_eq_inner, h6, inner_zero_left] at h5
  have h7 := rest_pos ha hR i hx.le
  have h8 : 0 < (∏ j ∈ Finset.univ.erase i, ballFun (a j) R x) * (2 * R ^ 2) := by positivity
  linarith

/-- **Converse of Alexandrov's theorem.** Finitely many balls of radius `R` with disjoint closures
form a bounded region with boundary of class `C²` (even smooth) and mean curvature `(d - 1) / R`. -/
theorem balls_isDefining (hR : 0 < R) (ha : ∀ i j, i ≠ j → 2 * R < dist (a i) (a j)) :
    IsDefining (ballsFun a R) ∧ {x | ballsFun a R x < 0} = ⋃ i, ball (a i) R ∧
      ∀ x, ballsFun a R x = 0 → meanCurvature (ballsFun a R) x = (finrank ℝ E - 1) / R := by
  have hset : {x | ballsFun a R x < 0} = ⋃ i, ball (a i) R := by
    ext x; exact ballsFun_neg_iff ha hR
  have hC : ContDiff ℝ 2 (ballsFun a R) := contDiff_prod fun j _ => contDiff_ballFun (a j) R
  refine ⟨⟨hC, ?_, fun x hx => ?_⟩, hset, fun x hx => ?_⟩
  · rw [hset]; exact (Bornology.isBounded_iUnion).2 fun i => isBounded_ball
  · obtain ⟨i, hi⟩ := exists_of_ballsFun_eq_zero hR hx
    exact gradient_ballsFun_ne_zero ha hR hi
  · obtain ⟨i, hi⟩ := exists_of_ballsFun_eq_zero hR hx
    have hg : ∇ (ballFun (a i) R) x ≠ 0 := by
      rw [gradient_ballFun]
      refine smul_ne_zero two_ne_zero ?_
      rw [← norm_pos_iff, hi]; exact hR
    rw [← meanCurvature_ballFun (a i) hR hi]
    refine meanCurvature_eq_of_same_region (contDiff_ballFun (a i) R (n := 2)).contDiffAt
      hC.contDiffAt (by rw [ballFun, hi, sub_self]) hx hg (gradient_ballsFun_ne_zero ha hR hi) ?_
    have h1 : ContinuousAt (fun y => ∏ j ∈ Finset.univ.erase i, ballFun (a j) R y) x :=
      (contDiff_prod fun j _ => contDiff_ballFun (a j) R (n := 1)).continuous.continuousAt
    filter_upwards [h1.eventually (lt_mem_nhds (rest_pos ha hR i hi.le))] with y hy
    rw [ballsFun_eq i]
    exact ⟨fun h => mul_neg_of_neg_of_pos h hy, fun h => by
      by_contra h2
      exact absurd h (not_lt.2 (mul_nonneg (not_lt.1 h2) hy.le))⟩

/-- **Alexandrov's theorem as an equivalence.** Among the bounded regions with boundary of class `C²`
those with mean curvature `(d - 1) / R` everywhere are exactly the unions of finitely many balls of
radius `R` with disjoint closures. -/
theorem alexandrov_iff (hd : 2 ≤ finrank ℝ E) (hR : 0 < R) (Ω : Set E) :
    (∃ ρ : E → ℝ, IsDefining ρ ∧ Ω = {x | ρ x < 0} ∧
        ∀ x, ρ x = 0 → meanCurvature ρ x = (finrank ℝ E - 1) / R) ↔
      ∃ (k : ℕ) (a : Fin k → E), (∀ i j, i ≠ j → 2 * R < dist (a i) (a j)) ∧
        Ω = ⋃ i, ball (a i) R := by
  constructor
  · rintro ⟨ρ, hρ, rfl, hH⟩
    exact alexandrov_radius hd hρ hR hH
  · rintro ⟨k, a, ha, rfl⟩
    obtain ⟨h1, h2, h3⟩ := balls_isDefining hR ha
    exact ⟨ballsFun a R, h1, h2.symm, h3⟩

end Balls

end Alexandrov

end

section

/-! # Part 13. First variation of the perimeter -/

open Metric Set Filter Topology Module MeasureTheory
open scoped Gradient RealInnerProductSpace ENNReal ContDiff NNReal

namespace Alexandrov

/-! ### The determinant near the identity -/

section DetExpansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `det (1 + S) = 1 + tr S + o(|S|)`, uniformly in the operator `S`. -/
lemma det_one_add_expansion {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ S : E →L[ℝ] E, ‖S‖ ≤ r →
      |(1 + S).det - 1 - LinearMap.trace ℝ E (S : E →ₗ[ℝ] E)| ≤ η * ‖S‖ := by
  classical
  set b := stdOrthonormalBasis ℝ E with hb
  let M : (E →L[ℝ] E) → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ := fun S =>
    LinearMap.toMatrix b.toBasis b.toBasis (S : E →ₗ[ℝ] E)
  have hM : ∀ S i j, M S i j = ⟪b i, S (b j)⟫ := by
    intro S i j
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  have hdet : ∀ S : E →L[ℝ] E, S.det = (M S).det := fun S =>
    (LinearMap.det_toMatrix b.toBasis (S : E →ₗ[ℝ] E)).symm
  -- differentiability
  let F : (E →L[ℝ] E) → ℝ := fun S => (1 + S).det
  have hF : DifferentiableAt ℝ F 0 := by
    have h1 : F = fun S => ∑ σ : Equiv.Perm (Fin (finrank ℝ E)),
        Equiv.Perm.sign σ • ∏ i, ⟪b (σ i), (1 + S) (b i)⟫ := by
      funext S
      show (1 + S).det = _
      rw [hdet, Matrix.det_apply]
      simp only [hM]
    have h2 : ∀ i j, ContDiff ℝ 1 fun S : E →L[ℝ] E => ⟪b i, (1 + S) (b j)⟫ := by
      intro i j
      exact contDiff_const.inner ℝ ((contDiff_const.add contDiff_id).clm_apply contDiff_const)
    have h3 : ContDiff ℝ 1 F := by
      rw [h1]
      refine ContDiff.sum fun σ _ => ?_
      exact (contDiff_prod fun i _ => h2 (σ i) i).const_smul (Equiv.Perm.sign σ : ℤˣ)
    exact h3.differentiable one_ne_zero 0
  -- the derivative is the trace
  have hder : ∀ S : E →L[ℝ] E, fderiv ℝ F 0 S = LinearMap.trace ℝ E (S : E →ₗ[ℝ] E) := by
    intro S
    have h1 : HasDerivAt (fun r : ℝ => F (r • S)) (fderiv ℝ F 0 S) 0 := by
      have h2 : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • S) := by rw [zero_smul]; exact hF.hasFDerivAt
      have h3 : HasDerivAt (fun r : ℝ => r • S) S 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const S
      exact h2.comp_hasDerivAt (0 : ℝ) h3
    set q := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • (M S).map Polynomial.C)).divX.divX with hq
    have h4 : (fun r : ℝ => F (r • S)) = fun r => 1 + Matrix.trace (M S) * r + q.eval r * r ^ 2 := by
      funext r
      show (1 + r • S).det = _
      have h5 : M (1 + r • S) = 1 + r • M S := by
        ext i j
        rw [hM, Matrix.add_apply, Matrix.smul_apply, hM, add_apply, inner_add_right, smul_apply,
          real_inner_smul_right, smul_eq_mul]
        congr 1
        show ⟪b i, b j⟫ = _
        rw [Matrix.one_apply, orthonormal_iff_ite.1 b.orthonormal i j]
      rw [hdet, h5, Matrix.det_one_add_smul]
    have h6 : HasDerivAt (fun r : ℝ => 1 + Matrix.trace (M S) * r + q.eval r * r ^ 2)
        (Matrix.trace (M S)) 0 := by
      have a1 : HasDerivAt (fun r : ℝ => 1 + Matrix.trace (M S) * r) (Matrix.trace (M S)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Matrix.trace (M S))).const_add 1
      have a2 : HasDerivAt (fun r : ℝ => q.eval r * r ^ 2) 0 0 := by
        have := (q.hasDerivAt (0 : ℝ)).mul (hasDerivAt_pow 2 (0 : ℝ))
        simpa using! this
      exact (a1.add a2).congr_deriv (add_zero _)
    rw [h4] at h1
    rw [h1.unique h6]
    exact (LinearMap.trace_eq_matrix_trace ℝ b.toBasis (S : E →ₗ[ℝ] E)).symm
  have h1 := hF.hasFDerivAt.isLittleO.def hη
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨r / 2, by positivity, fun S hS => ?_⟩
  have h2 := hr' S (by rw [mem_ball_zero_iff]; linarith)
  have h3 : F 0 = 1 := by
    show ((1 : E →L[ℝ] E) + 0).det = 1
    rw [add_zero]; exact LinearMap.det_id
  rw [sub_zero, hder, h3, Real.norm_eq_abs] at h2
  exact h2

/-- The trace is bounded by the norm. -/
lemma abs_trace_le (S : E →L[ℝ] E) :
    |LinearMap.trace ℝ E (S : E →ₗ[ℝ] E)| ≤ finrank ℝ E * ‖S‖ := by
  set b := stdOrthonormalBasis ℝ E with hb
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |⟪b i, (S : E →ₗ[ℝ] E) (b i)⟫| ≤ ∑ _i : Fin (finrank ℝ E), ‖S‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
        calc |⟪b i, (S : E →ₗ[ℝ] E) (b i)⟫| ≤ ‖b i‖ * ‖S (b i)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖S‖ := by
            rw [h1, one_mul]
            calc ‖S (b i)‖ ≤ ‖S‖ * ‖b i‖ := S.le_opNorm _
              _ = ‖S‖ := by rw [h1, mul_one]
    _ = finrank ℝ E * ‖S‖ := by simp

end DetExpansion

/-! ### Perimeter and stationarity, definitions as in `HardSpheres.lean` -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Test fields: vector fields of class `C¹` with compact support. -/
def IsTestField (X : E → E) : Prop := ContDiff ℝ 1 X ∧ HasCompactSupport X

/-- **Perimeter** (De Giorgi): the supremum of `∫_Ω div X` over the test fields with `|X| ≤ 1`. -/
noncomputable def perimeter (Ω : Set E) : ℝ≥0∞ :=
  ⨆ (X : E → E) (_ : IsTestField X ∧ ∀ x, ‖X x‖ ≤ 1), ENNReal.ofReal (∫ x in Ω, divergence X x)

/-- Energy `σ · surface - μ · volume`. -/
noncomputable def energy (σ μ : ℝ) (Ω : Set E) : ℝ :=
  σ * (perimeter Ω).toReal - μ * volume.real Ω

/-- Deformation of space along the vector field `X`: `x ↦ x + t X(x)`. -/
def deform (X : E → E) (t : ℝ) (x : E) : E := x + t • X x

/-- `Ω` is **stationary**: under every deformation along a test field the energy does not change to
first order. -/
def IsStationary (σ μ : ℝ) (Ω : Set E) : Prop :=
  ∀ X, IsTestField X → HasDerivAt (fun t => energy σ μ (deform X t '' Ω)) 0 0

end Defs

/-! ### Integrals over thin shells of `C¹` functions -/

section ShellLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
variable {ρ : E → ℝ} {Y : E → E}

lemma continuous_divergence (hY : ContDiff ℝ 1 Y) : Continuous (divergence Y) :=
  continuous_trace.comp (hY.continuous_fderiv one_ne_zero)

lemma divergence_eq_zero_of_notMem {x : E} (hx : x ∉ tsupport Y) : divergence Y x = 0 := by
  have h : Y =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [divergence, h.fderiv_eq]; simp

lemma integrable_divergence (hY : IsTestField Y) : Integrable (divergence Y) :=
  (continuous_divergence hY.1).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hY.2 fun _ hx => divergence_eq_zero_of_notMem hx)

lemma integrable_fderiv_apply (hρ : ContDiff ℝ 1 ρ) (hY : IsTestField Y) :
    Integrable fun x => fderiv ℝ ρ x (Y x) := by
  refine ((hρ.continuous_fderiv one_ne_zero).clm_apply
    hY.1.continuous).integrable_of_hasCompactSupport (HasCompactSupport.intro hY.2 fun x hx => ?_)
  rw [image_eq_zero_of_notMem_tsupport hx, map_zero]

lemma prim_nonneg (ε : ℝ) (n : ℕ) (r : ℝ) : 0 ≤ prim ε n r := by
  rcases le_total 0 r with hr | hr
  · rw [prim_eq_zero ε n hr]
  · exact intervalIntegral.integral_nonneg hr fun s _ => cut_nonneg ε n s

lemma prim_of_le {ε : ℝ} (n : ℕ) {r : ℝ} (hr : r ≤ -ε) : prim ε n r = prim ε n (-ε) := by
  have hc := (contDiff_cut ε n).continuous
  rw [prim, prim, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable r (-ε)) (hc.intervalIntegrable (-ε) 0)]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro s hs
    rw [uIcc_of_le hr] at hs
    exact cut_eq_zero_of_le ε n hs.2

lemma tendsto_prim {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n => prim ε n (-ε)) atTop (𝓝 ε) := by
  have h1 : ∫ _ in (-ε)..0, (1 : ℝ) = ε := by simp
  suffices h : Tendsto (fun n => prim ε n (-ε)) atTop (𝓝 (∫ _ in (-ε)..0, (1 : ℝ))) by rwa [h1] at h
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => (contDiff_cut ε n).continuous.aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun s _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _ _)]; exact cut_le_one _ _ _
  · simp
  · have h2 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by simp [ae_iff]
    filter_upwards [h2] with s hs0 hs
    rw [uIoc_of_le (by linarith)] at hs
    exact tendsto_cut hs.1 (lt_of_le_of_ne hs.2 hs0)

/-- `ε ∫_Ω div Y` and `∫ ⟨∇ρ, Y⟩` over the shell differ by at most `ε ∫ |div Y|` over the shell. -/
lemma shell_div_error (hρ : ContDiff ℝ 1 ρ) (hY : IsTestField Y) {ε : ℝ} (hε : 0 < ε) :
    |ε * (∫ x in {x | ρ x < 0}, divergence Y x) - ∫ x in shell ρ ε, fderiv ℝ ρ x (Y x)| ≤
      ε * ∫ x in shell ρ ε, |divergence Y x| := by
  have hc := hρ.continuous
  have hΩm : MeasurableSet {x | ρ x < 0} := (isOpen_lt hc continuous_const).measurableSet
  have hSm : MeasurableSet (shell ρ ε) := (isOpen_shell hc ε).measurableSet
  have hZ := integrable_divergence hY
  have hpc : ∀ n, ContDiff ℝ 1 fun y => prim ε n (ρ y) := fun n => (contDiff_prim ε n).comp hρ
  have hpZ : ∀ n, Integrable fun x => prim ε n (ρ x) * divergence Y x := fun n => by
    refine ((hpc n).continuous.mul (continuous_divergence hY.1)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hY.2 fun x hx => ?_)
    show prim ε n (ρ x) * divergence Y x = 0
    rw [divergence_eq_zero_of_notMem hx, mul_zero]
  have hcY : ∀ n, Integrable fun x => cut ε n (ρ x) * fderiv ℝ ρ x (Y x) := fun n => by
    refine (((contDiff_cut ε n).continuous.comp hc).mul ((hρ.continuous_fderiv
      one_ne_zero).clm_apply hY.1.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hY.2 fun x hx => ?_)
    show cut ε n (ρ x) * fderiv ℝ ρ x (Y x) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, map_zero, mul_zero]
  -- integration by parts
  have h1 : ∀ n, ∫ x, cut ε n (ρ x) * fderiv ℝ ρ x (Y x) = ∫ x, prim ε n (ρ x) * divergence Y x := by
    intro n
    have hX : ContDiff ℝ 1 fun x => prim ε n (ρ x) • Y x := (hpc n).smul hY.1
    have hXs : HasCompactSupport fun x => prim ε n (ρ x) • Y x := hY.2.smul_left
    have h2 := integral_divergence_eq_zero hX hXs
    have h3 : ∀ x, divergence (fun x => prim ε n (ρ x) • Y x) x =
        prim ε n (ρ x) * divergence Y x - cut ε n (ρ x) * fderiv ℝ ρ x (Y x) := by
      intro x
      have h4 : HasFDerivAt (fun y => prim ε n (ρ y)) ((-cut ε n (ρ x)) • fderiv ℝ ρ x) x :=
        (hasDerivAt_prim ε n (ρ x)).comp_hasFDerivAt x (hρ.differentiable one_ne_zero x).hasFDerivAt
      rw [divergence_smul h4.differentiableAt (hY.1.differentiable one_ne_zero x), h4.fderiv,
        smul_apply, smul_eq_mul]
      ring
    simp_rw [h3] at h2
    rw [integral_sub (hpZ n) (hcY n), sub_eq_zero] at h2
    exact h2.symm
  have h2 : Tendsto (fun n => ∫ x, prim ε n (ρ x) * divergence Y x) atTop
      (𝓝 (∫ x in shell ρ ε, fderiv ℝ ρ x (Y x))) := by
    simp_rw [← h1]
    exact tendsto_integral_cut hc (integrable_fderiv_apply hρ hY).integrableOn
  -- the error for finite `n`
  have h3 : ∀ n, |ε * (∫ x in {x | ρ x < 0}, divergence Y x) - ∫ x, prim ε n (ρ x) * divergence Y x| ≤
      ε * (∫ x in shell ρ ε, |divergence Y x|) +
        (ε - prim ε n (-ε)) * ∫ x, |divergence Y x| := by
    intro n
    have e1 : ε * ∫ x in {x | ρ x < 0}, divergence Y x =
        ∫ x, {x | ρ x < 0}.indicator (fun x => ε * divergence Y x) x := by
      rw [integral_indicator hΩm, integral_const_mul]
    have i1 : Integrable ({x | ρ x < 0}.indicator fun x => ε * divergence Y x) :=
      (hZ.const_mul ε).indicator hΩm
    have e2 : ε * (∫ x in shell ρ ε, |divergence Y x|) =
        ∫ x, (shell ρ ε).indicator (fun x => ε * |divergence Y x|) x := by
      rw [integral_indicator hSm, integral_const_mul]
    have i2 : Integrable ((shell ρ ε).indicator fun x => ε * |divergence Y x|) :=
      (hZ.abs.const_mul ε).indicator hSm
    rw [e1, ← integral_sub i1 (hpZ n), e2, ← integral_const_mul, ← integral_add i2 (hZ.abs.const_mul _)]
    refine (abs_integral_le_integral_abs).trans (integral_mono (i1.sub (hpZ n)).abs
      (i2.add (hZ.abs.const_mul _)) fun x => ?_)
    have hp0 := prim_nonneg ε n (ρ x)
    have hp1 := prim_le hε n (ρ x)
    have hp2 := prim_le hε n (-ε)
    have hZ0 := abs_nonneg (divergence Y x)
    show |{x | ρ x < 0}.indicator (fun x => ε * divergence Y x) x - prim ε n (ρ x) * divergence Y x| ≤
      (shell ρ ε).indicator (fun x => ε * |divergence Y x|) x + (ε - prim ε n (-ε)) * |divergence Y x|
    by_cases hx : ρ x < 0
    · rw [indicator_of_mem (show x ∈ {x | ρ x < 0} from hx), ← sub_mul, abs_mul,
        abs_of_nonneg (by linarith)]
      by_cases hx' : -ε < ρ x
      · rw [indicator_of_mem (show x ∈ shell ρ ε from ⟨hx', hx⟩)]
        nlinarith
      · rw [indicator_of_notMem (fun h : x ∈ shell ρ ε => hx' h.1), prim_of_le n (not_lt.1 hx'), zero_add]
    · rw [indicator_of_notMem (show x ∉ {x | ρ x < 0} from hx),
        indicator_of_notMem (fun h : x ∈ shell ρ ε => hx h.2), prim_eq_zero ε n (not_lt.1 hx)]
      simp only [zero_mul, sub_zero, abs_zero, zero_add]
      exact mul_nonneg (by linarith) hZ0
  have h4 : Tendsto (fun n => ε * (∫ x in shell ρ ε, |divergence Y x|) +
      (ε - prim ε n (-ε)) * ∫ x, |divergence Y x|) atTop
      (𝓝 (ε * (∫ x in shell ρ ε, |divergence Y x|) + (ε - ε) * ∫ x, |divergence Y x|)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.sub (tendsto_prim hε)).mul_const _)
  rw [sub_self, zero_mul, add_zero] at h4
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub h2).abs) h4 h3

/-- **Divergence theorem by thin shells**, for a function `ρ` of class `C¹`:
`(1/ε) ∫ ⟨∇ρ, Y⟩` over `{-ε < ρ < 0}` tends to `∫ div Y` over `{ρ < 0}`. -/
theorem tendsto_shell_div (hρ : ContDiff ℝ 1 ρ) (hY : IsTestField Y) :
    Tendsto (fun ε : ℝ => ε⁻¹ * ∫ x in shell ρ ε, fderiv ℝ ρ x (Y x)) (𝓝[>] 0)
      (𝓝 (∫ x in {x | ρ x < 0}, divergence Y x)) := by
  have hc := hρ.continuous
  have hZ := integrable_divergence hY
  have h1 : Tendsto (fun ε : ℝ => ∫ x in shell ρ ε, |divergence Y x|) (𝓝[>] 0) (𝓝 0) := by
    have h2 : ∀ ε : ℝ, ∫ x in shell ρ ε, |divergence Y x| =
        ∫ x, (shell ρ ε).indicator (fun x => |divergence Y x|) x := fun ε =>
      (integral_indicator (isOpen_shell hc ε).measurableSet).symm
    simp_rw [h2]
    suffices h : Tendsto (fun ε : ℝ => ∫ x, (shell ρ ε).indicator (fun x => |divergence Y x|) x)
        (𝓝[>] 0) (𝓝 (∫ _ : E, (0 : ℝ))) by simpa using h
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |divergence Y x|) ?_ ?_
      hZ.abs ?_
    · exact Eventually.of_forall fun ε =>
        (hZ.abs.indicator (isOpen_shell hc ε).measurableSet).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) x)]
      exact indicator_le_self' (fun _ _ => abs_nonneg _) x
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      by_cases hx : ρ x < 0
      · have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < -ρ x :=
          (gt_mem_nhds (neg_pos.2 hx)).filter_mono nhdsWithin_le_nhds
        filter_upwards [h4] with ε hε
        exact (indicator_of_notMem (fun h : x ∈ shell ρ ε => by linarith [h.1]) _).symm
      · exact Eventually.of_forall fun ε =>
          (indicator_of_notMem (fun h : x ∈ shell ρ ε => hx h.2) _).symm
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0)] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  have h2 := shell_div_error hρ hY hε0
  rw [dist_comm, Real.dist_eq]
  have h3 : (∫ x in {x | ρ x < 0}, divergence Y x) - ε⁻¹ * ∫ x in shell ρ ε, fderiv ℝ ρ x (Y x) =
      ε⁻¹ * (ε * (∫ x in {x | ρ x < 0}, divergence Y x) - ∫ x in shell ρ ε, fderiv ℝ ρ x (Y x)) := by
    field_simp
  rw [h3, abs_mul, abs_of_pos (inv_pos.2 hε0)]
  calc ε⁻¹ * |ε * (∫ x in {x | ρ x < 0}, divergence Y x) - ∫ x in shell ρ ε, fderiv ℝ ρ x (Y x)|
      ≤ ε⁻¹ * (ε * ∫ x in shell ρ ε, |divergence Y x|) :=
        mul_le_mul_of_nonneg_left h2 (inv_pos.2 hε0).le
    _ = ∫ x in shell ρ ε, |divergence Y x| := by field_simp

end ShellLimit

end Alexandrov

end

section

open Metric Set Filter Topology Module MeasureTheory
open scoped Gradient RealInnerProductSpace ENNReal ContDiff NNReal

namespace Alexandrov

/-! ### Pointwise expansions -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- First order expansion of the solution of `w + t T w = Y`. -/
lemma inner_solution_bounds {L t : ℝ} (hL : 0 ≤ L) (ht : |t| * L ≤ 1 / 2) {T : E →L[ℝ] E}
    (hT : ‖T‖ ≤ L) {N Y w : E} (hN : ‖N‖ = 1) (hY : ‖Y‖ ≤ 1) (hw : w + t • T w = Y) :
    |⟪N, w⟫ - (⟪N, Y⟫ - t * ⟪N, T N⟫ - t * ⟪N, T (Y - N)⟫)| ≤ 2 * L ^ 2 * t ^ 2 ∧
      |⟪N, T (Y - N)⟫| ≤ L * ‖Y - N‖ := by
  have h1 : ‖w‖ ≤ 2 := by
    have h2 : w = Y - t • T w := by rw [← hw]; abel
    have h3 : ‖w‖ ≤ 1 + |t| * L * ‖w‖ := by
      calc ‖w‖ = ‖Y - t • T w‖ := by rw [← h2]
        _ ≤ ‖Y‖ + ‖t • T w‖ := norm_sub_le _ _
        _ ≤ 1 + |t| * L * ‖w‖ := by
          rw [norm_smul, Real.norm_eq_abs, mul_assoc]
          refine add_le_add hY (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t))
          exact (T.le_opNorm w).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg w))
    nlinarith [norm_nonneg w]
  constructor
  · have h2 : w = Y - t • T Y + t ^ 2 • T (T w) := by
      have h3 : Y = w + t • T w := hw.symm
      rw [h3, map_add, map_smul]; module
    have h4 : ⟪N, w⟫ - (⟪N, Y⟫ - t * ⟪N, T N⟫ - t * ⟪N, T (Y - N)⟫) = t ^ 2 * ⟪N, T (T w)⟫ := by
      conv_lhs => rw [h2]
      rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, map_sub,
        inner_sub_right]
      ring
    rw [h4, abs_mul, abs_of_nonneg (sq_nonneg t)]
    have h5 : |⟪N, T (T w)⟫| ≤ 2 * L ^ 2 := by
      calc |⟪N, T (T w)⟫| ≤ ‖N‖ * ‖T (T w)‖ := abs_real_inner_le_norm _ _
        _ = ‖T (T w)‖ := by rw [hN, one_mul]
        _ ≤ ‖T‖ * (‖T‖ * ‖w‖) :=
          (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg T))
        _ ≤ L * (L * 2) := by gcongr
        _ = 2 * L ^ 2 := by ring
    nlinarith [sq_nonneg t]
  · calc |⟪N, T (Y - N)⟫| ≤ ‖N‖ * ‖T (Y - N)‖ := abs_real_inner_le_norm _ _
      _ ≤ L * ‖Y - N‖ := by
        rw [hN, one_mul]
        exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))

/-- The algebra of the expansion: product of `1 + t θ + e` and `1 - t τ + s C t²`. -/
lemma product_expansion {t θ τ e C L τ₀ η' η s : ℝ} (hC0 : 0 ≤ C) (hL : 0 ≤ L) (hτ₀0 : 0 ≤ τ₀)
    (hη'0 : 0 ≤ η') (ht1 : |t| ≤ 1) (hs : |s| ≤ 1) (hθ : |θ| ≤ τ₀) (hτ : |τ| ≤ L)
    (he : |e| ≤ η' * L * |t|) (h9 : η' * L * (1 + L + C) ≤ η / 2)
    (ht5 : |t| * (C * (1 + τ₀) + L * τ₀) ≤ η / 2) :
    |(1 + t * θ + e) * (1 - t * τ + s * C * t ^ 2) - (1 + t * (θ - τ))| ≤ η * |t| := by
  have ht0 := abs_nonneg t
  have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have htθ : |t * θ| ≤ |t| * τ₀ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hθ ht0
  have htτ : |t * τ| ≤ |t| * L := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hτ ht0
  have e1 : (1 + t * θ + e) * (1 - t * τ + s * C * t ^ 2) - (1 + t * (θ - τ)) =
      e * (1 - t * τ + s * C * t ^ 2) + (s * C * t ^ 2) * (1 + t * θ) - (t * θ) * (t * τ) := by ring
  have h1 : |s * C * t ^ 2| ≤ C * |t| ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hC0, abs_of_nonneg (sq_nonneg t), hsq]
    have : |s| * C ≤ 1 * C := mul_le_mul_of_nonneg_right hs hC0
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_right this (sq_nonneg |t|)
  have h2 : |1 - t * τ + s * C * t ^ 2| ≤ 1 + L + C := by
    have h3 : |t| * L ≤ L := mul_le_of_le_one_left hL ht1
    have h4 : C * |t| ^ 2 ≤ C := mul_le_of_le_one_right hC0 (pow_le_one₀ ht0 ht1)
    have h5 := abs_le.1 htτ
    have h6 := abs_le.1 h1
    rw [abs_le]
    constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  have h3 : |1 + t * θ| ≤ 1 + τ₀ := by
    have h4 := mul_le_of_le_one_left hτ₀0 ht1
    have h5 := abs_le.1 htθ
    rw [abs_le]
    constructor <;> linarith [h5.1, h5.2]
  have h4 : |e * (1 - t * τ + s * C * t ^ 2)| ≤ η' * L * |t| * (1 + L + C) := by
    rw [abs_mul]; exact mul_le_mul he h2 (abs_nonneg _) (by positivity)
  have h5 : |(s * C * t ^ 2) * (1 + t * θ)| ≤ C * |t| ^ 2 * (1 + τ₀) := by
    rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
  have h6 : |(t * θ) * (t * τ)| ≤ (|t| * τ₀) * (|t| * L) := by
    rw [abs_mul]; exact mul_le_mul htθ htτ (abs_nonneg _) (by positivity)
  have h7 : η' * L * |t| * (1 + L + C) ≤ η / 2 * |t| := by
    calc η' * L * |t| * (1 + L + C) = η' * L * (1 + L + C) * |t| := by ring
      _ ≤ η / 2 * |t| := mul_le_mul_of_nonneg_right h9 ht0
  have h8 : C * |t| ^ 2 * (1 + τ₀) + (|t| * τ₀) * (|t| * L) ≤ η / 2 * |t| := by
    calc C * |t| ^ 2 * (1 + τ₀) + (|t| * τ₀) * (|t| * L) =
          |t| * (C * (1 + τ₀) + L * τ₀) * |t| := by ring
      _ ≤ η / 2 * |t| := mul_le_mul_of_nonneg_right ht5 ht0
  rw [e1]
  have a4 := abs_le.1 h4
  have a5 := abs_le.1 h5
  have a6 := abs_le.1 h6
  rw [abs_le]
  constructor <;> linarith [a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]

/-- Bounds of `⟨N, w⟩` for `w = (1 + t T)⁻¹ Y`. -/
lemma inner_solution_expansion {L Λ t C : ℝ} (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (ht : |t| * L ≤ 1 / 2)
    (hC : C = Λ ^ 2 / 2 + L * Λ + 5 / 2 * L ^ 2) {T : E →L[ℝ] E}
    (hT : ‖T‖ ≤ L) {N Y w : E} (hN : ‖N‖ = 1) (hw : w + t • T w = Y) :
    (‖Y‖ ≤ 1 → ⟪N, w⟫ ≤ 1 - t * ⟪N, T N⟫ + 1 * C * t ^ 2) ∧
    (‖Y‖ = 1 → ‖Y - N‖ ≤ Λ * |t| → 1 - t * ⟪N, T N⟫ + (-1) * C * t ^ 2 ≤ ⟪N, w⟫) := by
  have ht0 := abs_nonneg t
  have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have hδ : ‖Y - N‖ ^ 2 = ‖Y‖ ^ 2 - 2 * ⟪N, Y⟫ + 1 := by
    rw [norm_sub_sq_real, hN, real_inner_comm]; ring
  have hδ0 := norm_nonneg (Y - N)
  constructor
  · intro hY
    obtain ⟨h1, h2⟩ := inner_solution_bounds hL ht hT hN hY hw
    have h4 := (abs_le.1 h1).2
    have h5 : -(t * ⟪N, T (Y - N)⟫) ≤ |t| * (L * ‖Y - N‖) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 ht0
    have h6 : ‖Y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hY
    have h7 : |t| * (L * ‖Y - N‖) ≤ ‖Y - N‖ ^ 2 / 2 + L ^ 2 * t ^ 2 / 2 := by
      rw [hsq]; linarith [sq_nonneg (‖Y - N‖ - |t| * L), sub_sq (‖Y - N‖) (|t| * L),
        mul_pow |t| L 2]
    have h8 : 0 ≤ (Λ ^ 2 / 2 + L * Λ) * t ^ 2 := by positivity
    have h9 : 1 * C * t ^ 2 = (Λ ^ 2 / 2 + L * Λ) * t ^ 2 + 5 / 2 * (L ^ 2 * t ^ 2) := by
      rw [hC]; ring
    rw [h9]
    have h10 : 2 * L ^ 2 * t ^ 2 = 2 * (L ^ 2 * t ^ 2) := by ring
    linarith
  · intro hY hYN
    obtain ⟨h1, h2⟩ := inner_solution_bounds hL ht hT hN hY.le hw
    have h4 := (abs_le.1 h1).1
    have h5 : t * ⟪N, T (Y - N)⟫ ≤ |t| * (L * (Λ * |t|)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hYN hL)) ht0
    have h6 : ‖Y - N‖ ^ 2 ≤ Λ ^ 2 * t ^ 2 := by
      rw [hsq, ← mul_pow]; exact pow_le_pow_left₀ hδ0 hYN 2
    have h7 : |t| * (L * (Λ * |t|)) = L * Λ * t ^ 2 := by rw [hsq]; ring
    rw [hY] at hδ
    have h8 : 0 ≤ L ^ 2 * t ^ 2 := by positivity
    have h9 : (-1) * C * t ^ 2 = -(Λ ^ 2 * t ^ 2 / 2 + L * Λ * t ^ 2 + 5 / 2 * (L ^ 2 * t ^ 2)) := by
      rw [hC]; ring
    rw [h9]
    have h10 : 2 * L ^ 2 * t ^ 2 = 2 * (L ^ 2 * t ^ 2) := by ring
    linarith

/-- **Expansion of the surface element.** For `w = (1 + t T)⁻¹ Y`:
`det (1 + t T) ⟨N, w⟩ ≤ 1 + t (tr T - ⟨N, T N⟩) + η |t|` if `|Y| ≤ 1`, and the reverse inequality with
`- η |t|` if `|Y| = 1` and `Y` is close to `N`. Uniform in `T`, `N`, `Y`. -/
lemma surface_element_expansion {L Λ : ℝ} (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) {η : ℝ} (hη : 0 < η) :
    ∃ t₁ > 0, t₁ * L ≤ 1 / 2 ∧ ∀ t : ℝ, |t| ≤ t₁ → ∀ (T : E →L[ℝ] E) (N Y w : E), ‖T‖ ≤ L → ‖N‖ = 1 →
      w + t • T w = Y →
      (‖Y‖ ≤ 1 → |(1 + t • T).det| * ⟪N, w⟫ ≤
        1 + t * (LinearMap.trace ℝ E (T : E →ₗ[ℝ] E) - ⟪N, T N⟫) + η * |t|) ∧
      (‖Y‖ = 1 → ‖Y - N‖ ≤ Λ * |t| →
        1 + t * (LinearMap.trace ℝ E (T : E →ₗ[ℝ] E) - ⟪N, T N⟫) - η * |t| ≤
          |(1 + t • T).det| * ⟪N, w⟫) := by
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℝ, τ₀ = finrank ℝ E * L := ⟨_, rfl⟩
  have hτ₀0 : 0 ≤ τ₀ := by rw [hτ₀]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Λ ^ 2 / 2 + L * Λ + 5 / 2 * L ^ 2 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨η', hη'0, h9⟩ : ∃ η' > 0, η' * L * (1 + L + C) ≤ η / 2 := by
    refine ⟨η / (2 * (L + 1) * (1 + L + C)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ η * (1 + L + C) := by positivity
    linarith
  obtain ⟨r, hr, hdet⟩ := det_one_add_expansion (E := E) hη'0
  -- the size of `t`
  have hsmall : ∀ a : ℝ, 0 ≤ a → ∀ b > 0, ∀ᶠ s : ℝ in 𝓝[>] 0, s * a ≤ b := by
    intro a _ b hb
    have h1 : Tendsto (fun s : ℝ => s * a) (𝓝 0) (𝓝 (0 * a)) := tendsto_id.mul_const a
    rw [zero_mul] at h1
    exact ((h1.eventually (gt_mem_nhds hb)).mono fun s hs => hs.le).filter_mono nhdsWithin_le_nhds
  obtain ⟨t₁, ⟨h1, h2, h3, h4, h5⟩, ht₁⟩ := (((hsmall 1 zero_le_one 1 one_pos).and
    ((hsmall L hL r hr).and ((hsmall L hL (1 / 2) (by norm_num)).and
      ((hsmall (τ₀ + η' * L) (by positivity) 1 one_pos).and
        (hsmall (C * (1 + τ₀) + L * τ₀) (by positivity) (η / 2) (by positivity)))))).and
    (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0)).exists
  refine ⟨t₁, ht₁, h3, fun t ht T N Y w hT hN hw => ?_⟩
  have ht0 := abs_nonneg t
  have hmono : ∀ a : ℝ, 0 ≤ a → |t| * a ≤ t₁ * a := fun a ha => mul_le_mul_of_nonneg_right ht ha
  have ht1 : |t| ≤ 1 := by have := hmono 1 zero_le_one; linarith
  have ht2 : |t| * L ≤ r := (hmono L hL).trans h2
  have ht3 : |t| * L ≤ 1 / 2 := (hmono L hL).trans h3
  have ht4 : |t| * (τ₀ + η' * L) ≤ 1 := (hmono _ (by positivity)).trans h4
  have ht5 : |t| * (C * (1 + τ₀) + L * τ₀) ≤ η / 2 := (hmono _ (by positivity)).trans h5
  -- the determinant
  have hθ0 : |LinearMap.trace ℝ E (T : E →ₗ[ℝ] E)| ≤ τ₀ := by
    rw [hτ₀]; exact (abs_trace_le T).trans (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _))
  have hTn : ‖t • T‖ ≤ |t| * L := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hT ht0
  have hdet1 := hdet (t • T) (hTn.trans ht2)
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul] at hdet1
  generalize LinearMap.trace ℝ E (T : E →ₗ[ℝ] E) = θ at hθ0 hdet1 ⊢
  obtain ⟨e, he⟩ : ∃ e, e = (1 + t • T).det - 1 - t * θ := ⟨_, rfl⟩
  have he1 : |e| ≤ η' * L * |t| := by
    rw [he]
    calc _ ≤ η' * ‖t • T‖ := hdet1
      _ ≤ η' * (|t| * L) := mul_le_mul_of_nonneg_left hTn hη'0.le
      _ = η' * L * |t| := by ring
  have hD : (1 + t • T).det = 1 + t * θ + e := by rw [he]; ring
  have hDpos : 0 ≤ 1 + t * θ + e := by
    have a1 : |t * θ| ≤ |t| * τ₀ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hθ0 ht0
    have a2 := (abs_le.1 a1).1
    have a3 := (abs_le.1 he1).1
    have a4 : |t| * (τ₀ + η' * L) = |t| * τ₀ + η' * L * |t| := by ring
    linarith
  rw [hD, abs_of_nonneg hDpos]
  have hτ1 : |⟪N, T N⟫| ≤ L := by
    calc |⟪N, T N⟫| ≤ ‖N‖ * ‖T N‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖N‖ * (‖T‖ * ‖N‖) := mul_le_mul_of_nonneg_left (T.le_opNorm N) (norm_nonneg N)
      _ = ‖T‖ := by rw [hN]; ring
      _ ≤ L := hT
  obtain ⟨hu, hl⟩ := inner_solution_expansion hL hΛ ht3 hC hT hN hw
  constructor
  · intro hY
    have a1 := (abs_le.1 (product_expansion (s := 1) hC0 hL hτ₀0 hη'0.le ht1 (by simp) hθ0 hτ1 he1
      h9 ht5)).2
    have a2 := mul_le_mul_of_nonneg_left (hu hY) hDpos
    linarith
  · intro hY hYN
    have a1 := (abs_le.1 (product_expansion (s := -1) hC0 hL hτ₀0 hη'0.le ht1 (by simp) hθ0 hτ1 he1
      h9 ht5)).1
    have a2 := mul_le_mul_of_nonneg_left (hl hY hYN) hDpos
    linarith

end Pointwise

/-! ### Deformations -/

section Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {X : E → E}

lemma hasFDerivAt_deform (hX : ContDiff ℝ 1 X) (t : ℝ) (x : E) :
    HasFDerivAt (deform X t) (1 + t • fderiv ℝ X x) x :=
  (hasFDerivAt_id x).add ((hX.differentiable one_ne_zero x).hasFDerivAt.const_smul t)

/-- For small `t` the deformation is a diffeomorphism of class `C¹`. -/
lemma exists_homeomorph_deform (hX : ContDiff ℝ 1 X) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ X x‖ ≤ L) {t : ℝ}
    (ht : |t| * L ≤ 1 / 2) :
    ∃ Φ : E ≃ₜ E, (∀ x, Φ x = deform X t x) ∧ ContDiff ℝ 1 Φ.symm := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hc0 : 0 ≤ |t| * L := by positivity
  have hLip : ∀ x y, ‖X x - X y‖ ≤ L * ‖x - y‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => hX.differentiable one_ne_zero z) (fun z _ => hL z) (mem_univ y) (mem_univ x)
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = |t| * L := ⟨Real.toNNReal (|t| * L), Real.coe_toNNReal _ hc0⟩
  have happ : ApproximatesLinearOn (deform X t)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ c := by
    intro x _ y _
    have h1 : deform X t x - deform X t y - (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (x - y) =
        t • (X x - X y) := by
      simp only [deform, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_refl', id]
      module
    rw [h1, norm_smul, Real.norm_eq_abs, hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip x y) (abs_nonneg t)
  have hN : Subsingleton E ∨ c <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have h1 : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
        rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]
        exact ContinuousLinearMap.norm_id
      rw [h1, inv_one, ← NNReal.coe_lt_coe, hc, NNReal.coe_one]
      linarith
  set Φ := ApproximatesLinearOn.toHomeomorph (deform X t) happ hN with hΦ
  have hΦx : ∀ x, Φ x = deform X t x := fun x => rfl
  refine ⟨Φ, hΦx, ?_⟩
  have hdet : ∀ x, (1 + t • fderiv ℝ X x).det ≠ 0 := by
    intro x
    have h1 : 1 + t • fderiv ℝ X x = 1 - (-(t • fderiv ℝ X x)) := by rw [sub_neg_eq_add]
    rw [h1]
    refine det_one_sub_ne_zero ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left (hL x) (abs_nonneg t)
    linarith
  refine Φ.contDiff_symm (f₀' := fun x =>
    (1 + t • fderiv ℝ X x).toContinuousLinearEquivOfDetNeZero (hdet x)) (fun x => ?_) ?_
  · rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hasFDerivAt_deform hX t x
  · exact contDiff_id.add (hX.const_smul t)

variable [MeasurableSpace E] [BorelSpace E]

/-- The shell of the deformed region is the deformed shell; change of variables. -/
lemma integral_shell_deform (hX : ContDiff ℝ 1 X) {t : ℝ} {Φ : E ≃ₜ E}
    (hΦ : ∀ x, Φ x = deform X t x) (hΦs : ContDiff ℝ 1 Φ.symm) {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (Y : E → E) (ε : ℝ) :
    (∀ x, fderiv ℝ Φ.symm (Φ x) (Y (Φ x)) + t • fderiv ℝ X x (fderiv ℝ Φ.symm (Φ x) (Y (Φ x))) =
      Y (Φ x)) ∧
    ∫ y in shell (fun y => ρ (Φ.symm y)) ε, fderiv ℝ (fun y => ρ (Φ.symm y)) y (Y y) =
      ∫ x in shell ρ ε, |(1 + t • fderiv ℝ X x).det| *
        fderiv ℝ ρ x (fderiv ℝ Φ.symm (Φ x) (Y (Φ x))) ∧
    (IntegrableOn (fun y => fderiv ℝ (fun y => ρ (Φ.symm y)) y (Y y))
        (shell (fun y => ρ (Φ.symm y)) ε) →
      IntegrableOn (fun x => |(1 + t • fderiv ℝ X x).det| *
        fderiv ℝ ρ x (fderiv ℝ Φ.symm (Φ x) (Y (Φ x)))) (shell ρ ε)) := by
  have hΦd : ∀ x, HasFDerivAt Φ (1 + t • fderiv ℝ X x) x := fun x => by
    have h1 : (Φ : E → E) = deform X t := funext hΦ
    rw [h1]; exact hasFDerivAt_deform hX t x
  have hsd : ∀ y, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y := fun y =>
    (hΦs.differentiable one_ne_zero y).hasFDerivAt
  have hsh : shell (fun y => ρ (Φ.symm y)) ε = Φ '' shell ρ ε := by
    rw [Φ.image_eq_preimage_symm]; rfl
  have hSm : MeasurableSet (shell ρ ε) := (isOpen_shell hρ.continuous ε).measurableSet
  have hchain : ∀ x, fderiv ℝ (fun y => ρ (Φ.symm y)) (Φ x) (Y (Φ x)) =
      fderiv ℝ ρ x (fderiv ℝ Φ.symm (Φ x) (Y (Φ x))) := by
    intro x
    have h1 : HasFDerivAt ρ (fderiv ℝ ρ x) (Φ.symm (Φ x)) := by
      rw [Φ.symm_apply_apply]; exact (hρ.differentiable one_ne_zero x).hasFDerivAt
    have h2 := (h1.comp (Φ x) (hsd (Φ x))).fderiv
    have h3 : fderiv ℝ (fun y => ρ (Φ.symm y)) (Φ x) = _ := h2
    rw [h3]; rfl
  refine ⟨fun x => ?_, ?_, fun hint => ?_⟩
  · have h1 : HasFDerivAt Φ (1 + t • fderiv ℝ X x) (Φ.symm (Φ x)) := by
      rw [Φ.symm_apply_apply]; exact hΦd x
    have h2 := h1.comp (Φ x) (hsd (Φ x))
    have h3 : (Φ : E → E) ∘ Φ.symm = id := funext fun y => Φ.apply_symm_apply y
    rw [h3] at h2
    have h4 := h2.unique (hasFDerivAt_id (Φ x))
    have h5 := congrArg (fun A : E →L[ℝ] E => A (Y (Φ x))) h4
    exact h5
  · rw [hsh, integral_image_eq_integral_abs_det_fderiv_smul volume hSm
      (fun x _ => (hΦd x).hasFDerivWithinAt) Φ.injective.injOn]
    refine setIntegral_congr_fun hSm fun x _ => ?_
    simp only [smul_eq_mul]
    rw [hchain x]
  · rw [hsh, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hSm
      (fun x _ => (hΦd x).hasFDerivWithinAt) Φ.injective.injOn] at hint
    refine hint.congr_fun (fun x _ => ?_) hSm
    simp only [smul_eq_mul]
    rw [hchain x]

/-- Volume of the deformed region. -/
lemma volume_deform (hX : ContDiff ℝ 1 X) {t : ℝ} {Φ : E ≃ₜ E} (hΦ : ∀ x, Φ x = deform X t x)
    {Ω : Set E} (hΩ : MeasurableSet Ω) :
    volume.real (deform X t '' Ω) = ∫ x in Ω, |(1 + t • fderiv ℝ X x).det| := by
  have h1 : (Φ : E → E) = deform X t := funext hΦ
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E) hΩ
    (f := deform X t) (f' := fun x => 1 + t • fderiv ℝ X x)
    (fun x _ => (hasFDerivAt_deform hX t x).hasFDerivWithinAt)
    (by rw [← h1]; exact Φ.injective.injOn) (fun _ => (1 : ℝ))
  simpa using h2

end Deformation

end Alexandrov

end

section

open Metric Set Filter Topology Module MeasureTheory
open scoped Gradient RealInnerProductSpace ENNReal ContDiff NNReal

namespace Alexandrov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {ρ : E → ℝ} {X : E → E} {x : E}

lemma abs_tdiv_le {L : ℝ} (hL : ‖fderiv ℝ X x‖ ≤ L) :
    |tdiv ρ X x| ≤ (finrank ℝ E + 1) * L := by
  have hN : ‖normal ρ x‖ ≤ 1 := by
    by_cases hx : ∇ ρ x = 0
    · simp [normal, hx]
    · exact (norm_normal hx).le
  have h1 : |divergence X x| ≤ finrank ℝ E * L :=
    (abs_trace_le _).trans (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _))
  have h2 : |⟪normal ρ x, fderiv ℝ X x (normal ρ x)⟫| ≤ L := by
    calc _ ≤ ‖normal ρ x‖ * ‖fderiv ℝ X x (normal ρ x)‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (‖fderiv ℝ X x‖ * ‖normal ρ x‖) := by
        gcongr; exact (fderiv ℝ X x).le_opNorm _
      _ ≤ 1 * (L * 1) := by gcongr; exact (norm_nonneg _).trans hL
      _ = L := by ring
  calc |tdiv ρ X x| ≤ |divergence X x| + |⟪normal ρ x, fderiv ℝ X x (normal ρ x)⟫| := abs_sub _ _
    _ ≤ (finrank ℝ E + 1) * L := by linarith

variable [MeasurableSpace E] [BorelSpace E]

/-! ### The calibrating field and the perimeter -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- A test field with `|ν| ≤ 1` that coincides with the outer normal near the boundary. -/
lemma exists_calibration (hρ : IsDefining ρ) :
    ∃ ν : E → E, IsTestField ν ∧ (∀ x, ‖ν x‖ ≤ 1) ∧ ∃ O : Set E, IsOpen O ∧ (∀ x, ρ x = 0 → x ∈ O) ∧
      ∀ x ∈ O, ∇ ρ x ≠ 0 ∧ ν x = normal ρ x := by
  have hc := hρ.contDiff.continuous
  have hΓc : IsClosed {x | ρ x = 0} := isClosed_eq hc continuous_const
  have hΓK : IsCompact {x | ρ x = 0} :=
    (isCompact_nonpos hρ).of_isClosed_subset hΓc fun x hx => le_of_eq hx
  have hgc : Continuous (∇ ρ) := continuous_iff_continuousAt.2 fun x =>
    (contDiffAt_gradient hρ.contDiff.contDiffAt).continuousAt
  have hUo : IsOpen {x | ∇ ρ x ≠ 0} := isOpen_ne_fun hgc continuous_const
  obtain ⟨K, hK, hΓK', hKU⟩ := exists_compact_between hΓK hUo fun x hx => hρ.regular x hx
  obtain ⟨θ, hθ1, hθ0, hθI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := 1) (modelWithCornersSelf ℝ E) hΓc hΓK'
  have hθc : ContDiff ℝ 1 θ := θ.contMDiff.contDiff
  have hNle : ∀ x, ‖normal ρ x‖ ≤ 1 := fun x => by
    by_cases hx : ∇ ρ x = 0
    · simp [normal, hx]
    · exact (norm_normal hx).le
  have hzero : ∀ x, x ∉ K → (fun x => θ x • normal ρ x) =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [hθ0 y hy, zero_smul]
  refine ⟨fun x => θ x • normal ρ x, ⟨?_, ?_⟩, fun x => ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ K
    · exact hθc.contDiffAt.smul (contDiffAt_normal hρ.contDiff.contDiffAt (hKU hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero x hx)
  · exact HasCompactSupport.intro hK fun x hx => (hzero x hx).self_of_nhds
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθI x).1]
    exact (mul_le_mul (hθI x).2 (hNle x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · obtain ⟨O, hO, hΓO, hO1⟩ := eventually_nhdsSet_iff_exists.1 hθ1
    refine ⟨O ∩ {x | ∇ ρ x ≠ 0}, hO.inter hUo, fun x hx => ⟨hΓO hx, hρ.regular x hx⟩, ?_⟩
    rintro x ⟨hx1, hx2⟩
    refine ⟨hx2, ?_⟩
    show θ x • normal ρ x = normal ρ x
    rw [hO1 x hx1, one_smul]

end Alexandrov

end

section

open Metric Set Filter Topology Module MeasureTheory
open scoped Gradient RealInnerProductSpace ENNReal ContDiff NNReal

namespace Alexandrov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
variable {ρ : E → ℝ} {X ν : E → E}

lemma fderiv_apply_eq_norm_mul (ρ : E → ℝ) (x v : E) :
    fderiv ℝ ρ x v = ‖∇ ρ x‖ * ⟪normal ρ x, v⟫ := by
  rw [fderiv_apply_eq_inner]
  conv_lhs => rw [gradient_eq_smul_normal ρ x, real_inner_smul_left]

/-- Properties that hold near every boundary point hold on all sufficiently thin shells. -/
lemma eventually_shell (hρ : IsDefining ρ) {P : E → Prop} (hP : ∀ x, ρ x = 0 → ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ (∀ x, -ε ≤ ρ x → ρ x ≤ 0 → P x) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_shell_forall hρ hP
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  exact ⟨hε.1, fun x h1 h2 => h x (by linarith [hε.2]) h2⟩

lemma eventually_regular (hρ : IsDefining ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ (∀ x, -ε ≤ ρ x → ρ x ≤ 0 → ∇ ρ x ≠ 0) :=
  eventually_shell hρ fun x hx => eventually_gradient_ne_zero hρ.contDiff.contDiffAt (hρ.regular x hx)

lemma contDiff_one (hρ : IsDefining ρ) : ContDiff ℝ 1 ρ := hρ.contDiff.of_le (by norm_num)

/-- Flux of a test field: `(1/ε) ∫ |∇ρ| ⟨X, N⟩ → ∫_Ω div X`. -/
lemma tendsto_shell_flux (hρ : IsDefining ρ) (hX : IsTestField X) :
    Tendsto (fun ε : ℝ => ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖ * ⟪X x, normal ρ x⟫) (𝓝[>] 0)
      (𝓝 (∫ x in {x | ρ x < 0}, divergence X x)) := by
  have h := tendsto_shell_div (contDiff_one hρ) hX
  refine h.congr fun ε => ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show fderiv ℝ ρ x (X x) = _
  rw [fderiv_apply_eq_norm_mul, real_inner_comm]

/-- Surface: `(1/ε) ∫ |∇ρ| → ∫_Ω div ν` for a calibrating field `ν`. -/
lemma tendsto_shell_surface (hρ : IsDefining ρ) (hν : IsTestField ν) {O : Set E} (hO : IsOpen O)
    (hΓO : ∀ x, ρ x = 0 → x ∈ O) (hνO : ∀ x ∈ O, ∇ ρ x ≠ 0 ∧ ν x = normal ρ x) :
    Tendsto (fun ε : ℝ => ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖) (𝓝[>] 0)
      (𝓝 (∫ x in {x | ρ x < 0}, divergence ν x)) := by
  refine (tendsto_shell_flux hρ hν).congr' ?_
  filter_upwards [eventually_shell hρ (P := fun x => x ∈ O) fun x hx => hO.mem_nhds (hΓO x hx)]
    with ε hε
  congr 1
  refine setIntegral_congr_fun (isOpen_shell hρ.contDiff.continuous ε).measurableSet fun x hx => ?_
  obtain ⟨h1, h2⟩ := hνO x (hε.2 x hx.1.le hx.2.le)
  show ‖∇ ρ x‖ * ⟪ν x, normal ρ x⟫ = ‖∇ ρ x‖
  rw [h2, real_inner_self_eq_norm_sq, norm_normal h1, one_pow, mul_one]

lemma integrableOn_norm_gradient (hρ : IsDefining ρ) (ε : ℝ) :
    IntegrableOn (fun x => ‖∇ ρ x‖) (shell ρ ε) :=
  integrableOn_shell hρ fun _ _ _ => (contDiffAt_gradient hρ.contDiff.contDiffAt).continuousAt.norm

lemma integrableOn_flux (hρ : IsDefining ρ) (hX : ContDiff ℝ 1 X) {ε : ℝ}
    (hreg : ∀ x, -ε ≤ ρ x → ρ x ≤ 0 → ∇ ρ x ≠ 0) :
    IntegrableOn (fun x => ‖∇ ρ x‖ * ⟪X x, normal ρ x⟫) (shell ρ ε) :=
  integrableOn_shell hρ fun x h1 h2 =>
    (contDiffAt_gradient hρ.contDiff.contDiffAt).continuousAt.norm.mul
      (hX.continuous.continuousAt.inner
        (contDiffAt_normal hρ.contDiff.contDiffAt (hreg x h1 h2)).continuousAt)

lemma integrableOn_tdiv (hρ : IsDefining ρ) (hX : ContDiff ℝ 1 X) {ε : ℝ}
    (hreg : ∀ x, -ε ≤ ρ x → ρ x ≤ 0 → ∇ ρ x ≠ 0) :
    IntegrableOn (fun x => ‖∇ ρ x‖ * tdiv ρ X x) (shell ρ ε) :=
  integrableOn_shell hρ fun x h1 h2 =>
    (contDiffAt_gradient hρ.contDiff.contDiffAt).continuousAt.norm.mul
      (continuousAt_tdiv hρ.contDiff.contDiffAt (hreg x h1 h2) hX)

/-- Integral of the first order term, compared with a constant mean curvature `h`. -/
lemma shell_tdiv_le (hρ : IsDefining ρ) (hX : ContDiff ℝ 1 X) {ε t h η : ℝ}
    (hreg : ∀ x, -ε ≤ ρ x → ρ x ≤ 0 → ∇ ρ x ≠ 0)
    (hb : ∀ x ∈ shell ρ ε, t * ((meanCurvature ρ x - h) * ⟪X x, normal ρ x⟫) ≤ η) :
    t * ∫ x in shell ρ ε, ‖∇ ρ x‖ * tdiv ρ X x ≤
      t * h * (∫ x in shell ρ ε, ‖∇ ρ x‖ * ⟪X x, normal ρ x⟫) + η * ∫ x in shell ρ ε, ‖∇ ρ x‖ := by
  have hSm : MeasurableSet (shell ρ ε) := (isOpen_shell hρ.contDiff.continuous ε).measurableSet
  have i1 := integrableOn_tdiv hρ hX hreg
  have i2 := integrableOn_flux hρ hX hreg
  have i3 := integrableOn_norm_gradient hρ ε
  have i4 : IntegrableOn (fun x =>
      ‖∇ ρ x‖ * (meanCurvature ρ x * ⟪X x, normal ρ x⟫)) (shell ρ ε) := by
    refine integrableOn_shell hρ fun x h1 h2 => ?_
    have hg := hreg x h1 h2
    have hC := hρ.contDiff.contDiffAt (x := x)
    exact (contDiffAt_gradient hC).continuousAt.norm.mul ((continuousAt_meanCurvature hC hg).mul
      (hX.continuous.continuousAt.inner (contDiffAt_normal hC hg).continuousAt))
  have h1 : ∫ x in shell ρ ε, ‖∇ ρ x‖ * tdiv ρ X x =
      ∫ x in shell ρ ε, ‖∇ ρ x‖ * (meanCurvature ρ x * ⟪X x, normal ρ x⟫) := by
    have h2 := shell_tangential hρ hreg hX
    simp_rw [mul_sub] at h2
    rwa [integral_sub i1 i4, sub_eq_zero] at h2
  rw [h1, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i2.const_mul _) (i3.const_mul _)]
  refine setIntegral_mono_on (i4.const_mul _) ((i2.const_mul _).add (i3.const_mul _)) hSm
    fun x hx => ?_
  have h2 := mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg (∇ ρ x))
  linarith

/-- The first order condition on the boundary holds up to `η` on thin shells. -/
lemma eventually_first_order (hρ : IsDefining ρ) (hX : ContDiff ℝ 1 X) {t h η : ℝ} (hη : 0 < η)
    (hb : ∀ x, ρ x = 0 → t * ((meanCurvature ρ x - h) * ⟪X x, normal ρ x⟫) ≤ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ shell ρ ε,
      t * ((meanCurvature ρ x - h) * ⟪X x, normal ρ x⟫) ≤ η := by
  have h1 := eventually_shell hρ
    (P := fun x => t * ((meanCurvature ρ x - h) * ⟪X x, normal ρ x⟫) < η) fun x hx => by
      have hC := hρ.contDiff.contDiffAt (x := x)
      have hg := hρ.regular x hx
      have h2 : ContinuousAt (fun x => t * ((meanCurvature ρ x - h) * ⟪X x, normal ρ x⟫)) x :=
        continuousAt_const.mul (((continuousAt_meanCurvature hC hg).sub continuousAt_const).mul
          (hX.continuous.continuousAt.inner (contDiffAt_normal hC hg).continuousAt))
      exact h2.eventually (gt_mem_nhds ((hb x hx).trans_lt hη))
  filter_upwards [h1] with ε hε x hx using (hε.2 x hx.1.le hx.2.le).le

/-- The regions deformed by a diffeomorphism as sublevel sets. -/
lemma deform_image_eq {t : ℝ} {Φ : E ≃ₜ E} (hΦ : ∀ x, Φ x = deform X t x) :
    deform X t '' {x | ρ x < 0} = {y | ρ (Φ.symm y) < 0} := by
  have h1 : (Φ : E → E) = deform X t := funext hΦ
  rw [← h1, Φ.image_eq_preimage_symm]; rfl

/-- **Upper bound for the deformed region.** `P` is the surface, `W = ∫_Ω div X`. For small `t` and
all test fields `|Y| ≤ 1`: `∫ div Y` over the deformed region is at most `(1 + K |t|) P`, and at most
`(1 + η |t|) P + t h W` if `t (H - h) ⟨X, N⟩ ≤ 0` on the boundary. -/
theorem deform_upper (hρ : IsDefining ρ) (hX : IsTestField X) {P W : ℝ}
    (hP : Tendsto (fun ε : ℝ => ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖) (𝓝[>] 0) (𝓝 P))
    (hW : Tendsto (fun ε : ℝ => ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖ * ⟪X x, normal ρ x⟫) (𝓝[>] 0) (𝓝 W))
    {η : ℝ} (hη : 0 < η) :
    ∃ t₁ > 0, ∃ K : ℝ, ∀ t : ℝ, |t| ≤ t₁ → ∀ Y : E → E, IsTestField Y → (∀ x, ‖Y x‖ ≤ 1) →
      ∫ y in deform X t '' {x | ρ x < 0}, divergence Y y ≤ (1 + K * |t|) * P ∧
      ∀ h : ℝ, (∀ x, ρ x = 0 → t * ((meanCurvature ρ x - h) * ⟪X x, normal ρ x⟫) ≤ 0) →
        ∫ y in deform X t '' {x | ρ x < 0}, divergence Y y ≤ (1 + η * |t|) * P + t * h * W := by
  obtain ⟨L, hL⟩ := (hX.1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hX.2.fderiv ℝ)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  obtain ⟨t₁, ht₁, ht₁L, hexp⟩ := surface_element_expansion (E := E) hL0 le_rfl (Λ := 0) hη
  refine ⟨t₁, ht₁, (finrank ℝ E + 1) * L + η, fun t ht Y hY hY1 => ?_⟩
  have htL : |t| * L ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht hL0).trans ht₁L
  obtain ⟨Φ, hΦ, hΦs⟩ := exists_homeomorph_deform hX.1 hL htL
  have hρ1 := contDiff_one hρ
  have hρt : ContDiff ℝ 1 fun y => ρ (Φ.symm y) := hρ1.comp hΦs
  have hA := tendsto_shell_div hρt hY
  rw [← deform_image_eq hΦ] at hA
  -- comparison for each thin shell
  have hcomp : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε⁻¹ * ∫ y in shell (fun y => ρ (Φ.symm y)) ε, fderiv ℝ (fun y => ρ (Φ.symm y)) y (Y y) ≤
        (1 + η * |t|) * (ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖) +
          ε⁻¹ * (t * ∫ x in shell ρ ε, ‖∇ ρ x‖ * tdiv ρ X x) := by
    filter_upwards [eventually_regular hρ] with ε hε
    obtain ⟨hε0, hreg⟩ := hε
    obtain ⟨hw, hcv, hint⟩ := integral_shell_deform hX.1 hΦ hΦs hρ1 Y ε
    have hSm : MeasurableSet (shell ρ ε) := (isOpen_shell hρ1.continuous ε).measurableSet
    have i1 := integrableOn_tdiv hρ hX.1 hreg
    have i3 := integrableOn_norm_gradient hρ ε
    rw [hcv]
    have h1 : ∫ x in shell ρ ε, |(1 + t • fderiv ℝ X x).det| *
        fderiv ℝ ρ x (fderiv ℝ Φ.symm (Φ x) (Y (Φ x))) ≤
        ∫ x in shell ρ ε, ((1 + η * |t|) * ‖∇ ρ x‖ + t * (‖∇ ρ x‖ * tdiv ρ X x)) := by
      refine setIntegral_mono_on (hint (integrable_fderiv_apply hρt hY).integrableOn)
        ((i3.const_mul _).add (i1.const_mul _)) hSm fun x hx => ?_
      have hg := hreg x hx.1.le hx.2.le
      have h2 := (hexp t ht (fderiv ℝ X x) (normal ρ x) (Y (Φ x)) _ (hL x) (norm_normal hg)
        (hw x)).1 (hY1 _)
      rw [fderiv_apply_eq_norm_mul]
      have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (∇ ρ x))
      have h4 : tdiv ρ X x = LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) -
          ⟪normal ρ x, fderiv ℝ X x (normal ρ x)⟫ := rfl
      rw [h4]
      linarith
    rw [integral_add (i3.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hε0).le
    linarith
  constructor
  · -- crude bound
    have h1 : Tendsto (fun ε : ℝ => (1 + ((finrank ℝ E + 1) * L + η) * |t|) *
        (ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖)) (𝓝[>] 0)
        (𝓝 ((1 + ((finrank ℝ E + 1) * L + η) * |t|) * P)) := hP.const_mul _
    refine le_of_tendsto_of_tendsto hA h1 ?_
    filter_upwards [hcomp, eventually_regular hρ] with ε h2 hε
    obtain ⟨hε0, hreg⟩ := hε
    refine h2.trans ?_
    have hSm : MeasurableSet (shell ρ ε) := (isOpen_shell hρ1.continuous ε).measurableSet
    have i1 := integrableOn_tdiv hρ hX.1 hreg
    have i3 := integrableOn_norm_gradient hρ ε
    have h3 : t * ∫ x in shell ρ ε, ‖∇ ρ x‖ * tdiv ρ X x ≤
        ((finrank ℝ E + 1) * L * |t|) * ∫ x in shell ρ ε, ‖∇ ρ x‖ := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on (i1.const_mul _) (i3.const_mul _) hSm fun x _ => ?_
      have h4 : t * tdiv ρ X x ≤ |t| * ((finrank ℝ E + 1) * L) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_tdiv_le (hL x)) (abs_nonneg t)
      have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (∇ ρ x))
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hε0).le
    linarith
  · intro h hb
    -- for every `η₂ > 0`
    have h1 : ∀ η₂ > 0, ∫ y in deform X t '' {x | ρ x < 0}, divergence Y y ≤
        (1 + η * |t| + η₂) * P + t * h * W := by
      intro η₂ hη₂
      have h2 : Tendsto (fun ε : ℝ => (1 + η * |t| + η₂) * (ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖) +
          t * h * (ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖ * ⟪X x, normal ρ x⟫)) (𝓝[>] 0)
          (𝓝 ((1 + η * |t| + η₂) * P + t * h * W)) := (hP.const_mul _).add (hW.const_mul _)
      refine le_of_tendsto_of_tendsto hA h2 ?_
      filter_upwards [hcomp, eventually_regular hρ, eventually_first_order hρ hX.1 hη₂ hb]
        with ε h3 hε h4
      refine h3.trans ?_
      have h5 := mul_le_mul_of_nonneg_left (shell_tdiv_le hρ hX.1 hε.2 h4) (inv_pos.2 hε.1).le
      linarith
    have h2 : Tendsto (fun η₂ : ℝ => (1 + η * |t| + η₂) * P + t * h * W) (𝓝[>] 0)
        (𝓝 ((1 + η * |t| + 0) * P + t * h * W)) := by
      have h3 : Continuous fun η₂ : ℝ => (1 + η * |t| + η₂) * P + t * h * W := by fun_prop
      exact (h3.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [add_zero] at h2
    exact ge_of_tendsto h2 (Filter.eventually_of_mem self_mem_nhdsWithin fun η₂ hη₂ => h1 η₂ hη₂)

/-- **Lower bound for the deformed region**, from the calibrating field `ν`: `∫ div ν` over the
deformed region is at least `(1 - η |t|) P + t h W` if `t (H - h) ⟨X, N⟩ ≥ 0` on the boundary. -/
theorem deform_lower (hρ : IsDefining ρ) (hX : IsTestField X) {P W : ℝ}
    (hP : Tendsto (fun ε : ℝ => ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖) (𝓝[>] 0) (𝓝 P))
    (hW : Tendsto (fun ε : ℝ => ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖ * ⟪X x, normal ρ x⟫) (𝓝[>] 0) (𝓝 W))
    (hν : IsTestField ν) {O : Set E} (hO : IsOpen O) (hΓO : ∀ x, ρ x = 0 → x ∈ O)
    (hνO : ∀ x ∈ O, ∇ ρ x ≠ 0 ∧ ν x = normal ρ x) {η : ℝ} (hη : 0 < η) :
    ∃ t₁ > 0, ∀ t : ℝ, |t| ≤ t₁ → ∀ h : ℝ,
      (∀ x, ρ x = 0 → 0 ≤ t * ((meanCurvature ρ x - h) * ⟪X x, normal ρ x⟫)) →
        (1 - η * |t|) * P + t * h * W ≤ ∫ y in deform X t '' {x | ρ x < 0}, divergence ν y := by
  obtain ⟨L, hL⟩ := (hX.1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hX.2.fderiv ℝ)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  obtain ⟨B, hB⟩ := hX.1.continuous.bounded_above_of_compact_support hX.2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨M, hM⟩ := (hν.1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hν.2.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨t₂, ht₂, ht₂L, hexp⟩ := surface_element_expansion (E := E) hL0
    (by positivity : 0 ≤ M * B) hη
  -- a shell in `O` and a distance to the complement of `O`
  obtain ⟨ε₀, hε₀, hεO⟩ := exists_shell_forall hρ (P := fun x => x ∈ O)
    fun x hx => hO.mem_nhds (hΓO x hx)
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedShell hρ ε₀).exists_thickening_subset_open hO
    fun x hx => hεO x hx.1 hx.2
  refine ⟨min t₂ (δ / (2 * (B + 1))), by positivity, fun t ht h hb => ?_⟩
  have ht' : |t| ≤ t₂ := ht.trans (min_le_left _ _)
  have htB : |t| * B < δ := by
    have h1 := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg t]
  have htL : |t| * L ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht' hL0).trans ht₂L
  obtain ⟨Φ, hΦ, hΦs⟩ := exists_homeomorph_deform hX.1 hL htL
  have hρ1 := contDiff_one hρ
  have hρt : ContDiff ℝ 1 fun y => ρ (Φ.symm y) := hρ1.comp hΦs
  have hA := tendsto_shell_div hρt hν
  rw [← deform_image_eq hΦ] at hA
  have hcomp : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (1 - η * |t|) * (ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖) +
          ε⁻¹ * (t * ∫ x in shell ρ ε, ‖∇ ρ x‖ * tdiv ρ X x) ≤
      ε⁻¹ * ∫ y in shell (fun y => ρ (Φ.symm y)) ε, fderiv ℝ (fun y => ρ (Φ.symm y)) y (ν y) := by
    filter_upwards [eventually_regular hρ, Ioo_mem_nhdsGT hε₀] with ε hε hεε₀
    obtain ⟨hε0, hreg⟩ := hε
    obtain ⟨hw, hcv, hint⟩ := integral_shell_deform hX.1 hΦ hΦs hρ1 ν ε
    have hSm : MeasurableSet (shell ρ ε) := (isOpen_shell hρ1.continuous ε).measurableSet
    have i1 := integrableOn_tdiv hρ hX.1 hreg
    have i3 := integrableOn_norm_gradient hρ ε
    rw [hcv]
    have h1 : ∫ x in shell ρ ε, ((1 - η * |t|) * ‖∇ ρ x‖ + t * (‖∇ ρ x‖ * tdiv ρ X x)) ≤
        ∫ x in shell ρ ε, |(1 + t • fderiv ℝ X x).det| *
          fderiv ℝ ρ x (fderiv ℝ Φ.symm (Φ x) (ν (Φ x))) := by
      refine setIntegral_mono_on ((i3.const_mul _).add (i1.const_mul _))
        (hint (integrable_fderiv_apply hρt hν).integrableOn) hSm fun x hx => ?_
      have hg := hreg x hx.1.le hx.2.le
      have hxK : x ∈ {x | -ε₀ ≤ ρ x ∧ ρ x ≤ 0} := ⟨by linarith [hx.1, hεε₀.2], hx.2.le⟩
      have hxO : x ∈ O := hεO x hxK.1 hxK.2
      have hΦx : ‖Φ x - x‖ ≤ |t| * B := by
        rw [hΦ x, deform, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg t)
      have hΦO : Φ x ∈ O := by
        refine hδO (mem_thickening_iff.2 ⟨x, hxK, ?_⟩)
        rw [dist_eq_norm]; exact hΦx.trans_lt htB
      have hν1 : ‖ν (Φ x)‖ = 1 := by
        rw [(hνO _ hΦO).2]; exact norm_normal (hνO _ hΦO).1
      have hν2 : ‖ν (Φ x) - normal ρ x‖ ≤ M * B * |t| := by
        rw [← (hνO x hxO).2]
        calc ‖ν (Φ x) - ν x‖ ≤ M * ‖Φ x - x‖ :=
              convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
                (fun z _ => hν.1.differentiable one_ne_zero z) (fun z _ => hM z) (mem_univ x)
                (mem_univ (Φ x))
          _ ≤ M * (|t| * B) := mul_le_mul_of_nonneg_left hΦx hM0
          _ = M * B * |t| := by ring
      have h2 := (hexp t ht' (fderiv ℝ X x) (normal ρ x) (ν (Φ x)) _ (hL x) (norm_normal hg)
        (hw x)).2 hν1 hν2
      rw [fderiv_apply_eq_norm_mul]
      have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (∇ ρ x))
      have h4 : tdiv ρ X x = LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) -
          ⟪normal ρ x, fderiv ℝ X x (normal ρ x)⟫ := rfl
      rw [h4]
      linarith
    rw [integral_add (i3.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hε0).le
    linarith
  have h1 : ∀ η₂ > 0, (1 - η * |t| - η₂) * P + t * h * W ≤
      ∫ y in deform X t '' {x | ρ x < 0}, divergence ν y := by
    intro η₂ hη₂
    have h2 : Tendsto (fun ε : ℝ => (1 - η * |t| - η₂) * (ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖) +
        t * h * (ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖ * ⟪X x, normal ρ x⟫)) (𝓝[>] 0)
        (𝓝 ((1 - η * |t| - η₂) * P + t * h * W)) := (hP.const_mul _).add (hW.const_mul _)
    refine le_of_tendsto_of_tendsto h2 hA ?_
    have hb' : ∀ x, ρ x = 0 → (-t) * ((meanCurvature ρ x - h) * ⟪X x, normal ρ x⟫) ≤ 0 :=
      fun x hx => by have := hb x hx; linarith
    filter_upwards [hcomp, eventually_regular hρ, eventually_first_order hρ hX.1 hη₂ hb']
      with ε h3 hε h4
    refine le_trans ?_ h3
    have h5 := mul_le_mul_of_nonneg_left (shell_tdiv_le hρ hX.1 hε.2 h4) (inv_pos.2 hε.1).le
    linarith
  have h2 : Tendsto (fun η₂ : ℝ => (1 - η * |t| - η₂) * P + t * h * W) (𝓝[>] 0)
      (𝓝 ((1 - η * |t| - 0) * P + t * h * W)) := by
    have h3 : Continuous fun η₂ : ℝ => (1 - η * |t| - η₂) * P + t * h * W := by fun_prop
    exact (h3.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero] at h2
  exact le_of_tendsto h2 (Filter.eventually_of_mem self_mem_nhdsWithin fun η₂ hη₂ => h1 η₂ hη₂)

end Alexandrov

end

section

open Metric Set Filter Topology Module MeasureTheory
open scoped Gradient RealInnerProductSpace ENNReal ContDiff NNReal

namespace Alexandrov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
variable {ρ : E → ℝ} {X ν : E → E}

lemma deform_zero (X : E → E) (Ω : Set E) : deform X 0 '' Ω = Ω := by
  have h : deform X 0 = id := by funext x; simp [deform]
  rw [h, image_id]

lemma isTestField_zero : IsTestField (fun _ : E => (0 : E)) :=
  ⟨contDiff_const, HasCompactSupport.zero⟩

lemma divergence_zero (x : E) : divergence (fun _ : E => (0 : E)) x = 0 := by
  rw [divergence]; simp

/-- **Perimeter of the deformed region**, to first order in `t`. `P` is the perimeter of the region
and `W = ∫_Ω div X`. -/
theorem perimeter_deform (hρ : IsDefining ρ) (hX : IsTestField X) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ η > 0, ∃ t₁ > 0, ∀ t : ℝ, |t| ≤ t₁ → ∀ h : ℝ,
      ((∀ x, ρ x = 0 → t * ((meanCurvature ρ x - h) * ⟪X x, normal ρ x⟫) ≤ 0) →
        (perimeter (deform X t '' {x | ρ x < 0})).toReal ≤
          (1 + η * |t|) * P + t * h * ∫ x in {x | ρ x < 0}, divergence X x) ∧
      ((∀ x, ρ x = 0 → 0 ≤ t * ((meanCurvature ρ x - h) * ⟪X x, normal ρ x⟫)) →
        (1 - η * |t|) * P + t * h * (∫ x in {x | ρ x < 0}, divergence X x) ≤
          (perimeter (deform X t '' {x | ρ x < 0})).toReal) := by
  obtain ⟨ν, hν, hν1, O, hO, hΓO, hνO⟩ := exists_calibration hρ
  have hP := tendsto_shell_surface hρ hν hO hΓO hνO
  have hW := tendsto_shell_flux hρ hX
  set P := ∫ x in {x | ρ x < 0}, divergence ν x with hPdef
  have hP0 : 0 ≤ P := by
    refine ge_of_tendsto hP ?_
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0)] with ε hε
    exact mul_nonneg (inv_pos.2 hε).le (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨P, hP0, fun η hη => ?_⟩
  obtain ⟨t₁, ht₁, K, hup⟩ := deform_upper hρ hX hP hW hη
  obtain ⟨t₂, ht₂, hlow⟩ := deform_lower hρ hX hP hW hν hO hΓO hνO hη
  refine ⟨min t₁ t₂, by positivity, fun t ht h => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · have h1 := hup t (ht.trans (min_le_left _ _))
    have h0 : 0 ≤ (1 + η * |t|) * P + t * h * ∫ x in {x | ρ x < 0}, divergence X x := by
      have h2 := (h1 _ isTestField_zero (by simp)).2 h hb
      simpa [divergence_zero] using h2
    refine ENNReal.toReal_le_of_le_ofReal h0 (iSup₂_le fun Y hY => ?_)
    exact ENNReal.ofReal_le_ofReal ((h1 Y hY.1 hY.2).2 h hb)
  · have h1 := hlow t (ht.trans (min_le_right _ _)) h hb
    have hfin : perimeter (deform X t '' {x | ρ x < 0}) ≠ ⊤ := by
      have h2 : perimeter (deform X t '' {x | ρ x < 0}) ≤ ENNReal.ofReal ((1 + K * |t|) * P) :=
        iSup₂_le fun Y hY => ENNReal.ofReal_le_ofReal
          (hup t (ht.trans (min_le_left _ _)) Y hY.1 hY.2).1
      exact (h2.trans_lt ENNReal.ofReal_lt_top).ne
    have h2 : ENNReal.ofReal (∫ y in deform X t '' {x | ρ x < 0}, divergence ν y) ≤
        perimeter (deform X t '' {x | ρ x < 0}) :=
      le_iSup₂ (f := fun (Y : E → E) (_ : IsTestField Y ∧ ∀ x, ‖Y x‖ ≤ 1) =>
        ENNReal.ofReal (∫ y in deform X t '' {x | ρ x < 0}, divergence Y y)) ν ⟨hν, hν1⟩
    exact h1.trans ((ENNReal.ofReal_le_iff_le_toReal hfin).1 h2)

/-- **Volume of the deformed region**, to first order in `t`. -/
theorem volume_deform_expansion (hρ : IsDefining ρ) (hX : IsTestField X) {η : ℝ} (hη : 0 < η) :
    ∃ t₁ > 0, ∀ t : ℝ, |t| ≤ t₁ → |volume.real (deform X t '' {x | ρ x < 0}) -
      (volume.real {x | ρ x < 0} + t * ∫ x in {x | ρ x < 0}, divergence X x)| ≤ η * |t| := by
  obtain ⟨L, hL⟩ := (hX.1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hX.2.fderiv ℝ)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hΩm : MeasurableSet {x | ρ x < 0} :=
    (isOpen_lt hρ.contDiff.continuous continuous_const).measurableSet
  have hΩf : volume {x | ρ x < 0} ≠ ⊤ := hρ.bounded.measure_lt_top.ne
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real {x | ρ x < 0} := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; exact measureReal_nonneg
  obtain ⟨η', hη', hη'1⟩ : ∃ η' > 0, η' * L * V ≤ η := by
    refine ⟨η / (L * V + 1), by positivity, ?_⟩
    have h1 : η / (L * V + 1) * (L * V + 1) = η := by field_simp
    have h2 : 0 < η / (L * V + 1) := by positivity
    nlinarith
  obtain ⟨r, hr, hdet⟩ := det_one_add_expansion (E := E) hη'
  set a : ℝ := (finrank ℝ E + η') * L with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨min (min (r / (L + 1)) (1 / (2 * (L + 1)))) (1 / (a + 1)), by positivity, fun t ht => ?_⟩
  have ht0 := abs_nonneg t
  have ht1 : |t| * L ≤ r := by
    have := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have ht2 : |t| * L ≤ 1 / 2 := by
    have := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have ht3 : |t| * a ≤ 1 := by
    have := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨Φ, hΦ, -⟩ := exists_homeomorph_deform hX.1 hL ht2
  rw [volume_deform hX.1 hΦ hΩm, ← hV]
  -- pointwise
  have hpt : ∀ x, |(|(1 + t • fderiv ℝ X x).det| - (1 + t * divergence X x))| ≤ η' * L * |t| := by
    intro x
    have hTn : ‖t • fderiv ℝ X x‖ ≤ |t| * L := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hL x) ht0
    have h1 := hdet (t • fderiv ℝ X x) (hTn.trans ht1)
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul] at h1
    have h1' : |(1 + t • fderiv ℝ X x).det - 1 - t * divergence X x| ≤ η' * L * |t| :=
      h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hTn hη'.le])
    have h2 : |t * divergence X x| ≤ |t| * (finrank ℝ E * L) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ ht0
      exact (abs_trace_le _).trans (mul_le_mul_of_nonneg_left (hL x) (Nat.cast_nonneg _))
    have h3 : 0 ≤ (1 + t • fderiv ℝ X x).det := by
      have h4 := (abs_le.1 h1').1
      have h5 := (abs_le.1 h2).1
      have h6 : |t| * a = |t| * (finrank ℝ E * L) + η' * L * |t| := by rw [ha]; ring
      linarith
    rw [abs_of_nonneg h3]
    have h4 : (1 + t • fderiv ℝ X x).det - (1 + t * divergence X x) =
        (1 + t • fderiv ℝ X x).det - 1 - t * divergence X x := by ring
    rw [h4]; exact h1'
  have hdc : Continuous fun x => |(1 + t • fderiv ℝ X x).det| :=
    (ContinuousLinearMap.continuous_det.comp (continuous_const.add
      ((hX.1.continuous_fderiv one_ne_zero).const_smul t))).abs
  have hK := isCompact_nonpos hρ
  have hsub : {x | ρ x < 0} ⊆ {x | ρ x ≤ 0} := by
    intro x hx
    have hx' : ρ x < 0 := hx
    exact hx'.le
  have i1 : IntegrableOn (fun x => |(1 + t • fderiv ℝ X x).det|) {x | ρ x < 0} :=
    (hdc.continuousOn.integrableOn_compact hK).mono_set hsub
  have i2 : IntegrableOn (fun x => divergence X x) {x | ρ x < 0} :=
    (integrable_divergence hX).integrableOn
  have i3 : IntegrableOn (fun _ : E => (1 : ℝ)) {x | ρ x < 0} := integrableOn_const hΩf
  have h1 : V + t * ∫ x in {x | ρ x < 0}, divergence X x =
      ∫ x in {x | ρ x < 0}, (1 + t * divergence X x) := by
    rw [integral_add i3 (i2.const_mul t), integral_const_mul, setIntegral_const, smul_eq_mul,
      mul_one, hV]
  have i4 : IntegrableOn (fun x => 1 + t * divergence X x) {x | ρ x < 0} := i3.add (i2.const_mul t)
  rw [h1, ← integral_sub i1 i4]
  calc |∫ x in {x | ρ x < 0}, (|(1 + t • fderiv ℝ X x).det| - (1 + t * divergence X x))|
      ≤ ∫ x in {x | ρ x < 0}, |(|(1 + t • fderiv ℝ X x).det| - (1 + t * divergence X x))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in {x | ρ x < 0}, η' * L * |t| := by
        exact integral_mono (i1.sub i4).abs (integrableOn_const hΩf) fun x => hpt x
    _ = η' * L * V * |t| := by rw [setIntegral_const, smul_eq_mul, hV]; ring
    _ ≤ η * |t| := mul_le_mul_of_nonneg_right hη'1 ht0

/-- Derivative at `0` from an `η |t|` bound. -/
lemma hasDerivAt_zero_of_bound {f : ℝ → ℝ} {f' : ℝ}
    (h : ∀ η > 0, ∃ t₁ > 0, ∀ t : ℝ, |t| ≤ t₁ → |f t - f 0 - t * f'| ≤ η * |t|) :
    HasDerivAt f f' 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro η hη
  obtain ⟨t₁, ht₁, h1⟩ := h η hη
  rw [Metric.eventually_nhds_iff]
  refine ⟨t₁, ht₁, fun t ht => ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs] at ht
  rw [zero_add, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact h1 t ht.le

/-- **First variation for constant mean curvature `h`**: the derivative of the energy along the field
`X` is `(σ h - μ) ∫_Ω div X`. -/
theorem hasDerivAt_energy (hρ : IsDefining ρ) (hX : IsTestField X) {h : ℝ}
    (hH : ∀ x, ρ x = 0 → meanCurvature ρ x = h) (σ μ : ℝ) :
    HasDerivAt (fun t => energy σ μ (deform X t '' {x | ρ x < 0}))
      ((σ * h - μ) * ∫ x in {x | ρ x < 0}, divergence X x) 0 := by
  obtain ⟨P, hP0, hper⟩ := perimeter_deform hρ hX
  obtain ⟨W, hW⟩ : ∃ W, W = ∫ x in {x | ρ x < 0}, divergence X x := ⟨_, rfl⟩
  rw [← hW] at hper ⊢
  have hcond : ∀ t : ℝ, ∀ x, ρ x = 0 → t * ((meanCurvature ρ x - h) * ⟪X x, normal ρ x⟫) = 0 := by
    intro t x hx; rw [hH x hx, sub_self, zero_mul, mul_zero]
  -- values at `t = 0`
  have hp0 : (perimeter (deform X 0 '' {x | ρ x < 0})).toReal = P := by
    obtain ⟨t₁, ht₁, h1⟩ := hper 1 one_pos
    have h2 := h1 0 (by rw [abs_zero]; exact ht₁.le) h
    have h3 := h2.1 fun x hx => (hcond 0 x hx).le
    have h4 := h2.2 fun x hx => (hcond 0 x hx).ge
    simp only [abs_zero, mul_zero, add_zero, one_mul, zero_mul, sub_zero] at h3 h4
    exact le_antisymm h3 h4
  have hv0 : volume.real (deform X 0 '' {x | ρ x < 0}) = volume.real {x | ρ x < 0} := by
    rw [deform_zero]
  refine hasDerivAt_zero_of_bound fun η hη => ?_
  have hc : 0 < |σ| * P + |μ| + 1 := by positivity
  obtain ⟨t₁, ht₁, h1⟩ := hper (η / (|σ| * P + |μ| + 1)) (by positivity)
  obtain ⟨t₂, ht₂, h2⟩ := volume_deform_expansion hρ hX (η := η / (|σ| * P + |μ| + 1))
    (by positivity)
  rw [← hW] at h2
  refine ⟨min t₁ t₂, by positivity, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := h1 t (ht.trans (min_le_left _ _)) h
  have b1 := a1 fun x hx => (hcond t x hx).le
  have b2 := a2 fun x hx => (hcond t x hx).ge
  have b3 := h2 t (ht.trans (min_le_right _ _))
  simp only [energy]
  rw [hp0, hv0]
  generalize (perimeter (deform X t '' {x | ρ x < 0})).toReal = p at b1 b2 ⊢
  generalize volume.real (deform X t '' {x | ρ x < 0}) = v at b3 ⊢
  generalize volume.real {x | ρ x < 0} = V at b3 ⊢
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = η / (|σ| * P + |μ| + 1) := ⟨_, rfl⟩
  rw [← hκ] at b1 b2 b3
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ * (|σ| * P + |μ| + 1) = η := by rw [hκ]; field_simp
  have c1 : |p - P - t * h * W| ≤ κ * |t| * P := by
    rw [abs_le]; constructor <;> linarith
  have e1 : σ * p - μ * v - (σ * P - μ * V) - t * ((σ * h - μ) * W) =
      σ * (p - P - t * h * W) - μ * (v - (V + t * W)) := by ring
  rw [e1]
  calc |σ * (p - P - t * h * W) - μ * (v - (V + t * W))|
      ≤ |σ * (p - P - t * h * W)| + |μ * (v - (V + t * W))| := abs_sub _ _
    _ ≤ |σ| * (κ * |t| * P) + |μ| * (κ * |t|) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left c1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left b3 (abs_nonneg _))
    _ = κ * (|σ| * P + |μ|) * |t| := by ring
    _ ≤ κ * (|σ| * P + |μ| + 1) * |t| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
        exact mul_le_mul_of_nonneg_left (by linarith) hκ0.le
    _ = η * |t| := by rw [hκ1]

/-- **The surface near a boundary point is not negligible**: the part of the shell in a neighbourhood
of `x₀` contributes at least `c ε`. -/
lemma shell_local_lower (hρ : IsDefining ρ) {x₀ : E} (hx₀ : ρ x₀ = 0) {U : Set E} (hU : U ∈ 𝓝 x₀) :
    ∃ c > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ F : E → ℝ, (∀ x, 0 ≤ F x) → (∀ x ∈ U, 1 ≤ F x) →
      IntegrableOn (fun x => ‖∇ ρ x‖ * F x) (shell ρ ε) →
      c ≤ ε⁻¹ * ∫ x in shell ρ ε, ‖∇ ρ x‖ * F x := by
  have hρc := hρ.contDiff.continuous
  have hC : ContDiffAt ℝ 2 ρ x₀ := hρ.contDiff.contDiffAt
  have hg := hρ.regular x₀ hx₀
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = 0 := ⟨0, rfl⟩
  have hj0 : jac ρ (x₀, t₀) = 1 := by
    show ((1 : E →L[ℝ] E) - t₀ • fderiv ℝ (normal ρ) x₀).det = 1
    rw [ht₀, zero_smul, sub_zero]; exact LinearMap.det_id
  have hjc : ContinuousAt (jac ρ) (x₀, t₀) := by
    have h1 : ContinuousAt (fun p : E × ℝ => fderiv ℝ (normal ρ) p.1) (x₀, t₀) :=
      ContinuousAt.comp (f := Prod.fst) (g := fderiv ℝ (normal ρ)) (continuousAt_shape hC hg)
        continuousAt_fst
    exact ContinuousLinearMap.continuous_det.continuousAt.comp
      (continuousAt_const.sub (continuousAt_snd.smul h1))
  have hnhds : ∀ᶠ p : E × ℝ in 𝓝 (x₀, t₀), p.1 ∈ interior U ∧ ∇ ρ p.1 ≠ 0 ∧ p.2 ∈ Ioo (-1 : ℝ) 1 ∧
      |jac ρ p| ≤ 2 := by
    have hfst : Tendsto (Prod.fst : E × ℝ → E) (𝓝 (x₀, t₀)) (𝓝 x₀) := continuousAt_fst
    have b1 : ∀ᶠ y in 𝓝 x₀, y ∈ interior U :=
      isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU)
    have b2 : ∀ᶠ y in 𝓝 x₀, ∇ ρ y ≠ 0 := eventually_gradient_ne_zero hC hg
    have a1 : ∀ᶠ p : E × ℝ in 𝓝 (x₀, t₀), p.1 ∈ interior U := hfst.eventually b1
    have a2 : ∀ᶠ p : E × ℝ in 𝓝 (x₀, t₀), ∇ ρ p.1 ≠ 0 := hfst.eventually b2
    have a3 : ∀ᶠ p : E × ℝ in 𝓝 (x₀, t₀), -1 < p.2 :=
      continuousAt_snd.eventually (lt_mem_nhds (by rw [ht₀]; norm_num))
    have a3' : ∀ᶠ p : E × ℝ in 𝓝 (x₀, t₀), p.2 < 1 :=
      continuousAt_snd.eventually (gt_mem_nhds (by rw [ht₀]; norm_num))
    have a4 : ∀ᶠ p : E × ℝ in 𝓝 (x₀, t₀), |jac ρ p| < 2 :=
      hjc.abs.eventually (gt_mem_nhds (by show |jac ρ (x₀, t₀)| < 2; rw [hj0]; norm_num))
    filter_upwards [a1, a2, a3, a3', a4] with p h1 h2 h3 h3' h4 using ⟨h1, h2, ⟨h3, h3'⟩, h4.le⟩
  obtain ⟨W, hW1, hWo, hWmem⟩ := _root_.eventually_nhds_iff.1 hnhds
  have hunit : (1 - t₀ • fderiv ℝ (normal ρ) x₀).det ≠ 0 := by
    intro h1
    have h2 : jac ρ (x₀, t₀) = (1 - t₀ • fderiv ℝ (normal ρ) x₀).det := rfl
    rw [hj0, h1] at h2
    exact one_ne_zero h2
  have himg : theta ρ '' W ∈ 𝓝 (theta ρ (x₀, t₀)) :=
    theta_image_mem_nhds (p := (x₀, t₀)) hC hg hunit (hWo.mem_nhds hWmem)
  rw [theta_of_boundary hx₀ t₀, ht₀, zero_smul, sub_zero] at himg
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 himg
  rw [← ball_prod_same] at hball
  set b := volume.real (ball x₀ δ) with hb
  have hbpos : 0 < b := ENNReal.toReal_pos (measure_ball_pos volume x₀ hδ).ne' measure_ball_lt_top.ne
  refine ⟨b / 4, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε F hF0 hF1 hFi
  obtain ⟨hε0, hεδ⟩ := hε
  set S := shell ρ ε with hS
  have hSm : MeasurableSet S := (isOpen_shell hρc ε).measurableSet
  set N : Set (E × ℝ) := W ∩ Prod.fst ⁻¹' S with hN
  have hNm : MeasurableSet N := hWo.measurableSet.inter (measurable_fst hSm)
  have hcov : ball x₀ δ ×ˢ Ioo (-ε) 0 ⊆ theta ρ '' N := by
    rintro ⟨z, r⟩ ⟨hz, hr1, hr2⟩
    have hrδ : r ∈ ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    obtain ⟨p, hp, hpe⟩ := hball ⟨hz, hrδ⟩
    have h1 : ρ p.1 = r := congrArg Prod.snd hpe
    exact ⟨p, ⟨hp, by show p.1 ∈ S; exact ⟨by rw [h1]; exact hr1, by rw [h1]; exact hr2⟩⟩, hpe⟩
  have hεI : volume (Ioo (-ε) (0 : ℝ)) = ENNReal.ofReal ε := by rw [Real.volume_Ioo]; simp
  have hgc : Continuous (∇ ρ) := continuous_iff_continuousAt.2 fun x =>
    (contDiffAt_gradient hρ.contDiff.contDiffAt).continuousAt
  have hgm : Measurable fun x : E => ENNReal.ofReal (2 * ‖∇ ρ x‖) :=
    ENNReal.measurable_ofReal.comp (hgc.norm.measurable.const_mul 2)
  have hV : volume (ball x₀ δ) * ENNReal.ofReal ε ≤
      (∫⁻ x in S ∩ interior U, ENNReal.ofReal (2 * ‖∇ ρ x‖)) * 2 := by
    rw [← hεI, ← Measure.prod_prod]
    refine ((measure_mono hcov).trans
      (volume_theta_image_le hρ.contDiff hNm fun p hp => (hW1 p hp.1).2.1)).trans ?_
    have hNsub : N ⊆ (S ∩ interior U) ×ˢ Ioo (-1 : ℝ) 1 := by
      rintro p ⟨hp1, hp2⟩
      exact ⟨⟨hp2, (hW1 p hp1).1⟩, (hW1 p hp1).2.2.1⟩
    calc ∫⁻ p in N, ENNReal.ofReal (‖∇ ρ p.1‖ * |jac ρ p|) ∂(volume : Measure E).prod volume
        ≤ ∫⁻ p in N, ENNReal.ofReal (2 * ‖∇ ρ p.1‖) * 1 ∂(volume : Measure E).prod volume := by
          refine setLIntegral_mono ((hgm.comp measurable_fst).mul_const 1) fun p hp => ?_
          rw [mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hW1 p hp.1).2.2.2 (norm_nonneg _)
      _ ≤ ∫⁻ p in (S ∩ interior U) ×ˢ Ioo (-1 : ℝ) 1, ENNReal.ofReal (2 * ‖∇ ρ p.1‖) * 1
            ∂(volume : Measure E).prod volume := lintegral_mono_set hNsub
      _ = (∫⁻ x in S ∩ interior U, ENNReal.ofReal (2 * ‖∇ ρ x‖)) *
            ∫⁻ _ in Ioo (-1 : ℝ) 1, 1 := by
          rw [← Measure.prod_restrict]
          exact lintegral_prod_mul (f := fun x : E => ENNReal.ofReal (2 * ‖∇ ρ x‖))
            (g := fun _ : ℝ => (1 : ℝ≥0∞)) hgm.aemeasurable aemeasurable_const
      _ = _ := by
          congr 1
          rw [setLIntegral_one, Real.volume_Ioo]
          norm_num
  have hF : ∫⁻ x in S ∩ interior U, ENNReal.ofReal (2 * ‖∇ ρ x‖) ≤
      ENNReal.ofReal (2 * ∫ x in S, ‖∇ ρ x‖ * F x) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hFi.const_mul 2)
      (Eventually.of_forall fun x => by have := hF0 x; positivity)]
    calc ∫⁻ x in S ∩ interior U, ENNReal.ofReal (2 * ‖∇ ρ x‖)
        ≤ ∫⁻ x in S ∩ interior U, ENNReal.ofReal (2 * (‖∇ ρ x‖ * F x)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (hSm.inter isOpen_interior.measurableSet)] with x hx
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := hF1 x (interior_subset hx.2)
          have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (∇ ρ x))
          linarith
      _ ≤ ∫⁻ x in S, ENNReal.ofReal (2 * (‖∇ ρ x‖ * F x)) := lintegral_mono_set inter_subset_left
  have hI0 : 0 ≤ ∫ x in S, ‖∇ ρ x‖ * F x := integral_nonneg fun x => by
    have := hF0 x; positivity
  have htot := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
    (hV.trans (mul_le_mul_left hF 2))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε0.le,
    ENNReal.toReal_ofReal (by positivity)] at htot
  have htot' : b * ε ≤ 2 * (∫ x in S, ‖∇ ρ x‖ * F x) * 2 := by simpa [hb, measureReal_def] using htot
  rw [inv_mul_eq_div, le_div_iff₀ hε0]
  linarith

/-- **Stationary regions with `C²` boundary.** `{ρ < 0}` is stationary for `σ · perimeter - μ · volume`
under all deformations along `C¹` fields with compact support if and only if the mean curvature of the
boundary is `μ / σ`. -/
theorem isStationary_iff_meanCurvature (hρ : IsDefining ρ) {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    IsStationary σ μ {x | ρ x < 0} ↔ ∀ x, ρ x = 0 → meanCurvature ρ x = μ / σ := by
  constructor
  swap
  · intro hH X hX
    have h1 := hasDerivAt_energy hρ hX hH σ μ
    have h2 : (σ * (μ / σ) - μ) = 0 := by field_simp; ring
    rwa [h2, zero_mul] at h1
  intro hst x₀ hx₀
  by_contra hne
  have hC : ContDiffAt ℝ 2 ρ x₀ := hρ.contDiff.contDiffAt
  have hg := hρ.regular x₀ hx₀
  -- a sign `s` and a value `h` between `μ / σ` and `H(x₀)`
  obtain ⟨s, h, hs, hs1, hs2⟩ : ∃ s h : ℝ, |s| = 1 ∧ 0 < s * (meanCurvature ρ x₀ - h) ∧
      0 < s * (σ * h - μ) := by
    have e1 : ∀ s : ℝ, s * (σ * ((meanCurvature ρ x₀ + μ / σ) / 2) - μ) =
        σ * (s * (meanCurvature ρ x₀ - (meanCurvature ρ x₀ + μ / σ) / 2)) := by
      intro s; field_simp; ring
    rcases lt_or_gt_of_ne hne with h1 | h1
    · refine ⟨-1, (meanCurvature ρ x₀ + μ / σ) / 2, by simp, by linarith, ?_⟩
      rw [e1]; exact mul_pos hσ (by linarith)
    · refine ⟨1, (meanCurvature ρ x₀ + μ / σ) / 2, by simp, by linarith, ?_⟩
      rw [e1]; exact mul_pos hσ (by linarith)
  obtain ⟨ν, hν, hν1, O, hO, hΓO, hνO⟩ := exists_calibration hρ
  -- a bump function near `x₀`
  have hU : ∀ᶠ x in 𝓝 x₀, x ∈ O ∧ 0 < s * (meanCurvature ρ x - h) := by
    have h1 : ContinuousAt (fun x => s * (meanCurvature ρ x - h)) x₀ :=
      continuousAt_const.mul ((continuousAt_meanCurvature hC hg).sub continuousAt_const)
    exact (show ∀ᶠ x in 𝓝 x₀, x ∈ O from hO.mem_nhds (hΓO x₀ hx₀)).and
      (h1.eventually (lt_mem_nhds hs1))
  obtain ⟨r, hr, hrU⟩ := Metric.eventually_nhds_iff_ball.1 hU
  let ψ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hψ0 : ∀ x, ψ x ≠ 0 → x ∈ O ∧ 0 < s * (meanCurvature ρ x - h) := by
    intro x hx
    refine hrU x ?_
    have h1 : x ∈ Function.support ψ := hx
    rw [ψ.support_eq] at h1
    exact ball_subset_ball (by show r / 2 ≤ r; linarith) h1
  set X : E → E := fun x => ψ x • ν x with hXdef
  have hX : IsTestField X := ⟨ψ.contDiff.smul hν.1, hν.2.smul_left⟩
  have hXN : ∀ x, ∇ ρ x ≠ 0 → x ∈ O ∨ ψ x = 0 → ⟪X x, normal ρ x⟫ = ψ x := by
    rintro x hx (h1 | h1)
    · simp only [hXdef]
      rw [real_inner_smul_left, (hνO x h1).2, real_inner_self_eq_norm_sq, norm_normal hx, one_pow,
        mul_one]
    · simp only [hXdef]
      rw [h1, zero_smul, inner_zero_left]
  have hOψ : ∀ x, x ∈ O ∨ ψ x = 0 := fun x => by
    by_cases h1 : ψ x = 0
    · exact Or.inr h1
    · exact Or.inl (hψ0 x h1).1
  -- the flux of `X` is positive
  obtain ⟨W, hWdef⟩ : ∃ W, W = ∫ x in {x | ρ x < 0}, divergence X x := ⟨_, rfl⟩
  have hWpos : 0 < W := by
    obtain ⟨c, hc, hlow⟩ := shell_local_lower hρ hx₀ (closedBall_mem_nhds x₀ (by positivity : 0 < r / 4))
    refine hc.trans_le ?_
    rw [hWdef]
    refine ge_of_tendsto (tendsto_shell_flux hρ hX) ?_
    filter_upwards [hlow, eventually_regular hρ] with ε h1 hε
    have hSm : MeasurableSet (shell ρ ε) :=
      (isOpen_shell hρ.contDiff.continuous ε).measurableSet
    have h2 : ∫ x in shell ρ ε, ‖∇ ρ x‖ * ⟪X x, normal ρ x⟫ =
        ∫ x in shell ρ ε, ‖∇ ρ x‖ * ψ x := setIntegral_congr_fun hSm fun x hx => by
      show ‖∇ ρ x‖ * ⟪X x, normal ρ x⟫ = ‖∇ ρ x‖ * ψ x
      rw [hXN x (hε.2 x hx.1.le hx.2.le) (hOψ x)]
    rw [h2]
    refine h1 (fun x => ψ x) (fun x => ψ.nonneg) (fun x hx => (ψ.one_of_mem_closedBall hx).ge) ?_
    exact integrableOn_shell hρ fun x _ _ =>
      (contDiffAt_gradient hρ.contDiff.contDiffAt).continuousAt.norm.mul ψ.continuous.continuousAt
  -- sign condition on the boundary
  have hcond : ∀ r : ℝ, 0 ≤ r → ∀ x, ρ x = 0 →
      0 ≤ (r * s) * ((meanCurvature ρ x - h) * ⟪X x, normal ρ x⟫) := by
    intro r hr x hx
    rw [hXN x (hρ.regular x hx) (Or.inl (hΓO x hx))]
    by_cases h1 : ψ x = 0
    · rw [h1, mul_zero, mul_zero]
    · have h2 := (hψ0 x h1).2
      have h3 : (r * s) * ((meanCurvature ρ x - h) * ψ x) =
          r * ((s * (meanCurvature ρ x - h)) * ψ x) := by ring
      rw [h3]
      exact mul_nonneg hr (mul_nonneg h2.le ψ.nonneg)
  obtain ⟨P, hP0, hper⟩ := perimeter_deform hρ hX
  rw [← hWdef] at hper
  -- the energy grows at first order: contradiction
  have hkey : ∀ η > 0, s * (σ * h - μ) * W ≤ η * (σ * P + |μ| + 1) := by
    intro η hη
    obtain ⟨t₁, ht₁, h1⟩ := hper η hη
    obtain ⟨t₂, ht₂, h2⟩ := volume_deform_expansion hρ hX hη
    rw [← hWdef] at h2
    have h3 := (hasDerivAt_iff_isLittleO_nhds_zero.1 (hst X hX)).def hη
    obtain ⟨t₃, ht₃, h3⟩ := Metric.eventually_nhds_iff.1 h3
    obtain ⟨r', hr', hr1, hr2, hr3⟩ : ∃ r' > 0, r' ≤ t₁ ∧ r' ≤ t₂ ∧ r' < t₃ :=
      ⟨min (min t₁ t₂) (t₃ / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans_lt (by linarith)⟩
    have hts : |r' * s| = r' := by rw [abs_mul, hs, mul_one, abs_of_pos hr']
    have b1 := (h1 (r' * s) (by rw [hts]; exact hr1) h).2 (hcond r' hr'.le)
    have b0 := (h1 0 (by rw [abs_zero]; exact ht₁.le) h).1 (fun x _ => by rw [zero_mul])
    have b2 := (abs_le.1 (h2 (r' * s) (by rw [hts]; exact hr2)))
    have b3 := h3 (y := r' * s) (by rw [dist_zero_right, Real.norm_eq_abs, hts]; exact hr3)
    rw [zero_add, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, hts] at b3
    have b4 := (abs_le.1 b3).2
    simp only [energy] at b4
    rw [deform_zero] at b4 b0
    rw [hts] at b1 b2
    simp only [abs_zero, mul_zero, add_zero, one_mul, zero_mul] at b0
    generalize (perimeter (deform X (r' * s) '' {x | ρ x < 0})).toReal = p at b1 b4
    generalize (perimeter {x | ρ x < 0}).toReal = p0 at b0 b4
    generalize volume.real (deform X (r' * s) '' {x | ρ x < 0}) = v at b2 b4
    generalize volume.real {x | ρ x < 0} = V at b2 b4
    have c1 : σ * ((1 - η * r') * P + r' * s * h * W) ≤ σ * p := mul_le_mul_of_nonneg_left b1 hσ.le
    have c0 : σ * p0 ≤ σ * P := mul_le_mul_of_nonneg_left b0 hσ.le
    have c2 : μ * (v - (V + r' * s * W)) ≤ |μ| * (η * r') := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2 b2) (abs_nonneg μ)
    have c3 : r' * (s * (σ * h - μ) * W) ≤ r' * (η * (σ * P + |μ| + 1)) := by
      have e1 : r' * (s * (σ * h - μ) * W) = σ * (r' * s * h * W) - μ * (r' * s * W) := by ring
      have e2 : r' * (η * (σ * P + |μ| + 1)) = σ * (η * r' * P) + |μ| * (η * r') + η * r' := by ring
      rw [e1, e2]
      have e3 : σ * ((1 - η * r') * P + r' * s * h * W) =
          σ * P - σ * (η * r' * P) + σ * (r' * s * h * W) := by ring
      have e4 : μ * (v - (V + r' * s * W)) = μ * v - μ * V - μ * (r' * s * W) := by ring
      rw [e3] at c1
      rw [e4] at c2
      linarith
    exact le_of_mul_le_mul_left c3 hr'
  have hA : 0 < s * (σ * h - μ) * W := mul_pos hs2 hWpos
  have hB : 0 < σ * P + |μ| + 1 := by positivity
  have h1 := hkey (s * (σ * h - μ) * W / (2 * (σ * P + |μ| + 1))) (by positivity)
  have h2 : s * (σ * h - μ) * W / (2 * (σ * P + |μ| + 1)) * (σ * P + |μ| + 1) =
      s * (σ * h - μ) * W / 2 := by field_simp
  rw [h2] at h1
  linarith

end Alexandrov

end

section

/-! # Part 14. Intrinsic statements -/

open Metric Set Filter Topology Module MeasureTheory
open scoped Gradient RealInnerProductSpace ContDiff NNReal

namespace Alexandrov

section Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {ρ : E → ℝ} {Ω : Set E} {x : E}

/-- `ρ` defines `Ω` near `x`: it is of class `C²` at `x`, its gradient does not vanish there, and near
`x` the set `Ω` is `{ρ < 0}`. -/
def DefinesNear (Ω : Set E) (x : E) (ρ : E → ℝ) : Prop :=
  ContDiffAt ℝ 2 ρ x ∧ ∇ ρ x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, (y ∈ Ω ↔ ρ y < 0)

/-- **Bounded open set with boundary of class `C²`**: near each boundary point the set is `{ρ < 0}`
for some function `ρ` of class `C²` whose gradient does not vanish. -/
structure IsC2Region (Ω : Set E) : Prop where
  isOpen : IsOpen Ω
  isBounded : Bornology.IsBounded Ω
  boundary : ∀ x ∈ frontier Ω, ∃ ρ, DefinesNear Ω x ρ

/-- **Mean curvature of the boundary of `Ω` at `x`** (sum of the principal curvatures, positive for a
ball), computed with any function that defines `Ω` near `x`. -/
noncomputable def boundaryCurvature (Ω : Set E) (x : E) : ℝ :=
  meanCurvature (Classical.epsilon (DefinesNear Ω x)) x

lemma DefinesNear.eq_zero (h : DefinesNear Ω x ρ) (ho : IsOpen Ω) (hx : x ∈ frontier Ω) :
    ρ x = 0 := by
  rw [ho.frontier_eq] at hx
  refine le_antisymm ?_ (not_lt.1 fun h1 => hx.2 (h.2.2.self_of_nhds.2 h1))
  refine le_of_tendsto_of_frequently h.1.continuousAt.tendsto ?_
  exact ((mem_closure_iff_frequently.1 hx.1).and_eventually h.2.2).mono fun y hy => (hy.2.1 hy.1).le

/-- The mean curvature does not depend on the defining function. -/
theorem boundaryCurvature_eq (ho : IsOpen Ω) (hx : x ∈ frontier Ω) (h : DefinesNear Ω x ρ) :
    boundaryCurvature Ω x = meanCurvature ρ x := by
  have h' : DefinesNear Ω x (Classical.epsilon (DefinesNear Ω x)) := Classical.epsilon_spec ⟨ρ, h⟩
  refine meanCurvature_eq_of_same_region h.1 h'.1 (h.eq_zero ho hx) (h'.eq_zero ho hx) h.2.1 h'.2.1 ?_
  filter_upwards [h.2.2, h'.2.2] with y h1 h2
  exact h1.symm.trans h2

/-- Sublevel sets of defining functions are regions in the intrinsic sense. -/
lemma IsDefining.isC2Region (hρ : IsDefining ρ) : IsC2Region {x | ρ x < 0} where
  isOpen := isOpen_lt hρ.contDiff.continuous continuous_const
  isBounded := hρ.bounded
  boundary := fun x hx => ⟨ρ, hρ.contDiff.contDiffAt, hρ.regular x (by
    rw [frontier_eq hρ] at hx; exact hx), Eventually.of_forall fun _ => Iff.rfl⟩

/-- **Global defining function.** Every bounded open set with boundary of class `C²` is `{ρ < 0}` for
one function `ρ` of class `C²` on the whole space whose gradient does not vanish on `{ρ = 0}`
(partition of unity). -/
theorem IsC2Region.exists_defining (hΩ : IsC2Region Ω) :
    ∃ ρ : E → ℝ, IsDefining ρ ∧ Ω = {x | ρ x < 0} := by
  classical
  have ho := hΩ.isOpen
  set Γ := frontier Ω with hΓ
  have hΓc : IsClosed Γ := isClosed_frontier
  have hΓΩ : ∀ y ∈ Γ, y ∉ Ω := fun y hy h => by
    rw [hΓ, ho.frontier_eq] at hy; exact hy.2 h
  -- local defining functions on open sets
  have hloc : ∀ x : Γ, ∃ (r : E → ℝ) (U : Set E), IsOpen U ∧ (x : E) ∈ U ∧
      ∀ y ∈ U, ContDiffAt ℝ 2 r y ∧ ∇ r y ≠ 0 ∧ (y ∈ Ω ↔ r y < 0) := by
    rintro ⟨x, hx⟩
    obtain ⟨r, h1, h2, h3⟩ := hΩ.boundary x hx
    have h4 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 r y ∧ ∇ r y ≠ 0 ∧ (y ∈ Ω ↔ r y < 0) :=
      (h1.eventually (by simp)).and ((eventually_gradient_ne_zero h1 h2).and h3)
    obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 h4
    exact ⟨r, U, hUo, hxU, hU⟩
  choose r V hVo hxV hr using hloc
  let g : Option Γ → E → ℝ := fun i => match i with
    | none => fun y => if y ∈ Ω then -1 else 1
    | some x => r x
  let U : Option Γ → Set E := fun i => match i with
    | none => Γᶜ
    | some x => V x
  have hUo : ∀ i, IsOpen (U i) := by
    rintro (_ | x)
    · exact hΓc.isOpen_compl
    · exact hVo x
  have hgC : ∀ i, ∀ y ∈ U i, ContDiffAt ℝ 2 (g i) y := by
    rintro (_ | x) y hy
    · by_cases h : y ∈ Ω
      · have h1 : g none =ᶠ[𝓝 y] fun _ => -1 := by
          filter_upwards [ho.mem_nhds h] with z hz
          show (if z ∈ Ω then (-1 : ℝ) else 1) = -1
          rw [ite_eq_left hz]
        exact contDiffAt_const.congr_of_eventuallyEq h1
      · have h2 : y ∈ (closure Ω)ᶜ := fun h3 => hy (by
          rw [hΓ, ho.frontier_eq]; exact ⟨h3, h⟩)
        have h1 : g none =ᶠ[𝓝 y] fun _ => 1 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h2] with z hz
          show (if z ∈ Ω then (-1 : ℝ) else 1) = 1
          rw [ite_eq_right fun h4 => hz (subset_closure h4)]
        exact contDiffAt_const.congr_of_eventuallyEq h1
    · exact (hr x y hy).1
  have hgΩ : ∀ i, ∀ y ∈ U i, (y ∈ Ω ↔ g i y < 0) := by
    rintro (_ | x) y hy
    · show y ∈ Ω ↔ (if y ∈ Ω then (-1 : ℝ) else 1) < 0
      by_cases h : y ∈ Ω <;> simp [h]
    · exact (hr x y hy).2.2
  have hgΓ : ∀ i, ∀ y ∈ U i, y ∈ Γ → ∇ (g i) y ≠ 0 := by
    rintro (_ | x) y hy hyΓ
    · exact absurd hyΓ hy
    · exact (hr x y hy).2.1
  have hgΓ0 : ∀ i, ∀ y ∈ U i, y ∈ Γ → DefinesNear Ω y (g i) := fun i y hy hyΓ =>
    ⟨hgC i y hy, hgΓ i y hy hyΓ, by
      filter_upwards [(hUo i).mem_nhds hy] with z hz using hgΩ i z hz⟩
  have hgpos : ∀ i, ∀ y ∈ U i, y ∉ closure Ω → 0 < g i y := by
    rintro (_ | x) y hy hyc
    · show (0 : ℝ) < if y ∈ Ω then -1 else 1
      rw [ite_eq_right fun h => hyc (subset_closure h)]; exact one_pos
    · obtain ⟨h1, h2, h3⟩ := hr x y hy
      refine lt_of_le_of_ne (not_lt.1 fun h => hyc (subset_closure (h3.2 h))) fun h0 => ?_
      have hG : ⟪∇ (r x) y, -∇ (r x) y⟫ < 0 := by
        rw [inner_neg_right, real_inner_self_eq_norm_sq]
        have := norm_pos_iff.2 h2
        have : 0 < ‖∇ (r x) y‖ ^ 2 := by positivity
        linarith
      have h4 := tendsto_add_smul y (-∇ (r x) y)
      obtain ⟨s, hs1, hs2, hs3⟩ := ((eventually_neg_of_inner_neg (h1.differentiableAt two_ne_zero)
        h0.symm hG).and ((h4.eventually ((hVo x).mem_nhds hy)).and
          (h4.eventually (isClosed_closure.isOpen_compl.mem_nhds hyc)))).exists
      exact hs3 (subset_closure ((hr x _ hs2).2.2.2 hs1))
  have hcover : (univ : Set E) ⊆ ⋃ i, U i := by
    intro y _
    by_cases hy : y ∈ Γ
    · exact mem_iUnion.2 ⟨some ⟨y, hy⟩, hxV ⟨y, hy⟩⟩
    · exact mem_iUnion.2 ⟨none, hy⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ E)
    isClosed_univ U hUo hcover
  have hfU : ∀ i y, f i y ≠ 0 → y ∈ U i := fun i y h => hf i (subset_tsupport _ h)
  set ρ : E → ℝ := fun y => ∑ᶠ i, f i y • g i y with hρ
  have hρC : ContDiff ℝ 2 ρ := by
    have h1 := f.contMDiff_finsum_smul (n := 2) (g := g) (F := ℝ)
      fun i y hy => (hgC i y (hf i hy)).contMDiffAt
    exact h1.contDiff
  have hsign : ∀ y, y ∈ Ω ↔ ρ y < 0 := by
    intro y
    constructor
    · intro hy
      exact f.finsum_smul_mem_convex (mem_univ y) (fun i hi => (hgΩ i y (hfU i y hi)).1 hy)
        (convex_Iio (0 : ℝ))
    · intro h
      by_contra hy
      have h1 : ρ y ∈ Ici (0 : ℝ) := f.finsum_smul_mem_convex (mem_univ y)
        (fun i hi => not_lt.1 fun h2 => hy ((hgΩ i y (hfU i y hi)).2 h2)) (convex_Ici (0 : ℝ))
      exact absurd h (not_lt.2 h1)
  have hset : Ω = {x | ρ x < 0} := by ext y; exact hsign y
  refine ⟨ρ, ⟨hρC, hset ▸ hΩ.isBounded, fun y hy0 => ?_⟩, hset⟩
  -- `y` is a boundary point
  have hyΩ : y ∉ Ω := fun h => by have := (hsign y).1 h; linarith
  have hyΓ : y ∈ Γ := by
    rw [hΓ, ho.frontier_eq]
    refine ⟨?_, hyΩ⟩
    by_contra hyc
    have h1 : ρ y ∈ Ioi (0 : ℝ) := f.finsum_smul_mem_convex (mem_univ y)
      (fun i hi => hgpos i y (hfU i y hi) hyc) (convex_Ioi (0 : ℝ))
    exact absurd hy0 (ne_of_gt h1)
  -- all active local functions have the same normal `N` at `y`
  obtain ⟨i₀, hi₀⟩ := f.exists_pos_of_mem (mem_univ y)
  have hyi₀ : y ∈ U i₀ := hfU i₀ y hi₀.ne'
  set N := normal (g i₀) y with hN
  have hNi : ∀ i, y ∈ U i → normal (g i) y = N := by
    intro i hi
    have a1 := hgΓ0 i y hi hyΓ
    have a2 := hgΓ0 i₀ y hyi₀ hyΓ
    refine normal_eq_of_same_region (a2.1.differentiableAt two_ne_zero)
      (a1.1.differentiableAt two_ne_zero) (a2.eq_zero ho hyΓ) (a1.eq_zero ho hyΓ) a2.2.1 a1.2.1 ?_
    filter_upwards [a1.2.2, a2.2.2] with z h1 h2 h3 using h1.1 (h2.2 h3)
  -- decrease of the local functions along `-N`
  obtain ⟨T, hT, hJ⟩ := f.locallyFinite y
  have hdecr : ∀ i, ∃ c > 0, ∀ᶠ s : ℝ in 𝓝[>] 0, f i (y + s • (-N)) ≠ 0 →
      g i (y + s • (-N)) ≤ -c * s := by
    intro i
    by_cases hi : y ∈ tsupport (f i)
    · have hyi : y ∈ U i := hf i hi
      have a1 := hgΓ0 i y hyi hyΓ
      have hG := norm_pos_iff.2 a1.2.1
      refine ⟨‖∇ (g i) y‖ / 2, by positivity, ?_⟩
      have h2 : HasDerivAt (fun s : ℝ => g i (y + s • (-N))) (-‖∇ (g i) y‖) 0 := by
        have h3 : HasFDerivAt (g i) (fderiv ℝ (g i) y) (y + (0 : ℝ) • (-N)) := by
          rw [zero_smul, add_zero]; exact (a1.1.differentiableAt two_ne_zero).hasFDerivAt
        have h4 : HasDerivAt (fun s : ℝ => y + s • (-N)) (-N) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-N)).const_add y
        have h5 := h3.comp_hasDerivAt (0 : ℝ) h4
        have h6 : ⟪∇ (g i) y, -N⟫ = -‖∇ (g i) y‖ := by
          rw [inner_neg_right, ← hNi i hyi, inner_gradient_normal]
        rw [fderiv_apply_eq_inner, h6] at h5
        exact h5
      have h5 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
        (h2.hasDerivWithinAt (s := Ioi 0))
      filter_upwards [h5.eventually (gt_mem_nhds (by linarith : -‖∇ (g i) y‖ < -(‖∇ (g i) y‖ / 2))),
        (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0)] with s hs1 hs2 _
      have hs0 : (0 : ℝ) < s := hs2
      rw [slope_def_field, zero_smul, add_zero, a1.eq_zero ho hyΓ, sub_zero, sub_zero,
        div_lt_iff₀ hs0] at hs1
      exact hs1.le
    · refine ⟨1, one_pos, ?_⟩
      have h1 : ∀ᶠ z in 𝓝 y, f i z = 0 := by
        filter_upwards [(isClosed_tsupport (f i)).isOpen_compl.mem_nhds hi] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      filter_upwards [(tendsto_add_smul y (-N)).eventually h1] with s hs h2
      exact absurd hs h2
  choose c hc0 hc using hdecr
  set J := {i | (Function.support (f i) ∩ T).Nonempty} with hJdef
  obtain ⟨c₀, hc₀, hc₀0⟩ : ∃ c₀ : ℝ, (∀ i ∈ J, c₀ ≤ c i) ∧ 0 < c₀ := by
    have h1 : ∀ᶠ c₀ : ℝ in 𝓝[>] 0, ∀ i ∈ J, c₀ ≤ c i := (eventually_all_finite hJ).2 fun i _ =>
      ((gt_mem_nhds (hc0 i)).mono fun z hz => hz.le).filter_mono nhdsWithin_le_nhds
    obtain ⟨c₀, h2, h3⟩ := (h1.and (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0)).exists
    exact ⟨c₀, h2, h3⟩
  have hρdecr : ∀ᶠ s : ℝ in 𝓝[>] 0, ρ (y + s • (-N)) ≤ -c₀ * s := by
    filter_upwards [(eventually_all_finite hJ).2 fun i _ => hc i,
      (tendsto_add_smul y (-N)).eventually hT,
      (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0)] with s h1 h2 h3
    have hs0 : (0 : ℝ) < s := h3
    refine f.finsum_smul_mem_convex (mem_univ _) (t := Iic (-c₀ * s)) (fun i hi => ?_)
      (convex_Iic (-c₀ * s))
    have hiJ : i ∈ J := ⟨_, hi, h2⟩
    have h4 := h1 i hiJ hi
    have h5 := mul_le_mul_of_nonneg_right (hc₀ i hiJ) hs0.le
    show g i (y + s • (-N)) ≤ -c₀ * s
    linarith
  -- so the gradient does not vanish
  intro hgrad
  have h2 : HasDerivAt (fun s : ℝ => ρ (y + s • (-N))) 0 0 := by
    have h3 : HasFDerivAt ρ (fderiv ℝ ρ y) (y + (0 : ℝ) • (-N)) := by
      rw [zero_smul, add_zero]; exact (hρC.differentiable two_ne_zero y).hasFDerivAt
    have h4 : HasDerivAt (fun s : ℝ => y + s • (-N)) (-N) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-N)).const_add y
    have h5 := h3.comp_hasDerivAt (0 : ℝ) h4
    rwa [fderiv_apply_eq_inner, hgrad, inner_zero_left] at h5
  have h5 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (h2.hasDerivWithinAt (s := Ioi 0))
  obtain ⟨s, hs1, hs2, hs3⟩ := ((h5.eventually (lt_mem_nhds (by linarith : -c₀ < 0))).and
    (hρdecr.and (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0))).exists
  have hs0 : (0 : ℝ) < s := hs3
  rw [slope_def_field, zero_smul, add_zero, hy0, sub_zero, sub_zero, lt_div_iff₀ hs0] at hs1
  linarith

/-- The unions of finitely many balls of radius `R` whose closures are disjoint. -/
def IsUnionOfSeparatedBalls (R : ℝ) (Ω : Set E) : Prop :=
  ∃ (k : ℕ) (a : Fin k → E), (∀ i j, i ≠ j → 2 * R < dist (a i) (a j)) ∧ Ω = ⋃ i, ball (a i) R

/-- **Alexandrov's theorem, intrinsic form.** A bounded open set with boundary of class `C²` in
dimension `d ≥ 2` whose boundary has constant mean curvature `H` is a union of finitely many balls of
radius `(d - 1) / H` with disjoint closures, and `H > 0`. -/
theorem IsC2Region.alexandrov (hd : 2 ≤ finrank ℝ E) (hΩ : IsC2Region Ω) (hne : Ω.Nonempty) {H : ℝ}
    (hH : ∀ x ∈ frontier Ω, boundaryCurvature Ω x = H) :
    0 < H ∧ IsUnionOfSeparatedBalls ((finrank ℝ E - 1) / H) Ω := by
  obtain ⟨ρ, hρ, rfl⟩ := hΩ.exists_defining
  refine Alexandrov.alexandrov hd hρ (fun x hx => ?_) hne
  have hxΓ : x ∈ frontier {x | ρ x < 0} := by rw [frontier_eq hρ]; exact hx
  rw [← hH x hxΓ, boundaryCurvature_eq hΩ.isOpen hxΓ
    ⟨hρ.contDiff.contDiffAt, hρ.regular x hx, Eventually.of_forall fun _ => Iff.rfl⟩]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Stationary regions**, intrinsic form: a bounded open set with boundary of class `C²` is
stationary for `σ · perimeter - μ · volume` if and only if its mean curvature is `μ / σ`. -/
theorem IsC2Region.isStationary_iff_curvature (hΩ : IsC2Region Ω) {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    IsStationary σ μ Ω ↔ ∀ x ∈ frontier Ω, boundaryCurvature Ω x = μ / σ := by
  obtain ⟨ρ, hρ, rfl⟩ := hΩ.exists_defining
  rw [isStationary_iff_meanCurvature hρ hσ, frontier_eq hρ]
  refine forall₂_congr fun x hx => ?_
  have hx0 : ρ x = 0 := hx
  rw [boundaryCurvature_eq hΩ.isOpen (by rw [frontier_eq hρ]; exact hx)
    ⟨hρ.contDiff.contDiffAt, hρ.regular x hx0, Eventually.of_forall fun _ => Iff.rfl⟩]

/-- **The stationary regions are the unions of balls of the critical radius.** `d ≥ 2`, `σ, μ > 0`. The
bounded open sets with boundary of class `C²` that are stationary for `σ · perimeter - μ · volume` are
exactly the unions of finitely many balls of radius `R = (d - 1) σ / μ` with disjoint closures. -/
theorem stationary_regions (hd : 2 ≤ finrank ℝ E) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (Ω : Set E) :
    (IsC2Region Ω ∧ IsStationary σ μ Ω) ↔
      IsUnionOfSeparatedBalls ((finrank ℝ E - 1) * σ / μ) Ω := by
  have hd1 : (0 : ℝ) < finrank ℝ E - 1 := by
    have : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
    linarith
  have hR : 0 < (finrank ℝ E - 1) * σ / μ := by positivity
  have hHR : (finrank ℝ E - 1) / ((finrank ℝ E - 1) * σ / μ) = μ / σ := by field_simp
  constructor
  · rintro ⟨hΩ, hst⟩
    obtain ⟨ρ, hρ, rfl⟩ := hΩ.exists_defining
    have hH := (isStationary_iff_meanCurvature hρ hσ μ).1 hst
    exact alexandrov_radius hd hρ hR fun x hx => by rw [hH x hx, hHR]
  · rintro ⟨k, a, ha, rfl⟩
    obtain ⟨h1, h2, h3⟩ := balls_isDefining hR ha
    rw [← h2]
    refine ⟨h1.isC2Region, (isStationary_iff_meanCurvature h1 hσ μ).2 fun x hx => ?_⟩
    rw [h3 x hx, hHR]

/-- If `μ ≤ 0` there is no stationary region except the empty one. -/
theorem no_stationary_region (hd : 2 ≤ finrank ℝ E) {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ≤ 0)
    (hΩ : IsC2Region Ω) (hst : IsStationary σ μ Ω) : Ω = ∅ := by
  by_contra hne
  have h1 := (hΩ.alexandrov hd (nonempty_iff_ne_empty.2 hne)
    ((hΩ.isStationary_iff_curvature hσ μ).1 hst)).1
  have h2 : μ / σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hμ hσ.le
  linarith

end Intrinsic

end Alexandrov

end

section

/-! # Part 15. Droplets -/

open Metric Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace Alexandrov

/-! ## Droplets, in the notation of `HardSpheres.lean`

The definitions in the namespace `HS` are those of `HardSpheres.lean`, word for word, except that a
region is a bounded open set with boundary of class `C²` (`IsC2Region`) instead of an open set of finite
perimeter. With them the two central statements of that file, `isDroplets_iff` and `positions_eq`,
hold without the hypothesis `Alexandrov d`. -/

namespace HS

/-- Position space. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Divergence of a vector field. -/
noncomputable def divergence (X : Space d → Space d) (x : Space d) : ℝ :=
  ∑ i, fderiv ℝ X x (EuclideanSpace.single i 1) i

/-- Test fields: vector fields of class `C¹` with compact support. -/
def IsTestField (X : Space d → Space d) : Prop := ContDiff ℝ 1 X ∧ HasCompactSupport X

/-- **Perimeter** (De Giorgi). -/
noncomputable def perimeter (Ω : Set (Space d)) : ℝ≥0∞ :=
  ⨆ (X : Space d → Space d) (_ : IsTestField X ∧ ∀ x, ‖X x‖ ≤ 1),
    ENNReal.ofReal (∫ x in Ω, divergence X x)

/-- Energy of a region: `σ · surface - μ · volume`. -/
noncomputable def energy (σ μ : ℝ) (Ω : Set (Space d)) : ℝ :=
  σ * (perimeter Ω).toReal - μ * volume.real Ω

/-- Deformation of space along the vector field `X`: `x ↦ x + t X(x)`. -/
def deform (X : Space d → Space d) (t : ℝ) (x : Space d) : Space d := x + t • X x

/-- `Ω` is **stationary**: under every deformation along a test field the energy does not change to
first order. -/
def IsStationary (σ μ : ℝ) (Ω : Set (Space d)) : Prop :=
  ∀ X, IsTestField X → HasDerivAt (fun t => energy σ μ (deform X t '' Ω)) 0 0

/-- Connected components of a set. -/
noncomputable def components (Ω : Set (Space d)) : Set (Set (Space d)) := connectedComponentIn Ω '' Ω

/-- Centre of mass. -/
noncomputable def centre (C : Set (Space d)) : Space d := ⨍ x in C, x

/-- `Ω` is a **stationary region with `k` components** (droplets), whose centres of mass are
`x 0, …, x (k-1)`. -/
def IsDroplets (σ μ : ℝ) {k : ℕ} (x : Fin k → Space d) (Ω : Set (Space d)) : Prop :=
  IsC2Region Ω ∧ IsStationary σ μ Ω ∧
    ∃ C : Fin k → Set (Space d), Function.Injective C ∧ range C = components Ω ∧
      ∀ i, x i = centre (C i)

/-- **Positions of the `k`-component stationary regions**: the `k`-tuples of centres of mass in `Λ`. -/
def positions (σ μ : ℝ) (Λ : Set (Space d)) (k : ℕ) : Set (Fin k → Space d) :=
  {x | (∀ i, x i ∈ Λ) ∧ ∃ Ω, IsDroplets σ μ x Ω}

/-! ### The definitions agree with those on a general Euclidean space -/

lemma divergence_eq (X : Space d → Space d) (x : Space d) :
    divergence X x = Alexandrov.divergence X x := by
  rw [Alexandrov.divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ),
    divergence]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp

lemma perimeter_eq (Ω : Set (Space d)) : perimeter Ω = Alexandrov.perimeter Ω := by
  simp only [perimeter, Alexandrov.perimeter, IsTestField, Alexandrov.IsTestField, divergence_eq]

/-- Stationarity in the sense of `HardSpheres.lean` is stationarity in the sense of this file. -/
theorem isStationary_iff (σ μ : ℝ) (Ω : Set (Space d)) :
    IsStationary σ μ Ω ↔ Alexandrov.IsStationary σ μ Ω := by
  have h1 : ∀ Ω : Set (Space d), energy σ μ Ω = Alexandrov.energy σ μ Ω := fun Ω => by
    rw [energy, Alexandrov.energy, perimeter_eq]
  have h2 : ∀ (X : Space d → Space d) t, deform X t = Alexandrov.deform X t := fun _ _ => rfl
  simp only [IsStationary, Alexandrov.IsStationary, h1, h2]
  exact Iff.rfl

/-! ### Components and centres of separated balls -/

variable {k : ℕ} {a : Fin k → Space d} {r : ℝ}

lemma centre_ball (c : Space d) (hr : 0 < r) : centre (ball c r) = c := by
  have hm : MeasurePreserving (fun x : Space d => (2 : ℝ) • c - x) volume volume :=
    Measure.measurePreserving_sub_left volume ((2 : ℝ) • c)
  have hpre : (fun x : Space d => (2 : ℝ) • c - x) ⁻¹' ball c r = ball c r := by
    ext x
    have h1 : (2 : ℝ) • c - x - c = -(x - c) := by module
    rw [mem_preimage, mem_ball_iff_norm, mem_ball_iff_norm, h1, norm_neg]
  have hemb : MeasurableEmbedding fun x : Space d => (2 : ℝ) • c - x :=
    (Homeomorph.subLeft ((2 : ℝ) • c)).measurableEmbedding
  have h1 := hm.setIntegral_preimage_emb hemb (fun y => y) (ball c r)
  rw [hpre] at h1
  have hi : IntegrableOn (fun x : Space d => x) (ball c r) :=
    (continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall
  have hv : volume (ball c r) ≠ ⊤ := measure_ball_lt_top.ne
  rw [integral_sub (integrableOn_const hv) hi, setIntegral_const, sub_eq_iff_eq_add, ← two_smul ℝ,
    smul_comm] at h1
  have h2 := smul_right_injective (Space d) (two_ne_zero : (2 : ℝ) ≠ 0) h1
  have hv0 : volume.real (ball c r) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' hv).ne'
  rw [centre, setAverage_eq, ← h2, smul_smul, inv_mul_cancel₀ hv0, one_smul]

lemma disjoint_balls (ha : ∀ i j, i ≠ j → 2 * r < dist (a i) (a j)) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (ball (a i) r) (ball (a j) r) :=
  ball_disjoint_ball (by have := ha i j hij; linarith)

lemma component_ball (ha : ∀ i j, i ≠ j → 2 * r < dist (a i) (a j)) {i : Fin k}
    {y : Space d} (hy : y ∈ ball (a i) r) :
    connectedComponentIn (⋃ i, ball (a i) r) y = ball (a i) r := by
  refine Subset.antisymm ?_ ((convex_ball (a i) r).isPreconnected.subset_connectedComponentIn hy
    (subset_iUnion (fun i => ball (a i) r) i))
  have hyU : y ∈ ⋃ i, ball (a i) r := mem_iUnion.2 ⟨i, hy⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_ball (x := a i))
    (isOpen_biUnion fun j (_ : j ∈ {j | j ≠ i}) => isOpen_ball (x := a j) (ε := r)) ?_ ?_
    ⟨y, mem_connectedComponentIn hyU, hy⟩
  · rw [Set.disjoint_iUnion₂_right]
    exact fun j hj => disjoint_balls ha (Ne.symm hj)
  · intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hz)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)

lemma components_balls (hr : 0 < r) (ha : ∀ i j, i ≠ j → 2 * r < dist (a i) (a j)) :
    components (⋃ i, ball (a i) r) = range fun i => ball (a i) r := by
  ext C
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ⟨i, (component_ball ha hi).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨a i, mem_iUnion.2 ⟨i, mem_ball_self hr⟩, component_ball ha (mem_ball_self hr)⟩

lemma sUnion_components (Ω : Set (Space d)) : ⋃₀ components Ω = Ω := by
  refine Subset.antisymm (sUnion_subset ?_) fun y hy => ?_
  · rintro _ ⟨y, -, rfl⟩
    exact connectedComponentIn_subset _ _
  · exact ⟨_, ⟨y, hy, rfl⟩, mem_connectedComponentIn hy⟩

/-! ### Main statements -/

/-- **The stationary regions are the configurations of hard spheres**, without hypothesis. `d ≥ 2`,
`σ, μ > 0`, `R = (d - 1) σ / μ`. The points `x 0, …, x (k-1)` are the centres of mass of the `k`
components of the stationary `C²` region `Ω` if and only if their distances are larger than `2R` and
`Ω` is the union of the balls of radius `R` around them. -/
theorem isDroplets_iff (hd : 2 ≤ d) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (x : Fin k → Space d)
    (Ω : Set (Space d)) :
    IsDroplets σ μ x Ω ↔ (∀ i j, i ≠ j → 2 * ((d - 1) * σ / μ) < dist (x i) (x j)) ∧
      Ω = ⋃ i, ball (x i) ((d - 1) * σ / μ) := by
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hR : 0 < (d - 1) * σ / μ := by positivity
  have hfin : finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hmain := stationary_regions (E := Space d) (by rw [hfin]; exact hd) hσ hμ Ω
  rw [hfin] at hmain
  constructor
  · rintro ⟨hreg, hstat, C, hCinj, hCr, hCx⟩
    obtain ⟨m, a, ha, hΩ⟩ := hmain.1 ⟨hreg, (isStationary_iff σ μ Ω).1 hstat⟩
    have hcomp : range C = range fun i => ball (a i) ((d - 1) * σ / μ) := by
      rw [hCr, hΩ, components_balls hR ha]
    have hτ : ∀ i, ∃ j, C i = ball (a j) ((d - 1) * σ / μ) := fun i => by
      have h1 : C i ∈ range fun i => ball (a i) ((d - 1) * σ / μ) := hcomp ▸ mem_range_self i
      obtain ⟨j, hj⟩ := h1
      exact ⟨j, hj.symm⟩
    choose τ hτ using hτ
    have hx : ∀ i, x i = a (τ i) := fun i => by rw [hCx i, hτ i, centre_ball _ hR]
    refine ⟨fun i j hij => ?_, ?_⟩
    · rw [hx i, hx j]
      refine ha _ _ fun h => hij (hCinj ?_)
      rw [hτ i, hτ j, h]
    · have h1 : Ω = ⋃ i, C i := by rw [← sUnion_range, hCr, sUnion_components]
      rw [h1]
      exact iUnion_congr fun i => by rw [hτ i, hx i]
  · rintro ⟨hx, hΩ⟩
    obtain ⟨h1, h2⟩ := hmain.2 ⟨k, x, hx, hΩ⟩
    refine ⟨h1, (isStationary_iff σ μ Ω).2 h2, fun i => ball (x i) ((d - 1) * σ / μ),
      fun i j hij => ?_, by rw [hΩ, components_balls hR hx], fun i => (centre_ball _ hR).symm⟩
    by_contra hne
    have h3 := disjoint_balls hx hne
    have h4 : ball (x i) ((d - 1) * σ / μ) = ball (x j) ((d - 1) * σ / μ) := hij
    rw [h4, disjoint_self] at h3
    exact (nonempty_ball.2 hR).ne_empty h3

/-- **Positions of the droplets = configurations of hard spheres of diameter `2R`**, without
hypothesis. The right side is `conf (2R) Λ k` of `HardSpheres.lean`; it differs from `confTouch` by a
null set (`confTouch_ae_eq` there). -/
theorem positions_eq (hd : 2 ≤ d) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (Λ : Set (Space d)) (k : ℕ) :
    positions σ μ Λ k = {x | (∀ i, x i ∈ Λ) ∧
      ∀ i j, i ≠ j → 2 * ((d - 1) * σ / μ) < dist (x i) (x j)} := by
  ext x
  simp only [positions, mem_ofPred_eq, isDroplets_iff hd hσ hμ]
  exact ⟨fun h => ⟨h.1, h.2.choose_spec.1⟩, fun h => ⟨h.1, _, h.2, rfl⟩⟩

/-- `Ω` is a critical point of the isoperimetric problem. -/
def IsCriticalPoint (Ω : Set (Space d)) : Prop := ∃ lam : ℝ, IsStationary 1 lam Ω

/-- **The hypothesis `Alexandrov d` of `HardSpheres.lean`, proved for `C²` regions**: a bounded open set
with boundary of class `C²` is a critical point of the isoperimetric problem if and only if it is a
finite union of balls of equal radii (with disjoint closures). -/
theorem alexandrov_C2 (hd : 2 ≤ d) (Ω : Set (Space d)) :
    (IsC2Region Ω ∧ IsCriticalPoint Ω) ↔ ∃ (k : ℕ) (r : ℝ) (c : Fin k → Space d), 0 < r ∧
      (∀ i j, i ≠ j → 2 * r < dist (c i) (c j)) ∧ Ω = ⋃ i, ball (c i) r := by
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hfin : finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hd' : 2 ≤ finrank ℝ (Space d) := by rw [hfin]; exact hd
  constructor
  · rintro ⟨hΩ, lam, hlam⟩
    have hst := (isStationary_iff 1 lam Ω).1 hlam
    rcases le_or_gt lam 0 with h0 | h0
    · refine ⟨0, 1, Fin.elim0, one_pos, fun i => i.elim0, ?_⟩
      rw [no_stationary_region hd' one_pos h0 hΩ hst, iUnion_of_empty]
    · obtain ⟨k, c, hc, hΩc⟩ := (stationary_regions hd' one_pos h0 Ω).1 ⟨hΩ, hst⟩
      rw [hfin] at hc hΩc
      exact ⟨k, (d - 1) * 1 / lam, c, by positivity, hc, hΩc⟩
  · rintro ⟨k, r, c, hr, hc, hΩc⟩
    have h1 : (d - 1) * 1 / ((d - 1) / r) = r := by field_simp
    have h2 := (stationary_regions hd' one_pos (by positivity : 0 < ((d : ℝ) - 1) / r) Ω).2
      ⟨k, c, by rw [hfin, h1]; exact hc, by rw [hfin, h1]; exact hΩc⟩
    exact ⟨h2.1, _, (isStationary_iff 1 _ Ω).2 h2.2⟩

end HS

end Alexandrov

end
