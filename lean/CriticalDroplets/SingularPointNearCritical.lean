import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.ContinuousMap.Compact

/-!
# A singular point near the first solution of `Y = Y_c`

Formal proof of Theorem 4 of paper 2 (Appendix F, see README.md) and of the inequality (F6). Theorem and equation numbers are
those of the paper. `y` is the coordinate `ln (Y_c/Y)`, so that `Y = Y_c e^(-y)`; `Pi` is the pressure of the droplets and `p` that of hard
spheres. Both are arbitrary functions here: that the pressure of the droplets is close to `p(Y)` on the segment, or at the points, is a premise.

* `singular_point_near_first_solution`: Theorem 4. `ellipse` is the open region bounded by the ellipse with foci at the ends of the segment
  whose semiaxes add up to `ϱ` times half the length of the segment (`semiaxes`); `bestDeviation` is `η_n`. `exists_best_polynomial`: the
  polynomial that approximates a continuous function best exists. `premises_satisfiable`: an example in which all premises hold.
* `exists_polynomial_approx`: Bernstein's bound, Eq. (F5).
* `linear_program_bound`: Eq. (F6) for a function that is analytic and bounded in the open disk; `singular_point_in_disk`: if some
  numbers `ν_i` violate it, there is a singular point in the disk, or the function exceeds the bound there.

Technical form of some steps: the expansion of Eq. (F4) is the Fourier series of `Π` on the unit circle of the variable `ζ'`; its
coefficients are bounded by moving the circle of integration to the radii `ϱ' → ϱ` and `ϱ' → 1/ϱ`. For Eq. (F6) Cauchy's formula is used on
smaller circles, whose radius then tends to that of the disk. The condition `Re y ≥ 0` on the segment is not needed.
-/

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Polynomial ENNReal

namespace SingularPoint

/-! ## The ellipse -/

/-- The region bounded by the ellipse with the foci `a`, `b` whose semiaxes add up to `ϱ` times half the distance of the foci
(see `semiaxes`): the sum of the distances from the foci is less than the major axis `(|b - a|/2) (ϱ + 1/ϱ)`. -/
def ellipse (a b : ℂ) (ϱ : ℝ) : Set ℂ := {y | ‖y - a‖ + ‖y - b‖ < ‖b - a‖ / 2 * (ϱ + ϱ⁻¹)}

/-- Check of the definition: an ellipse with half the focal distance `c` whose semiaxes `A > B` add up to `ϱ c`, `A^2 - B^2 = c^2`, has the
major axis `2 A = c (ϱ + 1/ϱ)`. -/
theorem semiaxes {A B c ϱ : ℝ} (hc : 0 < c) (hϱ : 0 < ϱ) (h1 : A + B = ϱ * c) (h2 : A ^ 2 - B ^ 2 = c ^ 2) :
    2 * A = c * (ϱ + ϱ⁻¹) ∧ 2 * B = c * (ϱ - ϱ⁻¹) := by
  have h3 : (A - B) * (ϱ * c) = c ^ 2 := by rw [← h1, ← h2]; ring
  have h4 : A - B = c * ϱ⁻¹ := by
    have : ϱ * c ≠ 0 := by positivity
    rw [← mul_right_inj' this]
    field_simp
    nlinarith
  constructor <;> linarith

lemma isOpen_ellipse (a b : ℂ) (ϱ : ℝ) : IsOpen (ellipse a b ϱ) :=
  isOpen_lt (by fun_prop) continuous_const

/-- The map `ζ ↦ (a + b)/2 + ((b - a)/2) (ζ + 1/ζ)/2` of the annulus onto the ellipse. -/
noncomputable def jmap (a b ζ : ℂ) : ℂ := (a + b) / 2 + (b - a) / 2 * ((ζ + ζ⁻¹) / 2)

lemma jmap_mem {a b : ℂ} (hab : a ≠ b) {ϱ : ℝ} (hϱ : 1 < ϱ) {ζ : ℂ} (h1 : ϱ⁻¹ < ‖ζ‖) (h2 : ‖ζ‖ < ϱ) :
    jmap a b ζ ∈ ellipse a b ϱ := by
  have hϱ0 : 0 < ϱ := by linarith
  have hr : 0 < ‖ζ‖ := (inv_pos.2 hϱ0).trans h1
  have hζ : ζ ≠ 0 := norm_pos_iff.1 hr
  have e1 : jmap a b ζ - a = (b - a) / 2 * ((ζ + 1) ^ 2 / (2 * ζ)) := by
    rw [jmap]; field_simp; ring
  have e2 : jmap a b ζ - b = (b - a) / 2 * ((ζ - 1) ^ 2 / (2 * ζ)) := by
    rw [jmap]; field_simp; ring
  have hpar : ‖ζ + 1‖ ^ 2 + ‖ζ - 1‖ ^ 2 = 2 * (‖ζ‖ ^ 2 + 1) := by
    have := parallelogram_law_with_norm ℝ ζ 1
    simpa using this
  have e3 : ‖jmap a b ζ - a‖ + ‖jmap a b ζ - b‖ = ‖b - a‖ / 2 * (‖ζ‖ + ‖ζ‖⁻¹) := by
    rw [e1, e2, norm_mul, norm_mul, norm_div, norm_div, norm_div, norm_pow, norm_pow, norm_mul]
    simp only [RCLike.norm_ofNat]
    have e4 : ‖b - a‖ / 2 * (‖ζ + 1‖ ^ 2 / (2 * ‖ζ‖)) + ‖b - a‖ / 2 * (‖ζ - 1‖ ^ 2 / (2 * ‖ζ‖)) =
        ‖b - a‖ / 2 * ((‖ζ + 1‖ ^ 2 + ‖ζ - 1‖ ^ 2) / (2 * ‖ζ‖)) := by ring
    rw [e4, hpar]
    field_simp
  show ‖jmap a b ζ - a‖ + ‖jmap a b ζ - b‖ < ‖b - a‖ / 2 * (ϱ + ϱ⁻¹)
  rw [e3]
  have hba : 0 < ‖b - a‖ / 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hab))
    linarith
  refine mul_lt_mul_of_pos_left ?_ hba
  have h3 : 1 < ϱ * ‖ζ‖ := by
    rw [inv_lt_iff_one_lt_mul₀ hϱ0] at h1
    linarith
  have h4 : ϱ + ϱ⁻¹ - (‖ζ‖ + ‖ζ‖⁻¹) = (ϱ - ‖ζ‖) * (ϱ * ‖ζ‖ - 1) / (ϱ * ‖ζ‖) := by
    field_simp
    ring
  have h5 : 0 < (ϱ - ‖ζ‖) * (ϱ * ‖ζ‖ - 1) / (ϱ * ‖ζ‖) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  linarith

/-! ## The Chebyshev coefficients, Eq. (F4) -/

/-- The integral `∮ G(ζ) ζ^(-k-1) dζ` over the circle `|ζ| = r`. -/
noncomputable def cint (G : ℂ → ℂ) (k : ℤ) (r : ℝ) : ℂ := ∮ z in C(0, r), (z - 0)⁻¹ • (z ^ (-k) * G z)

/-- The integral does not depend on the radius. -/
lemma cint_eq {G : ℂ → ℂ} {ϱ : ℝ} (hϱ : 1 < ϱ) (hG : ∀ ζ : ℂ, ϱ⁻¹ < ‖ζ‖ → ‖ζ‖ < ϱ → DifferentiableAt ℂ G ζ) (k : ℤ)
    {r R : ℝ} (hr : ϱ⁻¹ < r) (hrR : r ≤ R) (hR : R < ϱ) : cint G k R = cint G k r := by
  have hr0 : 0 < r := (inv_pos.2 (by linarith)).trans hr
  have hd : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → DifferentiableAt ℂ (fun z => z ^ (-k) * G z) z := fun z h1 h2 =>
    (differentiableAt_zpow.2 (Or.inl (norm_pos_iff.1 (hr0.trans_le h1)))).mul (hG z (hr.trans_le h1) (h2.trans_lt hR))
  refine Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable hr0 hrR
    countable_empty (fun z hz => ?_) fun z hz => ?_
  · have h1 := hz.1
    have h2 := hz.2
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_ball_zero_iff, not_lt] at h2
    exact (hd z h2 h1).continuousAt.continuousWithinAt
  · have h1 := hz.1.1
    have h2 := hz.1.2
    rw [mem_ball_zero_iff] at h1
    rw [mem_closedBall_zero_iff, not_le] at h2
    exact hd z h2.le h1.le

lemma cint_bound {G : ℂ → ℂ} {ϱ B : ℝ} (hϱ : 1 < ϱ) (hB : ∀ ζ : ℂ, ϱ⁻¹ < ‖ζ‖ → ‖ζ‖ < ϱ → ‖G ζ‖ ≤ B) (k : ℤ) {r : ℝ}
    (hr : ϱ⁻¹ < r) (hr' : r < ϱ) : ‖cint G k r‖ ≤ 2 * π * (B * r ^ (-k)) := by
  have hr0 : 0 < r := (inv_pos.2 (by linarith)).trans hr
  have h1 : ∀ z ∈ sphere (0 : ℂ) r, ‖(z - 0)⁻¹ • (z ^ (-k) * G z)‖ ≤ r⁻¹ * (r ^ (-k) * B) := by
    intro z hz
    have hz' : ‖z‖ = r := by simpa using hz
    rw [sub_zero, norm_smul, norm_inv, norm_mul, norm_zpow, hz']
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB z (by rw [hz']; exact hr) (by rw [hz']; exact hr'))
      (zpow_pos hr0 _).le) (inv_pos.2 hr0).le
  refine (circleIntegral.norm_integral_le_of_norm_le_const hr0.le h1).trans (le_of_eq ?_)
  field_simp

/-- `|a_k| ≤ B ϱ^(-|k|)`, by letting the radius tend to `ϱ` or `1/ϱ`. -/
lemma cint_one_bound {G : ℂ → ℂ} {ϱ B : ℝ} (hϱ : 1 < ϱ)
    (hG : ∀ ζ : ℂ, ϱ⁻¹ < ‖ζ‖ → ‖ζ‖ < ϱ → DifferentiableAt ℂ G ζ)
    (hB : ∀ ζ : ℂ, ϱ⁻¹ < ‖ζ‖ → ‖ζ‖ < ϱ → ‖G ζ‖ ≤ B) (k : ℤ) :
    ‖(2 * π * I)⁻¹ * cint G k 1‖ ≤ B * (ϱ⁻¹) ^ k.natAbs := by
  have hϱ0 : 0 < ϱ := by linarith
  have hϱ1 : ϱ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hϱ
  have hall : ∀ r ∈ Ioo ϱ⁻¹ ϱ, ‖cint G k 1‖ ≤ 2 * π * (B * r ^ (-k)) := by
    intro r hr
    have h1 : cint G k 1 = cint G k r := by
      rcases le_total r 1 with h | h
      · exact cint_eq hϱ hG k hr.1 h hϱ
      · exact (cint_eq hϱ hG k hϱ1 h hr.2).symm
    rw [h1]
    exact cint_bound hϱ hB k hr.1 hr.2
  have hlim : ∀ r₀ : ℝ, r₀ ≠ 0 → ContinuousAt (fun r : ℝ => 2 * π * (B * r ^ (-k))) r₀ := fun r₀ h =>
    continuousAt_const.mul (continuousAt_const.mul (continuousAt_zpow₀ r₀ (-k) (Or.inl h)))
  have h2 : ‖cint G k 1‖ ≤ 2 * π * (B * (ϱ⁻¹) ^ k.natAbs) := by
    rcases Int.natAbs_eq k with hk | hk
    · -- `k ≥ 0`: radius `ϱ`
      have h3 : ϱ ^ (-k) = (ϱ⁻¹) ^ k.natAbs := by
        nth_rw 1 [hk]; rw [zpow_neg, zpow_natCast, inv_pow]
      rw [← h3]
      refine ge_of_tendsto ((hlim ϱ hϱ0.ne').tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ϱ))) ?_
      filter_upwards [Ioo_mem_nhdsLT (hϱ1.trans hϱ)] with r hr
      exact hall r hr
    · -- `k ≤ 0`: radius `1/ϱ`
      have h3 : (ϱ⁻¹) ^ (-k) = (ϱ⁻¹) ^ k.natAbs := by
        nth_rw 1 [hk]; rw [neg_neg, zpow_natCast]
      rw [← h3]
      refine ge_of_tendsto ((hlim ϱ⁻¹ (inv_pos.2 hϱ0).ne').tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi ϱ⁻¹))) ?_
      filter_upwards [Ioo_mem_nhdsGT (hϱ1.trans hϱ)] with r hr
      exact hall r hr
  have h4 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    simp
  rw [norm_mul, h4]
  calc (2 * π)⁻¹ * ‖cint G k 1‖ ≤ (2 * π)⁻¹ * (2 * π * (B * (ϱ⁻¹) ^ k.natAbs)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

/-- The Fourier series of `G(e^{iθ})` with the coefficients `cint`. -/
lemma hasSum_fourier {G : ℂ → ℂ} {ϱ B : ℝ} (hϱ : 1 < ϱ)
    (hG : ∀ ζ : ℂ, ϱ⁻¹ < ‖ζ‖ → ‖ζ‖ < ϱ → DifferentiableAt ℂ G ζ)
    (hB : ∀ ζ : ℂ, ϱ⁻¹ < ‖ζ‖ → ‖ζ‖ < ϱ → ‖G ζ‖ ≤ B) (θ : ℝ) :
    HasSum (fun k : ℤ => (2 * π * I)⁻¹ * cint G k 1 * Complex.exp (k * θ * I)) (G (Complex.exp (θ * I))) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hϱ1 : ϱ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hϱ
  have hcirc : ∀ z : Circle, ContinuousAt G (z : ℂ) := fun z =>
    (hG z (by rw [Circle.norm_coe]; exact hϱ1) (by rw [Circle.norm_coe]; exact hϱ)).continuousAt
  set f : C(AddCircle (2 * π), ℂ) := ⟨fun x => G (AddCircle.toCircle x), continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := G) (f := fun x : AddCircle (2 * π) => ((AddCircle.toCircle x : Circle) : ℂ)) (hcirc _)
      (by fun_prop)⟩ with hf
  have htc : ∀ x : ℝ, ((AddCircle.toCircle (x : AddCircle (2 * π)) : Circle) : ℂ) = Complex.exp (x * I) := by
    intro x
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_self Real.two_pi_pos.ne', one_mul]
  have hfou : ∀ (k : ℤ) (x : ℝ), fourier k (x : AddCircle (2 * π)) = Complex.exp (k * x * I) := by
    intro k x
    rw [fourier_coe_apply]
    congr 1
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  -- the Fourier coefficients
  have hcoef : ∀ k : ℤ, fourierCoeff f k = (2 * π * I)⁻¹ * cint G k 1 := by
    intro k
    have h1 := fourierCoeff_eq_intervalIntegral f k 0
    rw [zero_add] at h1
    have h2 : cint G k 1 = I * ∫ x in (0 : ℝ)..2 * π, fourier (-k) (x : AddCircle (2 * π)) • f x := by
      rw [cint, circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have h3 : circleMap 0 1 x = Complex.exp (x * I) := by simp [circleMap]
      show deriv (circleMap 0 1) x • ((circleMap 0 1 x - 0)⁻¹ • (circleMap 0 1 x ^ (-k) * G (circleMap 0 1 x))) =
        I * (fourier (-k) (x : AddCircle (2 * π)) • f x)
      have h4 : f (x : AddCircle (2 * π)) = G (Complex.exp (x * I)) := by
        show G (AddCircle.toCircle (x : AddCircle (2 * π))) = _
        rw [htc]
      have h5 : Complex.exp (x * I) ≠ 0 := Complex.exp_ne_zero _
      rw [deriv_circleMap, h3, h4, hfou, sub_zero, ← Complex.exp_int_mul]
      simp only [smul_eq_mul]
      have h6 : ((-k : ℤ) : ℂ) * (x * I) = ((-k : ℤ) : ℂ) * x * I := by ring
      rw [h6]
      field_simp
    rw [h1, h2, Complex.real_smul]
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  -- summability
  have hgeo : Summable fun n : ℕ => B * (ϱ⁻¹) ^ n :=
    (summable_geometric_of_lt_one (inv_pos.2 (by linarith)).le hϱ1).mul_left B
  have hsum : Summable (fourierCoeff f) := by
    refine Summable.of_norm_bounded (g := fun k : ℤ => B * (ϱ⁻¹) ^ k.natAbs) ?_ fun k => ?_
    · refine Summable.of_nat_of_neg ?_ ?_
      · simpa using hgeo
      · simpa using hgeo
    · rw [hcoef]
      exact cint_one_bound hϱ hG hB k
  have h := has_pointwise_sum_fourier_series_of_summable hsum (θ : AddCircle (2 * π))
  have h7 : f (θ : AddCircle (2 * π)) = G (Complex.exp (θ * I)) := by
    show G (AddCircle.toCircle (θ : AddCircle (2 * π))) = _
    rw [htc]
  rw [h7] at h
  refine h.congr_fun fun k => ?_
  rw [hcoef, hfou, smul_eq_mul]

/-! ## Bernstein's bound, Eq. (F5) -/

/-- A sum over the integers with terms bounded by `B q^|k|`, truncated at `|k| ≤ n`: the error is at most `2 B q^(n+1)/(1 - q)`. -/
lemma tail_bound {f : ℤ → ℂ} {s : ℂ} (hf : HasSum f s) {B q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hb : ∀ k : ℤ, ‖f k‖ ≤ B * q ^ k.natAbs) (n : ℕ) :
    ‖s - ((∑ j ∈ Finset.range (n + 1), f j) + ∑ j ∈ Finset.range n, f (-(j + 1 : ℕ)))‖ ≤ 2 * (B * q ^ (n + 1) / (1 - q)) := by
  have s1 : Summable fun j : ℕ => f j := hf.summable.comp_injective Nat.cast_injective
  have s2 : Summable fun j : ℕ => f (-(j + 1 : ℕ)) :=
    hf.summable.comp_injective (i := fun j : ℕ => (-(j + 1 : ℕ) : ℤ)) fun i j h => by
      simp only [neg_inj] at h
      omega
  have h0 : s = (∑' j : ℕ, f j) + ∑' j : ℕ, f (-(j + 1 : ℕ)) := by
    have h1 := hf.nat_add_neg_add_one
    have h2 : (fun j : ℕ => f j + f (-((j : ℤ) + 1))) = fun j : ℕ => f j + f (-(j + 1 : ℕ)) := by
      ext j; push_cast; rfl
    rw [h2] at h1
    exact h1.unique (s1.hasSum.add s2.hasSum)
  have hgeo : HasSum (fun j : ℕ => B * q ^ (j + (n + 1))) (B * q ^ (n + 1) / (1 - q)) := by
    have h1 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (B * q ^ (n + 1))
    refine (h1.congr_fun fun j => ?_)
    rw [pow_add]; ring
  have t1 : ‖∑' j : ℕ, f ((j + (n + 1) : ℕ) : ℤ)‖ ≤ B * q ^ (n + 1) / (1 - q) :=
    tsum_of_norm_bounded hgeo fun j => by
      have := hb ((j + (n + 1) : ℕ) : ℤ)
      rwa [Int.natAbs_natCast] at this
  have t2 : ‖∑' j : ℕ, f (-((j + n + 1 : ℕ) : ℤ))‖ ≤ B * q ^ (n + 1) / (1 - q) :=
    tsum_of_norm_bounded hgeo fun j => by
      have := hb (-((j + n + 1 : ℕ) : ℤ))
      rwa [Int.natAbs_neg, Int.natAbs_natCast, add_assoc] at this
  have e1 := s1.sum_add_tsum_nat_add (n + 1)
  have e2 := s2.sum_add_tsum_nat_add n
  have e3 : s - ((∑ j ∈ Finset.range (n + 1), f j) + ∑ j ∈ Finset.range n, f (-(j + 1 : ℕ))) =
      (∑' j : ℕ, f ((j + (n + 1) : ℕ) : ℤ)) + ∑' j : ℕ, f (-((j + n + 1 : ℕ) : ℤ)) := by
    rw [h0, ← e1, ← e2]
    ring
  rw [e3]
  linarith [norm_add_le (∑' j : ℕ, f ((j + (n + 1) : ℕ) : ℤ)) (∑' j : ℕ, f (-((j + n + 1 : ℕ) : ℤ)))]

/-- A series in `cos (k θ)` with coefficients bounded by `B q^|k|`, truncated at `|k| ≤ n`, is a polynomial of degree at most `n` in `cos θ`. -/
lemma exists_polynomial_cos {c : ℤ → ℂ} {B q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hcb : ∀ k, ‖c k‖ ≤ B * q ^ k.natAbs) {g : ℝ → ℂ}
    (hcos : ∀ θ : ℝ, HasSum (fun k : ℤ => c k * Complex.cos (k * θ)) (g θ)) (n : ℕ) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ θ : ℝ, ‖g θ - P.eval (Complex.cos θ)‖ ≤ 2 * (B * q ^ (n + 1) / (1 - q)) := by
  refine ⟨(∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * Polynomial.Chebyshev.T ℂ j) +
    ∑ j ∈ Finset.range n, Polynomial.C (c (-(j + 1 : ℕ))) * Polynomial.Chebyshev.T ℂ (j + 1 : ℕ), ?_, fun θ => ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
      have := Finset.mem_range.1 hj
      omega
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
      have := Finset.mem_range.1 hj
      omega
  · have h1 := tail_bound (hcos θ) hq0 hq1 (fun k => by
      rw [norm_mul]
      have h3 : ‖Complex.cos (k * θ)‖ ≤ 1 := by
        have : Complex.cos (k * θ) = ((Real.cos (k * θ) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
      exact (mul_le_of_le_one_right (norm_nonneg _) h3).trans (hcb k)) n
    convert h1 using 3
    rw [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    have e1 : ∀ j : ℕ, (Polynomial.C (c j) * Polynomial.Chebyshev.T ℂ j).eval (Complex.cos θ) =
        c j * Complex.cos (((j : ℕ) : ℤ) * θ) := fun j => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_complex_cos]
    have e2 : ∀ j : ℕ, (Polynomial.C (c (-(j + 1 : ℕ))) * Polynomial.Chebyshev.T ℂ (j + 1 : ℕ)).eval (Complex.cos θ) =
        c (-(j + 1 : ℕ)) * Complex.cos (((-(j + 1 : ℕ) : ℤ) : ℂ) * θ) := fun j => by
      have h2 : Complex.cos (((-(j + 1 : ℕ) : ℤ) : ℂ) * θ) = Complex.cos ((((j + 1 : ℕ) : ℤ) : ℂ) * θ) := by
        rw [Int.cast_neg, neg_mul, Complex.cos_neg]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_complex_cos, h2]
    simp only [e1, e2]

/-- **Bernstein's bound.** A function that is analytic with `|F| ≤ B` in the ellipse deviates on the segment between the foci from some
polynomial of degree at most `n` by at most `2 B ϱ^(-n)/(ϱ - 1)`. -/
theorem exists_polynomial_approx {a b : ℂ} (hab : a ≠ b) {ϱ B : ℝ} (hϱ : 1 < ϱ) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ellipse a b ϱ)) (hB : ∀ y ∈ ellipse a b ϱ, ‖F y‖ ≤ B) (n : ℕ) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ y ∈ segment ℝ a b, ‖F y - P.eval y‖ ≤ 2 * B * ϱ ^ (-(n : ℤ)) / (ϱ - 1) := by
  have hϱ0 : 0 < ϱ := by linarith
  have hϱ1 : ϱ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hϱ
  set G : ℂ → ℂ := fun ζ => F (jmap a b ζ) with hG
  have hGd : ∀ ζ : ℂ, ϱ⁻¹ < ‖ζ‖ → ‖ζ‖ < ϱ → DifferentiableAt ℂ G ζ := by
    intro ζ h1 h2
    have hζ : ζ ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hϱ0).trans h1)
    have d1 : DifferentiableAt ℂ (jmap a b) ζ := by
      unfold jmap
      fun_prop (disch := exact hζ)
    exact DifferentiableAt.comp (g := F) (f := jmap a b) ζ
      (hF.differentiableAt ((isOpen_ellipse a b ϱ).mem_nhds (jmap_mem hab hϱ h1 h2))) d1
  have hGb : ∀ ζ : ℂ, ϱ⁻¹ < ‖ζ‖ → ‖ζ‖ < ϱ → ‖G ζ‖ ≤ B := fun ζ h1 h2 => hB _ (jmap_mem hab hϱ h1 h2)
  set c : ℤ → ℂ := fun k => (2 * π * I)⁻¹ * cint G k 1 with hc
  have hcb : ∀ k, ‖c k‖ ≤ B * (ϱ⁻¹) ^ k.natAbs := fun k => cint_one_bound hϱ hGd hGb k
  -- the expansion in `cos (k θ)`
  have hcos : ∀ θ : ℝ, HasSum (fun k : ℤ => c k * Complex.cos (k * θ))
      (F ((a + b) / 2 + (b - a) / 2 * Complex.cos θ)) := by
    intro θ
    have h1 := hasSum_fourier hϱ hGd hGb θ
    have h2 := hasSum_fourier hϱ hGd hGb (-θ)
    have h3 : ∀ x : ℝ, G (Complex.exp (x * I)) = F ((a + b) / 2 + (b - a) / 2 * Complex.cos x) := by
      intro x
      simp only [hG, jmap]
      congr 3
      rw [← Complex.exp_neg, Complex.cos]
      ring_nf
    rw [h3] at h1 h2
    have h4 : Complex.cos ((-θ : ℝ) : ℂ) = Complex.cos θ := by rw [Complex.ofReal_neg, Complex.cos_neg]
    rw [h4] at h2
    have h5 := (h1.add h2).mul_left (1 / 2)
    rw [show (1 / 2 : ℂ) * (F ((a + b) / 2 + (b - a) / 2 * Complex.cos θ) + F ((a + b) / 2 + (b - a) / 2 * Complex.cos θ)) =
      F ((a + b) / 2 + (b - a) / 2 * Complex.cos θ) by ring] at h5
    refine h5.congr_fun fun k => ?_
    simp only [hc, Complex.cos]
    have h6 : ((k : ℂ) * ((-θ : ℝ) : ℂ) * I) = -(k * θ) * I := by push_cast; ring
    rw [h6]
    ring
  obtain ⟨P₀, hdeg0, heval⟩ := exists_polynomial_cos (inv_pos.2 hϱ0).le hϱ1 hcb hcos n
  have hba : (b - a) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm hab)) two_ne_zero
  refine ⟨P₀.comp (Polynomial.C ((b - a) / 2)⁻¹ * (Polynomial.X - Polynomial.C ((a + b) / 2))), ?_, fun y hy => ?_⟩
  · refine Polynomial.natDegree_comp_le.trans ?_
    have h1 : (Polynomial.C ((b - a) / 2)⁻¹ * (Polynomial.X - Polynomial.C ((a + b) / 2))).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
    calc _ ≤ n * 1 := Nat.mul_le_mul hdeg0 h1
      _ = n := mul_one n
  · -- `y = (a + b)/2 + ((b - a)/2) cos θ`
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
    have hx1 : -1 ≤ t - s := by linarith
    have hx2 : t - s ≤ 1 := by linarith
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Real.cos θ = t - s := ⟨Real.arccos (t - s), Real.cos_arccos hx1 hx2⟩
    have hcosθ : Complex.cos θ = (t : ℂ) - s := by rw [← Complex.ofReal_cos, hθ]; push_cast; rfl
    have hy : s • a + t • b = (a + b) / 2 + (b - a) / 2 * Complex.cos θ := by
      have hst' : (s : ℂ) + t = 1 := by exact_mod_cast hst
      rw [hcosθ, Complex.real_smul, Complex.real_smul]
      linear_combination ((a + b) / 2) * hst'
    rw [hy, Polynomial.eval_comp]
    have h1 : (Polynomial.C ((b - a) / 2)⁻¹ * (Polynomial.X - Polynomial.C ((a + b) / 2))).eval
        ((a + b) / 2 + (b - a) / 2 * Complex.cos θ) = Complex.cos θ := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ hba]
    rw [h1]
    refine (heval θ).trans (le_of_eq ?_)
    rw [zpow_neg, zpow_natCast, inv_pow, pow_succ]
    have h4 : ϱ - 1 ≠ 0 := by linarith
    field_simp

/-! ## Theorem 4 -/

/-- `η_n`: the largest deviation of `f` on the segment from the polynomial of degree at most `n` that approximates it best, i.e. the minimum
over these polynomials `P` of the largest value of `|f - P|` on the segment. (`exists_best_polynomial`: the minimum is attained.) -/
noncomputable def bestDeviation (f : ℂ → ℂ) (a b : ℂ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ P : {P : ℂ[X] // P.natDegree ≤ n}, ⨆ y : segment ℝ a b, ‖f y - P.1.eval (y : ℂ)‖ₑ

/-- **Theorem 4 of the long paper.** Let `a ≠ b` be the end points of the segment `I`, and let the ellipse with the foci `a`, `b` have semiaxes that add
up to `ϱ > 1` times half the length of `I`. On `I` let `|Π(y) - p(Y_c e^(-y))| ≤ η`, and let `η_n` be the largest deviation of `p(Y_c e^(-y))`
from the polynomial of degree `n` that approximates it best. If `η_n > η + 2 Π_max ϱ^(-n)/(ϱ - 1)` for one `n`, Eq. (F3), then `Π` is
not an analytic function with `|Π| ≤ Π_max` in the ellipse. Nothing is assumed about `p`, `Π`, `Y_c` or the position of the segment. -/
theorem singular_point_near_first_solution {a b : ℂ} (hab : a ≠ b) {ϱ : ℝ} (hϱ : 1 < ϱ) {p Pi : ℂ → ℂ} {Yc : ℂ} {η Pimax : ℝ}
    (hη : ∀ y ∈ segment ℝ a b, ‖Pi y - p (Yc * Complex.exp (-y))‖ ≤ η) {n : ℕ}
    (h : ENNReal.ofReal (η + 2 * Pimax * ϱ ^ (-(n : ℤ)) / (ϱ - 1)) < bestDeviation (fun y => p (Yc * Complex.exp (-y))) a b n) :
    ¬ (AnalyticOnNhd ℂ Pi (ellipse a b ϱ) ∧ ∀ y ∈ ellipse a b ϱ, ‖Pi y‖ ≤ Pimax) := by
  rintro ⟨hPi, hmax⟩
  obtain ⟨P, hdeg, hP⟩ := exists_polynomial_approx hab hϱ hPi.differentiableOn hmax n
  refine absurd h (not_lt.2 ?_)
  refine (iInf_le _ (⟨P, hdeg⟩ : {P : ℂ[X] // P.natDegree ≤ n})).trans (iSup_le fun y => ?_)
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : p (Yc * Complex.exp (-(y : ℂ))) - P.eval (y : ℂ) =
      -(Pi y - p (Yc * Complex.exp (-(y : ℂ)))) + (Pi y - P.eval (y : ℂ)) := by ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hP y y.2))
  rw [norm_neg]
  exact hη y y.2

/-! ## The best polynomial exists -/

lemma isCompact_seg (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- For a function that is continuous on the segment there is a polynomial of degree at most `n` that approximates it best; `η_n` is the largest
deviation from this polynomial. -/
theorem exists_best_polynomial {f : ℂ → ℂ} {a b : ℂ} (hf : ContinuousOn f (segment ℝ a b)) (n : ℕ) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ bestDeviation f a b n = ⨆ y : segment ℝ a b, ‖f y - P.eval (y : ℂ)‖ₑ := by
  have hK : CompactSpace (segment ℝ a b) := isCompact_iff_compactSpace.1 (isCompact_seg a b)
  set F : C(segment ℝ a b, ℂ) := ⟨fun y => f y, continuousOn_iff_continuous_domRestrict.1 hf⟩ with hF
  -- the finite-dimensional space of the polynomials of degree at most `n` as functions on the segment
  set Φ : (Fin (n + 1) → ℂ) →ₗ[ℂ] C(segment ℝ a b, ℂ) :=
    { toFun := fun v => ⟨fun y => ∑ i : Fin (n + 1), v i * (y : ℂ) ^ (i : ℕ), by fun_prop⟩
      map_add' := fun v w => by
        ext y
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t v => by
        ext y
        simp [Finset.mul_sum, mul_assoc] } with hΦ
  set W : Submodule ℂ C(segment ℝ a b, ℂ) := LinearMap.range Φ with hW
  have : FiniteDimensional ℂ W := inferInstance
  have : ProperSpace W := FiniteDimensional.proper ℂ W
  have hcont : Continuous fun w : W => ‖F - (w : C(segment ℝ a b, ℂ))‖ := by fun_prop
  have hlim : Tendsto (fun w : W => ‖F - (w : C(segment ℝ a b, ℂ))‖) (cocompact W) atTop := by
    refine tendsto_atTop_mono (f := fun w : W => ‖w‖ - ‖F‖) (fun w => ?_)
      (tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop (E := W)))
    have h1 := norm_sub_norm_le (w : C(segment ℝ a b, ℂ)) F
    rw [norm_sub_rev] at h1
    exact h1
  obtain ⟨w₀, hw₀⟩ := hcont.exists_forall_le hlim
  obtain ⟨v₀, hv₀⟩ := w₀.2
  -- polynomials and elements of `W`
  have hpoly : ∀ P : ℂ[X], P.natDegree ≤ n → ∃ w : W, ∀ y : segment ℝ a b, (w : C(segment ℝ a b, ℂ)) y = P.eval (y : ℂ) := by
    intro P hP
    refine ⟨⟨Φ fun i => P.coeff i, LinearMap.mem_range_self _ _⟩, fun y => ?_⟩
    show ∑ i : Fin (n + 1), P.coeff i * (y : ℂ) ^ (i : ℕ) = _
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_range]
  set P₀ : ℂ[X] := ∑ i : Fin (n + 1), Polynomial.C (v₀ i) * Polynomial.X ^ (i : ℕ) with hP₀
  have hdeg : P₀.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.2)
  have hP₀w : ∀ y : segment ℝ a b, (w₀ : C(segment ℝ a b, ℂ)) y = P₀.eval (y : ℂ) := by
    intro y
    rw [← hv₀]
    show ∑ i : Fin (n + 1), v₀ i * (y : ℂ) ^ (i : ℕ) = _
    rw [hP₀, Polynomial.eval_finsetSum]
    simp
  refine ⟨P₀, hdeg, le_antisymm (iInf_le _ (⟨P₀, hdeg⟩ : {P : ℂ[X] // P.natDegree ≤ n})) (le_iInf fun P => ?_)⟩
  obtain ⟨w, hw⟩ := hpoly P.1 P.2
  -- compare the largest deviations through the supremum norm
  set S := ⨆ y : segment ℝ a b, ‖f y - P.1.eval (y : ℂ)‖ₑ with hS
  rcases eq_or_ne S ⊤ with hT | hT
  · rw [hT]; exact le_top
  have h1 : ‖F - (w : C(segment ℝ a b, ℂ))‖ ≤ S.toReal := by
    refine (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).2 fun y => ?_
    have h2 : ‖f y - P.1.eval (y : ℂ)‖ₑ ≤ S := le_iSup (fun y : segment ℝ a b => ‖f y - P.1.eval (y : ℂ)‖ₑ) y
    have h3 : (F - (w : C(segment ℝ a b, ℂ))) y = f y - P.1.eval (y : ℂ) := by
      rw [ContinuousMap.sub_apply, hw y]; rfl
    rw [h3, ← toReal_eNorm]
    exact ENNReal.toReal_mono hT h2
  refine iSup_le fun y => ?_
  have h4 : ‖f y - P₀.eval (y : ℂ)‖ ≤ S.toReal := by
    have h5 : (F - (w₀ : C(segment ℝ a b, ℂ))) y = f y - P₀.eval (y : ℂ) := by
      rw [ContinuousMap.sub_apply, hP₀w y]; rfl
    rw [← h5]
    exact ((F - (w₀ : C(segment ℝ a b, ℂ))).norm_coe_le_norm y).trans ((hw₀ w).trans h1)
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal h4).trans (ENNReal.ofReal_toReal_le)

/-! ## The sharper version with points in a disk, Eq. (F6) -/

section Disk

variable {ι : Type*} {c : ℂ} {R : ℝ}

/-- The function `∑ ν_i/(z - y_i)` of Eq. (F6). -/
noncomputable def cauchyKer (s : Finset ι) (y ν : ι → ℂ) (z : ℂ) : ℂ := ∑ i ∈ s, ν i / (z - y i)

/-- The integral over the circle of radius `r` in Eq. (F6): `∮ |∑ ν_i/(z - y_i)| |dz|`. -/
noncomputable def diskIntegral (s : Finset ι) (y ν : ι → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ‖cauchyKer s y ν (circleMap c r θ)‖ * r

lemma continuousOn_cauchyKer {s : Finset ι} {y : ι → ℂ} (ν : ι → ℂ) {V : Set ℂ} (hV : ∀ z ∈ V, ∀ i ∈ s, z ≠ y i) :
    ContinuousOn (cauchyKer s y ν) V := by
  intro z hz
  have h1 : ∀ i ∈ s, Tendsto (fun z : ℂ => ν i / (z - y i)) (𝓝 z) (𝓝 (ν i / (z - y i))) := by
    intro i hi
    have h2 : z - y i ≠ 0 := sub_ne_zero.2 (hV z hz i hi)
    have h3 : Tendsto (fun z : ℂ => z - y i) (𝓝 z) (𝓝 (z - y i)) := tendsto_id.sub_const (y i)
    simp only [div_eq_mul_inv]
    exact (h3.inv₀ h2).const_mul (ν i)
  have h4 : ContinuousAt (cauchyKer s y ν) z := tendsto_finsetSum s h1
  exact h4.continuousWithinAt

lemma sphere_ne {s : Finset ι} {y : ι → ℂ} {r : ℝ} (hy : ∀ i ∈ s, dist (y i) c < r) :
    ∀ z ∈ sphere c r, ∀ i ∈ s, z ≠ y i := by
  rintro z hz i hi rfl
  exact (hy i hi).ne hz

/-- Cauchy's formula for the sum over the points. -/
lemma sum_eq_circleIntegral (s : Finset ι) {y : ι → ℂ} (ν : ι → ℂ) {r : ℝ} (hr0 : 0 < r) (hy : ∀ i ∈ s, dist (y i) c < r)
    {F : ℂ → ℂ} (hF : ∀ z ∈ closedBall c r, DifferentiableAt ℂ F z) :
    ∑ i ∈ s, ν i * F (y i) = (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, r), cauchyKer s y ν z * F z := by
  have hcF : ContinuousOn F (closedBall c r) := fun z hz => (hF z hz).continuousAt.continuousWithinAt
  have hcirc : ∀ i ∈ s, CircleIntegrable (fun z => ν i * ((z - y i)⁻¹ • F z)) c r := by
    intro i hi
    refine ContinuousOn.circleIntegrable hr0.le (continuousOn_const.mul ?_)
    exact ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.2 (sphere_ne hy z hz i hi)).smul
      (hcF.mono sphere_subset_closedBall)
  have hC : ∀ i ∈ s, ν i * F (y i) = (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, r), ν i * ((z - y i)⁻¹ • F z) := by
    intro i hi
    have h1 := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty (show y i ∈ ball c r from hy i hi) hcF (fun z hz => hF z (ball_subset_closedBall hz.1))
    rw [circleIntegral.integral_const_mul, ← h1, smul_eq_mul]
    ring
  have h7 : (∮ z in C(c, r), ∑ i ∈ s, ν i * ((z - y i)⁻¹ • F z)) = ∑ i ∈ s, ∮ z in C(c, r), ν i * ((z - y i)⁻¹ • F z) :=
    circleIntegral.integral_fun_sum (f := fun i z => ν i * ((z - y i)⁻¹ • F z)) hcirc
  rw [Finset.sum_congr rfl hC, ← Finset.mul_sum, ← h7]
  congr 1
  refine circleIntegral.integral_congr hr0.le fun z _ => ?_
  show ∑ i ∈ s, ν i * ((z - y i)⁻¹ • F z) = cauchyKer s y ν z * F z
  rw [cauchyKer, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, div_eq_mul_inv, mul_assoc]

/-- Cauchy's formula on a circle inside the disk. -/
lemma cauchy_bound (s : Finset ι) {y : ι → ℂ} (ν : ι → ℂ) {r : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (hy : ∀ i ∈ s, dist (y i) c < r) {F : ℂ → ℂ} {B : ℝ} (hF : DifferentiableOn ℂ F (ball c R))
    (hB : ∀ z ∈ ball c R, ‖F z‖ ≤ B) : ‖∑ i ∈ s, ν i * F (y i)‖ ≤ B / (2 * π) * diskIntegral s y ν c r := by
  have hsub : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
  rw [sum_eq_circleIntegral s ν hr0 hy fun z hz => hF.differentiableAt (isOpen_ball.mem_nhds (hsub hz))]
  have h2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    simp
  have hk : Continuous fun θ : ℝ => cauchyKer s y ν (circleMap c r θ) :=
    (continuousOn_cauchyKer ν (sphere_ne hy)).comp_continuous (continuous_circleMap c r) fun θ => circleMap_mem_sphere c hr0.le θ
  have hcont : Continuous fun θ : ℝ => B * (‖cauchyKer s y ν (circleMap c r θ)‖ * r) :=
    continuous_const.mul (hk.norm.mul continuous_const)
  have h3 : ‖∮ z in C(c, r), cauchyKer s y ν z * F z‖ ≤ B * diskIntegral s y ν c r := by
    rw [circleIntegral, diskIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le (Eventually.of_forall fun θ _ => ?_)
      (hcont.intervalIntegrable _ _)
    have h4 : ‖deriv (circleMap c r) θ‖ = r := by
      rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hr0]
    have h5 := hB (circleMap c r θ) (hsub (sphere_subset_closedBall (circleMap_mem_sphere c hr0.le θ)))
    rw [norm_smul, h4, norm_mul]
    calc r * (‖cauchyKer s y ν (circleMap c r θ)‖ * ‖F (circleMap c r θ)‖) ≤ r * (‖cauchyKer s y ν (circleMap c r θ)‖ * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (norm_nonneg _)) hr0.le
      _ = _ := by ring
  rw [norm_mul, h2]
  calc (2 * π)⁻¹ * ‖∮ z in C(c, r), cauchyKer s y ν z * F z‖ ≤ (2 * π)⁻¹ * (B * diskIntegral s y ν c r) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- The integral is continuous in the radius outside the points. -/
lemma continuousAt_diskIntegral (s : Finset ι) {y : ι → ℂ} (ν : ι → ℂ) {r₀ : ℝ} (h0 : 0 ≤ r₀) (hy : ∀ i ∈ s, dist (y i) c ≤ r₀)
    (hR : r₀ < R) : ContinuousAt (diskIntegral s y ν c) R := by
  have hr : Continuous fun p : Ioi r₀ × ℝ => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hcm : Continuous fun p : Ioi r₀ × ℝ => circleMap c (p.1 : ℝ) p.2 := by
    unfold circleMap
    exact continuous_const.add ((Complex.continuous_ofReal.comp hr).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
  have hk : Continuous fun p : Ioi r₀ × ℝ => cauchyKer s y ν (circleMap c (p.1 : ℝ) p.2) :=
    (continuousOn_cauchyKer (V := {z | r₀ < dist z c}) ν (fun z hz i hi h => by
      rw [h] at hz
      exact absurd (hy i hi) (not_le.2 hz))).comp_continuous hcm fun p => by
        show r₀ < dist (circleMap c (p.1 : ℝ) p.2) c
        rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (h0.trans_lt p.1.2)]
        exact p.1.2
  have hcont : Continuous (Function.uncurry fun (r : Ioi r₀) (θ : ℝ) => ‖cauchyKer s y ν (circleMap c (r : ℝ) θ)‖ * (r : ℝ)) :=
    hk.norm.mul hr
  have h1 : ContinuousOn (diskIntegral s y ν c) (Ioi r₀) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcont 0 (2 * π)
  exact h1.continuousAt (Ioi_mem_nhds hR)

/-- **Eq. (F6).** Let the points `y_i` lie in the open disk with center `c` and radius `R`, and let `|Π(y_i) - p(Y_c e^(-y_i))| ≤ η`. If `Π` is
analytic in the open disk and `|Π| ≤ Π_max` there, then for all complex numbers `ν_i`
`|∑ ν_i p(Y_c e^(-y_i))| ≤ η ∑ |ν_i| + (Π_max/(2π)) ∮ |∑ ν_i/(y - y_i)| |dy|`, with the integral over the boundary of the disk. Nothing is assumed about
`Π` on the boundary. -/
theorem linear_program_bound (s : Finset ι) {y : ι → ℂ} (hy : ∀ i ∈ s, y i ∈ ball c R) {p Pi : ℂ → ℂ} {Yc : ℂ} {η Pimax : ℝ}
    (hPi : AnalyticOnNhd ℂ Pi (ball c R)) (hmax : ∀ z ∈ ball c R, ‖Pi z‖ ≤ Pimax)
    (hη : ∀ i ∈ s, ‖Pi (y i) - p (Yc * Complex.exp (-y i))‖ ≤ η) (ν : ι → ℂ) :
    ‖∑ i ∈ s, ν i * p (Yc * Complex.exp (-y i))‖ ≤ η * ∑ i ∈ s, ‖ν i‖ +
      Pimax / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, ‖∑ i ∈ s, ν i / (circleMap c R θ - y i)‖ * R := by
  rcases s.eq_empty_or_nonempty with h0 | h0
  · subst h0; simp
  obtain ⟨i₀, hi₀, hmaxdist⟩ := s.exists_max_image (fun i => dist (y i) c) h0
  have hr₀R : dist (y i₀) c < R := hy i₀ hi₀
  -- the part with `Π`
  have h1 : ‖∑ i ∈ s, ν i * Pi (y i)‖ ≤ Pimax / (2 * π) * diskIntegral s y ν c R := by
    have hlim : Tendsto (fun r => Pimax / (2 * π) * diskIntegral s y ν c r) (𝓝[<] R)
        (𝓝 (Pimax / (2 * π) * diskIntegral s y ν c R)) :=
      ((continuousAt_diskIntegral s ν dist_nonneg hmaxdist hr₀R).tendsto.mono_left nhdsWithin_le_nhds).const_mul _
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hr₀R] with r hr
    exact cauchy_bound s ν (dist_nonneg.trans_lt hr.1) hr.2 (fun i hi => (hmaxdist i hi).trans_lt hr.1) hPi.differentiableOn hmax
  -- the part with the deviations
  have h2 : ‖∑ i ∈ s, ν i * (p (Yc * Complex.exp (-y i)) - Pi (y i))‖ ≤ η * ∑ i ∈ s, ‖ν i‖ := by
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i hi => ?_
    rw [norm_mul, norm_sub_rev, mul_comm]
    exact mul_le_mul_of_nonneg_right (hη i hi) (norm_nonneg _)
  have h3 : ∑ i ∈ s, ν i * p (Yc * Complex.exp (-y i)) =
      ∑ i ∈ s, ν i * (p (Yc * Complex.exp (-y i)) - Pi (y i)) + ∑ i ∈ s, ν i * Pi (y i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3]
  exact (norm_add_le _ _).trans (add_le_add h2 h1)

/-- If some numbers `ν_i` violate Eq. (F6), then `Π` has a singular point in the disk or exceeds `Π_max` there. -/
theorem singular_point_in_disk (s : Finset ι) {y : ι → ℂ} (hy : ∀ i ∈ s, y i ∈ ball c R) {p Pi : ℂ → ℂ} {Yc : ℂ} {η Pimax : ℝ}
    (hη : ∀ i ∈ s, ‖Pi (y i) - p (Yc * Complex.exp (-y i))‖ ≤ η) (ν : ι → ℂ)
    (h : η * ∑ i ∈ s, ‖ν i‖ + Pimax / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, ‖∑ i ∈ s, ν i / (circleMap c R θ - y i)‖ * R <
      ‖∑ i ∈ s, ν i * p (Yc * Complex.exp (-y i))‖) :
    (∃ z ∈ ball c R, ¬ AnalyticAt ℂ Pi z) ∨ ∃ z ∈ ball c R, Pimax < ‖Pi z‖ := by
  by_contra hcon
  push Not at hcon
  exact absurd (linear_program_bound s hy hcon.1 hcon.2 hη ν) (not_le.2 h)

end Disk

/-! ## The premises of Theorem 4 can be satisfied together -/

/-- Example: `p(Y) = -ln Y`, `Y_c = 1`, so that `p(Y_c e^(-y)) = y` on the segment from `0` to `1`; `Π = y`, `η = 0`, `Π_max = 1`, `ϱ = 6`, `n = 0`. The best
constant deviates by at least `1/2`, which is more than `2/5`. The conclusion is true: `Π = y` exceeds the bound `1` in the ellipse. -/
theorem premises_satisfiable : ∃ (p Pi : ℂ → ℂ) (Yc : ℂ) (η Pimax ϱ : ℝ) (n : ℕ), 1 < ϱ ∧
    (∀ y ∈ segment ℝ (0 : ℂ) 1, ‖Pi y - p (Yc * Complex.exp (-y))‖ ≤ η) ∧
    ENNReal.ofReal (η + 2 * Pimax * ϱ ^ (-(n : ℤ)) / (ϱ - 1)) < bestDeviation (fun y => p (Yc * Complex.exp (-y))) 0 1 n := by
  have hp : ∀ y ∈ segment ℝ (0 : ℂ) 1, -Complex.log (1 * Complex.exp (-y)) = y := by
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    have h1 : s • (0 : ℂ) + t • (1 : ℂ) = (t : ℂ) := by simp
    rw [h1, one_mul, Complex.log_exp] <;> simp [Real.pi_pos, Real.pi_pos.le]
  have h0 : (0 : ℂ) ∈ segment ℝ (0 : ℂ) 1 := left_mem_segment ℝ _ _
  have h1 : (1 : ℂ) ∈ segment ℝ (0 : ℂ) 1 := right_mem_segment ℝ _ _
  refine ⟨fun Y => -Complex.log Y, fun y => y, 1, 0, 1, 6, 0, by norm_num, fun y hy => ?_, ?_⟩
  · show ‖y - -Complex.log (1 * Complex.exp (-y))‖ ≤ 0
    rw [hp y hy]; simp
  · refine lt_of_lt_of_le (b := ENNReal.ofReal (1 / 2)) ?_ (le_iInf fun P => ?_)
    · rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num
    · obtain ⟨c, hc⟩ : ∃ c : ℂ, P.1 = Polynomial.C c := ⟨_, Polynomial.eq_C_of_natDegree_le_zero P.2⟩
      have d0 := le_iSup (fun y : segment ℝ (0 : ℂ) 1 => ‖-Complex.log (1 * Complex.exp (-(y : ℂ))) - P.1.eval (y : ℂ)‖ₑ) ⟨0, h0⟩
      have d1 := le_iSup (fun y : segment ℝ (0 : ℂ) 1 => ‖-Complex.log (1 * Complex.exp (-(y : ℂ))) - P.1.eval (y : ℂ)‖ₑ) ⟨1, h1⟩
      simp only [hp 0 h0, hp 1 h1, hc, Polynomial.eval_C] at d0 d1
      have h2 : (1 : ℝ) ≤ ‖(0 : ℂ) - c‖ + ‖(1 : ℂ) - c‖ := by
        have := norm_sub_le ((1 : ℂ) - c) (0 - c)
        rw [show (1 : ℂ) - c - (0 - c) = 1 by ring, norm_one] at this
        linarith
      rcases le_or_gt (1 / 2) ‖(0 : ℂ) - c‖ with h3 | h3
      · refine le_trans ?_ (by simpa only [hc, Polynomial.eval_C] using d0)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal h3
      · refine le_trans ?_ (by simpa only [hc, Polynomial.eval_C] using d1)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end SingularPoint
