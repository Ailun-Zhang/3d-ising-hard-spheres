import CriticalDroplets.BetheLattice
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Compactness.Compact

/-!
# The Ising model on the Bethe lattice, second part: Stieltjes functions, derivatives of the magnetization

Formal proofs of Lemma 3, Proposition 6, Corollary 7 and Corollary 8 of the paper on the Bethe lattice (see README.md), for every real
`q > 2`. Equation, lemma and theorem numbers are those of the paper. The definitions of `BetheLattice.lean` are used unchanged; that
file contains Theorem 1 and Lemmas 2 and 4.

* `lemma_3`: the integral representation for every rational function `g` with real coefficients and without poles in the closure of the
  domain `D` (`Dom`, Eq. (3.15)); `arc_integral`: the same for every `g` that is analytic there and real on the real axis;
  `no_poles_in_closure`: the functions `ξ`, `R(ξ)` and `ξ/(1 + u ξ)`, for which the paper uses the lemma, satisfy the condition.
* `proposition_6`: (a) `ξ(t)/t` is a Stieltjes function, the coefficients of `ξ(t)` and all their Hankel determinants are positive;
  (b) the numbers `L_1, 2 L_2, 3 L_3, …` are not the moments of a non-negative measure on the real line, and `ρ(t)/t` is not a
  Stieltjes function. This contradicts a statement of 1976 (Section 4.1 of the paper).
* `first_coefficients`, `hankel_two`, `hankel_two_neg`: Eqs. (4.5) and (4.6) for every `q`.
* `IsStieltjes` is Eq. (4.3); `isStieltjes_iff_moments` and `isStieltjes_iff_integral` show that other common definitions are
  equivalent, and `density_no_integral_formula` is part (b) for the weakest of them.
* `phi_isStieltjes`: the function of Eq. (4.12) is a Stieltjes function.
* `corollary_7`: four equivalent statements, among them `u ≤ u_c` and `∂^3 m/∂h^3 ≥ 0` for all `h > 0`; `derivatives_series` is
  Eq. (5.1); `third_derivative_neg_somewhere`: the general fact behind the step from (d) to (a).
* `corollary_8`: `u_n > u_c` for all `n`, and `inf u_n = u_c`.
* The cavity variable: `IsCavity` (complex `t` near `0`; `exists_isCavity`, `IsCavity.unique`) and `IsBranch` (real `0 ≤ t < 1`;
  `exists_isBranch`, `IsBranch.unique`, `isBranch_of_recursion`).

Technical form of some steps:

* Lemma 3: no curve integral over the contour. After subtraction of the Laurent polynomial at `ξ = 0` the integrand has a primitive on a
  star-shaped domain, given by the integral along the ray from `0`; its imaginary part is followed along the arc (`half_residue`).
* Corollary 7: the series is valid up to `t = 1` by the bound `n |L_n| ≤ C t_sp^(-n)` and the identity theorem (`density_hasSum`).
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real ComplexConjugate Polynomial

namespace Bethe

variable {q u : ℝ}

/-! ## The third coefficient and Eqs. (4.5), (4.6) -/

/-- The logarithmic derivative of the function `gen q u 3` of Eq. (2.8). -/
noncomputable def lgen (q u x : ℝ) : ℝ :=
  (2 + 2 * u * x) / (1 + 2 * x + u * x ^ 2) - 2 * ((2 * u + 2 * u * x) / (1 + 2 * u * x + u * x ^ 2)) +
    3 * (q - 1) * (1 / (1 + x) - u / (1 + u * x))

lemma hasDerivAt_quad (a b x : ℝ) : HasDerivAt (fun x : ℝ => 1 + a * x + b * x ^ 2) (a + 2 * b * x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + a * x + b * x ^ 2) (a * 1 + b * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (((hasDerivAt_id x).const_mul a).const_add 1).add ((hasDerivAt_pow 2 x).const_mul b)
  refine h1.congr_deriv ?_
  norm_num
  ring

lemma hasDerivAt_gen3 {x : ℝ} (h1 : 1 + 2 * x + u * x ^ 2 ≠ 0) (h2 : 1 + 2 * u * x + u * x ^ 2 ≠ 0)
    (h3 : 0 < 1 + x) (h4 : 0 < 1 + u * x) :
    HasDerivAt (gen q u 3) (gen q u 3 x * lgen q u x) x := by
  have d1 := hasDerivAt_quad 2 u x
  have d2 := hasDerivAt_quad (2 * u) u x
  have d3 : HasDerivAt (fun x : ℝ => (1 + x) / (1 + u * x))
      ((1 * (1 + u * x) - (1 + x) * (u * 1)) / (1 + u * x) ^ 2) x :=
    ((hasDerivAt_id x).const_add 1).div (((hasDerivAt_id x).const_mul u).const_add 1) h4.ne'
  have hy : 0 < (1 + x) / (1 + u * x) := div_pos h3 h4
  have d4 := (d1.div (d2.pow 2) (pow_ne_zero 2 h2)).mul
    (d3.rpow_const (p := ((3 : ℕ) : ℝ) * (q - 1)) (Or.inl hy.ne'))
  refine d4.congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne']
  simp only [gen, lgen, Pi.div_apply, Pi.pow_apply]
  generalize ((1 + x) / (1 + u * x)) ^ (((3 : ℕ) : ℝ) * (q - 1)) = E
  have n3 := h3.ne'
  have n4 := h4.ne'
  have n5 : 1 + x * u ≠ 0 := by rwa [mul_comm]
  push_cast
  field_simp

/-- `S_2(q,u)`, the third polynomial of Eq. (2.8), for every `q`. -/
theorem S_three : S q u 3 =
    ((2 - 4 * u + 3 * (q - 1) * (1 - u)) ^ 2 - 4 - 2 * u + 8 * u ^ 2 - 3 * (q - 1) * (1 - u ^ 2)) / 6 := by
  have hc1 : ContinuousAt (fun x : ℝ => 1 + 2 * x + u * x ^ 2) 0 := by fun_prop
  have hc2 : ContinuousAt (fun x : ℝ => 1 + 2 * u * x + u * x ^ 2) 0 := by fun_prop
  have hc3 : ContinuousAt (fun x : ℝ => 1 + x) 0 := by fun_prop
  have hc4 : ContinuousAt (fun x : ℝ => 1 + u * x) 0 := by fun_prop
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt (gen q u 3) (gen q u 3 x * lgen q u x) x := by
    filter_upwards [hc1.eventually_ne (show (1 : ℝ) + 2 * 0 + u * 0 ^ 2 ≠ 0 by norm_num),
      hc2.eventually_ne (show (1 : ℝ) + 2 * u * 0 + u * 0 ^ 2 ≠ 0 by norm_num), hc3.eventually_const_lt (by norm_num : (0 : ℝ) < 1 + 0),
      hc4.eventually_const_lt (by norm_num : (0 : ℝ) < 1 + u * 0)] with x a1 a2 a3 a4
    exact hasDerivAt_gen3 a1 a2 a3 a4
  have hg0 : gen q u 3 0 = 1 := by simp [gen]
  have hl0 : lgen q u 0 = 2 - 4 * u + 3 * (q - 1) * (1 - u) := by
    simp [lgen]; ring
  have dl : HasDerivAt (lgen q u) (-4 - 2 * u + 8 * u ^ 2 - 3 * (q - 1) * (1 - u ^ 2)) 0 := by
    have e1 : HasDerivAt (fun x : ℝ => 2 + 2 * u * x) (2 * u * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * u)).const_add 2
    have e2 : HasDerivAt (fun x : ℝ => 2 * u + 2 * u * x) (2 * u * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * u)).const_add (2 * u)
    have e3 : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have e4 : HasDerivAt (fun x : ℝ => 1 + u * x) (u * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul u).const_add 1
    have f1 := e1.div (hasDerivAt_quad 2 u 0) (by norm_num)
    have f2 := (e2.div (hasDerivAt_quad (2 * u) u 0) (by norm_num)).const_mul 2
    have f3 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div e3 (by norm_num)
    have f4 := (hasDerivAt_const (0 : ℝ) u).div e4 (by norm_num)
    refine ((f1.sub f2).add ((f3.sub f4).const_mul (3 * (q - 1)))).congr_deriv ?_
    norm_num
    ring
  have h1 : deriv (gen q u 3) =ᶠ[𝓝 0] fun x => gen q u 3 x * lgen q u x :=
    hev.mono fun x hx => hx.deriv
  have h2 : HasDerivAt (fun x => gen q u 3 x * lgen q u x)
      (gen q u 3 0 * lgen q u 0 * lgen q u 0 + gen q u 3 0 *
        (-4 - 2 * u + 8 * u ^ 2 - 3 * (q - 1) * (1 - u ^ 2))) 0 := hev.self_of_nhds.mul dl
  have h3 : iteratedDeriv 2 (gen q u 3) 0 = (2 - 4 * u + 3 * (q - 1) * (1 - u)) ^ 2 - 4 - 2 * u +
      8 * u ^ 2 - 3 * (q - 1) * (1 - u ^ 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq, h2.deriv, hg0, hl0]
    ring
  unfold S
  rw [show 3 - 1 = 2 from rfl, h3]
  norm_num [Nat.factorial]
  ring

lemma kappa_sq (hu0 : 0 < u) : kappa q u ^ 2 = u ^ (q - 2) := by
  unfold kappa
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
  congr 1
  push_cast
  ring

/-- `S_1(q,u) = q - (q+1) u`, the second polynomial of Eq. (2.8), for every `q`. -/
theorem S_two (hu0 : 0 < u) : S q u 2 = q - (q + 1) * u := by
  have h1 := L_two (q := q) hu0
  have h2 : u ^ (q - 1) = kappa q u ^ 2 * u := by
    rw [kappa_sq hu0, ← Real.rpow_add_one hu0.ne']; congr 1; ring
  have h3 : u ^ q = kappa q u ^ 2 * u * u := by
    rw [← h2, ← Real.rpow_add_one hu0.ne']; congr 1; ring
  rw [L, h2, h3] at h1
  have h4 : kappa q u ^ 2 * u ≠ 0 := (mul_pos (pow_pos (kappa_pos hu0) 2) hu0).ne'
  refine mul_left_cancel₀ h4 ?_
  push_cast at h1
  linarith

lemma S_one : S q u 1 = 1 := by simp [S, gen]

/-- `S_2(q,u) = (1/2) [3 q (q-1) - 6 q^2 u + (3 q^2 + 3 q + 2) u^2]` for every `q`, the bracket of Eq. (4.5). -/
theorem S_three_eq : S q u 3 = 1 / 2 * (3 * q * (q - 1) - 6 * q ^ 2 * u + (3 * q ^ 2 + 3 * q + 2) * u ^ 2) := by
  rw [S_three]
  ring

/-- **Eq. (4.5)**: the first three coefficients for every `q`:
`L_1 = u^(q/2)`, `2 L_2 = u^(q-1) [q - (q+1) u]`,
`3 L_3 = (1/2) u^(3q/2-2) [3 q (q-1) - 6 q^2 u + (3 q^2 + 3 q + 2) u^2]`. -/
theorem first_coefficients (hu0 : 0 < u) : L q u 1 = u ^ (q / 2) ∧
    2 * L q u 2 = u ^ (q - 1) * (q - (q + 1) * u) ∧
    3 * L q u 3 = 1 / 2 * u ^ (3 * q / 2 - 2) *
      (3 * q * (q - 1) - 6 * q ^ 2 * u + (3 * q ^ 2 + 3 * q + 2) * u ^ 2) := by
  refine ⟨L_one hu0, ?_, ?_⟩
  · have h1 : u ^ (q - 1) = kappa q u ^ 2 * u := by
      rw [kappa_sq hu0, ← Real.rpow_add_one hu0.ne']; congr 1; ring
    rw [L, S_two hu0, h1]
    push_cast
    ring
  · have h1 : u ^ (3 * q / 2 - 2) = kappa q u ^ 3 * u := by
      unfold kappa
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_add_one hu0.ne']
      congr 1
      push_cast
      ring
    rw [L, S_three_eq, h1]
    push_cast
    ring

/-- **Eq. (4.6)**: the determinant of second order for every `q`,
`(q/2) u^(2q-2) (1-u) [q - 3 - (q-1) u]`. -/
theorem hankel_two (hu0 : 0 < u) :
    Matrix.det !![L q u 1, 2 * L q u 2; 2 * L q u 2, 3 * L q u 3] =
      q / 2 * u ^ (2 * q - 2) * (1 - u) * (q - 3 - (q - 1) * u) := by
  have h2 : u ^ (2 * q - 2) = kappa q u ^ 4 * u ^ 2 := by
    rw [show kappa q u ^ 4 = kappa q u ^ 2 * kappa q u ^ 2 by ring, kappa_sq hu0,
      ← Real.rpow_add hu0, ← Real.rpow_natCast, ← Real.rpow_add hu0]
    congr 1
    push_cast
    ring
  rw [Matrix.det_fin_two_of, h2]
  simp only [L, S_one, S_two hu0, S_three_eq]
  push_cast
  ring

/-- For `2 < q ≤ 3` the determinant (4.6) is negative at every temperature, `0 < u < 1`. -/
theorem hankel_two_neg (hq : 2 < q) (hq3 : q ≤ 3) (hu0 : 0 < u) (hu1 : u < 1) :
    Matrix.det !![L q u 1, 2 * L q u 2; 2 * L q u 2, 3 * L q u 3] < 0 := by
  rw [hankel_two hu0]
  have h1 := Real.rpow_pos_of_pos hu0 (2 * q - 2)
  have h2 : 0 < 1 - u := by linarith
  have h3 : q - 3 - (q - 1) * u < 0 := by
    have : 0 < (q - 1) * u := mul_pos (by linarith) hu0
    linarith
  exact mul_neg_of_pos_of_neg (by positivity) h3

/-- For `q = 3` the value of the determinant (4.6) is `-3 u^5 (1-u)`. -/
theorem hankel_q3 (hu0 : 0 < u) :
    Matrix.det !![L 3 u 1, 2 * L 3 u 2; 2 * L 3 u 2, 3 * L 3 u 3] = -3 * u ^ 5 * (1 - u) := by
  have h2 : u ^ (2 * (3 : ℝ) - 2) = u ^ 4 := by
    rw [← Real.rpow_natCast]; congr 1; norm_num
  rw [hankel_two hu0, h2]
  ring

/-- For `q = 4` the determinant of second order is positive for `u ≤ u_c` (text after Eq. (4.6)). -/
theorem hankel_q4 (hu0 : 0 < u) (hu : u ≤ uc 4) :
    0 < Matrix.det !![L 4 u 1, 2 * L 4 u 2; 2 * L 4 u 2, 3 * L 4 u 3] := by
  have h3 : uc 4 = 1 / 4 := by unfold uc; norm_num
  rw [h3] at hu
  rw [hankel_two hu0]
  have := Real.rpow_pos_of_pos hu0 (2 * (4 : ℝ) - 2)
  have h5 : 0 < 1 - u := by linarith
  have h6 : 0 < 4 - 3 - (4 - 1) * u := by linarith
  positivity

/-! ## Moment sequences -/

/-- The moment functional of a sequence `m`: `∑ a_k s^k ↦ ∑ a_k m_k`. -/
noncomputable def mfun (m : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := Polynomial.lsum fun k => LinearMap.mulRight ℝ (m k)

lemma mfun_monomial (m : ℕ → ℝ) (k : ℕ) (a : ℝ) : mfun m (Polynomial.monomial k a) = a * m k := by
  simp [mfun, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

/-- The functional on a square is the Hankel form. -/
lemma mfun_mul_self (m : ℕ → ℝ) (p : ℝ[X]) : mfun m (p * p) =
    ∑ i ∈ Finset.range (p.natDegree + 1), ∑ j ∈ Finset.range (p.natDegree + 1),
      p.coeff i * p.coeff j * m (i + j) := by
  have h1 : p * p = ∑ i ∈ Finset.range (p.natDegree + 1), ∑ j ∈ Finset.range (p.natDegree + 1),
      Polynomial.monomial (i + j) (p.coeff i * p.coeff j) := by
    conv_lhs => rw [p.as_sum_range]
    rw [Finset.sum_mul_sum]
    simp only [Polynomial.monomial_mul_monomial]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => mfun_monomial _ _ _

/-- If `m` is the sequence of the moments of `μ`, then the functional is the integral. -/
lemma mfun_eq_integral {m : ℕ → ℝ} {μ : Measure ℝ} (hi : ∀ k : ℕ, Integrable (fun s : ℝ => s ^ k) μ)
    (hm : ∀ k : ℕ, m k = ∫ s, s ^ k ∂μ) (p : ℝ[X]) :
    Integrable (fun s => p.eval s) μ ∧ mfun m p = ∫ s, p.eval s ∂μ := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add]
    refine ⟨hp.1.add hr.1, ?_⟩
    rw [map_add, hp.2, hr.2, integral_add hp.1 hr.1]
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    refine ⟨(hi k).const_mul a, ?_⟩
    rw [mfun_monomial, integral_const_mul, hm]

/-- The Hankel form of the moments of a non-negative measure on the line is not negative. -/
lemma mfun_mul_self_nonneg {m : ℕ → ℝ} {μ : Measure ℝ} (hi : ∀ k : ℕ, Integrable (fun s : ℝ => s ^ k) μ)
    (hm : ∀ k : ℕ, m k = ∫ s, s ^ k ∂μ) (p : ℝ[X]) : 0 ≤ mfun m (p * p) := by
  rw [(mfun_eq_integral hi hm (p * p)).2]
  refine integral_nonneg fun s => ?_
  rw [Polynomial.eval_mul]
  exact mul_self_nonneg _

/-! ## The coefficients of the density as moments of a signed weight -/

/-- The numbers `F_n = (n+1) L_{n+1}`, the coefficients of `ρ(z)/z`, Eq. (4.2). -/
noncomputable def rhoCoeff (q u : ℝ) (n : ℕ) : ℝ := (n + 1 : ℕ) * L q u (n + 1)

/-- The weight `Im R(ξ(θ)) τ'(θ) / τ(θ)^2` of Eq. (3.30) for `n = 1`. -/
noncomputable def wR (q u θ : ℝ) : ℝ :=
  (Rc u (arc q u θ)).im * (tau q u θ)⁻¹ * (deriv (tau q u) θ / tau q u θ)

lemma deriv_tau_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    0 < deriv (tau q u) θ / tau q u θ := by
  obtain ⟨v, d, -, hd0, -, hell⟩ := arc_deriv hq hu0 hu h0 hπ
  have hτ := tau_pos (q := q) hu0 θ
  have h1 : HasDerivAt (tau q u) (Real.exp (ell q u θ) * d / kappa q u) θ := hell.exp.div_const _
  have h2 : Real.exp (ell q u θ) * d / kappa q u = tau q u θ * d := by rw [tau]; ring
  rw [h1.deriv, h2, mul_div_cancel_left₀ _ hτ.ne']
  exact hd0

lemma wR_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (hθ : θ ∈ Ioo 0 (π - π / q)) :
    0 < wR q u θ := by
  have hπ : θ < π := hθ.2.trans (th0_mem hq).2
  exact mul_pos (mul_pos ((lemma_4 hq hu0 hu).2.1 θ hθ) (inv_pos.2 (tau_pos hu0 θ)))
    (deriv_tau_pos hq hu0 hu hθ.1 hπ)

lemma wR_neg (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (hθ : θ ∈ Ioo (π - π / q) π) :
    wR q u θ < 0 := by
  have h0 : 0 < θ := (th0_mem hq).1.trans hθ.1
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ((lemma_4 hq hu0 hu).2.2.1 θ hθ)
    (inv_pos.2 (tau_pos hu0 θ))) (deriv_tau_pos hq hu0 hu h0 hθ.2)

/-- The moment functional of the numbers `(n+1) L_{n+1}` as an integral over the arc. -/
lemma mfun_rho (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) (p : ℝ[X]) :
    IntervalIntegrable (fun θ => wR q u θ * p.eval (tau q u θ)⁻¹) volume 0 π ∧
      mfun (rhoCoeff q u) p = 1 / π * ∫ θ in (0 : ℝ)..π, wR q u θ * p.eval (tau q u θ)⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add, mul_add]
    refine ⟨hp.1.add hr.1, ?_⟩
    rw [map_add, hp.2, hr.2, intervalIntegral.integral_add hp.1 hr.1]
    ring
  | monomial k a =>
    obtain ⟨h1, h2⟩ := integral_representation hq hu0 hu (k + 1)
    have h3 : (fun θ => wR q u θ * (Polynomial.monomial k a).eval (tau q u θ)⁻¹) =
        fun θ => a * ((Rc u (arc q u θ)).im * (tau q u θ ^ (k + 1))⁻¹ *
          (deriv (tau q u) θ / tau q u θ)) := by
      ext θ
      rw [Polynomial.eval_monomial, wR, inv_pow, pow_succ, mul_inv]
      ring
    rw [h3]
    refine ⟨h1.const_mul a, ?_⟩
    rw [mfun_monomial, intervalIntegral.integral_const_mul, rhoCoeff, h2]
    ring

/-- `t_sp = τ(0) = f(x_-)/κ`, Eq. (3.36). -/
noncomputable def tsp (q u : ℝ) : ℝ := f q u (xm q u) / kappa q u

lemma tsp_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) : 0 < tsp q u := by
  have hx := xm_pos hq hu
  have hk := kappa_pos (q := q) hu0
  unfold tsp f
  positivity

lemma tsp_lt_tau (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    tsp q u < tau q u θ := by
  have hm := tau_strictMonoOn hq hu0 hu
  have h1 : tsp q u ≤ tau q u (θ / 2) := by
    refine le_of_tendsto (tau_tendsto_zero hq hu0 hu) ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < θ / 2 by linarith)] with x hx
    exact (hm ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ hx.2).le
  exact h1.trans_lt (hm ⟨by linarith, by linarith⟩ ⟨h0, hπ⟩ (by linarith))

/-- A weight that is positive before `a` and negative after `a`, multiplied by a high power of an
increasing function with values in `(0, 1)`, has a negative integral. -/
lemma exists_integral_neg {w b : ℝ → ℝ} {a c : ℝ} (ha0 : 0 < a) (hac : a < c)
    (hw : IntervalIntegrable w volume 0 c)
    (hwb : ∀ m : ℕ, IntervalIntegrable (fun θ => w θ * b θ ^ m) volume 0 c)
    (hpos : ∀ θ ∈ Ioo 0 a, 0 ≤ w θ) (hneg : ∀ θ ∈ Ioo a c, w θ < 0)
    (hb0 : ∀ θ ∈ Ioo 0 c, 0 < b θ) (hmono : StrictMonoOn b (Ioo 0 c)) :
    ∀ᶠ m : ℕ in atTop, ∫ θ in (0 : ℝ)..c, w θ * b θ ^ m < 0 := by
  obtain ⟨d, had, hdc⟩ := exists_between hac
  have hc0 : 0 < c := ha0.trans hac
  have ma : a ∈ Ioo 0 c := ⟨ha0, hac⟩
  have md : d ∈ Ioo 0 c := ⟨ha0.trans had, hdc⟩
  have hba := hb0 a ma
  have hbd := hb0 d md
  have hlt : b a < b d := hmono ma md had
  have sub1 : uIcc 0 a ⊆ uIcc 0 c := by
    rw [uIcc_of_le ha0.le, uIcc_of_le hc0.le]; exact Icc_subset_Icc_right hac.le
  have sub2 : uIcc a d ⊆ uIcc 0 c := by
    rw [uIcc_of_le had.le, uIcc_of_le hc0.le]; exact Icc_subset_Icc ha0.le hdc.le
  have sub3 : uIcc d c ⊆ uIcc 0 c := by
    rw [uIcc_of_le hdc.le, uIcc_of_le hc0.le]; exact Icc_subset_Icc_left (ha0.trans had).le
  set I1 := ∫ θ in (0 : ℝ)..a, w θ with hI1
  set I2 := ∫ θ in d..c, w θ with hI2
  have hI2neg : I2 < 0 := by
    have h := intervalIntegral.intervalIntegral_pos_of_pos_on (hw.mono_set sub3).neg
      (fun x hx => neg_pos.2 (hneg x ⟨had.trans hx.1, hx.2⟩)) hdc
    simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h
    linarith
  have hlim : Tendsto (fun m : ℕ => (b a / b d) ^ m * I1 + I2) atTop (𝓝 (0 * I1 + I2)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hba hbd).le
      ((div_lt_one hbd).2 hlt)).mul_const I1).add_const I2
  rw [zero_mul, zero_add] at hlim
  filter_upwards [hlim.eventually_lt_const hI2neg] with m hm
  have i := hwb m
  rw [← intervalIntegral.integral_add_adjacent_intervals (i.mono_set sub1)
    ((i.mono_set sub2).trans (i.mono_set sub3)),
    ← intervalIntegral.integral_add_adjacent_intervals (i.mono_set sub2) (i.mono_set sub3)]
  have e1 : ∫ θ in (0 : ℝ)..a, w θ * b θ ^ m ≤ b a ^ m * I1 := by
    rw [hI1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo ha0.le (i.mono_set sub1)
      ((hw.mono_set sub1).const_mul _) fun x hx => ?_
    have mx : x ∈ Ioo 0 c := ⟨hx.1, hx.2.trans hac⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hb0 x mx).le (hmono mx ma hx.2).le m)
      (hpos x hx)
  have e2 : ∫ θ in a..d, w θ * b θ ^ m ≤ 0 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo had.le (i.mono_set sub2)
      (intervalIntegrable_const (c := (0 : ℝ))) fun x hx =>
        mul_nonpos_of_nonpos_of_nonneg (hneg x ⟨hx.1, hx.2.trans hdc⟩).le
          (pow_nonneg (hb0 x ⟨ha0.trans hx.1, hx.2.trans hdc⟩).le m)
    simpa using h
  have e3 : ∫ θ in d..c, w θ * b θ ^ m ≤ b d ^ m * I2 := by
    rw [hI2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hdc.le (i.mono_set sub3)
      ((hw.mono_set sub3).const_mul _) fun x hx => ?_
    have mx : x ∈ Ioo 0 c := ⟨(ha0.trans had).trans hx.1, hx.2⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonpos_right (pow_le_pow_left₀ hbd.le (hmono md mx hx.1).le m)
      (hneg x ⟨had.trans hx.1, hx.2⟩).le
  have e4 : b d ^ m * ((b a / b d) ^ m * I1 + I2) = b a ^ m * I1 + b d ^ m * I2 := by
    rw [div_pow]
    have : b d ^ m ≠ 0 := (pow_pos hbd m).ne'
    field_simp
  have e5 : b d ^ m * ((b a / b d) ^ m * I1 + I2) < 0 := mul_neg_of_pos_of_neg (pow_pos hbd m) hm
  linarith

/-- For every `q > 2` and `0 < u ≤ u_c` a Hankel form of the numbers `(n+1) L_{n+1}` takes a negative
value, at the coefficients of `(1 - t_sp s)^m` with large `m`. -/
theorem exists_hankel_form_neg (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    ∃ p : ℝ[X], mfun (rhoCoeff q u) (p * p) < 0 := by
  obtain ⟨hθ0, hθπ⟩ := th0_mem hq
  have hT := tsp_pos hq hu0 hu
  have hrep := mfun_rho hq hu0 hu
  have hev : ∀ (m : ℕ) (θ : ℝ), ((1 - Polynomial.C (tsp q u) * Polynomial.X) ^ m : ℝ[X]).eval (tau q u θ)⁻¹ =
      (1 - tsp q u / tau q u θ) ^ m := by
    intro m θ
    simp [div_eq_mul_inv]
  have h := exists_integral_neg (w := wR q u) (b := fun θ => 1 - tsp q u / tau q u θ) hθ0 hθπ
    (by simpa using (hrep 1).1)
    (fun m => by
      have := (hrep ((1 - Polynomial.C (tsp q u) * Polynomial.X) ^ m)).1
      simpa only [hev] using this)
    (fun θ hθ => (wR_pos hq hu0 hu hθ).le) (fun θ hθ => wR_neg hq hu0 hu hθ)
    (fun θ hθ => by
      rw [sub_pos, div_lt_one (tau_pos hu0 θ)]
      exact tsp_lt_tau hq hu0 hu hθ.1 hθ.2)
    (fun x hx y hy hxy => by
      have h1 := tau_strictMonoOn hq hu0 hu hx hy hxy
      have h2 := div_lt_div_of_pos_left hT (tau_pos hu0 x) h1
      show 1 - tsp q u / tau q u x < 1 - tsp q u / tau q u y
      linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨(1 - Polynomial.C (tsp q u) * Polynomial.X) ^ N, ?_⟩
  rw [← pow_add, (hrep _).2]
  simp only [hev]
  exact mul_neg_of_pos_of_neg (by positivity) (hN (N + N) (by omega))

/-- **No non-negative measure on the whole line has the moments `(n+1) L_{n+1}(u)`**, for every real `q > 2` and
`0 < u ≤ u_c`. (A Stieltjes function requires a measure on `[0, ∞)`.) -/
theorem not_moment_sequence (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    ¬ ∃ μ : Measure ℝ, ∀ n : ℕ, Integrable (fun s : ℝ => s ^ n) μ ∧
      (n + 1 : ℕ) * L q u (n + 1) = ∫ s, s ^ n ∂μ := by
  rintro ⟨μ, hμ⟩
  obtain ⟨p, hp⟩ := exists_hankel_form_neg hq hu0 hu
  exact absurd (mfun_mul_self_nonneg (m := rhoCoeff q u) (fun k => (hμ k).1) (fun k => (hμ k).2) p) (not_le.2 hp)

/-! ## The cavity variable as a function of `t` -/

/-- `ξ(t)` is the cavity variable: near `t = 0` it solves `f(ξ) = κ t`, Eq. (2.4), and it is continuous at `0` with
`ξ(0) = 0`. Here `t` is complex, and the power in `f` has its principal value. -/
structure IsCavity (q u : ℝ) (ξ : ℂ → ℂ) : Prop where
  zero : ξ 0 = 0
  cont : ContinuousAt ξ 0
  eq : ∀ᶠ t in 𝓝 (0 : ℂ), fC q u (ξ t) = kappa q u * t

/-- `fC = κ hc` wherever the argument of `(1 + ξ)/(1 + u ξ)` is less than `π`. -/
lemma fC_eq_hc (hu0 : 0 < u) {z : ℂ} (h1 : 1 + z ∈ slitPlane) (h2 : 1 + u * z ∈ slitPlane)
    (h3 : |(lam u z).im| < π) : fC q u z = kappa q u * hc q u z := by
  have hk : (kappa q u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (kappa_pos hu0).ne'
  have n1 := slitPlane_ne_zero h1
  have n2 := slitPlane_ne_zero h2
  have e1 : (1 + u * z) / (1 + z) = Complex.exp (-lam u z) := by
    rw [lam, neg_sub, Complex.exp_sub, Complex.exp_log n1, Complex.exp_log n2]
  obtain ⟨h4, h5⟩ := abs_lt.1 h3
  have e2 : Complex.log ((1 + u * z) / (1 + z)) = -lam u z := by
    rw [e1, Complex.log_exp] <;> rw [neg_im] <;> linarith
  rw [fC, Complex.cpow_def_of_ne_zero (div_ne_zero n2 n1), e2, hc, ec,
    show -lam u z * ((q : ℂ) - 1) = -((q - 1) * lam u z) by ring]
  field_simp

lemma fC_eq_hc_near (hu0 : 0 < u) (hu1 : u < 1) :
    ∀ᶠ z in 𝓝 (0 : ℂ), fC q u z = kappa q u * hc q u z := by
  have h0 := zero_mem_dom hu1
  have h1 : ContinuousAt (fun z => |(lam u z).im|) 0 :=
    (Complex.continuous_im.continuousAt.comp
      (hasDerivAt_lam h0.2 (one_add_u_mem hu0 hu1 h0.1.le)).continuousAt).abs
  have h2 : |(lam u 0).im| < π := by simp [lam, Real.pi_pos]
  filter_upwards [isOpen_dom.mem_nhds h0, h1.eventually_lt_const h2] with z hz hz2
  exact fC_eq_hc hu0 hz.2 (one_add_u_mem hu0 hu1 hz.1.le) hz2

/-- The solution with `ξ(0) = 0` is unique near `t = 0`: it is the inverse of `f/κ`. -/
lemma IsCavity.eventuallyEq_inverse (hu0 : 0 < u) (hu1 : u < 1) {ξ X : ℂ → ℂ} (hξ : IsCavity q u ξ)
    (hX : ∀ᶠ z in 𝓝 (0 : ℂ), X (hc q u z) = z) : ξ =ᶠ[𝓝 0] X := by
  have hk : (kappa q u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (kappa_pos hu0).ne'
  have ht : Tendsto ξ (𝓝 0) (𝓝 0) := by
    have := hξ.cont.tendsto
    rwa [hξ.zero] at this
  filter_upwards [ht.eventually hX, ht.eventually (fC_eq_hc_near (q := q) hu0 hu1), hξ.eq] with t h1 h2 h3
  rw [h2] at h3
  rw [mul_left_cancel₀ hk h3] at h1
  exact h1.symm

/-- Two solutions agree near `t = 0`. -/
theorem IsCavity.unique (hu0 : 0 < u) (hu1 : u < 1) {ξ₁ ξ₂ : ℂ → ℂ} (h1 : IsCavity q u ξ₁)
    (h2 : IsCavity q u ξ₂) : ξ₁ =ᶠ[𝓝 0] ξ₂ := by
  obtain ⟨X, -, -, hX⟩ := exists_inverse (q := q) hu0 hu1
  exact (h1.eventuallyEq_inverse hu0 hu1 hX).trans (h2.eventuallyEq_inverse hu0 hu1 hX).symm

/-- The solution is analytic at `t = 0`. -/
theorem IsCavity.analyticAt (hu0 : 0 < u) (hu1 : u < 1) {ξ : ℂ → ℂ} (hξ : IsCavity q u ξ) :
    AnalyticAt ℂ ξ 0 := by
  obtain ⟨X, hXa, -, hX⟩ := exists_inverse (q := q) hu0 hu1
  exact hXa.congr (hξ.eventuallyEq_inverse hu0 hu1 hX).symm

/-- The solution exists. -/
theorem exists_isCavity (hu0 : 0 < u) (hu1 : u < 1) : ∃ ξ : ℂ → ℂ, IsCavity q u ξ := by
  obtain ⟨X, hXa, hX0, hX⟩ := exists_inverse (q := q) hu0 hu1
  refine ⟨X, hX0, hXa.continuousAt, ?_⟩
  have hf : AnalyticAt ℂ (hc q u) 0 := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_dom.mem_nhds (zero_mem_dom hu1)] with z hz
    exact (hasDerivAt_hc hu0 hu1 hz).differentiableAt
  have hf' : deriv (hc q u) 0 ≠ 0 := by
    rw [(hasDerivAt_hc hu0 hu1 (zero_mem_dom hu1)).deriv]
    refine mul_ne_zero (ec_ne hu0 0) ?_
    simp [gd]
  have hmap := hf.hasStrictDerivAt.map_nhds_eq hf'
  rw [hc_zero] at hmap
  rw [← hmap, eventually_map]
  filter_upwards [hX, fC_eq_hc_near (q := q) hu0 hu1] with z h1 h2
  rw [h1, h2]

/-! ## Coefficients and Stieltjes functions -/

/-- The coefficient `[t^n] F(t)` of the Taylor series of `F` at `t = 0`. -/
noncomputable def tcoeff (F : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n F 0 / n.factorial

lemma tcoeff_congr {F G : ℂ → ℂ} (h : F =ᶠ[𝓝 0] G) (n : ℕ) : tcoeff F n = tcoeff G n := by
  rw [tcoeff, tcoeff, h.iteratedDeriv_eq]

/-- An analytic function is the sum of its Taylor series near `0`. -/
lemma hasSum_tcoeff {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => tcoeff F n * z ^ n) (F z) := by
  have h := hF.hasFPowerSeriesAt
  rw [hasFPowerSeriesAt_iff] at h
  filter_upwards [h] with z hz
  simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add, mul_comm, tcoeff] using hz

/-- The coefficients are determined by the sum of the series. -/
lemma tcoeff_of_hasSum {F : ℂ → ℂ} {c : ℕ → ℂ} (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => c n * z ^ n) (F z))
    (n : ℕ) : tcoeff F n = c n := by
  have h2 : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h] with t ht
    simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add, mul_comm] using ht
  have h1 := h2.analyticAt.hasFPowerSeriesAt
  have h3 := congrArg (fun p => FormalMultilinearSeries.coeff p n) (h1.eq_formalMultilinearSeries h2)
  simpa only [FormalMultilinearSeries.coeff_ofScalars, tcoeff] using h3

/-- **Stieltjes function**, Eq. (4.3): `F` is analytic at `0`, and there is a non-negative measure `μ` on `[0, ∞)`
with `F(z) = ∫ dμ(s) / (1 - s z) = ∑ F_n z^n`, `F_n = ∫ s^n dμ(s)`, for all complex `z` near `0`. -/
def IsStieltjes (F : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ F 0 ∧ ∃ μ : Measure ℝ, μ (Iio 0) = 0 ∧ (∀ n : ℕ, Integrable (fun s : ℝ => s ^ n) μ) ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), F z = ∫ s : ℝ, 1 / (1 - s * z) ∂μ ∧
      HasSum (fun n : ℕ => ((∫ s, s ^ n ∂μ : ℝ) : ℂ) * z ^ n) (F z)

/-- `g(t)/t` as a function that is analytic at `t = 0`: the value at `0` is `g'(0)`. -/
noncomputable def quot (g : ℂ → ℂ) : ℂ → ℂ := dslope g 0

lemma quot_apply {g : ℂ → ℂ} (h0 : g 0 = 0) {t : ℂ} (ht : t ≠ 0) : quot g t = g t / t := by
  rw [quot, dslope_of_ne _ ht, slope_def_field, h0]
  simp

lemma analyticAt_quot {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) : AnalyticAt ℂ (quot g) 0 := hg.dslope 0

/-- `[t^n] g(t)/t = [t^(n+1)] g(t)`. -/
lemma tcoeff_quot {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (n : ℕ) : tcoeff (quot g) n = tcoeff g (n + 1) := by
  have h1 := hg.hasFPowerSeriesAt.dslope_fslope
  have h2 := (hg.dslope 0).hasFPowerSeriesAt
  have h3 := congrArg (fun p => FormalMultilinearSeries.coeff p n) (h2.eq_formalMultilinearSeries h1)
  simpa only [FormalMultilinearSeries.coeff_ofScalars, FormalMultilinearSeries.coeff_fslope, tcoeff, quot]
    using h3

/-- The coefficients of a Stieltjes function are the moments of a non-negative measure on `[0, ∞)`. -/
theorem IsStieltjes.exists_moments {F : ℂ → ℂ} (h : IsStieltjes F) :
    ∃ μ : Measure ℝ, μ (Iio 0) = 0 ∧ ∀ n : ℕ, Integrable (fun s : ℝ => s ^ n) μ ∧
      tcoeff F n = ((∫ s, s ^ n ∂μ : ℝ) : ℂ) := by
  obtain ⟨-, μ, h0, hi, hF⟩ := h
  exact ⟨μ, h0, fun n => ⟨hi n, tcoeff_of_hasSum (hF.mono fun z hz => hz.2) n⟩⟩

/-! ## Proposition 6 (b) -/

/-- The coefficients of the density `ρ(t) = R(ξ(t))` are `n L_n`, Eq. (2.6), for complex `t`. -/
theorem IsCavity.tcoeff_density (hu0 : 0 < u) (hu1 : u < 1) {ξ : ℂ → ℂ} (hξ : IsCavity q u ξ) (n : ℕ) :
    tcoeff (fun t => Rc u (ξ t)) n = ((n * L q u n : ℝ) : ℂ) := by
  obtain ⟨X, hXa, hX0, hX⟩ := exists_inverse (q := q) hu0 hu1
  have h1 := hξ.eventuallyEq_inverse hu0 hu1 hX
  have h2 : (fun t => Rc u (ξ t)) =ᶠ[𝓝 0] fun t => Rc u (X t) := by
    filter_upwards [h1] with t ht
    rw [ht]
  rw [tcoeff_congr h2]
  exact lagrange hu0 hu1 hXa hX0 hX n

lemma IsCavity.analyticAt_density (hu0 : 0 < u) (hu1 : u < 1) {ξ : ℂ → ℂ} (hξ : IsCavity q u ξ) :
    AnalyticAt ℂ (fun t => Rc u (ξ t)) 0 :=
  analyticAt_Rc_comp hu0 hu1 (hξ.analyticAt hu0 hu1) hξ.zero

/-- **Proposition 6 (b).** For every real `q > 2` and `0 < u ≤ u_c` the function `ρ(t)/t` is not a Stieltjes function. -/
theorem density_not_isStieltjes (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ ((q - 2) / q) ^ 2) {ξ : ℂ → ℂ}
    (hξ : IsCavity q u ξ) : ¬ IsStieltjes (quot fun t => Rc u (ξ t)) := by
  have hu' : u ≤ uc q := hu
  have hu1 : u < 1 := hu'.trans_lt (uc_lt_one hq)
  intro h
  obtain ⟨μ, -, hμ⟩ := h.exists_moments
  refine not_moment_sequence hq hu0 hu' ⟨μ, fun n => ⟨(hμ n).1, ?_⟩⟩
  have h1 := (hμ n).2
  rw [tcoeff_quot (hξ.analyticAt_density hu0 hu1), hξ.tcoeff_density hu0 hu1] at h1
  exact_mod_cast h1

/-! ## Equivalent definitions of a Stieltjes function -/

lemma ae_nonneg_of_Iio {μ : Measure ℝ} (h0 : μ (Iio 0) = 0) : ∀ᵐ s ∂μ, 0 ≤ s := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
  rw [this]
  exact h0

/-- Geometric series under the integral: if `|s| ≤ A` almost everywhere, then
`∑ (∫ s^n dμ) z^n = ∫ dμ(s) / (1 - s z)` for `A |z| < 1`. -/
lemma hasSum_moments {μ : Measure ℝ} [IsFiniteMeasure μ] {A : ℝ} (hA : ∀ᵐ s ∂μ, |s| ≤ A) {z : ℂ}
    (hz : A * ‖z‖ < 1) (hA0 : 0 ≤ A) :
    HasSum (fun n : ℕ => ((∫ s, s ^ n ∂μ : ℝ) : ℂ) * z ^ n) (∫ s : ℝ, 1 / (1 - s * z) ∂μ) := by
  have h := hasSum_integral_of_dominated_convergence (μ := μ) (F := fun (n : ℕ) (s : ℝ) => ((s : ℂ) * z) ^ n)
    (f := fun s : ℝ => 1 / (1 - (s : ℂ) * z)) (fun n _ => (A * ‖z‖) ^ n)
    (fun n => (by fun_prop : Continuous fun s : ℝ => ((s : ℂ) * z) ^ n).aestronglyMeasurable)
    (fun n => by
      filter_upwards [hA] with s hs
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hs (norm_nonneg z)) n)
    (Eventually.of_forall fun _ => summable_geometric_of_lt_one (by positivity) hz)
    (integrable_const _)
    (by
      filter_upwards [hA] with s hs
      have h1 : ‖(s : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right hs (norm_nonneg z)).trans_lt hz
      simpa [one_div] using hasSum_geometric_of_norm_lt_one h1)
  refine h.congr_fun fun n => ?_
  have h2 : (fun s : ℝ => ((s : ℂ) * z) ^ n) = fun s : ℝ => ((s ^ n : ℝ) : ℂ) * z ^ n := by
    ext s; push_cast; ring
  rw [h2, integral_mul_const, integral_complex_ofReal]

/-- A measure on `[0, ∞)` whose moments grow at most like `A^n` has its support in `[0, A]`. -/
lemma support_of_moments {μ : Measure ℝ} (h0 : μ (Iio 0) = 0) (hi : ∀ n : ℕ, Integrable (fun s : ℝ => s ^ n) μ)
    {C A : ℝ} (hA : 0 < A) (hC : ∀ n : ℕ, ∫ s, s ^ n ∂μ ≤ C * A ^ n) : ∀ᵐ s ∂μ, |s| ≤ A := by
  have : IsFiniteMeasure μ := by
    have := hi 0
    simp only [pow_zero] at this
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 this
  have hnn := ae_nonneg_of_Iio h0
  have hB : ∀ B, A < B → μ (Ici B) = 0 := by
    intro B hAB
    have hB0 : 0 < B := hA.trans hAB
    have h1 : ∀ n : ℕ, μ.real (Ici B) ≤ C * (A / B) ^ n := by
      intro n
      have h2 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun s : ℝ => s ^ n)
        (hnn.mono fun s hs => pow_nonneg hs n) (hi n) (B ^ n)
      have h3 : μ.real (Ici B) ≤ μ.real {s : ℝ | B ^ n ≤ s ^ n} :=
        measureReal_mono fun s hs => pow_le_pow_left₀ hB0.le hs n
      have h4 : B ^ n * μ.real (Ici B) ≤ C * A ^ n :=
        ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans h2).trans (hC n)
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith
    have h5 : Tendsto (fun n : ℕ => C * (A / B) ^ n) atTop (𝓝 (C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hB0).2 hAB)).const_mul C
    rw [mul_zero] at h5
    have h6 : μ.real (Ici B) = 0 := le_antisymm (ge_of_tendsto' h5 h1) measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h6
  have hIoi : μ (Ioi A) = 0 := by
    have h1 : Ioi A ⊆ ⋃ k : ℕ, Ici (A + 1 / ((k : ℝ) + 1)) := by
      intro s hs
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Ioi.1 hs))
      exact mem_iUnion.2 ⟨k, by rw [mem_Ici]; linarith⟩
    refine measure_mono_null h1 (measure_iUnion_null fun k => hB _ ?_)
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hle : ∀ᵐ s ∂μ, s ≤ A := by
    rw [ae_iff]
    have : {a : ℝ | ¬ a ≤ A} = Ioi A := by ext; simp
    rw [this]
    exact hIoi
  filter_upwards [hnn, hle] with s h1 h2
  rwa [abs_of_nonneg h1]

/-- **First equivalence.** A function `F` that is analytic at `0` is a Stieltjes function if and only if its Taylor coefficients are
the moments of a non-negative measure on `[0, ∞)`. -/
theorem isStieltjes_iff_moments {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    IsStieltjes F ↔ ∃ μ : Measure ℝ, μ (Iio 0) = 0 ∧ ∀ n : ℕ, Integrable (fun s : ℝ => s ^ n) μ ∧
      tcoeff F n = ((∫ s, s ^ n ∂μ : ℝ) : ℂ) := by
  refine ⟨IsStieltjes.exists_moments, ?_⟩
  rintro ⟨μ, h0, hμ⟩
  have : IsFiniteMeasure μ := by
    have := (hμ 0).1
    simp only [pow_zero] at this
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 this
  have hs := hasSum_tcoeff hF
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hs
  -- the coefficients are bounded by a geometric sequence
  have h1 : Summable fun n : ℕ => tcoeff F n * ((r / 2 : ℝ) : ℂ) ^ n :=
    (hball _ (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith)).summable
  obtain ⟨C, hC⟩ := h1.tendsto_atTop_zero.norm.bddAbove_range
  have h2 : ∀ n : ℕ, ∫ s, s ^ n ∂μ ≤ C * (2 / r) ^ n := by
    intro n
    have h3 : ‖tcoeff F n * ((r / 2 : ℝ) : ℂ) ^ n‖ ≤ C := hC ⟨n, rfl⟩
    rw [(hμ n).2, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (show 0 < r / 2 by linarith)] at h3
    have h4 : (2 / r) ^ n * (r / 2) ^ n = 1 := by
      rw [← mul_pow]
      have : 2 / r * (r / 2) = 1 := by field_simp
      rw [this, one_pow]
    calc ∫ s, s ^ n ∂μ ≤ |∫ s, s ^ n ∂μ| := le_abs_self _
      _ = |∫ s, s ^ n ∂μ| * (r / 2) ^ n * (2 / r) ^ n := by rw [mul_assoc, mul_comm ((r / 2) ^ n), h4, mul_one]
      _ ≤ C * (2 / r) ^ n := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hA : (0 : ℝ) < 2 / r := by positivity
  have hsupp := support_of_moments h0 (fun n => (hμ n).1) hA h2
  refine ⟨hF, μ, h0, fun n => (hμ n).1, ?_⟩
  have h5 : ∀ᶠ z in 𝓝 (0 : ℂ), 2 / r * ‖z‖ < 1 := by
    have : ContinuousAt (fun z : ℂ => 2 / r * ‖z‖) 0 := by fun_prop
    exact this.eventually_lt_const (by simp)
  filter_upwards [hs, h5] with z hz1 hz2
  have h6 := hasSum_moments hsupp hz2 hA.le
  have h7 : HasSum (fun n : ℕ => ((∫ s, s ^ n ∂μ : ℝ) : ℂ) * z ^ n) (F z) :=
    hz1.congr_fun fun n => by rw [(hμ n).2]
  exact ⟨h7.unique h6, h7⟩

/-- Monotone convergence: if `∫ f(s)/(1 - s t) dμ → c` for `t → 0-`, then `f` is integrable with the integral `c`. -/
lemma integrable_of_tendsto_neg {μ : Measure ℝ} (h0 : μ (Iio 0) = 0) {f : ℝ → ℝ} (hf : Measurable f)
    (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) {δ c : ℝ} (hδ : 0 < δ)
    (hi : ∀ t ∈ Ioo (-δ) 0, Integrable (fun s : ℝ => f s / (1 - s * t)) μ)
    (hc : Tendsto (fun t : ℝ => ∫ s : ℝ, f s / (1 - s * t) ∂μ) (𝓝[<] 0) (𝓝 c)) :
    Integrable f μ ∧ ∫ s, f s ∂μ = c := by
  have hnn := ae_nonneg_of_Iio h0
  set t : ℕ → ℝ := fun j => -(δ / ((j : ℝ) + 2)) with ht
  have htmem : ∀ j, t j ∈ Ioo (-δ) 0 := by
    intro j
    have h1 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    refine ⟨?_, by simp only [ht, neg_lt_zero]; positivity⟩
    simp only [ht, neg_lt_neg_iff]
    rw [div_lt_iff₀ h1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have htmono : Monotone t := by
    intro i j hij
    simp only [ht, neg_le_neg_iff]
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
  have htlim : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => ((j : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := (h1.const_div_atTop δ).neg
    rwa [neg_zero] at h2
  have htlim' : Tendsto t atTop (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htlim, Eventually.of_forall fun j => (htmem j).2⟩
  have hpos : ∀ j, ∀ s, 0 ≤ s → 0 < 1 - s * t j := fun j s hs => by
    have := mul_nonpos_of_nonneg_of_nonpos hs (htmem j).2.le
    linarith
  have hlin := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (f := fun j s => ENNReal.ofReal (f s / (1 - s * t j))) (F := fun s => ENNReal.ofReal (f s))
    (fun j => (hf.div (by fun_prop)).ennreal_ofReal.aemeasurable)
    (by
      filter_upwards [hnn] with s hs i j hij
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (hf0 s hs) (hpos j s hs) ?_)
      have := mul_le_mul_of_nonneg_left (htmono hij) hs
      linarith)
    (by
      filter_upwards [hnn] with s hs
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Tendsto (fun j => f s / (1 - s * t j)) atTop (𝓝 (f s / (1 - s * 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub (htlim.const_mul s)) (by simp)
      simpa using h1)
  have hval : ∀ j, ∫⁻ s, ENNReal.ofReal (f s / (1 - s * t j)) ∂μ =
      ENNReal.ofReal (∫ s, f s / (1 - s * t j) ∂μ) := fun j =>
    (ofReal_integral_eq_lintegral_ofReal (hi _ (htmem j)) (by
      filter_upwards [hnn] with s hs
      exact div_nonneg (hf0 s hs) (hpos j s hs).le)).symm
  simp only [hval] at hlin
  have hlim2 : Tendsto (fun j => ENNReal.ofReal (∫ s, f s / (1 - s * t j) ∂μ)) atTop (𝓝 (ENNReal.ofReal c)) :=
    ENNReal.tendsto_ofReal (hc.comp htlim')
  have heq := tendsto_nhds_unique hlin hlim2
  have hnf : 0 ≤ᵐ[μ] f := hnn.mono fun s hs => hf0 s hs
  have hint : Integrable f μ :=
    ⟨hf.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal hnf, heq]
      exact ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hc0 : 0 ≤ c := ge_of_tendsto (hc.comp htlim') (Eventually.of_forall fun j => integral_nonneg_of_ae (by
    filter_upwards [hnn] with s hs
    exact div_nonneg (hf0 s hs) (hpos j s hs).le))
  rw [integral_eq_lintegral_of_nonneg_ae hnf hf.aestronglyMeasurable, heq, ENNReal.toReal_ofReal hc0]

/-- The iterated quotients `G_0 = F`, `G_{n+1}(t) = (G_n(t) - G_n(0))/t`. -/
noncomputable def quotIter (F : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => F
  | n + 1 => quot (quotIter F n)

lemma quotIter_analyticAt {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (n : ℕ) : AnalyticAt ℂ (quotIter F n) 0 := by
  induction n with
  | zero => exact hF
  | succ n ih => exact analyticAt_quot ih

lemma quotIter_zero_eq {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (n : ℕ) : quotIter F n 0 = tcoeff F n := by
  have h1 : ∀ n k, tcoeff (quotIter F n) k = tcoeff F (k + n) := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      rw [quotIter, tcoeff_quot (quotIter_analyticAt hF n), ih, show k + 1 + n = k + (n + 1) by omega]
  have h2 := h1 n 0
  rw [zero_add] at h2
  rw [← h2]
  simp [tcoeff]

/-- **Second equivalence.** For a function `F` that is analytic at `0` it is enough to require the integral formula
`F(t) = ∫ dμ(s) / (1 - s t)` for real negative `t` near `0`: the moments are then finite, and they are the Taylor coefficients. -/
theorem isStieltjes_iff_integral {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    IsStieltjes F ↔ ∃ μ : Measure ℝ, μ (Iio 0) = 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ∈ Ioo (-δ) 0 →
      Integrable (fun s : ℝ => 1 / (1 - s * t)) μ ∧ F t = ((∫ s : ℝ, 1 / (1 - s * t) ∂μ : ℝ) : ℂ) := by
  constructor
  · rintro ⟨-, μ, h0, hi, hev⟩
    have : IsFiniteMeasure μ := by
      have := hi 0
      simp only [pow_zero] at this
      exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 this
    have hnn := ae_nonneg_of_Iio h0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine ⟨μ, h0, δ, hδ, fun t ht => ⟨?_, ?_⟩⟩
    · refine Integrable.of_bound (C := 1)
        (by fun_prop : Measurable fun s : ℝ => 1 / (1 - s * t)).aestronglyMeasurable ?_
      filter_upwards [hnn] with s hs
      have h1 : 1 ≤ 1 - s * t := by
        have := mul_nonpos_of_nonneg_of_nonpos hs ht.2.le
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by linarith)]
      exact h1
    · have h1 := (hball (t : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg ht.2]
        linarith [ht.1])).1
      rw [h1, ← integral_complex_ofReal]
      congr 1
      ext s
      push_cast
      rfl
  · rintro ⟨μ, h0, δ, hδ, hμ⟩
    rw [isStieltjes_iff_moments hF]
    refine ⟨μ, h0, ?_⟩
    have hnn := ae_nonneg_of_Iio h0
    have hpos : ∀ t ∈ Ioo (-δ) 0, ∀ s : ℝ, 0 ≤ s → 1 - s * t ≠ 0 := fun t ht s hs => by
      have := mul_nonpos_of_nonneg_of_nonpos hs ht.2.le
      linarith
    -- if the formula holds for `G_n` with the weight `s^n`, then `s^n` is integrable with the integral `G_n(0)`
    have step1 : ∀ n : ℕ, (∀ t : ℝ, t ∈ Ioo (-δ) 0 → Integrable (fun s : ℝ => s ^ n / (1 - s * t)) μ ∧
        quotIter F n t = ((∫ s : ℝ, s ^ n / (1 - s * t) ∂μ : ℝ) : ℂ)) →
        Integrable (fun s : ℝ => s ^ n) μ ∧ quotIter F n 0 = ((∫ s : ℝ, s ^ n ∂μ : ℝ) : ℂ) := by
      intro n h
      have h1 : Tendsto (fun t : ℝ => quotIter F n (t : ℂ)) (𝓝[<] 0) (𝓝 (quotIter F n 0)) := by
        have h2 := (quotIter_analyticAt hF n).continuousAt.tendsto
        have h3 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] 0) (𝓝 0) := by
          have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
          rwa [ofReal_zero] at this
        exact h2.comp h3
      have h4 : (fun t : ℝ => quotIter F n (t : ℂ)) =ᶠ[𝓝[<] 0]
          fun t : ℝ => ((∫ s : ℝ, s ^ n / (1 - s * t) ∂μ : ℝ) : ℂ) := by
        filter_upwards [Ioo_mem_nhdsLT (show -δ < 0 by linarith)] with t ht
        exact (h t ht).2
      have h5 := h1.congr' h4
      have hre : Tendsto (fun t : ℝ => ∫ s : ℝ, s ^ n / (1 - s * t) ∂μ) (𝓝[<] 0) (𝓝 (quotIter F n 0).re) := by
        refine ((Complex.continuous_re.tendsto _).comp h5).congr fun t => ?_
        rw [Function.comp_apply, ofReal_re]
      have him : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 (quotIter F n 0).im) := by
        refine ((Complex.continuous_im.tendsto _).comp h5).congr fun t => ?_
        rw [Function.comp_apply, ofReal_im]
      have him0 : (quotIter F n 0).im = 0 := (tendsto_nhds_unique him tendsto_const_nhds)
      obtain ⟨h6, h7⟩ := integrable_of_tendsto_neg h0 (f := fun s : ℝ => s ^ n) (by fun_prop)
        (fun s hs => pow_nonneg hs n) hδ (fun t ht => (h t ht).1) hre
      refine ⟨h6, ?_⟩
      apply Complex.ext
      · rw [h7, ofReal_re]
      · rw [him0, ofReal_im]
    have step2 : ∀ n : ℕ, ∀ t : ℝ, t ∈ Ioo (-δ) 0 → Integrable (fun s : ℝ => s ^ n / (1 - s * t)) μ ∧
        quotIter F n t = ((∫ s : ℝ, s ^ n / (1 - s * t) ∂μ : ℝ) : ℂ) := by
      intro n
      induction n with
      | zero =>
        intro t ht
        simpa only [pow_zero, quotIter] using hμ t ht
      | succ n ih =>
        intro t ht
        obtain ⟨h1, h2⟩ := step1 n ih
        obtain ⟨h3, h4⟩ := ih t ht
        have ht0 : t ≠ 0 := ht.2.ne
        have h5 : (fun s : ℝ => s ^ (n + 1) / (1 - s * t)) =ᵐ[μ]
            fun s : ℝ => (s ^ n / (1 - s * t) - s ^ n) * t⁻¹ := by
          filter_upwards [hnn] with s hs
          have := hpos t ht s hs
          field_simp
          ring
        refine ⟨((h3.sub h1).mul_const t⁻¹).congr h5.symm, ?_⟩
        rw [integral_congr_ae h5, integral_mul_const, integral_sub h3 h1, quotIter, quot,
          dslope_of_ne _ (Complex.ofReal_ne_zero.2 ht0), slope_def_field, h4, h2]
        push_cast
        rw [sub_zero, div_eq_mul_inv]
    intro n
    obtain ⟨h1, h2⟩ := step1 n (step2 n)
    exact ⟨h1, by rw [← quotIter_zero_eq hF, h2]⟩

/-- **Proposition 6 (b) in its strongest form.** Let `q > 2` be real and `0 < u ≤ u_c`. There are no `δ > 0` and no non-negative
measure `μ` on `[0, ∞)` with `ρ(t)/t = ∫ dμ(s) / (1 - s t)` for real `t`, `-δ < t < 0`. Nothing else is required of `μ`. -/
theorem density_no_integral_formula (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ ((q - 2) / q) ^ 2) {ξ : ℂ → ℂ}
    (hξ : IsCavity q u ξ) : ¬ ∃ μ : Measure ℝ, μ (Iio 0) = 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ∈ Ioo (-δ) 0 →
      Integrable (fun s : ℝ => 1 / (1 - s * t)) μ ∧
        Rc u (ξ t) / t = ((∫ s : ℝ, 1 / (1 - s * t) ∂μ : ℝ) : ℂ) := by
  have hu1 : u < 1 := (show u ≤ uc q from hu).trans_lt (uc_lt_one hq)
  rintro ⟨μ, h0, δ, hδ, h⟩
  refine density_not_isStieltjes hq hu0 hu hξ ((isStieltjes_iff_integral
    (analyticAt_quot (hξ.analyticAt_density hu0 hu1))).2 ⟨μ, h0, δ, hδ, fun t ht => ⟨(h t ht).1, ?_⟩⟩)
  rw [quot_apply (by simp [hξ.zero, Rc]) (Complex.ofReal_ne_zero.2 ht.2.ne)]
  exact (h t ht).2

/-! ## Primitives on a star-shaped domain -/

/-- `V` contains with `z` the segment from `0` to `z`. -/
def StarZero (V : Set ℂ) : Prop := ∀ z ∈ V, ∀ σ ∈ Icc (0 : ℝ) 1, (σ : ℂ) * z ∈ V

/-- The ray integral `∫_0^1 z H(σ z) dσ`. -/
noncomputable def rayInt (H : ℂ → ℂ) (z : ℂ) : ℂ := ∫ σ in (0 : ℝ)..1, z * H (σ * z)

/-- On an open set that is star-shaped about `0` the ray integral is a primitive. -/
lemma hasDerivAt_rayInt {V : Set ℂ} (hV : IsOpen V) (hs : StarZero V) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H V) {z : ℂ} (hz : z ∈ V) : HasDerivAt (rayInt H) (H z) z := by
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hz)
  have hH' : DifferentiableOn ℂ (deriv H) V := hH.deriv hV
  have hmem : ∀ x ∈ Metric.closedBall z ε, ∀ σ ∈ Icc (0 : ℝ) 1, (σ : ℂ) * x ∈ V := fun x hx σ hσ =>
    hs x (hball hx) σ hσ
  -- the derivative of the integrand with respect to `z`
  set F' : ℂ → ℝ → ℂ := fun x σ => H (σ * x) + x * (deriv H (σ * x) * σ) with hF'
  have hc1 : ContinuousOn (fun p : ℝ × ℂ => H (p.1 * p.2)) (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z ε) :=
    hH.continuousOn.comp (by fun_prop) fun p hp => hmem p.2 hp.2 p.1 hp.1
  have hc2 : ContinuousOn (fun p : ℝ × ℂ => deriv H (p.1 * p.2))
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z ε) :=
    hH'.continuousOn.comp (by fun_prop) fun p hp => hmem p.2 hp.2 p.1 hp.1
  have hc3 : ContinuousOn (fun p : ℝ × ℂ => F' p.2 p.1) (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z ε) :=
    hc1.add ((continuous_snd.continuousOn).mul (hc2.mul (by fun_prop)))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall z ε)).exists_bound_of_continuousOn hc3
  have hcx : ∀ x ∈ Metric.closedBall z ε, ContinuousOn (fun σ : ℝ => x * H (σ * x)) (Icc 0 1) := fun x hx =>
    continuousOn_const.mul (hH.continuousOn.comp (by fun_prop) fun σ hσ => hmem x hx σ hσ)
  have hcx' : ContinuousOn (F' z) (Icc 0 1) :=
    (hH.continuousOn.comp (by fun_prop) fun σ hσ => hmem z (Metric.mem_closedBall_self hε.le) σ hσ).add
      (continuousOn_const.mul ((hH'.continuousOn.comp (by fun_prop)
        fun σ hσ => hmem z (Metric.mem_closedBall_self hε.le) σ hσ).mul (by fun_prop)))
  have hI : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
    (F := fun (x : ℂ) (σ : ℝ) => x * H (σ * x)) (F' := F') (x₀ := z) (s := Metric.ball z ε)
    (bound := fun _ => C) (Metric.ball_mem_nhds z hε)
    (by
      filter_upwards [Metric.ball_mem_nhds z hε] with x hx
      exact ((hcx x (Metric.ball_subset_closedBall hx)).mono hI).aestronglyMeasurable measurableSet_uIoc)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact hcx z (Metric.mem_closedBall_self hε.le))
    ((hcx'.mono hI).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun σ hσ x hx => hC (σ, x) ⟨hI hσ, Metric.ball_subset_closedBall hx⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun σ hσ x hx => by
      have h1 : HasDerivAt H (deriv H (σ * x)) ((σ : ℂ) * x) :=
        (hH.differentiableAt (hV.mem_nhds (hmem x (Metric.ball_subset_closedBall hx) σ (hI hσ)))).hasDerivAt
      have h2 : HasDerivAt (fun x : ℂ => (σ : ℂ) * x) ((σ : ℂ) * 1) x := (hasDerivAt_id x).const_mul (σ : ℂ)
      have h3 : HasDerivAt (fun x : ℂ => H (σ * x)) (deriv H (σ * x) * ((σ : ℂ) * 1)) x :=
        HasDerivAt.comp (h₂ := H) (h := fun x : ℂ => (σ : ℂ) * x) x h1 h2
      refine ((hasDerivAt_id x).mul h3).congr_deriv ?_
      simp only [hF', id]
      ring)).2
  refine h.congr_deriv ?_
  -- `H(σ z) + σ z H'(σ z)` is the derivative of `σ H(σ z)`
  have hd : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun σ : ℝ => (σ : ℂ) * H (σ * z)) (F' z σ) σ := by
    intro σ hσ
    rw [uIcc_of_le zero_le_one] at hσ
    have h1 : HasDerivAt H (deriv H (σ * z)) ((σ : ℂ) * z) :=
      (hH.differentiableAt (hV.mem_nhds (hmem z (Metric.mem_closedBall_self hε.le) σ hσ))).hasDerivAt
    have h2 : HasDerivAt (fun σ : ℝ => (σ : ℂ)) 1 σ := by
      simpa using (hasDerivAt_id σ).ofReal_comp
    have h3 : HasDerivAt (fun σ : ℝ => H (σ * z)) (deriv H (σ * z) * (1 * z)) σ :=
      HasDerivAt.comp (h₂ := H) (h := fun σ : ℝ => (σ : ℂ) * z) σ h1 (h2.mul_const z)
    refine (h2.mul h3).congr_deriv ?_
    simp only [hF']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hcx')]
  simp

/-- The ray integral of a function that is real on the real axis is real on the real axis. -/
lemma rayInt_im {H : ℂ → ℂ} {x : ℝ} (h : ∀ σ ∈ Icc (0 : ℝ) 1, (H ((σ : ℂ) * x)).im = 0) :
    (rayInt H x).im = 0 := by
  have h1 : rayInt H x = ((∫ σ in (0 : ℝ)..1, x * (H ((σ : ℂ) * x)).re : ℝ) : ℂ) := by
    rw [rayInt, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le zero_le_one] at hσ
    apply Complex.ext
    · simp
    · simp [h σ hσ]
  rw [h1, ofReal_im]

/-! ## Laurent expansion at `0` -/

lemma quotIter_differentiableOn {V : Set ℂ} (hV : IsOpen V) (h0 : (0 : ℂ) ∈ V) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ V) (n : ℕ) : DifferentiableOn ℂ (quotIter Φ n) V := by
  induction n with
  | zero => exact hΦ
  | succ n ih => exact (Complex.differentiableOn_dslope (hV.mem_nhds h0)).2 ih

lemma quotIter_expand (Φ : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    Φ z = (∑ k ∈ Finset.range n, quotIter Φ k 0 * z ^ k) + z ^ n * quotIter Φ n z := by
  induction n with
  | zero => simp [quotIter]
  | succ n ih =>
    have h1 : z * quotIter Φ (n + 1) z = quotIter Φ n z - quotIter Φ n 0 := by
      have := sub_smul_dslope (quotIter Φ n) 0 z
      simpa [quotIter, quot] using this
    rw [Finset.sum_range_succ, pow_succ, mul_assoc, h1]
    nth_rw 1 [ih]
    ring

/-- The iterated quotients of a function that is real on the real axis are real there. -/
lemma quotIter_im {V : Set ℂ} (hV : IsOpen V) (h0 : (0 : ℂ) ∈ V) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ V)
    (hre : ∀ x : ℝ, (x : ℂ) ∈ V → (Φ x).im = 0) (n : ℕ) :
    ∀ x : ℝ, (x : ℂ) ∈ V → (quotIter Φ n x).im = 0 := by
  induction n with
  | zero => exact hre
  | succ n ih =>
    have h1 : ∀ x : ℝ, x ≠ 0 → (x : ℂ) ∈ V → (quotIter Φ (n + 1) x).im = 0 := by
      intro x hx hxV
      have h2 : (quotIter Φ n 0).im = 0 := by simpa using ih 0 (by simpa using h0)
      have h3 : quotIter Φ (n + 1) x = ((x⁻¹ : ℝ) : ℂ) * (quotIter Φ n x - quotIter Φ n 0) := by
        rw [quotIter, quot, dslope_of_ne _ (Complex.ofReal_ne_zero.2 hx), slope_def_field, sub_zero,
          div_eq_inv_mul]
        push_cast
        rfl
      rw [h3, Complex.im_ofReal_mul, sub_im, ih x hxV, h2]
      ring
    intro x hxV
    by_cases hx : x = 0
    · subst hx
      have hd := (quotIter_differentiableOn hV h0 hΦ (n + 1)).differentiableAt (hV.mem_nhds h0)
      have h2 : Tendsto (fun x : ℝ => (quotIter Φ (n + 1) (x : ℂ)).im) (𝓝[≠] 0)
          (𝓝 (quotIter Φ (n + 1) ((0 : ℝ) : ℂ)).im) := by
        have h3 : ContinuousAt (fun x : ℝ => (quotIter Φ (n + 1) (x : ℂ)).im) 0 := by
          have h4 : ContinuousAt (quotIter Φ (n + 1)) ((0 : ℝ) : ℂ) := by
            rw [ofReal_zero]; exact hd.continuousAt
          exact Complex.continuous_im.continuousAt.comp (h4.comp Complex.continuous_ofReal.continuousAt)
        exact h3.tendsto.mono_left nhdsWithin_le_nhds
      have h5 : (fun x : ℝ => (quotIter Φ (n + 1) (x : ℂ)).im) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
        have h6 : ∀ᶠ x : ℝ in 𝓝 0, (x : ℂ) ∈ V :=
          Complex.continuous_ofReal.continuousAt.eventually (hV.mem_nhds (by simpa using h0))
        filter_upwards [self_mem_nhdsWithin, h6.filter_mono nhdsWithin_le_nhds] with x hx hxV
        exact h1 x hx hxV
      exact tendsto_nhds_unique (h2.congr' h5) tendsto_const_nhds
    · exact h1 x hx hxV

/-- **Half of the residue theorem.** Let `Φ` be analytic on an open set `V` that is star-shaped about `0`, and real on the real axis. A curve
`γ` runs in `V` from a point `x0 > 0` of the real axis to `-1`, with `arg γ(θ) = θ`, `0 < θ < π`; near `-1` the set `V` contains the
plane without the cut `(-∞, -1]`, and `Φ` is bounded there. Then `Φ(z)/z^(n+1)` has a primitive `P` along the curve, and `Im P` runs from
`0` to `π [z^n] Φ`. -/
theorem half_residue {V : Set ℂ} (hV : IsOpen V) (hs : StarZero V) (h0 : (0 : ℂ) ∈ V) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ V) (hre : ∀ x : ℝ, (x : ℂ) ∈ V → (Φ x).im = 0) (n : ℕ) {γ : ℝ → ℂ}
    (hγ : ∀ θ ∈ Ioo 0 π, γ θ ∈ V ∧ 0 < (γ θ).im ∧ Complex.arg (γ θ) = θ) {x0 : ℝ} (hx0 : 0 < x0)
    (hx0V : (x0 : ℂ) ∈ V) (hγ0 : Tendsto γ (𝓝[>] 0) (𝓝 (x0 : ℂ))) (hγπ : Tendsto γ (𝓝[<] π) (𝓝 (-1)))
    (hV1 : ∀ᶠ z in 𝓝 (-1 : ℂ), 1 + z ∈ slitPlane → z ∈ V)
    (hbd : ∃ C, ∀ᶠ z in 𝓝 (-1 : ℂ), 1 + z ∈ slitPlane → ‖Φ z‖ ≤ C) :
    ∃ P : ℂ → ℂ, (∀ θ ∈ Ioo 0 π, HasDerivAt P ((γ θ ^ (n + 1))⁻¹ * Φ (γ θ)) (γ θ)) ∧
      Tendsto (fun θ => (P (γ θ)).im) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun θ => (P (γ θ)).im) (𝓝[<] π) (𝓝 (π * (tcoeff Φ n).re)) := by
  have hΦ0 : AnalyticAt ℂ Φ 0 := hΦ.analyticAt (hV.mem_nhds h0)
  set a : ℕ → ℂ := fun k => quotIter Φ k 0 with ha
  have haim : ∀ k, (a k).im = 0 := fun k => by
    simpa using quotIter_im hV h0 hΦ hre k 0 (by simpa using h0)
  have hareal : ∀ k, a k = (((a k).re : ℝ) : ℂ) := fun k => by
    apply Complex.ext
    · simp
    · simp [haim k]
  set H := quotIter Φ (n + 1) with hH
  have hHd : DifferentiableOn ℂ H V := quotIter_differentiableOn hV h0 hΦ (n + 1)
  have hHre : ∀ x : ℝ, (x : ℂ) ∈ V → (H x).im = 0 := quotIter_im hV h0 hΦ hre (n + 1)
  -- the part of the primitive without the logarithm
  set T : ℂ → ℂ := fun z => ∑ k ∈ Finset.range n, a k * ((-((n - k : ℕ) : ℂ))⁻¹ * (z ^ (n - k))⁻¹) with hT
  have hTd : ∀ z : ℂ, z ≠ 0 → HasDerivAt T (∑ k ∈ Finset.range n, a k * (z ^ (n - k + 1))⁻¹) z := by
    intro z hz
    refine HasDerivAt.fun_sum fun k hk => ?_
    have hk' : ((n - k : ℕ) : ℂ) ≠ 0 := by
      have := Finset.mem_range.1 hk
      exact_mod_cast (by omega : n - k ≠ 0)
    refine (((hasDerivAt_inv_pow (n := n - k) hz).const_mul (-((n - k : ℕ) : ℂ))⁻¹).const_mul (a k)).congr_deriv ?_
    rw [pow_succ, mul_inv]
    field_simp
  have hTre : ∀ x : ℝ, (T x).im = 0 := by
    intro x
    have h1 : T x = ((∑ k ∈ Finset.range n, (a k).re * ((-((n - k : ℕ) : ℝ))⁻¹ * (x ^ (n - k))⁻¹) : ℝ) : ℂ) := by
      simp only [hT]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hareal k]
    rw [h1, ofReal_im]
  set P : ℂ → ℂ := fun z => a n * Complex.log z + T z + rayInt H z with hP
  -- the derivative
  have hPd : ∀ z ∈ V, z ∈ slitPlane → HasDerivAt P ((z ^ (n + 1))⁻¹ * Φ z) z := by
    intro z hzV hzs
    have hz0 := slitPlane_ne_zero hzs
    have h1 := (((Complex.hasDerivAt_log hzs).const_mul (a n)).add (hTd z hz0)).add
      (hasDerivAt_rayInt hV hs hHd hzV)
    refine h1.congr_deriv ?_
    have h2 := quotIter_expand Φ (n + 1) z
    rw [h2, mul_add, ← mul_assoc _ (z ^ (n + 1)), inv_mul_cancel₀ (pow_ne_zero _ hz0), one_mul,
      Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have h3 : (z ^ (n + 1))⁻¹ * (quotIter Φ n 0 * z ^ n) = a n * z⁻¹ := by
      rw [pow_succ]
      simp only [ha]
      field_simp
    have h4 : ∀ k ∈ Finset.range n, (z ^ (n + 1))⁻¹ * (quotIter Φ k 0 * z ^ k) = a k * (z ^ (n - k + 1))⁻¹ := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have h5 : z ^ (n + 1) = z ^ k * z ^ (n - k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [h5]
      simp only [ha]
      field_simp
    rw [h3, Finset.sum_congr rfl h4]
    ring
  have hslit : ∀ θ ∈ Ioo 0 π, γ θ ∈ slitPlane := fun θ hθ => Or.inr (hγ θ hθ).2.1.ne'
  -- the logarithm on the curve
  have hlog : ∀ θ ∈ Ioo 0 π, (a n * Complex.log (γ θ)).im = (a n).re * θ := by
    intro θ hθ
    rw [hareal n, Complex.im_ofReal_mul, ofReal_re, Complex.log_im, (hγ θ hθ).2.2]
  refine ⟨P, fun θ hθ => hPd _ (hγ θ hθ).1 (hslit θ hθ), ?_, ?_⟩
  · -- `θ → 0`
    have hx0c : (x0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
    have h1 : ContinuousAt (fun z => (T z + rayInt H z).im) (x0 : ℂ) :=
      Complex.continuous_im.continuousAt.comp
        ((hTd _ hx0c).continuousAt.add (hasDerivAt_rayInt hV hs hHd hx0V).continuousAt)
    have h2 : (T x0 + rayInt H x0).im = 0 := by
      rw [add_im, hTre, rayInt_im fun σ hσ => ?_, add_zero]
      have := hHre (σ * x0) (by push_cast; exact hs _ hx0V σ hσ)
      simpa using this
    have h3 : Tendsto (fun θ => (T (γ θ) + rayInt H (γ θ)).im) (𝓝[>] 0) (𝓝 0) := by
      have := h1.tendsto.comp hγ0
      simp only [h2] at this
      exact this
    have h4 : Tendsto (fun θ : ℝ => (a n).re * θ) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun θ : ℝ => (a n).re * θ) (𝓝 0) (𝓝 ((a n).re * 0)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h5 := h4.add h3
    rw [add_zero] at h5
    refine h5.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    simp only [hP]
    rw [add_assoc, add_im (a n * _), hlog θ hθ]
  · -- `θ → π`
    have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
    have hT1 : Tendsto (fun θ => (T (γ θ)).im) (𝓝[<] π) (𝓝 0) := by
      have h1 : ContinuousAt (fun z => (T z).im) (-1 : ℂ) :=
        Complex.continuous_im.continuousAt.comp (hTd _ hm1).continuousAt
      have h2 := h1.tendsto.comp hγπ
      have h3 : (T (-1)).im = 0 := by
        have := hTre (-1)
        simpa using this
      rw [h3] at h2
      exact h2
    -- `H` is bounded near `-1`
    have hHbd : ∃ C, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (-1 : ℂ), 1 + z ∈ slitPlane → ‖H z‖ ≤ C := by
      obtain ⟨C, hC⟩ := hbd
      have h1 : ContinuousAt (fun z : ℂ => (z ^ (n + 1))⁻¹) (-1) :=
        (continuousAt_id.pow _).inv₀ (pow_ne_zero _ hm1)
      have h2 : ContinuousAt (fun z : ℂ => ∑ k ∈ Finset.range (n + 1), quotIter Φ k 0 * z ^ k) (-1) := by
        fun_prop
      refine ⟨(‖((-1 : ℂ) ^ (n + 1))⁻¹‖ + 1) * (|C| +
        (‖∑ k ∈ Finset.range (n + 1), quotIter Φ k 0 * (-1 : ℂ) ^ k‖ + 1)), by positivity, ?_⟩
      filter_upwards [hC, h1.norm.eventually_lt_const (lt_add_one _), h2.norm.eventually_lt_const (lt_add_one _),
        isOpen_ne.mem_nhds hm1] with z hz1 hz2 hz3 hz4 hz5
      have h3 := quotIter_expand Φ (n + 1) z
      have h4 : H z = (z ^ (n + 1))⁻¹ * (Φ z - ∑ k ∈ Finset.range (n + 1), quotIter Φ k 0 * z ^ k) := by
        have h5 : Φ z - ∑ k ∈ Finset.range (n + 1), quotIter Φ k 0 * z ^ k = z ^ (n + 1) * H z := by
          rw [sub_eq_iff_eq_add']; exact h3
        rw [h5, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz4), one_mul]
      rw [h4, norm_mul]
      refine mul_le_mul hz2.le ((norm_sub_le _ _).trans (add_le_add ((hz1 hz5).trans (le_abs_self C)) hz3.le))
        (norm_nonneg _) (by positivity)
    have hR1 : Tendsto (fun θ => (rayInt H (γ θ)).im) (𝓝[<] π) (𝓝 0) := by
      obtain ⟨C, hC0, hC⟩ := hHbd
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hC.and hV1)
      -- `|Im P(z)| ≤ C |z + 1|` in the upper half of the disc, by comparison with real points
      have key : ∀ z ∈ Metric.ball (-1 : ℂ) δ, 0 < z.im → |(rayInt H z).im| ≤ C * ‖z + 1‖ := by
        intro z hz him
        have h1 : ∀ x : ℝ, -1 < x → x < -1 + δ → |(rayInt H z).im| ≤ C * ‖z - x‖ := by
          intro x hx1 hx2
          have hxb : (x : ℂ) ∈ Metric.ball (-1 : ℂ) δ := by
            rw [Metric.mem_ball, dist_eq_norm]
            have : (x : ℂ) - -1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
            linarith
          have hseg : ∀ w ∈ segment ℝ (x : ℂ) z, w ∈ Metric.ball (-1 : ℂ) δ ∧ 1 + w ∈ slitPlane := by
            rintro w ⟨s, t, hs0, ht0, hst, rfl⟩
            refine ⟨(convex_ball (-1 : ℂ) δ) hxb hz hs0 ht0 hst, ?_⟩
            rcases ht0.eq_or_lt with h | h
            · left
              have : s = 1 := by linarith
              simp [← h, this]
              linarith
            · right
              simp
              exact ⟨h.ne', him.ne'⟩
          have hxV : (x : ℂ) ∈ V := by
            obtain ⟨h2, h3⟩ := hseg x (left_mem_segment ℝ _ _)
            exact (hball x h2).2 h3
          have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := rayInt H) (f' := H)
            (s := segment ℝ (x : ℂ) z) (C := C)
            (fun w hw => by
              obtain ⟨h3, h4⟩ := hseg w hw
              exact (hasDerivAt_rayInt hV hs hHd ((hball w h3).2 h4)).hasDerivWithinAt)
            (fun w hw => by
              obtain ⟨h3, h4⟩ := hseg w hw
              exact (hball w h3).1 h4)
            (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
          have h3 : (rayInt H x).im = 0 := rayInt_im fun σ hσ => by
            have := hHre (σ * x) (by push_cast; exact hs _ hxV σ hσ)
            simpa using this
          calc |(rayInt H z).im| = |(rayInt H z - rayInt H x).im| := by rw [sub_im, h3, sub_zero]
            _ ≤ ‖rayInt H z - rayInt H x‖ := Complex.abs_im_le_norm _
            _ ≤ _ := h2
        have h4 : Tendsto (fun x : ℝ => C * ‖z - x‖) (𝓝[>] (-1)) (𝓝 (C * ‖z + 1‖)) := by
          have : Tendsto (fun x : ℝ => C * ‖z - x‖) (𝓝 (-1)) (𝓝 (C * ‖z - ((-1 : ℝ) : ℂ)‖)) :=
            Continuous.tendsto (by fun_prop) (-1)
          rw [show z - ((-1 : ℝ) : ℂ) = z + 1 by push_cast; ring] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto h4 ?_
        filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < -1 + δ by linarith)] with x hx
        exact h1 x hx.1 hx.2
      have hlim : Tendsto (fun θ => C * ‖γ θ + 1‖) (𝓝[<] π) (𝓝 0) := by
        have := ((hγπ.add_const 1).norm).const_mul C
        simpa using this
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [hγπ.eventually (Metric.ball_mem_nhds _ hδ), Ioo_mem_nhdsLT Real.pi_pos] with θ h1 h2
      exact key _ h1 (hγ θ h2).2.1
    have h4 : Tendsto (fun θ : ℝ => (a n).re * θ) (𝓝[<] π) (𝓝 ((a n).re * π)) :=
      (Continuous.tendsto (by fun_prop) π).mono_left nhdsWithin_le_nhds
    have h5 := (h4.add hT1).add hR1
    rw [add_zero, add_zero] at h5
    have h6 : π * (tcoeff Φ n).re = (a n).re * π := by
      rw [← quotIter_zero_eq hΦ0, mul_comm]
    rw [h6]
    refine h5.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
    simp only [hP]
    rw [add_im, add_im, hlog θ hθ]

/-! ## The functions of Section 3 in the plane without the cut `(-∞, -1]` -/

lemma one_add_u_mem_of (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (h : 1 + z ∈ slitPlane) : 1 + u * z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at h ⊢
  simp only [add_re, one_re, add_im, one_im, zero_add, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h ⊢
  rcases h with h | h
  · left; nlinarith
  · right; exact mul_ne_zero hu0.ne' h

lemma one_add_smul_mem {z : ℂ} (h : 1 + z ∈ slitPlane) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    1 + (σ : ℂ) * z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at h ⊢
  simp only [add_re, one_re, add_im, one_im, zero_add, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h ⊢
  rcases hσ.1.eq_or_lt with h0 | h0
  · left; rw [← h0]; norm_num
  rcases h with h | h
  · left
    rcases hσ.2.eq_or_lt with h1 | h1
    · rw [h1]; linarith
    · nlinarith
  · right; exact mul_ne_zero h0.ne' h

lemma differentiableAt_ec' (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (hz : 1 + z ∈ slitPlane) :
    DifferentiableAt ℂ (ec q u) z :=
  ((((hasDerivAt_lam hz (one_add_u_mem_of hu0 hu1 hz)).const_mul
    ((q : ℂ) - 1)).neg.cexp).mul_const ((kappa q u : ℂ))⁻¹).differentiableAt

lemma differentiableAt_gd' (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (hz : 1 + z ∈ slitPlane) :
    DifferentiableAt ℂ (gd q u) z := by
  have n1 := slitPlane_ne_zero hz
  have n2 := slitPlane_ne_zero (one_add_u_mem_of hu0 hu1 hz)
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 - (u : ℂ)) * z) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (1 + z) * (1 + u * z)) z := by fun_prop
  exact (differentiableAt_const _).sub ((h1.div h2 (mul_ne_zero n1 n2)).const_mul _)

/-- `Φ_n(ξ) = ξ^(n+1) g(ξ) (κ/f(ξ))^n f'(ξ)/f(ξ)`, which is analytic at `ξ = 0`. -/
noncomputable def Phi (q u : ℝ) (g : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ := g z * ((ec q u z ^ n)⁻¹ * gd q u z)

lemma Phi_im (hu0 : 0 < u) (hu1 : u < 1) {g : ℂ → ℂ} (hre : ∀ x : ℝ, (g x).im = 0) (n : ℕ) {x : ℝ}
    (hx : 1 + (x : ℂ) ∈ slitPlane) : (Phi q u g n x).im = 0 := by
  have hx1 : 0 < 1 + x := by
    rw [mem_slitPlane_iff] at hx
    simpa using hx
  have hx2 : 0 < 1 + u * x := one_add_mul_pos hu0 hu1 (by linarith)
  have e1 : Complex.log (1 + (x : ℂ)) = (Real.log (1 + x) : ℝ) := by
    rw [Complex.ofReal_log hx1.le]; push_cast; rfl
  have e2 : Complex.log (1 + (u : ℂ) * x) = (Real.log (1 + u * x) : ℝ) := by
    rw [Complex.ofReal_log hx2.le]; push_cast; rfl
  have h1 : (ec q u x ^ n)⁻¹ * gd q u x = ((((Real.exp (-((q - 1) * (Real.log (1 + x) -
      Real.log (1 + u * x)))) * (kappa q u)⁻¹) ^ n)⁻¹ *
      (1 - (q - 1) * ((1 - u) * x / ((1 + x) * (1 + u * x)))) : ℝ) : ℂ) := by
    rw [ec, lam, e1, e2, gd]
    push_cast
    rfl
  rw [Phi, h1, Complex.im_mul_ofReal, hre, zero_mul]

/-- `ξ^(-n-1) Φ_n = g (κ/f)^n f'/f` in terms of `hc = f/κ`. -/
lemma Phi_eq (hu0 : 0 < u) (g : ℂ → ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z ^ (n + 1))⁻¹ * Phi q u g n z = g z * ((hc q u z ^ (n + 1))⁻¹ * (ec q u z * gd q u z)) := by
  have h1 := ec_ne (q := q) hu0 z
  rw [Phi, hc, mul_pow]
  field_simp
  ring

/-! ## The coefficient `[t^n] g(ξ(t))` as a coefficient of `Φ_n` -/

/-- An expansion of `G` in powers of `f/κ`, integrated over a small circle. -/
lemma circle_expansion (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) (c : ℕ → ℂ) {E G : ℂ → ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hE : ∀ z ∈ Metric.closedBall (0 : ℂ) ε, DifferentiableAt ℂ E (hc q u z))
    (hexp : ∀ z ∈ Metric.closedBall (0 : ℂ) ε, G z =
      (∑ i ∈ Finset.range (n + 1), c i * hc q u z ^ i) + hc q u z ^ (n + 1) * E (hc q u z)) :
    (∮ z in C(0, ε), G z * ((hc q u z ^ (n + 1))⁻¹ * (ec q u z * gd q u z))) = c n * (2 * π * I) := by
  have hsub := closedBall_subset_dom (u := u) hu1 hε1
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) ε, z ∈ dom u ∧ z ≠ 0 := fun z hz =>
    ⟨hsub (Metric.sphere_subset_closedBall hz), by
      rintro rfl
      simp at hz
      exact hε0.ne hz⟩
  have hint : EqOn (fun z => G z * ((hc q u z ^ (n + 1))⁻¹ * (ec q u z * gd q u z))) (fun z =>
      (∑ i ∈ Finset.range (n + 1), c i * ((hc q u z ^ (n - i + 1))⁻¹ * (ec q u z * gd q u z))) +
        E (hc q u z) * (ec q u z * gd q u z)) (Metric.sphere (0 : ℂ) ε) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hsph z hz
    have hne : hc q u z ≠ 0 := mul_ne_zero h2 (ec_ne hu0 z)
    show G z * _ = _
    rw [hexp z (Metric.sphere_subset_closedBall hz), sum_mul_inv_pow n c hne]
  have hcont1 : ∀ m : ℕ, ContinuousOn (fun z => (hc q u z ^ (m + 1))⁻¹ * (ec q u z * gd q u z))
      (Metric.sphere (0 : ℂ) ε) := by
    intro m z hz
    obtain ⟨h1, h2⟩ := hsph z hz
    have hne : hc q u z ≠ 0 := mul_ne_zero h2 (ec_ne hu0 z)
    have c1 := (hasDerivAt_hc (q := q) hu0 hu1 h1).continuousAt
    have c2 := (differentiableAt_ec (q := q) hu0 hu1 h1).continuousAt
    have c3 := (differentiableAt_gd (q := q) hu0 hu1 h1).continuousAt
    exact (((c1.pow _).inv₀ (pow_ne_zero _ hne)).mul (c2.mul c3)).continuousWithinAt
  have hdiff : ∀ z ∈ Metric.closedBall (0 : ℂ) ε,
      DifferentiableAt ℂ (fun z => E (hc q u z) * (ec q u z * gd q u z)) z := by
    intro z hz
    have h1 := hsub hz
    have d1 : DifferentiableAt ℂ (fun z => E (hc q u z)) z :=
      DifferentiableAt.comp (g := E) (f := hc q u) z (hE z hz)
        (hasDerivAt_hc hu0 hu1 h1).differentiableAt
    exact d1.mul ((differentiableAt_ec hu0 hu1 h1).mul (differentiableAt_gd hu0 hu1 h1))
  have hzero : (∮ z in C(0, ε), E (hc q u z) * (ec q u z * gd q u z)) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hε0.le (s := ∅)
      countable_empty (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
      (fun z hz => hdiff z (Metric.ball_subset_closedBall hz.1))
  rw [circleIntegral.integral_congr hε0.le hint]
  have i1 : ∀ i ∈ Finset.range (n + 1), CircleIntegrable
      (fun z => c i * ((hc q u z ^ (n - i + 1))⁻¹ * (ec q u z * gd q u z))) 0 ε := fun i _ =>
    ContinuousOn.circleIntegrable hε0.le (continuousOn_const.mul (hcont1 (n - i)))
  have i2 : CircleIntegrable (fun z => ∑ i ∈ Finset.range (n + 1),
      c i * ((hc q u z ^ (n - i + 1))⁻¹ * (ec q u z * gd q u z))) 0 ε :=
    ContinuousOn.circleIntegrable hε0.le
      (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hcont1 (n - i)))
  have i3 : CircleIntegrable (fun z => E (hc q u z) * (ec q u z * gd q u z)) 0 ε :=
    ContinuousOn.circleIntegrable hε0.le fun z hz =>
      (hdiff z (Metric.sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  rw [circleIntegral.integral_add i2 i3, hzero, add_zero, circleIntegral.integral_fun_sum i1,
    Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, circleIntegral.integral_const_mul,
    circle_hc hu0 hu1 _ hε0 hε1, Nat.sub_self, ite_eq_left rfl]
  intro i hi
  have hi' := Finset.mem_range.1 hi
  rw [circleIntegral.integral_const_mul, circle_hc hu0 hu1 _ hε0 hε1, ite_eq_right (by omega), mul_zero]

/-- Lagrange inversion for every `g`, Eq. (3.20): `[t^n] g(ξ(t)) = [ξ^n] Φ_n(ξ)`. -/
theorem tcoeff_comp_cavity (hu0 : 0 < u) (hu1 : u < 1) {ξ g : ℂ → ℂ} (hξ : IsCavity q u ξ) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) : tcoeff (fun t => g (ξ t)) n = tcoeff (Phi q u g n) n := by
  have hξa := hξ.analyticAt hu0 hu1
  have hF : AnalyticAt ℂ (fun t => g (ξ t)) 0 :=
    AnalyticAt.comp (g := g) (f := ξ) (by rw [hξ.zero]; exact hg) hξa
  obtain ⟨X, -, -, hX⟩ := exists_inverse (q := q) hu0 hu1
  have hcont : Tendsto (hc q u) (𝓝 0) (𝓝 0) := by
    have := (hasDerivAt_hc (q := q) hu0 hu1 (zero_mem_dom hu1)).continuousAt.tendsto
    rwa [hc_zero] at this
  have hinv : ∀ᶠ z in 𝓝 (0 : ℂ), ξ (hc q u z) = z := by
    filter_upwards [hX, hcont.eventually (hξ.eventuallyEq_inverse hu0 hu1 hX)] with z h1 h2
    rw [h2, h1]
  obtain ⟨E, hE, hT⟩ := hF.exists_eq_sum_add_pow_mul (n + 1)
  have hE' : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ E (hc q u z) :=
    hcont.eventually (analyticAt_iff_eventually_differentiableAt.1 hE)
  have hgd : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ g z := analyticAt_iff_eventually_differentiableAt.1 hg
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hinv.and hE').and hgd)
  obtain ⟨ε, hε0, hε⟩ := exists_between (lt_min hδ one_pos)
  have hsubδ : Metric.closedBall (0 : ℂ) ε ⊆ Metric.ball 0 δ :=
    Metric.closedBall_subset_ball (hε.trans_le (min_le_left _ _))
  have hε1 : ε < 1 := hε.trans_le (min_le_right _ _)
  have hsub := closedBall_subset_dom (u := u) hu1 hε1
  have h1 := circle_expansion (G := g) hu0 hu1 n (tcoeff fun t => g (ξ t)) hε0 hε1
    (fun z hz => (hball z (hsubδ hz)).1.2) (fun z hz => by
      have h3 := hT (hc q u z)
      rw [(hball z (hsubδ hz)).1.1] at h3
      rw [h3, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, tcoeff]
      ring)
  have hΦd : DifferentiableOn ℂ (Phi q u g n) (Metric.closedBall 0 ε) := fun z hz => by
    have h2 := hsub hz
    exact ((hball z (hsubδ hz)).2.mul ((((differentiableAt_ec hu0 hu1 h2).pow n).inv
      (pow_ne_zero n (ec_ne hu0 z))).mul (differentiableAt_gd hu0 hu1 h2))).differentiableWithinAt
  have h4 := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := 0) hε0 n hΦd
  have h5 : (∮ z in C(0, ε), (1 / (z - 0) ^ (n + 1)) • Phi q u g n z) =
      ∮ z in C(0, ε), g z * ((hc q u z ^ (n + 1))⁻¹ * (ec q u z * gd q u z)) := by
    refine circleIntegral.integral_congr hε0.le fun z hz => ?_
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
      exact hε0.ne hz
    show (1 / (z - 0) ^ (n + 1)) • Phi q u g n z = _
    rw [sub_zero, smul_eq_mul, one_div, Phi_eq hu0 g n hz0]
  rw [h5, h1, smul_eq_mul] at h4
  have h6 : tcoeff (fun t => g (ξ t)) n * (2 * π * I) = tcoeff (Phi q u g n) n * (2 * π * I) := by
    rw [h4, tcoeff]
    ring
  exact mul_right_cancel₀ two_pi_I_ne_zero h6

/-! ## The domain `D` and its closure -/

/-- `r(θ)` on the closed interval `[0, π]`, with `r(0) = x_-` as in Lemma 2 (c); `r(π) = 1` is `rr_pi`. -/
noncomputable def rE (q u θ : ℝ) : ℝ := if θ = 0 then xm q u else rr q u θ

/-- The interior of the contour, Eq. (3.15): `D = {s e^{iθ} : 0 ≤ s < r(|θ|), -π ≤ θ ≤ π}`. -/
def Dom (q u : ℝ) : Set ℂ :=
  {z | ∃ s θ : ℝ, 0 ≤ s ∧ s < rE q u |θ| ∧ -π ≤ θ ∧ θ ≤ π ∧ z = s * Complex.exp (θ * I)}

lemma rr_pi (hq : 2 < q) (hu1 : u < 1) : rr q u π = 1 := by
  have hs := (sin_phi_pos hq Real.pi_pos le_rfl).ne'
  have hAπ : Aa q u π = 1 + u := by
    unfold Aa
    rw [Real.sin_pi_sub, add_comm π, Real.sin_add_pi]
    field_simp
    ring
  unfold rr
  rw [hAπ, show (1 + u) ^ 2 - 4 * u = (1 - u) ^ 2 by ring, Real.sqrt_sq (by linarith),
    show 1 + u + (1 - u) = 2 by ring]
  norm_num

/-- Every radius of `D`, with its end point, lies in the closure of `D`. -/
lemma radius_mem_closure {θ : ℝ} (hr : 0 < rE q u |θ|) (h1 : -π ≤ θ) (h2 : θ ≤ π) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (σ : ℂ) * (rE q u |θ| * Complex.exp (θ * I)) ∈ closure (Dom q u) := by
  have h3 : ∀ s ∈ Ico (0 : ℝ) 1, (s : ℂ) * (rE q u |θ| * Complex.exp (θ * I)) ∈ Dom q u := by
    intro s hs
    refine ⟨s * rE q u |θ|, θ, mul_nonneg hs.1 hr.le, ?_, h1, h2, ?_⟩
    · nlinarith [hs.2]
    · push_cast; ring
  rcases hσ.2.eq_or_lt with h | h
  · subst h
    have h4 : Tendsto (fun s : ℝ => (s : ℂ) * (rE q u |θ| * Complex.exp (θ * I))) (𝓝[<] 1)
        (𝓝 (((1 : ℝ) : ℂ) * (rE q u |θ| * Complex.exp (θ * I)))) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h4 ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    exact h3 s ⟨hs.1.le, hs.2⟩
  · exact subset_closure (h3 σ ⟨hσ.1, h⟩)

lemma arc_mem_closure (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) : (σ : ℂ) * arc q u θ ∈ closure (Dom q u) := by
  have h1 : rE q u |θ| = rr q u θ := by rw [abs_of_pos hθ.1, rE, ite_eq_right hθ.1.ne']
  have h2 := radius_mem_closure (q := q) (u := u) (θ := θ) (by rw [h1]; exact (rr_props hq hu0 hu hθ.1 hθ.2).1)
    (by linarith [hθ.1, Real.pi_pos]) hθ.2.le hσ
  rwa [h1] at h2

lemma xm_mem_closure (hq : 2 < q) (hu : u ≤ uc q) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (σ : ℂ) * (xm q u : ℂ) ∈ closure (Dom q u) := by
  have h1 : rE q u |0| = xm q u := by simp [rE]
  have h2 := radius_mem_closure (q := q) (u := u) (θ := 0) (by rw [h1]; exact xm_pos hq hu)
    (by linarith [Real.pi_pos]) Real.pi_pos.le hσ
  rw [h1] at h2
  simpa using h2

lemma neg_one_mem_closure (hq : 2 < q) (hu1 : u < 1) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (σ : ℂ) * (-1 : ℂ) ∈ closure (Dom q u) := by
  have h1 : rE q u |π| = 1 := by
    rw [abs_of_pos Real.pi_pos, rE, ite_eq_right Real.pi_pos.ne', rr_pi hq hu1]
  have h2 := radius_mem_closure (q := q) (u := u) (θ := π) (by rw [h1]; exact one_pos)
    (by linarith [Real.pi_pos]) le_rfl hσ
  rw [h1, Complex.exp_pi_mul_I] at h2
  simpa using h2

/-! ## The domain on which the integrand is analytic -/

lemma isOpen_forall_smul {U : Set ℂ} (hU : IsOpen U) :
    IsOpen {z : ℂ | ∀ σ ∈ Icc (0 : ℝ) 1, (σ : ℂ) * z ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hn : IsOpen {p : ℝ × ℂ | (p.1 : ℂ) * p.2 ∈ U} := hU.preimage (by fun_prop)
  obtain ⟨a, b, -, hb, ha, hzb, hab⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (isCompact_singleton (x := z)) hn (by
      rintro ⟨σ, w⟩ ⟨h1, h2⟩
      rw [mem_singleton_iff] at h2
      show (σ : ℂ) * w ∈ U
      rw [show w = z from h2]
      exact hz σ h1)
  filter_upwards [hb.mem_nhds (hzb rfl)] with w hw σ hσ
  exact hab (show (σ, w) ∈ a ×ˢ b from ⟨ha hσ, hw⟩)

/-- The points outside the cut `(-∞, -1]` such that `g` is analytic on the segment from `0`. -/
def starDom (g : ℂ → ℂ) : Set ℂ := {z | 1 + z ∈ slitPlane ∧ ∀ σ ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g (σ * z)}

lemma isOpen_starDom (g : ℂ → ℂ) : IsOpen (starDom g) :=
  (isOpen_slitPlane.preimage (continuous_const.add continuous_id)).inter
    (isOpen_forall_smul (isOpen_analyticAt ℂ g))

lemma starZero_starDom (g : ℂ → ℂ) : StarZero (starDom g) := by
  intro z hz σ hσ
  refine ⟨one_add_smul_mem hz.1 hσ, fun τ hτ => ?_⟩
  have h1 := hz.2 (τ * σ) ⟨mul_nonneg hτ.1 hσ.1, by nlinarith [hτ.1, hτ.2, hσ.1, hσ.2]⟩
  rw [← mul_assoc]
  push_cast at h1
  exact h1

lemma analyticAt_of_starDom {g : ℂ → ℂ} {z : ℂ} (hz : z ∈ starDom g) : AnalyticAt ℂ g z := by
  simpa using hz.2 1 ⟨zero_le_one, le_rfl⟩

lemma Phi_differentiableOn (hu0 : 0 < u) (hu1 : u < 1) (g : ℂ → ℂ) (n : ℕ) :
    DifferentiableOn ℂ (Phi q u g n) (starDom g) := fun z hz =>
  ((analyticAt_of_starDom hz).differentiableAt.mul ((((differentiableAt_ec' hu0 hu1 hz.1).pow n).inv
    (pow_ne_zero n (ec_ne hu0 z))).mul (differentiableAt_gd' hu0 hu1 hz.1))).differentiableWithinAt

/-! ## Bounds near `ξ = -1` -/

lemma gd_eq (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (hz : 1 + z ∈ slitPlane) :
    gd q u z = (1 + z)⁻¹ * (Qc q u z / (1 + u * z)) := by
  have n1 := slitPlane_ne_zero hz
  have n2 := slitPlane_ne_zero (one_add_u_mem_of hu0 hu1 hz)
  have n3 : 1 + z * (u : ℂ) ≠ 0 := by rwa [mul_comm]
  rw [gd, Qc]
  field_simp
  ring

/-- For `n ≥ 1` the factor `(κ/f)^n / (1 + ξ)` is bounded near `ξ = -1`, because `n σ ≥ 1`. -/
lemma ec_bound (hq : 2 < q) (hu0 : 0 < u) (hu1 : u < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C, ∀ᶠ z in 𝓝 (-1 : ℂ), 1 + z ∈ slitPlane → ‖(ec q u z ^ n)⁻¹ * (1 + z)⁻¹‖ ≤ C := by
  have hc1 : ContinuousAt (fun z : ℂ => kappa q u ^ n * Real.exp (-(n * (q - 1) * Real.log ‖1 + u * z‖))) (-1) := by
    have h1 : ContinuousAt (fun z : ℂ => ‖1 + u * z‖) (-1) := by fun_prop
    have h2 : ‖1 + (u : ℂ) * (-1)‖ ≠ 0 := by
      have : (1 : ℂ) + u * -1 = ((1 - u : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, norm_ne_zero_iff]
      linarith
    exact continuousAt_const.mul ((continuousAt_const.mul (h1.log h2)).neg.rexp)
  have h3 : ∀ᶠ z in 𝓝 (-1 : ℂ), ‖1 + z‖ < 1 := by
    have : ContinuousAt (fun z : ℂ => ‖1 + z‖) (-1) := by fun_prop
    exact this.eventually_lt_const (by simp)
  refine ⟨kappa q u ^ n * Real.exp (-(n * (q - 1) * Real.log ‖1 + (u : ℂ) * (-1)‖)) + 1, ?_⟩
  filter_upwards [hc1.eventually_lt_const (lt_add_one _), h3] with z hz1 hz2 hz3
  have hk := kappa_pos (q := q) hu0
  have n1 : 0 < ‖1 + z‖ := norm_pos_iff.2 (slitPlane_ne_zero hz3)
  have h4 : ‖ec q u z‖ = Real.exp (-((q - 1) * (Real.log ‖1 + z‖ - Real.log ‖1 + u * z‖)) -
      Real.log (kappa q u)) := by
    have h5 : (-((q - 1) * lam u z) : ℂ).re = -((q - 1) * (Real.log ‖1 + z‖ - Real.log ‖1 + u * z‖)) := by
      have : (-((q - 1) * lam u z) : ℂ) = ((-(q - 1) : ℝ) : ℂ) * lam u z := by push_cast; ring
      rw [this, Complex.re_ofReal_mul, lam, sub_re, Complex.log_re, Complex.log_re]
      ring
    rw [ec, norm_mul, Complex.norm_exp, h5, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk, Real.exp_sub, Real.exp_log hk, div_eq_mul_inv]
  have e1 : ‖(ec q u z ^ n)⁻¹ * (1 + z)⁻¹‖ = Real.exp (n * Real.log (kappa q u) +
      n * (q - 1) * (Real.log ‖1 + z‖ - Real.log ‖1 + u * z‖) - Real.log ‖1 + z‖) := by
    rw [norm_mul, norm_inv, norm_inv, norm_pow, h4, ← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_sub,
      Real.exp_log n1, div_eq_mul_inv]
    congr 2
    ring
  have e2 : Real.exp (n * Real.log (kappa q u) + n * (q - 1) * (Real.log ‖1 + z‖ - Real.log ‖1 + u * z‖) -
      Real.log ‖1 + z‖) ≤ kappa q u ^ n * Real.exp (-(n * (q - 1) * Real.log ‖1 + u * z‖)) := by
    rw [← Real.exp_log (pow_pos hk n), ← Real.exp_add, Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have h6 : Real.log ‖1 + z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hz2.le
    have h7 : (1 : ℝ) ≤ n * (q - 1) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h7) (neg_nonneg.2 h6)]
  rw [e1]
  exact e2.trans hz1.le

lemma Phi_bound (hq : 2 < q) (hu0 : 0 < u) (hu1 : u < 1) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (-1)) {n : ℕ}
    (hn : 1 ≤ n ∨ g (-1) = 0) : ∃ C, ∀ᶠ z in 𝓝 (-1 : ℂ), 1 + z ∈ slitPlane → ‖Phi q u g n z‖ ≤ C := by
  have hk : ContinuousAt (fun z : ℂ => Qc q u z / (1 + u * z)) (-1) := by
    refine (differentiable_Qc _).continuousAt.div (by fun_prop) ?_
    have : (1 : ℂ) + u * -1 = ((1 - u : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_ne_zero]
    linarith
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · -- `n = 0`, `g(-1) = 0`
    have hg1 : g (-1) = 0 := by
      rcases hn with h | h
      · omega
      · exact h
    have hd : ContinuousAt (dslope g (-1)) (-1) := (hg.dslope (-1)).continuousAt
    refine ⟨‖dslope g (-1) (-1) * (Qc q u (-1) / (1 + u * (-1)))‖ + 1, ?_⟩
    filter_upwards [(hd.mul hk).norm.eventually_lt_const (lt_add_one _)] with z hz1 hz2
    have n1 := slitPlane_ne_zero hz2
    have h1 : g z = (1 + z) * dslope g (-1) z := by
      have := sub_smul_dslope_of_zero hg1 z
      rw [← this, smul_eq_mul]
      ring
    have h2 : Phi q u g n z = dslope g (-1) z * (Qc q u z / (1 + u * z)) := by
      rw [Phi, h0, pow_zero, inv_one, one_mul, gd_eq hu0 hu1 hz2, h1]
      field_simp
    rw [h2]
    exact hz1.le
  · obtain ⟨C, hC⟩ := ec_bound hq hu0 hu1 h0
    refine ⟨|C| * (‖g (-1) * (Qc q u (-1) / (1 + u * (-1)))‖ + 1), ?_⟩
    filter_upwards [hC, (hg.continuousAt.mul hk).norm.eventually_lt_const (lt_add_one _)] with z hz1 hz2 hz3
    have h2 : Phi q u g n z = ((ec q u z ^ n)⁻¹ * (1 + z)⁻¹) * (g z * (Qc q u z / (1 + u * z))) := by
      rw [Phi, gd_eq hu0 hu1 hz3]
      ring
    rw [h2, norm_mul]
    exact mul_le_mul ((hz1 hz3).trans (le_abs_self C)) hz2.le (norm_nonneg _) (abs_nonneg C)

/-! ## Integrability over the arc -/

/-- A non-negative derivative of a function with limits at the end points is integrable. -/
lemma integrable_of_primitive_nonneg {M w : ℝ → ℝ} {c d : ℝ} (hder : ∀ θ ∈ Ioo 0 π, HasDerivAt M (w θ) θ)
    (hpos : ∀ θ ∈ Ioo 0 π, 0 ≤ w θ) (hlim0 : Tendsto M (𝓝[>] 0) (𝓝 c)) (hlimπ : Tendsto M (𝓝[<] π) (𝓝 d)) :
    IntervalIntegrable w volume 0 π := by
  have hcM : ContinuousOn M (Ioo 0 π) := fun θ hθ => (hder θ hθ).continuousAt.continuousWithinAt
  have hcE := continuousOn_Icc_extendFrom_Ioo hcM hlim0 hlimπ
  have hdE : ∀ θ ∈ Ioo 0 π, HasDerivAt (extendFrom (Ioo 0 π) M) (w θ) θ := by
    intro θ hθ
    refine (hder θ hθ).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with x hx
    exact extendFrom_extends hcM x hx
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  exact intervalIntegral.integrableOn_deriv_of_nonneg hcE hdE hpos

lemma differentiableAt_tau (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    DifferentiableAt ℝ (tau q u) θ := by
  obtain ⟨v, d, -, -, -, hell⟩ := arc_deriv hq hu0 hu hθ.1 hθ.2
  have h1 : HasDerivAt (tau q u) (Real.exp (ell q u θ) * d / kappa q u) θ := hell.exp.div_const _
  exact h1.differentiableAt

/-- `τ^(-ε) τ'/τ` is integrable over the arc for every `ε > 0`. -/
lemma tau_rpow_integrable (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable (fun θ => tau q u θ ^ (-ε) * (deriv (tau q u) θ / tau q u θ)) volume 0 π := by
  refine integrable_of_primitive_nonneg (M := fun θ => -(1 / ε) * tau q u θ ^ (-ε))
    (c := -(1 / ε) * tsp q u ^ (-ε)) (d := -(1 / ε) * 0) ?_ ?_ ?_ ?_
  · intro θ hθ
    have h1 := (differentiableAt_tau hq hu0 hu hθ).hasDerivAt
    have hτ := tau_pos (q := q) hu0 θ
    refine ((h1.rpow_const (p := -ε) (Or.inl hτ.ne')).const_mul (-(1 / ε))).congr_deriv ?_
    rw [Real.rpow_sub_one hτ.ne']
    field_simp
  · intro θ hθ
    have h1 := deriv_tau_pos hq hu0 hu hθ.1 hθ.2
    have h2 := Real.rpow_pos_of_pos (tau_pos (q := q) hu0 θ) (-ε)
    positivity
  · exact ((tau_tendsto_zero hq hu0 hu).rpow_const (Or.inl (tsp_pos hq hu0 hu).ne')).const_mul _
  · exact ((tendsto_rpow_neg_atTop hε).comp (tau_tendsto_pi hq hu0 hu)).const_mul _

/-- A derivative that is bounded by `C τ^(-ε) τ'/τ` is integrable over the arc. -/
lemma integrable_of_bound (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {M W : ℝ → ℝ} {C ε : ℝ} (hε : 0 < ε)
    (hder : ∀ θ ∈ Ioo 0 π, HasDerivAt M (W θ) θ)
    (hb : ∀ θ ∈ Ioo 0 π, |W θ| ≤ C * (tau q u θ ^ (-ε) * (deriv (tau q u) θ / tau q u θ))) :
    IntervalIntegrable W volume 0 π := by
  have hset : (volume : Measure ℝ).restrict (uIoc 0 π) = volume.restrict (Ioo 0 π) := by
    rw [uIoc_of_le Real.pi_pos.le]
    exact (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
  refine ((tau_rpow_integrable hq hu0 hu hε).const_mul C).mono_fun' ?_ ?_
  · rw [hset]
    refine (measurable_deriv M).aestronglyMeasurable.congr ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun θ hθ => (hder θ hθ).deriv)
  · rw [hset]
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun θ hθ => ?_)
    show ‖W θ‖ ≤ _
    rw [Real.norm_eq_abs]
    exact hb θ hθ

/-- A continuous function on `(0, π)` with limits at the end points is bounded. -/
lemma bounded_of_limits {F : ℝ → ℂ} {a b : ℂ} (hc : ContinuousOn F (Ioo 0 π)) (h0 : Tendsto F (𝓝[>] 0) (𝓝 a))
    (hπ : Tendsto F (𝓝[<] π) (𝓝 b)) : ∃ C, 0 ≤ C ∧ ∀ θ ∈ Ioo 0 π, ‖F θ‖ ≤ C := by
  have hcE := continuousOn_Icc_extendFrom_Ioo hc h0 hπ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcE
  refine ⟨|C|, abs_nonneg C, fun θ hθ => ?_⟩
  have h1 := hC θ (Ioo_subset_Icc_self hθ)
  rw [extendFrom_extends hc θ hθ] at h1
  exact h1.trans (le_abs_self C)

/-! ## The arc -/

lemma hasDerivAt_arc (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {v : ℂ}
    (hv : HasDerivAt (zet q u) v θ) : HasDerivAt (arc q u) (arc q u θ * v) θ := by
  have h1 := hv.cexp
  rw [exp_zet_eq_arc hq hu0 hu hθ.1 hθ.2] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with x hx
  exact (exp_zet_eq_arc hq hu0 hu hx.1 hx.2).symm

lemma continuousOn_arc (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) : ContinuousOn (arc q u) (Ioo 0 π) := by
  intro θ hθ
  obtain ⟨v, d, hv, -, -, -⟩ := arc_deriv hq hu0 hu hθ.1 hθ.2
  exact (hasDerivAt_arc hq hu0 hu hθ hv).continuousAt.continuousWithinAt

lemma arc_tendsto_zero (hq : 2 < q) (hu : u ≤ uc q) : Tendsto (arc q u) (𝓝[>] 0) (𝓝 (xm q u : ℂ)) := by
  have h1 : Tendsto (fun θ => ((rr q u θ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (xm q u : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (rr_tendsto_zero hq hu)
  have h2 : Tendsto (fun θ : ℝ => Complex.exp (θ * I)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun θ : ℝ => Complex.exp (θ * I)) (𝓝 0) (𝓝 (Complex.exp (((0 : ℝ) : ℂ) * I))) :=
      Continuous.tendsto (by fun_prop) 0
    rw [ofReal_zero, zero_mul, Complex.exp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h1.mul h2
  rw [mul_one] at h3
  exact h3

lemma arc_tendsto_pi (hq : 2 < q) (hu1 : u < 1) : Tendsto (arc q u) (𝓝[<] π) (𝓝 (-1)) := by
  have h1 : Tendsto (fun θ => ((rr q u θ : ℝ) : ℂ)) (𝓝[<] π) (𝓝 ((1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (rr_tendsto_pi hq hu1)
  have h2 : Tendsto (fun θ : ℝ => Complex.exp (θ * I)) (𝓝[<] π) (𝓝 (-1)) := by
    have : Tendsto (fun θ : ℝ => Complex.exp (θ * I)) (𝓝 π) (𝓝 (Complex.exp ((π : ℂ) * I))) :=
      Continuous.tendsto (by fun_prop) π
    rw [Complex.exp_pi_mul_I] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h1.mul h2
  rw [ofReal_one, one_mul] at h3
  exact h3

lemma arc_im_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : 0 < (arc q u θ).im := by
  rw [← exp_zet_eq_arc hq hu0 hu hθ.1 hθ.2, (exp_zet hq hu0 hu hθ.1 hθ.2).2]
  exact mul_pos (rr_props hq hu0 hu hθ.1 hθ.2).1 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

lemma arg_arc (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : Complex.arg (arc q u θ) = θ := by
  rw [arc, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I (rr_props hq hu0 hu hθ.1 hθ.2).1
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩

lemma norm_arc (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : ‖arc q u θ‖ = rr q u θ := by
  rw [arc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (rr_props hq hu0 hu hθ.1 hθ.2).1]

/-- On the arc `f/κ = τ`. -/
lemma hc_arc (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    hc q u (arc q u θ) = ((tau q u θ : ℝ) : ℂ) := by
  have hk : (kappa q u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (kappa_pos hu0).ne'
  have h1 := exp_gl (q := q) hu0 (zet q u θ)
  rw [gl_zet hq hu0 hu hθ.1 hθ.2, exp_zet_eq_arc hq hu0 hu hθ.1 hθ.2] at h1
  rw [tau, Complex.ofReal_div, Complex.ofReal_exp, h1, mul_div_cancel_left₀ _ hk]

/-- `|1 + ξ(θ)| ≤ C τ(θ)^(-1/σ)` on the arc. -/
lemma one_add_arc_bound (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    ∃ C, 0 ≤ C ∧ ∀ θ ∈ Ioo 0 π, ‖1 + arc q u θ‖ ≤ C * tau q u θ ^ (-(1 / (q - 1))) := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hσ : 0 < q - 1 := by linarith
  have hk := kappa_pos (q := q) hu0
  have hs := Real.sqrt_pos.2 hu0
  refine ⟨Real.exp ((Real.log (1 / √u) - Real.log (kappa q u)) / (q - 1) + Real.log 2), (Real.exp_pos _).le,
    fun θ hθ => ?_⟩
  have hmem := exp_zet_mem_dom hq hu0 hu hθ.1 hθ.2
  rw [exp_zet_eq_arc hq hu0 hu hθ.1 hθ.2] at hmem
  have hc := hc_arc hq hu0 hu hθ
  have hτ := tau_pos (q := q) hu0 θ
  have hr := (rr_props hq hu0 hu hθ.1 hθ.2).1
  have hr2 : rr q u θ < 1 / √u := ((lemma_2 hq hu0 hu).2.1 θ hθ).2.2.1
  have hn := norm_arc hq hu0 hu hθ
  set z := arc q u θ with hz
  have n1 : 0 < ‖1 + z‖ := norm_pos_iff.2 (slitPlane_ne_zero hmem.2)
  have n2 : 0 < ‖1 + u * z‖ := norm_pos_iff.2 (one_add_u_ne hu0 hu1 hmem.1.le)
  have h1 : tau q u θ = ‖z‖ * (Real.exp (-((q - 1) * (Real.log ‖1 + z‖ - Real.log ‖1 + u * z‖))) * (kappa q u)⁻¹) := by
    have h5 : (-((q - 1) * lam u z) : ℂ).re = -((q - 1) * (Real.log ‖1 + z‖ - Real.log ‖1 + u * z‖)) := by
      have : (-((q - 1) * lam u z) : ℂ) = ((-(q - 1) : ℝ) : ℂ) * lam u z := by push_cast; ring
      rw [this, Complex.re_ofReal_mul, lam, sub_re, Complex.log_re, Complex.log_re]
      ring
    have h6 := congrArg norm hc
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, Bethe.hc, ec, norm_mul, norm_mul, Complex.norm_exp, h5,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk] at h6
    exact h6.symm
  have hz0 : 0 < ‖z‖ := by rw [hn]; exact hr
  have h2 : Real.log (tau q u θ) = Real.log ‖z‖ - (q - 1) * (Real.log ‖1 + z‖ - Real.log ‖1 + u * z‖) -
      Real.log (kappa q u) := by
    rw [h1, Real.log_mul hz0.ne' (mul_pos (Real.exp_pos _) (inv_pos.2 hk)).ne',
      Real.log_mul (Real.exp_pos _).ne' (inv_pos.2 hk).ne', Real.log_exp, Real.log_inv]
    ring
  have h3 : ‖1 + z‖ = Real.exp ((Real.log ‖z‖ - Real.log (kappa q u)) / (q - 1) + Real.log ‖1 + u * z‖) *
      tau q u θ ^ (-(1 / (q - 1))) := by
    rw [Real.rpow_def_of_pos hτ, ← Real.exp_add, h2]
    nth_rw 1 [← Real.exp_log n1]
    congr 1
    field_simp
    ring
  have h4 : ‖1 + u * z‖ ≤ 2 := by
    have h5 : ‖(u : ℂ) * z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, hn]
      have h6 : u * rr q u θ ≤ u * (1 / √u) := mul_le_mul_of_nonneg_left hr2.le hu0.le
      have h7 : u * (1 / √u) = √u := by
        nth_rw 1 [← Real.mul_self_sqrt hu0.le]
        field_simp
      have h8 : √u ≤ 1 := Real.sqrt_le_one.2 hu1.le
      linarith
    calc ‖1 + (u : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(u : ℂ) * z‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (by simp) h5
      _ = 2 := by norm_num
  rw [h3]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (add_le_add ?_ (Real.log_le_log n2 h4)))
    (Real.rpow_nonneg hτ.le _)
  have h9 : Real.log ‖z‖ ≤ Real.log (1 / √u) := Real.log_le_log hz0 (by rw [hn]; exact hr2.le)
  exact div_le_div_of_nonneg_right (by linarith) hσ.le

/-! ## Lemma 3 -/

/-- **Lemma 3 for analytic functions.** Let `0 < u ≤ u_c`, and let `g` be real on the real axis and analytic at every point of the closure
of `D`. If `n ≥ 1`, or if `g(-1) = 0`, the coefficient of `t^n` in `g(ξ(t))` is
`(1/π) ∫_0^π Im g(ξ(θ)) τ(θ)^(-n) τ'(θ)/τ(θ) dθ`, and the integral converges absolutely. -/
theorem arc_integral (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {g : ℂ → ℂ}
    (hg : ∀ z ∈ closure (Dom q u), AnalyticAt ℂ g z) (hre : ∀ x : ℝ, (g x).im = 0) {n : ℕ}
    (hn : 1 ≤ n ∨ g (-1) = 0) {ξ : ℂ → ℂ} (hξ : IsCavity q u ξ) :
    IntervalIntegrable (fun θ => (g (arc q u θ)).im * (tau q u θ ^ n)⁻¹ * (deriv (tau q u) θ / tau q u θ))
        volume 0 π ∧
      tcoeff (fun t => g (ξ t)) n = ((1 / π * ∫ θ in (0 : ℝ)..π, (g (arc q u θ)).im * (tau q u θ ^ n)⁻¹ *
        (deriv (tau q u) θ / tau q u θ) : ℝ) : ℂ) := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hmid : π / 2 ∈ Ioo 0 π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hg0 : AnalyticAt ℂ g 0 := by
    have := hg _ (arc_mem_closure hq hu0 hu hmid h01)
    simpa using this
  have hgm1 : AnalyticAt ℂ g (-1) := by
    have := hg _ (neg_one_mem_closure hq hu1 h11)
    simpa using this
  have hgx : AnalyticAt ℂ g (xm q u : ℂ) := by
    have := hg _ (xm_mem_closure hq hu h11)
    simpa using this
  have hga : ∀ θ ∈ Ioo 0 π, AnalyticAt ℂ g (arc q u θ) := fun θ hθ => by
    have := hg _ (arc_mem_closure hq hu0 hu hθ h11)
    simpa using this
  have hslit : ∀ θ ∈ Ioo 0 π, 1 + arc q u θ ∈ slitPlane := fun θ hθ => by
    rw [← exp_zet_eq_arc hq hu0 hu hθ.1 hθ.2]
    exact (exp_zet_mem_dom hq hu0 hu hθ.1 hθ.2).2
  have hV0 : (0 : ℂ) ∈ starDom g := ⟨by simp, fun σ _ => by simpa using hg0⟩
  have hx := xm_pos hq hu
  have hxV : (xm q u : ℂ) ∈ starDom g :=
    ⟨by left; simp; linarith, fun σ hσ => hg _ (xm_mem_closure hq hu hσ)⟩
  have hV1 : ∀ᶠ z in 𝓝 (-1 : ℂ), 1 + z ∈ slitPlane → z ∈ starDom g := by
    have h1 := (isOpen_forall_smul (isOpen_analyticAt ℂ g)).mem_nhds
      (show (-1 : ℂ) ∈ {z : ℂ | ∀ σ ∈ Icc (0 : ℝ) 1, (σ : ℂ) * z ∈ {x | AnalyticAt ℂ g x}} from
        fun σ hσ => hg _ (neg_one_mem_closure hq hu1 hσ))
    filter_upwards [h1] with z hz hz1
    exact ⟨hz1, hz⟩
  have hΦd := Phi_differentiableOn (q := q) hu0 hu1 g n
  have hΦre : ∀ x : ℝ, (x : ℂ) ∈ starDom g → (Phi q u g n x).im = 0 := fun x hx =>
    Phi_im hu0 hu1 hre n hx.1
  obtain ⟨P, hPd, hP0, hPπ⟩ := half_residue (isOpen_starDom g) (starZero_starDom g) hV0 hΦd hΦre n
    (γ := arc q u) (fun θ hθ => ⟨⟨hslit θ hθ, fun σ hσ => hg _ (arc_mem_closure hq hu0 hu hθ hσ)⟩,
      arc_im_pos hq hu0 hu hθ, arg_arc hq hu0 hu hθ⟩) hx hxV (arc_tendsto_zero hq hu) (arc_tendsto_pi hq hu1)
    hV1 (Phi_bound hq hu0 hu1 hgm1 hn)
  set W : ℝ → ℝ := fun θ => (g (arc q u θ)).im * (tau q u θ ^ n)⁻¹ * (deriv (tau q u) θ / tau q u θ) with hW
  -- the derivative of `Im P` along the arc is the integrand
  have hder : ∀ θ ∈ Ioo 0 π, HasDerivAt (fun θ => (P (arc q u θ)).im) (W θ) θ := by
    intro θ hθ
    obtain ⟨v, d, hv, hd0, hgd, hell⟩ := arc_deriv hq hu0 hu hθ.1 hθ.2
    have hτ := tau_pos (q := q) hu0 θ
    have hd : deriv (tau q u) θ / tau q u θ = d := by
      have h1 : HasDerivAt (tau q u) (Real.exp (ell q u θ) * d / kappa q u) θ := hell.exp.div_const _
      have h2 : Real.exp (ell q u θ) * d / kappa q u = tau q u θ * d := by rw [tau]; ring
      rw [h1.deriv, h2, mul_div_cancel_left₀ _ hτ.ne']
    rw [exp_zet_eq_arc hq hu0 hu hθ.1 hθ.2] at hgd
    have h1 : HasDerivAt (fun θ => P (arc q u θ)) ((arc q u θ ^ (n + 1))⁻¹ * Phi q u g n (arc q u θ) *
        (arc q u θ * v)) θ :=
      HasDerivAt.comp (h₂ := P) (h := arc q u) θ (hPd θ hθ) (hasDerivAt_arc hq hu0 hu hθ hv)
    refine (hasDerivAt_im h1).congr_deriv ?_
    have hz0 : arc q u θ ≠ 0 := fun h => by
      have := arc_im_pos hq hu0 hu hθ
      rw [h] at this
      simp at this
    have hcz := hc_arc hq hu0 hu hθ
    have hτc : (tau q u θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
    have h3 : (arc q u θ ^ (n + 1))⁻¹ * Phi q u g n (arc q u θ) * (arc q u θ * v) =
        (((tau q u θ ^ n)⁻¹ * d : ℝ) : ℂ) * g (arc q u θ) := by
      rw [Phi_eq hu0 g n hz0, hcz]
      calc g (arc q u θ) * (((tau q u θ : ℂ) ^ (n + 1))⁻¹ * (ec q u (arc q u θ) * gd q u (arc q u θ))) *
            (arc q u θ * v) = g (arc q u θ) * ((tau q u θ : ℂ) ^ (n + 1))⁻¹ * Bethe.hc q u (arc q u θ) *
              (gd q u (arc q u θ) * v) := by rw [Bethe.hc]; ring
        _ = _ := by
          rw [hcz, hgd, pow_succ]
          push_cast
          field_simp
    rw [h3, Complex.im_ofReal_mul]
    simp only [hW, hd]
    ring
  -- integrability
  have hint : IntervalIntegrable W volume 0 π := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · -- `n = 0`: `g(-1) = 0`
      have hg1 : g (-1) = 0 := by
        rcases hn with h | h
        · omega
        · exact h
      obtain ⟨C1, hC10, hC1⟩ := bounded_of_limits (F := fun θ => dslope g (-1) (arc q u θ))
        (fun θ hθ => ((hga θ hθ).dslope (-1)).continuousAt.comp_continuousWithinAt
          (continuousOn_arc hq hu0 hu θ hθ))
        ((hgx.dslope (-1)).continuousAt.tendsto.comp (arc_tendsto_zero hq hu))
        ((hgm1.dslope (-1)).continuousAt.tendsto.comp (arc_tendsto_pi hq hu1))
      obtain ⟨C2, hC20, hC2⟩ := one_add_arc_bound hq hu0 hu
      have hσ : 0 < 1 / (q - 1) := one_div_pos.2 (by linarith)
      refine integrable_of_bound hq hu0 hu (C := C2 * C1) hσ hder fun θ hθ => ?_
      have hd := deriv_tau_pos hq hu0 hu hθ.1 hθ.2
      have h1 : g (arc q u θ) = (1 + arc q u θ) * dslope g (-1) (arc q u θ) := by
        have := sub_smul_dslope_of_zero hg1 (arc q u θ)
        rw [← this, smul_eq_mul]
        ring
      have h2 : |(g (arc q u θ)).im| ≤ C2 * tau q u θ ^ (-(1 / (q - 1))) * C1 := by
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [h1, norm_mul]
        exact mul_le_mul (hC2 θ hθ) (hC1 θ hθ) (norm_nonneg _)
          (mul_nonneg hC20 (Real.rpow_nonneg (tau_pos hu0 θ).le _))
      simp only [hW, h0, pow_zero, inv_one, mul_one]
      rw [abs_mul, abs_of_pos hd]
      calc _ ≤ C2 * tau q u θ ^ (-(1 / (q - 1))) * C1 * (deriv (tau q u) θ / tau q u θ) :=
            mul_le_mul_of_nonneg_right h2 hd.le
        _ = _ := by ring
    · obtain ⟨C1, hC10, hC1⟩ := bounded_of_limits (F := fun θ => g (arc q u θ))
        (fun θ hθ => (hga θ hθ).continuousAt.comp_continuousWithinAt (continuousOn_arc hq hu0 hu θ hθ))
        (hgx.continuousAt.tendsto.comp (arc_tendsto_zero hq hu))
        (hgm1.continuousAt.tendsto.comp (arc_tendsto_pi hq hu1))
      have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
      refine integrable_of_bound hq hu0 hu (C := C1) hn0 hder fun θ hθ => ?_
      have hd := deriv_tau_pos hq hu0 hu hθ.1 hθ.2
      have hτ := tau_pos (q := q) hu0 θ
      have h2 : |(g (arc q u θ)).im| ≤ C1 := (Complex.abs_im_le_norm _).trans (hC1 θ hθ)
      simp only [hW]
      rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos (inv_pos.2 (pow_pos hτ n)), Real.rpow_neg hτ.le,
        Real.rpow_natCast, mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
  refine ⟨hint, ?_⟩
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos hder hint hP0 hPπ
  have h2 : (tcoeff (Phi q u g n) n).im = 0 := by
    rw [← quotIter_zero_eq (hΦd.analyticAt ((isOpen_starDom g).mem_nhds hV0))]
    have := quotIter_im (isOpen_starDom g) hV0 hΦd hΦre n 0 (by simpa using hV0)
    simpa using this
  have h3 : 1 / π * (∫ θ in (0 : ℝ)..π, W θ) = (tcoeff (Phi q u g n) n).re := by
    rw [h1]
    field_simp
    ring
  rw [tcoeff_comp_cavity hu0 hu1 hξ hg0, h3]
  apply Complex.ext
  · simp
  · rw [h2, ofReal_im]

/-- The rational function `P/Q` with real coefficients at a complex point. -/
noncomputable def ratFun (P Q : ℝ[X]) (z : ℂ) : ℂ := Polynomial.aeval z P / Polynomial.aeval z Q

lemma ratFun_analyticAt {P Q : ℝ[X]} {z : ℂ} (hQ : Polynomial.aeval z Q ≠ 0) : AnalyticAt ℂ (ratFun P Q) z :=
  (analyticAt_id.aeval_polynomial P).div (analyticAt_id.aeval_polynomial Q) hQ

lemma ratFun_im (P Q : ℝ[X]) (x : ℝ) : (ratFun P Q x).im = 0 := by
  have h : ∀ A : ℝ[X], Polynomial.aeval (x : ℂ) A = ((A.eval x : ℝ) : ℂ) := fun A => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  rw [ratFun, h, h, ← Complex.ofReal_div, ofReal_im]

/-- **Lemma 3 of the paper.** Let `0 < u ≤ u_c`, and let `g = P/Q` be a rational function with real coefficients and without poles in the closure
of `D` (`P`, `Q` in lowest terms, or any representation with `Q ≠ 0` there). For every `n ≥ 1`
`[t^n] g(ξ(t)) = (1/π) ∫_0^π Im g(ξ(θ)) τ(θ)^(-n) τ'(θ)/τ(θ) dθ`, Eq. (3.18). If `g(0) = g(-1) = 0`, then
`∫_0^π Im g(ξ(θ)) τ'(θ)/τ(θ) dθ = 0`, Eq. (3.19). All integrals converge absolutely. -/
theorem lemma_3 (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ ((q - 2) / q) ^ 2) (P Q : ℝ[X])
    (hQ : ∀ z ∈ closure (Dom q u), Polynomial.aeval z Q ≠ 0) {ξ : ℂ → ℂ} (hξ : IsCavity q u ξ) :
    (∀ n : ℕ, 1 ≤ n →
      IntervalIntegrable (fun θ => (ratFun P Q (arc q u θ)).im * (tau q u θ ^ n)⁻¹ *
          (deriv (tau q u) θ / tau q u θ)) volume 0 π ∧
        tcoeff (fun t => ratFun P Q (ξ t)) n = ((1 / π * ∫ θ in (0 : ℝ)..π, (ratFun P Q (arc q u θ)).im *
          (tau q u θ ^ n)⁻¹ * (deriv (tau q u) θ / tau q u θ) : ℝ) : ℂ)) ∧
    (ratFun P Q 0 = 0 → ratFun P Q (-1) = 0 →
      IntervalIntegrable (fun θ => (ratFun P Q (arc q u θ)).im * (deriv (tau q u) θ / tau q u θ)) volume 0 π ∧
        ∫ θ in (0 : ℝ)..π, (ratFun P Q (arc q u θ)).im * (deriv (tau q u) θ / tau q u θ) = 0) := by
  have hu' : u ≤ uc q := hu
  have hg : ∀ z ∈ closure (Dom q u), AnalyticAt ℂ (ratFun P Q) z := fun z hz => ratFun_analyticAt (hQ z hz)
  refine ⟨fun n hn => arc_integral hq hu0 hu' hg (ratFun_im P Q) (Or.inl hn) hξ, fun h0 h1 => ?_⟩
  obtain ⟨h2, h3⟩ := arc_integral hq hu0 hu' hg (ratFun_im P Q) (n := 0) (Or.inr h1) hξ
  simp only [pow_zero, inv_one, mul_one] at h2 h3
  refine ⟨h2, ?_⟩
  have h4 : tcoeff (fun t => ratFun P Q (ξ t)) 0 = 0 := by simp [tcoeff, hξ.zero, h0]
  rw [h4] at h3
  have h5 := (Complex.ofReal_eq_zero.1 h3.symm)
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact absurd h6 (by positivity)
  · exact h6

/-! ## The closure of `D`; the functions used in the text have no poles there -/

lemma u_xm_sq_le (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) : u * xm q u ^ 2 ≤ 1 := by
  have := xm_le hq hu0 hu
  rwa [Real.exp_log (xm_pos hq hu)] at this

lemma continuousOn_rr (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) : ContinuousOn (rr q u) (Ioo 0 π) :=
  (continuousOn_arc hq hu0 hu).norm.congr fun _ hθ => (norm_arc hq hu0 hu hθ).symm

lemma rE_eq {θ : ℝ} (hθ : θ ≠ 0) : rE q u θ = rr q u θ := by rw [rE, ite_eq_right hθ]

/-- Lemma 2 (c): `r` is continuous on the closed interval `[0, π]`. -/
lemma continuousOn_rE (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) : ContinuousOn (rE q u) (Icc 0 π) := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  intro θ hθ
  rcases hθ.1.eq_or_lt with h0 | h0
  · -- `θ = 0`
    subst h0
    have h1 : Tendsto (rE q u) (𝓝[>] 0) (𝓝 (rE q u 0)) := by
      have h2 : rE q u 0 = xm q u := by simp [rE]
      rw [h2]
      refine (rr_tendsto_zero hq hu).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (rE_eq (ne_of_gt hx)).symm
    exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
  rcases hθ.2.eq_or_lt with hπ | hπ
  · -- `θ = π`
    subst hπ
    have h1 : Tendsto (rE q u) (𝓝[<] π) (𝓝 (rE q u π)) := by
      rw [rE_eq Real.pi_pos.ne', rr_pi hq hu1]
      refine (rr_tendsto_pi hq hu1).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with x hx
      exact (rE_eq hx.1.ne').symm
    exact (continuousWithinAt_Iio_iff_Iic.1 h1).mono Icc_subset_Iic_self
  · have h1 : ContinuousAt (rr q u) θ := (continuousOn_rr hq hu0 hu).continuousAt (Ioo_mem_nhds h0 hπ)
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds h0 hπ] with x hx
    exact (rE_eq hx.1.ne').symm

lemma rE_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (hθ : θ ∈ Icc 0 π) : 0 < rE q u θ := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  unfold rE
  split_ifs with h
  · exact xm_pos hq hu
  · rcases hθ.2.eq_or_lt with h1 | h1
    · rw [h1, rr_pi hq hu1]; exact one_pos
    · exact (rr_props hq hu0 hu (lt_of_le_of_ne hθ.1 (Ne.symm h)) h1).1

/-- **The closure of `D`** is `{s e^{iθ} : 0 ≤ s ≤ r(|θ|), -π ≤ θ ≤ π}`, with the arc, its mirror image, and the points `x_-` and `-1`. -/
theorem closure_Dom (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) : closure (Dom q u) =
    {z | ∃ s θ : ℝ, 0 ≤ s ∧ s ≤ rE q u |θ| ∧ -π ≤ θ ∧ θ ≤ π ∧ z = s * Complex.exp (θ * I)} := by
  have habs : ∀ θ ∈ Icc (-π) π, |θ| ∈ Icc 0 π := fun θ hθ => ⟨abs_nonneg θ, abs_le.2 ⟨hθ.1, hθ.2⟩⟩
  apply Subset.antisymm
  · -- the right-hand side is compact
    set K : Set ℂ := (fun p : ℝ × ℝ => ((p.2 * rE q u |p.1| : ℝ) : ℂ) * Complex.exp (p.1 * I)) '' (Icc (-π) π ×ˢ Icc 0 1) with hK
    have hKc : IsCompact K := by
      refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
      have h1 : ContinuousOn (fun p : ℝ × ℝ => rE q u |p.1|) (Icc (-π) π ×ˢ Icc (0 : ℝ) 1) :=
        (continuousOn_rE hq hu0 hu).comp (by fun_prop) fun p hp => habs p.1 hp.1
      exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_snd.mul h1)).mul (by fun_prop)
    refine (closure_minimal ?_ hKc.isClosed).trans ?_
    · rintro z ⟨s, θ, hs0, hs1, h1, h2, rfl⟩
      have hr := rE_pos hq hu0 hu (habs θ ⟨h1, h2⟩)
      refine ⟨(θ, s / rE q u |θ|), ⟨⟨h1, h2⟩, div_nonneg hs0 hr.le, (div_le_one hr).2 hs1.le⟩, ?_⟩
      show ((s / rE q u |θ| * rE q u |θ| : ℝ) : ℂ) * Complex.exp (θ * I) = _
      rw [div_mul_cancel₀ _ hr.ne']
    · rintro _ ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩
      have hr := rE_pos hq hu0 hu (habs θ hθ)
      exact ⟨t * rE q u |θ|, θ, mul_nonneg ht.1 hr.le, mul_le_of_le_one_left hr.le ht.2, hθ.1, hθ.2, rfl⟩
  · rintro z ⟨s, θ, hs0, hs1, h1, h2, rfl⟩
    have hr := rE_pos hq hu0 hu (habs θ ⟨h1, h2⟩)
    have h3 := radius_mem_closure hr h1 h2 (σ := s / rE q u |θ|) ⟨div_nonneg hs0 hr.le, (div_le_one hr).2 hs1⟩
    have h4 : ((s / rE q u |θ| : ℝ) : ℂ) * (rE q u |θ| * Complex.exp (θ * I)) = s * Complex.exp (θ * I) := by
      rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr.ne']
    rwa [h4] at h3

/-- `|ξ| < u^(-1/2)` on the closure of `D`, except possibly at the point `x_-`. -/
lemma closure_Dom_lt (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {z : ℂ} (hz : z ∈ closure (Dom q u)) :
    u * normSq z < 1 ∨ z = xm q u := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  rw [closure_Dom hq hu0 hu] at hz
  obtain ⟨s, θ, hs0, hs1, h1, h2, rfl⟩ := hz
  have h5 : normSq ((s : ℂ) * Complex.exp (θ * I)) = s ^ 2 := by
    rw [normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h5]
  have h6 : s ^ 2 ≤ rE q u |θ| ^ 2 := pow_le_pow_left₀ hs0 hs1 2
  by_cases h0 : θ = 0
  · subst h0
    have h7 : rE q u |0| = xm q u := by simp [rE]
    rw [h7] at hs1
    rcases hs1.eq_or_lt with h8 | h8
    · right; rw [h8]; simp
    · left
      have h9 := u_xm_sq_le hq hu0 hu
      have h10 : s ^ 2 < xm q u ^ 2 := pow_lt_pow_left₀ h8 hs0 two_ne_zero
      nlinarith
  · left
    have h7 : |θ| ≠ 0 := abs_ne_zero.2 h0
    have h8 : u * rE q u |θ| ^ 2 < 1 := by
      rw [rE_eq h7]
      rcases (abs_le.2 ⟨h1, h2⟩).eq_or_lt with h9 | h9
      · rw [h9, rr_pi hq hu1]; linarith
      · exact (rr_props hq hu0 hu (lt_of_le_of_ne (abs_nonneg θ) (Ne.symm h7)) h9).2.2.1
    nlinarith

/-- **The functions used in the text satisfy the condition of Lemma 3**: the denominators `1` of `ξ`, `1 + u ξ` of `ξ/(1 + u ξ)`, and
`1 + 2 u ξ + u ξ^2` of the density `R` have no zero in the closure of `D` (text after Eq. (3.16)). -/
theorem no_poles_in_closure (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {z : ℂ} (hz : z ∈ closure (Dom q u)) :
    Polynomial.aeval z (1 : ℝ[X]) ≠ 0 ∧ Polynomial.aeval z (1 + Polynomial.C u * Polynomial.X : ℝ[X]) ≠ 0 ∧
      Polynomial.aeval z (1 + Polynomial.C (2 * u) * Polynomial.X + Polynomial.C u * Polynomial.X ^ 2 : ℝ[X]) ≠ 0 := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hx := xm_pos hq hu
  have e1 : Polynomial.aeval z (1 + Polynomial.C u * Polynomial.X : ℝ[X]) = 1 + (u : ℂ) * z := by simp
  have e2 : Polynomial.aeval z (1 + Polynomial.C (2 * u) * Polynomial.X + Polynomial.C u * Polynomial.X ^ 2 : ℝ[X]) = den u z := by
    simp [den]
  rw [e1, e2]
  rcases closure_Dom_lt hq hu0 hu hz with h | h
  · exact ⟨by simp, one_add_u_ne hu0 hu1 h.le, den_ne hu0 hu1 h⟩
  · subst h
    refine ⟨by simp, ?_, ?_⟩
    · have : (1 : ℂ) + u * (xm q u : ℂ) = ((1 + u * xm q u : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_ne_zero]
      positivity
    · have : den u (xm q u : ℂ) = ((1 + 2 * u * xm q u + u * xm q u ^ 2 : ℝ) : ℂ) := by simp only [den]; push_cast; ring
      rw [this, Complex.ofReal_ne_zero]
      positivity

/-! ## Functions with a positive imaginary part on the arc -/

/-- The numbers `x_n = (1/π) ∫_0^π Im g(ξ(θ)) τ(θ)^(-n) τ'(θ)/τ(θ) dθ` of Lemma 3. -/
noncomputable def arcCoeff (q u : ℝ) (g : ℂ → ℂ) (n : ℕ) : ℝ :=
  1 / π * ∫ θ in (0 : ℝ)..π, (g (arc q u θ)).im * (tau q u θ ^ n)⁻¹ * (deriv (tau q u) θ / tau q u θ)

/-- The weight of the variable `s = 1/τ`. -/
noncomputable def arcWeight (q u : ℝ) (g : ℂ → ℂ) (θ : ℝ) : ℝ :=
  1 / π * ((g (arc q u θ)).im * (tau q u θ)⁻¹ * (deriv (tau q u) θ / tau q u θ))

/-- The moment functional of `x_1, x_2, …` as an integral over the arc. -/
lemma mfun_arc {g : ℂ → ℂ}
    (hint : ∀ n : ℕ, 1 ≤ n → IntervalIntegrable (fun θ => (g (arc q u θ)).im * (tau q u θ ^ n)⁻¹ *
      (deriv (tau q u) θ / tau q u θ)) volume 0 π) (p : ℝ[X]) :
    IntervalIntegrable (fun θ => arcWeight q u g θ * p.eval (tau q u θ)⁻¹) volume 0 π ∧
      mfun (fun k => arcCoeff q u g (k + 1)) p =
        ∫ θ in (0 : ℝ)..π, arcWeight q u g θ * p.eval (tau q u θ)⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add, mul_add]
    refine ⟨hp.1.add hr.1, ?_⟩
    rw [map_add, hp.2, hr.2, intervalIntegral.integral_add hp.1 hr.1]
  | monomial k a =>
    have h1 := hint (k + 1) (by omega)
    have h3 : (fun θ => arcWeight q u g θ * (Polynomial.monomial k a).eval (tau q u θ)⁻¹) =
        fun θ => (a * (1 / π)) * ((g (arc q u θ)).im * (tau q u θ ^ (k + 1))⁻¹ *
          (deriv (tau q u) θ / tau q u θ)) := by
      ext θ
      rw [Polynomial.eval_monomial, arcWeight, inv_pow, pow_succ, mul_inv]
      ring
    rw [h3]
    refine ⟨h1.const_mul _, ?_⟩
    rw [mfun_monomial, intervalIntegral.integral_const_mul, arcCoeff]
    ring

/-- For a positive weight the integral of the square of a polynomial `p ≠ 0`, multiplied by a power of `s = 1/τ`, is positive. -/
lemma mfun_arc_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {g : ℂ → ℂ}
    (hint : ∀ n : ℕ, 1 ≤ n → IntervalIntegrable (fun θ => (g (arc q u θ)).im * (tau q u θ ^ n)⁻¹ *
      (deriv (tau q u) θ / tau q u θ)) volume 0 π)
    (hpos : ∀ θ ∈ Ioo 0 π, 0 < (g (arc q u θ)).im) (k : ℕ) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < mfun (fun k => arcCoeff q u g (k + 1)) (Polynomial.X ^ k * (p * p)) := by
  obtain ⟨h1, h2⟩ := mfun_arc hint (Polynomial.X ^ k * (p * p))
  rw [h2]
  have hw : ∀ θ ∈ Ioo 0 π, 0 < arcWeight q u g θ := fun θ hθ => by
    have h3 := hpos θ hθ
    have h4 := tau_pos (q := q) hu0 θ
    have h5 := deriv_tau_pos hq hu0 hu hθ.1 hθ.2
    unfold arcWeight
    positivity
  have hset : (volume : Measure ℝ).restrict (uIoc 0 π) = volume.restrict (Ioo 0 π) := by
    rw [uIoc_of_le Real.pi_pos.le]
    exact (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' _ h1]
  · refine ⟨Real.pi_pos, ?_⟩
    -- the zeros form a finite set
    set Z : Set ℝ := {θ | θ ∈ Ioo 0 π ∧ p.eval (tau q u θ)⁻¹ = 0} with hZ
    have hfin : Z.Finite := by
      refine Set.Finite.of_finite_image (f := fun θ => (tau q u θ)⁻¹) ((p.roots.toFinset.finite_toSet).subset ?_) ?_
      · rintro _ ⟨θ, hθ, rfl⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
        exact hθ.2
      · intro x hx y hy hxy
        exact (tau_strictMonoOn hq hu0 hu).injOn hx.1 hy.1 (inv_injective hxy)
    have hsub : Ioo 0 π \ Z ⊆ Function.support (fun θ => arcWeight q u g θ *
        (Polynomial.X ^ k * (p * p)).eval (tau q u θ)⁻¹) ∩ Ioc 0 π := by
      rintro θ ⟨hθ, hθZ⟩
      refine ⟨?_, Ioo_subset_Ioc_self hθ⟩
      have h3 : p.eval (tau q u θ)⁻¹ ≠ 0 := fun h => hθZ ⟨hθ, h⟩
      have h4 : (tau q u θ)⁻¹ ≠ 0 := (inv_pos.2 (tau_pos hu0 θ)).ne'
      rw [Function.mem_support, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_ne_zero (hw θ hθ).ne' (mul_ne_zero (pow_ne_zero k h4) (mul_ne_zero h3 h3))
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_sdiff_null (hfin.measure_zero volume), Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.2 Real.pi_pos
  · rw [hset]
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun θ hθ => ?_)
    have h4 := tau_pos (q := q) hu0 θ
    show 0 ≤ arcWeight q u g θ * (Polynomial.X ^ k * (p * p)).eval (tau q u θ)⁻¹
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_nonneg (hw θ hθ).le (mul_nonneg (by positivity) (mul_self_nonneg _))

/-- All Hankel determinants of `x_{1+k}, x_{2+k}, …` are positive. -/
lemma hankel_det_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {g : ℂ → ℂ}
    (hint : ∀ n : ℕ, 1 ≤ n → IntervalIntegrable (fun θ => (g (arc q u θ)).im * (tau q u θ ^ n)⁻¹ *
      (deriv (tau q u) θ / tau q u θ)) volume 0 π)
    (hpos : ∀ θ ∈ Ioo 0 π, 0 < (g (arc q u θ)).im) (k N : ℕ) :
    0 < Matrix.det (Matrix.of fun i j : Fin N => arcCoeff q u g (i + j + 1 + k)) := by
  refine Matrix.PosDef.det_pos (Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun {a} ha => ?_⟩)
  · ext i j
    simp [Matrix.conjTranspose_apply, add_comm]
  · set p : ℝ[X] := ∑ i : Fin N, Polynomial.monomial (i : ℕ) (a i) with hp
    have hp0 : p ≠ 0 := by
      intro h
      refine ha (funext fun i => ?_)
      have h1 := congrArg (fun r : ℝ[X] => r.coeff (i : ℕ)) h
      simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply] at h1
      rw [Finset.sum_eq_single i] at h1
      · simpa using h1
      · intro j _ hj
        rw [ite_eq_right]
        exact fun h => hj (Fin.ext h)
      · intro h; exact absurd (Finset.mem_univ i) h
    have h1 := mfun_arc_pos hq hu0 hu hint hpos k hp0
    have h2 : Polynomial.X ^ k * (p * p) =
        ∑ i : Fin N, ∑ j : Fin N, Polynomial.monomial (k + (i + j)) (a i * a j) := by
      rw [hp, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.monomial_mul_monomial, ← Polynomial.monomial_one_right_eq_X_pow,
        Polynomial.monomial_mul_monomial, one_mul]
    rw [h2, map_sum] at h1
    convert h1 using 1
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mfun_monomial, show k + ((i : ℕ) + j) + 1 = i + j + 1 + k by omega]
    ring

/-- The numbers `x_1, x_2, …` are the moments of a non-negative measure on `[0, ∞)`: the image of the weight under `s = 1/τ`. -/
lemma exists_arc_measure (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {g : ℂ → ℂ}
    (hint : ∀ n : ℕ, 1 ≤ n → IntervalIntegrable (fun θ => (g (arc q u θ)).im * (tau q u θ ^ n)⁻¹ *
      (deriv (tau q u) θ / tau q u θ)) volume 0 π)
    (hpos : ∀ θ ∈ Ioo 0 π, 0 < (g (arc q u θ)).im) :
    ∃ μ : Measure ℝ, μ (Iio 0) = 0 ∧ ∀ n : ℕ, Integrable (fun s : ℝ => s ^ n) μ ∧
      ∫ s, s ^ n ∂μ = arcCoeff q u g (n + 1) := by
  set ν : Measure ℝ := volume.restrict (Ioo 0 π) with hν
  have hset : (volume : Measure ℝ).restrict (Ioc 0 π) = ν := (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
  have hw : ∀ θ ∈ Ioo 0 π, 0 < arcWeight q u g θ := fun θ hθ => by
    have h3 := hpos θ hθ
    have h4 := tau_pos (q := q) hu0 θ
    have h5 := deriv_tau_pos hq hu0 hu hθ.1 hθ.2
    unfold arcWeight
    positivity
  have hmom : ∀ n : ℕ, Integrable (fun θ => arcWeight q u g θ * (tau q u θ)⁻¹ ^ n) ν ∧
      ∫ θ, arcWeight q u g θ * (tau q u θ)⁻¹ ^ n ∂ν = arcCoeff q u g (n + 1) := by
    intro n
    obtain ⟨h1, h2⟩ := mfun_arc hint (Polynomial.monomial n 1)
    simp only [Polynomial.eval_monomial, one_mul] at h1 h2
    rw [mfun_monomial, one_mul, intervalIntegral.integral_of_le Real.pi_pos.le, hset] at h2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le, IntegrableOn, hset] at h1
    exact ⟨h1, h2.symm⟩
  set f : ℝ → ENNReal := fun θ => ENNReal.ofReal (arcWeight q u g θ) with hf
  have hfm : AEMeasurable f ν := by
    have h1 := (hmom 0).1.aestronglyMeasurable.aemeasurable
    simp only [pow_zero, mul_one] at h1
    exact h1.ennreal_ofReal
  have hφ : AEMeasurable (fun θ => (tau q u θ)⁻¹) ν := by
    refine ContinuousOn.aemeasurable (fun θ hθ => ?_) measurableSet_Ioo
    exact ((differentiableAt_tau hq hu0 hu hθ).continuousAt.inv₀ (tau_pos hu0 θ).ne').continuousWithinAt
  have hφ' : AEMeasurable (fun θ => (tau q u θ)⁻¹) (ν.withDensity f) :=
    hφ.mono_ac (withDensity_absolutelyContinuous ν f)
  have hftop : ∀ᵐ θ ∂ν, f θ < ⊤ := Eventually.of_forall fun θ => ENNReal.ofReal_lt_top
  have hfr : ∀ n : ℕ, (fun θ => (f θ).toReal • (tau q u θ)⁻¹ ^ n) =ᵐ[ν] fun θ => arcWeight q u g θ * (tau q u θ)⁻¹ ^ n := by
    intro n
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun θ hθ => ?_)
    show (f θ).toReal • (tau q u θ)⁻¹ ^ n = _
    rw [hf, ENNReal.toReal_ofReal (hw θ hθ).le, smul_eq_mul]
  refine ⟨(ν.withDensity f).map fun θ => (tau q u θ)⁻¹, ?_, fun n => ⟨?_, ?_⟩⟩
  · rw [Measure.map_apply_of_aemeasurable hφ' measurableSet_Iio]
    have : (fun θ => (tau q u θ)⁻¹) ⁻¹' Iio 0 = ∅ := by
      ext θ
      simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact (inv_pos.2 (tau_pos hu0 θ)).le
    rw [this, measure_empty]
  · rw [integrable_map_measure (by fun_prop) hφ']
    show Integrable (fun θ => (tau q u θ)⁻¹ ^ n) (ν.withDensity f)
    rw [integrable_withDensity_iff_integrable_smul₀' hfm hftop]
    exact (hmom n).1.congr (hfr n).symm
  · rw [integral_map hφ' (by fun_prop), integral_withDensity_eq_integral_toReal_smul₀ hfm hftop,
      integral_congr_ae (hfr n), (hmom n).2]

/-- **Every function `g` with `Im g > 0` on the arc gives a Stieltjes function.** Let `g` be analytic at every point of the closure of `D` and
real on the real axis, and let `Im g(ξ(θ)) > 0` for `0 < θ < π`. Then `(g(ξ(t)) - g(0))/t` is a Stieltjes function, the coefficients of
`t, t^2, …` in `g(ξ(t))` are positive, and so are all Hankel determinants formed from them. -/
theorem stieltjes_of_im_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {g : ℂ → ℂ}
    (hg : ∀ z ∈ closure (Dom q u), AnalyticAt ℂ g z) (hre : ∀ x : ℝ, (g x).im = 0)
    (hpos : ∀ θ ∈ Ioo 0 π, 0 < (g (arc q u θ)).im) {ξ : ℂ → ℂ} (hξ : IsCavity q u ξ) :
    IsStieltjes (quot fun t => g (ξ t)) ∧
      (∀ n : ℕ, 1 ≤ n → (tcoeff (fun t => g (ξ t)) n).im = 0 ∧ 0 < (tcoeff (fun t => g (ξ t)) n).re) ∧
      ∀ k N : ℕ, 0 < Matrix.det (Matrix.of fun i j : Fin N => (tcoeff (fun t => g (ξ t)) (i + j + 1 + k)).re) := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hrep : ∀ n : ℕ, 1 ≤ n → IntervalIntegrable (fun θ => (g (arc q u θ)).im * (tau q u θ ^ n)⁻¹ *
      (deriv (tau q u) θ / tau q u θ)) volume 0 π ∧
      tcoeff (fun t => g (ξ t)) n = ((arcCoeff q u g n : ℝ) : ℂ) := fun n hn =>
    arc_integral hq hu0 hu hg hre (Or.inl hn) hξ
  have hint := fun n hn => (hrep n hn).1
  have hcoef : ∀ n : ℕ, 1 ≤ n → (tcoeff (fun t => g (ξ t)) n).re = arcCoeff q u g n := fun n hn => by
    rw [(hrep n hn).2, ofReal_re]
  have hg0 : AnalyticAt ℂ g 0 := by
    have := hg _ (arc_mem_closure hq hu0 hu (θ := π / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
      (σ := 0) ⟨le_rfl, zero_le_one⟩)
    simpa using this
  have hF : AnalyticAt ℂ (fun t => g (ξ t)) 0 :=
    AnalyticAt.comp (g := g) (f := ξ) (by rw [hξ.zero]; exact hg0) (hξ.analyticAt hu0 hu1)
  refine ⟨?_, fun n hn => ⟨by rw [(hrep n hn).2, ofReal_im], ?_⟩, fun k N => ?_⟩
  · obtain ⟨μ, h0, hμ⟩ := exists_arc_measure hq hu0 hu hint hpos
    refine (isStieltjes_iff_moments (analyticAt_quot hF)).2 ⟨μ, h0, fun n => ⟨(hμ n).1, ?_⟩⟩
    rw [tcoeff_quot hF, (hrep (n + 1) (by omega)).2, (hμ n).2]
  · rw [hcoef n hn]
    have h1 := mfun_arc_pos hq hu0 hu hint hpos (n - 1) (p := 1) one_ne_zero
    rw [mul_one, mul_one, ← Polynomial.monomial_one_right_eq_X_pow, mfun_monomial, one_mul, Nat.sub_add_cancel hn] at h1
    exact h1
  · have h1 := hankel_det_pos hq hu0 hu hint hpos k N
    have h2 : (Matrix.of fun i j : Fin N => (tcoeff (fun t => g (ξ t)) (i + j + 1 + k)).re) =
        Matrix.of fun i j : Fin N => arcCoeff q u g (i + j + 1 + k) := by
      ext i j
      exact hcoef _ (by omega)
    rw [h2]
    exact h1

/-! ## Proposition 6 -/

/-- **Proposition 6 (a).** For every real `q > 2` and `0 < u ≤ u_c` the function `ξ(t)/t` is a Stieltjes function; the coefficients of the
cavity variable `ξ(t) = ∑_{n ≥ 1} x_n t^n` are positive, and all Hankel determinants `det [x_{i+j+1+k}]_{0 ≤ i, j < N}` formed from them
are positive. -/
theorem cavity_isStieltjes (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ ((q - 2) / q) ^ 2) {ξ : ℂ → ℂ} (hξ : IsCavity q u ξ) :
    IsStieltjes (quot ξ) ∧ (∀ n : ℕ, 1 ≤ n → (tcoeff ξ n).im = 0 ∧ 0 < (tcoeff ξ n).re) ∧
      ∀ k N : ℕ, 0 < Matrix.det (Matrix.of fun i j : Fin N => (tcoeff ξ (i + j + 1 + k)).re) :=
  stieltjes_of_im_pos hq hu0 hu (g := fun z => z) (fun _ _ => analyticAt_id) (fun x => ofReal_im x)
    (fun _ hθ => arc_im_pos hq hu0 hu hθ) hξ

/-- `u |ξ|^2 ≤ 1` on the closure of `D`. -/
lemma normSq_le_of_mem_closure (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {z : ℂ} (hz : z ∈ closure (Dom q u)) :
    u * normSq z ≤ 1 := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hclosed : IsClosed {z : ℂ | u * normSq z ≤ 1} :=
    isClosed_le (continuous_const.mul continuous_normSq) continuous_const
  refine closure_minimal ?_ hclosed hz
  rintro _ ⟨s, θ, hs0, hs1, h1, h2, rfl⟩
  have hr : u * rE q u |θ| ^ 2 ≤ 1 := by
    have h3 : |θ| ≤ π := abs_le.2 ⟨h1, h2⟩
    unfold rE
    split_ifs with h0
    · have := xm_le hq hu0 hu
      rwa [Real.exp_log (xm_pos hq hu)] at this
    · rcases h3.eq_or_lt with h4 | h4
      · rw [h4, rr_pi hq hu1]; linarith
      · exact (rr_props hq hu0 hu (lt_of_le_of_ne (abs_nonneg θ) (Ne.symm h0)) h4).2.2.1.le
  have h5 : normSq ((s : ℂ) * Complex.exp (θ * I)) = s ^ 2 := by
    rw [normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  show u * normSq ((s : ℂ) * Complex.exp (θ * I)) ≤ 1
  rw [h5]
  have h6 : s ^ 2 ≤ rE q u |θ| ^ 2 := pow_le_pow_left₀ hs0 hs1.le 2
  nlinarith

/-- **The variable `φ` of Bessis, Drouffe and Moussa**, Eq. (4.12): with `1/φ = √u (1 + ξ)/(1 + u ξ)` the function
`(1/φ(t) - √u)/t` is a Stieltjes function for `0 < u ≤ u_c`. -/
theorem phi_isStieltjes (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ ((q - 2) / q) ^ 2) {ξ : ℂ → ℂ} (hξ : IsCavity q u ξ) :
    IsStieltjes (quot fun t => (√u : ℂ) * (1 + ξ t) / (1 + u * ξ t)) := by
  have hu' : u ≤ uc q := hu
  have hu1 : u < 1 := hu'.trans_lt (uc_lt_one hq)
  refine (stieltjes_of_im_pos hq hu0 hu' (g := fun z => (√u : ℂ) * (1 + z) / (1 + u * z)) (fun z hz => ?_) (fun x => ?_)
    (fun θ hθ => ?_) hξ).1
  · have h1 := one_add_u_ne hu0 hu1 (normSq_le_of_mem_closure hq hu0 hu' hz)
    have a1 : AnalyticAt ℂ (fun z : ℂ => (√u : ℂ) * (1 + z)) z := by fun_prop
    have a2 : AnalyticAt ℂ (fun z : ℂ => 1 + (u : ℂ) * z) z := by fun_prop
    exact a1.div a2 h1
  · have : (√u : ℂ) * (1 + x) / (1 + u * x) = ((√u * (1 + x) / (1 + u * x) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ofReal_im]
  · have hy := arc_im_pos hq hu0 hu' hθ
    have h1 : 1 + (u : ℂ) * arc q u θ ≠ 0 := one_add_u_ne hu0 hu1 (normSq_le_of_mem_closure hq hu0 hu' (by
      have := arc_mem_closure hq hu0 hu' hθ (σ := 1) ⟨zero_le_one, le_rfl⟩
      simpa using this))
    set z := arc q u θ
    have h2 : ((√u : ℂ) * (1 + z) / (1 + u * z)).im = √u * (1 - u) * z.im / normSq (1 + u * z) := by
      rw [Complex.div_im, ← sub_div]
      congr 1
      simp
      ring
    rw [h2]
    have h3 : 0 < √u := Real.sqrt_pos.2 hu0
    have h4 : 0 < 1 - u := by linarith
    have h5 := normSq_pos.2 h1
    positivity

/-- **Proposition 6 of the paper.** Let `q > 2` be real and `0 < u ≤ u_c`, and let `ξ(t)` be the cavity variable.
(a) `ξ(t)/t` is a Stieltjes function; the coefficients of `ξ(t)` and all Hankel determinants formed from them are positive.
(b) The numbers `L_1, 2 L_2, 3 L_3, …` are not the moments of a non-negative measure on the real line. In particular, `ρ(t)/t` is not a
Stieltjes function. -/
theorem proposition_6 (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ ((q - 2) / q) ^ 2) {ξ : ℂ → ℂ} (hξ : IsCavity q u ξ) :
    (IsStieltjes (quot ξ) ∧ (∀ n : ℕ, 1 ≤ n → (tcoeff ξ n).im = 0 ∧ 0 < (tcoeff ξ n).re) ∧
      ∀ k N : ℕ, 0 < Matrix.det (Matrix.of fun i j : Fin N => (tcoeff ξ (i + j + 1 + k)).re)) ∧
    (¬ ∃ μ : Measure ℝ, ∀ n : ℕ, Integrable (fun s : ℝ => s ^ n) μ ∧
      (n + 1 : ℕ) * L q u (n + 1) = ∫ s, s ^ n ∂μ) ∧
    ¬ IsStieltjes (quot fun t => Rc u (ξ t)) :=
  ⟨cavity_isStieltjes hq hu0 hu hξ, not_moment_sequence hq hu0 hu, density_not_isStieltjes hq hu0 hu hξ⟩

/-! ## The branch `ξ(t)` for `0 ≤ t < 1` and the magnetization -/

/-- The state that develops from the state with all spins up when the field decreases from infinity: a continuous solution `ξ(t)` of
`f(ξ) = κ t`, Eq. (2.4), for `0 ≤ t < 1` with `ξ(0) = 0`. Here `t = e^(-2h)` is real, and `0 < t < 1` means `h > 0`. -/
structure IsBranch (q u : ℝ) (ξ : ℝ → ℝ) : Prop where
  zero : ξ 0 = 0
  cont : ContinuousOn ξ (Ico 0 1)
  eq : ∀ t ∈ Ico (0 : ℝ) 1, f q u (ξ t) = kappa q u * t

/-- The magnetization `m(h) = 1 - 2 ρ`, `ρ = R(ξ(t))`, `t = e^(-2h)`, Eqs. (2.3) and (2.5). -/
noncomputable def mag (u : ℝ) (ξ : ℝ → ℝ) (h : ℝ) : ℝ := 1 - 2 * R u (ξ (Real.exp (-(2 * h))))

/-- The derivative of `f/κ` has the sign of `Q`, Eq. (3.1). -/
lemma hasDerivAt_hr (hu0 : 0 < u) (hu1 : u < 1) {x : ℝ} (hx : -1 < x) :
    ∃ c : ℝ, 0 < c ∧ HasDerivAt (hr q u) (c * (u * x ^ 2 - (q - 2 - q * u) * x + 1)) x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 := one_add_mul_pos hu0 hu1 hx
  have d1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x :=
    ((hasDerivAt_id x).const_add 1).log h1.ne'
  have d2 : HasDerivAt (fun x : ℝ => Real.log (1 + u * x)) (u * 1 / (1 + u * x)) x :=
    (((hasDerivAt_id x).const_mul u).const_add 1).log h2.ne'
  have d3 := ((((d1.sub d2).const_mul (q - 1)).neg).exp).mul_const (kappa q u)⁻¹
  have d4 : HasDerivAt (hr q u) (1 * (Real.exp (-((q - 1) * (Real.log (1 + x) -
      Real.log (1 + u * x)))) * (kappa q u)⁻¹) + x * (Real.exp (-((q - 1) * (Real.log (1 + x) -
      Real.log (1 + u * x)))) * (-((q - 1) * (1 / (1 + x) - u * 1 / (1 + u * x)))) *
      (kappa q u)⁻¹)) x := (hasDerivAt_id x).mul d3
  have hk := kappa_pos (q := q) hu0
  refine ⟨Real.exp (-((q - 1) * (Real.log (1 + x) - Real.log (1 + u * x)))) * (kappa q u)⁻¹ *
    ((1 + x) * (1 + u * x))⁻¹, by positivity, d4.congr_deriv ?_⟩
  generalize Real.exp (-((q - 1) * (Real.log (1 + x) - Real.log (1 + u * x)))) = E
  have n1 := h1.ne'
  have n2 := h2.ne'
  have n3 : 1 + x * u ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

lemma hr_zero : hr q u 0 = 0 := by simp [hr]

lemma hr_neg (hu0 : 0 < u) {x : ℝ} (hx : x < 0) : hr q u x < 0 :=
  mul_neg_of_neg_of_pos hx (mul_pos (Real.exp_pos _) (inv_pos.2 (kappa_pos hu0)))

lemma f_eq_hr (hu0 : 0 < u) (hu1 : u < 1) {x : ℝ} (hx : -1 < x) : f q u x = kappa q u * hr q u x := by
  rw [hr_eq hx (one_add_mul_pos hu0 hu1 hx), mul_div_cancel₀ _ (kappa_pos hu0).ne']

/-- `Q > 0` to the left of its smaller zero. -/
lemma Q_pos_of_lt_xm (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {x : ℝ} (hx : x < xm q u) :
    0 < u * x ^ 2 - (q - 2 - q * u) * x + 1 := by
  have h1 := Q_xm hq hu
  have h2 := u_xm_sq_le hq hu0 hu
  have h3 := xm_pos hq hu
  generalize q - 2 - q * u = A at *
  generalize xm q u = y at *
  have h4 : 2 * u * y ≤ A := by
    refine le_of_mul_le_mul_right ?_ h3
    nlinarith
  have h5 : u * x ^ 2 - A * x + 1 = (y - x) * (A - u * (x + y)) := by linear_combination h1
  rw [h5]
  refine mul_pos (by linarith) ?_
  nlinarith

lemma hr_strictMonoOn_xm (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    StrictMonoOn (hr q u) (Ioc (-1) (xm q u)) := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun x hx => (analyticAt_hr hu0 hu1 hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioc] at hx
  obtain ⟨c, hc, hd⟩ := hasDerivAt_hr (q := q) hu0 hu1 hx.1
  rw [hd.deriv]
  exact mul_pos hc (Q_pos_of_lt_xm hq hu0 hu hx.2)

lemma kappa_eq_sqrt (hu0 : 0 < u) : kappa q u = √u ^ (q - 2) := by
  unfold kappa
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]
  congr 1
  ring

/-- `f(u^(-1/2)) = κ`: zero field, `t = 1`. -/
lemma hr_inv_sqrt (hu0 : 0 < u) (hu1 : u < 1) : hr q u (1 / √u) = 1 := by
  have hs := Real.sqrt_pos.2 hu0
  have hx : -1 < 1 / √u := by have : 0 < 1 / √u := by positivity
                              linarith
  rw [hr_eq hx (one_add_mul_pos hu0 hu1 hx), div_eq_one_iff_eq (kappa_pos hu0).ne', kappa_eq_sqrt hu0, f]
  have h1 : (1 + u * (1 / √u)) / (1 + 1 / √u) = √u := by
    rw [div_eq_iff (by positivity)]
    nth_rw 1 [← Real.mul_self_sqrt hu0.le]
    field_simp
    ring
  rw [h1, show q - 1 = (q - 2) + 1 by ring, Real.rpow_add_one hs.ne']
  field_simp

lemma tsp_eq_hr (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) : tsp q u = hr q u (xm q u) := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hx : -1 < xm q u := by linarith [xm_pos hq hu]
  rw [hr_eq hx (one_add_mul_pos hu0 hu1 hx), tsp]

/-- **Eq. (3.36)**: `t_sp ≥ 1` for `u ≤ u_c`. -/
theorem one_le_tsp (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) : 1 ≤ tsp q u := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hs := Real.sqrt_pos.2 hu0
  have hx0 := xm_pos hq hu
  have hsx : √u * xm q u ≤ 1 := by
    have h1 : (√u * xm q u) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hu0.le]
      exact u_xm_sq_le hq hu0 hu
    by_contra hcon
    push Not at hcon
    nlinarith
  have hle : xm q u ≤ 1 / √u := by
    rw [le_div_iff₀ hs]; linarith
  have hanti : AntitoneOn (hr q u) (Icc (xm q u) (1 / √u)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (analyticAt_hr hu0 hu1 (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Icc] at hx
      exact (analyticAt_hr hu0 hu1 (by linarith [hx.1])).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      obtain ⟨c, hc, hd⟩ := hasDerivAt_hr (q := q) hu0 hu1 (show -1 < x by linarith [hx.1])
      rw [hd.deriv]
      refine mul_nonpos_of_nonneg_of_nonpos hc.le ?_
      have h1 := Q_xm hq hu
      have h2 : u * x ≤ √u := by
        have h3 : u * x ≤ u * (1 / √u) := mul_le_mul_of_nonneg_left hx.2.le hu0.le
        have h4 : u * (1 / √u) = √u := by
          nth_rw 1 [← Real.mul_self_sqrt hu0.le]
          field_simp
        linarith
      generalize q - 2 - q * u = A at *
      generalize xm q u = y at *
      have h5 : √u + u * y ≤ A := by
        refine le_of_mul_le_mul_right ?_ hx0
        nlinarith
      have h6 : u * x ^ 2 - A * x + 1 = -((x - y) * (A - u * (x + y))) := by linear_combination h1
      rw [h6, neg_nonpos]
      refine mul_nonneg (by linarith [hx.1]) ?_
      nlinarith
  rw [tsp_eq_hr hq hu0 hu, ← hr_inv_sqrt (q := q) hu0 hu1]
  exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- An analytic inverse of `f/κ` on an open set where the derivative is positive. -/
lemma exists_inverse_on (hu0 : 0 < u) (hu1 : u < 1) {S : Set ℝ} (hSo : IsOpen S) (hS1 : ∀ x ∈ S, -1 < x)
    (hpos : ∀ x ∈ S, 0 < deriv (hr q u) x) (hinj : InjOn (hr q u) S) :
    ∃ ξ : ℝ → ℝ, ∀ x ∈ S, ξ (hr q u x) = x ∧ AnalyticAt ℝ ξ (hr q u x) ∧
      ∀ᶠ t in 𝓝 (hr q u x), ξ t ∈ S ∧ hr q u (ξ t) = t := by
  refine ⟨Function.invFunOn (hr q u) S, fun x hx => ?_⟩
  set ξ : ℝ → ℝ := Function.invFunOn (hr q u) S with hξ
  have hleft : ∀ x ∈ S, ξ (hr q u x) = x := fun x hx =>
    hinj (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  have ha := analyticAt_hr (q := q) hu0 hu1 (hS1 x hx)
  have hd := (hpos x hx).ne'
  have h1 := ha.analyticAt_localInverse hd
  have h2 := HasStrictDerivAt.eventually_left_inverse ha.hasStrictDerivAt hd
  have h3 := HasStrictDerivAt.eventually_right_inverse ha.hasStrictDerivAt hd
  set ψ := HasStrictDerivAt.localInverse (hr q u) (deriv (hr q u) x) x ha.hasStrictDerivAt hd
  have h4 : ψ (hr q u x) = x := h2.self_of_nhds
  have h5 : ∀ᶠ t in 𝓝 (hr q u x), ψ t ∈ S := by
    have h6 := h1.continuousAt.tendsto
    rw [h4] at h6
    exact h6.eventually (hSo.mem_nhds hx)
  have h6 : ξ =ᶠ[𝓝 (hr q u x)] ψ := by
    filter_upwards [h3, h5] with t ht1 ht2
    have := hleft (ψ t) ht2
    rwa [ht1] at this
  refine ⟨hleft x hx, h1.congr h6.symm, ?_⟩
  filter_upwards [h3, h5, h6] with t ht1 ht2 ht3
  rw [ht3]
  exact ⟨ht2, ht1⟩

/-- For `u ≤ u_c` the solution is analytic for `0 ≤ t < t_sp`. -/
lemma exists_solution_low (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    ∃ ξ : ℝ → ℝ, ξ 0 = 0 ∧ (∀ t ∈ Ico 0 (tsp q u), AnalyticAt ℝ ξ t ∧ 0 ≤ ξ t ∧ ξ t < xm q u ∧ hr q u (ξ t) = t) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f q u (ξ t) = kappa q u * t := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hx0 := xm_pos hq hu
  have hmono := hr_strictMonoOn_xm hq hu0 hu
  obtain ⟨ξ, hξ⟩ := exists_inverse_on (q := q) hu0 hu1 (S := Ioo (-1) (xm q u)) isOpen_Ioo (fun x hx => hx.1)
    (fun x hx => by
      obtain ⟨c, hc, hd⟩ := hasDerivAt_hr (q := q) hu0 hu1 hx.1
      rw [hd.deriv]
      exact mul_pos hc (Q_pos_of_lt_xm hq hu0 hu hx.2))
    (hmono.injOn.mono Ioo_subset_Ioc_self)
  have h0 : (0 : ℝ) ∈ Ioo (-1) (xm q u) := ⟨by norm_num, hx0⟩
  refine ⟨ξ, ?_, fun t ht => ?_, ?_⟩
  · have := (hξ 0 h0).1
    rwa [hr_zero] at this
  · -- intermediate values
    have hcont : ContinuousOn (hr q u) (Icc 0 (xm q u)) := fun x hx =>
      (analyticAt_hr hu0 hu1 (by linarith [hx.1])).continuousAt.continuousWithinAt
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hx0.le hcont
      (show t ∈ Icc (hr q u 0) (hr q u (xm q u)) from ⟨by rw [hr_zero]; exact ht.1, by
        rw [← tsp_eq_hr hq hu0 hu]; exact ht.2.le⟩)
    have hx2 : x < xm q u := by
      refine lt_of_le_of_ne hx.2 fun h => ?_
      rw [h, ← tsp_eq_hr hq hu0 hu] at hxt
      exact ht.2.ne hxt.symm
    obtain ⟨h1, h2, h3⟩ := hξ x ⟨by linarith [hx.1], hx2⟩
    rw [hxt] at h1 h2
    exact ⟨h2, by rw [h1]; exact hx.1, by rw [h1]; exact hx2, by rw [h1, hxt]⟩
  · have := (hξ 0 h0).2.2
    rw [hr_zero] at this
    filter_upwards [this] with t ht
    rw [f_eq_hr hu0 hu1 ht.1.1, ht.2]

/-! ### Uniqueness of the branch -/

lemma IsBranch.nonneg (hu0 : 0 < u) (hu1 : u < 1) {ξ : ℝ → ℝ} (hξ : IsBranch q u ξ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    0 ≤ ξ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy⟩ : ∃ y, y = max (ξ t) (-1 / 2) := ⟨_, rfl⟩
  have hy1 : -1 < y := by rw [hy]; exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hy2 : y < 0 := by rw [hy]; exact max_lt hcon (by norm_num)
  have hcont : ContinuousOn ξ (Icc 0 t) := hξ.cont.mono fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc' ht.1 hcont (show y ∈ Icc (ξ t) (ξ 0) from
    ⟨by rw [hy]; exact le_max_left _ _, by rw [hξ.zero]; exact hy2.le⟩)
  have h1 := hξ.eq s ⟨hs.1, hs.2.trans_lt ht.2⟩
  rw [hsy, f_eq_hr hu0 hu1 hy1] at h1
  have h2 := mul_left_cancel₀ (kappa_pos hu0).ne' h1
  have h3 := hr_neg (q := q) hu0 hy2
  linarith [hs.1]

lemma IsBranch.hr_eq (hu0 : 0 < u) (hu1 : u < 1) {ξ : ℝ → ℝ} (hξ : IsBranch q u ξ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    hr q u (ξ t) = t := by
  have h1 := hξ.eq t ht
  rw [f_eq_hr hu0 hu1 (by linarith [hξ.nonneg hu0 hu1 ht])] at h1
  exact mul_left_cancel₀ (kappa_pos hu0).ne' h1

lemma IsBranch.lt_xm (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {ξ : ℝ → ℝ} (hξ : IsBranch q u ξ) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : ξ t < xm q u := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  by_contra hcon
  push Not at hcon
  have hcont : ContinuousOn ξ (Icc 0 t) := hξ.cont.mono fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc ht.1 hcont (show xm q u ∈ Icc (ξ 0) (ξ t) from
    ⟨by rw [hξ.zero]; exact (xm_pos hq hu).le, hcon⟩)
  have h1 := hξ.hr_eq hu0 hu1 (t := s) ⟨hs.1, hs.2.trans_lt ht.2⟩
  rw [hsy, ← tsp_eq_hr hq hu0 hu] at h1
  linarith [one_le_tsp hq hu0 hu, hs.2, ht.2]

/-! ## The high-field series up to `t = 1` -/

/-- `n |L_n| t_sp^n` is bounded. -/
lemma coeff_bound (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, |n * L q u n| * tsp q u ^ n ≤ C := by
  have hT := tsp_pos hq hu0 hu
  have h1 := (mfun_rho hq hu0 hu 1).1
  simp only [Polynomial.eval_one, mul_one] at h1
  set J := ∫ θ in (0 : ℝ)..π, |wR q u θ| with hJ
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => abs_nonneg _
  refine ⟨tsp q u * (1 / π * J), by positivity, fun n => ?_⟩
  rcases n with _ | n
  · simp; positivity
  have h2 := (integral_representation hq hu0 hu (n + 1)).2
  have h3 : ‖∫ θ in (0 : ℝ)..π, (Rc u (arc q u θ)).im * (tau q u θ ^ (n + 1))⁻¹ * (deriv (tau q u) θ / tau q u θ)‖ ≤
      ∫ θ in (0 : ℝ)..π, (tsp q u ^ n)⁻¹ * |wR q u θ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le ?_ (h1.abs.const_mul _)
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton π)] with θ hθ hmem
    have hθ' : θ < π := lt_of_le_of_ne hmem.2 hθ
    have h4 := tsp_lt_tau hq hu0 hu hmem.1 hθ'
    have hτ := tau_pos (q := q) hu0 θ
    have h5 : (Rc u (arc q u θ)).im * (tau q u θ ^ (n + 1))⁻¹ * (deriv (tau q u) θ / tau q u θ) =
        (tau q u θ ^ n)⁻¹ * wR q u θ := by
      rw [wR, pow_succ, mul_inv]; ring
    rw [h5, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hτ n))]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hT n) (pow_le_pow_left₀ hT.le h4.le n)) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul, ← hJ, Real.norm_eq_abs] at h3
  rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
  calc _ ≤ 1 / π * ((tsp q u ^ n)⁻¹ * J) * tsp q u ^ (n + 1) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

/-- **The expansion (2.6) holds up to `t = 1`** for `u ≤ u_c`: `ρ(t) = R(ξ(t)) = ∑ n L_n t^n` for all `0 ≤ t < 1`. -/
theorem density_hasSum (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {ξ : ℝ → ℝ} (hξ : IsBranch q u ξ) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : HasSum (fun n : ℕ => n * L q u n * t ^ n) (R u (ξ t)) := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hT := tsp_pos hq hu0 hu
  have hT1 := one_le_tsp hq hu0 hu
  obtain ⟨ξ₀, h00, h0, h0e⟩ := exists_solution_low hq hu0 hu
  -- the branch is the analytic solution
  have heq : ξ t = ξ₀ t := by
    obtain ⟨-, h1, h2, h3⟩ := h0 t ⟨ht.1, ht.2.trans_le hT1⟩
    refine (hr_strictMonoOn_xm hq hu0 hu).injOn ⟨by linarith [hξ.nonneg hu0 hu1 ht], (hξ.lt_xm hq hu0 hu ht).le⟩
      ⟨by linarith, h2.le⟩ ?_
    rw [hξ.hr_eq hu0 hu1 ht, h3]
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ fun n : ℕ => (n * L q u n : ℝ) with hp
  obtain ⟨C, hC0, hC⟩ := coeff_bound hq hu0 hu
  have hrad : ((tsp q u).toNNReal : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound C fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hT.le]
    exact hC n
  have hrad0 : 0 < p.radius := lt_of_lt_of_le (by simpa using hT) hrad
  have hfp := p.hasFPowerSeriesOnBall hrad0
  have hmem : ∀ s ∈ Ico 0 (tsp q u), s ∈ Metric.eball (0 : ℝ) p.radius := fun s hs => by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hrad
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hs.1, ENNReal.ofReal]
    exact_mod_cast (Real.toNNReal_lt_toNNReal_iff hT).2 hs.2
  have hsum : ∀ s ∈ Metric.eball (0 : ℝ) p.radius, HasSum (fun n : ℕ => n * L q u n * s ^ n) (p.sum s) := fun s hs => by
    have h1 := hfp.hasSum hs
    rw [zero_add] at h1
    refine h1.congr_fun fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hR : ∀ s ∈ Ico 0 (tsp q u), AnalyticAt ℝ (fun s => R u (ξ₀ s)) s := fun s hs =>
    AnalyticAt.comp (g := R u) (f := ξ₀) (analyticAt_R hu0 (h0 s hs).2.1) (h0 s hs).1
  have h00T : (0 : ℝ) ∈ Ico 0 (tsp q u) := ⟨le_rfl, hT⟩
  have hnear : (fun s => R u (ξ₀ s)) =ᶠ[𝓝 0] p.sum := by
    have h1 := density_series hu0 hu1 h00 (h0 0 h00T).1.continuousAt h0e
    filter_upwards [h1, Metric.eball_mem_nhds (0 : ℝ) hrad0] with s hs1 hs2
    exact hs1.unique (hsum s hs2)
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := Ico 0 (tsp q u)) (𝕜 := ℝ) (fun s hs => hR s hs)
    (fun s hs => hfp.analyticAt_of_mem (hmem s hs)) isPreconnected_Ico h00T hnear
  have htT : t ∈ Ico 0 (tsp q u) := ⟨ht.1, ht.2.trans_le hT1⟩
  rw [heq, show R u (ξ₀ t) = p.sum t from hEq htT]
  exact hsum t (hmem t htT)

/-! ## Derivatives of the magnetization, Eq. (5.1) -/

/-- The series `∑ (2n)^k n L_n e^(-2nh)`. -/
noncomputable def dser (q u : ℝ) (k : ℕ) (h : ℝ) : ℝ :=
  ∑' n : ℕ, (2 * n : ℝ) ^ k * (n * L q u n) * Real.exp (-(2 * n * h))

/-- A summable majorant for `n`-th powers of `e^(-h)`. -/
lemma summable_majorant (k : ℕ) (C : ℝ) {h : ℝ} (hh : 0 < h) :
    Summable fun n : ℕ => 2 ^ k * C * ((n : ℝ) ^ k * Real.exp (-h) ^ n) := by
  have h1 : ‖Real.exp (-h)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have h2 : Summable fun n : ℕ => (n : ℝ) ^ k * Real.exp (-h) ^ n := summable_pow_mul_geometric_of_norm_lt_one k h1
  exact h2.mul_left (2 ^ k * C)

lemma term_bound {C : ℝ} (hC : ∀ n : ℕ, |n * L q u n| ≤ C) (k n : ℕ) {h y : ℝ} (hy : h ≤ 2 * y) :
    ‖(2 * n : ℝ) ^ k * (n * L q u n) * Real.exp (-(2 * n * y))‖ ≤ 2 ^ k * C * ((n : ℝ) ^ k * Real.exp (-h) ^ n) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : Real.exp (-(2 * n * y)) ≤ Real.exp (-h) ^ n := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos (Real.exp_pos _), mul_pow]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC n)
  calc 2 ^ k * (n : ℝ) ^ k * |n * L q u n| * Real.exp (-(2 * n * y)) ≤
        2 ^ k * (n : ℝ) ^ k * C * Real.exp (-h) ^ n := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hC n) (by positivity)) h1 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

lemma summable_dser {C : ℝ} (hC : ∀ n : ℕ, |n * L q u n| ≤ C) (k : ℕ) {h : ℝ} (hh : 0 < h) :
    Summable fun n : ℕ => (2 * n : ℝ) ^ k * (n * L q u n) * Real.exp (-(2 * n * h)) :=
  Summable.of_norm_bounded (summable_majorant k C hh) fun n => term_bound hC k n (by linarith)

/-- Differentiation term by term. -/
lemma hasDerivAt_dser {C : ℝ} (hC : ∀ n : ℕ, |n * L q u n| ≤ C) (k : ℕ) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (dser q u k) (-dser q u (k + 1) h) h := by
  have h1 := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (t := Ioi (h / 2)) (y₀ := h) (y := h)
    (g := fun (n : ℕ) (y : ℝ) => (2 * n : ℝ) ^ k * (n * L q u n) * Real.exp (-(2 * n * y)))
    (g' := fun (n : ℕ) (y : ℝ) => -((2 * n : ℝ) ^ (k + 1) * (n * L q u n) * Real.exp (-(2 * n * y))))
    (summable_majorant (k + 1) C hh) isOpen_Ioi isPreconnected_Ioi
    (fun n y _ => by
      have h2 : HasDerivAt (fun y : ℝ => -(2 * n * y)) (-(2 * n * 1)) y :=
        ((hasDerivAt_id y).const_mul (2 * n : ℝ)).neg
      refine (h2.exp.const_mul ((2 * n : ℝ) ^ k * (n * L q u n))).congr_deriv ?_
      ring)
    (fun n y hy => by
      rw [norm_neg]
      exact term_bound hC (k + 1) n (by linarith [mem_Ioi.1 hy]))
    (mem_Ioi.2 (by linarith)) (summable_dser hC k hh) (mem_Ioi.2 (by linarith))
  refine h1.congr_deriv ?_
  rw [tsum_neg, dser]

/-- For `u ≤ u_c` and `h > 0` the magnetization is `m = 1 - 2 ∑ n L_n e^(-2nh)`, Eq. (1.2). -/
lemma mag_eq_dser (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {ξ : ℝ → ℝ} (hξ : IsBranch q u ξ) {h : ℝ} (hh : 0 < h) :
    mag u ξ h = 1 - 2 * dser q u 0 h := by
  have ht : Real.exp (-(2 * h)) ∈ Ico (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.2 (by linarith)⟩
  have h1 := density_hasSum hq hu0 hu hξ ht
  rw [mag, ← h1.tsum_eq, dser]
  congr 2
  refine tsum_congr fun n => ?_
  rw [pow_zero, one_mul, ← Real.exp_nat_mul]
  congr 2
  ring

lemma iteratedDeriv_mag (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {ξ : ℝ → ℝ} (hξ : IsBranch q u ξ) (k : ℕ) :
    ∀ h : ℝ, 0 < h → iteratedDeriv (k + 1) (mag u ξ) h = (-1) ^ k * 2 * dser q u (k + 1) h := by
  obtain ⟨C, -, hC'⟩ := coeff_bound hq hu0 hu
  have hT1 := one_le_tsp hq hu0 hu
  have hC : ∀ n : ℕ, |n * L q u n| ≤ C := fun n =>
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hT1)).trans (hC' n)
  induction k with
  | zero =>
    intro h hh
    rw [zero_add, iteratedDeriv_one]
    have h1 : mag u ξ =ᶠ[𝓝 h] fun h => 1 - 2 * dser q u 0 h := by
      filter_upwards [lt_mem_nhds hh] with y hy
      exact mag_eq_dser hq hu0 hu hξ hy
    rw [h1.deriv_eq, (((hasDerivAt_dser hC 0 hh).const_mul 2).const_sub 1).deriv]
    ring
  | succ k ih =>
    intro h hh
    rw [iteratedDeriv_succ]
    have h1 : iteratedDeriv (k + 1) (mag u ξ) =ᶠ[𝓝 h] fun h => (-1) ^ k * 2 * dser q u (k + 1) h := by
      filter_upwards [lt_mem_nhds hh] with y hy
      exact ih y hy
    rw [h1.deriv_eq, ((hasDerivAt_dser hC (k + 1) hh).const_mul _).deriv]
    ring

/-- **Eq. (5.1)**: for `u ≤ u_c`, `h > 0` and `k ≥ 1`
`(-1)^(k+1) ∂^k m/∂h^k = ∑_{n ≥ 1} (2n)^(k+1) L_n e^(-2nh)`. -/
theorem derivatives_series (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ ((q - 2) / q) ^ 2) {ξ : ℝ → ℝ} (hξ : IsBranch q u ξ)
    {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : 0 < h) :
    HasSum (fun n : ℕ => (2 * n : ℝ) ^ (k + 1) * L q u n * Real.exp (-(2 * n * h)))
      ((-1) ^ (k + 1) * iteratedDeriv k (mag u ξ) h) := by
  have hu' : u ≤ uc q := hu
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨C, -, hC'⟩ := coeff_bound hq hu0 hu'
  have hC : ∀ n : ℕ, |n * L q u n| ≤ C := fun n =>
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (one_le_tsp hq hu0 hu'))).trans (hC' n)
  have h1 := ((summable_dser hC (k + 1) hh).hasSum).mul_left 2
  have h2 : (-1) ^ (k + 1 + 1) * iteratedDeriv (k + 1) (mag u ξ) h = 2 * dser q u (k + 1) h := by
    rw [iteratedDeriv_mag hq hu0 hu' hξ k h hh]
    have : (-1 : ℝ) ^ (k + 1 + 1) * ((-1) ^ k * 2 * dser q u (k + 1) h) = ((-1) ^ 2) ^ (k + 1) * 2 * dser q u (k + 1) h := by
      rw [← pow_mul]; ring
    rw [this]
    norm_num
  rw [h2]
  refine h1.congr_fun fun n => ?_
  ring

/-- For `u ≤ u_c` all inequalities (c) are strict. -/
lemma derivatives_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ ((q - 2) / q) ^ 2) {ξ : ℝ → ℝ} (hξ : IsBranch q u ξ)
    {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : 0 < h) : 0 < (-1) ^ (k + 1) * iteratedDeriv k (mag u ξ) h := by
  have h1 := derivatives_series hq hu0 hu hξ hk hh
  have hL := (all_pos_iff hq hu0 ((show u ≤ uc q from hu).trans_lt (uc_lt_one hq))).2 hu
  rw [← h1.tsum_eq]
  refine h1.summable.tsum_pos (fun n => ?_) 1 ?_
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · have := hL n h0
      positivity
  · have := hL 1 le_rfl
    positivity

/-! ## Above the critical temperature: `m` is odd, and `m''' ≥ 0` for all `h > 0` is impossible -/

/-- `f(1/(u ξ)) f(ξ) = κ^2`: reversal of all spins. -/
lemma hr_mul_inv (hu0 : 0 < u) {x : ℝ} (hx : 0 < x) : hr q u (1 / (u * x)) * hr q u x = 1 := by
  have hux : 0 < u * x := mul_pos hu0 hx
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + u * x := by linarith
  have e1 : Real.log (1 + 1 / (u * x)) = Real.log (1 + u * x) - Real.log u - Real.log x := by
    rw [show 1 + 1 / (u * x) = (1 + u * x) / (u * x) by field_simp; ring, Real.log_div h2.ne' hux.ne',
      Real.log_mul hu0.ne' hx.ne']
    ring
  have e2 : Real.log (1 + u * (1 / (u * x))) = Real.log (1 + x) - Real.log x := by
    rw [show 1 + u * (1 / (u * x)) = (1 + x) / x by field_simp; ring, Real.log_div h1.ne' hx.ne']
  have e3 : kappa q u = Real.exp ((q - 2) / 2 * Real.log u) := by
    rw [kappa, Real.rpow_def_of_pos hu0]; ring_nf
  have e4 : 1 / (u * x) * x = Real.exp (-Real.log u) := by
    rw [Real.exp_neg, Real.exp_log hu0]; field_simp
  rw [hr, hr, e1, e2, e3, ← Real.exp_neg]
  calc _ = 1 / (u * x) * x * (Real.exp (-((q - 1) * (Real.log (1 + u * x) - Real.log u - Real.log x -
          (Real.log (1 + x) - Real.log x)))) * Real.exp (-((q - 2) / 2 * Real.log u)) *
        (Real.exp (-((q - 1) * (Real.log (1 + x) - Real.log (1 + u * x)))) *
          Real.exp (-((q - 2) / 2 * Real.log u)))) := by ring
    _ = 1 := by
      rw [e4, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
      ring

/-- `R(1/(u ξ)) = 1 - R(ξ)`. -/
lemma R_inv (hu0 : 0 < u) {x : ℝ} (hx : 0 < x) : R u (1 / (u * x)) = 1 - R u x := by
  have h1 : 0 < 1 + 2 * u * x + u * x ^ 2 := by positivity
  have h2 : 1 + 2 * u * (1 / (u * x)) + u * (1 / (u * x)) ^ 2 = (1 + 2 * u * x + u * x ^ 2) / (u * x ^ 2) := by
    field_simp
    ring
  rw [R, R, h2, eq_sub_iff_add_eq, div_div_eq_mul_div, ← add_div, div_eq_one_iff_eq h1.ne']
  field_simp
  ring

/-- **Eq. (5.2)**, the reversal of all spins: `f(1/(u ξ)) = κ^2/f(ξ)` and `R(1/(u ξ)) = 1 - R(ξ)` for `ξ > 0`. -/
theorem reversal (hu0 : 0 < u) (hu1 : u < 1) {x : ℝ} (hx : 0 < x) :
    f q u (1 / (u * x)) = kappa q u ^ 2 / f q u x ∧ R u (1 / (u * x)) = 1 - R u x := by
  refine ⟨?_, R_inv hu0 hx⟩
  have h1 : 0 < 1 / (u * x) := by positivity
  have h2 := hr_mul_inv (q := q) hu0 hx
  have h3 : hr q u x ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact zero_ne_one h2
  have hk := (kappa_pos (q := q) hu0).ne'
  rw [f_eq_hr hu0 hu1 (by linarith), f_eq_hr hu0 hu1 (by linarith), eq_div_iff (mul_ne_zero hk h3)]
  linear_combination kappa q u ^ 2 * h2

/-- For `u_c < u < 1` there is a magnetization on the whole field axis: analytic, odd, bounded by one, and equal to the magnetization of the
branch for `h > 0`; it tends to `1` for `h → ∞`. -/
lemma exists_mag_high (hq : 2 < q) (hu : uc q < u) (hu0 : 0 < u) (hu1 : u < 1) {ξ : ℝ → ℝ} (hξ : IsBranch q u ξ) :
    ∃ M : ℝ → ℝ, (∀ h, AnalyticAt ℝ M h) ∧ (∀ h, M (-h) = -M h) ∧ (∀ h, |M h| ≤ 1) ∧ (∀ h, 0 < h → M h = mag u ξ h) ∧
      Tendsto M atTop (𝓝 1) := by
  have hmono := hr_strictMonoOn hq hu hu0 hu1
  obtain ⟨ξ₀, h0⟩ := exists_inverse_on (q := q) hu0 hu1 (S := Ioi (-1)) isOpen_Ioi (fun x hx => hx)
    (fun x hx => deriv_hr_pos hq hu hu0 hu1 hx) hmono.injOn
  have hprop : ∀ t, 0 ≤ t → AnalyticAt ℝ ξ₀ t ∧ 0 ≤ ξ₀ t ∧ hr q u (ξ₀ t) = t := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := hr_surj (q := q) hq hu0 hu1 ht
    obtain ⟨h1, h2, h3⟩ := h0 x (show (-1 : ℝ) < x by linarith)
    exact ⟨h2, by rw [h1]; exact hx, by rw [h1]⟩
  have hpos : ∀ t, 0 < t → 0 < ξ₀ t := by
    intro t ht
    obtain ⟨-, h1, h2⟩ := hprop t ht.le
    refine lt_of_le_of_ne h1 fun h => ?_
    rw [← h, hr_zero] at h2
    exact ht.ne h2
  have hexp : ∀ h : ℝ, 0 < Real.exp (-(2 * h)) := fun h => Real.exp_pos _
  refine ⟨mag u ξ₀, fun h => ?_, fun h => ?_, fun h => ?_, fun h hh => ?_, ?_⟩
  · -- analytic
    obtain ⟨h1, h2, -⟩ := hprop _ (hexp h).le
    have a1 : AnalyticAt ℝ (fun h : ℝ => Real.exp (-(2 * h))) h := by fun_prop
    have a2 : AnalyticAt ℝ (fun h : ℝ => ξ₀ (Real.exp (-(2 * h)))) h :=
      AnalyticAt.comp (g := ξ₀) (f := fun h : ℝ => Real.exp (-(2 * h))) h1 a1
    have a3 : AnalyticAt ℝ (fun h : ℝ => R u (ξ₀ (Real.exp (-(2 * h))))) h :=
      AnalyticAt.comp (g := R u) (f := fun h : ℝ => ξ₀ (Real.exp (-(2 * h)))) (analyticAt_R hu0 h2) a2
    exact analyticAt_const.sub (analyticAt_const.mul a3)
  · -- odd
    have ht := hexp h
    have hx := hpos _ ht
    obtain ⟨-, -, h2⟩ := hprop _ ht.le
    have h3 : ξ₀ (Real.exp (-(2 * -h))) = 1 / (u * ξ₀ (Real.exp (-(2 * h)))) := by
      obtain ⟨-, h4, h5⟩ := hprop _ (hexp (-h)).le
      have h6 : 0 < 1 / (u * ξ₀ (Real.exp (-(2 * h)))) := by positivity
      refine hmono.injOn (show (-1 : ℝ) < ξ₀ (Real.exp (-(2 * -h))) by linarith)
        (show (-1 : ℝ) < 1 / (u * ξ₀ (Real.exp (-(2 * h)))) by linarith) ?_
      have h7 := hr_mul_inv (q := q) hu0 hx
      rw [h2] at h7
      rw [h5, eq_div_of_mul_eq ht.ne' h7, eq_div_iff ht.ne', ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    rw [mag, mag, h3, R_inv hu0 hx]
    ring
  · -- bounded
    obtain ⟨-, h1, -⟩ := hprop _ (hexp h).le
    obtain ⟨h2, h3⟩ := R_bounds hu0 h1
    rw [mag, abs_le]
    constructor <;> linarith
  · -- equal to the branch
    have ht : Real.exp (-(2 * h)) ∈ Ico (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.2 (by linarith)⟩
    obtain ⟨-, h1, h2⟩ := hprop _ ht.1
    have h3 : ξ₀ (Real.exp (-(2 * h))) = ξ (Real.exp (-(2 * h))) := by
      refine hmono.injOn (show (-1 : ℝ) < _ by linarith) (show (-1 : ℝ) < _ by linarith [hξ.nonneg hu0 hu1 ht]) ?_
      rw [h2, hξ.hr_eq hu0 hu1 ht]
    rw [mag, mag, h3]
  · -- limit
    have h1 : Tendsto (fun h : ℝ => Real.exp (-(2 * h))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    obtain ⟨h2, h3, h4⟩ := hprop 0 le_rfl
    have h5 : ξ₀ 0 = 0 := by
      have := (h0 0 (show (-1 : ℝ) < 0 by norm_num)).1
      rwa [hr_zero] at this
    have h6 : ContinuousAt (fun t => 1 - 2 * R u (ξ₀ t)) 0 :=
      (analyticAt_const.sub (analyticAt_const.mul
        (AnalyticAt.comp (g := R u) (f := ξ₀) (analyticAt_R hu0 h3) h2))).continuousAt
    have h7 := h6.tendsto.comp h1
    have h8 : 1 - 2 * R u (ξ₀ 0) = 1 := by rw [h5]; simp [R]
    rw [h8] at h7
    exact h7

/-- **An odd function that tends to a positive limit has a negative third derivative somewhere.** Let `M` be odd and twice continuously
differentiable, let `M''` be differentiable for `h > 0`, and let `M(h) → ℓ > 0` for `h → ∞` (so that `M` is bounded). Then
`M'''(h) < 0` for some `h > 0`. No other property of the magnetization is used in the step from (d) to (a) of Corollary 7. -/
theorem third_derivative_neg_somewhere {M : ℝ → ℝ} {ℓ : ℝ} (hodd : ∀ h, M (-h) = -M h) (hC2 : ContDiff ℝ 2 M)
    (hd3 : DifferentiableOn ℝ (iteratedDeriv 2 M) (Ioi 0)) (hℓ : 0 < ℓ) (hlim : Tendsto M atTop (𝓝 ℓ)) :
    ∃ h : ℝ, 0 < h ∧ iteratedDeriv 3 M h < 0 := by
  by_contra hcon
  push Not at hcon
  have hd0 : Differentiable ℝ M := hC2.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv M) := by
    have := hC2.differentiable_iteratedDeriv 1 (by norm_num)
    rwa [iteratedDeriv_one] at this
  have hc2 : Continuous (iteratedDeriv 2 M) := hC2.continuous_iteratedDeriv 2 le_rfl
  -- `M''(0) = 0`
  have h2 : iteratedDeriv 2 M 0 = 0 := by
    have h3 := iteratedDeriv_comp_neg 2 M 0
    have h4 : (fun x => M (-x)) = -M := by ext x; simp [hodd]
    rw [h4, iteratedDeriv_neg] at h3
    simp at h3
    linarith
  -- `M'' ≥ 0` for `h ≥ 0`
  have hm2 : MonotoneOn (iteratedDeriv 2 M) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hc2.continuousOn ?_ fun x hx => ?_
    · rw [interior_Ici]; exact hd3
    · rw [interior_Ici] at hx
      rw [← iteratedDeriv_succ]
      exact hcon x hx
  have hm1 : MonotoneOn (deriv M) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hd1.continuous.continuousOn
      hd1.differentiableOn fun x hx => ?_
    rw [interior_Ici] at hx
    have h3 := hm2 (mem_Ici.2 le_rfl) (mem_Ici.2 (le_of_lt hx)) (le_of_lt hx)
    rw [h2, iteratedDeriv_succ, iteratedDeriv_one] at h3
    exact h3
  -- `M' ≤ 0` for `h ≥ 0`, since `M` is bounded
  have h1 : ∀ h, 0 ≤ h → deriv M h ≤ 0 := by
    intro h hh
    by_contra hc
    push Not at hc
    obtain ⟨T', -, hT'⟩ := grow_one (φ := M) (fun t _ => hd0 t) hh hc
      (fun t ht => hm1 (mem_Ici.2 hh) (mem_Ici.2 (hh.trans ht)) ht) (ℓ + 1)
    obtain ⟨T, hT1, hT2⟩ := ((hlim.eventually_lt_const (lt_add_one ℓ)).and (eventually_ge_atTop T')).exists
    exact absurd (hT' T hT2) (not_le.2 hT1)
  have hanti : AntitoneOn M (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hd0.continuous.continuousOn hd0.differentiableOn
      fun x hx => h1 x (interior_subset hx)
  have h0 : M 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linarith
  have h3 : ℓ ≤ 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
    have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hh) hh
    rwa [h0] at this
  linarith

/-! ## Corollary 7 -/

/-- The branch exists for every `0 < u < 1`. -/
theorem exists_isBranch (hq : 2 < q) (hu0 : 0 < u) (hu1 : u < 1) : ∃ ξ : ℝ → ℝ, IsBranch q u ξ := by
  rcases le_or_gt u (uc q) with hu | hu
  · obtain ⟨ξ, h0, h1, -⟩ := exists_solution_low hq hu0 hu
    have hT := one_le_tsp hq hu0 hu
    refine ⟨ξ, h0, fun t ht => (h1 t ⟨ht.1, ht.2.trans_le hT⟩).1.continuousAt.continuousWithinAt, fun t ht => ?_⟩
    obtain ⟨-, h2, -, h3⟩ := h1 t ⟨ht.1, ht.2.trans_le hT⟩
    rw [f_eq_hr hu0 hu1 (by linarith), h3]
  · obtain ⟨ξ, h0, h1, h2, h3, -⟩ := exists_solution hq hu hu0 hu1
    exact ⟨ξ, h0, fun t ht => (h1 t ht.1).continuousAt.continuousWithinAt, fun t ht => h3 t ht.1⟩

/-- The branch is unique on `0 ≤ t < 1`. -/
theorem IsBranch.unique (hq : 2 < q) (hu0 : 0 < u) (hu1 : u < 1) {ξ₁ ξ₂ : ℝ → ℝ} (h1 : IsBranch q u ξ₁)
    (h2 : IsBranch q u ξ₂) : EqOn ξ₁ ξ₂ (Ico 0 1) := by
  intro t ht
  have p1 := h1.nonneg hu0 hu1 ht
  have p2 := h2.nonneg hu0 hu1 ht
  have he : hr q u (ξ₁ t) = hr q u (ξ₂ t) := by rw [h1.hr_eq hu0 hu1 ht, h2.hr_eq hu0 hu1 ht]
  rcases le_or_gt u (uc q) with hu | hu
  · exact (hr_strictMonoOn_xm hq hu0 hu).injOn ⟨by linarith, (h1.lt_xm hq hu0 hu ht).le⟩
      ⟨by linarith, (h2.lt_xm hq hu0 hu ht).le⟩ he
  · exact (hr_strictMonoOn hq hu hu0 hu1).injOn (show (-1 : ℝ) < _ by linarith) (show (-1 : ℝ) < _ by linarith) he

/-- **The branch from the equations of the lattice.** Let `y(t)` be a continuous solution of the tree recursion (2.2) for
`0 ≤ t < 1` with `y(0) = 0`, and let `ρ(t)` be the density of reversed spins, Eq. (2.3). Then `ξ = y/√u` is the branch, and
`ρ = R(ξ)`, so that `1 - 2 ρ` is the magnetization `mag`. -/
theorem isBranch_of_recursion (hu0 : 0 < u) (hu1 : u < 1) {y ρ : ℝ → ℝ} (hy0 : y 0 = 0) (hcont : ContinuousOn y (Ico 0 1))
    (hrec : ∀ t ∈ Ico (0 : ℝ) 1, y t = t * ((√u + y t) / (1 + √u * y t)) ^ (q - 1))
    (hρ : ∀ t ∈ Ico (0 : ℝ) 1, ρ t ≠ 1 ∧ ρ t / (1 - ρ t) = t * ((√u + y t) / (1 + √u * y t)) ^ q) :
    IsBranch q u (fun t => y t / √u) ∧ ∀ t ∈ Ico (0 : ℝ) 1, ρ t = R u (y t / √u) := by
  have hs : 0 < √u := Real.sqrt_pos.2 hu0
  have hsq : √u * √u = u := Real.mul_self_sqrt hu0.le
  have hk := kappa_eq_sqrt (q := q) hu0
  -- `y ≥ 0`
  have hy : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ y t := by
    intro t ht
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz⟩ : ∃ z, z = max (y t) (-√u / 2) := ⟨_, rfl⟩
    have hz1 : -√u < z := by rw [hz]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hz2 : z < 0 := by rw [hz]; exact max_lt hcon (by linarith)
    obtain ⟨s, hs1, hsz⟩ := intermediate_value_Icc' ht.1
      (hcont.mono fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩) (show z ∈ Icc (y t) (y 0) from
        ⟨by rw [hz]; exact le_max_left _ _, by rw [hy0]; exact hz2.le⟩)
    have h1 := hrec s ⟨hs1.1, hs1.2.trans_lt ht.2⟩
    rw [hsz] at h1
    have h2 : 0 < 1 + √u * z := by nlinarith
    have h3 : 0 ≤ ((√u + z) / (1 + √u * z)) ^ (q - 1) := Real.rpow_nonneg (div_nonneg (by linarith) h2.le) _
    have h4 := mul_nonneg hs1.1 h3
    linarith
  -- pointwise algebra with `y = √u ξ`
  have key : ∀ t ∈ Ico (0 : ℝ) 1, f q u (y t / √u) = kappa q u * t ∧ ρ t = R u (y t / √u) := by
    intro t ht
    have h1 := hrec t ht
    obtain ⟨h4, h5⟩ := hρ t ht
    set x := y t / √u with hx
    have hx0 : 0 ≤ x := div_nonneg (hy t ht) hs.le
    have hyx : y t = √u * x := by rw [hx]; field_simp
    have p1 : 0 < 1 + x := by linarith
    have p2 : 0 < 1 + u * x := by positivity
    have h2 : (√u + y t) / (1 + √u * y t) = √u * ((1 + x) / (1 + u * x)) := by
      rw [hyx, ← mul_assoc, hsq]; ring
    have h3 : √u ^ (q - 1) = √u ^ (q - 2) * √u := by
      rw [← Real.rpow_add_one hs.ne']; congr 1; ring
    have h6 : 0 < ((1 + x) / (1 + u * x)) ^ (q - 1) := Real.rpow_pos_of_pos (div_pos p1 p2) _
    constructor
    · rw [h2, Real.mul_rpow hs.le (div_pos p1 p2).le, hyx, h3] at h1
      have h7 : x = t * √u ^ (q - 2) * ((1 + x) / (1 + u * x)) ^ (q - 1) := by
        have : √u * x = √u * (t * √u ^ (q - 2) * ((1 + x) / (1 + u * x)) ^ (q - 1)) := by
          rw [h1]; ring
        exact mul_left_cancel₀ hs.ne' this
      have h8 : ((1 + u * x) / (1 + x)) ^ (q - 1) = (((1 + x) / (1 + u * x)) ^ (q - 1))⁻¹ := by
        rw [← Real.inv_rpow (div_pos p1 p2).le, inv_div]
      rw [f, hk, h8, mul_inv_eq_iff_eq_mul₀ h6.ne']
      calc x = _ := h7
        _ = _ := by ring
    · have p3 : 0 < (√u + y t) / (1 + √u * y t) := by rw [h2]; exact mul_pos hs (div_pos p1 p2)
      have e1 : ((√u + y t) / (1 + √u * y t)) ^ q =
          ((√u + y t) / (1 + √u * y t)) ^ (q - 1) * ((√u + y t) / (1 + √u * y t)) := by
        rw [← Real.rpow_add_one p3.ne']; congr 1; ring
      have h7 : ρ t / (1 - ρ t) = u * x * (1 + x) / (1 + u * x) := by
        rw [h5, e1, ← mul_assoc, ← h1, h2, hyx]
        calc √u * x * (√u * ((1 + x) / (1 + u * x))) = √u * √u * x * (1 + x) / (1 + u * x) := by ring
          _ = _ := by rw [hsq]
      have h8 : 1 - ρ t ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
      have h9 : 1 + 2 * u * x + u * x ^ 2 ≠ 0 := by positivity
      rw [div_eq_div_iff h8 p2.ne'] at h7
      rw [R, eq_div_iff h9]
      linarith
  exact ⟨⟨by simp [hy0], hcont.div_const _, fun t ht => (key t ht).1⟩, fun t ht => (key t ht).2⟩

/-- **Corollary 7 of the paper.** Let `q > 2` be real and `0 < u < 1`, and let `m(h)`, `h > 0`, be the magnetization of the state that develops
from all spins up. The following statements are equivalent:
(a) `u ≤ u_c`; (b) `L_n(u) ≥ 0` for all `n ≥ 1`; (c) `(-1)^(k+1) ∂^k m/∂h^k ≥ 0` for all `k ≥ 1` and all `h > 0`;
(d) `∂^3 m/∂h^3 ≥ 0` for all `h > 0`. If they hold, the inequalities in (b), (c) and (d) are strict. -/
theorem corollary_7 (hq : 2 < q) (hu0 : 0 < u) (hu1 : u < 1) {ξ : ℝ → ℝ} (hξ : IsBranch q u ξ) :
    [u ≤ ((q - 2) / q) ^ 2,
      ∀ n : ℕ, 1 ≤ n → 0 ≤ L q u n,
      ∀ k : ℕ, 1 ≤ k → ∀ h : ℝ, 0 < h → 0 ≤ (-1) ^ (k + 1) * iteratedDeriv k (mag u ξ) h,
      ∀ h : ℝ, 0 < h → 0 ≤ iteratedDeriv 3 (mag u ξ) h].TFAE ∧
    (u ≤ ((q - 2) / q) ^ 2 →
      (∀ n : ℕ, 1 ≤ n → 0 < L q u n) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ h : ℝ, 0 < h → 0 < (-1) ^ (k + 1) * iteratedDeriv k (mag u ξ) h) ∧
      ∀ h : ℝ, 0 < h → 0 < iteratedDeriv 3 (mag u ξ) h) := by
  have hstrict : u ≤ ((q - 2) / q) ^ 2 → ∀ k : ℕ, 1 ≤ k → ∀ h : ℝ, 0 < h →
      0 < (-1) ^ (k + 1) * iteratedDeriv k (mag u ξ) h := fun hu k hk h hh => derivatives_pos hq hu0 hu hξ hk hh
  have h3 : ∀ h : ℝ, (-1 : ℝ) ^ (3 + 1) * iteratedDeriv 3 (mag u ξ) h = iteratedDeriv 3 (mag u ξ) h := fun h => by
    norm_num
  constructor
  · tfae_have 1 ↔ 2 := (all_nonneg_iff hq hu0 hu1).symm
    tfae_have 1 → 3 := fun hu k hk h hh => (hstrict hu k hk h hh).le
    tfae_have 3 → 4 := fun h h' hh => by
      have := h 3 (by norm_num) h' hh
      rwa [h3] at this
    tfae_have 4 → 1 := by
      intro hd
      by_contra hcon
      push Not at hcon
      obtain ⟨M, ha, hodd, -, heq, hlim⟩ := exists_mag_high hq hcon hu0 hu1 hξ
      obtain ⟨h, hh, hneg⟩ := third_derivative_neg_somewhere hodd (contDiff_iff_contDiffAt.2 fun h => (ha h).contDiffAt)
        (fun h _ => by
          rw [iteratedDeriv_eq_iterate]
          exact ((ha h).iterated_deriv 2).differentiableAt.differentiableWithinAt) one_pos hlim
      have h1 : M =ᶠ[𝓝 h] mag u ξ := by
        filter_upwards [lt_mem_nhds hh] with y hy
        exact heq y hy
      rw [h1.iteratedDeriv_eq 3] at hneg
      exact absurd (hd h hh) (not_le.2 hneg)
    tfae_finish
  · intro hu
    refine ⟨(all_pos_iff hq hu0 hu1).2 hu, hstrict hu, fun h hh => ?_⟩
    have := hstrict hu 3 (by norm_num) h hh
    rwa [h3] at this

/-! ## The coefficients are continuous functions of `u` -/

/-- `L_n(u)` is continuous on `0 < u < 1` (Cauchy's formula on the circle `|ξ| = 1/2`). -/
lemma continuousOn_L (q : ℝ) {n : ℕ} (hn : 1 ≤ n) : ContinuousOn (fun u => L q u n) (Ioo 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  -- the integrand on the circle
  set z : ℝ → ℂ := fun θ => circleMap 0 (1 / 2) θ with hz
  have hzc : Continuous z := continuous_circleMap 0 (1 / 2)
  have hz0 : ∀ θ, z θ ≠ 0 := fun θ => circleMap_ne_center (by norm_num)
  have hzn : ∀ θ, ‖z θ‖ = 1 / 2 := fun θ => by simp [hz, circleMap]
  have hmem : ∀ (v : Ioo (0 : ℝ) 1) (θ : ℝ), z θ ∈ dom v.1 := fun v θ =>
    ball_subset_dom v.2.2 (by rw [mem_ball_zero_iff, hzn]; norm_num)
  have hcont : Continuous (Function.uncurry fun (v : Ioo (0 : ℝ) 1) (θ : ℝ) =>
      deriv (circleMap 0 (1 / 2)) θ • ((z θ ^ n)⁻¹ * Kc q v.1 n (z θ))) := by
    have c1 : Continuous fun p : Ioo (0 : ℝ) 1 × ℝ => z p.2 := hzc.comp continuous_snd
    have c2 : Continuous fun p : Ioo (0 : ℝ) 1 × ℝ => ((p.1.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have c3 : Continuous fun p : Ioo (0 : ℝ) 1 × ℝ => den p.1.1 (z p.2) := by
      unfold den
      exact (continuous_const.add ((continuous_const.mul c2).mul c1)).add (c2.mul (c1.pow 2))
    have c4 : Continuous fun p : Ioo (0 : ℝ) 1 × ℝ => 1 + ((p.1.1 : ℝ) : ℂ) * z p.2 :=
      continuous_const.add (c2.mul c1)
    have c5 : Continuous fun p : Ioo (0 : ℝ) 1 × ℝ => Bc q p.1.1 (z p.2) := by
      unfold Bc Qc
      refine (c2.mul (((c2.mul (c1.pow 2)).sub ((continuous_const.sub (continuous_const.mul c2)).mul c1)).add
        continuous_const)).div (c3.mul c4) fun p => ?_
      exact mul_ne_zero (den_ne p.1.2.1 p.1.2.2 (hmem p.1 p.2).1)
        (one_add_u_ne p.1.2.1 p.1.2.2 (hmem p.1 p.2).1.le)
    have c6 : Continuous fun p : Ioo (0 : ℝ) 1 × ℝ => lam p.1.1 (z p.2) := by
      unfold lam
      exact ((continuous_const.add c1).clog fun p => (hmem p.1 p.2).2).sub
        (c4.clog fun p => one_add_u_mem p.1.2.1 p.1.2.2 (hmem p.1 p.2).1.le)
    have c7 : Continuous fun p : Ioo (0 : ℝ) 1 × ℝ => ((kappa q p.1.1 : ℝ) : ℂ) := by
      unfold kappa
      exact Complex.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_fst).rpow_const
        fun p => Or.inl p.1.2.1.ne')
    have c8 : Continuous fun p : Ioo (0 : ℝ) 1 × ℝ => phin q p.1.1 n (z p.2) := by
      unfold phin
      exact (c7.pow n).mul (Complex.continuous_exp.comp (continuous_const.mul c6))
    have c9 : Continuous fun p : Ioo (0 : ℝ) 1 × ℝ => deriv (circleMap 0 (1 / 2)) p.2 := by
      simp only [deriv_circleMap]
      exact c1.mul continuous_const
    show Continuous fun p : Ioo (0 : ℝ) 1 × ℝ =>
      deriv (circleMap 0 (1 / 2)) p.2 • ((z p.2 ^ n)⁻¹ * Kc q p.1.1 n (z p.2))
    unfold Kc
    exact c9.smul (((c1.pow n).inv₀ fun p => pow_ne_zero n (hz0 p.2)).mul (c5.mul c8))
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcont 0 (2 * π)
  have h2 : ∀ v : Ioo (0 : ℝ) 1, L q v.1 n = ((∫ θ in (0 : ℝ)..2 * π,
      deriv (circleMap 0 (1 / 2)) θ • ((z θ ^ n)⁻¹ * Kc q v.1 n (z θ))) * (2 * π * I)⁻¹).re / n := by
    intro v
    have h3 := circle_Kc (q := q) v.2.1 v.2.2 n (ε := 1 / 2) (by norm_num) (by norm_num)
    rw [circleIntegral] at h3
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [show (∫ θ in (0 : ℝ)..2 * π, deriv (circleMap 0 (1 / 2)) θ • ((z θ ^ n)⁻¹ * Kc q v.1 n (z θ))) =
      2 * π * I * ((n * L q v.1 n : ℝ) : ℂ) from h3, mul_comm, inv_mul_cancel_left₀ two_pi_I_ne_zero, ofReal_re]
    field_simp
  have h3 : (Ioo (0 : ℝ) 1).domRestrict (fun u => L q u n) = fun v : Ioo (0 : ℝ) 1 => ((∫ θ in (0 : ℝ)..2 * π,
      deriv (circleMap 0 (1 / 2)) θ • ((z θ ^ n)⁻¹ * Kc q v.1 n (z θ))) * (2 * π * I)⁻¹).re / n := by
    ext v
    exact h2 v
  rw [h3]
  exact (Complex.continuous_re.comp (hint.mul continuous_const)).div_const _

lemma continuousAt_L (q : ℝ) {n : ℕ} (hn : 1 ≤ n) (hu0 : 0 < u) (hu1 : u < 1) : ContinuousAt (fun u => L q u n) u :=
  (continuousOn_L q hn).continuousAt (Ioo_mem_nhds hu0 hu1)

/-! ## Corollary 8 -/

/-- `u_n`: the largest number `≤ 1` such that `L_n(u) > 0` for `0 < u < u_n`. -/
noncomputable def un (q : ℝ) (n : ℕ) : ℝ := sSup {v : ℝ | v ≤ 1 ∧ ∀ u, 0 < u → u < v → 0 < L q u n}

/-- The largest number exists: `u_n` is the maximum of the set in its definition. -/
theorem un_isGreatest (q : ℝ) (n : ℕ) : IsGreatest {v : ℝ | v ≤ 1 ∧ ∀ u, 0 < u → u < v → 0 < L q u n} (un q n) := by
  set A : Set ℝ := {v : ℝ | v ≤ 1 ∧ ∀ u, 0 < u → u < v → 0 < L q u n} with hA
  have hne : A.Nonempty := ⟨0, zero_le_one, fun u h0 h1 => absurd h0 (not_lt.2 h1.le)⟩
  have hbd : BddAbove A := ⟨1, fun v hv => hv.1⟩
  refine ⟨⟨csSup_le hne fun v hv => hv.1, fun u h0 h1 => ?_⟩, fun v hv => le_csSup hbd hv⟩
  obtain ⟨v, hv, huv⟩ := exists_lt_of_lt_csSup hne h1
  exact hv.2 u h0 huv

lemma uc_pos (hq : 2 < q) : 0 < uc q := pow_pos (div_pos (by linarith) (by linarith)) 2

/-- `u_n > u_c` for every `n ≥ 1`. -/
theorem uc_lt_un (hq : 2 < q) {n : ℕ} (hn : 1 ≤ n) : uc q < un q n := by
  have h0 := uc_pos hq
  have h1 := uc_lt_one hq
  have h2 : 0 < L q (uc q) n := (main_i hq h0 le_rfl hn).1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((continuousAt_L q hn h0 h1).eventually_const_lt h2)
  have h3 : min (uc q + δ) 1 ≤ un q n := by
    refine (un_isGreatest q n).2 ⟨min_le_right _ _, fun u hu0 hu => ?_⟩
    rcases le_or_gt u (uc q) with h | h
    · exact (main_i hq hu0 h hn).1
    · refine hball u ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [hu.trans_le (min_le_left _ _)]
  exact lt_of_lt_of_le (lt_min (by linarith) h1) h3

/-- `u_n` is the smallest zero of `S_{n-1}` in `(0, 1)`, or `u_n = 1` if there is none (text before Corollary 8). -/
theorem un_eq_zero_of_S (hq : 2 < q) {n : ℕ} (hn : 1 ≤ n) :
    (un q n = 1 ∧ ∀ u ∈ Ioo (0 : ℝ) 1, S q u n ≠ 0) ∨
      (un q n < 1 ∧ S q (un q n) n = 0 ∧ ∀ u ∈ Ioo 0 (un q n), S q u n ≠ 0) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := un_isGreatest q n
  have hpos : 0 < un q n := (uc_pos hq).trans (uc_lt_un hq hn)
  have hS : ∀ u, 0 < u → 0 < L q u n → S q u n ≠ 0 := fun u hu0 hL h => by
    rw [L, h] at hL
    simp at hL
  rcases h1.eq_or_lt with h | h
  · left
    refine ⟨h, fun u hu => hS u hu.1 (h2 u hu.1 (by rw [h]; exact hu.2))⟩
  · right
    refine ⟨h, ?_, fun u hu => hS u hu.1 (h2 u hu.1 hu.2)⟩
    have hc := continuousAt_L q hn hpos h
    -- `L_n(u_n) ≥ 0`
    have h4 : 0 ≤ L q (un q n) n := by
      refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (un q n)))) ?_
      filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
      exact (h2 u hu.1 hu.2).le
    -- `L_n(u_n) > 0` would allow a larger number
    have h5 : L q (un q n) n = 0 := by
      refine le_antisymm (not_lt.1 fun h6 => ?_) h4
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually_const_lt h6)
      have h7 : min (un q n + δ) 1 ≤ un q n := by
        refine h3 ⟨min_le_right _ _, fun u hu0 hu => ?_⟩
        rcases lt_or_ge u (un q n) with h8 | h8
        · exact h2 u hu0 h8
        · refine hball u ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith [hu.trans_le (min_le_left _ _)]
      exact absurd h7 (not_le.2 (lt_min (by linarith) h))
    rw [L] at h5
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hk := (pow_pos (kappa_pos (q := q) hpos) n).ne'
    rcases div_eq_zero_iff.1 h5 with h6 | h6
    · rcases mul_eq_zero.1 h6 with h7 | h7
      · exact absurd h7 (mul_ne_zero hk hpos.ne')
      · exact h7
    · exact absurd h6 hn0

/-- **Corollary 8 of the paper.** For every real `q > 2`: `u_n > u_c` for all `n ≥ 1`, and `inf_{n ≥ 1} u_n = u_c`. -/
theorem corollary_8 (hq : 2 < q) :
    (∀ n : ℕ, 1 ≤ n → ((q - 2) / q) ^ 2 < un q n) ∧ sInf (un q '' Ici 1) = ((q - 2) / q) ^ 2 := by
  refine ⟨fun n hn => uc_lt_un hq hn, ?_⟩
  have hglb : IsGLB (un q '' Ici 1) (uc q) := by
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨n, hn, rfl⟩
      exact (uc_lt_un hq hn).le
    · by_contra hcon
      push Not at hcon
      obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min hcon (uc_lt_one hq))
      obtain ⟨n, hn, hn1⟩ := (main_ii hq hu1 (hu2.trans_le (min_le_right _ _))).exists_gt 0
      have h1 : un q n ≤ u := by
        by_contra h
        push Not at h
        exact absurd ((un_isGreatest q n).1.2 u ((uc_pos hq).trans hu1) h) (not_lt.2 (le_of_lt hn))
      have h2 : b ≤ un q n := hb ⟨n, hn1, rfl⟩
      linarith [hu2.trans_le (min_le_left _ _)]
  exact hglb.csInf_eq ⟨_, 1, mem_Ici.2 le_rfl, rfl⟩

end Bethe
