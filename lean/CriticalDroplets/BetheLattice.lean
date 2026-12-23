import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.ExtendFrom

/-!
# Positivity of the high-field expansion of the Ising model on the Bethe lattice

Formal proof of Theorem 1 of the paper on the Bethe lattice (see README.md), for every real `q > 2`.
Equation, lemma and theorem numbers are those of the paper.

`L q u n` is the coefficient `L_n(u)`, defined by the printed formula (2.7), (2.8). With
`u_c = ((q-2)/q)^2` and `0 < u < 1`:

* `theorem_1` (from `main_i`, `main_ii`): if `u ≤ u_c`, then `L_n > 0` and
  `n L_n ≥ u^(q/2) t_0^(-(n-1))` for all `n ≥ 1`; if `u > u_c`, then `L_n < 0` for infinitely
  many `n`. `main_i_strict`: the bound is strict for `n ≥ 2`.
* `all_pos_iff`: all `L_n` are positive if and only if `u ≤ u_c`.
* `density_series_recursion`: `ρ(t) = ∑ n L_n t^n` for the solution of the tree recursion (2.2),
  (2.3); `exists_recursion_solution`: this solution exists. `L_one`, `L_two`: the first two coefficients.
* `lemma_2`, `integral_representation`, `lemma_4`: the three lemmas of Section 3 (Lemma 3 for
  the density `g = R`; for every rational function `g` see `BetheLattice2.lean`).

The proof is the one of the paper:

* Part (i): `positive_representation` is Eq. (3.32), Eq. (3.30) minus `t_0^(-n)` times Eq. (3.31);
  its integrand is positive (`positive_integrand`), so that `L_n > 0` (`L_pos`). `increase` is
  Eq. (3.33); the same comparison of signs gives `G_n < G_{n+1}` (`step`) and the lower bound.
* Part (ii): if `L_n ≥ 0` from some order on, the series of the density minus its first terms has an
  infinite radius of convergence by Pringsheim's theorem (`pringsheim`, `hasSum_of_nonneg`);
  Eq. (3.35), divided by `t^n`, shows that these coefficients vanish (`term_le`, `coeff_eq_zero`);
  a polynomial that is bounded on the half-line is constant (`polynomial_const`).

Technical form of some steps:

* Lemma 2 (d): along the arc `Im (g' ζ') = 0` with `g' = ξ f'/f`, and `Im g' < 0` for
  `|ξ| < u^(-1/2)`, so `τ'/τ = -|g'|^2 / Im g' > 0` directly (`arc_deriv`); closed form in
  `logderiv_tau`.
* Lemma 3: no curve integral. In the variable `log ξ` the region is a convex half strip, where the
  integrand has a primitive; its imaginary part is followed along the arc (`arc_limits`).
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Bethe

/-! ## Definitions, as printed in the paper -/

/-- The critical value `u_c = ((q-2)/q)^2`, Eq. (2.9). -/
noncomputable def uc (q : ℝ) : ℝ := ((q - 2) / q) ^ 2

/-- `κ = u^((q-2)/2)`, Eq. (2.4). -/
noncomputable def kappa (q u : ℝ) : ℝ := u ^ ((q - 2) / 2)

/-- The function of `ξ` in Eq. (2.8):
`(1 + 2 ξ + u ξ^2) / (1 + 2 u ξ + u ξ^2)^2 * ((1 + ξ) / (1 + u ξ))^(n σ)`, `σ = q - 1`. -/
noncomputable def gen (q u : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 + 2 * x + u * x ^ 2) / (1 + 2 * u * x + u * x ^ 2) ^ 2 *
    ((1 + x) / (1 + u * x)) ^ ((n : ℝ) * (q - 1))

/-- `S q u n` is `S_{n-1}(q,u)` of Eq. (2.8): `1/n` times the coefficient of `ξ^(n-1)` in the
Taylor series of `gen q u n` at `0`. -/
noncomputable def S (q u : ℝ) (n : ℕ) : ℝ :=
  1 / n * (iteratedDeriv (n - 1) (gen q u n) 0 / (n - 1).factorial)

/-- The high-field coefficient `L_n(u)`, Eq. (2.7): `n L_n = κ^n u S_{n-1}`. -/
noncomputable def L (q u : ℝ) (n : ℕ) : ℝ := kappa q u ^ n * u * S q u n / n

/-- The value `t_0` of Eq. (2.10). -/
noncomputable def t0 (q u : ℝ) : ℝ :=
  ((Real.cos (π / q) + √(Real.cos (π / q) ^ 2 - u)) / √u) ^ (q - 2)

/-! ## Complex functions -/

/-- `Λ(ξ) = log (1 + ξ) - log (1 + u ξ)`. -/
noncomputable def lam (u : ℝ) (z : ℂ) : ℂ := Complex.log (1 + z) - Complex.log (1 + u * z)

/-- The denominator `1 + 2 u ξ + u ξ^2` of `R`. -/
noncomputable def den (u : ℝ) (z : ℂ) : ℂ := 1 + 2 * u * z + u * z ^ 2

/-- The density `R(ξ)`, Eq. (2.5). -/
noncomputable def Rc (u : ℝ) (z : ℂ) : ℂ := u * z * (1 + z) / den u z

/-- The quadratic polynomial `Q(ξ)`, Eq. (3.2). -/
noncomputable def Qc (q u : ℝ) (z : ℂ) : ℂ := u * z ^ 2 - (q - 2 - q * u) * z + 1

/-- `R f' / f` as a rational function without pole at `0` and `-1`. -/
noncomputable def Bc (q u : ℝ) (z : ℂ) : ℂ := u * Qc q u z / (den u z * (1 + u * z))

/-- `(κ (1 + ξ)^σ / (1 + u ξ)^σ)^n`. -/
noncomputable def phin (q u : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (kappa q u : ℂ) ^ n * Complex.exp (n * (q - 1) * lam u z)

/-- `ξ^n κ^n f^(-n) R f' / f`. -/
noncomputable def Kc (q u : ℝ) (n : ℕ) (z : ℂ) : ℂ := Bc q u z * phin q u n z

/-- Complex version of `gen`. -/
noncomputable def genc (q u : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (1 + 2 * z + u * z ^ 2) / den u z ^ 2 * Complex.exp (n * (q - 1) * lam u z)

/-- The disc `|ξ| < u^(-1/2)` without the cut `ξ ≤ -1`. -/
def dom (u : ℝ) : Set ℂ := {z | u * normSq z < 1 ∧ 1 + z ∈ slitPlane}

variable {q u : ℝ}

lemma isOpen_dom : IsOpen (dom u) :=
  (isOpen_lt (continuous_const.mul continuous_normSq) continuous_const).inter
    (isOpen_slitPlane.preimage (continuous_const.add continuous_id))

lemma re_pos_of_normSq (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (hz : u * normSq z ≤ 1) :
    0 < (1 + u * z).re := by
  have h1 : (1 + u * z : ℂ).re = 1 + u * z.re := by simp
  rw [h1]
  rw [normSq_apply] at hz
  by_contra hcon
  push Not at hcon
  have h2 : 1 ≤ -(u * z.re) := by linarith
  have h3 : 1 ≤ (u * z.re) ^ 2 := by nlinarith
  nlinarith [mul_self_nonneg z.im, mul_pos hu0 hu0]

lemma one_add_u_mem (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (hz : u * normSq z ≤ 1) :
    1 + u * z ∈ slitPlane := Or.inl (re_pos_of_normSq hu0 hu1 hz)

lemma one_add_u_ne (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (hz : u * normSq z ≤ 1) :
    1 + (u : ℂ) * z ≠ 0 := slitPlane_ne_zero (one_add_u_mem hu0 hu1 hz)

/-- The poles of `R` lie on the circle `|ξ| = u^(-1/2)`, Eq. (3.16). -/
lemma den_eq_zero (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (h : den u z = 0) :
    u * normSq z = 1 ∧ z.re = -1 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [den, pow_two] at hre him
  rw [normSq_apply]
  have h2 : u * z.im * (1 + z.re) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have h4 : z.im = 0 := by
      rcases mul_eq_zero.1 h3 with h5 | h5
      · exact absurd h5 hu0.ne'
      · exact h5
    rw [h4] at hre
    exfalso
    nlinarith [mul_nonneg hu0.le (sq_nonneg (z.re + 1))]
  · have h4 : z.re = -1 := by linarith
    refine ⟨?_, h4⟩
    rw [h4] at hre ⊢
    linarith

lemma den_ne (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (hz : u * normSq z < 1) : den u z ≠ 0 :=
  fun h => absurd (den_eq_zero hu0 hu1 h).1 hz.ne

lemma differentiable_den : Differentiable ℂ (den u) := by unfold den; fun_prop

lemma differentiable_Qc : Differentiable ℂ (Qc q u) := by unfold Qc; fun_prop

lemma differentiable_one_add_u : Differentiable ℂ (fun z : ℂ => 1 + (u : ℂ) * z) := by fun_prop

lemma hasDerivAt_den (z : ℂ) : HasDerivAt (den u) (2 * u + 2 * u * z) z := by
  have h1 : HasDerivAt (den u) (0 + 2 * u * 1 + u * (2 * z)) z := by
    refine ((hasDerivAt_const z (1 : ℂ)).add ((hasDerivAt_id z).const_mul (2 * (u : ℂ)))).add ?_
    simpa using ((hasDerivAt_id z).pow 2).const_mul (u : ℂ)
  exact h1.congr_deriv (by ring)

lemma hasDerivAt_one_add (z : ℂ) : HasDerivAt (fun z : ℂ => 1 + z) 1 z := by
  simpa using (hasDerivAt_id z).const_add (1 : ℂ)

lemma hasDerivAt_one_add_u (z : ℂ) : HasDerivAt (fun z : ℂ => 1 + (u : ℂ) * z) u z := by
  simpa using ((hasDerivAt_id z).const_mul (u : ℂ)).const_add (1 : ℂ)

lemma hasDerivAt_lam {z : ℂ} (h1 : 1 + z ∈ slitPlane) (h2 : 1 + u * z ∈ slitPlane) :
    HasDerivAt (lam u) ((1 - u) / ((1 + z) * (1 + u * z))) z := by
  have h : HasDerivAt (lam u) (1 / (1 + z) - u / (1 + u * z)) z :=
    ((hasDerivAt_one_add z).clog h1).sub ((hasDerivAt_one_add_u z).clog h2)
  have n1 := slitPlane_ne_zero h1
  have n2 := slitPlane_ne_zero h2
  refine h.congr_deriv ?_
  rw [div_sub_div _ _ n1 n2]
  congr 1
  ring

/-- `R' = u (1 + 2 ξ + u ξ^2) / (1 + 2 u ξ + u ξ^2)^2`. -/
lemma hasDerivAt_Rc {z : ℂ} (h : den u z ≠ 0) :
    HasDerivAt (Rc u) (u * (1 + 2 * z + u * z ^ 2) / den u z ^ 2) z := by
  have e1 : HasDerivAt (fun z : ℂ => u * z * (1 + z)) (u * 1 * (1 + z) + u * z * 1) z :=
    ((hasDerivAt_id z).const_mul (u : ℂ)).mul (hasDerivAt_one_add z)
  have h1 : HasDerivAt (Rc u) (((u * 1 * (1 + z) + u * z * 1) * den u z -
      u * z * (1 + z) * (2 * u + 2 * u * z)) / den u z ^ 2) z := e1.div (hasDerivAt_den z) h
  refine h1.congr_deriv ?_
  congr 1
  simp only [den]
  ring

lemma hasDerivAt_phin {n : ℕ} {z : ℂ} (h1 : 1 + z ∈ slitPlane) (h2 : 1 + u * z ∈ slitPlane) :
    HasDerivAt (phin q u n)
      (phin q u n z * (n * (q - 1) * ((1 - u) / ((1 + z) * (1 + u * z))))) z := by
  have h : HasDerivAt (phin q u n) ((kappa q u : ℂ) ^ n * (Complex.exp (n * (q - 1) * lam u z) *
      (n * (q - 1) * ((1 - u) / ((1 + z) * (1 + u * z)))))) z :=
    (((hasDerivAt_lam h1 h2).const_mul ((n : ℂ) * (q - 1))).cexp).const_mul ((kappa q u : ℂ) ^ n)
  refine h.congr_deriv ?_
  simp only [phin]
  ring

lemma differentiableAt_Bc (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (hz : u * normSq z < 1) :
    DifferentiableAt ℂ (Bc q u) z :=
  ((differentiable_Qc z).const_mul (u : ℂ)).div
    ((differentiable_den z).mul (differentiable_one_add_u z))
    (mul_ne_zero (den_ne hu0 hu1 hz) (one_add_u_ne hu0 hu1 hz.le))

lemma differentiableAt_Kc (hu0 : 0 < u) (hu1 : u < 1) {n : ℕ} {z : ℂ} (hz : z ∈ dom u) :
    DifferentiableAt ℂ (Kc q u n) z :=
  (differentiableAt_Bc hu0 hu1 hz.1).mul
    (hasDerivAt_phin hz.2 (one_add_u_mem hu0 hu1 hz.1.le)).differentiableAt

lemma differentiableAt_genc (hu0 : 0 < u) (hu1 : u < 1) {n : ℕ} {z : ℂ} (hz : z ∈ dom u) :
    DifferentiableAt ℂ (genc q u n) z := by
  have h2 := one_add_u_mem hu0 hu1 hz.1.le
  have hd := den_ne hu0 hu1 hz.1
  have e1 : DifferentiableAt ℂ (fun z : ℂ => 1 + 2 * z + u * z ^ 2) z := by fun_prop
  exact (e1.div ((differentiable_den z).pow 2) (pow_ne_zero 2 hd)).mul
    (((hasDerivAt_lam hz.2 h2).const_mul ((n : ℂ) * (q - 1))).cexp).differentiableAt

lemma hasDerivAt_inv_pow {n : ℕ} {z : ℂ} (hz0 : z ≠ 0) :
    HasDerivAt (fun z : ℂ => (z ^ n)⁻¹) (-(n * (z ^ n)⁻¹ * z⁻¹)) z := by
  have h : HasDerivAt (fun z : ℂ => (z ^ n)⁻¹) (-(n * z ^ (n - 1)) / (z ^ n) ^ 2) z :=
    (hasDerivAt_pow n z).inv (pow_ne_zero n hz0)
  refine h.congr_deriv ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    field_simp
    ring

/-- One integration by parts: the derivative of `R (κ/f)^n`. -/
lemma hasDerivAt_total (hu0 : 0 < u) (hu1 : u < 1) {n : ℕ} {z : ℂ} (hz : z ∈ dom u) (hz0 : z ≠ 0) :
    HasDerivAt (fun z => Rc u z * ((z ^ n)⁻¹ * phin q u n z))
      (u * (kappa q u : ℂ) ^ n * ((z ^ n)⁻¹ * genc q u n z) - n * ((z ^ n)⁻¹ * Kc q u n z)) z := by
  have h2 := one_add_u_mem hu0 hu1 hz.1.le
  have hd := den_ne hu0 hu1 hz.1
  have n1 := slitPlane_ne_zero hz.2
  have n2 := slitPlane_ne_zero h2
  have h : HasDerivAt (fun z => Rc u z * ((z ^ n)⁻¹ * phin q u n z))
      (u * (1 + 2 * z + u * z ^ 2) / den u z ^ 2 * ((z ^ n)⁻¹ * phin q u n z) +
        Rc u z * (-(n * (z ^ n)⁻¹ * z⁻¹) * phin q u n z + (z ^ n)⁻¹ *
          (phin q u n z * (n * (q - 1) * ((1 - u) / ((1 + z) * (1 + u * z))))))) z :=
    (hasDerivAt_Rc hd).mul ((hasDerivAt_inv_pow hz0).mul (hasDerivAt_phin hz.2 h2))
  refine h.congr_deriv ?_
  have e1 : genc q u n z * (kappa q u : ℂ) ^ n =
      (1 + 2 * z + u * z ^ 2) / den u z ^ 2 * phin q u n z := by
    simp only [genc, phin]; ring
  have e2 : Rc u z * (z⁻¹ - (q - 1) * ((1 - u) / ((1 + z) * (1 + u * z)))) = Bc q u z := by
    simp only [Rc, Bc, Qc]
    field_simp
    ring
  calc _ = u * ((z ^ n)⁻¹ * ((1 + 2 * z + u * z ^ 2) / den u z ^ 2 * phin q u n z)) -
        n * ((z ^ n)⁻¹ * ((Rc u z * (z⁻¹ - (q - 1) * ((1 - u) / ((1 + z) * (1 + u * z))))) *
          phin q u n z)) := by ring
    _ = _ := by rw [← e1, e2, Kc]; ring

/-! ## The coefficients as circle integrals -/

lemma ball_subset_dom (hu1 : u < 1) : Metric.ball (0 : ℂ) 1 ⊆ dom u := by
  intro z hz
  have h1 : ‖z‖ < 1 := by simpa using hz
  have h2 : normSq z < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  constructor
  · nlinarith [normSq_nonneg z]
  · left
    have h3 := abs_le.1 (Complex.abs_re_le_norm z)
    simp only [add_re, one_re]
    linarith [h3.1]

lemma closedBall_subset_dom (hu1 : u < 1) {ε : ℝ} (hε : ε < 1) :
    Metric.closedBall (0 : ℂ) ε ⊆ dom u :=
  (Metric.closedBall_subset_ball hε).trans (ball_subset_dom hu1)

/-- Iterated derivatives of a holomorphic function that is real on the real axis. -/
lemma iteratedDeriv_ofReal {f : ℂ → ℂ} {g : ℝ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hfg : ∀ x : ℝ, (x : ℂ) ∈ U → f x = g x) (n : ℕ) :
    ∀ x : ℝ, (x : ℂ) ∈ U → iteratedDeriv n f x = ((iteratedDeriv n g x : ℝ) : ℂ) := by
  induction n with
  | zero => simpa using hfg
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hF : DifferentiableAt ℂ (iteratedDeriv n f) (x : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hf.analyticAt (hU.mem_nhds hx)).iterated_deriv n).differentiableAt
    have h1 := hF.hasDerivAt.comp_ofReal
    have hev : (fun y : ℝ => ((iteratedDeriv n g y : ℝ) : ℂ)) =ᶠ[𝓝 x]
        fun y : ℝ => iteratedDeriv n f (y : ℂ) := by
      have : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ U :=
        Complex.continuous_ofReal.continuousAt.eventually (hU.mem_nhds hx)
      filter_upwards [this] with y hy
      exact (ih y hy).symm
    have h2 := h1.congr_of_eventuallyEq hev
    have h3 : HasDerivAt (iteratedDeriv n g) (deriv (iteratedDeriv n f) (x : ℂ)).re x := by
      have h4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h2
      have h5 : (⇑Complex.reCLM ∘ fun y : ℝ => ((iteratedDeriv n g y : ℝ) : ℂ)) =
          iteratedDeriv n g := by
        ext y; simp
      rw [h5] at h4
      exact h4
    rw [h3.deriv]
    exact h2.unique h3.ofReal_comp

lemma genc_ofReal (n : ℕ) {x : ℝ} (hx1 : -1 < x) (hx2 : 0 < 1 + u * x) :
    genc q u n x = (gen q u n x : ℝ) := by
  have h1 : 0 < 1 + x := by linarith
  have e1 : Complex.log (1 + (x : ℂ)) = (Real.log (1 + x) : ℝ) := by
    rw [Complex.ofReal_log h1.le]; push_cast; rfl
  have e2 : Complex.log (1 + (u : ℂ) * x) = (Real.log (1 + u * x) : ℝ) := by
    rw [Complex.ofReal_log hx2.le]; push_cast; rfl
  simp only [genc, gen, lam, den]
  rw [e1, e2, Real.rpow_def_of_pos (div_pos h1 hx2), Real.log_div h1.ne' hx2.ne']
  push_cast
  congr 2
  ring

/-- Eqs. (2.7), (2.8) as a circle integral (for `n = 0` both sides vanish). -/
lemma circle_Kc (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∮ z in C(0, ε), (z ^ n)⁻¹ * Kc q u n z) = 2 * π * I * ((n * L q u n : ℝ) : ℂ) := by
  have hsub := closedBall_subset_dom (u := u) hu1 hε1
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) ε, z ∈ dom u ∧ z ≠ 0 := fun z hz =>
    ⟨hsub (Metric.sphere_subset_closedBall hz), by
      rintro rfl
      simp at hz
      exact hε0.ne hz⟩
  rcases n with _ | m
  · have h : (∮ z in C(0, ε), Kc q u 0 z) = 0 := by
      refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hε0.le
        (s := ∅) countable_empty ?_ ?_
      · exact fun z hz => (differentiableAt_Kc hu0 hu1 (hsub hz)).continuousAt.continuousWithinAt
      · exact fun z hz => differentiableAt_Kc hu0 hu1
          (hsub (Metric.ball_subset_closedBall hz.1))
    simpa using h
  · set n := m + 1 with hn
    have hn0 : (n : ℂ) ≠ 0 := by rw [hn]; exact_mod_cast Nat.succ_ne_zero m
    have hinv : ContinuousOn (fun z : ℂ => (z ^ n)⁻¹) (Metric.sphere (0 : ℂ) ε) := fun z hz =>
      (hasDerivAt_inv_pow (hsph z hz).2).continuousAt.continuousWithinAt
    have i1 : CircleIntegrable (fun z => (z ^ n)⁻¹ * genc q u n z) 0 ε :=
      ContinuousOn.circleIntegrable hε0.le (hinv.mul fun z hz =>
        (differentiableAt_genc hu0 hu1 (hsph z hz).1).continuousAt.continuousWithinAt)
    have i2 : CircleIntegrable (fun z => (z ^ n)⁻¹ * Kc q u n z) 0 ε :=
      ContinuousOn.circleIntegrable hε0.le (hinv.mul fun z hz =>
        (differentiableAt_Kc hu0 hu1 (hsph z hz).1).continuousAt.continuousWithinAt)
    have h0 := circleIntegral.integral_eq_zero_of_hasDerivWithinAt (c := 0) hε0.le
      (fun z hz => (hasDerivAt_total (q := q) (n := n) hu0 hu1 (hsph z hz).1
        (hsph z hz).2).hasDerivWithinAt)
    have i1' : CircleIntegrable (fun z => (u * (kappa q u : ℂ) ^ n) *
        ((z ^ n)⁻¹ * genc q u n z)) 0 ε := i1.const_smul (a := (u * (kappa q u : ℂ) ^ n))
    have i2' : CircleIntegrable (fun z => (n : ℂ) * ((z ^ n)⁻¹ * Kc q u n z)) 0 ε :=
      i2.const_smul (a := (n : ℂ))
    rw [circleIntegral.integral_sub i1' i2', circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul, sub_eq_zero] at h0
    have h1 := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := 0) hε0 m
      (f := genc q u n) (fun z hz => (differentiableAt_genc hu0 hu1
        (hsub hz)).differentiableWithinAt)
    have h2 : (∮ z in C(0, ε), (1 / (z - 0) ^ (m + 1)) • genc q u n z) =
        ∮ z in C(0, ε), (z ^ n)⁻¹ * genc q u n z := by
      simp [hn]
    rw [h2] at h1
    have h3 : iteratedDeriv m (genc q u n) (0 : ℂ) = ((iteratedDeriv m (gen q u n) 0 : ℝ) : ℂ) := by
      have := iteratedDeriv_ofReal (f := genc q u n) (g := gen q u n) (Metric.isOpen_ball)
        (fun z hz => (differentiableAt_genc hu0 hu1
          (ball_subset_dom hu1 hz)).differentiableWithinAt) (fun x hx => ?_) m 0 (by simp)
      · simpa using this
      · have hx1 : |x| < 1 := by simpa using hx
        have hx2 := abs_lt.1 hx1
        exact genc_ofReal n hx2.1 (by nlinarith)
    rw [h1, h3] at h0
    have h4 : (n : ℂ) * (∮ z in C(0, ε), (z ^ n)⁻¹ * Kc q u n z) =
        n * (2 * π * I * ((n * L q u n : ℝ) : ℂ)) := by
      rw [← h0]
      have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
      have h5 : n * L q u n = kappa q u ^ n * u * (1 / n * (iteratedDeriv m (gen q u n) 0 /
          m.factorial)) := by
        simp only [L, S]
        rw [show n - 1 = m from rfl]
        field_simp
      rw [h5]
      push_cast
      rw [smul_eq_mul]
      field_simp
    exact mul_left_cancel₀ hn0 h4

/-! ## The contour (Lemma 2 of the paper) -/

/-- `A(θ)`, Eq. (3.5), with `φ = θ / σ`, `σ = q - 1`. -/
noncomputable def Aa (q u θ : ℝ) : ℝ :=
  (Real.sin (θ - θ / (q - 1)) - u * Real.sin (θ + θ / (q - 1))) / Real.sin (θ / (q - 1))

/-- `r(θ)`, Eq. (3.6). -/
noncomputable def rr (q u θ : ℝ) : ℝ := 2 / (Aa q u θ + √(Aa q u θ ^ 2 - 4 * u))

/-- The arc `ξ(θ) = r(θ) e^{iθ}` in the variable `log ξ`. -/
noncomputable def zet (q u θ : ℝ) : ℂ := (Real.log (rr q u θ) : ℝ) + θ * I

lemma uc_lt_one (hq : 2 < q) : uc q < 1 := by
  unfold uc
  have h1 : (q - 2) / q < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h2 : 0 < (q - 2) / q := div_pos (by linarith) (by linarith)
  nlinarith

lemma sqrt_le_of_le_uc (hq : 2 < q) (hu : u ≤ uc q) : √u ≤ (q - 2) / q :=
  Real.sqrt_le_iff.2 ⟨(div_pos (by linarith) (by linarith)).le, hu⟩

lemma phi_mem (hq : 2 < q) {θ : ℝ} (h0 : 0 < θ) :
    0 < θ / (q - 1) ∧ θ / (q - 1) < θ := by
  have h1 : 0 < q - 1 := by linarith
  refine ⟨div_pos h0 h1, ?_⟩
  rw [div_lt_iff₀ h1]
  nlinarith

lemma sin_phi_pos (hq : 2 < q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ π) : 0 < Real.sin (θ / (q - 1)) :=
  Real.sin_pos_of_pos_of_lt_pi (phi_mem hq h0).1 ((phi_mem hq h0).2.trans_le hπ)

/-- `sin x / x` decreases on `(0, π]`. -/
lemma sinRatio {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ π) :
    a / b * Real.sin b < Real.sin a := by
  have hb0 : 0 < b := ha.trans hab
  have h := strictConcaveOn_sin_Icc.2 (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, Real.pi_pos.le⟩)
    (show b ∈ Icc 0 π from ⟨hb0.le, hb⟩) hb0.ne
    (show 0 < 1 - a / b by rw [sub_pos, div_lt_one hb0]; exact hab) (div_pos ha hb0) (by ring)
  simpa [hb0.ne'] using h

/-- Lemma 2 (a): `A(θ) > 2 √u`. -/
lemma two_sqrt_lt_Aa (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ)
    (hπ : θ < π) : 2 * √u < Aa q u θ := by
  have hφ := phi_mem hq h0
  have hs := sin_phi_pos hq h0 hπ.le
  set φ := θ / (q - 1) with hφd
  have hσ : 0 < q - 1 := by linarith
  have hsu := sqrt_le_of_le_uc hq hu
  have hsu1 : √u < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hu.trans_lt (uc_lt_one hq)
  have hsq : √u ^ 2 = u := Real.sq_sqrt hu0.le
  set s := √u with hsd
  have hs0 : 0 < s := Real.sqrt_pos.2 hu0
  unfold Aa
  rw [lt_div_iff₀ hs]
  obtain ⟨a, ha⟩ : ∃ a, a = (θ - φ) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (θ + φ) / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith [hφ.2]
  have hab : a < b := by rw [ha, hb]; linarith [hφ.1]
  have hbπ : b < π - a := by rw [ha, hb]; linarith
  have e1 : θ - φ = 2 * a := by rw [ha]; ring
  have e2 : θ + φ = 2 * b := by rw [hb]; ring
  have e3 : φ = b - a := by rw [ha, hb]; ring
  have hratio : a / b = (q - 2) / q := by
    rw [ha, hb, hφd]
    field_simp
    ring
  have h1 : s * Real.sin b < Real.sin a := by
    have h2 := sinRatio ha0 hab (by linarith)
    rw [hratio] at h2
    have h3 : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    nlinarith
  have h2 : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h3 : -Real.cos a < Real.cos b := by
    rw [← Real.cos_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hbπ
  have h4 : 0 < Real.cos a + s * Real.cos b := by nlinarith
  have h5 := mul_pos (sub_pos.2 h1) h4
  rw [e1, e2, e3, Real.sin_two_mul, Real.sin_two_mul, Real.sin_sub, ← hsq]
  nlinarith

/-- Lemma 2 (b): `r > 0`, `u r^2 - A r + 1 = 0` and `r < u^(-1/2)`. -/
lemma rr_props (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    0 < rr q u θ ∧ 1 + u * rr q u θ ^ 2 = Aa q u θ * rr q u θ ∧ u * rr q u θ ^ 2 < 1 ∧
      0 < Aa q u θ ^ 2 - 4 * u := by
  have hA := two_sqrt_lt_Aa hq hu0 hu h0 hπ
  have hsq : √u ^ 2 = u := Real.sq_sqrt hu0.le
  have hs0 : 0 < √u := Real.sqrt_pos.2 hu0
  unfold rr
  set A := Aa q u θ
  have hD : 0 < A ^ 2 - 4 * u := by nlinarith
  have hD1 : 0 < √(A ^ 2 - 4 * u) := Real.sqrt_pos.2 hD
  have hD2 : √(A ^ 2 - 4 * u) ^ 2 = A ^ 2 - 4 * u := Real.sq_sqrt hD.le
  set D := √(A ^ 2 - 4 * u)
  have hAD : 0 < A + D := by linarith
  refine ⟨by positivity, ?_, ?_, hD⟩
  · field_simp
    nlinarith
  · rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
    nlinarith

lemma exp_zet (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    (Complex.exp (zet q u θ)).re = rr q u θ * Real.cos θ ∧
      (Complex.exp (zet q u θ)).im = rr q u θ * Real.sin θ := by
  have hr := (rr_props hq hu0 hu h0 hπ).1
  have h1 : (zet q u θ).re = Real.log (rr q u θ) := by simp [zet]
  have h2 : (zet q u θ).im = θ := by simp [zet]
  rw [Complex.exp_re, Complex.exp_im, h1, h2, Real.exp_log hr]
  exact ⟨rfl, rfl⟩

lemma normSq_exp_zet (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ)
    (hπ : θ < π) : normSq (Complex.exp (zet q u θ)) = rr q u θ ^ 2 := by
  have h := exp_zet hq hu0 hu h0 hπ
  rw [normSq_apply, h.1, h.2]
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma exp_zet_mem_dom (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ)
    (hπ : θ < π) : Complex.exp (zet q u θ) ∈ dom u := by
  constructor
  · rw [normSq_exp_zet hq hu0 hu h0 hπ]
    exact (rr_props hq hu0 hu h0 hπ).2.2.1
  · right
    have h := exp_zet hq hu0 hu h0 hπ
    simp only [add_im, one_im, zero_add, h.2]
    exact (mul_pos (rr_props hq hu0 hu h0 hπ).1 (Real.sin_pos_of_pos_of_lt_pi h0 hπ)).ne'

/-- Eq. (3.26): `1 + 2 r cos θ + u r^2 = (1 - u) r sin (θ + φ) / sin φ` on the arc. -/
lemma sum_arc (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    1 + 2 * rr q u θ * Real.cos θ + u * rr q u θ ^ 2 =
      (1 - u) * rr q u θ * Real.sin (θ + θ / (q - 1)) / Real.sin (θ / (q - 1)) := by
  have hs := sin_phi_pos hq h0 hπ.le
  have h1 := (rr_props hq hu0 hu h0 hπ).2.1
  have h2 : 1 + 2 * rr q u θ * Real.cos θ + u * rr q u θ ^ 2 =
      rr q u θ * (Aa q u θ + 2 * Real.cos θ) := by linarith
  rw [h2]
  unfold Aa
  rw [Real.sin_add, Real.sin_sub]
  field_simp
  ring

/-- Lemma 2 (b): on the arc `arg (1 + ξ) - arg (1 + u ξ) = φ`, so that `f(ξ)` is real, positive. -/
lemma lam_im (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    (lam u (Complex.exp (zet q u θ))).im = θ / (q - 1) := by
  have hφ := phi_mem hq h0
  have hs := sin_phi_pos hq h0 hπ.le
  have hsθ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hz := exp_zet hq hu0 hu h0 hπ
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  obtain ⟨hr, hr2, -, -⟩ := rr_props hq hu0 hu h0 hπ
  set z := Complex.exp (zet q u θ)
  set r := rr q u θ
  set φ := θ / (q - 1) with hφd
  have i1 : (1 + z).im = r * Real.sin θ := by simp [hz.2]
  have i2 : (1 + u * z).im = u * (r * Real.sin θ) := by simp [hz.2]
  have p1 : 0 < (1 + z).im := by rw [i1]; positivity
  have p2 : 0 < (1 + u * z).im := by rw [i2]; positivity
  have n1 : 1 + z ≠ 0 := fun h => by rw [h] at p1; simp at p1
  have n2 : 1 + u * z ≠ 0 := fun h => by rw [h] at p2; simp at p2
  have a1 := Complex.arg_nonneg_iff.2 p1.le
  have a2 := Complex.arg_nonneg_iff.2 p2.le
  have b1 : arg (1 + z) < π := Complex.arg_lt_pi_iff.2 (Or.inr p1.ne')
  have b2 : arg (1 + u * z) < π := Complex.arg_lt_pi_iff.2 (Or.inr p2.ne')
  have hconj : arg (conj (1 + u * z)) = -arg (1 + u * z) := by
    rw [Complex.arg_conj, ite_eq_right b2.ne]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = r * (1 - u) * Real.sin θ / Real.sin φ := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    have : 0 < 1 - u := by linarith
    rw [hC]; positivity
  have hre : 1 + (1 + u) * r * Real.cos θ + u * r ^ 2 = C * Real.cos φ := by
    have h2 : 1 + (1 + u) * r * Real.cos θ + u * r ^ 2 =
        r * (Aa q u θ + (1 + u) * Real.cos θ) := by linarith
    rw [h2, hC]
    unfold Aa
    rw [← hφd, Real.sin_add, Real.sin_sub]
    field_simp
    ring
  have him : (1 - u) * r * Real.sin θ = C * Real.sin φ := by
    rw [hC]
    field_simp
  have hprod : (1 + z) * conj (1 + u * z) =
      (C : ℂ) * (Complex.cos (φ : ℝ) + Complex.sin (φ : ℝ) * I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    generalize Real.cos φ = c at hre
    generalize Real.sin φ = s at him
    apply Complex.ext
    · simp [hz.1, hz.2]
      rw [← hre]
      linear_combination (u * r ^ 2) * Real.sin_sq_add_cos_sq θ
    · simp [hz.1, hz.2]
      rw [← him]
      ring
  have h3 : arg ((1 + z) * conj (1 + u * z)) = φ := by
    rw [hprod]
    exact Complex.arg_mul_cos_add_sin_mul_I hC0 ⟨by linarith [Real.pi_pos], by linarith⟩
  have h4 := Complex.arg_mul n1 ((map_ne_zero (starRingEnd ℂ)).2 n2)
    (show arg (1 + z) + arg (conj (1 + u * z)) ∈ Ioc (-π) π by
      rw [hconj]; constructor <;> linarith)
  rw [h3, hconj] at h4
  simp only [lam, sub_im, Complex.log_im]
  linarith

/-- `log f(e^w) = w - σ Λ(e^w)`. -/
noncomputable def gl (q u : ℝ) (w : ℂ) : ℂ := w - (q - 1) * lam u (Complex.exp w)

/-- `ξ f'(ξ) / f(ξ)`, Eq. (3.1). -/
noncomputable def gd (q u : ℝ) (z : ℂ) : ℂ :=
  1 - (q - 1) * ((1 - u) * z / ((1 + z) * (1 + u * z)))

/-- `log f(ξ(θ))` on the arc. -/
noncomputable def ell (q u θ : ℝ) : ℝ := (gl q u (zet q u θ)).re

/-- `θ_0 = π - π / q`, Eq. (3.24). -/
noncomputable def th0 (q : ℝ) : ℝ := π - π / q

lemma hasDerivAt_gl (hu0 : 0 < u) (hu1 : u < 1) {w : ℂ} (h : Complex.exp w ∈ dom u) :
    HasDerivAt (gl q u) (gd q u (Complex.exp w)) w := by
  have h1 : HasDerivAt (fun w => lam u (Complex.exp w))
      ((1 - u) / ((1 + Complex.exp w) * (1 + u * Complex.exp w)) * Complex.exp w) w :=
    (hasDerivAt_lam h.2 (one_add_u_mem hu0 hu1 h.1.le)).comp w (Complex.hasDerivAt_exp w)
  have h2 : HasDerivAt (gl q u) (1 - (q - 1) *
      ((1 - u) / ((1 + Complex.exp w) * (1 + u * Complex.exp w)) * Complex.exp w)) w :=
    (hasDerivAt_id w).sub (h1.const_mul ((q : ℂ) - 1))
  refine h2.congr_deriv ?_
  simp only [gd]
  ring

/-- On the arc `f` is real and positive: `log f(ξ(θ))` is real. -/
lemma gl_zet (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    gl q u (zet q u θ) = (ell q u θ : ℂ) := by
  apply Complex.ext
  · simp [ell]
  · have h1 : (zet q u θ).im = θ := by simp [zet]
    have h2 : (gl q u (zet q u θ)).im =
        (zet q u θ).im - (q - 1) * (lam u (Complex.exp (zet q u θ))).im := by
      have : gl q u (zet q u θ) =
          zet q u θ - ((q - 1 : ℝ) : ℂ) * lam u (Complex.exp (zet q u θ)) := by
        simp only [gl]; push_cast; ring
      rw [this, sub_im, Complex.im_ofReal_mul]
    rw [h2, h1, lam_im hq hu0 hu h0 hπ, ofReal_im]
    have : q - 1 ≠ 0 := by linarith
    field_simp
    ring

/-- `Im (ξ f'/f) < 0` for `Im ξ > 0`, `|ξ| < u^(-1/2)`. -/
lemma gd_im_neg (hq : 2 < q) (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (hz : u * normSq z < 1)
    (him : 0 < z.im) : (gd q u z).im < 0 := by
  have n1 : 1 + z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    exact him.ne' this
  have n2 : 1 + u * z ≠ 0 := one_add_u_ne hu0 hu1 hz.le
  set N := (1 + z) * (1 + u * z) with hN
  have hN0 : 0 < normSq N := normSq_pos.2 (mul_ne_zero n1 n2)
  have h1 : gd q u z = 1 - (((q - 1) * (1 - u) : ℝ) : ℂ) * (z / N) := by
    simp only [gd, ← hN]; push_cast; ring
  have h2 : (z / N).im = z.im * (1 - u * normSq z) / normSq N := by
    rw [Complex.div_im, ← sub_div]
    congr 1
    rw [hN, normSq_apply]
    simp
    ring
  rw [h1, sub_im, Complex.im_ofReal_mul, h2, one_im, zero_sub, neg_lt_zero]
  have : 0 < q - 1 := by linarith
  have : 0 < 1 - u := by linarith
  have : 0 < 1 - u * normSq z := by linarith
  positivity

lemma differentiableAt_logr (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ)
    (hπ : θ < π) : DifferentiableAt ℝ (fun θ => Real.log (rr q u θ)) θ := by
  have hs := (sin_phi_pos hq h0 hπ.le).ne'
  obtain ⟨hr, -, -, hD⟩ := rr_props hq hu0 hu h0 hπ
  have hA := two_sqrt_lt_Aa hq hu0 hu h0 hπ
  have hs0 : 0 < √u := Real.sqrt_pos.2 hu0
  have hAd : DifferentiableAt ℝ (Aa q u) θ := by
    unfold Aa
    fun_prop (disch := exact hs)
  have h1 : DifferentiableAt ℝ (fun θ => √(Aa q u θ ^ 2 - 4 * u)) θ :=
    ((hAd.pow 2).sub_const _).sqrt hD.ne'
  have h2 : 0 < Aa q u θ + √(Aa q u θ ^ 2 - 4 * u) := by
    have := Real.sqrt_nonneg (Aa q u θ ^ 2 - 4 * u)
    linarith
  have h3 : DifferentiableAt ℝ (rr q u) θ := (differentiableAt_const (2 : ℝ)).div (hAd.add h1) h2.ne'
  exact h3.log hr.ne'

/-- Lemma 2 (d): along the arc, `(log f)' = (ξ f'/f) (log ξ)'` is real and positive. -/
lemma arc_deriv (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    ∃ v : ℂ, ∃ d : ℝ, HasDerivAt (zet q u) v θ ∧ 0 < d ∧
      gd q u (Complex.exp (zet q u θ)) * v = d ∧ HasDerivAt (ell q u) d θ := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hmem := exp_zet_mem_dom hq hu0 hu h0 hπ
  obtain ⟨s, hs⟩ : ∃ s, s = deriv (fun θ => Real.log (rr q u θ)) θ := ⟨_, rfl⟩
  have h1 : HasDerivAt (fun θ => Real.log (rr q u θ)) s θ := by
    rw [hs]; exact (differentiableAt_logr hq hu0 hu h0 hπ).hasDerivAt
  have hv : HasDerivAt (zet q u) ((s : ℂ) + I) θ := by
    have h2 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) (1 * I) θ :=
      (hasDerivAt_id θ).ofReal_comp.mul_const I
    rw [one_mul] at h2
    exact h1.ofReal_comp.add h2
  set z := Complex.exp (zet q u θ)
  have hc : HasDerivAt (fun θ => gl q u (zet q u θ)) (gd q u z * ((s : ℂ) + I)) θ :=
    (hasDerivAt_gl (q := q) hu0 hu1 hmem).comp θ hv
  have hre : HasDerivAt (ell q u) (gd q u z * ((s : ℂ) + I)).re θ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hc
  have him : HasDerivAt (fun θ => (gl q u (zet q u θ)).im) (gd q u z * ((s : ℂ) + I)).im θ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hc
  have him0 : (gd q u z * ((s : ℂ) + I)).im = 0 := by
    have hev : (fun θ => (gl q u (zet q u θ)).im) =ᶠ[𝓝 θ] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds h0 hπ] with t ht
      rw [gl_zet hq hu0 hu ht.1 ht.2, ofReal_im]
    exact (him.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const θ (0 : ℝ))
  have hneg : (gd q u z).im < 0 := by
    refine gd_im_neg hq hu0 hu1 hmem.1 ?_
    rw [(exp_zet hq hu0 hu h0 hπ).2]
    exact mul_pos (rr_props hq hu0 hu h0 hπ).1 (Real.sin_pos_of_pos_of_lt_pi h0 hπ)
  refine ⟨_, _, hv, ?_, ?_, hre⟩
  · simp at him0 ⊢
    generalize (gd q u z).re = a at *
    generalize (gd q u z).im = b at *
    by_contra hcon
    push Not at hcon
    have h3 : a = -(b * s) := by linarith
    rw [h3] at hcon
    have h4 : 0 ≤ -b * (s ^ 2 + 1) * (-1) := by nlinarith
    have h5 : 0 < -b * (s ^ 2 + 1) := by
      have : 0 < s ^ 2 + 1 := by positivity
      exact mul_pos (neg_pos.2 hneg) this
    linarith
  · apply Complex.ext
    · simp
    · rw [him0, ofReal_im]

lemma ell_strictMonoOn (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    StrictMonoOn (ell q u) (Ioo 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 π) ?_ ?_
  · intro θ hθ
    obtain ⟨_, d, -, -, -, hd⟩ := arc_deriv hq hu0 hu hθ.1 hθ.2
    exact hd.continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioo] at hθ
    obtain ⟨_, d, -, hd0, -, hd⟩ := arc_deriv hq hu0 hu hθ.1 hθ.2
    rw [hd.deriv]
    exact hd0

/-! ## The sign of the density on the contour (Lemma 4 of the paper) -/

/-- Eq. (3.25). -/
lemma Rc_im (z : ℂ) :
    (Rc u z).im = u * z.im * (1 + 2 * z.re + u * normSq z) / normSq (den u z) := by
  rw [Rc, Complex.div_im, ← sub_div]
  congr 1
  rw [normSq_apply]
  simp [den, pow_two]
  ring

lemma th0_mem (hq : 2 < q) : 0 < th0 q ∧ th0 q < π := by
  have h1 : 0 < π / q := div_pos Real.pi_pos (by linarith)
  have h2 : π / q < π := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  unfold th0
  constructor <;> linarith

lemma normSq_den_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ)
    (hπ : θ < π) : 0 < normSq (den u (Complex.exp (zet q u θ))) :=
  normSq_pos.2 (den_ne hu0 (hu.trans_lt (uc_lt_one hq)) (exp_zet_mem_dom hq hu0 hu h0 hπ).1)

/-- Lemma 4, Eq. (3.23). -/
lemma Rc_im_arc (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    (Rc u (Complex.exp (zet q u θ))).im =
      u * (1 - u) * rr q u θ ^ 2 * Real.sin θ /
        (Real.sin (θ / (q - 1)) * normSq (den u (Complex.exp (zet q u θ)))) *
        Real.sin (θ + θ / (q - 1)) := by
  have hz := exp_zet hq hu0 hu h0 hπ
  have hs := (sin_phi_pos hq h0 hπ.le).ne'
  have hd := (normSq_den_pos hq hu0 hu h0 hπ).ne'
  have h1 := sum_arc hq hu0 hu h0 hπ
  rw [Rc_im, hz.1, hz.2, normSq_exp_zet hq hu0 hu h0 hπ, ← mul_assoc 2, h1]
  field_simp

lemma Rc_im_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ)
    (hθ : θ < th0 q) : 0 < (Rc u (Complex.exp (zet q u θ))).im := by
  have hπ : θ < π := hθ.trans (th0_mem hq).2
  have hu1 : 0 < 1 - u := by linarith [hu.trans_lt (uc_lt_one hq)]
  have hs := sin_phi_pos hq h0 hπ.le
  have hd := normSq_den_pos hq hu0 hu h0 hπ
  have hr := (rr_props hq hu0 hu h0 hπ).1
  have hsθ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rw [Rc_im_arc hq hu0 hu h0 hπ]
  have h1 : 0 < Real.sin (θ + θ / (q - 1)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith [(phi_mem hq h0).1]
    · have hq1 : 0 < q - 1 := by linarith
      have hq0 : 0 < q := by linarith
      have e1 : θ + θ / (q - 1) = θ * q / (q - 1) := by field_simp; ring
      have e2 : th0 q = π * (q - 1) / q := by unfold th0; field_simp
      rw [e1, div_lt_iff₀ hq1]
      rw [e2, lt_div_iff₀ hq0] at hθ
      exact hθ
  positivity

lemma Rc_im_neg (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (hθ : th0 q < θ)
    (hπ : θ < π) : (Rc u (Complex.exp (zet q u θ))).im < 0 := by
  have h0 : 0 < θ := (th0_mem hq).1.trans hθ
  have hu1 : 0 < 1 - u := by linarith [hu.trans_lt (uc_lt_one hq)]
  have hs := sin_phi_pos hq h0 hπ.le
  have hd := normSq_den_pos hq hu0 hu h0 hπ
  have hr := (rr_props hq hu0 hu h0 hπ).1
  have hsθ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rw [Rc_im_arc hq hu0 hu h0 hπ]
  have h1 : Real.sin (θ + θ / (q - 1)) < 0 := by
    have hq1 : 0 < q - 1 := by linarith
    have hq0 : 0 < q := by linarith
    have e1 : θ + θ / (q - 1) = θ * q / (q - 1) := by field_simp; ring
    have e2 : th0 q = π * (q - 1) / q := by unfold th0; field_simp
    have h2 : π < θ + θ / (q - 1) := by
      rw [e1, lt_div_iff₀ hq1]
      rw [e2, div_lt_iff₀ hq0] at hθ
      exact hθ
    have h3 := (phi_mem hq h0).2
    have h4 : Real.sin (θ + θ / (q - 1)) = -Real.sin (θ + θ / (q - 1) - π) := by
      rw [Real.sin_sub_pi]; ring
    rw [h4, neg_lt_zero]
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  exact mul_neg_of_pos_of_neg (by positivity) h1

/-- Lemma 4: `τ(θ_0) = t_0`, i.e. `f(ξ(θ_0)) = κ t_0`. -/
lemma t0_mul_kappa (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    t0 q u * kappa q u = Real.exp (ell q u (th0 q)) := by
  obtain ⟨h0, hπ⟩ := th0_mem hq
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hu1 : 0 < 1 - u := by linarith [hu.trans_lt (uc_lt_one hq)]
  have e1 : th0 q / (q - 1) = π / q := by unfold th0; field_simp
  have e2 : th0 q + th0 q / (q - 1) = π := by rw [e1]; unfold th0; ring
  obtain ⟨hr, hr2, hr3, hD⟩ := rr_props hq hu0 hu h0 hπ
  have hz := exp_zet hq hu0 hu h0 hπ
  have hsum := sum_arc hq hu0 hu h0 hπ
  rw [e2, Real.sin_pi, mul_zero, zero_div] at hsum
  have hA : Aa q u (th0 q) = 2 * Real.cos (π / q) := by
    have hs := sin_phi_pos hq h0 hπ.le
    rw [e1] at hs
    unfold Aa
    rw [e2, e1, Real.sin_pi, div_eq_iff hs.ne']
    have : th0 q - π / q = π - 2 * (π / q) := by unfold th0; ring
    rw [this, Real.sin_pi_sub, Real.sin_two_mul]
    ring
  have hrinv : Real.cos (π / q) + √(Real.cos (π / q) ^ 2 - u) = (rr q u (th0 q))⁻¹ := by
    unfold rr
    rw [hA, show (2 * Real.cos (π / q)) ^ 2 - 4 * u = 2 ^ 2 * (Real.cos (π / q) ^ 2 - u) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), inv_div]
    ring
  set r := rr q u (th0 q)
  set z := Complex.exp (zet q u (th0 q)) with hzd
  have hn1 : normSq (1 + z) = (1 - u) * r ^ 2 := by
    rw [normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add, hz.1, hz.2]
    linear_combination hsum + r ^ 2 * Real.sin_sq_add_cos_sq (th0 q)
  have hn2 : normSq (1 + u * z) = 1 - u := by
    rw [normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, hz.1, hz.2]
    linear_combination u * hsum + u ^ 2 * r ^ 2 * Real.sin_sq_add_cos_sq (th0 q)
  have hlre : (lam u z).re = Real.log r := by
    simp only [lam, sub_re, Complex.log_re, Complex.norm_def, hn1, hn2]
    rw [Real.sqrt_mul hu1.le, Real.sqrt_sq hr.le,
      Real.log_mul (Real.sqrt_pos.2 hu1).ne' hr.ne']
    ring
  have hell : ell q u (th0 q) = -(q - 2) * Real.log r := by
    have h1 : ell q u (th0 q) = (zet q u (th0 q)).re - (q - 1) * (lam u z).re := by
      have : gl q u (zet q u (th0 q)) = zet q u (th0 q) - ((q - 1 : ℝ) : ℂ) * lam u z := by
        simp only [gl]; push_cast; rfl
      rw [ell, this, sub_re, Complex.re_ofReal_mul]
    have h2 : (zet q u (th0 q)).re = Real.log r := by simp [zet, r]
    rw [h1, h2, hlre]
    ring
  have hsu : 0 < √u := Real.sqrt_pos.2 hu0
  have hk : kappa q u = √u ^ (q - 2) := by
    unfold kappa
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]
    congr 1
    ring
  rw [hell, t0, hk, hrinv, ← Real.mul_rpow (by positivity) hsu.le, div_mul_cancel₀ _ hsu.ne',
    Real.rpow_def_of_pos (inv_pos.2 hr), Real.log_inv]
  congr 1
  ring

/-! ## The integrand in the variable `w = log ξ` -/

/-- `ξ (κ/f)^n R f'/f` at `ξ = e^w`. -/
noncomputable def Fw (q u : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  Complex.exp w * ((Complex.exp w ^ n)⁻¹ * Kc q u n (Complex.exp w))

lemma differentiableAt_Fw (hu0 : 0 < u) (hu1 : u < 1) {n : ℕ} {w : ℂ}
    (h : Complex.exp w ∈ dom u) : DifferentiableAt ℂ (Fw q u n) w := by
  have hK : DifferentiableAt ℂ (fun w => Kc q u n (Complex.exp w)) w :=
    (differentiableAt_Kc hu0 hu1 h).comp w Complex.differentiableAt_exp
  have h1 : DifferentiableAt ℂ (fun w => (Complex.exp w ^ n)⁻¹) w :=
    (Complex.differentiableAt_exp.pow n).inv (pow_ne_zero n (Complex.exp_ne_zero w))
  exact Complex.differentiableAt_exp.mul (h1.mul hK)

lemma lam_conj {z : ℂ} (h1 : 1 + z ∈ slitPlane) (h2 : 1 + u * z ∈ slitPlane) :
    lam u (conj z) = conj (lam u z) := by
  have e1 : 1 + conj z = conj (1 + z) := by simp
  have e2 : 1 + u * conj z = conj (1 + u * z) := by simp
  simp only [lam]
  rw [e1, e2, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi h1),
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi h2), map_sub]

lemma Kc_conj {n : ℕ} {z : ℂ} (h1 : 1 + z ∈ slitPlane) (h2 : 1 + u * z ∈ slitPlane) :
    Kc q u n (conj z) = conj (Kc q u n z) := by
  simp only [Kc, Bc, Qc, den, phin, lam_conj h1 h2, map_mul, map_div₀, map_add, map_sub, map_one,
    map_pow, Complex.conj_ofReal, ← Complex.exp_conj, map_natCast, map_ofNat]

lemma Fw_conj (hu0 : 0 < u) (hu1 : u < 1) {n : ℕ} {w : ℂ} (h : Complex.exp w ∈ dom u) :
    Fw q u n (conj w) = conj (Fw q u n w) := by
  simp only [Fw, Complex.exp_conj, map_mul, map_inv₀, map_pow,
    Kc_conj h.2 (one_add_u_mem hu0 hu1 h.1.le)]

lemma exp_mem_dom_of_neg (hu1 : u < 1) {w : ℂ} (h : w.re < 0) : Complex.exp w ∈ dom u := by
  apply ball_subset_dom hu1
  simpa [Complex.norm_exp] using h

/-- The vertical segment of height `2 π` is the circle `|ξ| = e^s`. -/
lemma integral_Fw (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) {s : ℝ} (hs : s < 0) :
    ∫ θ in (0 : ℝ)..2 * π, Fw q u n (s + θ * I) = ((2 * π * (n * L q u n) : ℝ) : ℂ) := by
  have h := circle_Kc (q := q) hu0 hu1 n (Real.exp_pos s) (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hs)
  have hc : ∀ θ : ℝ, circleMap 0 (Real.exp s) θ = Complex.exp (s + θ * I) := by
    intro θ
    rw [circleMap, zero_add, Complex.exp_add, Complex.ofReal_exp]
  have h2 : (∮ z in C(0, Real.exp s), (z ^ n)⁻¹ * Kc q u n z) =
      I * ∫ θ in (0 : ℝ)..2 * π, Fw q u n (s + θ * I) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    congr 1
    ext θ
    rw [deriv_circleMap, hc, smul_eq_mul, Fw]
    ring
  rw [h2] at h
  have h3 : I * ∫ θ in (0 : ℝ)..2 * π, Fw q u n (s + θ * I) =
      I * ((2 * π * (n * L q u n) : ℝ) : ℂ) := by
    rw [h]; push_cast; ring
  exact mul_left_cancel₀ I_ne_zero h3

lemma continuous_line (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) {s : ℝ} (hs : s < 0) :
    Continuous fun θ : ℝ => Fw q u n (s + θ * I) := by
  rw [continuous_iff_continuousAt]
  intro θ
  have h1 : Complex.exp ((s : ℂ) + θ * I) ∈ dom u := exp_mem_dom_of_neg hu1 (by simpa using hs)
  have h2 : ContinuousAt (fun θ : ℝ => (s : ℂ) + θ * I) θ := by fun_prop
  exact ContinuousAt.comp (g := Fw q u n) (f := fun θ : ℝ => (s : ℂ) + θ * I)
    (differentiableAt_Fw hu0 hu1 h1).continuousAt h2

/-- Eq. (3.22) on a circle: the upper half of the circle gives the coefficient. -/
lemma integral_re_Fw (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) {s : ℝ} (hs : s < 0) :
    ∫ θ in (0 : ℝ)..π, (Fw q u n (s + θ * I)).re = π * (n * L q u n) := by
  have hcont := continuous_line (q := q) hu0 hu1 n hs
  have hh : Continuous fun θ : ℝ => (Fw q u n (s + θ * I)).re :=
    Complex.continuous_re.comp hcont
  have h1 : ∫ θ in (0 : ℝ)..2 * π, (Fw q u n (s + θ * I)).re = 2 * π * (n * L q u n) := by
    have h2 := Complex.reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 (2 * π))
    rw [integral_Fw hu0 hu1 n hs] at h2
    simpa using h2
  have hsym : ∀ θ : ℝ, (Fw q u n (s + ((2 * π - θ : ℝ) : ℂ) * I)).re =
      (Fw q u n (s + θ * I)).re := by
    intro θ
    have e1 : Complex.exp (s + ((2 * π - θ : ℝ) : ℂ) * I) =
        Complex.exp (conj ((s : ℂ) + θ * I)) := by
      have : (s : ℂ) + ((2 * π - θ : ℝ) : ℂ) * I = conj ((s : ℂ) + θ * I) + 2 * π * I := by
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have e2 : Fw q u n (s + ((2 * π - θ : ℝ) : ℂ) * I) = Fw q u n (conj ((s : ℂ) + θ * I)) := by
      simp only [Fw, e1]
    rw [e2, Fw_conj hu0 hu1 (exp_mem_dom_of_neg hu1 (by simpa using hs)), Complex.conj_re]
  have h3 : ∫ θ in π..2 * π, (Fw q u n (s + θ * I)).re =
      ∫ θ in (0 : ℝ)..π, (Fw q u n (s + θ * I)).re := by
    have h4 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
      (fun θ : ℝ => (Fw q u n (s + θ * I)).re) (2 * π)
    rw [show 2 * π - π = π by ring, sub_zero] at h4
    rw [← h4]
    exact intervalIntegral.integral_congr fun θ _ => hsym θ
  have h5 := intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable (μ := MeasureTheory.volume) 0 π)
    (hh.intervalIntegrable (μ := MeasureTheory.volume) π (2 * π))
  rw [h1, h3] at h5
  linarith

/-- Near `ξ = -1` the integrand stays bounded. -/
lemma Fw_bound_pi (hq : 2 < q) (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) :
    ∃ C, ∀ᶠ w in 𝓝 ((π : ℂ) * I), Complex.exp w ∈ dom u → ‖Fw q u n w‖ ≤ C := by
  have hexp : ContinuousAt Complex.exp ((π : ℂ) * I) := Complex.continuous_exp.continuousAt
  have hB : ContinuousAt (fun w => Bc q u (Complex.exp w)) ((π : ℂ) * I) := by
    refine ContinuousAt.comp (g := Bc q u) (f := Complex.exp) ?_ hexp
    rw [Complex.exp_pi_mul_I]
    exact (differentiableAt_Bc hu0 hu1 (by simpa using hu1)).continuousAt
  have hH : ContinuousAt (fun w => Complex.exp w * ((Complex.exp w ^ n)⁻¹ *
      Bc q u (Complex.exp w))) ((π : ℂ) * I) :=
    hexp.mul (((hexp.pow n).inv₀ (pow_ne_zero n (Complex.exp_ne_zero _))).mul hB)
  set H := fun w => Complex.exp w * ((Complex.exp w ^ n)⁻¹ * Bc q u (Complex.exp w)) with hHd
  have h1 : ∀ᶠ w in 𝓝 ((π : ℂ) * I), ‖H w‖ < ‖H (π * I)‖ + 1 :=
    hH.norm.eventually_lt_const (by linarith)
  have h2 : ∀ᶠ w in 𝓝 ((π : ℂ) * I), ‖1 + Complex.exp w‖ < ‖1 + u * Complex.exp w‖ := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    rw [Complex.exp_pi_mul_I]
    have : (1 : ℂ) + u * -1 = ((1 - u : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    simp [hu1]
  refine ⟨(‖H (π * I)‖ + 1) * |kappa q u ^ n|, ?_⟩
  filter_upwards [h1, h2] with w hw1 hw2 hw
  have e1 : Fw q u n w = H w * phin q u n (Complex.exp w) := by
    simp only [Fw, hHd, Kc]; ring
  have e2 : ‖phin q u n (Complex.exp w)‖ ≤ |kappa q u ^ n| := by
    rw [phin, norm_mul, Complex.norm_exp, ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have e3 : ((n : ℂ) * (q - 1) * lam u (Complex.exp w)).re =
        (n * (q - 1)) * (lam u (Complex.exp w)).re := by
      have : (n : ℂ) * (q - 1) * lam u (Complex.exp w) =
          ((n * (q - 1) : ℝ) : ℂ) * lam u (Complex.exp w) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [e3]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg n.cast_nonneg (by linarith)) ?_
    simp only [lam, sub_re, Complex.log_re, sub_nonpos]
    exact Real.log_le_log (norm_pos_iff.2 (slitPlane_ne_zero hw.2)) hw2.le
  rw [e1, norm_mul]
  exact mul_le_mul hw1.le e2 (norm_nonneg _) (by positivity)

/-- Near a point of the positive real axis with `u ξ^2 ≤ 1` the integrand is bounded. -/
lemma Fw_bound_real (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) {s : ℝ}
    (hs : u * Real.exp s ^ 2 ≤ 1) :
    ∃ C, ∀ᶠ w in 𝓝 (s : ℂ), Complex.exp w ∈ dom u → ‖Fw q u n w‖ ≤ C := by
  have hz : Complex.exp (s : ℂ) = ((Real.exp s : ℝ) : ℂ) := (Complex.ofReal_exp s).symm
  have hx := Real.exp_pos s
  have hns : u * normSq (Complex.exp (s : ℂ)) ≤ 1 := by
    rw [hz, normSq_ofReal, ← pow_two]; exact hs
  have h1 : 1 + Complex.exp (s : ℂ) ∈ slitPlane := by
    left
    rw [hz, add_re, one_re, ofReal_re]
    linarith
  have h2 := one_add_u_mem hu0 hu1 hns
  have hd : den u (Complex.exp (s : ℂ)) ≠ 0 := fun h => by
    have := (den_eq_zero hu0 hu1 h).2
    rw [hz, ofReal_re] at this
    linarith
  have hB : DifferentiableAt ℂ (Bc q u) (Complex.exp (s : ℂ)) :=
    ((differentiable_Qc _).const_mul (u : ℂ)).div
      ((differentiable_den _).mul (differentiable_one_add_u _))
      (mul_ne_zero hd (slitPlane_ne_zero h2))
  have hK : DifferentiableAt ℂ (Kc q u n) (Complex.exp (s : ℂ)) :=
    hB.mul (hasDerivAt_phin h1 h2).differentiableAt
  have hK' : DifferentiableAt ℂ (fun w => Kc q u n (Complex.exp w)) (s : ℂ) :=
    hK.comp _ Complex.differentiableAt_exp
  have h3 : DifferentiableAt ℂ (fun w => (Complex.exp w ^ n)⁻¹) (s : ℂ) :=
    (Complex.differentiableAt_exp.pow n).inv (pow_ne_zero n (Complex.exp_ne_zero _))
  have hF : ContinuousAt (Fw q u n) (s : ℂ) :=
    (Complex.differentiableAt_exp.mul (h3.mul hK')).continuousAt
  refine ⟨‖Fw q u n s‖ + 1, ?_⟩
  filter_upwards [hF.norm.eventually_lt_const (lt_add_one _)] with w hw _
  exact hw.le

/-! ## Deformation of the contour (Lemma 3 of the paper)

In the variable `w = log ξ` the disc `|ξ| < u^(-1/2)` without the cut is a convex half strip.
There the integrand has a primitive `P`. Along the arc `Im P` runs from `c` to `c + J`, where `J`
is the integral over the upper half of a small circle. -/

/-- The half strip `Re w < -(log u)/2`, `|Im w| < π`. -/
def strip (u : ℝ) : Set ℂ :=
  {w | w.re < -Real.log u / 2} ∩ ({w | w.im < π} ∩ {w | -π < w.im})

lemma convex_strip : Convex ℝ (strip u) :=
  (convex_halfSpace_re_lt _).inter ((convex_halfSpace_im_lt _).inter (convex_halfSpace_im_gt _))

lemma isOpen_strip : IsOpen (strip u) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im))

lemma exp_mem_dom_of_strip (hu0 : 0 < u) {w : ℂ} (h : w ∈ strip u) : Complex.exp w ∈ dom u := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [mem_ofPred_eq] at h1 h2 h3
  constructor
  · rw [normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]
    nth_rw 1 [← Real.exp_log hu0]
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    push_cast
    linarith
  · by_cases hs : Real.sin w.im = 0
    · left
      have h4 := (Real.sin_eq_zero_iff_of_lt_of_lt h3 h2).1 hs
      rw [add_re, one_re, Complex.exp_re, h4, Real.cos_zero, mul_one]
      linarith [Real.exp_pos w.re]
    · right
      rw [add_im, one_im, zero_add, Complex.exp_im]
      exact mul_ne_zero (Real.exp_pos _).ne' hs

/-- Lemma 3 in terms of a primitive. -/
theorem arc_limits (hu0 : 0 < u) (hu1 : u < 1) {G : ℂ → ℂ}
    (hG : ∀ w, Complex.exp w ∈ dom u → DifferentiableAt ℂ G w)
    (hreal : ∀ s : ℝ, Complex.exp (s : ℂ) ∈ dom u → (G s).im = 0)
    {J : ℝ} (hJ : ∀ s : ℝ, s < 0 → ∫ θ in (0 : ℝ)..π, (G (s + θ * I)).re = J)
    {s0 : ℝ} (hb0 : ∃ C, ∀ᶠ w in 𝓝 (s0 : ℂ), Complex.exp w ∈ dom u → ‖G w‖ ≤ C)
    (hbπ : ∃ C, ∀ᶠ w in 𝓝 ((π : ℂ) * I), Complex.exp w ∈ dom u → ‖G w‖ ≤ C)
    {ζ : ℝ → ℂ} (hζ : ∀ θ ∈ Ioo 0 π, ζ θ ∈ strip u ∧ (ζ θ).im = θ)
    (hζ0 : Tendsto ζ (𝓝[>] 0) (𝓝 (s0 : ℂ))) (hζπ : Tendsto ζ (𝓝[<] π) (𝓝 ((π : ℂ) * I))) :
    ∃ P : ℂ → ℂ, (∀ w ∈ strip u, HasDerivAt P (G w) w) ∧ ∃ c : ℝ,
      Tendsto (fun θ => (P (ζ θ)).im) (𝓝[>] 0) (𝓝 c) ∧
      Tendsto (fun θ => (P (ζ θ)).im) (𝓝[<] π) (𝓝 (c + J)) := by
  have hlog : Real.log u < 0 := Real.log_neg hu0 hu1
  obtain ⟨P, hP0⟩ := (convex_strip (u := u)).exists_forall_hasDerivWithinAt (𝕜 := ℂ) (f := G)
    (fun w hw => (hG w (exp_mem_dom_of_strip hu0 hw)).differentiableWithinAt)
  have hP : ∀ w ∈ strip u, HasDerivAt P (G w) w := fun w hw =>
    (hP0 w hw).hasDerivAt (isOpen_strip.mem_nhds hw)
  refine ⟨P, hP, ?_⟩
  set M := -Real.log u / 2 with hM
  have hM0 : 0 < M := by rw [hM]; linarith
  have hreal_mem : ∀ s : ℝ, s < M → (s : ℂ) ∈ strip u := fun s hs =>
    ⟨by simpa using hs, by simpa using Real.pi_pos, by simpa using Real.pi_pos⟩
  -- the imaginary part of `P` is constant on the real axis
  have hconst : ∀ s : ℝ, s < M → (P s).im = (P ((M - 1 : ℝ) : ℂ)).im := by
    have hd : ∀ s : ℝ, s < M → HasDerivAt (fun y : ℝ => (P (y : ℂ)).im) 0 s := by
      intro s hs
      have h1 := (hP s (hreal_mem s hs)).comp_ofReal
      have h2 : HasDerivAt (fun y : ℝ => (P (y : ℂ)).im) (G s).im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1
      rwa [hreal s (exp_mem_dom_of_strip hu0 (hreal_mem s hs))] at h2
    intro s hs
    exact isOpen_Iio.is_const_of_deriv_eq_zero (s := Iio M) isPreconnected_Iio
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hs (show M - 1 < M by linarith)
  set c := (P ((M - 1 : ℝ) : ℂ)).im with hc
  refine ⟨c, ?_, ?_⟩
  · -- the end `θ → 0`
    obtain ⟨C, hC⟩ := hb0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hC
    have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ‖(P (ζ θ)).im - c‖ ≤ C * θ := by
      filter_upwards [hζ0.eventually (Metric.ball_mem_nhds _ hδ),
        Ioo_mem_nhdsGT Real.pi_pos] with θ h1 h2
      obtain ⟨h3, h4⟩ := hζ θ h2
      have h5 : ((ζ θ).re : ℂ) ∈ strip u := hreal_mem _ h3.1
      have h6 : ((ζ θ).re : ℂ) ∈ Metric.ball (s0 : ℂ) δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h1' : ‖ζ θ - (s0 : ℂ)‖ < δ := by rw [← dist_eq_norm]; exact h1
        refine lt_of_le_of_lt ?_ h1'
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        simpa using Complex.abs_re_le_norm (ζ θ - s0)
      have h7 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := P) (f' := G)
        (s := Metric.ball (s0 : ℂ) δ ∩ strip u) (C := C)
        (fun w hw => (hP w hw.2).hasDerivWithinAt)
        (fun w hw => hball w hw.1 (exp_mem_dom_of_strip hu0 hw.2))
        ((convex_ball _ _).inter convex_strip) ⟨h6, h5⟩ ⟨h1, h3⟩
      have h8 : ‖ζ θ - ((ζ θ).re : ℂ)‖ = θ := by
        have : ζ θ - ((ζ θ).re : ℂ) = ((ζ θ).im : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, h4, Real.norm_eq_abs,
          abs_of_pos h2.1]
      rw [h8] at h7
      refine le_trans ?_ h7
      rw [← hconst _ h3.1, ← sub_im, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm _
    have hlim : Tendsto (fun θ : ℝ => C * θ) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun θ : ℝ => C * θ) (𝓝 0) (𝓝 (C * 0)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev hlim)
  · -- the end `θ → π`
    obtain ⟨C, hC⟩ := hbπ
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hC
    have hline : ∀ s : ℝ, s < 0 → Continuous fun ϑ : ℝ => (G (s + ϑ * I)).re := by
      intro s hs
      refine Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun ϑ => ?_)
      have h1 : Complex.exp ((s : ℂ) + ϑ * I) ∈ dom u := exp_mem_dom_of_neg hu1 (by simpa using hs)
      exact ContinuousAt.comp (g := G) (f := fun ϑ : ℝ => (s : ℂ) + ϑ * I)
        (hG _ h1).continuousAt (by fun_prop)
    have hvert : ∀ s θ : ℝ, s < 0 → 0 < θ → θ < π →
        (P (s + θ * I)).im = c + ∫ ϑ in (0 : ℝ)..θ, (G (s + ϑ * I)).re := by
      intro s θ hs h0 hπ
      have hmem : ∀ ϑ ∈ uIcc 0 θ, (s : ℂ) + ϑ * I ∈ strip u := by
        intro ϑ hϑ
        rw [uIcc_of_le h0.le] at hϑ
        refine ⟨?_, ?_, ?_⟩
        · simp only [mem_ofPred_eq]; simp; linarith
        · simp only [mem_ofPred_eq]; simp; linarith [hϑ.2]
        · simp only [mem_ofPred_eq]; simp; linarith [hϑ.1, Real.pi_pos]
      have hd : ∀ ϑ ∈ uIcc 0 θ, HasDerivAt (fun ϑ : ℝ => (P (s + ϑ * I)).im)
          (G (s + ϑ * I)).re ϑ := by
        intro ϑ hϑ
        have h1 : HasDerivAt (fun ϑ : ℝ => (s : ℂ) + ϑ * I) (1 * I) ϑ :=
          ((hasDerivAt_id ϑ).ofReal_comp.mul_const I).const_add _
        have h2 : HasDerivAt (fun ϑ : ℝ => P (s + ϑ * I)) (G (s + ϑ * I) * (1 * I)) ϑ :=
          HasDerivAt.comp (h₂ := P) (h := fun ϑ : ℝ => (s : ℂ) + ϑ * I) ϑ (hP _ (hmem ϑ hϑ)) h1
        have h3 : HasDerivAt (fun ϑ : ℝ => (P (s + ϑ * I)).im) (G (s + ϑ * I) * (1 * I)).im ϑ :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt ϑ h2
        simpa using h3
      have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hline s hs).intervalIntegrable _ _)
      rw [h4]
      have h5 : (P (s + ((0 : ℝ) : ℂ) * I)).im = c := by
        rw [ofReal_zero, zero_mul, add_zero]
        exact hconst s (hs.trans hM0)
      rw [h5]
      ring
    -- comparison point `w2 = -(π - θ) + i θ`
    have hev : ∀ᶠ θ in 𝓝[<] π, ‖(P (ζ θ)).im - (c + J)‖ ≤
        C * ‖ζ θ - (((θ - π : ℝ) : ℂ) + θ * I)‖ + C * |π - θ| := by
      filter_upwards [hζπ.eventually (Metric.ball_mem_nhds _ hη), Ioo_mem_nhdsLT Real.pi_pos,
        Ioo_mem_nhdsLT (show π - η / 2 < π by linarith)] with θ h1 h2 h3
      obtain ⟨h4, h5⟩ := hζ θ h2
      have hs : θ - π < 0 := by linarith [h2.2]
      have hclose : ∀ ϑ : ℝ, θ ≤ ϑ → ϑ ≤ π →
          ((θ - π : ℝ) : ℂ) + ϑ * I ∈ Metric.ball ((π : ℂ) * I) η := by
        intro ϑ ha hb
        rw [Metric.mem_ball, dist_eq_norm]
        have e1 : ((θ - π : ℝ) : ℂ) + ϑ * I - π * I =
            ((θ - π : ℝ) : ℂ) + ((ϑ - π : ℝ) : ℂ) * I := by push_cast; ring
        rw [e1]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hs, abs_of_nonpos (by linarith)]
        linarith [h3.1]
      have h6 : ((θ - π : ℝ) : ℂ) + θ * I ∈ strip u := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [mem_ofPred_eq]; simp; linarith
        · simp only [mem_ofPred_eq]; simp; linarith [h2.2]
        · simp only [mem_ofPred_eq]; simp; linarith [h2.1, Real.pi_pos]
      have h7 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := P) (f' := G)
        (s := Metric.ball ((π : ℂ) * I) η ∩ strip u) (C := C)
        (fun w hw => (hP w hw.2).hasDerivWithinAt)
        (fun w hw => hball w hw.1 (exp_mem_dom_of_strip hu0 hw.2))
        ((convex_ball _ _).inter convex_strip) ⟨hclose θ le_rfl h2.2.le, h6⟩ ⟨h1, h4⟩
      have h8 := hvert (θ - π) θ hs h2.1 h2.2
      have h9 := intervalIntegral.integral_add_adjacent_intervals
        ((hline (θ - π) hs).intervalIntegrable (μ := MeasureTheory.volume) 0 θ)
        ((hline (θ - π) hs).intervalIntegrable (μ := MeasureTheory.volume) θ π)
      rw [hJ _ hs] at h9
      have h10 : ‖∫ ϑ in θ..π, (G (((θ - π : ℝ) : ℂ) + ϑ * I)).re‖ ≤ C * |π - θ| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun ϑ hϑ => ?_
        rw [uIoc_of_le h2.2.le] at hϑ
        refine le_trans ?_ (hball _ (hclose ϑ hϑ.1.le hϑ.2)
          (exp_mem_dom_of_neg hu1 (by simpa using hs)))
        exact Complex.abs_re_le_norm _
      have h11 : (P (ζ θ)).im - (c + J) =
          (P (ζ θ) - P (((θ - π : ℝ) : ℂ) + θ * I)).im -
            ∫ ϑ in θ..π, (G (((θ - π : ℝ) : ℂ) + ϑ * I)).re := by
        rw [sub_im, h8, ← h9]; ring
      rw [h11]
      refine (norm_sub_le _ _).trans (add_le_add ?_ h10)
      exact (Complex.abs_im_le_norm _).trans h7
    have hlim : Tendsto (fun θ : ℝ => C * ‖ζ θ - (((θ - π : ℝ) : ℂ) + θ * I)‖ + C * |π - θ|)
        (𝓝[<] π) (𝓝 0) := by
      have h1 : Tendsto (fun θ : ℝ => ((θ - π : ℝ) : ℂ) + θ * I) (𝓝[<] π) (𝓝 ((π : ℂ) * I)) := by
        have : Tendsto (fun θ : ℝ => ((θ - π : ℝ) : ℂ) + θ * I) (𝓝 π)
            (𝓝 (((π - π : ℝ) : ℂ) + π * I)) := Continuous.tendsto (by fun_prop) π
        rw [sub_self, ofReal_zero, zero_add] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun θ : ℝ => |π - θ|) (𝓝[<] π) (𝓝 0) := by
        have : Tendsto (fun θ : ℝ => |π - θ|) (𝓝 π) (𝓝 |π - π|) :=
          Continuous.tendsto (by fun_prop) π
        rw [sub_self, abs_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h3 := ((hζπ.sub h1).norm.const_mul C).add (h2.const_mul C)
      simpa using h3
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev hlim)

/-! ## The end points of the arc (Lemma 2 (c) of the paper) -/

/-- The smaller zero `x_-` of `Q`. -/
noncomputable def xm (q u : ℝ) : ℝ :=
  2 / (q - 2 - q * u + √((q - 2 - q * u) ^ 2 - 4 * u))

lemma tendsto_sin_mul_div (c : ℝ) :
    Tendsto (fun θ : ℝ => Real.sin (c * θ) / θ) (𝓝[>] 0) (𝓝 c) := by
  have h1 : HasDerivAt (fun θ : ℝ => Real.sin (c * θ)) (Real.cos (c * 0) * (c * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul c).sin
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1 h1
  simp only [zero_add, mul_zero, Real.sin_zero, sub_zero, Real.cos_zero, one_mul, mul_one,
    smul_eq_mul] at h2
  refine (h2.mono_left (nhdsWithin_mono 0 fun x hx => (ne_of_gt hx))).congr fun θ => ?_
  rw [div_eq_inv_mul]

lemma Aa_tendsto_zero (hq : 2 < q) : Tendsto (Aa q u) (𝓝[>] 0) (𝓝 (q - 2 - q * u)) := by
  have hσ : 0 < q - 1 := by linarith
  have h1 := tendsto_sin_mul_div (1 - 1 / (q - 1))
  have h2 := tendsto_sin_mul_div (1 + 1 / (q - 1))
  have h3 := tendsto_sin_mul_div (1 / (q - 1))
  have h4 := (h1.sub (h2.const_mul u)).div h3 (by positivity)
  have e1 : (1 - 1 / (q - 1) - u * (1 + 1 / (q - 1))) / (1 / (q - 1)) = q - 2 - q * u := by
    field_simp
    ring
  rw [e1] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ0 : θ ≠ 0 := (show (0 : ℝ) < θ from hθ).ne'
  have e2 : (1 - 1 / (q - 1)) * θ = θ - θ / (q - 1) := by ring
  have e3 : (1 + 1 / (q - 1)) * θ = θ + θ / (q - 1) := by ring
  have e4 : 1 / (q - 1) * θ = θ / (q - 1) := by ring
  simp only [Pi.div_apply, e2, e3, e4, Aa]
  rw [← mul_div_assoc, ← sub_div, div_div_div_cancel_right₀ hθ0]

lemma A0_pos (hq : 2 < q) (hu : u ≤ uc q) : 0 < q - 2 - q * u := by
  have hq0 : 0 < q := by linarith
  have h1 : q * uc q = (q - 2) * ((q - 2) / q) := by
    unfold uc; field_simp
  have h2 : (q - 2) / q < 1 := by rw [div_lt_one hq0]; linarith
  have h3 : q * u ≤ q * uc q := mul_le_mul_of_nonneg_left hu hq0.le
  nlinarith

/-- The discriminant, Eq. (3.3), is not negative for `u ≤ u_c`. -/
lemma disc_nonneg (hq : 2 < q) (hu : u ≤ uc q) : 0 ≤ (q - 2 - q * u) ^ 2 - 4 * u := by
  have hq0 : 0 < q := by linarith
  have h1 : (q - 2 - q * u) ^ 2 - 4 * u = (1 - u) * ((q - 2) ^ 2 - q ^ 2 * u) := by ring
  have h2 : q ^ 2 * uc q = (q - 2) ^ 2 := by unfold uc; field_simp
  have h3 : q ^ 2 * u ≤ q ^ 2 * uc q := mul_le_mul_of_nonneg_left hu (by positivity)
  rw [h1]
  exact mul_nonneg (by linarith [hu.trans_lt (uc_lt_one hq)]) (by linarith)

lemma xm_pos (hq : 2 < q) (hu : u ≤ uc q) : 0 < xm q u := by
  have := A0_pos hq hu
  have := Real.sqrt_nonneg ((q - 2 - q * u) ^ 2 - 4 * u)
  unfold xm
  positivity

/-- `x_-` is a zero of `Q`. -/
lemma Q_xm (hq : 2 < q) (hu : u ≤ uc q) :
    u * xm q u ^ 2 - (q - 2 - q * u) * xm q u + 1 = 0 := by
  have h1 := A0_pos hq hu
  have h2 := Real.sqrt_nonneg ((q - 2 - q * u) ^ 2 - 4 * u)
  have h3 := Real.sq_sqrt (disc_nonneg hq hu)
  unfold xm
  generalize q - 2 - q * u = A at *
  generalize √(A ^ 2 - 4 * u) = D at *
  have : A + D ≠ 0 := by linarith
  field_simp
  nlinarith

/-- Lemma 2 (c): `r(θ) → x_-` for `θ → 0`. -/
lemma rr_tendsto_zero (hq : 2 < q) (hu : u ≤ uc q) :
    Tendsto (rr q u) (𝓝[>] 0) (𝓝 (xm q u)) := by
  have hA := Aa_tendsto_zero (u := u) hq
  have h1 := A0_pos hq hu
  have h2 := Real.sqrt_nonneg ((q - 2 - q * u) ^ 2 - 4 * u)
  have h3 : Tendsto (fun θ => √(Aa q u θ ^ 2 - 4 * u)) (𝓝[>] 0)
      (𝓝 √((q - 2 - q * u) ^ 2 - 4 * u)) :=
    (Real.continuous_sqrt.tendsto _).comp ((hA.pow 2).sub_const _)
  exact tendsto_const_nhds.div (hA.add h3) (by linarith)

/-- Lemma 2 (c): `r(θ) → 1` for `θ → π`. -/
lemma rr_tendsto_pi (hq : 2 < q) (hu1 : u < 1) : Tendsto (rr q u) (𝓝[<] π) (𝓝 1) := by
  have hs := (sin_phi_pos hq Real.pi_pos le_rfl).ne'
  have hA : ContinuousAt (Aa q u) π := by
    unfold Aa
    fun_prop (disch := exact hs)
  have hAπ : Aa q u π = 1 + u := by
    unfold Aa
    rw [Real.sin_pi_sub, add_comm π, Real.sin_add_pi]
    field_simp
    ring
  have hD : √(Aa q u π ^ 2 - 4 * u) = 1 - u := by
    rw [hAπ, show (1 + u) ^ 2 - 4 * u = (1 - u) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have h1 : ContinuousAt (rr q u) π := by
    have h2 : ContinuousAt (fun θ => √(Aa q u θ ^ 2 - 4 * u)) π :=
      ((hA.pow 2).sub continuousAt_const).sqrt
    have hne : Aa q u π + √(Aa q u π ^ 2 - 4 * u) ≠ 0 := by
      rw [hD, hAπ, show 1 + u + (1 - u) = 2 by ring]
      norm_num
    exact continuousAt_const.div (hA.add h2) hne
  have h3 : rr q u π = 1 := by
    unfold rr
    rw [hD, hAπ, show 1 + u + (1 - u) = 2 by ring]
    norm_num
  have h4 := h1.tendsto
  rw [h3] at h4
  exact h4.mono_left nhdsWithin_le_nhds

lemma zet_mem_strip (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    ∀ θ ∈ Ioo 0 π, zet q u θ ∈ strip u ∧ (zet q u θ).im = θ := by
  intro θ hθ
  obtain ⟨hr, -, hr3, -⟩ := rr_props hq hu0 hu hθ.1 hθ.2
  have h1 : (zet q u θ).re = Real.log (rr q u θ) := by simp [zet]
  have h2 : (zet q u θ).im = θ := by simp [zet]
  refine ⟨⟨?_, ?_, ?_⟩, h2⟩
  · rw [mem_ofPred_eq, h1]
    have h3 := Real.log_neg (by positivity) hr3
    rw [Real.log_mul hu0.ne' (by positivity), Real.log_pow] at h3
    push_cast at h3
    linarith
  · rw [mem_ofPred_eq, h2]; exact hθ.2
  · rw [mem_ofPred_eq, h2]; linarith [hθ.1, Real.pi_pos]

lemma zet_tendsto_zero (hq : 2 < q) (hu : u ≤ uc q) :
    Tendsto (zet q u) (𝓝[>] 0) (𝓝 ((Real.log (xm q u) : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun θ => ((Real.log (rr q u θ) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.log (xm q u) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      ((rr_tendsto_zero hq hu).log (xm_pos hq hu).ne')
  have h2 : Tendsto (fun θ : ℝ => (θ : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun θ : ℝ => (θ : ℂ) * I) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * I)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [ofReal_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3

lemma zet_tendsto_pi (hq : 2 < q) (hu1 : u < 1) :
    Tendsto (zet q u) (𝓝[<] π) (𝓝 ((π : ℂ) * I)) := by
  have h1 : Tendsto (fun θ => ((Real.log (rr q u θ) : ℝ) : ℂ)) (𝓝[<] π)
      (𝓝 ((Real.log 1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((rr_tendsto_pi hq hu1).log one_ne_zero)
  have h2 : Tendsto (fun θ : ℝ => (θ : ℂ) * I) (𝓝[<] π) (𝓝 ((π : ℂ) * I)) :=
    (Continuous.tendsto (by fun_prop) π).mono_left nhdsWithin_le_nhds
  have h3 := h1.add h2
  rw [Real.log_one, ofReal_zero, zero_add] at h3
  exact h3

/-! ## The integral representation (Lemma 3 of the paper for the density) and Lemma 4 -/

/-- `(κ/f)^n R f'/f` with `f = e^(gl w)`. -/
lemma Fw_eq (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) {w : ℂ} (h : Complex.exp w ∈ dom u) :
    Fw q u n w = Rc u (Complex.exp w) * gd q u (Complex.exp w) *
      (kappa q u * Complex.exp (-gl q u w)) ^ n := by
  have n1 := slitPlane_ne_zero h.2
  have n2 := one_add_u_ne hu0 hu1 h.1.le
  have n3 := den_ne hu0 hu1 h.1
  have e1 : (Complex.exp w ^ n)⁻¹ * phin q u n (Complex.exp w) =
      (kappa q u * Complex.exp (-gl q u w)) ^ n := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, phin,
      mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [gl]
    ring
  have e2 : Complex.exp w * Bc q u (Complex.exp w) =
      Rc u (Complex.exp w) * gd q u (Complex.exp w) := by
    generalize Complex.exp w = z at *
    have n4 : 1 + z * (u : ℂ) ≠ 0 := by rwa [mul_comm]
    simp only [Bc, Rc, gd, Qc]
    field_simp
    ring
  rw [← e1, ← e2, Fw, Kc]
  ring

lemma Fw_im_real (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) {s : ℝ}
    (h : Complex.exp (s : ℂ) ∈ dom u) : (Fw q u n s).im = 0 := by
  have h1 := Fw_conj (q := q) (n := n) hu0 hu1 h
  rw [Complex.conj_ofReal] at h1
  exact Complex.conj_eq_iff_im.1 h1.symm

lemma xm_le (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    u * Real.exp (Real.log (xm q u)) ^ 2 ≤ 1 := by
  rw [Real.exp_log (xm_pos hq hu)]
  refine le_of_tendsto (((rr_tendsto_zero hq hu).pow 2).const_mul u) ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  exact (rr_props hq hu0 hu hθ.1 hθ.2).2.2.1.le

/-- `τ(θ) = f(ξ(θ)) / κ`, Eq. (3.17). -/
noncomputable def tau (q u θ : ℝ) : ℝ := Real.exp (ell q u θ) / kappa q u

lemma kappa_pos (hu0 : 0 < u) : 0 < kappa q u := Real.rpow_pos_of_pos hu0 _

lemma tau_pos (hu0 : 0 < u) (θ : ℝ) : 0 < tau q u θ := div_pos (Real.exp_pos _) (kappa_pos hu0)

lemma tau_th0 (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) : tau q u (th0 q) = t0 q u := by
  rw [tau, ← t0_mul_kappa hq hu0 hu, mul_div_assoc, div_self (kappa_pos hu0).ne', mul_one]

lemma tau_strictMonoOn (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    StrictMonoOn (tau q u) (Ioo 0 π) := fun _ ha _ hb hab =>
  div_lt_div_of_pos_right (Real.exp_lt_exp.2 (ell_strictMonoOn hq hu0 hu ha hb hab))
    (kappa_pos hu0)

/-- On the arc the integrand is `R(ξ) τ^(-n) (ξ f'/f)`. -/
lemma Fw_arc (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) (n : ℕ) {θ : ℝ} (h0 : 0 < θ)
    (hπ : θ < π) : Fw q u n (zet q u θ) = Rc u (Complex.exp (zet q u θ)) *
      gd q u (Complex.exp (zet q u θ)) * (((tau q u θ)⁻¹ ^ n : ℝ) : ℂ) := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  rw [Fw_eq hu0 hu1 n (exp_zet_mem_dom hq hu0 hu h0 hπ), gl_zet hq hu0 hu h0 hπ]
  have : (tau q u θ)⁻¹ = kappa q u * Real.exp (-ell q u θ) := by
    rw [tau, inv_div, Real.exp_neg, div_eq_mul_inv]
  rw [this]
  push_cast
  rfl

lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).im) f'.im x := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

/-- `ξ(θ) = r(θ) e^{iθ}`, Eq. (3.6). -/
noncomputable def arc (q u θ : ℝ) : ℂ := rr q u θ * Complex.exp (θ * I)

lemma exp_zet_eq_arc (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ)
    (hπ : θ < π) : Complex.exp (zet q u θ) = arc q u θ := by
  rw [zet, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (rr_props hq hu0 hu h0 hπ).1, arc]

/-- A function with one change of sign and a primitive with limits at the end points is
integrable. -/
lemma integral_of_primitive {M w : ℝ → ℝ} {a c J : ℝ} (ha0 : 0 < a) (haπ : a < π)
    (hder : ∀ θ ∈ Ioo 0 π, HasDerivAt M (w θ) θ) (hpos : ∀ θ ∈ Ioo 0 a, 0 ≤ w θ)
    (hneg : ∀ θ ∈ Ioo a π, w θ ≤ 0) (hlim0 : Tendsto M (𝓝[>] 0) (𝓝 c))
    (hlimπ : Tendsto M (𝓝[<] π) (𝓝 (c + J))) :
    IntervalIntegrable w MeasureTheory.volume 0 π ∧ ∫ θ in (0 : ℝ)..π, w θ = J := by
  have hcM : ContinuousOn M (Ioo 0 π) := fun θ hθ => (hder θ hθ).continuousAt.continuousWithinAt
  have hcE := continuousOn_Icc_extendFrom_Ioo hcM hlim0 hlimπ
  have hdE : ∀ θ ∈ Ioo 0 π, HasDerivAt (extendFrom (Ioo 0 π) M) (w θ) θ := by
    intro θ hθ
    refine (hder θ hθ).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with x hx
    exact extendFrom_extends hcM x hx
  have i1 : IntervalIntegrable w MeasureTheory.volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le]
    exact intervalIntegral.integrableOn_deriv_of_nonneg
      (hcE.mono (Icc_subset_Icc_right haπ.le))
      (fun x hx => hdE x ⟨hx.1, hx.2.trans haπ⟩) hpos
  have i2 : IntervalIntegrable w MeasureTheory.volume a π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haπ.le]
    have := intervalIntegral.integrableOn_deriv_of_nonneg
      (hcE.mono (Icc_subset_Icc_left ha0.le)).neg
      (fun x hx => (hdE x ⟨ha0.trans hx.1, hx.2⟩).neg) (fun x hx => neg_nonneg.2 (hneg x hx))
    simpa using this.neg
  have hint := i1.trans i2
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos hder hint hlim0 hlimπ]
  ring

/-- **Lemma 3 of the paper for the density**, Eqs. (3.30) and (3.31): for every `n ≥ 0`
`n L_n = (1/π) ∫_0^π Im R(ξ(θ)) τ(θ)^(-n) τ'(θ)/τ(θ) dθ`; for `n = 0` the integral vanishes. -/
theorem integral_representation (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) (n : ℕ) :
    IntervalIntegrable (fun θ => (Rc u (arc q u θ)).im * (tau q u θ ^ n)⁻¹ *
        (deriv (tau q u) θ / tau q u θ)) MeasureTheory.volume 0 π ∧
      n * L q u n = 1 / π * ∫ θ in (0 : ℝ)..π, (Rc u (arc q u θ)).im * (tau q u θ ^ n)⁻¹ *
        (deriv (tau q u) θ / tau q u θ) := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  obtain ⟨hθ0, hθπ⟩ := th0_mem hq
  obtain ⟨P, hP, c, hlim0, hlimπ⟩ := arc_limits (G := Fw q u n) hu0 hu1
    (fun w hw => differentiableAt_Fw hu0 hu1 hw)
    (fun s hs => Fw_im_real hu0 hu1 n hs)
    (fun s hs => integral_re_Fw hu0 hu1 n hs)
    (s0 := Real.log (xm q u))
    (Fw_bound_real hu0 hu1 n (xm_le hq hu0 hu))
    (Fw_bound_pi hq hu0 hu1 n)
    (zet_mem_strip hq hu0 hu) (zet_tendsto_zero hq hu) (zet_tendsto_pi hq hu1)
  have hD : ∀ θ ∈ Ioo 0 π, ∃ d : ℝ, 0 < d ∧ deriv (tau q u) θ / tau q u θ = d ∧
      HasDerivAt (fun θ => (P (zet q u θ)).im)
        ((Rc u (arc q u θ)).im * (tau q u θ ^ n)⁻¹ * d) θ := by
    intro θ hθ
    obtain ⟨v, d, hv, hd0, hgd, hell⟩ := arc_deriv hq hu0 hu hθ.1 hθ.2
    have hτ := tau_pos (q := q) hu0 θ
    refine ⟨d, hd0, ?_, ?_⟩
    · have h1 : HasDerivAt (tau q u) (Real.exp (ell q u θ) * d / kappa q u) θ :=
        hell.exp.div_const _
      have h2 : Real.exp (ell q u θ) * d / kappa q u = tau q u θ * d := by rw [tau]; ring
      rw [h1.deriv, h2, mul_div_cancel_left₀ _ hτ.ne']
    · have hp := hP (zet q u θ) (zet_mem_strip hq hu0 hu θ hθ).1
      have h1 : HasDerivAt (fun θ => P (zet q u θ)) (Fw q u n (zet q u θ) * v) θ :=
        HasDerivAt.comp (h₂ := P) (h := zet q u) (h₂' := Fw q u n (zet q u θ)) (h' := v) θ hp hv
      refine (hasDerivAt_im h1).congr_deriv ?_
      have h3 : Fw q u n (zet q u θ) * v =
          (((tau q u θ ^ n)⁻¹ * d : ℝ) : ℂ) * Rc u (Complex.exp (zet q u θ)) := by
        rw [Fw_arc hq hu0 hu n hθ.1 hθ.2, inv_pow]
        push_cast
        rw [← hgd]
        ring
      rw [h3, Complex.im_ofReal_mul, exp_zet_eq_arc hq hu0 hu hθ.1 hθ.2]
      ring
  have h := integral_of_primitive (w := fun θ => (Rc u (arc q u θ)).im * (tau q u θ ^ n)⁻¹ *
      (deriv (tau q u) θ / tau q u θ)) hθ0 hθπ
    (fun θ hθ => by
      obtain ⟨d, -, hd, hder⟩ := hD θ hθ
      simp only [hd]
      exact hder)
    (fun θ hθ => by
      obtain ⟨d, hd0, hd, -⟩ := hD θ ⟨hθ.1, hθ.2.trans hθπ⟩
      have h1 := Rc_im_pos hq hu0 hu hθ.1 hθ.2
      have h2 := tau_pos (q := q) hu0 θ
      rw [exp_zet_eq_arc hq hu0 hu hθ.1 (hθ.2.trans hθπ)] at h1
      simp only [hd]
      positivity)
    (fun θ hθ => by
      obtain ⟨d, hd0, hd, -⟩ := hD θ ⟨hθ0.trans hθ.1, hθ.2⟩
      have h1 := Rc_im_neg hq hu0 hu hθ.1 hθ.2
      have h2 := tau_pos (q := q) hu0 θ
      rw [exp_zet_eq_arc hq hu0 hu (hθ0.trans hθ.1) hθ.2] at h1
      simp only [hd]
      have h3 : 0 < (tau q u θ ^ n)⁻¹ * d := by positivity
      nlinarith)
    hlim0 hlimπ
  refine ⟨h.1, ?_⟩
  rw [h.2]
  field_simp

/-- **Lemma 4 of the paper**: Eq. (3.23), the single change of sign at `θ_0 = π - π/q`, and
`τ(θ_0) = t_0`. -/
theorem lemma_4 (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    (∀ θ ∈ Ioo 0 π, (Rc u (arc q u θ)).im =
      u * (1 - u) * rr q u θ ^ 2 * Real.sin θ /
        (Real.sin (θ / (q - 1)) * ‖1 + 2 * u * arc q u θ + u * arc q u θ ^ 2‖ ^ 2) *
        Real.sin (q * θ / (q - 1))) ∧
    (∀ θ ∈ Ioo 0 (π - π / q), 0 < (Rc u (arc q u θ)).im) ∧
    (∀ θ ∈ Ioo (π - π / q) π, (Rc u (arc q u θ)).im < 0) ∧
    tau q u (π - π / q) = t0 q u := by
  obtain ⟨hθ0, hθπ⟩ := th0_mem hq
  refine ⟨fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_, tau_th0 hq hu0 hu⟩
  · have h1 := Rc_im_arc hq hu0 hu hθ.1 hθ.2
    have h2 : θ + θ / (q - 1) = q * θ / (q - 1) := by
      have : q - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [exp_zet_eq_arc hq hu0 hu hθ.1 hθ.2, h2, normSq_eq_norm_sq] at h1
    exact h1
  · have h1 := Rc_im_pos hq hu0 hu hθ.1 hθ.2
    rwa [exp_zet_eq_arc hq hu0 hu hθ.1 (hθ.2.trans hθπ)] at h1
  · have h1 := Rc_im_neg hq hu0 hu hθ.1 hθ.2
    rwa [exp_zet_eq_arc hq hu0 hu (hθ0.trans hθ.1) hθ.2] at h1

/-! ## Part (i) of the theorem -/

lemma t0_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) : 0 < t0 q u := by
  rw [← tau_th0 hq hu0 hu]; exact tau_pos hu0 _

/-- `τ'/τ > 0` on the arc, Lemma 2 (d). -/
lemma logderiv_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    0 < deriv (tau q u) θ / tau q u θ := by
  obtain ⟨v, d, -, hd0, -, hell⟩ := arc_deriv hq hu0 hu h0 hπ
  have h1 : HasDerivAt (tau q u) (Real.exp (ell q u θ) * d / kappa q u) θ := hell.exp.div_const _
  rw [h1.deriv]
  exact div_pos (div_pos (mul_pos (Real.exp_pos _) hd0) (kappa_pos hu0)) (tau_pos hu0 θ)

/-- **Eq. (3.32).** Eq. (3.31), multiplied by `t_0^(-n)`, is subtracted from Eq. (3.30):
`n L_n = (1/π) ∫_0^π Im R(ξ(θ)) (τ(θ)^(-n) - t_0^(-n)) τ'(θ)/τ(θ) dθ`. -/
theorem positive_representation (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) (n : ℕ) :
    IntervalIntegrable (fun θ => (Rc u (arc q u θ)).im * ((tau q u θ ^ n)⁻¹ - (t0 q u ^ n)⁻¹) *
        (deriv (tau q u) θ / tau q u θ)) MeasureTheory.volume 0 π ∧
      n * L q u n = 1 / π * ∫ θ in (0 : ℝ)..π, (Rc u (arc q u θ)).im *
        ((tau q u θ ^ n)⁻¹ - (t0 q u ^ n)⁻¹) * (deriv (tau q u) θ / tau q u θ) := by
  obtain ⟨i1, h1⟩ := integral_representation hq hu0 hu n
  obtain ⟨i0, h0⟩ := integral_representation hq hu0 hu 0
  -- Eq. (3.31)
  have h00 : ∫ θ in (0 : ℝ)..π, (Rc u (arc q u θ)).im * (tau q u θ ^ 0)⁻¹ *
      (deriv (tau q u) θ / tau q u θ) = 0 := by
    rw [Nat.cast_zero, zero_mul] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left (one_div_pos.2 Real.pi_pos).ne'
  have he : (fun θ => (Rc u (arc q u θ)).im * ((tau q u θ ^ n)⁻¹ - (t0 q u ^ n)⁻¹) *
      (deriv (tau q u) θ / tau q u θ)) = fun θ => (Rc u (arc q u θ)).im * (tau q u θ ^ n)⁻¹ *
        (deriv (tau q u) θ / tau q u θ) - (t0 q u ^ n)⁻¹ * ((Rc u (arc q u θ)).im *
          (tau q u θ ^ 0)⁻¹ * (deriv (tau q u) θ / tau q u θ)) := by
    funext θ; rw [pow_zero, inv_one]; ring
  rw [he]
  refine ⟨i1.sub (i0.const_mul _), ?_⟩
  rw [intervalIntegral.integral_sub i1 (i0.const_mul _), intervalIntegral.integral_const_mul, h00,
    mul_zero, sub_zero]
  exact h1

/-- The comparison with `t_0`: `τ < t_0` for `θ < θ_0` and `τ > t_0` for `θ > θ_0`, because `τ` increases and
`τ(θ_0) = t_0`. -/
lemma tau_lt_t0 (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ) (h : θ < th0 q) :
    tau q u θ < t0 q u := by
  have hm := th0_mem hq
  have h4 := tau_strictMonoOn hq hu0 hu ⟨h0, h.trans hm.2⟩ hm h
  rwa [tau_th0 hq hu0 hu] at h4

lemma t0_lt_tau (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h : th0 q < θ) (hπ : θ < π) :
    t0 q u < tau q u θ := by
  have hm := th0_mem hq
  have h4 := tau_strictMonoOn hq hu0 hu hm ⟨hm.1.trans h, hπ⟩ h
  rwa [tau_th0 hq hu0 hu] at h4

/-- **The integrand of Eq. (3.32) is positive**, except at `θ = θ_0`: `τ'/τ > 0`, and `τ^(-n) - t_0^(-n)` and `Im R`
are both positive for `θ < θ_0` and both negative for `θ > θ_0`. -/
lemma positive_integrand (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (h0 : 0 < θ) (hπ : θ < π) (hne : θ ≠ th0 q) :
    0 < (Rc u (arc q u θ)).im * ((tau q u θ ^ n)⁻¹ - (t0 q u ^ n)⁻¹) *
      (deriv (tau q u) θ / tau q u θ) := by
  have hτ := tau_pos (q := q) hu0 θ
  have hT := t0_pos hq hu0 hu
  have hn0 : n ≠ 0 := by omega
  refine mul_pos ?_ (logderiv_pos hq hu0 hu h0 hπ)
  rw [← exp_zet_eq_arc hq hu0 hu h0 hπ]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine mul_pos (Rc_im_pos hq hu0 hu h0 hlt) (sub_pos.2 ?_)
    exact inv_strictAnti₀ (pow_pos hτ n) (pow_lt_pow_left₀ (tau_lt_t0 hq hu0 hu h0 hlt) hτ.le hn0)
  · refine mul_pos_of_neg_of_neg (Rc_im_neg hq hu0 hu hgt hπ) (sub_neg.2 ?_)
    exact inv_strictAnti₀ (pow_pos hT n) (pow_lt_pow_left₀ (t0_lt_tau hq hu0 hu hgt hπ) hT.le hn0)

/-- An integral over `(0, π)` is positive if the integrand is positive except at one point. -/
lemma integral_pos_of_pos_except {w : ℝ → ℝ} {a : ℝ} (ha0 : 0 < a) (haπ : a < π)
    (hi : IntervalIntegrable w MeasureTheory.volume 0 π)
    (hw : ∀ θ, 0 < θ → θ < π → θ ≠ a → 0 < w θ) : 0 < ∫ θ in (0 : ℝ)..π, w θ := by
  have i1 : IntervalIntegrable w MeasureTheory.volume 0 a :=
    hi.mono_set (by rw [uIcc_of_le ha0.le, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_right haπ.le)
  have i2 : IntervalIntegrable w MeasureTheory.volume a π :=
    hi.mono_set (by rw [uIcc_of_le haπ.le, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_left ha0.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  exact add_pos
    (intervalIntegral.intervalIntegral_pos_of_pos_on i1 (fun θ hθ => hw θ hθ.1 (hθ.2.trans haπ) hθ.2.ne) ha0)
    (intervalIntegral.intervalIntegral_pos_of_pos_on i2 (fun θ hθ => hw θ (ha0.trans hθ.1) hθ.2 hθ.1.ne') haπ)

/-- **`L_n > 0` for every `n ≥ 1`**, because the integrand of Eq. (3.32) is positive. -/
theorem L_pos (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {n : ℕ} (hn : 1 ≤ n) : 0 < L q u n := by
  obtain ⟨hθ0, hθπ⟩ := th0_mem hq
  obtain ⟨hi, h1⟩ := positive_representation hq hu0 hu n
  have h2 := integral_pos_of_pos_except hθ0 hθπ hi fun θ h0 hπ hne =>
    positive_integrand hq hu0 hu hn h0 hπ hne
  have h3 : 0 < (n : ℝ) * L q u n := by
    rw [h1]; exact mul_pos (one_div_pos.2 Real.pi_pos) h2
  exact (mul_pos_iff_of_pos_left (by exact_mod_cast hn)).1 h3

/-- `G_n = t_0^n n L_n`. -/
noncomputable def Gn (q u : ℝ) (n : ℕ) : ℝ := t0 q u ^ n * (n * L q u n)

/-- **Eq. (3.33)**, the difference of Eq. (3.32) for `n + 1` and for `n`:
`G_{n+1} - G_n = (1/π) ∫_0^π Im R(ξ(θ)) (t_0/τ(θ))^n (t_0/τ(θ) - 1) τ'(θ)/τ(θ) dθ`. -/
theorem increase (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) (n : ℕ) :
    IntervalIntegrable (fun θ => (Rc u (arc q u θ)).im * ((t0 q u / tau q u θ) ^ n *
        (t0 q u / tau q u θ - 1)) * (deriv (tau q u) θ / tau q u θ)) MeasureTheory.volume 0 π ∧
      Gn q u (n + 1) - Gn q u n = 1 / π * ∫ θ in (0 : ℝ)..π, (Rc u (arc q u θ)).im *
        ((t0 q u / tau q u θ) ^ n * (t0 q u / tau q u θ - 1)) *
          (deriv (tau q u) θ / tau q u θ) := by
  obtain ⟨i1, h1⟩ := positive_representation hq hu0 hu (n + 1)
  obtain ⟨i0, h0⟩ := positive_representation hq hu0 hu n
  have hT := (t0_pos hq hu0 hu).ne'
  have he : (fun θ => (Rc u (arc q u θ)).im * ((t0 q u / tau q u θ) ^ n *
      (t0 q u / tau q u θ - 1)) * (deriv (tau q u) θ / tau q u θ)) = fun θ =>
        t0 q u ^ (n + 1) * ((Rc u (arc q u θ)).im * ((tau q u θ ^ (n + 1))⁻¹ -
          (t0 q u ^ (n + 1))⁻¹) * (deriv (tau q u) θ / tau q u θ)) -
        t0 q u ^ n * ((Rc u (arc q u θ)).im * ((tau q u θ ^ n)⁻¹ - (t0 q u ^ n)⁻¹) *
          (deriv (tau q u) θ / tau q u θ)) := by
    funext θ
    have hτ := (tau_pos (q := q) hu0 θ).ne'
    have e1 : t0 q u ^ (n + 1) * (t0 q u ^ (n + 1))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hT)
    have e2 : t0 q u ^ n * (t0 q u ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hT)
    have e3 : (t0 q u / tau q u θ) ^ n * (t0 q u / tau q u θ - 1) =
        t0 q u ^ (n + 1) * (tau q u θ ^ (n + 1))⁻¹ - t0 q u ^ n * (tau q u θ ^ n)⁻¹ := by
      rw [mul_sub, ← pow_succ, mul_one, div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv]
    rw [e3]
    linear_combination ((Rc u (arc q u θ)).im * (deriv (tau q u) θ / tau q u θ)) * (e1 - e2)
  rw [he]
  refine ⟨(i1.const_mul _).sub (i0.const_mul _), ?_⟩
  rw [intervalIntegral.integral_sub (i1.const_mul _) (i0.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, Gn, Gn, h1, h0]
  ring

/-- `G_n < G_{n+1}`: the integrand of Eq. (3.33) is positive, except at `θ = θ_0`, by the same comparison of signs. -/
theorem step (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) (n : ℕ) : Gn q u n < Gn q u (n + 1) := by
  obtain ⟨hθ0, hθπ⟩ := th0_mem hq
  obtain ⟨hi, h1⟩ := increase hq hu0 hu n
  have hT := t0_pos hq hu0 hu
  have h2 := integral_pos_of_pos_except hθ0 hθπ hi fun θ h0 hπ hne => by
    have hτ := tau_pos (q := q) hu0 θ
    have hc : 0 < (t0 q u / tau q u θ) ^ n := pow_pos (div_pos hT hτ) n
    refine mul_pos ?_ (logderiv_pos hq hu0 hu h0 hπ)
    rw [← exp_zet_eq_arc hq hu0 hu h0 hπ]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h5 : 0 < t0 q u / tau q u θ - 1 := by
        rw [sub_pos, one_lt_div hτ]; exact tau_lt_t0 hq hu0 hu h0 hlt
      exact mul_pos (Rc_im_pos hq hu0 hu h0 hlt) (mul_pos hc h5)
    · have h5 : t0 q u / tau q u θ - 1 < 0 := by
        rw [sub_neg, div_lt_one hτ]; exact t0_lt_tau hq hu0 hu hgt hπ
      exact mul_pos_of_neg_of_neg (Rc_im_neg hq hu0 hu hgt hπ) (mul_neg_of_pos_of_neg hc h5)
  have h3 : 0 < Gn q u (n + 1) - Gn q u n := by
    rw [h1]; exact mul_pos (one_div_pos.2 Real.pi_pos) h2
  linarith

/-- `L_1 = u^(q/2)`. -/
lemma L_one (hu0 : 0 < u) : L q u 1 = u ^ (q / 2) := by
  have h1 : S q u 1 = 1 := by simp [S, gen]
  have h2 : u ^ (q / 2) = u ^ ((q - 2) / 2) * u := by
    nth_rw 3 [← Real.rpow_one u]
    rw [← Real.rpow_add hu0]
    congr 1
    ring
  rw [L, h1, kappa, h2]
  simp

/-- `G_n ≥ G_1 = t_0 u^(q/2)`, with strict inequality for `n ≥ 2`. -/
lemma lower_aux (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) (n : ℕ) :
    t0 q u * u ^ (q / 2) ≤ Gn q u (n + 1) ∧
      (1 ≤ n → t0 q u * u ^ (q / 2) < Gn q u (n + 1)) := by
  induction n with
  | zero => simp [Gn, L_one hu0]
  | succ n ih =>
    have h1 := step hq hu0 hu (n + 1)
    exact ⟨(ih.1.trans_lt h1).le, fun _ => ih.1.trans_lt h1⟩

/-- **Theorem 1 (i).** For real `q > 2` and `0 < u ≤ u_c = ((q-2)/q)^2` every coefficient is
positive, by Eq. (3.32), and `n L_n ≥ u^(q/2) t_0^(-(n-1))`, Eq. (2.10), by Eq. (3.33). -/
theorem main_i (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ ((q - 2) / q) ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    0 < L q u n ∧ u ^ (q / 2) * t0 q u ^ (-((n : ℤ) - 1)) ≤ n * L q u n := by
  refine ⟨L_pos hq hu0 hu hn, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hT := t0_pos hq hu0 hu
  have h1 := (lower_aux hq hu0 hu m).1
  have e1 : (-(((m + 1 : ℕ) : ℤ) - 1)) = -(m : ℤ) := by push_cast; ring
  rw [e1, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hT m)]
  rw [Gn, pow_succ'] at h1
  refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hT
  ring

/-- The lower bound is strict for `n ≥ 2`. -/
theorem main_i_strict (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ ((q - 2) / q) ^ 2) {n : ℕ}
    (hn : 2 ≤ n) : u ^ (q / 2) * t0 q u ^ (-((n : ℤ) - 1)) < n * L q u n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hT := t0_pos hq hu0 hu
  have h1 := (lower_aux hq hu0 hu m).2 (by omega)
  have e1 : (-(((m + 1 : ℕ) : ℤ) - 1)) = -(m : ℤ) := by push_cast; ring
  rw [e1, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos hT m)]
  rw [Gn, pow_succ'] at h1
  refine lt_of_mul_lt_mul_left (h1.trans_eq ?_) hT.le
  ring

/-! ## Lagrange inversion: the coefficients of the density, Eqs. (2.4)-(2.8) -/

/-- `f(ξ) / (κ ξ)`. -/
noncomputable def ec (q u : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-((q - 1) * lam u z)) * ((kappa q u : ℂ))⁻¹

/-- `f(ξ) / κ`, so that Eq. (2.4) reads `hc ξ = t`. -/
noncomputable def hc (q u : ℝ) (z : ℂ) : ℂ := z * ec q u z

lemma ec_ne (hu0 : 0 < u) (z : ℂ) : ec q u z ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _)
    (inv_ne_zero (Complex.ofReal_ne_zero.2 (kappa_pos hu0).ne'))

lemma hasDerivAt_hc (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (hz : z ∈ dom u) :
    HasDerivAt (hc q u) (ec q u z * gd q u z) z := by
  have h1 := (((hasDerivAt_lam hz.2 (one_add_u_mem hu0 hu1 hz.1.le)).const_mul
    ((q : ℂ) - 1)).neg.cexp).mul_const ((kappa q u : ℂ))⁻¹
  have h2 : HasDerivAt (hc q u) (1 * ec q u z + z * (Complex.exp (-((q - 1) * lam u z)) *
      (-((q - 1) * ((1 - u) / ((1 + z) * (1 + u * z))))) * ((kappa q u : ℂ))⁻¹)) z :=
    (hasDerivAt_id z).mul h1
  refine h2.congr_deriv ?_
  simp only [ec, gd]
  ring

lemma differentiableAt_ec (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (hz : z ∈ dom u) :
    DifferentiableAt ℂ (ec q u) z :=
  ((((hasDerivAt_lam hz.2 (one_add_u_mem hu0 hu1 hz.1.le)).const_mul
    ((q : ℂ) - 1)).neg.cexp).mul_const ((kappa q u : ℂ))⁻¹).differentiableAt

lemma differentiableAt_gd (hu0 : 0 < u) (hu1 : u < 1) {z : ℂ} (hz : z ∈ dom u) :
    DifferentiableAt ℂ (gd q u) z := by
  have n1 := slitPlane_ne_zero hz.2
  have n2 := one_add_u_ne hu0 hu1 hz.1.le
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 - (u : ℂ)) * z) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (1 + z) * (1 + u * z)) z := by fun_prop
  exact (differentiableAt_const _).sub ((h1.div h2 (mul_ne_zero n1 n2)).const_mul _)

/-- The integrand of Eq. (3.20): `R (κ/f)^(n+1) f'/κ = ξ^(-n) K_n`. -/
lemma Kc_eq (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) {z : ℂ} (hz : z ∈ dom u) (hz0 : z ≠ 0) :
    (z ^ n)⁻¹ * Kc q u n z =
      Rc u z * ((hc q u z ^ (n + 1))⁻¹ * (ec q u z * gd q u z)) := by
  have n1 := slitPlane_ne_zero hz.2
  have n2 := one_add_u_ne hu0 hu1 hz.1.le
  have n3 := den_ne hu0 hu1 hz.1
  have n4 := ec_ne (q := q) hu0 z
  have e1 : phin q u n z = (ec q u z ^ n)⁻¹ := by
    rw [ec, phin, mul_pow, mul_inv, inv_pow, inv_inv, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      mul_comm]
    congr 2
    ring
  have e2 : z * Bc q u z = Rc u z * gd q u z := by
    have n5 : 1 + z * (u : ℂ) ≠ 0 := by rwa [mul_comm]
    simp only [Bc, Rc, gd, Qc]
    field_simp
    ring
  have e3 : Bc q u z = Rc u z * gd q u z * z⁻¹ := by
    rw [← e2]; field_simp
  rw [Kc, e1, e3, hc]
  field_simp
  ring

/-- `∮ f'/f^(m+1) = 0` for `m ≥ 1` and `= 2 π i` for `m = 0`. -/
lemma circle_hc (hu0 : 0 < u) (hu1 : u < 1) (m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∮ z in C(0, ε), (hc q u z ^ (m + 1))⁻¹ * (ec q u z * gd q u z)) =
      if m = 0 then 2 * π * I else 0 := by
  have hsub := closedBall_subset_dom (u := u) hu1 hε1
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) ε, z ∈ dom u ∧ z ≠ 0 := fun z hz =>
    ⟨hsub (Metric.sphere_subset_closedBall hz), by
      rintro rfl
      simp at hz
      exact hε0.ne hz⟩
  by_cases hm : m = 0
  · subst hm
    rw [ite_eq_left rfl]
    have h1 : (∮ z in C(0, ε), (hc q u z ^ (0 + 1))⁻¹ * (ec q u z * gd q u z)) =
        ∮ z in C(0, ε), (z - 0)⁻¹ • gd q u z := by
      refine circleIntegral.integral_congr hε0.le fun z hz => ?_
      have := (hsph z hz).2
      have := ec_ne (q := q) hu0 z
      simp only [hc, zero_add, pow_one, sub_zero, smul_eq_mul]
      field_simp
    rw [h1, DifferentiableOn.circleIntegral_sub_inv_smul (fun z hz =>
      (differentiableAt_gd hu0 hu1 (hsub hz)).differentiableWithinAt)
      (Metric.mem_ball_self hε0)]
    simp [gd]
  · rw [ite_eq_right hm]
    have hd : ∀ z ∈ Metric.sphere (0 : ℂ) ε, HasDerivWithinAt
        (fun z => (-(m : ℂ))⁻¹ * (hc q u z ^ m)⁻¹)
        ((hc q u z ^ (m + 1))⁻¹ * (ec q u z * gd q u z)) (Metric.sphere (0 : ℂ) ε) z := by
      intro z hz
      obtain ⟨h1, h2⟩ := hsph z hz
      have hne : hc q u z ≠ 0 := mul_ne_zero h2 (ec_ne hu0 z)
      have h3 := ((hasDerivAt_inv_pow (n := m) hne).comp z
        (hasDerivAt_hc (q := q) hu0 hu1 h1)).const_mul (-(m : ℂ))⁻¹
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      refine (h3.congr_deriv ?_).hasDerivWithinAt
      field_simp
      ring
    exact circleIntegral.integral_eq_zero_of_hasDerivWithinAt hε0.le hd

lemma sum_mul_inv_pow (n : ℕ) (c : ℕ → ℂ) {H : ℂ} (hH : H ≠ 0) (Y e : ℂ) :
    ((∑ i ∈ Finset.range (n + 1), c i * H ^ i) + H ^ (n + 1) * e) * ((H ^ (n + 1))⁻¹ * Y) =
      (∑ i ∈ Finset.range (n + 1), c i * ((H ^ (n - i + 1))⁻¹ * Y)) + e * Y := by
  have h1 : H ^ (n + 1) * e * ((H ^ (n + 1))⁻¹ * Y) = e * Y := by field_simp
  rw [add_mul, h1, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h4 : H ^ (n + 1) = H ^ i * H ^ (n - i + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [h4]
  field_simp

/-- The `n`-th coefficient of an expansion of `R` in powers of `f/κ` is `n L_n`. -/
lemma coeff_of_expansion (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) (c : ℕ → ℂ) {E : ℂ → ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hE : ∀ z ∈ Metric.closedBall (0 : ℂ) ε, DifferentiableAt ℂ E (hc q u z))
    (hexp : ∀ z ∈ Metric.closedBall (0 : ℂ) ε, Rc u z =
      (∑ i ∈ Finset.range (n + 1), c i * hc q u z ^ i) + hc q u z ^ (n + 1) * E (hc q u z)) :
    c n = ((n * L q u n : ℝ) : ℂ) := by
  have hsub := closedBall_subset_dom (u := u) hu1 hε1
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) ε, z ∈ dom u ∧ z ≠ 0 := fun z hz =>
    ⟨hsub (Metric.sphere_subset_closedBall hz), by
      rintro rfl
      simp at hz
      exact hε0.ne hz⟩
  have hint : EqOn (fun z => (z ^ n)⁻¹ * Kc q u n z) (fun z =>
      (∑ i ∈ Finset.range (n + 1), c i * ((hc q u z ^ (n - i + 1))⁻¹ * (ec q u z * gd q u z))) +
        E (hc q u z) * (ec q u z * gd q u z)) (Metric.sphere (0 : ℂ) ε) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hsph z hz
    have hne : hc q u z ≠ 0 := mul_ne_zero h2 (ec_ne hu0 z)
    have h3 := Kc_eq (q := q) hu0 hu1 n h1 h2
    rw [hexp z (Metric.sphere_subset_closedBall hz), sum_mul_inv_pow n c hne] at h3
    exact h3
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
  have hI := circle_Kc (q := q) hu0 hu1 n hε0 hε1
  rw [circleIntegral.integral_congr hε0.le hint] at hI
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
  rw [circleIntegral.integral_add i2 i3, hzero, add_zero, circleIntegral.integral_fun_sum i1] at hI
  have hsum : ∑ i ∈ Finset.range (n + 1),
      (∮ z in C(0, ε), c i * ((hc q u z ^ (n - i + 1))⁻¹ * (ec q u z * gd q u z))) =
      c n * (2 * π * I) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, circleIntegral.integral_const_mul,
      circle_hc hu0 hu1 _ hε0 hε1, Nat.sub_self, ite_eq_left rfl]
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [circleIntegral.integral_const_mul, circle_hc hu0 hu1 _ hε0 hε1,
      ite_eq_right (by omega), mul_zero]
  rw [hsum, mul_comm] at hI
  exact mul_left_cancel₀ two_pi_I_ne_zero hI

lemma zero_mem_dom (hu1 : u < 1) : (0 : ℂ) ∈ dom u :=
  ball_subset_dom hu1 (Metric.mem_ball_self one_pos)

lemma hc_zero : hc q u 0 = 0 := by simp [hc]

lemma analyticAt_Rc_comp (hu0 : 0 < u) (hu1 : u < 1) {X : ℂ → ℂ} (hX : AnalyticAt ℂ X 0)
    (hX0 : X 0 = 0) : AnalyticAt ℂ (fun t => Rc u (X t)) 0 := by
  have h1 : AnalyticAt ℂ (Rc u) (X 0) := by
    rw [hX0, analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_dom.mem_nhds (zero_mem_dom hu1)] with z hz
    exact (hasDerivAt_Rc (den_ne hu0 hu1 hz.1)).differentiableAt
  exact AnalyticAt.comp (g := Rc u) (f := X) h1 hX

/-- Lagrange inversion for the density, by Cauchy's formula (3.20): if `X` is the inverse of `f/κ`
near `0`, then the Taylor coefficients of `R(X(t))` are `n L_n`. -/
theorem lagrange (hu0 : 0 < u) (hu1 : u < 1) {X : ℂ → ℂ} (hX : AnalyticAt ℂ X 0) (hX0 : X 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℂ), X (hc q u z) = z) (n : ℕ) :
    iteratedDeriv n (fun t => Rc u (X t)) 0 / n.factorial = ((n * L q u n : ℝ) : ℂ) := by
  obtain ⟨E, hE, hT⟩ := (analyticAt_Rc_comp hu0 hu1 hX hX0).exists_eq_sum_add_pow_mul (n + 1)
  have hE' : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ E (hc q u z) := by
    have h1 : Tendsto (hc q u) (𝓝 0) (𝓝 0) := by
      have := (hasDerivAt_hc (q := q) hu0 hu1 (zero_mem_dom hu1)).continuousAt.tendsto
      rwa [hc_zero] at this
    exact h1.eventually (analyticAt_iff_eventually_differentiableAt.1 hE)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hinv.and hE')
  obtain ⟨ε, hε0, hε⟩ := exists_between (lt_min hδ one_pos)
  have hsubδ : Metric.closedBall (0 : ℂ) ε ⊆ Metric.ball 0 δ :=
    Metric.closedBall_subset_ball (hε.trans_le (min_le_left _ _))
  refine coeff_of_expansion hu0 hu1 n
    (fun i => iteratedDeriv i (fun t => Rc u (X t)) 0 / i.factorial) (E := E) hε0
    (hε.trans_le (min_le_right _ _)) (fun z hz => (hball z (hsubδ hz)).2) fun z hz => ?_
  have h3 := hT (hc q u z)
  rw [(hball z (hsubδ hz)).1] at h3
  rw [h3, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  ring

/-! ## The density as a function of `t`, Eq. (2.6) -/

/-- `f(ξ) = ξ ((1 + u ξ) / (1 + ξ))^σ`, Eq. (2.4). -/
noncomputable def f (q u x : ℝ) : ℝ := x * ((1 + u * x) / (1 + x)) ^ (q - 1)

/-- `R(ξ) = u ξ (1 + ξ) / (1 + 2 u ξ + u ξ^2)`, Eq. (2.5). -/
noncomputable def R (u x : ℝ) : ℝ := u * x * (1 + x) / (1 + 2 * u * x + u * x ^ 2)

lemma Rc_ofReal (x : ℝ) : Rc u x = (R u x : ℂ) := by
  simp only [Rc, R, den]
  push_cast
  rfl

lemma f_eq_exp {x : ℝ} (hx1 : -1 < x) (hx2 : 0 < 1 + u * x) :
    f q u x = x * Real.exp (-((q - 1) * (Real.log (1 + x) - Real.log (1 + u * x)))) := by
  have h1 : 0 < 1 + x := by linarith
  rw [f, Real.rpow_def_of_pos (div_pos hx2 h1), Real.log_div hx2.ne' h1.ne']
  congr 2
  ring

lemma hc_ofReal {x : ℝ} (hx1 : -1 < x) (hx2 : 0 < 1 + u * x) :
    hc q u x = ((f q u x / kappa q u : ℝ) : ℂ) := by
  have h1 : 0 < 1 + x := by linarith
  have e1 : Complex.log (1 + (x : ℂ)) = (Real.log (1 + x) : ℝ) := by
    rw [Complex.ofReal_log h1.le]; push_cast; rfl
  have e2 : Complex.log (1 + (u : ℂ) * x) = (Real.log (1 + u * x) : ℝ) := by
    rw [Complex.ofReal_log hx2.le]; push_cast; rfl
  rw [f_eq_exp hx1 hx2, hc, ec, lam, e1, e2, div_eq_mul_inv]
  push_cast
  ring

/-- The inverse of `f/κ` near `0`. -/
lemma exists_inverse (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ X : ℂ → ℂ, AnalyticAt ℂ X 0 ∧ X 0 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), X (hc q u z) = z := by
  have hf : AnalyticAt ℂ (hc q u) 0 := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_dom.mem_nhds (zero_mem_dom hu1)] with z hz
    exact (hasDerivAt_hc hu0 hu1 hz).differentiableAt
  have hf' : deriv (hc q u) 0 ≠ 0 := by
    rw [(hasDerivAt_hc hu0 hu1 (zero_mem_dom hu1)).deriv]
    refine mul_ne_zero (ec_ne hu0 0) ?_
    simp [gd]
  have h1 := hf.analyticAt_localInverse hf'
  have h2 := HasStrictDerivAt.eventually_left_inverse hf.hasStrictDerivAt hf'
  refine ⟨_, ?_, ?_, h2⟩
  · have := h1
    rw [hc_zero] at this
    exact this
  · have := h2.self_of_nhds
    rw [hc_zero] at this
    exact this

/-- **Eq. (2.6).** Let `ξ(t)` solve the equation `f(ξ) = κ t` of the Bethe lattice near `t = 0`
with `ξ(0) = 0`. Then the density is `ρ(t) = R(ξ(t)) = ∑ n L_n t^n` near `t = 0`. -/
theorem density_series (hu0 : 0 < u) (hu1 : u < 1) {ξ : ℝ → ℝ} (hξ0 : ξ 0 = 0)
    (hcont : ContinuousAt ξ 0) (hsol : ∀ᶠ t in 𝓝 (0 : ℝ), f q u (ξ t) = kappa q u * t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasSum (fun n : ℕ => n * L q u n * t ^ n) (R u (ξ t)) := by
  obtain ⟨X, hX, hX0, hinv⟩ := exists_inverse (q := q) hu0 hu1
  have hps := (analyticAt_Rc_comp hu0 hu1 hX hX0).hasFPowerSeriesAt
  rw [hasFPowerSeriesAt_iff] at hps
  have hps' : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => z ^ n * ((n * L q u n : ℝ) : ℂ))
      (Rc u (X z)) := by
    filter_upwards [hps] with z hz
    simpa only [FormalMultilinearSeries.coeff_ofScalars, lagrange hu0 hu1 hX hX0 hinv,
      smul_eq_mul, zero_add] using hz
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) := by
    have := Complex.continuous_ofReal.tendsto 0
    rwa [ofReal_zero] at this
  have hξ : Tendsto ξ (𝓝 0) (𝓝 0) := by
    have := hcont.tendsto
    rwa [hξ0] at this
  have hξc : Tendsto (fun t : ℝ => ((ξ t : ℝ) : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) := ht.comp hξ
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℝ), -1 < x ∧ 0 < 1 + u * x := by
    refine (lt_mem_nhds (by norm_num)).and ?_
    have : Tendsto (fun x : ℝ => 1 + u * x) (𝓝 0) (𝓝 (1 + u * 0)) :=
      Continuous.tendsto (by fun_prop) 0
    exact this.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [ht.eventually hps', hξc.eventually hinv, hξ.eventually hsmall, hsol]
    with t h1 h2 h3 h4
  rw [hc_ofReal h3.1 h3.2, h4, mul_div_cancel_left₀ _ (kappa_pos hu0).ne'] at h2
  rw [h2, Rc_ofReal] at h1
  have h5 : HasSum (fun n : ℕ => ((n * L q u n * t ^ n : ℝ) : ℂ)) (R u (ξ t) : ℂ) := by
    have h6 : (fun n : ℕ => ((n * L q u n * t ^ n : ℝ) : ℂ)) =
        fun n : ℕ => (t : ℂ) ^ n * ((n * L q u n : ℝ) : ℂ) := by
      ext n; push_cast; ring
    rw [h6]
    exact h1
  exact Complex.hasSum_ofReal.1 h5

/-! ## Pringsheim's theorem and functions with eventually non-negative Taylor coefficients -/

/-- A function whose derivative is at least `c > 0` far out tends to infinity. -/
lemma grow_one {φ : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → DifferentiableAt ℝ φ t) {T c : ℝ} (hT : 0 ≤ T)
    (hc : 0 < c) (h : ∀ t, T ≤ t → c ≤ deriv φ t) (B : ℝ) :
    ∃ T', 0 ≤ T' ∧ ∀ t, T' ≤ t → B ≤ φ t := by
  refine ⟨T + |B - φ T| / c, by positivity, fun t ht => ?_⟩
  have h0 : 0 ≤ |B - φ T| / c := by positivity
  have hTt : T ≤ t := by linarith
  have h1 := (convex_Ici T).mul_sub_le_image_sub_of_le_deriv (f := φ) (C := c)
    (fun x hx => (hd x (hT.trans hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (hT.trans (interior_subset hx))).differentiableWithinAt)
    (fun x hx => h x (interior_subset hx)) T (mem_Ici.2 le_rfl) t hTt hTt
  have h2 : |B - φ T| ≤ c * (t - T) := by
    have : |B - φ T| / c ≤ t - T := by linarith
    rw [div_le_iff₀ hc] at this
    linarith
  linarith [le_abs_self (B - φ T)]

lemma hasFPowerSeriesOnBall_of_series {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : Summable fun n => ‖a n‖ * r ^ n) {f : ℂ → ℂ}
    (hf : ∀ z, ‖z‖ < r → HasSum (fun n => a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal r) := by
  refine ⟨?_, ENNReal.ofReal_pos.2 hr, fun {y} hy => ?_⟩
  · rw [ENNReal.ofReal]
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    refine ha.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hr.le]
  · have hy' : ‖y‖ < r := by
      rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
      exact hy
    rw [zero_add]
    refine (hf y hy').congr_fun fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- The derivatives at `0` of a function given by a power series. -/
lemma iteratedDeriv_of_series {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : Summable fun n => ‖a n‖ * r ^ n) {f : ℂ → ℂ}
    (hf : ∀ z, ‖z‖ < r → HasSum (fun n => a n * z ^ n) (f z)) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℂ) * a n := by
  have h := (hasFPowerSeriesOnBall_of_series hr ha hf).factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq] at h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [← h]; simp

/-- `p`, given on the set `U`, has **no analytic continuation to a neighbourhood of `y₀`**: no
function that is analytic at `y₀` coincides with `p` near points of `U` arbitrarily close to
`y₀`. -/
def SingularPoint (p : ℂ → ℂ) (U : Set ℂ) (y₀ : ℂ) : Prop :=
  ¬ ∃ q : ℂ → ℂ, AnalyticAt ℂ q y₀ ∧ ∃ᶠ y in 𝓝[U] y₀, p =ᶠ[𝓝 y] q

open scoped ComplexOrder in
/-- A power series with nonnegative coefficients has nonnegative derivatives on `[0, R)`. -/
lemma iteratedDeriv_nonneg_of_series {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R : ℝ}
    (hconv : ∀ r, 0 ≤ r → r < R → Summable fun n => a n * r ^ n) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => (a n : ℂ) * z ^ n) (f z)) {x : ℝ} (hx : 0 ≤ x)
    (hxR : x < R) (k : ℕ) : 0 ≤ iteratedDeriv k f (x : ℂ) := by
  obtain ⟨r, hxr, hrR⟩ := exists_between hxR
  have hr : 0 < r := hx.trans_lt hxr
  have ha' : Summable fun n => ‖(a n : ℂ)‖ * r ^ n :=
    (hconv r hr.le hrR).congr fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha n)]
  have hf' : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n => (a n : ℂ) * z ^ n) (f z) :=
    fun z hz => hf z (hz.trans hrR)
  have hfa : AnalyticOnNhd ℂ f (Metric.ball 0 r) := by
    have h := (hasFPowerSeriesOnBall_of_series hr ha' hf').analyticOnNhd
    rwa [Metric.eball_ofReal] at h
  have hd : DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball 0 r) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hfa.iterated_deriv k).differentiableOn
  refine hd.nonneg_of_iteratedDeriv_nonneg (c := 0) (fun n => ?_) ?_ ?_
  · have h1 : iteratedDeriv n (iteratedDeriv k f) 0 = iteratedDeriv (n + k) f 0 := by
      simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
    rw [h1, iteratedDeriv_of_series hr ha' hf']
    have h2 : ((n + k).factorial : ℂ) * (a (n + k) : ℂ) =
        (((n + k).factorial * a (n + k) : ℝ) : ℂ) := by push_cast; ring
    rw [h2]
    exact_mod_cast mul_nonneg (Nat.cast_nonneg _) (ha _)
  · exact_mod_cast hx
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    exact hxr

/-- The sum of a power series is analytic in its disc of convergence. -/
lemma analyticOnNhd_of_series {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R : ℝ}
    (hconv : ∀ r, 0 ≤ r → r < R → Summable fun n => a n * r ^ n) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => (a n : ℂ) * z ^ n) (f z)) :
    AnalyticOnNhd ℂ f (Metric.ball 0 R) := by
  intro z hz
  obtain ⟨r, hzr, hrR⟩ := exists_between (mem_ball_zero_iff.1 hz)
  have hr : 0 < r := (norm_nonneg z).trans_lt hzr
  have h := (hasFPowerSeriesOnBall_of_series hr
    ((hconv r hr.le hrR).congr fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha n)])
    fun z hz => hf z (hz.trans hrR)).analyticOnNhd
  rw [Metric.eball_ofReal] at h
  exact h z (mem_ball_zero_iff.2 hzr)

open scoped ComplexOrder in
/-- **Pringsheim's theorem.** A power series with nonnegative coefficients and radius of convergence
`R` has no analytic continuation to a neighbourhood of the point `R`. -/
theorem pringsheim {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R : ℝ} (hR : 0 < R)
    (hconv : ∀ r, 0 ≤ r → r < R → Summable fun n => a n * r ^ n)
    (hdiv : ∀ r, R < r → ¬ Summable fun n => a n * r ^ n) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => (a n : ℂ) * z ^ n) (f z)) :
    SingularPoint f (Metric.ball 0 R) (R : ℂ) := by
  rintro ⟨q, hq, hfreq⟩
  -- a disc around `R` in which `q` is analytic
  obtain ⟨ε, hε, hqε⟩ : ∃ ε > 0, AnalyticOnNhd ℂ q (Metric.ball (R : ℂ) ε) := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 hq.eventually_analyticAt
    exact ⟨ε, hε, fun z hz => h z hz⟩
  have hfan : AnalyticOnNhd ℂ f (Metric.ball 0 R) := analyticOnNhd_of_series ha hconv hf
  -- `q = f` in the intersection of the two discs
  have hW : IsPreconnected (Metric.ball (0 : ℂ) R ∩ Metric.ball (R : ℂ) ε) :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  obtain ⟨y₀, hy₀, hy₀U, hy₀ε⟩ : ∃ y₀, f =ᶠ[𝓝 y₀] q ∧ y₀ ∈ Metric.ball (0 : ℂ) R ∧
      y₀ ∈ Metric.ball (R : ℂ) ε := by
    have h1 : ∀ᶠ y in 𝓝[Metric.ball (0 : ℂ) R] (R : ℂ), y ∈ Metric.ball (0 : ℂ) R ∧
        y ∈ Metric.ball (R : ℂ) ε :=
      (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε))
    obtain ⟨y, h2, h3⟩ := (hfreq.and_eventually h1).exists
    exact ⟨y, h2, h3⟩
  have heq : EqOn f q (Metric.ball (0 : ℂ) R ∩ Metric.ball (R : ℂ) ε) :=
    (hfan.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (hqε.mono inter_subset_right) hW ⟨hy₀U, hy₀ε⟩ hy₀
  -- expand around `x₀ = R - δ` and evaluate at `x₁ > R`
  set δ : ℝ := min (ε / 4) (R / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ ε / 4 := min_le_left _ _
  have hδ2 : δ ≤ R / 2 := min_le_right _ _
  set x₀ : ℝ := R - δ with hx₀
  have hx₀0 : 0 ≤ x₀ := by rw [hx₀]; linarith
  have hx₀R : x₀ < R := by rw [hx₀]; linarith
  set x₁ : ℝ := x₀ + 3 * ε / 8 with hx₁
  have hx₁R : R < x₁ := by rw [hx₁, hx₀]; linarith
  have hx₀W : (x₀ : ℂ) ∈ Metric.ball (0 : ℂ) R ∩ Metric.ball (R : ℂ) ε := by
    constructor
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx₀0]; exact hx₀R
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, hx₀, abs_lt]
      constructor <;> linarith
  have hsub : Metric.ball (x₀ : ℂ) (ε / 2) ⊆ Metric.ball (R : ℂ) ε := by
    refine Metric.ball_subset_ball' ?_
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hx₀]
    have : |R - δ - R| = δ := by rw [show R - δ - R = -δ by ring, abs_neg, abs_of_pos hδ0]
    rw [this]; linarith
  have hx₁mem : (x₁ : ℂ) ∈ Metric.ball (x₀ : ℂ) (ε / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, hx₁, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  refine hdiv x₁ hx₁R ?_
  refine summable_of_sum_range_le (c := (q x₁).re)
    (fun n => mul_nonneg (ha n) (pow_nonneg (hR.le.trans hx₁R.le) n)) fun N => ?_
  -- the function minus a partial sum still has nonnegative derivatives at `x₀`
  set S : ℂ → ℂ := fun z => ∑ n ∈ Finset.range N, (a n : ℂ) * z ^ n with hS
  have hSd : Differentiable ℂ S := by
    rw [hS]; fun_prop
  set a' : ℕ → ℝ := fun n => if n < N then 0 else a n with ha'def
  have ha' : ∀ n, 0 ≤ a' n := fun n => by
    rw [ha'def]; beta_reduce; split_ifs
    · exact le_rfl
    · exact ha n
  have hconv' : ∀ r, 0 ≤ r → r < R → Summable fun n => a' n * r ^ n := fun r hr hrR => by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (ha' n) (pow_nonneg hr n)) (fun n => ?_)
      (hconv r hr hrR)
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr n)
    rw [ha'def]; beta_reduce; split_ifs
    · exact ha n
    · exact le_rfl
  have hf' : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => (a' n : ℂ) * z ^ n) (f z - S z) := by
    intro z hz
    have h1 : HasSum (fun n => if n ∈ Finset.range N then (a n : ℂ) * z ^ n else 0) (S z) := by
      have h2 : HasSum (fun n => if n ∈ Finset.range N then (a n : ℂ) * z ^ n else 0)
          (∑ n ∈ Finset.range N, if n ∈ Finset.range N then (a n : ℂ) * z ^ n else 0) :=
        hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
      have h3 : ∑ n ∈ Finset.range N, (if n ∈ Finset.range N then (a n : ℂ) * z ^ n else 0) =
          S z := Finset.sum_congr rfl fun n hn => ite_eq_left hn
      rwa [h3] at h2
    refine ((hf z hz).sub h1).congr_fun fun n => ?_
    rw [ha'def]
    by_cases hn : n < N <;> simp [hn]
  have hder : ∀ k, 0 ≤ iteratedDeriv k (fun z => q z - S z) (x₀ : ℂ) := by
    intro k
    have h1 : (fun z => q z - S z) =ᶠ[𝓝 (x₀ : ℂ)] fun z => f z - S z := by
      filter_upwards [(Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds hx₀W] with z hz
      rw [heq hz]
    rw [h1.iteratedDeriv_eq k]
    exact iteratedDeriv_nonneg_of_series ha' hconv' hf' hx₀0 hx₀R k
  have hpos : (0 : ℂ) ≤ q x₁ - S x₁ := by
    refine DifferentiableOn.nonneg_of_iteratedDeriv_nonneg (f := fun z => q z - S z)
      (c := (x₀ : ℂ)) (r := ε / 2) ?_ hder ?_ hx₁mem
    · exact ((hqε.mono hsub).differentiableOn).sub hSd.differentiableOn
    · have : x₀ ≤ x₁ := by rw [hx₁]; linarith
      exact_mod_cast this
  have h1 : S x₁ = ((∑ n ∈ Finset.range N, a n * x₁ ^ n : ℝ) : ℂ) := by
    rw [hS]; push_cast; rfl
  have h2 := (Complex.le_def.1 hpos).1
  rw [h1, Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at h2
  linarith

/-- A real-analytic function has an analytic extension to a complex neighbourhood of the point. -/
lemma exists_complex_extension {g : ℝ → ℝ} {x : ℝ} (hg : AnalyticAt ℝ g x) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q (x : ℂ) ∧ ∀ᶠ t : ℝ in 𝓝 x, q (t : ℂ) = (g t : ℂ) := by
  obtain ⟨p, r, hp⟩ := hg
  obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  have hs : Summable fun n => ‖((p.coeff n : ℝ) : ℂ)‖ * (ρ : ℝ) ^ n := by
    refine (p.summable_norm_mul_pow (hρr.trans_le hp.r_le)).congr fun n => ?_
    rw [Complex.norm_real, FormalMultilinearSeries.norm_apply_eq_norm_coef]
  set F : ℂ → ℂ := fun z => ∑' n, ((p.coeff n : ℝ) : ℂ) * z ^ n with hF
  have hFs : ∀ z : ℂ, ‖z‖ < ρ → HasSum (fun n => ((p.coeff n : ℝ) : ℂ) * z ^ n) (F z) := by
    intro z hz
    refine (Summable.of_norm_bounded hs fun n => ?_).hasSum
    rw [norm_mul, norm_pow]
    gcongr
  have h1 : AnalyticAt ℂ F 0 := (hasFPowerSeriesOnBall_of_series hρ hs hFs).analyticAt
  refine ⟨fun z => F (z - x), ?_, ?_⟩
  · refine AnalyticAt.comp (g := F) (f := fun z : ℂ => z - x) (x := (x : ℂ)) ?_ (by fun_prop)
    simpa using h1
  · filter_upwards [Metric.ball_mem_nhds x hρ] with t ht
    have ht' : |t - x| < ρ := by simpa [Real.dist_eq] using ht
    have h2 : HasSum (fun n => p.coeff n * (t - x) ^ n) (g t) := by
      have hmem : t - x ∈ Metric.eball (0 : ℝ) r := by
        rw [mem_eball_zero_iff]
        refine lt_trans ?_ hρr
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hρ).2 ht'
      have h3 := hp.hasSum hmem
      rw [add_sub_cancel] at h3
      refine h3.congr_fun fun n => ?_
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
    have h4 : HasSum (fun n => ((p.coeff n : ℝ) : ℂ) * ((t : ℂ) - x) ^ n) (g t : ℂ) := by
      have h5 := Complex.hasSum_ofReal.2 h2
      refine h5.congr_fun fun n => ?_
      push_cast; rfl
    refine (hFs ((t : ℂ) - x) ?_).unique h4
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact ht'

/-- **The radius of convergence is infinite.** Let `g` be real-analytic on the half-line `[0, ∞)`, with non-negative
Taylor coefficients `b_n` at `0`. If the radius of convergence `R` were finite, `R` would be a singular point by Pringsheim's
theorem, in contradiction to the analyticity on the half-line. So the series converges to `g` on the whole half-line. -/
theorem hasSum_of_nonneg {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ t → AnalyticAt ℝ g t)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), HasSum (fun n => b n * t ^ n) (g t)) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n => b n * t ^ n) (g t) := by
  have hdown : ∀ {r s : ℝ}, 0 ≤ s → s ≤ r → (Summable fun n => b n * r ^ n) →
      Summable fun n => b n * s ^ n := fun {r s} h0 h1 h2 =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hb n) (pow_nonneg h0 n))
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 n) (hb n)) h2
  set f : ℂ → ℂ := fun z => ∑' n, (b n : ℂ) * z ^ n with hf
  have hfs : ∀ {R : ℝ}, (∀ r, 0 ≤ r → r < R → Summable fun n => b n * r ^ n) → ∀ z : ℂ, ‖z‖ < R →
      HasSum (fun n => (b n : ℂ) * z ^ n) (f z) := by
    intro R hconv z hz
    refine (Summable.of_norm_bounded (hconv ‖z‖ (norm_nonneg z) hz) fun n => ?_).hasSum
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb n)]
  -- the sum of the series is `g` on `[0, R)`
  have key : ∀ {R : ℝ}, 0 < R → (∀ r, 0 ≤ r → r < R → Summable fun n => b n * r ^ n) →
      ∀ s : ℝ, 0 ≤ s → s < R → f s = (g s : ℂ) := by
    intro R hR hconv s hs0 hsR
    have han := analyticOnNhd_of_series hb hconv (hfs hconv)
    have hre : ∀ s : ℝ, 0 ≤ s → s < R → f s = ((∑' n, b n * s ^ n : ℝ) : ℂ) := fun s _ _ => by
      rw [hf, Complex.ofReal_tsum]
      exact tsum_congr fun n => by push_cast; rfl
    have h1 : AnalyticOnNhd ℝ (fun s : ℝ => (f s).re) (Ico 0 R) := fun s hs =>
      (han s (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2)).re_ofReal
    have h2 : EqOn (fun s : ℝ => (f s).re) g (Ico 0 R) := by
      refine h1.eqOn_of_preconnected_of_eventuallyEq (fun s hs => hg s hs.1) isPreconnected_Ico (left_mem_Ico.2 hR) ?_
      filter_upwards [hs] with s hs
      have h3 : f s = ((g s : ℝ) : ℂ) := by
        rw [hf, ← hs.tsum_eq, Complex.ofReal_tsum]
        exact tsum_congr fun n => by push_cast; rfl
      rw [h3, Complex.ofReal_re]
    rw [hre s hs0 hsR]
    have h3 := h2 ⟨hs0, hsR⟩
    dsimp only at h3
    rw [hre s hs0 hsR, Complex.ofReal_re] at h3
    rw [h3]
  -- the radius of convergence
  have hall : ∀ r, 0 ≤ r → Summable fun n => b n * r ^ n := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r₁, hr₁, hr₁s⟩ := hcon
    set I : Set ℝ := {r | 0 ≤ r ∧ Summable fun n => b n * r ^ n} with hI
    have hbdd : BddAbove I := ⟨r₁, fun r hr => by
      by_contra h
      exact hr₁s (hdown hr₁ (not_le.1 h).le hr.2)⟩
    obtain ⟨r₀, hr₀, hr₀s⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ Summable fun n => b n * r₀ ^ n := by
      have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasSum (fun n => b n * r ^ n) (g r) := nhdsWithin_le_nhds hs
      obtain ⟨r, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
      exact ⟨r, h3, h2.summable⟩
    set R := sSup I with hR
    have hR0 : 0 < R := hr₀.trans_le (le_csSup hbdd ⟨hr₀.le, hr₀s⟩)
    have hconv : ∀ r, 0 ≤ r → r < R → Summable fun n => b n * r ^ n := by
      intro r h0 h1
      obtain ⟨r', h2, h3⟩ := exists_lt_of_lt_csSup (s := I) ⟨r₀, hr₀.le, hr₀s⟩ h1
      exact hdown h0 h3.le h2.2
    have hdiv : ∀ r, R < r → ¬ Summable fun n => b n * r ^ n := fun r h1 h2 =>
      absurd (le_csSup hbdd ⟨hR0.le.trans h1.le, h2⟩) (not_le.2 h1)
    -- the continuation of `g` beyond `R`
    obtain ⟨q, hq, hqg⟩ := exists_complex_extension (hg R hR0.le)
    refine pringsheim hb hR0 hconv hdiv (hfs hconv) ⟨q, hq, ?_⟩
    have han := analyticOnNhd_of_series hb hconv (hfs hconv)
    have hcoe : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[<] R) (𝓝[Metric.ball 0 R] (R : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto R).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hR0] with s hs
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
    refine hcoe.frequently (Eventually.frequently ?_)
    have h1 : ∀ᶠ s : ℝ in 𝓝 R, AnalyticAt ℂ q (s : ℂ) := (Complex.continuous_ofReal.tendsto R).eventually hq.eventually_analyticAt
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds hqg.eventually_nhds, Ioo_mem_nhdsLT hR0] with s hs1 hs2 hs3
    refine ((han s (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs3.1]; exact hs3.2)).frequently_eq_iff_eventually_eq hs1).1 ?_
    have h2 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] s) (𝓝[≠] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
    refine h2.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds hs2, nhdsWithin_le_nhds (Ioo_mem_nhds hs3.1 hs3.2)] with x hx1 hx2
    rw [hx1, key hR0 hconv x hx2.1.le hx2.2]
  have h1 := (hall t ht).hasSum
  have h2 := key (R := t + 1) (by linarith) (fun r h0 _ => hall r h0) t ht (by linarith)
  have h3 : (∑' n, b n * t ^ n : ℝ) = g t := by
    have h4 : f t = ((∑' n, b n * t ^ n : ℝ) : ℂ) := by
      rw [hf, Complex.ofReal_tsum]; exact tsum_congr fun n => by push_cast; rfl
    rw [h4] at h2; exact_mod_cast h2
  rwa [h3] at h1

/-- **Eq. (3.35).** If the coefficients are non-negative for `n ≥ N`, then
`a_n t^n ≤ φ(t) - ∑_{k < N} a_k t^k ≤ B + ∑_{k < N} |a_k| t^k` for `n ≥ N` and `t ≥ 0`. -/
lemma term_le {a : ℕ → ℝ} {φ : ℝ → ℝ} {B : ℝ} {N : ℕ} (ha : ∀ n, N ≤ n → 0 ≤ a n)
    (hφ : ∀ t, 0 ≤ t → HasSum (fun n => a n * t ^ n) (φ t)) (hB : ∀ t, 0 ≤ t → |φ t| ≤ B) {n : ℕ}
    (hn : N ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    a n * t ^ n ≤ φ t - ∑ k ∈ Finset.range N, a k * t ^ k ∧
      φ t - ∑ k ∈ Finset.range N, a k * t ^ k ≤ B + ∑ k ∈ Finset.range N, |a k| * t ^ k := by
  constructor
  · have hnot : n ∉ Finset.range N := by simpa using hn
    have h1 : ∑ k ∈ insert n (Finset.range N), a k * t ^ k ≤ φ t := by
      refine sum_le_hasSum _ (fun k hk => ?_) (hφ t ht)
      have hk' : N ≤ k := by
        by_contra h
        exact hk (Finset.mem_insert_of_mem (Finset.mem_range.2 (not_le.1 h)))
      exact mul_nonneg (ha k hk') (pow_nonneg ht k)
    rw [Finset.sum_insert hnot] at h1
    linarith
  · have h2 : -∑ k ∈ Finset.range N, a k * t ^ k ≤ ∑ k ∈ Finset.range N, |a k| * t ^ k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le_abs _) (pow_nonneg ht k)
    linarith [(abs_le.1 (hB t ht)).2]

/-- Division of Eq. (3.35) by `t^n` and `t → ∞`: the coefficients vanish from the order `N` on. -/
lemma coeff_eq_zero {a : ℕ → ℝ} {φ : ℝ → ℝ} {B : ℝ} {N : ℕ} (ha : ∀ n, N ≤ n → 0 ≤ a n)
    (hφ : ∀ t, 0 ≤ t → HasSum (fun n => a n * t ^ n) (φ t)) (hB : ∀ t, 0 ≤ t → |φ t| ≤ B) {n : ℕ}
    (hn : N ≤ n) (hn1 : 1 ≤ n) : a n = 0 := by
  refine le_antisymm ?_ (ha n hn)
  have h1 : ∀ t : ℝ, 0 < t → a n ≤ B / t ^ n + ∑ k ∈ Finset.range N, |a k| * (t ^ k / t ^ n) := by
    intro t ht
    have h2 := (term_le ha hφ hB hn ht.le).1.trans (term_le ha hφ hB hn ht.le).2
    rw [← le_div_iff₀ (pow_pos ht n), add_div, Finset.sum_div] at h2
    simpa only [mul_div_assoc] using h2
  have h3 : Tendsto (fun t : ℝ => B / t ^ n + ∑ k ∈ Finset.range N, |a k| * (t ^ k / t ^ n)) atTop
      (𝓝 (0 + ∑ k ∈ Finset.range N, |a k| * 0)) := by
    refine (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))).add
      (tendsto_finsetSum _ fun k hk => Tendsto.const_mul _ ?_)
    exact tendsto_pow_div_pow_atTop_zero ((Finset.mem_range.1 hk).trans_le hn)
  rw [Finset.sum_congr rfl fun k _ => mul_zero _, Finset.sum_const_zero, add_zero] at h3
  refine ge_of_tendsto h3 ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact h1 t ht

/-- A polynomial that is bounded on the half-line is constant. -/
lemma polynomial_const {P : Polynomial ℝ} {B : ℝ} (hB : ∀ t, 0 ≤ t → |P.eval t| ≤ B) (t : ℝ) :
    P.eval t = P.eval 0 := by
  by_cases hd : 0 < P.degree
  · have h1 := P.tendsto_norm_atTop hd (z := fun t : ℝ => t) (l := atTop) tendsto_norm_atTop_atTop
    obtain ⟨t, h2, h3⟩ := ((h1.eventually_gt_atTop B).and (eventually_ge_atTop 0)).exists
    exact absurd (hB t h3) (not_le.2 h2)
  · rw [Polynomial.eq_C_of_degree_le_zero (not_lt.1 hd), Polynomial.eval_C, Polynomial.eval_C]

/-- A bounded real-analytic function on `[0, ∞)` whose Taylor coefficients at `0` are non-negative
from some order `N` on is constant. The proof is the one of the paper: the function minus its Taylor polynomial has
non-negative coefficients, so that the series converges on the whole half-line (Pringsheim); by Eq. (3.35) the
coefficients of the orders `n ≥ N` vanish; and a bounded polynomial is constant. -/
theorem const_of_eventually_nonneg {φ : ℝ → ℝ} (hφ : ∀ t, 0 ≤ t → AnalyticAt ℝ φ t) {B : ℝ}
    (hB : ∀ t, 0 ≤ t → |φ t| ≤ B) {N : ℕ} (hN : ∀ n, N ≤ n → 0 ≤ iteratedDeriv n φ 0) :
    ∀ t, 0 ≤ t → φ t = φ 0 := by
  -- the coefficients
  set a : ℕ → ℝ := fun n => iteratedDeriv n φ 0 / n.factorial with ha
  have ha0 : ∀ n, N ≤ n → 0 ≤ a n := fun n hn => div_nonneg (hN n hn) (Nat.cast_nonneg _)
  have hser : ∀ᶠ t in 𝓝 (0 : ℝ), HasSum (fun n => a n * t ^ n) (φ t) := by
    have h1 := hasFPowerSeriesAt_iff.1 (hφ 0 le_rfl).hasFPowerSeriesAt
    filter_upwards [h1] with t ht
    simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add, mul_comm] using ht
  -- subtraction of the polynomial of degree less than `N + 1`
  set M := N + 1 with hM
  set b : ℕ → ℝ := fun n => if n < M then 0 else a n with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    rw [hb]; dsimp only; split_ifs with h
    · exact le_rfl
    · exact ha0 n (by omega)
  have hsplit : ∀ t s : ℝ, HasSum (fun n => a n * t ^ n) s ↔
      HasSum (fun n => b n * t ^ n) (s - ∑ k ∈ Finset.range M, a k * t ^ k) := by
    intro t s
    have h1 : HasSum (fun n => if n ∈ Finset.range M then a n * t ^ n else 0)
        (∑ k ∈ Finset.range M, a k * t ^ k) := by
      have h2 : HasSum (fun n => if n ∈ Finset.range M then a n * t ^ n else 0)
          (∑ n ∈ Finset.range M, if n ∈ Finset.range M then a n * t ^ n else 0) :=
        hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
      rwa [Finset.sum_congr rfl fun n hn => ite_eq_left hn] at h2
    constructor
    · intro h
      refine (h.sub h1).congr_fun fun n => ?_
      rw [hb]; by_cases hn : n < M <;> simp [hn]
    · intro h
      have h3 := h.add h1
      rw [sub_add_cancel] at h3
      refine h3.congr_fun fun n => ?_
      rw [hb]; by_cases hn : n < M <;> simp [hn]
  have hφs : ∀ t, 0 ≤ t → HasSum (fun n => a n * t ^ n) (φ t) := by
    intro t ht
    refine (hsplit t _).2 (hasSum_of_nonneg hb0 (g := fun t => φ t - ∑ k ∈ Finset.range M, a k * t ^ k) (fun t ht => ?_) ?_ ht)
    · exact (hφ t ht).sub (by fun_prop)
    · filter_upwards [hser] with t ht
      exact (hsplit t _).1 ht
  -- the function is a polynomial
  have hzero : ∀ n, M ≤ n → a n = 0 := fun n hn => coeff_eq_zero ha0 hφs hB (by omega) (by omega)
  set P : Polynomial ℝ := ∑ k ∈ Finset.range M, Polynomial.C (a k) * Polynomial.X ^ k with hP
  have hφP : ∀ t, 0 ≤ t → φ t = P.eval t := by
    intro t ht
    have h1 : P.eval t = ∑ k ∈ Finset.range M, a k * t ^ k := by
      rw [hP, Polynomial.eval_finsetSum]; exact Finset.sum_congr rfl fun k _ => by simp
    rw [h1]
    refine (hφs t ht).unique (hasSum_sum_of_ne_finset_zero fun n hn => ?_)
    rw [hzero n (by simpa using hn), zero_mul]
  intro t ht
  rw [hφP t ht, hφP 0 le_rfl]
  exact polynomial_const (B := B) (fun t ht => by rw [← hφP t ht]; exact hB t ht) t

/-! ## Part (ii) of the theorem -/

/-- `f(ξ)/κ` for real `ξ > -1`. -/
noncomputable def hr (q u x : ℝ) : ℝ :=
  x * (Real.exp (-((q - 1) * (Real.log (1 + x) - Real.log (1 + u * x)))) * (kappa q u)⁻¹)

lemma hr_eq {x : ℝ} (hx1 : -1 < x) (hx2 : 0 < 1 + u * x) : hr q u x = f q u x / kappa q u := by
  rw [hr, f_eq_exp hx1 hx2, div_eq_mul_inv, mul_assoc]

lemma one_add_mul_pos (hu0 : 0 < u) (hu1 : u < 1) {x : ℝ} (hx : -1 < x) : 0 < 1 + u * x := by
  nlinarith

lemma analyticAt_hr (hu0 : 0 < u) (hu1 : u < 1) {x : ℝ} (hx : -1 < x) :
    AnalyticAt ℝ (hr q u) x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 := one_add_mul_pos hu0 hu1 hx
  have a1 : AnalyticAt ℝ (fun x : ℝ => Real.log (1 + x)) x :=
    AnalyticAt.log (by fun_prop) h1
  have a2 : AnalyticAt ℝ (fun x : ℝ => Real.log (1 + u * x)) x :=
    AnalyticAt.log (by fun_prop) h2
  exact analyticAt_id.mul (((analyticAt_const.mul (a1.sub a2)).neg.rexp).mul analyticAt_const)

/-- `f'/κ > 0` on `ξ > -1` for `u > u_c`, by Eqs. (3.1)-(3.3). -/
lemma deriv_hr_pos (hq : 2 < q) (hu : uc q < u) (hu0 : 0 < u) (hu1 : u < 1) {x : ℝ}
    (hx : -1 < x) : 0 < deriv (hr q u) x := by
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
  rw [d4.deriv]
  have hE : 0 < Real.exp (-((q - 1) * (Real.log (1 + x) - Real.log (1 + u * x)))) *
      (kappa q u)⁻¹ := mul_pos (Real.exp_pos _) (inv_pos.2 (kappa_pos hu0))
  set E := Real.exp (-((q - 1) * (Real.log (1 + x) - Real.log (1 + u * x))))
  set k := (kappa q u)⁻¹
  have hQ : 0 < u * x ^ 2 - (q - 2 - q * u) * x + 1 := by
    have hq0 : 0 < q := by linarith
    have h3 : (q - 2) ^ 2 < q ^ 2 * u := by
      have : q ^ 2 * uc q = (q - 2) ^ 2 := by unfold uc; field_simp
      rw [← this]
      exact mul_lt_mul_of_pos_left hu (by positivity)
    have h4 : (q - 2 - q * u) ^ 2 - 4 * u < 0 := by
      have : (q - 2 - q * u) ^ 2 - 4 * u = (1 - u) * ((q - 2) ^ 2 - q ^ 2 * u) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    nlinarith [sq_nonneg (2 * u * x - (q - 2 - q * u))]
  have h5 : 1 * (E * k) + x * (E * (-((q - 1) * (1 / (1 + x) - u * 1 / (1 + u * x)))) * k) =
      E * k * ((u * x ^ 2 - (q - 2 - q * u) * x + 1) / ((1 + x) * (1 + u * x))) := by
    have n1 := h1.ne'
    have n2 := h2.ne'
    have n3 : 1 + x * u ≠ 0 := by rwa [mul_comm]
    field_simp
    ring
  rw [h5]
  positivity

lemma hr_strictMonoOn (hq : 2 < q) (hu : uc q < u) (hu0 : 0 < u) (hu1 : u < 1) :
    StrictMonoOn (hr q u) (Ioi (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun x hx => (analyticAt_hr hu0 hu1 hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  exact deriv_hr_pos hq hu hu0 hu1 hx

/-- `f/κ` maps `[0, ∞)` onto `[0, ∞)`. -/
lemma hr_surj (hq : 2 < q) (hu0 : 0 < u) (hu1 : u < 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ x, 0 ≤ x ∧ hr q u x = t := by
  have hk := kappa_pos (q := q) hu0
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp ((q - 1) * Real.log u) * (kappa q u)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hlow : ∀ x, 0 ≤ x → x * c ≤ hr q u x := by
    intro x hx
    rw [hr, hc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (inv_pos.2 hk).le) hx
    have h1 : Real.log u + Real.log (1 + x) ≤ Real.log (1 + u * x) := by
      rw [← Real.log_mul hu0.ne' (by linarith)]
      exact Real.log_le_log (by positivity) (by nlinarith)
    nlinarith
  have hT : 0 ≤ t / c := by positivity
  have hcont : ContinuousOn (hr q u) (Icc 0 (t / c)) := fun x hx =>
    (analyticAt_hr hu0 hu1 (by linarith [hx.1])).continuousAt.continuousWithinAt
  have h0 : hr q u 0 = 0 := by simp [hr]
  have h1 := intermediate_value_Icc hT hcont
  have h2 : t ≤ hr q u (t / c) := by
    have := hlow (t / c) hT
    rwa [div_mul_cancel₀ _ hc0.ne'] at this
  obtain ⟨x, hx, hxt⟩ := h1 (show t ∈ Icc (hr q u 0) (hr q u (t / c)) from
    ⟨by rw [h0]; exact ht, h2⟩)
  exact ⟨x, hx.1, hxt⟩

/-- For `u_c < u < 1` the solution `ξ(t)` of `f(ξ) = κ t` with `ξ(0) = 0` is real-analytic for all
`t ≥ 0`. -/
theorem exists_solution (hq : 2 < q) (hu : uc q < u) (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ ξ : ℝ → ℝ, ξ 0 = 0 ∧ (∀ t, 0 ≤ t → AnalyticAt ℝ ξ t) ∧ (∀ t, 0 ≤ t → 0 ≤ ξ t) ∧
      (∀ t, 0 ≤ t → f q u (ξ t) = kappa q u * t) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f q u (ξ t) = kappa q u * t := by
  have hmono := hr_strictMonoOn hq hu hu0 hu1
  have hinj := hmono.injOn
  have hk := kappa_pos (q := q) hu0
  set ξ : ℝ → ℝ := Function.invFunOn (hr q u) (Ioi (-1)) with hξ
  have hleft : ∀ x, -1 < x → ξ (hr q u x) = x := fun x hx =>
    hinj (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  have h0 : hr q u 0 = 0 := by simp [hr]
  -- `ξ` coincides with a local inverse near every value of `f/κ`
  have hloc : ∀ x, -1 < x → AnalyticAt ℝ ξ (hr q u x) ∧
      ∀ᶠ t in 𝓝 (hr q u x), f q u (ξ t) = kappa q u * t := by
    intro x hx
    have ha := analyticAt_hr (q := q) hu0 hu1 hx
    have hd := (deriv_hr_pos hq hu hu0 hu1 hx).ne'
    have h1 := ha.analyticAt_localInverse hd
    have h2 := HasStrictDerivAt.eventually_left_inverse ha.hasStrictDerivAt hd
    have h3 := HasStrictDerivAt.eventually_right_inverse ha.hasStrictDerivAt hd
    set ψ := HasStrictDerivAt.localInverse (hr q u) (deriv (hr q u) x) x ha.hasStrictDerivAt hd
    have h4 : ψ (hr q u x) = x := h2.self_of_nhds
    have h5 : ∀ᶠ t in 𝓝 (hr q u x), -1 < ψ t := by
      have h6 := h1.continuousAt.tendsto
      rw [h4] at h6
      exact h6.eventually (lt_mem_nhds hx)
    have h6 : ξ =ᶠ[𝓝 (hr q u x)] ψ := by
      filter_upwards [h3, h5] with t ht1 ht2
      have := hleft (ψ t) ht2
      rwa [ht1] at this
    refine ⟨h1.congr h6.symm, ?_⟩
    filter_upwards [h3, h5, h6] with t ht1 ht2 ht3
    rw [ht3]
    rw [hr_eq ht2 (one_add_mul_pos hu0 hu1 ht2), div_eq_iff hk.ne'] at ht1
    rw [ht1, mul_comm]
  refine ⟨ξ, ?_, ?_, ?_, ?_, ?_⟩
  · have := hleft 0 (by norm_num)
    rwa [h0] at this
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := hr_surj (q := q) hq hu0 hu1 ht
    exact (hloc x (by linarith)).1
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := hr_surj (q := q) hq hu0 hu1 ht
    rw [hleft x (by linarith)]
    exact hx
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := hr_surj (q := q) hq hu0 hu1 ht
    exact (hloc x (by linarith)).2.self_of_nhds
  · have := (hloc 0 (by norm_num)).2
    rwa [h0] at this

/-- `0 ≤ R < 1` on the half-line, Eq. (3.34). -/
lemma R_bounds (hu0 : 0 < u) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ R u x ∧ R u x < 1 := by
  have hd : 0 < 1 + 2 * u * x + u * x ^ 2 := by positivity
  unfold R
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hd]
  nlinarith [mul_nonneg hu0.le hx]

lemma analyticAt_R (hu0 : 0 < u) {x : ℝ} (hx : 0 ≤ x) : AnalyticAt ℝ (R u) x := by
  have hd : 0 < 1 + 2 * u * x + u * x ^ 2 := by positivity
  have a1 : AnalyticAt ℝ (fun x : ℝ => u * x * (1 + x)) x := by fun_prop
  have a2 : AnalyticAt ℝ (fun x : ℝ => 1 + 2 * u * x + u * x ^ 2) x := by fun_prop
  exact a1.div a2 hd.ne'

/-- **Theorem 1 (ii).** For real `q > 2` and `u_c < u < 1` infinitely many coefficients are
negative. -/
theorem main_ii (hq : 2 < q) (hu : ((q - 2) / q) ^ 2 < u) (hu1 : u < 1) :
    {n : ℕ | L q u n < 0}.Infinite := by
  have hu' : uc q < u := hu
  have hu0 : 0 < u := (sq_nonneg _).trans_lt hu
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hpos : ∀ n, N + 1 ≤ n → 0 ≤ L q u n := by
    intro n hn
    by_contra hcon
    push Not at hcon
    have := hN hcon
    omega
  obtain ⟨ξ, hξ0, hξa, hξn, hξs, hξe⟩ := exists_solution hq hu' hu0 hu1
  have hser := density_series hu0 hu1 hξ0 (hξa 0 le_rfl).continuousAt hξe
  have hρa : ∀ t, 0 ≤ t → AnalyticAt ℝ (fun t => R u (ξ t)) t := fun t ht =>
    AnalyticAt.comp (g := R u) (f := ξ) (analyticAt_R hu0 (hξn t ht)) (hξa t ht)
  -- the Taylor coefficients of the density
  have hcoef : ∀ n, iteratedDeriv n (fun t => R u (ξ t)) 0 = n.factorial * (n * L q u n) := by
    intro n
    have h1 := (hρa 0 le_rfl).hasFPowerSeriesAt
    have h2 : HasFPowerSeriesAt (fun t => R u (ξ t))
        (FormalMultilinearSeries.ofScalars ℝ fun n : ℕ => n * L q u n) 0 := by
      rw [hasFPowerSeriesAt_iff]
      filter_upwards [hser] with t ht
      simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add, mul_comm] using ht
    have h3 := congrArg (fun p => FormalMultilinearSeries.coeff p n) (h1.eq_formalMultilinearSeries h2)
    simp only [FormalMultilinearSeries.coeff_ofScalars] at h3
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [div_eq_iff hn] at h3
    rw [h3]
    ring
  have hconst := const_of_eventually_nonneg hρa (B := 1) (N := N + 1)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := R_bounds hu0 (hξn t ht)
      rw [abs_of_nonneg h1]; exact h2.le)
    (fun n hn => by
      rw [hcoef]
      have := hpos n hn
      positivity)
  -- the density is not constant
  have h1 : 0 ≤ hr q u 1 := by
    unfold hr
    have := kappa_pos (q := q) hu0
    positivity
  have hx1 : (0 : ℝ) < 1 + u * 1 := by linarith
  have h2 := hξs _ h1
  have h3 : ξ (hr q u 1) = 1 := by
    have h4 := hξn _ h1
    refine (hr_strictMonoOn hq hu' hu0 hu1).injOn (show (-1 : ℝ) < ξ (hr q u 1) by linarith)
      (show (-1 : ℝ) < 1 by norm_num) ?_
    rw [hr_eq (by linarith) (by positivity), h2,
      mul_div_cancel_left₀ _ (kappa_pos hu0).ne']
  have h5 := hconst _ h1
  simp only [h3, hξ0] at h5
  have h6 : 0 < R u 1 := by unfold R; positivity
  have h7 : R u 0 = 0 := by simp [R]
  linarith

/-! ## Checks of the definitions and the equations of the lattice -/

/-- `L_2 = (q/2) u^(q-1) - ((q+1)/2) u^q`. -/
theorem L_two (hu0 : 0 < u) :
    L q u 2 = q / 2 * u ^ (q - 1) - (q + 1) / 2 * u ^ q := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * x + u * x ^ 2)
      (2 * 1 + u * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 1).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul u)
  have h2 : HasDerivAt (fun x : ℝ => 1 + 2 * u * x + u * x ^ 2)
      (2 * u * 1 + u * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (2 * u)).const_add 1).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul u)
  have h3 : HasDerivAt (fun x : ℝ => (1 + x) / (1 + u * x))
      ((1 * (1 + u * 0) - (1 + 0) * (u * 1)) / (1 + u * 0) ^ 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).div
      (((hasDerivAt_id (0 : ℝ)).const_mul u).const_add 1) (by simp)
  have h4 := (h1.div (h2.pow 2) (by simp)).mul
    (h3.rpow_const (p := ((2 : ℕ) : ℝ) * (q - 1)) (Or.inl (by simp)))
  have h5 : HasDerivAt (gen q u 2) (2 * (q - (q + 1) * u)) 0 := by
    refine (h4.congr_deriv ?_)
    simp
    ring
  have h6 : S q u 2 = q - (q + 1) * u := by
    unfold S
    rw [show 2 - 1 = 1 from rfl, iteratedDeriv_one, h5.deriv]
    simp
  have h7 : kappa q u ^ 2 = u ^ (q - 2) := by
    unfold kappa
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    congr 1
    push_cast
    ring
  have h8 : u ^ (q - 1) = u ^ (q - 2) * u := by
    rw [← Real.rpow_add_one hu0.ne']; congr 1; ring
  have h9 : u ^ q = u ^ (q - 2) * u * u := by
    rw [← Real.rpow_add_one hu0.ne', ← Real.rpow_add_one hu0.ne']; congr 1; ring
  rw [L, h6, h7, h8, h9]
  push_cast
  ring

/-- For every `0 < u < 1` the equation `f(ξ) = κ t` has a real-analytic solution near `t = 0` with
`ξ(0) = 0`, so that `density_series` is not empty. -/
theorem exists_local_solution (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ ξ : ℝ → ℝ, ξ 0 = 0 ∧ AnalyticAt ℝ ξ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f q u (ξ t) = kappa q u * t := by
  have hk := kappa_pos (q := q) hu0
  have h0 : hr q u 0 = 0 := by simp [hr]
  have ha := analyticAt_hr (q := q) hu0 hu1 (show (-1 : ℝ) < 0 by norm_num)
  have hd : deriv (hr q u) 0 ≠ 0 := by
    have h1 : HasDerivAt (hr q u) ((1 : ℝ) * (Real.exp (-((q - 1) * (Real.log (1 + 0) -
        Real.log (1 + u * 0)))) * (kappa q u)⁻¹) + 0 * deriv (fun x : ℝ =>
        Real.exp (-((q - 1) * (Real.log (1 + x) - Real.log (1 + u * x)))) * (kappa q u)⁻¹) 0) 0 := by
      refine (hasDerivAt_id (0 : ℝ)).mul (DifferentiableAt.hasDerivAt ?_)
      have d1 : DifferentiableAt ℝ (fun x : ℝ => Real.log (1 + x)) 0 :=
        DifferentiableAt.log (by fun_prop) (by simp)
      have d2 : DifferentiableAt ℝ (fun x : ℝ => Real.log (1 + u * x)) 0 :=
        DifferentiableAt.log (by fun_prop) (by simp)
      exact (((d1.sub d2).const_mul (q - 1)).neg.exp).mul_const _
    rw [h1.deriv]
    simp [hk.ne']
  have h1 := ha.analyticAt_localInverse hd
  have h2 := HasStrictDerivAt.eventually_left_inverse ha.hasStrictDerivAt hd
  have h3 := HasStrictDerivAt.eventually_right_inverse ha.hasStrictDerivAt hd
  set ψ := HasStrictDerivAt.localInverse (hr q u) (deriv (hr q u) 0) 0 ha.hasStrictDerivAt hd
  have h4 : ψ (hr q u 0) = 0 := h2.self_of_nhds
  rw [h0] at h1 h3 h4
  refine ⟨ψ, h4, h1, ?_⟩
  have h5 : ∀ᶠ t in 𝓝 (0 : ℝ), -1 < ψ t := by
    have h6 := h1.continuousAt.tendsto
    rw [h4] at h6
    exact h6.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [h3, h5] with t ht1 ht2
  rw [hr_eq ht2 (one_add_mul_pos hu0 hu1 ht2), div_eq_iff hk.ne'] at ht1
  rw [ht1, mul_comm]

/-- **The equations of the Bethe lattice, Eqs. (2.2), (2.3), (2.6).** Let `y(t)` be the solution of
the tree recursion `y = t ((√u + y) / (1 + √u y))^σ` with `y(0) = 0` near `t = 0`, and let `ρ(t)`
be the density of reversed spins, `ρ / (1 - ρ) = t ((√u + y) / (1 + √u y))^q`. Then
`ρ(t) = ∑ n L_n t^n` near `t = 0`. -/
theorem density_series_recursion (hu0 : 0 < u) (hu1 : u < 1) {y ρ : ℝ → ℝ} (hy0 : y 0 = 0)
    (hcont : ContinuousAt y 0)
    (hrec : ∀ᶠ t in 𝓝 (0 : ℝ), y t = t * ((√u + y t) / (1 + √u * y t)) ^ (q - 1))
    (hρ : ∀ᶠ t in 𝓝 (0 : ℝ), ρ t ≠ 1 ∧
      ρ t / (1 - ρ t) = t * ((√u + y t) / (1 + √u * y t)) ^ q) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasSum (fun n : ℕ => n * L q u n * t ^ n) (ρ t) := by
  have hs : 0 < √u := Real.sqrt_pos.2 hu0
  have hsq : √u * √u = u := Real.mul_self_sqrt hu0.le
  have hξ0 : (fun t => y t / √u) 0 = 0 := by simp [hy0]
  have hξc : ContinuousAt (fun t => y t / √u) 0 := hcont.div_const _
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), -1 < y t / √u := by
    have h1 : Tendsto (fun t => y t / √u) (𝓝 0) (𝓝 (y 0 / √u)) := hξc.tendsto
    rw [hy0, zero_div] at h1
    exact h1.eventually (lt_mem_nhds (by norm_num))
  have hk : kappa q u = √u ^ (q - 2) := by
    unfold kappa
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]
    congr 1
    ring
  -- `y = √u ξ` turns the recursion into `f(ξ) = κ t`
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + y t / √u ∧ 0 < 1 + u * (y t / √u) ∧
      (√u + y t) / (1 + √u * y t) = √u * ((1 + y t / √u) / (1 + u * (y t / √u))) := by
    filter_upwards [hsmall] with t ht
    have p1 : 0 < 1 + y t / √u := by linarith
    have p2 : 0 < 1 + u * (y t / √u) := one_add_mul_pos hu0 hu1 ht
    refine ⟨p1, p2, ?_⟩
    have e1 : √u + y t = √u * (1 + y t / √u) := by field_simp
    have e2 : 1 + √u * y t = 1 + u * (y t / √u) := by
      nth_rw 2 [← hsq]; field_simp
    rw [e1, e2, mul_div_assoc]
  have hsol : ∀ᶠ t in 𝓝 (0 : ℝ), f q u ((fun t => y t / √u) t) = kappa q u * t := by
    filter_upwards [hrec, key] with t h1 ⟨p1, p2, h2⟩
    set x := y t / √u with hx
    have hyx : y t = √u * x := by rw [hx]; field_simp
    rw [h2, Real.mul_rpow hs.le (div_pos p1 p2).le, hyx] at h1
    have h3 : √u ^ (q - 1) = √u ^ (q - 2) * √u := by
      rw [← Real.rpow_add_one hs.ne']; congr 1; ring
    have h4 : x = t * √u ^ (q - 2) * ((1 + x) / (1 + u * x)) ^ (q - 1) := by
      rw [h3] at h1
      have : √u * x = √u * (t * √u ^ (q - 2) * ((1 + x) / (1 + u * x)) ^ (q - 1)) := by
        rw [h1]; ring
      exact mul_left_cancel₀ hs.ne' this
    show f q u x = _
    rw [f, hk]
    have h5 : ((1 + u * x) / (1 + x)) ^ (q - 1) = (((1 + x) / (1 + u * x)) ^ (q - 1))⁻¹ := by
      rw [← Real.inv_rpow (div_pos p1 p2).le, inv_div]
    have h6 : 0 < ((1 + x) / (1 + u * x)) ^ (q - 1) := Real.rpow_pos_of_pos (div_pos p1 p2) _
    rw [h5, mul_inv_eq_iff_eq_mul₀ h6.ne']
    calc x = _ := h4
      _ = _ := by ring
  filter_upwards [density_series hu0 hu1 hξ0 hξc hsol, hrec, key, hρ]
    with t h1 h2 ⟨p1, p2, h3⟩ ⟨h4, h5⟩
  convert h1 using 1
  set x := y t / √u with hx
  have hyx : y t = √u * x := by rw [hx]; field_simp
  have p3 : 0 < (√u + y t) / (1 + √u * y t) := by rw [h3]; exact mul_pos hs (div_pos p1 p2)
  have h6 : ρ t / (1 - ρ t) = u * x * (1 + x) / (1 + u * x) := by
    have e1 : ((√u + y t) / (1 + √u * y t)) ^ q =
        ((√u + y t) / (1 + √u * y t)) ^ (q - 1) * ((√u + y t) / (1 + √u * y t)) := by
      rw [← Real.rpow_add_one p3.ne']; congr 1; ring
    rw [h5, e1, ← mul_assoc, ← h2, h3, hyx]
    calc √u * x * (√u * ((1 + x) / (1 + u * x))) =
        √u * √u * x * (1 + x) / (1 + u * x) := by ring
      _ = _ := by rw [hsq]
  have h7 : 1 - ρ t ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
  have h8 : 1 + 2 * u * x + u * x ^ 2 ≠ 0 := by
    have : 1 + 2 * u * x + u * x ^ 2 = u * (1 + x) ^ 2 + (1 - u) := by ring
    rw [this]
    have : 0 < 1 - u := by linarith
    positivity
  show ρ t = R u x
  rw [div_eq_div_iff h7 p2.ne'] at h6
  rw [R, eq_div_iff h8]
  linarith

/-- **Theorem 1 as an equivalence.** For real `q > 2` and `0 < u < 1`: all coefficients are positive
if and only if `u ≤ u_c`, i.e. at and below the critical temperature. -/
theorem all_pos_iff (hq : 2 < q) (hu0 : 0 < u) (hu1 : u < 1) :
    (∀ n : ℕ, 1 ≤ n → 0 < L q u n) ↔ u ≤ ((q - 2) / q) ^ 2 := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn, hn1⟩ := (main_ii hq hcon hu1).exists_gt 0
    exact absurd (h n hn1) (not_lt.2 (le_of_lt hn))
  · exact fun h n hn => (main_i hq hu0 h hn).1

/-- The same with `L_n ≥ 0`: (a) ⇔ (b) of Corollary 7. -/
theorem all_nonneg_iff (hq : 2 < q) (hu0 : 0 < u) (hu1 : u < 1) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ L q u n) ↔ u ≤ ((q - 2) / q) ^ 2 := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn, hn1⟩ := (main_ii hq hcon hu1).exists_gt 0
    exact absurd (h n hn1) (not_le.2 hn)
  · exact fun h n hn => (main_i hq hu0 h hn).1.le

/-! ## Lemma 2 in the form of the paper -/

/-- `f(ξ) = ξ ((1 + u ξ) / (1 + ξ))^σ` with the principal value of the power, Eq. (2.4). -/
noncomputable def fC (q u : ℝ) (z : ℂ) : ℂ := z * ((1 + u * z) / (1 + z)) ^ ((q : ℂ) - 1)

lemma exp_gl (hu0 : 0 < u) (w : ℂ) :
    Complex.exp (gl q u w) = kappa q u * hc q u (Complex.exp w) := by
  have hk : (kappa q u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (kappa_pos hu0).ne'
  rw [gl, sub_eq_add_neg, Complex.exp_add, hc, ec]
  field_simp

/-- On the arc `f(ξ(θ)) = κ τ(θ)`, which is real and positive. -/
lemma fC_arc (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    fC q u (arc q u θ) = ((kappa q u * tau q u θ : ℝ) : ℂ) := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hmem := exp_zet_mem_dom hq hu0 hu h0 hπ
  have hφ := phi_mem hq h0
  rw [← exp_zet_eq_arc hq hu0 hu h0 hπ]
  have n1 := slitPlane_ne_zero hmem.2
  have n2 := one_add_u_ne hu0 hu1 hmem.1.le
  have him := lam_im hq hu0 hu h0 hπ
  have hgl := gl_zet hq hu0 hu h0 hπ
  rw [gl] at hgl
  set z := Complex.exp (zet q u θ) with hz
  have h1 : (1 + u * z) / (1 + z) = Complex.exp (-lam u z) := by
    rw [lam, neg_sub, Complex.exp_sub, Complex.exp_log n1, Complex.exp_log n2]
  have h2 : Complex.log ((1 + u * z) / (1 + z)) = -lam u z := by
    rw [h1, Complex.log_exp] <;> rw [neg_im, him] <;> linarith [Real.pi_pos]
  have h3 : fC q u z = Complex.exp (zet q u θ - (q - 1) * lam u z) := by
    rw [fC, Complex.cpow_def_of_ne_zero (div_ne_zero n2 n1), h2,
      sub_eq_add_neg (zet q u θ) _, Complex.exp_add, ← hz]
    congr 2
    ring
  rw [h3, hgl, tau, mul_div_cancel₀ _ (kappa_pos hu0).ne', Complex.ofReal_exp]

lemma tau_eq_norm (θ : ℝ) :
    tau q u θ = ‖Complex.exp (gl q u (zet q u θ))‖ / kappa q u := by
  rw [Complex.norm_exp, tau, ell]

lemma tau_tendsto_zero (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    Tendsto (tau q u) (𝓝[>] 0) (𝓝 (f q u (xm q u) / kappa q u)) := by
  have hx := xm_pos hq hu
  have hk := kappa_pos (q := q) hu0
  have hp2 : 0 < 1 + u * xm q u := by positivity
  have hz : Complex.exp ((Real.log (xm q u) : ℝ) : ℂ) = ((xm q u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hx]
  have hcont : ContinuousAt (gl q u) ((Real.log (xm q u) : ℝ) : ℂ) := by
    have h1 : ContinuousAt (lam u) (Complex.exp ((Real.log (xm q u) : ℝ) : ℂ)) := by
      rw [hz]
      refine (hasDerivAt_lam (Or.inl ?_) (Or.inl ?_)).continuousAt
      · simp; linarith
      · simpa using hp2
    exact continuousAt_id.sub (continuousAt_const.mul
      (ContinuousAt.comp (g := lam u) (f := Complex.exp) h1 Complex.continuous_exp.continuousAt))
  have h2 := ((Complex.continuous_exp.continuousAt.tendsto.comp
    (hcont.tendsto.comp (zet_tendsto_zero hq hu))).norm).div_const (kappa q u)
  have h3 : ‖Complex.exp (gl q u ((Real.log (xm q u) : ℝ) : ℂ))‖ = f q u (xm q u) := by
    have h4 : 0 ≤ f q u (xm q u) := by
      unfold f; positivity
    rw [exp_gl hu0, hz, hc_ofReal (by linarith) hp2, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hk.ne', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h4]
  rw [← h3]
  exact h2.congr fun θ => (tau_eq_norm θ).symm

lemma tau_tendsto_pi (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    Tendsto (tau q u) (𝓝[<] π) atTop := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hz : Tendsto (fun θ => Complex.exp (zet q u θ)) (𝓝[<] π) (𝓝 (-1)) := by
    have := Complex.continuous_exp.continuousAt.tendsto.comp (zet_tendsto_pi hq hu1)
    rw [Complex.exp_pi_mul_I] at this
    exact this
  have h1 : Tendsto (fun θ => ‖1 + Complex.exp (zet q u θ)‖) (𝓝[<] π) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have := (hz.const_add 1).norm
      simpa using this
    · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
      exact norm_pos_iff.2 (slitPlane_ne_zero (exp_zet_mem_dom hq hu0 hu hθ.1 hθ.2).2)
  have h2 := Real.tendsto_log_nhdsGT_zero.comp h1
  have h3 : Tendsto (fun θ => Real.log ‖1 + u * Complex.exp (zet q u θ)‖) (𝓝[<] π)
      (𝓝 (Real.log ‖1 + (u : ℂ) * (-1)‖)) := by
    refine ((hz.const_mul (u : ℂ)).const_add 1).norm.log ?_
    have : (1 : ℂ) + u * -1 = ((1 - u : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, norm_ne_zero_iff]
    linarith
  have h4 := ((rr_tendsto_pi hq hu1).log one_ne_zero).add (h3.const_mul (q - 1))
  have h5 := h4.add_atTop (h2.const_mul_atBot_of_neg (show -(q - 1) < 0 by linarith))
  have h6 : Tendsto (ell q u) (𝓝[<] π) atTop := by
    refine h5.congr fun θ => ?_
    have e1 : gl q u (zet q u θ) =
        zet q u θ - ((q - 1 : ℝ) : ℂ) * lam u (Complex.exp (zet q u θ)) := by
      simp only [gl]; push_cast; rfl
    have e2 : (zet q u θ).re = Real.log (rr q u θ) := by simp [zet]
    rw [ell, e1, sub_re, Complex.re_ofReal_mul, e2, lam, sub_re, Complex.log_re, Complex.log_re]
    simp only [Function.comp_apply]
    ring
  exact (Real.tendsto_exp_atTop.comp h6).atTop_div_const (kappa_pos hu0)

/-- **Lemma 2 of the paper.** -/
theorem lemma_2 (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) :
    -- (a)
    (∀ θ ∈ Ioo 0 π, 2 * √u < Aa q u θ) ∧
    -- (b)
    (∀ θ ∈ Ioo 0 π, 0 < rr q u θ ∧ u * rr q u θ ^ 2 - Aa q u θ * rr q u θ + 1 = 0 ∧
      rr q u θ < 1 / √u ∧ 0 < tau q u θ ∧
      fC q u (arc q u θ) = ((kappa q u * tau q u θ : ℝ) : ℂ)) ∧
    -- (c)
    (0 < xm q u ∧ u * xm q u ^ 2 - (q - 2 - q * u) * xm q u + 1 = 0 ∧
      Tendsto (rr q u) (𝓝[>] 0) (𝓝 (xm q u)) ∧ Tendsto (rr q u) (𝓝[<] π) (𝓝 1)) ∧
    -- (d)
    StrictMonoOn (tau q u) (Ioo 0 π) ∧
      Tendsto (tau q u) (𝓝[>] 0) (𝓝 (f q u (xm q u) / kappa q u)) ∧
      Tendsto (tau q u) (𝓝[<] π) atTop := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  have hs := Real.sqrt_pos.2 hu0
  refine ⟨fun θ hθ => two_sqrt_lt_Aa hq hu0 hu hθ.1 hθ.2, fun θ hθ => ?_,
    ⟨xm_pos hq hu, Q_xm hq hu, rr_tendsto_zero hq hu, rr_tendsto_pi hq hu1⟩,
    tau_strictMonoOn hq hu0 hu, tau_tendsto_zero hq hu0 hu, tau_tendsto_pi hq hu0 hu⟩
  obtain ⟨h1, h2, h3, -⟩ := rr_props hq hu0 hu hθ.1 hθ.2
  refine ⟨h1, by linarith, ?_, tau_pos hu0 θ, fC_arc hq hu0 hu hθ.1 hθ.2⟩
  rw [lt_div_iff₀ hs]
  have h4 : (rr q u θ * √u) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu0.le]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h4

/-- A closed form of the derivative in Lemma 2 (d) (not in the paper): on the arc
`τ'/τ = |Q(ξ)|^2 / (σ (1 - u) (1 - u r^2) r sin θ)`, which is positive since `r < u^(-1/2)`. -/
theorem logderiv_tau (hq : 2 < q) (hu0 : 0 < u) (hu : u ≤ uc q) {θ : ℝ} (h0 : 0 < θ)
    (hπ : θ < π) : deriv (tau q u) θ / tau q u θ = ‖Qc q u (arc q u θ)‖ ^ 2 /
      ((q - 1) * (1 - u) * (1 - u * rr q u θ ^ 2) * (rr q u θ * Real.sin θ)) := by
  have hu1 : u < 1 := hu.trans_lt (uc_lt_one hq)
  obtain ⟨v, d, hv, hd0, hgd, hell⟩ := arc_deriv hq hu0 hu h0 hπ
  have hτ := tau_pos (q := q) hu0 θ
  have h1 : deriv (tau q u) θ / tau q u θ = d := by
    have h1 : HasDerivAt (tau q u) (Real.exp (ell q u θ) * d / kappa q u) θ :=
      hell.exp.div_const _
    have h2 : Real.exp (ell q u θ) * d / kappa q u = tau q u θ * d := by rw [tau]; ring
    rw [h1.deriv, h2, mul_div_cancel_left₀ _ hτ.ne']
  have hvim : v.im = 1 := by
    have h2 := hasDerivAt_im hv
    have h3 : (fun t => (zet q u t).im) = fun t => t := by ext t; simp [zet]
    rw [h3] at h2
    exact h2.unique (hasDerivAt_id θ)
  have hmem := exp_zet_mem_dom hq hu0 hu h0 hπ
  have hz := exp_zet hq hu0 hu h0 hπ
  have hnz := normSq_exp_zet hq hu0 hu h0 hπ
  obtain ⟨hr, -, hr3, -⟩ := rr_props hq hu0 hu h0 hπ
  have hsθ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rw [h1, ← exp_zet_eq_arc hq hu0 hu h0 hπ, ← normSq_eq_norm_sq, ← hz.2, ← hnz]
  have hy : 0 < (Complex.exp (zet q u θ)).im := by rw [hz.2]; positivity
  have hn1 : u * normSq (Complex.exp (zet q u θ)) < 1 := hmem.1
  have n1 := slitPlane_ne_zero hmem.2
  have n2 := one_add_u_ne hu0 hu1 hmem.1.le
  generalize Complex.exp (zet q u θ) = z at *
  have h4 : Qc q u z * v = d * ((1 + z) * (1 + u * z)) := by
    have h5 : gd q u z * ((1 + z) * (1 + u * z)) = Qc q u z := by
      rw [gd, sub_mul, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero n1 n2), Qc]
      ring
    rw [← h5, ← hgd]
    ring
  have hre := congrArg Complex.re h4
  have him := congrArg Complex.im h4
  have p1 : 0 < q - 1 := by linarith
  have p2 : 0 < 1 - u := by linarith
  have p3 : 0 < 1 - u * normSq z := by linarith
  rw [eq_div_iff (by positivity)]
  rw [mul_re, Complex.re_ofReal_mul, hvim] at hre
  rw [mul_im, Complex.im_ofReal_mul, hvim] at him
  have e1 : (Qc q u z).re * ((1 + z) * (1 + u * z)).im - (Qc q u z).im *
      ((1 + z) * (1 + u * z)).re = (q - 1) * (1 - u) * (1 - u * normSq z) * z.im := by
    rw [normSq_apply]
    simp [Qc, pow_two]
    ring
  rw [normSq_apply (Qc q u z), ← e1]
  linear_combination (Qc q u z).im * hre - (Qc q u z).re * him

/-- The hypotheses of `density_series_recursion` can be satisfied: for `0 < u < 1` the tree
recursion (2.2) has a solution near `t = 0` that is continuous at `0` with `y(0) = 0`, and
Eq. (2.3) then defines a density. -/
theorem exists_recursion_solution (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ y ρ : ℝ → ℝ, y 0 = 0 ∧ ContinuousAt y 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), y t = t * ((√u + y t) / (1 + √u * y t)) ^ (q - 1)) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ρ t ≠ 1 ∧
        ρ t / (1 - ρ t) = t * ((√u + y t) / (1 + √u * y t)) ^ q := by
  obtain ⟨ξ, hξ0, hξa, hsol⟩ := exists_local_solution (q := q) hu0 hu1
  have hs : 0 < √u := Real.sqrt_pos.2 hu0
  have hsq : √u * √u = u := Real.mul_self_sqrt hu0.le
  have hk : kappa q u = √u ^ (q - 2) := by
    unfold kappa
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]
    congr 1
    ring
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), -1 < ξ t := by
    have h1 := hξa.continuousAt.tendsto
    rw [hξ0] at h1
    exact h1.eventually (lt_mem_nhds (by norm_num))
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + ξ t ∧ 0 < 1 + u * ξ t ∧
      (√u + √u * ξ t) / (1 + √u * (√u * ξ t)) = √u * ((1 + ξ t) / (1 + u * ξ t)) ∧
      √u * ξ t = t * ((√u + √u * ξ t) / (1 + √u * (√u * ξ t))) ^ (q - 1) := by
    filter_upwards [hsmall, hsol] with t ht h1
    set x := ξ t
    have p1 : 0 < 1 + x := by linarith
    have p2 : 0 < 1 + u * x := one_add_mul_pos hu0 hu1 ht
    have e1 : (√u + √u * x) / (1 + √u * (√u * x)) = √u * ((1 + x) / (1 + u * x)) := by
      rw [← mul_assoc, hsq]; ring
    refine ⟨p1, p2, e1, ?_⟩
    have h3 : √u ^ (q - 1) = √u ^ (q - 2) * √u := by
      rw [← Real.rpow_add_one hs.ne']; congr 1; ring
    have h5 : ((1 + u * x) / (1 + x)) ^ (q - 1) = (((1 + x) / (1 + u * x)) ^ (q - 1))⁻¹ := by
      rw [← Real.inv_rpow (div_pos p1 p2).le, inv_div]
    have h6 : 0 < ((1 + x) / (1 + u * x)) ^ (q - 1) := Real.rpow_pos_of_pos (div_pos p1 p2) _
    rw [f, hk, h5, mul_inv_eq_iff_eq_mul₀ h6.ne'] at h1
    rw [e1, Real.mul_rpow hs.le (div_pos p1 p2).le, h3]
    calc √u * x = √u * (√u ^ (q - 2) * t * ((1 + x) / (1 + u * x)) ^ (q - 1)) := by rw [← h1]
      _ = _ := by ring
  refine ⟨fun t => √u * ξ t, fun t => R u (ξ t), by simp [hξ0],
    hξa.continuousAt.const_mul _, ?_, ?_⟩
  · filter_upwards [key] with t h1
    exact h1.2.2.2
  · filter_upwards [key] with t ⟨p1, p2, e1, h1⟩
    set x := ξ t
    have hd : 0 < 1 + 2 * u * x + u * x ^ 2 := by
      have : 1 + 2 * u * x + u * x ^ 2 = u * (1 + x) ^ 2 + (1 - u) := by ring
      rw [this]
      have : 0 < 1 - u := by linarith
      positivity
    have e2 : 1 - R u x = (1 + u * x) / (1 + 2 * u * x + u * x ^ 2) := by
      rw [R, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
      ring
    have e3 : 1 - R u x ≠ 0 := by rw [e2]; exact (div_pos p2 hd).ne'
    refine ⟨fun h => e3 (by rw [h]; ring), ?_⟩
    have p3 : 0 < (√u + √u * x) / (1 + √u * (√u * x)) := by
      rw [e1]; exact mul_pos hs (div_pos p1 p2)
    have e4 : ((√u + √u * x) / (1 + √u * (√u * x))) ^ q =
        ((√u + √u * x) / (1 + √u * (√u * x))) ^ (q - 1) *
          ((√u + √u * x) / (1 + √u * (√u * x))) := by
      rw [← Real.rpow_add_one p3.ne']; congr 1; ring
    rw [e4, ← mul_assoc, ← h1, e1, e2, R, div_div_div_cancel_right₀ hd.ne']
    calc u * x * (1 + x) / (1 + u * x) = (√u * √u) * x * (1 + x) / (1 + u * x) := by rw [hsq]
      _ = _ := by ring

/-- **Theorem 1 of the paper.** Let `q > 2` be real and `0 < u < 1`, `u_c = ((q-2)/q)^2`.
(i) If `u ≤ u_c`, then `L_n > 0` and `n L_n ≥ u^(q/2) t_0^(-(n-1))` for every `n ≥ 1`.
(ii) If `u > u_c`, then `L_n < 0` for infinitely many `n`. -/
theorem theorem_1 (hq : 2 < q) (hu0 : 0 < u) (hu1 : u < 1) :
    (u ≤ ((q - 2) / q) ^ 2 → ∀ n : ℕ, 1 ≤ n →
      0 < L q u n ∧ u ^ (q / 2) * t0 q u ^ (-((n : ℤ) - 1)) ≤ n * L q u n) ∧
    (((q - 2) / q) ^ 2 < u → {n : ℕ | L q u n < 0}.Infinite) :=
  ⟨fun hu _ hn => main_i hq hu0 hu hn, fun hu => main_ii hq hu hu1⟩

end Bethe
