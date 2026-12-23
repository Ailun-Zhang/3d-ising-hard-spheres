import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Ultrafilter
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The determinant of the Boltzmann factors

`x n` are numbers with `∑ |x n| < ∞`. In the application they are `exp (-τ E n)` with the levels `E n` of the Hamiltonian, repeated according to their algebraic multiplicity, and their power sums are the partition functions
`Z_(kτ)`. One object serves in three places of the proof of Theorem 2: the lowest level has the smallest real part (Step 3), the density of the zeros has no jumps (Step 4), and the lowest level is not simple at the end of the cut (Step 5).

* `det x s = ∏ (1 - s x n)`: an entire function of `s` with the zeros `1/x n` (`det_eq_zero_iff`), at most `exp (|s| ∑ |x n|)` (`norm_det_le`).
* `logDeriv_det`, `gen_eq`: **Eq. (3.11)**, `-∂ₛ ln D(s) = ∑_k Z_k s^(k-1) = ∑_n x n/(1 - s x n)` with the power sums `Z_k = ∑ (x n)^k`.
* `norm_le_of_powerSum_le`, `frequently_lt_powerSum`: **the poles of the series (3.11) cannot cancel**: its radius of convergence is the smallest `1/|x n|`.
* `iteratedDeriv_det_succ`: the Taylor coefficients of `D` are polynomials in the `Z_k`. `differentiableOn_det_param`: **`D(s, λ)` is analytic in a parameter `λ`** if the `Z_k(λ)` are.
* `contDiffAt_two`: a bounded function that is analytic in each of two variables is continuously differentiable. `exists_implicit`: the implicit function of a simple zero.
* `level_continues`: **a level that occurs once is an analytic function of the parameter.** `Levels.closed`: limits of levels are levels.
* `Levels.lowest_at_end`: **where the lowest level cannot be continued it is not simple.** If the lowest level `E₀(x)` is real for real `x > lam₀` and has no analytic continuation to a neighbourhood of `lam₀`, it tends to a level at
  `lam₀` that has the smallest real part and occurs at least twice, with multiplicities. A pair of complex levels with the same real part is not excluded.
-/

section

/-!
# The determinant of the Boltzmann factors

`x n` are numbers with `∑ |x n| < ∞`; in the application `x n = exp (-τ E n)` with the levels `E n` of the Hamiltonian, repeated according to their algebraic multiplicity.

* `det x s = ∏ (1 - s x n)`: an entire function of `s` with the zeros `1/x n`, at most `exp (|s| ∑ |x n|)`.
* `logDeriv_det`, `gen_eq`: **Eq. (3.11)**, `-∂ₛ ln D(s) = ∑_k Z_k s^(k-1) = ∑_n x n/(1 - s x n)` with the power sums `Z_k = ∑ (x n)^k`.
* `norm_le_of_powerSum_le`: **the poles of the series (3.11) cannot cancel**: its radius of convergence is the smallest `1/|x n|`.
-/

section

open Metric Set Filter Topology

namespace SpectralDet

variable {κ : Type*}

/-- **The determinant** `D(s) = ∏ (1 - s x n)`. -/
noncomputable def det (x : κ → ℂ) (s : ℂ) : ℂ := ∏' n, (1 - s * x n)

/-- The power sums `Z_k = ∑ (x n)^k`. -/
noncomputable def psum (x : κ → ℂ) (k : ℕ) : ℂ := ∑' n, x n ^ k

/-- The generating function `∑_{k ≥ 1} Z_k s^(k-1)` of the power sums, the series in Eq. (3.11). -/
noncomputable def gen (x : κ → ℂ) (s : ℂ) : ℂ := ∑' k : ℕ, psum x (k + 1) * s ^ k

variable {x : κ → ℂ}

lemma summable_smul (h : Summable fun n => ‖x n‖) (s : ℂ) : Summable fun n => ‖-(s * x n)‖ := by
  simp only [norm_neg, norm_mul]; exact h.mul_left _

lemma det_eq (x : κ → ℂ) (s : ℂ) : det x s = ∏' n, (1 + -(s * x n)) := by
  unfold det; exact tprod_congr fun n => by ring

lemma det_at_zero (x : κ → ℂ) : det x 0 = 1 := by simp [det]

lemma multipliable_det (h : Summable fun n => ‖x n‖) (s : ℂ) : Multipliable fun n => (1 + -(s * x n)) :=
  multipliable_one_add_of_summable (summable_smul h s)

/-- The product converges locally uniformly. -/
lemma hasProdLocallyUniformlyOn_det (h : Summable fun n => ‖x n‖) (R : ℝ) :
    HasProdLocallyUniformlyOn (fun n s => 1 + -(s * x n)) (fun s => ∏' n, (1 + -(s * x n))) (ball 0 R) := by
  refine Summable.hasProdLocallyUniformlyOn_one_add isOpen_ball (u := fun n => R * ‖x n‖) (h.mul_left R) (Eventually.of_forall fun n s hs => ?_) fun n => by fun_prop
  rw [norm_neg, norm_mul]
  exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hs).le (norm_nonneg _)

/-- **`D` is an entire function.** -/
theorem differentiable_det (h : Summable fun n => ‖x n‖) : Differentiable ℂ (det x) := by
  intro s
  have h1 := (hasProdLocallyUniformlyOn_det h (‖s‖ + 1)).differentiableOn
    (Eventually.of_forall fun t => by
      have h2 : DifferentiableOn ℂ (fun s : ℂ => ∏ n ∈ t, (1 + -(s * x n))) (ball 0 (‖s‖ + 1)) :=
        DifferentiableOn.fun_finsetProd fun n _ => by fun_prop
      exact h2) isOpen_ball
  have h3 : s ∈ ball (0 : ℂ) (‖s‖ + 1) := by rw [mem_ball_zero_iff]; linarith
  have h4 := h1.differentiableAt (isOpen_ball.mem_nhds h3)
  have h5 : det x = fun s => ∏' n, (1 + -(s * x n)) := funext fun s => det_eq x s
  rw [h5]; exact h4

/-- **The zeros of `D`** are the numbers `1/x n`. -/
theorem det_eq_zero_iff (h : Summable fun n => ‖x n‖) (s : ℂ) : det x s = 0 ↔ ∃ n, s * x n = 1 := by
  rw [det_eq]
  constructor
  · intro h1
    by_contra h2
    push Not at h2
    refine tprod_one_add_ne_zero_of_summable (f := fun n => -(s * x n)) (fun n h3 => h2 n ?_) (summable_smul h s) h1
    linear_combination -h3
  · rintro ⟨n, hn⟩
    exact tprod_of_exists_eq_zero ⟨n, by rw [hn]; ring⟩

/-- **The bound** `|D(s)| ≤ exp (|s| ∑ |x n|)`. -/
theorem norm_det_le (h : Summable fun n => ‖x n‖) (s : ℂ) : ‖det x s‖ ≤ Real.exp (‖s‖ * ∑' n, ‖x n‖) := by
  have h1 := (multipliable_det h s).hasProd.norm
  rw [← det_eq] at h1
  refine le_of_tendsto h1 (Eventually.of_forall fun t => ?_)
  have hbound : ∑ n ∈ t, ‖s‖ * ‖x n‖ ≤ ‖s‖ * ∑' n, ‖x n‖ := by
    rw [← tsum_mul_left]; exact (h.mul_left _).sum_le_tsum t fun n _ => by positivity
  calc ∏ n ∈ t, ‖1 + -(s * x n)‖ ≤ ∏ n ∈ t, Real.exp (‖s‖ * ‖x n‖) := Finset.prod_le_prod₀ (fun n _ => norm_nonneg _) fun n _ => by
        have h2 := norm_add_le (1 : ℂ) (-(s * x n))
        rw [norm_one, norm_neg, norm_mul] at h2
        linarith [Real.add_one_le_exp (‖s‖ * ‖x n‖)]
    _ = Real.exp (∑ n ∈ t, ‖s‖ * ‖x n‖) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 hbound

/-- **Eq. (3.11), second part**: the logarithmic derivative is the sum over the poles. -/
theorem logDeriv_det (h : Summable fun n => ‖x n‖) {s : ℂ} (hs : ∀ n, s * x n ≠ 1) :
    -logDeriv (det x) s = ∑' n, x n / (1 - s * x n) := by
  have h0 : ∀ n, 1 + -(s * x n) ≠ 0 := fun n h1 => hs n (by linear_combination -h1)
  have hder : ∀ n, logDeriv (fun s : ℂ => 1 + -(s * x n)) s = -(x n / (1 - s * x n)) := fun n => by
    have h1 : HasDerivAt (fun s : ℂ => 1 + -(s * x n)) (-(1 * x n)) s := (((hasDerivAt_id s).mul_const (x n)).fun_neg).const_add 1
    rw [logDeriv_apply, h1.deriv, one_mul, neg_div]
    congr 1
  have h5 : det x = fun s => ∏' n, (1 + -(s * x n)) := funext fun s => det_eq x s
  have hsm : Summable fun n => x n / (1 - s * x n) := by
    -- the denominators tend to one
    have h1 : Tendsto (fun n => 1 - s * x n) cofinite (𝓝 1) := by
      have h2 : Tendsto x cofinite (𝓝 0) := (h.of_norm).tendsto_cofinite_zero
      have h3 := (h2.const_mul s).const_sub 1
      rwa [mul_zero, sub_zero] at h3
    have h2 : ∀ᶠ n in cofinite, 1 / 2 ≤ ‖1 - s * x n‖ := by
      have h3 := h1.norm
      rw [norm_one] at h3
      exact h3.eventually (le_mem_nhds (by norm_num))
    refine Summable.of_norm_bounded_eventually (g := fun n => 2 * ‖x n‖) (h.mul_left 2) ?_
    filter_upwards [h2] with n hn
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (x n)]
  have h6 := logDeriv_tprod_eq_tsum (s := ball (0 : ℂ) (‖s‖ + 1)) isOpen_ball (x := s) (by rw [mem_ball_zero_iff]; linarith)
    (f := fun n s => 1 + -(s * x n)) h0 (fun n => by fun_prop) (by simp_rw [hder]; exact hsm.neg)
    ⟨_, hasProdLocallyUniformlyOn_det h _⟩ (tprod_one_add_ne_zero_of_summable h0 (summable_smul h s))
  rw [h5, h6]
  simp_rw [hder]
  rw [tsum_neg, neg_neg]

lemma norm_psum_le (h : Summable fun n => ‖x n‖) {ρ : ℝ} (hρ : ∀ n, ‖x n‖ ≤ ρ) (k : ℕ) : ‖psum x (k + 1)‖ ≤ (∑' n, ‖x n‖) * ρ ^ k := by
  rw [← tsum_mul_right]
  refine tsum_of_norm_bounded (h.mul_right _).hasSum fun n => ?_
  rw [norm_pow, pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hρ n) k) (norm_nonneg _)

/-- **Eq. (3.11), first part**: for small `s` the sum over the poles is the generating function of the power sums. -/
theorem gen_eq (h : Summable fun n => ‖x n‖) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ n, ‖x n‖ ≤ ρ) {s : ℂ} (hs : ‖s‖ * ρ < 1) :
    gen x s = ∑' n, x n / (1 - s * x n) := by
  have h1 : ∀ n, ‖s * x n‖ < 1 := fun n => by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hρ n) (norm_nonneg _)).trans_lt hs
  have h2 : ∀ n, x n / (1 - s * x n) = ∑' k : ℕ, x n * (s * x n) ^ k := fun n => by
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (h1 n), div_eq_mul_inv]
  simp_rw [h2]
  have h3 : Summable (Function.uncurry fun (n : κ) (k : ℕ) => x n * (s * x n) ^ k) := by
    refine Summable.of_norm_bounded (g := fun p : κ × ℕ => ‖x p.1‖ * (‖s‖ * ρ) ^ p.2) ?_ fun p => ?_
    · exact h.mul_of_nonneg (summable_geometric_of_lt_one (by positivity) hs) (fun _ => norm_nonneg _) fun k => by positivity
    · obtain ⟨n, k⟩ := p
      change ‖x n * (s * x n) ^ k‖ ≤ ‖x n‖ * (‖s‖ * ρ) ^ k
      rw [norm_mul, norm_pow, norm_mul]
      gcongr
      exact hρ n
  rw [← h3.tsum_comm]
  unfold gen psum
  refine tsum_congr fun k => ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun n => by rw [mul_pow, pow_succ]; ring

end SpectralDet

end

end

section

section

open Metric Set Filter Topology

namespace SpectralDet

variable {κ : Type*} {x : κ → ℂ}

/-- The differential equation `D' = -(∑ Z_k s^(k-1)) D` for small `s`. -/
lemma deriv_det (h : Summable fun n => ‖x n‖) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ n, ‖x n‖ ≤ ρ) {s : ℂ} (hs : ‖s‖ * ρ < 1) :
    deriv (det x) s = -(gen x s) * det x s := by
  have h1 : ∀ n, s * x n ≠ 1 := fun n h2 => by
    have h3 := congrArg norm h2
    rw [norm_mul, norm_one] at h3
    have h4 := mul_le_mul_of_nonneg_left (hρ n) (norm_nonneg s)
    linarith
  have h2 := logDeriv_det h h1
  have h3 : det x s ≠ 0 := fun h4 => by
    obtain ⟨n, hn⟩ := (det_eq_zero_iff h s).1 h4
    exact h1 n hn
  rw [← gen_eq h hρ0 hρ hs, logDeriv_apply] at h2
  rw [← h2, neg_neg, div_mul_cancel₀ _ h3]

/-- The generating function is analytic in the disc in which its series converges. -/
lemma differentiableOn_gen {K q : ℝ} (hq : 0 < q) (hK : ∀ k : ℕ, ‖psum x (k + 1)‖ ≤ K * q ^ k) : DifferentiableOn ℂ (gen x) (ball 0 (1 / q)) := by
  intro s hs
  rw [mem_ball_zero_iff, lt_div_iff₀ hq] at hs
  obtain ⟨r, hr1, hr2⟩ := exists_between hs
  have hr0 : 0 ≤ r := (mul_nonneg (norm_nonneg s) hq.le).trans hr1.le
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have hsum : Summable fun k : ℕ => K * r ^ k := (summable_geometric_of_lt_one hr0 hr2).mul_left K
  have h1 : DifferentiableOn ℂ (gen x) (ball 0 (r / q)) := by
    unfold gen
    refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun k => by fun_prop) isOpen_ball fun k w hw => ?_
    rw [mem_ball_zero_iff, lt_div_iff₀ hq] at hw
    rw [norm_mul, norm_pow]
    calc ‖psum x (k + 1)‖ * ‖w‖ ^ k ≤ K * q ^ k * ‖w‖ ^ k := mul_le_mul_of_nonneg_right (hK k) (by positivity)
      _ = K * (‖w‖ * q) ^ k := by rw [mul_pow]; ring
      _ ≤ K * r ^ k := by gcongr
  have h2 : s ∈ ball (0 : ℂ) (r / q) := by rw [mem_ball_zero_iff, lt_div_iff₀ hq]; exact hr1
  exact (h1.differentiableAt (isOpen_ball.mem_nhds h2)).differentiableWithinAt

/-- **The poles of the series (3.11) cannot cancel.** If `|Z_(k+1)| ≤ K q^k`, so that the series `∑ Z_k s^(k-1)` converges for `|s| < 1/q`, then `|x n| ≤ q` for all `n`. In other words, the radius of convergence of the series
is the smallest `1/|x n|`. In the disc of convergence `D' = -(∑ Z_k s^(k-1)) D`, hence `D(s) = exp (-∑ Z_k s^k/k)`, and `D` has no zeros there. -/
theorem norm_le_of_powerSum_le (h : Summable fun n => ‖x n‖) {K q : ℝ} (hq : 0 < q) (hK : ∀ k : ℕ, ‖psum x (k + 1)‖ ≤ K * q ^ k) (n : κ) : ‖x n‖ ≤ q := by
  by_contra hcon
  push Not at hcon
  have hxn : 0 < ‖x n‖ := hq.trans hcon
  have hx0 : x n ≠ 0 := norm_pos_iff.1 hxn
  have h0q : (0 : ℂ) ∈ ball (0 : ℂ) (1 / q) := mem_ball_self (by positivity)
  have hs₁ : (x n)⁻¹ ∈ ball (0 : ℂ) (1 / q) := by
    rw [mem_ball_zero_iff, norm_inv, ← one_div]
    exact one_div_lt_one_div_of_lt hq hcon
  have hgen := differentiableOn_gen (x := x) hq hK
  have hdet := differentiable_det h
  -- the differential equation holds in the whole disc
  have hode : EqOn (fun s => deriv (det x) s + gen x s * det x s) (fun _ => 0) (ball 0 (1 / q)) := by
    have hd : DifferentiableOn ℂ (fun s => deriv (det x) s + gen x s * det x s) (ball 0 (1 / q)) :=
      (hdet.differentiableOn.deriv isOpen_ball).add (hgen.mul hdet.differentiableOn)
    refine (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const) (convex_ball _ _).isPreconnected h0q ?_
    set ρ : ℝ := ∑' m, ‖x m‖ with hρ
    have hρ0 : 0 ≤ ρ := tsum_nonneg fun _ => norm_nonneg _
    have hρ1 : ∀ m, ‖x m‖ ≤ ρ := fun m => h.le_tsum m fun _ _ => norm_nonneg _
    filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < 1 / (ρ + 1) by positivity)] with s hs
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hs
    have h1 : ‖s‖ * ρ < 1 := by nlinarith [norm_nonneg s]
    rw [deriv_det h hρ0 hρ1 h1]; ring
  -- so `D exp (∫ gen)` is constant
  obtain ⟨H, hH⟩ := hgen.isExactOn_ball
  have hF : ∀ s ∈ ball (0 : ℂ) (1 / q), HasDerivAt (fun s => det x s * Complex.exp (H s)) 0 s := fun s hs => by
    have h1 := (hdet s).hasDerivAt.mul (hH s hs).cexp
    refine h1.congr_deriv ?_
    have h2 := hode hs
    beta_reduce at h2
    linear_combination Complex.exp (H s) * h2
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) (1 / q)).isPreconnected
    (fun s hs => (hF s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hF s hs).deriv) hs₁ h0q
  beta_reduce at hconst
  rw [(det_eq_zero_iff h _).2 ⟨n, inv_mul_cancel₀ hx0⟩, zero_mul, det_at_zero, one_mul] at hconst
  exact Complex.exp_ne_zero _ hconst.symm

/-- The same for the exponents beyond some `k₀`. -/
theorem norm_le_of_eventually_le (h : Summable fun n => ‖x n‖) {q : ℝ} (hq : 0 < q) (hK : ∀ᶠ k : ℕ in atTop, ‖psum x k‖ ≤ q ^ k) (n : κ) : ‖x n‖ ≤ q := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hK
  -- the first terms change the constant only
  set K : ℝ := q + ∑ k ∈ Finset.range k₀, ‖psum x (k + 1)‖ / q ^ k with hKd
  refine norm_le_of_powerSum_le h (K := K) hq (fun k => ?_) n
  have hnn : ∀ k ∈ Finset.range k₀, 0 ≤ ‖psum x (k + 1)‖ / q ^ k := fun k _ => by positivity
  rcases lt_or_ge k k₀ with h1 | h1
  · have h2 := Finset.single_le_sum hnn (Finset.mem_range.2 h1)
    have h3 : ‖psum x (k + 1)‖ / q ^ k ≤ K := by rw [hKd]; linarith
    rwa [div_le_iff₀ (by positivity)] at h3
  · refine (hk₀ (k + 1) (by omega)).trans ?_
    rw [pow_succ, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hKd]; linarith [Finset.sum_nonneg hnn]

/-- **No cancellation**: if some `|x n|` is larger than `q`, then `|Z_k| > q^k` for arbitrarily large `k`. -/
theorem frequently_lt_powerSum (h : Summable fun n => ‖x n‖) {q : ℝ} (hq : 0 < q) {n : κ} (hn : q < ‖x n‖) : ∃ᶠ k : ℕ in atTop, q ^ k < ‖psum x k‖ := by
  intro h1
  refine absurd (norm_le_of_eventually_le h hq (h1.mono fun k hk => not_lt.1 hk) n) (not_le.2 hn)

end SpectralDet

end

end

section

section

open Metric Set Filter Topology

namespace SpectralDet

/-! ### The determinant as a function of a parameter -/

section Taylor

variable {κ : Type*} {x : κ → ℂ}

/-- The Taylor coefficients of the generating function are the power sums. -/
lemma iteratedDeriv_gen (h : Summable fun n => ‖x n‖) (m : ℕ) : iteratedDeriv m (gen x) 0 = (m.factorial : ℂ) * psum x (m + 1) := by
  set ρ : ℝ := (∑' n, ‖x n‖) + 1 with hρ
  have hρ0 : 0 < ρ := by
    have h7 : 0 ≤ ∑' n, ‖x n‖ := tsum_nonneg fun _ => norm_nonneg _
    linarith
  have hρ1 : ∀ n, ‖x n‖ ≤ ρ := fun n => by have := h.le_tsum n fun _ _ => norm_nonneg _; linarith
  have hK := norm_psum_le h hρ1
  have hd := differentiableOn_gen (x := x) hρ0 hK
  have h0 : ball (0 : ℂ) (1 / ρ) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by positivity)
  have han : AnalyticAt ℂ (gen x) 0 := hd.analyticAt h0
  have h1 := han.hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (gen x) (FormalMultilinearSeries.ofScalars ℂ fun k => psum x (k + 1)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h0] with s hs
    rw [zero_add]
    rw [mem_ball_zero_iff, lt_div_iff₀ hρ0] at hs
    have h3 : Summable fun k : ℕ => psum x (k + 1) * s ^ k := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => (∑' n, ‖x n‖) * (‖s‖ * ρ) ^ k) ((summable_geometric_of_lt_one (by positivity) hs).mul_left _) fun k => ?_
      rw [norm_mul, norm_pow, mul_pow]
      calc ‖psum x (k + 1)‖ * ‖s‖ ^ k ≤ (∑' n, ‖x n‖) * ρ ^ k * ‖s‖ ^ k := mul_le_mul_of_nonneg_right (hK k) (by positivity)
        _ = _ := by ring
    have h4 := h3.hasSum
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    refine h4.congr_fun fun k => ?_
    ring
  have h3 := h1.eq_formalMultilinearSeries h2
  have h4 := congrArg (fun p => FormalMultilinearSeries.coeff p m) h3
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h4
  have h5 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [div_eq_iff h5] at h4
  rw [h4, mul_comm]

/-- **The Taylor coefficients of `D` are polynomials in the power sums**: a recursion. -/
lemma iteratedDeriv_det_succ (h : Summable fun n => ‖x n‖) (m : ℕ) : iteratedDeriv (m + 1) (det x) 0 =
    -∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * ((i.factorial : ℂ) * psum x (i + 1)) * iteratedDeriv (m - i) (det x) 0 := by
  set ρ : ℝ := (∑' n, ‖x n‖) + 1 with hρ
  have hρ0 : 0 < ρ := by
    have h7 : 0 ≤ ∑' n, ‖x n‖ := tsum_nonneg fun _ => norm_nonneg _
    linarith
  have hρ1 : ∀ n, ‖x n‖ ≤ ρ := fun n => by have := h.le_tsum n fun _ _ => norm_nonneg _; linarith
  have h0 : ball (0 : ℂ) (1 / ρ) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by positivity)
  have hd := differentiableOn_gen (x := x) hρ0 (norm_psum_le h hρ1)
  have h1 : deriv (det x) =ᶠ[𝓝 0] fun s => -(gen x s * det x s) := by
    filter_upwards [h0] with s hs
    rw [mem_ball_zero_iff, lt_div_iff₀ hρ0] at hs
    rw [deriv_det h hρ0.le hρ1 hs, neg_mul]
  have hg : ContDiffAt ℂ m (gen x) 0 := (hd.analyticAt h0).contDiffAt
  have hD : ContDiffAt ℂ m (det x) 0 := ((differentiable_det h).analyticAt 0).contDiffAt
  rw [iteratedDeriv_succ', h1.iteratedDeriv_eq, iteratedDeriv_fun_neg, iteratedDeriv_fun_mul hg hD]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_gen h]

end Taylor

section Parameter

variable {κ : ℂ → Type*} {x : ∀ l, κ l → ℂ} {U : Set ℂ} {C : ℝ}

/-- The Taylor coefficients of `D` are analytic functions of the parameter if the power sums are. -/
lemma differentiableOn_coeff (h : ∀ l ∈ U, Summable fun n => ‖x l n‖) (hp : ∀ k : ℕ, 1 ≤ k → DifferentiableOn ℂ (fun l => psum (x l) k) U) (m : ℕ) :
    DifferentiableOn ℂ (fun l => iteratedDeriv m (det (x l)) 0) U := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      simp only [iteratedDeriv_zero, det_at_zero]
      exact differentiableOn_const 1
    | succ m =>
      have h1 : DifferentiableOn ℂ (fun l => -∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * ((i.factorial : ℂ) * psum (x l) (i + 1)) * iteratedDeriv (m - i) (det (x l)) 0) U := by
        refine (DifferentiableOn.fun_sum fun i hi => ?_).fun_neg
        have h2 := Finset.mem_range.1 hi
        exact (((hp (i + 1) (by omega)).const_mul _).const_mul _).mul (ih (m - i) (by omega))
      exact h1.congr fun l hl => iteratedDeriv_det_succ (h l hl) m

/-- **`D(s, λ)` is analytic in the parameter `λ`** for every `s`, if the power sums are analytic and `∑ |x n|` is locally bounded. -/
theorem differentiableOn_det_param (hU : IsOpen U) (h : ∀ l ∈ U, Summable fun n => ‖x l n‖) (hC : ∀ l ∈ U, ∑' n, ‖x l n‖ ≤ C)
    (hp : ∀ k : ℕ, 1 ≤ k → DifferentiableOn ℂ (fun l => psum (x l) k) U) (s : ℂ) : DifferentiableOn ℂ (fun l => det (x l) s) U := by
  set R : ℝ := 2 * (‖s‖ + 1) with hR
  have hR0 : 0 < R := by positivity
  have hsR : ‖s‖ / R ≤ 1 / 2 := by rw [div_le_iff₀ hR0]; linarith
  have h1 : ∀ l, det (x l) s = ∑' m : ℕ, (m.factorial : ℂ)⁻¹ * iteratedDeriv m (det (x l)) 0 * s ^ m ∨ l ∉ U := fun l => by
    by_cases hl : l ∈ U
    · left
      have h2 := Complex.taylorSeries_eq_of_entire' 0 s (differentiable_det (h l hl))
      rw [← h2]
      exact tsum_congr fun m => by rw [sub_zero]
    · exact Or.inr hl
  have h2 : DifferentiableOn ℂ (fun l => ∑' m : ℕ, (m.factorial : ℂ)⁻¹ * iteratedDeriv m (det (x l)) 0 * s ^ m) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun m : ℕ => Real.exp (R * C) * (1 / 2) ^ m)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (fun m => ?_) hU fun m l hl => ?_
    · exact ((differentiableOn_coeff h hp m).const_mul _).mul_const _
    · have h3 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := R) (C := Real.exp (R * C)) m hR0 (differentiable_det (h l hl)).diffContOnCl fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz
        refine (norm_det_le (h l hl) z).trans (Real.exp_le_exp.2 ?_)
        rw [hz]; exact mul_le_mul_of_nonneg_left (hC l hl) hR0.le
      have h4 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      calc (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m (det (x l)) 0‖ * ‖s‖ ^ m ≤ (m.factorial : ℝ)⁻¹ * (m.factorial * Real.exp (R * C) / R ^ m) * ‖s‖ ^ m := by gcongr
        _ = Real.exp (R * C) * (‖s‖ / R) ^ m := by rw [div_pow]; field_simp
        _ ≤ _ := by gcongr
  exact h2.congr fun l hl => by
    rcases h1 l with h3 | h3
    · exact h3
    · exact absurd hl h3

end Parameter

end SpectralDet

end

end

section

section

open Metric Set Filter Topology
open scoped ContDiff

namespace SpectralDet

/-! ### Simple zeros are analytic functions of the parameter -/

section Implicit

/-- Cauchy's estimate: a bounded analytic function has a bounded derivative and is Lipschitz in the disc of half the radius. -/
lemma lipschitz_half {f : ℂ → ℂ} {c : ℂ} {r C : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r)) (hC : ∀ z ∈ ball c r, ‖f z‖ ≤ C) :
    (∀ z ∈ ball c (r / 2), ‖deriv f z‖ ≤ 4 * C / r) ∧ ∀ z ∈ ball c (r / 2), ∀ w ∈ ball c (r / 2), ‖f z - f w‖ ≤ 4 * C / r * ‖z - w‖ := by
  have h1 : ∀ z ∈ ball c (r / 2), ‖deriv f z‖ ≤ 4 * C / r := fun z hz => by
    have hsub : closedBall z (r / 4) ⊆ ball c r := fun w hw => by
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at hw
      linarith [dist_triangle w z c]
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := f) (c := z) (R := r / 4) (C := C) (by positivity)
      ((hf.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl) fun w hw => hC w (hsub (sphere_subset_closedBall hw))
    refine h2.trans (le_of_eq ?_)
    field_simp
  have hsub2 : ball c (r / 2) ⊆ ball c r := ball_subset_ball (by linarith)
  refine ⟨h1, fun z hz w hw => ?_⟩
  exact (convex_ball c (r / 2)).norm_image_sub_le_of_norm_deriv_le (fun v hv => (hf.differentiableAt (isOpen_ball.mem_nhds (hsub2 hv)))) h1 hw hz

variable {F : ℂ → ℂ → ℂ} {l₀ s₀ : ℂ} {r C : ℝ}

/-- The derivative with respect to the first variable is continuous if `F` is bounded and analytic in each variable. -/
lemma continuousOn_partial (hr : 0 < r) (h1 : ∀ s ∈ ball s₀ r, DifferentiableOn ℂ (fun l => F l s) (ball l₀ r)) (h2 : ∀ l ∈ ball l₀ r, DifferentiableOn ℂ (F l) (ball s₀ r))
    (hC : ∀ l ∈ ball l₀ r, ∀ s ∈ ball s₀ r, ‖F l s‖ ≤ C) : ContinuousOn (fun v : ℂ × ℂ => deriv (fun l => F l v.2) v.1) (ball l₀ (r / 4) ×ˢ ball s₀ (r / 4)) := by
  have hl₀ : l₀ ∈ ball l₀ r := mem_ball_self hr
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC l₀ hl₀ s₀ (mem_ball_self hr))
  have k2 : ball l₀ (r / 2) ⊆ ball l₀ r := ball_subset_ball (by linarith)
  have k2' : ball s₀ (r / 2) ⊆ ball s₀ r := ball_subset_ball (by linarith)
  have k4 : ball l₀ (r / 4) ⊆ ball l₀ (r / 2) := ball_subset_ball (by linarith)
  have k4' : ball s₀ (r / 4) ⊆ ball s₀ (r / 2) := ball_subset_ball (by linarith)
  -- Lipschitz in the second variable
  have h3 : ∀ l ∈ ball l₀ (r / 2), ∀ s ∈ ball s₀ (r / 2), ∀ s' ∈ ball s₀ (r / 2), ‖deriv (fun l => F l s) l - deriv (fun l => F l s') l‖ ≤ 4 * (4 * C / r * ‖s - s'‖) / r := fun l hl s hs s' hs' => by
    have h4 := (lipschitz_half (f := fun l => F l s - F l s') hr ((h1 s (k2' hs)).sub (h1 s' (k2' hs'))) (C := 4 * C / r * ‖s - s'‖) fun z hz =>
      (lipschitz_half hr (h2 z hz) (hC z hz)).2 s hs s' hs').1 l hl
    rwa [deriv_fun_sub ((h1 s (k2' hs)).differentiableAt (isOpen_ball.mem_nhds (k2 hl))) ((h1 s' (k2' hs')).differentiableAt (isOpen_ball.mem_nhds (k2 hl)))] at h4
  -- Lipschitz in the first variable
  have h4 : ∀ s ∈ ball s₀ (r / 2), ∀ l ∈ ball l₀ (r / 2 / 2), ∀ l' ∈ ball l₀ (r / 2 / 2), ‖deriv (fun l => F l s) l - deriv (fun l => F l s) l'‖ ≤ 4 * (4 * C / r) / (r / 2) * ‖l - l'‖ :=
    fun s hs => (lipschitz_half (f := deriv fun l => F l s) (by linarith) (((h1 s (k2' hs)).deriv isOpen_ball).mono k2)
      (lipschitz_half hr (h1 s (k2' hs)) fun z hz => hC z hz s (k2' hs)).1).2
  rintro ⟨l, s⟩ ⟨hl, hs⟩
  have hl' : l ∈ ball l₀ (r / 4) := hl
  have hs' : s ∈ ball s₀ (r / 4) := hs
  set K : ℝ := 4 * (4 * C / r) / r + 4 * (4 * C / r) / (r / 2) with hK
  have hK0 : 0 ≤ K := by positivity
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h5 : Tendsto (fun v : ℂ × ℂ => K * (‖v.2 - s‖ + ‖v.1 - l‖)) (𝓝[ball l₀ (r / 4) ×ˢ ball s₀ (r / 4)] (l, s)) (𝓝 0) := by
    have h6 : Continuous fun v : ℂ × ℂ => K * (‖v.2 - s‖ + ‖v.1 - l‖) := by fun_prop
    have h7 := h6.tendsto (l, s)
    simp only [sub_self, norm_zero, add_zero, mul_zero] at h7
    exact h7.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun v => norm_nonneg _) ?_ h5
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv1 : v.1 ∈ ball l₀ (r / 4) := hv.1
  have hv2 : v.2 ∈ ball s₀ (r / 4) := hv.2
  have e1 := h3 v.1 (k4 hv1) v.2 (k4' hv2) s (k4' hs')
  have h24 : r / 2 / 2 = r / 4 := by ring
  have e2 := h4 s (k4' hs') v.1 (by rw [h24]; exact hv1) l (by rw [h24]; exact hl')
  have e3 := norm_add_le (deriv (fun l => F l v.2) v.1 - deriv (fun l => F l s) v.1) (deriv (fun l => F l s) v.1 - deriv (fun l => F l s) l)
  rw [sub_add_sub_cancel] at e3
  refine (e3.trans (add_le_add e1 e2)).trans ?_
  have e4 : 0 ≤ 4 * (4 * C / r) / r := by positivity
  have e5 : 0 ≤ 4 * (4 * C / r) / (r / 2) := by positivity
  have e6 : 4 * (4 * C / r * ‖v.2 - s‖) / r = 4 * (4 * C / r) / r * ‖v.2 - s‖ := by ring
  rw [e6, hK]
  nlinarith [norm_nonneg (v.2 - s), norm_nonneg (v.1 - l), mul_nonneg e4 (norm_nonneg (v.1 - l)), mul_nonneg e5 (norm_nonneg (v.2 - s))]

/-- The derivative with respect to the second variable is continuous as well. -/
lemma continuousOn_partial' (hr : 0 < r) (h1 : ∀ s ∈ ball s₀ r, DifferentiableOn ℂ (fun l => F l s) (ball l₀ r)) (h2 : ∀ l ∈ ball l₀ r, DifferentiableOn ℂ (F l) (ball s₀ r))
    (hC : ∀ l ∈ ball l₀ r, ∀ s ∈ ball s₀ r, ‖F l s‖ ≤ C) : ContinuousOn (fun v : ℂ × ℂ => deriv (F v.1) v.2) (ball l₀ (r / 4) ×ˢ ball s₀ (r / 4)) := by
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ → ℂ, ∀ w, G w = deriv (F w.2) w.1 := ⟨_, fun _ => rfl⟩
  have c3 : ContinuousOn G (ball s₀ (r / 4) ×ˢ ball l₀ (r / 4)) :=
    (continuousOn_partial (F := fun s l => F l s) (l₀ := s₀) (s₀ := l₀) hr h2 h1 fun s hs l hl => hC l hl s hs).congr fun w _ => hG w
  have c4 : ContinuousOn (fun v : ℂ × ℂ => G (v.2, v.1)) (ball l₀ (r / 4) ×ˢ ball s₀ (r / 4)) :=
    ContinuousOn.comp c3 (by fun_prop) fun v hv => ⟨hv.2, hv.1⟩
  exact c4.congr fun v _ => (hG (v.2, v.1)).symm

/-- The derivative of a function of two variables with continuous partial derivatives. -/
lemma hasFDerivAt_two {a b : ℂ × ℂ → ℂ} {W : Set (ℂ × ℂ)} (hW : IsOpen W) (ha : ContinuousOn a W) (hb : ContinuousOn b W) (d1 : ∀ v ∈ W, HasDerivAt (fun l => F l v.2) (a v) v.1)
    (d2 : ∀ v ∈ W, HasDerivAt (F v.1) (b v) v.2) {v : ℂ × ℂ} (hv : v ∈ W) :
    HasFDerivAt (fun v : ℂ × ℂ => F v.1 v.2) (a v • ContinuousLinearMap.fst ℂ ℂ ℂ + b v • ContinuousLinearMap.snd ℂ ℂ ℂ) v := by
  have ca : ContinuousAt (fun w : ℂ × ℂ => ContinuousLinearMap.toSpanSingleton ℂ (a w)) v :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := ℂ)).continuous.continuousAt.comp (ha.continuousAt (hW.mem_nhds hv))
  have cb : ContinuousAt (fun w : ℂ × ℂ => ContinuousLinearMap.toSpanSingleton ℂ (b w)) v :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := ℂ)).continuous.continuousAt.comp (hb.continuousAt (hW.mem_nhds hv))
  have h3 := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℂ) (u := v) (f := F) (f₁ := fun l s => ContinuousLinearMap.toSpanSingleton ℂ (a (l, s)))
      (f₂ := fun l s => ContinuousLinearMap.toSpanSingleton ℂ (b (l, s))) (by
        filter_upwards [hW.mem_nhds hv] with w hw using (d1 w hw).hasFDerivAt) (by
        filter_upwards [hW.mem_nhds hv] with w hw using (d2 w hw).hasFDerivAt) ca cb
  refine h3.hasFDerivAt.congr_fderiv ?_
  ext <;> simp [Function.HasUncurry.uncurry]

/-- **A bounded function that is analytic in each of two variables is continuously differentiable.** -/
lemma contDiffAt_two (hr : 0 < r) (h1 : ∀ s ∈ ball s₀ r, DifferentiableOn ℂ (fun l => F l s) (ball l₀ r)) (h2 : ∀ l ∈ ball l₀ r, DifferentiableOn ℂ (F l) (ball s₀ r))
    (hC : ∀ l ∈ ball l₀ r, ∀ s ∈ ball s₀ r, ‖F l s‖ ≤ C) : ContDiffAt ℂ 1 (fun v : ℂ × ℂ => F v.1 v.2) (l₀, s₀) ∧
    HasFDerivAt (fun v : ℂ × ℂ => F v.1 v.2) (deriv (fun l => F l s₀) l₀ • ContinuousLinearMap.fst ℂ ℂ ℂ + deriv (F l₀) s₀ • ContinuousLinearMap.snd ℂ ℂ ℂ) (l₀, s₀) := by
  have c1 := continuousOn_partial hr h1 h2 hC
  have c2 := continuousOn_partial' hr h1 h2 hC
  have k4 : ball l₀ (r / 4) ⊆ ball l₀ r := ball_subset_ball (by linarith)
  have k4' : ball s₀ (r / 4) ⊆ ball s₀ r := ball_subset_ball (by linarith)
  have hopen : IsOpen (ball l₀ (r / 4) ×ˢ ball s₀ (r / 4)) := isOpen_ball.prod isOpen_ball
  have hmem : (l₀, s₀) ∈ ball l₀ (r / 4) ×ˢ ball s₀ (r / 4) := ⟨mem_ball_self (by positivity), mem_ball_self (by positivity)⟩
  obtain ⟨a, ha⟩ : ∃ a : ℂ × ℂ → ℂ, ∀ v, a v = deriv (fun l => F l v.2) v.1 := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ × ℂ → ℂ, ∀ v, b v = deriv (F v.1) v.2 := ⟨_, fun _ => rfl⟩
  have c1' : ContinuousOn a (ball l₀ (r / 4) ×ˢ ball s₀ (r / 4)) := c1.congr fun v _ => ha v
  have c2' : ContinuousOn b (ball l₀ (r / 4) ×ˢ ball s₀ (r / 4)) := c2.congr fun v _ => hb v
  have hder : ∀ v ∈ ball l₀ (r / 4) ×ˢ ball s₀ (r / 4), HasFDerivAt (fun v : ℂ × ℂ => F v.1 v.2) (a v • ContinuousLinearMap.fst ℂ ℂ ℂ + b v • ContinuousLinearMap.snd ℂ ℂ ℂ) v :=
    fun v hv => hasFDerivAt_two hopen c1' c2' (fun w hw => by
      rw [ha]; exact ((h1 w.2 (k4' hw.2)).differentiableAt (isOpen_ball.mem_nhds (k4 hw.1))).hasDerivAt) (fun w hw => by
      rw [hb]; exact ((h2 w.1 (k4 hw.1)).differentiableAt (isOpen_ball.mem_nhds (k4' hw.2))).hasDerivAt) hv
  refine ⟨contDiffAt_one_iff.2 ⟨fun v => a v • ContinuousLinearMap.fst ℂ ℂ ℂ + b v • ContinuousLinearMap.snd ℂ ℂ ℂ, _, hopen.mem_nhds hmem, ?_, hder⟩, ?_⟩
  · exact (c1'.smul continuousOn_const).add (c2'.smul continuousOn_const)
  · have h3 := hder _ hmem
    rw [ha, hb] at h3
    exact h3

end Implicit

end SpectralDet

end

end

section

section

open Metric Set Filter Topology
open scoped ContDiff

namespace SpectralDet

section Zeros

/-- **The implicit function of a simple zero.** `F(l, s)` is bounded near `(l₀, s₀)` and analytic in each variable, and `∂F/∂s ≠ 0` at this point. Then the solutions of `F(l, s) = F(l₀, s₀)` near the point are the graph of an analytic function
`s = g(l)`. -/
theorem exists_implicit {F : ℂ → ℂ → ℂ} {l₀ s₀ : ℂ} {r C : ℝ} (hr : 0 < r) (h1 : ∀ s ∈ ball s₀ r, DifferentiableOn ℂ (fun l => F l s) (ball l₀ r)) (h2 : ∀ l ∈ ball l₀ r, DifferentiableOn ℂ (F l) (ball s₀ r))
    (hC : ∀ l ∈ ball l₀ r, ∀ s ∈ ball s₀ r, ‖F l s‖ ≤ C) (hne : deriv (F l₀) s₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g l₀ ∧ g l₀ = s₀ ∧ ∀ᶠ v : ℂ × ℂ in 𝓝 (l₀, s₀), F v.1 v.2 = F l₀ s₀ ↔ g v.1 = v.2 := by
  obtain ⟨k1, k2⟩ := contDiffAt_two hr h1 h2 hC
  have hinv : (fderiv ℂ (fun v : ℂ × ℂ => F v.1 v.2) (l₀, s₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hne), ?_⟩
    rw [k2.fderiv]
    ext
    simp
  have hn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  refine ⟨k1.implicitFunction hn hinv, ?_, k1.implicitFunction_apply_self hn hinv, k1.eventually_apply_eq_iff_implicitFunction hn hinv⟩
  have h3 := k1.contDiffAt_implicitFunction hn hinv
  have h4 : ∀ᶠ l in 𝓝 l₀, DifferentiableAt ℂ (k1.implicitFunction hn hinv) l := by
    filter_upwards [h3.eventually (by simp)] with l hl using hl.differentiableAt hn
  exact Complex.analyticAt_iff_eventually_differentiableAt.2 h4

variable {κ : Type*}

/-- A number that occurs once in the sequence gives a simple zero of `D`. -/
theorem deriv_det_ne_zero {x : κ → ℂ} (h : Summable fun n => ‖x n‖) {n₀ : κ} {s₀ : ℂ} (hs : s₀ * x n₀ = 1) (hu : ∀ n, n ≠ n₀ → s₀ * x n ≠ 1) : deriv (det x) s₀ ≠ 0 := by
  classical
  set y : κ → ℂ := fun n => if n = n₀ then 0 else x n with hy
  have hyx : ∀ n, ‖y n‖ ≤ ‖x n‖ := fun n => by
    rw [hy]; beta_reduce
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_refl _
  have hys : Summable fun n => ‖y n‖ := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hyx h
  -- the other factors
  have h1 : ∀ s, det x s = (1 - s * x n₀) * det y s := fun s => by
    have h2 : Multipliable (Function.update (fun n => 1 + -(s * x n)) n₀ 1) := by
      refine (multipliable_det hys s).congr fun n => ?_
      by_cases hn : n = n₀
      · rw [hn, Function.update_self, hy]; simp
      · rw [Function.update_of_ne hn, hy]; simp [hn]
    rw [det_eq, det_eq, Multipliable.tprod_eq_mul_tprod_ite' n₀ h2]
    congr 1
    refine tprod_congr fun n => ?_
    by_cases hn : n = n₀
    · simp [hy, hn]
    · simp [hy, hn]
  have h2 : det y s₀ ≠ 0 := fun h3 => by
    obtain ⟨n, hn⟩ := (det_eq_zero_iff hys s₀).1 h3
    by_cases hnn : n = n₀
    · rw [hnn, hy] at hn; simp at hn
    · refine hu n hnn ?_
      rw [hy] at hn; simpa [hnn] using hn
  have h3 : x n₀ ≠ 0 := fun h4 => by rw [h4, mul_zero] at hs; exact zero_ne_one hs
  have h4 : HasDerivAt (det x) (-(1 * x n₀) * det y s₀ + (1 - s₀ * x n₀) * deriv (det y) s₀) s₀ := by
    have h5 := (((hasDerivAt_id s₀).mul_const (x n₀)).const_sub 1).mul (differentiable_det hys s₀).hasDerivAt
    exact h5.congr_of_eventuallyEq (Eventually.of_forall h1)
  rw [h4.deriv, hs, sub_self, zero_mul, add_zero, one_mul]
  exact mul_ne_zero (neg_ne_zero.2 h3) h2

/-- **A level that occurs once is an analytic function of the parameter.** For every `λ` in the open set `U` the numbers `x λ n` satisfy `∑ |x λ n| ≤ C`, and their power sums are analytic functions of `λ`. If `ν = x l₀ n₀ ≠ 0` occurs only once at
`l₀`, there is an analytic function `g` with `g l₀ = ν` such that near `(l₀, ν)` a number `w` is one of the `x λ n` if and only if `w = g λ`. -/
theorem level_continues {κ : ℂ → Type*} {x : ∀ l, κ l → ℂ} {U : Set ℂ} {C : ℝ} (hU : IsOpen U) (h : ∀ l ∈ U, Summable fun n => ‖x l n‖) (hC : ∀ l ∈ U, ∑' n, ‖x l n‖ ≤ C)
    (hp : ∀ k : ℕ, 1 ≤ k → DifferentiableOn ℂ (fun l => psum (x l) k) U) {l₀ : ℂ} (hl₀ : l₀ ∈ U) {n₀ : κ l₀} (hν : x l₀ n₀ ≠ 0) (hu : ∀ n, n ≠ n₀ → x l₀ n ≠ x l₀ n₀) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g l₀ ∧ g l₀ = x l₀ n₀ ∧ ∀ᶠ v : ℂ × ℂ in 𝓝 (l₀, x l₀ n₀), (∃ n, x v.1 n = v.2) ↔ g v.1 = v.2 := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU l₀ hl₀
  set ν := x l₀ n₀ with hνd
  set s₀ : ℂ := ν⁻¹ with hs₀
  have hs₀0 : s₀ ≠ 0 := inv_ne_zero hν
  have hC0 : 0 ≤ C := (tsum_nonneg fun _ => norm_nonneg _).trans (hC l₀ hl₀)
  have hdp := differentiableOn_det_param hU h hC hp
  have hzero : det (x l₀) s₀ = 0 := (det_eq_zero_iff (h l₀ hl₀) s₀).2 ⟨n₀, inv_mul_cancel₀ hν⟩
  have hne : deriv (det (x l₀)) s₀ ≠ 0 := deriv_det_ne_zero (h l₀ hl₀) (inv_mul_cancel₀ hν) fun n hn h1 => hu n hn (by
    rw [hs₀, inv_mul_eq_one₀ hν] at h1; exact h1.symm)
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_implicit (F := fun l s => det (x l) s) (l₀ := l₀) (s₀ := s₀) (r := r) (C := Real.exp ((‖s₀‖ + r) * C)) hr
    (fun s _ => (hdp s).mono hrU) (fun l hl => (differentiable_det (h l (hrU hl))).differentiableOn) (fun l hl s hs => by
      refine (norm_det_le (h l (hrU hl)) s).trans (Real.exp_le_exp.2 ?_)
      have h1 : ‖s‖ ≤ ‖s₀‖ + r := by
        have h2 := norm_le_norm_add_norm_sub' s s₀
        rw [mem_ball, dist_eq_norm] at hs; linarith
      exact mul_le_mul h1 (hC l (hrU hl)) (tsum_nonneg fun _ => norm_nonneg _) (by positivity)) hne
  rw [hzero] at hg3
  refine ⟨fun l => (g l)⁻¹, hg1.inv (by rw [hg2]; exact hs₀0), by beta_reduce; rw [hg2, hs₀, inv_inv], ?_⟩
  have h1 : Tendsto (fun v : ℂ × ℂ => (v.1, v.2⁻¹)) (𝓝 (l₀, ν)) (𝓝 (l₀, s₀)) := by
    refine ((continuous_fst.tendsto (l₀, ν)).prodMk_nhds ?_)
    exact (continuousAt_inv₀ hν).tendsto.comp (continuous_snd.tendsto (l₀, ν))
  have h2 : ∀ᶠ v : ℂ × ℂ in 𝓝 (l₀, ν), v.2 ≠ 0 := (continuous_snd.tendsto (l₀, ν)).eventually (isOpen_ne.mem_nhds hν)
  have h3 : ∀ᶠ v : ℂ × ℂ in 𝓝 (l₀, ν), v.1 ∈ U := (continuous_fst.tendsto (l₀, ν)).eventually (hU.mem_nhds hl₀)
  filter_upwards [h1.eventually hg3, h2, h3] with v h4 h5 h6
  rw [det_eq_zero_iff (h v.1 h6)] at h4
  constructor
  · rintro ⟨n, hn⟩
    have h7 := h4.1 ⟨n, by rw [hn, inv_mul_cancel₀ h5]⟩
    rw [h7, inv_inv]
  · intro h7
    obtain ⟨n, hn⟩ := h4.2 (by rw [← h7, inv_inv])
    refine ⟨n, ?_⟩
    rw [inv_mul_eq_one₀ h5] at hn
    exact hn.symm

end Zeros

end SpectralDet

end

end

section

section

open Metric Set Filter Topology

namespace SpectralDet

/-! ### Levels that depend on a parameter: the end of the interval on which the lowest level is simple -/

section End

variable {κ : ℂ → Type*} {E : ∀ l, κ l → ℂ}

/-- The Boltzmann factors `exp (-τ E l q)` of the levels `E l q`. -/
noncomputable def bf (E : ∀ l, κ l → ℂ) (τ : ℝ) (l : ℂ) (q : κ l) : ℂ := Complex.exp (-(τ * E l q))

/-- **Levels with entire partition functions.** For every parameter `l` a family `E l q` of levels is given, repeated according to their multiplicity. The sums `∑ |exp (-τ E l q)|` are locally bounded functions of `l`, and the partition functions
`∑ exp (-kτ E l q)` are entire functions of `l`. -/
structure Levels (E : ∀ l, κ l → ℂ) : Prop where
  summ : ∀ τ : ℝ, 0 < τ → ∀ l, Summable fun q => ‖bf E τ l q‖
  bdd : ∀ τ : ℝ, 0 < τ → ∀ l₀, ∃ C, ∀ᶠ l in 𝓝 l₀, ∑' q, ‖bf E τ l q‖ ≤ C
  entire : ∀ τ : ℝ, 0 < τ → ∀ k : ℕ, 1 ≤ k → Differentiable ℂ fun l => psum (bf E τ l) k

lemma norm_bf (τ : ℝ) (l : ℂ) (q : κ l) : ‖bf E τ l q‖ = Real.exp (-(τ * (E l q).re)) := by
  rw [bf, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]

lemma bf_ne_zero (τ : ℝ) (l : ℂ) (q : κ l) : bf E τ l q ≠ 0 := Complex.exp_ne_zero _

/-- A disc on which the sums are bounded. -/
lemma Levels.exists_ball (h : Levels E) {τ : ℝ} (hτ : 0 < τ) (l₀ : ℂ) : ∃ r > 0, ∃ C, ∀ l ∈ ball l₀ r, ∑' q, ‖bf E τ l q‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.bdd τ hτ l₀
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 hC
  exact ⟨r, hr, C, h1⟩

/-- **The levels depend continuously on the parameter**: limits of levels are levels. The determinant is a continuous function of both variables. -/
lemma Levels.closed (h : Levels E) {τ : ℝ} (hτ : 0 < τ) {l₀ w₀ : ℂ} (hw₀ : w₀ ≠ 0) {ι : Type*} {F : Filter ι} [F.NeBot] {a w : ι → ℂ} (ha : Tendsto a F (𝓝 l₀))
    (hw : Tendsto w F (𝓝 w₀)) (hlev : ∀ᶠ i in F, ∃ q, bf E τ (a i) q = w i) : ∃ q, bf E τ l₀ q = w₀ := by
  obtain ⟨r, hr, C, hC⟩ := h.exists_ball hτ l₀
  have hC0 : 0 ≤ C := (tsum_nonneg fun _ => norm_nonneg _).trans (hC l₀ (mem_ball_self hr))
  have hdp := differentiableOn_det_param (x := bf E τ) (U := ball l₀ r) isOpen_ball (fun l _ => h.summ τ hτ l) hC fun k hk => (h.entire τ hτ k hk).differentiableOn
  have h1 := (contDiffAt_two (F := fun l s => det (bf E τ l) s) (l₀ := l₀) (s₀ := w₀⁻¹) (r := r) (C := Real.exp ((‖w₀⁻¹‖ + r) * C)) hr (fun s _ => hdp s)
    (fun l _ => (differentiable_det (h.summ τ hτ l)).differentiableOn) (fun l hl s hs => by
      refine (norm_det_le (h.summ τ hτ l) s).trans (Real.exp_le_exp.2 ?_)
      have h1 : ‖s‖ ≤ ‖w₀⁻¹‖ + r := by
        have h2 := norm_le_norm_add_norm_sub' s w₀⁻¹
        rw [mem_ball, dist_eq_norm] at hs; linarith
      exact mul_le_mul h1 (hC l hl) (tsum_nonneg fun _ => norm_nonneg _) (by positivity))).1.continuousAt
  have h2 : Tendsto (fun i => (a i, (w i)⁻¹)) F (𝓝 (l₀, w₀⁻¹)) := ha.prodMk_nhds (hw.inv₀ hw₀)
  have h3 := h1.tendsto.comp h2
  have h4 : det (bf E τ l₀) w₀⁻¹ = 0 := by
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hlev] with i hi
    obtain ⟨q, hq⟩ := hi
    symm
    refine (det_eq_zero_iff (h.summ τ hτ (a i)) _).2 ⟨q, ?_⟩
    change (w i)⁻¹ * bf E τ (a i) q = 1
    rw [← hq]; exact inv_mul_cancel₀ (bf_ne_zero τ (a i) q)
  obtain ⟨q, hq⟩ := (det_eq_zero_iff (h.summ τ hτ l₀) _).1 h4
  refine ⟨q, ?_⟩
  rw [inv_mul_eq_one₀ hw₀] at hq
  exact hq.symm

/-- **Upper bounds of the Boltzmann factors pass to the limit**, by the poles of the series (3.11). -/
lemma Levels.bound (h : Levels E) {τ : ℝ} (hτ : 0 < τ) {l₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {ι : Type*} {F : Filter ι} [F.NeBot] {a : ι → ℂ} {r : ι → ℝ} (ha : Tendsto a F (𝓝 l₀))
    (hr : Tendsto r F (𝓝 r₀)) (hle : ∀ᶠ i in F, ∀ q, ‖bf E τ (a i) q‖ ≤ r i) (q : κ l₀) : ‖bf E τ l₀ q‖ ≤ r₀ := by
  refine le_of_forall_gt_imp_ge_of_dense fun r' hr' => ?_
  obtain ⟨C, hC⟩ := h.bdd τ hτ l₀
  have hr'0 : 0 < r' := hr₀.trans_lt hr'
  refine norm_le_of_powerSum_le (h.summ τ hτ l₀) (K := C) hr'0 (fun k => ?_) q
  have h1 : Tendsto (fun i => ‖psum (bf E τ (a i)) (k + 1)‖) F (𝓝 ‖psum (bf E τ l₀) (k + 1)‖) :=
    (((h.entire τ hτ (k + 1) (by omega)).continuous.tendsto l₀).comp ha).norm
  refine le_of_tendsto h1 ?_
  filter_upwards [hle, hr.eventually (gt_mem_nhds hr'), ha.eventually hC] with i h2 h3 h4
  refine (norm_psum_le (h.summ τ hτ (a i)) (ρ := r') (fun q => (h2 q).trans h3.le) k).trans ?_
  exact mul_le_mul_of_nonneg_right h4 (by positivity)

variable {lam₀ : ℝ} {E₀ : ℂ → ℂ}

/-- The Boltzmann factor of the lowest level converges to the largest Boltzmann factor at `lam₀`. -/
lemma Levels.tendsto_largest (h : Levels E) (hreal : ∀ x : ℝ, lam₀ < x → (E₀ x).im = 0) (hlev : ∀ x : ℝ, lam₀ < x → ∃ q, E x q = E₀ x)
    (hlow : ∀ x : ℝ, lam₀ < x → ∀ q, (E₀ x).re ≤ (E x q).re) (hne : Nonempty (κ lam₀)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρ : ℝ, 0 < ρ ∧ Tendsto (fun x : ℝ => Real.exp (-(τ * (E₀ x).re))) (𝓝[>] lam₀) (𝓝 ρ) ∧ (∃ q, bf E τ lam₀ q = ρ) ∧ ∀ q, ‖bf E τ lam₀ q‖ ≤ ρ := by
  set r : ℝ → ℝ := fun x => Real.exp (-(τ * (E₀ x).re)) with hr
  have hcoe : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] lam₀) (𝓝 (lam₀ : ℂ)) := (Complex.continuous_ofReal.tendsto lam₀).mono_left nhdsWithin_le_nhds
  -- the factor is one of the levels and the largest one
  have h1 : ∀ x : ℝ, lam₀ < x → (∃ q, bf E τ x q = (r x : ℂ)) ∧ ∀ q, ‖bf E τ x q‖ ≤ r x := fun x hx => by
    refine ⟨?_, fun q => ?_⟩
    · obtain ⟨q, hq⟩ := hlev x hx
      refine ⟨q, ?_⟩
      have h2 : E₀ x = (((E₀ x).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hreal x hx)
      rw [bf, hq, h2, hr]; push_cast; rfl
    · rw [norm_bf, hr]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (hlow x hx q) hτ.le
      linarith
  -- every cluster point is the largest factor at `lam₀`
  have h2 : ∀ ρ : ℝ, MapClusterPt ρ (𝓝[>] lam₀) r → 0 < ρ ∧ (∃ q, bf E τ lam₀ q = ρ) ∧ ∀ q, ‖bf E τ lam₀ q‖ ≤ ρ := fun ρ hρ => by
    obtain ⟨U, hU, hUr⟩ := mapClusterPt_iff_ultrafilter.1 hρ
    have hmem : ∀ᶠ x : ℝ in (U : Filter ℝ), lam₀ < x := hU self_mem_nhdsWithin
    have hρ0 : 0 ≤ ρ := ge_of_tendsto hUr (Eventually.of_forall fun x => (Real.exp_pos _).le)
    have h3 : ∀ q, ‖bf E τ lam₀ q‖ ≤ ρ := h.bound hτ hρ0 (hcoe.mono_left hU) hUr (hmem.mono fun x hx => (h1 x hx).2)
    have hρpos : 0 < ρ := by
      obtain ⟨q⟩ := hne
      exact (norm_pos_iff.2 (bf_ne_zero τ (lam₀ : ℂ) q)).trans_le (h3 q)
    refine ⟨hρpos, ?_, h3⟩
    exact h.closed hτ (by exact_mod_cast hρpos.ne') (hcoe.mono_left hU) ((Complex.continuous_ofReal.tendsto ρ).comp hUr) (hmem.mono fun x hx => (h1 x hx).1)
  -- the factor is bounded
  obtain ⟨C, hC⟩ := h.bdd τ hτ (lam₀ : ℂ)
  have h3 : ∀ᶠ x : ℝ in 𝓝[>] lam₀, r x ∈ Icc 0 C := by
    filter_upwards [hcoe.eventually hC, self_mem_nhdsWithin] with x hx hx1
    refine ⟨(Real.exp_pos _).le, ?_⟩
    obtain ⟨q, hq⟩ := (h1 x hx1).1
    have h4 := (h.summ τ hτ x).le_tsum q fun _ _ => norm_nonneg _
    rw [hq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h4
    exact h4.trans hx
  obtain ⟨ρ, -, hρ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).exists_mapClusterPt_of_frequently h3.frequently
  obtain ⟨k1, ⟨q, k2⟩, k3⟩ := h2 ρ hρ
  refine ⟨ρ, k1, isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt h3 fun ρ' _ hρ' => ?_, ⟨q, k2⟩, k3⟩
  obtain ⟨m1, ⟨q', m2⟩, m3⟩ := h2 ρ' hρ'
  have e1 := k3 q'
  have e2 := m3 q
  rw [m2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos m1] at e1
  rw [k2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos k1] at e2
  exact le_antisymm e1 e2

end End

end SpectralDet

end

end

section

section

open Metric Set Filter Topology

namespace SpectralDet

section Edge

variable {κ : ℂ → Type*} {E : ∀ l, κ l → ℂ} {lam₀ : ℝ} {E₀ : ℂ → ℂ}

/-- For a suitable unit `τ` of the length no other level has the same Boltzmann factor as the lowest one. (Levels that differ by a multiple of `2πi/τ` have the same factor.) -/
lemma Levels.exists_unit (h : Levels E) {l : ℂ} {e : ℝ} : ∃ τ : ℝ, 0 < τ ∧ ∀ q, bf E τ l q = Real.exp (-(τ * e)) → E l q = e := by
  classical
  have hfin : {q | Real.exp (-(1 * e)) ≤ ‖bf E 1 l q‖}.Finite := by
    have h2 := (h.summ 1 one_pos l).tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-(1 * e))))
    have h3 : {q | ¬ ‖bf E 1 l q‖ < Real.exp (-(1 * e))}.Finite := h2
    exact h3.subset fun q hq => not_lt.2 hq
  set B : ℝ := ∑ q ∈ hfin.toFinset, |(E l q).im| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 / (B + 1), by positivity, fun q hq => ?_⟩
  set τ : ℝ := 1 / (B + 1) with hτ
  have hτ0 : 0 < τ := by positivity
  -- the real parts agree
  have h1 : (E l q).re = e := by
    have h2 := congrArg norm hq
    rw [norm_bf, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_eq_exp] at h2
    exact mul_left_cancel₀ hτ0.ne' (by linarith)
  -- the imaginary part is small in this unit
  have h2 : |(E l q).im| ≤ B := by
    refine Finset.single_le_sum (f := fun q => |(E l q).im|) (fun _ _ => abs_nonneg _) ?_
    rw [Set.Finite.mem_toFinset]
    change Real.exp (-(1 * e)) ≤ ‖bf E 1 l q‖
    rw [norm_bf, h1]
  have h3 : |τ * (E l q).im| ≤ 1 := by
    rw [abs_mul, abs_of_pos hτ0, hτ, one_div_mul_eq_div, div_le_one (by positivity)]; linarith
  rw [bf, Complex.ofReal_exp, Complex.exp_eq_exp_iff_exists_int] at hq
  obtain ⟨n, hn⟩ := hq
  have h4 := congrArg Complex.im hn
  have h5 : τ * (E l q).im = -(n * (2 * Real.pi)) := by
    have h6 : (-((τ : ℂ) * E l q)).im = -(τ * (E l q).im) := by rw [Complex.neg_im, Complex.im_ofReal_mul]
    have h7 : (((-(τ * e) : ℝ) : ℂ) + n * (2 * Real.pi * Complex.I)).im = n * (2 * Real.pi) := by simp
    rw [h6, h7] at h4; linarith
  have h6 : n = 0 := by
    by_contra hn0
    have h7 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have := Int.one_le_abs hn0
      rw [← Int.cast_abs]; exact_mod_cast this
    rw [h5, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h3
    nlinarith [Real.pi_gt_three]
  rw [h6, Int.cast_zero, zero_mul, neg_zero] at h5
  have h7 : (E l q).im = 0 := (mul_eq_zero.1 h5).resolve_left hτ0.ne'
  exact Complex.ext (by rw [h1, Complex.ofReal_re]) (by rw [h7, Complex.ofReal_im])

/-- **The end of the interval on which the lowest level is simple.** `E₀(x)` is the lowest level for real `x > lam₀`, real, and `H` has at least one level at `lam₀`. Then `E₀(x)` tends to a level `e` for `x ↓ lam₀`, and no level at `lam₀` has a smaller
real part. If `E₀` has no analytic continuation to a neighbourhood of `lam₀`, the level `e` is not simple: it occurs at least twice, with multiplicities. -/
theorem Levels.lowest_at_end (h : Levels E) (hreal : ∀ x : ℝ, lam₀ < x → (E₀ x).im = 0) (hlev : ∀ x : ℝ, lam₀ < x → ∃ q, E x q = E₀ x)
    (hlow : ∀ x : ℝ, lam₀ < x → ∀ q, (E₀ x).re ≤ (E x q).re) (hne : Nonempty (κ lam₀)) :
    ∃ e : ℝ, Tendsto (fun x : ℝ => (E₀ x).re) (𝓝[>] lam₀) (𝓝 e) ∧ (∀ q, e ≤ (E lam₀ q).re) ∧ ∃ q, E lam₀ q = e ∧
      ((¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G lam₀ ∧ ∀ᶠ x : ℝ in 𝓝[>] lam₀, G x = E₀ x) → ∃ q', q' ≠ q ∧ E lam₀ q' = e) := by
  have hall := fun (τ : ℝ) (hτ : 0 < τ) => h.tendsto_largest hreal hlev hlow hne hτ
  obtain ⟨ρ, hρ0, hρ1, -, hρ3⟩ := hall 1 one_pos
  set e : ℝ := -Real.log ρ with he
  have hlim : Tendsto (fun x : ℝ => (E₀ x).re) (𝓝[>] lam₀) (𝓝 e) := by
    refine (((Real.continuousAt_log hρ0.ne').tendsto.comp hρ1).neg).congr fun x => ?_
    rw [Function.comp_apply, Real.log_exp]; ring
  -- the largest factor in every unit
  have hfac : ∀ τ : ℝ, 0 < τ → ∃ q, bf E τ lam₀ q = Real.exp (-(τ * e)) := fun τ hτ => by
    obtain ⟨ρ', -, k1, k2, -⟩ := hall τ hτ
    have k3 : Tendsto (fun x : ℝ => Real.exp (-(τ * (E₀ x).re))) (𝓝[>] lam₀) (𝓝 (Real.exp (-(τ * e)))) :=
      (Real.continuous_exp.tendsto _).comp ((hlim.const_mul τ).neg)
    rwa [tendsto_nhds_unique k1 k3] at k2
  obtain ⟨τ, hτ, huniq⟩ := h.exists_unit (l := (lam₀ : ℂ)) (e := e)
  obtain ⟨q₀, hq₀⟩ := hfac τ hτ
  refine ⟨e, hlim, fun q => ?_, q₀, huniq q₀ hq₀, fun hsing => ?_⟩
  · have h1 := hρ3 q
    rw [norm_bf, one_mul, ← Real.le_log_iff_exp_le hρ0] at h1
    rw [he]; linarith
  -- a simple level would continue analytically
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr, C, hC⟩ := h.exists_ball hτ (lam₀ : ℂ)
  obtain ⟨g, hg1, hg2, hg3⟩ := level_continues (x := bf E τ) (U := ball (lam₀ : ℂ) r) isOpen_ball (fun l _ => h.summ τ hτ l) hC (fun k hk => (h.entire τ hτ k hk).differentiableOn)
    (mem_ball_self hr) (n₀ := q₀) (bf_ne_zero τ _ q₀) fun q hq h1 => hcon q hq (huniq q (h1.trans hq₀))
  refine hsing ⟨fun z => -((τ : ℂ)⁻¹ * Complex.log (g z)), ?_, ?_⟩
  · refine (analyticAt_const.mul (hg1.clog ?_)).neg
    rw [hg2, hq₀]
    exact Complex.ofReal_mem_slitPlane.2 (Real.exp_pos _)
  · have h1 : Tendsto (fun x : ℝ => ((x : ℂ), ((Real.exp (-(τ * (E₀ x).re)) : ℝ) : ℂ))) (𝓝[>] lam₀) (𝓝 ((lam₀ : ℂ), bf E τ lam₀ q₀)) := by
      refine ((Complex.continuous_ofReal.tendsto lam₀).mono_left nhdsWithin_le_nhds).prodMk_nhds ?_
      rw [hq₀]
      exact (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((hlim.const_mul τ).neg))
    filter_upwards [h1.eventually hg3, self_mem_nhdsWithin] with x hx hx1
    have hx2 : lam₀ < x := hx1
    have h2 : E₀ x = (((E₀ x).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hreal x hx2)
    obtain ⟨q, hq⟩ := hlev x hx2
    have h3 := hx.1 ⟨q, by rw [bf, hq, h2]; push_cast; rfl⟩
    beta_reduce at h3 ⊢
    rw [h3, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    rw [h2]
    have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    push_cast
    field_simp
    simp

end Edge

end SpectralDet

end

end
