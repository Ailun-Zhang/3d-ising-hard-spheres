import CriticalDroplets.OscillatorTrace
import CriticalDroplets.DensityOfZeros
import CriticalDroplets.SpectralDeterminant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Theorem 2: the false vacuum in one dimension

The proof in the order of the text. `partZ T λ` is the partition function (`HeatTrace`), the sum of `exp (-T E)` over the eigenvalues of `H` with their algebraic multiplicities (`OscillatorTrace`, `trace_formula`).

**Step 1.** `partZ_entire`, `leeYang_partZ`: the partition function is an entire function with real zeros only (Theorem 1 for the integrals (3.10); the monotonic modulus passes to the limit). `norm_partZ_growth`: its growth.
**Appendix A.** Short paths: `exists_w`, `exists_y`, `re_Z_ge`, `short_bound`, `short_paths`, `exists_length_pos`. Long paths: `criterion`, Eq. (A.5); `dominant_energy`, **Eqs. (A.6) and (A.7) for the eigenvalues `exp (-T E_i)`**;
  `levelOf_conj`: complex eigenvalues occur in conjugate pairs; `lowest_real_nonneg`, `lowest_real`: **for every real `λ ≥ -1` the lowest eigenvalue is real and simple, and the others contribute at most the fraction `θ^(T/ℓ)`, for all real `T ≥ 2ℓ`**;
  `θ² = 0.7` for `λ ≥ 0`, `θ² = 0.95` for `λ ≥ -1`.
**Step 2.** `partZ_ne_zero`, `partZ_zeros`: for every `T > 0` all zeros of `Z_T` are negative.
**Steps 3 and 4.** `false_vacuum_one_dim`: the analytic energy `E₀` and the density of the zeros, with the abstract theorems `FreeEnergy.limit_of_leeYang` (inequality of Borel and Carathéodory, theorem of Vitali) and `FreeEnergy.Family.edge`
  (formulas of Jensen and Hadamard, limit points; file `DensityOfZeros`). `partZ_not_small`: `H` has an eigenvalue at every real `λ`, so the series (3.11) has a finite radius of convergence, and the density has no atoms.
**Step 5.** `energy_le_level`: `Re E₀` is the smallest real part. `ratio_tendsto_one`: `exp (T E₀) Z_T → 1` in the cut plane. `lowest_level_operator`: **`E₀(λ)` is an algebraically simple eigenvalue, and all others have a larger real part.**
  `end_point`: **the lowest eigenvalue is not simple at `lam₀`** (determinant `D(s, λ)`, file `SpectralDeterminant`).
**The theorem.** `theorem_two_trace`: **THEOREM 2 AS PRINTED, without premises, with `Z_T = tr exp (-T H)`.**
-/

section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
open LeeYangCubic FalseVacuum TorusField FreeEnergy

set_option linter.unusedSectionVars false

namespace FalseVacuum

/-! ### The partition function -/

section Basics

/-- **The bound of the partition function**, Eq. (3.9): `|Z_T| ≤ ∑ |exp (-T E_n)| ≤ exp (T C)/(2 sinh (T (2κ)^(1/2)))`, and `sinh x ≥ x`. -/
lemma norm_partZ_le {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (z : ℂ) {C : ℝ} (hC : ∀ v : ℝ, 2 * κ * v ^ 2 - C ≤ 3 * κ * v ^ 2 - v * z.im + κ * z.re - κ ^ 3) :
    ‖partZ T z‖ ≤ Real.exp (T * C) * (1 / (2 * T * Real.sqrt (2 * κ))) := by
  have hw : 0 < Real.sqrt (2 * κ) := Real.sqrt_pos.2 (by positivity)
  have hl : KernelOp.Low (KernelOp.Vk κ z) (Real.sqrt (2 * κ)) C := ⟨hw, fun x => by rw [KernelOp.re_Vk, Real.sq_sqrt (by positivity)]; exact hC x⟩
  obtain ⟨h1, h2⟩ := KernelOp.trace_bound_line hκ z hl hT
  rw [← (KernelOp.trace_formula_line hκ z hT).tsum_eq]
  refine (norm_tsum_le_tsum_norm h1).trans (h2.trans ?_)
  have h3 : T * Real.sqrt (2 * κ) ≤ Real.sinh (T * Real.sqrt (2 * κ)) := Real.self_le_sinh_iff.2 (by positivity)
  rw [mul_one_div]
  refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_
  linarith

/-- The partition function is an entire function of the linear coupling: the integrals (3.10) are entire, and they are bounded by that of the oscillator, uniformly in the number of steps. -/
lemma partZ_entire {T : ℝ} (hT : 0 < T) : Differentiable ℂ (partZ T) := by
  refine (entire_of_tendsto (f := fun n : ℕ => ringZ (n + 1) T 1)
    (B := fun r => Real.exp (T * (r ^ 2 / (4 * 1) + 1 * r + 1 ^ 3)) / (2 * Real.sinh (Real.sqrt (2 * 1) * T / (1 + Real.sqrt (2 * 1) * T))))
    (fun n => (leeYang_ringZ (n + 1) hT one_pos).differentiable) (fun n z r hz => ?_) (tendsto_partZ hT one_pos)).1
  refine (KernelOp.norm_ringZ_le (KernelOp.pot_Vk one_pos z).low hT n).trans ?_
  have h1 : z.im ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz.le) 2
  have h2 : 0 < Real.sinh (Real.sqrt (2 * 1) * T / (1 + Real.sqrt (2 * 1) * T)) := Real.sinh_pos_iff.2 (by positivity)
  unfold KernelOp.Ck
  gcongr

lemma leeYang_partZ {T : ℝ} (hT : 0 < T) : LeeYang (partZ T) :=
  LeeYang.of_tendsto (l := atTop) (Eventually.of_forall fun n : ℕ => leeYang_ringZ (n + 1) hT one_pos) (partZ_entire hT) (tendsto_partZ hT one_pos)

/-- `|Z_T(z)| ≤ exp [(9/4) T (1 + |z|)^(3/2)]` for `T ≥ 1`. -/
lemma norm_partZ_growth {T : ℝ} (hT : 1 ≤ T) (z : ℂ) : ‖partZ T z‖ ≤ Real.exp (9 / 4 * T * (1 + ‖z‖) ^ (3 / 2 : ℝ)) := by
  have hT0 : 0 < T := by linarith
  set x : ℝ := 1 + ‖z‖ with hx
  have hz0 := norm_nonneg z
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  set k : ℝ := Real.sqrt x with hk
  have hk1 : 1 ≤ k := Real.one_le_sqrt.2 hx1
  have hk0 : 0 < k := by linarith
  have hk2 : k ^ 2 = x := Real.sq_sqrt (by linarith)
  have hk3 : x ^ (3 / 2 : ℝ) = k ^ 3 := by
    rw [hk, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have h1 := norm_partZ_le hT0 hk0 z (potential_ge hk0 z)
  have h2 : z.im ^ 2 / (4 * k) + k * ‖z‖ + k ^ 3 ≤ 9 / 4 * k ^ 3 := by
    have h3 : z.im ^ 2 ≤ (k ^ 2) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans ?_) 2
      rw [hk2, hx]; linarith
    have h4 : z.im ^ 2 / (4 * k) ≤ 1 / 4 * k ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      calc z.im ^ 2 ≤ (k ^ 2) ^ 2 := h3
        _ = 1 / 4 * k ^ 3 * (4 * k) := by ring
    have h5 : k * ‖z‖ ≤ k ^ 3 := by
      have h6 : ‖z‖ ≤ k ^ 2 := by rw [hk2, hx]; linarith
      calc k * ‖z‖ ≤ k * k ^ 2 := mul_le_mul_of_nonneg_left h6 hk0.le
        _ = k ^ 3 := by ring
    linarith
  have h3 : 1 / (2 * T * Real.sqrt (2 * k)) ≤ 1 := by
    have h4 : 1 ≤ Real.sqrt (2 * k) := Real.one_le_sqrt.2 (by linarith)
    rw [div_le_one (by positivity)]
    nlinarith
  calc ‖partZ T z‖ ≤ Real.exp (T * (z.im ^ 2 / (4 * k) + k * ‖z‖ + k ^ 3)) * (1 / (2 * T * Real.sqrt (2 * k))) := h1
    _ ≤ Real.exp (T * (9 / 4 * k ^ 3)) * 1 := by gcongr
    _ = _ := by rw [mul_one, hk3]; ring_nf

lemma partZ_im {T : ℝ} (hT : 0 < T) (x : ℝ) : (partZ T x).im = 0 := (leeYang_partZ hT).im_real x

end Basics

end FalseVacuum

namespace RingLaw

/-! ### Appendix A: the choice of `κ` -/

section Numbers

lemma exp_mul_log_two (k : ℕ) : Real.exp (k * Real.log 2) = 2 ^ k := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]

lemma sinh_two_log : Real.sinh (2 * Real.log 2) = 15 / 8 := by
  have h1 := exp_mul_log_two 2
  push_cast at h1
  rw [Real.sinh_eq, Real.exp_neg, h1]; norm_num

lemma sinh_three_log : Real.sinh (3 * Real.log 2) = 63 / 16 := by
  have h1 := exp_mul_log_two 3
  push_cast at h1
  rw [Real.sinh_eq, Real.exp_neg, h1]; norm_num

lemma cosh_three_log : Real.cosh (3 * Real.log 2) = 65 / 16 := by
  have h1 := exp_mul_log_two 3
  push_cast at h1
  rw [Real.cosh_eq, Real.exp_neg, h1]; norm_num

/-- The choice of `κ = w²/3`, Eq. (A.1), for `y = 3 ln 2`: `w⁵ = 3 λ w + (9/2) coth y`, `coth y = 65/63`. -/
lemma exists_w {lam : ℝ} (hlam : -1 ≤ lam) : ∃ w : ℝ, 1 ≤ w ∧ w ^ 5 = 3 * lam * w + 65 / 14 ∧ 7 / 5 ≤ w ^ 5 := by
  set M : ℝ := 2 + |lam| with hM
  have hM1 : 1 ≤ M := by have := abs_nonneg lam; linarith
  have hc : ContinuousOn (fun w : ℝ => w ^ 5 - 3 * lam * w - 65 / 14) (Icc 1 M) := by fun_prop
  have h1 : (0 : ℝ) ∈ Icc ((1 : ℝ) ^ 5 - 3 * lam * 1 - 65 / 14) (M ^ 5 - 3 * lam * M - 65 / 14) := by
    refine ⟨by linarith, ?_⟩
    have h2 := le_abs_self lam
    have h3 := abs_nonneg lam
    have h4 : 2 ≤ M := by linarith
    have h5 : 16 * M ≤ M ^ 5 := by
      have : (2 : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) h4 4
      nlinarith
    have h6 : 4 * M * M ≤ M ^ 5 := by
      have h7 : (2 : ℝ) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) h4 3
      nlinarith [mul_nonneg (sub_nonneg.2 h7) (sq_nonneg M)]
    have h8 : 3 * lam * M ≤ 3 * (M - 2) * M := by
      have : lam ≤ M - 2 := by linarith
      nlinarith
    nlinarith
  obtain ⟨w, ⟨hw1, -⟩, hw⟩ := intermediate_value_Icc hM1 hc h1
  have hw' : w ^ 5 = 3 * lam * w + 65 / 14 := by linarith
  refine ⟨w, hw1, hw', ?_⟩
  rcases le_or_gt w (107 / 100) with h2 | h2
  · nlinarith
  · have : (107 / 100 : ℝ) ^ 5 ≤ w ^ 5 := pow_le_pow_left₀ (by norm_num) h2.le 5
    norm_num at this ⊢; linarith

end Numbers

section Dominant

variable {Z : ℝ → ℂ} {lam : ℝ}

/-- The lower bound (A.4) passes to the limit. -/
lemma re_Z_ge (hZ : ∀ T : ℝ, 0 < T → Tendsto (fun n : ℕ => ringZ (n + 1) T 1 lam) atTop (𝓝 (Z T))) {T y : ℝ} (hT : 0 < T) (hy : 0 < y) :
    Real.exp (-(T * V0 (y / T) lam)) / (2 * Real.sinh y) * (1 - 1 / 2 * msq T y (3 * ((y / T) ^ 2 / 3) ^ 2 - lam) 0 (y / T)) ≤ (Z T).re := by
  obtain ⟨b, h1, h2⟩ := ring_lower hT hy one_pos lam
  exact le_of_tendsto_of_tendsto h1 ((Complex.continuous_re.tendsto _).comp (hZ T hT)) (Eventually.of_forall h2)

/-- With the choice (A.1) the linear term is absent, and the mean square is `(y/(4 w⁵)) (1 + 3/sinh² y)`. -/
lemma msq_kappa {T y w : ℝ} (hT : 0 < T) (hy : 0 < y) (hw : w = y / T) (hk : w ^ 5 = 3 * lam * w + 9 / 2 * (Real.cosh y / Real.sinh y)) :
    msq T y (3 * (w ^ 2 / 3) ^ 2 - lam) 0 w = y / (4 * w ^ 5) * (1 + 3 / Real.sinh y ^ 2) := by
  have hw0 : 0 < w := by rw [hw]; positivity
  have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
  have h1 : 3 * Real.cosh y / (2 * w * Real.sinh y) - (3 * (w ^ 2 / 3) ^ 2 - lam) = 0 := by
    have h2 : 3 * (w ^ 2 / 3) ^ 2 - lam = (w ^ 5 - 3 * lam * w) / (3 * w) := by field_simp
    rw [h2, hk]; field_simp; ring
  have hTw : T = y / w := by rw [hw]; field_simp
  rw [msq_zero hy hw0, h1, hTw]
  field_simp
  ring

/-- `θ² = 19/20`. -/
noncomputable def th : ℝ := Real.sqrt (19 / 20)

lemma th_pos : 0 < th := Real.sqrt_pos.2 (by norm_num)
lemma th_sq : th ^ 2 = 19 / 20 := Real.sq_sqrt (by norm_num)
lemma th_lt_one : th < 1 := by
  rw [th, Real.sqrt_lt' one_pos]; norm_num

end Dominant

/-! ### Short paths -/

section Short

variable {Z : ℝ → ℂ} {lam : ℝ}

/-- `y tanh y + 3 y/(sinh y cosh y) ≤ y + 3`, in the form in which it is used. -/
lemma short_bound {y w c : ℝ} (hy : 0 < y) (hc : 0 < c) (hw : c * (Real.cosh y / Real.sinh y) ≤ w ^ 5) :
    y / (4 * w ^ 5) * (1 + 3 / Real.sinh y ^ 2) ≤ (y + 3) / (4 * c) := by
  have hS : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
  have hC := Real.cosh_pos y
  have h1 : Real.sinh y ≤ Real.cosh y := (Real.sinh_lt_cosh y).le
  have h2 : y ≤ Real.sinh y := Real.self_le_sinh_iff.2 hy.le
  have h3 : 1 ≤ Real.cosh y := Real.one_le_cosh y
  have h4 : 0 < c * (Real.cosh y / Real.sinh y) := by positivity
  calc y / (4 * w ^ 5) * (1 + 3 / Real.sinh y ^ 2) ≤ y / (4 * (c * (Real.cosh y / Real.sinh y))) * (1 + 3 / Real.sinh y ^ 2) := by gcongr
    _ = (y * (Real.sinh y / Real.cosh y) + 3 * (y / (Real.sinh y * Real.cosh y))) / (4 * c) := by field_simp
    _ ≤ (y * 1 + 3 * 1) / (4 * c) := by
        have h5 : Real.sinh y / Real.cosh y ≤ 1 := by rw [div_le_one hC]; exact h1
        have h6 : y / (Real.sinh y * Real.cosh y) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        gcongr
    _ = _ := by ring

/-- With the choice (A.1) of `κ` the partition function is positive if the mean square is less than two. -/
lemma re_Z_pos (hZ : ∀ T : ℝ, 0 < T → Tendsto (fun n : ℕ => ringZ (n + 1) T 1 lam) atTop (𝓝 (Z T))) {T y c : ℝ} (hT : 0 < T) (hy : 0 < y) (hc : 0 < c)
    (hk : (y / T) ^ 5 = 3 * lam * (y / T) + 9 / 2 * (Real.cosh y / Real.sinh y)) (hw : c * (Real.cosh y / Real.sinh y) ≤ (y / T) ^ 5) (hyc : y + 3 < 8 * c) : 0 < (Z T).re := by
  have hS : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
  refine lt_of_lt_of_le ?_ (re_Z_ge hZ hT hy)
  rw [msq_kappa hT hy rfl hk]
  have h1 := short_bound hy hc hw
  have h2 : (y + 3) / (4 * c) < 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have h3 : 0 < 1 - 1 / 2 * (y / (4 * (y / T) ^ 5) * (1 + 3 / Real.sinh y ^ 2)) := by linarith
  positivity

lemma mono_five {w v : ℝ} (hw : 0 < w) (hk : w ^ 5 = 3 * lam * w + 65 / 14) (hwv : w ≤ v) : w ^ 5 - 3 * lam * w ≤ v ^ 5 - 3 * lam * v := by
  have h4 : 0 ≤ w ^ 4 - 3 * lam := by
    have h5 : w * (w ^ 4 - 3 * lam) = 65 / 14 := by linear_combination hk
    by_contra hneg
    have h6 := mul_nonpos_of_nonneg_of_nonpos hw.le (not_le.1 hneg).le
    rw [h5] at h6; norm_num at h6
  have h6 : w ^ 4 ≤ v ^ 4 := pow_le_pow_left₀ hw.le hwv 4
  have h7 : w * (w ^ 4 - 3 * lam) ≤ v * (v ^ 4 - 3 * lam) := mul_le_mul hwv (by linarith) h4 (hw.le.trans hwv)
  have h8 : w * (w ^ 4 - 3 * lam) = w ^ 5 - 3 * lam * w := by ring
  have h9 : v * (v ^ 4 - 3 * lam) = v ^ 5 - 3 * lam * v := by ring
  rwa [h8, h9] at h7

/-- The solution of Eq. (A.1) for a given length `T ≤ 3ℓ` has `y = wT ≤ 3 ln 2`. -/
lemma exists_y (hlam : 0 ≤ lam) {w : ℝ} (hw1 : 1 ≤ w) (hk : w ^ 5 = 3 * lam * w + 65 / 14) {T : ℝ} (hT : 0 < T) (hT3 : T ≤ 3 * (Real.log 2 / w)) :
    ∃ y : ℝ, 0 < y ∧ y ≤ 3 * Real.log 2 ∧ (y / T) ^ 5 = 3 * lam * (y / T) + 9 / 2 * (Real.cosh y / Real.sinh y) := by
  have hl3 := Real.log_two_gt_d9
  have hw0 : 0 < w := by linarith
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = min 1 T := ⟨_, rfl⟩
  have hy0 : 0 < y₀ := by rw [hy₀]; exact lt_min one_pos hT
  have hy1 : y₀ ≤ 3 * Real.log 2 := by
    have : y₀ ≤ 1 := by rw [hy₀]; exact min_le_left _ _
    linarith
  have hc1 : Continuous fun y : ℝ => (y / T) ^ 5 - 3 * lam * (y / T) := by fun_prop
  have hc2 : ContinuousOn (fun y : ℝ => Real.cosh y / Real.sinh y) (Icc y₀ (3 * Real.log 2)) :=
    Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn fun y hy => (Real.sinh_pos_iff.2 (hy0.trans_le hy.1)).ne'
  have hc : ContinuousOn (fun y : ℝ => (y / T) ^ 5 - 3 * lam * (y / T) - 9 / 2 * (Real.cosh y / Real.sinh y)) (Icc y₀ (3 * Real.log 2)) :=
    hc1.continuousOn.sub (continuousOn_const.mul hc2)
  have h1 : (y₀ / T) ^ 5 - 3 * lam * (y₀ / T) - 9 / 2 * (Real.cosh y₀ / Real.sinh y₀) ≤ 0 := by
    have h2 : y₀ / T ≤ 1 := by rw [div_le_one hT, hy₀]; exact min_le_right _ _
    have h3 : 0 ≤ y₀ / T := by positivity
    have h4 : (y₀ / T) ^ 5 ≤ 1 := pow_le_one₀ h3 h2
    have h5 : 1 ≤ Real.cosh y₀ / Real.sinh y₀ := by
      rw [le_div_iff₀ (Real.sinh_pos_iff.2 hy0), one_mul]; exact (Real.sinh_lt_cosh y₀).le
    have h6 : 0 ≤ 3 * lam * (y₀ / T) := by positivity
    linarith
  have h2 : 0 ≤ (3 * Real.log 2 / T) ^ 5 - 3 * lam * (3 * Real.log 2 / T) - 9 / 2 * (Real.cosh (3 * Real.log 2) / Real.sinh (3 * Real.log 2)) := by
    have h3 : w ≤ 3 * Real.log 2 / T := by
      rw [le_div_iff₀ hT]
      calc w * T ≤ w * (3 * (Real.log 2 / w)) := by gcongr
        _ = 3 * Real.log 2 := by field_simp
    have h5 := mono_five hw0 hk h3
    have h6 : 9 / 2 * (Real.cosh (3 * Real.log 2) / Real.sinh (3 * Real.log 2)) = 65 / 14 := by rw [cosh_three_log, sinh_three_log]; norm_num
    rw [h6]; linarith
  obtain ⟨y, ⟨hy2, hy3⟩, hy4⟩ := intermediate_value_Icc hy1 hc ⟨h1, h2⟩
  have hy5 : (y / T) ^ 5 - 3 * lam * (y / T) - 9 / 2 * (Real.cosh y / Real.sinh y) = 0 := hy4
  exact ⟨y, hy0.trans_le hy2, hy3, by linarith⟩

/-- **Short paths**: for `λ ≥ 0` and `T ≤ 3ℓ` the partition function is positive. -/
theorem short_paths (hZ : ∀ T : ℝ, 0 < T → Tendsto (fun n : ℕ => ringZ (n + 1) T 1 lam) atTop (𝓝 (Z T))) (hlam : 0 ≤ lam) {w : ℝ} (hw1 : 1 ≤ w)
    (hk : w ^ 5 = 3 * lam * w + 65 / 14) {T : ℝ} (hT : 0 < T) (hT3 : T ≤ 3 * (Real.log 2 / w)) : 0 < (Z T).re := by
  have hl2 := Real.log_two_lt_d9
  obtain ⟨y, hy, hy3, hk'⟩ := exists_y hlam hw1 hk hT hT3
  refine re_Z_pos hZ hT hy (c := 9 / 2) (by norm_num) hk' ?_ (by linarith)
  have : 0 ≤ 3 * lam * (y / T) := by positivity
  linarith

/-- For every real `λ = -a` there is a length at which the partition function is positive. -/
theorem exists_length_pos {a : ℝ} (ha : 0 < a) (hZ : ∀ T : ℝ, 0 < T → Tendsto (fun n : ℕ => ringZ (n + 1) T 1 ((-a : ℝ) : ℂ)) atTop (𝓝 (Z T))) :
    ∃ T : ℝ, 0 < T ∧ 0 < (Z T).re := by
  set K : ℝ := 1 + 6 * a with hK
  have hK1 : 1 ≤ K := by linarith
  set s : ℝ := 1 / (K ^ 5 + 3 * a * K) with hs
  have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ hK1
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    have : 0 ≤ 3 * a * K := by positivity
    linarith
  set y : ℝ := Real.arsinh s with hy
  have hsy : Real.sinh y = s := Real.sinh_arsinh s
  have hy0 : 0 < y := Real.arsinh_pos_iff.2 hs0
  have hy1 : y ≤ 1 := (Real.self_le_sinh_iff.2 hy0.le).trans (by rw [hsy]; exact hs1)
  have hC : 1 ≤ Real.cosh y := Real.one_le_cosh y
  set c : ℝ := 9 / 2 * (Real.cosh y / Real.sinh y) with hc
  have hcK : K ^ 5 + 3 * a * K ≤ c := by
    have h1 : K ^ 5 + 3 * a * K = 1 / s := by rw [hs]; field_simp
    rw [h1, hc, hsy, ← mul_div_assoc]
    gcongr
    linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hcK
  have hcont' : Continuous fun w : ℝ => w ^ 5 + 3 * a * w := by fun_prop
  have hcont : ContinuousOn (fun w : ℝ => w ^ 5 + 3 * a * w - c) (Icc K (K + c)) := (hcont'.sub continuous_const).continuousOn
  obtain ⟨w, ⟨hw1, -⟩, hw⟩ := intermediate_value_Icc (by linarith) hcont (show (0 : ℝ) ∈ Icc (K ^ 5 + 3 * a * K - c) ((K + c) ^ 5 + 3 * a * (K + c) - c) by
    refine ⟨by linarith, ?_⟩
    have h1 : K + c ≤ (K + c) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : 0 ≤ 3 * a * (K + c) := by positivity
    linarith)
  have hw' : w ^ 5 + 3 * a * w = c := by linarith
  have hw0 : 0 < w := by linarith
  have h4 : 6 * a ≤ w ^ 4 := by
    have h5 : w ≤ w ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have h5 : 3 * a * w ≤ w ^ 5 / 2 := by nlinarith
  have hyw : y / (y / w) = w := by field_simp
  refine ⟨y / w, by positivity, re_Z_pos (lam := -a) hZ (by positivity) hy0 (c := 3) (by norm_num) ?_ ?_ (by linarith)⟩
  · rw [hyw, ← hc]; linarith
  · rw [hyw]
    have h6 : 3 * (Real.cosh y / Real.sinh y) = 2 / 3 * c := by rw [hc]; ring
    rw [h6]; linarith

end Short

end RingLaw

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
open LeeYangCubic FalseVacuum FreeEnergy

namespace RingLaw

/-! ### Appendix A: one eigenvalue dominates -/

section Energies

lemma norm_cexp_mul (t : ℝ) (E : ℂ) : ‖Complex.exp (-(t * E))‖ = Real.exp (-(t * E.re)) := by rw [Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]

/-- **Eqs. (A.6) and (A.7).** Numbers `E i` with `∑ |exp (-2ℓ E i)| ≤ A`, `|∑ exp (-3ℓ E i)| ≥ B`, and `A³ ≤ (1 + θ²) B²`. One of them, `E i₀`, has the smallest real part, `|exp (-ℓ E i)| ≤ θ |exp (-ℓ E i₀)|` for all others, and for
every real `T ≥ 2ℓ` the others contribute at most `θ^(T/ℓ) |exp (-T E i₀)|` to the sum of the `exp (-T E i)`. -/
theorem dominant_energy {ι : Type*} {E : ι → ℂ} {ℓ A B θ : ℝ} (hℓ : 0 < ℓ) (hB : 0 < B) (hθ : 0 < θ) (hs : Summable fun i => ‖Complex.exp (-(((2 * ℓ : ℝ) : ℂ) * E i))‖)
    (hA : ∑' i, ‖Complex.exp (-(((2 * ℓ : ℝ) : ℂ) * E i))‖ ≤ A) (h3 : B ≤ ‖∑' i, Complex.exp (-(((3 * ℓ : ℝ) : ℂ) * E i))‖) (hAB : A ^ 3 ≤ (1 + θ ^ 2) * B ^ 2) :
    ∃ i₀, (∀ i, i ≠ i₀ → Real.exp (-(ℓ * (E i).re)) ≤ θ * Real.exp (-(ℓ * (E i₀).re))) ∧
      ∀ T : ℝ, 2 * ℓ ≤ T → ‖∑' i, Complex.exp (-((T : ℂ) * E i)) - Complex.exp (-((T : ℂ) * E i₀))‖ ≤ θ ^ (T / ℓ) * Real.exp (-(T * (E i₀).re)) := by
  classical
  -- the moduli `x i = |μ i|` of the eigenvalues of `exp (-ℓ H)`
  obtain ⟨x, hx⟩ : ∃ x : ι → ℝ, ∀ i, x i = Real.exp (-(ℓ * (E i).re)) := ⟨_, fun _ => rfl⟩
  have hx0 : ∀ i, 0 < x i := fun i => by rw [hx]; exact Real.exp_pos _
  have e2 : ∀ i, ‖Complex.exp (-(((2 * ℓ : ℝ) : ℂ) * E i))‖ = x i ^ 2 := fun i => by rw [norm_cexp_mul, hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : ∀ i, ‖Complex.exp (-(((3 * ℓ : ℝ) : ℂ) * E i))‖ = x i * x i ^ 2 := fun i => by
    rw [norm_cexp_mul, hx, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  simp_rw [e2] at hs hA
  -- the largest one
  obtain ⟨j⟩ : Nonempty ι := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    rw [tsum_empty, norm_zero] at h3
    linarith
  have hs' : Summable fun i => ‖((x i ^ 2 : ℝ) : ℂ)‖ := hs.congr fun i => by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hj : ((x j ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (hx0 j) 2).ne'
  obtain ⟨i₀, -, hmax'⟩ := exists_max_norm (μ := fun i => ((x i ^ 2 : ℝ) : ℂ)) hs' (n₀ := j) hj
  have hmax : ∀ i, x i ≤ x i₀ := fun i => by
    have h4 := hmax' i
    beta_reduce at h4
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at h4
    exact (pow_le_pow_iff_left₀ (hx0 i).le (hx0 i₀).le two_ne_zero).1 h4
  have hm0 := hx0 i₀
  have hm2 : x i₀ ^ 2 ≤ A := (hs.le_tsum i₀ fun i _ => sq_nonneg _).trans hA
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hm2
  -- `B ≤ |μ₀| A`
  have hle3 : ∀ i, ‖Complex.exp (-(((3 * ℓ : ℝ) : ℂ) * E i))‖ ≤ x i₀ * x i ^ 2 := fun i => by
    rw [e3]; exact mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)
  have hs3 : Summable fun i => ‖Complex.exp (-(((3 * ℓ : ℝ) : ℂ) * E i))‖ := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hle3 (hs.mul_left _)
  have h4 : B ≤ x i₀ * A := by
    refine h3.trans ((norm_tsum_le_tsum_norm hs3).trans ((hs3.tsum_le_tsum hle3 (hs.mul_left _)).trans ?_))
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hA hm0.le
  -- `A ≤ (1 + θ²) |μ₀|²`
  have h5 : A ≤ (1 + θ ^ 2) * x i₀ ^ 2 := by
    have h6 : A ^ 3 ≤ (1 + θ ^ 2) * (x i₀ * A) ^ 2 := hAB.trans (by gcongr)
    have h7 : A * A ^ 2 ≤ ((1 + θ ^ 2) * x i₀ ^ 2) * A ^ 2 := by
      calc A * A ^ 2 = A ^ 3 := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    exact le_of_mul_le_mul_right h7 (by positivity)
  -- the others
  have h6 : ∑' i, (if i = i₀ then 0 else x i ^ 2) ≤ θ ^ 2 * x i₀ ^ 2 := by
    have h7 := hs.tsum_eq_add_tsum_ite i₀
    linarith
  have hgs : Summable fun i => if i = i₀ then 0 else x i ^ 2 := Summable.of_nonneg_of_le (fun i => by split_ifs; exacts [le_rfl, sq_nonneg _]) (fun i => by split_ifs; exacts [sq_nonneg _, le_rfl]) hs
  have h7 : ∀ i, i ≠ i₀ → x i ≤ θ * x i₀ := fun i hi => by
    have h8 := (hgs.le_tsum i fun j _ => by split_ifs; exacts [le_rfl, sq_nonneg _]).trans h6
    beta_reduce at h8
    rw [ite_eq_right hi, ← mul_pow] at h8
    exact (pow_le_pow_iff_left₀ (hx0 i).le (by positivity) two_ne_zero).1 h8
  refine ⟨i₀, fun i hi => by rw [← hx, ← hx]; exact h7 i hi, fun T hT => ?_⟩
  -- the powers `T/ℓ`
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = T / ℓ - 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hsd, sub_nonneg, le_div_iff₀ hℓ]; exact hT
  have e4 : ∀ i, ‖Complex.exp (-((T : ℂ) * E i))‖ = x i ^ s * x i ^ 2 := fun i => by
    rw [norm_cexp_mul, hx, ← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hsd]; push_cast; field_simp; ring
  have hsT : Summable fun i => ‖Complex.exp (-((T : ℂ) * E i))‖ := by
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) (hs.mul_left (x i₀ ^ s))
    rw [e4]; exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hx0 i).le (hmax i) hs0) (sq_nonneg _)
  rw [hsT.of_norm.tsum_eq_add_tsum_ite i₀, add_sub_cancel_left]
  have h8 : ∀ i, ‖if i = i₀ then (0 : ℂ) else Complex.exp (-((T : ℂ) * E i))‖ ≤ (θ * x i₀) ^ s * (if i = i₀ then 0 else x i ^ 2) := fun i => by
    split_ifs with hi
    · rw [norm_zero, mul_zero]
    · rw [e4]; exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hx0 i).le (h7 i hi) hs0) (sq_nonneg _)
  refine (tsum_of_norm_bounded (hgs.mul_left ((θ * x i₀) ^ s)).hasSum h8).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
  have e5 : θ ^ (T / ℓ) = θ ^ s * θ ^ 2 := by
    rw [← Real.rpow_natCast θ 2, ← Real.rpow_add hθ]; congr 1; rw [hsd]; push_cast; ring
  have e6 := e4 i₀
  rw [norm_cexp_mul] at e6
  rw [e6, e5, Real.mul_rpow hθ.le hm0.le]; ring

end Energies

end RingLaw

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
open LeeYangCubic FalseVacuum FreeEnergy KernelOp RingLaw

namespace KernelOp

/-! ### Appendix A: the lowest eigenvalue at real `λ ≥ -1` -/

section Real

/-- The complex conjugate eigenfunction. -/
lemma Solves.conj {V : ℝ → ℂ} {E : ℂ} {ψ : ℝ → ℂ} (h : Solves V E 0 ψ) : Solves (fun x => conj (V x)) (conj E) 0 fun x => conj (ψ x) := by
  obtain ⟨ψ1, h1, h2⟩ := h.ode
  refine ⟨h.sq.congr (Eventually.of_forall fun x => by beta_reduce; rw [Complex.norm_conj]), fun x => conj (ψ1 x), fun x => (h1 x).star, fun x => ((h2 x).star).congr_deriv ?_⟩
  change (starRingEnd ℂ) ((V x - E) * ψ x - (0 : ℝ → ℂ) x) = _
  simp

/-- At real coupling `ψ(x) ↦ conj ψ(-x)` maps eigenfunctions to eigenfunctions. So the complex eigenvalues of `H` occur in conjugate pairs. -/
lemma levelOf_conj {κ lam : ℝ} {E : ℂ} (h : LevelOf (Vk κ lam) E) : LevelOf (Vk κ lam) (conj E) := by
  obtain ⟨ψ, h0, hs⟩ := h
  obtain ⟨ψ1, h1, h2⟩ := hs.ode
  have hV : (fun x : ℝ => conj (Vk κ lam (-x))) = Vk κ lam := funext fun x => by
    rw [Vk, Vk]; simp only [map_mul, map_add, map_sub, map_pow, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  have h3 : Solves (fun x => Vk κ lam (-x)) E 0 fun x => ψ (-x) := by
    refine ⟨hs.sq.comp_neg, fun x => -ψ1 (-x), fun x => ?_, fun x => ?_⟩
    · exact ((h1 (-x)).scomp x (hasDerivAt_neg x)).congr_deriv (by simp)
    · exact ((h2 (-x)).scomp x (hasDerivAt_neg x)).neg.congr_deriv (by simp)
  refine ⟨fun x => conj (ψ (-x)), fun h4 => h0 (funext fun x => ?_), ?_⟩
  · have h5 := congrFun h4 (-x)
    simpa using h5
  · have h5 := h3.conj
    rwa [hV] at h5

/-- The lower bound of the potential on the line of appendix A. With `κ = w²/3` the real part is `V₀ + w² v²`. -/
lemma low_real {w : ℝ} (hw : 0 < w) (lam : ℝ) : Low (Vk (w ^ 2 / 3) lam) w (-V0 w lam) := by
  refine ⟨hw, fun x => le_of_eq ?_⟩
  rw [re_Vk, V0, Complex.ofReal_im, Complex.ofReal_re]; ring

/-- **Eq. (A.5).** With `w ℓ = ln 2` and `V₀ = κλ - κ³` the eigenvalues of `exp (-ℓ H)` satisfy `∑ |μ i|² ≤ A = (4/15) exp (-2ℓV₀)` (inequality of Schur and the bound of the kernel by that of the oscillator) and
`∑ (μ i)³ = Z(3ℓ) ≥ B = c (8/63) exp (-3ℓV₀)`, where `c` is a lower bound of the average of the cosine. -/
lemma criterion {lam w c θ : ℝ} (hw1 : 1 ≤ w) (hc : 0 < c) (hcm : c ≤ 1 - 1 / 2 * msq (3 * (Real.log 2 / w)) (3 * Real.log 2) (3 * (w ^ 2 / 3) ^ 2 - lam) 0 w)
    (hθ : (4 / 15) ^ 3 ≤ (1 + θ ^ 2) * (8 / 63 * c) ^ 2) : ∃ A B : ℝ, 0 < B ∧ B ≤ (partZ (3 * (Real.log 2 / w)) lam).re ∧
    ∑' q : Σ E : ℂ, Fin (algMult (Vk (w ^ 2 / 3) lam) E), ‖Complex.exp (-(((2 * (Real.log 2 / w) : ℝ) : ℂ) * q.1))‖ ≤ A ∧ A ^ 3 ≤ (1 + θ ^ 2) * B ^ 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw0 : 0 < w := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log 2 / w := ⟨_, rfl⟩
  rw [← hℓ] at hcm ⊢
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hwℓ : ℓ * w = Real.log 2 := by rw [hℓ]; field_simp
  have hy : 3 * Real.log 2 / (3 * ℓ) = w := by rw [← hwℓ]; field_simp
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (-(ℓ * V0 w lam)) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; exact Real.exp_pos _
  have e2 : Real.exp (2 * ℓ * -V0 w lam) = X ^ 2 := by rw [hX, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (-(3 * ℓ * V0 w lam)) = X ^ 3 := by rw [hX, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h1 := re_Z_ge (Z := fun T => partZ T lam) (fun T hT => tendsto_partZ hT one_pos lam) (T := 3 * ℓ) (y := 3 * Real.log 2) (by positivity) (by positivity)
  rw [hy, e3, sinh_three_log] at h1
  refine ⟨X ^ 2 * (4 / 15), X ^ 3 / (2 * (63 / 16)) * c, by positivity, ?_, ?_, ?_⟩
  · refine le_trans ?_ h1
    gcongr
  · refine (trace_bound_line (show 0 < w ^ 2 / 3 by positivity) lam (low_real hw0 lam) (show 0 < 2 * ℓ by positivity)).2.trans (le_of_eq ?_)
    rw [e2, mul_assoc, hwℓ, sinh_two_log]; ring
  · have h2 : (X ^ 2 * (4 / 15)) ^ 3 = X ^ 6 * (4 / 15) ^ 3 := by ring
    have h3 : (1 + θ ^ 2) * (X ^ 3 / (2 * (63 / 16)) * c) ^ 2 = X ^ 6 * ((1 + θ ^ 2) * (8 / 63 * c) ^ 2) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left hθ (by positivity)

/-- The mean square of the phase for `wT = 3 ln 2`, Eq. (A.3), for `w⁵ ≥ a`. -/
lemma msq_le {lam w a : ℝ} (hw1 : 1 ≤ w) (hk : w ^ 5 = 3 * lam * w + 65 / 14) (ha : 0 < a) (hw5 : a ≤ w ^ 5) :
    msq (3 * (Real.log 2 / w)) (3 * Real.log 2) (3 * (w ^ 2 / 3) ^ 2 - lam) 0 w ≤ 2.0794415424 / (4 * a) * (1 + 3 / (63 / 16) ^ 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 := Real.log_two_lt_d9
  have hw0 : 0 < w := by linarith
  rw [msq_kappa (T := 3 * (Real.log 2 / w)) (y := 3 * Real.log 2) (lam := lam) (by positivity) (by positivity) (by field_simp) (by rw [hk, cosh_three_log, sinh_three_log]; norm_num), sinh_three_log]
  have h2 : 3 * Real.log 2 / (4 * w ^ 5) ≤ 2.0794415424 / (4 * a) := div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith)
  gcongr

/-- If one member of the list of the eigenvalues has a smaller real part than all others, it is an algebraically simple eigenvalue, and all other eigenvalues have a larger real part. -/
lemma simple_of_lowest {κ : ℝ} (hκ : 0 < κ) {l : ℂ} {q₀ : Σ E : ℂ, Fin (algMult (Vk κ l) E)} (hlt : ∀ q, q ≠ q₀ → q₀.1.re < q.1.re) :
    SimpleLevel (Vk κ l) q₀.1 ∧ ∀ E, LevelOf (Vk κ l) E → E ≠ q₀.1 → q₀.1.re < E.re := by
  refine ⟨algMult_one.1 ?_, fun E hE hne => ?_⟩
  · have h3 := Fin.pos q₀.2
    by_contra h4
    have h5 : 2 ≤ algMult (Vk κ l) q₀.1 := by omega
    obtain ⟨j, hj⟩ : ∃ j : Fin (algMult (Vk κ l) q₀.1), j ≠ q₀.2 := by
      have : Nontrivial (Fin (algMult (Vk κ l) q₀.1)) := Fin.nontrivial_iff_two_le.2 h5
      exact exists_ne _
    have h6 := hlt ⟨q₀.1, j⟩ fun h7 => hj (by
      have h8 : (⟨q₀.1, j⟩ : Σ E : ℂ, Fin (algMult (Vk κ l) E)) = ⟨q₀.1, q₀.2⟩ := h7
      exact eq_of_heq (Sigma.mk.inj_iff.1 h8).2)
    exact lt_irrefl _ h6
  · have h3 : 0 < algMult (Vk κ l) E := (algMult_pos (finite_rootSpace hκ l E)).2 hE
    exact hlt ⟨E, ⟨0, h3⟩⟩ fun h5 => hne (congrArg Sigma.fst h5)

/-- **The lowest eigenvalue at real coupling.** Let `w` be the solution of Eq. (A.1) for `wT = 3 ln 2`, and `ℓ = w⁻¹ ln 2`. If the average of the cosine is at least `c`, and `(4/15)³ ≤ (1 + θ²) (8c/63)²` with `θ < 1`, the lowest eigenvalue `E` on
the line `Im u = -w²/3` is real and algebraically simple, the real parts of all others are larger by at least `ℓ⁻¹ ln θ⁻¹`, and for every real `T ≥ 2ℓ` the others contribute at most `θ^(T/ℓ) exp (-T E)` to the partition function, Eq. (A.7). -/
theorem lowest_of_average {x w c θ : ℝ} (hw1 : 1 ≤ w) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) (hcm : c ≤ 1 - 1 / 2 * msq (3 * (Real.log 2 / w)) (3 * Real.log 2) (3 * (w ^ 2 / 3) ^ 2 - x) 0 w)
    (hθ : (4 / 15) ^ 3 ≤ (1 + θ ^ 2) * (8 / 63 * c) ^ 2) : ∃ E : ℝ,
    (∀ T : ℝ, 2 * (Real.log 2 / w) ≤ T → ‖partZ T x - Complex.exp (-((T : ℂ) * E))‖ ≤ θ ^ (T / (Real.log 2 / w)) * Real.exp (-(T * E))) ∧
    SimpleLevel (Vk (w ^ 2 / 3) x) E ∧ ∀ E' : ℂ, LevelOf (Vk (w ^ 2 / 3) x) E' → E' ≠ E → E + Real.log θ⁻¹ / (Real.log 2 / w) ≤ E'.re := by
  obtain ⟨A, B, hB, hB1, hA, hAB⟩ := criterion hw1 hc hcm hθ
  clear hcm
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw0 : 0 < w := by linarith
  have hκ : 0 < w ^ 2 / 3 := by positivity
  have hℓ : 0 < Real.log 2 / w := by positivity
  generalize Real.log 2 / w = ℓ at *
  generalize w ^ 2 / 3 = κ at *
  have hZ := fun (T : ℝ) (hT : 0 < T) => (trace_formula_line hκ (x : ℂ) hT).tsum_eq
  obtain ⟨q₀, h1, h2⟩ := dominant_energy (E := fun q : Σ E : ℂ, Fin (algMult (Vk κ x) E) => q.1) hℓ hB hθ0
    (trace_bound_line hκ (x : ℂ) (pot_Vk hκ x).low (show 0 < 2 * ℓ by positivity)).1 hA (by rw [hZ (3 * ℓ) (by positivity)]; exact hB1.trans (Complex.re_le_norm _)) hAB
  have hlt : ∀ q, q ≠ q₀ → q₀.1.re < q.1.re := fun q hq => by
    have h3 := (h1 q hq).trans_lt (mul_lt_of_lt_one_left (Real.exp_pos _) hθ1)
    rw [Real.exp_lt_exp] at h3
    nlinarith
  have hgap : ∀ q, q ≠ q₀ → q₀.1.re + Real.log θ⁻¹ / ℓ ≤ q.1.re := fun q hq => by
    have h4 := Real.log_le_log (Real.exp_pos _) (h1 q hq)
    beta_reduce at h4
    rw [Real.log_exp, Real.log_mul hθ0.ne' (Real.exp_pos _).ne', Real.log_exp] at h4
    rw [Real.log_inv, ← le_sub_iff_add_le', div_le_iff₀ hℓ]
    linarith
  have hfin := fun E : ℂ => finite_rootSpace hκ (x : ℂ) E
  have hlev : LevelOf (Vk κ x) q₀.1 := (algMult_pos (hfin _)).1 (Fin.pos q₀.2)
  -- the lowest eigenvalue is real, because complex eigenvalues occur in conjugate pairs
  have him : q₀.1.im = 0 := by
    have h3 : 0 < algMult (Vk κ x) (conj q₀.1) := (algMult_pos (hfin _)).2 (levelOf_conj hlev)
    have h4 : (⟨conj q₀.1, ⟨0, h3⟩⟩ : Σ E : ℂ, Fin (algMult (Vk κ x) E)) = q₀ := by
      by_contra hne
      have h5 := hlt _ hne
      change q₀.1.re < (conj q₀.1).re at h5
      rw [Complex.conj_re] at h5
      exact lt_irrefl _ h5
    exact Complex.conj_eq_iff_im.1 (congrArg Sigma.fst h4)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, (E : ℂ) = q₀.1 := ⟨q₀.1.re, Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])⟩
  have hEre : q₀.1.re = E := by rw [← hE, Complex.ofReal_re]
  obtain ⟨k1, -⟩ := simple_of_lowest hκ hlt
  rw [← hE] at k1
  refine ⟨E, fun T hT => ?_, k1, fun E' hE' hne => ?_⟩
  swap
  · have h3 : 0 < algMult (Vk κ x) E' := (algMult_pos (hfin _)).2 hE'
    have h4 := hgap ⟨E', ⟨0, h3⟩⟩ fun h5 => hne (by rw [hE]; exact congrArg Sigma.fst h5)
    rwa [hEre] at h4
  have h3 := h2 T hT
  rwa [hZ T (by linarith), hEre, ← hE] at h3

/-- **The lowest eigenvalue at real `x ≥ 0`**, with the constant `θ² = 0.7` of Eq. (A.6). The average of the cosine is at least `5/6`. -/
theorem lowest_real_nonneg {x w : ℝ} (hx : 0 ≤ x) (hw1 : 1 ≤ w) (hk : w ^ 5 = 3 * x * w + 65 / 14) : ∃ E : ℝ,
    (∀ T : ℝ, 2 * (Real.log 2 / w) ≤ T → ‖partZ T x - Complex.exp (-((T : ℂ) * E))‖ ≤ Real.sqrt (7 / 10) ^ (T / (Real.log 2 / w)) * Real.exp (-(T * E))) ∧
    SimpleLevel (Vk (w ^ 2 / 3) x) E ∧ ∀ E' : ℂ, LevelOf (Vk (w ^ 2 / 3) x) E' → E' ≠ E → E + Real.log (Real.sqrt (7 / 10))⁻¹ / (Real.log 2 / w) ≤ E'.re := by
  refine lowest_of_average (c := 5 / 6) hw1 (Real.sqrt_pos.2 (by norm_num)) (by rw [Real.sqrt_lt' one_pos]; norm_num) (by norm_num) ?_ ?_
  · have h1 := msq_le hw1 hk (a := 65 / 14) (by norm_num) (by rw [hk]; have : 0 ≤ 3 * x * w := by positivity
                                                              linarith)
    have h2 : (2.0794415424 : ℝ) / (4 * (65 / 14)) * (1 + 3 / (63 / 16) ^ 2) ≤ 1 / 3 := by norm_num
    linarith
  · rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- **The lowest eigenvalue at real `x ≥ -1`** (the condition is `w⁵ ≥ 7/5`), with `θ² = 0.95`. The average of the cosine is at least `0.778`. -/
theorem lowest_real {x w : ℝ} (hw1 : 1 ≤ w) (hk : w ^ 5 = 3 * x * w + 65 / 14) (hw5 : 7 / 5 ≤ w ^ 5) : ∃ E : ℝ,
    (∀ T : ℝ, 2 * (Real.log 2 / w) ≤ T → ‖partZ T x - Complex.exp (-((T : ℂ) * E))‖ ≤ th ^ (T / (Real.log 2 / w)) * Real.exp (-(T * E))) ∧
    SimpleLevel (Vk (w ^ 2 / 3) x) E ∧ ∀ E' : ℂ, LevelOf (Vk (w ^ 2 / 3) x) E' → E' ≠ E → E + Real.log th⁻¹ / (Real.log 2 / w) ≤ E'.re := by
  refine lowest_of_average (c := 7784 / 10000) hw1 th_pos th_lt_one (by norm_num) ?_ ?_
  · have h1 := msq_le hw1 hk (a := 7 / 5) (by norm_num) hw5
    have h2 : (2.0794415424 : ℝ) / (4 * (7 / 5)) * (1 + 3 / (63 / 16) ^ 2) ≤ 4432 / 10000 := by norm_num
    linarith
  · rw [th_sq]; norm_num

end Real

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate Real
open LeeYangCubic FreeEnergy RingLaw KernelOp

namespace KernelOp

section Exists

open FalseVacuum

/-- `H` has an eigenvalue at every real `λ < 0`: the partition function is positive for short lengths (appendix A). -/
theorem exists_level {p : ℂ} (hp : p.im < 0) {a : ℝ} (ha : 0 < a) : Nonempty (Σ E : ℂ, Fin (algMult (Vp p ((-a : ℝ) : ℂ)) E)) := by
  obtain ⟨T, hT, hpos⟩ := exists_length_pos (Z := fun T => partZ T ((-a : ℝ) : ℂ)) ha fun T hT => tendsto_partZ hT one_pos _
  by_contra hcon
  rw [not_nonempty_iff] at hcon
  have h1 := (trace_formula hp ((-a : ℝ) : ℂ) hT).1
  have h2 : partZ T ((-a : ℝ) : ℂ) = 0 := by
    refine h1.unique ?_
    convert hasSum_empty
    exact hcon
  rw [h2, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end Exists

end KernelOp

namespace FalseVacuum

/-! ### Steps 2 to 4 of the proof of Theorem 2 -/

section NoPremise

/-- **The partition function at real `x ≥ -1`**: `Z_T(x) > 0` for `T ≥ 2`, and `exp (T E) Z_T(x) → 1` for a real number `E`, the lowest eigenvalue (`KernelOp.lowest_real`). -/
theorem real_level {x : ℝ} (hx : -1 ≤ x) : ∃ E : ℝ, (∀ T : ℝ, 2 ≤ T → 0 < (partZ T x).re) ∧
    Tendsto (fun T : ℝ => Real.exp (T * E) * (partZ T x).re) atTop (𝓝 1) ∧ Tendsto (fun T : ℝ => T⁻¹ * Real.log ‖partZ T x‖) atTop (𝓝 (-E)) := by
  obtain ⟨w, hw1, hk, hw5⟩ := exists_w hx
  obtain ⟨E, h1, -, -⟩ := lowest_real hw1 hk hw5
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 := Real.log_two_lt_d9
  have hw0 : 0 < w := by linarith
  have hℓ1 : Real.log 2 / w ≤ Real.log 2 := by rw [div_le_iff₀ hw0]; nlinarith
  have hℓ : 0 < Real.log 2 / w := by positivity
  generalize Real.log 2 / w = ℓ at *
  have hth0 := th_pos
  have hth1 := th_lt_one
  -- the real part
  have h2 : ∀ T : ℝ, 2 * ℓ ≤ T → |Real.exp (T * E) * (partZ T x).re - 1| ≤ th ^ (T / ℓ) := fun T hT => by
    have e1 : Complex.exp (-((T : ℂ) * E)) = ((Real.exp (-(T * E)) : ℝ) : ℂ) := by push_cast; rfl
    have h3 := (Complex.abs_re_le_norm _).trans (h1 T hT)
    rw [e1, Complex.sub_re, Complex.ofReal_re] at h3
    have e2 : Real.exp (T * E) * (partZ T x).re - 1 = Real.exp (T * E) * ((partZ T x).re - Real.exp (-(T * E))) := by
      rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [e2, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (T * E) * |(partZ T x).re - Real.exp (-(T * E))| ≤ Real.exp (T * E) * (th ^ (T / ℓ) * Real.exp (-(T * E))) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = th ^ (T / ℓ) * (Real.exp (T * E) * Real.exp (-(T * E))) := by ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hpos : ∀ T : ℝ, 2 * ℓ ≤ T → 0 < (partZ T x).re := fun T hT => by
    have h3 := (abs_le.1 (h2 T hT)).1
    have h4 : th ^ (T / ℓ) < 1 := Real.rpow_lt_one hth0.le hth1 (div_pos (by linarith) hℓ)
    have h5 : 0 < Real.exp (T * E) * (partZ T x).re := by linarith
    exact (pos_iff_pos_of_mul_pos h5).1 (Real.exp_pos _)
  have hlim : Tendsto (fun T : ℝ => Real.exp (T * E) * (partZ T x).re) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun T : ℝ => th ^ (T / ℓ)) atTop (𝓝 0) := by
      have h4 : ∀ T : ℝ, th ^ (T / ℓ) = Real.exp (-(T * (-Real.log th / ℓ))) := fun T => by
        rw [Real.rpow_def_of_pos hth0]; congr 1; field_simp
      simp_rw [h4]
      have h5 : 0 < -Real.log th / ℓ := div_pos (neg_pos.2 (Real.log_neg hth0 hth1)) hℓ
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const h5))
    exact squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) (by filter_upwards [eventually_ge_atTop (2 * ℓ)] with T hT using h2 T hT) h3
  refine ⟨E, fun T hT => hpos T (by linarith), hlim, ?_⟩
  have h3 : Tendsto (fun T : ℝ => T⁻¹ * Real.log (Real.exp (T * E) * (partZ T x).re) - E) atTop (𝓝 (0 * 0 - E)) := by
    refine (tendsto_inv_atTop_zero.mul ?_).sub_const E
    have h8 := (Real.continuousAt_log one_ne_zero).tendsto.comp hlim
    rwa [Real.log_one] at h8
  rw [zero_mul, zero_sub] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * ℓ)] with T hT
  have hT0 : 0 < T := by linarith
  have h4 : partZ T x = (((partZ T x).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact partZ_im hT0 x)
  have h5 : ‖partZ T x‖ = (partZ T x).re := by
    nth_rw 1 [h4]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos T hT)]
  rw [h5, Real.log_mul (Real.exp_pos _).ne' (hpos T hT).ne', Real.log_exp]
  field_simp; ring

/-- **No zeros at `λ ≥ 0`, for every length `T > 0`** (appendix A). -/
theorem partZ_ne_zero {x : ℝ} (hx : 0 ≤ x) {T : ℝ} (hT : 0 < T) : partZ T x ≠ 0 := by
  obtain ⟨w, hw1, hk, hw5⟩ := exists_w (show -1 ≤ x by linarith)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw0 : 0 < w := by linarith
  have hℓ : 0 < Real.log 2 / w := by positivity
  intro h2
  rcases le_or_gt T (3 * (Real.log 2 / w)) with h1 | h1
  · have h3 := short_paths (Z := fun T => partZ T x) (fun T hT => tendsto_partZ hT one_pos x) hx hw1 hk hT h1
    beta_reduce at h3
    rw [h2, Complex.zero_re] at h3
    exact lt_irrefl _ h3
  · obtain ⟨E, hE, -, -⟩ := lowest_real hw1 hk hw5
    have h3 := hE T (by linarith)
    have h4 : th ^ (T / (Real.log 2 / w)) < 1 := Real.rpow_lt_one th_pos.le th_lt_one (by positivity)
    rw [h2, zero_sub, norm_neg, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h3
    nlinarith [Real.exp_pos (-(T * E))]

/-- **All zeros of the partition function are negative**, for every length `T > 0`. -/
theorem partZ_zeros {T : ℝ} (hT : 0 < T) (z : ℂ) (hz : partZ T z = 0) : z.im = 0 ∧ z.re < 0 := by
  have h1 : z.im = 0 := by
    by_contra h2
    exact (leeYang_partZ hT).ne_zero ⟨((0 : ℝ) : ℂ), partZ_ne_zero le_rfl hT⟩ h2 hz
  refine ⟨h1, ?_⟩
  by_contra h2
  have h3 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1)
  rw [h3] at hz
  exact partZ_ne_zero (not_lt.1 h2) hT hz

/-- The free energy is at least `c x - c³` for every `c > 0`. -/
lemma level_ge {x E : ℝ} (hx : 0 ≤ x) (hE : Tendsto (fun T : ℝ => T⁻¹ * Real.log ‖partZ T x‖) atTop (𝓝 (-E))) {c : ℝ} (hc : 0 < c) : c * x - c ^ 3 ≤ E := by
  have h1 : Tendsto (fun T : ℝ => -(T⁻¹ * Real.log ‖partZ T x‖)) atTop (𝓝 E) := by have := hE.neg; rwa [neg_neg] at this
  refine ge_of_tendsto h1 ?_
  have hs : 0 < Real.sqrt (2 * c) := Real.sqrt_pos.2 (by positivity)
  filter_upwards [eventually_ge_atTop (1 / (2 * Real.sqrt (2 * c))), eventually_gt_atTop 0] with T hT hT0
  have h2 := norm_partZ_le hT0 hc (x : ℂ) (C := c ^ 3 - c * x) fun v => by
    rw [Complex.ofReal_im, Complex.ofReal_re]; nlinarith [mul_nonneg hc.le (sq_nonneg v)]
  have h3 : 1 / (2 * T * Real.sqrt (2 * c)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)] at hT
    rw [div_le_one (by positivity)]; linarith
  have h4 : ‖partZ T x‖ ≤ Real.exp (T * (c ^ 3 - c * x)) := h2.trans (mul_le_of_le_one_right (Real.exp_pos _).le h3)
  have h5 : 0 < ‖partZ T x‖ := norm_pos_iff.2 fun h => by
    have := (partZ_zeros hT0 _ h).2
    rw [Complex.ofReal_re] at this; linarith
  have h6 := Real.log_le_log h5 h4
  rw [Real.log_exp] at h6
  have h7 := mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hT0.le)
  rw [show T⁻¹ * (T * (c ^ 3 - c * x)) = c ^ 3 - c * x by field_simp] at h7
  linarith

/-- **`|Z_T(-a)|` is not smaller than every exponential of `T`.** `H` has an eigenvalue at `λ = -a`, so that the series (3.11) has a finite radius of convergence. -/
lemma partZ_not_small {a : ℝ} (ha : 0 < a) : ∃ B : ℝ, ∃ᶠ T : ℝ in atTop, Real.exp (-(B * T)) ≤ ‖partZ T ((-a : ℝ) : ℂ)‖ := by
  have hp : (-Complex.I).im < 0 := by simp
  obtain ⟨q₁⟩ := exists_level hp ha
  obtain ⟨μ, hμ⟩ : ∃ μ : (Σ E : ℂ, Fin (algMult (Vp (-Complex.I) ((-a : ℝ) : ℂ)) E)) → ℂ, ∀ q, μ q = Complex.exp (-(((1 : ℝ) : ℂ) * q.1)) := ⟨_, fun _ => rfl⟩
  have hs : Summable fun q => ‖μ q‖ := by simp_rw [hμ]; exact (trace_formula hp _ one_pos).2.1
  have hn : 0 < ‖μ q₁‖ := by rw [hμ]; exact norm_pos_iff.2 (Complex.exp_ne_zero _)
  obtain ⟨q, hq, hq1⟩ := exists_between hn
  have h1 := SpectralDet.frequently_lt_powerSum hs hq hq1
  have h2 : ∀ k : ℕ, 1 ≤ k → SpectralDet.psum μ k = partZ k ((-a : ℝ) : ℂ) := fun k hk => by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [← (trace_formula hp ((-a : ℝ) : ℂ) hk0).1.tsum_eq]
    refine tsum_congr fun q => ?_
    rw [hμ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨-Real.log q, tendsto_natCast_atTop_atTop.frequently ((h1.and_eventually (eventually_ge_atTop 1)).mono ?_)⟩
  rintro k ⟨h3, hk⟩
  rw [h2 k hk] at h3
  refine le_trans (le_of_eq ?_) h3.le
  rw [neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hq]

lemma zeroCount_eq_zero {f : ℂ → ℂ} {a : ℝ} (h : ∀ x ∈ Ioo (-a) 0, f ((x : ℝ) : ℂ) ≠ 0) : zeroCount f a = 0 := by
  rw [zeroCount]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_
  by_cases h1 : AnalyticAt ℂ f x
  · have h2 : analyticOrderAt f x = 0 := h1.analyticOrderAt_eq_zero.2 (h x hx)
    rw [analyticOrderNatAt, h2]; rfl
  · rw [analyticOrderNatAt, analyticOrderAt_of_not_analyticAt h1]; rfl

/-- **THEOREM 2, STEPS 2 TO 4, WITHOUT ANY PREMISE.** `partZ T z` is the limit of the integrals (3.10) over closed paths, the functional integral of the `φ³` theory with imaginary coupling on a circle of the length
`T`. There are a real number `lam₀ ≤ -1`, a function `E₀`, and a function `N` with the following properties.
* `E₀` is analytic in the plane without `(-∞, lam₀]`, real on `(lam₀, ∞)`, and has no analytic continuation to a neighbourhood of `lam₀`; `Im E₀' > 0` for `Im z > 0`.
* `E₀` is the energy of the vacuum: `-(1/T) ln |Z_T(z)| → Re E₀(z)` for `T → ∞` in the plane without `(-∞, -1]`, and `exp (T E₀(x)) Z_T(x) → 1` at real `x > -1`.
* For every `T > 0` all zeros of `Z_T` are negative. For every `a > 0` the number of zeros in `(-a, 0)`, divided by `T`, tends to `N a`. The density `N` is nondecreasing and continuous, zero for
  `a ≤ |lam₀|` and positive for `a > |lam₀|`.
* Eq. (3.5): `Im E₀(-a ± i0) = ∓ π N(a)` for every `a > 0`.  Eq. (3.6): `E₀(z) - E₀(0) = z [E₀'(0) + z ∫ N(a)/(a² (a + z)) da]` with an absolutely convergent integral over `a > |lam₀|`.
`E₀(z)` is the lowest eigenvalue of the operator `-d²/du² + i (u³ + z u)`: `KernelOp.lowest_level_operator`. -/
theorem false_vacuum_one_dim : ∃ (lam₀ : ℝ) (E₀ : ℂ → ℂ) (N : ℝ → ℝ), lam₀ ≤ -1 ∧ DifferentiableOn ℂ E₀ (cutPlane lam₀) ∧ (∀ x : ℝ, lam₀ < x → (E₀ x).im = 0) ∧
    (¬ ∃ g : ℂ → ℂ, AnalyticAt ℂ g lam₀ ∧ ∀ᶠ x : ℝ in 𝓝[>] lam₀, g x = E₀ x) ∧ (∀ z : ℂ, 0 < z.im → 0 < (deriv E₀ z).im) ∧
    (∀ z ∈ cutPlane (-1), Tendsto (fun T : ℝ => -(T⁻¹ * Real.log ‖partZ T z‖)) atTop (𝓝 (E₀ z).re)) ∧
    (∀ x : ℝ, -1 < x → Tendsto (fun T : ℝ => Complex.exp (T * E₀ x) * partZ T x) atTop (𝓝 1)) ∧
    (∀ T : ℝ, 0 < T → ∀ z, partZ T z = 0 → z.im = 0 ∧ z.re < 0) ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun T : ℝ => (zeroCount (partZ T) a : ℝ) / T) atTop (𝓝 (N a))) ∧
    MonotoneOn N (Ioi 0) ∧ ContinuousOn N (Ioi 0) ∧ (∀ a : ℝ, 0 < a → a ≤ |lam₀| → N a = 0) ∧ (∀ a : ℝ, |lam₀| < a → 0 < N a) ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun δ : ℝ => (E₀ (((-a : ℝ) : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (-(π * N a)))) ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun δ : ℝ => (E₀ (((-a : ℝ) : ℂ) - δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (π * N a))) ∧
    ∀ z ∈ cutPlane lam₀, IntegrableOn (fun a : ℝ => (N a : ℂ) * ((a : ℂ) ^ 2 * ((a : ℂ) + z))⁻¹) (Ioi |lam₀|) ∧
      E₀ z = E₀ 0 + z * (deriv E₀ 0 + z * ∫ a in Ioi |lam₀|, (N a : ℂ) * ((a : ℂ) ^ 2 * ((a : ℂ) + z))⁻¹) := by
  have hgrow : Growth (atTop : Filter ℝ) (fun T => T) partZ (9 / 4) := by
    refine ⟨by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with T hT z using norm_partZ_growth hT z
  have hbd : ∀ K : Set ℂ, IsCompact K → ∃ C, ∀ᶠ T : ℝ in atTop, ∀ z ∈ K, ‖partZ T z‖ ≤ Real.exp (C * T) := fun K hK => by
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨9 / 4 * (1 + |M|) ^ (3 / 2 : ℝ), ?_⟩
    filter_upwards [hgrow.le_circle, eventually_ge_atTop 0] with T hT hT0 z hz
    refine (hT z |M| ((mem_closedBall_zero_iff.1 (hM hz)).trans (le_abs_self M)) hT0).trans (le_of_eq ?_)
    congr 1; ring
  have hpos0 : ∀ᶠ T : ℝ in atTop, LeeYang (partZ T) := by filter_upwards [eventually_gt_atTop 0] with T hT using leeYang_partZ hT
  obtain ⟨Φ, hfam⟩ := exists_family (l := (atTop : Filter ℝ)) (V := fun T => T) (Z := partZ) tendsto_id hpos0
    (by filter_upwards [eventually_gt_atTop 0] with T hT x hx h
        have h7 := (partZ_zeros hT _ h).2
        rw [Complex.ofReal_re] at h7; linarith) hbd fun x hx => by
      obtain ⟨E, -, -, h⟩ := real_level (show -1 ≤ x by linarith)
      exact ⟨_, h⟩
  -- the free energy at real points
  have hΦE : ∀ x : ℝ, 0 < x → ∀ E : ℝ, Tendsto (fun T : ℝ => T⁻¹ * Real.log ‖partZ T x‖) atTop (𝓝 (-E)) → (Φ x).re = E := fun x hx E hE => by
    have h1 := tendsto_nhds_unique (hfam.conv x (Or.inr (by rw [Complex.ofReal_re]; exact hx))) hE
    linarith
  -- the free energy is not affine
  have hna : ¬ ∃ a b : ℂ, ∀ z ∈ cutPlane 0, Φ z = a * z + b := by
    rintro ⟨a, b, hab⟩
    set c : ℝ := |a.re| + 1 with hc
    have hc0 : 0 < c := by positivity
    set x : ℝ := |b.re| + c ^ 3 + 1 with hx
    have hx0 : 0 < x := by positivity
    obtain ⟨E, -, -, hE⟩ := real_level (show -1 ≤ x by linarith)
    have h1 := level_ge hx0.le hE hc0
    have h2 := hΦE x hx0 E hE
    rw [hab x (Or.inr (by rw [Complex.ofReal_re]; exact hx0))] at h2
    have h3 : (a * (x : ℂ) + b).re = a.re * x + b.re := by simp
    rw [h3] at h2
    have h4 := le_abs_self a.re
    have h5 := le_abs_self b.re
    nlinarith
  -- no zeros in `(-1, 0)`
  have hδN : Tendsto (fun T : ℝ => T⁻¹ * (zeroCount (partZ T) 1 : ℝ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    rw [zeroCount_eq_zero fun x hx h => ?_, Nat.cast_zero, mul_zero]
    obtain ⟨E, h1, -, -⟩ := real_level hx.1.le
    have h2 := h1 T hT
    rw [h, Complex.zero_re] at h2; exact lt_irrefl _ h2
  obtain ⟨lam₀, E₀, N, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hfam.edge hgrow (fun a ha => partZ_not_small ha) one_pos hδN hna
  -- the free energy in the plane without `(-∞, -1]`
  have hreg : ∀ x : ℝ, (x : ℂ) ∈ cutPlane (-1) → -1 < x := fun x hx => by
    rcases hx with h | h
    · rw [Complex.ofReal_im] at h; exact absurd rfl h
    · rwa [Complex.ofReal_re] at h
  obtain ⟨Φ₁, k1, k2, k3, -, -, -⟩ := limit_of_leeYang (l := (atTop : Filter ℝ)) (cutMap (a := -1) (x₀ := 1) (by norm_num)) (fun z hz => Or.inl hz) (V := fun T => T) (Z := partZ)
    (eventually_gt_atTop 0) (by
      filter_upwards [eventually_ge_atTop 2] with T hT
      refine ⟨leeYang_partZ (by linarith), ((0 : ℝ) : ℂ), fun h => ?_⟩
      have := (partZ_zeros (show 0 < T by linarith) _ h).2
      rw [Complex.ofReal_re] at this; exact lt_irrefl _ this)
    (fun K _ hK => by
      filter_upwards [eventually_ge_atTop 2] with T hT x hx h
      obtain ⟨E, m1, -, -⟩ := real_level (hreg x (hK x hx)).le
      have m2 := m1 T hT
      rw [h, Complex.zero_re] at m2; exact lt_irrefl _ m2) (fun K _ hK => hbd K hK) one_pos fun x _ hx => by
      obtain ⟨E, -, -, h⟩ := real_level (hreg x hx).le
      exact ⟨_, h⟩
  have hsub : cutPlane (-1) ⊆ cutPlane lam₀ := fun z hz => by
    rcases hz with h | h
    · exact Or.inl h
    · exact Or.inr (by have h' : -1 < z.re := h
                       linarith)
  have hconn : IsPreconnected (cutPlane (-1)) := isPreconnected_of_discMap (cutMap (a := -1) (x₀ := 1) (by norm_num))
  have hE1 : EqOn Φ₁ E₀ (cutPlane (-1)) := by
    refine eqOn_of_interval (isOpen_cutPlane _) hconn k1 (h2.mono hsub) (p := 1) (Or.inr (by rw [Complex.ofReal_re]; norm_num)) ?_
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hx1 : (x : ℂ) ∈ cutPlane (-1) := Or.inr (by rw [Complex.ofReal_re]; linarith)
    have hx0 : (x : ℂ) ∈ cutPlane 0 := Or.inr (by rw [Complex.ofReal_re]; exact hx)
    rw [h3 hx0]
    refine Complex.ext ?_ (by rw [k2 x hx1, hfam.real x hx])
    obtain ⟨E, -, -, hE⟩ := real_level (show -1 ≤ x by linarith)
    rw [hΦE x hx E hE]
    have m1 := tendsto_nhds_unique (k3 x hx1) hE.neg
    rwa [neg_neg] at m1
  refine ⟨lam₀, E₀, N, h1, h2, h4, h5, h14, fun z hz => ?_, fun x hx => ?_, fun T hT => partZ_zeros hT, fun a ha => ?_, h7, h8, h9, h10, h11, h12, h13⟩
  · rw [← hE1 hz]; exact k3 z hz
  · -- the real axis
    obtain ⟨E, -, m1, m2⟩ := real_level hx.le
    have hx1 : (x : ℂ) ∈ cutPlane (-1) := Or.inr (by rw [Complex.ofReal_re]; exact hx)
    have m3 : (E₀ x).re = E := by
      have m4 := tendsto_nhds_unique (k3 x hx1) m2.neg
      rw [neg_neg, hE1 hx1] at m4; exact m4
    have m5 : E₀ x = ((E : ℝ) : ℂ) := Complex.ext (by rw [m3, Complex.ofReal_re]) (by rw [h4 x (by linarith), Complex.ofReal_im])
    have m6 := (Complex.continuous_ofReal.tendsto _).comp m1
    rw [Complex.ofReal_one] at m6
    refine m6.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have m7 : partZ T x = (((partZ T x).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact partZ_im hT x)
    rw [Function.comp_apply, m5]
    nth_rw 2 [m7]
    push_cast; ring
  · refine (h6 a ha).congr fun T => ?_
    rw [div_eq_inv_mul]

end NoPremise

end FalseVacuum

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal ComplexConjugate Real

namespace KernelOp

open RingLaw FalseVacuum LeeYangCubic CompactSpec FreeEnergy

/-! ### Step 5 of the proof of Theorem 2: the lowest eigenvalue is simple -/

section StepFive

/-- **The real part of the continued energy is the smallest of all** (Step 3): the radius of convergence of the series (3.11) is the smallest `|exp (E_n)|`, and `|Z_k|^(1/k) → exp (-Re E₀)`. -/
lemma energy_le_level {E₀ : ℂ → ℂ} {z : ℂ} (hre : Tendsto (fun T : ℝ => -(T⁻¹ * Real.log ‖partZ T z‖)) atTop (𝓝 (E₀ z).re)) {κ : ℝ} (hκ : 0 < κ) (q : Σ E : ℂ, Fin (algMult (Vk κ z) E)) :
    (E₀ z).re ≤ q.1.re := by
  obtain ⟨μ, hμ⟩ : ∃ μ : (Σ E : ℂ, Fin (algMult (Vk κ z) E)) → ℂ, ∀ q, μ q = Complex.exp (-(((1 : ℝ) : ℂ) * q.1)) := ⟨_, fun _ => rfl⟩
  have hs : Summable fun q => ‖μ q‖ := by simp_rw [hμ]; exact (trace_bound_line hκ z (pot_Vk hκ z).low one_pos).1
  have h1 : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * Real.log ‖∑' q, μ q ^ k‖) atTop (𝓝 (-(E₀ z).re)) := by
    have h2 := (hre.comp tendsto_natCast_atTop_atTop).neg
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h3 : ∑' q, μ q ^ k = partZ k z := by
      rw [← (trace_formula_line hκ z hk0).tsum_eq]
      refine tsum_congr fun q => ?_
      rw [hμ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [Function.comp_apply, neg_neg, h3]
  have h4 := (exp_eq_max_norm hs ⟨q, by rw [hμ]; exact Complex.exp_ne_zero _⟩ h1).2 q
  rw [hμ, norm_cexp_mul, Real.exp_le_exp, one_mul] at h4
  linarith

/-- **`exp (T E₀) Z_T` tends to one in the cut plane.** The terms of the sum `∑ exp (-T (E_n - E₀))` do not increase with `T`, so that it is bounded on compact subsets, uniformly for `T ≥ 1`. It tends to one for `λ > 0`; theorem of Vitali. The
hypotheses are the properties of `E₀` in `false_vacuum_one_dim`. -/
theorem ratio_tendsto_one {lam₀ : ℝ} {E₀ : ℂ → ℂ} (hlam₀ : lam₀ ≤ -1) (hE₀d : DifferentiableOn ℂ E₀ (cutPlane lam₀))
    (hre : ∀ z ∈ cutPlane (-1), Tendsto (fun T : ℝ => -(T⁻¹ * Real.log ‖partZ T z‖)) atTop (𝓝 (E₀ z).re))
    (hone : ∀ x : ℝ, -1 < x → Tendsto (fun T : ℝ => Complex.exp (T * E₀ x) * partZ T x) atTop (𝓝 1)) :
    ∀ z ∈ cutPlane lam₀, Tendsto (fun T : ℝ => Complex.exp (T * E₀ z) * partZ T z) atTop (𝓝 1) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℂ → ℂ, ∀ T z, R T z = Complex.exp (T * E₀ z) * partZ T z := ⟨_, fun _ _ => rfl⟩
  have hRd : ∀ᶠ T : ℝ in atTop, DifferentiableOn ℂ (R T) (cutPlane lam₀) := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [show R T = fun z => Complex.exp (T * E₀ z) * partZ T z from funext (hR T)]
    exact (hE₀d.const_mul _).cexp.mul (partZ_entire hT).differentiableOn
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℝ, ∀ z, F z = Real.exp (1 * Ck 1 z) / (2 * Real.sinh (1 * Real.sqrt (2 * 1))) := ⟨_, fun _ => rfl⟩
  have hFc : Continuous F := by
    rw [show F = fun z => Real.exp (1 * Ck 1 z) / (2 * Real.sinh (1 * Real.sqrt (2 * 1))) from funext hF]
    unfold Ck; fun_prop
  -- off the cut of the smaller domain the terms do not increase with `T`
  have hoff : ∀ T : ℝ, 1 ≤ T → ∀ z ∈ cutPlane (-1), ‖R T z‖ ≤ Real.exp (E₀ z).re * F z := fun T hT z hz => by
    have hT0 : 0 < T := by linarith
    obtain ⟨h1, h2⟩ := trace_bound_line one_pos z (pot_Vk one_pos z).low one_pos
    have h3 : ∀ q : Σ E : ℂ, Fin (algMult (Vk 1 z) E), ‖Complex.exp (T * E₀ z) * Complex.exp (-((T : ℂ) * q.1))‖ ≤ Real.exp (E₀ z).re * ‖Complex.exp (-(((1 : ℝ) : ℂ) * q.1))‖ := fun q => by
      rw [norm_mul, norm_cexp_mul, norm_cexp_mul, Complex.norm_exp, Complex.re_ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 := energy_le_level (hre z hz) one_pos q
      nlinarith
    have h4 := (trace_formula_line one_pos z hT0).mul_left (Complex.exp (T * E₀ z))
    rw [hR, ← h4.tsum_eq]
    refine (tsum_of_norm_bounded (h1.mul_left (Real.exp (E₀ z).re)).hasSum h3).trans ?_
    rw [tsum_mul_left, hF]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hRb : ∀ K ⊆ cutPlane lam₀, IsCompact K → ∃ C, ∀ᶠ T : ℝ in atTop, ∀ z ∈ K, ‖R T z‖ ≤ C := by
    intro K hK hKc
    obtain ⟨δ, hδ, hδK⟩ := hKc.exists_cthickening_subset_open (isOpen_cutPlane lam₀) hK
    have hcont : ContinuousOn (fun z => Real.exp (E₀ z).re * F z) (cthickening δ K) :=
      (Real.continuous_exp.comp_continuousOn (Complex.continuous_re.comp_continuousOn (hE₀d.continuousOn.mono hδK))).mul hFc.continuousOn
    obtain ⟨B, hB⟩ := (hKc.cthickening.image_of_continuousOn hcont).isBounded.subset_closedBall 0
    have hB' : ∀ z ∈ cthickening δ K, Real.exp (E₀ z).re * F z ≤ B := fun z hz => by
      have h2 := hB (mem_image_of_mem _ hz)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h2
      exact (le_abs_self _).trans h2
    refine ⟨B, ?_⟩
    filter_upwards [hRd, eventually_ge_atTop 1] with T hTd hT z hz
    by_cases hz0 : z ∈ cutPlane (-1)
    · exact (hoff T hT z hz0).trans (hB' z (self_subset_cthickening K hz))
    · -- by continuity: a point on the cut is a limit of points off the cut
      have h2 : Tendsto (fun s : ℝ => z + s * Complex.I) (𝓝[>] 0) (𝓝 z) := by
        have h3 : Continuous fun s : ℝ => z + s * Complex.I := by fun_prop
        have h4 := h3.tendsto 0
        rw [Complex.ofReal_zero, zero_mul, add_zero] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      have h3 : Tendsto (fun s : ℝ => ‖R T (z + s * Complex.I)‖) (𝓝[>] 0) (𝓝 ‖R T z‖) :=
        ((hTd.continuousOn.continuousAt ((isOpen_cutPlane lam₀).mem_nhds (hK hz))).tendsto.comp h2).norm
      refine le_of_tendsto h3 ?_
      have hzi : z.im = 0 := by by_contra h; exact hz0 (Or.inl h)
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      refine (hoff T hT _ (Or.inl ?_)).trans (hB' _ ?_)
      · have h5 : (z + s * Complex.I).im = s := by simp [hzi]
        rw [h5]; exact hs.1.ne'
      · refine mem_cthickening_of_dist_le _ z δ K hz ?_
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
        exact hs.2.le
  have hRlim : ∀ x : ℝ, 0 < x → Tendsto (fun T : ℝ => R T x) atTop (𝓝 1) := fun x hx => (hone x (by linarith)).congr fun T => (hR T x).symm
  have hx0 : ∀ x : ℝ, |x - 1| < 1 → 0 < x := fun x hx => by have := (abs_lt.1 hx).1; linarith
  have hlam1 : lam₀ < 1 := by linarith
  obtain ⟨G, hG, hGloc⟩ := vitali_on (l := atTop) (cutMap hlam1) hRd hRb one_pos fun x hx _ => ⟨1, hRlim x (hx0 x hx)⟩
  have h1mem' : ((1 : ℝ) : ℂ) ∈ cutPlane lam₀ := Or.inr (by simpa using hlam1)
  have hG1 : EqOn G (fun _ => 1) (cutPlane lam₀) := eqOn_of_real (isOpen_cutPlane lam₀)
    (isPreconnected_of_discMap (cutMap hlam1)) hG (differentiableOn_const 1) h1mem' one_pos fun x hx hxU =>
      tendsto_nhds_unique (hGloc.tendsto_at hxU) (hRlim x (hx0 x hx))
  intro z hz
  have h2 := hGloc.tendsto_at hz
  rw [hG1 hz] at h2
  exact h2.congr fun T => hR T z

/-- **The energy `E₀` is an algebraically simple eigenvalue of `H = -d²/dx² + i (u³ + z u)` on the line `u = x - i κ`, and all other eigenvalues have a larger real part**, for every `z` in the cut plane. The sum of the terms
`exp (-T (E_n - E₀))` tends to one; only the terms with `Re E_n = Re E₀` survive, finitely many oscillations, and so there is a single one, with `E_n = E₀`. The hypotheses are properties of `E₀` that `false_vacuum_one_dim` states without premises. -/
theorem lowest_level_operator {lam₀ : ℝ} {E₀ : ℂ → ℂ} (hlam₀ : lam₀ ≤ -1) (hE₀d : DifferentiableOn ℂ E₀ (cutPlane lam₀))
    (hre : ∀ z ∈ cutPlane (-1), Tendsto (fun T : ℝ => -(T⁻¹ * Real.log ‖partZ T z‖)) atTop (𝓝 (E₀ z).re))
    (hone : ∀ x : ℝ, -1 < x → Tendsto (fun T : ℝ => Complex.exp (T * E₀ x) * partZ T x) atTop (𝓝 1)) {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : z ∈ cutPlane lam₀) :
    SimpleLevel (Vk κ z) (E₀ z) ∧ ∀ E, LevelOf (Vk κ z) E → E ≠ E₀ z → (E₀ z).re < E.re := by
  have hlim := ratio_tendsto_one hlam₀ hE₀d hre hone z hz
  -- the terms for the times `k τ`
  have key : ∀ τ : ℝ, 0 < τ → ∃ q₀ : Σ E : ℂ, Fin (algMult (Vk κ z) E), Complex.exp (-((τ : ℂ) * (q₀.1 - E₀ z))) = 1 ∧ ∀ q, q ≠ q₀ → (E₀ z).re < q.1.re := fun τ hτ => by
    obtain ⟨ν, hν⟩ : ∃ ν : (Σ E : ℂ, Fin (algMult (Vk κ z) E)) → ℂ, ∀ q, ν q = Complex.exp (-((τ : ℂ) * (q.1 - E₀ z))) := ⟨_, fun _ => rfl⟩
    have e1 : ∀ q, ν q = Complex.exp (τ * E₀ z) * Complex.exp (-((τ : ℂ) * q.1)) := fun q => by rw [hν, ← Complex.exp_add]; congr 1; ring
    have hs : Summable fun q => ‖ν q‖ := by
      simp_rw [e1, norm_mul]; exact (trace_bound_line hκ z (pot_Vk hκ z).low hτ).1.mul_left _
    have h1 : Tendsto (fun k : ℕ => ∑' q, ν q ^ k) atTop (𝓝 1) := by
      have h2 : Tendsto (fun k : ℕ => (k : ℝ) * τ) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hτ
      refine (hlim.comp h2).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      rw [Function.comp_apply, ← ((trace_formula_line hκ z (show 0 < (k : ℝ) * τ by positivity)).mul_left _).tsum_eq]
      refine tsum_congr fun q => ?_
      rw [e1, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 2 <;> · push_cast; ring
    have h2 : ∀ᶠ k : ℕ in atTop, ‖∑' q, ν q ^ k‖ ≤ 2 := by
      have h3 := h1.norm
      rw [norm_one] at h3
      exact h3.eventually (ge_mem_nhds (by norm_num))
    obtain ⟨q₀, h3, h4⟩ := unique_of_powerSum_tendsto_one hs (norm_le_one_of_bounded hs h2) h1
    refine ⟨q₀, by rw [← hν]; exact h3, fun q hq => ?_⟩
    have h5 := h4 q hq
    rw [hν, norm_cexp_mul, Real.exp_lt_one_iff, Complex.sub_re] at h5
    nlinarith
  obtain ⟨q₀, h1, h2⟩ := key 1 one_pos
  have hre0 : ∀ (τ : ℝ) (q : Σ E : ℂ, Fin (algMult (Vk κ z) E)), 0 < τ → Complex.exp (-((τ : ℂ) * (q.1 - E₀ z))) = 1 → q.1.re = (E₀ z).re := fun τ q hτ h3 => by
    have h4 := congrArg norm h3
    rw [norm_cexp_mul, norm_one, Real.exp_eq_one_iff, Complex.sub_re] at h4
    have h5 : τ * (q.1.re - (E₀ z).re) = 0 := by linarith
    have h6 := (mul_eq_zero.1 h5).resolve_left hτ.ne'
    linarith
  -- the same term for all times
  have h3 : ∀ τ : ℝ, 0 < τ → Complex.exp (-((τ : ℂ) * (q₀.1 - E₀ z))) = 1 := fun τ hτ => by
    obtain ⟨q₁, h4, -⟩ := key τ hτ
    have h5 : q₁ = q₀ := by
      by_contra hne
      have h6 := h2 q₁ hne
      rw [hre0 τ q₁ hτ h4] at h6
      exact lt_irrefl _ h6
    rwa [h5] at h4
  have h4 : q₀.1 = E₀ z := by
    by_contra hne
    have hd : 0 < ‖q₀.1 - E₀ z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h3 (1 / ‖q₀.1 - E₀ z‖) (by positivity))
    have h5 := congrArg norm hn
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hd.ne', norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_ofNat, mul_one] at h5
    rcases eq_or_ne n 0 with h6 | h6
    · rw [h6] at h5; norm_num at h5
    · have h7 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h6
      nlinarith [Real.pi_gt_three]
  have h5 := simple_of_lowest hκ (q₀ := q₀) fun q hq => by rw [h4]; exact h2 q hq
  rwa [h4] at h5

end StepFive

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate ContDiff Real

namespace KernelOp

open RingLaw FalseVacuum LeeYangCubic CompactSpec FreeEnergy
open SpectralDet (Levels bf psum)

/-! ### The point `lam₀` -/

section EndPoint

/-- The eigenvalues of `H` on the line `u = x + p`, repeated according to their algebraic multiplicity, as functions of the linear coupling. -/
def lev (p l : ℂ) (q : Σ E : ℂ, Fin (algMult (Vp p l) E)) : ℂ := q.1

/-- The power sums of the Boltzmann factors are the partition functions. -/
lemma psum_lev {p : ℂ} (hp : p.im < 0) (l : ℂ) {τ : ℝ} (hτ : 0 < τ) {k : ℕ} (hk : 1 ≤ k) : psum (bf (lev p) τ l) k = partZ (k * τ) l := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← (trace_formula hp l (show 0 < k * τ by positivity)).1.tsum_eq]
  refine tsum_congr fun q => ?_
  rw [bf, ← Complex.exp_nat_mul]
  congr 1
  rw [lev]; push_cast; ring

/-- **The eigenvalues of the cubic oscillator are levels with entire partition functions.** -/
theorem levels_oscillator {p : ℂ} (hp : p.im < 0) : Levels (lev p) where
  summ τ hτ l := (trace_formula hp l hτ).2.1
  bdd τ hτ l₀ := by
    obtain ⟨F, hF⟩ : ∃ F : ℂ → ℝ, ∀ l : ℂ, F l = Real.exp (τ * (l.im ^ 2 / (4 * -p.im) + -p.im * ‖l‖ + (-p.im) ^ 3)) / (2 * Real.sinh (τ * Real.sqrt (2 * -p.im))) := ⟨_, fun _ => rfl⟩
    have h1 : Continuous F := by
      rw [show F = fun l : ℂ => Real.exp (τ * (l.im ^ 2 / (4 * -p.im) + -p.im * ‖l‖ + (-p.im) ^ 3)) / (2 * Real.sinh (τ * Real.sqrt (2 * -p.im))) from funext hF]
      fun_prop
    refine ⟨F l₀ + 1, ?_⟩
    filter_upwards [(h1.tendsto l₀).eventually (gt_mem_nhds (lt_add_one (F l₀)))] with l hl
    refine le_trans ?_ hl.le
    rw [hF]
    exact (trace_formula hp l hτ).2.2
  entire τ hτ k hk := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [show (fun l => psum (bf (lev p) τ l) k) = partZ (k * τ) from funext fun l => psum_lev hp l hτ hk]
    exact partZ_entire (by positivity)

/-- **The lowest eigenvalue is not simple at `lam₀`.** `E₀(x)` is a simple eigenvalue for real `x > lam₀`, real, all other eigenvalues have a larger real part, and `E₀` has no analytic continuation to a neighbourhood of `lam₀`. Then `E₀(x)` tends to a
real number `e` for `x ↓ lam₀`; `e` is an eigenvalue at `lam₀`, no eigenvalue has a smaller real part, and its algebraic multiplicity is at least two. The number `e` does not depend on the line. -/
theorem end_point {lam₀ : ℝ} (hlam₀ : lam₀ < 0) {E₀ : ℂ → ℂ} (hreal : ∀ x : ℝ, lam₀ < x → (E₀ x).im = 0)
    (hlow : ∀ p : ℂ, p.im < 0 → ∀ x : ℝ, lam₀ < x → SimpleLevel (Vp p x) (E₀ x) ∧ ∀ E, LevelOf (Vp p x) E → E ≠ E₀ x → (E₀ x).re < E.re)
    (hsing : ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G lam₀ ∧ ∀ᶠ x : ℝ in 𝓝[>] lam₀, G x = E₀ x) :
    ∃ e : ℝ, Tendsto (fun x : ℝ => (E₀ x).re) (𝓝[>] lam₀) (𝓝 e) ∧
      ∀ p : ℂ, p.im < 0 → LevelOf (Vp p lam₀) e ∧ (∀ E, LevelOf (Vp p lam₀) E → e ≤ E.re) ∧ 2 ≤ algMult (Vp p lam₀) e := by
  have key : ∀ p : ℂ, p.im < 0 → ∃ e : ℝ, Tendsto (fun x : ℝ => (E₀ x).re) (𝓝[>] lam₀) (𝓝 e) ∧ LevelOf (Vp p lam₀) e ∧ (∀ E, LevelOf (Vp p lam₀) E → e ≤ E.re) ∧ 2 ≤ algMult (Vp p lam₀) e := by
    intro p hp
    have hne : Nonempty (Σ E : ℂ, Fin (algMult (Vp p (lam₀ : ℂ)) E)) := by
      have h1 := exists_level hp (a := -lam₀) (by linarith)
      rwa [neg_neg] at h1
    have a1 : ∀ x : ℝ, lam₀ < x → ∃ q, lev p x q = E₀ x := fun x hx => by
      have k2 : algMult (Vp p x) (E₀ x) = 1 := (multiplicities hp _ _).2.2.2 (hlow p hp x hx).1
      exact ⟨⟨E₀ x, ⟨0, by rw [k2]; exact one_pos⟩⟩, rfl⟩
    have a2 : ∀ x : ℝ, lam₀ < x → ∀ q, (E₀ x).re ≤ (lev p x q).re := fun x hx q => by
      by_cases k2 : q.1 = E₀ x
      · exact le_of_eq (congrArg Complex.re k2).symm
      · exact ((hlow p hp x hx).2 q.1 ((multiplicities hp _ _).2.1.1 (Fin.pos q.2)) k2).le
    obtain ⟨e, h1, h2, q, h3, h4⟩ := (levels_oscillator hp).lowest_at_end hreal a1 a2 hne
    have h5 : q.1 = (e : ℂ) := h3
    have h6 : 0 < algMult (Vp p lam₀) e := by rw [← h5]; exact Fin.pos q.2
    refine ⟨e, h1, (multiplicities hp _ _).2.1.1 h6, fun E hE => h2 ⟨E, ⟨0, (multiplicities hp _ _).2.1.2 hE⟩⟩, ?_⟩
    obtain ⟨q', h7, h8⟩ := h4 hsing
    by_contra hcon
    have h9 : algMult (Vp p lam₀) (e : ℂ) = 1 := by omega
    have h10 : q'.1 = (e : ℂ) := h8
    refine h7 ?_
    obtain ⟨E₁, i⟩ := q
    obtain ⟨E₂, j⟩ := q'
    change E₁ = (e : ℂ) at h5
    change E₂ = (e : ℂ) at h10
    subst h5
    subst h10
    congr 1
    exact Fin.ext (by have := i.2; have := j.2; omega)
  obtain ⟨e, h1, -⟩ := key (-Complex.I) (by simp)
  refine ⟨e, h1, fun p hp => ?_⟩
  obtain ⟨e', h2, h3⟩ := key p hp
  have h4 : e = e' := tendsto_nhds_unique h1 h2
  rw [h4]; exact h3

/-- **THEOREM 2 AS PRINTED, WITHOUT PREMISES, with `Z_T = tr exp (-T H)`.** `H = -d²/du² + i (u³ + z u)` on a line `u = x + p` with `Im p < 0` (`Vp p z` is the potential). An eigenvalue is a number `E` for which `H ψ = E ψ` has a square integrable solution `ψ ≠ 0` (`LevelOf`);
it is algebraically simple if these solutions form a space of dimension one and `H χ = E χ + ψ` has no square integrable solution (`SimpleLevel`); `algMult` is the algebraic multiplicity.

There are a real number `lam₀ ≤ -1` and functions `E₀`, `N` such that
* `E₀` is analytic in the plane without `(-∞, lam₀]`, real on `(lam₀, ∞)`, and has no analytic continuation to a neighbourhood of `lam₀`;
* (a) for every `z` in this cut plane and on every line `E₀ z` is an algebraically simple eigenvalue of `H`, and all other eigenvalues have a larger real part;
* at the end of the cut, `z = lam₀`, the lowest eigenvalue is not simple: `E₀(x)` tends to a real number `e` for `x ↓ lam₀`; on every line `e` is an eigenvalue at `lam₀`, no eigenvalue has a smaller real part, and its algebraic multiplicity
  is at least two. So `lam₀` is the largest real number at which the lowest eigenvalue is not simple;
* (b) for every `T > 0` and every `z`, on every line, the sum of `exp (-T E)` over all eigenvalues with their algebraic multiplicities is `partZ T z`, Eq. (3.9); all zeros of `partZ T` are negative real numbers; the number of zeros in `(-a, 0)`, divided by `T`, tends to
  `N a`, which vanishes for `a ≤ |lam₀|` and is positive for `a > |lam₀|`; Eq. (3.5);
* (c) Eq. (3.6) holds in the cut plane, and `Im E₀' > 0` for `Im z > 0`. -/
theorem theorem_two_trace : ∃ (lam₀ : ℝ) (E₀ : ℂ → ℂ) (N : ℝ → ℝ), lam₀ ≤ -1 ∧ DifferentiableOn ℂ E₀ (cutPlane lam₀) ∧ (∀ x : ℝ, lam₀ < x → (E₀ x).im = 0) ∧
    (¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G lam₀ ∧ ∀ᶠ x : ℝ in 𝓝[>] lam₀, G x = E₀ x) ∧
    (∀ p : ℂ, p.im < 0 → ∀ z ∈ cutPlane lam₀, SimpleLevel (Vp p z) (E₀ z) ∧ ∀ E, LevelOf (Vp p z) E → E ≠ E₀ z → (E₀ z).re < E.re) ∧
    (∃ e : ℝ, Tendsto (fun x : ℝ => (E₀ x).re) (𝓝[>] lam₀) (𝓝 e) ∧
      ∀ p : ℂ, p.im < 0 → LevelOf (Vp p lam₀) e ∧ (∀ E, LevelOf (Vp p lam₀) E → e ≤ E.re) ∧ 2 ≤ algMult (Vp p lam₀) e) ∧
    (∀ p : ℂ, p.im < 0 → ∀ (z : ℂ) (T : ℝ), 0 < T → HasSum (fun q : Σ E : ℂ, Fin (algMult (Vp p z) E) => Complex.exp (-(T * q.1))) (partZ T z)) ∧
    (∀ T : ℝ, 0 < T → ∀ z, partZ T z = 0 → z.im = 0 ∧ z.re < 0) ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun T : ℝ => (zeroCount (partZ T) a : ℝ) / T) atTop (𝓝 (N a))) ∧
    (∀ a : ℝ, 0 < a → a ≤ |lam₀| → N a = 0) ∧ (∀ a : ℝ, |lam₀| < a → 0 < N a) ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun δ : ℝ => (E₀ (((-a : ℝ) : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (-(π * N a)))) ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun δ : ℝ => (E₀ (((-a : ℝ) : ℂ) - δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (π * N a))) ∧
    (∀ z ∈ cutPlane lam₀, IntegrableOn (fun a : ℝ => (N a : ℂ) * ((a : ℂ) ^ 2 * ((a : ℂ) + z))⁻¹) (Ioi |lam₀|) ∧
      E₀ z = E₀ 0 + z * (deriv E₀ 0 + z * ∫ a in Ioi |lam₀|, (N a : ℂ) * ((a : ℂ) ^ 2 * ((a : ℂ) + z))⁻¹)) ∧
    ∀ z : ℂ, 0 < z.im → 0 < (deriv E₀ z).im := by
  obtain ⟨lam₀, E₀, N, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, h14, h15, h16⟩ := false_vacuum_one_dim
  have ha : ∀ p : ℂ, p.im < 0 → ∀ z ∈ cutPlane lam₀, SimpleLevel (Vp p z) (E₀ z) ∧ ∀ E, LevelOf (Vp p z) E → E ≠ E₀ z → (E₀ z).re < E.re := fun p hp z hz => by
    obtain ⟨k1, k2⟩ := lowest_level_operator h1 h2 h6 h7 (κ := -p.im) (by linarith) hz
    exact ⟨simpleLevel_shift p.re (Vp_eq p z) k1, fun E hE => k2 E (levelOf_shift (-p.re) (Vk_eq p z) hE)⟩
  refine ⟨lam₀, E₀, N, h1, h2, h3, h4, ha, ?_, fun p hp z T hT => (trace_formula hp z hT).1, h8, h9, h12, h13, h14, h15, h16, h5⟩
  exact end_point (by linarith) h3 (fun p hp x hx => ha p hp x (Or.inr (by rw [Complex.ofReal_re]; exact hx))) h4

end EndPoint

end KernelOp

end
