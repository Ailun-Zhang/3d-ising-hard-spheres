import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Cluster expansion, 2: a covariance as a sum of positive parts of finite range

Eqs. (B.2) to (B.4) of Appendix B. `Psi c m` is the polynomial `Ψ_m(c)`, `c = cos θ`; `q` stands for `e^{-μ}`, so that `tanh (μ/2) = (1 - q)/(1 + q)`. `tsum_Psi` is
Eq. (B.2); `lev q r L j` is the spectrum of the part `C_n`, `n = j + 1`, up to a factor (the last level contains all the rest); `tl_le` is the bound of Eq. (B.4).

Finite-range decompositions of lattice Green functions into positive parts are due to D. C. Brydges, G. Guadagni, P. K. Mitter, J. Stat. Phys. 115, 415 (2004). The formula used here is a special
case of the method of R. Bauerschmidt, Probab. Theory Relat. Fields 157, 817 (2013), that has a closed form.
-/

section Part1

/-!
## The resolvent as a sum of positive pieces of finite range

For `|c| ≤ 1` and `0 < q < 1`, `λ₀ = (q + 1/q)/2`,
`1/(λ₀ - c) = (2 (1 - q)/(1 + q)) ∑ m, q ^ m * Psi c m`, where `(1 - c) Psi c m = 1 - T_m(c)` with the Chebyshev polynomial `T_m`.
`Psi c m` is a polynomial in `c` of degree `m - 1`, and `0 ≤ Psi c m ≤ m ^ 2`. If `c` is replaced by a mean over nearest
neighbors, `Psi c m` therefore has the range `m - 1`.

-/

open Finset

namespace ClusterExpansion

/-- `Psi c m = (1 - T_m(c))/(1 - c)`, defined by its recursion. -/
noncomputable def Psi (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (m + 2) => 2 * c * Psi c (m + 1) - Psi c m + 2

@[simp] lemma Psi_zero (c : ℝ) : Psi c 0 = 0 := rfl
@[simp] lemma Psi_one (c : ℝ) : Psi c 1 = 1 := rfl
lemma Psi_add_two (c : ℝ) (m : ℕ) : Psi c (m + 2) = 2 * c * Psi c (m + 1) - Psi c m + 2 := rfl

private lemma circle_aux {a b p q e f : ℝ} (ha : a * a + b * b = 1) (he : e * e + f * f = 1)
    (h1 : (1 - a) * p + b * q = 1 - e) (h2 : (1 - a) * q - b * p = -f) :
    (p * p + q * q) * (1 - a) = (1 - a) * p + b * q := by
  have h3 : ((1 - a) * p + b * q) ^ 2 + ((1 - a) * q - b * p) ^ 2 = (1 - e) ^ 2 + f ^ 2 := by rw [h1, h2]; ring
  have h4 : (p * p + q * q) * (2 - 2 * a) = 2 - 2 * e := by
    linear_combination h3 - (p * p + q * q) * ha + he
  linear_combination h4 / 2 - h1

/-- On the circle `Psi` is the square of a geometric sum (the kernel of Fejér). -/
lemma Psi_eq_sq {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) : Psi z.re m = ‖∑ j ∈ range m, z ^ j‖ ^ 2 := by
  have ha : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  have step : ∀ m : ℕ, ‖∑ j ∈ range (m + 2), z ^ j‖ ^ 2 =
      2 * z.re * ‖∑ j ∈ range (m + 1), z ^ j‖ ^ 2 - ‖∑ j ∈ range m, z ^ j‖ ^ 2 + 2 := by
    intro m
    have h1 : ∑ j ∈ range (m + 2), z ^ j = z * ∑ j ∈ range (m + 1), z ^ j + 1 := geom_sum_succ
    have h2 : ∑ j ∈ range (m + 1), z ^ j = z * ∑ j ∈ range m, z ^ j + 1 := geom_sum_succ
    have h4 : (1 - z) * ∑ j ∈ range (m + 1), z ^ j = 1 - z ^ (m + 1) := by
      have := geom_sum_mul z (m + 1)
      linear_combination -this
    have h3 : ‖∑ j ∈ range m, z ^ j‖ = ‖∑ j ∈ range (m + 1), z ^ j - 1‖ := by
      rw [h2, add_sub_cancel_right, norm_mul, hz, one_mul]
    have hu : ‖z ^ (m + 1)‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hu' : (z ^ (m + 1)).re * (z ^ (m + 1)).re + (z ^ (m + 1)).im * (z ^ (m + 1)).im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hu, one_pow]
    rw [h1, h3]
    generalize ∑ j ∈ range (m + 1), z ^ j = w at h4 ⊢
    generalize z ^ (m + 1) = u at h4 hu'
    have e1 := congrArg Complex.re h4
    have e2 := congrArg Complex.im h4
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at e1 e2
    have key := circle_aux (a := z.re) (b := z.im) (p := w.re) (q := w.im) (e := u.re) (f := u.im) ha hu'
      (by linear_combination e1) (by linear_combination e2)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    linear_combination (w.re * w.re + w.im * w.im) * ha + 2 * key
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih1 ih2 => rw [Psi_add_two, step, ih1, ih2]

/-- Every `c ∈ [-1, 1]` is the real part of a point on the circle. -/
lemma exists_circle {c : ℝ} (hc : |c| ≤ 1) : ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = c := by
  have h0 : 0 ≤ 1 - c ^ 2 := by have := (sq_le_one_iff_abs_le_one c).2 hc; linarith
  refine ⟨⟨c, Real.sqrt (1 - c ^ 2)⟩, ?_, rfl⟩
  have h1 : ‖(⟨c, Real.sqrt (1 - c ^ 2)⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Real.mul_self_sqrt h0]; ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

lemma Psi_nonneg {c : ℝ} (hc : |c| ≤ 1) (m : ℕ) : 0 ≤ Psi c m := by
  obtain ⟨z, hz, rfl⟩ := exists_circle hc
  rw [Psi_eq_sq hz]; positivity

lemma Psi_le_sq {c : ℝ} (hc : |c| ≤ 1) (m : ℕ) : Psi c m ≤ (m : ℝ) ^ 2 := by
  obtain ⟨z, hz, rfl⟩ := exists_circle hc
  rw [Psi_eq_sq hz]
  have h1 : ‖∑ j ∈ range m, z ^ j‖ ≤ m := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hz]
  gcongr

lemma one_sub_mul_Psi_le {c : ℝ} (hc : |c| ≤ 1) (m : ℕ) : (1 - c) * Psi c m ≤ 2 := by
  obtain ⟨z, hz, rfl⟩ := exists_circle hc
  rw [Psi_eq_sq hz]
  have h1 : ‖1 - z‖ ^ 2 = 2 * (1 - z.re) := by
    have ha : z.re * z.re + z.im * z.im = 1 := by rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linear_combination ha
  have h2 : ‖1 - z‖ * ‖∑ j ∈ range m, z ^ j‖ ≤ 2 := by
    rw [← norm_mul]
    have h3 : (1 - z) * ∑ j ∈ range m, z ^ j = 1 - z ^ m := by
      have := geom_sum_mul z m
      linear_combination -this
    rw [h3]
    calc ‖1 - z ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ m‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz]; norm_num
  have h4 : (‖1 - z‖ * ‖∑ j ∈ range m, z ^ j‖) ^ 2 ≤ 2 ^ 2 := by gcongr
  rw [mul_pow, h1] at h4
  linarith

/-! ### The generating function -/

section Generating

variable {q c : ℝ}

lemma summable_sq_geom (hq0 : 0 ≤ q) (hq1 : q < 1) : Summable fun m : ℕ => (m : ℝ) ^ 2 * q ^ m :=
  summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_of_nonneg hq0])

lemma summable_Psi (hq0 : 0 ≤ q) (hq1 : q < 1) (hc : |c| ≤ 1) : Summable fun m : ℕ => q ^ m * Psi c m := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (pow_nonneg hq0 m) (Psi_nonneg hc m)) (fun m => ?_)
    (summable_sq_geom hq0 hq1)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Psi_le_sq hc m) (pow_nonneg hq0 m)

/-- The generating function of the `Psi c m`. -/
lemma tsum_Psi (hq0 : 0 ≤ q) (hq1 : q < 1) (hc : |c| ≤ 1) :
    (∑' m : ℕ, q ^ m * Psi c m) * (1 - 2 * c * q + q ^ 2) * (1 - q) = q * (1 + q) := by
  have hS := summable_Psi hq0 hq1 hc
  have h1 := hS.sum_add_tsum_nat_add 1
  have h2 := hS.sum_add_tsum_nat_add 2
  simp only [sum_range_succ, sum_range_zero, Psi_zero, Psi_one, pow_zero, pow_one, mul_zero, mul_one, zero_add] at h1 h2
  have hg : ∑' m : ℕ, q ^ m = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1
  have hgs : Summable fun m : ℕ => q ^ m := summable_geometric_of_lt_one hq0 hq1
  have h3 : ∑' m : ℕ, q ^ (m + 2) * Psi c (m + 2) =
      2 * c * q * ∑' m : ℕ, q ^ (m + 1) * Psi c (m + 1) - q ^ 2 * ∑' m : ℕ, q ^ m * Psi c m + 2 * q ^ 2 * (1 - q)⁻¹ := by
    have hS1 : Summable fun m : ℕ => q ^ (m + 1) * Psi c (m + 1) := (summable_nat_add_iff 1).2 hS
    rw [← hg, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (hS1.mul_left (2 * c * q)).tsum_sub (hS.mul_left (q ^ 2)),
      ← ((hS1.mul_left (2 * c * q)).sub (hS.mul_left (q ^ 2))).tsum_add (hgs.mul_left (2 * q ^ 2))]
    refine tsum_congr fun m => ?_
    rw [Psi_add_two]; ring
  have hq : (1 - q) ≠ 0 := by linarith
  have h4 : (1 - q)⁻¹ * (1 - q) = 1 := inv_mul_cancel₀ hq
  rw [h3, h1] at h2
  linear_combination (-(1 - q)) * h2 + 2 * q ^ 2 * h4

end Generating

end ClusterExpansion

end Part1

section Part2

/-!
## The levels

The sum over `m` is cut into blocks of `r` terms, where `r` is the number of lattice points on the side of a square. The level
`j + 1 < N` contains the terms `j r < m ≤ (j + 1) r`; the last level `j + 1 = N` contains all the rest.
-/

open Finset

namespace ClusterExpansion

/-- The resolvent `1/(4 (λ₀ - c))`, `λ₀ = (q + 1/q)/2`. -/
noncomputable def resolv (q c : ℝ) : ℝ := (4 * ((q + q⁻¹) / 2 - c))⁻¹

/-- The part `m > j r` of the sum. -/
noncomputable def tl (q : ℝ) (r j : ℕ) (c : ℝ) : ℝ :=
  (1 - q) / (2 * (1 + q)) * ∑' m : ℕ, q ^ (m + (j * r + 1)) * Psi c (m + (j * r + 1))

/-- The level `j` of altogether `N` levels. -/
noncomputable def lev (q : ℝ) (r N j : ℕ) (c : ℝ) : ℝ :=
  if j + 1 < N then tl q r j c - tl q r (j + 1) c else if j + 1 = N then tl q r j c else 0

section

variable {q c : ℝ}

lemma lam_sub_pos (hq0 : 0 < q) (hq1 : q < 1) (hc : |c| ≤ 1) : 0 < (q + q⁻¹) / 2 - c := by
  have h1 : (q + q⁻¹) / 2 - 1 = (1 - q) ^ 2 / (2 * q) := by field_simp; ring
  have h2 : 0 < (1 - q) ^ 2 / (2 * q) := div_pos (pow_pos (by linarith) 2) (by positivity)
  have h3 := (abs_le.1 hc).2
  linarith

lemma resolv_pos (hq0 : 0 < q) (hq1 : q < 1) (hc : |c| ≤ 1) : 0 < resolv q c :=
  inv_pos.2 (mul_pos four_pos (lam_sub_pos hq0 hq1 hc))

lemma pre_nonneg (hq0 : 0 < q) (hq1 : q < 1) : 0 ≤ (1 - q) / (2 * (1 + q)) :=
  div_nonneg (by linarith) (by positivity)

lemma summable_shift (hq0 : 0 < q) (hq1 : q < 1) (hc : |c| ≤ 1) (K : ℕ) :
    Summable fun m : ℕ => q ^ (m + K) * Psi c (m + K) :=
  (summable_nat_add_iff (f := fun m : ℕ => q ^ m * Psi c m) K).2 (summable_Psi hq0.le hq1 hc)

/-- The first part is the whole resolvent. -/
lemma tl_zero (hq0 : 0 < q) (hq1 : q < 1) (hc : |c| ≤ 1) (r : ℕ) : tl q r 0 c = resolv q c := by
  have hS := summable_Psi hq0.le hq1 hc
  have h1 := hS.sum_add_tsum_nat_add 1
  simp only [sum_range_succ, sum_range_zero, Psi_zero, mul_zero, zero_add] at h1
  have h2 := tsum_Psi hq0.le hq1 hc
  have h3 := lam_sub_pos hq0 hq1 hc
  have h4 : 1 - 2 * c * q + q ^ 2 = 2 * q * ((q + q⁻¹) / 2 - c) := by field_simp; ring
  rw [h4] at h2
  unfold tl resolv
  simp only [zero_mul, zero_add]
  rw [h1]
  generalize ∑' m : ℕ, q ^ m * Psi c m = G at h2
  generalize (q + q⁻¹) / 2 - c = t at h2 h3
  have hq : (1 + q) ≠ 0 := by positivity
  have h5 : G * (2 * t) * (1 - q) = 1 + q := by
    have h6 : q * (G * (2 * t) * (1 - q)) = q * (1 + q) := by linear_combination h2
    exact mul_left_cancel₀ hq0.ne' h6
  refine eq_inv_of_mul_eq_one_left ?_
  field_simp
  linear_combination 2 * h5

lemma tl_nonneg (hq0 : 0 < q) (hq1 : q < 1) (hc : |c| ≤ 1) (r j : ℕ) : 0 ≤ tl q r j c :=
  mul_nonneg (pre_nonneg hq0 hq1) (tsum_nonneg fun _ => mul_nonneg (pow_nonneg hq0.le _) (Psi_nonneg hc _))

/-- A level that is not the last one is a finite sum, hence a polynomial in `c`. -/
lemma tl_sub (hq0 : 0 < q) (hq1 : q < 1) (hc : |c| ≤ 1) (r j : ℕ) :
    tl q r j c - tl q r (j + 1) c =
      (1 - q) / (2 * (1 + q)) * ∑ i ∈ range r, q ^ (i + (j * r + 1)) * Psi c (i + (j * r + 1)) := by
  have h1 := (summable_shift hq0 hq1 hc (j * r + 1)).sum_add_tsum_nat_add r
  have h2 : ∑' m : ℕ, q ^ (m + r + (j * r + 1)) * Psi c (m + r + (j * r + 1)) =
      ∑' m : ℕ, q ^ (m + ((j + 1) * r + 1)) * Psi c (m + ((j + 1) * r + 1)) :=
    tsum_congr fun m => by
      have h3 : m + r + (j * r + 1) = m + ((j + 1) * r + 1) := by ring
      rw [h3]
  rw [h2] at h1
  unfold tl
  rw [← mul_sub, ← h1, add_sub_cancel_right]

lemma lev_of_lt (hq0 : 0 < q) (hq1 : q < 1) (hc : |c| ≤ 1) {r N j : ℕ} (hj : j + 1 < N) :
    lev q r N j c = (1 - q) / (2 * (1 + q)) * ∑ i ∈ range r, q ^ (i + (j * r + 1)) * Psi c (i + (j * r + 1)) := by
  rw [lev, ite_eq_left hj, tl_sub hq0 hq1 hc]

lemma lev_nonneg (hq0 : 0 < q) (hq1 : q < 1) (hc : |c| ≤ 1) (r N j : ℕ) : 0 ≤ lev q r N j c := by
  by_cases h1 : j + 1 < N
  · rw [lev_of_lt hq0 hq1 hc h1]
    exact mul_nonneg (pre_nonneg hq0 hq1)
      (sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hq0.le _) (Psi_nonneg hc _))
  · rw [lev, ite_eq_right h1]
    split_ifs
    exacts [tl_nonneg hq0 hq1 hc r j, le_rfl]

lemma lev_le_tl (hq0 : 0 < q) (hq1 : q < 1) (hc : |c| ≤ 1) (r N j : ℕ) : lev q r N j c ≤ tl q r j c := by
  have h1 := tl_nonneg hq0 hq1 hc r j
  have h2 := tl_nonneg hq0 hq1 hc r (j + 1)
  rw [lev]
  split_ifs <;> linarith

/-- The levels add up to the resolvent. -/
lemma sum_lev (hq0 : 0 < q) (hq1 : q < 1) (hc : |c| ≤ 1) (r : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ range N, lev q r N j c = resolv q c := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  rw [sum_range_succ]
  have h1 : ∑ j ∈ range K, lev q r (K + 1) j c = ∑ j ∈ range K, (tl q r j c - tl q r (j + 1) c) :=
    sum_congr rfl fun j hj => by rw [lev, ite_eq_left (by have := mem_range.1 hj; omega)]
  have h2 : lev q r (K + 1) K c = tl q r K c := by rw [lev, ite_eq_right (by omega), ite_eq_left rfl]
  rw [h1, h2, sum_range_sub', tl_zero hq0 hq1 hc]
  ring

/-! ### The size of the levels -/

lemma tsum_sq_geom_le (hq0 : 0 < q) (hq1 : q < 1) : ∑' m : ℕ, (m : ℝ) ^ 2 * q ^ m ≤ 2 / (1 - q) ^ 3 := by
  have hn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have h1 := tsum_choose_mul_geometric_of_norm_lt_one 2 hn
  have h2 := summable_choose_mul_geometric_of_norm_lt_one 2 hn
  have h3 : ∑' m : ℕ, (m : ℝ) ^ 2 * q ^ m ≤ ∑' m : ℕ, 2 * (((m + 2).choose 2 : ℝ) * q ^ m) := by
    refine (summable_sq_geom hq0.le hq1).tsum_le_tsum (fun m => ?_) (h2.mul_left 2)
    have h4 : (((m + 2).choose 2 : ℕ) : ℝ) = (m + 2) * (m + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [h4]
    have h5 : (0 : ℝ) ≤ q ^ m := pow_nonneg hq0.le m
    have h6 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_nonneg h6 h5]
  rw [tsum_mul_left, h1] at h3
  calc _ ≤ _ := h3
    _ = 2 / (1 - q) ^ 3 := by ring

/-- **The weights of the levels decay exponentially.** -/
theorem tl_le {σ : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1) (hc : |c| ≤ 1) {r : ℕ} (hσ : σ ≤ (1 - q) * r) (j : ℕ) :
    tl q r j c ≤ 84 * Real.exp (-(σ * j / 2)) * resolv q c := by
  have hq0 : 0 < q := by linarith
  have h1q : 0 < 1 - q := by linarith
  set K : ℕ := j * r + 1 with hK
  have hlam := lam_sub_pos hq0 hq1 hc
  set t : ℝ := (q + q⁻¹) / 2 - c with ht
  have hlam1 : (q + q⁻¹) / 2 - 1 = (1 - q) ^ 2 / (2 * q) := by field_simp; ring
  -- one term
  have hterm : ∀ m : ℕ, 4 * t * Psi c m ≤ 8 + 2 * (1 - q) ^ 2 / q * (m : ℝ) ^ 2 := by
    intro m
    have h1 := one_sub_mul_Psi_le hc m
    have h2 := Psi_le_sq hc m
    have h3 : t = (1 - q) ^ 2 / (2 * q) + (1 - c) := by rw [ht]; linarith
    have h4 : 0 ≤ (1 - q) ^ 2 / (2 * q) := by positivity
    have h5 : (1 - q) ^ 2 / (2 * q) * Psi c m ≤ (1 - q) ^ 2 / (2 * q) * (m : ℝ) ^ 2 := by gcongr
    have h6 : 2 * (1 - q) ^ 2 / q * (m : ℝ) ^ 2 = 4 * ((1 - q) ^ 2 / (2 * q) * (m : ℝ) ^ 2) := by field_simp; ring
    rw [h3, h6]; nlinarith
  -- the sum
  have hgeo : Summable fun m : ℕ => q ^ m := summable_geometric_of_lt_one hq0.le hq1
  have hsq := summable_sq_geom hq0.le hq1
  have hsum : 4 * t * ∑' m : ℕ, q ^ (m + K) * Psi c (m + K) ≤
      q ^ K * ((8 + 4 * (1 - q) ^ 2 / q * (K : ℝ) ^ 2) * (1 - q)⁻¹ + 4 * (1 - q) ^ 2 / q * (2 / (1 - q) ^ 3)) := by
    have h1 : ∀ m : ℕ, 4 * t * (q ^ (m + K) * Psi c (m + K)) ≤
        q ^ K * ((8 + 4 * (1 - q) ^ 2 / q * (K : ℝ) ^ 2) * q ^ m + 4 * (1 - q) ^ 2 / q * ((m : ℝ) ^ 2 * q ^ m)) := by
      intro m
      have h2 := hterm (m + K)
      have h3 : (0 : ℝ) ≤ q ^ (m + K) := pow_nonneg hq0.le _
      have h4 : ((m + K : ℕ) : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2 + 2 * (K : ℝ) ^ 2 := by
        push_cast; nlinarith [sq_nonneg ((m : ℝ) - K)]
      have h5 : 0 ≤ 2 * (1 - q) ^ 2 / q := by positivity
      calc 4 * t * (q ^ (m + K) * Psi c (m + K)) = q ^ (m + K) * (4 * t * Psi c (m + K)) := by ring
        _ ≤ q ^ (m + K) * (8 + 2 * (1 - q) ^ 2 / q * (2 * (m : ℝ) ^ 2 + 2 * (K : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) h3
          gcongr
        _ = _ := by rw [pow_add]; ring
    have h2 : Summable fun m : ℕ => q ^ K * ((8 + 4 * (1 - q) ^ 2 / q * (K : ℝ) ^ 2) * q ^ m +
        4 * (1 - q) ^ 2 / q * ((m : ℝ) ^ 2 * q ^ m)) := ((hgeo.mul_left _).add (hsq.mul_left _)).mul_left _
    rw [← tsum_mul_left]
    refine (((summable_shift hq0 hq1 hc K).mul_left _).tsum_le_tsum h1 h2).trans ?_
    rw [tsum_mul_left, (hgeo.mul_left _).tsum_add (hsq.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one hq0.le hq1]
    have h3 := tsum_sq_geom_le hq0 hq1
    have h4 : 0 ≤ 4 * (1 - q) ^ 2 / q := by positivity
    gcongr
  -- the exponential
  set x : ℝ := (1 - q) * K with hx
  have hx0 : 0 ≤ x := by positivity
  have hxσ : σ * j ≤ x := by
    rw [hx, hK]; push_cast
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hpow : q ^ K ≤ Real.exp (-x) := by
    have h1 : q ≤ Real.exp (-(1 - q)) := by have := Real.add_one_le_exp (-(1 - q)); linarith
    calc q ^ K ≤ Real.exp (-(1 - q)) ^ K := by gcongr
      _ = Real.exp (-x) := by rw [← Real.exp_nat_mul, hx]; congr 1; ring
  have hx2 : x ^ 2 ≤ 8 * Real.exp (x / 2) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := x / 2) (by positivity)
    nlinarith
  have hexp : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by rw [← Real.exp_add]; congr 1; ring
  have hexp' : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  have hE0 := Real.exp_pos (-(x / 2))
  have hE1 : Real.exp (-(x / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hqinv : 1 / q ≤ 4 := by rw [div_le_iff₀ hq0]; linarith
  have hmain : 4 * t * tl q r j c ≤ 84 * Real.exp (-(x / 2)) := by
    have h1 : 4 * t * tl q r j c = (1 - q) / (2 * (1 + q)) * (4 * t * ∑' m : ℕ, q ^ (m + K) * Psi c (m + K)) := by
      unfold tl; ring
    have h2 : (1 - q) / (2 * (1 + q)) ≤ (1 - q) / 2 := by
      apply div_le_div_of_nonneg_left h1q.le two_pos; linarith
    have h3 : 0 ≤ (8 + 4 * (1 - q) ^ 2 / q * (K : ℝ) ^ 2) * (1 - q)⁻¹ + 4 * (1 - q) ^ 2 / q * (2 / (1 - q) ^ 3) := by
      positivity
    have h4 : (1 - q) / 2 * ((8 + 4 * (1 - q) ^ 2 / q * (K : ℝ) ^ 2) * (1 - q)⁻¹ + 4 * (1 - q) ^ 2 / q * (2 / (1 - q) ^ 3)) =
        4 + 2 * (1 / q) * x ^ 2 + 4 * (1 / q) := by
      rw [hx]; field_simp; ring
    calc 4 * t * tl q r j c
        = (1 - q) / (2 * (1 + q)) * (4 * t * ∑' m : ℕ, q ^ (m + K) * Psi c (m + K)) := h1
      _ ≤ (1 - q) / (2 * (1 + q)) * (q ^ K * ((8 + 4 * (1 - q) ^ 2 / q * (K : ℝ) ^ 2) * (1 - q)⁻¹ +
          4 * (1 - q) ^ 2 / q * (2 / (1 - q) ^ 3))) := mul_le_mul_of_nonneg_left hsum (pre_nonneg hq0 hq1)
      _ ≤ (1 - q) / 2 * (Real.exp (-x) * ((8 + 4 * (1 - q) ^ 2 / q * (K : ℝ) ^ 2) * (1 - q)⁻¹ +
          4 * (1 - q) ^ 2 / q * (2 / (1 - q) ^ 3))) := by gcongr
      _ = Real.exp (-x) * (4 + 2 * (1 / q) * x ^ 2 + 4 * (1 / q)) := by rw [← h4]; ring
      _ ≤ Real.exp (-x) * (4 + 2 * 4 * (8 * Real.exp (x / 2)) + 4 * 4) := by gcongr
      _ = 20 * (Real.exp (-(x / 2)) * Real.exp (-(x / 2))) +
          64 * ((Real.exp (x / 2) * Real.exp (-(x / 2))) * Real.exp (-(x / 2))) := by rw [hexp]; ring
      _ ≤ 20 * (1 * Real.exp (-(x / 2))) + 64 * (1 * Real.exp (-(x / 2))) := by rw [hexp']; gcongr
      _ = 84 * Real.exp (-(x / 2)) := by ring
  have h5 : Real.exp (-(x / 2)) ≤ Real.exp (-(σ * j / 2)) := Real.exp_le_exp.2 (by linarith)
  have h6 : resolv q c = (4 * t)⁻¹ := rfl
  rw [h6, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc tl q r j c * (4 * t) = 4 * t * tl q r j c := by ring
    _ ≤ 84 * Real.exp (-(x / 2)) := hmain
    _ ≤ _ := by gcongr

/-- The parameter `q` that belongs to the lattice spacing `a ≤ 2`: `(q + 1/q)/2 = 1 + a²/4`. -/
lemma exists_q {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 2) :
    ∃ q : ℝ, 1 / 4 ≤ q ∧ q < 1 ∧ (q + q⁻¹) / 2 = 1 + a ^ 2 / 4 ∧ a / 3 ≤ 1 - q := by
  set l : ℝ := 1 + a ^ 2 / 4 with hl
  have hl1 : 1 < l := by rw [hl]; have := pow_pos ha0 2; linarith
  have hl2 : l ≤ 2 := by rw [hl]; nlinarith
  have hD : 0 ≤ l ^ 2 - 1 := by nlinarith
  set s : ℝ := Real.sqrt (l ^ 2 - 1) with hs
  have hs2 : s ^ 2 = l ^ 2 - 1 := Real.sq_sqrt hD
  have hs0 : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hsl : s < l := by nlinarith
  have hprod : (l - s) * (l + s) = 1 := by linear_combination -hs2
  have hq0 : 0 < l - s := by linarith
  have hinv : (l - s)⁻¹ = l + s := inv_eq_of_mul_eq_one_right hprod
  have hq4 : 1 / 4 ≤ l - s := by nlinarith
  have hq1 : l - s < 1 := by nlinarith
  refine ⟨l - s, hq4, hq1, by rw [hinv]; ring, ?_⟩
  have h1 : (1 - (l - s)) ^ 2 = 2 * (l - s) * (l - 1) := by linear_combination hs2
  have h2 : (a / 3) ^ 2 ≤ (1 - (l - s)) ^ 2 := by
    rw [h1]
    have h3 : l - 1 = a ^ 2 / 4 := by rw [hl]; ring
    rw [h3]
    have := pow_pos ha0 2
    nlinarith
  exact le_of_sq_le_sq h2 (by linarith)

end

end ClusterExpansion

end Part2
