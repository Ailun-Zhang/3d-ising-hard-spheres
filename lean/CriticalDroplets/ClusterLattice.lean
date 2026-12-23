import CriticalDroplets.ClusterField
import CriticalDroplets.FiniteRange
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Cluster expansion, 5: the lattice

The torus has `M²` squares of side `s ∈ [1, 2]` with `r²` points each; the spacing is `a = s/r`. All bounds are uniform in `M`, `r`, and `s`. `amp_range` is the finite range of the parts `C_n`,
`cubic_form_le` with `sum_rk_le` is Eq. (B.10), `lattice_levelBound` bounds the coefficients of `Δ_n A_k`, `wt B n` is the weight `w(n)/g`, and `lattice_partition_bounds` is statement (a) for real
coefficients on the lattice.
-/

section Part1

/-!
## The lattice torus: basis, range, squares

On the torus `(ℤ/N)²` the functions `lm k x = cas (2π k·x/N)`, `cas = cos + sin`, are a real orthogonal basis of eigenfunctions of
the mean over the four neighbors, with the eigenvalue `lam k = (cos (2π k₁/N) + cos (2π k₂/N))/2`. The kernel of `Psi (·) m` has the
range `m - 1`. The torus with `N = M r` is divided into `M²` squares of `r²` points.

The lemmas on the characters `ec` and the definition of `lm` are those of `TorusFieldLimit`, repeated here so that this file does not depend on the continuum.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped ComplexConjugate

namespace ClusterExpansion

/-- The points of the lattice torus. -/
abbrev Site (N : ℕ) := ZMod N × ZMod N

section Characters

variable {N : ℕ} [NeZero N]

/-- The character `exp (2π i k·x/N)`. -/
noncomputable def ec (k x : Site N) : ℂ := ZMod.stdAddChar (k.1 * x.1 + k.2 * x.2)

lemma ec_comm (k x : Site N) : ec k x = ec x k := by rw [ec, ec, mul_comm k.1, mul_comm k.2]

lemma ec_add_right (k x y : Site N) : ec k (x + y) = ec k x * ec k y := by
  rw [ec, ec, ec, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]; ring

lemma ec_neg_right (k x : Site N) : ec k (-x) = conj (ec k x) := by
  have h1 : k.1 * -x.1 + k.2 * -x.2 = -(k.1 * x.1 + k.2 * x.2) := by ring
  rw [ec, ec, Prod.fst_neg, Prod.snd_neg, h1, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

lemma ec_sub_right (k x y : Site N) : ec k (x - y) = ec k x * conj (ec k y) := by rw [sub_eq_add_neg, ec_add_right, ec_neg_right]

lemma norm_ec (k x : Site N) : ‖ec k x‖ = 1 := by rw [ec, ZMod.stdAddChar_apply]; exact Circle.norm_coe _

/-- Orthogonality of the characters. -/
lemma sum_ec (k : Site N) : ∑ x, ec k x = if k = 0 then (N : ℂ) ^ 2 else 0 := by
  have h1 : ∀ b : ZMod N, ∑ x : ZMod N, (ZMod.stdAddChar (b * x) : ℂ) = if b = 0 then (N : ℂ) else 0 := fun b => by
    have h2 := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N)
    simp only [mul_comm b]
    rw [h2, ZMod.card]
    split_ifs <;> simp
  have h3 : ∑ x, ec k x = (∑ x : ZMod N, (ZMod.stdAddChar (k.1 * x) : ℂ)) * ∑ x : ZMod N, (ZMod.stdAddChar (k.2 * x) : ℂ) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [ec, AddChar.map_add_eq_mul]
  rw [h3, h1, h1]
  by_cases h4 : k.1 = 0 <;> by_cases h5 : k.2 = 0 <;> simp [h4, h5, Prod.ext_iff, sq]

/-- `cas (2π k·x/N)`. -/
noncomputable def lm (k x : Site N) : ℝ := (ec k x).re + (ec k x).im

lemma lm_comm (k x : Site N) : lm k x = lm x k := by rw [lm, lm, ec_comm]

lemma lm_mul (k x y : Site N) : lm k x * lm k y = (ec k (x - y)).re + (ec k (x + y)).im := by
  rw [lm, lm, ec_sub_right, ec_add_right, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- The rows are orthogonal. -/
lemma sum_lm_mul (x y : Site N) : ∑ k, lm k x * lm k y = if x = y then (N : ℝ) ^ 2 else 0 := by
  simp_rw [lm_mul, sum_add_distrib, ← Complex.re_sum, ← Complex.im_sum]
  have h1 : ∀ z : Site N, ∑ k, ec k z = if z = 0 then (N : ℂ) ^ 2 else 0 := fun z => by
    rw [← sum_ec z]; exact sum_congr rfl fun k _ => ec_comm k z
  rw [h1, h1]
  have h2 : ((N : ℂ) ^ 2).re = (N : ℝ) ^ 2 := by rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 : ((N : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_im]
  by_cases h : x = y
  · subst h; by_cases h4 : x + x = 0 <;> simp [h4, h2, h3]
  · have h5 : x - y ≠ 0 := sub_ne_zero.2 h
    by_cases h4 : x + y = 0 <;> simp [h, h5, h4, h3]

lemma lm_sq_le (k x : Site N) : lm k x ^ 2 ≤ 2 := by
  have h1 : (ec k x).re * (ec k x).re + (ec k x).im * (ec k x).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, norm_ec, one_pow]
  rw [lm]; nlinarith [sq_nonneg ((ec k x).re - (ec k x).im)]

/-- Parseval's identity: `∑ k, (∑ x, g x lm k x)² = N² ∑ x, (g x)²`. -/
lemma parseval (g : Site N → ℝ) : ∑ k, (∑ x, g x * lm k x) ^ 2 = (N : ℝ) ^ 2 * ∑ x, g x ^ 2 := by
  have h1 : ∀ k : Site N, (∑ x, g x * lm k x) ^ 2 = ∑ x, ∑ y, g x * g y * (lm k x * lm k y) := fun k => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp_rw [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, sum_lm_mul]
  simp; ring

/-- `cos (2π κ/N)`. -/
noncomputable def cosp (κ : ZMod N) : ℝ := (ZMod.stdAddChar κ : ℂ).re

lemma abs_cosp_le (κ : ZMod N) : |cosp κ| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

/-- The eigenvalue of the mean over the neighbors. -/
noncomputable def lam (k : Site N) : ℝ := (cosp k.1 + cosp k.2) / 2

lemma abs_lam_le (k : Site N) : |lam k| ≤ 1 := by
  have h1 := abs_le.1 (abs_cosp_le k.1)
  have h2 := abs_le.1 (abs_cosp_le k.2)
  rw [lam, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma lm_shift (k x e : Site N) : lm k (x + e) + lm k (x - e) = 2 * (ec k e).re * lm k x := by
  rw [lm, lm, lm, ec_add_right, ec_sub_right]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

lemma four_lam_mul (k x : Site N) : 4 * lam k * lm k x =
    lm k (x + (1, 0)) + lm k (x - (1, 0)) + (lm k (x + (0, 1)) + lm k (x - (0, 1))) := by
  rw [lm_shift, lm_shift]
  have h1 : (ec k (1, 0)).re = cosp k.1 := by simp [ec, cosp]
  have h2 : (ec k (0, 1)).re = cosp k.2 := by simp [ec, cosp]
  rw [h1, h2, lam]; ring

/-! ### Distances on the circle -/

/-- The distance of two points on the discrete circle. -/
def cd (a b : ZMod N) : ℕ := (a - b).valMinAbs.natAbs

lemma cd_self (a : ZMod N) : cd a a = 0 := by simp [cd]

lemma cd_comm (a b : ZMod N) : cd a b = cd b a := by
  rw [cd, cd, ← ZMod.natAbs_valMinAbs_neg, neg_sub]

lemma cd_eq_zero {a b : ZMod N} (h : cd a b = 0) : a = b := by
  have h1 : (a - b).valMinAbs = 0 := Int.natAbs_eq_zero.1 h
  exact sub_eq_zero.1 ((ZMod.valMinAbs_eq_zero _).1 h1)

/-- The distance is the smallest modulus of an integer that represents the difference. -/
lemma cd_le_of_int {a b : ZMod N} {z : ℤ} (h : (z : ZMod N) = a - b) : cd a b ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two N _ z (by rw [ZMod.coe_valMinAbs, h]) (ZMod.natAbs_valMinAbs_le _)

lemma cd_triangle (a b e : ZMod N) : cd a e ≤ cd a b + cd b e := by
  have h : (((a - b).valMinAbs + (b - e).valMinAbs : ℤ) : ZMod N) = a - e := by
    push_cast; ring
  exact (cd_le_of_int h).trans (Int.natAbs_add_le _ _)

lemma cd_le_half (a b : ZMod N) : cd a b ≤ N / 2 := ZMod.natAbs_valMinAbs_le _

lemma cd_add_one (a : ZMod N) : cd a (a + 1) ≤ 1 := by
  have h : ((-1 : ℤ) : ZMod N) = a - (a + 1) := by push_cast; ring
  simpa using cd_le_of_int h

lemma cd_sub_one (a : ZMod N) : cd a (a - 1) ≤ 1 := by
  have h : ((1 : ℤ) : ZMod N) = a - (a - 1) := by push_cast; ring
  simpa using cd_le_of_int h

/-- The number of points at distance at most `m`. -/
lemma card_cd_le (a : ZMod N) (m : ℕ) : (univ.filter fun b => cd a b ≤ m).card ≤ 2 * m + 1 := by
  have h1 : (univ.filter fun b : ZMod N => cd a b ≤ m).card ≤ (Icc (-(m : ℤ)) m).card := by
    refine card_le_card_of_injOn (fun b => (a - b).valMinAbs) (fun b hb => ?_) fun b _ b' _ h => ?_
    · have h2 : cd a b ≤ m := by simpa using hb
      rw [cd] at h2
      simp only [coe_Icc, Set.mem_Icc]
      omega
    · exact sub_right_injective (ZMod.injective_valMinAbs h)
  refine h1.trans ?_
  rw [Int.card_Icc]; omega

/-- The number of steps between two points of the torus. -/
def dist1 (x y : Site N) : ℕ := cd x.1 y.1 + cd x.2 y.2

lemma dist1_step {x y e : Site N} (he : cd x.1 e.1 + cd x.2 e.2 ≤ 1) : dist1 x y ≤ dist1 e y + 1 := by
  have h1 := cd_triangle x.1 e.1 y.1
  have h2 := cd_triangle x.2 e.2 y.2
  unfold dist1; omega

/-! ### The range of the kernels -/

/-- The kernel `∑ k, h k lm k x lm k y`. -/
noncomputable def Ker (h : Site N → ℝ) (x y : Site N) : ℝ := ∑ k, h k * (lm k x * lm k y)

lemma four_Ker (h : Site N → ℝ) (x y : Site N) : 4 * Ker (fun k => lam k * h k) x y =
    Ker h (x + (1, 0)) y + Ker h (x - (1, 0)) y + (Ker h (x + (0, 1)) y + Ker h (x - (0, 1)) y) := by
  unfold Ker
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by linear_combination (h k * lm k y) * four_lam_mul k x

/-- **Finite range:** the kernel of `Psi (lam ·) m` vanishes if `x` and `y` are at least `m` steps apart. -/
theorem Ker_Psi (m : ℕ) : ∀ x y : Site N, m ≤ dist1 x y → Ker (fun k => Psi (lam k) m) x y = 0 := by
  have hone : ∀ x y : Site N, 0 < dist1 x y → ∑ k, lm k x * lm k y = 0 := fun x y h => by
    rw [sum_lm_mul, ite_eq_right]
    rintro rfl
    simp [dist1, cd_self] at h
  induction m using Nat.twoStepInduction with
  | zero => intro x y _; simp [Ker]
  | one => intro x y h; simp only [Ker, Psi_one, one_mul]; exact hone x y h
  | more m ih1 ih2 =>
    intro x y h
    have h1 : Ker (fun k => Psi (lam k) (m + 2)) x y = 2 * Ker (fun k => lam k * Psi (lam k) (m + 1)) x y -
        Ker (fun k => Psi (lam k) m) x y + 2 * ∑ k, lm k x * lm k y := by
      unfold Ker
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by simp only [Psi_add_two]; ring
    have hstep : ∀ e : Site N, cd x.1 e.1 + cd x.2 e.2 ≤ 1 → Ker (fun k => Psi (lam k) (m + 1)) e y = 0 := fun e he =>
      ih2 e y (by have := dist1_step (y := y) he; omega)
    have h2 := four_Ker (fun k => Psi (lam k) (m + 1)) x y
    rw [hstep _ (by simpa [cd_self] using cd_add_one x.1), hstep _ (by simpa [cd_self] using cd_sub_one x.1),
      hstep _ (by simpa [cd_self] using cd_add_one x.2), hstep _ (by simpa [cd_self] using cd_sub_one x.2)] at h2
    rw [h1, ih1 x y (by omega), hone x y (by omega)]
    linarith

end Characters

/-! ### Squares -/

section Squares

variable {M r : ℕ} [NeZero M] [NeZero r]

/-- The square on the circle that contains the point `a`. -/
def sqc (a : ZMod (M * r)) : ZMod M := ((a.val / r : ℕ) : ZMod M)

instance : NeZero (M * r) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne r)⟩

/-- Points at a distance less than `(j + 1) r` lie in squares at distance at most `j + 1`. -/
lemma cd_sqc_le {a a' : ZMod (M * r)} {j : ℕ} (h : cd a a' < (j + 1) * r) : cd (sqc a) (sqc a') ≤ j + 1 := by
  have hr : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  set δ : ℤ := (a - a').valMinAbs with hδ
  have hδ' : δ.natAbs < (j + 1) * r := h
  have hδ1 : -(((j : ℤ) + 1) * r) < δ ∧ δ < ((j : ℤ) + 1) * r := by
    have h1 : (δ.natAbs : ℤ) < ((j : ℤ) + 1) * r := by exact_mod_cast hδ'
    rw [Int.natCast_natAbs] at h1
    exact abs_lt.1 h1
  -- `a = a' + δ + M r z`
  have h1 : (((a.val : ℤ) - (a'.val + δ) : ℤ) : ZMod (M * r)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hδ, ZMod.coe_valMinAbs]; ring
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have h2 : (a.val : ℤ) = a'.val + δ + M * z * r := by push_cast at hz; linarith
  have h3 : (a.val : ℤ) / r = (a'.val + δ) / r + M * z := by rw [h2, Int.add_mul_ediv_right _ _ hr.ne']
  have h4 : (((a'.val + δ) / r - (a'.val : ℤ) / r : ℤ) : ZMod M) = sqc a - sqc a' := by
    have e1 : sqc a = (((a.val : ℤ) / r : ℤ) : ZMod M) := by rw [sqc, ← Int.natCast_div, Int.cast_natCast]
    have e2 : sqc a' = (((a'.val : ℤ) / r : ℤ) : ZMod M) := by rw [sqc, ← Int.natCast_div, Int.cast_natCast]
    rw [e1, e2, h3]; push_cast; simp
  refine (cd_le_of_int h4).trans ?_
  have u1 : ((a'.val : ℤ) + δ) / r ≤ (a'.val : ℤ) / r + (j + 1) := by
    rw [← Int.add_mul_ediv_right _ _ hr.ne']
    exact Int.ediv_le_ediv hr (by linarith [hδ1.2])
  have u2 : (a'.val : ℤ) / r - (j + 1) ≤ ((a'.val : ℤ) + δ) / r := by
    have h5 : (a'.val : ℤ) / r - (j + 1) = ((a'.val : ℤ) + -((j : ℤ) + 1) * r) / r := by
      rw [Int.add_mul_ediv_right _ _ hr.ne']; ring
    rw [h5]
    exact Int.ediv_le_ediv hr (by linarith [hδ1.1])
  omega

/-- The square that contains the point `x`. -/
def sqr (x : Site (M * r)) : Site M := (sqc x.1, sqc x.2)

/-- The distance of two squares. -/
def dsq (k l : Site M) : ℕ := max (cd k.1 l.1) (cd k.2 l.2)

lemma dsq_self (k : Site M) : dsq k k = 0 := by simp [dsq, cd_self]

lemma dsq_comm (k l : Site M) : dsq k l = dsq l k := by rw [dsq, dsq, cd_comm k.1, cd_comm k.2]

lemma dsq_pos {k l : Site M} (h : k ≠ l) : 1 ≤ dsq k l := by
  by_contra hcon
  have h0 : dsq k l = 0 := by omega
  rw [dsq] at h0
  exact h (Prod.ext (cd_eq_zero (by omega)) (cd_eq_zero (by omega)))

lemma dsq_triangle (k l m : Site M) : dsq k m ≤ dsq k l + dsq l m := by
  have h1 := cd_triangle k.1 l.1 m.1
  have h2 := cd_triangle k.2 l.2 m.2
  unfold dsq; omega

lemma dsq_le (k l : Site M) : dsq k l ≤ M / 2 := max_le (cd_le_half _ _) (cd_le_half _ _)

lemma card_dsq_le (k : Site M) (m : ℕ) : (univ.filter fun l => dsq k l ≤ m).card ≤ (2 * m + 1) ^ 2 := by
  have h1 : (univ.filter fun l : Site M => dsq k l ≤ m) =
      (univ.filter fun b : ZMod M => cd k.1 b ≤ m) ×ˢ (univ.filter fun b : ZMod M => cd k.2 b ≤ m) := by
    ext l; simp [dsq]
  rw [h1, card_product, sq]
  exact Nat.mul_le_mul (card_cd_le _ _) (card_cd_le _ _)

/-- If the squares of `x` and `y` are at distance larger than `j + 1`, then `x` and `y` are at least `(j + 1) r` steps apart. -/
lemma dist1_of_dsq {x y : Site (M * r)} {j : ℕ} (h : j + 1 < dsq (sqr x) (sqr y)) : (j + 1) * r ≤ dist1 x y := by
  by_contra hcon
  push Not at hcon
  have h1 : cd (sqc x.1) (sqc y.1) ≤ j + 1 := cd_sqc_le (by unfold dist1 at hcon; omega)
  have h2 : cd (sqc x.2) (sqc y.2) ≤ j + 1 := cd_sqc_le (by unfold dist1 at hcon; omega)
  exact absurd h (not_lt.2 (max_le h1 h2))

end Squares

end ClusterExpansion

end Part1

section Part2

/-!
## Sums over the momenta, uniform in the lattice

`rk a k = 1/(a² + 4 (1 - lam k))` is the spectrum of the covariance of the lattice field with the spacing `a`. The sum of its power
`3/2` is at most `28 N²/a` if `N a ≥ 1`. With the inequality of the arithmetic and the geometric mean and with Parseval's identity
this bounds the sums `∑ rk rk rk (∑ x, g x lm lm lm)²`, that is, `∑ g C³ g` in position space.
-/

set_option linter.unusedSectionVars false

open Finset

namespace ClusterExpansion

/-! ### Two telescoping sums -/

lemma sum_inv_sq_le {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (K : ℕ) :
    ∑ n ∈ range K, 1 / (A + c * n) ^ 2 ≤ 1 / A ^ 2 + 1 / (c * A) := by
  suffices H : ∀ K : ℕ, ∑ n ∈ range (K + 1), 1 / (A + c * n) ^ 2 ≤ 1 / A ^ 2 + 1 / c * (1 / A - 1 / (A + c * K)) by
    have h1 := H K
    have h2 : ∑ n ∈ range K, 1 / (A + c * n) ^ 2 ≤ ∑ n ∈ range (K + 1), 1 / (A + c * n) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ K)) fun n _ _ => by positivity
    have h3 : 0 ≤ 1 / c * (1 / (A + c * K)) := by positivity
    have h4 : 1 / c * (1 / A) = 1 / (c * A) := by field_simp
    calc _ ≤ _ := h2
      _ ≤ _ := h1
      _ ≤ _ := by rw [mul_sub, h4]; linarith
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hy : 0 < A + c * K := by positivity
    have h1 : 1 / (A + c * ((K + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / c * (1 / (A + c * K) - 1 / (A + c * ((K + 1 : ℕ) : ℝ))) := by
      have e : A + c * ((K + 1 : ℕ) : ℝ) = A + c * K + c := by push_cast; ring
      rw [e]
      generalize A + c * (K : ℝ) = y at hy
      have h2 : 1 / c * (1 / y - 1 / (y + c)) = 1 / (y * (y + c)) := by field_simp; ring
      rw [h2]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h3 : 1 / c * (1 / A - 1 / (A + c * K)) + 1 / c * (1 / (A + c * K) - 1 / (A + c * ((K + 1 : ℕ) : ℝ))) =
        1 / c * (1 / A - 1 / (A + c * ((K + 1 : ℕ) : ℝ))) := by ring
    linarith

lemma sum_inv_cube_le {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (K : ℕ) :
    ∑ n ∈ range K, 1 / (A + c * n) ^ 3 ≤ 1 / A ^ 3 + 1 / (2 * c) * (1 / A ^ 2) := by
  suffices H : ∀ K : ℕ, ∑ n ∈ range (K + 1), 1 / (A + c * n) ^ 3 ≤
      1 / A ^ 3 + 1 / (2 * c) * (1 / A ^ 2 - 1 / (A + c * K) ^ 2) by
    have h1 := H K
    have h2 : ∑ n ∈ range K, 1 / (A + c * n) ^ 3 ≤ ∑ n ∈ range (K + 1), 1 / (A + c * n) ^ 3 :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ K)) fun n _ _ => by positivity
    have h3 : 0 ≤ 1 / (2 * c) * (1 / (A + c * K) ^ 2) := by positivity
    calc _ ≤ _ := h2
      _ ≤ _ := h1
      _ ≤ _ := by rw [mul_sub]; linarith
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hy : 0 < A + c * K := by positivity
    have h1 : 1 / (A + c * ((K + 1 : ℕ) : ℝ)) ^ 3 ≤
        1 / (2 * c) * (1 / (A + c * K) ^ 2 - 1 / (A + c * ((K + 1 : ℕ) : ℝ)) ^ 2) := by
      have e : A + c * ((K + 1 : ℕ) : ℝ) = A + c * K + c := by push_cast; ring
      rw [e]
      generalize A + c * (K : ℝ) = y at hy
      have h2 : 1 / (2 * c) * (1 / y ^ 2 - 1 / (y + c) ^ 2) = (2 * y + c) / (2 * (y ^ 2 * (y + c) ^ 2)) := by
        field_simp; ring
      rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 0 ≤ (y + c) ^ 2 * (3 * y * c + c ^ 2) := by positivity
      nlinarith
    have h3 : 1 / (2 * c) * (1 / A ^ 2 - 1 / (A + c * K) ^ 2) +
        1 / (2 * c) * (1 / (A + c * K) ^ 2 - 1 / (A + c * ((K + 1 : ℕ) : ℝ)) ^ 2) =
        1 / (2 * c) * (1 / A ^ 2 - 1 / (A + c * ((K + 1 : ℕ) : ℝ)) ^ 2) := by ring
    linarith

section Sums

variable {N : ℕ} [NeZero N]

/-- Every distance from the origin is taken at most twice on the circle. -/
lemma sum_cd_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) : ∑ κ : ZMod N, f (cd κ 0) ≤ 2 * ∑ n ∈ range (N + 1), f n := by
  have h1 : ∀ κ ∈ (univ : Finset (ZMod N)), cd κ 0 ∈ range (N + 1) := fun κ _ => by
    have := cd_le_half κ 0
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to' h1 f, mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf n)
  have h2 : (univ.filter fun κ : ZMod N => cd κ 0 = n) ⊆ {((n : ℤ) : ZMod N), ((-(n : ℤ) : ℤ) : ZMod N)} := by
    intro κ hκ
    have h3 : (κ - 0).valMinAbs.natAbs = n := (mem_filter.1 hκ).2
    rw [sub_zero] at h3
    rw [mem_insert, mem_singleton]
    rcases Int.natAbs_eq κ.valMinAbs with h4 | h4 <;> rw [h3] at h4
    · left; rw [← h4, ZMod.coe_valMinAbs]
    · right; rw [← h4, ZMod.coe_valMinAbs]
  exact_mod_cast (card_le_card h2).trans card_le_two

/-- `2 (1 - cos (2π κ/N)) ≥ (4 n/N)²`, `n` the distance of `κ` from the origin. -/
lemma cosp_le (κ : ZMod N) : (4 * (cd κ 0 : ℝ) / N) ^ 2 ≤ 2 * (1 - cosp κ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set z : ℤ := κ.valMinAbs with hz
  have h1 : cosp κ = Real.cos (2 * Real.pi * z / N) := by
    have h2 : (κ : ZMod N) = ((z : ℤ) : ZMod N) := (ZMod.coe_valMinAbs κ).symm
    rw [cosp, h2, ZMod.stdAddChar_coe]
    have h3 : (2 * Real.pi * Complex.I * z / N : ℂ) = ((2 * Real.pi * z / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h3, Complex.exp_ofReal_mul_I_re]
  have h2 : (cd κ 0 : ℝ) = |(z : ℝ)| := by
    rw [cd, sub_zero, ← hz, Nat.cast_natAbs, Int.cast_abs]
  have h3 : |(z : ℝ)| ≤ N / 2 := by
    rw [← h2]
    have h4 := cd_le_half κ (0 : ZMod N)
    have h5 : ((N / 2 : ℕ) : ℝ) ≤ N / 2 := Nat.cast_div_le
    exact (by exact_mod_cast h4 : (cd κ 0 : ℝ) ≤ ((N / 2 : ℕ) : ℝ)).trans h5
  have h4 : Real.cos (2 * Real.pi * z / N) = 1 - 2 * Real.sin (Real.pi * |(z : ℝ)| / N) ^ 2 := by
    have h5 : Real.cos (2 * Real.pi * z / N) = Real.cos (2 * (Real.pi * |(z : ℝ)| / N)) := by
      rcases abs_cases (z : ℝ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · congr 1; ring
      · rw [← Real.cos_neg]; congr 1; ring
    rw [h5, Real.cos_two_mul, Real.cos_sq']; ring
  have h5 : 2 / Real.pi * (Real.pi * |(z : ℝ)| / N) ≤ Real.sin (Real.pi * |(z : ℝ)| / N) := by
    apply Real.mul_le_sin (by positivity)
    rw [div_le_iff₀ hN]
    nlinarith [Real.pi_pos]
  have h6 : 2 / Real.pi * (Real.pi * |(z : ℝ)| / N) = 2 * |(z : ℝ)| / N := by field_simp
  rw [h6] at h5
  have h7 : 0 ≤ 2 * |(z : ℝ)| / N := by positivity
  rw [h1, h2, h4]
  have h8 : (2 * |(z : ℝ)| / N) ^ 2 ≤ Real.sin (Real.pi * |(z : ℝ)| / N) ^ 2 := by gcongr
  have h9 : (4 * |(z : ℝ)| / N) ^ 2 = 4 * (2 * |(z : ℝ)| / N) ^ 2 := by ring
  rw [h9]; linarith

/-- The spectrum of the covariance: `1/(a² + 4 (1 - lam k))`. -/
noncomputable def rk (a : ℝ) (k : Site N) : ℝ := (a ^ 2 + 4 * (1 - lam k))⁻¹

lemma rk_den_ge {a : ℝ} (_ha : 0 < a) (k : Site N) :
    (a + 4 * (cd k.1 0 : ℝ) / N + 4 * (cd k.2 0 : ℝ) / N) ^ 2 / 3 ≤ a ^ 2 + 4 * (1 - lam k) := by
  have h1 := cosp_le k.1
  have h2 := cosp_le k.2
  have h3 : a ^ 2 + 4 * (1 - lam k) = a ^ 2 + 2 * (1 - cosp k.1) + 2 * (1 - cosp k.2) := by rw [lam]; ring
  rw [h3]
  set x := 4 * (cd k.1 0 : ℝ) / N
  set y := 4 * (cd k.2 0 : ℝ) / N
  nlinarith [sq_nonneg (a - x), sq_nonneg (a - y), sq_nonneg (x - y)]

lemma rk_den_pos {a : ℝ} (ha : 0 < a) (k : Site N) : 0 < a ^ 2 + 4 * (1 - lam k) := by
  have h1 := (abs_le.1 (abs_lam_le k)).2
  have h2 : 0 < a ^ 2 := by positivity
  linarith

lemma rk_pos {a : ℝ} (ha : 0 < a) (k : Site N) : 0 < rk a k := inv_pos.2 (rk_den_pos ha k)

lemma rk_le {a : ℝ} (ha : 0 < a) (k : Site N) : rk a k ≤ 1 / a ^ 2 := by
  rw [rk, one_div]
  apply inv_anti₀ (by positivity)
  have h1 := (abs_le.1 (abs_lam_le k)).2
  linarith

/-- **`∑ k, (rk a k)^(3/2) ≤ 28 N²/a`** if `N a ≥ 1`. -/
theorem sum_rk_le {a : ℝ} (ha : 0 < a) (hN : 1 ≤ N * a) : ∑ k : Site N, Real.sqrt (rk a k) ^ 3 ≤ 28 * N ^ 2 / a := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3' : Real.sqrt 3 ≤ 1.7321 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  set c : ℝ := 4 / N with hc
  have hc0 : 0 < c := by positivity
  -- one term
  have h1 : ∀ k : Site N, Real.sqrt (rk a k) ^ 3 ≤ 3 * Real.sqrt 3 * (1 / (a + c * cd k.1 0 + c * cd k.2 0) ^ 3) := by
    intro k
    have h2 := rk_den_ge ha k
    have e : a + 4 * (cd k.1 0 : ℝ) / N + 4 * (cd k.2 0 : ℝ) / N = a + c * cd k.1 0 + c * cd k.2 0 := by rw [hc]; ring
    rw [e] at h2
    set t := a + c * cd k.1 0 + c * cd k.2 0 with ht
    have ht0 : 0 < t := by rw [ht]; positivity
    have h3 : Real.sqrt (rk a k) ≤ Real.sqrt 3 / t := by
      rw [Real.sqrt_le_left (by positivity), div_pow, hs3, rk, inv_eq_one_div, div_le_div_iff₀ (rk_den_pos ha k) (by positivity)]
      linarith
    calc Real.sqrt (rk a k) ^ 3 ≤ (Real.sqrt 3 / t) ^ 3 := by gcongr
      _ = 3 * Real.sqrt 3 * (1 / t ^ 3) := by rw [div_pow, show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hs3]; ring
  -- the sum over the second component
  have h2 : ∀ A : ℝ, 0 < A → ∑ κ : ZMod N, 1 / (A + c * cd κ 0) ^ 3 ≤ 2 * (1 / A ^ 3 + 1 / (2 * c) * (1 / A ^ 2)) := fun A hA =>
    (sum_cd_le (f := fun n => 1 / (A + c * n) ^ 3) fun n => by positivity).trans (by gcongr; exact sum_inv_cube_le hA hc0 _)
  have h2' : ∀ A : ℝ, 0 < A → ∑ κ : ZMod N, 1 / (A + c * cd κ 0) ^ 2 ≤ 2 * (1 / A ^ 2 + 1 / (c * A)) := fun A hA =>
    (sum_cd_le (f := fun n => 1 / (A + c * n) ^ 2) fun n => by positivity).trans (by gcongr; exact sum_inv_sq_le hA hc0 _)
  have h3 : ∑ k : Site N, 1 / (a + c * cd k.1 0 + c * cd k.2 0) ^ 3 ≤
      2 * (2 * (1 / a ^ 3 + 1 / (2 * c) * (1 / a ^ 2)) + 1 / (2 * c) * (2 * (1 / a ^ 2 + 1 / (c * a)))) := by
    rw [Fintype.sum_prod_type]
    calc ∑ κ : ZMod N, ∑ κ' : ZMod N, 1 / (a + c * cd κ 0 + c * cd κ' 0) ^ 3
        ≤ ∑ κ : ZMod N, 2 * (1 / (a + c * cd κ 0) ^ 3 + 1 / (2 * c) * (1 / (a + c * cd κ 0) ^ 2)) :=
          sum_le_sum fun κ _ => h2 _ (by positivity)
      _ = 2 * (∑ κ : ZMod N, 1 / (a + c * cd κ 0) ^ 3 + 1 / (2 * c) * ∑ κ : ZMod N, 1 / (a + c * cd κ 0) ^ 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
      _ ≤ _ := by gcongr; exacts [h2 a ha, h2' a ha]
  -- the numbers
  have h4 : 2 * (2 * (1 / a ^ 3 + 1 / (2 * c) * (1 / a ^ 2)) + 1 / (2 * c) * (2 * (1 / a ^ 2 + 1 / (c * a)))) =
      4 * (1 / a ^ 2) * (1 / a) + N / a * (1 / a) + N ^ 2 / 8 * (1 / a) := by rw [hc]; field_simp; ring
  have h5 : 1 / a ≤ N := by rw [div_le_iff₀ ha]; exact hN
  have h5' : 0 < 1 / a := by positivity
  have h6 : 1 / a ^ 2 ≤ (N : ℝ) ^ 2 := by
    have : 1 / a ^ 2 = (1 / a) ^ 2 := by ring
    rw [this]; gcongr
  have h7 : (N : ℝ) / a ≤ N ^ 2 := by
    have : (N : ℝ) / a = N * (1 / a) := by ring
    rw [this, sq]; gcongr
  calc ∑ k : Site N, Real.sqrt (rk a k) ^ 3 ≤ ∑ k : Site N, 3 * Real.sqrt 3 * (1 / (a + c * cd k.1 0 + c * cd k.2 0) ^ 3) :=
        sum_le_sum fun k _ => h1 k
    _ = 3 * Real.sqrt 3 * ∑ k : Site N, 1 / (a + c * cd k.1 0 + c * cd k.2 0) ^ 3 := by rw [mul_sum]
    _ ≤ 3 * Real.sqrt 3 * (4 * (1 / a ^ 2) * (1 / a) + N / a * (1 / a) + N ^ 2 / 8 * (1 / a)) := by rw [← h4]; gcongr
    _ ≤ 3 * 1.7321 * (4 * N ^ 2 * (1 / a) + N ^ 2 * (1 / a) + N ^ 2 / 8 * (1 / a)) := by gcongr
    _ ≤ 28 * N ^ 2 / a := by
        have h8 : 28 * (N : ℝ) ^ 2 / a = 28 * (N ^ 2 * (1 / a)) := by ring
        rw [h8]
        have h9 : 0 < (N : ℝ) ^ 2 * (1 / a) := by positivity
        nlinarith

/-! ### The quadratic forms -/

lemma prod_le_cubes {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x ^ 2 * y ^ 2 * z ^ 2 ≤ ((x * y) ^ 3 + (x * z) ^ 3 + (y * z) ^ 3) / 3 := by
  have h : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a * b * c ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3 := fun a b c ha hb hc => by
    nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - b)),
      mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b - c)),
      mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - c))]
  have h1 := h (x * y) (x * z) (y * z) (mul_nonneg hx hy) (mul_nonneg hx hz) (mul_nonneg hy hz)
  calc x ^ 2 * y ^ 2 * z ^ 2 = x * y * (x * z) * (y * z) := by ring
    _ ≤ _ := h1

/-- The trilinear sum. -/
noncomputable def G3 (g : Site N → ℝ) (k l m : Site N) : ℝ := ∑ x, g x * (lm k x * lm l x * lm m x)
/-- The bilinear sum. -/
noncomputable def G2 (g : Site N → ℝ) (k l : Site N) : ℝ := ∑ x, g x * (lm k x * lm l x)

/-- One free momentum gives Parseval's identity. -/
lemma sum_G3_sq_le (g : Site N → ℝ) (k l : Site N) : ∑ m, G3 g k l m ^ 2 ≤ 4 * N ^ 2 * ∑ x, g x ^ 2 := by
  have h1 : ∀ m, G3 g k l m = ∑ x, (g x * (lm k x * lm l x)) * lm m x := fun m => sum_congr rfl fun x _ => by ring
  simp_rw [h1]
  rw [parseval, mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h2 := lm_sq_le k x
  have h3 := lm_sq_le l x
  have h4 : lm k x ^ 2 * lm l x ^ 2 ≤ 2 * 2 := mul_le_mul h2 h3 (sq_nonneg _) (by norm_num)
  have h5 : (0 : ℝ) ≤ (N : ℝ) ^ 2 * g x ^ 2 := by positivity
  calc (N : ℝ) ^ 2 * (g x * (lm k x * lm l x)) ^ 2 = (N : ℝ) ^ 2 * g x ^ 2 * (lm k x ^ 2 * lm l x ^ 2) := by ring
    _ ≤ (N : ℝ) ^ 2 * g x ^ 2 * (2 * 2) := by gcongr
    _ = 4 * N ^ 2 * g x ^ 2 := by ring

lemma sum_G2_sq_le (g : Site N → ℝ) (k : Site N) : ∑ l, G2 g k l ^ 2 ≤ 2 * N ^ 2 * ∑ x, g x ^ 2 := by
  have h1 : ∀ l, G2 g k l = ∑ x, (g x * lm k x) * lm l x := fun l => sum_congr rfl fun x _ => by ring
  simp_rw [h1]
  rw [parseval, mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h2 := lm_sq_le k x
  have h5 : (0 : ℝ) ≤ (N : ℝ) ^ 2 * g x ^ 2 := by positivity
  calc (N : ℝ) ^ 2 * (g x * lm k x) ^ 2 = (N : ℝ) ^ 2 * g x ^ 2 * lm k x ^ 2 := by ring
    _ ≤ (N : ℝ) ^ 2 * g x ^ 2 * 2 := by gcongr
    _ = 2 * N ^ 2 * g x ^ 2 := by ring

/-- **The cubic form:** `∑ R R R (∑ g lm lm lm)² ≤ 4 N² (∑ R^(3/2))² ∑ g²`. -/
theorem cubic_form_le {R : Site N → ℝ} (hR : ∀ k, 0 ≤ R k) (g : Site N → ℝ) :
    ∑ k, ∑ l, ∑ m, R k * R l * R m * G3 g k l m ^ 2 ≤ 4 * N ^ 2 * (∑ k, Real.sqrt (R k) ^ 3) ^ 2 * ∑ x, g x ^ 2 := by
  set e : Site N → ℝ := fun k => Real.sqrt (R k) with he
  have he0 : ∀ k, 0 ≤ e k := fun k => Real.sqrt_nonneg _
  have he2 : ∀ k, R k = e k ^ 2 := fun k => (Real.sq_sqrt (hR k)).symm
  set D := ∑ k, e k ^ 3 with hD
  set B := 4 * (N : ℝ) ^ 2 * ∑ x, g x ^ 2 with hB
  have hs1 : ∀ k l m, G3 g k l m = G3 g k m l := fun k l m => sum_congr rfl fun x _ => by ring
  have hs2 : ∀ k l m, G3 g k l m = G3 g l m k := fun k l m => sum_congr rfl fun x _ => by ring
  have key : ∑ k, ∑ l, ∑ m, (e k * e l) ^ 3 * G3 g k l m ^ 2 ≤ D ^ 2 * B := by
    calc ∑ k, ∑ l, ∑ m, (e k * e l) ^ 3 * G3 g k l m ^ 2 ≤ ∑ k, ∑ l, (e k * e l) ^ 3 * B := by
          refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
          rw [← mul_sum]
          have := he0 k
          have := he0 l
          gcongr
          exact sum_G3_sq_le g k l
      _ = D ^ 2 * B := by
          simp_rw [← sum_mul]
          congr 1
          rw [hD, sq, sum_mul_sum]
          exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have key2 : ∑ k, ∑ l, ∑ m, (e k * e m) ^ 3 * G3 g k l m ^ 2 ≤ D ^ 2 * B := by
    refine le_trans (le_of_eq ?_) key
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun l _ => by rw [hs1]
  have key3 : ∑ k, ∑ l, ∑ m, (e l * e m) ^ 3 * G3 g k l m ^ 2 ≤ D ^ 2 * B := by
    refine le_trans (le_of_eq ?_) key
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by rw [hs2]
  calc ∑ k, ∑ l, ∑ m, R k * R l * R m * G3 g k l m ^ 2
      ≤ ∑ k, ∑ l, ∑ m, (((e k * e l) ^ 3 * G3 g k l m ^ 2) / 3 + ((e k * e m) ^ 3 * G3 g k l m ^ 2) / 3 +
          ((e l * e m) ^ 3 * G3 g k l m ^ 2) / 3) := by
        refine sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun m _ => ?_
        have h1 := prod_le_cubes (he0 k) (he0 l) (he0 m)
        rw [he2 k, he2 l, he2 m]
        calc e k ^ 2 * e l ^ 2 * e m ^ 2 * G3 g k l m ^ 2
            ≤ ((e k * e l) ^ 3 + (e k * e m) ^ 3 + (e l * e m) ^ 3) / 3 * G3 g k l m ^ 2 := by gcongr
          _ = _ := by ring
    _ = (∑ k, ∑ l, ∑ m, (e k * e l) ^ 3 * G3 g k l m ^ 2) / 3 + (∑ k, ∑ l, ∑ m, (e k * e m) ^ 3 * G3 g k l m ^ 2) / 3 +
          (∑ k, ∑ l, ∑ m, (e l * e m) ^ 3 * G3 g k l m ^ 2) / 3 := by simp only [sum_add_distrib, sum_div]
    _ ≤ D ^ 2 * B := by linarith
    _ = _ := by rw [hB]; ring

/-- **The quadratic form:** `∑ R R (∑ g lm lm)² ≤ 2 N² (∑ R²) ∑ g²`. -/
theorem quadratic_form_le {R : Site N → ℝ} (g : Site N → ℝ) :
    ∑ k, ∑ l, R k * R l * G2 g k l ^ 2 ≤ 2 * N ^ 2 * (∑ k, R k ^ 2) * ∑ x, g x ^ 2 := by
  set B := 2 * (N : ℝ) ^ 2 * ∑ x, g x ^ 2 with hB
  have hs : ∀ k l, G2 g k l = G2 g l k := fun k l => sum_congr rfl fun x _ => by ring
  have key : ∑ k, ∑ l, R k ^ 2 * G2 g k l ^ 2 ≤ (∑ k, R k ^ 2) * B := by
    rw [sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_sum]
    gcongr
    exact sum_G2_sq_le g k
  have key2 : ∑ k, ∑ l, R l ^ 2 * G2 g k l ^ 2 ≤ (∑ k, R k ^ 2) * B := by
    refine le_trans (le_of_eq ?_) key
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [hs]
  calc ∑ k, ∑ l, R k * R l * G2 g k l ^ 2 ≤ ∑ k, ∑ l, ((R k ^ 2 * G2 g k l ^ 2) / 2 + (R l ^ 2 * G2 g k l ^ 2) / 2) := by
        refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
        nlinarith [mul_nonneg (sq_nonneg (R k - R l)) (sq_nonneg (G2 g k l))]
    _ = (∑ k, ∑ l, R k ^ 2 * G2 g k l ^ 2) / 2 + (∑ k, ∑ l, R l ^ 2 * G2 g k l ^ 2) / 2 := by simp only [sum_add_distrib, sum_div]
    _ ≤ (∑ k, R k ^ 2) * B := by linarith
    _ = _ := by rw [hB]; ring

/-- `∑ (rk a k)² ≤ 28 N²/a²`. -/
lemma sum_rk_sq_le {a : ℝ} (ha : 0 < a) (hN : 1 ≤ N * a) : ∑ k : Site N, rk a k ^ 2 ≤ 28 * N ^ 2 / a ^ 2 := by
  have h1 : ∀ k : Site N, rk a k ^ 2 ≤ 1 / a * Real.sqrt (rk a k) ^ 3 := fun k => by
    have h2 := (rk_pos ha k).le
    have h3 : Real.sqrt (rk a k) ≤ 1 / a := by
      rw [Real.sqrt_le_left (by positivity), div_pow, one_pow]; exact rk_le ha k
    have h4 : rk a k ^ 2 = Real.sqrt (rk a k) * Real.sqrt (rk a k) ^ 3 := by
      have h5 := Real.sq_sqrt h2
      calc rk a k ^ 2 = (Real.sqrt (rk a k) ^ 2) ^ 2 := by rw [h5]
        _ = _ := by ring
    rw [h4]; gcongr
  calc ∑ k : Site N, rk a k ^ 2 ≤ ∑ k : Site N, 1 / a * Real.sqrt (rk a k) ^ 3 := sum_le_sum fun k _ => h1 k
    _ = 1 / a * ∑ k : Site N, Real.sqrt (rk a k) ^ 3 := by rw [mul_sum]
    _ ≤ 1 / a * (28 * N ^ 2 / a) := by gcongr; exact sum_rk_le ha hN
    _ = 28 * N ^ 2 / a ^ 2 := by ring

/-- The linear form. -/
lemma linear_form_le {a : ℝ} (ha : 0 < a) (g : Site N → ℝ) :
    ∑ k, rk a k * (∑ x, g x * lm k x) ^ 2 ≤ N ^ 2 / a ^ 2 * ∑ x, g x ^ 2 := by
  calc ∑ k, rk a k * (∑ x, g x * lm k x) ^ 2 ≤ ∑ k, 1 / a ^ 2 * (∑ x, g x * lm k x) ^ 2 := by
        gcongr with k; exact rk_le ha k
    _ = N ^ 2 / a ^ 2 * ∑ x, g x ^ 2 := by rw [← mul_sum, parseval]; ring

end Sums

end ClusterExpansion

end Part2

section Part3

/-!
## The lattice field as a field with levels

The noise is indexed by a level `j < L` and a momentum `κ`. The amplitude of the noise `(j, κ)` at the site `x` is
`(lev j (lam κ))^(1/2) lm κ x/N`. The levels add up to the spectrum `rk a κ = 1/(a² + 4 (1 - lam κ))` of the lattice field.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

section Amplitudes

variable {N : ℕ} [NeZero N]

/-- The amplitude of the noise `t = (j, κ)` at the site `x`. -/
noncomputable def amp (q : ℝ) (r L : ℕ) (x : Site N) (t : Fin L × Site N) : ℝ :=
  Real.sqrt (lev q r L t.1 (lam t.2)) * (lm t.2 x / N)

/-- The level of the noise `(j, κ)`. -/
def levT {L : ℕ} (t : Fin L × Site N) : ℕ := t.1

lemma resolv_eq {q a : ℝ} (hq : (q + q⁻¹) / 2 = 1 + a ^ 2 / 4) (k : Site N) : resolv q (lam k) = rk a k := by
  rw [resolv, rk, hq]; congr 1; ring

variable {q a : ℝ} {r L : ℕ}

/-- The sum over all levels gives the spectrum. -/
lemma sum_all (hq0 : 0 < q) (hq1 : q < 1) (hq : (q + q⁻¹) / 2 = 1 + a ^ 2 / 4) (hL : 1 ≤ L) (h : Site N → ℝ) :
    ∑ t : Fin L × Site N, lev q r L t.1 (lam t.2) * h t.2 = ∑ k, rk a k * h k := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun j => lev q r L j (lam k)) L, sum_lev hq0 hq1 (abs_lam_le k) r hL, resolv_eq hq]

/-- The sum over one level. -/
lemma sum_level (j : ℕ) (h : ℕ → Site N → ℝ) :
    ∑ t : Fin L × Site N, (if levT t = j then h t.1 t.2 else 0) = if j < L then ∑ k, h j k else 0 := by
  rw [Fintype.sum_prod_type, sum_comm]
  have h1 : ∀ k : Site N, ∑ i : Fin L, (if (i : ℕ) = j then h i k else 0) = if j < L then h j k else 0 := by
    intro k
    rw [Fin.sum_univ_eq_sum_range (fun i => if i = j then h i k else 0) L, sum_ite_eq' (range L) j fun i => h i k]
    simp
  calc ∑ k : Site N, ∑ i : Fin L, (if levT (i, k) = j then h (i, k).1 (i, k).2 else 0)
      = ∑ k : Site N, if j < L then h j k else 0 := sum_congr rfl fun k _ => h1 k
    _ = if j < L then ∑ k, h j k else 0 := by split_ifs <;> simp

/-- One level is exponentially small compared with the whole spectrum. -/
lemma sum_level_le {σ : ℝ} (hq4 : 1 / 4 ≤ q) (hq1 : q < 1) (hq : (q + q⁻¹) / 2 = 1 + a ^ 2 / 4) (ha : 0 < a) (hσ : σ ≤ (1 - q) * r) (j : ℕ)
    {h : Site N → ℝ} (hh : ∀ k, 0 ≤ h k) :
    ∑ t : Fin L × Site N, (if levT t = j then lev q r L t.1 (lam t.2) * h t.2 else 0) ≤
      84 * Real.exp (-(σ * j / 2)) * ∑ k, rk a k * h k := by
  have hq0 : 0 < q := by linarith
  have h0 : 0 ≤ 84 * Real.exp (-(σ * j / 2)) * ∑ k, rk a k * h k :=
    mul_nonneg (by positivity) (sum_nonneg fun k _ => mul_nonneg (rk_pos ha k).le (hh k))
  rw [sum_level j fun j k => lev q r L j (lam k) * h k]
  split_ifs
  · rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    have h1 := (lev_le_tl hq0 hq1 (abs_lam_le k) r L j).trans (tl_le hq4 hq1 (abs_lam_le k) hσ j)
    rw [resolv_eq hq] at h1
    calc lev q r L j (lam k) * h k ≤ 84 * Real.exp (-(σ * j / 2)) * rk a k * h k := mul_le_mul_of_nonneg_right h1 (hh k)
      _ = _ := by ring
  · exact h0

end Amplitudes

section Squares

variable {M r : ℕ} [NeZero M] [NeZero r]

/-- **The finite range of the levels in position space.** -/
theorem amp_range {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x x' : Site (M * r)) (j : ℕ) (h : j + 1 < dsq (sqr x) (sqr x')) :
    ∑ t : Fin M × Site (M * r), (if levT t = j then amp q r M x t * amp q r M x' t else 0) = 0 := by
  have hj : j + 1 < M := by
    have h1 := dsq_le (sqr x) (sqr x')
    omega
  have hd := dist1_of_dsq h
  have e1 : ∀ t : Fin M × Site (M * r), amp q r M x t * amp q r M x' t =
      lev q r M t.1 (lam t.2) * (lm t.2 x * lm t.2 x') / ((M * r : ℕ) : ℝ) ^ 2 := fun t => by
    have h1 := Real.mul_self_sqrt (lev_nonneg hq0 hq1 (abs_lam_le t.2) r M t.1)
    unfold amp
    calc _ = Real.sqrt (lev q r M t.1 (lam t.2)) * Real.sqrt (lev q r M t.1 (lam t.2)) * (lm t.2 x * lm t.2 x') /
          ((M * r : ℕ) : ℝ) ^ 2 := by ring
      _ = _ := by rw [h1]
  simp_rw [e1]
  rw [sum_level j fun j k => lev q r M j (lam k) * (lm k x * lm k x') / ((M * r : ℕ) : ℝ) ^ 2, ite_eq_left (by omega), ← sum_div]
  have e2 : ∑ k : Site (M * r), lev q r M j (lam k) * (lm k x * lm k x') =
      (1 - q) / (2 * (1 + q)) * ∑ i ∈ range r, q ^ (i + (j * r + 1)) * Ker (fun k => Psi (lam k) (i + (j * r + 1))) x x' := by
    unfold Ker
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [lev_of_lt hq0 hq1 (abs_lam_le k) hj, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have e3 : ∀ i ∈ range r, q ^ (i + (j * r + 1)) * Ker (fun k => Psi (lam k) (i + (j * r + 1))) x x' = 0 := fun i hi => by
    have hi' := mem_range.1 hi
    have h2 : (j + 1) * r = j * r + r := by ring
    rw [Ker_Psi _ x x' (by omega), mul_zero]
  rw [e2, sum_eq_zero e3, mul_zero, zero_div]

/-- A square contains at most `r²` points. -/
lemma card_sqr_le (k : Site M) : (univ.filter fun x : Site (M * r) => sqr x = k).card ≤ r ^ 2 := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have h1 : ∀ κ : ZMod M, (univ.filter fun b : ZMod (M * r) => sqc b = κ).card ≤ r := fun κ => by
    have hv : ∀ b : ZMod (M * r), sqc b = κ → b.val / r = κ.val := fun b hb => by
      rw [← hb, sqc, ZMod.val_natCast, Nat.mod_eq_of_lt]
      exact Nat.div_lt_of_lt_mul ((ZMod.val_lt b).trans_eq (mul_comm M r))
    calc (univ.filter fun b : ZMod (M * r) => sqc b = κ).card ≤ (range r).card := by
          refine card_le_card_of_injOn (fun b => b.val % r) (fun b _ => ?_) fun b hb b' hb' h => ?_
          · simpa using Nat.mod_lt _ hr
          · have h2 := hv b (by simpa using hb)
            have h3 := hv b' (by simpa using hb')
            have h4 : b.val = b'.val := by
              rw [← Nat.div_add_mod b.val r, ← Nat.div_add_mod b'.val r, h2, h3]
              exact congrArg _ h
            exact ZMod.val_injective _ h4
      _ = r := card_range r
  have h2 : (univ.filter fun x : Site (M * r) => sqr x = k) =
      (univ.filter fun b : ZMod (M * r) => sqc b = k.1) ×ˢ (univ.filter fun b : ZMod (M * r) => sqc b = k.2) := by
    ext x; simp [sqr, Prod.ext_iff]
  rw [h2, card_product, sq]
  exact Nat.mul_le_mul (h1 _) (h1 _)

lemma sum_square_sq_le {f : Site (M * r) → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) (k : Site M) :
    ∑ x, (if sqr x = k then f x else 0) ^ 2 ≤ C ^ 2 * r ^ 2 := by
  have h1 : ∀ x, (if sqr x = k then f x else 0) ^ 2 = if sqr x = k then f x ^ 2 else 0 := fun x => by split_ifs <;> simp
  simp_rw [h1]
  rw [← sum_filter]
  calc ∑ x ∈ univ.filter (fun x : Site (M * r) => sqr x = k), f x ^ 2
      ≤ ∑ _x ∈ univ.filter (fun x : Site (M * r) => sqr x = k), C ^ 2 :=
        sum_le_sum fun x _ => sq_le_sq' (by linarith [abs_le.1 (hf x)]) (abs_le.1 (hf x)).2
    _ = ((univ.filter fun x : Site (M * r) => sqr x = k).card : ℝ) * C ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ) ^ 2 * C ^ 2 := by gcongr; exact_mod_cast card_sqr_le k
    _ = _ := mul_comm _ _

end Squares

end ClusterExpansion

end Part3

section Part4

/-!
## The level bounds on the lattice

The spacing is `a = s/r` with `1 ≤ s ≤ 2`; the coefficient of the cubic term is `a²`, and those of the quadratic and the linear term
are at most `a² B`. The bounds do not depend on the size `M` of the torus, on `r`, and on `s`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

section Squares

variable {M r : ℕ} [NeZero M] [NeZero r]

/-- A sum over a square as a sum over all points. -/
lemma sum_square_eq (f F : Site (M * r) → ℝ) (k : Site M) :
    ∑ x ∈ univ.filter (fun x => sqr x = k), f x * F x = ∑ x, (if sqr x = k then f x else 0) * F x := by
  rw [sum_filter]; exact sum_congr rfl fun x _ => by split_ifs <;> simp

/-- The data of the lattice: the parameter `q` of the spacing `a`, the side `s = a r` of the squares. -/
structure Data (M r : ℕ) (q s a : ℝ) : Prop where
  q4 : 1 / 4 ≤ q
  q1 : q < 1
  hq : (q + q⁻¹) / 2 = 1 + a ^ 2 / 4
  a0 : 0 < a
  s1 : 1 ≤ s
  s2 : s ≤ 2
  as : a * r = s
  qa : a / 3 ≤ 1 - q

namespace Data

variable {q s a : ℝ}

lemma q0 (h : Data M r q s a) : 0 < q := by have := h.q4; linarith

lemma r0 (_h : Data M r q s a) : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)

lemma M1 (_h : Data M r q s a) : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (NeZero.ne M)

lemma N0 (_h : Data M r q s a) : (0 : ℝ) < ((M * r : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (M * r))

lemma Na (h : Data M r q s a) : 1 ≤ ((M * r : ℕ) : ℝ) * a := by
  have h1 : ((M * r : ℕ) : ℝ) * a = M * s := by rw [← h.as]; push_cast; ring
  have h2 : (1 : ℝ) ≤ M := by exact_mod_cast h.M1
  have h3 := h.s1
  rw [h1]; nlinarith

lemma sigma (h : Data M r q s a) : 1 / 3 ≤ (1 - q) * r := by
  have h1 := h.r0
  have h2 := h.qa
  have h3 := h.s1
  calc (1 : ℝ) / 3 ≤ s / 3 := by linarith
    _ = a / 3 * r := by rw [← h.as]; ring
    _ ≤ (1 - q) * r := by gcongr

lemma ar (h : Data M r q s a) : a ^ 2 * (r : ℝ) ^ 2 ≤ 4 := by
  have h1 : a ^ 2 * (r : ℝ) ^ 2 = s ^ 2 := by rw [← h.as]; ring
  have h2 := h.s1
  have h3 := h.s2
  rw [h1]; nlinarith

lemma sqrt_sq (h : Data M r q s a) (t : Fin M × Site (M * r)) :
    Real.sqrt (lev q r M t.1 (lam t.2)) ^ 2 = lev q r M t.1 (lam t.2) :=
  Real.sq_sqrt (lev_nonneg h.q0 h.q1 (abs_lam_le t.2) r M t.1)

/-- The cubic coefficients. -/
lemma cubic (h : Data M r q s a) (k : Site M) (j : ℕ) :
    ∑ t : Fin M × Site (M * r), ∑ t' : Fin M × Site (M * r), ∑ t'' : Fin M × Site (M * r),
      (if levT t = j then S3 (amp q r M) sqr (fun _ => a ^ 2) k t t' t'' ^ 2 else 0) ≤ 84 * Real.exp (-(1 / 3 * (j : ℝ) / 2)) * 12544 := by
  have ha := h.a0
  have hN0 := h.N0
  set N : ℝ := ((M * r : ℕ) : ℝ) with hN
  set g : Site (M * r) → ℝ := fun x => if sqr x = k then a ^ 2 else 0 with hg
  have hg2 : ∑ x, g x ^ 2 ≤ (a ^ 2) ^ 2 * r ^ 2 := sum_square_sq_le (f := fun _ => a ^ 2) (fun _ => (abs_of_nonneg (by positivity)).le) k
  -- the coefficients
  have e1 : ∀ t t' t'' : Fin M × Site (M * r), S3 (amp q r M) sqr (fun _ => a ^ 2) k t t' t'' ^ 2 =
      lev q r M t.1 (lam t.2) * (lev q r M t'.1 (lam t'.2) * (lev q r M t''.1 (lam t''.2) * (G3 g t.2 t'.2 t''.2 ^ 2 / N ^ 6))) := by
    intro t t' t''
    have h3 : S3 (amp q r M) sqr (fun _ => a ^ 2) k t t' t'' = Real.sqrt (lev q r M t.1 (lam t.2)) *
        Real.sqrt (lev q r M t'.1 (lam t'.2)) * Real.sqrt (lev q r M t''.1 (lam t''.2)) * (G3 g t.2 t'.2 t''.2 / N ^ 3) := by
      rw [S3, sum_square_eq (fun _ => a ^ 2), G3, sum_div, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      unfold amp
      rw [← hN, hg]; field_simp
    rw [h3]
    calc _ = Real.sqrt (lev q r M t.1 (lam t.2)) ^ 2 * (Real.sqrt (lev q r M t'.1 (lam t'.2)) ^ 2 *
          (Real.sqrt (lev q r M t''.1 (lam t''.2)) ^ 2 * (G3 g t.2 t'.2 t''.2 ^ 2 / N ^ 6))) := by ring
      _ = _ := by rw [h.sqrt_sq, h.sqrt_sq, h.sqrt_sq]
  set H : Site (M * r) → ℝ := fun l => ∑ l', rk a l' * ∑ m, rk a m * (G3 g l l' m ^ 2 / N ^ 6) with hH
  have hH0 : ∀ l, 0 ≤ H l := fun l => sum_nonneg fun l' _ => mul_nonneg (rk_pos ha l').le
    (sum_nonneg fun m _ => mul_nonneg (rk_pos ha m).le (by positivity))
  have e2 : ∀ t : Fin M × Site (M * r), ∑ t' : Fin M × Site (M * r), ∑ t'' : Fin M × Site (M * r),
      (if levT t = j then S3 (amp q r M) sqr (fun _ => a ^ 2) k t t' t'' ^ 2 else 0) =
      if levT t = j then lev q r M t.1 (lam t.2) * H t.2 else 0 := by
    intro t
    by_cases ht : levT t = j
    · simp only [ht, ite_true, e1, ← mul_sum]
      congr 1
      rw [hH]
      beta_reduce
      rw [← sum_all h.q0 h.q1 h.hq h.M1 fun l => ∑ m, rk a m * (G3 g t.2 l m ^ 2 / N ^ 6)]
      refine sum_congr rfl fun t' _ => ?_
      rw [sum_all h.q0 h.q1 h.hq h.M1 fun m => G3 g t.2 t'.2 m ^ 2 / N ^ 6]
    · simp [ht]
  rw [sum_congr rfl fun t _ => e2 t]
  refine (sum_level_le h.q4 h.q1 h.hq ha h.sigma j hH0).trans ?_
  have e3 : ∑ l, rk a l * H l = (∑ l, ∑ l', ∑ m, rk a l * rk a l' * rk a m * G3 g l l' m ^ 2) / N ^ 6 := by
    simp only [hH, mul_sum, sum_div]
    exact sum_congr rfl fun l _ => sum_congr rfl fun l' _ => sum_congr rfl fun m _ => by ring
  rw [e3]
  have h3 := cubic_form_le (N := M * r) (R := fun k => rk a k) (fun k => (rk_pos ha k).le) g
  have h4 := sum_rk_le (N := M * r) ha h.Na
  rw [← hN] at h3 h4
  have h5 : 0 ≤ ∑ k : Site (M * r), Real.sqrt (rk a k) ^ 3 := sum_nonneg fun _ _ => by positivity
  have h7 := h.ar
  have h6 : (∑ l, ∑ l', ∑ m, rk a l * rk a l' * rk a m * G3 g l l' m ^ 2) / N ^ 6 ≤ 12544 := by
    rw [div_le_iff₀ (by positivity)]
    calc ∑ l, ∑ l', ∑ m, rk a l * rk a l' * rk a m * G3 g l l' m ^ 2
        ≤ 4 * N ^ 2 * (∑ k : Site (M * r), Real.sqrt (rk a k) ^ 3) ^ 2 * ∑ x, g x ^ 2 := h3
      _ ≤ 4 * N ^ 2 * (28 * N ^ 2 / a) ^ 2 * ((a ^ 2) ^ 2 * r ^ 2) := by gcongr
      _ = 3136 * N ^ 6 * (a ^ 2 * (r : ℝ) ^ 2) := by field_simp; ring
      _ ≤ 3136 * N ^ 6 * 4 := by gcongr
      _ = 12544 * N ^ 6 := by ring
  gcongr

/-- The quadratic coefficients. -/
lemma quadratic (h : Data M r q s a) {B : ℝ} {f2 : Site (M * r) → ℝ} (hf : ∀ x, |f2 x| ≤ a ^ 2 * B) (k : Site M) (j : ℕ) :
    ∑ t : Fin M × Site (M * r), ∑ t' : Fin M × Site (M * r),
      (if levT t = j then S2 (amp q r M) sqr f2 k t t' ^ 2 else 0) ≤ 84 * Real.exp (-(1 / 3 * (j : ℝ) / 2)) * (224 * B ^ 2) := by
  have ha := h.a0
  have hN0 := h.N0
  set N : ℝ := ((M * r : ℕ) : ℝ) with hN
  set g : Site (M * r) → ℝ := fun x => if sqr x = k then f2 x else 0 with hg
  have hg2 : ∑ x, g x ^ 2 ≤ (a ^ 2 * B) ^ 2 * r ^ 2 := sum_square_sq_le hf k
  have e1 : ∀ t t' : Fin M × Site (M * r), S2 (amp q r M) sqr f2 k t t' ^ 2 =
      lev q r M t.1 (lam t.2) * (lev q r M t'.1 (lam t'.2) * (G2 g t.2 t'.2 ^ 2 / N ^ 4)) := by
    intro t t'
    have h3 : S2 (amp q r M) sqr f2 k t t' = Real.sqrt (lev q r M t.1 (lam t.2)) *
        Real.sqrt (lev q r M t'.1 (lam t'.2)) * (G2 g t.2 t'.2 / N ^ 2) := by
      rw [S2, sum_square_eq f2, G2, sum_div, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      unfold amp
      rw [← hN, hg]; field_simp
    rw [h3]
    calc _ = Real.sqrt (lev q r M t.1 (lam t.2)) ^ 2 * (Real.sqrt (lev q r M t'.1 (lam t'.2)) ^ 2 * (G2 g t.2 t'.2 ^ 2 / N ^ 4)) := by ring
      _ = _ := by rw [h.sqrt_sq, h.sqrt_sq]
  set H : Site (M * r) → ℝ := fun l => ∑ m, rk a m * (G2 g l m ^ 2 / N ^ 4) with hH
  have hH0 : ∀ l, 0 ≤ H l := fun l => sum_nonneg fun m _ => mul_nonneg (rk_pos ha m).le (by positivity)
  have e2 : ∀ t : Fin M × Site (M * r), ∑ t' : Fin M × Site (M * r),
      (if levT t = j then S2 (amp q r M) sqr f2 k t t' ^ 2 else 0) = if levT t = j then lev q r M t.1 (lam t.2) * H t.2 else 0 := by
    intro t
    by_cases ht : levT t = j
    · simp only [ht, ite_true, e1, ← mul_sum]
      congr 1
      rw [hH]
      beta_reduce
      rw [← sum_all h.q0 h.q1 h.hq h.M1 fun m => G2 g t.2 m ^ 2 / N ^ 4]
    · simp [ht]
  rw [sum_congr rfl fun t _ => e2 t]
  refine (sum_level_le h.q4 h.q1 h.hq ha h.sigma j hH0).trans ?_
  have e3 : ∑ l, rk a l * H l = (∑ l, ∑ m, rk a l * rk a m * G2 g l m ^ 2) / N ^ 4 := by
    simp only [hH, mul_sum, sum_div]
    exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring
  rw [e3]
  have h3 := quadratic_form_le (N := M * r) (R := fun k => rk a k) g
  have h4 := sum_rk_sq_le (N := M * r) ha h.Na
  rw [← hN] at h3 h4
  have h7 := h.ar
  have h6 : (∑ l, ∑ m, rk a l * rk a m * G2 g l m ^ 2) / N ^ 4 ≤ 224 * B ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc ∑ l, ∑ m, rk a l * rk a m * G2 g l m ^ 2 ≤ 2 * N ^ 2 * (∑ k : Site (M * r), rk a k ^ 2) * ∑ x, g x ^ 2 := h3
      _ ≤ 2 * N ^ 2 * (28 * N ^ 2 / a ^ 2) * ((a ^ 2 * B) ^ 2 * r ^ 2) := by gcongr
      _ = 56 * B ^ 2 * N ^ 4 * (a ^ 2 * (r : ℝ) ^ 2) := by field_simp; ring
      _ ≤ 56 * B ^ 2 * N ^ 4 * 4 := by gcongr
      _ = 224 * B ^ 2 * N ^ 4 := by ring
  gcongr

/-- The linear coefficients. -/
lemma linear (h : Data M r q s a) {B : ℝ} {f1 : Site (M * r) → ℝ} (hf : ∀ x, |f1 x| ≤ a ^ 2 * B) (k : Site M) (j : ℕ) :
    ∑ t : Fin M × Site (M * r), (if levT t = j then S1 (amp q r M) sqr f1 k t ^ 2 else 0) ≤
      84 * Real.exp (-(1 / 3 * (j : ℝ) / 2)) * (4 * B ^ 2) := by
  have ha := h.a0
  have hN0 := h.N0
  set N : ℝ := ((M * r : ℕ) : ℝ) with hN
  set g : Site (M * r) → ℝ := fun x => if sqr x = k then f1 x else 0 with hg
  have hg2 : ∑ x, g x ^ 2 ≤ (a ^ 2 * B) ^ 2 * r ^ 2 := sum_square_sq_le hf k
  have e1 : ∀ t : Fin M × Site (M * r), S1 (amp q r M) sqr f1 k t ^ 2 = lev q r M t.1 (lam t.2) * ((∑ x, g x * lm t.2 x) ^ 2 / N ^ 2) := by
    intro t
    have h3 : S1 (amp q r M) sqr f1 k t = Real.sqrt (lev q r M t.1 (lam t.2)) * ((∑ x, g x * lm t.2 x) / N) := by
      rw [S1, sum_square_eq f1, sum_div, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      unfold amp
      rw [← hN, hg]; field_simp
    rw [h3, mul_pow, h.sqrt_sq, div_pow]
  simp_rw [e1]
  refine (sum_level_le h.q4 h.q1 h.hq ha h.sigma j (h := fun l => (∑ x, g x * lm l x) ^ 2 / N ^ 2) fun l => by positivity).trans ?_
  have e3 : ∑ l, rk a l * ((∑ x, g x * lm l x) ^ 2 / N ^ 2) = (∑ l, rk a l * (∑ x, g x * lm l x) ^ 2) / N ^ 2 := by
    rw [sum_div]; exact sum_congr rfl fun l _ => by ring
  rw [e3]
  have h3 := linear_form_le (N := M * r) ha g
  rw [← hN] at h3
  have h7 := h.ar
  have h6 : (∑ l, rk a l * (∑ x, g x * lm l x) ^ 2) / N ^ 2 ≤ 4 * B ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc ∑ l, rk a l * (∑ x, g x * lm l x) ^ 2 ≤ N ^ 2 / a ^ 2 * ∑ x, g x ^ 2 := h3
      _ ≤ N ^ 2 / a ^ 2 * ((a ^ 2 * B) ^ 2 * r ^ 2) := by gcongr
      _ = B ^ 2 * N ^ 2 * (a ^ 2 * (r : ℝ) ^ 2) := by field_simp
      _ ≤ B ^ 2 * N ^ 2 * 4 := by gcongr
      _ = 4 * B ^ 2 * N ^ 2 := by ring
  gcongr

end Data

/-- **The level bounds on the lattice**, uniform in `M`, `r`, and `s`. -/
theorem lattice_levelBound {q s a B : ℝ} (h : Data M r q s a) {f2 f1 : Site (M * r) → ℝ} (h2 : ∀ x, |f2 x| ≤ a ^ 2 * B)
    (h1 : ∀ x, |f1 x| ≤ a ^ 2 * B) :
    LevelBound (amp q r M) levT sqr (fun _ => a ^ 2) f2 f1
      fun j => 84 * Real.exp (-(1 / 3 * (j : ℝ) / 2)) * (12544 + 224 * B ^ 2) where
  nonneg j := by positivity
  cubic k j := (h.cubic k j).trans (by gcongr; linarith [sq_nonneg B])
  quadratic k j := (h.quadratic h2 k j).trans (by gcongr; linarith)
  linear k j := (h.linear h1 k j).trans (by gcongr; nlinarith [sq_nonneg B])

end Squares

end ClusterExpansion

end Part4

section Part5

/-!
## The partition function on the lattice
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

section Squares

variable {M r : ℕ} [NeZero M] [NeZero r]

/-! ### The numbers -/

/-- Half of the exponent at the label `i`. -/
def qe (i : ℕ) : ℕ := (2 * i + 1) ^ 2 * (i + 1) ^ 2

/-- The bound of the number of squares at distance at most `i`. -/
def ce (i : ℕ) : ℕ := (2 * i + 1) ^ 2

lemma one_le_qe (i : ℕ) : 1 ≤ qe i := Nat.one_le_iff_ne_zero.2 (by unfold qe; positivity)

lemma sum_inv_succ_sq (K : ℕ) : ∑ i ∈ Icc 1 K, 1 / ((i : ℝ) + 1) ^ 2 ≤ 1 - 1 / ((K : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h1 : (0 : ℝ) < K + 1 := by positivity
    have h2 : 1 / (((K + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((K : ℝ) + 1) - 1 / (((K + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have h3 : 1 / ((K : ℝ) + 1) - 1 / ((K : ℝ) + 1 + 1) = 1 / (((K : ℝ) + 1) * (K + 1 + 1)) := by field_simp; ring
      rw [h3]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

/-- The geometry of the squares on the torus with the exponents `2 qe i`. -/
lemma geometry_torus : ∃ cl : Site M → ℕ → ℕ × ℕ, (∀ y i, (cl y i).1 = i) ∧ Geometry (dsq (M := M)) cl fun c => ((2 * qe c.1 : ℕ) : ℝ) := by
  refine exists_geometry (c := ce) (p := fun i => ((2 * qe i : ℕ) : ℝ)) dsq_self dsq_comm (fun _ _ h => dsq_pos h) card_dsq_le
    (fun m _ => by have := one_le_qe m; exact_mod_cast (by omega : 0 < 2 * qe m)) fun S hS => ?_
  have h1 : ∀ m : ℕ, (ce m : ℝ) / ((2 * qe m : ℕ) : ℝ) = 1 / 2 * (1 / ((m : ℝ) + 1) ^ 2) := fun m => by
    unfold ce qe; push_cast; field_simp
  have h2 : S ⊆ Icc 1 (S.sup id) := fun m hm => mem_Icc.2 ⟨hS m hm, le_sup (f := id) hm⟩
  calc ∑ m ∈ S, (ce m : ℝ) / ((2 * qe m : ℕ) : ℝ) = ∑ m ∈ S, 1 / 2 * (1 / ((m : ℝ) + 1) ^ 2) := sum_congr rfl fun m _ => h1 m
    _ ≤ ∑ m ∈ Icc 1 (S.sup id), 1 / 2 * (1 / ((m : ℝ) + 1) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => by positivity
    _ = 1 / 2 * ∑ m ∈ Icc 1 (S.sup id), 1 / ((m : ℝ) + 1) ^ 2 := by rw [mul_sum]
    _ ≤ 1 / 2 * 1 := by
        gcongr
        have h3 := sum_inv_succ_sq (S.sup id)
        have h4 : (0 : ℝ) ≤ 1 / (((S.sup id : ℕ) : ℝ) + 1) := by positivity
        linarith
    _ ≤ 1 := by norm_num

/-- The numbers `w i/g`. -/
noncomputable def wt (B : ℝ) (i : ℕ) : ℝ :=
  18 * (4 * qe i) ^ 3 * Real.sqrt (84 * Real.exp (-(1 / 3 * ((i - 1 : ℕ) : ℝ) / 2)) * (12544 + 224 * B ^ 2))

lemma wt_nonneg (B : ℝ) (i : ℕ) : 0 ≤ wt B i := by unfold wt; positivity

/-- The sum of the numbers `ce i * wt B i * exp (i/24)` is finite. The exponential is needed for the decay of correlations. -/
lemma summable_wt (B : ℝ) : Summable fun i : ℕ => (ce i : ℝ) * (wt B i * Real.exp (i / 24)) := by
  set H : ℝ := 84 * (12544 + 224 * B ^ 2) with hH
  have hH0 : 0 ≤ H := by positivity
  set ρ : ℝ := Real.exp (-(1 / 24)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := by rw [hρ, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  have hS : Summable fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ 14 * ρ ^ (i + 1) :=
    (summable_nat_add_iff (f := fun i : ℕ => (i : ℝ) ^ 14 * ρ ^ i) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one 14 (by rwa [Real.norm_of_nonneg hρ0.le]))
  refine Summable.of_nonneg_of_le (fun i => by have := wt_nonneg B i; positivity) (fun i => ?_)
    (hS.mul_left (4 * 18 * 4096 * Real.sqrt H * Real.exp (1 / 12) * Real.exp (1 / 24)))
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  -- the exponential
  have h1 : Real.sqrt (84 * Real.exp (-(1 / 3 * ((i - 1 : ℕ) : ℝ) / 2)) * (12544 + 224 * B ^ 2)) ≤
      Real.sqrt H * (Real.exp (1 / 12) * Real.exp (-(i / 12))) := by
    have h2 : (i : ℝ) - 1 ≤ ((i - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; norm_num
      · rw [Nat.cast_sub h]; simp
    have h3 : 84 * Real.exp (-(1 / 3 * ((i - 1 : ℕ) : ℝ) / 2)) * (12544 + 224 * B ^ 2) =
        H * Real.exp (-(1 / 3 * ((i - 1 : ℕ) : ℝ) / 2)) := by rw [hH]; ring
    rw [h3, Real.sqrt_mul hH0]
    gcongr
    rw [← Real.exp_add, Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    linarith
  -- the polynomial
  have h4 : (ce i : ℝ) ≤ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 := by unfold ce; push_cast; nlinarith
  have h5 : (4 * (qe i : ℝ)) ^ 3 ≤ 4096 * ((i + 1 : ℕ) : ℝ) ^ 12 := by
    have h6 : 4 * (qe i : ℝ) ≤ 16 * ((i + 1 : ℕ) : ℝ) ^ 4 := by
      unfold qe; push_cast
      have h7 : (2 * (i : ℝ) + 1) ^ 2 ≤ 4 * ((i : ℝ) + 1) ^ 2 := by nlinarith
      calc 4 * ((2 * (i : ℝ) + 1) ^ 2 * ((i : ℝ) + 1) ^ 2) ≤ 4 * (4 * ((i : ℝ) + 1) ^ 2 * ((i : ℝ) + 1) ^ 2) := by gcongr
        _ = 16 * ((i : ℝ) + 1) ^ 4 := by ring
    calc (4 * (qe i : ℝ)) ^ 3 ≤ (16 * ((i + 1 : ℕ) : ℝ) ^ 4) ^ 3 := by gcongr
      _ = 4096 * ((i + 1 : ℕ) : ℝ) ^ 12 := by ring
  have h8 : Real.exp (-((i : ℝ) / 12)) * Real.exp (i / 24) = Real.exp (1 / 24) * ρ ^ (i + 1) := by
    rw [hρ, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  unfold wt
  calc (ce i : ℝ) * (18 * (4 * qe i) ^ 3 * Real.sqrt (84 * Real.exp (-(1 / 3 * ((i - 1 : ℕ) : ℝ) / 2)) * (12544 + 224 * B ^ 2)) *
        Real.exp (i / 24))
      ≤ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (18 * (4096 * ((i + 1 : ℕ) : ℝ) ^ 12) * (Real.sqrt H * (Real.exp (1 / 12) * Real.exp (-(i / 12)))) *
        Real.exp (i / 24)) := by gcongr
    _ = 4 * 18 * 4096 * Real.sqrt H * Real.exp (1 / 12) * ((i + 1 : ℕ) : ℝ) ^ 14 * (Real.exp (-((i : ℝ) / 12)) * Real.exp (i / 24)) := by ring
    _ = _ := by rw [h8]; ring

/-- **Statement (a) on the lattice, for real coefficients.** For every bound `B` there are `g₀ > 0` and `K`, independent of the size `M` of the torus, of the number
`r` of points on the side of a square, and of the side `s ∈ [1, 2]` of the squares, such that for `0 ≤ g ≤ g₀` and all real functions
`β`, `ζ` with `|β|, |ζ| ≤ B` the partition function `𝒵 = E exp (-i g a² ∑ x, [:φ³: + β :φ²: + ζ φ])` satisfies
`exp (-K g M²) ≤ |𝒵| ≤ exp (K g M²)`; in particular it is not zero. The labels `n` of the squares are arbitrary; for `n k ≥ M` the
field is complete. -/
theorem lattice_partition_bounds (B : ℝ) : ∃ g₀ K : ℝ, 0 < g₀ ∧ 0 ≤ K ∧ ∀ (M r : ℕ) [NeZero M] [NeZero r] (s q : ℝ), 1 ≤ s → s ≤ 2 →
    1 / 4 ≤ q → q < 1 → (q + q⁻¹) / 2 = 1 + (s / r) ^ 2 / 4 → s / r / 3 ≤ 1 - q →
    ∀ β ζ : Site (M * r) → ℝ, (∀ x, |β x| ≤ B) → (∀ x, |ζ x| ≤ B) → ∀ g : ℝ, 0 ≤ g → g ≤ g₀ → ∀ n : Site M → ℕ,
    Real.exp (-(K * g * M ^ 2)) ≤ ‖∫ ξ, ∏ k, Fc (amp q r M) levT sqr (fun _ => (s / r) ^ 2) (fun x => (s / r) ^ 2 * β x)
      (fun x => (s / r) ^ 2 * ζ x) g k (n k) ξ ∂gam (Fin M × Site (M * r))‖ ∧
    ‖∫ ξ, ∏ k, Fc (amp q r M) levT sqr (fun _ => (s / r) ^ 2) (fun x => (s / r) ^ 2 * β x)
      (fun x => (s / r) ^ 2 * ζ x) g k (n k) ξ ∂gam (Fin M × Site (M * r))‖ ≤ Real.exp (K * g * M ^ 2) := by
  set K₁ : ℝ := ∑' i : ℕ, (ce i : ℝ) * (wt B i * Real.exp (i / 24)) with hK₁
  have hterm : ∀ i : ℕ, 0 ≤ (ce i : ℝ) * (wt B i * Real.exp (i / 24)) := fun i => by have := wt_nonneg B i; positivity
  have hK₁0 : 0 ≤ K₁ := tsum_nonneg hterm
  have hle : ∀ N, ∑ i ∈ Icc 1 N, (ce i : ℝ) * wt B i ≤ K₁ := fun N =>
    (sum_le_sum fun i _ => by
      have h1 := wt_nonneg B i
      have h2 : 1 ≤ Real.exp ((i : ℝ) / 24) := Real.one_le_exp (by positivity)
      gcongr
      exact le_mul_of_one_le_right h1 h2).trans ((summable_wt B).sum_le_tsum _ fun i _ => hterm i)
  refine ⟨1 / (32 * (K₁ + 1)), 4 * K₁, by positivity, by positivity, ?_⟩
  intro M r _ _ s q hs1 hs2 hq4 hq1 hq hqa β ζ hβ hζ g hg hg0 n
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have ha : 0 < s / r := div_pos (by linarith) hr
  have hLB := lattice_levelBound (M := M) (r := r) (q := q) (s := s) (a := s / r) (B := B)
    ⟨hq4, hq1, hq, ha, hs1, hs2, div_mul_cancel₀ s hr.ne', hqa⟩ (f2 := fun x => (s / r) ^ 2 * β x) (f1 := fun x => (s / r) ^ 2 * ζ x)
    (fun x => by rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hβ x) (by positivity))
    (fun x => by rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hζ x) (by positivity))
  have e1 : ∀ i : ℕ, g * (18 * (4 * (qe i : ℝ)) ^ 3) * Real.sqrt (84 * Real.exp (-(1 / 3 * ((i - 1 : ℕ) : ℝ) / 2)) * (12544 + 224 * B ^ 2)) =
      g * wt B i := fun i => by unfold wt; ring
  have hs : ∀ N, ∑ i ∈ Icc 1 N, (ce i : ℝ) * (g * wt B i) ≤ g * K₁ := fun N => by
    calc ∑ i ∈ Icc 1 N, (ce i : ℝ) * (g * wt B i) = g * ∑ i ∈ Icc 1 N, (ce i : ℝ) * wt B i := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ g * K₁ := by gcongr; exact hle N
  have hs' : ∀ N, ∑ i ∈ Icc 1 N, (ce i : ℝ) * (g * wt B i) ≤ 1 / 32 := fun N => (hs N).trans (by
    calc g * K₁ ≤ 1 / (32 * (K₁ + 1)) * (K₁ + 1) := by gcongr; linarith
      _ = 1 / 32 := by field_simp)
  have hW : ∀ N, ∑ i ∈ Icc 1 N, g * wt B i ≤ g * K₁ := fun N => (sum_le_sum fun i _ => by
    have h1 : (1 : ℝ) ≤ ce i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by unfold ce; positivity : ce i ≠ 0)
    have h2 := wt_nonneg B i
    exact le_mul_of_one_le_left (by positivity) h1).trans (hs N)
  obtain ⟨cl, hcl, hG⟩ := geometry_torus (M := M)
  have hsm : Small (dsq (M := M)) fun _ i => g * wt B i :=
    small_of_uniform (b := fun i => (ce i : ℝ)) (fun i => mul_nonneg hg (wt_nonneg B i)) (fun y i => by exact_mod_cast card_dsq_le y i) hs'
  have h := gauss_partition_bounds (g := g) (W := g * K₁) hg one_le_qe hcl hG
    (fun x x' j h => amp_range (by linarith) hq1 x x' j h) hLB (by simpa only [e1] using hsm) (by simpa only [e1] using hW) n
  have hcard : (Fintype.card (Site M) : ℝ) = (M : ℝ) ^ 2 := by rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  have e2 : 4 * (g * K₁) * (Fintype.card (Site M) : ℝ) = 4 * K₁ * g * M ^ 2 := by rw [hcard]; ring
  rw [e2] at h
  exact h

end Squares

end ClusterExpansion

end Part5
