import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.PSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Traces of powers of matrices

* `fro`: the sum of the squares of the elements of a matrix; it does not change under unitary transformations.
* `exists_sorted`: finite lists of numbers in the order of decreasing moduli.
* `trace_pow_eq`: the trace of a power is a sum over closed paths.  `fro_pow_le`: comparison with a matrix with nonnegative elements.
* `tendsto_riemann`: Riemann sums of continuous functions with a Gaussian bound converge.
-/

section

open Matrix Module
open scoped ComplexConjugate

namespace TraceSeq

/-! ### The inequality of Schur for a matrix and all its powers -/

section Schur

/-- The square of the Hilbert–Schmidt norm. -/
noncomputable def fro {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

lemma fro_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : 0 ≤ fro A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma fro_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ((fro A : ℝ) : ℂ) = trace (Aᴴ * A) := by
  rw [trace, fro, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, RCLike.star_def, Complex.conj_mul']

/-- The norm does not change under a unitary transformation. -/
lemma fro_conj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {U : Matrix ι κ ℂ} (h2 : U * Uᴴ = 1)
    (A : Matrix ι ι ℂ) : fro (Uᴴ * A * U) = fro A := by
  have h3 : trace ((Uᴴ * A * U)ᴴ * (Uᴴ * A * U)) = trace (Aᴴ * A) := by
    have h4 : (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) = Uᴴ * (Aᴴ * A * U) := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc Uᴴ * (Aᴴ * U) * (Uᴴ * A * U) = Uᴴ * Aᴴ * (U * Uᴴ) * A * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (Aᴴ * A * U) := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h4, trace_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]
  have h4 := fro_eq (Uᴴ * A * U)
  rw [h3, ← fro_eq A] at h4
  exact_mod_cast h4

lemma conj_pow {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {U : Matrix ι κ ℂ} (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1)
    (A : Matrix ι ι ℂ) (k : ℕ) : (Uᴴ * A * U) ^ k = Uᴴ * A ^ k * U := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, h1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc Uᴴ * A ^ k * U * (Uᴴ * A * U) = Uᴴ * A ^ k * (U * Uᴴ) * A * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (A ^ k * A) * U := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma trace_conj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {U : Matrix ι κ ℂ} (h2 : U * Uᴴ = 1)
    (A : Matrix ι ι ℂ) : trace (Uᴴ * A * U) = trace A := by
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]

lemma block_pow {κ : Type*} [Fintype κ] [DecidableEq κ] (a : Matrix Unit Unit ℂ) (r : Matrix Unit κ ℂ) (D : Matrix κ κ ℂ) (k : ℕ) :
    ∃ r' : Matrix Unit κ ℂ, (fromBlocks a r 0 D) ^ k = fromBlocks (a ^ k) r' 0 (D ^ k) := by
  induction k with
  | zero => exact ⟨0, by rw [pow_zero, pow_zero, pow_zero, fromBlocks_one]⟩
  | succ k ih =>
    obtain ⟨r', h⟩ := ih
    refine ⟨a ^ k * r + r' * D, ?_⟩
    rw [pow_succ, h, fromBlocks_multiply, pow_succ, pow_succ]
    simp

lemma trace_blocks {κ : Type*} [Fintype κ] (a : Matrix Unit Unit ℂ) (r : Matrix Unit κ ℂ) (D : Matrix κ κ ℂ) : trace (fromBlocks a r 0 D) = a () () + trace D := by
  rw [trace, Fintype.sum_sum_type, Fintype.sum_unique]; rfl

lemma unit_pow (a : Matrix Unit Unit ℂ) (k : ℕ) : (a ^ k) () () = (a () ()) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fintype.sum_unique, pow_succ, ← ih]

lemma fro_blocks {κ : Type*} [Fintype κ] (a : Matrix Unit Unit ℂ) (r : Matrix Unit κ ℂ) (D : Matrix κ κ ℂ) :
    ‖a () ()‖ ^ 2 + fro D ≤ fro (fromBlocks a r 0 D) := by
  have h0 : fro (fromBlocks a r 0 D) = ∑ i : Unit, ∑ j, ‖fromBlocks a r 0 D (Sum.inl i) j‖ ^ 2 + ∑ i : κ, ∑ j, ‖fromBlocks a r 0 D (Sum.inr i) j‖ ^ 2 := by
    rw [fro, Fintype.sum_sum_type]
  rw [h0, fro]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · rw [Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_unique]
    have h1 : (0 : ℝ) ≤ ∑ j, ‖fromBlocks a r 0 D (Sum.inl default) (Sum.inr j)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : fromBlocks a r 0 D (Sum.inl default) (Sum.inl default) = a () () := rfl
    rw [h2]; linarith
  · rw [Fintype.sum_sum_type]
    have h1 : (0 : ℝ) ≤ ∑ j, ‖fromBlocks a r 0 D (Sum.inr i) (Sum.inl j)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : ∑ j, ‖fromBlocks a r 0 D (Sum.inr i) (Sum.inr j)‖ ^ 2 = ∑ j, ‖D i j‖ ^ 2 := rfl
    rw [h2]; linarith

end Schur

end TraceSeq

end

section

open Set Filter Topology

namespace TraceSeq

/-! ### Limits of traces: the sequence of the levels -/

section Levels

/-- Every finite multiset of complex numbers is enumerated with decreasing moduli. -/
lemma exists_sorted (n : ℕ) : ∀ M : Multiset ℂ, Multiset.card M = n → ∃ f : ℕ → ℂ, (∀ i, ‖f (i + 1)‖ ≤ ‖f i‖) ∧ (∀ i, n ≤ i → f i = 0) ∧
    (∀ i < n, f i ∈ M) ∧ M = (Multiset.range n).map f := by
  induction n with
  | zero =>
    intro M hM
    rw [Multiset.card_eq_zero] at hM
    exact ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i), by rw [hM]; simp⟩
  | succ n ih =>
    intro M hM
    have hne : M.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty]
      intro h; rw [h, Multiset.card_zero] at hM; omega
    obtain ⟨z, hz, hmax⟩ := M.toFinset.exists_max_image (fun z => ‖z‖) hne
    rw [Multiset.mem_toFinset] at hz
    have hM' : z ::ₘ M.erase z = M := Multiset.cons_erase hz
    obtain ⟨f, h1, h2, h3, h4⟩ := ih (M.erase z) (by rw [Multiset.card_erase_of_mem hz, hM]; rfl)
    have hle : ∀ i, ‖f i‖ ≤ ‖z‖ := fun i => by
      rcases lt_or_ge i n with hi | hi
      · exact hmax _ (Multiset.mem_toFinset.2 (Multiset.mem_of_mem_erase (h3 i hi)))
      · rw [h2 i hi, norm_zero]; exact norm_nonneg z
    refine ⟨fun i => Nat.casesOn i z f, fun i => ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
    · cases i with
      | zero => exact hle 0
      | succ i => exact h1 i
    · cases i with
      | zero => omega
      | succ i => exact h2 i (by omega)
    · cases i with
      | zero => exact hz
      | succ i => exact Multiset.mem_of_mem_erase (h3 i (by omega))
    · have h5 : Multiset.range (n + 1) = 0 ::ₘ (Multiset.range n).map Nat.succ := by
        change ((List.range (n + 1) : List ℕ) : Multiset ℕ) = _
        rw [List.range_succ_eq_map]; rfl
      rw [h5, Multiset.map_cons, Multiset.map_map]
      nth_rw 1 [← hM', h4]
      rfl

end Levels

end TraceSeq

end

section

open Matrix Module MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace TraceSeq

/-! ### Closed paths, comparison of matrices, and Riemann sums -/

section Paths

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_paths {R : Type*} [CommRing R] (A : Matrix ι ι R) (m : ℕ) : ∀ B : Matrix ι ι R,
    ∑ f : Fin (m + 1) → ι, (∏ j : Fin m, A (f j.castSucc) (f j.succ)) * B (f (Fin.last m)) (f 0) = trace (A ^ m * B) := by
  induction m with
  | zero =>
    intro B
    rw [pow_zero, Matrix.one_mul, trace]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun f => ?_
    simp [Equiv.funUnique]
  | succ m ih =>
    intro B
    rw [pow_succ, Matrix.mul_assoc, ← ih (A * B)]
    have h1 := (Fin.snocEquiv fun _ : Fin (m + 2) => ι).sum_comp fun f : Fin (m + 2) → ι =>
      (∏ j : Fin (m + 1), A (f j.castSucc) (f j.succ)) * B (f (Fin.last (m + 1))) (f 0)
    rw [← h1, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fin.snocEquiv_apply]
    set f : Fin (m + 2) → ι := Fin.snoc (α := fun _ => ι) g c with hf
    have h2 : ∀ i : Fin (m + 1), f i.castSucc = g i := fun i => by rw [hf]; exact Fin.snoc_castSucc (α := fun _ => ι) c g i
    have h3 : f (Fin.last (m + 1)) = c := by rw [hf]; exact Fin.snoc_last (α := fun _ => ι) c g
    have h4 : f 0 = g 0 := h2 0
    have h5 : ∀ i : Fin m, f i.castSucc.succ = g i.succ := fun i => by rw [← h2 i.succ, Fin.succ_castSucc]
    have h6 : f (Fin.last m).succ = c := by rw [Fin.succ_last]; exact h3
    rw [Fin.prod_univ_castSucc, h3, h4, h6]
    simp_rw [h2, h5]
    ring

/-- **The trace of a power is a sum over closed paths.** -/
theorem trace_pow_eq {R : Type*} [CommRing R] (A : Matrix ι ι R) (n : ℕ) [NeZero n] : trace (A ^ n) = ∑ f : ZMod n → ι, ∏ j, A (f j) (f (j + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  rw [pow_succ, ← sum_paths A m A]
  change _ = ∑ f : Fin (m + 1) → ι, ∏ j : Fin (m + 1), A (f j) (f (j + 1))
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fin.prod_univ_castSucc, Fin.last_add_one]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [Fin.coeSucc_eq_succ]

lemma norm_pow_apply_le {A : Matrix ι ι ℂ} {P : Matrix ι ι ℝ} (h : ∀ i j, ‖A i j‖ ≤ P i j) (n : ℕ) : ∀ i j, ‖(A ^ n) i j‖ ≤ (P ^ n) i j := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (ih i k) (h k j) (norm_nonneg _) ((norm_nonneg _).trans (ih i k))

/-- **Comparison.** If `|A i j| ≤ P i j` for a symmetric matrix `P`, the Hilbert–Schmidt norm of a power of `A` is at most the trace of the double power of `P`. -/
lemma fro_pow_le {A : Matrix ι ι ℂ} {P : Matrix ι ι ℝ} (h : ∀ i j, ‖A i j‖ ≤ P i j) (hP : Pᵀ = P) (n : ℕ) : fro (A ^ n) ≤ trace (P ^ (2 * n)) := by
  have h1 : trace (P ^ (2 * n)) = ∑ i, ∑ j, (P ^ n) i j ^ 2 := by
    rw [two_mul, pow_add, trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : (P ^ n) j i = (P ^ n) i j := by
      have h3 : (P ^ n)ᵀ = P ^ n := by rw [transpose_pow, hP]
      nth_rw 1 [← h3]; rfl
    rw [h2, sq]
  rw [h1, fro]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_pow_apply_le h n i j) 2

end Paths

section Riemann

/-- The numbers `-N, …, N`. -/
abbrev Grid (N : ℕ) : Type := {i : ℤ // i ∈ Finset.Icc (-(N : ℤ)) N}

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The lower corner of the cell of `x`. -/
noncomputable def corner (N : ℕ) (x : κ → ℝ) (j : κ) : ℝ := 1 / ((N : ℝ) + 1) * (⌊((N : ℝ) + 1) * x j⌋ : ℝ)

/-- The cells of the grid that belong to `x`. -/
def InGrid (N : ℕ) (x : κ → ℝ) : Prop := ∀ j, ⌊((N : ℝ) + 1) * x j⌋ ∈ Finset.Icc (-(((N + 1) ^ 2 : ℕ) : ℤ)) ((N + 1) ^ 2 : ℕ)

open Classical in
/-- The step function of `F`. -/
noncomputable def stepF (F : (κ → ℝ) → ℂ) (N : ℕ) (x : κ → ℝ) : ℂ := if InGrid N x then F (corner N x) else 0

omit [Fintype κ] [DecidableEq κ] in
lemma corner_le (N : ℕ) (x : κ → ℝ) (j : κ) : corner N x j ≤ x j ∧ x j ≤ corner N x j + 1 / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 := Int.floor_le (((N : ℝ) + 1) * x j)
  have h2 := (Int.lt_floor_add_one (((N : ℝ) + 1) * x j)).le
  rw [corner]
  constructor
  · rw [one_div, inv_mul_le_iff₀ hN]; exact h1
  · rw [← mul_add_one, one_div, le_inv_mul_iff₀ hN]; exact h2

/-- The integral of a step function is a Riemann sum. -/
lemma integral_stepF (F : (κ → ℝ) → ℂ) (N : ℕ) : ∫ x, stepF F N x =
    ∑ f : κ → Grid ((N + 1) ^ 2), ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) ^ Fintype.card κ * F fun j => 1 / ((N : ℝ) + 1) * ((f j : ℤ) : ℝ) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set B : (κ → Grid ((N + 1) ^ 2)) → Set (κ → ℝ) := fun f => univ.pi fun j =>
    Ico (1 / ((N : ℝ) + 1) * ((f j : ℤ) : ℝ)) (1 / ((N : ℝ) + 1) * (((f j : ℤ) : ℝ) + 1)) with hB
  have hmem : ∀ f x, x ∈ B f ↔ ∀ j, ⌊((N : ℝ) + 1) * x j⌋ = (f j : ℤ) := fun f x => by
    rw [hB]; beta_reduce
    rw [mem_univ_pi]
    refine forall_congr' fun j => ?_
    rw [Int.floor_eq_iff, mem_Ico, one_div, inv_mul_le_iff₀ hN, lt_inv_mul_iff₀ hN]
  have h1 : ∀ x, stepF F N x = ∑ f : κ → Grid ((N + 1) ^ 2), (B f).indicator (fun _ => F fun j => 1 / ((N : ℝ) + 1) * ((f j : ℤ) : ℝ)) x := fun x => by
    rw [stepF]
    split_ifs with hx
    · set f₀ : κ → Grid ((N + 1) ^ 2) := fun j => ⟨⌊((N : ℝ) + 1) * x j⌋, hx j⟩ with hf₀
      rw [Finset.sum_eq_single f₀]
      · rw [indicator_of_mem ((hmem f₀ x).2 fun j => rfl)]; rfl
      · intro f _ hne
        refine indicator_of_notMem (fun h => hne ?_) _
        funext j
        exact Subtype.ext ((hmem f x).1 h j).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine (Finset.sum_eq_zero fun f _ => indicator_of_notMem (fun h => hx fun j => ?_) _).symm
      rw [(hmem f x).1 h j]; exact (f j).2
  have hBm : ∀ f, MeasurableSet (B f) := fun f => MeasurableSet.univ_pi fun j => measurableSet_Ico
  have hle : ∀ f : κ → Grid ((N + 1) ^ 2), (fun j => 1 / ((N : ℝ) + 1) * ((f j : ℤ) : ℝ)) ≤ fun j => 1 / ((N : ℝ) + 1) * (((f j : ℤ) : ℝ) + 1) := fun f j => by
    beta_reduce; gcongr; linarith
  have hBv : ∀ f, volume (B f) ≠ ⊤ := fun f => by
    rw [hB]; beta_reduce
    rw [Real.volume_pi_Ico]; exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  simp_rw [h1]
  rw [integral_finsetSum _ fun f _ => (integrable_indicator_iff (hBm f)).2 (integrableOn_const (hBv f))]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [integral_indicator_const _ (hBm f)]
  have h2 : volume.real (B f) = (1 / ((N : ℝ) + 1)) ^ Fintype.card κ := by
    rw [Measure.real, hB]; beta_reduce
    rw [Real.volume_pi_Ico_toReal (hle f)]
    have h3 : ∀ j, 1 / ((N : ℝ) + 1) * (((f j : ℤ) : ℝ) + 1) - 1 / ((N : ℝ) + 1) * ((f j : ℤ) : ℝ) = 1 / ((N : ℝ) + 1) := fun j => by ring
    simp_rw [h3]
    rw [Finset.prod_const, Finset.card_univ]
  rw [h2, Complex.real_smul]; push_cast; ring

omit [DecidableEq κ] in
lemma integrable_gauss_pi {c : ℝ} (hc : 0 < c) : Integrable fun x : κ → ℝ => Real.exp (-(c * ∑ j, x j ^ 2)) := by
  have h1 : ∀ x : κ → ℝ, Real.exp (-(c * ∑ j, x j ^ 2)) = ∏ j, Real.exp (-c * x j ^ 2) := fun x => by
    rw [← neg_mul, Finset.mul_sum, Real.exp_sum]
  simp_rw [h1]
  exact Integrable.fintype_prod (f := fun _ : κ => fun t : ℝ => Real.exp (-c * t ^ 2)) fun _ => integrable_exp_neg_mul_sq hc

omit [Fintype κ] [DecidableEq κ] in
lemma tendsto_corner (x : κ → ℝ) : Tendsto (fun N => corner N x) atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro j
  have h1 : Tendsto (fun N : ℕ => x j - 1 / ((N : ℝ) + 1)) atTop (𝓝 (x j - 0)) := tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun N => by have := (corner_le N x j).2; beta_reduce; linarith) fun N => (corner_le N x j).1

omit [DecidableEq κ] in
lemma measurable_stepF {F : (κ → ℝ) → ℂ} (hF : Continuous F) (N : ℕ) : Measurable (stepF F N) := by
  have hfl : ∀ j : κ, Measurable fun x : κ → ℝ => ⌊((N : ℝ) + 1) * x j⌋ := fun j => by
    have h0 : Measurable fun x : κ → ℝ => ((N : ℝ) + 1) * x j := measurable_const.mul (measurable_pi_apply j)
    exact h0.floor
  have h1 : MeasurableSet {x : κ → ℝ | InGrid N x} := by
    have h3 : {x : κ → ℝ | InGrid N x} = ⋂ j, {x : κ → ℝ | ⌊((N : ℝ) + 1) * x j⌋ ∈ Finset.Icc (-(((N + 1) ^ 2 : ℕ) : ℤ)) ((N + 1) ^ 2 : ℕ)} := by
      ext x; simp only [InGrid, mem_iInter]; rfl
    rw [h3]
    exact MeasurableSet.iInter fun j => hfl j (Finset.measurableSet _)
  have h4 : ∀ j : κ, Measurable fun x : κ → ℝ => ((⌊((N : ℝ) + 1) * x j⌋ : ℤ) : ℝ) := fun j =>
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (hfl j)
  have h2 : Measurable fun x : κ → ℝ => corner N x := Measurable.of_eval fun j => (h4 j).const_mul (1 / ((N : ℝ) + 1))
  exact Measurable.ite h1 (hF.measurable.comp h2) measurable_const

omit [DecidableEq κ] in
lemma norm_stepF_le {F : (κ → ℝ) → ℂ} {K c : ℝ} (hc : 0 < c) (hb : ∀ x, ‖F x‖ ≤ K * Real.exp (-(c * ∑ j, x j ^ 2))) (N : ℕ) (x : κ → ℝ) :
    ‖stepF F N x‖ ≤ K * Real.exp (c * Fintype.card κ) * Real.exp (-(c / 2 * ∑ j, x j ^ 2)) := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 0)) (Real.exp_pos _)
  rw [stepF]
  split_ifs
  · refine (hb _).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
    have h1 : ∀ j, x j ^ 2 / 2 - 1 ≤ corner N x j ^ 2 := fun j => by
      have h2 := corner_le N x j
      have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have h3 : 1 / ((N : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h5 : x j ^ 2 ≤ 2 * corner N x j ^ 2 + 2 * (x j - corner N x j) ^ 2 := by nlinarith [sq_nonneg (x j - 2 * corner N x j)]
      have h7 : 0 ≤ x j - corner N x j := by linarith
      have h8 : x j - corner N x j ≤ 1 := by linarith
      have h6 : (x j - corner N x j) ^ 2 ≤ 1 := by nlinarith
      linarith
    have h2 := Finset.sum_le_sum fun (j : κ) (_ : j ∈ Finset.univ) => h1 j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.sum_div] at h2
    nlinarith
  · rw [norm_zero]; positivity

omit [DecidableEq κ] in
lemma tendsto_stepF {F : (κ → ℝ) → ℂ} (hF : Continuous F) (x : κ → ℝ) : Tendsto (fun N => stepF F N x) atTop (𝓝 (F x)) := by
  have h1 : Tendsto (fun N => F (corner N x)) atTop (𝓝 (F x)) := (hF.tendsto x).comp (tendsto_corner x)
  refine h1.congr' ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (∑ j, |x j|)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hx : InGrid N x := fun j => by
    have h2 : |x j| ≤ N := by
      refine (Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (hN₀.trans ?_)
      exact_mod_cast hN
    have h3 := abs_le.1 h2
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast; nlinarith
    · have h4 : ((⌊((N : ℝ) + 1) * x j⌋ : ℤ) : ℝ) ≤ (((N + 1) ^ 2 : ℕ) : ℝ) := by
        refine (Int.floor_le _).trans ?_
        push_cast; nlinarith
      exact_mod_cast h4
  rw [stepF, ite_eq_left hx]

/-- **Riemann sums** over the grid with the spacing `1/(N+1)` and the half-width `N + 1` converge to the integral, for continuous functions bounded by a Gaussian. -/
theorem tendsto_riemann {F : (κ → ℝ) → ℂ} (hF : Continuous F) {K c : ℝ} (hc : 0 < c) (hb : ∀ x, ‖F x‖ ≤ K * Real.exp (-(c * ∑ j, x j ^ 2))) :
    Tendsto (fun N : ℕ => ∑ f : κ → Grid ((N + 1) ^ 2), ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) ^ Fintype.card κ * F fun j => 1 / ((N : ℝ) + 1) * ((f j : ℤ) : ℝ))
      atTop (𝓝 (∫ x, F x)) := by
  simp_rw [← integral_stepF]
  exact tendsto_integral_of_dominated_convergence (fun x => K * Real.exp (c * Fintype.card κ) * Real.exp (-(c / 2 * ∑ j, x j ^ 2)))
    (fun N => (measurable_stepF hF N).aestronglyMeasurable) ((integrable_gauss_pi (by linarith)).const_mul _)
    (fun N => Eventually.of_forall fun x => norm_stepF_le hc hb N x) (Eventually.of_forall fun x => tendsto_stepF hF x)

/-- The same for real functions. -/
theorem tendsto_riemann_real {F : (κ → ℝ) → ℝ} (hF : Continuous F) {K c : ℝ} (hc : 0 < c) (hb : ∀ x, |F x| ≤ K * Real.exp (-(c * ∑ j, x j ^ 2))) :
    Tendsto (fun N : ℕ => ∑ f : κ → Grid ((N + 1) ^ 2), (1 / ((N : ℝ) + 1)) ^ Fintype.card κ * F fun j => 1 / ((N : ℝ) + 1) * ((f j : ℤ) : ℝ))
      atTop (𝓝 (∫ x, F x)) := by
  have h1 := tendsto_riemann (F := fun x => (F x : ℂ)) (Complex.continuous_ofReal.comp hF) hc (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hb x)
  rw [integral_complex_ofReal] at h1
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  rw [Complex.ofReal_re] at h2
  refine h2.congr fun N => ?_
  rw [Function.comp_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

end Riemann

end TraceSeq

end
