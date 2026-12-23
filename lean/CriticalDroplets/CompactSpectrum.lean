import CriticalDroplets.TraceSequences
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Eigenvalues of a compact operator as limits of eigenvalues of matrices

A bounded operator `K` of a Hilbert space is given as the limit, in the operator norm, of operators that act as matrices `G k` on finite-dimensional subspaces (`MatApprox`). The eigenvalues of `G k`, with their multiplicities and in a
fixed order, converge to numbers `μ i`, uniformly small for large `i`. No determinant or resolvent of `K` is used.

* `exists_front`: every eigenvalue of a matrix can be moved to the first place of a triangular form by a unitary matrix.
* `MatApprox.compact`: `K` is compact.  `MatApprox.exists_index`: **every eigenvalue `z ≠ 0` of `K` is one of the `μ i`** (maximum principle for the resolvent).
* `MatApprox.finrank_gen`: **the number of indices with `μ i = z` is the algebraic multiplicity of `z`**, the dimension of the generalized eigenspace of `K` (`z ≠ 0`). Proof: one eigenvector after the other is removed (`MatApprox.deflate`, `gen_defl`).
-/

section

set_option linter.style.longLine false

open Matrix Filter Topology Set Metric
open scoped ComplexConjugate

namespace CompactSpec

/-! ### Matrices: one eigenvalue in front, and the maximum principle for the resolvent -/

section Finite

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A matrix as an operator on the space with the Euclidean norm. -/
noncomputable abbrev op (A : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A

/-- A nonzero vector on which a matrix acts as a root of its characteristic polynomial. -/
lemma exists_unit_eigenvector {A : Matrix ι ι ℂ} {ν : ℂ} (hν : ν ∈ A.charpoly.roots) : ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ op A u = ν • u := by
  have h1 : Module.End.HasEigenvalue (Matrix.toLin' A : Module.End ℂ (ι → ℂ)) ν := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact Polynomial.isRoot_of_mem_roots hν
  obtain ⟨v, hv⟩ := h1.exists_hasEigenvector
  have hAv : A *ᵥ v = ν • v := by have h := hv.apply_eq_smul; rwa [Matrix.toLin'_apply] at h
  set e : EuclideanSpace ℂ ι := WithLp.toLp 2 v with he
  have he0 : e ≠ 0 := fun h => hv.2 (by have h1 := congrArg (WithLp.ofLp) h; exact h1)
  have h2 : op A e = ν • e := by rw [he]; change WithLp.toLp 2 (A *ᵥ v) = _; rw [hAv]; rfl
  refine ⟨((‖e‖ : ℂ)⁻¹) • e, norm_smul_inv_norm he0, ?_⟩
  rw [map_smul, h2, smul_comm]

/-- **One eigenvalue in front.** For every root `ν` of the characteristic polynomial there is an orthonormal basis `u, e_1, …, e_n` and a matrix `D` such that `A u = ν u`, `A e_j ∈ span u + ∑ i, D i j e_i`. The roots of `A` are `ν` and those
of `D`. -/
theorem exists_front {n : ℕ} (hn : Fintype.card ι = n + 1) {A : Matrix ι ι ℂ} {ν : ℂ} (hν : ν ∈ A.charpoly.roots) :
    ∃ (U : Matrix ι (Unit ⊕ Fin n) ℂ) (r : Matrix Unit (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * A * U = fromBlocks (Matrix.of fun _ _ => ν) r 0 D ∧ A.charpoly.roots = ν ::ₘ D.charpoly.roots ∧
      ∃ Φ : EuclideanSpace ℂ (Unit ⊕ Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι, ∀ x, op A (Φ x) = Φ (op (fromBlocks (Matrix.of fun _ _ => ν) r 0 D) x) := by
  obtain ⟨u, hu1, hu2⟩ := exists_unit_eigenvector hν
  have hAu : A *ᵥ (WithLp.ofLp u) = ν • WithLp.ofLp u := congrArg WithLp.ofLp hu2
  have horth : Orthonormal ℂ (({Sum.inl ()} : Set (Unit ⊕ Fin n)).domRestrict fun _ => u) := by
    refine ⟨fun _ => hu1, fun i j hij => ?_⟩
    exact absurd (Subtype.ext ((Set.mem_singleton_iff.1 i.2).trans (Set.mem_singleton_iff.1 j.2).symm)) hij
  have hcard : Fintype.card ι = Fintype.card (Unit ⊕ Fin n) := by rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hn, add_comm]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (ι := Unit ⊕ Fin n) (by rw [finrank_euclideanSpace, hcard])
  have hb0 : b (Sum.inl ()) = u := hb _ (Set.mem_singleton _)
  set U : Matrix ι (Unit ⊕ Fin n) ℂ := Matrix.of fun x j => WithLp.ofLp (b j) x with hU
  have hentry : ∀ i j, (Uᴴ * U) i j = inner ℂ (b i) (b j) := fun i j => by
    rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [conjTranspose_apply, hU, Matrix.of_apply, Matrix.of_apply, Pi.star_apply, mul_comm]
  have h1 : Uᴴ * U = 1 := by
    ext i j
    rw [hentry, orthonormal_iff_ite.1 b.orthonormal i j, Matrix.one_apply]
  have h2 : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard.symm).1 h1
  have h5 : ∀ x, (A * U) x (Sum.inl ()) = ν * U x (Sum.inl ()) := fun x => by
    have h6 := congrFun hAu x
    rw [Pi.smul_apply, smul_eq_mul] at h6
    have h7 : ∀ y, U y (Sum.inl ()) = WithLp.ofLp u y := fun y => by rw [hU, Matrix.of_apply, ← hb0]
    rw [Matrix.mul_apply, h7 x, ← h6, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun y _ => by rw [h7 y]
  have h4 : ∀ i, (Uᴴ * A * U) i (Sum.inl ()) = ν * (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) i (Sum.inl ()) := fun i => by
    rw [← h1, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h5]; ring
  have h3 : (Uᴴ * A * U).toBlocks₂₁ = 0 := by
    ext i j
    rw [Matrix.toBlocks₂₁, Matrix.of_apply, h4, Matrix.one_apply_ne (by simp), mul_zero]; rfl
  have h3' : (Uᴴ * A * U).toBlocks₁₁ = Matrix.of fun _ _ => ν := by
    ext i j
    rw [Matrix.toBlocks₁₁, Matrix.of_apply, h4, Matrix.one_apply_eq, mul_one]; rfl
  have hB : Uᴴ * A * U = fromBlocks (Matrix.of fun _ _ => ν) (Uᴴ * A * U).toBlocks₁₂ 0 (Uᴴ * A * U).toBlocks₂₂ := by
    rw [← h3, ← h3', fromBlocks_toBlocks]
  refine ⟨U, (Uᴴ * A * U).toBlocks₁₂, (Uᴴ * A * U).toBlocks₂₂, h1, h2, hB, ?_, b.repr.symm, fun x => ?_⟩
  swap
  · -- the isometry
    have hΦ : ∀ x : EuclideanSpace ℂ (Unit ⊕ Fin n), b.repr.symm x = WithLp.toLp 2 (U *ᵥ WithLp.ofLp x) := fun x => by
      rw [← b.sum_repr_symm x]
      ext y
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      change _ = (U *ᵥ WithLp.ofLp x) y
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hU, Matrix.of_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hΦ, hΦ, ← hB]
    change WithLp.toLp 2 (A *ᵥ (U *ᵥ WithLp.ofLp x)) = WithLp.toLp 2 (U *ᵥ ((Uᴴ * A * U) *ᵥ WithLp.ofLp x))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 2
    rw [Matrix.mul_assoc Uᴴ A U, ← Matrix.mul_assoc U Uᴴ (A * U), h2, Matrix.one_mul]
  -- the characteristic polynomial
  have h8 : (Uᴴ * A * U).charpoly = A.charpoly := by
    have h9 := charpoly_mul_comm_of_le (Uᴴ * A) U hcard.le
    rw [hcard, Nat.sub_self, pow_zero, one_mul] at h9
    rw [h9, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have h10 : (Matrix.of fun _ _ => ν : Matrix Unit Unit ℂ).charpoly = Polynomial.X - Polynomial.C ν := by
    rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]; rfl
  rw [← h8, hB, charpoly_fromBlocks_zero₂₁, h10, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero ν) (charpoly_monic _).ne_zero),
    Polynomial.roots_X_sub_C, Multiset.singleton_add, toBlocks_fromBlocks₂₂]

/-- The power sums of the roots are the traces, and the inequality of Schur, for the roots of the characteristic polynomial. -/
theorem roots_spec (n : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ), Fintype.card ι = n →
    (∀ k : ℕ, trace (A ^ k) = (A.charpoly.roots.map fun z => z ^ k).sum) ∧ ∀ m : ℕ, (A.charpoly.roots.map fun z => ‖z‖ ^ (2 * m)).sum ≤ TraceSeq.fro (A ^ m) := by
  induction n with
  | zero =>
    intro ι _ _ A hn
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn
    rw [charpoly_isEmpty, Polynomial.roots_one]
    exact ⟨fun k => by simp [trace], fun m => by simpa using TraceSeq.fro_nonneg _⟩
  | succ n ih =>
    intro ι _ _ A hn
    have hne : A.charpoly.roots ≠ 0 := fun h => by
      have h1 := IsAlgClosed.card_roots_eq_natDegree (p := A.charpoly)
      rw [h, Multiset.card_zero, charpoly_natDegree_eq_dim, hn] at h1; omega
    obtain ⟨ν, hν⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨U, r, D, h1, h2, hB, hroots, -⟩ := exists_front hn hν
    obtain ⟨h3, h4⟩ := ih (Fin n) D (Fintype.card_fin n)
    rw [hroots]
    refine ⟨fun k => ?_, fun m => ?_⟩
    · obtain ⟨r', hr⟩ := TraceSeq.block_pow (Matrix.of fun _ _ => ν) r D k
      rw [← TraceSeq.trace_conj h2 (A ^ k), ← TraceSeq.conj_pow h1 h2, hB, hr, TraceSeq.trace_blocks, h3 k, Multiset.map_cons, Multiset.sum_cons, TraceSeq.unit_pow]; rfl
    · obtain ⟨r', hr⟩ := TraceSeq.block_pow (Matrix.of fun _ _ => ν) r D m
      rw [← TraceSeq.fro_conj h2 (A ^ m), ← TraceSeq.conj_pow h1 h2, hB, hr, Multiset.map_cons, Multiset.sum_cons]
      refine le_trans ?_ (TraceSeq.fro_blocks _ _ _)
      rw [TraceSeq.unit_pow, norm_pow, ← pow_mul, mul_comm m 2]
      exact add_le_add le_rfl (h4 m)

lemma mem_resolventSet_op {D : Matrix ι ι ℂ} {z : ℂ} (h : z ∉ D.charpoly.roots) : z ∈ resolventSet ℂ (op D) := by
  have h1 : spectrum ℂ (op D) = spectrum ℂ D := AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) D
  by_contra h2
  have h3 : z ∈ spectrum ℂ (op D) := h2
  rw [h1, Matrix.mem_spectrum_iff_isRoot_charpoly] at h3
  exact h ((Polynomial.mem_roots (Matrix.charpoly_monic D).ne_zero).2 h3)

lemma resolvent_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E →L[ℂ] E} {z : ℂ} (h : z ∈ resolventSet ℂ T) (x : E) :
    resolvent T z (z • x - T x) = x ∧ z • resolvent T z x - T (resolvent T z x) = x := by
  have h1 : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - T) := h
  have h2 : ∀ y, (algebraMap ℂ (E →L[ℂ] E) z - T) y = z • y - T y := fun y => by
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  constructor
  · rw [← h2, resolvent, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ h1, one_apply_eq_self]
  · rw [← h2, resolvent, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ h1, one_apply_eq_self]

/-- **Maximum principle for the resolvent.** If a closed disc belongs to the resolvent set, a lower bound of `z - T` on the circle holds at the centre. -/
theorem lower_bound_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} {z₀ : ℂ} {r C : ℝ} (hr : 0 < r)
    (hres : ∀ z ∈ closedBall z₀ r, z ∈ resolventSet ℂ T) (hC : ∀ z ∈ sphere z₀ r, ∀ x : E, ‖x‖ ≤ C * ‖z • x - T x‖) (x : E) : ‖x‖ ≤ C * ‖z₀ • x - T x‖ := by
  set y := z₀ • x - T x with hy
  have h1 : ∀ z ∈ closedBall z₀ r, DifferentiableAt ℂ (fun z => resolvent T z y) z := fun z hz =>
    DifferentiableAt.clm_apply (spectrum.hasDerivAt_resolvent_const_left (hres z hz)).differentiableAt (differentiableAt_const y)
  have h2 : DiffContOnCl ℂ (fun z => resolvent T z y) (ball z₀ r) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_ball z₀ hr.ne'] at hz
    exact (h1 z hz).differentiableWithinAt
  have h3 : ∀ z ∈ frontier (ball z₀ r), ‖resolvent T z y‖ ≤ C * ‖y‖ := fun z hz => by
    rw [frontier_ball z₀ hr.ne'] at hz
    have h4 := hC z hz (resolvent T z y)
    rwa [(resolvent_apply (hres z (sphere_subset_closedBall hz)) y).2] at h4
  have h5 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h2 h3 (z := z₀) (subset_closure (mem_ball_self hr))
  rwa [hy, (resolvent_apply (hres z₀ (mem_closedBall_self hr.le)) x).1, ← hy] at h5

end Finite

end CompactSpec

end

section

set_option linter.style.longLine false

open Matrix Filter Topology Set Metric

namespace CompactSpec

/-! ### Compact operators as limits of matrices -/

section Compact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Matrices `G k`, embedded by isometries `J k`, that converge to the operator `K` in the norm, together with enumerations `f k` of their eigenvalues (roots of the characteristic polynomial, repeated according to the
multiplicity) that converge to the numbers `μ i`, with a common bound `R i → 0`. -/
structure MatApprox (K : H →L[ℂ] H) (μ : ℕ → ℂ) where
  ι : ℕ → Type
  fin : ∀ k, Fintype (ι k)
  dec : ∀ k, DecidableEq (ι k)
  G : ∀ k, Matrix (ι k) (ι k) ℂ
  J : ∀ k, EuclideanSpace ℂ (ι k) →ₗᵢ[ℂ] H
  A : ℕ → H →L[ℂ] H
  comm : ∀ k x, A k (J k x) = J k (op (G k) x)
  range : ∀ k h, ∃ x, A k h = J k x
  lim : Tendsto A atTop (𝓝 K)
  f : ℕ → ℕ → ℂ
  enum : ∀ k, (G k).charpoly.roots = (Multiset.range (Fintype.card (ι k))).map (f k)
  zero : ∀ k i, Fintype.card (ι k) ≤ i → f k i = 0
  R : ℕ → ℝ
  bound : ∀ k i, ‖f k i‖ ≤ R i
  R_lim : Tendsto R atTop (𝓝 0)
  conv : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (μ i))

attribute [instance] MatApprox.fin MatApprox.dec

variable {K : H →L[ℂ] H} {μ : ℕ → ℂ}

/-- The limit is a compact operator. -/
lemma MatApprox.compact (M : MatApprox K μ) : IsCompactOperator K := by
  refine isCompactOperator_of_tendsto M.lim (Eventually.of_forall fun k => ?_)
  have h1 : (M.A k : H → H) = (M.J k).toContinuousLinearMap ∘ (ContinuousLinearMap.adjoint (M.J k).toContinuousLinearMap ∘L M.A k) := by
    funext h
    obtain ⟨x, hx⟩ := M.range k h
    rw [Function.comp_apply, ContinuousLinearMap.comp_apply, hx]
    have h2 : ContinuousLinearMap.adjoint (M.J k).toContinuousLinearMap (M.J k x) = x := by
      refine ext_inner_left ℂ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (M.J k).inner_map_map y x
    rw [h2]; rfl
  rw [h1]
  have h2 : IsCompactOperator (ContinuousLinearMap.adjoint (M.J k).toContinuousLinearMap ∘L M.A k) :=
    isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.adjoint (M.J k).toContinuousLinearMap ∘L M.A k)
  exact h2.clm_comp (M.J k).toContinuousLinearMap

omit [CompleteSpace H] in
/-- A bounded sequence has a subsequence on which a compact operator converges. -/
lemma compact_subseq (hK : IsCompactOperator K) {h : ℕ → H} (hh : ∀ k, ‖h k‖ ≤ 1) : ∃ (w : H) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k => K (h (φ k))) atTop (𝓝 w) := by
  obtain ⟨C, hC, hC'⟩ := hK.image_closedBall_subset_compact 1
  obtain ⟨w, -, φ, hφ, hw⟩ := hC.tendsto_subseq (x := fun k => K (h k)) fun k => hC' ⟨h k, mem_closedBall_zero_iff.2 (hh k), rfl⟩
  exact ⟨w, φ, hφ, hw⟩

/-- **The eigenvalues of a compact operator are discrete away from zero.** -/
theorem finite_eigenvalues (hK : IsCompactOperator K) {δ : ℝ} (hδ : 0 < δ) : {z : ℂ | δ ≤ ‖z‖ ∧ ∃ h : H, h ≠ 0 ∧ K h = z • h}.Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf with he
  choose v hv0 hv using fun n => (e n).2.2
  set z : ℕ → ℂ := fun n => (e n : ℂ) with hz
  have hzinj : Function.Injective z := Subtype.val_injective.comp e.injective
  have hli : LinearIndependent ℂ v := Module.End.eigenvectors_linearIndependent' (K : Module.End ℂ H) z hzinj v fun n =>
    ⟨Module.End.mem_eigenspace_iff.2 (hv n), hv0 n⟩
  set u := InnerProductSpace.gramSchmidtNormed ℂ v with hu
  have horth : Orthonormal ℂ u := InnerProductSpace.gramSchmidtNormed_orthonormal hli
  -- the diagonal elements
  have hinv : ∀ n, ∀ w ∈ Submodule.span ℂ (v '' Set.Iio n), K w ∈ Submodule.span ℂ (v '' Set.Iio n) := fun n w hw => by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      rw [hv m]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have hperp : ∀ n, ∀ w ∈ Submodule.span ℂ (v '' Set.Iio n), inner ℂ (u n) w = 0 := fun n w hw => by
    rw [← InnerProductSpace.span_gramSchmidt_Iio ℂ v n] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      rw [hu, InnerProductSpace.gramSchmidtNormed, inner_smul_left, InnerProductSpace.gramSchmidt_orthogonal ℂ v (ne_of_gt hm), mul_zero]
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have hdiag : ∀ n, inner ℂ (u n) (K (u n)) = z n := fun n => by
    obtain ⟨c, w, hw, huw⟩ : ∃ (c : ℂ) (w : H), w ∈ Submodule.span ℂ (v '' Set.Iio n) ∧ u n = c • v n + w := by
      refine ⟨((‖InnerProductSpace.gramSchmidt ℂ v n‖ : ℂ)⁻¹), -(((‖InnerProductSpace.gramSchmidt ℂ v n‖ : ℂ)⁻¹) • (v n - InnerProductSpace.gramSchmidt ℂ v n)), ?_, ?_⟩
      · refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
        have h1 := InnerProductSpace.gramSchmidt_def' ℂ v n
        have h2 : v n - InnerProductSpace.gramSchmidt ℂ v n = ∑ i ∈ Finset.Iio n, (ℂ ∙ InnerProductSpace.gramSchmidt ℂ v i).starProjection (v n) := by
          nth_rw 1 [h1]; rw [add_sub_cancel_left]
        rw [h2]
        refine Submodule.sum_mem _ fun i hi => ?_
        have h3 : (ℂ ∙ InnerProductSpace.gramSchmidt ℂ v i).starProjection (v n) ∈ ℂ ∙ InnerProductSpace.gramSchmidt ℂ v i := Submodule.starProjection_apply_mem _ _
        refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_ h3
        rw [← InnerProductSpace.span_gramSchmidt_Iio ℂ v n]
        exact Submodule.subset_span ⟨i, Finset.mem_Iio.1 hi, rfl⟩
      · rw [hu, InnerProductSpace.gramSchmidtNormed]
        change ((‖InnerProductSpace.gramSchmidt ℂ v n‖ : ℂ)⁻¹) • InnerProductSpace.gramSchmidt ℂ v n = _
        rw [smul_sub]; abel
    have h1 : K (u n) - z n • u n = K w - z n • w := by
      rw [huw, map_add, map_smul, hv n, smul_add, smul_comm]; abel
    have h2 : K (u n) - z n • u n ∈ Submodule.span ℂ (v '' Set.Iio n) := by
      rw [h1]; exact Submodule.sub_mem _ (hinv n w hw) (Submodule.smul_mem _ _ hw)
    have h3 := hperp n _ h2
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, horth.1 n] at h3
    have h4 := sub_eq_zero.1 h3
    rw [h4]; simp
  have hlow : ∀ n, δ ≤ ‖K (u n)‖ := fun n => by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (u n) (K (u n))
    rw [hdiag, horth.1 n, one_mul] at h1
    exact (e n).2.1.trans h1
  obtain ⟨w, φ, hφ, hw⟩ := compact_subseq hK (h := u) fun k => (horth.1 k).le
  -- the weak limit is zero
  have h1 : Tendsto (fun k => inner ℂ w (K (u (φ k)))) atTop (𝓝 (inner ℂ w w)) := (tendsto_const_nhds (x := w)).inner hw
  have h2 : Tendsto (fun k => inner ℂ w (K (u (φ k)))) atTop (𝓝 0) := by
    have h3 := (horth.inner_products_summable (x := ContinuousLinearMap.adjoint K w)).tendsto_atTop_zero
    have h4 : Tendsto (fun n => ‖inner ℂ (u n) (ContinuousLinearMap.adjoint K w)‖) atTop (𝓝 0) := by
      have h5 := h3.sqrt
      rw [Real.sqrt_zero] at h5
      exact h5.congr fun n => Real.sqrt_sq (norm_nonneg _)
    refine squeeze_zero_norm (fun k => ?_) (h4.comp hφ.tendsto_atTop)
    rw [Function.comp_apply, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  have h3 : w = 0 := inner_self_eq_zero.1 (tendsto_nhds_unique h1 h2)
  have h4 : δ ≤ ‖w‖ := ge_of_tendsto hw.norm (Eventually.of_forall fun k => hlow _)
  rw [h3, norm_zero] at h4
  linarith

end Compact

end CompactSpec

end

section

set_option linter.style.longLine false

open Matrix Filter Topology Set Metric

namespace CompactSpec

/-! ### The eigenvalues of the limit are the limits of the eigenvalues -/

section Limit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {K : H →L[ℂ] H} {μ : ℕ → ℂ}

/-- A small disc around `z₀ ≠ 0`: no other eigenvalue of `K` and no other limit `μ i` lies in it, and the eigenvalues of the matrices in it belong to indices with `μ i = z₀`. -/
lemma MatApprox.exists_disc (M : MatApprox K μ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) : ∃ r : ℝ, 0 < r ∧ (∀ z ∈ sphere z₀ r, z ∈ resolventSet ℂ K) ∧
    ∀ᶠ k in atTop, ∀ i, M.f k i ∈ closedBall z₀ r → μ i = z₀ := by
  have hz : 0 < ‖z₀‖ := norm_pos_iff.2 hz₀
  obtain ⟨I, hI⟩ := (M.R_lim.eventually_lt_const (show 0 < ‖z₀‖ / 2 by positivity)).exists_forall_of_atTop
  set F : Set ℂ := ({z : ℂ | ‖z₀‖ / 2 ≤ ‖z‖ ∧ ∃ h : H, h ≠ 0 ∧ K h = z • h} ∪ μ '' Set.Iio I) \ {z₀} with hF
  have hFf : F.Finite := ((finite_eigenvalues M.compact (by positivity)).union ((Set.finite_Iio I).image μ)).subset Set.sdiff_subset
  obtain ⟨ε, hε, hεF⟩ := Metric.mem_nhds_iff.1 (hFf.isClosed.isOpen_compl.mem_nhds (show z₀ ∈ Fᶜ from fun h => h.2 rfl))
  set r := min (ε / 2) (‖z₀‖ / 4) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hball : ∀ z ∈ closedBall z₀ r, z ∉ F ∧ ‖z₀‖ / 2 < ‖z‖ := fun z hz' => by
    have h1 : dist z z₀ ≤ r := hz'
    refine ⟨hεF (lt_of_le_of_lt h1 ((min_le_left _ _).trans_lt (by linarith))), ?_⟩
    have h2 : ‖z₀‖ ≤ ‖z‖ + dist z z₀ := by
      rw [dist_eq_norm, norm_sub_rev]
      calc ‖z₀‖ = ‖z + (z₀ - z)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have h3 : r ≤ ‖z₀‖ / 4 := min_le_right _ _
    linarith
  refine ⟨r, hr0, fun z hz' => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hball z (sphere_subset_closedBall hz')
    have h3 : z ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) h2)
    refine (M.compact.hasEigenvalue_or_mem_resolventSet h3).resolve_left fun h4 => h1 ⟨Or.inl ⟨h2.le, ?_⟩, ?_⟩
    · obtain ⟨h, hh⟩ := h4.exists_hasEigenvector
      exact ⟨h, hh.2, hh.apply_eq_smul⟩
    · intro h5
      rw [h5, mem_sphere, dist_self] at hz'; exact hr0.ne hz'
  · have h1 : ∀ i ∈ Finset.range I, ∀ᶠ k in atTop, M.f k i ∈ closedBall z₀ r → μ i = z₀ := fun i hi => by
      by_cases h2 : μ i = z₀
      · exact Eventually.of_forall fun k _ => h2
      · have h3 : μ i ∉ closedBall z₀ r := fun h4 => (hball _ h4).1 ⟨Or.inr ⟨i, Finset.mem_range.1 hi, rfl⟩, h2⟩
        filter_upwards [(M.conv i).eventually (isClosed_closedBall.isOpen_compl.mem_nhds h3)] with k hk h4 using absurd h4 hk
    filter_upwards [(Finset.eventually_all _).2 h1] with k hk i hi
    rcases lt_or_ge i I with h2 | h2
    · exact hk i (Finset.mem_range.2 h2) hi
    · have h3 := (hball _ hi).2
      have h4 := M.bound k i
      have h5 := hI i h2
      linarith

omit [CompleteSpace H] in
/-- Convergence of operators and vectors. -/
lemma tendsto_apply {A : ℕ → H →L[ℂ] H} (hA : Tendsto A atTop (𝓝 K)) {x : ℕ → H} {y : H} (hx : Tendsto x atTop (𝓝 y)) : Tendsto (fun k => A k (x k)) atTop (𝓝 (K y)) := by
  have h1 : Continuous fun p : (H →L[ℂ] H) × H => p.1 p.2 := isBoundedBilinearMap_apply.continuous
  exact (h1.tendsto (K, y)).comp (hA.prodMk_nhds hx)

/-- On a circle in the resolvent set of `K` the matrices are bounded below. -/
lemma MatApprox.exists_lower (M : MatApprox K μ) {z₀ : ℂ} {r : ℝ} (hr : ∀ z ∈ sphere z₀ r, z ∈ resolventSet ℂ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ z ∈ sphere z₀ r, ∀ x, ‖x‖ ≤ C * ‖z • x - op (M.G k) x‖ := by
  have hcont : ContinuousOn (fun z => resolvent K z) (sphere z₀ r) := fun z hz =>
    (spectrum.hasDerivAt_resolvent_const_left (hr z hz)).continuousAt.continuousWithinAt
  obtain ⟨C₀, hC₀⟩ := ((isCompact_sphere z₀ r).image_of_continuousOn hcont).isBounded.subset_closedBall 0
  set C := |C₀| + 1 with hC
  have hC1 : 0 < C := by positivity
  have hb : ∀ z ∈ sphere z₀ r, ∀ h : H, ‖h‖ ≤ C * ‖z • h - K h‖ := fun z hz h => by
    have h1 : ‖resolvent K z‖ ≤ C₀ := mem_closedBall_zero_iff.1 (hC₀ (mem_image_of_mem _ hz))
    calc ‖h‖ = ‖resolvent K z (z • h - K h)‖ := by rw [(resolvent_apply (hr z hz) h).1]
      _ ≤ ‖resolvent K z‖ * ‖z • h - K h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖z • h - K h‖ := by gcongr; exact h1.trans ((le_abs_self _).trans (by linarith))
  refine ⟨2 * C, by positivity, ?_⟩
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 M.lim).eventually_lt_const (show 0 < 1 / (2 * C) by positivity)
  filter_upwards [h2] with k hk z hz x
  have h3 := hb z hz (M.J k x)
  rw [(M.J k).norm_map] at h3
  have h4 : z • M.J k x - K (M.J k x) = M.J k (z • x - op (M.G k) x) + (M.A k - K) (M.J k x) := by
    rw [map_sub, map_smul, ← M.comm, sub_apply]; abel
  rw [h4] at h3
  have h5 : ‖(M.A k - K) (M.J k x)‖ ≤ 1 / (2 * C) * ‖x‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [(M.J k).norm_map]; gcongr
  have h6 := h3.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hC1.le)
  rw [(M.J k).norm_map] at h6
  have h7 : C * (1 / (2 * C) * ‖x‖) = ‖x‖ / 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h5 hC1.le]

/-- **Every eigenvalue of `K` is one of the limits.** -/
theorem MatApprox.exists_index (M : MatApprox K μ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {h : H} (hh : h ≠ 0) (hK : K h = z₀ • h) : ∃ i, μ i = z₀ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr, hres, hdisc⟩ := M.exists_disc hz₀
  obtain ⟨C, hC, hlow⟩ := M.exists_lower hres
  have h1 : ∀ᶠ k in atTop, ‖M.A k h‖ ≤ C * ‖z₀ • M.A k h - M.A k (M.A k h)‖ := by
    filter_upwards [hdisc, hlow] with k h2 h3
    obtain ⟨x, hx⟩ := M.range k h
    have h4 : ∀ z ∈ closedBall z₀ r, z ∈ resolventSet ℂ (op (M.G k)) := fun z hz => mem_resolventSet_op fun h5 => by
      rw [M.enum k] at h5
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h5
      exact hcon i (h2 i hz)
    have h5 := lower_bound_center hr h4 h3 x
    rwa [hx, M.comm, (M.J k).norm_map, ← map_smul, ← map_sub, (M.J k).norm_map]
  have h2 : Tendsto (fun k => M.A k h) atTop (𝓝 (K h)) := tendsto_apply M.lim tendsto_const_nhds
  have h3 : Tendsto (fun k => M.A k (M.A k h)) atTop (𝓝 (K (K h))) := tendsto_apply M.lim h2
  have h4 := le_of_tendsto_of_tendsto h2.norm (((h2.const_smul z₀).sub h3).norm.const_mul C) h1
  rw [hK, map_smul, hK, sub_self, norm_zero, mul_zero] at h4
  exact smul_ne_zero hz₀ hh (norm_le_zero_iff.1 h4)

end Limit

end CompactSpec

end

section

set_option linter.style.longLine false

open Matrix Filter Topology Set Metric

namespace CompactSpec

/-! ### Multiplicity two -/

section Block

variable {n : ℕ}

/-- A vector with the first coordinate `a` and the others `y`. -/
noncomputable def pair (a : ℂ) (y : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Unit ⊕ Fin n) := WithLp.toLp 2 (Sum.elim (fun _ => a) (WithLp.ofLp y))

/-- The other coordinates. -/
noncomputable def snd (x : EuclideanSpace ℂ (Unit ⊕ Fin n)) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j => WithLp.ofLp x (Sum.inr j)

/-- The first coordinate. -/
def fst (x : EuclideanSpace ℂ (Unit ⊕ Fin n)) : ℂ := WithLp.ofLp x (Sum.inl ())

lemma pair_fst_snd (x : EuclideanSpace ℂ (Unit ⊕ Fin n)) : pair (fst x) (snd x) = x := by
  ext j
  rcases j with j | j
  · rfl
  · rfl

lemma norm_sq_block (x : EuclideanSpace ℂ (Unit ⊕ Fin n)) : ‖x‖ ^ 2 = ‖fst x‖ ^ 2 + ‖snd x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_unique]; rfl

lemma norm_snd_eq {x : EuclideanSpace ℂ (Unit ⊕ Fin n)} (h : fst x = 0) : ‖snd x‖ = ‖x‖ := by
  have h1 := norm_sq_block x
  rw [h, norm_zero, zero_pow two_ne_zero, zero_add] at h1
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1).symm

variable {ν : ℂ} {r : Matrix Unit (Fin n) ℂ} {D : Matrix (Fin n) (Fin n) ℂ}

lemma op_block_fst (x : EuclideanSpace ℂ (Unit ⊕ Fin n)) :
    fst (op (fromBlocks (Matrix.of fun _ _ => ν) r 0 D) x) = ν * fst x + ∑ j, r () j * WithLp.ofLp (snd x) j := by
  change ((fromBlocks (Matrix.of fun _ _ => ν) r 0 D) *ᵥ WithLp.ofLp x) (Sum.inl ()) = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]; rfl

lemma op_block_snd (x : EuclideanSpace ℂ (Unit ⊕ Fin n)) : snd (op (fromBlocks (Matrix.of fun _ _ => ν) r 0 D) x) = op D (snd x) := by
  ext j
  change ((fromBlocks (Matrix.of fun _ _ => ν) r 0 D) *ᵥ WithLp.ofLp x) (Sum.inr j) = (D *ᵥ WithLp.ofLp (snd x)) j
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.mulVec, dotProduct]
  have h1 : fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => ν) r 0 D (Sum.inr j) (Sum.inl default) = 0 := rfl
  rw [h1, zero_mul, zero_add]; rfl

end Block

end CompactSpec

end

section

set_option linter.style.longLine false

open Matrix Filter Topology Set Metric

namespace CompactSpec

/-! ### Multiplicities -/

section Skip

/-- The numbers without `i₀`, in their order. -/
def skip (i₀ i : ℕ) : ℕ := if i < i₀ then i else i + 1

lemma skip_ne (i₀ i : ℕ) : skip i₀ i ≠ i₀ := by unfold skip; split <;> omega

lemma le_skip (i₀ i : ℕ) : i ≤ skip i₀ i := by unfold skip; split <;> omega

lemma skip_injective (i₀ : ℕ) : Function.Injective (skip i₀) := fun a b h => by unfold skip at h; split at h <;> split at h <;> omega

lemma exists_skip {i₀ j : ℕ} (h : j ≠ i₀) : ∃ i, skip i₀ i = j := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact ⟨j, by unfold skip; rw [ite_eq_left h1]⟩
  · refine ⟨j - 1, ?_⟩
    have h2 : ¬ j - 1 < i₀ := by omega
    unfold skip; rw [ite_eq_right h2]; omega

lemma range_map_skip {α : Type*} (g : ℕ → α) (i₀ : ℕ) (n : ℕ) (hn : i₀ ≤ n) : (Multiset.range (n + 1)).map g = g i₀ ::ₘ (Multiset.range n).map fun i => g (skip i₀ i) := by
  induction n with
  | zero =>
    obtain rfl : i₀ = 0 := by omega
    rw [Multiset.range_succ, Multiset.map_cons, Multiset.range_zero]; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge n i₀ with h | h
    · obtain rfl : i₀ = n + 1 := by omega
      rw [Multiset.range_succ, Multiset.map_cons]
      congr 1
      refine Multiset.map_congr rfl fun i hi => ?_
      rw [Multiset.mem_range] at hi
      unfold skip; rw [ite_eq_left hi]
    · have h1 : skip i₀ n = n + 1 := by unfold skip; rw [ite_eq_right (by omega)]
      rw [Multiset.range_succ, Multiset.map_cons, ih h, Multiset.cons_swap, Multiset.range_succ n, Multiset.map_cons, h1]

end Skip

section Proj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The projection on the line of a unit vector. -/
noncomputable def pr (h : H) : H →L[ℂ] H := (innerSL ℂ h).smulRight h

lemma pr_apply (h x : H) : pr h x = inner ℂ h x • h := rfl

lemma norm_pr_sub_le (a b : H) : ‖pr a - pr b‖ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 : (pr a - pr b) x = inner ℂ (a - b) x • a + inner ℂ b x • (a - b) := by
    change pr a x - pr b x = _
    rw [pr_apply, pr_apply, inner_sub_left]; module
  rw [h1]
  calc ‖inner ℂ (a - b) x • a + inner ℂ b x • (a - b)‖ ≤ (‖a - b‖ * ‖x‖) * ‖a‖ + (‖b‖ * ‖x‖) * ‖a - b‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = _ := by ring

lemma tendsto_pr {h : ℕ → H} {h₀ : H} (hh : Tendsto h atTop (𝓝 h₀)) : Tendsto (fun k => pr (h k)) atTop (𝓝 (pr h₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hh).mul (hh.norm.add_const ‖h₀‖)
  rw [zero_mul] at h1
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => norm_pr_sub_le _ _) h1

/-- The operator `K`, without the direction `h`. -/
noncomputable def defl (K : H →L[ℂ] H) (h : H) : H →L[ℂ] H := (1 - pr h) * K * (1 - pr h)

lemma defl_apply (K : H →L[ℂ] H) (h x : H) : defl K h x = K (x - pr h x) - pr h (K (x - pr h x)) := rfl

lemma pr_self {h : H} (hh : ‖h‖ = 1) : pr h h = h := by
  rw [pr_apply, inner_self_eq_norm_sq_to_K, hh]; simp

lemma pr_pr {h : H} (hh : ‖h‖ = 1) (x : H) : pr h (pr h x) = pr h x := by
  rw [pr_apply h x, map_smul, pr_self hh]

end Proj

section Deflate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {K : H →L[ℂ] H} {μ : ℕ → ℂ}

/-- The embedding of the other coordinates. -/
noncomputable def inrL (n : ℕ) : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Unit ⊕ Fin n) where
  toFun := pair 0
  map_add' x y := by
    ext j
    rcases j with j | j
    · change (0 : ℂ) = 0 + 0; rw [add_zero]
    · rfl
  map_smul' c x := by
    ext j
    rcases j with j | j
    · change (0 : ℂ) = c • 0; rw [smul_zero]
    · rfl
  norm_map' x := by
    have h1 : fst (pair 0 x) = 0 := rfl
    exact (norm_snd_eq h1).symm

omit [CompleteSpace H] in
/-- **A matrix without one of its eigenvalues.** -/
lemma MatApprox.exists_deflated (M : MatApprox K μ) {i₀ : ℕ} (hi : μ i₀ ≠ 0) : ∀ᶠ k in atTop, ∃ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℂ) (J' : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H) (h : H),
    Fintype.card (M.ι k) = n + 1 ∧ i₀ ≤ n ∧ ‖h‖ = 1 ∧ M.A k h = M.f k i₀ • h ∧ (∀ y, defl (M.A k) h (J' y) = J' (op D y)) ∧ (∀ g, ∃ y, defl (M.A k) h g = J' y) ∧
      D.charpoly.roots = (Multiset.range n).map fun i => M.f k (skip i₀ i) := by
  classical
  filter_upwards [(M.conv i₀).eventually_ne hi] with k hk
  have hlt : i₀ < Fintype.card (M.ι k) := by by_contra h2; exact hk (M.zero k i₀ (not_lt.1 h2))
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (M.ι k) = n + 1 := ⟨Fintype.card (M.ι k) - 1, by omega⟩
  have hmem : M.f k i₀ ∈ (M.G k).charpoly.roots := by rw [M.enum k]; exact Multiset.mem_map.2 ⟨i₀, Multiset.mem_range.2 hlt, rfl⟩
  obtain ⟨-, r, D, -, -, -, hroots, Φ, hΦ⟩ := exists_front hn hmem
  set B := fromBlocks (Matrix.of fun _ _ => M.f k i₀) r 0 D with hB
  obtain ⟨Q, hQ⟩ : ∃ Q : EuclideanSpace ℂ (Unit ⊕ Fin n) →ₗᵢ[ℂ] H, ∀ x, Q x = M.J k (Φ x) := ⟨(M.J k).comp Φ.toLinearIsometry, fun _ => rfl⟩
  have hA : ∀ x, M.A k (Q x) = Q (op B x) := fun x => by rw [hQ, hQ, M.comm, hΦ]
  set e : EuclideanSpace ℂ (Unit ⊕ Fin n) := pair 1 0 with he
  have he1 : ‖e‖ = 1 := by
    have h1 := norm_sq_block e
    have h2 : fst e = 1 := rfl
    have h3 : snd e = 0 := rfl
    rw [h2, h3, norm_one, norm_zero] at h1
    have h4 : ‖e‖ ^ 2 = 1 := by rw [h1]; norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4
  have hin : ∀ x, inner ℂ e x = fst x := fun x => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
    have h1 : ∀ j : Fin n, WithLp.ofLp x (Sum.inr j) * star (WithLp.ofLp e) (Sum.inr j) = 0 := fun j => by
      have h2 : star (WithLp.ofLp e) (Sum.inr j) = 0 := by change star (0 : ℂ) = 0; exact star_zero _
      rw [h2, mul_zero]
    have h3 : star (WithLp.ofLp e) (Sum.inl default) = 1 := by change star (1 : ℂ) = 1; exact star_one _
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const_zero, add_zero, h3, mul_one]; rfl
  have hproj : ∀ x, Q x - pr (Q e) (Q x) = Q (pair 0 (snd x)) := fun x => by
    rw [pr_apply, Q.inner_map_map, hin, ← map_smul, ← map_sub]
    congr 1
    ext j
    rcases j with j | j
    · change fst x - fst x * 1 = 0; rw [mul_one, sub_self]
    · change WithLp.ofLp x (Sum.inr j) - fst x * 0 = WithLp.ofLp x (Sum.inr j); rw [mul_zero, sub_zero]
  have hBe : op B e = M.f k i₀ • e := by
    rw [← pair_fst_snd (op B e), op_block_fst, op_block_snd]
    have h2 : fst e = 1 := rfl
    have h3 : snd e = 0 := rfl
    rw [h2, h3, map_zero, mul_one]
    ext j
    rcases j with j | j
    · change M.f k i₀ + ∑ j, r () j * (0 : ℂ) = M.f k i₀ * 1
      simp
    · change (0 : ℂ) = M.f k i₀ * 0; rw [mul_zero]
  refine ⟨n, D, Q.comp (inrL n), Q e, hn, by omega, by rw [Q.norm_map, he1], by rw [hA, hBe, map_smul], fun y => ?_, fun g => ?_, ?_⟩
  · change defl (M.A k) (Q e) (Q (pair 0 y)) = Q (pair 0 (op D y))
    have h1 : snd (pair 0 y) = y := rfl
    rw [defl_apply, hproj, h1, hA, hproj, op_block_snd, h1]
  · obtain ⟨x, hx⟩ := M.range k (g - pr (Q e) g)
    have h1 : M.J k x = Q (Φ.symm x) := by rw [hQ, LinearIsometryEquiv.apply_symm_apply]
    refine ⟨snd (Φ.symm x), ?_⟩
    change defl (M.A k) (Q e) g = Q (pair 0 (snd (Φ.symm x)))
    rw [defl_apply, hx, h1, hproj]
  · rw [M.enum k, hn, range_map_skip _ i₀ n (by omega)] at hroots
    exact ((Multiset.cons_inj_right _).1 hroots).symm

/-- Eigenvectors of the matrices converge to an eigenvector, on a subsequence. -/
lemma MatApprox.subseq_eigen (M : MatApprox K μ) {i : ℕ} (hi : μ i ≠ 0) {k₀ : ℕ} {h : ℕ → H} (hh1 : ∀ k, ‖h k‖ = 1) (hh2 : ∀ k, M.A (k₀ + k) (h k) = M.f (k₀ + k) i • h k) :
    ∃ (h₀ : H) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k => h (φ k)) atTop (𝓝 h₀) ∧ ‖h₀‖ = 1 ∧ K h₀ = μ i • h₀ := by
  obtain ⟨w, φ, hφ, hw⟩ := compact_subseq M.compact (h := h) fun k => (hh1 k).le
  have hφ' : Tendsto (fun k => k₀ + φ k) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_left _ _) hφ.tendsto_atTop
  have h2 : Tendsto (fun k => M.f (k₀ + φ k) i • h (φ k)) atTop (𝓝 w) := by
    have h3 : ∀ k, M.f (k₀ + φ k) i • h (φ k) = K (h (φ k)) + (M.A (k₀ + φ k) - K) (h (φ k)) := fun k => by
      rw [sub_apply, add_sub_cancel, hh2]
    have h4 : Tendsto (fun k => (M.A (k₀ + φ k) - K) (h (φ k))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) ((tendsto_iff_norm_sub_tendsto_zero.1 M.lim).comp hφ')
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hh1, mul_one]; rfl
    have h5 := hw.add h4
    rw [add_zero] at h5
    exact h5.congr fun k => (h3 k).symm
  have h3 : Tendsto (fun k => h (φ k)) atTop (𝓝 ((μ i)⁻¹ • w)) := by
    have h4 := (((M.conv i).comp hφ').inv₀ hi).smul h2
    refine h4.congr' ?_
    filter_upwards [((M.conv i).comp hφ').eventually_ne hi] with k hk
    rw [Function.comp_apply] at hk ⊢
    rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
  refine ⟨(μ i)⁻¹ • w, φ, hφ, h3, ?_, ?_⟩
  · exact tendsto_nhds_unique h3.norm (tendsto_const_nhds.congr fun k => (hh1 (φ k)).symm)
  · have h4 := tendsto_nhds_unique ((K.continuous.tendsto _).comp h3) hw
    rw [h4, smul_smul, mul_inv_cancel₀ hi, one_smul]

/-- **An operator without one of its eigenvalues.** It is again a limit of matrices, and its numbers `μ` are the others. -/
theorem MatApprox.deflate (M : MatApprox K μ) {i₀ : ℕ} (hi : μ i₀ ≠ 0) : ∃ h : H, ‖h‖ = 1 ∧ K h = μ i₀ • h ∧ Nonempty (MatApprox (defl K h) fun i => μ (skip i₀ i)) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (M.exists_deflated hi)
  choose n D J' h h1 h2 h3 h4 h5 h6 h7 using fun k : ℕ => hk₀ (k₀ + k) (Nat.le_add_right _ _)
  obtain ⟨h₀, φ, hφ, hlim, hn, hK⟩ := M.subseq_eigen hi h3 h4
  have hφ' : Tendsto (fun k => k₀ + φ k) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_left _ _) hφ.tendsto_atTop
  have hskip : Tendsto (skip i₀) atTop atTop := tendsto_atTop_mono (le_skip i₀) tendsto_id
  refine ⟨h₀, hn, hK, ⟨{
    ι := fun k => Fin (n (φ k))
    fin := fun k => inferInstance
    dec := fun k => inferInstance
    G := fun k => D (φ k)
    J := fun k => J' (φ k)
    A := fun k => defl (M.A (k₀ + φ k)) (h (φ k))
    comm := fun k x => h5 (φ k) x
    range := fun k g => h6 (φ k) g
    lim := ?_
    f := fun k i => M.f (k₀ + φ k) (skip i₀ i)
    enum := fun k => ?_
    zero := fun k i hik => ?_
    R := fun i => M.R (skip i₀ i)
    bound := fun k i => M.bound _ _
    R_lim := M.R_lim.comp hskip
    conv := fun i => (M.conv _).comp hφ' }⟩⟩
  · have h8 : Tendsto (fun k => (1 : H →L[ℂ] H) - pr (h (φ k))) atTop (𝓝 (1 - pr h₀)) := tendsto_const_nhds.sub (tendsto_pr hlim)
    exact (h8.mul (M.lim.comp hφ')).mul h8
  · rw [Fintype.card_fin]; exact h7 (φ k)
  · rw [Fintype.card_fin] at hik
    refine M.zero _ _ ?_
    rw [h1 (φ k)]
    have h8 := h2 (φ k)
    have h9 : skip i₀ i = i + 1 := by unfold skip; rw [ite_eq_right (by omega)]
    omega

omit [CompleteSpace H] in
/-- Only finitely many `μ i` are equal to a number that is not zero. -/
lemma MatApprox.finite_index (M : MatApprox K μ) {z : ℂ} (hz : z ≠ 0) : {i | μ i = z}.Finite := by
  have h1 : ∀ᶠ i in atTop, M.R i < ‖z‖ := M.R_lim.eventually (gt_mem_nhds (norm_pos_iff.2 hz))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine (Set.finite_lt_nat N).subset fun i hi => ?_
  by_contra h2
  have h3 : ‖μ i‖ ≤ M.R i := le_of_tendsto (M.conv i).norm (Eventually.of_forall fun k => M.bound k i)
  rw [show μ i = z from hi] at h3
  exact absurd (hN i (not_lt.1 h2)) (not_lt.2 h3)

end Deflate

section Count

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : H →L[ℂ] H}

/-- The generalized eigenspace of a bounded operator: `(K - z)^k f = 0` for some `k`. -/
noncomputable abbrev gen (K : H →L[ℂ] H) (z : ℂ) : Submodule ℂ H := Module.End.maxGenEigenspace (K : Module.End ℂ H) z

/-- The endomorphism `K - z`. -/
noncomputable abbrev shf (K : H →L[ℂ] H) (z : ℂ) : Module.End ℂ H := (K : Module.End ℂ H) - z • 1

lemma mem_gen {z : ℂ} {f : H} : f ∈ gen K z ↔ ∃ k : ℕ, (shf K z ^ k) f = 0 := Module.End.mem_maxGenEigenspace _ _ _

lemma shf_apply (z : ℂ) (f : H) : shf K z f = K f - z • f := rfl

/-- **The generalized eigenspace without the direction of an eigenvector.** -/
theorem gen_defl {z : ℂ} (hz : z ≠ 0) {h : H} (hh : ‖h‖ = 1) (hK : K h = z • h) : gen K z = (ℂ ∙ h) ⊔ gen (defl K h) z ∧ (ℂ ∙ h) ⊓ gen (defl K h) z = ⊥ := by
  have hin : inner ℂ h h = 1 := by rw [inner_self_eq_norm_sq_to_K, hh]; simp
  -- the two operators commute with the projection
  have hc : ∀ x, shf K z x - pr h (shf K z x) = shf (defl K h) z (x - pr h x) := fun x => by
    have h1 : x - pr h x - pr h (x - pr h x) = x - pr h x := by rw [map_sub, pr_pr hh, sub_self, sub_zero]
    rw [shf_apply, shf_apply, defl_apply, h1]
    have h2 : K x = K (x - pr h x) + K (pr h x) := by rw [← map_add, sub_add_cancel]
    have h3 : K (pr h x) = z • pr h x := by rw [pr_apply, map_smul, hK, smul_comm]
    rw [h2, h3]
    generalize K (x - pr h x) = y
    rw [map_sub, map_add, map_smul, map_smul, pr_pr hh]; module
  have hck : ∀ (k : ℕ) x, (shf K z ^ k) x - pr h ((shf K z ^ k) x) = (shf (defl K h) z ^ k) (x - pr h x) := fun k => by
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hc]
  -- vectors of the smaller space are orthogonal to `h`
  have hi : ∀ (k : ℕ) x, inner ℂ h ((shf (defl K h) z ^ k) x) = (-z) ^ k * inner ℂ h x := fun k => by
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, one_mul]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, mul_apply_eq_comp, ih, shf_apply, inner_sub_right, inner_smul_right, defl_apply, inner_sub_right, pr_apply h (K _), inner_smul_right, hin]
      ring
  have horth : ∀ v ∈ gen (defl K h) z, inner ℂ h v = 0 := fun v hv => by
    obtain ⟨k, hk⟩ := mem_gen.1 hv
    have h1 := hi k v
    rw [hk, inner_zero_right] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero k (neg_ne_zero.2 hz))
  have hh1 : shf K z h = 0 := by rw [shf_apply, hK, sub_self]
  refine ⟨le_antisymm (fun x hx => ?_) (sup_le ?_ fun v hv => ?_), (Submodule.eq_bot_iff _).2 fun x hx => ?_⟩
  · obtain ⟨k, hk⟩ := mem_gen.1 hx
    have h1 : x - pr h x ∈ gen (defl K h) z := mem_gen.2 ⟨k, by rw [← hck, hk, map_zero, sub_zero]⟩
    have h2 : pr h x ∈ ℂ ∙ h := by rw [pr_apply]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self h)
    have h3 : x = pr h x + (x - pr h x) := by abel
    rw [h3]; exact Submodule.add_mem_sup h2 h1
  · rw [Submodule.span_singleton_le_iff_mem]
    exact mem_gen.2 ⟨1, by rw [pow_one, hh1]⟩
  · obtain ⟨k, hk⟩ := mem_gen.1 hv
    have h1 : v - pr h v = v := by rw [pr_apply, horth v hv, zero_smul, sub_zero]
    have h2 := hck k v
    rw [h1, hk, pr_apply] at h2
    refine mem_gen.2 ⟨k + 1, ?_⟩
    rw [pow_succ', mul_apply_eq_comp, sub_eq_zero.1 h2, map_smul, hh1, smul_zero]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx.1
    have h1 := horth _ hx.2
    rw [inner_smul_right, hin, mul_one] at h1
    rw [h1, zero_smul]

variable [CompleteSpace H]

/-- **The number of indices with `μ i = z` is the algebraic multiplicity of the eigenvalue `z`**, the dimension of the generalized eigenspace. -/
theorem MatApprox.finrank_gen {z : ℂ} (hz : z ≠ 0) (m : ℕ) : ∀ (K : H →L[ℂ] H) (μ : ℕ → ℂ), Nonempty (MatApprox K μ) → {i | μ i = z}.ncard = m →
    FiniteDimensional ℂ (gen K z) ∧ Module.finrank ℂ (gen K z) = m := by
  induction m with
  | zero =>
    rintro K μ ⟨M⟩ hm
    have h1 := (Set.ncard_eq_zero (M.finite_index hz)).1 hm
    have h2 : ∀ x, shf K z x = 0 → x = 0 := fun x hx => by
      by_contra h3
      obtain ⟨i, hi⟩ := M.exists_index hz h3 (sub_eq_zero.1 hx)
      have h4 : i ∈ {i | μ i = z} := hi
      rw [h1] at h4; exact h4
    have h3 : ∀ (k : ℕ) x, (shf K z ^ k) x = 0 → x = 0 := fun k => by
      induction k with
      | zero => intro x hx; exact hx
      | succ k ih => intro x hx; rw [pow_succ, mul_apply_eq_comp] at hx; exact h2 x (ih _ hx)
    have h4 : gen K z = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
      obtain ⟨k, hk⟩ := mem_gen.1 hx
      exact h3 k x hk
    rw [h4]
    exact ⟨inferInstance, finrank_bot ℂ H⟩
  | succ m ih =>
    rintro K μ ⟨M⟩ hm
    obtain ⟨i₀, hi₀⟩ := Set.nonempty_of_ncard_ne_zero (s := {i | μ i = z}) (by omega)
    have hi₀' : μ i₀ = z := hi₀
    obtain ⟨h, hh, hK, hM'⟩ := M.deflate (i₀ := i₀) (by rw [hi₀']; exact hz)
    rw [hi₀'] at hK
    have h1 : skip i₀ '' {i | μ (skip i₀ i) = z} = {i | μ i = z} \ {i₀} := by
      ext j
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, skip_ne i₀ i⟩
      · rintro ⟨hj, hj'⟩
        obtain ⟨i, rfl⟩ := exists_skip hj'
        exact ⟨i, hj, rfl⟩
    have h2 : {i | μ (skip i₀ i) = z}.ncard = m := by
      rw [← Set.ncard_image_of_injective _ (skip_injective i₀), h1, Set.ncard_sdiff_singleton_of_mem hi₀, hm]; rfl
    obtain ⟨h3, h4⟩ := ih (defl K h) _ hM' h2
    obtain ⟨h5, h6⟩ := gen_defl hz hh hK
    have hh0 : h ≠ 0 := fun h0 => by rw [h0, norm_zero] at hh; exact zero_ne_one hh
    have h7 := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ h) (gen (defl K h) z)
    rw [h6, finrank_bot, add_zero, finrank_span_singleton hh0, h4] at h7
    rw [h5]
    exact ⟨inferInstance, by rw [h7, add_comm]⟩

end Count

end CompactSpec

end
