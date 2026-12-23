import CriticalDroplets.HeatOperator
import CriticalDroplets.CompactSpectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Hilbert-Schmidt norms, the inequality of Schur, and the bound by the harmonic oscillator

Step 1 of the proof of Theorem 2: the second part of Eq. (3.9).

* `hs`, `trace_mul`: Hilbert-Schmidt norms and traces as sums over an orthonormal basis. `hs_le_of_pointwise`: an operator with `|A f(x)| ≤ D(x) ‖f‖`, `D` square integrable, has a finite Hilbert-Schmidt norm.
* `schur_operator`: **the inequality of Schur for an operator**: `∑ |z|² ≤ ‖K‖²` over the eigenvalues with their algebraic multiplicities. On the finite-dimensional invariant subspace that belongs to finitely many eigenvalues take the triangular
  form in an orthonormal basis.
* `heatOp_majorant`: **the kernel of `exp (-τ H)` is at most `exp (τ C)` times the kernel for the oscillator** `-d²/dx² + w² x²`, for every lower bound `Re V ≥ w² x² - C` of the potential. In every step of the time-sliced Feynman-Kac formula the
  modulus of the kernel is at most that of the oscillator.
* `hs_heatOp_le`: `‖exp (-τ H)‖² ≤ exp (2τ C)/(2 sinh (2τ w))`. `levels_le`: the same bound for `∑ |μ|²` over the eigenvalues of `exp (-τ H)`, which is the printed bound in Eqs. (3.9) and (A.5).
-/

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

/-! ### Traces and Hilbert-Schmidt norms in an orthonormal basis -/

section HS

variable {ι : Type*} (b : HilbertBasis ι ℂ L2R)

/-- The square of the Hilbert-Schmidt norm. -/
noncomputable def hs (A : L2R →L[ℂ] L2R) : ℝ≥0∞ := ∑' i, ‖A (b i)‖ₑ ^ 2

lemma enorm_sq_eq_ofReal {E : Type*} [NormedAddCommGroup E] (x : E) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg x)]

lemma parseval (x : L2R) : ∑' i, ‖(inner ℂ (b i) x : ℂ)‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  have h1 := b.hasSum_inner_mul_inner x x
  have h2 : ∀ i, (inner ℂ x (b i) : ℂ) * inner ℂ (b i) x = ((‖(inner ℂ (b i) x : ℂ)‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [← inner_conj_symm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp only [h2] at h1
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h3 : HasSum (fun i => ‖(inner ℂ (b i) x : ℂ)‖ ^ 2) (‖x‖ ^ 2) := by
    have h4 : ((‖x‖ : ℂ) ^ 2) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have h5 : HasSum (fun i => ((‖(inner ℂ (b i) x : ℂ)‖ ^ 2 : ℝ) : ℂ)) ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [← h4]; exact h1
    exact Complex.hasSum_ofReal.1 h5
  simp_rw [enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h3.summable, h3.tsum_eq]

lemma hs_adjoint (A : L2R →L[ℂ] L2R) : hs b (ContinuousLinearMap.adjoint A) = hs b A := by
  unfold hs
  calc ∑' i, ‖ContinuousLinearMap.adjoint A (b i)‖ₑ ^ 2 = ∑' i, ∑' j, ‖(inner ℂ (b j) (ContinuousLinearMap.adjoint A (b i)) : ℂ)‖ₑ ^ 2 := tsum_congr fun i => (parseval b _).symm
    _ = ∑' i, ∑' j, ‖(inner ℂ (b i) (A (b j)) : ℂ)‖ₑ ^ 2 := tsum_congr fun i => tsum_congr fun j => by
        rw [ContinuousLinearMap.adjoint_inner_right, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, norm_inner_symm]
    _ = ∑' j, ∑' i, ‖(inner ℂ (b i) (A (b j)) : ℂ)‖ₑ ^ 2 := tsum_comm
    _ = _ := tsum_congr fun j => parseval b _

lemma hs_mul_left (S A : L2R →L[ℂ] L2R) : hs b (S * A) ≤ ‖S‖ₑ ^ 2 * hs b A := by
  unfold hs
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [mul_apply_eq_comp, ← mul_pow]
  exact pow_le_pow_left' (S.le_opENorm _) 2

lemma hs_mul_right (S A : L2R →L[ℂ] L2R) : hs b (A * S) ≤ ‖S‖ₑ ^ 2 * hs b A := by
  have h1 := hs_mul_left b (ContinuousLinearMap.adjoint S) (ContinuousLinearMap.adjoint A)
  have h2 : ContinuousLinearMap.adjoint S * ContinuousLinearMap.adjoint A = ContinuousLinearMap.adjoint (A * S) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_mul]
  have h3 : ‖ContinuousLinearMap.adjoint S‖ₑ = ‖S‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]
  rwa [h2, hs_adjoint, hs_adjoint, h3] at h1

/-- **The trace of a product.** If both factors have finite Hilbert-Schmidt norms, the diagonal elements of the product are absolutely summable. -/
theorem trace_mul {A B : L2R →L[ℂ] L2R} (hA : hs b A ≠ ∞) (hB : hs b B ≠ ∞) : Summable (fun i => ‖(inner ℂ (b i) ((A * B) (b i)) : ℂ)‖) ∧
    ‖∑' i, (inner ℂ (b i) ((A * B) (b i)) : ℂ)‖ ≤ Real.sqrt (hs b A).toReal * Real.sqrt (hs b B).toReal := by
  have key : ∀ C : L2R →L[ℂ] L2R, hs b C ≠ ∞ → Summable (fun i => ‖C (b i)‖ ^ 2) ∧ ∑' i, ‖C (b i)‖ ^ 2 = (hs b C).toReal := fun C hC => by
    have h1 : hs b C = ∑' i, ENNReal.ofReal (‖C (b i)‖ ^ 2) := tsum_congr fun i => enorm_sq_eq_ofReal _
    rw [h1] at hC ⊢
    have h2 : Summable fun i => ‖C (b i)‖ ^ 2 := by
      have h3 := ENNReal.summable_toReal hC
      exact h3.congr fun i => ENNReal.toReal_ofReal (sq_nonneg _)
    refine ⟨h2, ?_⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h2, ENNReal.toReal_ofReal (tsum_nonneg fun i => sq_nonneg _)]
  obtain ⟨a1, a2⟩ := key (ContinuousLinearMap.adjoint A) (by rwa [hs_adjoint])
  rw [hs_adjoint] at a2
  obtain ⟨b1, b2⟩ := key B hB
  have hle : ∀ i, ‖(inner ℂ (b i) ((A * B) (b i)) : ℂ)‖ ≤ ‖ContinuousLinearMap.adjoint A (b i)‖ * ‖B (b i)‖ := fun i => by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left]; exact norm_inner_le_norm _ _
  have h22 : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := fun x => Real.rpow_two x
  have hCS := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two (f := fun i => ‖ContinuousLinearMap.adjoint A (b i)‖) (g := fun i => ‖B (b i)‖)
    (fun i => norm_nonneg _) (fun i => norm_nonneg _) (by simpa only [h22] using a1) (by simpa only [h22] using b1)
  simp only [h22] at hCS
  rw [a2, b2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  have hs1 : Summable fun i => ‖(inner ℂ (b i) ((A * B) (b i)) : ℂ)‖ := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hle hCS.1
  exact ⟨hs1, (norm_tsum_le_tsum_norm hs1).trans ((Summable.tsum_le_tsum hle hs1 hCS.1).trans hCS.2)⟩

/-- The trace of an operator of rank one. -/
lemma trace_rank_one (l : L2R →L[ℂ] ℂ) (v : L2R) (X : L2R →L[ℂ] L2R) : HasSum (fun i => (inner ℂ (b i) (l (X (b i)) • v) : ℂ)) (l (X v)) := by
  have h1 := (l.comp X).hasSum (b.hasSum_repr v)
  have h2 : (fun i => (inner ℂ (b i) (l (X (b i)) • v) : ℂ)) = (l.comp X) ∘ fun i => b.repr v i • b i := funext fun i => by
    rw [Function.comp_apply, inner_smul_right, map_smul, b.repr_apply_apply, smul_eq_mul, mul_comm]; rfl
  rw [h2]; exact h1

/-- **Operators with a pointwise bound are Hilbert-Schmidt operators.** -/
theorem hs_le_of_pointwise {A : L2R →L[ℂ] L2R} {D : ℝ → ℝ} (h : ∀ f : L2R, ∀ᵐ x, ‖A f x‖ ≤ D x * ‖f‖) : hs b A ≤ ∫⁻ x, ENNReal.ofReal (D x) ^ 2 := by
  classical
  unfold hs
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  -- finite combinations with coefficients in a countable dense set
  obtain ⟨C, hC1, hC2⟩ := TopologicalSpace.exists_countable_dense (s → ℂ)
  have h1 : ∀ c : s → ℂ, ∀ᵐ x, ‖∑ i, c i * A (b i) x‖ ≤ D x * Real.sqrt (∑ i, ‖c i‖ ^ 2) := fun c => by
    have e1 : ‖∑ i, c i • b (i : ι)‖ = Real.sqrt (∑ i, ‖c i‖ ^ 2) := by
      have h2 := (b.orthonormal.comp (fun i : s => (i : ι)) Subtype.val_injective).inner_sum c c Finset.univ
      have h3 : (inner ℂ (∑ i, c i • b (i : ι)) (∑ i, c i • b (i : ι)) : ℂ) = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
        rw [show (∑ i, c i • b (i : ι)) = ∑ i, c i • (b ∘ fun i : s => (i : ι)) i from rfl, h2]; push_cast
        exact Finset.sum_congr rfl fun i _ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [inner_self_eq_norm_sq_to_K] at h3
      have h4 : ‖∑ i, c i • b (i : ι)‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := Complex.ofReal_injective (by rw [← h3]; push_cast; rfl)
      rw [← h4, Real.sqrt_sq (norm_nonneg _)]
    have h2 := h (∑ i, c i • b (i : ι))
    rw [e1, map_sum] at h2
    filter_upwards [h2, Lp.coeFn_finsetSum Finset.univ fun i : s => A (c i • b (i : ι)), ae_all_iff.2 fun i : s => Lp.coeFn_smul (c i) (A (b (i : ι)))] with x a1 a2 a3
    rw [a2, Finset.sum_apply] at a1
    refine le_trans (le_of_eq ?_) a1
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, a3 i, Pi.smul_apply, smul_eq_mul]
  have h2 : ∀ᵐ x, ∑ i ∈ s, ‖A (b i) x‖ₑ ^ 2 ≤ ENNReal.ofReal (D x) ^ 2 := by
    have h3 : ∀ᵐ x, ∀ c ∈ C, ‖∑ i, c i * A (b i) x‖ ≤ D x * Real.sqrt (∑ i, ‖c i‖ ^ 2) := (ae_ball_iff hC1).2 fun c _ => h1 c
    filter_upwards [h3] with x hx
    have h4 : ∀ c : s → ℂ, ‖∑ i, c i * A (b i) x‖ ≤ D x * Real.sqrt (∑ i, ‖c i‖ ^ 2) := fun c => by
      have hcl : IsClosed {c : s → ℂ | ‖∑ i, c i * A (b i) x‖ ≤ D x * Real.sqrt (∑ i, ‖c i‖ ^ 2)} := isClosed_le (by fun_prop) (by fun_prop)
      exact hcl.closure_subset_iff.2 (fun c hc => hx c hc) (hC2 c)
    have h5 := h4 fun i => conj (A (b i) x)
    have h6 : ∑ i : s, conj (A (b i) x) * A (b i) x = ((∑ i : s, ‖A (b i) x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun i _ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have h0 : 0 ≤ ∑ i : s, ‖A (b i) x‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [h6, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at h5
    simp only [Complex.norm_conj] at h5
    set Q := ∑ i : s, ‖A (b i) x‖ ^ 2 with hQ
    have h7 : ∑ i ∈ s, ‖A (b i) x‖ₑ ^ 2 = ENNReal.ofReal Q := by
      rw [hQ, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ← Finset.sum_coe_sort s]
      exact Finset.sum_congr rfl fun i _ => enorm_sq_eq_ofReal _
    rw [h7]
    rcases h0.eq_or_lt with h8 | h8
    · rw [← h8, ENNReal.ofReal_zero]; exact zero_le
    · have h9 : 0 < Real.sqrt Q := Real.sqrt_pos.2 h8
      have h10 : Real.sqrt Q ≤ D x := by
        have h11 : Real.sqrt Q * Real.sqrt Q ≤ D x * Real.sqrt Q := by rw [Real.mul_self_sqrt h0]; exact h5
        exact le_of_mul_le_mul_right h11 h9
      rw [← ENNReal.ofReal_pow (h9.le.trans h10)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc Q = Real.sqrt Q ^ 2 := (Real.sq_sqrt h0).symm
        _ ≤ D x ^ 2 := pow_le_pow_left₀ h9.le h10 2
  calc ∑ i ∈ s, ‖A (b i)‖ₑ ^ 2 = ∑ i ∈ s, ∫⁻ x, ‖A (b i) x‖ₑ ^ 2 := Finset.sum_congr rfl fun i _ => enorm_sq _
    _ = ∫⁻ x, ∑ i ∈ s, ‖A (b i) x‖ₑ ^ 2 := (lintegral_finsetSum _ fun i _ => (measurable_enorm_L2 _).pow_const 2).symm
    _ ≤ _ := lintegral_mono_ae h2

end HS

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

open CompactSpec

/-! ### The inequality of Schur for the eigenvalues of an operator -/

section Schur

variable {ι : Type*} (b : HilbertBasis ι ℂ L2R)

/-- Every orthonormal system gives at most the Hilbert-Schmidt norm. -/
lemma sum_enorm_sq_le_hs {n : ℕ} {e : Fin n → L2R} (he : Orthonormal ℂ e) (A : L2R →L[ℂ] L2R) : ∑ k, ‖A (e k)‖ₑ ^ 2 ≤ hs b A := by
  have h1 : ∀ i, ∑ k, ‖(inner ℂ (b i) (A (e k)) : ℂ)‖ₑ ^ 2 ≤ ‖ContinuousLinearMap.adjoint A (b i)‖ₑ ^ 2 := fun i => by
    have h2 := he.sum_inner_products_le (x := ContinuousLinearMap.adjoint A (b i)) (s := Finset.univ)
    have h3 : ∀ k, ‖(inner ℂ (b i) (A (e k)) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (‖(inner ℂ (e k) (ContinuousLinearMap.adjoint A (b i)) : ℂ)‖ ^ 2) := fun k => by
      rw [enorm_sq_eq_ofReal, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    simp_rw [h3]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _, enorm_sq_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal h2
  calc ∑ k, ‖A (e k)‖ₑ ^ 2 = ∑ k, ∑' i, ‖(inner ℂ (b i) (A (e k)) : ℂ)‖ₑ ^ 2 := Finset.sum_congr rfl fun k _ => (parseval b _).symm
    _ = ∑' i, ∑ k, ‖(inner ℂ (b i) (A (e k)) : ℂ)‖ₑ ^ 2 := by
        simp_rw [← tsum_fintype (L := SummationFilter.unconditional _)]; exact tsum_comm
    _ ≤ ∑' i, ‖ContinuousLinearMap.adjoint A (b i)‖ₑ ^ 2 := tsum_le_tsum h1
    _ = hs b A := hs_adjoint b A

/-- The inequality on a finite-dimensional invariant subspace, by the triangular form of a matrix. -/
lemma schur_subspace (K : L2R →L[ℂ] L2R) (W : Submodule ℂ L2R) [FiniteDimensional ℂ W] (hW : ∀ x ∈ W, K x ∈ W) :
    ((((K : Module.End ℂ L2R).restrict hW).charpoly.roots.map fun z => ‖z‖ ^ 2).sum) ≤ ∑ k, ‖K (stdOrthonormalBasis ℂ W k : L2R)‖ ^ 2 := by
  set f : Module.End ℂ W := (K : Module.End ℂ L2R).restrict hW with hf
  set o := stdOrthonormalBasis ℂ W with ho
  set A : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ := LinearMap.toMatrix o.toBasis o.toBasis f with hA
  have h1 : f.charpoly = A.charpoly := (LinearMap.charpoly_toMatrix f o.toBasis).symm
  have h2 := (roots_spec _ (Fin (Module.finrank ℂ W)) A (Fintype.card_fin _)).2 1
  simp only [mul_one, pow_one] at h2
  rw [h1]
  refine h2.trans (le_of_eq ?_)
  unfold TraceSeq.fro
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h3 : ∀ j, A j k = inner ℂ (o j) (f (o k)) := fun j => by
    rw [hA, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  simp_rw [h3]
  rw [o.sum_sq_norm_inner_right]
  rfl

/-- **The inequality of Schur for an operator.** The eigenvalues, repeated according to their algebraic multiplicity, satisfy `∑ |z|² ≤ ‖K‖²` with the Hilbert-Schmidt norm. On the finite-dimensional invariant subspace that belongs to finitely many
eigenvalues, take the triangular form in an orthonormal basis. -/
theorem schur_operator (K : L2R →L[ℂ] L2R) (Z : Finset ℂ) (hfin : ∀ z ∈ Z, FiniteDimensional ℂ (gen K z)) :
    ∑ z ∈ Z, (Module.finrank ℂ (gen K z) : ℝ≥0∞) * ‖z‖ₑ ^ 2 ≤ hs b K := by
  classical
  set W : Submodule ℂ L2R := ⨆ z ∈ Z, gen K z with hWd
  have hWf : FiniteDimensional ℂ W := by
    have h1 : ∀ z : Z, FiniteDimensional ℂ (gen K (z : ℂ)) := fun z => hfin z z.2
    rw [hWd, iSup_subtype']
    exact Submodule.finiteDimensional_iSup fun z : Z => gen K (z : ℂ)
  have hle : ∀ z ∈ Z, gen K z ≤ W := fun z hz => le_biSup (fun z => gen K z) hz
  have hW : ∀ x ∈ W, K x ∈ W := by
    have h1 : W ≤ W.comap (K : Module.End ℂ L2R) := iSup₂_le fun z hz x hx =>
      hle z hz (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (K : Module.End ℂ L2R)) z hx)
    exact fun x hx => h1 hx
  set f : Module.End ℂ W := (K : Module.End ℂ L2R).restrict hW with hf
  -- the multiplicities
  have hcount : ∀ z ∈ Z, f.charpoly.roots.count z = Module.finrank ℂ (gen K z) := fun z hz => by
    rw [Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq f z]
    have h1 : f.maxGenEigenspace z = (gen K z).comap W.subtype := Module.End.genEigenspace_restrict (K : Module.End ℂ L2R) W ⊤ z hW
    rw [h1]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (hle z hz))
  -- the inequality on `W`
  have h1 := schur_subspace K W hW
  have h2 : ∑ z ∈ Z, (Module.finrank ℂ (gen K z) : ℝ) * ‖z‖ ^ 2 ≤ (f.charpoly.roots.map fun z => ‖z‖ ^ 2).sum := by
    rw [Finset.sum_multiset_map_count]
    calc ∑ z ∈ Z, (Module.finrank ℂ (gen K z) : ℝ) * ‖z‖ ^ 2 = ∑ z ∈ Z, f.charpoly.roots.count z • ‖z‖ ^ 2 := Finset.sum_congr rfl fun z hz => by
          rw [hcount z hz, nsmul_eq_mul]
      _ = ∑ z ∈ Z ∩ f.charpoly.roots.toFinset, f.charpoly.roots.count z • ‖z‖ ^ 2 := by
          refine (Finset.sum_subset Finset.inter_subset_left fun z hz hz' => ?_).symm
          have h3 : z ∉ f.charpoly.roots := fun h4 => hz' (Finset.mem_inter.2 ⟨hz, Multiset.mem_toFinset.2 h4⟩)
          rw [Multiset.count_eq_zero.2 h3, zero_smul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun z _ _ => by positivity
  have h3 : ∑ z ∈ Z, (Module.finrank ℂ (gen K z) : ℝ≥0∞) * ‖z‖ₑ ^ 2 = ENNReal.ofReal (∑ z ∈ Z, (Module.finrank ℂ (gen K z) : ℝ) * ‖z‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => by positivity]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, enorm_sq_eq_ofReal]
  rw [h3]
  refine (ENNReal.ofReal_le_ofReal (h2.trans h1)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
  simp_rw [← enorm_sq_eq_ofReal]
  refine sum_enorm_sq_le_hs b (e := fun k => (stdOrthonormalBasis ℂ W k : L2R)) ?_ K
  exact (stdOrthonormalBasis ℂ W).orthonormal.comp_linearIsometry W.subtypeₗᵢ

/-- The same for the enumerated eigenvalues of a compact operator. -/
theorem schur_levels {K : L2R →L[ℂ] L2R} {μ : ℕ → ℂ} (M : MatApprox K μ) : ∑' i, ‖μ i‖ₑ ^ 2 ≤ hs b K := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  -- the indices with `μ i ≠ 0`, sorted by the value
  set S' : Finset ℕ := S.filter fun i => μ i ≠ 0 with hS'
  have h1 : ∑ i ∈ S, ‖μ i‖ₑ ^ 2 = ∑ i ∈ S', ‖μ i‖ₑ ^ 2 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' => ?_).symm
    have h2 : μ i = 0 := by
      by_contra h3
      exact hi' (Finset.mem_filter.2 ⟨hi, h3⟩)
    rw [h2]; simp
  set Z : Finset ℂ := S'.image μ with hZ
  have hz0 : ∀ z ∈ Z, z ≠ 0 := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    exact (Finset.mem_filter.1 hi).2
  have hgen := fun z (hz : z ∈ Z) => MatApprox.finrank_gen (hz0 z hz) _ K μ ⟨M⟩ rfl
  rw [h1]
  refine le_trans ?_ (schur_operator b K Z fun z hz => (hgen z hz).1)
  rw [← Finset.sum_fiberwise_of_maps_to (g := μ) (t := Z) fun i hi => Finset.mem_image_of_mem μ hi]
  refine Finset.sum_le_sum fun z hz => ?_
  have h2 : ∑ i ∈ S' with μ i = z, ‖μ i‖ₑ ^ 2 = ((S'.filter fun i => μ i = z).card : ℝ≥0∞) * ‖z‖ₑ ^ 2 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul]
  rw [h2]
  gcongr
  rw [(hgen z hz).2, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun i hi => (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2) (M.finite_index (hz0 z hz))

end Schur

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

open CompactSpec RingLaw

/-! ### The Hilbert-Schmidt norm of `exp (-τ H)` is at most that of the oscillator -/

section Bound

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

/-- **The bound of `∑ |μ|²`**: the trace of `exp (2τ C₀) exp (-2τ H_osc)` for the harmonic oscillator `H_osc = -d²/dx² + w² x²`. -/
noncomputable def lvlBound (w C₀ τ : ℝ) : ℝ := Real.exp (2 * τ * C₀) / (2 * Real.sinh (2 * τ * w))

omit V w C₀ L in
lemma tendsto_arsinh {x : ℝ} (hx : 0 < x) : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * Real.arsinh (x / 2 ^ k)) atTop (𝓝 x) := by
  have h0 : Tendsto (fun k : ℕ => x / (2 : ℝ) ^ k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h1 : Tendsto (fun k : ℕ => x / (1 + x / (2 : ℝ) ^ k)) atTop (𝓝 (x / (1 + 0))) := tendsto_const_nhds.div (tendsto_const_nhds.add h0) (by norm_num)
  rw [add_zero, div_one] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_) fun k => ?_
  · have hε : 0 < x / 2 ^ k := by positivity
    obtain ⟨s, hs0, hs, -, h2⟩ := osc_params (w := 1) one_pos hε le_rfl
    rw [one_mul] at hs h2
    have h3 : Real.arsinh (x / 2 ^ k) = s := by rw [← hs, Real.arsinh_sinh]
    beta_reduce
    rw [h3]
    calc x / (1 + x / 2 ^ k) = 2 ^ k * (x / 2 ^ k / (1 + x / 2 ^ k)) := by field_simp
      _ ≤ 2 ^ k * s := by gcongr
  · have hε : 0 < x / 2 ^ k := by positivity
    have h2 := Real.self_le_sinh_iff.2 (Real.arsinh_nonneg_iff.2 hε.le)
    rw [Real.sinh_arsinh] at h2
    beta_reduce
    calc (2 : ℝ) ^ k * Real.arsinh (x / 2 ^ k) ≤ 2 ^ k * (x / 2 ^ k) := by gcongr
      _ = x := by field_simp

/-- **The bound of the kernel passes to the limit.** `|exp (-τ H) f (x)|² ≤ exp (2τ C₀) k_{2τ}(x, x) ‖f‖²`, where `k_t` is the kernel for the oscillator `-d²/dx² + w² x²`. -/
theorem heatOp_pointwise (h : Pot V w C₀ L) {w' C' : ℝ} (hl : Low V w' C') {τ : ℝ} (hτ : 0 < τ) (f : L2R) : ∀ᵐ x, ‖heatOp h τ f x‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp (τ * C') ^ 2 * meh w' (2 * (2 * (w' * τ))) x x) * ‖f‖ₑ ^ 2 := by
  have hw := hl.1
  -- a subsequence of the products converges almost everywhere
  have h2 : Tendsto (fun k => dya h τ k f) atTop (𝓝 (heatOp h τ f)) := by
    have h3 : Continuous fun K : L2R →L[ℂ] L2R => K f := (ContinuousLinearMap.apply ℂ L2R f).continuous
    exact (h3.tendsto _).comp (tendsto_dya h hτ)
  obtain ⟨ns, hns, h4⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  -- the parameters of the oscillator that belongs to one step
  set s : ℕ → ℝ := fun k => Real.arsinh (w' * τ / 2 ^ k) with hs
  have hs0 : ∀ k, 0 < s k := fun k => Real.arsinh_pos_iff.2 (by positivity)
  have hss : ∀ k, Real.sinh (s k) = w' * (τ / 2 ^ k) := fun k => by rw [hs]; beta_reduce; rw [Real.sinh_arsinh, mul_div_assoc]
  have h5 : ∀ k : ℕ, ∀ᵐ x, ‖dya h τ k f x‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp (τ * C') ^ 2 * meh (w' * Real.cosh (s k)) (2 * (2 * (2 ^ k * s k))) x x) * ‖f‖ₑ ^ 2 := fun k => by
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ k = j + 1 := ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩
    have hjr : ((j + 1 : ℕ) : ℝ) = 2 ^ k := by rw [← hj]; push_cast; rfl
    filter_upwards [enorm_B_pow_le h hl (show 0 < τ / 2 ^ k by positivity) (hs0 k) (hss k) f j] with x hx
    rw [dya, hj]
    refine (pow_le_pow_left' hx 2).trans ?_
    have e1 : ((j + 1 : ℕ) : ℝ) * (τ / 2 ^ k) * C' = τ * C' := by rw [hjr]; field_simp
    have e2 : ((j + 1 : ℕ) : ℝ) * (2 * s k) = 2 * (2 ^ k * s k) := by rw [hjr]; ring
    rw [e1, e2]
    exact sq_avg f (mul_pos hw (Real.cosh_pos _)) (by have := hs0 k; positivity) (Real.exp_pos _) x
  -- the limit of the kernels
  have h6 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * s k) atTop (𝓝 (w' * τ)) := tendsto_arsinh (by positivity)
  have h7 : Tendsto (fun k : ℕ => w' * Real.cosh (s k)) atTop (𝓝 w') := by
    have h8 : Tendsto (fun k : ℕ => w' * τ / 2 ^ k) atTop (𝓝 0) := by
      have h9 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)).const_mul (w' * τ)
      rw [mul_zero] at h9
      refine h9.congr fun k => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    have h9 := ((Real.continuous_cosh.comp Real.continuous_arsinh).tendsto 0).comp h8
    simp only [Function.comp_apply, Real.arsinh_zero, Real.cosh_zero] at h9
    have h10 := h9.const_mul w'
    rwa [mul_one] at h10
  have hsinh : 0 < Real.sinh (2 * (2 * (w' * τ))) := Real.sinh_pos_iff.2 (by positivity)
  have h8 : ∀ x : ℝ, Tendsto (fun k : ℕ => ENNReal.ofReal (Real.exp (τ * C') ^ 2 * meh (w' * Real.cosh (s k)) (2 * (2 * (2 ^ k * s k))) x x) * ‖f‖ₑ ^ 2) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (τ * C') ^ 2 * meh w' (2 * (2 * (w' * τ))) x x) * ‖f‖ₑ ^ 2)) := fun x => by
    have hc : ContinuousAt (fun p : ℝ × ℝ => meh p.1 p.2 x x) (w', 2 * (2 * (w' * τ))) := by
      unfold meh
      have hne : 2 * Real.pi * Real.sinh (2 * (2 * (w' * τ))) ≠ 0 := by positivity
      have hne' : 2 * Real.sinh (2 * (2 * (w' * τ))) ≠ 0 := by positivity
      have c1 : Continuous fun p : ℝ × ℝ => Real.sinh p.2 := Real.continuous_sinh.comp continuous_snd
      have c2 : Continuous fun p : ℝ × ℝ => Real.cosh p.2 := Real.continuous_cosh.comp continuous_snd
      have c3 : ContinuousAt (fun p : ℝ × ℝ => p.1 / (2 * Real.pi * Real.sinh p.2)) (w', 2 * (2 * (w' * τ))) :=
        continuous_fst.continuousAt.div (continuous_const.mul c1).continuousAt hne
      have c4 : ContinuousAt (fun p : ℝ × ℝ => ((x ^ 2 + x ^ 2) * Real.cosh p.2 - 2 * x * x) / (2 * Real.sinh p.2)) (w', 2 * (2 * (w' * τ))) :=
        ((continuous_const.mul c2).sub continuous_const).continuousAt.div (continuous_const.mul c1).continuousAt hne'
      exact (Real.continuous_sqrt.continuousAt.comp c3).mul (Real.continuous_exp.continuousAt.comp (continuous_fst.continuousAt.mul c4).neg)
    have h9 : Tendsto (fun k : ℕ => (w' * Real.cosh (s k), 2 * (2 * ((2 : ℝ) ^ k * s k)))) atTop (𝓝 (w', 2 * (2 * (w' * τ)))) := h7.prodMk_nhds ((h6.const_mul 2).const_mul 2)
    have h10 := (hc.tendsto.comp h9).const_mul (Real.exp (τ * C') ^ 2)
    exact ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp h10) (Or.inr (by simp))
  filter_upwards [h4, ae_all_iff.2 h5] with x hx hx'
  have h9 : Tendsto (fun i => ‖dya h τ (ns i) f x‖ₑ ^ 2) atTop (𝓝 (‖heatOp h τ f x‖ₑ ^ 2)) := ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_eNorm.tendsto _).comp hx)
  exact le_of_tendsto_of_tendsto h9 ((h8 x).comp hns.tendsto_atTop) (Eventually.of_forall fun i => hx' (ns i))

/-- **The Hilbert-Schmidt norm** of `exp (-τ H)` is at most `exp (τ C₀)` times that for the oscillator: `‖exp (-τ H)‖² ≤ exp (2τ C₀)/(2 sinh (2τ w))`. -/
theorem hs_heatOp_le {ι : Type*} (b : HilbertBasis ι ℂ L2R) (h : Pot V w C₀ L) {w' C' : ℝ} (hl : Low V w' C') {τ : ℝ} (hτ : 0 < τ) : hs b (heatOp h τ) ≤ ENNReal.ofReal (lvlBound w' C' τ) := by
  have hw := hl.1
  have hm0 : ∀ x : ℝ, 0 ≤ Real.exp (τ * C') ^ 2 * meh w' (2 * (2 * (w' * τ))) x x := fun x => by unfold meh; positivity
  have h1 : ∀ f : L2R, ∀ᵐ x, ‖heatOp h τ f x‖ ≤ Real.sqrt (Real.exp (τ * C') ^ 2 * meh w' (2 * (2 * (w' * τ))) x x) * ‖f‖ := fun f => by
    filter_upwards [heatOp_pointwise h hl hτ f] with x hx
    rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (hm0 x), ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hm0 x) (sq_nonneg _))] at hx
    rw [← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul (hm0 x)]
    exact Real.le_sqrt_of_sq_le hx
  refine (hs_le_of_pointwise b h1).trans (le_of_eq ?_)
  have h2 : ∀ x : ℝ, ENNReal.ofReal (Real.sqrt (Real.exp (τ * C') ^ 2 * meh w' (2 * (2 * (w' * τ))) x x)) ^ 2 = ENNReal.ofReal (Real.exp (τ * C') ^ 2) * ENNReal.ofReal (meh w' (2 * (2 * (w' * τ))) x x) := fun x => by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hm0 x), ENNReal.ofReal_mul (by positivity)]
  simp_rw [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_meh_diag hw (by positivity), ← ENNReal.ofReal_mul (by positivity), lvlBound]
  congr 1
  rw [← Real.exp_nat_mul]
  have e1 : ((2 : ℕ) : ℝ) * (τ * C') = 2 * τ * C' := by push_cast; ring
  have e2 : 2 * (2 * (w' * τ)) / 2 = 2 * τ * w' := by ring
  rw [e1, e2]; ring

/-- **The sum of the Boltzmann factors**: `∑ |μ i|² ≤ exp (2τ C₀)/(2 sinh (2τ w))` for the eigenvalues `μ i` of `exp (-τ H)`, repeated according to their algebraic multiplicity. -/
theorem levels_le (h : Pot V w C₀ L) {w' C' : ℝ} (hl : Low V w' C') {τ : ℝ} (hτ : 0 < τ) {μ : ℕ → ℂ} (M : MatApprox (heatOp h τ) μ) : Summable (fun i => ‖μ i‖ ^ 2) ∧ ∑' i, ‖μ i‖ ^ 2 ≤ lvlBound w' C' τ := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ L2R
  have hw := hl.1
  have hpos : 0 ≤ lvlBound w' C' τ := by
    have : 0 < Real.sinh (2 * τ * w') := Real.sinh_pos_iff.2 (by positivity)
    unfold lvlBound; positivity
  have h1 := (schur_levels b M).trans (hs_heatOp_le b h hl hτ)
  simp_rw [enorm_sq_eq_ofReal] at h1
  have h2 : Summable fun i => ‖μ i‖ ^ 2 := by
    have h3 := ENNReal.summable_toReal (h1.trans_lt ENNReal.ofReal_lt_top).ne
    exact h3.congr fun i => ENNReal.toReal_ofReal (sq_nonneg _)
  refine ⟨h2, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hpos).1 h1

end Bound

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

open CompactSpec RingLaw

/-! ### The kernel of `exp (-τ H)` is bounded by that of the oscillator -/

section Majorant

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

/-- The kernel of the oscillator is at most a Gaussian function, uniformly for parameters near `(w, t₀)`. -/
lemma meh_gauss {w t₀ : ℝ} (hw : 0 < w) (ht₀ : 0 < t₀) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (w, t₀), ∀ x y : ℝ, meh p.1 p.2 x y ≤ C * Real.exp (-(c * y ^ 2)) := by
  have hsinh : 0 < Real.sinh t₀ := Real.sinh_pos_iff.2 ht₀
  have hcosh : 1 < Real.cosh t₀ := Real.one_lt_cosh.2 ht₀.ne'
  have c1 : Continuous fun p : ℝ × ℝ => Real.sinh p.2 := Real.continuous_sinh.comp continuous_snd
  have c2 : Continuous fun p : ℝ × ℝ => Real.cosh p.2 := Real.continuous_cosh.comp continuous_snd
  have n1 : 2 * Real.pi * Real.sinh t₀ ≠ 0 := by positivity
  have n2 : 2 * Real.sinh t₀ ≠ 0 := by positivity
  have c3 : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt (p.1 / (2 * Real.pi * Real.sinh p.2))) (w, t₀) :=
    Real.continuous_sqrt.continuousAt.comp (continuous_fst.continuousAt.div (continuous_const.mul c1).continuousAt n1)
  have c4 : ContinuousAt (fun p : ℝ × ℝ => p.1 * ((Real.cosh p.2 - 1) / (2 * Real.sinh p.2))) (w, t₀) :=
    continuous_fst.continuousAt.mul ((c2.sub continuous_const).continuousAt.div (continuous_const.mul c1).continuousAt n2)
  set C₁ : ℝ := Real.sqrt (w / (2 * Real.pi * Real.sinh t₀)) with hC₁
  set c₁ : ℝ := w * ((Real.cosh t₀ - 1) / (2 * Real.sinh t₀)) with hc₁
  have hc₁0 : 0 < c₁ := mul_pos hw (div_pos (by linarith) (by positivity))
  refine ⟨C₁ + 1, c₁ / 2, by positivity, by positivity, ?_⟩
  filter_upwards [c3.eventually (gt_mem_nhds (show C₁ < C₁ + 1 by linarith)), c4.eventually (lt_mem_nhds (show c₁ / 2 < c₁ by linarith)), c1.continuousAt.eventually (lt_mem_nhds hsinh),
    continuous_fst.continuousAt.eventually (lt_mem_nhds hw)] with p h1 h2 h3 h4 x y
  have h5 : 0 < p.1 := h4
  have h6 : 0 < Real.sinh p.2 := h3
  unfold meh
  refine mul_le_mul h1.le (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  have h7 : p.1 * ((Real.cosh p.2 - 1) / (2 * Real.sinh p.2)) * (x ^ 2 + y ^ 2) ≤ p.1 * (((x ^ 2 + y ^ 2) * Real.cosh p.2 - 2 * x * y) / (2 * Real.sinh p.2)) := by
    rw [mul_assoc, div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) h5.le
    nlinarith [sq_nonneg (x - y)]
  have h8 : c₁ / 2 * y ^ 2 ≤ p.1 * ((Real.cosh p.2 - 1) / (2 * Real.sinh p.2)) * (x ^ 2 + y ^ 2) := by
    refine mul_le_mul h2.le (by nlinarith [sq_nonneg x]) (sq_nonneg y) ((by positivity : (0 : ℝ) ≤ c₁ / 2).trans h2.le)
  linarith

/-- **The kernel of `exp (-τ H)` is bounded by `exp (τ C₀)` times the kernel for the oscillator** `-d²/dx² + w² x²`, in the form in which kernels act: `|exp (-τ H) f (x)| ≤ ∫ exp (τ C₀) k_τ(x, y) |f(y)| dy`. In every step of the time-sliced
Feynman-Kac formula the modulus of the kernel is at most that of the oscillator (`enorm_B_pow_le`), and the bound passes to the limit. -/
theorem heatOp_majorant (h : Pot V w C₀ L) {w' C' : ℝ} (hl : Low V w' C') {τ : ℝ} (hτ : 0 < τ) (f : L2R) : ∀ᵐ x, ‖heatOp h τ f x‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (τ * C') * meh w' (2 * (w' * τ)) x y) * ‖f y‖ₑ := by
  have hw := hl.1
  have h2 : Tendsto (fun k => dya h τ k f) atTop (𝓝 (heatOp h τ f)) := by
    have h3 : Continuous fun K : L2R →L[ℂ] L2R => K f := (ContinuousLinearMap.apply ℂ L2R f).continuous
    exact (h3.tendsto _).comp (tendsto_dya h hτ)
  obtain ⟨ns, hns, h4⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  set s : ℕ → ℝ := fun k => Real.arsinh (w' * τ / 2 ^ k) with hs
  have hs0 : ∀ k, 0 < s k := fun k => Real.arsinh_pos_iff.2 (by positivity)
  have hss : ∀ k, Real.sinh (s k) = w' * (τ / 2 ^ k) := fun k => by rw [hs]; beta_reduce; rw [Real.sinh_arsinh, mul_div_assoc]
  have h5 : ∀ k : ℕ, ∀ᵐ x, ‖dya h τ k f x‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (τ * C') * meh (w' * Real.cosh (s k)) (2 * (2 ^ k * s k)) x y) * ‖f y‖ₑ := fun k => by
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ k = j + 1 := ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩
    have hjr : ((j + 1 : ℕ) : ℝ) = 2 ^ k := by rw [← hj]; push_cast; rfl
    filter_upwards [enorm_B_pow_le h hl (show 0 < τ / 2 ^ k by positivity) (hs0 k) (hss k) f j] with x hx
    rw [dya, hj]
    have e1 : ((j + 1 : ℕ) : ℝ) * (τ / 2 ^ k) * C' = τ * C' := by rw [hjr]; field_simp
    have e2 : ((j + 1 : ℕ) : ℝ) * (2 * s k) = 2 * (2 ^ k * s k) := by rw [hjr]; ring
    rwa [e1, e2] at hx
  have h6 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * s k) atTop (𝓝 (w' * τ)) := tendsto_arsinh (by positivity)
  have h7 : Tendsto (fun k : ℕ => w' * Real.cosh (s k)) atTop (𝓝 w') := by
    have h8 : Tendsto (fun k : ℕ => w' * τ / 2 ^ k) atTop (𝓝 0) := by
      have h9 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)).const_mul (w' * τ)
      rw [mul_zero] at h9
      refine h9.congr fun k => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    have h9 := ((Real.continuous_cosh.comp Real.continuous_arsinh).tendsto 0).comp h8
    simp only [Function.comp_apply, Real.arsinh_zero, Real.cosh_zero] at h9
    have h10 := h9.const_mul w'
    rwa [mul_one] at h10
  have hpar : Tendsto (fun k : ℕ => (w' * Real.cosh (s k), 2 * ((2 : ℝ) ^ k * s k))) atTop (𝓝 (w', 2 * (w' * τ))) := h7.prodMk_nhds (h6.const_mul 2)
  have hsinh : 0 < Real.sinh (2 * (w' * τ)) := Real.sinh_pos_iff.2 (by positivity)
  have hmc : ∀ x y : ℝ, ContinuousAt (fun p : ℝ × ℝ => meh p.1 p.2 x y) (w', 2 * (w' * τ)) := fun x y => by
    unfold meh
    have c1 : Continuous fun p : ℝ × ℝ => Real.sinh p.2 := Real.continuous_sinh.comp continuous_snd
    have c2 : Continuous fun p : ℝ × ℝ => Real.cosh p.2 := Real.continuous_cosh.comp continuous_snd
    have n1 : 2 * Real.pi * Real.sinh (2 * (w' * τ)) ≠ 0 := by positivity
    have n2 : 2 * Real.sinh (2 * (w' * τ)) ≠ 0 := by positivity
    have c3 : ContinuousAt (fun p : ℝ × ℝ => p.1 / (2 * Real.pi * Real.sinh p.2)) (w', 2 * (w' * τ)) :=
      continuous_fst.continuousAt.div (continuous_const.mul c1).continuousAt n1
    have c4 : ContinuousAt (fun p : ℝ × ℝ => ((x ^ 2 + y ^ 2) * Real.cosh p.2 - 2 * x * y) / (2 * Real.sinh p.2)) (w', 2 * (w' * τ)) :=
      ((continuous_const.mul c2).sub continuous_const).continuousAt.div (continuous_const.mul c1).continuousAt n2
    exact (Real.continuous_sqrt.continuousAt.comp c3).mul (Real.continuous_exp.continuousAt.comp (continuous_fst.continuousAt.mul c4).neg)
  obtain ⟨C, c, hC, hc, hgauss⟩ := meh_gauss hw (show 0 < 2 * (w' * τ) by positivity)
  -- dominated convergence
  have hfin : ∫⁻ y, ENNReal.ofReal (Real.exp (τ * C') * (C * Real.exp (-(c * y ^ 2)))) * ‖f y‖ₑ ≠ ∞ := by
    have hgm : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (τ * C') * (C * Real.exp (-(c * y ^ 2)))) := by fun_prop
    have e1 := lintegral_mul_sq_le (μ := volume) hgm.aemeasurable (measurable_enorm_L2 f).aemeasurable
    have e2 : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (τ * C') * (C * Real.exp (-(c * y ^ 2)))) ^ 2 ≠ ∞ := by
      have e3 : ∀ y : ℝ, ENNReal.ofReal (Real.exp (τ * C') * (C * Real.exp (-(c * y ^ 2)))) ^ 2 = ENNReal.ofReal ((Real.exp (τ * C') * C) ^ 2 * Real.exp (-(2 * c) * y ^ 2)) := fun y => by
        rw [← ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [← mul_assoc, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      simp_rw [e3]
      exact ((integrable_exp_neg_mul_sq (show 0 < 2 * c by positivity)).const_mul _).lintegral_lt_top.ne
    have e4 : ∫⁻ y, ‖f y‖ₑ ^ 2 ≠ ∞ := by rw [← enorm_sq f]; simp
    intro h9
    rw [h9] at e1
    have e5 := e1.trans_lt (ENNReal.mul_lt_top e2.lt_top e4.lt_top)
    simp at e5
  have h8 : ∀ x : ℝ, Tendsto (fun k : ℕ => ∫⁻ y, ENNReal.ofReal (Real.exp (τ * C') * meh (w' * Real.cosh (s k)) (2 * (2 ^ k * s k)) x y) * ‖f y‖ₑ) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (Real.exp (τ * C') * meh w' (2 * (w' * τ)) x y) * ‖f y‖ₑ)) := fun x => by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun y => ENNReal.ofReal (Real.exp (τ * C') * (C * Real.exp (-(c * y ^ 2)))) * ‖f y‖ₑ) (Eventually.of_forall fun k => ?_) ?_ hfin (Eventually.of_forall fun y => ?_)
    · have h9 : Continuous fun y => meh (w' * Real.cosh (s k)) (2 * (2 ^ k * s k)) x y := by unfold meh; fun_prop
      have h10 : Measurable fun y => ENNReal.ofReal (Real.exp (τ * C') * meh (w' * Real.cosh (s k)) (2 * (2 ^ k * s k)) x y) := (continuous_const.mul h9).measurable.ennreal_ofReal
      exact h10.mul (measurable_enorm_L2 f)
    · filter_upwards [hpar.eventually hgauss] with k hk
      refine Eventually.of_forall fun y => ?_
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hk x y) (Real.exp_pos _).le)) _
    · have h9 := ((hmc x y).tendsto.comp hpar).const_mul (Real.exp (τ * C'))
      exact ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp h9) (Or.inr (by simp))
  filter_upwards [h4, ae_all_iff.2 h5] with x hx hx'
  exact le_of_tendsto_of_tendsto ((continuous_eNorm.tendsto _).comp hx) ((h8 x).comp hns.tendsto_atTop) (Eventually.of_forall fun i => hx' (ns i))

end Majorant

end KernelOp

end
