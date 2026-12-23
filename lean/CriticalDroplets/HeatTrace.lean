import CriticalDroplets.HilbertSchmidt
import CriticalDroplets.CompactSpectrum

/-!
# The partition function is the trace of `exp (-T H)`

Step 1 of the proof of Theorem 2: `Z_T = tr exp (-T H)` is the limit `n → ∞` of the integrals (3.10) over closed paths.

* `Op_sk_Jg`: a step function on a grid in both variables gives a matrix. `tendsto_trace_gridB`: the traces of its powers converge to the integrals over closed paths. `trace_matrix`, `hs_matrix`: traces and Hilbert-Schmidt norms of such operators.
* `tendsto_trace_four`: **if operators converge in the norm and their Hilbert-Schmidt norms are bounded, the traces of products of four of them converge.**
* `trace_limit`: **the integrals over closed paths with `n` steps of the length `T/n` tend to the trace of `exp (-T H)` for `n → ∞`.** The Hilbert-Schmidt norms of the powers of one step are bounded by those of the oscillator (`grid_fro`).
* `pot_Vk`: the potential `i (u³ + λ u)` on the line `u = x - iκ`, for every `κ > 0` and every complex `λ`. `ringI_eq`: the integrals over closed paths are exactly those of Eq. (3.10). `norm_ringZ_le`: they are bounded by the integral for the
  oscillator, uniformly in the number of steps.
* `exists_Z`, `FalseVacuum.partZ`: **the partition function**, the limit of the integrals (3.10), which does not depend on `κ`. `trace_basis`: it is the trace of `exp (-T H)` in every orthonormal basis.
* `exists_levels`: `exp (-τ H)` is a limit of matrices, and its eigenvalues `μ i` have the power sums `∑ (μ i)^q = Z_(qτ)(λ)`, `q ≥ 3`.
-/

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Matrix TraceSeq
open scoped ENNReal ComplexConjugate

namespace KernelOp

/-! ### One step on a grid: matrices that approximate the operator -/

section Grid

variable {V : ℝ → ℂ} {w C₀ L ε : ℝ}

/-- The number of the cell of `x`. -/
noncomputable def cell (N : ℕ) (x : ℝ) : ℤ := ⌊((N : ℝ) + 1) * x⌋

/-- The corner of a cell. -/
noncomputable def cor (N : ℕ) (a : ℤ) : ℝ := 1 / ((N : ℝ) + 1) * (a : ℝ)

/-- The numbers of the grid. -/
abbrev inG (N : ℕ) (a : ℤ) : Prop := a ∈ Finset.Icc (-(((N + 1) ^ 2 : ℕ) : ℤ)) (((N + 1) ^ 2 : ℕ) : ℤ)

lemma cell_cor (N : ℕ) (a : ℤ) : cell N (cor N a) = a := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [cell, cor, ← mul_assoc, mul_one_div_cancel hN.ne', one_mul, Int.floor_intCast]

lemma mem_cell (N : ℕ) (a : ℤ) (x : ℝ) : x ∈ Ico (cor N a) (cor N (a + 1)) ↔ cell N x = a := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [cell, Int.floor_eq_iff, mem_Ico, cor, cor, one_div, inv_mul_le_iff₀ hN, lt_inv_mul_iff₀ hN]
  push_cast; rfl

lemma volume_cell (N : ℕ) (a : ℤ) : volume (Ico (cor N a) (cor N (a + 1))) = ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
  rw [Real.volume_Ico]; congr 1; rw [cor, cor]; push_cast; ring

lemma volume_real_cell (N : ℕ) (a : ℤ) : volume.real (Ico (cor N a) (cor N (a + 1))) = 1 / ((N : ℝ) + 1) := by
  rw [Measure.real, volume_cell, ENNReal.toReal_ofReal (by positivity)]

lemma cell_ne_top (N : ℕ) (a : ℤ) : volume (Ico (cor N a) (cor N (a + 1))) ≠ ∞ := by rw [volume_cell]; exact ENNReal.ofReal_ne_top

/-- The kernel of one step, constant on the cells of the grid. -/
noncomputable def sk (V : ℝ → ℂ) (ε : ℝ) (N : ℕ) (x y : ℝ) : ℂ :=
  if inG N (cell N x) ∧ inG N (cell N y) then bk V ε (cor N (cell N x)) (cor N (cell N y)) else 0

/-- The kernel as a function on `ℝ²`. -/
noncomputable def F2 (V : ℝ → ℂ) (ε : ℝ) (v : Fin 2 → ℝ) : ℂ := bk V ε (v 0) (v 1)

lemma continuous_F2 (hV : Continuous V) (ε : ℝ) : Continuous (F2 V ε) := by
  have h0 : Continuous fun v : Fin 2 → ℝ => V (v 0) := hV.comp (continuous_apply 0)
  have h1 : Continuous fun v : Fin 2 → ℝ => V (v 1) := hV.comp (continuous_apply 1)
  unfold F2 bk heat; fun_prop

lemma sk_eq (V : ℝ → ℂ) (ε : ℝ) (N : ℕ) (x y : ℝ) : sk V ε N x y = stepF (F2 V ε) N ![x, y] := by
  have h1 : InGrid N ![x, y] ↔ inG N (cell N x) ∧ inG N (cell N y) := by rw [InGrid, Fin.forall_fin_two]; rfl
  rw [sk, stepF]
  by_cases h : inG N (cell N x) ∧ inG N (cell N y)
  · rw [ite_eq_left h, ite_eq_left (h1.2 h)]; rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h (h1.1 h')]

/-- The constant in the bound of the step kernels. -/
noncomputable def Kc (w C₀ ε : ℝ) : ℝ := Real.sqrt (1 / (4 * Real.pi * ε)) * Real.exp (ε * C₀) * Real.exp (ε * w ^ 2)

lemma Kc_nonneg (w C₀ ε : ℝ) : 0 ≤ Kc w C₀ ε := by unfold Kc; positivity

lemma norm_sk_le (h : Pot V w C₀ L) (hε : 0 < ε) (N : ℕ) (x y : ℝ) : ‖sk V ε N x y‖ ≤ Kc w C₀ ε * Real.exp (-(ε * w ^ 2 / 4 * (x ^ 2 + y ^ 2))) := by
  have hw := h.hw
  have h1 := norm_stepF_le (F := F2 V ε) (K := Real.sqrt (1 / (4 * Real.pi * ε)) * Real.exp (ε * C₀)) (c := ε * w ^ 2 / 2) (by positivity)
    (fun v => by rw [Fin.sum_univ_two]; exact norm_bk_gauss h hε _ _) N ![x, y]
  rw [Fin.sum_univ_two, ← sk_eq, Fintype.card_fin] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Kc]
  congr 2
  · congr 1; push_cast; ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

lemma measurable_sk (hV : Continuous V) (ε : ℝ) (N : ℕ) : Measurable (Function.uncurry (sk V ε N)) := by
  have h1 : Measurable fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ) := Measurable.of_eval fun i => by
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  have h2 : Function.uncurry (sk V ε N) = stepF (F2 V ε) N ∘ fun p : ℝ × ℝ => ![p.1, p.2] := funext fun p => sk_eq V ε N p.1 p.2
  rw [h2]
  exact (measurable_stepF (continuous_F2 hV ε) N).comp h1

lemma lintegral_gauss_le {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (x : ℝ) : ∫⁻ y, ENNReal.ofReal (K * Real.exp (-(c * (x ^ 2 + y ^ 2)))) ≤ ENNReal.ofReal (K * Real.sqrt (Real.pi / c)) := by
  have h1 : ENNReal.ofReal (K * Real.sqrt (Real.pi / c)) = ∫⁻ y : ℝ, ENNReal.ofReal (K * Real.exp (-c * y ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hc).const_mul K) (Eventually.of_forall fun y => by positivity), integral_const_mul, integral_gaussian]
  rw [h1]
  refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)
  nlinarith [mul_nonneg hc.le (sq_nonneg x)]

lemma adm_sk (h : Pot V w C₀ L) (hε : 0 < ε) (N : ℕ) : Adm (sk V ε N) := by
  have hw := h.hw
  have hc : 0 < ε * w ^ 2 / 4 := by positivity
  refine ⟨measurable_sk h.cont ε N, ENNReal.ofReal (Kc w C₀ ε * Real.sqrt (Real.pi / (ε * w ^ 2 / 4))), ENNReal.ofReal_ne_top, fun x => ?_, fun y => ?_⟩
  · refine le_trans (lintegral_mono fun y => ?_) (lintegral_gauss_le (Kc_nonneg _ _ _) hc x)
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_sk_le h hε N x y)
  · refine le_trans (lintegral_mono fun x => ?_) (lintegral_gauss_le (Kc_nonneg _ _ _) hc y)
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_sk_le h hε N x y).trans (le_of_eq ?_))
    rw [add_comm (x ^ 2)]

/-- **The operators on the grid converge in the norm.** -/
theorem tendsto_Op_sk (h : Pot V w C₀ L) (hε : 0 < ε) : Tendsto (fun N => Op (adm_sk h hε N)) atTop (𝓝 (B h ε)) := by
  have hw := h.hw
  have hc : 0 < ε * w ^ 2 / 2 := by positivity
  have hK := Kc_nonneg w C₀ ε
  have hbk : ∀ x y, ‖bk V ε x y‖ ≤ Kc w C₀ ε * Real.exp (-(ε * w ^ 2 / 4 * (x ^ 2 + y ^ 2))) := fun x y => by
    refine (norm_bk_gauss h hε x y).trans ?_
    rw [Kc, mul_assoc _ (Real.exp (ε * w ^ 2)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : 0 ≤ ε * w ^ 2 * (x ^ 2 + y ^ 2) := by positivity
    have : 0 < ε * w ^ 2 := by positivity
    linarith
  have hlim : Tendsto (fun N => ∫⁻ p : ℝ × ℝ, ‖sk V ε N p.1 p.2 - bk V ε p.1 p.2‖ₑ ^ 2 ∂(volume.prod volume)) atTop (𝓝 (∫⁻ _ : ℝ × ℝ, 0 ∂(volume.prod volume))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun p => ENNReal.ofReal ((2 * Kc w C₀ ε) ^ 2 * (Real.exp (-(ε * w ^ 2 / 2) * p.1 ^ 2) * Real.exp (-(ε * w ^ 2 / 2) * p.2 ^ 2)))) (fun N => ?_) (fun N => ?_) ?_ ?_
    · exact (((measurable_sk h.cont ε N).sub (measurable_bk h.cont ε)).eNorm).pow_const 2
    · refine Eventually.of_forall fun p => ?_
      beta_reduce
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖sk V ε N p.1 p.2 - bk V ε p.1 p.2‖ ≤ 2 * Kc w C₀ ε * Real.exp (-(ε * w ^ 2 / 4 * (p.1 ^ 2 + p.2 ^ 2))) := by
        refine (norm_sub_le _ _).trans ?_
        have := norm_sk_le h hε N p.1 p.2
        have := hbk p.1 p.2
        linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_add, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
    · have h2 : Integrable (fun p : ℝ × ℝ => (2 * Kc w C₀ ε) ^ 2 * (Real.exp (-(ε * w ^ 2 / 2) * p.1 ^ 2) * Real.exp (-(ε * w ^ 2 / 2) * p.2 ^ 2))) (volume.prod volume) :=
        ((integrable_exp_neg_mul_sq hc).mul_prod (integrable_exp_neg_mul_sq hc)).const_mul _
      exact h2.lintegral_lt_top.ne
    · refine Eventually.of_forall fun p => ?_
      have h1 : Tendsto (fun N => sk V ε N p.1 p.2) atTop (𝓝 (bk V ε p.1 p.2)) := by
        have h2 := tendsto_stepF (continuous_F2 h.cont ε) ![p.1, p.2]
        exact h2.congr fun N => (sk_eq V ε N p.1 p.2).symm
      have h2 := (h1.sub_const (bk V ε p.1 p.2)).norm
      rw [sub_self, norm_zero] at h2
      have h3 := ENNReal.Tendsto.pow (n := 2) (ENNReal.tendsto_ofReal h2)
      rw [ENNReal.ofReal_zero, zero_pow two_ne_zero] at h3
      exact h3.congr fun N => by rw [ofReal_norm]
  rw [lintegral_zero] at hlim
  rw [B_eq h hε, Metric.tendsto_atTop]
  intro δ hδ
  have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) ^ 2 := ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by positivity)) 2
  obtain ⟨N₀, hN₀⟩ := (hlim.eventually (gt_mem_nhds h1)).exists_forall_of_atTop
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  have h2 := norm_Op_sub_le (adm_sk h hε N) (adm_bk h hε) (A := ENNReal.ofReal (δ / 2)) ENNReal.ofReal_ne_top (by
    have h3 := (hN₀ N hN).le
    have h4 : Measurable fun p : ℝ × ℝ => ‖sk V ε N p.1 p.2 - bk V ε p.1 p.2‖ₑ ^ 2 := ((measurable_sk h.cont ε N).sub (measurable_bk h.cont ε)).eNorm.pow_const 2
    rwa [lintegral_prod _ h4.aemeasurable] at h3)
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  linarith

/-! #### The step functions as a space of finite dimension -/

/-- The normalized indicator function of a cell. -/
noncomputable def ce (N : ℕ) (a : ℤ) : L2R := ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) •
  indicatorConstLp 2 (measurableSet_Ico (a := cor N a) (b := cor N (a + 1))) (cell_ne_top N a) (1 : ℂ)

lemma ce_ae (N : ℕ) (a : ℤ) : ∀ᵐ x, ce N a x = if cell N x = a then ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) else 0 := by
  filter_upwards [Lp.coeFn_smul ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) (indicatorConstLp 2 (measurableSet_Ico (a := cor N a) (b := cor N (a + 1))) (cell_ne_top N a) (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ico (a := cor N a) (b := cor N (a + 1))) (hμs := cell_ne_top N a) (c := (1 : ℂ))] with x h1 h2
  rw [ce, h1, Pi.smul_apply, h2, smul_eq_mul, indicator_apply]
  by_cases h3 : cell N x = a
  · rw [ite_eq_left ((mem_cell N a x).2 h3), ite_eq_left h3, mul_one]
  · rw [ite_eq_right fun h4 => h3 ((mem_cell N a x).1 h4), ite_eq_right h3, mul_zero]

lemma orthonormal_ce (N : ℕ) : Orthonormal ℂ fun i : Grid ((N + 1) ^ 2) => ce N i := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [orthonormal_iff_ite]
  intro i j
  rw [ce, ce, inner_smul_left, inner_smul_right, L2.inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ico measurableSet_Ico (cell_ne_top N i) (cell_ne_top N j), Complex.conj_ofReal]
  by_cases hij : i = j
  · subst hij
    rw [inter_self, volume_real_cell, ite_eq_left rfl]
    have h1 : Real.sqrt ((N : ℝ) + 1) * (Real.sqrt ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1))) = 1 := by
      rw [← mul_assoc, Real.mul_self_sqrt hN.le]; field_simp
    change ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) * (((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) * ((1 / ((N : ℝ) + 1) : ℝ) : ℂ)) = 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h1, Complex.ofReal_one]
  · have h1 : Ico (cor N i) (cor N ((i : ℤ) + 1)) ∩ Ico (cor N j) (cor N ((j : ℤ) + 1)) = ∅ := by
      ext x
      rw [mem_inter_iff, mem_cell, mem_cell]
      refine ⟨fun h2 => hij (Subtype.ext (h2.1.symm.trans h2.2)), fun h2 => absurd h2 (notMem_empty x)⟩
    rw [h1, ite_eq_right hij]; simp

/-- **The isometry** of the vectors on the grid onto the step functions. -/
noncomputable def Jg (N : ℕ) : EuclideanSpace ℂ (Grid ((N + 1) ^ 2)) →ₗᵢ[ℂ] L2R := LinearMap.isometryOfInner
  { toFun := fun x => ∑ i, WithLp.ofLp x i • ce N i
    map_add' := fun x y => by simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c x => by simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  fun x y => by
    change inner ℂ (∑ i, WithLp.ofLp x i • ce N i) (∑ i, WithLp.ofLp y i • ce N i) = _
    rw [(orthonormal_ce N).inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, mul_comm]

/-- The value of a vector on the grid, zero outside. -/
noncomputable def ext0 {N : ℕ} (x : EuclideanSpace ℂ (Grid ((N + 1) ^ 2))) (a : ℤ) : ℂ := if h : inG N a then WithLp.ofLp x ⟨a, h⟩ else 0

lemma Jg_ae (N : ℕ) (x : EuclideanSpace ℂ (Grid ((N + 1) ^ 2))) : ∀ᵐ u, Jg N x u = ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) * ext0 x (cell N u) := by
  have h1 : ∀ᵐ u, ∀ i : Grid ((N + 1) ^ 2), (WithLp.ofLp x i • ce N i) u = WithLp.ofLp x i * if cell N u = i then ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) else 0 := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_smul (WithLp.ofLp x i) (ce N i), ce_ae N i] with u h2 h3
    rw [h2, Pi.smul_apply, h3, smul_eq_mul]
  filter_upwards [h1, Lp.coeFn_finsetSum Finset.univ fun i : Grid ((N + 1) ^ 2) => WithLp.ofLp x i • ce N i] with u h2 h3
  change (∑ i, WithLp.ofLp x i • ce N i : L2R) u = _
  rw [h3, Finset.sum_apply]
  simp only [h2]
  by_cases h4 : inG N (cell N u)
  · rw [Finset.sum_eq_single ⟨cell N u, h4⟩]
    · rw [ite_eq_left rfl, ext0, dite_eq_left h4, mul_comm]
    · intro i _ hi
      rw [ite_eq_right fun h5 => hi (Subtype.ext h5.symm), mul_zero]
    · intro h5; exact absurd (Finset.mem_univ _) h5
  · rw [ext0, dite_eq_right h4, mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right fun h5 => h4 (by rw [h5]; exact i.2), mul_zero]

/-- The operator on the grid maps to step functions. -/
lemma Op_sk_eq (h : Pot V w C₀ L) (hε : 0 < ε) (N : ℕ) (f : L2R) : Op (adm_sk h hε N) f =
    Jg N (WithLp.toLp 2 fun i : Grid ((N + 1) ^ 2) => ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ)⁻¹ * ∫ y, sk V ε N (cor N i) y * f y) := by
  have hq : ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    exact_mod_cast this.ne'
  refine Lp.ext ?_
  filter_upwards [Op_ae (adm_sk h hε N) f, Jg_ae N (WithLp.toLp 2 fun i : Grid ((N + 1) ^ 2) => ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ)⁻¹ * ∫ y, sk V ε N (cor N i) y * f y)] with u h1 h2
  rw [h1, h2, ext0]
  by_cases h3 : inG N (cell N u)
  · rw [dite_eq_left h3, mul_inv_cancel_left₀ hq]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [sk, sk, cell_cor]
  · rw [dite_eq_right h3, mul_zero]
    have h4 : ∀ y, sk V ε N u y * f y = 0 := fun y => by rw [sk, ite_eq_right fun h5 => h3 h5.1, zero_mul]
    simp only [h4, integral_zero]

/-- The matrix of one step on the grid. -/
noncomputable def gridB (V : ℝ → ℂ) (ε : ℝ) (N : ℕ) : Matrix (Grid ((N + 1) ^ 2)) (Grid ((N + 1) ^ 2)) ℂ :=
  Matrix.of fun i j => ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * bk V ε (cor N i) (cor N j)

/-- **The operator on the grid is the matrix.** -/
theorem Op_sk_Jg (h : Pot V w C₀ L) (hε : 0 < ε) (N : ℕ) (x : EuclideanSpace ℂ (Grid ((N + 1) ^ 2))) :
    Op (adm_sk h hε N) (Jg N x) = Jg N (CompactSpec.op (gridB V ε N) x) := by
  have hq : ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    exact_mod_cast this.ne'
  rw [Op_sk_eq h hε N]
  congr 1
  ext i
  change ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ)⁻¹ * ∫ y, sk V ε N (cor N i) y * Jg N x y = (gridB V ε N *ᵥ WithLp.ofLp x) i
  have h1 : ∫ y, sk V ε N (cor N i) y * Jg N x y = ∫ y, ∑ j : Grid ((N + 1) ^ 2), (Ico (cor N j) (cor N ((j : ℤ) + 1))).indicator (fun _ => ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) * (bk V ε (cor N i) (cor N j) * WithLp.ofLp x j)) y := by
    refine integral_congr_ae ?_
    filter_upwards [Jg_ae N x] with y hy
    rw [hy, sk, cell_cor, ext0]
    by_cases h2 : inG N (cell N y)
    · rw [ite_eq_left ⟨i.2, h2⟩, dite_eq_left h2, Finset.sum_eq_single ⟨cell N y, h2⟩]
      · rw [indicator_of_mem ((mem_cell N _ y).2 rfl)]; ring
      · intro j _ hj
        exact indicator_of_notMem (fun h3 => hj (Subtype.ext ((mem_cell N _ y).1 h3).symm)) _
      · intro h3; exact absurd (Finset.mem_univ _) h3
    · rw [dite_eq_right h2, mul_zero, mul_zero]
      refine (Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun h3 => h2 ?_) _).symm
      rw [(mem_cell N _ y).1 h3]; exact j.2
  rw [h1, integral_finsetSum _ fun j _ => (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by rw [volume_cell]; exact ENNReal.ofReal_ne_top)), Finset.mul_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ measurableSet_Ico, volume_real_cell, Complex.real_smul]
  change _ = ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * bk V ε (cor N i) (cor N j) * WithLp.ofLp x j
  rw [mul_left_comm, inv_mul_cancel_left₀ hq]; ring

end Grid

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Matrix TraceSeq
open scoped ENNReal ComplexConjugate

namespace TraceSeq

/-! ### The levels as limits of ordered lists of eigenvalues -/

/-- **The levels as limits.** Finite lists `M j` of numbers with `∑ |z|² ≤ a` whose power sums converge for `q ≥ 3`: ordered by decreasing modulus they converge along a subsequence, term by term, to numbers `μ i`, and the limits of the
power sums are the power sums of the `μ i`. -/
theorem levels_lists {a : ℝ} (M : ℕ → Multiset ℂ) (hM1 : ∀ j, ((M j).map fun z => ‖z‖ ^ 2).sum ≤ a) {p : ℕ → ℂ}
    (hM2 : ∀ q, 3 ≤ q → Tendsto (fun j => ((M j).map fun z => z ^ q).sum) atTop (𝓝 (p q))) :
    ∃ (f : ℕ → ℕ → ℂ) (μ : ℕ → ℂ) (φ : ℕ → ℕ) (R : ℕ → ℝ), StrictMono φ ∧ (∀ j, M j = (Multiset.range (Multiset.card (M j))).map (f j)) ∧ (∀ j i, Multiset.card (M j) ≤ i → f j i = 0) ∧
      (∀ j i, ‖f j i‖ ≤ R i) ∧ Tendsto R atTop (𝓝 0) ∧ (∀ i, Tendsto (fun j => f (φ j) i) atTop (𝓝 (μ i))) ∧
      Summable (fun i => ‖μ i‖ ^ 2) ∧ ∑' i, ‖μ i‖ ^ 2 ≤ a ∧ (∀ q, 3 ≤ q → HasSum (fun i => μ i ^ q) (p q)) ∧ Antitone fun i => ‖μ i‖ := by
  choose f hf1 hf2 hf3 hf4 using fun j : ℕ => exists_sorted _ (M j) rfl
  have hanti : ∀ j, Antitone fun i => ‖f j i‖ := fun j => antitone_nat_of_succ_le (hf1 j)
  -- sums over the enumeration
  have hsumR : ∀ j, ∀ q : ℕ, q ≠ 0 → (∑' i, ‖f j i‖ ^ q = ((M j).map fun z => ‖z‖ ^ q).sum) ∧ Summable fun i => ‖f j i‖ ^ q := fun j q hq => by
    have h0 : ∀ i ∉ Finset.range (Multiset.card (M j)), ‖f j i‖ ^ q = 0 := fun i hi => by
      rw [hf2 j i (by simpa using hi), norm_zero, zero_pow hq]
    refine ⟨?_, summable_of_ne_finset_zero h0⟩
    rw [tsum_eq_sum h0]
    have h1 := congrArg (fun S : Multiset ℂ => (S.map fun z => ‖z‖ ^ q).sum) (hf4 j)
    beta_reduce at h1
    rw [h1, Multiset.map_map]; rfl
  have hsumC : ∀ j, ∀ q : ℕ, q ≠ 0 → ∑' i, f j i ^ q = ((M j).map fun z => z ^ q).sum := fun j q hq => by
    have h0 : ∀ i ∉ Finset.range (Multiset.card (M j)), f j i ^ q = 0 := fun i hi => by
      rw [hf2 j i (by simpa using hi), zero_pow hq]
    rw [tsum_eq_sum h0]
    have h1 := congrArg (fun S : Multiset ℂ => (S.map fun z => z ^ q).sum) (hf4 j)
    beta_reduce at h1
    rw [h1, Multiset.map_map]; rfl
  have ha : 0 ≤ a := le_trans (Multiset.sum_nonneg fun x hx => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx; positivity) (hM1 0)
  -- the bound of the terms
  set R : ℕ → ℝ := fun i => Real.sqrt (a / ((i : ℝ) + 1)) with hR
  have hbound : ∀ j i, ‖f j i‖ ≤ R i := fun j i => by
    have h1 : ((i : ℝ) + 1) * ‖f j i‖ ^ 2 ≤ a := by
      obtain ⟨h2, h3⟩ := hsumR j 2 two_ne_zero
      calc ((i : ℝ) + 1) * ‖f j i‖ ^ 2 = ∑ l ∈ Finset.range (i + 1), ‖f j i‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ l ∈ Finset.range (i + 1), ‖f j l‖ ^ 2 := Finset.sum_le_sum fun l hl =>
            pow_le_pow_left₀ (norm_nonneg _) (hanti j (by have := Finset.mem_range.1 hl; omega)) _
        _ ≤ ∑' l, ‖f j l‖ ^ 2 := h3.sum_le_tsum _ fun l _ => by positivity
        _ ≤ a := by rw [h2]; exact hM1 j
    rw [hR]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by positivity)]; linarith
  have hR0 : Tendsto R atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ => a * (1 / ((i : ℝ) + 1))) atTop (𝓝 (a * 0)) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul a
    rw [mul_zero] at h1
    have h2 := h1.sqrt
    rw [Real.sqrt_zero] at h2
    exact h2.congr fun i => by rw [hR]; beta_reduce; rw [mul_one_div]
  -- compactness
  have hK : IsCompact (univ.pi fun i : ℕ => Metric.closedBall (0 : ℂ) (R i)) := isCompact_univ_pi fun i => isCompact_closedBall _ _
  obtain ⟨μ, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := f) fun j i _ => mem_closedBall_zero_iff.2 (hbound j i)
  rw [tendsto_pi_nhds] at hlim
  have hlim' : ∀ i, Tendsto (fun j => f (φ j) i) atTop (𝓝 (μ i)) := hlim
  have hfin : ∀ F : Finset ℕ, ∑ i ∈ F, ‖μ i‖ ^ 2 ≤ a := fun F => by
    refine le_of_tendsto (tendsto_finsetSum F fun i _ => ((hlim' i).norm.pow 2)) (Eventually.of_forall fun j => ?_)
    obtain ⟨h2, h3⟩ := hsumR (φ j) 2 two_ne_zero
    calc ∑ i ∈ F, ‖f (φ j) i‖ ^ 2 ≤ ∑' i, ‖f (φ j) i‖ ^ 2 := h3.sum_le_tsum _ fun l _ => by positivity
      _ ≤ a := by rw [h2]; exact hM1 _
  have hsμ : Summable fun i => ‖μ i‖ ^ 2 := summable_of_sum_le (fun i => by positivity) hfin
  refine ⟨f, μ, φ, R, hφ, hf4, hf2, hbound, hR0, hlim', hsμ, hsμ.tsum_le_of_sum_le hfin, fun q hq => ?_,
    fun i j hij => le_of_tendsto_of_tendsto (hlim' j).norm (hlim' i).norm (Eventually.of_forall fun k => hanti _ hij)⟩
  have hq0 : q ≠ 0 := by omega
  -- the majorant
  have hmaj : Summable fun i : ℕ => R i ^ q := by
    have h1 : (1 : ℝ) < (q : ℝ) / 2 := by
      rw [lt_div_iff₀ (by norm_num), one_mul]; exact_mod_cast hq
    have h2 : ∀ i : ℕ, R i ^ q = a ^ ((q : ℝ) / 2) * (1 / ((i : ℝ) + 1) ^ ((q : ℝ) / 2)) := fun i => by
      rw [hR]; beta_reduce
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_eq_div, Real.div_rpow ha (by positivity)]; ring
    simp_rw [h2]
    refine Summable.mul_left _ ?_
    have h3 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 h1)
    refine h3.congr fun i => ?_
    push_cast; rfl
  have hnorm : ∀ i, ‖μ i‖ ≤ R i := fun i => le_of_tendsto (hlim' i).norm (Eventually.of_forall fun j => hbound _ _)
  have h1 : Tendsto (fun j => ∑' i, f (φ j) i ^ q) atTop (𝓝 (∑' i, μ i ^ q)) := by
    refine tendsto_tsum_of_dominated_convergence hmaj (fun i => (hlim' i).pow q) (Eventually.of_forall fun j i => ?_)
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hbound _ _) _
  have h2 : Tendsto (fun j => ∑' i, f (φ j) i ^ q) atTop (𝓝 (p q)) := by
    refine ((hM2 q hq).comp hφ.tendsto_atTop).congr fun j => ?_
    rw [Function.comp_apply, hsumC _ q hq0]
  have h3 : Summable fun i => μ i ^ q := Summable.of_norm_bounded hmaj fun i => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hnorm i) _
  rw [tendsto_nhds_unique h2 h1]
  exact h3.hasSum

end TraceSeq

namespace KernelOp

open RingLaw FalseVacuum LeeYangCubic

/-! ### The traces of the powers -/

section Traces

variable {V : ℝ → ℂ} {w C₀ L ε : ℝ}

omit V w C₀ L ε in
lemma continuous_pair {ι X : Type*} [TopologicalSpace X] {f : ℝ → ℝ → X} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (i j : ι) : Continuous fun χ : ι → ℝ => f (χ i) (χ j) :=
  hf.comp (g := fun p : ℝ × ℝ => f p.1 p.2) (f := fun χ : ι → ℝ => (χ i, χ j)) ((continuous_apply i).prodMk (continuous_apply j))

/-- The integral over closed paths with `m + 1` steps of the length `ε`. -/
noncomputable def ringI (V : ℝ → ℂ) (ε : ℝ) (m : ℕ) : ℂ := ∫ χ : ZMod (m + 1) → ℝ, ∏ j, bk V ε (χ j) (χ (j + 1))

lemma trace_gridB (V : ℝ → ℂ) (ε : ℝ) (N m : ℕ) : trace (gridB V ε N ^ (m + 1)) = ∑ f : ZMod (m + 1) → Grid ((N + 1) ^ 2), ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) ^ Fintype.card (ZMod (m + 1)) *
    ∏ j, bk V ε (1 / ((N : ℝ) + 1) * ((f j : ℤ) : ℝ)) (1 / ((N : ℝ) + 1) * ((f (j + 1) : ℤ) : ℝ)) := by
  rw [trace_pow_eq]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  rfl

/-- The traces of the powers of the matrices converge to the integrals over closed paths. -/
theorem tendsto_trace_gridB (h : Pot V w C₀ L) (hε : 0 < ε) (m : ℕ) : Tendsto (fun N => trace (gridB V ε N ^ (m + 1))) atTop (𝓝 (ringI V ε m)) := by
  have hw := h.hw
  obtain ⟨F, hF⟩ : ∃ F : (ZMod (m + 1) → ℝ) → ℂ, ∀ χ, F χ = ∏ j, bk V ε (χ j) (χ (j + 1)) := ⟨_, fun _ => rfl⟩
  have hc : Continuous F := by
    rw [show F = fun χ => ∏ j, bk V ε (χ j) (χ (j + 1)) from funext hF]
    exact continuous_finsetProd _ fun j _ => continuous_pair (f := bk V ε) (continuous_bk h.cont ε) j (j + 1)
  have hpos : 0 < ε * w ^ 2 := by positivity
  have hb : ∀ χ : ZMod (m + 1) → ℝ, ‖F χ‖ ≤ (Real.sqrt (1 / (4 * Real.pi * ε)) * Real.exp (ε * C₀)) ^ (m + 1) * Real.exp (-(ε * w ^ 2 * ∑ j, χ j ^ 2)) := fun χ => by
    rw [hF, norm_prod]
    have e1 : ∀ j ∈ (Finset.univ : Finset (ZMod (m + 1))), ‖bk V ε (χ j) (χ (j + 1))‖ ≤ Real.sqrt (1 / (4 * Real.pi * ε)) * Real.exp (ε * C₀) * Real.exp (-(ε * w ^ 2 / 2 * (χ j ^ 2 + χ (j + 1) ^ 2))) := fun j _ => norm_bk_gauss h hε (χ j) (χ (j + 1))
    refine (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) e1).trans (le_of_eq ?_)
    have e2 : ∑ j, χ (j + 1) ^ 2 = ∑ j, χ j ^ 2 := Equiv.sum_comp (Equiv.addRight (1 : ZMod (m + 1))) fun j => χ j ^ 2
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, e2]
    congr 3; ring
  have h1 := tendsto_riemann hc hpos hb
  simp_rw [hF] at h1
  exact h1.congr fun N => (trace_gridB V ε N m).symm

/-- The matrix of the oscillator that dominates one step. -/
noncomputable def gridQ (w C₀ ε s : ℝ) (N : ℕ) : Matrix (Grid ((N + 1) ^ 2)) (Grid ((N + 1) ^ 2)) ℝ :=
  Matrix.of fun i j => 1 / ((N : ℝ) + 1) * (Real.exp (ε * C₀) * meh (w * Real.cosh s) (2 * s) (cor N i) (cor N j))

lemma norm_gridB (h : Pot V w C₀ L) (hε : 0 < ε) {s : ℝ} (hs : Real.sinh s = w * ε) (N : ℕ) (i j : Grid ((N + 1) ^ 2)) : ‖gridB V ε N i j‖ ≤ gridQ w C₀ ε s N i j := by
  have h1 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  change ‖((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * bk V ε _ _‖ ≤ 1 / ((N : ℝ) + 1) * _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
  exact mul_le_mul_of_nonneg_left (norm_bk_le_meh h.low hε hs _ _) h1.le

lemma gridQ_symm (w C₀ ε s : ℝ) (N : ℕ) : (gridQ w C₀ ε s N)ᵀ = gridQ w C₀ ε s N := by
  ext i j
  change 1 / ((N : ℝ) + 1) * (Real.exp (ε * C₀) * meh _ _ _ _) = 1 / ((N : ℝ) + 1) * (Real.exp (ε * C₀) * meh _ _ _ _)
  rw [meh_symm]

/-- The integral over closed paths for the oscillator: `exp ((m+1) ε C)/(2 sinh ((m+1) s))` with `sinh s = w ε`, exactly, for every number of steps. -/
lemma integral_osc (hw : 0 < w) (hε : 0 < ε) {s : ℝ} (hs0 : 0 < s) (hs : Real.sinh s = w * ε) (C₀ : ℝ) (m : ℕ) :
    (∀ χ : ZMod (m + 1) → ℝ, ∏ j, (Real.exp (ε * C₀) * meh (w * Real.cosh s) (2 * s) (χ j) (χ (j + 1))) =
      Real.exp (((m + 1 : ℕ) : ℝ) * ε * C₀) * ((4 * Real.pi * ε) ^ (-((m + 1 : ℕ) : ℝ) / 2) * Real.exp (-quadR (oscM (m + 1) ε w) χ))) ∧
    Integrable (fun χ : ZMod (m + 1) → ℝ => ∏ j, (Real.exp (ε * C₀) * meh (w * Real.cosh s) (2 * s) (χ j) (χ (j + 1)))) ∧
    ∫ χ : ZMod (m + 1) → ℝ, ∏ j, (Real.exp (ε * C₀) * meh (w * Real.cosh s) (2 * s) (χ j) (χ (j + 1))) = Real.exp (((m + 1 : ℕ) : ℝ) * ε * C₀) / (2 * Real.sinh (((m + 1 : ℕ) : ℝ) * s)) := by
  have h0 : ∀ χ : ZMod (m + 1) → ℝ, ∏ j, (Real.exp (ε * C₀) * meh (w * Real.cosh s) (2 * s) (χ j) (χ (j + 1))) =
      Real.exp (((m + 1 : ℕ) : ℝ) * ε * C₀) * ((4 * Real.pi * ε) ^ (-((m + 1 : ℕ) : ℝ) / 2) * Real.exp (-quadR (oscM (m + 1) ε w) χ)) := fun χ => by
    rw [Finset.prod_mul_distrib, prod_meh (m + 1) hw hε hs, Finset.prod_const, Finset.card_univ, ZMod.card, ← Real.exp_nat_mul]
    congr 2; ring
  refine ⟨h0, ?_, ?_⟩
  · simp_rw [h0]
    exact ((integrable_weight (show 0 < ε * w ^ 2 by positivity) fun χ => oscM_pos (m + 1) hε χ).const_mul _).const_mul _
  · simp_rw [h0]
    rw [integral_const_mul, integral_const_mul]
    have h3 : ∫ χ : ZMod (m + 1) → ℝ, Real.exp (-quadR (oscM (m + 1) ε w) χ) = norm0 (oscM (m + 1) ε w) := rfl
    rw [h3, norm0_osc (m + 1) hw hs0 hε hs, mul_one_div]

/-- **The oscillator is a majorant of the integrals over closed paths**, for every number of steps. -/
lemma norm_ringI_le (hl : Low V w C₀) (hε : 0 < ε) {s : ℝ} (hs0 : 0 < s) (hs : Real.sinh s = w * ε) (m : ℕ) :
    ‖ringI V ε m‖ ≤ Real.exp (((m + 1 : ℕ) : ℝ) * ε * C₀) / (2 * Real.sinh (((m + 1 : ℕ) : ℝ) * s)) := by
  obtain ⟨-, h1, h2⟩ := integral_osc hl.1 hε hs0 hs C₀ m
  rw [← h2, ringI]
  refine norm_integral_le_of_norm_le h1 (Eventually.of_forall fun χ => ?_)
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => norm_bk_le_meh hl hε hs _ _

/-- The traces for the oscillator. -/
lemma tendsto_trace_gridQ (hw : 0 < w) (hε : 0 < ε) {s : ℝ} (hs0 : 0 < s) (hs : Real.sinh s = w * ε) (C₀ : ℝ) (m : ℕ) :
    Tendsto (fun N => trace (gridQ w C₀ ε s N ^ (m + 1))) atTop (𝓝 (Real.exp (((m + 1 : ℕ) : ℝ) * ε * C₀) / (2 * Real.sinh (((m + 1 : ℕ) : ℝ) * s)))) := by
  have hpi := Real.pi_pos
  obtain ⟨hF', -, h2⟩ := integral_osc hw hε hs0 hs C₀ m
  obtain ⟨F, hF⟩ : ∃ F : (ZMod (m + 1) → ℝ) → ℝ, ∀ χ, F χ = ∏ j, (Real.exp (ε * C₀) * meh (w * Real.cosh s) (2 * s) (χ j) (χ (j + 1))) := ⟨_, fun _ => rfl⟩
  simp_rw [← hF] at hF' h2
  have hc : Continuous F := by
    rw [show F = fun χ => ∏ j, (Real.exp (ε * C₀) * meh (w * Real.cosh s) (2 * s) (χ j) (χ (j + 1))) from funext hF]
    exact continuous_finsetProd _ fun j _ => continuous_const.mul (continuous_pair (f := meh (w * Real.cosh s) (2 * s)) (continuous_meh _ _) j (j + 1))
  have hpos : 0 < ε * w ^ 2 := by positivity
  have hb : ∀ χ : ZMod (m + 1) → ℝ, |F χ| ≤ (Real.exp (((m + 1 : ℕ) : ℝ) * ε * C₀) * (4 * Real.pi * ε) ^ (-((m + 1 : ℕ) : ℝ) / 2)) * Real.exp (-(ε * w ^ 2 * ∑ j, χ j ^ 2)) := fun χ => by
    rw [abs_of_nonneg (by rw [hF]; exact Finset.prod_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (meh_nonneg _ _ _ _)), hF', ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 := oscM_pos (m + 1) (w := w) hε χ
    rw [LeeYangCubic.sq] at h1
    linarith
  have h1 := tendsto_riemann_real hc hpos hb
  rw [h2] at h1
  refine h1.congr fun N => ?_
  rw [trace_pow_eq]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hF, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  rfl

end Traces

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal ComplexConjugate

namespace KernelOp

open RingLaw CompactSpec TraceSeq

/-! ### Operators that act as matrices -/

section FiniteRank

variable {ι : Type} (b : HilbertBasis ι ℂ L2R) {ι' : Type} [Fintype ι'] [DecidableEq ι'] {J : EuclideanSpace ℂ ι' →ₗᵢ[ℂ] L2R} {A : L2R →L[ℂ] L2R} {G : Matrix ι' ι' ℂ}

/-- An operator that acts as a matrix on a finite-dimensional space and is zero on the orthogonal complement. -/
lemma matrix_op (h1 : ∀ x, A (J x) = J (op G x)) (h2 : ∀ f, (∀ x, (inner ℂ (J x) f : ℂ) = 0) → A f = 0) (f : L2R) : A f = J (op G (ContinuousLinearMap.adjoint J.toContinuousLinearMap f)) := by
  rw [← h1]
  have h3 : A (f - J (ContinuousLinearMap.adjoint J.toContinuousLinearMap f)) = 0 := h2 _ fun x => by
    rw [inner_sub_right, J.inner_map_map, ContinuousLinearMap.adjoint_inner_right]
    exact sub_self _
  rw [map_sub] at h3
  exact sub_eq_zero.1 h3

/-- The rows of the matrix as vectors. -/
noncomputable def row (G : Matrix ι' ι' ℂ) (j : ι') : EuclideanSpace ℂ ι' := WithLp.toLp 2 fun k => conj (G j k)

omit [DecidableEq ι'] in
lemma norm_row (G : Matrix ι' ι' ℂ) (j : ι') : ‖row G j‖ ^ 2 = ∑ k, ‖G j k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ => by change ‖conj (G j k)‖ ^ 2 = _; rw [Complex.norm_conj]

lemma op_eq_row (y : EuclideanSpace ℂ ι') (j : ι') : WithLp.ofLp (op G y) j = inner ℂ (row G j) y := by
  rw [PiLp.inner_apply]
  change (G *ᵥ WithLp.ofLp y) j = _
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [RCLike.inner_apply]; change G j k * WithLp.ofLp y k = WithLp.ofLp y k * conj (conj (G j k)); rw [Complex.conj_conj, mul_comm]

/-- The Hilbert-Schmidt norm of such an operator is that of the matrix. -/
theorem hs_matrix (h1 : ∀ x, A (J x) = J (op G x)) (h2 : ∀ f, (∀ x, (inner ℂ (J x) f : ℂ) = 0) → A f = 0) : hs b A = ENNReal.ofReal (fro G) := by
  have e1 : ∀ i, ‖A (b i)‖ₑ ^ 2 = ∑ j, ‖(inner ℂ (b i) (J (row G j)) : ℂ)‖ₑ ^ 2 := fun i => by
    rw [matrix_op h1 h2, enorm_sq_eq_ofReal, J.norm_map, EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [enorm_sq_eq_ofReal, op_eq_row, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]; rfl
  unfold hs
  rw [tsum_congr e1, Summable.tsum_finsetSum fun j _ => CompleteLattice.summable, fro, ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [parseval, enorm_sq_eq_ofReal, J.norm_map, norm_row]

/-- The trace of such an operator is that of the matrix. -/
theorem trace_matrix (h1 : ∀ x, A (J x) = J (op G x)) (h2 : ∀ f, (∀ x, (inner ℂ (J x) f : ℂ) = 0) → A f = 0) : HasSum (fun i => (inner ℂ (b i) (A (b i)) : ℂ)) (trace G) := by
  have e1 : ∀ i, (inner ℂ (b i) (A (b i)) : ℂ) = ∑ j, (inner ℂ (J (row G j)) (b i) : ℂ) * inner ℂ (b i) (J (EuclideanSpace.single j 1)) := fun i => by
    rw [matrix_op h1 h2]
    have e2 : (inner ℂ (b i) (J (op G (ContinuousLinearMap.adjoint J.toContinuousLinearMap (b i)))) : ℂ) = inner ℂ (ContinuousLinearMap.adjoint J.toContinuousLinearMap (b i)) (op G (ContinuousLinearMap.adjoint J.toContinuousLinearMap (b i))) := by
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [e2, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.inner_apply, op_eq_row, ContinuousLinearMap.adjoint_inner_right]
    congr 1
    have e3 : (inner ℂ (b i) (J (EuclideanSpace.single j 1)) : ℂ) = inner ℂ (ContinuousLinearMap.adjoint J.toContinuousLinearMap (b i)) (EuclideanSpace.single j 1) := by rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [e3, EuclideanSpace.inner_single_right, one_mul]
  rw [funext e1]
  have e2 : trace G = ∑ j, (inner ℂ (J (row G j)) (J (EuclideanSpace.single j 1)) : ℂ) := by
    rw [trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [J.inner_map_map, EuclideanSpace.inner_single_right, one_mul]
    change G j j = conj (conj (G j j)); rw [Complex.conj_conj]
  rw [e2]
  exact hasSum_sum fun j _ => b.hasSum_inner_mul_inner _ _

end FiniteRank

section Grids

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

lemma Op_sk_pow (h : Pot V w C₀ L) {ε : ℝ} (hε : 0 < ε) (N n : ℕ) (x : EuclideanSpace ℂ (Grid ((N + 1) ^ 2))) :
    (Op (adm_sk h hε N) ^ n) (Jg N x) = Jg N (CompactSpec.op (gridB V ε N ^ n) x) := by
  induction n generalizing x with
  | zero => rw [pow_zero (Op (adm_sk h hε N)), pow_zero (gridB V ε N), one_apply_eq_self, CompactSpec.op, map_one, one_apply_eq_self]
  | succ n ih =>
    have e1 : CompactSpec.op (gridB V ε N ^ (n + 1)) x = CompactSpec.op (gridB V ε N ^ n) (CompactSpec.op (gridB V ε N) x) := by
      rw [pow_succ (gridB V ε N) n, CompactSpec.op, CompactSpec.op, CompactSpec.op, map_mul, mul_apply_eq_comp]
    rw [pow_succ (Op (adm_sk h hε N)) n, mul_apply_eq_comp, Op_sk_Jg h hε N x, ih, e1]

lemma Op_sk_pow_range (h : Pot V w C₀ L) {ε : ℝ} (hε : 0 < ε) (N : ℕ) {n : ℕ} (hn : n ≠ 0) (g : L2R) : ∃ x, (Op (adm_sk h hε N) ^ n) g = Jg N x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, pow_succ' (Op (adm_sk h hε N)) m, mul_apply_eq_comp, Op_sk_eq h hε]
  exact ⟨_, rfl⟩

/-- The operator on the grid is zero on functions that are orthogonal to the step functions. -/
lemma Op_sk_perp (h : Pot V w C₀ L) {ε : ℝ} (hε : 0 < ε) (N : ℕ) {f : L2R} (hf : ∀ x, (inner ℂ (Jg N x) f : ℂ) = 0) : Op (adm_sk h hε N) f = 0 := by
  have hq : ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    exact_mod_cast this.ne'
  have h1 : ∀ i : Grid ((N + 1) ^ 2), ∫ y, sk V ε N (cor N i) y * f y = 0 := fun i => by
    -- a row of the kernel is a step function
    have h2 := hf (WithLp.toLp 2 fun j : Grid ((N + 1) ^ 2) => conj (sk V ε N (cor N i) (cor N j)))
    rw [L2.inner_def] at h2
    have h3 : ∫ y, (inner ℂ (Jg N (WithLp.toLp 2 fun j : Grid ((N + 1) ^ 2) => conj (sk V ε N (cor N i) (cor N j))) y) (f y) : ℂ) = ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) * ∫ y, sk V ε N (cor N i) y * f y := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Jg_ae N (WithLp.toLp 2 fun j : Grid ((N + 1) ^ 2) => conj (sk V ε N (cor N i) (cor N j)))] with y hy
      rw [hy, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ext0]
      by_cases h4 : inG N (cell N y)
      · rw [dite_eq_left h4]
        change f y * (((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) * conj (conj (sk V ε N (cor N i) (cor N (cell N y))))) = _
        rw [Complex.conj_conj, sk, sk]
        simp only [cell_cor]; ring
      · rw [dite_eq_right h4, map_zero, mul_zero, mul_zero, sk, ite_eq_right fun h5 => h4 h5.2, zero_mul, mul_zero]
    rw [h3] at h2
    exact (mul_eq_zero.1 h2).resolve_left hq
  rw [Op_sk_eq h hε N f]
  have h2 : (WithLp.toLp 2 fun i : Grid ((N + 1) ^ 2) => ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ)⁻¹ * ∫ y, sk V ε N (cor N i) y * f y) = 0 := by
    ext i
    change ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ)⁻¹ * ∫ y, sk V ε N (cor N i) y * f y = 0
    rw [h1 i, mul_zero]
  rw [h2, map_zero]

lemma Op_sk_pow_perp (h : Pot V w C₀ L) {ε : ℝ} (hε : 0 < ε) (N : ℕ) {n : ℕ} (hn : n ≠ 0) {f : L2R} (hf : ∀ x, (inner ℂ (Jg N x) f : ℂ) = 0) : (Op (adm_sk h hε N) ^ n) f = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, pow_succ (Op (adm_sk h hε N)) m, mul_apply_eq_comp, Op_sk_perp h hε N hf, map_zero]

/-- A bound of the Hilbert-Schmidt norms for all numbers of steps and all times between `T/8` and `T`: the partition function of the oscillator. -/
noncomputable def hsB (w C₀ T : ℝ) : ℝ := Real.exp (2 * T * C₀) / (2 * Real.sinh (w * T / (4 * (1 + w * T)))) + 1

/-- **The oscillator as the majorant.** The Hilbert-Schmidt norms of the powers of one step on a fine grid are bounded by the partition function of the oscillator, uniformly in the number of steps. -/
lemma grid_fro (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) {j : ℕ} (hj : 1 ≤ j) (hj1 : T / 8 ≤ j * ε) (hj2 : j * ε ≤ T) :
    ∀ᶠ N in atTop, fro (gridB V ε N ^ j) ≤ hsB w C₀ T := by
  have hw := h.hw
  have hC₀ := h.hC₀
  have hy₀0 : 0 < w * T / (4 * (1 + w * T)) := by positivity
  have hsy : 0 < Real.sinh (w * T / (4 * (1 + w * T))) := Real.sinh_pos_iff.2 hy₀0
  obtain ⟨s, hs0, hss, -, hs1⟩ := osc_params hw hε hεT
  have hslow : w * T / (4 * (1 + w * T)) ≤ ((2 * j : ℕ) : ℝ) * s := by
    calc w * T / (4 * (1 + w * T)) = 2 * w / (1 + w * T) * (T / 8) := by field_simp; ring
      _ ≤ 2 * w / (1 + w * T) * (j * ε) := by gcongr
      _ = 2 * j * (w * ε / (1 + w * T)) := by ring
      _ ≤ 2 * j * s := by gcongr
      _ = _ := by push_cast; ring
  have h1 := tendsto_trace_gridQ hw hε hs0 hss C₀ (2 * j - 1)
  rw [show 2 * j - 1 + 1 = 2 * j by omega] at h1
  have h2 : Real.exp (((2 * j : ℕ) : ℝ) * ε * C₀) / (2 * Real.sinh (((2 * j : ℕ) : ℝ) * s)) < hsB w C₀ T := by
    have h3 : ((2 * j : ℕ) : ℝ) * ε * C₀ ≤ 2 * T * C₀ := by
      calc ((2 * j : ℕ) : ℝ) * ε * C₀ = 2 * (j * ε) * C₀ := by push_cast; ring
        _ ≤ _ := by gcongr
    have h4 := Real.sinh_le_sinh.2 hslow
    have h5 : Real.exp (((2 * j : ℕ) : ℝ) * ε * C₀) / (2 * Real.sinh (((2 * j : ℕ) : ℝ) * s)) ≤ Real.exp (2 * T * C₀) / (2 * Real.sinh (w * T / (4 * (1 + w * T)))) := by gcongr
    rw [hsB]; linarith
  filter_upwards [h1.eventually (gt_mem_nhds h2)] with N hN
  exact (fro_pow_le (norm_gridB h hε hss N) (gridQ_symm w C₀ _ s N) j).trans hN.le

end Grids

section Limits

variable {ι : Type} (b : HilbertBasis ι ℂ L2R) {α : Type*} {l : Filter α}

lemma sqrt_toReal_le {x Q : ℝ≥0∞} {δ : ℝ} (hδ : 0 ≤ δ) (hQ : Q ≠ ∞) (h : x ≤ ENNReal.ofReal δ ^ 2 * Q) : Real.sqrt x.toReal ≤ δ * Real.sqrt Q.toReal := by
  rw [← Real.sqrt_sq hδ, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have b6 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hQ) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hδ] at b6

lemma hs_add (X Y : L2R →L[ℂ] L2R) : hs b (X + Y) ≤ 2 * (hs b X + hs b Y) := by
  unfold hs
  rw [← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  have h2 : ∀ c : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal c = ENNReal.ofReal (2 * c) := fun c => by rw [ENNReal.ofReal_mul zero_le_two]; norm_num
  rw [add_apply, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), h2]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (X (b i)) (Y (b i))) 2
  nlinarith [sq_nonneg (‖X (b i)‖ - ‖Y (b i)‖)]

/-- A bound of the Hilbert-Schmidt norms passes to the limit. -/
lemma hs_le_of_tendsto [l.NeBot] {A : α → L2R →L[ℂ] L2R} {K : L2R →L[ℂ] L2R} (hA : Tendsto A l (𝓝 K)) {Q : ℝ≥0∞} (hQ : ∀ᶠ n in l, hs b (A n) ≤ Q) : hs b K ≤ Q := by
  unfold hs
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have h1 : Tendsto (fun n => ∑ i ∈ F, ‖A n (b i)‖ₑ ^ 2) l (𝓝 (∑ i ∈ F, ‖K (b i)‖ₑ ^ 2)) := by
    refine tendsto_finsetSum F fun i _ => ?_
    have h2 : Continuous fun S : L2R →L[ℂ] L2R => S (b i) := (ContinuousLinearMap.apply ℂ L2R (b i)).continuous
    exact ENNReal.Tendsto.pow ((continuous_eNorm.tendsto _).comp ((h2.tendsto _).comp hA))
  refine le_of_tendsto h1 ?_
  filter_upwards [hQ] with n hn
  exact (sum_le_tsum F).trans hn

/-- **Traces of products converge.** If operators converge in the norm and their Hilbert-Schmidt norms are bounded, the traces of products of four of them converge. -/
theorem tendsto_trace_four [l.NeBot] {A A' : α → L2R →L[ℂ] L2R} {K : L2R →L[ℂ] L2R} (hA : Tendsto A l (𝓝 K)) (hA' : Tendsto A' l (𝓝 K)) {Q : ℝ≥0∞} (hQt : Q ≠ ∞)
    (hQ : ∀ᶠ n in l, hs b (A n) ≤ Q) (hQ' : ∀ᶠ n in l, hs b (A' n) ≤ Q) : (Summable fun i => ‖(inner ℂ (b i) (((K * K) * (K * K)) (b i)) : ℂ)‖) ∧
      Tendsto (fun n => ∑' i, (inner ℂ (b i) (((A n * A n) * (A n * A' n)) (b i)) : ℂ)) l (𝓝 (∑' i, (inner ℂ (b i) (((K * K) * (K * K)) (b i)) : ℂ))) := by
  have hsK : hs b K ≤ Q := hs_le_of_tendsto b hA hQ
  have hKK : hs b (K * K) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_ne_top)) hQt) ((hs_mul_left b K K).trans (mul_le_mul' le_rfl hsK))
  have hsum := trace_mul b hKK hKK
  refine ⟨hsum.1, ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖K‖ + 1 := ⟨_, rfl⟩
  have hnorm : ∀ᶠ n in l, ‖A n‖ ≤ M := by rw [hM]; exact hA.norm.eventually (ge_mem_nhds (lt_add_one _))
  -- the distance from the limit
  obtain ⟨δ, hδ⟩ : ∃ δ : α → ℝ, ∀ n, δ n = ‖A n - K‖ + ‖A' n - K‖ := ⟨_, fun _ => rfl⟩
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => by rw [hδ]; positivity
  have hδl : Tendsto δ l (𝓝 0) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hA).add (tendsto_iff_norm_sub_tendsto_zero.1 hA')
    rw [add_zero] at h1
    exact h1.congr fun n => (hδ n).symm
  have hen : ∀ (X : L2R →L[ℂ] L2R) (c : ℝ), ‖X‖ ≤ c → ‖X‖ₑ ^ 2 ≤ ENNReal.ofReal c ^ 2 := fun X c hX => by
    rw [← ofReal_norm]; exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hX) 2
  have hdiff : ∀ (n : α) (X Y : L2R →L[ℂ] L2R), hs b Y ≤ Q → ‖X - K‖ ≤ δ n → ‖Y - K‖ ≤ δ n → hs b (X * Y - K * K) ≤ ENNReal.ofReal (δ n) ^ 2 * (4 * Q) := fun n X Y hY h1 h2 => by
    have e1 : X * Y - K * K = (X - K) * Y + K * (Y - K) := by rw [sub_mul, mul_sub]; abel
    rw [e1]
    refine (hs_add b _ _).trans ?_
    calc 2 * (hs b ((X - K) * Y) + hs b (K * (Y - K))) ≤ 2 * (ENNReal.ofReal (δ n) ^ 2 * Q + ENNReal.ofReal (δ n) ^ 2 * Q) := by
          gcongr
          · exact (hs_mul_left b _ _).trans (mul_le_mul' (hen _ _ h1) hY)
          · exact (hs_mul_right b _ _).trans (mul_le_mul' (hen _ _ h2) hsK)
      _ = _ := by ring
  have hQ4 : 4 * Q ≠ ∞ := ENNReal.mul_ne_top (by simp) hQt
  have hQM : ENNReal.ofReal M ^ 2 * Q ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hQt
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt (4 * Q).toReal * (Real.sqrt (ENNReal.ofReal M ^ 2 * Q).toReal + Real.sqrt (hs b (K * K)).toReal) := ⟨_, rfl⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 := hδl.mul_const c
  rw [zero_mul] at h0
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h0
  filter_upwards [hQ, hQ', hnorm] with n h1 h2 h3
  have d1 := hdiff n (A n) (A n) h1 (by rw [hδ]; exact le_add_of_nonneg_right (norm_nonneg _)) (by rw [hδ]; exact le_add_of_nonneg_right (norm_nonneg _))
  have d2 := hdiff n (A n) (A' n) h2 (by rw [hδ]; exact le_add_of_nonneg_right (norm_nonneg _)) (by rw [hδ]; exact le_add_of_nonneg_left (norm_nonneg _))
  have hAA : hs b (A n * A' n) ≤ ENNReal.ofReal M ^ 2 * Q := (hs_mul_left b _ _).trans (mul_le_mul' (hen _ _ h3) h2)
  have hD : ENNReal.ofReal (δ n) ^ 2 * (4 * Q) ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hQ4
  obtain ⟨b1, b2⟩ := trace_mul b (ne_top_of_le_ne_top hD d1) (ne_top_of_le_ne_top hQM hAA)
  obtain ⟨c1, c2⟩ := trace_mul b hKK (ne_top_of_le_ne_top hD d2)
  have e1 : ∀ i, (inner ℂ (b i) (((A n * A n) * (A n * A' n)) (b i)) : ℂ) =
      (inner ℂ (b i) (((A n * A n - K * K) * (A n * A' n)) (b i)) + inner ℂ (b i) (((K * K) * (A n * A' n - K * K)) (b i))) + inner ℂ (b i) (((K * K) * (K * K)) (b i)) := fun i => by
    rw [← inner_add_right, ← inner_add_right, ← add_apply, ← add_apply]
    congr 2; rw [sub_mul, mul_sub]; abel
  have e2 := (b1.of_norm.hasSum.add c1.of_norm.hasSum).add hsum.1.of_norm.hasSum
  rw [← funext e1] at e2
  rw [e2.tsum_eq, add_sub_cancel_right]
  have hδn := hδ0 n
  have q1 : Real.sqrt (hs b (A n * A n - K * K)).toReal ≤ δ n * Real.sqrt (4 * Q).toReal := sqrt_toReal_le (hδ0 n) hQ4 d1
  have q2 : Real.sqrt (hs b (A n * A' n - K * K)).toReal ≤ δ n * Real.sqrt (4 * Q).toReal := sqrt_toReal_le (hδ0 n) hQ4 d2
  have q3 : Real.sqrt (hs b (A n * A' n)).toReal ≤ Real.sqrt (ENNReal.ofReal M ^ 2 * Q).toReal := Real.sqrt_le_sqrt (ENNReal.toReal_mono hQM hAA)
  calc _ ≤ Real.sqrt (hs b (A n * A n - K * K)).toReal * Real.sqrt (hs b (A n * A' n)).toReal + Real.sqrt (hs b (K * K)).toReal * Real.sqrt (hs b (A n * A' n - K * K)).toReal := (norm_add_le _ _).trans (add_le_add b2 c2)
    _ ≤ (δ n * Real.sqrt (4 * Q).toReal) * Real.sqrt (ENNReal.ofReal M ^ 2 * Q).toReal + Real.sqrt (hs b (K * K)).toReal * (δ n * Real.sqrt (4 * Q).toReal) := by gcongr
    _ = _ := by rw [hc]; ring

end Limits

section Main

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

/-- A grid for `n + 1` steps, which are divided into four parts. -/
lemma exists_grid (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) (n m r : ℕ) (hm1 : 1 ≤ m) (hr1 : 1 ≤ r) (hm2 : T / 8 ≤ m * (T / ((n + 1 : ℕ) : ℝ))) (hm3 : m * (T / ((n + 1 : ℕ) : ℝ)) ≤ T)
    (hr2 : T / 8 ≤ r * (T / ((n + 1 : ℕ) : ℝ))) (hr3 : r * (T / ((n + 1 : ℕ) : ℝ)) ≤ T) : ∃ N : ℕ,
      ‖Op (adm_sk h (show 0 < T / ((n + 1 : ℕ) : ℝ) by positivity) N) ^ m - B h (T / ((n + 1 : ℕ) : ℝ)) ^ m‖ ≤ 1 / ((n : ℝ) + 1) ∧
      ‖Op (adm_sk h (show 0 < T / ((n + 1 : ℕ) : ℝ) by positivity) N) ^ r - B h (T / ((n + 1 : ℕ) : ℝ)) ^ r‖ ≤ 1 / ((n : ℝ) + 1) ∧
      ‖trace (gridB V (T / ((n + 1 : ℕ) : ℝ)) N ^ (n + 1)) - ringI V (T / ((n + 1 : ℕ) : ℝ)) n‖ ≤ 1 / ((n : ℝ) + 1) ∧
      fro (gridB V (T / ((n + 1 : ℕ) : ℝ)) N ^ m) ≤ hsB w C₀ T ∧ fro (gridB V (T / ((n + 1 : ℕ) : ℝ)) N ^ r) ≤ hsB w C₀ T := by
  have hε : 0 < T / ((n + 1 : ℕ) : ℝ) := by positivity
  have hεT : T / ((n + 1 : ℕ) : ℝ) ≤ T := div_le_self hT.le (by exact_mod_cast (by omega : 1 ≤ n + 1))
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have e1 : ∀ j : ℕ, ∀ᶠ N in atTop, ‖Op (adm_sk h hε N) ^ j - B h (T / ((n + 1 : ℕ) : ℝ)) ^ j‖ ≤ 1 / ((n : ℝ) + 1) := fun j =>
    (tendsto_iff_norm_sub_tendsto_zero.1 ((tendsto_Op_sk h hε).pow j)).eventually (Iic_mem_nhds hn0)
  have e2 : ∀ᶠ N in atTop, ‖trace (gridB V (T / ((n + 1 : ℕ) : ℝ)) N ^ (n + 1)) - ringI V (T / ((n + 1 : ℕ) : ℝ)) n‖ ≤ 1 / ((n : ℝ) + 1) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_trace_gridB h hε n)).eventually (Iic_mem_nhds hn0)
  exact ((e1 m).and ((e1 r).and (e2.and ((grid_fro h hT hε hεT hm1 hm2 hm3).and (grid_fro h hT hε hεT hr1 hr2 hr3))))).exists

/-- **The traces of the powers converge.** For every `T > 0` the integrals over closed paths with `n + 1` steps of the length `T/(n + 1)` tend for `n → ∞` to the trace of `exp (-T H)`, the sum of the diagonal elements in any orthonormal basis.
The `(n + 1)`-th power of one step is a product of four powers for the times `T/4`. They converge in the operator norm, and their Hilbert-Schmidt norms are bounded by that of the oscillator. -/
theorem trace_limit (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) {ι : Type} (b : HilbertBasis ι ℂ L2R) : (Summable fun i => ‖(inner ℂ (b i) (heatOp h T (b i)) : ℂ)‖) ∧
    Tendsto (fun n : ℕ => ringI V (T / ((n + 1 : ℕ) : ℝ)) n) atTop (𝓝 (∑' i, (inner ℂ (b i) (heatOp h T (b i)) : ℂ))) := by
  obtain ⟨ε, hεd⟩ : ∃ ε : ℕ → ℝ, ∀ n, ε n = T / ((n + 1 : ℕ) : ℝ) := ⟨_, fun _ => rfl⟩
  have hε : ∀ n, 0 < ε n := fun n => by rw [hεd]; positivity
  have hεl : Tendsto ε atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [hεd]; push_cast; ring
  have hεn : ∀ n, ((n + 1 : ℕ) : ℝ) * ε n = T := fun n => by rw [hεd]; field_simp
  -- the four parts
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, ∀ n, m n = (n + 1) / 4 := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ n, r n = n + 1 - 3 * m n := ⟨_, fun _ => rfl⟩
  have hsplit : ∀ n, 3 * m n + r n = n + 1 := fun n => by rw [hr, hm]; omega
  have hm4 : ∀ n, 4 * m n ≤ n + 1 ∧ n + 1 ≤ 4 * m n + 3 := fun n => by rw [hm]; omega
  have hmε1 : ∀ n, 4 * (m n * ε n) ≤ T := fun n => by
    have h1 : ((4 * m n : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (hm4 n).1
    calc 4 * (m n * ε n) = ((4 * m n : ℕ) : ℝ) * ε n := by push_cast; ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * ε n := mul_le_mul_of_nonneg_right h1 (hε n).le
      _ = T := hεn n
  have hmε2 : ∀ n, T ≤ 4 * (m n * ε n) + 3 * ε n := fun n => by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((4 * m n + 3 : ℕ) : ℝ) := by exact_mod_cast (hm4 n).2
    calc T = ((n + 1 : ℕ) : ℝ) * ε n := (hεn n).symm
      _ ≤ ((4 * m n + 3 : ℕ) : ℝ) * ε n := mul_le_mul_of_nonneg_right h1 (hε n).le
      _ = _ := by push_cast; ring
  have hrε : ∀ n, (r n : ℝ) * ε n = T - 3 * (m n * ε n) := fun n => by
    have h1 : ((3 * m n + r n : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by rw [hsplit]
    have h2 : 3 * (m n * ε n) + r n * ε n = T := by
      calc 3 * (m n * ε n) + r n * ε n = ((3 * m n + r n : ℕ) : ℝ) * ε n := by push_cast; ring
        _ = T := by rw [h1, hεn]
    linarith
  have hml : Tendsto (fun n => (m n : ℝ) * ε n) atTop (𝓝 (T / 4)) := by
    have h1 : Tendsto (fun n => T / 4 - 3 / 4 * ε n) atTop (𝓝 (T / 4)) := by
      have := (hεl.const_mul (3 / 4)).const_sub (T / 4)
      rwa [mul_zero, sub_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have := hmε2 n; beta_reduce; linarith
    · have := hmε1 n; beta_reduce; linarith
  have hrl : Tendsto (fun n => (r n : ℝ) * ε n) atTop (𝓝 (T / 4)) := by
    have h1 := (hml.const_mul 3).const_sub T
    rw [show T - 3 * (T / 4) = T / 4 by ring] at h1
    exact h1.congr fun n => (hrε n).symm
  -- the grids
  have hgrid : ∀ n, 3 ≤ n → ∃ N : ℕ, ‖Op (adm_sk h (hε n) N) ^ m n - B h (ε n) ^ m n‖ ≤ 1 / ((n : ℝ) + 1) ∧ ‖Op (adm_sk h (hε n) N) ^ r n - B h (ε n) ^ r n‖ ≤ 1 / ((n : ℝ) + 1) ∧
      ‖trace (gridB V (ε n) N ^ (n + 1)) - ringI V (ε n) n‖ ≤ 1 / ((n : ℝ) + 1) ∧ fro (gridB V (ε n) N ^ m n) ≤ hsB w C₀ T ∧ fro (gridB V (ε n) N ^ r n) ≤ hsB w C₀ T := fun n hn => by
    have h4 : (4 : ℝ) * ε n ≤ T := by
      have : (4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 1)
      calc (4 : ℝ) * ε n ≤ ((n + 1 : ℕ) : ℝ) * ε n := mul_le_mul_of_nonneg_right this (hε n).le
        _ = T := hεn n
    have h5 : 1 ≤ m n := by rw [hm]; omega
    have h6 : 1 ≤ r n := by rw [hr, hm]; omega
    have h7 : ε n ≤ m n * ε n := le_mul_of_one_le_left (hε n).le (by exact_mod_cast h5)
    have a1 := hmε1 n
    have a2 := hmε2 n
    have a3 := hrε n
    obtain ⟨N, h8⟩ := exists_grid h hT n (m n) (r n) h5 h6 (by rw [← hεd]; linarith) (by rw [← hεd]; linarith) (by rw [← hεd]; linarith) (by rw [← hεd]; linarith)
    simp_rw [← hεd] at h8
    exact ⟨N, h8⟩
  choose! N hN using hgrid
  obtain ⟨S, hS⟩ : ∃ S : ℕ → L2R →L[ℂ] L2R, ∀ n, S n = Op (adm_sk h (hε n) (N n)) := ⟨_, fun _ => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : L2R →L[ℂ] L2R, K = heatOp h (T / 4) := ⟨_, rfl⟩
  have hK4 : heatOp h T = (K * K) * (K * K) := by
    have h1 := heatOp_div_pow h hT (m := 4) (by norm_num)
    rw [Nat.cast_ofNat, ← hK] at h1
    rw [← h1, show 4 = 2 * 2 from rfl, pow_mul, pow_two, pow_two]
  -- the parts converge in the norm
  have hpart : ∀ j : ℕ → ℕ, Tendsto (fun n => (j n : ℝ) * ε n) atTop (𝓝 (T / 4)) → (∀ n, 3 ≤ n → ‖S n ^ j n - B h (ε n) ^ j n‖ ≤ 1 / ((n : ℝ) + 1)) → Tendsto (fun n => S n ^ j n) atTop (𝓝 K) := fun j hj hj2 => by
    have h1 : Tendsto (fun n => S n ^ j n - B h (ε n) ^ j n) atTop (𝓝 0) :=
      squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop 3] with n hn using hj2 n hn) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 := h1.add (tendsto_steps h (show 0 < T / 4 by positivity) (Eventually.of_forall hε) hεl hj)
    rw [zero_add, ← hK] at h2
    exact h2.congr fun n => sub_add_cancel _ _
  have hA := hpart m hml fun n hn => by rw [hS]; exact (hN n hn).1
  have hA' := hpart r hrl fun n hn => by rw [hS]; exact (hN n hn).2.1
  -- the Hilbert-Schmidt norms are bounded
  have hsS : ∀ (n j : ℕ), 1 ≤ j → fro (gridB V (ε n) (N n) ^ j) ≤ hsB w C₀ T → hs b (S n ^ j) ≤ ENNReal.ofReal (hsB w C₀ T) := fun n j hj h1 => by
    rw [hS, hs_matrix b (Op_sk_pow h (hε n) (N n) j) fun f hf => Op_sk_pow_perp h (hε n) (N n) (by omega) hf]
    exact ENNReal.ofReal_le_ofReal h1
  have hq : ∀ᶠ n in atTop, hs b (S n ^ m n) ≤ ENNReal.ofReal (hsB w C₀ T) := by
    filter_upwards [eventually_ge_atTop 3] with n hn using hsS n _ (by rw [hm]; omega) (hN n hn).2.2.2.1
  have hq' : ∀ᶠ n in atTop, hs b (S n ^ r n) ≤ ENNReal.ofReal (hsB w C₀ T) := by
    filter_upwards [eventually_ge_atTop 3] with n hn using hsS n _ (by rw [hr, hm]; omega) (hN n hn).2.2.2.2
  obtain ⟨h1, h2⟩ := tendsto_trace_four b hA hA' ENNReal.ofReal_ne_top hq hq'
  rw [hK4]
  refine ⟨h1, ?_⟩
  -- the traces of the matrices
  have h3 : ∀ n, ∑' i, (inner ℂ (b i) (((S n ^ m n * S n ^ m n) * (S n ^ m n * S n ^ r n)) (b i)) : ℂ) = trace (gridB V (ε n) (N n) ^ (n + 1)) := fun n => by
    have e1 : (S n ^ m n * S n ^ m n) * (S n ^ m n * S n ^ r n) = S n ^ (n + 1) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; have := hsplit n; omega
    rw [e1, hS]
    exact (trace_matrix b (Op_sk_pow h (hε n) (N n) (n + 1)) fun f hf => Op_sk_pow_perp h (hε n) (N n) (Nat.succ_ne_zero n) hf).tsum_eq
  have h4 : Tendsto (fun n => ringI V (ε n) n - trace (gridB V (ε n) (N n) ^ (n + 1))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [norm_sub_rev]; exact (hN n hn).2.2.1
  have h5 := h4.add (h2.congr h3)
  rw [zero_add] at h5
  refine h5.congr fun n => ?_
  rw [sub_add_cancel, hεd]

end Main

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set Matrix TraceSeq
open scoped ENNReal ComplexConjugate

namespace KernelOp

open RingLaw FalseVacuum LeeYangCubic CompactSpec

/-! ### The matrices that approximate `exp (-τ H)`, and its levels -/

section Levels

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

/-- **The operator `exp (-τ H)` is a limit of matrices** whose power sums converge to the integrals over closed paths of the lengths `q τ`. -/
theorem exists_matApprox (h : Pot V w C₀ L) {τ : ℝ} (hτ : 0 < τ) {p : ℕ → ℂ}
    (hp : ∀ q, 1 ≤ q → Tendsto (fun k : ℕ => ringI V (τ / 2 ^ k) (q * 2 ^ k - 1)) atTop (𝓝 (p q))) :
    ∃ μ : ℕ → ℂ, Nonempty (MatApprox (heatOp h τ) μ) ∧ Summable (fun i => ‖μ i‖ ^ 2) ∧ ∑' i, ‖μ i‖ ^ 2 ≤ lvlBound w C₀ τ ∧
      (∀ q, 3 ≤ q → HasSum (fun i => μ i ^ q) (p q)) ∧ Antitone fun i => ‖μ i‖ := by
  -- the choice of the grid for every number of steps
  have hgrid : ∀ k : ℕ, ∃ N : ℕ, ‖Op (adm_sk h (show 0 < τ / 2 ^ k by positivity) N) ^ 2 ^ k - dya h τ k‖ ≤ 1 / ((k : ℝ) + 1) ∧
      (∀ q ∈ Finset.Icc 1 k, ‖trace (gridB V (τ / 2 ^ k) N ^ (q * 2 ^ k)) - ringI V (τ / 2 ^ k) (q * 2 ^ k - 1)‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      TraceSeq.fro (gridB V (τ / 2 ^ k) N ^ 2 ^ k) ≤ hsB w C₀ τ := fun k => by
    have hε : 0 < τ / 2 ^ k := by positivity
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have e1 : ∀ᶠ N in atTop, ‖Op (adm_sk h hε N) ^ 2 ^ k - dya h τ k‖ ≤ 1 / ((k : ℝ) + 1) := by
      have h1 := tendsto_iff_norm_sub_tendsto_zero.1 ((tendsto_Op_sk h hε).pow (2 ^ k))
      exact h1.eventually (Iic_mem_nhds hk0)
    have e2 : ∀ᶠ N in atTop, ∀ q ∈ Finset.Icc 1 k, ‖trace (gridB V (τ / 2 ^ k) N ^ (q * 2 ^ k)) - ringI V (τ / 2 ^ k) (q * 2 ^ k - 1)‖ ≤ 1 / ((k : ℝ) + 1) := by
      rw [Filter.eventually_all_finset]
      intro q hq
      have h1 := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_trace_gridB h hε (q * 2 ^ k - 1))
      have h2 : q * 2 ^ k - 1 + 1 = q * 2 ^ k := Nat.sub_add_cancel (Nat.mul_pos (Finset.mem_Icc.1 hq).1 (by positivity))
      rw [h2] at h1
      exact h1.eventually (Iic_mem_nhds hk0)
    -- the oscillator
    have hετ : τ / 2 ^ k ≤ τ := div_le_self hτ.le (one_le_pow₀ (by norm_num))
    have e4 : ((2 ^ k : ℕ) : ℝ) * (τ / 2 ^ k) = τ := by push_cast; field_simp
    obtain ⟨N, n1, n2, n3⟩ := (e1.and (e2.and (grid_fro h hτ hε hετ (j := 2 ^ k) Nat.one_le_two_pow (by rw [e4]; linarith) (by rw [e4])))).exists
    exact ⟨N, n1, n2, n3⟩
  choose N hN1 hN2 hN3 using hgrid
  -- the matrices
  set G : ∀ k : ℕ, Matrix (Grid ((N k + 1) ^ 2)) (Grid ((N k + 1) ^ 2)) ℂ := fun k => gridB V (τ / 2 ^ k) (N k) ^ 2 ^ k with hG
  have hM0 : ∀ k, ((G k).charpoly.roots.map fun z => ‖z‖ ^ 2).sum ≤ TraceSeq.fro (G k) := fun k => by
    have h1 := (roots_spec _ _ (G k) rfl).2 1
    rwa [pow_one, mul_one] at h1
  have hM1 : ∀ k, ((G k).charpoly.roots.map fun z => ‖z‖ ^ 2).sum ≤ hsB w C₀ τ := fun k => (hM0 k).trans (hN3 k)
  have hM2 : ∀ q, 3 ≤ q → Tendsto (fun k => ((G k).charpoly.roots.map fun z => z ^ q).sum) atTop (𝓝 (p q)) := fun q hq => by
    have h1 : ∀ k, ((G k).charpoly.roots.map fun z => z ^ q).sum = trace (gridB V (τ / 2 ^ k) (N k) ^ (q * 2 ^ k)) := fun k => by
      rw [← (roots_spec _ _ (G k) rfl).1 q, hG]; beta_reduce; rw [← pow_mul, mul_comm q]
    have h2 : Tendsto (fun k : ℕ => trace (gridB V (τ / 2 ^ k) (N k) ^ (q * 2 ^ k)) - ringI V (τ / 2 ^ k) (q * 2 ^ k - 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      filter_upwards [eventually_ge_atTop q] with k hk
      exact hN2 k q (Finset.mem_Icc.2 ⟨by omega, hk⟩)
    have h3 := h2.add (hp q (by omega))
    rw [zero_add] at h3
    exact h3.congr fun k => by rw [h1, sub_add_cancel]
  obtain ⟨f, μ, φ, R, hφ, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := levels_lists (fun k => (G k).charpoly.roots) hM1 hM2
  have hcard : ∀ k, Multiset.card (G k).charpoly.roots = Fintype.card (Grid ((N k + 1) ^ 2)) := fun k => by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]
  have hlim : Tendsto (fun k : ℕ => Op (adm_sk h (show 0 < τ / 2 ^ φ k by positivity) (N (φ k))) ^ 2 ^ φ k) atTop (𝓝 (heatOp h τ)) := by
    have h1 : Tendsto (fun k : ℕ => Op (adm_sk h (show 0 < τ / 2 ^ k by positivity) (N k)) ^ 2 ^ k - dya h τ k) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => hN1 k) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 := h1.add (tendsto_dya h hτ)
    rw [zero_add] at h2
    exact (h2.congr fun k => by rw [sub_add_cancel]).comp hφ.tendsto_atTop
  have henum : ∀ k, (G (φ k)).charpoly.roots = (Multiset.range (Fintype.card (Grid ((N (φ k) + 1) ^ 2)))).map (f (φ k)) := fun k => by
    have h1 := f1 (φ k)
    rwa [hcard] at h1
  have M : MatApprox (heatOp h τ) μ := {
    ι := fun k => Grid ((N (φ k) + 1) ^ 2)
    fin := fun k => inferInstance
    dec := fun k => inferInstance
    G := fun k => G (φ k)
    J := fun k => Jg (N (φ k))
    A := fun k => Op (adm_sk h (show 0 < τ / 2 ^ φ k by positivity) (N (φ k))) ^ 2 ^ φ k
    comm := fun k x => Op_sk_pow h (show 0 < τ / 2 ^ φ k by positivity) _ _ x
    range := fun k g => Op_sk_pow_range h (show 0 < τ / 2 ^ φ k by positivity) _ (by positivity) g
    lim := hlim
    f := fun k => f (φ k)
    enum := fun k => henum k
    zero := fun k i hi => f2 (φ k) i (by rw [hcard]; exact hi)
    R := R
    bound := fun k i => f3 (φ k) i
    R_lim := f4
    conv := f5 }
  exact ⟨μ, ⟨M⟩, f6, (levels_le h h.low hτ M).2, f8, f9⟩

end Levels

/-! ### The cubic oscillator -/

section Cubic

/-- The potential `i (u³ + λ u)` on the line `u = x - i κ`. -/
noncomputable def Vk (κ : ℝ) (l : ℂ) (x : ℝ) : ℂ := Complex.I * (((x : ℂ) - κ * Complex.I) ^ 3 + l * ((x : ℂ) - κ * Complex.I))

/-- The constant `C` of Eq. (3.8). -/
noncomputable def Ck (κ : ℝ) (l : ℂ) : ℝ := l.im ^ 2 / (4 * κ) + κ * ‖l‖ + κ ^ 3

lemma Vk_expand (κ : ℝ) (l : ℂ) (x : ℝ) : Vk κ l x = ((3 * κ * x ^ 2 - x * l.im + κ * l.re - κ ^ 3 : ℝ) : ℂ) + ((x ^ 3 - 3 * κ ^ 2 * x + x * l.re + κ * l.im : ℝ) : ℂ) * Complex.I := by
  have h1 : l = (l.re : ℂ) + l.im * Complex.I := (Complex.re_add_im l).symm
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  rw [Vk]
  nth_rw 1 [h1]
  push_cast
  ring_nf
  simp only [h2, h3, h4]
  ring

lemma re_Vk (κ : ℝ) (l : ℂ) (x : ℝ) : (Vk κ l x).re = 3 * κ * x ^ 2 - x * l.im + κ * l.re - κ ^ 3 := by
  rw [Vk_expand, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

/-- The potential has the properties that the operator needs. -/
theorem pot_Vk {κ : ℝ} (hκ : 0 < κ) (l : ℂ) : Pot (Vk κ l) (Real.sqrt (2 * κ)) (Ck κ l) (3 / 2 * (1 + 2 * κ ^ 2) + ‖l‖) where
  cont := by unfold Vk; fun_prop
  hw := Real.sqrt_pos.2 (by positivity)
  hC₀ := by unfold Ck; positivity
  hL := by positivity
  lower x := by
    rw [re_Vk, Real.sq_sqrt (by positivity), Ck]
    have h1 : 0 ≤ κ * (x - l.im / (2 * κ)) ^ 2 := by positivity
    have h2 : κ * (x - l.im / (2 * κ)) ^ 2 = κ * x ^ 2 - x * l.im + l.im ^ 2 / (4 * κ) := by field_simp; ring
    have h3 : -‖l‖ ≤ l.re := (abs_le.1 (Complex.abs_re_le_norm l)).1
    have h4 : -(κ * ‖l‖) ≤ κ * l.re := by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left h3 hκ.le
    linarith
  lip x y := by
    set u : ℂ := (x : ℂ) - κ * Complex.I with hu
    set v : ℂ := (y : ℂ) - κ * Complex.I with hv
    have h1 : Vk κ l x - Vk κ l y = Complex.I * (((x - y : ℝ) : ℂ) * ((u ^ 2 + u * v + v ^ 2) + l)) := by
      rw [Vk, Vk, ← hu, ← hv]
      have h2 : ((x - y : ℝ) : ℂ) = u - v := by rw [hu, hv]; push_cast; ring
      rw [h2]; ring
    have hn : ∀ t : ℝ, ‖(t : ℂ) - κ * Complex.I‖ ^ 2 = t ^ 2 + κ ^ 2 := fun t => by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h3 : ‖u ^ 2 + u * v + v ^ 2‖ ≤ 3 / 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      calc ‖u ^ 2 + u * v + v ^ 2‖ ≤ ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;> simp
        _ ≤ _ := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    rw [h1, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hn x, hn y] at h3
    have h4 : 0 ≤ x ^ 2 := sq_nonneg x
    have h5 : 0 ≤ y ^ 2 := sq_nonneg y
    have h6 : 0 ≤ κ ^ 2 := sq_nonneg κ
    have h7 : 1 ≤ (1 + x ^ 2) * (1 + y ^ 2) := by nlinarith [mul_nonneg h4 h5]
    have h8 : ‖(u ^ 2 + u * v + v ^ 2) + l‖ ≤ (3 / 2 * (1 + 2 * κ ^ 2) + ‖l‖) * ((1 + x ^ 2) * (1 + y ^ 2)) := by
      refine (norm_add_le _ _).trans ?_
      have h9 : 3 / 2 * (x ^ 2 + κ ^ 2 + (y ^ 2 + κ ^ 2)) ≤ 3 / 2 * (1 + 2 * κ ^ 2) * ((1 + x ^ 2) * (1 + y ^ 2)) := by
        have := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * κ ^ 2 by positivity)
        nlinarith [mul_nonneg h4 h5]
      have h10 : ‖l‖ ≤ ‖l‖ * ((1 + x ^ 2) * (1 + y ^ 2)) := le_mul_of_one_le_right (norm_nonneg l) h7
      rw [add_mul]
      linarith
    calc |x - y| * ‖(u ^ 2 + u * v + v ^ 2) + l‖ ≤ |x - y| * ((3 / 2 * (1 + 2 * κ ^ 2) + ‖l‖) * ((1 + x ^ 2) * (1 + y ^ 2))) := by gcongr
      _ = _ := by ring

/-- One factor of the integrand. -/
lemma bk_exp (V : ℝ → ℂ) (ε x y : ℝ) : bk V ε x y = (Real.sqrt (1 / (4 * Real.pi * ε)) : ℂ) * Complex.exp (-(((y : ℂ) - x) ^ 2 / (4 * (ε : ℂ))) - (ε : ℂ) / 2 * (V x + V y)) := by
  have h1 : ((Real.exp (-((y - x) ^ 2 / (4 * ε))) : ℝ) : ℂ) = Complex.exp (-(((y : ℂ) - x) ^ 2 / (4 * (ε : ℂ)))) := by rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have h2 : -((ε / 2 : ℝ) * (V x + V y)) = -((ε : ℂ) / 2 * (V x + V y)) := by push_cast; ring
  rw [bk, heat, Complex.ofReal_mul, h1, h2, mul_assoc, ← Complex.exp_add, ← sub_eq_add_neg]

/-- The product over a closed path. -/
lemma prod_bk (V : ℝ → ℂ) (ε : ℝ) (m : ℕ) (χ : ZMod (m + 1) → ℝ) : ∏ j, bk V ε (χ j) (χ (j + 1)) =
    (Real.sqrt (1 / (4 * Real.pi * ε)) : ℂ) ^ (m + 1) * Complex.exp (-(∑ j, ((χ (j + 1) : ℂ) - χ j) ^ 2 / (4 * (ε : ℂ))) - ∑ j, (ε : ℂ) * V (χ j)) := by
  have h3 : ∑ j, V (χ (j + 1)) = ∑ j, V (χ j) := Equiv.sum_comp (Equiv.addRight (1 : ZMod (m + 1))) fun j => V (χ j)
  have h4 : ∑ j, (ε : ℂ) / 2 * (V (χ j) + V (χ (j + 1))) = ∑ j, (ε : ℂ) * V (χ j) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, h3, ← Finset.mul_sum]; ring
  rw [Finset.prod_congr rfl fun j _ => bk_exp V ε (χ j) (χ (j + 1)), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card, ← Complex.exp_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h4]

/-- **The integrals over closed paths are those of Eq. (3.10).** -/
theorem ringI_eq {κ ε : ℝ} (hε : 0 < ε) (l : ℂ) (m : ℕ) : ringI (Vk κ l) ε m = ringZ (m + 1) (((m + 1 : ℕ) : ℝ) * ε) κ l := by
  have hpi := Real.pi_pos
  have h1 : ((4 * Real.pi * ε) ^ (-((m + 1 : ℕ) : ℝ) / 2) : ℝ) = Real.sqrt (1 / (4 * Real.pi * ε)) ^ (m + 1) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; ring
  rw [ringI, ringZ, show ((m + 1 : ℕ) : ℝ) * ε / ((m + 1 : ℕ) : ℝ) = ε by field_simp, h1, Complex.ofReal_pow, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  rw [prod_bk]
  congr 2
  rw [Finset.sum_add_distrib, neg_add, sub_eq_add_neg]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by rw [Vk]; ring

/-- The oscillator as the majorant of the integrals (3.10), uniformly in the number of steps. -/
lemma norm_ringZ_le {κ : ℝ} {l : ℂ} {w C : ℝ} (hl : Low (Vk κ l) w C) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ‖ringZ (n + 1) T κ l‖ ≤ Real.exp (T * C) / (2 * Real.sinh (w * T / (1 + w * T))) := by
  have hw := hl.1
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hε : 0 < T / ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨s, hs0, hss, -, hs1⟩ := osc_params hw hε (div_le_self hT.le (by exact_mod_cast (by omega : 1 ≤ n + 1)))
  have h1 := norm_ringI_le hl hε hs0 hss n
  have e1 : ((n + 1 : ℕ) : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) = T := by field_simp
  rw [ringI_eq hε, e1] at h1
  have h2 : w * T / (1 + w * T) ≤ ((n + 1 : ℕ) : ℝ) * s := by
    calc w * T / (1 + w * T) = ((n + 1 : ℕ) : ℝ) * (w * (T / ((n + 1 : ℕ) : ℝ)) / (1 + w * T)) := by field_simp
      _ ≤ ((n + 1 : ℕ) : ℝ) * s := by gcongr
  have h3 : 0 < Real.sinh (w * T / (1 + w * T)) := Real.sinh_pos_iff.2 (by positivity)
  have h4 := Real.sinh_le_sinh.2 h2
  exact h1.trans (by gcongr)

/-- **The limit `n → ∞` of the integrals (3.10) exists** for every `T > 0`, every line `Im u = -κ`, and every complex `λ`, and it does not depend on `κ`. The integrals are the traces of the powers of one step (`trace_limit`). -/
theorem exists_Z : ∃ Z : ℝ → ℂ → ℂ, ∀ T : ℝ, 0 < T → ∀ κ : ℝ, 0 < κ → ∀ z : ℂ, Tendsto (fun n : ℕ => ringZ (n + 1) T κ z) atTop (𝓝 (Z T z)) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ L2R
  refine ⟨fun T z => ∑' i, (inner ℂ (b i) (heatOp (pot_Vk one_pos z) T (b i)) : ℂ), fun T hT κ hκ z => ?_⟩
  refine (trace_limit (pot_Vk one_pos z) hT b).2.congr fun n => ?_
  rw [ringI_eq (by positivity), show ((n + 1 : ℕ) : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) = T by field_simp]
  exact ringZ_indep (n + 1) hT one_pos hκ z

end Cubic

end KernelOp

namespace FalseVacuum

/-- **The partition function** `Z_T(λ)`: the limit `n → ∞` of the integrals (3.10) over closed paths of the length `T` with `n` steps. It is the trace of `exp (-T H)` (`KernelOp.trace_basis`, `KernelOp.trace_formula`). -/
noncomputable def partZ : ℝ → ℂ → ℂ := Classical.choose KernelOp.exists_Z

lemma tendsto_partZ {T : ℝ} (hT : 0 < T) {κ : ℝ} (hκ : 0 < κ) (z : ℂ) : Tendsto (fun n : ℕ => ringZ (n + 1) T κ z) atTop (𝓝 (partZ T z)) :=
  Classical.choose_spec KernelOp.exists_Z T hT κ hκ z

end FalseVacuum

namespace KernelOp

open RingLaw FalseVacuum LeeYangCubic CompactSpec

section Partition

/-- **`Z_T` is the trace of `exp (-T H)`** in the usual sense: in every orthonormal basis of `L²` the diagonal elements are absolutely summable, and their sum is the limit `partZ T l` of the integrals over closed paths. Together with
`trace_formula` this is the theorem of Lidskii for this operator. -/
theorem trace_basis {κ : ℝ} (hκ : 0 < κ) (l : ℂ) {T : ℝ} (hT : 0 < T) {ι : Type} (b : HilbertBasis ι ℂ L2R) :
    (Summable fun i => ‖(inner ℂ (b i) (heatOp (pot_Vk hκ l) T (b i)) : ℂ)‖) ∧ ∑' i, (inner ℂ (b i) (heatOp (pot_Vk hκ l) T (b i)) : ℂ) = partZ T l := by
  obtain ⟨h1, h2⟩ := trace_limit (pot_Vk hκ l) hT b
  refine ⟨h1, tendsto_nhds_unique h2 ((tendsto_partZ hT hκ l).congr fun n => ?_)⟩
  rw [ringI_eq (by positivity), show ((n + 1 : ℕ) : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) = T by field_simp]

/-- **The levels of `exp (-τ H)`.** `H = -d²/dx² + i (u³ + λ u)` on the line `u = x - i κ`. The operator `exp (-τ H)` is a limit of matrices whose eigenvalues converge to numbers `μ i` with `∑ (μ i)^q = Z_{qτ}(λ)`. -/
theorem exists_levels {κ : ℝ} (hκ : 0 < κ) (l : ℂ) {τ : ℝ} (hτ : 0 < τ) : ∃ μ : ℕ → ℂ, Nonempty (MatApprox (heatOp (pot_Vk hκ l) τ) μ) ∧ Summable (fun i => ‖μ i‖ ^ 2) ∧
    ∑' i, ‖μ i‖ ^ 2 ≤ lvlBound (Real.sqrt (2 * κ)) (Ck κ l) τ ∧ (∀ q : ℕ, 3 ≤ q → HasSum (fun i => μ i ^ q) (partZ (q * τ) l)) ∧ Antitone fun i => ‖μ i‖ := by
  refine exists_matApprox (pot_Vk hκ l) hτ (p := fun q => partZ (q * τ) l) fun q hq => ?_
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : Tendsto (fun k : ℕ => q * 2 ^ k - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    have h2 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h3 : 2 ^ k ≤ q * 2 ^ k := Nat.le_mul_of_pos_left _ hq
    simp only [id]; omega
  refine ((tendsto_partZ (T := q * τ) (by positivity) hκ l).comp h1).congr fun k => ?_
  rw [Function.comp_apply, ringI_eq (by positivity)]
  congr 1
  rw [Nat.sub_add_cancel (Nat.mul_pos hq (by positivity))]; push_cast; field_simp

end Partition

end KernelOp

end
