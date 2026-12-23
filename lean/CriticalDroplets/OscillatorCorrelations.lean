import CriticalDroplets.OscillatorTheorem
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# The correlation functions of a long system, Eq. (3.7)

`H = -d²/du² + i (u³ + l u)` on the line `u = x - iκ`; `E₀` is a simple eigenvalue, and all others have a larger real part. This is true in the whole cut plane by Theorem 2. `(f, h) = ∫ f h du`.

* `heatU`, `heatU_apply`: the operator `exp (-t H) u`.
* `lowest_pairing`: **`(ψ₀, ψ₀) ≠ 0`, because `E₀` is simple.** If `(ψ₀, ψ₀) = 0`, the equation `H χ = E₀ χ + ψ₀` has a solution (`pairing_ne_zero`, Fredholm alternative). `exists_gap`: the gap is positive.
* `decay_to_proj`: `exp (t E₀) exp (-t H)` converges to the projection `f ↦ (ψ₀, f) ψ₀/(ψ₀, ψ₀)`, with every rate below the gap (spectral radius, and compactness of the interval of times between one and two).
* `one_point_limit`, `correlation_limit`: **the expectation value of `u`, and Eq. (3.7)**. `truncated_decay`: the truncated correlation function decreases exponentially, with every rate below the gap.
* `long_system`: all this for every point of the cut plane, without premises.
-/

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

/-! ### The operators `m exp (-t H)` and `exp (-t H) m` with a function `m` -/

section Mult

variable {V : ℝ → ℂ} {w C₀ L : ℝ} {m : ℝ → ℂ} {Cm : ℝ}

lemma om_inv_le {x : ℝ} {a b : ℕ} (hab : a ≤ b) : (om x)⁻¹ ^ b ≤ (om x)⁻¹ ^ a := pow_le_pow_of_le_one (inv_pos.2 (om_pos x)).le (inv_le_one_of_one_le₀ (one_le_om x)) hab

lemma mul_decay (hb : ∀ x, ‖m x‖ ≤ Cm * om x) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) {f : L2R} (hf : ∀ᵐ x, ‖f x‖ ≤ A * c * (om x)⁻¹ ^ 4) : ∀ᵐ x, ‖m x * f x‖ ≤ (Cm * A) * (om x)⁻¹ ^ 2 * c := by
  filter_upwards [hf] with x hx
  have ho := om_pos x
  have hCm : 0 ≤ Cm := by
    have h1 := (norm_nonneg _).trans (hb x)
    exact nonneg_of_mul_nonneg_left h1 ho
  have h3 : om x * (om x)⁻¹ = 1 := mul_inv_cancel₀ ho.ne'
  have hoi := inv_pos.2 ho
  rw [norm_mul]
  calc ‖m x‖ * ‖f x‖ ≤ (Cm * om x) * (A * c * (om x)⁻¹ ^ 4) := mul_le_mul (hb x) hx (norm_nonneg _) (by positivity)
    _ = Cm * A * c * (om x * (om x)⁻¹) * (om x)⁻¹ ^ 3 := by ring
    _ = Cm * A * c * (om x)⁻¹ ^ 3 := by rw [h3, mul_one]
    _ ≤ Cm * A * c * (om x)⁻¹ ^ 2 := mul_le_mul_of_nonneg_left (om_inv_le (by norm_num)) (by positivity)
    _ = _ := by ring

lemma continuous_weight (c : ℝ) : Continuous fun x : ℝ => c * (om x)⁻¹ ^ 2 := by
  have h0 : Continuous fun x : ℝ => (om x)⁻¹ := (by unfold om; fun_prop : Continuous om).inv₀ fun x => (om_pos x).ne'
  fun_prop

lemma memLp_weight (c : ℝ) : MemLp (fun x => c * (om x)⁻¹ ^ 2) 2 volume := by
  rw [memLp_two_iff_integrable_sq (continuous_weight c).aestronglyMeasurable]
  refine (integrable_inv_one_add_sq.const_mul (c ^ 2)).mono' ((continuous_weight c).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : (om x)⁻¹ ^ 4 ≤ (om x)⁻¹ ^ 1 := om_inv_le (by norm_num)
  calc (c * (om x)⁻¹ ^ 2) ^ 2 = c ^ 2 * (om x)⁻¹ ^ 4 := by ring
    _ ≤ c ^ 2 * (om x)⁻¹ ^ 1 := by gcongr
    _ = _ := by rw [pow_one]; rfl

/-- **The operator `m exp (-t H)`** exists as a bounded operator, because the functions `exp (-t H) f` decay. -/
theorem exists_mulHeat (h : Pot V w C₀ L) (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ Cm * om x) {t : ℝ} (ht : 0 < t) : ∃ U : L2R →L[ℂ] L2R, ∀ f : L2R, ∀ᵐ x, U f x = m x * heatOp h t f x := by
  obtain ⟨A, hA, h1⟩ := heatOp_decay h ht
  have h2 : ∀ f : L2R, ∀ᵐ x, ‖m x * heatOp h t f x‖ ≤ (Cm * A) * (om x)⁻¹ ^ 2 * ‖f‖ := fun f => mul_decay hb hA (norm_nonneg f) (h1 f)
  have hmem : ∀ f : L2R, MemLp (fun x => m x * heatOp h t f x) 2 volume := fun f => by
    refine (memLp_weight (Cm * A * ‖f‖)).mono' (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [h2 f] with x hx
    exact hx.trans (le_of_eq (by ring))
  have hCm : 0 ≤ Cm := by
    have h3 := (norm_nonneg _).trans (hb 0)
    exact nonneg_of_mul_nonneg_left h3 (om_pos 0)
  refine ⟨LinearMap.mkContinuous { toFun := fun f => (hmem f).toLp _, map_add' := fun f g => ?_, map_smul' := fun c f => ?_ } (Cm * A * Real.sqrt Real.pi) fun f => ?_, fun f => (hmem f).coeFn_toLp⟩
  · refine Lp.ext ?_
    filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _), Lp.coeFn_add (heatOp h t f) (heatOp h t g)] with x e1 e2 e3 e4 e5
    rw [e1, e4, Pi.add_apply, e2, e3, map_add, e5, Pi.add_apply, mul_add]
  · refine Lp.ext ?_
    filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp _), Lp.coeFn_smul c (heatOp h t f)] with x e1 e2 e3 e4
    rw [e1, RingHom.id_apply, e3, Pi.smul_apply, e2, map_smul, e4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  · have h3 : ‖(hmem f).toLp (fun x => m x * heatOp h t f x)‖ ≤ (Cm * A * ‖f‖) * Real.sqrt Real.pi := by
      refine norm_le_of_weight (by positivity) ?_
      filter_upwards [(hmem f).coeFn_toLp, h2 f] with x e1 e2
      rw [e1]; exact e2.trans (le_of_eq (by ring))
    exact h3.trans (le_of_eq (by ring))

/-- The Hilbert-Schmidt norm, from the bound of the decay. -/
lemma hs_mulHeat {ι : Type*} (b : HilbertBasis ι ℂ L2R) (hb : ∀ x, ‖m x‖ ≤ Cm * om x) {U K : L2R →L[ℂ] L2R} (hU : ∀ f : L2R, ∀ᵐ x, U f x = m x * K f x) {A : ℝ} (hA : 0 ≤ A)
    (hK : ∀ f : L2R, ∀ᵐ x, ‖K f x‖ ≤ A * ‖f‖ * (om x)⁻¹ ^ 4) : hs b U ≤ ∫⁻ x, ENNReal.ofReal ((Cm * A) * (om x)⁻¹ ^ 2) ^ 2 := by
  refine hs_le_of_pointwise b fun f => ?_
  filter_upwards [hU f, mul_decay hb hA (norm_nonneg f) (hK f)] with x e1 e2
  rw [e1]; exact e2

lemma weight_finite (c : ℝ) : ∫⁻ x, ENNReal.ofReal (c * (om x)⁻¹ ^ 2) ^ 2 < ∞ := by
  have h1 := (memLp_two_iff_integrable_sq_norm (continuous_weight c).aestronglyMeasurable).1 (memLp_weight c)
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h1.lintegral_lt_top
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_abs_self _)) 2

/-- **The operator `exp (-t H) m`**: the bounded operator that is `f ↦ exp (-t H) (m f)` for all `f` for which `m f` is square integrable (`heatMul_apply`). -/
noncomputable def heatMul (h : Pot V w C₀ L) (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ Cm * om x) {t : ℝ} (ht : 0 < t) : L2R →L[ℂ] L2R :=
  ContinuousLinearMap.adjoint (exists_mulHeat (m := fun x => conj (m x)) h.conj (Complex.continuous_conj.comp hm) (fun x => by rw [Complex.norm_conj]; exact hb x) ht).choose

lemma heatMul_adjoint (h : Pot V w C₀ L) (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ Cm * om x) {t : ℝ} (ht : 0 < t) (f : L2R) :
    ∀ᵐ x, ContinuousLinearMap.adjoint (heatMul h hm hb ht) f x = conj (m x) * heatOp h.conj t f x := by
  rw [heatMul, ContinuousLinearMap.adjoint_adjoint]
  exact (exists_mulHeat (m := fun x => conj (m x)) h.conj (Complex.continuous_conj.comp hm) (fun x => by rw [Complex.norm_conj]; exact hb x) ht).choose_spec f

lemma heatMul_apply (h : Pot V w C₀ L) (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ Cm * om x) {t : ℝ} (ht : 0 < t) {f g : L2R} (hfg : ∀ᵐ x, g x = m x * f x) : heatMul h hm hb ht f = heatOp h t g := by
  refine ext_inner_left ℂ fun φ => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left (heatOp h t), adjoint_heatOp h ht, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [heatMul_adjoint h hm hb ht φ, hfg] with x e1 e2
  rw [e1, e2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_conj]; ring

/-- Many steps of the time `t/2^j`. -/
lemma heatMul_pow (h : Pot V w C₀ L) (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ Cm * om x) {t : ℝ} (ht : 0 < t) (j : ℕ) {r : ℝ} (hr : 0 < r) (hrt : r = t / 2 ^ j) :
    heatMul h hm hb ht = heatOp h r ^ (2 ^ j - 1) * heatMul h hm hb hr := by
  have h1 : ContinuousLinearMap.adjoint (heatMul h hm hb ht) = ContinuousLinearMap.adjoint (heatOp h r ^ (2 ^ j - 1) * heatMul h hm hb hr) := by
    rw [← ContinuousLinearMap.star_eq_adjoint (heatOp h r ^ (2 ^ j - 1) * heatMul h hm hb hr), star_mul, star_pow, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_heatOp h hr]
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    rw [mul_apply_eq_comp]
    filter_upwards [heatMul_adjoint h hm hb ht f, heatMul_adjoint h hm hb hr ((heatOp h.conj r ^ (2 ^ j - 1)) f)] with x e1 e2
    rw [e1, e2]
    have h2 : heatOp h.conj t = heatOp h.conj r * heatOp h.conj r ^ (2 ^ j - 1) := by
      have h3 := heatOp_pow h.conj ht 0 j
      rw [zero_add, pow_zero, div_one, ← hrt] at h3
      rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, h3]
    rw [h2, mul_apply_eq_comp]
  have h2 := congrArg ContinuousLinearMap.adjoint h1
  rwa [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at h2

/-- The Hilbert-Schmidt norms are bounded, uniformly for the times between `T/4` and `T`. -/
theorem hs_heatMul (h : Pot V w C₀ L) (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ Cm * om x) {T : ℝ} (hT : 0 < T) : ∃ Q : ℝ≥0∞, Q ≠ ∞ ∧ ∀ {ι : Type} (b : HilbertBasis ι ℂ L2R) (t : ℝ) (ht : 0 < t), T / 4 ≤ t → t ≤ T →
    hs b (heatMul h hm hb ht) ≤ Q := by
  obtain ⟨A, hA, h1⟩ := heatOp_decay_unif h.conj hT
  refine ⟨_, (weight_finite (Cm * A)).ne, fun {ι} b t ht ht1 ht2 => ?_⟩
  rw [← hs_adjoint]
  exact hs_mulHeat (m := fun x => conj (m x)) b (fun x => by rw [Complex.norm_conj]; exact hb x) (heatMul_adjoint h hm hb ht) hA (h1 t ht1 ht2)

end Mult

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate NNReal

namespace KernelOp

open RingLaw FalseVacuum LeeYangCubic CompactSpec FreeEnergy TraceSeq

/-! ### The projection on the lowest level -/

section General

/-- If all eigenvalues of a compact operator that are not zero lie inside of the unit circle, some power of it is small. -/
lemma power_small {A : L2R →L[ℂ] L2R} (hA : IsCompactOperator A) (h : ∀ (ζ : ℂ) (f : L2R), ζ ≠ 0 → f ≠ 0 → A f = ζ • f → ‖ζ‖ < 1) : ∃ n : ℕ, 1 ≤ n ∧ ‖A ^ n‖ < 1 / 2 := by
  have hNt : Nontrivial L2R := by
    refine ⟨⟨vec (nic_of_compact 4 (φ := fun x => (mol 0) x) (mol 0).contDiff (mol 0).hasCompactSupport), 0, fun h0 => ?_⟩⟩
    have h1 := congrFun (vec_eq_zero _ h0) 0
    have h2 : (mol 0) 0 = 1 := (mol 0).one_of_mem_closedBall (by simp [(mol 0).rIn_pos.le])
    simp [h2] at h1
  -- the spectral radius
  have hr : spectralRadius ℂ A < 1 := by
    obtain ⟨z, hz, hz2⟩ := spectrum.exists_nnNorm_eq_spectralRadius A
    rw [← hz2]
    by_cases h0 : z = 0
    · rw [h0, nnNorm_zero]; simp
    · have h1 := (hA.hasEigenvalue_iff_mem_spectrum h0).2 hz
      obtain ⟨f, hf⟩ := h1.exists_hasEigenvector
      have h2 := h z f h0 hf.2 hf.apply_eq_smul
      exact_mod_cast h2
  obtain ⟨θ, h1, h2⟩ := exists_between hr
  have h3 := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius A
  have hθ : θ ≠ ∞ := (h2.trans ENNReal.one_lt_top).ne
  have h4 : Tendsto (fun n : ℕ => θ ^ n) atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h2
  obtain ⟨n, a1, a2, a3⟩ := ((h3.eventually (gt_mem_nhds h1)).and ((h4.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) by simp))).and (eventually_ge_atTop 1))).exists
  refine ⟨n, a3, ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast a3
  have h5 : (‖A ^ n‖₊ : ℝ≥0∞) < θ ^ n := by
    have h6 := ENNReal.rpow_lt_rpow a1 hn
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hn.ne', ENNReal.rpow_one, ENNReal.rpow_natCast] at h6
  have h6 := h5.trans a2
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at h6
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 h6

/-- An operator of rank one is compact. -/
lemma compact_smulRight (l : L2R →L[ℂ] ℂ) (v : L2R) : IsCompactOperator (l.smulRight v : L2R →L[ℂ] L2R) := by
  have h1 : IsCompactOperator (l : L2R →L[ℂ] ℂ) := isCompactOperator_of_locallyCompactSpace_dom l
  exact h1.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ v)

/-- **A simple eigenvalue has a left eigenvector that is not orthogonal to the right one.** -/
theorem pairing_ne_zero {K : L2R →L[ℂ] L2R} (hK : IsCompactOperator K) {ν : ℂ} (hν : ν ≠ 0) {v v' : L2R} (hv0 : v ≠ 0) (hv0' : v' ≠ 0) (hv : K v = ν • v) (hv' : ∀ f, (inner ℂ v' (K f) : ℂ) = ν * inner ℂ v' f)
    (hgen : gen K ν = ℂ ∙ v) : (inner ℂ v' v : ℂ) ≠ 0 := by
  intro hc
  have nv : (inner ℂ v v : ℂ) ≠ 0 := inner_self_ne_zero.2 hv0
  have nv' : (inner ℂ v' v' : ℂ) ≠ 0 := inner_self_ne_zero.2 hv0'
  have hker : ∀ f, K f = ν • f → ∃ a : ℂ, a • v = f := fun f hf => by
    have h1 : f ∈ gen K ν := mem_gen.2 ⟨1, by rw [pow_one, shf_apply, hf, sub_self]⟩
    rw [hgen] at h1; exact Submodule.mem_span_singleton.1 h1
  -- an operator without the eigenvalue `ν`
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : L2R →L[ℂ] L2R, K₁ = K + (innerSL ℂ v).smulRight (ν • v') := ⟨_, rfl⟩
  have hK₁a : ∀ f, K₁ f = K f + (inner ℂ v f : ℂ) • ν • v' := fun f => by rw [hK₁]; rfl
  have hK₁c : IsCompactOperator K₁ := by rw [hK₁]; exact hK.add (compact_smulRight _ _)
  have hne : ¬ Module.End.HasEigenvalue (K₁ : Module.End ℂ L2R) ν := fun h1 => by
    obtain ⟨f, hf⟩ := h1.exists_hasEigenvector
    have h2 : K₁ f = ν • f := hf.apply_eq_smul
    have h3 : (inner ℂ v f : ℂ) = 0 := by
      have h4 := congrArg (fun g => (inner ℂ v' g : ℂ)) h2
      simp only [hK₁a, inner_add_right, inner_smul_right, hv'] at h4
      have h5 : (inner ℂ v f : ℂ) * (ν * inner ℂ v' v') = 0 := by linear_combination h4
      exact (mul_eq_zero.1 h5).resolve_right (mul_ne_zero hν nv')
    rw [hK₁a, h3, zero_smul, add_zero] at h2
    obtain ⟨a, ha⟩ := hker f h2
    rw [← ha, inner_smul_right] at h3
    exact hf.2 (by rw [← ha, (mul_eq_zero.1 h3).resolve_right nv, zero_smul])
  have hres : ν ∈ resolventSet ℂ K₁ := (hK₁c.hasEigenvalue_or_mem_resolventSet hν).resolve_left hne
  have h1 := (resolvent_apply hres v).2
  set χ := resolvent K₁ ν v with hχ
  rw [hK₁a] at h1
  have h2 : (inner ℂ v χ : ℂ) = 0 := by
    have h4 := congrArg (fun g => (inner ℂ v' g : ℂ)) h1
    simp only [inner_sub_right, inner_add_right, inner_smul_right, hv', hc] at h4
    have h5 : (inner ℂ v χ : ℂ) * (ν * inner ℂ v' v') = 0 := by linear_combination -h4
    exact (mul_eq_zero.1 h5).resolve_right (mul_ne_zero hν nv')
  rw [h2, zero_smul, add_zero] at h1
  have h3 : shf K ν χ = -v := by rw [shf_apply, ← h1]; abel
  have h4 : χ ∈ gen K ν := mem_gen.2 ⟨2, by rw [pow_two, mul_apply_eq_comp, h3, map_neg, shf_apply, hv, sub_self, neg_zero]⟩
  rw [hgen] at h4
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h4
  have h5 : shf K ν χ = 0 := by rw [← ha, map_smul, shf_apply, hv, sub_self, smul_zero]
  rw [h5] at h3
  exact hv0 (neg_eq_zero.1 h3.symm)

/-- Powers of an operator minus an invariant projection. -/
lemma pow_sub_proj {N P : L2R →L[ℂ] L2R} (h1 : N * P = P) (h2 : P * N = P) (h3 : P * P = P) (n : ℕ) : (N - P) ^ (n + 1) = N ^ (n + 1) - P := by
  have h4 : ∀ n : ℕ, N ^ n * P = P := fun n => by
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih => rw [pow_succ, mul_assoc, h1, ih]
  induction n with
  | zero => rw [zero_add, pow_one, pow_one]
  | succ n ih => rw [pow_succ, ih, sub_mul, mul_sub, mul_sub, h4, h2, h3, ← pow_succ]; abel

/-- **Uniform decay of powers.** A continuous family of operators on a compact interval for which some power of every member is small has powers with a common bound. -/
theorem pow_bounded {S : ℝ → L2R →L[ℂ] L2R} {a b : ℝ} (hS : ContinuousOn S (Icc a b)) (h : ∀ r ∈ Icc a b, ∃ n : ℕ, 1 ≤ n ∧ ‖S r ^ n‖ < 1 / 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc a b, ∀ m : ℕ, ‖S r ^ m‖ ≤ C := by
  classical
  choose! n hn1 hn2 using h
  obtain ⟨t, ht1, ht2⟩ := isCompact_Icc.elim_nhdsWithin_subcover (fun r => {s | ‖S s ^ n r‖ < 1 / 2}) fun r hr => ((hS r hr).pow (n r)).norm.eventually (gt_mem_nhds (hn2 r hr))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hS
  have hM1 : 1 ≤ max 1 M := le_max_left _ _
  refine ⟨max 1 M ^ ∑ r ∈ t, n r, by positivity, fun r hr m => ?_⟩
  obtain ⟨q, hq, hrq⟩ := mem_iUnion₂.1 (ht2 hr)
  have hrq' : ‖S r ^ n q‖ < 1 / 2 := hrq
  have hnq : 1 ≤ n q := hn1 q (ht1 q hq)
  have e1 : S r ^ m = (S r ^ n q) ^ (m / n q) * S r ^ (m % n q) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have e2 : ‖(S r ^ n q) ^ (m / n q)‖ ≤ 1 := by
    refine (norm_pow_le_pow _ _).trans (le_of_eq ?_)
    rw [max_eq_left (by linarith), one_pow]
  have e3 : ‖S r ^ (m % n q)‖ ≤ max 1 M ^ ∑ r ∈ t, n r := by
    refine (norm_pow_le_pow _ _).trans ?_
    calc max 1 ‖S r‖ ^ (m % n q) ≤ max 1 M ^ (m % n q) := pow_le_pow_left₀ (by positivity) (max_le_max le_rfl (hM r hr)) _
      _ ≤ _ := pow_le_pow_right₀ hM1 ((Nat.mod_lt _ hnq).le.trans (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hq))
  rw [e1]
  calc _ ≤ ‖(S r ^ n q) ^ (m / n q)‖ * ‖S r ^ (m % n q)‖ := norm_mul_le _ _
    _ ≤ 1 * max 1 M ^ ∑ r ∈ t, n r := mul_le_mul e2 e3 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end General

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

open RingLaw FalseVacuum LeeYangCubic CompactSpec FreeEnergy TraceSeq

/-! ### The lowest level dominates for long times -/

section Lowest

variable {κ : ℝ} {l E₀ : ℂ}

/-- The operator `exp (-t H)` of the cubic oscillator on the line `u = x - iκ`. -/
noncomputable abbrev HO (hκ : 0 < κ) (l : ℂ) (t : ℝ) : L2R →L[ℂ] L2R := heatOp (pot_Vk hκ l) t

/-- Eigenvalues of `exp (-t H)` belong to eigenvalues of `H`. -/
lemma eig_level (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) {z : ℂ} {f : L2R} (hz : z ≠ 0) (hf : f ≠ 0) (h : HO hκ l t f = z • f) : ∃ E, LevelOf (Vk κ l) E ∧ z = Complex.exp (-(t * E)) := by
  obtain ⟨μ, ⟨M⟩, -⟩ := exists_levels hκ l ht
  obtain ⟨e, he⟩ := exists_levels_equiv (pot_Vk hκ l) (fun n => pc_Vk κ l n) ht M
  obtain ⟨i, hi⟩ := M.exists_index hz hf h
  have h0 : μ i ≠ 0 := by rw [hi]; exact hz
  refine ⟨(e ⟨i, h0⟩).1, (algMult_pos (finite_rootSpace hκ l _)).1 (Fin.pos (e ⟨i, h0⟩).2), ?_⟩
  rw [he ⟨i, h0⟩, hi]

/-- For a simple lowest eigenvalue the generalized eigenspace of `exp (-t H)` has dimension one. -/
lemma gen_lowest (hκ : 0 < κ) (hS : SimpleLevel (Vk κ l) E₀) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) {t : ℝ} (ht : 0 < t) :
    FiniteDimensional ℂ (gen (HO hκ l t) (Complex.exp (-(t * E₀)))) ∧ Module.finrank ℂ (gen (HO hκ l t) (Complex.exp (-(t * E₀)))) = 1 := by
  obtain ⟨μ, ⟨M⟩, -⟩ := exists_levels hκ l ht
  obtain ⟨e, he⟩ := exists_levels_equiv (pot_Vk hκ l) (fun n => pc_Vk κ l n) ht M
  refine MatApprox.finrank_gen (Complex.exp_ne_zero _) 1 _ μ ⟨M⟩ ?_
  have h1 : algMult (Vk κ l) E₀ = 1 := algMult_one.2 hS
  obtain ⟨p₀, hp₀, hp₁⟩ : ∃ p₀ : Σ E : ℂ, Fin (algMult (Vk κ l) E), p₀.1 = E₀ ∧ ∀ p : Σ E : ℂ, Fin (algMult (Vk κ l) E), p.1 = E₀ → p = p₀ := by
    refine ⟨⟨E₀, ⟨0, by rw [h1]; exact one_pos⟩⟩, rfl, ?_⟩
    rintro ⟨E, k⟩ hE
    have hE' : E = E₀ := hE
    subst hE'
    have h2 := k.isLt
    have h3 : k = ⟨0, by rw [h1]; exact one_pos⟩ := Fin.ext (by change (k : ℕ) = 0; omega)
    rw [h3]
  rw [Set.ncard_eq_one]
  refine ⟨(e.symm p₀).1, Set.ext fun i => ?_⟩
  rw [Set.mem_singleton_iff]
  constructor
  · intro hi
    have hi' : μ i = Complex.exp (-(t * E₀)) := hi
    have h0 : μ i ≠ 0 := by rw [hi']; exact Complex.exp_ne_zero _
    have h2 := he ⟨i, h0⟩
    have h3 : (e ⟨i, h0⟩).1 = E₀ := by
      by_contra hne
      have h4 := hL _ ((algMult_pos (finite_rootSpace hκ l _)).1 (Fin.pos (e ⟨i, h0⟩).2)) hne
      have h5 := congrArg norm (h2.trans hi')
      rw [norm_cexp_mul, norm_cexp_mul, Real.exp_eq_exp] at h5
      nlinarith
    have h4 := hp₁ _ h3
    rw [← h4, Equiv.symm_apply_apply]
  · rintro rfl
    have h2 := he (e.symm p₀)
    rw [Equiv.apply_symm_apply, hp₀] at h2
    exact h2.symm

/-- **The gap.** The real parts of the other eigenvalues do not come arbitrarily close to that of a lowest one. -/
theorem exists_gap (hκ : 0 < κ) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) : ∃ δ : ℝ, 0 < δ ∧ ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re + δ < E.re := by
  classical
  have h1 := (trace_bound_line hκ l (pot_Vk hκ l).low one_pos).1.tendsto_cofinite_zero
  have h2 : {p : Σ E : ℂ, Fin (algMult (Vk κ l) E) | ¬ ‖Complex.exp (-(((1 : ℝ) : ℂ) * p.1))‖ < Real.exp (-(E₀.re + 1))}.Finite := h1.eventually (gt_mem_nhds (Real.exp_pos _))
  -- finitely many levels
  have h3 : ∀ s : Finset (Σ E : ℂ, Fin (algMult (Vk κ l) E)), ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ p ∈ s, p.1 ≠ E₀ → E₀.re + δ < p.1.re := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, le_rfl, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | insert q s _ ih =>
      obtain ⟨δ, a1, a2, a3⟩ := ih
      by_cases hq : q.1 = E₀
      · refine ⟨δ, a1, a2, fun p hp hne => ?_⟩
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact absurd hq hne
        · exact a3 p hp hne
      · have h4 := hL q.1 ((algMult_pos (finite_rootSpace hκ l _)).1 (Fin.pos q.2)) hq
        refine ⟨min δ ((q.1.re - E₀.re) / 2), lt_min a1 (by linarith), (min_le_left _ _).trans a2, fun p hp hne => ?_⟩
        rcases Finset.mem_insert.1 hp with rfl | hp
        · have := min_le_right δ ((p.1.re - E₀.re) / 2); linarith
        · have := min_le_left δ ((q.1.re - E₀.re) / 2); have := a3 p hp hne; linarith
  obtain ⟨δ, a1, a2, a3⟩ := h3 h2.toFinset
  refine ⟨δ, a1, fun E hE hne => ?_⟩
  have h5 : 0 < algMult (Vk κ l) E := (algMult_pos (finite_rootSpace hκ l E)).2 hE
  by_cases h6 : ‖Complex.exp (-(((1 : ℝ) : ℂ) * E))‖ < Real.exp (-(E₀.re + 1))
  · rw [norm_cexp_mul, Real.exp_lt_exp] at h6; linarith
  · exact a3 ⟨E, ⟨0, h5⟩⟩ (h2.mem_toFinset.2 h6) hne

variable {ψ : ℝ → ℂ}

/-- What is needed of the eigenfunction `ψ` of the lowest level: `v` is the vector of `ψ`, and `v'` that of its complex conjugate, so that `⟨v', f⟩ = ∫ ψ f`. -/
theorem lowest_vectors (hκ : 0 < κ) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) : ∃ (n1 : ∀ n, Nic n ψ) (n2 : ∀ n, Nic n fun x => conj (ψ x)), vec (n1 4) ≠ 0 ∧ vec (n2 4) ≠ 0 ∧
    (∀ t : ℝ, 0 < t → HO hκ l t (vec (n1 4)) = Complex.exp (-(t * E₀)) • vec (n1 4)) ∧ ∀ t : ℝ, 0 < t → ∀ f, (inner ℂ (vec (n2 4)) (HO hκ l t f) : ℂ) = Complex.exp (-(t * E₀)) * inner ℂ (vec (n2 4)) f := by
  have h := pot_Vk hκ l
  have hV : ∀ n, Pc n (Vk κ l) := fun n => pc_Vk κ l n
  obtain ⟨-, n1, o1⟩ := hψ.nice h hV small_zero fun n => Nic.zero n
  obtain ⟨-, n2, o2⟩ := hψ.conj.nice h.conj (fun n => pc_conj (hV n)) small_zero fun n => Nic.zero n
  have o1' : ∀ x, Hop (Vk κ l) ψ x = E₀ * ψ x := fun x => by rw [o1 x]; simp
  have o2' : ∀ x, Hop (fun x => conj (Vk κ l x)) (fun x => conj (ψ x)) x = conj E₀ * conj (ψ x) := fun x => by rw [o2 x]; simp
  refine ⟨n1, n2, fun h0 => hψ0 (vec_eq_zero _ h0), fun h0 => hψ0 (funext fun x => ?_), fun t ht => heatOp_eigen h hV n1 o1' ht, fun t ht f => ?_⟩
  · have h1 := congrFun (vec_eq_zero _ h0) x
    simpa using h1
  · have h1 := heatOp_eigen h.conj (fun n => pc_conj (hV n)) n2 o2' ht
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_heatOp h ht, h1, inner_smul_left, ← Complex.exp_conj]
    congr 2; simp

/-- The bilinear form as an integral. -/
lemma inner_conj_vec (n2 : ∀ n, Nic n fun x => conj (ψ x)) (f : L2R) : (inner ℂ (vec (n2 4)) f : ℂ) = ∫ x, ψ x * f x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [vec_ae (n2 4)] with x hx
  rw [hx, RCLike.inner_apply, Complex.conj_conj, mul_comm]

/-- **`(ψ₀, ψ₀) ≠ 0`**, because the lowest eigenvalue is simple. -/
theorem lowest_pairing (hκ : 0 < κ) (hS : SimpleLevel (Vk κ l) E₀) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) :
    (∀ t : ℝ, 0 < t → ∀ (n1 : Nic 4 ψ), gen (HO hκ l t) (Complex.exp (-(t * E₀))) = ℂ ∙ vec n1) ∧ ∫ x, ψ x * ψ x ≠ 0 := by
  obtain ⟨n1, n2, hv0, hv0', e1, e2⟩ := lowest_vectors hκ hψ0 hψ
  have hgen : ∀ t : ℝ, 0 < t → ∀ (n1 : Nic 4 ψ), gen (HO hκ l t) (Complex.exp (-(t * E₀))) = ℂ ∙ vec n1 := fun t ht n3 => by
    obtain ⟨hf, h1⟩ := gen_lowest hκ hS hL ht
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact mem_gen.2 ⟨1, by rw [pow_one, shf_apply]; exact sub_eq_zero.2 (e1 t ht)⟩
    · rw [h1]; exact finrank_span_singleton hv0
  refine ⟨hgen, ?_⟩
  obtain ⟨μ, ⟨M⟩, -⟩ := exists_levels hκ l one_pos
  have h1 := pairing_ne_zero M.compact (Complex.exp_ne_zero _) hv0 hv0' (e1 1 one_pos) (e2 1 one_pos) (hgen 1 one_pos (n1 4))
  rw [inner_conj_vec n2] at h1
  have h2 : ∫ x, ψ x * vec (n1 4) x = ∫ x, ψ x * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [vec_ae (n1 4)] with x hx
    rw [hx]
  rwa [h2] at h1

end Lowest

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

open RingLaw FalseVacuum LeeYangCubic CompactSpec FreeEnergy TraceSeq

/-! ### `exp (t E₀) exp (-t H)` converges to the projection on the lowest level -/

section Proj

variable {κ : ℝ} {l E₀ : ℂ} {ψ : ℝ → ℂ}

lemma clm_smul_pow (c : ℂ) (A : L2R →L[ℂ] L2R) (m : ℕ) : (c • A) ^ m = c ^ m • A ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_smul]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    refine ContinuousLinearMap.ext fun f => ?_
    rw [mul_apply_eq_comp]
    change c ^ m • (A ^ m) (c • A f) = (c ^ m * c) • (A ^ m * A) f
    rw [map_smul, smul_smul, mul_apply_eq_comp]

/-- The projection `f ↦ (ψ, f) ψ/(ψ, ψ)`; `v` is the vector of `ψ`, and `v'` that of the complex conjugate of `ψ`. -/
noncomputable def lowProj (v v' : L2R) : L2R →L[ℂ] L2R := (innerSL ℂ v').smulRight ((inner ℂ v' v : ℂ)⁻¹ • v)

lemma lowProj_apply (v v' f : L2R) : lowProj v v' f = (inner ℂ v' f : ℂ) • (inner ℂ v' v : ℂ)⁻¹ • v := rfl

/-- The operator `exp (t E₀) exp (-t H)`. -/
noncomputable abbrev NO (hκ : 0 < κ) (l E₀ : ℂ) (t : ℝ) : L2R →L[ℂ] L2R := Complex.exp (t * E₀) • HO hκ l t

lemma cexp_mul_neg (t : ℝ) (E : ℂ) : Complex.exp (t * E) * Complex.exp (-(t * E)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

lemma pairing_vec (n1 : Nic 4 ψ) (n2 : ∀ n, Nic n fun x => conj (ψ x)) : (inner ℂ (vec (n2 4)) (vec n1) : ℂ) = ∫ x, ψ x * ψ x := by
  rw [inner_conj_vec n2]
  refine integral_congr_ae ?_
  filter_upwards [vec_ae n1] with x hx
  rw [hx]

/-- The projection commutes with the operators. -/
lemma lowProj_rel (hκ : 0 < κ) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) (hp : ∫ x, ψ x * ψ x ≠ 0) (n1 : Nic 4 ψ) (n2 : Nic 4 fun x => conj (ψ x)) :
    (∀ t : ℝ, 0 < t → NO hκ l E₀ t * lowProj (vec n1) (vec n2) = lowProj (vec n1) (vec n2)) ∧ (∀ t : ℝ, 0 < t → lowProj (vec n1) (vec n2) * NO hκ l E₀ t = lowProj (vec n1) (vec n2)) ∧
      lowProj (vec n1) (vec n2) * lowProj (vec n1) (vec n2) = lowProj (vec n1) (vec n2) ∧ ∀ t : ℝ, 0 < t → ∀ f, (inner ℂ (vec n2) (NO hκ l E₀ t f) : ℂ) = inner ℂ (vec n2) f := by
  obtain ⟨n1', n2', -, -, e1, e2⟩ := lowest_vectors hκ hψ0 hψ
  have hc : (inner ℂ (vec n2) (vec n1) : ℂ) ≠ 0 := by rw [pairing_vec n1 n2']; exact hp
  have e3 : ∀ t : ℝ, 0 < t → ∀ f, (inner ℂ (vec n2) (NO hκ l E₀ t f) : ℂ) = inner ℂ (vec n2) f := fun t ht f => by
    change (inner ℂ (vec n2) (Complex.exp (t * E₀) • HO hκ l t f) : ℂ) = _
    rw [inner_smul_right, e2 t ht f, ← mul_assoc, cexp_mul_neg, one_mul]
  refine ⟨fun t ht => ContinuousLinearMap.ext fun f => ?_, fun t ht => ContinuousLinearMap.ext fun f => ?_, ContinuousLinearMap.ext fun f => ?_, e3⟩
  · rw [mul_apply_eq_comp, lowProj_apply, map_smul, map_smul]
    change _ • _ • (Complex.exp (t * E₀) • HO hκ l t (vec n1)) = _
    rw [e1 t ht, smul_smul (Complex.exp (t * E₀)), cexp_mul_neg, one_smul]
  · rw [mul_apply_eq_comp, lowProj_apply, lowProj_apply, e3 t ht]
  · rw [mul_apply_eq_comp, lowProj_apply (f := lowProj _ _ f), lowProj_apply, inner_smul_right, inner_smul_right, inv_mul_cancel₀ hc, mul_one]

/-- **Decay to the projection**: for times `r` between one and two and all powers. -/
theorem pow_decay_proj (hκ : 0 < κ) (hS : SimpleLevel (Vk κ l) E₀) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) (n1 : Nic 4 ψ) (n2 : Nic 4 fun x => conj (ψ x))
    {δ : ℝ} (hδ : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re + δ < E.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc (1 : ℝ) 2, ∀ m : ℕ, ‖(NO hκ l E₀ r - lowProj (vec n1) (vec n2)) ^ m‖ ≤ C * Real.exp (-(δ * (r * m))) := by
  obtain ⟨hgen, hp⟩ := lowest_pairing hκ hS hL hψ0 hψ
  obtain ⟨p1, p2, p3, p4⟩ := lowProj_rel hκ hψ0 hψ hp n1 n2
  obtain ⟨-, n2', -, -, -, -⟩ := lowest_vectors hκ hψ0 hψ
  have hc : (inner ℂ (vec n2) (vec n1) : ℂ) ≠ 0 := by rw [pairing_vec n1 n2']; exact hp
  set P := lowProj (vec n1) (vec n2) with hP
  have hcont : ContinuousOn (fun r : ℝ => ((Real.exp (δ * r) : ℝ) : ℂ) • (NO hκ l E₀ r - P)) (Icc 1 2) := by
    have h1 := continuousOn_heatOp (pot_Vk hκ l) (T := 2) two_pos
    rw [div_self two_ne_zero] at h1
    have h2 : Continuous fun r : ℝ => ((Real.exp (δ * r) : ℝ) : ℂ) := by fun_prop
    have h3 : Continuous fun r : ℝ => Complex.exp (r * E₀) := by fun_prop
    exact h2.continuousOn.smul ((h3.continuousOn.smul h1).sub continuousOn_const)
  obtain ⟨C, hC, hb⟩ := pow_bounded hcont fun r hr => by
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr.1
    obtain ⟨μ, ⟨M⟩, -⟩ := exists_levels hκ l hr0
    refine power_small ((((M.compact.smul (Complex.exp (r * E₀))).sub (compact_smulRight _ _))).smul (((Real.exp (δ * r) : ℝ) : ℂ))) fun ζ f hζ hf hζf => ?_
    have he0 : ((Real.exp (δ * r) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    -- the eigenvalue without the factor
    obtain ⟨ζ', hζ'⟩ : ∃ ζ' : ℂ, ζ = ((Real.exp (δ * r) : ℝ) : ℂ) * ζ' := ⟨(((Real.exp (δ * r) : ℝ) : ℂ))⁻¹ * ζ, by rw [← mul_assoc, mul_inv_cancel₀ he0, one_mul]⟩
    have hζ'0 : ζ' ≠ 0 := fun h0 => hζ (by rw [hζ', h0, mul_zero])
    have h1 : NO hκ l E₀ r f - P f = ζ' • f := by
      have h2 : ((Real.exp (δ * r) : ℝ) : ℂ) • (NO hκ l E₀ r f - P f) = ζ • f := hζf
      rw [hζ', mul_smul] at h2
      exact smul_right_injective L2R he0 h2
    have h2 : (inner ℂ (vec n2) f : ℂ) = 0 := by
      have h3 := congrArg (fun g => (inner ℂ (vec n2) g : ℂ)) h1
      simp only [inner_sub_right, inner_smul_right, p4 r hr0, hP, lowProj_apply, inv_mul_cancel₀ hc, mul_one, sub_self] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left hζ'0
    have h3 : P f = 0 := by rw [hP, lowProj_apply, h2, zero_smul]
    rw [h3, sub_zero] at h1
    have h4 : HO hκ l r f = (Complex.exp (-(r * E₀)) * ζ') • f := by
      rw [mul_smul, ← h1]
      change _ = Complex.exp (-(r * E₀)) • Complex.exp (r * E₀) • HO hκ l r f
      rw [smul_smul, mul_comm, cexp_mul_neg, one_smul]
    obtain ⟨E, hE, h5⟩ := eig_level hκ hr0 (mul_ne_zero (Complex.exp_ne_zero _) hζ'0) hf h4
    by_cases hEE : E = E₀
    · -- the lowest level itself
      exfalso
      rw [hEE] at h5
      rw [h5] at h4
      have h6 : f ∈ gen (HO hκ l r) (Complex.exp (-(r * E₀))) := mem_gen.2 ⟨1, by rw [pow_one, shf_apply]; exact sub_eq_zero.2 h4⟩
      rw [hgen r hr0 n1] at h6
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h6
      rw [← ha, inner_smul_right] at h2
      exact hf (by rw [← ha, (mul_eq_zero.1 h2).resolve_right hc, zero_smul])
    · have h6 := congrArg norm h5
      rw [norm_mul, norm_cexp_mul, norm_cexp_mul] at h6
      have h7 : ‖ζ'‖ = Real.exp (r * E₀.re - r * E.re) := by
        rw [show r * E₀.re - r * E.re = r * E₀.re + -(r * E.re) by ring, Real.exp_add, ← h6, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [hζ', norm_mul, h7, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_lt_one_iff]
      have h8 := hδ E hE hEE
      nlinarith
  refine ⟨C, hC, fun r hr m => ?_⟩
  have h1 := hb r hr m
  rw [clm_smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul] at h1
  have h2 : Real.exp (-(δ * (r * m))) * Real.exp (m * (δ * r)) = 1 := by rw [← Real.exp_add, show -(δ * (r * m)) + m * (δ * r) = 0 by ring, Real.exp_zero]
  calc ‖(NO hκ l E₀ r - P) ^ m‖ = Real.exp (-(δ * (r * m))) * (Real.exp (m * (δ * r)) * ‖(NO hκ l E₀ r - P) ^ m‖) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ Real.exp (-(δ * (r * m))) * C := by gcongr
    _ = _ := mul_comm _ _

/-- A time `t ≥ 1` is `2^j r` with `r` between one and two. -/
lemma dyadic_time {t : ℝ} (ht : 1 ≤ t) : ∃ (j : ℕ) (r : ℝ), r ∈ Icc (1 : ℝ) 2 ∧ r = t / 2 ^ j ∧ r * ((2 ^ j : ℕ) : ℝ) = t := by
  obtain ⟨j, h1, h2⟩ := exists_nat_pow_near ht one_lt_two
  have h0 : (0 : ℝ) < 2 ^ j := by positivity
  refine ⟨j, t / 2 ^ j, ⟨by rw [le_div_iff₀ h0, one_mul]; exact h1, by rw [div_le_iff₀ h0, ← pow_succ']; exact h2.le⟩, rfl, by push_cast; field_simp⟩

lemma NO_pow (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) (j : ℕ) {r : ℝ} (hr : r = t / 2 ^ j) (hr2 : r * ((2 ^ j : ℕ) : ℝ) = t) : NO hκ l E₀ t = NO hκ l E₀ r ^ 2 ^ j := by
  have h3 := heatOp_pow (pot_Vk hκ l) ht 0 j
  rw [zero_add, pow_zero, div_one, ← hr] at h3
  rw [clm_smul_pow, ← Complex.exp_nat_mul]
  change Complex.exp (t * E₀) • heatOp (pot_Vk hκ l) t = _
  rw [← h3]
  congr 2
  rw [← hr2]; push_cast; ring

/-- **`exp (t E₀) exp (-t H)` converges to the projection**, with every rate `δ` smaller than the gap. -/
theorem decay_to_proj (hκ : 0 < κ) (hS : SimpleLevel (Vk κ l) E₀) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) (n1 : Nic 4 ψ) (n2 : Nic 4 fun x => conj (ψ x))
    {δ : ℝ} (hδ : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re + δ < E.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ‖NO hκ l E₀ t - lowProj (vec n1) (vec n2)‖ ≤ C * Real.exp (-(δ * t)) := by
  obtain ⟨-, hp⟩ := lowest_pairing hκ hS hL hψ0 hψ
  obtain ⟨p1, p2, p3, -⟩ := lowProj_rel hκ hψ0 hψ hp n1 n2
  obtain ⟨C, hC, h1⟩ := pow_decay_proj hκ hS hL hψ0 hψ n1 n2 hδ
  refine ⟨C, hC, fun t ht => ?_⟩
  obtain ⟨j, r, hr, hr1, hr2⟩ := dyadic_time ht
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr.1
  have h2 := h1 r hr (2 ^ j)
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ j = n + 1 := ⟨2 ^ j - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  rw [hr2, hn, pow_sub_proj (p1 r hr0) (p2 r hr0) p3, ← hn, ← NO_pow hκ (by linarith) j hr1 hr2] at h2
  exact h2

/-- **The partition function of a long system.** `exp (T E₀) Z_T → 1`. -/
theorem tendsto_partZ_lowest (hκ : 0 < κ) (hS : SimpleLevel (Vk κ l) E₀) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) : Tendsto (fun T : ℝ => Complex.exp (T * E₀) * partZ T l) atTop (𝓝 1) := by
  classical
  obtain ⟨δ, hδ0, hδ⟩ := exists_gap hκ hL
  have h1 : algMult (Vk κ l) E₀ = 1 := algMult_one.2 hS
  obtain ⟨p₀, hp₀, hp₁⟩ : ∃ p₀ : Σ E : ℂ, Fin (algMult (Vk κ l) E), p₀.1 = E₀ ∧ ∀ p : Σ E : ℂ, Fin (algMult (Vk κ l) E), p.1 = E₀ → p = p₀ := by
    refine ⟨⟨E₀, ⟨0, by rw [h1]; exact one_pos⟩⟩, rfl, ?_⟩
    rintro ⟨E, k⟩ hE
    have hE' : E = E₀ := hE
    subst hE'
    have h2 := k.isLt
    have h3 : k = ⟨0, by rw [h1]; exact one_pos⟩ := Fin.ext (by change (k : ℕ) = 0; omega)
    rw [h3]
  have hs := (trace_bound_line hκ l (pot_Vk hκ l).low one_pos).1
  set Q := ∑' p : Σ E : ℂ, Fin (algMult (Vk κ l) E), ‖Complex.exp (-(((1 : ℝ) : ℂ) * p.1))‖ with hQ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun T : ℝ => Real.exp (-(T - 1) * δ) * Real.exp E₀.re * Q) atTop (𝓝 0) := by
    have h3 : Tendsto (fun T : ℝ => -(T - 1) * δ) atTop atBot := by
      have h4 : Tendsto (fun T : ℝ => (T - 1) * δ) atTop atTop := (tendsto_atTop_add_const_right atTop (-1) tendsto_id).atTop_mul_const hδ0
      refine (tendsto_neg_atTop_atBot.comp h4).congr fun T => ?_
      rw [Function.comp_apply]; ring
    have h4 := ((Real.tendsto_exp_atBot.comp h3).mul_const (Real.exp E₀.re)).mul_const Q
    rwa [zero_mul, zero_mul] at h4
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ h2
  filter_upwards [eventually_ge_atTop 1] with T hT
  have h3 := ((trace_formula_line hκ l (T := T) (by linarith)).mul_left (Complex.exp (T * E₀))).sub (hasSum_ite_eq p₀ (1 : ℂ))
  rw [← h3.tsum_eq]
  refine tsum_of_norm_bounded (hs.hasSum.mul_left (Real.exp (-(T - 1) * δ) * Real.exp E₀.re)) fun p => ?_
  by_cases hp : p = p₀
  · rw [ite_eq_left hp, hp, hp₀, cexp_mul_neg, sub_self, norm_zero]; positivity
  · have hne : p.1 ≠ E₀ := fun h4 => hp (hp₁ p h4)
    have h4 := hδ p.1 ((algMult_pos (finite_rootSpace hκ l _)).1 (Fin.pos p.2)) hne
    rw [ite_eq_right hp, sub_zero, norm_mul, norm_cexp_mul, norm_cexp_mul, Complex.norm_exp, Complex.re_ofReal_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith

end Proj

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

open RingLaw FalseVacuum LeeYangCubic CompactSpec FreeEnergy TraceSeq

/-! ### Correlation functions of a long system -/

section Position

/-- The position `u = x - iκ` on the line. -/
noncomputable def pos (κ : ℝ) (x : ℝ) : ℂ := (x : ℂ) - κ * Complex.I

lemma continuous_pos (κ : ℝ) : Continuous (pos κ) := by unfold pos; fun_prop

lemma norm_pos_le (κ : ℝ) (x : ℝ) : ‖pos κ x‖ ≤ (1 + |κ|) * om x := by
  have h1 : ‖pos κ x‖ ≤ |x| + |κ| := by
    unfold pos
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |x| ≤ om x := by unfold om; nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
  have h3 := one_le_om x
  have h4 := abs_nonneg κ
  nlinarith

lemma pc_pos (κ : ℝ) (n : ℕ) : Pc n (pos κ) := by
  have h1 : pos κ = fun x : ℝ => (x : ℂ) + -(κ * Complex.I) := funext fun x => by rw [pos, sub_eq_add_neg]
  rw [h1]; exact (Pc.id n).add (Pc.const n _)

/-- **The operator `exp (-t H) u`**, with the convention zero for `t ≤ 0`. It is the bounded operator with `f ↦ exp (-t H) (u f)` for all `f` for which `u f` is square integrable (`heatU_apply`). -/
noncomputable def heatU {κ : ℝ} (hκ : 0 < κ) (l : ℂ) (t : ℝ) : L2R →L[ℂ] L2R := if ht : 0 < t then heatMul (pot_Vk hκ l) (continuous_pos κ) (norm_pos_le κ) ht else 0

lemma heatU_eq {κ : ℝ} (hκ : 0 < κ) (l : ℂ) {t : ℝ} (ht : 0 < t) : heatU hκ l t = heatMul (pot_Vk hκ l) (continuous_pos κ) (norm_pos_le κ) ht := by rw [heatU, dite_eq_left ht]

theorem heatU_apply {κ : ℝ} (hκ : 0 < κ) (l : ℂ) {t : ℝ} (ht : 0 < t) {f g : L2R} (hfg : ∀ᵐ x, g x = pos κ x * f x) : heatU hκ l t f = HO hκ l t g := by
  rw [heatU_eq hκ l ht]; exact heatMul_apply _ _ _ ht hfg

end Position

section Correlations

variable {κ : ℝ} {l E₀ : ℂ} {ψ : ℝ → ℂ} {ι : Type} (b : HilbertBasis ι ℂ L2R)

omit b in
lemma clm_smul_mul (c d : ℂ) (A B : L2R →L[ℂ] L2R) : (c • A) * (d • B) = (c * d) • (A * B) := ContinuousLinearMap.ext fun f => by
  rw [mul_apply_eq_comp]
  change c • A (d • B f) = (c * d) • A (B f)
  rw [map_smul, smul_smul]

lemma hs_smul (c : ℂ) (A : L2R →L[ℂ] L2R) : hs b (c • A) = ‖c‖ₑ ^ 2 * hs b A := by
  unfold hs
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  change ‖c • A (b i)‖ₑ ^ 2 = _
  rw [eNorm_smul, mul_pow]

/-- Half of the time. -/
lemma heatU_half (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) : heatU hκ l t = HO hκ l (t / 2) * heatU hκ l (t / 2) := by
  have ht2 : 0 < t / 2 := by positivity
  rw [heatU_eq hκ l ht, heatU_eq hκ l ht2, heatMul_pow (pot_Vk hκ l) (continuous_pos κ) (norm_pos_le κ) ht 1 ht2 (by rw [pow_one])]
  norm_num
  rfl

/-- The normalized operators `exp (t E₀) exp (-t H) m` have Hilbert-Schmidt norms with a common bound for `t ≥ 1`. -/
theorem hs_heatMul_norm {m : ℝ → ℂ} {Cm : ℝ} (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ Cm * om x) (hκ : 0 < κ) (hS : SimpleLevel (Vk κ l) E₀) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) :
    ∃ Q : ℝ≥0∞, Q ≠ ∞ ∧ ∀ (t : ℝ) (_ : 1 ≤ t) (ht0 : 0 < t), hs b (Complex.exp (t * E₀) • heatMul (pot_Vk hκ l) hm hb ht0) ≤ Q := by
  obtain ⟨n1, n2, -, -, -, -⟩ := lowest_vectors hκ hψ0 hψ
  obtain ⟨-, hp⟩ := lowest_pairing hκ hS hL hψ0 hψ
  obtain ⟨p1, p2, p3, -⟩ := lowProj_rel hκ hψ0 hψ hp (n1 4) (n2 4)
  obtain ⟨C, hC, h1⟩ := pow_decay_proj hκ hS hL hψ0 hψ (n1 4) (n2 4) (δ := 0) (by simpa using hL)
  obtain ⟨Q, hQ, h2⟩ := hs_heatMul (pot_Vk hκ l) hm hb (T := 2) two_pos
  set P := lowProj (vec (n1 4)) (vec (n2 4)) with hP
  -- the powers of the normalized operators
  have h3 : ∀ r ∈ Icc (1 : ℝ) 2, ∀ m : ℕ, ‖NO hκ l E₀ r ^ m‖ ≤ 1 + C + ‖P‖ := fun r hr m => by
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr.1
    cases m with
    | zero => rw [pow_zero]; have := ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := L2R); have h4 : ‖(1 : L2R →L[ℂ] L2R)‖ ≤ 1 := this; have := norm_nonneg P; linarith
    | succ m =>
      have h4 := h1 r hr (m + 1)
      rw [pow_sub_proj (p1 r hr0) (p2 r hr0) p3, zero_mul, neg_zero, Real.exp_zero, mul_one] at h4
      have h5 : NO hκ l E₀ r ^ (m + 1) = (NO hκ l E₀ r ^ (m + 1) - P) + P := by abel
      rw [h5]
      refine (norm_add_le _ _).trans ?_
      linarith
  refine ⟨ENNReal.ofReal (1 + C + ‖P‖) ^ 2 * (ENNReal.ofReal (Real.exp (2 * |E₀.re|)) ^ 2 * Q), ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hQ), fun t ht ht0 => ?_⟩
  obtain ⟨j, r, hr, hr1, hr2⟩ := dyadic_time ht
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr.1
  have h4 : Complex.exp (t * E₀) • heatMul (pot_Vk hκ l) hm hb ht0 = NO hκ l E₀ r ^ (2 ^ j - 1) * (Complex.exp (r * E₀) • heatMul (pot_Vk hκ l) hm hb hr0) := by
    rw [heatMul_pow (pot_Vk hκ l) hm hb ht0 j hr0 hr1, clm_smul_pow, clm_smul_mul, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, ← Complex.exp_nat_mul]
    congr 2
    rw [← hr2]; push_cast; ring
  rw [h4]
  refine (hs_mul_left b _ _).trans (mul_le_mul' ?_ ?_)
  · refine pow_le_pow_left' ?_ 2
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h3 r hr _)
  · rw [hs_smul]
    refine mul_le_mul' (pow_le_pow_left' ?_ 2) ?_
    · rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Complex.norm_exp, Complex.re_ofReal_mul]
      refine Real.exp_le_exp.2 ?_
      calc r * E₀.re ≤ r * |E₀.re| := by gcongr; exact le_abs_self _
        _ ≤ 2 * |E₀.re| := by gcongr; exact hr.2
    · exact h2 b r hr0 (by linarith [hr.1]) hr.2

/-- The same for `u`. -/
theorem hs_heatU (hκ : 0 < κ) (hS : SimpleLevel (Vk κ l) E₀) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) :
    ∃ Q : ℝ≥0∞, Q ≠ ∞ ∧ ∀ t : ℝ, 1 ≤ t → hs b (Complex.exp (t * E₀) • heatU hκ l t) ≤ Q := by
  obtain ⟨Q, hQ, h1⟩ := hs_heatMul_norm b (continuous_pos κ) (norm_pos_le κ) hκ hS hL hψ0 hψ
  refine ⟨Q, hQ, fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  rw [heatU_eq hκ l ht0]; exact h1 t ht ht0

/-- The same without a function. -/
theorem hs_NO (hκ : 0 < κ) (hS : SimpleLevel (Vk κ l) E₀) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) :
    ∃ Q : ℝ≥0∞, Q ≠ ∞ ∧ ∀ t : ℝ, 1 ≤ t → hs b (NO hκ l E₀ t) ≤ Q := by
  obtain ⟨Q, hQ, h1⟩ := hs_heatMul_norm b (m := fun _ => 1) (Cm := 1) continuous_const (fun x => by rw [norm_one, one_mul]; exact one_le_om x) hκ hS hL hψ0 hψ
  refine ⟨Q, hQ, fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have h2 := h1 t ht ht0
  have h3 : heatMul (pot_Vk hκ l) (m := fun _ => 1) (Cm := 1) continuous_const (fun x => by rw [norm_one, one_mul]; exact one_le_om x) ht0 = HO hκ l t :=
    ContinuousLinearMap.ext fun f => heatMul_apply _ _ _ ht0 (Eventually.of_forall fun x => (one_mul _).symm)
  rwa [h3] at h2

end Correlations

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

open RingLaw FalseVacuum LeeYangCubic CompactSpec FreeEnergy TraceSeq

/-! ### The limit of a long system, Eq. (3.7) -/

section Limit

variable {κ : ℝ} {l E₀ : ℂ} {ψ : ℝ → ℂ} {ι : Type} (b : HilbertBasis ι ℂ L2R)

/-- The function `u ψ`. -/
lemma nic_pos {n : ℕ} (n1 : Nic n ψ) : Nic n fun x => pos κ x * ψ x := Nic.mul (pc_pos κ n) n1

/-- The matrix element `(ψ₀, u exp (-τ H) u ψ₀)`. -/
noncomputable def matEl (hκ : 0 < κ) (l : ℂ) (τ : ℝ) (n1 : Nic 4 ψ) : ℂ := ∫ x, ψ x * (pos κ x * HO hκ l τ (vec (nic_pos (κ := κ) n1)) x)

/-- A scalar product with `u`. -/
lemma pairing_heatU (hκ : 0 < κ) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) (n2 : ∀ n, Nic n fun x => conj (ψ x)) {t : ℝ} (ht : 0 < t) (f : L2R) :
    (inner ℂ (vec (n2 4)) (Complex.exp (t * E₀) • heatU hκ l t f) : ℂ) = ∫ x, ψ x * (pos κ x * f x) := by
  obtain ⟨-, n2', -, -, -, -⟩ := lowest_vectors hκ hψ0 hψ
  -- the left eigenvector
  have h := pot_Vk hκ l
  have hV : ∀ n, Pc n (Vk κ l) := fun n => pc_Vk κ l n
  have o2 := (hψ.conj.nice h.conj (fun n => pc_conj (hV n)) small_zero fun n => Nic.zero n).2.2
  have o2' : ∀ x, Hop (fun x => conj (Vk κ l x)) (fun x => conj (ψ x)) x = conj E₀ * conj (ψ x) := fun x => by rw [o2 x]; simp
  have h1 := heatOp_eigen h.conj (fun n => pc_conj (hV n)) n2 o2' ht
  have h2 : ∀ᵐ x, ContinuousLinearMap.adjoint (heatU hκ l t) (vec (n2 4)) x = conj (pos κ x) * (conj (Complex.exp (-(t * E₀))) * conj (ψ x)) := by
    rw [heatU_eq hκ l ht]
    filter_upwards [heatMul_adjoint (pot_Vk hκ l) (continuous_pos κ) (norm_pos_le κ) ht (vec (n2 4)), vec_ae (n2 4), Lp.coeFn_smul (Complex.exp (-(t * conj E₀))) (vec (n2 4))] with x e1 e2 e3
    rw [e1, h1, e3, Pi.smul_apply, e2, smul_eq_mul, ← Complex.exp_conj]
    congr 3; simp
  rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h2] with x hx
  rw [hx, RCLike.inner_apply, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj, Complex.conj_conj]
  calc Complex.exp (t * E₀) * (f x * (pos κ x * (Complex.exp (-(t * E₀)) * ψ x))) = (Complex.exp (t * E₀) * Complex.exp (-(t * E₀))) * (ψ x * (pos κ x * f x)) := by ring
    _ = _ := by rw [cexp_mul_neg, one_mul]

/-- **The trace with a fixed second factor.** For a bounded operator `X` with a finite Hilbert-Schmidt norm the traces of `exp (s E₀) exp (-s H) u X` converge to `(ψ₀, u X ψ₀)/(ψ₀, ψ₀)`. -/
theorem tendsto_trace (hκ : 0 < κ) (hS : SimpleLevel (Vk κ l) E₀) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) (n1 : Nic 4 ψ)
    {X : L2R →L[ℂ] L2R} (hX : hs b X ≠ ∞) : Tendsto (fun s : ℝ => ∑' i, (inner ℂ (b i) (((Complex.exp (s * E₀) • heatU hκ l s) * X) (b i)) : ℂ)) atTop
      (𝓝 ((∫ x, ψ x * (pos κ x * X (vec n1) x)) / ∫ x, ψ x * ψ x)) := by
  obtain ⟨-, n2, -, -, -, -⟩ := lowest_vectors hκ hψ0 hψ
  obtain ⟨-, hp⟩ := lowest_pairing hκ hS hL hψ0 hψ
  obtain ⟨δ, hδ0, hδ⟩ := exists_gap hκ hL
  obtain ⟨C, hC, h1⟩ := decay_to_proj hκ hS hL hψ0 hψ n1 (n2 4) hδ
  obtain ⟨Q, hQ, h2⟩ := hs_heatU b hκ hS hL hψ0 hψ
  set P := lowProj (vec n1) (vec (n2 4)) with hP
  have hc : (inner ℂ (vec (n2 4)) (vec n1) : ℂ) = ∫ x, ψ x * ψ x := pairing_vec n1 n2
  -- the limit operator
  obtain ⟨U, hU⟩ : ∃ U : L2R →L[ℂ] L2R, U = P * (Complex.exp (((1 : ℝ) : ℂ) * E₀) • heatU hκ l 1) := ⟨_, rfl⟩
  have hPt : ∀ t : ℝ, 0 < t → P * (Complex.exp (t * E₀) • heatU hκ l t) = U := fun t ht => by
    rw [hU]
    refine ContinuousLinearMap.ext fun f => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hP, lowProj_apply, lowProj_apply]
    change (inner ℂ (vec (n2 4)) (Complex.exp (t * E₀) • heatU hκ l t f) : ℂ) • _ = (inner ℂ (vec (n2 4)) (Complex.exp (((1 : ℝ) : ℂ) * E₀) • heatU hκ l 1 f) : ℂ) • _
    rw [pairing_heatU hκ hψ0 hψ n2 ht f, pairing_heatU hκ hψ0 hψ n2 one_pos f]
  -- the difference
  have hD : ∀ s : ℝ, 2 ≤ s → Complex.exp (s * E₀) • heatU hκ l s - U = (NO hκ l E₀ (s / 2) - P) * (Complex.exp ((s / 2 : ℝ) * E₀) • heatU hκ l (s / 2)) := fun s hs => by
    have hs2 : 0 < s / 2 := by linarith
    rw [sub_mul, hPt (s / 2) hs2, heatU_half hκ (by linarith : 0 < s), clm_smul_mul, ← Complex.exp_add]
    congr 4; push_cast; ring
  have hUf : ∀ f, U f = (∫ x, ψ x * (pos κ x * f x)) • (∫ x, ψ x * ψ x)⁻¹ • vec n1 := fun f => by
    rw [hU, mul_apply_eq_comp, hP, lowProj_apply, hc]
    change (inner ℂ (vec (n2 4)) (Complex.exp (((1 : ℝ) : ℂ) * E₀) • heatU hκ l 1 f) : ℂ) • _ = _
    rw [pairing_heatU hκ hψ0 hψ n2 one_pos f]
  -- the trace of the limit operator
  have hlim : HasSum (fun i => (inner ℂ (b i) ((U * X) (b i)) : ℂ)) ((∫ x, ψ x * (pos κ x * X (vec n1) x)) / ∫ x, ψ x * ψ x) := by
    obtain ⟨Λ, hΛ⟩ : ∃ Λ : L2R →L[ℂ] ℂ, ∀ f, Λ f = ∫ x, ψ x * (pos κ x * f x) := by
      refine ⟨(innerSL ℂ (vec (n2 4))).comp (Complex.exp (((1 : ℝ) : ℂ) * E₀) • heatU hκ l 1), fun f => ?_⟩
      exact pairing_heatU hκ hψ0 hψ n2 one_pos f
    have h3 := trace_rank_one b Λ ((∫ x, ψ x * ψ x)⁻¹ • vec n1) X
    rw [map_smul, map_smul, hΛ, smul_eq_mul, ← div_eq_inv_mul] at h3
    have h4 : (fun i => (inner ℂ (b i) ((U * X) (b i)) : ℂ)) = fun i => (inner ℂ (b i) (Λ (X (b i)) • (∫ x, ψ x * ψ x)⁻¹ • vec n1) : ℂ) := funext fun i => by
      rw [mul_apply_eq_comp, hUf, hΛ]
    rw [h4]; exact h3
  -- the estimate
  have hest : ∀ s : ℝ, 2 ≤ s → ‖(∑' i, (inner ℂ (b i) (((Complex.exp (s * E₀) • heatU hκ l s) * X) (b i)) : ℂ)) - (∫ x, ψ x * (pos κ x * X (vec n1) x)) / ∫ x, ψ x * ψ x‖ ≤
      (C * Real.exp (-(δ * (s / 2)))) * (Real.sqrt Q.toReal * Real.sqrt (hs b X).toReal) := fun s hs2 => by
    set D := Complex.exp (s * E₀) • heatU hκ l s - U with hDdef
    have a1 : hs b D ≤ ENNReal.ofReal (C * Real.exp (-(δ * (s / 2)))) ^ 2 * Q := by
      rw [hDdef, hD s hs2]
      refine (hs_mul_left b _ _).trans (mul_le_mul' (pow_le_pow_left' ?_ 2) (h2 (s / 2) (by linarith)))
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h1 (s / 2) (by linarith))
    have hfin : ENNReal.ofReal (C * Real.exp (-(δ * (s / 2)))) ^ 2 * Q ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hQ
    obtain ⟨b1, b2⟩ := trace_mul b (ne_top_of_le_ne_top hfin a1) hX
    have b3 : ∀ i, (inner ℂ (b i) (((Complex.exp (s * E₀) • heatU hκ l s) * X) (b i)) : ℂ) = inner ℂ (b i) ((D * X) (b i)) + inner ℂ (b i) ((U * X) (b i)) := fun i => by
      rw [← inner_add_right]; congr 1
      rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hDdef, sub_apply, sub_add_cancel]
    have b4 := b1.of_norm.hasSum.add hlim
    rw [← funext b3] at b4
    rw [b4.tsum_eq, add_sub_cancel_right]
    refine b2.trans ?_
    have b5 : Real.sqrt (hs b D).toReal ≤ C * Real.exp (-(δ * (s / 2))) * Real.sqrt Q.toReal := by
      have hc0 : 0 ≤ C * Real.exp (-(δ * (s / 2))) := by positivity
      rw [← Real.sqrt_sq hc0, ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have b6 := ENNReal.toReal_mono hfin a1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc0] at b6
    calc _ ≤ (C * Real.exp (-(δ * (s / 2))) * Real.sqrt Q.toReal) * Real.sqrt (hs b X).toReal := by gcongr
      _ = _ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun s : ℝ => (C * Real.exp (-(δ * (s / 2)))) * (Real.sqrt Q.toReal * Real.sqrt (hs b X).toReal)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun s : ℝ => -(δ * (s / 2))) atTop atBot := by
      have h5 : Tendsto (fun s : ℝ => δ * (s / 2)) atTop atTop := (tendsto_id.atTop_div_const two_pos).const_mul_atTop hδ0
      exact tendsto_neg_atTop_atBot.comp h5
    have h5 := ((Real.tendsto_exp_atBot.comp h4).const_mul C).mul_const (Real.sqrt Q.toReal * Real.sqrt (hs b X).toReal)
    rwa [mul_zero, zero_mul] at h5
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ h3
  filter_upwards [eventually_ge_atTop 2] with s hs
  exact hest s hs

/-- **Eq. (3.7): the correlation function of a long system.** `H = -d²/du² + i (u³ + l u)` on the line `u = x - iκ`; `E₀` is a simple eigenvalue, all others have a larger real part, and `ψ₀` is the eigenfunction. The trace is the sum of the diagonal elements in an arbitrary
orthonormal basis `b` of `L²`, and `heatU hκ l t` is the bounded operator `exp (-t H) u`. For every `τ > 0`, as `T → ∞`,
`Z_T⁻¹ tr [exp (-(T-τ) H) u exp (-τ H) u] → exp (τ E₀) (ψ₀, u exp (-τ H) u ψ₀)/(ψ₀, ψ₀)`, where `(f, h) = ∫ f h du`, and `(ψ₀, ψ₀) ≠ 0`. -/
theorem correlation_limit (hκ : 0 < κ) (hS : SimpleLevel (Vk κ l) E₀) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) (n1 : Nic 4 ψ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x, ψ x * ψ x ≠ 0 ∧ (∀ T : ℝ, τ < T → Summable fun i => ‖(inner ℂ (b i) ((heatU hκ l (T - τ) * heatU hκ l τ) (b i)) : ℂ)‖) ∧
      Tendsto (fun T : ℝ => (partZ T l)⁻¹ * ∑' i, (inner ℂ (b i) ((heatU hκ l (T - τ) * heatU hκ l τ) (b i)) : ℂ)) atTop (𝓝 (Complex.exp (τ * E₀) * matEl hκ l τ n1 / ∫ x, ψ x * ψ x)) := by
  obtain ⟨-, hp⟩ := lowest_pairing hκ hS hL hψ0 hψ
  have hfin : ∀ t : ℝ, 0 < t → hs b (heatU hκ l t) ≠ ∞ := fun t ht => by
    obtain ⟨Q, hQ, h2⟩ := hs_heatMul (pot_Vk hκ l) (continuous_pos κ) (norm_pos_le κ) (T := t) ht
    rw [heatU_eq hκ l ht]
    exact ne_top_of_le_ne_top hQ (h2 b t ht (by linarith) le_rfl)
  refine ⟨hp, fun T hT => (trace_mul b (hfin (T - τ) (by linarith)) (hfin τ hτ)).1, ?_⟩
  have h1 := (tendsto_trace b hκ hS hL hψ0 hψ n1 (hfin τ hτ)).comp (tendsto_atTop_add_const_right atTop (-τ) tendsto_id)
  have h2 : ∫ x, ψ x * (pos κ x * heatU hκ l τ (vec n1) x) = matEl hκ l τ n1 := by
    have h3 : heatU hκ l τ (vec n1) = HO hκ l τ (vec (nic_pos (κ := κ) n1)) := heatU_apply hκ l hτ (by
      filter_upwards [vec_ae n1, vec_ae (nic_pos (κ := κ) n1)] with x e1 e2
      rw [e1, e2])
    rw [h3]; rfl
  rw [h2] at h1
  have h3 := (h1.const_mul (Complex.exp (τ * E₀))).mul ((tendsto_partZ_lowest hκ hS hL).inv₀ one_ne_zero)
  rw [inv_one, mul_one, ← mul_div_assoc] at h3
  refine h3.congr fun T => ?_
  rw [Function.comp_apply, id]
  have h4 : ∀ i, (inner ℂ (b i) (((Complex.exp (((T + -τ : ℝ) : ℂ) * E₀) • heatU hκ l (T + -τ)) * heatU hκ l τ) (b i)) : ℂ) = Complex.exp (((T + -τ : ℝ) : ℂ) * E₀) * inner ℂ (b i) ((heatU hκ l (T - τ) * heatU hκ l τ) (b i)) := fun i => by
    rw [← inner_smul_right, ← sub_eq_add_neg]; rfl
  rw [tsum_congr h4, tsum_mul_left, mul_inv]
  have h5 : Complex.exp (τ * E₀) * Complex.exp (((T + -τ : ℝ) : ℂ) * E₀) = Complex.exp (T * E₀) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h6 := Complex.exp_ne_zero (T * E₀)
  calc _ = (Complex.exp (τ * E₀) * Complex.exp (((T + -τ : ℝ) : ℂ) * E₀)) * (Complex.exp (T * E₀))⁻¹ * ((partZ T l)⁻¹ * ∑' i, (inner ℂ (b i) ((heatU hκ l (T - τ) * heatU hκ l τ) (b i)) : ℂ)) := by ring
    _ = _ := by rw [h5, mul_inv_cancel₀ h6, one_mul]

end Limit

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

open RingLaw FalseVacuum LeeYangCubic CompactSpec FreeEnergy TraceSeq

/-! ### The expectation value of `u` and the truncated correlation function -/

section Truncated

variable {κ : ℝ} {l E₀ : ℂ} {ψ : ℝ → ℂ} {ι : Type} (b : HilbertBasis ι ℂ L2R)

/-- The functional `f ↦ (ψ₀, u f)` is continuous. -/
lemma exists_functional (hκ : 0 < κ) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) : ∃ Λ : L2R →L[ℂ] ℂ, ∀ f, Λ f = ∫ x, ψ x * (pos κ x * f x) := by
  obtain ⟨-, n2, -, -, -, -⟩ := lowest_vectors hκ hψ0 hψ
  exact ⟨(innerSL ℂ (vec (n2 4))).comp (Complex.exp (((1 : ℝ) : ℂ) * E₀) • heatU hκ l 1), fun f => pairing_heatU hκ hψ0 hψ n2 one_pos f⟩

lemma integral_pos_vec (n1 : Nic 4 ψ) : ∫ x, ψ x * (pos κ x * vec n1 x) = ∫ x, ψ x * (pos κ x * ψ x) := by
  refine integral_congr_ae ?_
  filter_upwards [vec_ae n1] with x hx
  rw [hx]

/-- The trace of a product with a small factor. -/
lemma trace_small {X A B : L2R →L[ℂ] L2R} {ε : ℝ} (hε : 0 ≤ ε) (hX : ‖X‖ ≤ ε) {Q₁ Q₂ : ℝ≥0∞} (hQ₁ : Q₁ ≠ ∞) (hQ₂ : Q₂ ≠ ∞) (hA : hs b A ≤ Q₁) (hB : hs b B ≤ Q₂) :
    Summable (fun i => (inner ℂ (b i) (((X * A) * B) (b i)) : ℂ)) ∧ ‖∑' i, (inner ℂ (b i) (((X * A) * B) (b i)) : ℂ)‖ ≤ ε * (Real.sqrt Q₁.toReal * Real.sqrt Q₂.toReal) := by
  have a1 : hs b (X * A) ≤ ENNReal.ofReal ε ^ 2 * Q₁ := by
    refine (hs_mul_left b _ _).trans (mul_le_mul' (pow_le_pow_left' ?_ 2) hA)
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hX
  have hfin : ENNReal.ofReal ε ^ 2 * Q₁ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hQ₁
  obtain ⟨b1, b2⟩ := trace_mul b (ne_top_of_le_ne_top hfin a1) (ne_top_of_le_ne_top hQ₂ hB)
  refine ⟨b1.of_norm, b2.trans ?_⟩
  have b5 : Real.sqrt (hs b (X * A)).toReal ≤ ε * Real.sqrt Q₁.toReal := by
    rw [← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have b6 := ENNReal.toReal_mono hfin a1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hε] at b6
  have b6 : Real.sqrt (hs b B).toReal ≤ Real.sqrt Q₂.toReal := Real.sqrt_le_sqrt (ENNReal.toReal_mono hQ₂ hB)
  calc _ ≤ (ε * Real.sqrt Q₁.toReal) * Real.sqrt Q₂.toReal := by gcongr
    _ = _ := by ring

/-- **The expectation value of `u` in a long system**: `Z_T⁻¹ tr [exp (-T H) u] → (ψ₀, u ψ₀)/(ψ₀, ψ₀)`. -/
theorem one_point_limit (hκ : 0 < κ) (hS : SimpleLevel (Vk κ l) E₀) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) :
    Tendsto (fun T : ℝ => (partZ T l)⁻¹ * ∑' i, (inner ℂ (b i) (heatU hκ l T (b i)) : ℂ)) atTop (𝓝 ((∫ x, ψ x * (pos κ x * ψ x)) / ∫ x, ψ x * ψ x)) := by
  obtain ⟨n1, n2, -, -, -, -⟩ := lowest_vectors hκ hψ0 hψ
  obtain ⟨-, hp⟩ := lowest_pairing hκ hS hL hψ0 hψ
  obtain ⟨p1, p2, p3, -⟩ := lowProj_rel hκ hψ0 hψ hp (n1 4) (n2 4)
  obtain ⟨δ, hδ0, hδ⟩ := exists_gap hκ hL
  obtain ⟨C, hC, h1⟩ := decay_to_proj hκ hS hL hψ0 hψ (n1 4) (n2 4) hδ
  obtain ⟨Q₁, hQ₁, k1⟩ := hs_NO b hκ hS hL hψ0 hψ
  obtain ⟨Q₂, hQ₂, k2⟩ := hs_heatU b hκ hS hL hψ0 hψ
  obtain ⟨Λ, hΛ⟩ := exists_functional hκ hψ0 hψ
  set P := lowProj (vec (n1 4)) (vec (n2 4)) with hP
  have hc : (inner ℂ (vec (n2 4)) (vec (n1 4)) : ℂ) = ∫ x, ψ x * ψ x := pairing_vec (n1 4) n2
  -- the operators for the time `T`
  have hdec : ∀ T : ℝ, 4 ≤ T → Complex.exp (T * E₀) • heatU hκ l T = ((NO hκ l E₀ (T / 4) - P) * NO hκ l E₀ (T / 4)) * (Complex.exp ((T / 2 : ℝ) * E₀) • heatU hκ l (T / 2)) + P * (Complex.exp ((T / 2 : ℝ) * E₀) • heatU hκ l (T / 2)) := fun T hT => by
    have hT0 : 0 < T := by linarith
    have hT4 : 0 < T / 4 := by positivity
    have e1 : (NO hκ l E₀ (T / 4) - P) * NO hκ l E₀ (T / 4) = NO hκ l E₀ (T / 2) - P := by
      rw [sub_mul, p2 _ hT4, ← pow_two, NO_pow (E₀ := E₀) hκ (show 0 < T / 2 by positivity) 1 (r := T / 4) (by ring) (by push_cast; ring), pow_one]
    rw [e1, sub_mul, sub_add_cancel, clm_smul_mul, ← heatU_half hκ hT0, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hlim : ∀ T : ℝ, 4 ≤ T → HasSum (fun i => (inner ℂ (b i) ((P * (Complex.exp ((T / 2 : ℝ) * E₀) • heatU hκ l (T / 2))) (b i)) : ℂ)) ((∫ x, ψ x * (pos κ x * ψ x)) / ∫ x, ψ x * ψ x) := fun T hT => by
    have hT2 : 0 < T / 2 := by linarith
    have h3 := trace_rank_one b Λ ((∫ x, ψ x * ψ x)⁻¹ • vec (n1 4)) 1
    have h5 : Λ ((1 : L2R →L[ℂ] L2R) ((∫ x, ψ x * ψ x)⁻¹ • vec (n1 4))) = (∫ x, ψ x * (pos κ x * ψ x)) / ∫ x, ψ x * ψ x := by
      rw [one_apply_eq_self, map_smul, hΛ, integral_pos_vec, smul_eq_mul, ← div_eq_inv_mul]
    rw [h5] at h3
    have h4 : (fun i => (inner ℂ (b i) ((P * (Complex.exp ((T / 2 : ℝ) * E₀) • heatU hκ l (T / 2))) (b i)) : ℂ)) = fun i => (inner ℂ (b i) (Λ ((1 : L2R →L[ℂ] L2R) (b i)) • (∫ x, ψ x * ψ x)⁻¹ • vec (n1 4)) : ℂ) := funext fun i => by
      rw [mul_apply_eq_comp, hP, lowProj_apply, hc, one_apply_eq_self, hΛ]
      change (inner ℂ (b i) ((inner ℂ (vec (n2 4)) (Complex.exp ((T / 2 : ℝ) * E₀) • heatU hκ l (T / 2) (b i)) : ℂ) • _) : ℂ) = _
      rw [pairing_heatU hκ hψ0 hψ n2 hT2 (b i)]
    rw [h4]; exact h3
  set c₁ := (∫ x, ψ x * (pos κ x * ψ x)) / ∫ x, ψ x * ψ x with hc₁
  -- the estimate
  have hest : ∀ T : ℝ, 4 ≤ T → ‖(∑' i, (inner ℂ (b i) ((Complex.exp (T * E₀) • heatU hκ l T) (b i)) : ℂ)) - c₁‖ ≤ (C * Real.exp (-(δ * (T / 4)))) * (Real.sqrt Q₁.toReal * Real.sqrt Q₂.toReal) := fun T hT => by
    obtain ⟨b1, b2⟩ := trace_small b (X := NO hκ l E₀ (T / 4) - P) (A := NO hκ l E₀ (T / 4)) (B := Complex.exp ((T / 2 : ℝ) * E₀) • heatU hκ l (T / 2)) (by positivity) (h1 (T / 4) (by linarith)) hQ₁ hQ₂
      (k1 (T / 4) (by linarith)) (k2 (T / 2) (by linarith))
    have b4 := b1.hasSum.add (hlim T hT)
    have b3 : ∀ i, (inner ℂ (b i) ((Complex.exp (T * E₀) • heatU hκ l T) (b i)) : ℂ) = inner ℂ (b i) ((((NO hκ l E₀ (T / 4) - P) * NO hκ l E₀ (T / 4)) * (Complex.exp ((T / 2 : ℝ) * E₀) • heatU hκ l (T / 2))) (b i)) +
        inner ℂ (b i) ((P * (Complex.exp ((T / 2 : ℝ) * E₀) • heatU hκ l (T / 2))) (b i)) := fun i => by
      rw [hdec T hT, add_apply, inner_add_right]
    rw [← funext b3] at b4
    rw [b4.tsum_eq, add_sub_cancel_right]
    exact b2
  have h3 : Tendsto (fun T : ℝ => ∑' i, (inner ℂ (b i) ((Complex.exp (T * E₀) • heatU hκ l T) (b i)) : ℂ)) atTop (𝓝 c₁) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h4 : Tendsto (fun T : ℝ => -(δ * (T / 4))) atTop atBot := by
      have h5 : Tendsto (fun T : ℝ => δ * (T / 4)) atTop atTop := (tendsto_id.atTop_div_const four_pos).const_mul_atTop hδ0
      exact tendsto_neg_atTop_atBot.comp h5
    have h5 := ((Real.tendsto_exp_atBot.comp h4).const_mul C).mul_const (Real.sqrt Q₁.toReal * Real.sqrt Q₂.toReal)
    rw [mul_zero, zero_mul] at h5
    refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ h5
    filter_upwards [eventually_ge_atTop 4] with T hT
    exact hest T hT
  have h4 := h3.mul ((tendsto_partZ_lowest hκ hS hL).inv₀ one_ne_zero)
  rw [inv_one, mul_one] at h4
  refine h4.congr fun T => ?_
  have h5 : ∀ i, (inner ℂ (b i) ((Complex.exp (T * E₀) • heatU hκ l T) (b i)) : ℂ) = Complex.exp (T * E₀) * inner ℂ (b i) (heatU hκ l T (b i)) := fun i => by rw [← inner_smul_right]; rfl
  rw [tsum_congr h5, tsum_mul_left, mul_inv]
  have h6 := Complex.exp_ne_zero (T * E₀)
  field_simp

/-- **The truncated correlation function decreases exponentially**, with every rate `δ` that is smaller than `Re E - Re E₀` for all other eigenvalues `E`. -/
theorem truncated_decay (hκ : 0 < κ) (hS : SimpleLevel (Vk κ l) E₀) (hL : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re < E.re) (hψ0 : ψ ≠ 0) (hψ : Solves (Vk κ l) E₀ 0 ψ) (n1 : Nic 4 ψ)
    {δ : ℝ} (hδ : ∀ E, LevelOf (Vk κ l) E → E ≠ E₀ → E₀.re + δ < E.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ‖Complex.exp (τ * E₀) * matEl hκ l τ n1 / (∫ x, ψ x * ψ x) - ((∫ x, ψ x * (pos κ x * ψ x)) / ∫ x, ψ x * ψ x) ^ 2‖ ≤ C * Real.exp (-(δ * τ)) := by
  obtain ⟨-, n2, -, -, -, -⟩ := lowest_vectors hκ hψ0 hψ
  obtain ⟨-, hp⟩ := lowest_pairing hκ hS hL hψ0 hψ
  obtain ⟨C, hC, h1⟩ := decay_to_proj hκ hS hL hψ0 hψ n1 (n2 4) hδ
  obtain ⟨Λ, hΛ⟩ := exists_functional hκ hψ0 hψ
  set P := lowProj (vec n1) (vec (n2 4)) with hP
  have hc : (inner ℂ (vec (n2 4)) (vec n1) : ℂ) = ∫ x, ψ x * ψ x := pairing_vec n1 n2
  set g := vec (nic_pos (κ := κ) n1) with hg
  refine ⟨‖(∫ x, ψ x * ψ x)⁻¹‖ * (‖Λ‖ * (C * ‖g‖)), by positivity, fun τ hτ => ?_⟩
  have e1 : (inner ℂ (vec (n2 4)) g : ℂ) = ∫ x, ψ x * (pos κ x * ψ x) := by
    rw [inner_conj_vec n2]
    refine integral_congr_ae ?_
    filter_upwards [vec_ae (nic_pos (κ := κ) n1)] with x hx
    rw [hg, hx]
  have e2 : Λ (NO hκ l E₀ τ g) = Complex.exp (τ * E₀) * matEl hκ l τ n1 := by
    change Λ (Complex.exp (τ * E₀) • HO hκ l τ g) = _
    rw [map_smul, hΛ, smul_eq_mul]; rfl
  have e3 : Λ (P g) = (∫ x, ψ x * (pos κ x * ψ x)) ^ 2 / ∫ x, ψ x * ψ x := by
    rw [hP, lowProj_apply, map_smul, map_smul, hΛ, integral_pos_vec, e1, hc, smul_eq_mul, smul_eq_mul]; field_simp
  have e4 : Complex.exp (τ * E₀) * matEl hκ l τ n1 / (∫ x, ψ x * ψ x) - ((∫ x, ψ x * (pos κ x * ψ x)) / ∫ x, ψ x * ψ x) ^ 2 = (∫ x, ψ x * ψ x)⁻¹ * Λ ((NO hκ l E₀ τ - P) g) := by
    rw [sub_apply, map_sub, e2, e3]
    generalize ∫ x, ψ x * ψ x = c at hp ⊢
    generalize ∫ x, ψ x * (pos κ x * ψ x) = d
    generalize matEl hκ l τ n1 = e
    field_simp
  rw [e4, norm_mul]
  calc ‖(∫ x, ψ x * ψ x)⁻¹‖ * ‖Λ ((NO hκ l E₀ τ - P) g)‖ ≤ ‖(∫ x, ψ x * ψ x)⁻¹‖ * (‖Λ‖ * ((C * Real.exp (-(δ * τ))) * ‖g‖)) := by
        gcongr
        refine (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _))
        gcongr; exact h1 τ hτ
    _ = _ := by ring

end Truncated

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

open RingLaw FalseVacuum CompactSpec FreeEnergy TraceSeq

/-! ### Eq. (3.7) for every point of the cut plane -/

section Final

lemma Vp_line (κ : ℝ) (z : ℂ) : Vp (-(κ * Complex.I)) z = Vk κ z := funext fun x => by rw [Vp, Vk, ← sub_eq_add_neg]

/-- **THE STATEMENTS AFTER THEOREM 2, WITHOUT PREMISES: the correlation functions of a long system, Eq. (3.7).** `H = -d²/du² + i (u³ + z u)` on the line `u = x - iκ`, `κ > 0`; `(f, h) = ∫ f h du`; `HO hκ z t` is the operator `exp (-t H)`, and `heatU hκ z t` the operator
`exp (-t H) u` (`heatU_apply`). Traces are sums of the diagonal elements in an arbitrary orthonormal basis `b` of `L²`. There are `lam₀ ≤ -1` and an analytic function `E₀` in the plane without `(-∞, lam₀]` such that for every `z` in this cut plane
* `E₀ z` is an algebraically simple eigenvalue of `H`, and the real parts of all other eigenvalues are larger by at least a number `δ > 0`;
* there is an eigenfunction `ψ₀` with `(ψ₀, ψ₀) ≠ 0` (`g` is the vector of `u ψ₀`);
* `tr exp (-T H) = Z_T`, the limit of the integrals over closed paths;
* `Z_T⁻¹ tr [exp (-T H) u] → (ψ₀, u ψ₀)/(ψ₀, ψ₀)` for `T → ∞`;
* **Eq. (3.7)**: `Z_T⁻¹ tr [exp (-(T-τ) H) u exp (-τ H) u] → (ψ₀, u exp (-τ (H - E₀)) u ψ₀)/(ψ₀, ψ₀)` for `T → ∞` and every `τ > 0`;
* the truncated correlation function, the limit minus the square of the limit of the expectation value, is at most a constant times `exp (-δ τ)`, for every `δ` that is smaller than `Re (E - E₀)` for all other eigenvalues `E`. -/
theorem long_system : ∃ (lam₀ : ℝ) (E₀ : ℂ → ℂ), lam₀ ≤ -1 ∧ DifferentiableOn ℂ E₀ (cutPlane lam₀) ∧ ∀ (κ : ℝ) (hκ : 0 < κ), ∀ z ∈ cutPlane lam₀,
    SimpleLevel (Vk κ z) (E₀ z) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ E, LevelOf (Vk κ z) E → E ≠ E₀ z → (E₀ z).re + δ < E.re) ∧
    ∃ (ψ : ℝ → ℂ) (g : L2R), ψ ≠ 0 ∧ Solves (Vk κ z) (E₀ z) 0 ψ ∧ (∀ᵐ x, g x = pos κ x * ψ x) ∧ ∫ x, ψ x * ψ x ≠ 0 ∧
      (∀ {ι : Type} (b : HilbertBasis ι ℂ L2R),
        (∀ T : ℝ, 0 < T → (Summable fun i => ‖(inner ℂ (b i) (HO hκ z T (b i)) : ℂ)‖) ∧ ∑' i, (inner ℂ (b i) (HO hκ z T (b i)) : ℂ) = partZ T z) ∧
        Tendsto (fun T : ℝ => (partZ T z)⁻¹ * ∑' i, (inner ℂ (b i) (heatU hκ z T (b i)) : ℂ)) atTop (𝓝 ((∫ x, ψ x * (pos κ x * ψ x)) / ∫ x, ψ x * ψ x)) ∧
        ∀ τ : ℝ, 0 < τ → (∀ T : ℝ, τ < T → Summable fun i => ‖(inner ℂ (b i) ((heatU hκ z (T - τ) * heatU hκ z τ) (b i)) : ℂ)‖) ∧
          Tendsto (fun T : ℝ => (partZ T z)⁻¹ * ∑' i, (inner ℂ (b i) ((heatU hκ z (T - τ) * heatU hκ z τ) (b i)) : ℂ)) atTop
            (𝓝 (Complex.exp (τ * E₀ z) * (∫ x, ψ x * (pos κ x * HO hκ z τ g x)) / ∫ x, ψ x * ψ x))) ∧
      ∀ δ : ℝ, (∀ E, LevelOf (Vk κ z) E → E ≠ E₀ z → (E₀ z).re + δ < E.re) → ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ →
        ‖Complex.exp (τ * E₀ z) * (∫ x, ψ x * (pos κ x * HO hκ z τ g x)) / (∫ x, ψ x * ψ x) - ((∫ x, ψ x * (pos κ x * ψ x)) / ∫ x, ψ x * ψ x) ^ 2‖ ≤ C * Real.exp (-(δ * τ)) := by
  obtain ⟨lam₀, E₀, N, h1, h2, -, -, h5, -⟩ := theorem_two_trace
  refine ⟨lam₀, E₀, h1, h2, fun κ hκ z hz => ?_⟩
  have hp : (-(κ * Complex.I)).im < 0 := by simp [hκ]
  obtain ⟨hS, hL⟩ := h5 _ hp z hz
  rw [Vp_line] at hS hL
  refine ⟨hS, exists_gap hκ hL, ?_⟩
  obtain ⟨ψ, hψ0, hψ, -, -⟩ := id hS
  obtain ⟨n1, -, -, -, -, -⟩ := lowest_vectors hκ hψ0 hψ
  obtain ⟨-, hpair⟩ := lowest_pairing hκ hS hL hψ0 hψ
  refine ⟨ψ, vec (nic_pos (κ := κ) (n1 4)), hψ0, hψ, vec_ae _, hpair, fun {ι} b => ⟨fun T hT => trace_basis hκ z hT b, one_point_limit b hκ hS hL hψ0 hψ, fun τ hτ => ?_⟩, fun δ hδ => truncated_decay hκ hS hL hψ0 hψ (n1 4) hδ⟩
  obtain ⟨-, k2, k3⟩ := correlation_limit b hκ hS hL hψ0 hψ (n1 4) hτ
  exact ⟨k2, k3⟩

end Final

end KernelOp

end
