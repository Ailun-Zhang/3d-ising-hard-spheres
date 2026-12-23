import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.Adjoint
import CriticalDroplets.OscillatorRing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# The operator `exp (-T H)` of the cubic oscillator: the time-sliced formula of Feynman and Kac

`H = -d²/dx² + V(x)` on the real line, with a complex potential whose real part is larger than `w² x² - C₀` (`Pot`). The operator `exp (-T H)` on `L²(ℝ)` is constructed from the printed discretization (3.10) of the path integral.

* `Op`: operators with a kernel; the estimate of Schur, `norm_Op_le`; the adjoint operator, `adjoint_Op`.
* `B`: **one step of the length `ε`**, with the kernel `(4πε)^(-1/2) exp (-(x-y)²/(4ε) - (ε/2) (V(x) + V(y)))`. `enorm_B_pow_le`: **in every step the kernel is dominated by that of the harmonic oscillator**; the frequency and the constant of the
  oscillator are free (`Low`).
* `two_steps`: two steps of the lengths `s₁` and `s₂` differ from one step of the length `s₁ + s₂` by `O((s₁ + s₂)^(3/2))` on functions that decay; `many_steps`: the same for `m` steps. `pow_decay`: the functions `B^j f` decay, uniformly in `ε`.
* `refine_unif`: `n` steps differ from `(m+1) n` smaller steps by `O((T/n)^(1/2))` in the operator norm.
* `heatOp`: **the operator `exp (-T H)`**. `tendsto_steps`: **it is the limit of the `n`-th power of the operator of one step of the length `T/n`, for `n → ∞`**, in the operator norm; uniform in `T`: `steps_unif`.
  `heatOp_div_pow`: the semigroup law. `continuousOn_heatOp`: it depends continuously on `T`.
-/

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

/-! ### Operators with a kernel on `L²(ℝ)` -/

section Basic

/-- The square of an integral of a product (Cauchy and Schwarz). -/
lemma lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) hf hg
  have h2 : ∀ a : ℝ≥0∞, (a ^ (1 / (2 : ℝ))) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ ((∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (∫⁻ a, g a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 := by gcongr; exact h1
    _ = _ := by
      rw [mul_pow, h2, h2]
      simp only [ENNReal.rpow_two]

variable {k k' : ℝ → ℝ → ℝ≥0∞} {A : ℝ≥0∞} {u : ℝ → ℝ≥0∞}

/-- The pointwise form of the test of Schur. -/
lemma sq_le_of_row (hk : Measurable (Function.uncurry k)) (h1 : ∀ x, ∫⁻ y, k x y ≤ A) (hu : Measurable u) (x : ℝ) :
    (∫⁻ y, k x y * u y) ^ 2 ≤ A * ∫⁻ y, k x y * u y ^ 2 := by
  have hkx : Measurable (k x) := hk.comp (measurable_const.prodMk measurable_id)
  have h2 : ∀ a : ℝ≥0∞, a ^ (1 / (2 : ℝ)) * a ^ (1 / (2 : ℝ)) = a := fun a => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have h3 : ∀ a : ℝ≥0∞, (a ^ (1 / (2 : ℝ))) ^ 2 = a := fun a => by rw [sq, h2]
  have h4 := lintegral_mul_sq_le (μ := volume) (f := fun y => k x y ^ (1 / (2 : ℝ))) (g := fun y => k x y ^ (1 / (2 : ℝ)) * u y) (by fun_prop) (by fun_prop)
  simp only [mul_pow, h3, ← mul_assoc, h2] at h4
  exact h4.trans (mul_le_mul_left (h1 x) _)

/-- **The test of Schur.** -/
lemma schur (hk : Measurable (Function.uncurry k)) (h1 : ∀ x, ∫⁻ y, k x y ≤ A) (h2 : ∀ y, ∫⁻ x, k x y ≤ A) (hu : Measurable u) :
    ∫⁻ x, (∫⁻ y, k x y * u y) ^ 2 ≤ A ^ 2 * ∫⁻ y, u y ^ 2 := by
  have hm : Measurable fun p : ℝ × ℝ => k p.1 p.2 * u p.2 ^ 2 := hk.mul ((hu.comp measurable_snd).pow_const 2)
  calc ∫⁻ x, (∫⁻ y, k x y * u y) ^ 2 ≤ ∫⁻ x, A * ∫⁻ y, k x y * u y ^ 2 := lintegral_mono fun x => sq_le_of_row hk h1 hu x
    _ = A * ∫⁻ x, ∫⁻ y, k x y * u y ^ 2 := lintegral_const_mul _ hm.lintegral_prod_right'
    _ = A * ∫⁻ y, ∫⁻ x, k x y * u y ^ 2 := by rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = A * ∫⁻ y, (∫⁻ x, k x y) * u y ^ 2 := by
        congr 1
        exact lintegral_congr fun y => lintegral_mul_const _ (hk.comp (measurable_id.prodMk measurable_const))
    _ ≤ A * ∫⁻ y, A * u y ^ 2 := by gcongr with y; exact h2 y
    _ = A ^ 2 * ∫⁻ y, u y ^ 2 := by rw [lintegral_const_mul _ (hu.pow_const 2)]; ring

/-- The bound by the Hilbert–Schmidt norm. -/
lemma hilbert_schmidt (hk : Measurable (Function.uncurry k)) (hu : Measurable u) :
    ∫⁻ x, (∫⁻ y, k x y * u y) ^ 2 ≤ (∫⁻ x, ∫⁻ y, k x y ^ 2) * ∫⁻ y, u y ^ 2 := by
  have hkm : Measurable fun x => ∫⁻ y, k x y ^ 2 := (hk.pow_const 2).lintegral_prod_right'
  calc ∫⁻ x, (∫⁻ y, k x y * u y) ^ 2 ≤ ∫⁻ x, (∫⁻ y, k x y ^ 2) * ∫⁻ y, u y ^ 2 := lintegral_mono fun x =>
        lintegral_mul_sq_le (hk.comp (measurable_const.prodMk measurable_id)).aemeasurable hu.aemeasurable
    _ = _ := lintegral_mul_const _ hkm

end Basic

/-- The square integrable functions on the line. -/
noncomputable abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

lemma enorm_sq (f : L2R) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure ℝ)) (f := f) (p := 2) two_ne_zero (Lp.aestronglyMeasurable f)
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at h1
  rw [← h1, Lp.eNorm_def]

lemma lintegral_sq_lt_top (f : L2R) : ∫⁻ x, ‖f x‖ₑ ^ 2 < ∞ := by
  rw [← enorm_sq]; exact ENNReal.pow_lt_top eNorm_lt_top

lemma measurable_enorm_L2 (f : L2R) : Measurable fun x => ‖f x‖ₑ := (Lp.stronglyMeasurable f).measurable.eNorm

/-- A kernel that is measurable and satisfies the conditions of Schur. -/
structure Adm (k : ℝ → ℝ → ℂ) : Prop where
  meas : Measurable (Function.uncurry k)
  bdd : ∃ A : ℝ≥0∞, A ≠ ∞ ∧ (∀ x, ∫⁻ y, ‖k x y‖ₑ ≤ A) ∧ ∀ y, ∫⁻ x, ‖k x y‖ₑ ≤ A

section Op

variable {k k' : ℝ → ℝ → ℂ}

lemma Adm.enorm (h : Adm k) : Measurable (Function.uncurry fun x y => ‖k x y‖ₑ) := h.meas.eNorm

lemma Adm.lintegral_lt_top (h : Adm k) (f : L2R) : ∫⁻ x, (∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ) ^ 2 < ∞ := by
  obtain ⟨A, hA, h1, h2⟩ := h.bdd
  exact (schur h.enorm h1 h2 (measurable_enorm_L2 f)).trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hA.lt_top) (lintegral_sq_lt_top f))

lemma measurable_integrand (h : Measurable (Function.uncurry k)) (f : L2R) : StronglyMeasurable fun p : ℝ × ℝ => k p.1 p.2 * f p.2 :=
  h.stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)

lemma Adm.ae_integrable (h : Adm k) (f : L2R) : ∀ᵐ x, Integrable fun y => k x y * f y := by
  have hm : Measurable fun x => (∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ) ^ 2 := (Measurable.lintegral_prod_right' (h.enorm.mul ((measurable_enorm_L2 f).comp measurable_snd))).pow_const 2
  filter_upwards [ae_lt_top hm (h.lintegral_lt_top f).ne] with x hx
  refine ⟨((measurable_integrand h.meas f).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simp only [eNorm_mul]
  by_contra h1
  rw [not_lt, top_le_iff] at h1
  rw [h1] at hx; simp at hx

lemma enorm_integral_le (f : L2R) (x : ℝ) : ‖∫ y, k x y * f y‖ₑ ≤ ∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  simp only [eNorm_mul]

lemma stronglyMeasurable_apply (h : Measurable (Function.uncurry k)) (f : L2R) : StronglyMeasurable fun x => ∫ y, k x y * f y :=
  (measurable_integrand h f).integral_prod_right'

lemma Adm.memLp (h : Adm k) (f : L2R) : MemLp (fun x => ∫ y, k x y * f y) 2 volume := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure ℝ)) (f := fun x => ∫ y, k x y * f y) (p := 2) two_ne_zero (stronglyMeasurable_apply h.meas f).aestronglyMeasurable
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at h1
  have h2 : eLpNorm (fun x => ∫ y, k x y * f y) 2 volume ^ 2 < ∞ := by
    rw [h1]
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (h.lintegral_lt_top f)
    gcongr; exact enorm_integral_le f x
  change eLpNorm (fun x => ∫ y, k x y * f y) 2 volume < ∞
  by_contra h3
  rw [not_lt, top_le_iff] at h3
  rw [h3] at h2; simp at h2

/-- The linear map with the kernel `k`. -/
noncomputable def opLin (h : Adm k) : L2R →ₗ[ℂ] L2R where
  toFun f := (h.memLp f).toLp
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [(h.memLp (f + g)).coeFn_toLp, (h.memLp f).coeFn_toLp, (h.memLp g).coeFn_toLp, Lp.coeFn_add ((h.memLp f).toLp) ((h.memLp g).toLp), h.ae_integrable f, h.ae_integrable g] with x h1 h2 h3 h4 h5 h6
    rw [h1, h4, Pi.add_apply, h2, h3, ← integral_add h5 h6]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy, Pi.add_apply]; ring
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [(h.memLp (c • f)).coeFn_toLp, (h.memLp f).coeFn_toLp, Lp.coeFn_smul c ((h.memLp f).toLp)] with x h1 h2 h4
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]; ring

lemma opLin_ae (h : Adm k) (f : L2R) : ∀ᵐ x, opLin h f x = ∫ y, k x y * f y := (h.memLp f).coeFn_toLp

lemma enorm_opLin_sq (h : Adm k) (f : L2R) : ‖opLin h f‖ₑ ^ 2 ≤ ∫⁻ x, (∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ) ^ 2 := by
  rw [enorm_sq]
  refine lintegral_mono_ae ?_
  filter_upwards [opLin_ae h f] with x hx
  rw [hx]; gcongr; exact enorm_integral_le f x

lemma norm_le_of_enorm_sq {f g : L2R} {A : ℝ≥0∞} (hA : A ≠ ∞) (h : ‖g‖ₑ ^ 2 ≤ A ^ 2 * ‖f‖ₑ ^ 2) : ‖g‖ ≤ A.toReal * ‖f‖ := by
  have h1 : ‖g‖ₑ ≤ A * ‖f‖ₑ := by
    rw [← mul_pow] at h
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hA eNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm] at h2

/-- **The operator with the kernel `k`.** -/
noncomputable def Op (h : Adm k) : L2R →L[ℂ] L2R := (opLin h).mkContinuousOfExistsBound (by
  obtain ⟨A, hA, h1, h2⟩ := h.bdd
  exact ⟨A.toReal, fun f => norm_le_of_enorm_sq hA ((enorm_opLin_sq h f).trans (by rw [enorm_sq f]; exact schur h.enorm h1 h2 (measurable_enorm_L2 f)))⟩)

lemma Op_ae (h : Adm k) (f : L2R) : ∀ᵐ x, Op h f x = ∫ y, k x y * f y := opLin_ae h f

lemma enorm_Op_le (h : Adm k) (f : L2R) : ∀ᵐ x, ‖Op h f x‖ₑ ≤ ∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ := by
  filter_upwards [Op_ae h f] with x hx
  rw [hx]; exact enorm_integral_le f x

/-- The norm of the operator, by the test of Schur. -/
lemma norm_Op_le (h : Adm k) {A : ℝ≥0∞} (hA : A ≠ ∞) (h1 : ∀ x, ∫⁻ y, ‖k x y‖ₑ ≤ A) (h2 : ∀ y, ∫⁻ x, ‖k x y‖ₑ ≤ A) : ‖Op h‖ ≤ A.toReal :=
  ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f =>
    norm_le_of_enorm_sq hA ((enorm_opLin_sq h f).trans (by rw [enorm_sq f]; exact schur h.enorm h1 h2 (measurable_enorm_L2 f)))

/-- The norm of a difference of two operators, by the Hilbert–Schmidt norm. -/
lemma norm_Op_sub_le (h : Adm k) (h' : Adm k') {A : ℝ≥0∞} (hA : A ≠ ∞) (h1 : ∫⁻ x, ∫⁻ y, ‖k x y - k' x y‖ₑ ^ 2 ≤ A ^ 2) : ‖Op h - Op h'‖ ≤ A.toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f => norm_le_of_enorm_sq hA ?_
  have hm : Measurable (Function.uncurry fun x y => ‖k x y - k' x y‖ₑ) := (h.meas.sub h'.meas).eNorm
  rw [enorm_sq f, enorm_sq]
  refine le_trans (lintegral_mono_ae ?_) ((hilbert_schmidt hm (measurable_enorm_L2 f)).trans (mul_le_mul_left h1 _))
  filter_upwards [Op_ae h f, Op_ae h' f, Lp.coeFn_sub (Op h f) (Op h' f), h.ae_integrable f, h'.ae_integrable f] with x e1 e2 e3 e4 e5
  rw [sub_apply, e3, Pi.sub_apply, e1, e2, ← integral_sub e4 e5]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
  rw [← sub_mul, eNorm_mul]

/-- The kernel of the adjoint operator. -/
lemma Adm.adjoint (h : Adm k) : Adm fun x y => conj (k y x) := by
  obtain ⟨A, hA, h1, h2⟩ := h.bdd
  refine ⟨Complex.continuous_conj.measurable.comp (h.meas.comp measurable_swap), A, hA, fun x => ?_, fun y => ?_⟩
  · simpa using h2 x
  · simpa using h1 y

theorem adjoint_Op (h : Adm k) : ContinuousLinearMap.adjoint (Op h) = Op h.adjoint := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 (fun g f => ?_) |>.symm
  rw [L2.inner_def, L2.inner_def]
  -- both sides are double integrals
  have hF : Integrable (fun p : ℝ × ℝ => conj (g p.1) * (k p.1 p.2 * f p.2)) (volume.prod volume) := by
    have hm : StronglyMeasurable fun p : ℝ × ℝ => conj (g p.1) * (k p.1 p.2 * f p.2) :=
      (Complex.continuous_conj.comp_stronglyMeasurable ((Lp.stronglyMeasurable g).comp_measurable measurable_fst)).mul (measurable_integrand h.meas f)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
    change ∫⁻ x, ∫⁻ y, ‖conj (g x) * (k x y * f y)‖ₑ < ∞
    have h1 : ∀ x, ∫⁻ y, ‖conj (g x) * (k x y * f y)‖ₑ = ‖g x‖ₑ * ∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ := fun x => by
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_congr fun y => ?_
      rw [eNorm_mul, eNorm_mul, RCLike.eNorm_conj]
    simp only [h1]
    have h2 := lintegral_mul_sq_le (μ := (volume : Measure ℝ)) (measurable_enorm_L2 g).aemeasurable
      (g := fun x => ∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ) (Measurable.lintegral_prod_right' (h.enorm.mul ((measurable_enorm_L2 f).comp measurable_snd))).aemeasurable
    have h3 := h2.trans_lt (ENNReal.mul_lt_top (lintegral_sq_lt_top g) (h.lintegral_lt_top f))
    by_contra h4
    rw [not_lt, top_le_iff] at h4
    rw [h4] at h3; simp at h3
  have e1 : ∫ x, inner ℂ (g x) (Op h f x) = ∫ x, ∫ y, conj (g x) * (k x y * f y) := by
    refine integral_congr_ae ?_
    filter_upwards [Op_ae h f] with x hx
    rw [hx, integral_const_mul, RCLike.inner_apply, mul_comm]
  have e2 : ∫ y, inner ℂ (Op h.adjoint g y) (f y) = ∫ y, ∫ x, conj (g x) * (k x y * f y) := by
    refine integral_congr_ae ?_
    filter_upwards [Op_ae h.adjoint g] with y hy
    rw [hy, RCLike.inner_apply, ← integral_conj, mul_comm, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [map_mul, Complex.conj_conj]; ring
  rw [e1, e2]
  exact (integral_integral_swap hF).symm

end Op

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

/-! ### One step of the discretized path integral as an operator -/

section Step

/-- The conditions on the potential on the line of integration: `Re V ≥ w² x² - C₀`, and `V` grows like a cubic polynomial. -/
structure Pot (V : ℝ → ℂ) (w C₀ L : ℝ) : Prop where
  cont : Continuous V
  hw : 0 < w
  hC₀ : 0 ≤ C₀
  hL : 0 ≤ L
  lower : ∀ x, w ^ 2 * x ^ 2 - C₀ ≤ (V x).re
  lip : ∀ x y, ‖V x - V y‖ ≤ L * |x - y| * ((1 + x ^ 2) * (1 + y ^ 2))

lemma Pot.conj {V : ℝ → ℂ} {w C₀ L : ℝ} (h : Pot V w C₀ L) : Pot (fun x => conj (V x)) w C₀ L where
  cont := Complex.continuous_conj.comp h.cont
  hw := h.hw
  hC₀ := h.hC₀
  hL := h.hL
  lower x := by rw [Complex.conj_re]; exact h.lower x
  lip x y := by rw [← map_sub, Complex.norm_conj]; exact h.lip x y

/-- The heat kernel. -/
noncomputable def heat (ε δ : ℝ) : ℝ := Real.sqrt (1 / (4 * Real.pi * ε)) * Real.exp (-(δ ^ 2 / (4 * ε)))

lemma heat_nonneg (ε δ : ℝ) : 0 ≤ heat ε δ := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

lemma heat_neg (ε δ : ℝ) : heat ε (-δ) = heat ε δ := by rw [heat, heat, neg_sq]

lemma continuous_heat (ε : ℝ) : Continuous (heat ε) := by unfold heat; fun_prop

lemma lintegral_heat {ε : ℝ} (hε : 0 < ε) : ∫⁻ δ, ENNReal.ofReal (heat ε δ) = 1 := by
  have hpi := Real.pi_pos
  have h1 : ∀ δ, heat ε δ = Real.sqrt (1 / (4 * Real.pi * ε)) * Real.exp (-(1 / (4 * ε)) * δ ^ 2) := fun δ => by
    rw [heat]; congr 2; ring
  have h0 : 0 < 1 / (4 * ε) := by positivity
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq h0).const_mul _) (Eventually.of_forall fun x => by positivity),
    integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity), ENNReal.ofReal_eq_one]
  rw [show 1 / (4 * Real.pi * ε) * (Real.pi / (1 / (4 * ε))) = 1 by field_simp, Real.sqrt_one]

lemma lintegral_heat_sub {ε : ℝ} (hε : 0 < ε) (x : ℝ) : ∫⁻ y, ENNReal.ofReal (heat ε (y - x)) = 1 := by
  rw [lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (heat ε y)) x, lintegral_heat hε]

lemma lintegral_heat_sub' {ε : ℝ} (hε : 0 < ε) (y : ℝ) : ∫⁻ x, ENNReal.ofReal (heat ε (y - x)) = 1 := by
  have h1 : ∀ x, heat ε (y - x) = heat ε (x - y) := fun x => by rw [← heat_neg]; congr 1; ring
  simp_rw [h1]; exact lintegral_heat_sub hε y

/-- One step: `(4πε)^(-1/2) exp {-(x-y)²/(4ε) - (ε/2) (V x + V y)}`. -/
noncomputable def bk (V : ℝ → ℂ) (ε x y : ℝ) : ℂ := (heat ε (y - x) : ℂ) * Complex.exp (-((ε / 2 : ℝ) * (V x + V y)))

variable {V : ℝ → ℂ} {w C₀ L ε : ℝ}

lemma norm_bk (V : ℝ → ℂ) (ε x y : ℝ) : ‖bk V ε x y‖ = heat ε (y - x) * Real.exp (-(ε / 2 * ((V x).re + (V y).re))) := by
  rw [bk, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heat_nonneg _ _), Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul, Complex.add_re]

lemma norm_bk_le_heat (h : Pot V w C₀ L) (hε : 0 < ε) (x y : ℝ) : ‖bk V ε x y‖ ≤ Real.exp (ε * C₀) * heat ε (y - x) := by
  rw [norm_bk, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (heat_nonneg _ _)
  have h1 := h.lower x
  have h2 := h.lower y
  have h3 : 0 ≤ w ^ 2 * x ^ 2 := by positivity
  have h4 : 0 ≤ w ^ 2 * y ^ 2 := by positivity
  nlinarith

lemma continuous_bk (h : Continuous V) (ε : ℝ) : Continuous fun p : ℝ × ℝ => bk V ε p.1 p.2 := by
  unfold bk
  exact (Complex.continuous_ofReal.comp ((continuous_heat ε).comp (continuous_snd.sub continuous_fst))).mul
    (Complex.continuous_exp.comp (continuous_const.mul ((h.comp continuous_fst).add (h.comp continuous_snd))).neg)

lemma measurable_bk (h : Continuous V) (ε : ℝ) : Measurable (Function.uncurry (bk V ε)) := (continuous_bk h ε).measurable

lemma enorm_bk_le_heat (h : Pot V w C₀ L) (hε : 0 < ε) (x y : ℝ) : ‖bk V ε x y‖ₑ ≤ ENNReal.ofReal (Real.exp (ε * C₀)) * ENNReal.ofReal (heat ε (y - x)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_bk_le_heat h hε x y)

lemma bk_row (h : Pot V w C₀ L) (hε : 0 < ε) (x : ℝ) : ∫⁻ y, ‖bk V ε x y‖ₑ ≤ ENNReal.ofReal (Real.exp (ε * C₀)) := by
  refine (lintegral_mono fun y => enorm_bk_le_heat h hε x y).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heat_sub hε, mul_one]

lemma bk_col (h : Pot V w C₀ L) (hε : 0 < ε) (y : ℝ) : ∫⁻ x, ‖bk V ε x y‖ₑ ≤ ENNReal.ofReal (Real.exp (ε * C₀)) := by
  refine (lintegral_mono fun x => enorm_bk_le_heat h hε x y).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heat_sub' hε, mul_one]

lemma adm_bk (h : Pot V w C₀ L) (hε : 0 < ε) : Adm (bk V ε) :=
  ⟨measurable_bk h.cont ε, _, ENNReal.ofReal_ne_top, bk_row h hε, bk_col h hε⟩

/-- **The operator of one step.** For `ε ≤ 0` it is zero by convention. -/
noncomputable def B (h : Pot V w C₀ L) (ε : ℝ) : L2R →L[ℂ] L2R := if hε : 0 < ε then Op (adm_bk h hε) else 0

lemma B_eq (h : Pot V w C₀ L) (hε : 0 < ε) : B h ε = Op (adm_bk h hε) := by rw [B, dite_eq_left hε]

lemma norm_B_le (h : Pot V w C₀ L) (hε : 0 < ε) : ‖B h ε‖ ≤ Real.exp (ε * C₀) := by
  rw [B_eq h hε]
  have h1 := norm_Op_le (adm_bk h hε) ENNReal.ofReal_ne_top (bk_row h hε) (bk_col h hε)
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1

lemma norm_pow_le_pow (X : L2R →L[ℂ] L2R) (n : ℕ) : ‖X ^ n‖ ≤ max 1 ‖X‖ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih (le_max_right _ _) (norm_nonneg _) (by positivity))

lemma norm_B_pow_le (h : Pot V w C₀ L) (hε : 0 < ε) (n : ℕ) : ‖B h ε ^ n‖ ≤ Real.exp (n * ε * C₀) := by
  have hC₀ := h.hC₀
  refine (norm_pow_le_pow _ n).trans ?_
  have h1 : max 1 ‖B h ε‖ ≤ Real.exp (ε * C₀) := max_le (Real.one_le_exp (by positivity)) (norm_B_le h hε)
  calc max 1 ‖B h ε‖ ^ n ≤ Real.exp (ε * C₀) ^ n := pow_le_pow_left₀ (by positivity) h1 n
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

lemma bk_symm (V : ℝ → ℂ) (ε x y : ℝ) : bk V ε y x = bk V ε x y := by
  rw [bk, bk, show x - y = -(y - x) by ring, heat_neg, add_comm (V y)]

lemma adjoint_B (h : Pot V w C₀ L) (hε : 0 < ε) : ContinuousLinearMap.adjoint (B h ε) = B h.conj ε := by
  rw [B_eq h hε, B_eq h.conj hε, adjoint_Op]
  have h1 : (fun x y => conj (bk V ε y x)) = bk (fun x => conj (V x)) ε := by
    funext x y
    rw [bk_symm, bk, bk, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, map_add]
  congr 1

/-! #### The comparison with the oscillator -/

/-- A lower bound of the real part of the potential by the potential `w² x² - C` of an oscillator. The frequency can be chosen freely, and the constant `C` can be negative. -/
def Low (V : ℝ → ℂ) (w C : ℝ) : Prop := 0 < w ∧ ∀ x, w ^ 2 * x ^ 2 - C ≤ (V x).re

lemma Pot.low (h : Pot V w C₀ L) : Low V w C₀ := ⟨h.hw, h.lower⟩

/-- The modulus of one step is at most the kernel of the oscillator with the frequency `w`. -/
lemma norm_bk_le_meh (h : Low V w C₀) (hε : 0 < ε) {s : ℝ} (hs : Real.sinh s = w * ε) (x y : ℝ) :
    ‖bk V ε x y‖ ≤ Real.exp (ε * C₀) * RingLaw.meh (w * Real.cosh s) (2 * s) x y := by
  have hw := h.1
  have hc := Real.cosh_pos s
  have hc2 : Real.cosh (2 * s) = 1 + 2 * (w * ε) ^ 2 := by rw [Real.cosh_two_mul, Real.cosh_sq, hs]; ring
  have hs2 : Real.sinh (2 * s) = 2 * (w * ε) * Real.cosh s := by rw [Real.sinh_two_mul, hs]
  have h1 : RingLaw.meh (w * Real.cosh s) (2 * s) x y =
      Real.sqrt (1 / (4 * Real.pi * ε)) * Real.exp (-((y - x) ^ 2 / (4 * ε) + ε * w ^ 2 / 2 * (x ^ 2 + y ^ 2))) := by
    have hpi := Real.pi_pos
    rw [RingLaw.meh, hc2, hs2]
    congr 2
    · field_simp; ring
    · field_simp; ring
  rw [norm_bk, h1, heat, mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
  have h2 := h.2 x
  have h3 := h.2 y
  nlinarith

omit V w C₀ L ε in
/-- The powers of an operator with a majorant. -/
lemma iterate_majorant {k : ℝ → ℝ → ℂ} (hk : Adm k) {m : ℕ → ℝ → ℝ → ℝ≥0∞} (hm : ∀ j, Measurable (Function.uncurry (m j))) (h0 : ∀ x y, ‖k x y‖ₑ ≤ m 0 x y)
    (hstep : ∀ j x z, ∫⁻ y, m 0 x y * m j y z ≤ m (j + 1) x z) (f : L2R) (j : ℕ) : ∀ᵐ x, ‖(Op hk ^ (j + 1)) f x‖ₑ ≤ ∫⁻ y, m j x y * ‖f y‖ₑ := by
  have hf := measurable_enorm_L2 f
  induction j with
  | zero =>
    rw [zero_add, pow_one]
    filter_upwards [enorm_Op_le hk f] with x hx
    exact hx.trans (lintegral_mono fun y => mul_le_mul_left (h0 x y) _)
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    generalize (Op hk ^ (j + 1)) f = g at ih
    filter_upwards [enorm_Op_le hk g] with x hx
    refine hx.trans ?_
    calc ∫⁻ y, ‖k x y‖ₑ * ‖g y‖ₑ ≤ ∫⁻ y, m 0 x y * ∫⁻ z, m j y z * ‖f z‖ₑ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ih] with y hy
          exact mul_le_mul' (h0 x y) hy
      _ = ∫⁻ y, ∫⁻ z, m 0 x y * (m j y z * ‖f z‖ₑ) := by
          refine lintegral_congr fun y => (lintegral_const_mul _ ?_).symm
          exact ((hm j).comp (measurable_const.prodMk measurable_id)).mul hf
      _ = ∫⁻ z, ∫⁻ y, m 0 x y * (m j y z * ‖f z‖ₑ) := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          exact ((hm 0).comp (measurable_const.prodMk measurable_fst)).mul ((hm j).mul (hf.comp measurable_snd))
      _ = ∫⁻ z, (∫⁻ y, m 0 x y * m j y z) * ‖f z‖ₑ := by
          refine lintegral_congr fun z => ?_
          rw [← lintegral_mul_const' _ _ eNorm_ne_top]
          exact lintegral_congr fun y => by rw [mul_assoc]
      _ ≤ _ := lintegral_mono fun z => mul_le_mul_left (hstep j x z) _

/-- **The powers of one step are dominated by the oscillator**, for every lower bound `Re V ≥ w'² x² - C'`. -/
theorem enorm_B_pow_le (h : Pot V w C₀ L) {w' C' : ℝ} (hl : Low V w' C') (hε : 0 < ε) {s : ℝ} (hs0 : 0 < s) (hs : Real.sinh s = w' * ε) (f : L2R) (j : ℕ) : ∀ᵐ x, ‖(B h ε ^ (j + 1)) f x‖ₑ ≤
    ∫⁻ y, ENNReal.ofReal (Real.exp (((j + 1 : ℕ) : ℝ) * ε * C') * RingLaw.meh (w' * Real.cosh s) (((j + 1 : ℕ) : ℝ) * (2 * s)) x y) * ‖f y‖ₑ := by
  have hσ : 0 < w' * Real.cosh s := mul_pos hl.1 (Real.cosh_pos s)
  rw [B_eq h hε]
  refine iterate_majorant (adm_bk h hε) (m := fun j x y => ENNReal.ofReal (Real.exp (((j + 1 : ℕ) : ℝ) * ε * C') * RingLaw.meh (w' * Real.cosh s) (((j + 1 : ℕ) : ℝ) * (2 * s)) x y))
    (fun j => (continuous_const.mul (RingLaw.continuous_meh _ _)).measurable.ennreal_ofReal) (fun x y => ?_) (fun j x z => le_of_eq ?_) f j
  · rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_bk_le_meh hl hε hs x y).trans (le_of_eq ?_))
    push_cast; ring_nf
  · have e1 : ∀ y, ENNReal.ofReal (Real.exp (((0 + 1 : ℕ) : ℝ) * ε * C') * RingLaw.meh (w' * Real.cosh s) (((0 + 1 : ℕ) : ℝ) * (2 * s)) x y) *
        ENNReal.ofReal (Real.exp (((j + 1 : ℕ) : ℝ) * ε * C') * RingLaw.meh (w' * Real.cosh s) (((j + 1 : ℕ) : ℝ) * (2 * s)) y z) =
        ENNReal.ofReal (Real.exp (((j + 1 + 1 : ℕ) : ℝ) * ε * C')) * (ENNReal.ofReal (RingLaw.meh (w' * Real.cosh s) (2 * s) x y) * ENNReal.ofReal (RingLaw.meh (w' * Real.cosh s) (((j + 1 : ℕ) : ℝ) * (2 * s)) y z)) := fun y => by
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (RingLaw.meh_nonneg _ _ _ _)), ← ENNReal.ofReal_mul (RingLaw.meh_nonneg _ _ _ _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      have e2 : Real.exp (((j + 1 + 1 : ℕ) : ℝ) * ε * C') = Real.exp (((0 + 1 : ℕ) : ℝ) * ε * C') * Real.exp (((j + 1 : ℕ) : ℝ) * ε * C') := by rw [← Real.exp_add]; congr 1; push_cast; ring
      have e3 : ((0 + 1 : ℕ) : ℝ) * (2 * s) = 2 * s := by push_cast; ring
      rw [e2, e3]; ring
    rw [lintegral_congr e1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, RingLaw.lintegral_meh_mul hσ (by positivity) (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 3; push_cast; ring

end Step

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

/-! ### Halving the step -/

section Weights

/-- The weight `1 + x²`. -/
noncomputable def om (x : ℝ) : ℝ := 1 + x ^ 2

lemma one_le_om (x : ℝ) : 1 ≤ om x := by unfold om; nlinarith [sq_nonneg x]
lemma om_pos (x : ℝ) : 0 < om x := one_pos.trans_le (one_le_om x)
lemma om_neg (x : ℝ) : om (-x) = om x := by unfold om; ring
lemma om_sub_comm (x y : ℝ) : om (x - y) = om (y - x) := by rw [← om_neg]; congr 1; ring

lemma peetre (x y : ℝ) : om x ≤ 2 * om (x - y) * om y := by
  unfold om; nlinarith [sq_nonneg (x - 2 * y), sq_nonneg ((x - y) * y)]

lemma inv_om_le (x y : ℝ) : (om x)⁻¹ ≤ 2 * om (x - y) * (om y)⁻¹ := by
  have h1 := peetre y x
  rw [om_sub_comm] at h1
  rw [inv_le_iff_one_le_mul₀ (om_pos x)]
  calc (1 : ℝ) = om y * (om y)⁻¹ := (mul_inv_cancel₀ (om_pos y).ne').symm
    _ ≤ (2 * om (x - y) * om x) * (om y)⁻¹ := by gcongr; exact (inv_pos.2 (om_pos y)).le
    _ = _ := by ring

lemma exp_weight {c : ℝ} (hc : 0 < c) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, om x ^ k * Real.exp (-(c * x ^ 2)) ≤ C := by
  refine ⟨Real.exp c * (k.factorial / c ^ k), by positivity, fun x => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (c * om x) (mul_nonneg hc.le (om_pos x).le) k
  have h2 : Real.exp (c * om x) = Real.exp c * Real.exp (c * x ^ 2) := by rw [← Real.exp_add]; congr 1; unfold om; ring
  rw [h2, mul_pow, div_le_iff₀ (by positivity)] at h1
  have h3 : om x ^ k ≤ Real.exp c * (k.factorial / c ^ k) * Real.exp (c * x ^ 2) := by
    rw [← mul_le_mul_iff_right₀ (pow_pos hc k)]
    calc c ^ k * om x ^ k ≤ Real.exp c * Real.exp (c * x ^ 2) * k.factorial := h1
      _ = _ := by field_simp
  calc om x ^ k * Real.exp (-(c * x ^ 2)) ≤ (Real.exp c * (k.factorial / c ^ k) * Real.exp (c * x ^ 2)) * Real.exp (-(c * x ^ 2)) := by gcongr
    _ = Real.exp c * (k.factorial / c ^ k) * (Real.exp (c * x ^ 2) * Real.exp (-(c * x ^ 2))) := by ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma heat_four {s : ℝ} (hs : 0 < s) (δ : ℝ) : heat s δ = 2 * heat (4 * s) δ * Real.exp (-(3 * δ ^ 2 / (16 * s))) := by
  have hpi := Real.pi_pos
  have h1 : Real.sqrt (1 / (4 * Real.pi * s)) = 2 * Real.sqrt (1 / (4 * Real.pi * (4 * s))) := by
    rw [show 1 / (4 * Real.pi * s) = 2 ^ 2 * (1 / (4 * Real.pi * (4 * s))) by field_simp; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h2 : Real.exp (-(δ ^ 2 / (4 * s))) = Real.exp (-(δ ^ 2 / (4 * (4 * s)))) * Real.exp (-(3 * δ ^ 2 / (16 * s))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [heat, heat, h1, h2]; ring

/-- Moments of the heat kernel: a power of the distance gives a power of the square root of the time. -/
lemma heat_moment {T : ℝ} (hT : 0 < T) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ T → ∀ δ : ℝ,
    heat s δ * om δ ^ k ≤ C * heat (4 * s) δ ∧ heat s δ * |δ| * om δ ^ k ≤ C * Real.sqrt s * heat (4 * s) δ := by
  obtain ⟨C, hC, h⟩ := exp_weight (c := 1 / (16 * T)) (by positivity) k
  refine ⟨4 * C, by positivity, fun s hs hsT δ => ?_⟩
  have h0 := heat_nonneg (4 * s) δ
  have e0 : 1 / (16 * T) * δ ^ 2 ≤ δ ^ 2 / (16 * s) := by
    rw [one_div_mul_eq_div]; gcongr
  have e1 : om δ ^ k * Real.exp (-(3 * δ ^ 2 / (16 * s))) ≤ C := by
    refine le_trans ?_ (h δ)
    have := om_pos δ
    gcongr
    have : 0 ≤ δ ^ 2 / (16 * s) := by positivity
    calc 1 / (16 * T) * δ ^ 2 ≤ δ ^ 2 / (16 * s) := e0
      _ ≤ 3 * δ ^ 2 / (16 * s) := by rw [mul_div_assoc]; linarith
  have e2 : |δ| * om δ ^ k * Real.exp (-(3 * δ ^ 2 / (16 * s))) ≤ 2 * Real.sqrt s * C := by
    have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    have h3 : |δ| * Real.exp (-(δ ^ 2 / (16 * s))) ≤ 2 * Real.sqrt s := by
      set u := |δ| / (4 * Real.sqrt s) with hu
      have h4 : δ ^ 2 / (16 * s) = u ^ 2 := by rw [hu, div_pow, mul_pow, Real.sq_sqrt hs.le, sq_abs]; norm_num
      have h5 : |δ| = 4 * Real.sqrt s * u := by rw [hu]; field_simp
      have h6 : 2 * u ≤ Real.exp (u ^ 2) := by nlinarith [Real.add_one_le_exp (u ^ 2), sq_nonneg (u - 1)]
      rw [h4, h5, Real.exp_neg]
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith
    have h7 : om δ ^ k * Real.exp (-(2 * δ ^ 2 / (16 * s))) ≤ C := by
      refine le_trans ?_ (h δ)
      have := om_pos δ
      gcongr
      have : 0 ≤ δ ^ 2 / (16 * s) := by positivity
      calc 1 / (16 * T) * δ ^ 2 ≤ δ ^ 2 / (16 * s) := e0
        _ ≤ 2 * δ ^ 2 / (16 * s) := by rw [mul_div_assoc]; linarith
    calc |δ| * om δ ^ k * Real.exp (-(3 * δ ^ 2 / (16 * s))) = (|δ| * Real.exp (-(δ ^ 2 / (16 * s)))) * (om δ ^ k * Real.exp (-(2 * δ ^ 2 / (16 * s)))) := by
          rw [show -(3 * δ ^ 2 / (16 * s)) = -(δ ^ 2 / (16 * s)) + -(2 * δ ^ 2 / (16 * s)) by ring, Real.exp_add]; ring
      _ ≤ (2 * Real.sqrt s) * C := mul_le_mul h3 h7 (mul_nonneg (pow_nonneg (om_pos δ).le k) (Real.exp_pos _).le) (by positivity)
  rw [heat_four hs]
  constructor
  · calc 2 * heat (4 * s) δ * Real.exp (-(3 * δ ^ 2 / (16 * s))) * om δ ^ k = 2 * heat (4 * s) δ * (om δ ^ k * Real.exp (-(3 * δ ^ 2 / (16 * s)))) := by ring
      _ ≤ 2 * heat (4 * s) δ * C := by gcongr
      _ ≤ 4 * C * heat (4 * s) δ := by nlinarith [mul_nonneg h0 hC]
  · calc 2 * heat (4 * s) δ * Real.exp (-(3 * δ ^ 2 / (16 * s))) * |δ| * om δ ^ k = 2 * heat (4 * s) δ * (|δ| * om δ ^ k * Real.exp (-(3 * δ ^ 2 / (16 * s)))) := by ring
      _ ≤ 2 * heat (4 * s) δ * (2 * Real.sqrt s * C) := by gcongr
      _ = _ := by ring

/-- The estimate behind the comparison of two steps with one step. -/
lemma weight_le {T : ℝ} (hT : 0 < T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → s₁ + s₂ ≤ T → ∀ x y z : ℝ,
    heat s₁ (y - x) * heat s₂ (z - y) * (s₂ * (|x - y| * (om x * om y)) + s₁ * (|z - y| * (om z * om y))) * (om z)⁻¹ ^ 4 ≤
      C * ((s₁ + s₂) * Real.sqrt (s₁ + s₂)) * (om x)⁻¹ ^ 2 * (heat (4 * s₁) (y - x) * heat (4 * s₂) (z - y)) := by
  obtain ⟨C₂, hC₂, h2⟩ := heat_moment hT 2
  obtain ⟨C₃, hC₃, h3⟩ := heat_moment hT 3
  obtain ⟨C₄, hC₄, h4⟩ := heat_moment hT 4
  refine ⟨128 * C₃ * C₄ + 32 * C₂ * C₃, by positivity, fun s₁ s₂ hs₁ hs₂ hsT x y z => ?_⟩
  have hs₁T : s₁ ≤ T := by linarith
  have hs₂T : s₂ ≤ T := by linarith
  have ox := om_pos x
  have oy := om_pos y
  have oz := om_pos z
  set a := om (y - x) with ha
  set b := om (z - y) with hb
  have ha1 : 1 ≤ a := one_le_om _
  have hb1 : 1 ≤ b := one_le_om _
  have p1 : (om z)⁻¹ ≤ 2 * b * (om y)⁻¹ := inv_om_le z y
  have p2 : (om y)⁻¹ ≤ 2 * a * (om x)⁻¹ := inv_om_le y x
  have ix : 0 < (om x)⁻¹ := inv_pos.2 ox
  have iy : 0 < (om y)⁻¹ := inv_pos.2 oy
  have iz : 0 < (om z)⁻¹ := inv_pos.2 oz
  have hx1 : om x * (om x)⁻¹ = 1 := mul_inv_cancel₀ ox.ne'
  have hy1 : om y * (om y)⁻¹ = 1 := mul_inv_cancel₀ oy.ne'
  have hz1 : om z * (om z)⁻¹ = 1 := mul_inv_cancel₀ oz.ne'
  have t1 : |x - y| * (om x * om y) * (om z)⁻¹ ^ 4 ≤ 128 * (|y - x| * a ^ 3) * b ^ 4 * (om x)⁻¹ ^ 2 := by
    rw [abs_sub_comm]
    calc |y - x| * (om x * om y) * (om z)⁻¹ ^ 4 ≤ |y - x| * (om x * om y) * (2 * b * (om y)⁻¹) ^ 4 := by gcongr
      _ = 16 * |y - x| * b ^ 4 * om x * (om y * (om y)⁻¹) * (om y)⁻¹ ^ 3 := by ring
      _ = 16 * |y - x| * b ^ 4 * om x * (om y)⁻¹ ^ 3 := by rw [hy1, mul_one]
      _ ≤ 16 * |y - x| * b ^ 4 * om x * (2 * a * (om x)⁻¹) ^ 3 := by gcongr
      _ = 128 * (|y - x| * a ^ 3) * b ^ 4 * (om x * (om x)⁻¹) * (om x)⁻¹ ^ 2 := by ring
      _ = _ := by rw [hx1, mul_one]
  have t2 : |z - y| * (om z * om y) * (om z)⁻¹ ^ 4 ≤ 32 * (|z - y| * b ^ 3) * a ^ 2 * (om x)⁻¹ ^ 2 := by
    calc |z - y| * (om z * om y) * (om z)⁻¹ ^ 4 = |z - y| * om y * (om z * (om z)⁻¹) * (om z)⁻¹ ^ 3 := by ring
      _ = |z - y| * om y * (om z)⁻¹ ^ 3 := by rw [hz1, mul_one]
      _ ≤ |z - y| * om y * (2 * b * (om y)⁻¹) ^ 3 := by gcongr
      _ = 8 * (|z - y| * b ^ 3) * (om y * (om y)⁻¹) * (om y)⁻¹ ^ 2 := by ring
      _ = 8 * (|z - y| * b ^ 3) * (om y)⁻¹ ^ 2 := by rw [hy1, mul_one]
      _ ≤ 8 * (|z - y| * b ^ 3) * (2 * a * (om x)⁻¹) ^ 2 := by gcongr
      _ = _ := by ring
  have g1 := heat_nonneg s₁ (y - x)
  have g2 := heat_nonneg s₂ (z - y)
  have g3 := heat_nonneg (4 * s₁) (y - x)
  have g4 := heat_nonneg (4 * s₂) (z - y)
  have q := Real.sqrt_nonneg (s₁ + s₂)
  have q₁ : Real.sqrt s₁ ≤ Real.sqrt (s₁ + s₂) := Real.sqrt_le_sqrt (by linarith)
  have q₂ : Real.sqrt s₂ ≤ Real.sqrt (s₁ + s₂) := Real.sqrt_le_sqrt (by linarith)
  have u1 : (heat s₁ (y - x) * |y - x| * a ^ 3) * (heat s₂ (z - y) * b ^ 4) ≤ (C₃ * Real.sqrt (s₁ + s₂) * heat (4 * s₁) (y - x)) * (C₄ * heat (4 * s₂) (z - y)) :=
    mul_le_mul ((h3 s₁ hs₁ hs₁T _).2.trans (by gcongr)) (h4 s₂ hs₂ hs₂T _).1 (by positivity) (by positivity)
  have u2 : (heat s₁ (y - x) * a ^ 2) * (heat s₂ (z - y) * |z - y| * b ^ 3) ≤ (C₂ * heat (4 * s₁) (y - x)) * (C₃ * Real.sqrt (s₁ + s₂) * heat (4 * s₂) (z - y)) :=
    mul_le_mul (h2 s₁ hs₁ hs₁T _).1 ((h3 s₂ hs₂ hs₂T _).2.trans (by gcongr)) (by positivity) (by positivity)
  have v1 : s₂ ≤ s₁ + s₂ := by linarith
  have v2 : s₁ ≤ s₁ + s₂ := by linarith
  calc heat s₁ (y - x) * heat s₂ (z - y) * (s₂ * (|x - y| * (om x * om y)) + s₁ * (|z - y| * (om z * om y))) * (om z)⁻¹ ^ 4
      = heat s₁ (y - x) * heat s₂ (z - y) * (s₂ * (|x - y| * (om x * om y) * (om z)⁻¹ ^ 4) + s₁ * (|z - y| * (om z * om y) * (om z)⁻¹ ^ 4)) := by ring
    _ ≤ heat s₁ (y - x) * heat s₂ (z - y) * ((s₁ + s₂) * (128 * (|y - x| * a ^ 3) * b ^ 4 * (om x)⁻¹ ^ 2) + (s₁ + s₂) * (32 * (|z - y| * b ^ 3) * a ^ 2 * (om x)⁻¹ ^ 2)) := by gcongr
    _ = (s₁ + s₂) * (om x)⁻¹ ^ 2 * (128 * ((heat s₁ (y - x) * |y - x| * a ^ 3) * (heat s₂ (z - y) * b ^ 4)) + 32 * ((heat s₁ (y - x) * a ^ 2) * (heat s₂ (z - y) * |z - y| * b ^ 3))) := by ring
    _ ≤ (s₁ + s₂) * (om x)⁻¹ ^ 2 * (128 * ((C₃ * Real.sqrt (s₁ + s₂) * heat (4 * s₁) (y - x)) * (C₄ * heat (4 * s₂) (z - y))) +
          32 * ((C₂ * heat (4 * s₁) (y - x)) * (C₃ * Real.sqrt (s₁ + s₂) * heat (4 * s₂) (z - y)))) := by gcongr
    _ = _ := by ring

/-- The heat kernels form a semigroup. -/
lemma heat_semigroup {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (x z : ℝ) : Integrable (fun y => heat s₁ (y - x) * heat s₂ (z - y)) ∧ ∫ y, heat s₁ (y - x) * heat s₂ (z - y) = heat (s₁ + s₂) (z - x) := by
  have hpi := Real.pi_pos
  have hS : 0 < s₁ + s₂ := by linarith
  have h1 : ∀ y, heat s₁ (y - x) * heat s₂ (z - y) = (Real.sqrt (1 / (4 * Real.pi * s₁)) * Real.sqrt (1 / (4 * Real.pi * s₂)) * Real.exp (-((z - x) ^ 2 / (4 * (s₁ + s₂))))) *
      Real.exp (-((s₁ + s₂) / (4 * s₁ * s₂)) * (y - (s₂ * x + s₁ * z) / (s₁ + s₂)) ^ 2) := fun y => by
    rw [heat, heat]
    have h3 : Real.exp (-((y - x) ^ 2 / (4 * s₁))) * Real.exp (-((z - y) ^ 2 / (4 * s₂))) = Real.exp (-((z - x) ^ 2 / (4 * (s₁ + s₂)))) * Real.exp (-((s₁ + s₂) / (4 * s₁ * s₂)) * (y - (s₂ * x + s₁ * z) / (s₁ + s₂)) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    calc _ = Real.sqrt (1 / (4 * Real.pi * s₁)) * Real.sqrt (1 / (4 * Real.pi * s₂)) * (Real.exp (-((y - x) ^ 2 / (4 * s₁))) * Real.exp (-((z - y) ^ 2 / (4 * s₂)))) := by ring
      _ = _ := by rw [h3]; ring
  have h0 : 0 < (s₁ + s₂) / (4 * s₁ * s₂) := by positivity
  simp_rw [h1]
  refine ⟨((integrable_exp_neg_mul_sq h0).comp_sub_right _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => Real.exp (-((s₁ + s₂) / (4 * s₁ * s₂)) * y ^ 2)), integral_gaussian, heat]
  have h3 : Real.sqrt (1 / (4 * Real.pi * s₁)) * Real.sqrt (1 / (4 * Real.pi * s₂)) * Real.sqrt (Real.pi / ((s₁ + s₂) / (4 * s₁ * s₂))) = Real.sqrt (1 / (4 * Real.pi * (s₁ + s₂))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  rw [mul_right_comm, h3]

/-- The exponential function in a half-plane. -/
lemma norm_exp_sub_le {a b : ℂ} {M : ℝ} (ha : a.re ≤ M) (hb : b.re ≤ M) : ‖Complex.exp a - Complex.exp b‖ ≤ Real.exp M * ‖a - b‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := {z : ℂ | z.re ≤ M}) (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by rw [Complex.norm_exp]; exact Real.exp_le_exp.2 hz) (convex_halfSpace_re_le M) hb ha

/-- A bound with the weight gives a bound of the norm. -/
lemma norm_le_of_weight {g : L2R} {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ x, ‖g x‖ ≤ c * (om x)⁻¹ ^ 2) : ‖g‖ ≤ c * Real.sqrt Real.pi := by
  have h1 : ‖g‖ₑ ^ 2 ≤ ENNReal.ofReal (c ^ 2 * Real.pi) := by
    rw [enorm_sq, ← integral_univ_inv_one_add_sq, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall fun x => by positivity)]
    refine lintegral_mono_ae ?_
    filter_upwards [h] with x hx
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (om x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_om x)
    have h3 : 0 < (om x)⁻¹ := inv_pos.2 (om_pos x)
    calc ‖g x‖ ^ 2 ≤ (c * (om x)⁻¹ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = c ^ 2 * ((om x)⁻¹ * (om x)⁻¹ ^ 3) := by ring
      _ ≤ c ^ 2 * ((om x)⁻¹ * 1) := by gcongr; exact pow_le_one₀ h3.le h2
      _ = _ := by rw [mul_one]; rfl
  have h2 : ‖g‖ ^ 2 ≤ c ^ 2 * Real.pi := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  calc ‖g‖ = Real.sqrt (‖g‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (c ^ 2 * Real.pi) := Real.sqrt_le_sqrt h2
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

end Weights

section Steps

/-- Two steps minus one step, for general kernels. -/
lemma Op_mul_sub_ae {k₁ k₂ k' : ℝ → ℝ → ℂ} (hk₁ : Adm k₁) (hk₂ : Adm k₂) (hk' : Adm k') (g : L2R) (hF : ∀ x, Integrable (fun p : ℝ × ℝ => k₁ x p.1 * k₂ p.1 p.2 * g p.2) (volume.prod volume)) :
    ∀ᵐ x, (Op hk₁ * Op hk₂ - Op hk') g x = ∫ z, ((∫ y, k₁ x y * k₂ y z) - k' x z) * g z := by
  have e1 := Op_ae hk₂ g
  filter_upwards [Op_ae hk₁ (Op hk₂ g), Op_ae hk' g, hk'.ae_integrable g, Lp.coeFn_sub (Op hk₁ (Op hk₂ g)) (Op hk' g)] with x hx0 hx2 hxi hxs
  have hB2 : Op hk₁ (Op hk₂ g) x = ∫ z, (∫ y, k₁ x y * k₂ y z) * g z := by
    rw [hx0]
    have e3 : ∫ y, k₁ x y * Op hk₂ g y = ∫ y, ∫ z, k₁ x y * k₂ y z * g z := by
      refine integral_congr_ae ?_
      filter_upwards [e1] with y hy
      rw [hy, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z => by beta_reduce; ring)
    rw [e3, integral_integral_swap (hF x)]
    exact integral_congr_ae (Eventually.of_forall fun z => integral_mul_const (g z) fun y => k₁ x y * k₂ y z)
  have hint1 : Integrable fun z => (∫ y, k₁ x y * k₂ y z) * g z := by
    have e4 : (fun z => (∫ y, k₁ x y * k₂ y z) * g z) = fun z => ∫ y, k₁ x y * k₂ y z * g z := funext fun z => (integral_mul_const (g z) fun y => k₁ x y * k₂ y z).symm
    rw [e4]
    exact (hF x).integral_prod_right
  have hop : (Op hk₁ * Op hk₂ - Op hk') g = Op hk₁ (Op hk₂ g) - Op hk' g := rfl
  rw [hop, hxs, Pi.sub_apply, hB2, hx2, ← integral_sub hint1 hxi]
  exact integral_congr_ae (Eventually.of_forall fun z => (sub_mul _ _ _).symm)

lemma lintegral_two_heat {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (x : ℝ) : ∫⁻ y, ∫⁻ z, ENNReal.ofReal (heat t₁ (y - x) * heat t₂ (z - y)) = 1 := by
  have e3 : ∀ y, ∫⁻ z, ENNReal.ofReal (heat t₁ (y - x) * heat t₂ (z - y)) = ENNReal.ofReal (heat t₁ (y - x)) := fun y => by
    simp_rw [ENNReal.ofReal_mul (heat_nonneg t₁ (y - x))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heat_sub ht₂, mul_one]
  simp_rw [e3]; exact lintegral_heat_sub ht₁ x

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

/-- The product of two steps is integrable. -/
lemma integrable_two_steps {k₁ k₂ : ℝ → ℝ → ℂ} (hk₁ : Measurable (Function.uncurry k₁)) (hk₂ : Measurable (Function.uncurry k₂)) {s₁ s₂ M₁ M₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ x y, ‖k₁ x y‖ ≤ M₁ * heat s₁ (y - x)) (hb₂ : ∀ x y, ‖k₂ x y‖ ≤ M₂ * heat s₂ (y - x)) {g : L2R} {A : ℝ} (hA : 0 ≤ A)
    (hgA : ∀ᵐ z, ‖g z‖ ≤ A) (x : ℝ) : Integrable (fun p : ℝ × ℝ => k₁ x p.1 * k₂ p.1 p.2 * g p.2) (volume.prod volume) := by
  have m1 : StronglyMeasurable fun p : ℝ × ℝ => k₁ x p.1 := (hk₁.comp (measurable_const.prodMk measurable_fst)).stronglyMeasurable
  have m2 : StronglyMeasurable fun p : ℝ × ℝ => k₂ p.1 p.2 := hk₂.stronglyMeasurable
  have m3 : StronglyMeasurable fun p : ℝ × ℝ => g p.2 := (Lp.stronglyMeasurable g).comp_measurable measurable_snd
  have hFm : StronglyMeasurable fun p : ℝ × ℝ => k₁ x p.1 * k₂ p.1 p.2 * g p.2 := (m1.mul m2).mul m3
  refine ⟨hFm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hFm.eNorm.aemeasurable]
  have e3 : ∫⁻ y, ∫⁻ z, ‖k₁ x y * k₂ y z * g z‖ₑ ≤ ENNReal.ofReal (M₁ * M₂ * A) * ∫⁻ y, ∫⁻ z, ENNReal.ofReal (heat s₁ (y - x) * heat s₂ (z - y)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hgA] with z hz
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul]
    have f1 := hb₁ x y
    have f2 := hb₂ y z
    have f3 := heat_nonneg s₁ (y - x)
    have f4 := heat_nonneg s₂ (z - y)
    calc ‖k₁ x y‖ * ‖k₂ y z‖ * ‖g z‖ ≤ (M₁ * heat s₁ (y - x)) * (M₂ * heat s₂ (z - y)) * A := by gcongr
      _ = _ := by ring
  refine lt_of_le_of_lt e3 ?_
  rw [lintegral_two_heat hs₁ hs₂, mul_one]; exact ENNReal.ofReal_lt_top

/-- The kernel of the difference. -/
lemma kernel_two_steps (h : Pot V w C₀ L) {T s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hsT : s₁ + s₂ ≤ T) (x z : ℝ) : ‖(∫ y, bk V s₁ x y * bk V s₂ y z) - bk V (s₁ + s₂) x z‖ₑ ≤
    ∫⁻ y, ENNReal.ofReal (Real.exp (T * C₀) * (L / 2) * (heat s₁ (y - x) * heat s₂ (z - y) * (s₂ * (|x - y| * (om x * om y)) + s₁ * (|z - y| * (om z * om y))))) := by
  have hC₀ := h.hC₀
  have hL := h.hL
  obtain ⟨i1, i2⟩ := heat_semigroup hs₁ hs₂ x z
  obtain ⟨E₂, hE₂⟩ : ∃ E₂, E₂ = Complex.exp (-(((s₁ + s₂) / 2 : ℝ) * (V x + V z))) := ⟨_, rfl⟩
  have e4 : bk V (s₁ + s₂) x z = ∫ y, ((heat s₁ (y - x) * heat s₂ (z - y) : ℝ) : ℂ) * E₂ := by
    rw [integral_mul_const, integral_complex_ofReal, i2, bk, hE₂]
  have e5 : ∀ y, bk V s₁ x y * bk V s₂ y z = ((heat s₁ (y - x) * heat s₂ (z - y) : ℝ) : ℂ) * Complex.exp (-((s₁ / 2 : ℝ) * (V x + V y)) + -((s₂ / 2 : ℝ) * (V y + V z))) := fun y => by
    rw [bk, bk, Complex.exp_add]; push_cast; ring
  have hre : ∀ (s : ℝ), 0 < s → ∀ v v', (-((s / 2 : ℝ) * (V v + V v'))).re ≤ s * C₀ := fun s hs v v' => by
    rw [Complex.neg_re, Complex.re_ofReal_mul, Complex.add_re]
    have l1 := h.lower v
    have l2 := h.lower v'
    have l3 : 0 ≤ w ^ 2 * v ^ 2 := by positivity
    have l4 : 0 ≤ w ^ 2 * v' ^ 2 := by positivity
    nlinarith
  have hsT' : (s₁ + s₂) * C₀ ≤ T * C₀ := by gcongr
  have i3 : Integrable fun y => bk V s₁ x y * bk V s₂ y z := by
    refine (i1.const_mul (Real.exp (s₁ * C₀) * Real.exp (s₂ * C₀))).mono' ((((continuous_bk h.cont s₁).comp (continuous_const.prodMk continuous_id)).mul ((continuous_bk h.cont s₂).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    have f1 := norm_bk_le_heat h hs₁ x y
    have f2 := norm_bk_le_heat h hs₂ y z
    have f3 := heat_nonneg s₁ (y - x)
    have f4 := heat_nonneg s₂ (z - y)
    calc ‖bk V s₁ x y‖ * ‖bk V s₂ y z‖ ≤ (Real.exp (s₁ * C₀) * heat s₁ (y - x)) * (Real.exp (s₂ * C₀) * heat s₂ (z - y)) := by gcongr
      _ = _ := by ring
  have i4 : Integrable fun y => ((heat s₁ (y - x) * heat s₂ (z - y) : ℝ) : ℂ) * E₂ := i1.ofReal.mul_const E₂
  rw [e4, ← integral_sub i3 i4]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have f3 := heat_nonneg s₁ (y - x)
  have f4 := heat_nonneg s₂ (z - y)
  rw [e5, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg f3 f4), hE₂]
  have f5 : ‖Complex.exp (-((s₁ / 2 : ℝ) * (V x + V y)) + -((s₂ / 2 : ℝ) * (V y + V z))) - Complex.exp (-(((s₁ + s₂) / 2 : ℝ) * (V x + V z)))‖ ≤
      Real.exp (T * C₀) * (s₂ / 2 * (L * |x - y| * (om x * om y)) + s₁ / 2 * (L * |z - y| * (om z * om y))) := by
    refine (norm_exp_sub_le (M := T * C₀) ?_ ?_).trans ?_
    · rw [Complex.add_re]; have := hre s₁ hs₁ x y; have := hre s₂ hs₂ y z; linarith
    · have := hre (s₁ + s₂) (by linarith) x z
      linarith
    · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have f6 : -((s₁ / 2 : ℝ) * (V x + V y)) + -((s₂ / 2 : ℝ) * (V y + V z)) - -(((s₁ + s₂) / 2 : ℝ) * (V x + V z)) = ((s₂ / 2 : ℝ) : ℂ) * (V x - V y) + ((s₁ / 2 : ℝ) : ℂ) * (V z - V y) := by push_cast; ring
      rw [f6]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < s₂ / 2 by positivity)]
        exact mul_le_mul_of_nonneg_left (h.lip x y) (by positivity)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < s₁ / 2 by positivity)]
        exact mul_le_mul_of_nonneg_left (h.lip z y) (by positivity)
  refine (mul_le_mul_of_nonneg_left f5 (mul_nonneg f3 f4)).trans (le_of_eq (by ring))

/-- **Two steps and one step.** On functions that decay, two steps of the lengths `s₁` and `s₂` differ from one step of the length `s₁ + s₂` by `O((s₁ + s₂)^(3/2))`. -/
theorem two_steps (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → s₁ + s₂ ≤ T → ∀ (g : L2R) (A : ℝ), 0 ≤ A →
    (∀ᵐ z, ‖g z‖ ≤ A * (om z)⁻¹ ^ 4) → ‖(B h s₁ * B h s₂ - B h (s₁ + s₂)) g‖ ≤ C * A * ((s₁ + s₂) * Real.sqrt (s₁ + s₂)) := by
  obtain ⟨C, hC, hW⟩ := weight_le hT
  have hL := h.hL
  have hC₀ := h.hC₀
  refine ⟨Real.exp (T * C₀) * (L / 2) * C * Real.sqrt Real.pi, by positivity, fun s₁ s₂ hs₁ hs₂ hsT g A hA hg => ?_⟩
  have hS : 0 < s₁ + s₂ := by positivity
  have hq := Real.sqrt_nonneg (s₁ + s₂)
  -- the majorant
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (T * C₀) * (L / 2) * (C * ((s₁ + s₂) * Real.sqrt (s₁ + s₂))) * A := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hgA : ∀ᵐ z, ‖g z‖ ≤ A := by
    filter_upwards [hg] with z hz
    exact hz.trans (mul_le_of_le_one_right hA (pow_le_one₀ (inv_pos.2 (om_pos z)).le (inv_le_one_of_one_le₀ (one_le_om z))))
  have key : ∀ᵐ x, ‖(B h s₁ * B h s₂ - B h (s₁ + s₂)) g x‖ ≤ c * (om x)⁻¹ ^ 2 := by
    rw [B_eq h hs₁, B_eq h hs₂, B_eq h hS]
    filter_upwards [Op_mul_sub_ae (adm_bk h hs₁) (adm_bk h hs₂) (adm_bk h hS) g (integrable_two_steps (measurable_bk h.cont s₁) (measurable_bk h.cont s₂) hs₁ hs₂ (Real.exp_pos _).le (Real.exp_pos _).le
      (norm_bk_le_heat h hs₁) (norm_bk_le_heat h hs₂) hA hgA)] with x e6
    have ox := inv_pos.2 (om_pos x)
    have hheat : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (heat (4 * s₁) (p.1 - x) * heat (4 * s₂) (p.2 - p.1)) :=
      ((((continuous_heat _).comp (continuous_fst.sub continuous_const)).mul ((continuous_heat _).comp (continuous_snd.sub continuous_fst))).measurable).ennreal_ofReal
    have e7 : ‖(Op (adm_bk h hs₁) * Op (adm_bk h hs₂) - Op (adm_bk h hS)) g x‖ₑ ≤ ENNReal.ofReal (c * (om x)⁻¹ ^ 2) := by
      rw [e6]
      calc ‖∫ z, ((∫ y, bk V s₁ x y * bk V s₂ y z) - bk V (s₁ + s₂) x z) * g z‖ₑ
          ≤ ∫⁻ z, ‖(∫ y, bk V s₁ x y * bk V s₂ y z) - bk V (s₁ + s₂) x z‖ₑ * ‖g z‖ₑ := by
            refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun z => ?_)); rw [eNorm_mul]
        _ ≤ ∫⁻ z, ∫⁻ y, ENNReal.ofReal (c * (om x)⁻¹ ^ 2) * ENNReal.ofReal (heat (4 * s₁) (y - x) * heat (4 * s₂) (z - y)) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hg] with z hz
            refine (mul_le_mul_left (kernel_two_steps h hs₁ hs₂ hsT x z) _).trans ?_
            rw [← lintegral_mul_const' _ _ eNorm_ne_top]
            refine lintegral_mono fun y => ?_
            have g1 := heat_nonneg s₁ (y - x)
            have g2 := heat_nonneg s₂ (z - y)
            have o1 := om_pos x
            have o2 := om_pos y
            have o3 := om_pos z
            rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc Real.exp (T * C₀) * (L / 2) * (heat s₁ (y - x) * heat s₂ (z - y) * (s₂ * (|x - y| * (om x * om y)) + s₁ * (|z - y| * (om z * om y)))) * ‖g z‖
                ≤ Real.exp (T * C₀) * (L / 2) * (heat s₁ (y - x) * heat s₂ (z - y) * (s₂ * (|x - y| * (om x * om y)) + s₁ * (|z - y| * (om z * om y)))) * (A * (om z)⁻¹ ^ 4) := by gcongr
              _ = Real.exp (T * C₀) * (L / 2) * A * (heat s₁ (y - x) * heat s₂ (z - y) * (s₂ * (|x - y| * (om x * om y)) + s₁ * (|z - y| * (om z * om y))) * (om z)⁻¹ ^ 4) := by ring
              _ ≤ Real.exp (T * C₀) * (L / 2) * A * (C * ((s₁ + s₂) * Real.sqrt (s₁ + s₂)) * (om x)⁻¹ ^ 2 * (heat (4 * s₁) (y - x) * heat (4 * s₂) (z - y))) :=
                  mul_le_mul_of_nonneg_left (hW s₁ s₂ hs₁ hs₂ hsT x y z) (by positivity)
              _ = _ := by rw [hc]; ring
        _ = ENNReal.ofReal (c * (om x)⁻¹ ^ 2) * ∫⁻ y, ∫⁻ z, ENNReal.ofReal (heat (4 * s₁) (y - x) * heat (4 * s₂) (z - y)) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_lintegral_swap (f := fun y z => ENNReal.ofReal (c * (om x)⁻¹ ^ 2) * ENNReal.ofReal (heat (4 * s₁) (y - x) * heat (4 * s₂) (z - y)))
              ((hheat.const_mul _).aemeasurable)]
            refine lintegral_congr fun y => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = _ := by rw [lintegral_two_heat (by positivity) (by positivity), mul_one]
    rw [← ofReal_norm] at e7
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 e7
  refine (norm_le_of_weight hc0 key).trans (le_of_eq ?_)
  rw [hc]; ring

/-- **`m` steps and one step.** On functions that decay, `m` steps of the length `s` differ from one step of the length `m s` by `O(s^(3/2))`. -/
theorem many_steps (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ((m + 1 : ℕ) : ℝ) * s ≤ T → ∀ (g : L2R) (A : ℝ), 0 ≤ A →
    (∀ᵐ z, ‖g z‖ ≤ A * (om z)⁻¹ ^ 4) → ‖(B h s ^ (m + 1) - B h (((m + 1 : ℕ) : ℝ) * s)) g‖ ≤ C * A * (s * Real.sqrt s) := by
  obtain ⟨C₁, hC₁, h1⟩ := two_steps h hT
  have hC₀ := h.hC₀
  induction m with
  | zero =>
    refine ⟨0, le_rfl, fun s hs _ g A hA _ => ?_⟩
    rw [zero_add, Nat.cast_one, one_mul, pow_one, sub_self, zero_apply, norm_zero]
    positivity
  | succ m ih =>
    obtain ⟨C, hC, h2⟩ := ih
    refine ⟨Real.exp (T * C₀) * C + C₁ * ((m + 2 : ℕ) : ℝ) ^ 2, by positivity, fun s hs hsT g A hA hg => ?_⟩
    have hm0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hsum : s + ((m + 1 : ℕ) : ℝ) * s = ((m + 1 + 1 : ℕ) : ℝ) * s := by push_cast; ring
    have hmT : ((m + 1 : ℕ) : ℝ) * s ≤ T := by linarith
    have hs1 : s ≤ T := by have : 0 < ((m + 1 : ℕ) : ℝ) * s := by positivity
                           linarith
    have e1 : (B h s ^ (m + 1 + 1) - B h (((m + 1 + 1 : ℕ) : ℝ) * s)) g = B h s ((B h s ^ (m + 1) - B h (((m + 1 : ℕ) : ℝ) * s)) g) + (B h s * B h (((m + 1 : ℕ) : ℝ) * s) - B h (s + ((m + 1 : ℕ) : ℝ) * s)) g := by
      rw [hsum, pow_succ' _ (m + 1)]
      simp only [sub_apply, mul_apply_eq_comp, map_sub]
      abel
    have e2 : ‖B h s ((B h s ^ (m + 1) - B h (((m + 1 : ℕ) : ℝ) * s)) g)‖ ≤ Real.exp (T * C₀) * (C * A * (s * Real.sqrt s)) := by
      refine ((B h s).le_opNorm _).trans (mul_le_mul ((norm_B_le h hs).trans (Real.exp_le_exp.2 (by gcongr))) (h2 s hs hmT g A hA hg) (norm_nonneg _) (Real.exp_pos _).le)
    have e3 := h1 s (((m + 1 : ℕ) : ℝ) * s) hs (by positivity) (by rw [hsum]; exact hsT) g A hA hg
    have e4 : (((m + 1 + 1 : ℕ) : ℝ) * s) * Real.sqrt (((m + 1 + 1 : ℕ) : ℝ) * s) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 * (s * Real.sqrt s) := by
      have hM : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
      have e5 : Real.sqrt (((m + 2 : ℕ) : ℝ) * s) ≤ ((m + 2 : ℕ) : ℝ) * Real.sqrt s := by
        rw [Real.sqrt_mul (by positivity)]
        exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (le_self_pow₀ hM two_ne_zero)).trans (le_of_eq (Real.sqrt_sq (by positivity)))) (Real.sqrt_nonneg _)
      calc _ ≤ (((m + 2 : ℕ) : ℝ) * s) * (((m + 2 : ℕ) : ℝ) * Real.sqrt s) := by gcongr
        _ = _ := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [hsum] at e3 ⊢
    calc _ ≤ Real.exp (T * C₀) * (C * A * (s * Real.sqrt s)) + C₁ * A * (((m + 2 : ℕ) : ℝ) ^ 2 * (s * Real.sqrt s)) := add_le_add e2 (e3.trans (by gcongr))
      _ = _ := by ring

end Steps

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace KernelOp

/-! ### The operators `exp (-T H)` as limits of products -/

section Decay

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

lemma meh_symm (σ t x y : ℝ) : RingLaw.meh σ t x y = RingLaw.meh σ t y x := by
  rw [RingLaw.meh, RingLaw.meh]; congr 4; ring

lemma meh_diag_le {σ₀ σ₁ σ t₀ t x : ℝ} (hσ₀ : 0 < σ₀) (h1 : σ₀ ≤ σ) (h2 : σ ≤ σ₁) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    RingLaw.meh σ (2 * t) x x ≤ Real.sqrt (σ₁ / (2 * Real.pi * Real.sinh (2 * t₀))) * Real.exp (-(σ₀ * (Real.sinh t₀ / Real.cosh t₀) * x ^ 2)) := by
  have hpi := Real.pi_pos
  have ht' : 0 < t := ht₀.trans_le ht
  have hσ : 0 < σ := hσ₀.trans_le h1
  have hσ₁ : 0 ≤ σ₁ := hσ.le.trans h2
  have hs0 : 0 < Real.sinh t₀ := Real.sinh_pos_iff.2 ht₀
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht'
  have hc0 := Real.cosh_pos t₀
  have hc := Real.cosh_pos t
  have hs2 : 0 < Real.sinh (2 * t₀) := Real.sinh_pos_iff.2 (by positivity)
  have e1 : σ * (((x ^ 2 + x ^ 2) * Real.cosh (2 * t) - 2 * x * x) / (2 * Real.sinh (2 * t))) = σ * (Real.sinh t / Real.cosh t) * x ^ 2 := by
    rw [Real.cosh_two_mul, Real.sinh_two_mul, Real.cosh_sq]; field_simp; ring
  have e2 : Real.sinh t₀ / Real.cosh t₀ ≤ Real.sinh t / Real.cosh t := by
    rw [div_le_div_iff₀ hc0 hc]
    have h3 := Real.sinh_sub t t₀
    have h4 : 0 ≤ Real.sinh (t - t₀) := Real.sinh_nonneg_iff.2 (by linarith)
    nlinarith
  rw [RingLaw.meh, e1]
  refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (Real.sqrt_nonneg _)
  · have h5 : Real.sinh (2 * t₀) ≤ Real.sinh (2 * t) := Real.sinh_le_sinh.2 (by linarith)
    gcongr
  · have h6 : 0 < Real.sinh t₀ / Real.cosh t₀ := by positivity
    gcongr

/-- The parameters of the oscillator that belongs to one step. -/
lemma osc_params {w T ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (hεT : ε ≤ T) : ∃ s : ℝ, 0 < s ∧ Real.sinh s = w * ε ∧ Real.cosh s ≤ 1 + w * T ∧ w * ε / (1 + w * T) ≤ s := by
  have hT : 0 < T := hε.trans_le hεT
  set u : ℝ := w * ε with hu
  have hu0 : 0 < u := by positivity
  have huT : u ≤ w * T := by rw [hu]; gcongr
  refine ⟨Real.arsinh u, Real.arsinh_pos_iff.2 hu0, Real.sinh_arsinh u, ?_, ?_⟩
  · rw [Real.cosh_arsinh]
    calc Real.sqrt (1 + u ^ 2) ≤ Real.sqrt ((1 + u) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + u := Real.sqrt_sq (by positivity)
      _ ≤ 1 + w * T := by linarith
  · have e1 : Real.arsinh u = Real.log (u + Real.sqrt (1 + u ^ 2)) := rfl
    have e2 : 1 + u ≤ u + Real.sqrt (1 + u ^ 2) := by
      have : 1 ≤ Real.sqrt (1 + u ^ 2) := by rw [Real.one_le_sqrt]; nlinarith
      linarith
    have e3 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + u by positivity)
    have e4 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
    calc u / (1 + w * T) ≤ u / (1 + u) := by gcongr
      _ ≤ Real.log (1 + u) := by rw [← e4]; exact e3
      _ ≤ Real.arsinh u := by rw [e1]; exact Real.log_le_log (by positivity) e2

/-- The average with the kernel of the oscillator. -/
lemma sq_avg (f : L2R) {σ t c : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hc : 0 < c) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (c * RingLaw.meh σ t x y) * ‖f y‖ₑ) ^ 2 ≤ ENNReal.ofReal (c ^ 2 * RingLaw.meh σ (2 * t) x x) * ‖f‖ₑ ^ 2 := by
  have hqm : Measurable fun y => ENNReal.ofReal (c * RingLaw.meh σ t x y) := by
    have h9 : Continuous fun y => RingLaw.meh σ t x y := by unfold RingLaw.meh; fun_prop
    exact (continuous_const.mul h9).measurable.ennreal_ofReal
  have e0 : ∫⁻ y, ENNReal.ofReal (c * RingLaw.meh σ t x y) ^ 2 = ENNReal.ofReal (c ^ 2 * RingLaw.meh σ (2 * t) x x) := by
    rw [ENNReal.ofReal_mul (by positivity), two_mul t, ← RingLaw.lintegral_meh_mul hσ ht ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [meh_symm _ t y x, ENNReal.ofReal_mul hc.le, mul_pow, ← ENNReal.ofReal_pow hc.le, sq (ENNReal.ofReal (RingLaw.meh _ _ _ _))]
  rw [enorm_sq f, ← e0]
  exact lintegral_mul_sq_le hqm.aemeasurable (measurable_enorm_L2 f).aemeasurable

/-- **Decay of the powers.** For the times `jε` between `T/4` and `T` the functions `B^j f` decay faster than a power, uniformly in the length of the step. -/
theorem pow_decay (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) : ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ T → ∀ j : ℕ, 1 ≤ j → T / 4 ≤ j * ε → j * ε ≤ T →
    ∀ f : L2R, ∀ᵐ x, ‖(B h ε ^ j) f x‖ ≤ A * ‖f‖ * (om x)⁻¹ ^ 4 := by
  have hw := h.hw
  have hC₀ := h.hC₀
  have hpi := Real.pi_pos
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = w * T / (2 * (1 + w * T)) := ⟨_, rfl⟩
  have ht₀0 : 0 < t₀ := by rw [ht₀]; positivity
  have hs0 : 0 < Real.sinh t₀ := Real.sinh_pos_iff.2 ht₀0
  have hc0 := Real.cosh_pos t₀
  have hs2 : 0 < Real.sinh (2 * t₀) := Real.sinh_pos_iff.2 (by positivity)
  obtain ⟨C₈, hC₈, h8⟩ := exp_weight (c := w * (Real.sinh t₀ / Real.cosh t₀)) (by positivity) 8
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = Real.sqrt (w * (1 + w * T) / (2 * Real.pi * Real.sinh (2 * t₀))) := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by rw [hM₁]; exact Real.sqrt_nonneg _
  have hM0 : 0 ≤ Real.exp (T * C₀) ^ 2 * (M₁ * C₈) := by positivity
  refine ⟨Real.sqrt (Real.exp (T * C₀) ^ 2 * (M₁ * C₈)), Real.sqrt_nonneg _, fun ε hε hεT j hj hj1 hj2 f => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨s, hs0', hss, hcosh, hslow⟩ := osc_params hw hε hεT
  have htime : t₀ ≤ ((i + 1 : ℕ) : ℝ) * (2 * s) := by
    have e1 : ((i + 1 : ℕ) : ℝ) * (2 * (w * ε / (1 + w * T))) ≤ ((i + 1 : ℕ) : ℝ) * (2 * s) := by gcongr
    refine le_trans ?_ e1
    rw [ht₀, show ((i + 1 : ℕ) : ℝ) * (2 * (w * ε / (1 + w * T))) = (((i + 1 : ℕ) : ℝ) * ε) * (2 * w / (1 + w * T)) by ring]
    calc w * T / (2 * (1 + w * T)) = (T / 4) * (2 * w / (1 + w * T)) := by field_simp; ring
      _ ≤ _ := by gcongr
  filter_upwards [enorm_B_pow_le h h.low hε hs0' hss f i] with x hx
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((i + 1 : ℕ) : ℝ) * (2 * s) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (((i + 1 : ℕ) : ℝ) * ε * C₀) := ⟨_, rfl⟩
  obtain ⟨σ, hσe⟩ : ∃ σ : ℝ, σ = w * Real.cosh s := ⟨_, rfl⟩
  rw [← ht, ← hc, ← hσe] at hx
  rw [← ht] at htime
  have ht0 : 0 < t := ht₀0.trans_le htime
  have hσ : 0 < σ := by rw [hσe]; exact mul_pos hw (Real.cosh_pos s)
  have hσ1 : w ≤ σ := by rw [hσe]; exact le_mul_of_one_le_right hw.le (Real.one_le_cosh s)
  have hσ2 : σ ≤ w * (1 + w * T) := by rw [hσe]; gcongr
  have hc0' : 0 < c := by rw [hc]; exact Real.exp_pos _
  have e3 : c ≤ Real.exp (T * C₀) := by rw [hc]; exact Real.exp_le_exp.2 (by gcongr)
  have ox := om_pos x
  have e2 : RingLaw.meh σ (2 * t) x x ≤ M₁ * C₈ * (om x)⁻¹ ^ 8 := by
    have h9 : Real.exp (-(w * (Real.sinh t₀ / Real.cosh t₀) * x ^ 2)) ≤ C₈ * (om x)⁻¹ ^ 8 := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos ox 8), mul_comm]
      exact h8 x
    have h10 := meh_diag_le (x := x) hw hσ1 hσ2 ht₀0 htime
    rw [← hM₁] at h10
    calc _ ≤ M₁ * Real.exp (-(w * (Real.sinh t₀ / Real.cosh t₀) * x ^ 2)) := h10
      _ ≤ M₁ * (C₈ * (om x)⁻¹ ^ 8) := mul_le_mul_of_nonneg_left h9 hM₁0
      _ = _ := by ring
  have e4 : c ^ 2 * RingLaw.meh σ (2 * t) x x ≤ Real.exp (T * C₀) ^ 2 * (M₁ * C₈) * (om x)⁻¹ ^ 8 := by
    calc c ^ 2 * RingLaw.meh σ (2 * t) x x ≤ Real.exp (T * C₀) ^ 2 * (M₁ * C₈ * (om x)⁻¹ ^ 8) :=
          mul_le_mul (pow_le_pow_left₀ hc0'.le e3 2) e2 (RingLaw.meh_nonneg _ _ _ _) (by positivity)
      _ = _ := by ring
  have hx2 : ‖(B h ε ^ (i + 1)) f x‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp (T * C₀) ^ 2 * (M₁ * C₈) * (om x)⁻¹ ^ 8) * ‖f‖ₑ ^ 2 :=
    (pow_le_pow_left' hx 2).trans ((sq_avg f hσ ht0 hc0' x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal e4) _))
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)] at hx2
  have hx3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hx2
  have hx4 : ‖(B h ε ^ (i + 1)) f x‖ ^ 2 ≤ (Real.sqrt (Real.exp (T * C₀) ^ 2 * (M₁ * C₈)) * ‖f‖ * (om x)⁻¹ ^ 4) ^ 2 := by
    refine hx3.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hM0]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hx4

/-- Decay of the powers, for times between `T/8` and `T`. -/
lemma pow_decay_wide (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) : ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, 1 ≤ j → T / 8 ≤ j * ε → j * ε ≤ T →
    ∀ f : L2R, ∀ᵐ x, ‖(B h ε ^ j) f x‖ ≤ A * ‖f‖ * (om x)⁻¹ ^ 4 := by
  obtain ⟨A₁, hA₁, d1⟩ := pow_decay h hT
  obtain ⟨A₂, hA₂, d2⟩ := pow_decay h (half_pos hT)
  refine ⟨A₁ + A₂, by positivity, fun ε hε j hj hj1 hj2 f => ?_⟩
  have hεj : ε ≤ j * ε := le_mul_of_one_le_left hε.le (by exact_mod_cast hj)
  rcases le_total (T / 4) (j * ε) with h1 | h1
  · filter_upwards [d1 ε hε (hεj.trans hj2) j hj h1 hj2 f] with x hx
    have := inv_pos.2 (om_pos x)
    refine hx.trans ?_
    gcongr; linarith
  · filter_upwards [d2 ε hε (by linarith) j hj (by linarith) (by linarith) f] with x hx
    have := inv_pos.2 (om_pos x)
    refine hx.trans ?_
    gcongr; linarith

end Decay

section Limit

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

lemma pow_sub_pow_eq {R : Type*} [Ring R] (X Y : R) (n : ℕ) : X ^ n - Y ^ n = ∑ i ∈ Finset.range n, X ^ i * (X - Y) * Y ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h1 : ∑ i ∈ Finset.range n, X ^ (i + 1) * (X - Y) * Y ^ (n + 1 - 1 - (i + 1)) = X * (X ^ n - Y ^ n) := by
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega, pow_succ']; noncomm_ring
    rw [h1, pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, pow_succ' X, pow_succ' Y]; noncomm_ring

/-- **Refinement of the steps.** `n` steps of the length `t/n` differ from `(m+1) n` steps of the length `t/((m+1) n)` by `O((t/n)^(1/2))` in the operator norm, uniformly for the times between `T/2` and `T`. -/
theorem refine_unif (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, T / 2 ≤ t → t ≤ T → ∀ n : ℕ, 1 ≤ n →
    ‖B h (t / n / ((m + 1 : ℕ) : ℝ)) ^ ((m + 1) * n) - B h (t / n) ^ n‖ ≤ C * Real.sqrt (t / n) := by
  obtain ⟨C₁, hC₁, k1⟩ := many_steps h hT m
  obtain ⟨C₂, hC₂, k2⟩ := many_steps h.conj hT m
  obtain ⟨A₁, hA₁, d1⟩ := pow_decay_wide h hT
  obtain ⟨A₂, hA₂, d2⟩ := pow_decay_wide h.conj hT
  have hC₀ := h.hC₀
  have hsT : 0 < Real.sqrt (T / 2) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = T * (Real.exp (T * C₀) * (C₁ * A₁ + C₂ * A₂)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨C + 2 * Real.exp (T * C₀) / Real.sqrt (T / 2), by positivity, fun t ht1 ht2 n hn => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((m + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact_mod_cast (by omega : 1 ≤ m + 1)
  have hM0 : 0 < M := by linarith
  rw [← hM] at k1 k2 ⊢
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t / n / M := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have h2s : t / n = M * s := by rw [hs]; field_simp
  have hMs : 0 < M * s := by positivity
  have hns : (n : ℝ) * (M * s) = t := by rw [← h2s]; field_simp
  have hsT' : M * s ≤ T := by rw [← h2s]; exact (div_le_self ht0.le (by exact_mod_cast hn)).trans ht2
  have hsM : s ≤ M * s := le_mul_of_one_le_left hs0.le hM1
  rw [← hs, h2s]
  have hq : Real.sqrt s ≤ Real.sqrt (M * s) := Real.sqrt_le_sqrt hsM
  have htC : t * C₀ ≤ T * C₀ := by gcongr
  -- norms of the powers
  have b1 : ∀ i : ℕ, i ≤ n → ‖(B h s ^ (m + 1)) ^ i‖ ≤ Real.exp (T * C₀) := fun i hi => by
    rw [← pow_mul]
    refine (norm_B_pow_le h hs0 _).trans (Real.exp_le_exp.2 (le_trans ?_ htC))
    have : (i : ℝ) ≤ n := by exact_mod_cast hi
    rw [Nat.cast_mul, ← hM]
    calc M * (i : ℝ) * s * C₀ ≤ M * (n : ℝ) * s * C₀ := by gcongr
      _ = t * C₀ := by rw [← hns]; ring
  have b2 : ∀ i : ℕ, i ≤ n → ‖B h (M * s) ^ i‖ ≤ Real.exp (T * C₀) := fun i hi => by
    refine (norm_B_pow_le h hMs _).trans (Real.exp_le_exp.2 (le_trans ?_ htC))
    have : (i : ℝ) ≤ n := by exact_mod_cast hi
    calc (i : ℝ) * (M * s) * C₀ ≤ (n : ℝ) * (M * s) * C₀ := by gcongr
      _ = t * C₀ := by rw [hns]
  rw [pow_mul]
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- one step
    have hn1 : n = 1 := by omega
    subst hn1
    rw [Nat.cast_one, one_mul] at hns
    have e1 := b1 1 le_rfl
    have e2 := b2 1 le_rfl
    have e3 : Real.sqrt (T / 2) ≤ Real.sqrt (M * s) := Real.sqrt_le_sqrt (by rw [hns]; exact ht1)
    calc ‖(B h s ^ (m + 1)) ^ 1 - B h (M * s) ^ 1‖ ≤ Real.exp (T * C₀) + Real.exp (T * C₀) := (norm_sub_le _ _).trans (add_le_add e1 e2)
      _ = 2 * Real.exp (T * C₀) / Real.sqrt (T / 2) * Real.sqrt (T / 2) := by field_simp; ring
      _ ≤ 2 * Real.exp (T * C₀) / Real.sqrt (T / 2) * Real.sqrt (M * s) := by gcongr
      _ ≤ _ := by gcongr; linarith
  · -- many steps
    have hterm : ∀ i ∈ Finset.range n, ‖(B h s ^ (m + 1)) ^ i * (B h s ^ (m + 1) - B h (M * s)) * B h (M * s) ^ (n - 1 - i)‖ ≤
        Real.exp (T * C₀) * (C₁ * A₁ + C₂ * A₂) * (s * Real.sqrt s) := fun i hi => by
      have hi' : i < n := Finset.mem_range.1 hi
      have hss : 0 ≤ s * Real.sqrt s := by positivity
      by_cases h4 : n ≤ 4 * (n - 1 - i)
      · -- a long time on the right
        have e1 : ‖(B h s ^ (m + 1) - B h (M * s)) * B h (M * s) ^ (n - 1 - i)‖ ≤ C₁ * A₁ * (s * Real.sqrt s) := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
          rw [mul_apply_eq_comp]
          have t1 : T / 8 ≤ ((n - 1 - i : ℕ) : ℝ) * (M * s) := by
            have : (n : ℝ) ≤ 4 * ((n - 1 - i : ℕ) : ℝ) := by exact_mod_cast h4
            nlinarith
          have t2 : ((n - 1 - i : ℕ) : ℝ) * (M * s) ≤ T := by
            have : ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - 1 - i ≤ n)
            nlinarith
          refine (k1 s hs0 hsT' _ (A₁ * ‖f‖) (by positivity) (d1 (M * s) hMs _ (by omega) t1 t2 f)).trans (le_of_eq (by ring))
        calc _ ≤ ‖(B h s ^ (m + 1)) ^ i‖ * ‖(B h s ^ (m + 1) - B h (M * s)) * B h (M * s) ^ (n - 1 - i)‖ := by rw [mul_assoc]; exact norm_mul_le _ _
          _ ≤ Real.exp (T * C₀) * (C₁ * A₁ * (s * Real.sqrt s)) := mul_le_mul (b1 i hi'.le) e1 (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ _ := by
              have : 0 ≤ C₂ * A₂ * (s * Real.sqrt s) := by positivity
              have := Real.exp_pos (T * C₀)
              nlinarith
      · -- a long time on the left: the adjoint operator
        have e1 : ‖(B h s ^ (m + 1)) ^ i * (B h s ^ (m + 1) - B h (M * s))‖ ≤ C₂ * A₂ * (s * Real.sqrt s) := by
          have e2 : ContinuousLinearMap.adjoint ((B h s ^ (m + 1)) ^ i * (B h s ^ (m + 1) - B h (M * s))) = (B h.conj s ^ (m + 1) - B h.conj (M * s)) * B h.conj s ^ ((m + 1) * i) := by
            rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_pow, star_sub, star_pow, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_B h hs0,
              adjoint_B h hMs, pow_mul]
          rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint, e2]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
          rw [mul_apply_eq_comp]
          have hi4 : n ≤ 4 * i := by omega
          have e3 : (((m + 1) * i : ℕ) : ℝ) * s = (i : ℝ) * (M * s) := by rw [Nat.cast_mul, ← hM]; ring
          have t1 : T / 8 ≤ (((m + 1) * i : ℕ) : ℝ) * s := by
            have : (n : ℝ) ≤ 4 * (i : ℝ) := by exact_mod_cast hi4
            rw [e3]; nlinarith
          have t2 : (((m + 1) * i : ℕ) : ℝ) * s ≤ T := by
            have : (i : ℝ) ≤ n := by exact_mod_cast hi'.le
            rw [e3]; nlinarith
          have hi1 : 1 ≤ (m + 1) * i := Nat.mul_pos (Nat.succ_pos m) (by omega)
          refine (k2 s hs0 hsT' _ (A₂ * ‖f‖) (by positivity) (d2 s hs0 _ hi1 t1 t2 f)).trans (le_of_eq (by ring))
        calc _ ≤ ‖(B h s ^ (m + 1)) ^ i * (B h s ^ (m + 1) - B h (M * s))‖ * ‖B h (M * s) ^ (n - 1 - i)‖ := norm_mul_le _ _
          _ ≤ (C₂ * A₂ * (s * Real.sqrt s)) * Real.exp (T * C₀) := mul_le_mul e1 (b2 _ (by omega)) (norm_nonneg _) (by positivity)
          _ ≤ _ := by
              have : 0 ≤ C₁ * A₁ * (s * Real.sqrt s) := by positivity
              have := Real.exp_pos (T * C₀)
              nlinarith
    rw [pow_sub_pow_eq]
    calc _ ≤ ∑ i ∈ Finset.range n, Real.exp (T * C₀) * (C₁ * A₁ + C₂ * A₂) * (s * Real.sqrt s) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (n * s) * (Real.exp (T * C₀) * (C₁ * A₁ + C₂ * A₂)) * Real.sqrt s := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ C * Real.sqrt (M * s) := by
          have e3 : (n : ℝ) * s ≤ T := by
            have : (n : ℝ) * s ≤ n * (M * s) := by gcongr
            linarith
          rw [hC]
          have : 0 ≤ Real.exp (T * C₀) * (C₁ * A₁ + C₂ * A₂) := by positivity
          gcongr
      _ ≤ _ := by
          have : 0 ≤ 2 * Real.exp (T * C₀) / Real.sqrt (T / 2) := by positivity
          gcongr; linarith

lemma half_sqrt_lt : 1 / Real.sqrt 2 < 1 := by
  rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)

lemma tendsto_half_sqrt (c : ℝ) : Tendsto (fun k : ℕ => c * (1 / Real.sqrt 2) ^ k) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / Real.sqrt 2) (by positivity) half_sqrt_lt).const_mul c
  rwa [mul_zero] at this

lemma sqrt_dyadic {t : ℝ} (ht : 0 ≤ t) (n k : ℕ) : Real.sqrt (t / ((n * 2 ^ k : ℕ) : ℝ)) = Real.sqrt (t / n) * (1 / Real.sqrt 2) ^ k := by
  have e3 : Real.sqrt (((2 ^ k : ℕ) : ℝ)) = Real.sqrt 2 ^ k := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  rw [Nat.cast_mul, ← div_div, Real.sqrt_div (by positivity), div_pow, one_pow, e3]; ring

/-- Doubling the number of steps again and again. -/
lemma doubling (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, T / 2 ≤ t → t ≤ T → ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    dist (B h (t / n / 2 ^ k) ^ (n * 2 ^ k)) (B h (t / n / 2 ^ (k + 1)) ^ (n * 2 ^ (k + 1))) ≤ C * Real.sqrt (t / n) * (1 / Real.sqrt 2) ^ k := by
  obtain ⟨C, hC, h1⟩ := refine_unif h hT 1
  refine ⟨C, hC, fun t ht1 ht2 n hn k => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := h1 t ht1 ht2 (n * 2 ^ k) (Nat.mul_pos hn (by positivity))
  have e1 : t / ((n * 2 ^ k : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ) = t / n / 2 ^ (k + 1) := by
    rw [pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div, div_div, mul_assoc]
  have e2 : (1 + 1) * (n * 2 ^ k) = n * 2 ^ (k + 1) := by rw [pow_succ]; ring
  have e3 : t / ((n * 2 ^ k : ℕ) : ℝ) = t / n / 2 ^ k := by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div]
  rw [e1, e2, sqrt_dyadic ht0.le, e3] at h2
  rw [dist_comm, dist_eq_norm]
  exact h2.trans (le_of_eq (by ring))

/-- The products with `2^k` steps. -/
noncomputable def dya (h : Pot V w C₀ L) (T : ℝ) (k : ℕ) : L2R →L[ℂ] L2R := B h (T / 2 ^ k) ^ 2 ^ k

lemma dya_eq (h : Pot V w C₀ L) (t : ℝ) (k : ℕ) : B h (t / ((1 : ℕ) : ℝ) / 2 ^ k) ^ (1 * 2 ^ k) = dya h t k := by rw [Nat.cast_one, div_one, one_mul, dya]

/-- The products converge in the norm. -/
theorem cauchy_dya (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) : CauchySeq (dya h T) := by
  obtain ⟨C, hC, h1⟩ := doubling h hT
  refine cauchySeq_of_le_geometric (1 / Real.sqrt 2) (C * Real.sqrt T) half_sqrt_lt fun k => ?_
  have h2 := h1 T (by linarith) le_rfl 1 le_rfl k
  rwa [dya_eq, dya_eq, Nat.cast_one, div_one] at h2

/-- **The operator `exp (-T H)`**, the limit of the products of the steps of the discretized path integral. `tendsto_steps`: the limit exists for all numbers of steps. -/
noncomputable def heatOp (h : Pot V w C₀ L) (T : ℝ) : L2R →L[ℂ] L2R := limUnder atTop (dya h T)

lemma tendsto_dya (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) : Tendsto (dya h T) atTop (𝓝 (heatOp h T)) := (cauchy_dya h hT).tendsto_limUnder

/-- **The semigroup law** for the integer multiples of a time. -/
theorem heatOp_div_pow (h : Pot V w C₀ L) {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) : heatOp h (t / m) ^ m = heatOp h t := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, hC, h1⟩ := refine_unif h ht j
  have h2 : Tendsto (fun k : ℕ => dya h (t / ((j + 1 : ℕ) : ℝ)) k ^ (j + 1)) atTop (𝓝 (heatOp h (t / ((j + 1 : ℕ) : ℝ)) ^ (j + 1))) := (tendsto_dya h (by positivity)).pow _
  have h3 : Tendsto (fun k : ℕ => dya h (t / ((j + 1 : ℕ) : ℝ)) k ^ (j + 1) - dya h t k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (tendsto_half_sqrt (C * Real.sqrt t))
    have h5 := h1 t (by linarith) le_rfl (2 ^ k) Nat.one_le_two_pow
    have e1 : dya h (t / ((j + 1 : ℕ) : ℝ)) k ^ (j + 1) = B h (t / ((2 ^ k : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) ^ ((j + 1) * 2 ^ k) := by
      rw [dya, ← pow_mul, mul_comm (2 ^ k), Nat.cast_pow, Nat.cast_ofNat, div_right_comm]
    have e2 : dya h t k = B h (t / ((2 ^ k : ℕ) : ℝ)) ^ 2 ^ k := by rw [dya, Nat.cast_pow, Nat.cast_ofNat]
    have e3 := sqrt_dyadic ht.le 1 k
    rw [one_mul, Nat.cast_one, div_one] at e3
    rw [e3] at h5
    rw [e1, e2]
    exact h5.trans (le_of_eq (by ring))
  have h6 := h2.sub h3
  rw [sub_zero] at h6
  exact tendsto_nhds_unique (h6.congr fun k => sub_sub_cancel _ _) (tendsto_dya h ht)

/-- Half of the time gives the square root. -/
theorem heatOp_half (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) : heatOp h (T / 2) ^ 2 = heatOp h T := by
  have := heatOp_div_pow h hT (m := 2) (by norm_num)
  rwa [Nat.cast_ofNat] at this

/-- **`n` steps of the length `t/n`** differ from `exp (-t H)` by `O((t/n)^(1/2))` in the operator norm, uniformly for the times between `T/2` and `T`. -/
theorem steps_unif (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, T / 2 ≤ t → t ≤ T → ∀ n : ℕ, 1 ≤ n → ‖B h (t / n) ^ n - heatOp h t‖ ≤ C * Real.sqrt (t / n) := by
  obtain ⟨C, hC, h1⟩ := doubling h hT
  have hr := half_sqrt_lt
  refine ⟨C / (1 - 1 / Real.sqrt 2), div_nonneg hC (by linarith), fun t ht1 ht2 n hn => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Tendsto (fun k : ℕ => B h (t / n / 2 ^ k) ^ (n * 2 ^ k)) atTop (𝓝 (heatOp h t)) := by
    have h3 := (tendsto_dya h (show 0 < t / n by positivity)).pow n
    rw [heatOp_div_pow h ht0 hn] at h3
    exact h3.congr fun k => by rw [dya, ← pow_mul, mul_comm n]
  have h4 := dist_le_of_le_geometric_of_tendsto₀ (1 / Real.sqrt 2) (C * Real.sqrt (t / n)) hr (f := fun k : ℕ => B h (t / n / 2 ^ k) ^ (n * 2 ^ k)) (fun k => h1 t ht1 ht2 n hn k) h2
  beta_reduce at h4
  rw [pow_zero, div_one, pow_zero, mul_one, dist_eq_norm] at h4
  exact h4.trans (le_of_eq (by ring))

/-- The products with `2^k` steps converge uniformly for the times between `T/2` and `T`. -/
theorem dya_unif (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, T / 2 ≤ t → t ≤ T → ∀ k : ℕ, ‖dya h t k - heatOp h t‖ ≤ C * (1 / Real.sqrt 2) ^ k := by
  obtain ⟨C, hC, h1⟩ := steps_unif h hT
  refine ⟨C * Real.sqrt T, by positivity, fun t ht1 ht2 k => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have h2 := h1 t ht1 ht2 (2 ^ k) Nat.one_le_two_pow
  have e3 := sqrt_dyadic ht0.le 1 k
  rw [one_mul, Nat.cast_one, div_one] at e3
  rw [e3, Nat.cast_pow, Nat.cast_ofNat] at h2
  rw [dya]
  refine h2.trans ?_
  rw [← mul_assoc]
  gcongr

end Limit

/-! ### The operators `exp (-t H)` for times in an interval -/

section Interval

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

lemma norm_bk_gauss (h : Pot V w C₀ L) {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    ‖bk V ε x y‖ ≤ Real.sqrt (1 / (4 * Real.pi * ε)) * Real.exp (ε * C₀) * Real.exp (-(ε * w ^ 2 / 2 * (x ^ 2 + y ^ 2))) := by
  rw [norm_bk, heat]
  have h1 : Real.exp (-((y - x) ^ 2 / (4 * ε))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h2 : Real.exp (-(ε / 2 * ((V x).re + (V y).re))) ≤ Real.exp (ε * C₀) * Real.exp (-(ε * w ^ 2 / 2 * (x ^ 2 + y ^ 2))) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have h3 := h.lower x
    have h4 := h.lower y
    nlinarith
  calc Real.sqrt (1 / (4 * Real.pi * ε)) * Real.exp (-((y - x) ^ 2 / (4 * ε))) * Real.exp (-(ε / 2 * ((V x).re + (V y).re)))
      ≤ Real.sqrt (1 / (4 * Real.pi * ε)) * 1 * (Real.exp (ε * C₀) * Real.exp (-(ε * w ^ 2 / 2 * (x ^ 2 + y ^ 2)))) := by gcongr
    _ = _ := by ring

lemma continuousAt_bk (V : ℝ → ℂ) (x y : ℝ) {ε₀ : ℝ} (h0 : 0 < ε₀) : ContinuousAt (fun ε => bk V ε x y) ε₀ := by
  have hpi := Real.pi_pos
  have h1 : 4 * Real.pi * ε₀ ≠ 0 := by positivity
  have h2 : 4 * ε₀ ≠ 0 := by positivity
  have h3 : ContinuousAt (fun ε : ℝ => heat ε (y - x)) ε₀ := by
    unfold heat
    exact (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.div (by fun_prop) h1)).mul (Real.continuous_exp.continuousAt.comp ((continuousAt_const.div (by fun_prop) h2).neg))
  have h4 : ContinuousAt (fun ε : ℝ => Complex.exp (-((ε / 2 : ℝ) * (V x + V y)))) ε₀ := by fun_prop
  exact (Complex.continuous_ofReal.continuousAt.comp h3).mul h4

/-- One step depends continuously on its length, in the operator norm. -/
theorem tendsto_B (h : Pot V w C₀ L) {ε₀ : ℝ} (h0 : 0 < ε₀) : Tendsto (B h) (𝓝 ε₀) (𝓝 (B h ε₀)) := by
  have hw := h.hw
  have hC₀ := h.hC₀
  have hpi := Real.pi_pos
  have hc : 0 < ε₀ * w ^ 2 / 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.sqrt (1 / (2 * Real.pi * ε₀)) * Real.exp (2 * ε₀ * C₀) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hev : ∀ᶠ ε in 𝓝 ε₀, ε ∈ Icc (ε₀ / 2) (2 * ε₀) := Icc_mem_nhds (by linarith) (by linarith)
  have hbk : ∀ ε ∈ Icc (ε₀ / 2) (2 * ε₀), ∀ x y, ‖bk V ε x y‖ ≤ K * Real.exp (-(ε₀ * w ^ 2 / 4 * (x ^ 2 + y ^ 2))) := fun ε hε x y => by
    have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε.1
    refine (norm_bk_gauss h hε0 x y).trans ?_
    rw [hK]
    have e1 : Real.sqrt (1 / (4 * Real.pi * ε)) ≤ Real.sqrt (1 / (2 * Real.pi * ε₀)) := by
      refine Real.sqrt_le_sqrt (one_div_le_one_div_of_le (by positivity) ?_)
      have := hε.1; nlinarith
    have e2 : Real.exp (ε * C₀) ≤ Real.exp (2 * ε₀ * C₀) := Real.exp_le_exp.2 (by have := hε.2; gcongr)
    have e3 : Real.exp (-(ε * w ^ 2 / 2 * (x ^ 2 + y ^ 2))) ≤ Real.exp (-(ε₀ * w ^ 2 / 4 * (x ^ 2 + y ^ 2))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have : 0 ≤ w ^ 2 * (x ^ 2 + y ^ 2) := by positivity
      have := hε.1; nlinarith
    gcongr
  have hlim : Tendsto (fun ε => ∫⁻ p : ℝ × ℝ, ‖bk V ε p.1 p.2 - bk V ε₀ p.1 p.2‖ₑ ^ 2 ∂(volume.prod volume)) (𝓝 ε₀) (𝓝 (∫⁻ _ : ℝ × ℝ, 0 ∂(volume.prod volume))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun p => ENNReal.ofReal ((2 * K) ^ 2 * (Real.exp (-(ε₀ * w ^ 2 / 2) * p.1 ^ 2) * Real.exp (-(ε₀ * w ^ 2 / 2) * p.2 ^ 2)))) (Eventually.of_forall fun ε => ?_) ?_ ?_ ?_
    · exact (((measurable_bk h.cont ε).sub (measurable_bk h.cont ε₀)).eNorm).pow_const 2
    · filter_upwards [hev] with ε hε
      refine Eventually.of_forall fun p => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖bk V ε p.1 p.2 - bk V ε₀ p.1 p.2‖ ≤ 2 * K * Real.exp (-(ε₀ * w ^ 2 / 4 * (p.1 ^ 2 + p.2 ^ 2))) := by
        refine (norm_sub_le _ _).trans ?_
        have := hbk ε hε p.1 p.2
        have := hbk ε₀ ⟨by linarith, by linarith⟩ p.1 p.2
        linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_add, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
    · have h2 : Integrable (fun p : ℝ × ℝ => (2 * K) ^ 2 * (Real.exp (-(ε₀ * w ^ 2 / 2) * p.1 ^ 2) * Real.exp (-(ε₀ * w ^ 2 / 2) * p.2 ^ 2))) (volume.prod volume) :=
        ((integrable_exp_neg_mul_sq hc).mul_prod (integrable_exp_neg_mul_sq hc)).const_mul _
      exact h2.lintegral_lt_top.ne
    · refine Eventually.of_forall fun p => ?_
      have h2 := ((continuousAt_bk V p.1 p.2 h0).tendsto.sub_const (bk V ε₀ p.1 p.2)).norm
      rw [sub_self, norm_zero] at h2
      have h3 := ENNReal.Tendsto.pow (n := 2) (ENNReal.tendsto_ofReal h2)
      rw [ENNReal.ofReal_zero, zero_pow two_ne_zero] at h3
      exact h3.congr fun ε => by rw [ofReal_norm]
  rw [lintegral_zero] at hlim
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) ^ 2 := ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by positivity)) 2
  filter_upwards [hlim.eventually (gt_mem_nhds h1), hev] with ε hε hε2
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε2.1
  rw [dist_eq_norm, B_eq h hε0, B_eq h h0]
  have h2 := norm_Op_sub_le (adm_bk h hε0) (adm_bk h h0) (A := ENNReal.ofReal (δ / 2)) ENNReal.ofReal_ne_top (by
    have h4 : Measurable fun p : ℝ × ℝ => ‖bk V ε p.1 p.2 - bk V ε₀ p.1 p.2‖ₑ ^ 2 := ((measurable_bk h.cont ε).sub (measurable_bk h.cont ε₀)).eNorm.pow_const 2
    have h3 := hε.le
    rwa [lintegral_prod _ h4.aemeasurable] at h3)
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  linarith

/-- The functions `exp (-t H) f` decay, uniformly for the times between `T/4` and `T`. -/
theorem heatOp_decay_unif (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, T / 4 ≤ t → t ≤ T → ∀ f : L2R, ∀ᵐ x, ‖heatOp h t f x‖ ≤ A * ‖f‖ * (om x)⁻¹ ^ 4 := by
  obtain ⟨A, hA, h1⟩ := pow_decay h hT
  refine ⟨A, hA, fun t ht1 ht2 f => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have h2 : Tendsto (fun k => dya h t k f) atTop (𝓝 (heatOp h t f)) := by
    have h3 : Continuous fun K : L2R →L[ℂ] L2R => K f := (ContinuousLinearMap.apply ℂ L2R f).continuous
    exact (h3.tendsto _).comp (tendsto_dya h ht)
  obtain ⟨ns, -, h4⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  have h5 : ∀ k : ℕ, ∀ᵐ x, ‖dya h t k f x‖ ≤ A * ‖f‖ * (om x)⁻¹ ^ 4 := fun k => by
    have e1 : ((2 ^ k : ℕ) : ℝ) * (t / 2 ^ k) = t := by push_cast; field_simp
    exact h1 (t / 2 ^ k) (by positivity) ((div_le_self ht.le (one_le_pow₀ (by norm_num))).trans ht2) (2 ^ k) Nat.one_le_two_pow (by rw [e1]; exact ht1) (by rw [e1]; exact ht2) f
  filter_upwards [h4, ae_all_iff.2 h5] with x hx hx'
  exact le_of_tendsto hx.norm (Eventually.of_forall fun i => hx' _)

/-- **`exp (-t H)` depends continuously on `t`**, in the operator norm. -/
theorem continuousOn_heatOp (h : Pot V w C₀ L) {T : ℝ} (hT : 0 < T) : ContinuousOn (heatOp h) (Icc (T / 2) T) := by
  obtain ⟨C, hC, h1⟩ := dya_unif h hT
  have h3 : TendstoUniformlyOn (fun k t => dya h t k) (heatOp h) atTop (Icc (T / 2) T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [(tendsto_half_sqrt C).eventually (gt_mem_nhds hδ)] with k hk t ht
    rw [dist_comm, dist_eq_norm]
    exact (h1 t ht.1 ht.2 k).trans_lt hk
  refine h3.continuousOn (Frequently.of_forall fun k t ht => ContinuousAt.continuousWithinAt ?_)
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have h4 : Tendsto (fun t : ℝ => t / 2 ^ k) (𝓝 t) (𝓝 (t / 2 ^ k)) := (continuous_id.div_const _).tendsto t
  exact ((tendsto_B h (show 0 < t / 2 ^ k by positivity)).comp h4).pow _

/-- **The time-sliced formula of Feynman and Kac**: `j n` steps of the length `ε n → 0` converge in the operator norm to `exp (-t H)` if the time `(j n) (ε n)` tends to `t > 0`. -/
theorem tendsto_steps {α : Type*} {l : Filter α} (h : Pot V w C₀ L) {t : ℝ} (ht : 0 < t) {ε : α → ℝ} {j : α → ℕ} (hε : ∀ᶠ n in l, 0 < ε n) (hε0 : Tendsto ε l (𝓝 0))
    (hj : Tendsto (fun n => (j n : ℝ) * ε n) l (𝓝 t)) : Tendsto (fun n => B h (ε n) ^ j n) l (𝓝 (heatOp h t)) := by
  have hT : 0 < 3 / 2 * t := by positivity
  obtain ⟨C, hC, h1⟩ := steps_unif h hT
  have hI : Icc (3 / 2 * t / 2) (3 / 2 * t) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have h2 : Tendsto (fun n => heatOp h ((j n : ℝ) * ε n)) l (𝓝 (heatOp h t)) := ((continuousOn_heatOp h hT).continuousAt hI).tendsto.comp hj
  have h3 : Tendsto (fun n => B h (ε n) ^ j n - heatOp h ((j n : ℝ) * ε n)) l (𝓝 0) := by
    have h4 : Tendsto (fun n => C * Real.sqrt (ε n)) l (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hε0).const_mul C
      rwa [Real.sqrt_zero, mul_zero] at this
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [hj.eventually hI, hε] with n hn hεn
    have hn0 : (0 : ℝ) < (j n : ℝ) * ε n := lt_of_lt_of_le (by positivity) hn.1
    have hj0 : (0 : ℝ) < j n := by
      rcases (Nat.cast_nonneg (α := ℝ) (j n)).eq_or_lt with h5 | h5
      · rw [← h5, zero_mul] at hn0; exact absurd hn0 (lt_irrefl _)
      · exact h5
    have h6 := h1 _ hn.1 hn.2 (j n) (by exact_mod_cast hj0)
    rwa [mul_div_cancel_left₀ _ hj0.ne'] at h6
  have h5 := h3.add h2
  rw [zero_add] at h5
  exact h5.congr fun n => sub_add_cancel _ _

end Interval

end KernelOp

end
