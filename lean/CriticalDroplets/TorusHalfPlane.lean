import CriticalDroplets.TorusSources
import CriticalDroplets.FalseVacuum
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-!
# The half-plane property of the `φ³` theory on a torus

The partition function `Z g L ζ = E exp {-i g ∫ (:φ³: + ζ φ)}`, Eq. (4.10), as a function of sources, for **every** coupling `g > 0` and **every** side `L > 0`.

* `phi L h`: the smeared field `∫ h φ`; `smeared_lincomb`: it is linear in `h`;
* `hasFPowerSeriesOnBall_expMoment`: `x ↦ E [A exp (B x)]` is entire on a normed space, with an explicit power series; `analyticOnNhd_Z`, `analyticOnNhd_Z_srcFun`: **`Z_L[ζ + ∑ ε_i f_i]` is an entire
  function of `ζ` and all `ε_i` together**;
* `latZ_translate`, `integral_mode_mul_mode`, `Z_mode_even`, `DZ_eq`: **translation invariance, Eq. (4.19)**: the derivative with respect to a source is the mean of the source times the derivative with
  respect to the constant `ζ`;
* `latZ_mono`, `Z_mono`: Theorem 1 and the continuum limit give `|Z_L[ζ + i f]| ≥ |Z_L[ζ]|` for `Im ζ ≥ c > 0`, `f ≥ 0`;
* `Z_eq_zero_of_zero`: a zero with `Im ζ ≥ c > 0` would make `Z_L` vanish at all functions; `exists_real_ne_zero`: it does not vanish at all real functions, because otherwise the function
  `exp (-i g ∫:φ³:)` of modulus one would have a vanishing Fourier transform;
* `Z_ne_zero`: **no zeros in the half-plane, Eq. (4.14)**: `Z_L[ζ] ≠ 0` for every bounded measurable function `ζ` with `Im ζ ≥ c > 0`. There is no other premise;
* `im_deriv_nonpos`: **the sign of every first derivative, Eq. (4.14)**: `Im ∂/∂ε log Z_L[ζ + ε f] ≤ 0` for `f ≥ 0`;
* `exists_analytic_log`, `gam`, `gam_spec`, `im_pd_gam_nonpos`, `pd_gam_zero`: the function `Γ_L(ζ, ε)` of Eq. (4.17) as an analytic logarithm for `∑ |ε_i| < Im ζ`, with the signs of its derivatives and its
  first derivative at `ε = 0`.
-/

set_option linter.style.longLine false

/-! ### The partition function is an entire function of the strengths of all sources -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ComplexConjugate

set_option linter.style.longLine false

namespace TorusField

/-! #### Exponential moments with a linear functional in the exponent -/

section ExpMoment

open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The multilinear function `(x_1, …, x_n) ↦ b x_1 ⋯ b x_n`. -/
noncomputable def powCMM (n : ℕ) (b : E →L[ℂ] ℂ) : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap fun _ => b

lemma powCMM_apply (n : ℕ) (b : E →L[ℂ] ℂ) (x : E) : powCMM n b (fun _ => x) = b x ^ n := by
  simp [powCMM, List.ofFn_const]

lemma norm_powCMM_le (n : ℕ) (b : E →L[ℂ] ℂ) : ‖powCMM n b‖ ≤ ‖b‖ ^ n := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma continuous_powCMM (n : ℕ) : Continuous (powCMM n : (E →L[ℂ] ℂ) → _) := by
  have h1 := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ (fun _ : Fin n => E) (fun _ : Fin n => ℂ) ℂ).coe_continuous
  have h2 : Continuous fun b : E →L[ℂ] ℂ => (fun _ : Fin n => b) := continuous_pi fun _ => continuous_id
  exact (ContinuousLinearMap.apply ℂ _ (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ)).continuous.comp (h1.comp h2)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {A : Ω → ℂ} {B : Ω → E →L[ℂ] ℂ}

/-- The power series of `x ↦ E [A exp (B x)]`. -/
noncomputable def expMomentSeries (A : Ω → ℂ) (B : Ω → E →L[ℂ] ℂ) (P : Measure Ω) : FormalMultilinearSeries ℂ E ℂ :=
  fun n => ∫ ω, (A ω * (n ! : ℂ)⁻¹) • powCMM n (B ω) ∂P

/-- **`x ↦ E [A exp (B x)]` is an entire function on a normed space** if `|A| exp (r |B|)` is integrable for all `r`; its power series is explicit. -/
theorem hasFPowerSeriesOnBall_expMoment (hA : AEStronglyMeasurable A P) (hB : AEStronglyMeasurable B P)
    (h : ∀ r : ℝ, 0 ≤ r → Integrable (fun ω => ‖A ω‖ * Real.exp (r * ‖B ω‖)) P) :
    HasFPowerSeriesOnBall (fun x => ∫ ω, A ω * Complex.exp (B ω x) ∂P) (expMomentSeries A B P) 0 ⊤ := by
  have hfac : ∀ n : ℕ, ‖(n ! : ℂ)⁻¹‖ = ((n ! : ℝ))⁻¹ := fun n => by rw [norm_inv, Complex.norm_natCast]
  -- the terms are bounded by the exponential function
  have key : ∀ (r : ℝ), 0 ≤ r → ∀ (n : ℕ) (ω : Ω), ‖A ω‖ * ((n ! : ℝ))⁻¹ * (‖B ω‖ ^ n * r ^ n) ≤ ‖A ω‖ * Real.exp (r * ‖B ω‖) := fun r hr n ω => by
    have h1 := Real.pow_div_factorial_le_exp (r * ‖B ω‖) (mul_nonneg hr (norm_nonneg (B ω))) n
    calc ‖A ω‖ * ((n ! : ℝ))⁻¹ * (‖B ω‖ ^ n * r ^ n) = ‖A ω‖ * ((r * ‖B ω‖) ^ n / n !) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have hint : ∀ n : ℕ, Integrable (fun ω => (A ω * (n ! : ℂ)⁻¹) • powCMM n (B ω)) P := fun n => by
    refine (h 1 zero_le_one).mono' ((hA.mul_const _).smul ((continuous_powCMM n).comp_aestronglyMeasurable hB)) (Eventually.of_forall fun ω => ?_)
    rw [norm_smul, norm_mul, hfac]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_powCMM_le n (B ω)) (by positivity)) ?_
    simpa using key 1 zero_le_one n ω
  refine ⟨?_, ENNReal.zero_lt_top, fun {y} _ => ?_⟩
  · refine le_of_eq (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_).symm
    refine FormalMultilinearSeries.le_radius_of_bound _ (∫ ω, ‖A ω‖ * Real.exp (r * ‖B ω‖) ∂P) fun n => ?_
    rw [expMomentSeries, mul_comm]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
    rw [← integral_const_mul]
    refine integral_mono ((hint n).norm.const_mul _) (h r r.2) fun ω => ?_
    beta_reduce
    rw [norm_smul, norm_mul, hfac]
    refine le_trans ?_ (key r r.2 n ω)
    calc (r : ℝ) ^ n * (‖A ω‖ * ((n ! : ℝ))⁻¹ * ‖powCMM n (B ω)‖) ≤ (r : ℝ) ^ n * (‖A ω‖ * ((n ! : ℝ))⁻¹ * ‖B ω‖ ^ n) := by
          have := norm_powCMM_le n (B ω); gcongr
      _ = _ := by ring
  · rw [zero_add]
    set F : ℕ → Ω → ℂ := fun n ω => A ω * (n ! : ℂ)⁻¹ * B ω y ^ n with hF
    have h1 : ∀ n, expMomentSeries A B P n (fun _ => y) = ∫ ω, F n ω ∂P := fun n => by
      rw [expMomentSeries, ContinuousMultilinearMap.integral_apply (hint n)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [hF, _root_.smul_apply, powCMM_apply, smul_eq_mul]
    have hFm : ∀ n, AEStronglyMeasurable (F n) P := fun n =>
      (hA.mul_const _).mul (((ContinuousLinearMap.apply ℂ ℂ y).continuous.comp_aestronglyMeasurable hB).pow n)
    have hFn : ∀ n ω, ‖F n ω‖ ≤ ‖A ω‖ * ((n ! : ℝ))⁻¹ * (‖y‖ * ‖B ω‖) ^ n := fun n ω => by
      simp only [hF, norm_mul, hfac, norm_pow]
      have h2 := (B ω).le_opNorm y
      rw [mul_comm ‖B ω‖] at h2
      gcongr
    have hE := h ‖y‖ (norm_nonneg y)
    have hFi : ∀ n, Integrable (F n) P := fun n => hE.mono' (hFm n) (Eventually.of_forall fun ω => (hFn n ω).trans (by
      have h2 := key ‖y‖ (norm_nonneg y) n ω
      rwa [mul_pow, mul_comm (‖y‖ ^ n)]))
    have hsum : Summable fun n => ∫ ω, ‖F n ω‖ ∂P := by
      refine summable_of_sum_range_le (c := ∫ ω, ‖A ω‖ * Real.exp (‖y‖ * ‖B ω‖) ∂P) (fun n => integral_nonneg fun ω => norm_nonneg _) fun n => ?_
      rw [← integral_finsetSum _ fun k _ => (hFi k).norm]
      refine integral_mono (integrable_finsetSum _ fun k _ => (hFi k).norm) hE fun ω => ?_
      beta_reduce
      have h2 := Real.sum_le_exp_of_nonneg (mul_nonneg (norm_nonneg y) (norm_nonneg (B ω))) n
      refine (Finset.sum_le_sum fun k _ => hFn k ω).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1]
    convert hasSum_integral_of_summable_integral_norm hFi hsum using 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce
    have h2 : HasSum (fun n => A ω * (B ω y ^ n / (n ! : ℂ))) (A ω * Complex.exp (B ω y)) := by
      have h3 := NormedSpace.expSeries_div_hasSum_exp (B ω y)
      rw [← Complex.exp_eq_exp_ℂ] at h3
      exact h3.mul_left _
    rw [← h2.tsum_eq]
    exact tsum_congr fun n => by simp only [hF]; ring

/-- The analytic function `E [A exp (B x)]`. -/
theorem analyticOnNhd_expMoment (hA : AEStronglyMeasurable A P) (hB : AEStronglyMeasurable B P)
    (h : ∀ r : ℝ, 0 ≤ r → Integrable (fun ω => ‖A ω‖ * Real.exp (r * ‖B ω‖)) P) : AnalyticOnNhd ℂ (fun x => ∫ ω, A ω * Complex.exp (B ω x) ∂P) univ := by
  have h1 := (hasFPowerSeriesOnBall_expMoment hA hB h).analyticOnNhd
  rwa [Metric.eball_top] at h1

/-- The derivative with respect to one parameter. -/
theorem hasDerivAt_expMoment {X : Ω → ℂ} (hA : AEStronglyMeasurable A P) (hX : AEStronglyMeasurable X P)
    (h : ∀ r : ℝ, 0 ≤ r → Integrable (fun ω => ‖A ω‖ * Real.exp (r * ‖X ω‖)) P) :
    HasDerivAt (fun ε : ℂ => ∫ ω, A ω * Complex.exp (ε * X ω) ∂P) (∫ ω, A ω * X ω ∂P) 0 := by
  set B : Ω → ℂ →L[ℂ] ℂ := fun ω => X ω • ContinuousLinearMap.id ℂ ℂ with hB
  have hn : ∀ ω, ‖B ω‖ = ‖X ω‖ := fun ω => by rw [hB]; simp [norm_smul]
  have hBm : AEStronglyMeasurable B P := hX.smul_const _
  have h1 := (hasFPowerSeriesOnBall_expMoment hA hBm (fun r hr => by simp_rw [hn]; exact h r hr)).hasFPowerSeriesAt.hasDerivAt
  have h2 : (fun ε : ℂ => ∫ ω, A ω * Complex.exp (ε * X ω) ∂P) = fun x => ∫ ω, A ω * Complex.exp (B ω x) ∂P := by
    ext ε; congr 1; ext ω; simp [hB, mul_comm]
  rw [h2]
  refine h1.congr_deriv ?_
  have hint : Integrable (fun ω => (A ω * ((1 : ℕ) ! : ℂ)⁻¹) • powCMM 1 (B ω)) P := by
    refine (h 1 zero_le_one).mono' ((hA.mul_const _).smul ((continuous_powCMM 1).comp_aestronglyMeasurable hBm)) (Eventually.of_forall fun ω => ?_)
    rw [norm_smul, norm_mul]
    have h3 := norm_powCMM_le 1 (B ω)
    rw [pow_one, hn] at h3
    have h4 := Real.add_one_le_exp (1 * ‖X ω‖)
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, norm_one, mul_one]
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) (norm_nonneg _)
    linarith
  rw [expMomentSeries, ContinuousMultilinearMap.integral_apply hint]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [_root_.smul_apply, powCMM_apply, smul_eq_mul]
  simp [hB]

end ExpMoment

end TorusField

/-! ### The smeared field for real functions, and the partition function as an exponential moment -/

set_option linter.style.longLine false

namespace TorusField

section Smeared2

/-- A bounded measurable real function on the plane. -/
structure IsBdd (h : ℝ × ℝ → ℝ) : Prop where
  measurable : Measurable h
  bound : ∃ B, ∀ y, |h y| ≤ B

/-- **The smeared field** `φ(h) = ∫ h φ` on the torus, for a real function `h`. -/
noncomputable def phi (L : ℝ) (h : ℝ × ℝ → ℝ) (ξ : Noise) : ℝ := (smeared L (fun x => (h x : ℂ)) ξ).re

variable {L : ℝ} {h : ℝ × ℝ → ℝ}

lemma IsBdd.measurable_ofReal (hh : IsBdd h) : Measurable fun x => (h x : ℂ) := Complex.measurable_ofReal.comp hh.measurable

lemma IsBdd.norm_ofReal_le (hh : IsBdd h) : ∃ B : ℝ, ∀ y, ‖(h y : ℂ)‖ ≤ B := by
  obtain ⟨B, hB⟩ := hh.bound
  exact ⟨B, fun y => by rw [Complex.norm_real]; exact hB y⟩

lemma IsBdd.integrableOn (hh : IsBdd h) (L : ℝ) : IntegrableOn (fun x => (h x : ℂ)) (box L) := by
  obtain ⟨B, hB⟩ := hh.norm_ofReal_le
  exact integrableOn_of_bounded hh.measurable_ofReal hB L

lemma IsBdd.spec (hL : 0 < L) (hh : IsBdd h) : MemLp (smeared L fun x => (h x : ℂ)) 2 noise ∧
    Tendsto (fun M => eLpNorm (smearedM L (fun x => (h x : ℂ)) M - smeared L fun x => (h x : ℂ)) 2 noise) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hh.norm_ofReal_le
  exact smeared_spec hL (hh.integrableOn L) (bessel_of_bounded hL hh.measurable_ofReal hB)

lemma memLp_smearedM (hζ : IntegrableOn (fun x => (h x : ℂ)) (box L)) (M : ℕ) : MemLp (smearedM L (fun x => (h x : ℂ)) M) 2 noise := by
  rw [smearedM_fun hζ]; exact stdNormal_xi.memLp_clin _ _

lemma memLp_phi (hL : 0 < L) (hh : IsBdd h) : MemLp (phi L h) 2 noise := (hh.spec hL).1.re

lemma smearedM_ofReal (L : ℝ) (h : ℝ × ℝ → ℝ) (M : ℕ) (ξ : Noise) : smearedM L (fun x => (h x : ℂ)) M ξ = ((∫ x in box L, h x * field L M ξ x : ℝ) : ℂ) := by
  have h1 : ∀ x, (h x : ℂ) * (field L M ξ x : ℂ) = ((h x * field L M ξ x : ℝ) : ℂ) := fun x => (Complex.ofReal_mul _ _).symm
  rw [smearedM]; simp_rw [h1]; exact integral_ofReal

/-- The integrals with cutoff converge to the smeared field in `L²`. -/
lemma tendsto_smearedM_phi (hL : 0 < L) (hh : IsBdd h) :
    Tendsto (fun M => eLpNorm (smearedM L (fun x => (h x : ℂ)) M - fun ξ => (phi L h ξ : ℂ)) 2 noise) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hh.spec hL).2 (fun _ => bot_le) fun M => ?_
  have m1 := (memLp_smearedM (hh.integrableOn L) M).aestronglyMeasurable
  refine eLpNorm_mono (m1.sub (Complex.continuous_ofReal.comp_aestronglyMeasurable (memLp_phi hL hh).aestronglyMeasurable)) fun ξ => ?_
  have h1 : smearedM L (fun x => (h x : ℂ)) M ξ - (phi L h ξ : ℂ) = (((smearedM L (fun x => (h x : ℂ)) M ξ - smeared L (fun x => (h x : ℂ)) ξ).re : ℝ) : ℂ) := by
    rw [Complex.sub_re, smearedM_ofReal, Complex.ofReal_re, phi, Complex.ofReal_sub]
  rw [Pi.sub_apply, h1, Complex.norm_real, Pi.sub_apply]
  exact Complex.abs_re_le_norm _

variable {κ : Type*} [Fintype κ] {f : κ → ℝ × ℝ → ℝ}

lemma measurable_lincomb (hf : ∀ k, IsBdd (f k)) (z : κ → ℂ) : Measurable fun x => ∑ k, z k * (f k x : ℂ) :=
  Finset.measurable_sum _ fun k _ => (Complex.measurable_ofReal.comp (hf k).measurable).const_mul _

lemma bounded_lincomb (hf : ∀ k, IsBdd (f k)) (z : κ → ℂ) : ∃ B : ℝ, ∀ x, ‖∑ k, z k * (f k x : ℂ)‖ ≤ B := by
  choose B hB using fun k => (hf k).bound
  refine ⟨∑ k, ‖z k‖ * B k, fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)⟩
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hB k x) (norm_nonneg _)

/-- **The smeared field is linear in the function**, almost surely. -/
theorem smeared_lincomb (hL : 0 < L) (hf : ∀ k, IsBdd (f k)) (z : κ → ℂ) :
    smeared L (fun x => ∑ k, z k * (f k x : ℂ)) =ᵐ[noise] fun ξ => ∑ k, z k * (phi L (f k) ξ : ℂ) := by
  have mk : ∀ k, MemLp (fun ξ => z k * (phi L (f k) ξ : ℂ)) 2 noise := fun k => ((memLp_phi hL (hf k)).ofReal (K := ℂ)).const_mul _
  refine L2lim_ae_eq (memLp_finsetSum _ fun k _ => mk k) ?_
  have h1 : ∀ M ξ, smearedM L (fun x => ∑ k, z k * (f k x : ℂ)) M ξ = ∑ k, z k * smearedM L (fun x => (f k x : ℂ)) M ξ := fun M ξ => by
    have h2 : IntegrableOn (fun x => ∑ k, z k * (f k x : ℂ)) (box L) := integrable_finsetSum _ fun k _ => ((hf k).integrableOn L).const_mul _
    have h3 : ∀ q, fc L (fun x => ∑ k, z k * (f k x : ℂ)) q = ∑ k, z k * fc L (fun x => (f k x : ℂ)) q := fun q => by
      simp only [fc]
      rw [← Finset.sum_congr rfl fun k _ => integral_const_mul (z k) _, ← integral_finsetSum _ fun k _ => (integrable_mul_mode ((hf k).integrableOn L) q).const_mul _]
      exact integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring)
    rw [smearedM_eq h2, clin]
    simp_rw [smearedM_eq ((hf _).integrableOn L), clin, h3, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => by ring
  have h2 : Tendsto (fun M => ∑ k, ‖z k‖ₑ * eLpNorm (smearedM L (fun x => (f k x : ℂ)) M - fun ξ => (phi L (f k) ξ : ℂ)) 2 noise) atTop (𝓝 0) := by
    have h3 : Tendsto (fun M => ∑ k, ‖z k‖ₑ * eLpNorm (smearedM L (fun x => (f k x : ℂ)) M - fun ξ => (phi L (f k) ξ : ℂ)) 2 noise) atTop (𝓝 (∑ k, ‖z k‖ₑ * 0)) :=
      tendsto_finsetSum _ fun k _ => ENNReal.Tendsto.const_mul (tendsto_smearedM_phi hL (hf k)) (Or.inr eNorm_ne_top)
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) fun M => ?_
  have m1 : ∀ k, MemLp (smearedM L (fun x => (f k x : ℂ)) M - fun ξ => (phi L (f k) ξ : ℂ)) 2 noise := fun k =>
    (memLp_smearedM ((hf k).integrableOn L) M).sub ((memLp_phi hL (hf k)).ofReal (K := ℂ))
  have h4 : (smearedM L (fun x => ∑ k, z k * (f k x : ℂ)) M - fun ξ => ∑ k, z k * (phi L (f k) ξ : ℂ)) =
      ∑ k, z k • (smearedM L (fun x => (f k x : ℂ)) M - fun ξ => (phi L (f k) ξ : ℂ)) := by
    ext ξ
    rw [Pi.sub_apply, h1, ← Finset.sum_sub_distrib, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [h4]
  refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [eLpNorm_const_smul]

lemma smeared_eq_phi (hL : 0 < L) (hh : IsBdd h) : smeared L (fun x => (h x : ℂ)) =ᵐ[noise] fun ξ => (phi L h ξ : ℂ) :=
  L2lim_ae_eq ((memLp_phi hL hh).ofReal (K := ℂ)) (tendsto_smearedM_phi hL hh)

/-- Exponential moments of the smeared field. -/
lemma integrable_exp_phi (hL : 0 < L) (hh : IsBdd h) (t : ℝ) : Integrable (fun ξ => Real.exp (t * phi L h ξ)) noise := by
  have h1 := smeared_lincomb hL (κ := Unit) (f := fun _ => h) (fun _ => hh) fun _ => Complex.I
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  obtain ⟨B, hB⟩ := bounded_lincomb (κ := Unit) (f := fun _ => h) (fun _ => hh) fun _ => Complex.I
  have hm := measurable_lincomb (κ := Unit) (f := fun _ => h) (fun _ => hh) fun _ => Complex.I
  simp only [Finset.univ_unique, Finset.sum_singleton] at hB hm
  have h2 := (exp_im_smeared_le hL (integrableOn_of_bounded hm hB L) (bessel_of_bounded hL hm hB) t).1
  refine h2.congr ?_
  filter_upwards [h1] with ξ hξ
  rw [hξ]; simp

/-- Exponential moments of the moduli of several smeared fields. -/
lemma integrable_exp_sum_abs_phi (hL : 0 < L) (hf : ∀ k, IsBdd (f k)) (t : ℝ) :
    Integrable (fun ξ => Real.exp (t * ∑ k, |phi L (f k) ξ|)) noise := by
  have hm : AEStronglyMeasurable (fun ξ => Real.exp (t * ∑ k, |phi L (f k) ξ|)) noise := by
    refine Real.continuous_exp.comp_aestronglyMeasurable (AEStronglyMeasurable.const_mul ?_ t)
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => (memLp_phi hL (hf k)).aestronglyMeasurable.norm
  rcases isEmpty_or_nonempty κ with he | hne
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero]; exact integrable_const _
  set m : ℝ := (Fintype.card κ : ℝ) with hmdef
  have hm0 : 0 < m := by rw [hmdef]; exact_mod_cast Fintype.card_pos
  have hi : Integrable (fun ξ => ∑ k, (Real.exp (t * m * phi L (f k) ξ) + Real.exp (-(t * m) * phi L (f k) ξ))) noise :=
    integrable_finsetSum _ fun k _ => (integrable_exp_phi hL (hf k) _).add (integrable_exp_phi hL (hf k) _)
  refine hi.mono' hm (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : κ => m⁻¹) (p := fun k => t * m * |phi L (f k) ξ|) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hmdef]; field_simp) fun _ _ => mem_univ _
  have h2 : ∑ k, m⁻¹ • (t * m * |phi L (f k) ξ|) = t * ∑ k, |phi L (f k) ξ| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul]; field_simp
  rw [h2] at h1
  refine h1.trans (Finset.sum_le_sum fun k _ => ?_)
  have hm1 : m⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [hmdef]; exact_mod_cast Fintype.card_pos (α := κ)
  have h3 : Real.exp (t * m * |phi L (f k) ξ|) ≤ Real.exp (t * m * phi L (f k) ξ) + Real.exp (-(t * m) * phi L (f k) ξ) := by
    rcases abs_cases (phi L (f k) ξ) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4]
    · linarith [Real.exp_pos (-(t * m) * phi L (f k) ξ)]
    · have h5 : t * m * -phi L (f k) ξ = -(t * m) * phi L (f k) ξ := by ring
      rw [h5]; linarith [Real.exp_pos (t * m * phi L (f k) ξ)]
  rw [smul_eq_mul]
  calc m⁻¹ * Real.exp (t * m * |phi L (f k) ξ|) ≤ 1 * Real.exp (t * m * |phi L (f k) ξ|) := mul_le_mul_of_nonneg_right hm1 (Real.exp_pos _).le
    _ ≤ _ := by rw [one_mul]; exact h3

lemma aestronglyMeasurable_cubic (hL : 0 < L) : AEStronglyMeasurable (cubic L) noise := by
  have h2 : AEStronglyMeasurable (fun ξ : Noise => ξ 0) noise := (measurable_pi_apply (0 : ℤ × ℤ)).aestronglyMeasurable
  have h1 : AEStronglyMeasurable (fun ξ : Noise => cubicT L ξ + 3 * shift L * (L * ξ 0)) noise :=
    (cubicT_spec hL).1.aestronglyMeasurable.add ((h2.const_mul L).const_mul (3 * shift L))
  exact h1.congr (cubic_ae_eq hL).symm

/-- The linear functional of the source strengths in the exponent. -/
noncomputable def srcB (g L : ℝ) (f : κ → ℝ × ℝ → ℝ) (ξ : Noise) : (κ → ℂ) →L[ℂ] ℂ :=
  ∑ k, (-(Complex.I * g * (phi L (f k) ξ : ℂ))) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) k

lemma srcB_apply (g L : ℝ) (f : κ → ℝ × ℝ → ℝ) (ξ : Noise) (z : κ → ℂ) : srcB g L f ξ z = -(Complex.I * g * ∑ k, z k * (phi L (f k) ξ : ℂ)) := by
  rw [srcB, _root_.sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

lemma norm_srcB_le (g L : ℝ) (f : κ → ℝ × ℝ → ℝ) (ξ : Noise) : ‖srcB g L f ξ‖ ≤ |g| * ∑ k, |phi L (f k) ξ| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [srcB_apply, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg g)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z k) (abs_nonneg _)

lemma aestronglyMeasurable_srcB (g : ℝ) (hL : 0 < L) (hf : ∀ k, IsBdd (f k)) : AEStronglyMeasurable (srcB g L f) noise := by
  have h1 : srcB g L f = fun ξ => ∑ k, (-(Complex.I * g * (phi L (f k) ξ : ℂ))) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) k := rfl
  rw [h1]
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => AEStronglyMeasurable.smul_const ?_ _
  exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable (memLp_phi hL (hf k)).aestronglyMeasurable).const_mul _).neg

/-- The weight of the cubic term. -/
noncomputable def cubicWeight (g L : ℝ) (ξ : Noise) : ℂ := Complex.exp (-(Complex.I * g * (cubic L ξ : ℂ)))

lemma norm_cubicWeight (g L : ℝ) (ξ : Noise) : ‖cubicWeight g L ξ‖ = 1 := by
  rw [cubicWeight, Complex.norm_exp]; simp

lemma aestronglyMeasurable_cubicWeight (g : ℝ) (hL : 0 < L) : AEStronglyMeasurable (cubicWeight g L) noise :=
  Complex.continuous_exp.comp_aestronglyMeasurable ((Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_cubic hL)).const_mul _).neg

lemma integrable_cubicWeight_exp (g : ℝ) (hL : 0 < L) (hf : ∀ k, IsBdd (f k)) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ξ => ‖cubicWeight g L ξ‖ * Real.exp (r * ‖srcB g L f ξ‖)) noise := by
  have h1 := integrable_exp_sum_abs_phi hL hf (r * |g|)
  refine h1.mono' ((aestronglyMeasurable_cubicWeight g hL).norm.mul (Real.continuous_exp.comp_aestronglyMeasurable ((aestronglyMeasurable_srcB g hL hf).norm.const_mul r)))
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_cubicWeight, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_srcB_le g L f ξ) hr

/-- The partition function with sources as an exponential moment. -/
theorem Z_eq_expMoment (g : ℝ) (hL : 0 < L) (hf : ∀ k, IsBdd (f k)) (z : κ → ℂ) :
    Z g L (fun x => ∑ k, z k * (f k x : ℂ)) = ∫ ξ, cubicWeight g L ξ * Complex.exp (srcB g L f ξ z) ∂noise := by
  refine integral_congr_ae ?_
  filter_upwards [smeared_lincomb hL hf z] with ξ hξ
  rw [hξ, srcB_apply, cubicWeight, ← Complex.exp_add]
  congr 1; ring

/-- **The partition function is an entire function of the strengths of all sources together.** -/
theorem analyticOnNhd_Z (g : ℝ) (hL : 0 < L) (hf : ∀ k, IsBdd (f k)) : AnalyticOnNhd ℂ (fun z : κ → ℂ => Z g L fun x => ∑ k, z k * (f k x : ℂ)) univ := by
  simp_rw [Z_eq_expMoment g hL hf]
  exact analyticOnNhd_expMoment (aestronglyMeasurable_cubicWeight g hL) (aestronglyMeasurable_srcB g hL hf) fun r hr => integrable_cubicWeight_exp g hL hf hr

/-- **The derivative with respect to one source**: `∂/∂ε Z[ζ + ε h] = E [-i g φ(h) exp {-i g ∫ (:φ³: + ζ φ)}]` at `ε = 0`. -/
theorem hasDerivAt_Z (g : ℝ) (hL : 0 < L) (hf : ∀ k, IsBdd (f k)) (z : κ → ℂ) (hh : IsBdd h) :
    HasDerivAt (fun ε : ℂ => Z g L fun x => ∑ k, z k * (f k x : ℂ) + ε * (h x : ℂ))
      (∫ ξ, cubicWeight g L ξ * Complex.exp (srcB g L f ξ z) * (-(Complex.I * g * (phi L h ξ : ℂ))) ∂noise) 0 := by
  have hf' : ∀ k : Option κ, IsBdd ((fun o : Option κ => o.elim h f) k) := fun k => by cases k with
    | none => exact hh
    | some k => exact hf k
  have hAm : AEStronglyMeasurable (fun ξ => cubicWeight g L ξ * Complex.exp (srcB g L f ξ z)) noise :=
    (aestronglyMeasurable_cubicWeight g hL).mul (Complex.continuous_exp.comp_aestronglyMeasurable
      ((ContinuousLinearMap.apply ℂ ℂ z).continuous.comp_aestronglyMeasurable (aestronglyMeasurable_srcB g hL hf)))
  have hXm : AEStronglyMeasurable (fun ξ => -(Complex.I * g * (phi L h ξ : ℂ))) noise :=
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable (memLp_phi hL hh).aestronglyMeasurable).const_mul _).neg
  have h1 := hasDerivAt_expMoment hAm hXm fun r hr => by
    have h2 := integrable_exp_sum_abs_phi hL hf' ((r + ‖z‖) * |g|)
    refine h2.mono' (hAm.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable (hXm.norm.const_mul r))) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_cubicWeight, one_mul, Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := (Complex.re_le_norm _).trans (((srcB g L f ξ).le_opNorm z).trans (mul_le_mul_of_nonneg_right (norm_srcB_le g L f ξ) (norm_nonneg z)))
    have h4 : ‖-(Complex.I * g * (phi L h ξ : ℂ))‖ = |g| * |phi L h ξ| := by simp
    have h5 : ∑ k : Option κ, |phi L ((fun o : Option κ => o.elim h f) k) ξ| = |phi L h ξ| + ∑ k, |phi L (f k) ξ| := Fintype.sum_option _
    rw [h4, h5]
    have h6 : 0 ≤ |g| * |phi L h ξ| := by positivity
    have h7 : 0 ≤ |g| * ∑ k, |phi L (f k) ξ| := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    nlinarith [mul_nonneg hr h7, mul_nonneg (norm_nonneg z) h6]
  have h8 : (fun ε : ℂ => Z g L fun x => ∑ k, z k * (f k x : ℂ) + ε * (h x : ℂ)) =
      fun ε : ℂ => ∫ ξ, cubicWeight g L ξ * Complex.exp (srcB g L f ξ z) * Complex.exp (ε * -(Complex.I * g * (phi L h ξ : ℂ))) ∂noise := by
    ext ε
    have h9 := Z_eq_expMoment g hL hf' fun o : Option κ => o.elim ε z
    have h10 : (fun x => ∑ k : Option κ, (fun o : Option κ => o.elim ε z) k * (((fun o : Option κ => o.elim h f) k x : ℝ) : ℂ)) = fun x => ∑ k, z k * (f k x : ℂ) + ε * (h x : ℂ) := by
      ext x; rw [Fintype.sum_option]; simp only [Option.elim_none, Option.elim_some]; ring
    rw [h10] at h9
    rw [h9]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [mul_assoc, ← Complex.exp_add, srcB_apply, srcB_apply, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    congr 2; ring
  rw [h8]; exact h1

end Smeared2

end TorusField

/-! ### Translation invariance: the first derivative with respect to a source -/

set_option linter.style.longLine false

namespace TorusField

section LatticeShift

variable {N : ℕ} [NeZero N] {L : ℝ} {s : Site N → ℝ} {μ : Measure (Site N → ℝ)}

omit [NeZero N] in
lemma measurable_translate (b : Site N) : Measurable fun (φ : Site N → ℝ) (x : Site N) => φ (x - b) := Measurable.of_eval fun x => measurable_pi_apply (x - b)

/-- The Gaussian law with a translation invariant covariance is translation invariant. -/
lemma isGaussianCov_translate (h : IsGaussianCov μ (specCov L s)) (b : Site N) : IsGaussianCov (μ.map fun (φ : Site N → ℝ) (x : Site N) => φ (x - b)) (specCov L s) where
  isProbabilityMeasure := by
    have := h.isProbabilityMeasure
    exact (Measure.isProbabilityMeasure_map_iff (measurable_translate b).aemeasurable).2 inferInstance
  charFun_eq t := by
    have hc : Continuous fun φ : Site N → ℝ => Complex.exp (Complex.I * ((∑ x, t x * φ x : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x))))
    rw [integral_map (measurable_translate b).aemeasurable hc.aestronglyMeasurable]
    have h1 : ∀ φ : Site N → ℝ, ∑ x, t x * φ (x - b) = ∑ x, t (x + b) * φ x := fun φ => by
      rw [← Equiv.sum_comp (Equiv.addRight b)]
      exact Finset.sum_congr rfl fun x _ => by simp only [Equiv.coe_addRight, add_sub_cancel_right]
    simp_rw [h1]
    rw [h.charFun_eq fun x => t (x + b)]
    have h2 : ∀ x y : Site N, specCov L s (x + b) (y + b) = specCov L s x y := fun x y => by rw [specCov, specCov, add_sub_add_right_eq_sub]
    have h3 : ∑ x, ∑ y, t (x + b) * specCov L s x y * t (y + b) = ∑ x, ∑ y, t x * specCov L s x y * t y := by
      rw [← Equiv.sum_comp (Equiv.addRight b) fun x => ∑ y, t x * specCov L s x y * t y]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp (Equiv.addRight b) fun y => t (Equiv.addRight b x) * specCov L s (Equiv.addRight b x) y * t y]
      exact Finset.sum_congr rfl fun y _ => by simp only [Equiv.coe_addRight, h2]
    rw [h3]

/-- **Translation invariance of the partition function on the lattice.** -/
theorem latZ_translate (h : IsGaussianCov μ (specCov L s)) (g v : ℝ) (ζ : Site N → ℂ) (b : Site N) : latZ g L μ v (fun x => ζ (x + b)) = latZ g L μ v ζ := by
  have h1 : μ.map (fun (φ : Site N → ℝ) (x : Site N) => φ (x - b)) = μ := (isGaussianCov_translate h b).unique h
  have hc : Continuous fun φ : Site N → ℝ => Complex.exp (-(Complex.I * g * ((L / N) ^ 2 * ∑ x, ((φ x : ℂ) ^ 3 - 3 * v * φ x + ζ x * φ x)))) := by fun_prop
  have h2 := integral_map (μ := μ) (measurable_translate b).aemeasurable hc.aestronglyMeasurable
  rw [h1] at h2
  rw [latZ, latZ, h2]
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  beta_reduce
  have h3 : ∑ x, ((φ x : ℂ) ^ 3 - 3 * v * φ x + ζ (x + b) * φ x) = ∑ x, (((φ (x - b) : ℝ) : ℂ) ^ 3 - 3 * v * ((φ (x - b) : ℝ) : ℂ) + ζ x * ((φ (x - b) : ℝ) : ℂ)) := by
    rw [← Equiv.sum_comp (Equiv.addRight b) fun x => ((φ (x - b) : ℝ) : ℂ) ^ 3 - 3 * v * ((φ (x - b) : ℝ) : ℂ) + ζ x * ((φ (x - b) : ℝ) : ℂ)]
    exact Finset.sum_congr rfl fun x _ => by simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [h3]

end LatticeShift

section Modes

variable {L : ℝ}

lemma mode_zero (L : ℝ) (x : ℝ × ℝ) : mode L 0 x = 1 / L := by simp [mode, cas]

lemma zero_mem_cube (M : ℕ) : (0 : ℤ × ℤ) ∈ cube M := by simp [mem_cube, sup]

lemma quad_mode_two (hL : 0 < L) {N : ℕ} [NeZero N] {M : ℕ} (hM : 3 * M < N) {k q : ℤ × ℤ} (hk : k ∈ cube M) (hq : q ∈ cube M) :
    Quad L N fun x => mode L k x * mode L q x :=
  ((quad_mode_three hL hM hk hq (zero_mem_cube M)).const_mul L).congr fun x => by rw [mode_zero]; field_simp

/-- **The modes are orthonormal.** -/
theorem integral_mode_mul_mode (hL : 0 < L) (k q : ℤ × ℤ) : ∫ x in box L, mode L k x * mode L q x = if k = q then 1 else 0 := by
  set M := max (sup k) (sup q) with hMdef
  have hk : k ∈ cube M := mem_cube.2 (le_max_left _ _)
  have hq : q ∈ cube M := mem_cube.2 (le_max_right _ _)
  have hN : ((3 * M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← (quad_mode_two hL (N := 3 * M + 1) (by omega) hk hq).eq]
  simp_rw [mode_eq, wave_pos hL, div_mul_div_comm]
  rw [← Finset.sum_div, sum_lm_lm']
  have h1 : red (3 * M + 1) k = red (3 * M + 1) q ↔ k = q := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h2 := mem_cube.1 hk
    have h3 := mem_cube.1 hq
    rw [← rep_red (N := 3 * M + 1) (q := k) (by omega), ← rep_red (N := 3 * M + 1) (q := q) (by omega), h]
  simp only [h1]
  split_ifs
  · field_simp
  · ring

lemma isBdd_mode (hL : 0 < L) (k : ℤ × ℤ) : IsBdd (mode L k) := by
  refine ⟨(continuous_mode L k).measurable, 2 / L, fun y => ?_⟩
  rw [mode, abs_div, abs_of_pos hL]; gcongr; exact abs_cas_le _

lemma fc_mode (hL : 0 < L) (k q : ℤ × ℤ) : fc L (fun x => (mode L k x : ℂ)) q = if q = k then 1 else 0 := by
  have h1 : ∀ x, (mode L k x : ℂ) * (mode L q x : ℂ) = ((mode L k x * mode L q x : ℝ) : ℂ) := fun x => (Complex.ofReal_mul _ _).symm
  have h2 : ∫ x in box L, ((mode L k x * mode L q x : ℝ) : ℂ) = ((∫ x in box L, mode L k x * mode L q x : ℝ) : ℂ) := integral_ofReal
  rw [fc]; simp_rw [h1]
  rw [h2, integral_mode_mul_mode hL]
  by_cases h : k = q
  · rw [ite_eq_left h, ite_eq_left h.symm]; exact Complex.ofReal_one
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]; exact Complex.ofReal_zero

/-- The smeared field of a mode is a multiple of one variable. -/
theorem phi_mode (hL : 0 < L) (k : ℤ × ℤ) : phi L (mode L k) =ᵐ[noise] fun ξ => cc L k * ξ k := by
  have hx : MemLp (fun ξ : Noise => ((cc L k * ξ k : ℝ) : ℂ)) 2 noise := by
    have h2 : (fun ξ : Noise => ((cc L k * ξ k : ℝ) : ℂ)) = clin xi {k} fun q => (cc L q : ℂ) := by
      ext ξ; simp [clin, xi]
    rw [h2]; exact stdNormal_xi.memLp_clin _ _
  have h1 : smeared L (fun x => (mode L k x : ℂ)) =ᵐ[noise] fun ξ => ((cc L k * ξ k : ℝ) : ℂ) := by
    refine L2lim_ae_eq hx (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (sup k)] with M hM
    have h2 : smearedM L (fun x => (mode L k x : ℂ)) M - (fun ξ => ((cc L k * ξ k : ℝ) : ℂ)) = 0 := by
      ext ξ
      rw [Pi.sub_apply, smearedM_eq ((isBdd_mode hL k).integrableOn L), clin]
      simp_rw [fc_mode hL, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
      rw [Finset.sum_ite_eq' (cube M) k, ite_eq_left (mem_cube.2 hM), xi, Pi.zero_apply]
      push_cast; ring
    rw [h2, eLpNorm_zero]
  filter_upwards [h1] with ξ hξ
  rw [phi, hξ, Complex.ofReal_re]

end Modes

/-! #### Evenness in the strength of a mode -/

section Even

variable {L : ℝ}

/-- A translation by half a wavelength changes the sign of a mode. -/
lemma mode_half (hL : 0 < L) {N : ℕ} [NeZero N] {k : ℤ × ℤ} {b : Site N} (hb : ec (red N k) b = -1) (x : Site N) :
    mode L k (pos L (x + b)) = -mode L k (pos L x) := by
  rw [mode_eq, mode_eq, wave_pos hL, wave_pos hL, lm_shift, hb]; simp [neg_div]

/-- On lattices whose number of points is a multiple of `2 |k_i|` there is such a translation. -/
lemma exists_half {k : ℤ × ℤ} (hk : k ≠ 0) : ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, ∀ [NeZero (m * (n + 1))], ∃ b : Site (m * (n + 1)), ec (red (m * (n + 1)) k) b = -1 := by
  have key : ∀ (j : ℤ) (n : ℕ) [NeZero (2 * j.natAbs * (n + 1))], j ≠ 0 → (ZMod.stdAddChar ((j * (n + 1 : ℕ) : ℤ) : ZMod (2 * j.natAbs * (n + 1))) : ℂ) = -1 := by
    intro j n _ hj
    rw [ZMod.stdAddChar_coe]
    have h1 : ((j.natAbs : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.2 hj
    have h2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rcases Int.natAbs_eq j with h | h
    · have h3 : (j : ℂ) = (j.natAbs : ℂ) := by rw [h]; simp
      have h4 : 2 * (Real.pi : ℂ) * Complex.I * ((j * (n + 1 : ℕ) : ℤ) : ℂ) / ((2 * j.natAbs * (n + 1) : ℕ) : ℂ) = Real.pi * Complex.I := by
        push_cast; rw [h3]; field_simp
      rw [h4, Complex.exp_pi_mul_I]
    · have h3 : (j : ℂ) = -(j.natAbs : ℂ) := by rw [h]; simp
      have h4 : 2 * (Real.pi : ℂ) * Complex.I * ((j * (n + 1 : ℕ) : ℤ) : ℂ) / ((2 * j.natAbs * (n + 1) : ℕ) : ℂ) = -(Real.pi * Complex.I) := by
        push_cast; rw [h3]; field_simp
      rw [h4, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  by_cases h1 : k.1 = 0
  · have h2 : k.2 ≠ 0 := fun h => hk (Prod.ext h1 h)
    refine ⟨2 * k.2.natAbs, by have := Int.natAbs_pos.2 h2; omega, fun n _ => ⟨(0, ((n + 1 : ℕ) : ZMod _)), ?_⟩⟩
    have h3 := key k.2 n h2
    rw [ec, red]
    simp only [mul_zero, zero_add]
    rw [← h3]; congr 1; push_cast; ring
  · refine ⟨2 * k.1.natAbs, by have := Int.natAbs_pos.2 h1; omega, fun n _ => ⟨(((n + 1 : ℕ) : ZMod _), 0), ?_⟩⟩
    have h3 := key k.1 n h1
    rw [ec, red]
    simp only [mul_zero, add_zero]
    rw [← h3]; congr 1; push_cast; ring

/-- The coefficients of `ζ + δ e_k` on the lattice are those on the torus, if the lattice is fine enough. -/
lemma coef_const_add_mode (hL : 0 < L) (k q : ℤ × ℤ) (ζ δ : ℂ) {N : ℕ} [NeZero N] (hN : 3 * max (sup k) (sup q) < N) :
    ((L / N : ℝ) : ℂ) ^ 2 * ∑ x : Site N, (ζ + δ * (mode L k (pos L x) : ℂ)) * (mode L q (pos L x) : ℂ) = ∫ x in box L, (ζ + δ * (mode L k x : ℂ)) * (mode L q x : ℂ) := by
  have hk' : k ∈ cube (max (sup k) (sup q)) := mem_cube.2 (le_max_left _ _)
  have hq' : q ∈ cube (max (sup k) (sup q)) := mem_cube.2 (le_max_right _ _)
  have q1 := quad_mode hL (N := N) hN hq'
  have q2 := quad_mode_two hL (N := N) hN hk' hq'
  have h3 : ∀ x, (ζ + δ * (mode L k x : ℂ)) * (mode L q x : ℂ) = ζ * ((mode L q x : ℝ) : ℂ) + δ * ((mode L k x * mode L q x : ℝ) : ℂ) := fun x => by push_cast; ring
  have i1 : IntegrableOn (fun x => ζ * ((mode L q x : ℝ) : ℂ)) (box L) := q1.int.ofReal.const_mul ζ
  have i2 : IntegrableOn (fun x => δ * ((mode L k x * mode L q x : ℝ) : ℂ)) (box L) := q2.int.ofReal.const_mul δ
  have e1 : ∫ x in box L, ((mode L q x : ℝ) : ℂ) = ((∫ x in box L, mode L q x : ℝ) : ℂ) := integral_ofReal
  have e2 : ∫ x in box L, ((mode L k x * mode L q x : ℝ) : ℂ) = ((∫ x in box L, mode L k x * mode L q x : ℝ) : ℂ) := integral_ofReal
  simp_rw [h3]
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, e1, e2, ← q1.eq, ← q2.eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast; ring

lemma norm_const_add_mode_le (hL : 0 < L) (k : ℤ × ℤ) (ζ δ : ℂ) (y : ℝ × ℝ) : ‖ζ + δ * (mode L k y : ℂ)‖ ≤ ‖ζ‖ + ‖δ‖ * (2 / L) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : |mode L k y| ≤ 2 / L := by rw [mode, abs_div, abs_of_pos hL]; gcongr; exact abs_cas_le _
  gcongr

/-- The lattice partition functions with a constant and one mode converge. -/
lemma tendsto_latZ_const_add_mode (hL : 0 < L) (k : ℤ × ℤ) (g : ℝ) (ζ δ : ℂ) {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => latZ g L (lapLaw (N n) L) ((∑ q : Site (N n), lapSpec L q) / L ^ 2) fun x => ζ + δ * (mode L k (pos L x) : ℂ)) atTop
      (𝓝 (ZT g L fun x => ζ + δ * (mode L k x : ℂ))) := by
  have hint : IntegrableOn (fun x => ζ + δ * (mode L k x : ℂ)) (box L) :=
    (integrableOn_const (volume_box_lt_top L).ne).add (((isBdd_mode hL k).integrableOn L).const_mul δ)
  have hv : Tendsto (fun n : ℕ => (∑ q : Site (N n), lapSpec L q) / L ^ 2 - (∑ q : Site (N n), lapSpec L q) / L ^ 2) atTop (𝓝 0) := by
    simp_rw [sub_self]; exact tendsto_const_nhds
  have h1 := tendsto_latZ (α := ℕ) (l := atTop) hL (Li := fun _ => L) tendsto_const_nhds (N := N) hN
    (s := fun n => lapSpec L) (fun n k => lapSpec_nonneg L k) (fun n k => lapSpec_neg L k) (K := Real.pi ^ 2)
    (Eventually.of_forall fun n k => lapSpec_le hL hL (by linarith) k) (tendsto_lapSpec hL tendsto_const_nhds hN)
    (μ := fun n => lapLaw (N n) L) (fun n => isGaussianCov_lapLaw hL) hv (ζ := fun x => ζ + δ * (mode L k x : ℂ)) hint
    (ζi := fun n x => ζ + δ * (mode L k (pos L x) : ℂ)) (B := ‖ζ‖ + ‖δ‖ * (2 / L)) (Eventually.of_forall fun n x => norm_const_add_mode_le hL k ζ δ _)
    (fun q => tendsto_const_nhds.congr' (by
      filter_upwards [hN.eventually (eventually_gt_atTop (3 * max (sup k) (sup q)))] with n hn
      exact (coef_const_add_mode hL k q ζ δ hn).symm)) g
  have h2 : (fun x => ζ + δ * (mode L k x : ℂ) - 3 * ((0 : ℝ) : ℂ)) = fun x => ζ + δ * (mode L k x : ℂ) := by ext x; simp
  rwa [h2] at h1

/-- The translation by half a wavelength on the lattice. -/
lemma latZ_mode_even (hL : 0 < L) {N : ℕ} [NeZero N] {k : ℤ × ℤ} {b : Site N} (hb : ec (red N k) b = -1) (g v : ℝ) (ζ ε : ℂ) :
    latZ g L (lapLaw N L) v (fun x => ζ + -ε * (mode L k (pos L x) : ℂ)) = latZ g L (lapLaw N L) v fun x => ζ + ε * (mode L k (pos L x) : ℂ) := by
  have h1 : (fun x : Site N => ζ + -ε * (mode L k (pos L x) : ℂ)) = fun x => ζ + ε * (mode L k (pos L (x + b)) : ℂ) := by
    ext x
    rw [mode_half hL hb]; push_cast; ring
  exact (congrArg (latZ g L (lapLaw N L) v) h1).trans (latZ_translate (isGaussianCov_lapLaw hL) g v (fun x => ζ + ε * (mode L k (pos L x) : ℂ)) b)

/-- **The partition function is even in the strength of every mode with nonzero momentum**, by translation invariance of the lattice theories and the limit. -/
theorem ZT_mode_even (hL : 0 < L) {k : ℤ × ℤ} (hk : k ≠ 0) (g : ℝ) (ζ ε : ℂ) :
    ZT g L (fun x => ζ + ε * (mode L k x : ℂ)) = ZT g L fun x => ζ + -ε * (mode L k x : ℂ) := by
  obtain ⟨m, hm, hb⟩ := exists_half hk
  have hNe : ∀ n : ℕ, NeZero (m * (n + 1)) := fun n => ⟨by positivity⟩
  have hN : Tendsto (fun n : ℕ => m * (n + 1)) atTop atTop := (tendsto_add_atTop_nat 1).const_mul_atTop' hm
  refine tendsto_nhds_unique (tendsto_latZ_const_add_mode hL k g ζ ε hN) ((tendsto_latZ_const_add_mode hL k g ζ (-ε) hN).congr fun n => ?_)
  obtain ⟨b, hb'⟩ := hb n
  exact latZ_mode_even hL hb' g _ ζ ε

theorem Z_mode_even (hL : 0 < L) {k : ℤ × ℤ} (hk : k ≠ 0) (g : ℝ) (ζ ε : ℂ) : Z g L (fun x => ζ + ε * (mode L k x : ℂ)) = Z g L fun x => ζ + -ε * (mode L k x : ℂ) := by
  have h1 : ∀ δ : ℂ, Z g L (fun x => ζ + δ * (mode L k x : ℂ)) = ZT g L fun x => (ζ + ((3 * shift L : ℝ) : ℂ)) + δ * (mode L k x : ℂ) := fun δ => by
    rw [Z_eq_ZT g hL (ζ := fun x => ζ + δ * (mode L k x : ℂ)) (B := ‖ζ‖ + ‖δ‖ * (2 / L))]
    · congr 1; ext x; ring
    · exact measurable_const.add ((isBdd_mode hL k).measurable_ofReal.const_mul δ)
    · exact norm_const_add_mode_le hL k ζ δ
  rw [h1, h1, ZT_mode_even hL hk]

end Even

/-! #### The first derivative with respect to a source -/

section FirstDerivative

variable {L : ℝ}

/-- The constant function `1` as a source. -/
def one2 (_ : ℝ × ℝ) : ℝ := 1

lemma isBdd_one2 : IsBdd one2 := ⟨measurable_const, 1, fun _ => by simp [one2]⟩

/-- The weight `exp {-i g ∫ (:φ³: + ζ φ)}` for a constant `ζ`. -/
noncomputable def weight (g L : ℝ) (ζ : ℂ) (ξ : Noise) : ℂ := cubicWeight g L ξ * Complex.exp (srcB g L (fun _ : Unit => one2) ξ fun _ => ζ)

/-- `∂/∂ε Z[ζ + ε h]` at `ε = 0`. -/
noncomputable def DZ (g L : ℝ) (ζ : ℂ) (h : ℝ × ℝ → ℝ) : ℂ := ∫ ξ, weight g L ζ ξ * (-(Complex.I * g * (phi L h ξ : ℂ))) ∂noise

theorem hasDerivAt_DZ (g : ℝ) (hL : 0 < L) (ζ : ℂ) {h : ℝ × ℝ → ℝ} (hh : IsBdd h) : HasDerivAt (fun ε : ℂ => Z g L fun x => ζ + ε * (h x : ℂ)) (DZ g L ζ h) 0 := by
  have h1 := hasDerivAt_Z g hL (κ := Unit) (f := fun _ => one2) (fun _ => isBdd_one2) (fun _ => ζ) hh
  have h2 : (fun ε : ℂ => Z g L fun x => ζ + ε * (h x : ℂ)) = fun ε : ℂ => Z g L fun x => ∑ _k : Unit, ζ * (one2 x : ℂ) + ε * (h x : ℂ) := by
    ext ε; congr 1; ext x; simp [one2]
  rw [h2]; exact h1

lemma aestronglyMeasurable_weight (g : ℝ) (hL : 0 < L) (ζ : ℂ) : AEStronglyMeasurable (weight g L ζ) noise :=
  (aestronglyMeasurable_cubicWeight g hL).mul (Complex.continuous_exp.comp_aestronglyMeasurable
    ((ContinuousLinearMap.apply ℂ ℂ (fun _ : Unit => ζ)).continuous.comp_aestronglyMeasurable (aestronglyMeasurable_srcB g hL fun _ => isBdd_one2)))

lemma memLp_weight (g : ℝ) (hL : 0 < L) (ζ : ℂ) : MemLp (weight g L ζ) 2 noise := by
  refine (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_weight g hL ζ)).2 ?_
  refine (integrable_exp_phi hL isBdd_one2 (2 * (g * ζ.im))).congr (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [weight, norm_mul, norm_cubicWeight, one_mul, srcB_apply, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]; ring

/-- Expectations with the weight are continuous in `L²`. -/
lemma tendsto_integral_weight (g : ℝ) (hL : 0 < L) (ζ : ℂ) {X : Noise → ℂ} {Xi : ℕ → Noise → ℂ} (hX : MemLp X 2 noise) (hXi : ∀ M, MemLp (Xi M) 2 noise)
    (h : Tendsto (fun M => eLpNorm (Xi M - X) 2 noise) atTop (𝓝 0)) :
    Tendsto (fun M => ∫ ξ, weight g L ζ ξ * Xi M ξ ∂noise) atTop (𝓝 (∫ ξ, weight g L ζ ξ * X ξ ∂noise)) := by
  have hw := memLp_weight g hL ζ
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun M => hw.integrable_mul (hXi M)) ?_
  have h1 : ∀ M, eLpNorm ((fun ξ => weight g L ζ ξ * Xi M ξ) - fun ξ => weight g L ζ ξ * X ξ) 1 noise ≤ eLpNorm (weight g L ζ) 2 noise * eLpNorm (Xi M - X) 2 noise := fun M => by
    have h2 : ((fun ξ => weight g L ζ ξ * Xi M ξ) - fun ξ => weight g L ζ ξ * X ξ) = weight g L ζ • (Xi M - X) := by
      ext ξ; simp only [Pi.sub_apply, Pi.smul_apply', smul_eq_mul]; ring
    rw [h2]
    exact eLpNorm_smul_le_mul_eLpNorm hw.aestronglyMeasurable ((hXi M).sub hX).aestronglyMeasurable
  have h3 : Tendsto (fun M => eLpNorm (weight g L ζ) 2 noise * eLpNorm (Xi M - X) 2 noise) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hw.ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le) h1

/-- The expectation of a mode with nonzero momentum vanishes. -/
lemma integral_weight_mode (g : ℝ) (hL : 0 < L) (ζ : ℂ) {k : ℤ × ℤ} (hk : k ≠ 0) : ∫ ξ, weight g L ζ ξ * (-(Complex.I * g * ((ξ k : ℝ) : ℂ))) ∂noise = 0 := by
  have h1 := hasDerivAt_DZ g hL ζ (isBdd_mode hL k)
  -- the derivative of an even function vanishes
  have h2 : HasDerivAt (fun ε : ℂ => Z g L fun x => ζ + ε * (mode L k x : ℂ)) (-DZ g L ζ (mode L k)) 0 := by
    have h3 : HasDerivAt (fun ε : ℂ => Z g L fun x => ζ + ε * (mode L k x : ℂ)) (DZ g L ζ (mode L k)) (-0) := by rwa [neg_zero]
    have h4 := h3.scomp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    have h5 : ((fun ε : ℂ => Z g L fun x => ζ + ε * (mode L k x : ℂ)) ∘ fun ε => -ε) = fun ε : ℂ => Z g L fun x => ζ + ε * (mode L k x : ℂ) := by
      ext ε; exact (Z_mode_even hL hk g ζ ε).symm
    rw [h5] at h4
    simpa using h4
  have h3 : DZ g L ζ (mode L k) = 0 := by
    have h4 := h1.unique h2
    have h5 : (2 : ℂ) * DZ g L ζ (mode L k) = 0 := by linear_combination h4
    simpa using h5
  have hc : (cc L k : ℂ) ≠ 0 := by
    have : 0 < cc L k := Real.sqrt_pos.2 (spec_pos L k)
    exact_mod_cast this.ne'
  have h4 : DZ g L ζ (mode L k) = cc L k * ∫ ξ, weight g L ζ ξ * (-(Complex.I * g * ((ξ k : ℝ) : ℂ))) ∂noise := by
    rw [DZ, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [phi_mode hL k] with ξ hξ
    rw [hξ]; push_cast; ring
  rw [h3] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_left hc

/-- **Translation invariance, Eq. (4.19)**: the first derivative of the partition function with respect to a source is the derivative with respect to the constant times the mean of the source. -/
theorem DZ_eq (g : ℝ) (hL : 0 < L) (ζ : ℂ) {h : ℝ × ℝ → ℝ} (hh : IsBdd h) : DZ g L ζ h = ((∫ x in box L, h x : ℝ) : ℂ) / L ^ 2 * DZ g L ζ one2 := by
  -- both sides are multiples of the expectation of the mode with momentum zero
  have key : ∀ {f : ℝ × ℝ → ℝ}, IsBdd f → DZ g L ζ f = (cc L 0 : ℂ) * (((∫ x in box L, f x : ℝ) : ℂ) / L) * ∫ ξ, weight g L ζ ξ * (-(Complex.I * g * ((ξ 0 : ℝ) : ℂ))) ∂noise := by
    intro f hf
    have h1 := tendsto_integral_weight g hL ζ (X := fun ξ => -(Complex.I * g) * (phi L f ξ : ℂ)) (Xi := fun M ξ => -(Complex.I * g) * smearedM L (fun x => (f x : ℂ)) M ξ)
      (((memLp_phi hL hf).ofReal (K := ℂ)).const_mul _) (fun M => (memLp_smearedM (hf.integrableOn L) M).const_mul _) (by
        have h2 : ∀ M, eLpNorm ((fun ξ => -(Complex.I * g) * smearedM L (fun x => (f x : ℂ)) M ξ) - fun ξ => -(Complex.I * g) * (phi L f ξ : ℂ)) 2 noise =
            ‖(-(Complex.I * g) : ℂ)‖ₑ * eLpNorm (smearedM L (fun x => (f x : ℂ)) M - fun ξ => (phi L f ξ : ℂ)) 2 noise := fun M => by
          rw [← eLpNorm_const_smul]; congr 1; ext ξ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        have h3 : ‖(-(Complex.I * g) : ℂ)‖ₑ ≠ ⊤ := eNorm_ne_top
        simp_rw [h2]
        simpa using ENNReal.Tendsto.const_mul (tendsto_smearedM_phi hL hf) (Or.inr h3))
    have h2 : ∀ M, ∫ ξ, weight g L ζ ξ * (-(Complex.I * g) * smearedM L (fun x => (f x : ℂ)) M ξ) ∂noise =
        (cc L 0 : ℂ) * (((∫ x in box L, f x : ℝ) : ℂ) / L) * ∫ ξ, weight g L ζ ξ * (-(Complex.I * g * ((ξ 0 : ℝ) : ℂ))) ∂noise := fun M => by
      have h3 : ∀ ξ, weight g L ζ ξ * (-(Complex.I * g) * smearedM L (fun x => (f x : ℂ)) M ξ) =
          ∑ k ∈ cube M, (cc L k : ℂ) * fc L (fun x => (f x : ℂ)) k * (weight g L ζ ξ * (-(Complex.I * g * ((ξ k : ℝ) : ℂ)))) := fun ξ => by
        rw [smearedM_eq (hf.integrableOn L), clin, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [xi]; ring
      have hi : ∀ k : ℤ × ℤ, Integrable (fun ξ : Noise => weight g L ζ ξ * (-(Complex.I * g * ((ξ k : ℝ) : ℂ)))) noise := fun k => by
        have h4 : MemLp (fun ξ : Noise => -(Complex.I * g * ((ξ k : ℝ) : ℂ))) 2 noise := by
          have h5 : (fun ξ : Noise => -(Complex.I * g * ((ξ k : ℝ) : ℂ))) = clin xi {k} fun _ => -(Complex.I * g) := by ext ξ; simp [clin, xi]
          rw [h5]; exact stdNormal_xi.memLp_clin _ _
        exact (memLp_weight g hL ζ).integrable_mul h4
      simp_rw [h3]
      rw [integral_finsetSum _ fun k _ => (hi k).const_mul _]
      simp_rw [integral_const_mul]
      rw [Finset.sum_eq_single (0 : ℤ × ℤ)]
      · congr 2
        have e1 : ∫ x in box L, ((f x : ℝ) : ℂ) = ((∫ x in box L, f x : ℝ) : ℂ) := integral_ofReal
        rw [fc, ← e1, ← integral_div]
        exact integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; rw [mode_zero]; push_cast; ring)
      · intro k _ hk; rw [integral_weight_mode g hL ζ hk, mul_zero]
      · intro h0; exact absurd (zero_mem_cube M) h0
    simp_rw [h2] at h1
    have h3 := tendsto_nhds_unique tendsto_const_nhds h1
    rw [DZ, h3]
    exact integral_congr_ae (Eventually.of_forall fun ξ => by ring)
  have hone : ∫ x in box L, one2 x = L ^ 2 := by
    simp only [one2, integral_const, smul_eq_mul, mul_one]
    rw [measureReal_restrict_apply_univ]
    simp [box, Measure.volume_eq_prod, measureReal_def, Measure.prod_prod, hL.le]
    ring
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [key hh, key isBdd_one2, hone]
  generalize ∫ ξ, weight g L ζ ξ * (-(Complex.I * g * ((ξ 0 : ℝ) : ℂ))) ∂noise = J
  push_cast; field_simp

end FirstDerivative

end TorusField

/-! ### The half-plane property of the functional integral: from Theorem 1 on the lattice by the limit -/

set_option linter.style.longLine false

namespace TorusField

/-! #### The lattice -/

section LatticeMono

variable {N : ℕ} [NeZero N] {L g : ℝ}

/-- The fields of Theorem 1 that belong to a function `ζ` on the lattice. -/
noncomputable def hfld (g L v : ℝ) (ζ : Site N → ℂ) (x : Site N) : ℂ := -(Complex.I * ((g * (L / N) ^ 2 : ℝ) : ℂ) * (((-(3 * v) : ℝ) : ℂ) + ζ x))

/-- The integrand of the lattice theory in the form of Theorem 1. -/
lemma integrand_eq (g L v : ℝ) (ζ : Site N → ℂ) (χ : Site N → ℝ) :
    ((Real.exp (-lapQ ((L / N) ^ 2) χ) : ℝ) : ℂ) * Complex.exp (-(Complex.I * g * ((L / N) ^ 2 * ∑ x, ((χ x : ℂ) ^ 3 - 3 * v * χ x + ζ x * χ x)))) =
      LeeYangCubic.cubic (FalseVacuum.torusM N ((L / N) ^ 2)) (fun _ => g * (L / N) ^ 2) (hfld g L v ζ) (LeeYangCubic.shift 0 χ) := by
  have h0 : LeeYangCubic.shift 0 χ = fun x => (χ x : ℂ) := by ext x; simp [LeeYangCubic.shift]
  have h1 : FalseVacuum.latticeQ N ((L / N) ^ 2) (fun x => (χ x : ℂ)) = ((lapQ ((L / N) ^ 2) χ : ℝ) : ℂ) := FalseVacuum.latticeQ_ofReal N ((L / N) ^ 2) χ
  have h2 : ∑ x, hfld g L v ζ x * (χ x : ℂ) + -(Complex.I * ∑ x : Site N, ((g * (L / N) ^ 2 : ℝ) : ℂ) * (χ x : ℂ) ^ 3) =
      -(Complex.I * g * ((L / N) ^ 2 * ∑ x, ((χ x : ℂ) ^ 3 - 3 * v * χ x + ζ x * χ x))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hfld]; push_cast; ring
  rw [h0, LeeYangCubic.cubic, LeeYangCubic.gauss, FalseVacuum.quad_torusM, h1, ← Complex.exp_add, add_assoc, h2, Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_neg]

/-- The expectation in the free lattice field is a normalized partition function of Theorem 1, for every function `ζ` on the lattice. -/
lemma latZ_lap_eq (hL : 0 < L) (g v : ℝ) (ζ : Site N → ℂ) :
    latZ g L (lapLaw N L) v ζ = LeeYangCubic.Zc (FalseVacuum.torusM N ((L / N) ^ 2)) (fun _ => g * (L / N) ^ 2) 0 (hfld g L v ζ) / lapN N L := by
  have h1 := integral_lapLaw (N := N) hL fun φ => Complex.exp (-(Complex.I * g * ((L / N) ^ 2 * ∑ x, ((φ x : ℂ) ^ 3 - 3 * v * φ x + ζ x * φ x))))
  have h2 : (∫ χ : Site N → ℝ, ((Real.exp (-lapQ ((L / N) ^ 2) χ) : ℝ) : ℂ) * Complex.exp (-(Complex.I * g * ((L / N) ^ 2 * ∑ x, ((χ x : ℂ) ^ 3 - 3 * v * χ x + ζ x * χ x))))) =
      LeeYangCubic.Zc (FalseVacuum.torusM N ((L / N) ^ 2)) (fun _ => g * (L / N) ^ 2) 0 (hfld g L v ζ) := integral_congr_ae (Eventually.of_forall fun χ => integrand_eq g L v ζ χ)
  exact h1.trans (congrArg (fun z : ℂ => z / (lapN N L : ℂ)) h2)

/-- **Theorem 1 on the lattice as monotonicity**: `|Z[ζ + i f]| ≥ |Z[ζ]|` if `Im ζ > 0` and `f ≥ 0` at every point. -/
theorem latZ_mono (hg : 0 < g) (hL : 0 < L) (v : ℝ) {ζ : Site N → ℂ} (hζ : ∀ x, 0 < (ζ x).im) {f : Site N → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ‖latZ g L (lapLaw N L) v ζ‖ ≤ ‖latZ g L (lapLaw N L) v fun x => ζ x + Complex.I * (f x : ℂ)‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha : 0 < g * (L / N) ^ 2 := by positivity
  have hs : LeeYangCubic.Stable (FalseVacuum.torusM N ((L / N) ^ 2)) (fun _ => g * (L / N) ^ 2) 0 ((L / N) ^ 2 / 2) := fun χ => by
    rw [mul_zero, zero_mul, add_zero]; exact FalseVacuum.quadR_torusM_ge N ((L / N) ^ 2) χ
  have h1 := LeeYangCubic.normSq_mono (FalseVacuum.torusM_symm N ((L / N) ^ 2)) (FalseVacuum.torusM_nonpos N ((L / N) ^ 2)) (g := fun _ => g * (L / N) ^ 2) (fun _ => ha) le_rfl
    (ε := (L / N) ^ 2 / 2) (by positivity) hs (h := hfld g L v ζ) (fun x => by
      have h2 : (hfld g L v ζ x).re = g * (L / N) ^ 2 * (ζ x).im := by
        rw [hfld, mul_comm Complex.I, mul_assoc, Complex.neg_re, Complex.re_ofReal_mul]; simp
      rw [h2]; exact mul_pos ha (hζ x)) (v := fun x => g * (L / N) ^ 2 * f x) (fun x => mul_nonneg ha.le (hf x)) zero_le_one
  have h3 : (fun x => hfld g L v ζ x + ((1 : ℝ) : ℂ) * ((g * (L / N) ^ 2 * f x : ℝ) : ℂ)) = hfld g L v fun x => ζ x + Complex.I * (f x : ℂ) := by
    ext x
    simp only [hfld]
    push_cast
    linear_combination (g * (L / N) ^ 2 * f x : ℂ) * Complex.I_sq
  rw [h3] at h1
  rw [latZ_lap_eq hL, latZ_lap_eq hL, norm_div, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
  exact le_of_sq_le_sq h1 (norm_nonneg _)

end LatticeMono

/-! #### Cell means -/

section Cells

variable {N : ℕ} [NeZero N] {L : ℝ}

omit [NeZero N] in
lemma cellMean_ofReal (L : ℝ) (f : ℝ × ℝ → ℝ) (x : Site N) :
    cellMean L (fun y => (f y : ℂ)) x = (((N : ℝ) / L) ^ 2 * ∫ y in box L ∩ {y | nearest L N y = x}, f y : ℝ) := by
  have h1 : ∫ y in box L ∩ {y | nearest L N y = x}, ((f y : ℝ) : ℂ) = ((∫ y in box L ∩ {y | nearest L N y = x}, f y : ℝ) : ℂ) := integral_ofReal
  rw [cellMean, h1]; push_cast; rfl

/-- The cells have the area `(L/N)²`. -/
lemma cellMean_one (hL : 0 < L) (x : Site N) : ((N : ℝ) / L) ^ 2 * ∫ _ in box L ∩ {y | nearest L N y = x}, (1 : ℝ) = 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set m : Site N → ℝ := fun x => ((N : ℝ) / L) ^ 2 * ∫ _ in box L ∩ {y | nearest L N y = x}, (1 : ℝ) with hm
  have h1 : ∀ x, cellMean L (fun _ => (1 : ℂ)) x = (m x : ℂ) := fun x => by
    have h2 := cellMean_ofReal L (fun _ => (1 : ℝ)) x
    simp only [Complex.ofReal_one] at h2
    exact h2
  have h2 : ∀ x, m x ≤ 1 := fun x => by
    have h3 := norm_cellMean_le hL (ζ := fun _ => (1 : ℂ)) (B := 1) (fun _ => by simp) x
    rw [h1, Complex.norm_real] at h3
    exact (le_abs_self _).trans h3
  have h3 : ∑ x, m x = (N : ℝ) ^ 2 := by
    have h4 := sum_cellMean hL (ζ := fun _ => (1 : ℂ)) (integrableOn_const (volume_box_lt_top L).ne) (N := N) fun _ => 1
    simp only [mul_one, h1] at h4
    have h5 : ∫ _ in box L, (1 : ℂ) = ((L ^ 2 : ℝ) : ℂ) := by
      rw [setIntegral_const]
      simp [box, Measure.volume_eq_prod, measureReal_def, Measure.prod_prod, hL.le]; ring
    rw [h5] at h4
    have h6 : (L / N) ^ 2 * ∑ x, m x = L ^ 2 := by exact_mod_cast h4
    field_simp at h6
    linarith
  have h4 : ∑ x, (1 - m x) = 0 := by
    rw [Finset.sum_sub_distrib, h3, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card]; push_cast; ring
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.2 (h2 x)).1 h4 x (Finset.mem_univ x)
  linarith

variable {ζ : ℝ × ℝ → ℂ}

/-- The cell means of a function with `Im ζ ≥ c` have the same property. -/
lemma le_im_cellMean (hL : 0 < L) (hζ : IntegrableOn ζ (box L)) {c : ℝ} (hc : ∀ y, c ≤ (ζ y).im) (x : Site N) : c ≤ (cellMean L ζ x).im := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set A := box L ∩ {y | nearest L N y = x} with hA
  have hi : IntegrableOn ζ A := hζ.mono_set inter_subset_left
  have hfin : volume A < ⊤ := (measure_mono inter_subset_left).trans_lt (volume_box_lt_top L)
  have h1 : (∫ y in A, ζ y).im = ∫ y in A, (ζ y).im := (Complex.imCLM.integral_comp_comm hi).symm
  have h2 : (cellMean L ζ x).im = ((N : ℝ) / L) ^ 2 * ∫ y in A, (ζ y).im := by
    have h3 : (((N : ℂ) / L) ^ 2 : ℂ) = ((((N : ℝ) / L) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [cellMean, h3, Complex.im_ofReal_mul, h1]
  have h3 : ∫ _ in A, c ≤ ∫ y in A, (ζ y).im := integral_mono (integrableOn_const hfin.ne) (Complex.imCLM.integrable_comp hi) fun y => hc y
  have h4 : ∫ _ in A, c = c * ∫ _ in A, (1 : ℝ) := by rw [← integral_const_mul]; simp only [mul_one]
  rw [h2]
  calc c = c * (((N : ℝ) / L) ^ 2 * ∫ _ in A, (1 : ℝ)) := by rw [cellMean_one hL x, mul_one]
    _ = ((N : ℝ) / L) ^ 2 * (c * ∫ _ in A, (1 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h4 ▸ h3) (by positivity)

omit [NeZero N] in
lemma cellMean_add_I_mul (hζ : IntegrableOn ζ (box L)) {f : ℝ × ℝ → ℝ} (hf : IntegrableOn (fun y => (f y : ℂ)) (box L)) (x : Site N) :
    cellMean L (fun y => ζ y + Complex.I * (f y : ℂ)) x = cellMean L ζ x + Complex.I * ((((N : ℝ) / L) ^ 2 * ∫ y in box L ∩ {y | nearest L N y = x}, f y : ℝ) : ℂ) := by
  have i1 : IntegrableOn ζ (box L ∩ {y | nearest L N y = x}) := hζ.mono_set inter_subset_left
  have i2 : IntegrableOn (fun y => Complex.I * (f y : ℂ)) (box L ∩ {y | nearest L N y = x}) := (hf.mono_set inter_subset_left).const_mul _
  rw [← cellMean_ofReal, cellMean, cellMean, cellMean, integral_add i1 i2, integral_const_mul]; ring

end Cells

/-! #### The torus -/

section Mono

variable {L g : ℝ} {ζ : ℝ × ℝ → ℂ} {B c : ℝ} {f : ℝ × ℝ → ℝ}

lemma measurable_add_mul (hm : Measurable ζ) (hf : IsBdd f) (z : ℂ) : Measurable fun x => ζ x + z * (f x : ℂ) := hm.add (hf.measurable_ofReal.const_mul z)

lemma bounded_add_mul (hB : ∀ y, ‖ζ y‖ ≤ B) (hf : IsBdd f) (z : ℂ) : ∃ B' : ℝ, ∀ y, ‖ζ y + z * (f y : ℂ)‖ ≤ B' := by
  obtain ⟨C, hC⟩ := hf.norm_ofReal_le
  refine ⟨B + ‖z‖ * C, fun y => (norm_add_le _ _).trans (add_le_add (hB y) ?_)⟩
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg z)

theorem ZT_mono (hg : 0 < g) (hL : 0 < L) (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (hc : 0 < c) (hζ : ∀ y, c ≤ (ζ y).im) (hf : IsBdd f) (hf0 : ∀ y, 0 ≤ f y) :
    ‖ZT g L ζ‖ ≤ ‖ZT g L fun x => ζ x + Complex.I * (f x : ℂ)‖ := by
  obtain ⟨B', hB'⟩ := bounded_add_mul hB hf Complex.I
  have hN : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have h1 := tendsto_latZ_lap (α := ℕ) (l := atTop) hL (Li := fun _ => L) tendsto_const_nhds (N := fun n => n + 1) hN (μ := fun n => lapLaw (n + 1) L)
    (fun n => isGaussianCov_lapLaw hL) hm hB g
  have h2 := tendsto_latZ_lap (α := ℕ) (l := atTop) hL (Li := fun _ => L) tendsto_const_nhds (N := fun n => n + 1) hN (μ := fun n => lapLaw (n + 1) L)
    (fun n => isGaussianCov_lapLaw hL) (measurable_add_mul hm hf Complex.I) hB' g
  refine le_of_tendsto_of_tendsto' h1.norm h2.norm fun n => ?_
  have hi := integrableOn_of_bounded hm hB L
  have h3 : (cellMean L (fun y => ζ y + Complex.I * (f y : ℂ)) : Site (n + 1) → ℂ) =
      fun x => cellMean L ζ x + Complex.I * ((((n + 1 : ℕ) : ℝ) / L) ^ 2 * ∫ y in box L ∩ {y | nearest L (n + 1) y = x}, f y : ℝ) :=
    funext fun x => cellMean_add_I_mul hi (hf.integrableOn L) x
  rw [h3]
  refine latZ_mono hg hL _ (fun x => hc.trans_le (le_im_cellMean hL hi hζ x)) fun x => mul_nonneg (by positivity) (integral_nonneg fun y => hf0 y)

/-- **The modulus of the partition function increases with the imaginary part of `ζ`**: `|Z_L[ζ + i f]| ≥ |Z_L[ζ]|` for bounded measurable `ζ`, `f` with `Im ζ ≥ c > 0`, `f ≥ 0`.
For every `g > 0` and every `L > 0`. -/
theorem Z_mono (hg : 0 < g) (hL : 0 < L) (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (hc : 0 < c) (hζ : ∀ y, c ≤ (ζ y).im) (hf : IsBdd f) (hf0 : ∀ y, 0 ≤ f y) :
    ‖Z g L ζ‖ ≤ ‖Z g L fun x => ζ x + Complex.I * (f x : ℂ)‖ := by
  obtain ⟨B', hB'⟩ := bounded_add_mul hB hf Complex.I
  rw [Z_eq_ZT g hL hm hB, Z_eq_ZT g hL (measurable_add_mul hm hf Complex.I) hB']
  have h1 := ZT_mono hg hL (ζ := fun x => ζ x + ((3 * shift L : ℝ) : ℂ)) (B := B + ‖((3 * shift L : ℝ) : ℂ)‖) (hm.add_const _)
    (fun y => (norm_add_le _ _).trans (by gcongr; exact hB y)) hc (fun y => by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hζ y) hf hf0
  refine h1.trans (le_of_eq ?_)
  congr 2; ext x; ring

/-- The partition function on a complex line. -/
lemma differentiable_Z_line (g : ℝ) (hL : 0 < L) (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (hf : IsBdd f) : Differentiable ℂ fun z : ℂ => Z g L fun x => ζ x + z * (f x : ℂ) := by
  have h1 : ∀ k : Fin 3, IsBdd ((![fun x => (ζ x).re, fun x => (ζ x).im, f] : Fin 3 → ℝ × ℝ → ℝ) k) := fun k => by
    fin_cases k
    · exact ⟨Complex.measurable_re.comp hm, B, fun y => (Complex.abs_re_le_norm _).trans (hB y)⟩
    · exact ⟨Complex.measurable_im.comp hm, B, fun y => (Complex.abs_im_le_norm _).trans (hB y)⟩
    · exact hf
  have h2 := analyticOnNhd_Z g hL h1
  have h3 : Differentiable ℂ fun z : ℂ => (![1, Complex.I, z] : Fin 3 → ℂ) := by
    refine differentiable_pi.2 fun k => ?_
    fin_cases k
    · exact differentiable_const _
    · exact differentiable_const _
    · exact differentiable_id
  have h4 : (fun z : ℂ => Z g L fun x => ζ x + z * (f x : ℂ)) =
      (fun w : Fin 3 → ℂ => Z g L fun x => ∑ k, w k * (((![fun x => (ζ x).re, fun x => (ζ x).im, f] : Fin 3 → ℝ × ℝ → ℝ) k x : ℝ) : ℂ)) ∘ fun z : ℂ => (![1, Complex.I, z] : Fin 3 → ℂ) := by
    ext z
    simp only [Function.comp_apply]
    congr 1; ext x
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    conv_lhs => rw [← Complex.re_add_im (ζ x)]
    ring
  rw [h4]
  exact fun z => ((h2 _ (mem_univ _)).differentiableAt).comp z (h3 z)

/-- If `Z` vanishes at a function with `Im ζ ≥ c > 0`, it vanishes on whole complex lines. -/
lemma Z_zero_line (hg : 0 < g) (hL : 0 < L) (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (hc : 0 < c) (hζ : ∀ y, c ≤ (ζ y).im) (h0 : Z g L ζ = 0) (hf : IsBdd f) (hf0 : ∀ y, 0 ≤ f y)
    (z : ℂ) : Z g L (fun x => ζ x + z * (f x : ℂ)) = 0 := by
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ => Z g L fun x => ζ x + z * (f x : ℂ)) univ := fun z _ => (differentiable_Z_line g hL hm hB hf).analyticAt z
  refine h1.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0) ?_ (mem_univ z)
  have h2 : Tendsto (fun s : ℝ => -(Complex.I * (s : ℂ))) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun s : ℝ => -(Complex.I * (s : ℂ)) := by fun_prop
      have h4 := h3.tendsto 0
      simp only [Complex.ofReal_zero, mul_zero, neg_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs h4
      have hs0 : (0 : ℝ) < s := hs
      have h5 : -(Complex.I * (s : ℂ)) = 0 := h4
      simp only [neg_eq_zero, mul_eq_zero, Complex.I_ne_zero, false_or, Complex.ofReal_eq_zero] at h5
      linarith
  refine h2.frequently (Eventually.frequently ?_)
  obtain ⟨C, hC⟩ := hf.bound
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < c / (2 * (C + 1)) by positivity)] with s hs
  have hs1 : s * (C + 1) < c / 2 := by
    have h3 := hs.2
    rw [lt_div_iff₀ (by positivity)] at h3
    linarith
  obtain ⟨B', hB'⟩ := bounded_add_mul hB hf (-(Complex.I * (s : ℂ)))
  have h3 := Z_mono hg hL (ζ := fun x => ζ x + -(Complex.I * (s : ℂ)) * (f x : ℂ)) (c := c / 2) (measurable_add_mul hm hf _) hB' (half_pos hc) (fun y => ?_)
    (f := fun x => s * f x) ⟨hf.measurable.const_mul s, s * C, fun y => by rw [abs_mul, abs_of_pos hs.1]; exact mul_le_mul_of_nonneg_left (hC y) hs.1.le⟩ fun y => mul_nonneg hs.1.le (hf0 y)
  · have h4 : (fun x => ζ x + -(Complex.I * (s : ℂ)) * (f x : ℂ) + Complex.I * ((s * f x : ℝ) : ℂ)) = ζ := by ext x; push_cast; ring
    rw [h4, h0, norm_zero] at h3
    exact norm_le_zero_iff.1 h3
  · have h5 : (-(Complex.I * (s : ℂ)) * (f y : ℂ)).im = -(s * f y) := by simp
    rw [Complex.add_im, h5]
    have h6 : s * f y ≤ s * (C + 1) := mul_le_mul_of_nonneg_left (((le_abs_self _).trans (hC y)).trans (by linarith)) hs.1.le
    have h7 := hζ y
    linarith

/-- **Propagation of zeros.** If `Z_L` vanishes at one bounded measurable function with `Im ζ ≥ c > 0`, it vanishes at every bounded measurable function. -/
theorem Z_eq_zero_of_zero (hg : 0 < g) (hL : 0 < L) (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (hc : 0 < c) (hζ : ∀ y, c ≤ (ζ y).im) (h0 : Z g L ζ = 0) {ζ₁ : ℝ × ℝ → ℂ} {B₁ : ℝ}
    (hm₁ : Measurable ζ₁) (hB₁ : ∀ y, ‖ζ₁ y‖ ≤ B₁) : Z g L ζ₁ = 0 := by
  -- positive and negative parts of real and imaginary part of `ζ₁ - ζ`
  have hpos : ∀ {u : ℝ × ℝ → ℝ}, Measurable u → (∀ y, |u y| ≤ B₁ + B) → IsBdd fun y => max (u y) 0 := fun {u} hu hub => by
    refine ⟨hu.max measurable_const, B₁ + B, fun y => ?_⟩
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hub y)) ((abs_nonneg _).trans (hub y))
  have hd : ∀ y, ‖ζ₁ y - ζ y‖ ≤ B₁ + B := fun y => (norm_sub_le _ _).trans (add_le_add (hB₁ y) (hB y))
  have mr : Measurable fun y => (ζ₁ y - ζ y).re := Complex.measurable_re.comp (hm₁.sub hm)
  have mi : Measurable fun y => (ζ₁ y - ζ y).im := Complex.measurable_im.comp (hm₁.sub hm)
  have br : ∀ y, |(ζ₁ y - ζ y).re| ≤ B₁ + B := fun y => (Complex.abs_re_le_norm _).trans (hd y)
  have bi : ∀ y, |(ζ₁ y - ζ y).im| ≤ B₁ + B := fun y => (Complex.abs_im_le_norm _).trans (hd y)
  have b1 := hpos mr br
  have mr' : Measurable fun y => -(ζ₁ y - ζ y).re := mr.neg
  have mi' : Measurable fun y => -(ζ₁ y - ζ y).im := mi.neg
  have b2 := hpos mr' fun y => by rw [abs_neg]; exact br y
  have b3 := hpos mi bi
  have b4 := hpos mi' fun y => by rw [abs_neg]; exact bi y
  have nn : ∀ {u : ℝ × ℝ → ℝ} (y), 0 ≤ max (u y) 0 := fun _ => le_max_right _ _
  -- four steps
  have z1 := Z_zero_line hg hL hm hB hc hζ h0 b1 (fun y => le_max_right _ _) 1
  have m1 := measurable_add_mul hm b1 1
  obtain ⟨B1, hB1⟩ := bounded_add_mul hB b1 1
  have c1 : ∀ y, c ≤ (ζ y + 1 * ((max (ζ₁ y - ζ y).re 0 : ℝ) : ℂ)).im := fun y => by simpa using hζ y
  have z2 := Z_zero_line hg hL m1 hB1 hc c1 z1 b2 (fun y => le_max_right _ _) (-1)
  have m2 := measurable_add_mul m1 b2 (-1)
  obtain ⟨B2, hB2⟩ := bounded_add_mul hB1 b2 (-1)
  have c2 : ∀ y, c ≤ (ζ y + 1 * ((max (ζ₁ y - ζ y).re 0 : ℝ) : ℂ) + -1 * ((max (-(ζ₁ y - ζ y).re) 0 : ℝ) : ℂ)).im := fun y => by simpa using hζ y
  have z3 := Z_zero_line hg hL m2 hB2 hc c2 z2 b3 (fun y => le_max_right _ _) Complex.I
  have m3 := measurable_add_mul m2 b3 Complex.I
  obtain ⟨B3, hB3⟩ := bounded_add_mul hB2 b3 Complex.I
  have c3 : ∀ y, c ≤ (ζ y + 1 * ((max (ζ₁ y - ζ y).re 0 : ℝ) : ℂ) + -1 * ((max (-(ζ₁ y - ζ y).re) 0 : ℝ) : ℂ) + Complex.I * ((max (ζ₁ y - ζ y).im 0 : ℝ) : ℂ)).im := fun y => by
    have h2 := c2 y
    have h3 : 0 ≤ max (ζ₁ y - ζ y).im 0 := le_max_right _ _
    rw [Complex.add_im, mul_comm Complex.I, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    linarith
  have z4 := Z_zero_line hg hL m3 hB3 hc c3 z3 b4 (fun y => le_max_right _ _) (-Complex.I)
  rw [← z4]
  congr 1
  ext y
  have e1 : ∀ t : ℝ, ((max t 0 : ℝ) : ℂ) - ((max (-t) 0 : ℝ) : ℂ) = (t : ℂ) := fun t => by
    rw [← Complex.ofReal_sub]; congr 1
    rcases le_total t 0 with h4 | h4
    · rw [max_eq_right h4, max_eq_left (neg_nonneg.2 h4)]; ring
    · rw [max_eq_left h4, max_eq_right (neg_nonpos.2 h4)]; ring
  have e2 := e1 (ζ₁ y - ζ y).re
  have e3 := e1 (ζ₁ y - ζ y).im
  have e4 := Complex.re_add_im (ζ₁ y - ζ y)
  linear_combination -e2 - Complex.I * e3 - e4

/-- The sign of a logarithmic derivative from monotonicity in one direction. -/
lemma im_div_nonpos_of_mono {G : ℂ → ℂ} {D : ℂ} (hG : HasDerivAt G D 0) (h0 : G 0 ≠ 0) (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖G 0‖ ≤ ‖G (Complex.I * t)‖) : (D / G 0).im ≤ 0 := by
  -- `t ↦ |G(i t)|²`
  have h1 : HasDerivAt (fun t : ℝ => G (Complex.I * (t : ℂ))) (D * Complex.I) 0 := by
    have h2 : HasDerivAt (fun t : ℂ => Complex.I * t) Complex.I 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
    have h3 : HasDerivAt G D (Complex.I * ((0 : ℝ) : ℂ)) := by simpa using hG
    have h4 := HasDerivAt.comp (((0 : ℝ) : ℂ)) h3 (by simpa using h2)
    exact h4.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => Complex.normSq (G (Complex.I * (t : ℂ)))) (2 * (D * Complex.I * conj (G 0)).re) 0 := by
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    refine (((h3.mul h3).add (h4.mul h4)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · rw [Complex.normSq_apply]; rfl
    · simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, Function.comp_apply, Complex.ofReal_zero, mul_zero]
      ring
  have h3 : 0 ≤ 2 * (D * Complex.I * conj (G 0)).re := by
    have h4 := (hasDerivWithinAt_iff_tendsto_slope' (fun h : (0 : ℝ) ∈ Ioi 0 => lt_irrefl _ h)).1 (h2.hasDerivWithinAt (s := Ioi 0))
    refine ge_of_tendsto h4 ?_
    filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    rw [slope_def_field]
    refine div_nonneg ?_ (by linarith)
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.ofReal_zero, mul_zero, sub_nonneg]
    gcongr
  have h4 : D / G 0 = ((Complex.normSq (G 0))⁻¹ : ℝ) * (D * conj (G 0)) := by rw [div_eq_mul_inv, Complex.inv_def]; ring
  have h5 : (D * Complex.I * conj (G 0)).re = -(D * conj (G 0)).im := by
    have : D * Complex.I * conj (G 0) = Complex.I * (D * conj (G 0)) := by ring
    rw [this, Complex.I_mul_re]
  rw [h4, Complex.im_ofReal_mul]
  have h6 : 0 ≤ (Complex.normSq (G 0))⁻¹ := inv_nonneg.2 (Complex.normSq_nonneg _)
  nlinarith

end Mono

end TorusField

/-! ### No zeros in the half-plane, for every coupling and every torus -/

set_option linter.style.longLine false

namespace TorusField

section Fourier

/-- The variables with the momenta `|k₁|, |k₂| ≤ M`. -/
def restr (M : ℕ) (ξ : Noise) (k : cube M) : ℝ := ξ k

lemma measurable_restr (M : ℕ) : Measurable (restr M) := Measurable.of_eval fun k => measurable_pi_apply (k : ℤ × ℤ)

lemma continuous_trig {M : ℕ} (s : cube M → ℝ) : Continuous fun y : cube M → ℝ => Complex.exp (Complex.I * ((∑ k, s k * y k : ℝ) : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))))

lemma norm_trig {M : ℕ} (s y : cube M → ℝ) : ‖Complex.exp (Complex.I * ((∑ k, s k * y k : ℝ) : ℂ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- **Uniqueness of the Fourier transform**: a real function `|a| ≤ 1` whose Fourier transform in finitely many variables vanishes is orthogonal to all bounded functions of these variables. -/
lemma integral_mul_restr_eq_zero {M : ℕ} {a : Noise → ℝ} (ha : AEStronglyMeasurable a noise) (ha1 : ∀ ξ, |a ξ| ≤ 1)
    (h : ∀ s : cube M → ℝ, ∫ ξ, (a ξ : ℂ) * Complex.exp (Complex.I * ((∑ k, s k * restr M ξ k : ℝ) : ℂ)) ∂noise = 0) {G : (cube M → ℝ) → ℂ} (hG : Measurable G) {B : ℝ}
    (hGB : ∀ y, ‖G y‖ ≤ B) : ∫ ξ, (a ξ : ℂ) * G (restr M ξ) ∂noise = 0 := by
  set d : Noise → ℝ≥0∞ := fun ξ => ENNReal.ofReal (1 + a ξ) with hd
  have hdm : AEMeasurable d noise := ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.add ha.aemeasurable)
  have hdt : ∀ ξ, (d ξ).toReal = 1 + a ξ := fun ξ => ENNReal.toReal_ofReal (by linarith [(abs_le.1 (ha1 ξ)).1])
  have hdlt : ∀ᵐ ξ ∂noise, d ξ < ⊤ := Eventually.of_forall fun ξ => ENNReal.ofReal_lt_top
  have hfin : IsFiniteMeasure (noise.withDensity d) := by
    refine isFiniteMeasure_withDensity (ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal 2) fun ξ => ENNReal.ofReal_le_ofReal ?_) ?_))
    · linarith [(abs_le.1 (ha1 ξ)).2]
    · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  have key : ∀ E : Noise → ℂ, ∫ ξ, E ξ ∂(noise.withDensity d) = ∫ ξ, ((1 + a ξ : ℝ) : ℂ) * E ξ ∂noise := fun E => by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hdm hdlt]
    exact integral_congr_ae (Eventually.of_forall fun ξ => by beta_reduce; rw [hdt, Complex.real_smul])
  -- bounded functions of the variables
  have hi : ∀ {H : (cube M → ℝ) → ℂ}, Measurable H → (∃ C, ∀ y, ‖H y‖ ≤ C) → Integrable (fun ξ => H (restr M ξ)) noise ∧ Integrable (fun ξ => (a ξ : ℂ) * H (restr M ξ)) noise := by
    rintro H hH ⟨C, hC⟩
    have m1 : AEStronglyMeasurable (fun ξ => H (restr M ξ)) noise := (hH.comp (measurable_restr M)).aestronglyMeasurable
    refine ⟨Integrable.of_bound m1 C (Eventually.of_forall fun ξ => hC _), Integrable.of_bound ((Complex.continuous_ofReal.comp_aestronglyMeasurable ha).mul m1) C (Eventually.of_forall fun ξ => ?_)⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha1 ξ)).trans (hC _)
  have split : ∀ {H : (cube M → ℝ) → ℂ}, Measurable H → (∃ C, ∀ y, ‖H y‖ ≤ C) → ∫ ξ, H (restr M ξ) ∂(noise.withDensity d) = ∫ ξ, H (restr M ξ) ∂noise + ∫ ξ, (a ξ : ℂ) * H (restr M ξ) ∂noise := by
    intro H hH hC
    rw [key, ← integral_add (hi hH hC).1 (hi hH hC).2]
    exact integral_congr_ae (Eventually.of_forall fun ξ => by beta_reduce; push_cast; ring)
  have hmap : (noise.withDensity d).map (restr M) = noise.map (restr M) := by
    classical
    refine Measure.ext_of_charFunDual ?_
    ext Λ
    set t : cube M → ℝ := fun x => Λ fun j => if x = j then 1 else 0 with ht
    have h1 : ∀ y : cube M → ℝ, Λ y = ∑ x, t x * y x := fun y => by
      have h2 := (Λ : (cube M → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ y
      rw [ContinuousLinearMap.coe_coe] at h2
      rw [h2]
      exact Finset.sum_congr rfl fun x _ => by rw [smul_eq_mul, mul_comm]
    have h2 : ∀ ρ : Measure Noise, charFunDual (ρ.map (restr M)) Λ = ∫ ξ, Complex.exp (Complex.I * ((∑ x, t x * restr M ξ x : ℝ) : ℂ)) ∂ρ := fun ρ => by
      rw [charFunDual_apply, ← integral_map (φ := restr M) (f := fun y => Complex.exp (Complex.I * ((∑ x, t x * y x : ℝ) : ℂ))) (measurable_restr M).aemeasurable (continuous_trig t).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun φ => by beta_reduce; rw [h1 φ, mul_comm])
    have h3 := split (H := fun y => Complex.exp (Complex.I * ((∑ x, t x * y x : ℝ) : ℂ))) (continuous_trig t).measurable ⟨1, fun y => (norm_trig t y).le⟩
    rw [h2, h2, h3, h t, add_zero]
  have h1 : ∫ ξ, G (restr M ξ) ∂(noise.withDensity d) = ∫ ξ, G (restr M ξ) ∂noise := by
    rw [← integral_map (φ := restr M) (measurable_restr M).aemeasurable hG.aestronglyMeasurable, hmap, integral_map (measurable_restr M).aemeasurable hG.aestronglyMeasurable]
  have h2 := split hG ⟨B, hGB⟩
  rw [h1] at h2
  exact left_eq_add.1 h2

/-- The same for a complex function `|w| ≤ 1`. -/
lemma integral_mul_restr_eq_zero' {M : ℕ} {w : Noise → ℂ} (hw : AEStronglyMeasurable w noise) (hw1 : ∀ ξ, ‖w ξ‖ ≤ 1)
    (h : ∀ s : cube M → ℝ, ∫ ξ, w ξ * Complex.exp (Complex.I * ((∑ k, s k * restr M ξ k : ℝ) : ℂ)) ∂noise = 0) {G : (cube M → ℝ) → ℂ} (hG : Measurable G) {B : ℝ}
    (hGB : ∀ y, ‖G y‖ ≤ B) : ∫ ξ, w ξ * G (restr M ξ) ∂noise = 0 := by
  have hbd : ∀ {H : (cube M → ℝ) → ℂ}, Measurable H → (∃ C, ∀ y, ‖H y‖ ≤ C) → ∀ {v : Noise → ℂ}, AEStronglyMeasurable v noise → (∀ ξ, ‖v ξ‖ ≤ 1) → Integrable (fun ξ => v ξ * H (restr M ξ)) noise := by
    rintro H hH ⟨C, hC⟩ v hv hv1
    refine Integrable.of_bound (hv.mul (hH.comp (measurable_restr M)).aestronglyMeasurable) C (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hv1 ξ)).trans (hC _)
  have hwc : AEStronglyMeasurable (fun ξ => conj (w ξ)) noise := Complex.continuous_conj.comp_aestronglyMeasurable hw
  have hwc1 : ∀ ξ, ‖conj (w ξ)‖ ≤ 1 := fun ξ => by rw [Complex.norm_conj]; exact hw1 ξ
  -- the complex conjugate
  have hc : ∀ s : cube M → ℝ, ∫ ξ, conj (w ξ) * Complex.exp (Complex.I * ((∑ k, s k * restr M ξ k : ℝ) : ℂ)) ∂noise = 0 := fun s => by
    have h1 := congrArg conj (h fun k => -s k)
    rw [← integral_conj, map_zero] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 2
    have h2 : ∑ k, -s k * restr M ξ k = -∑ k, s k * restr M ξ k := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2]; push_cast; ring
  have tr : ∀ s : cube M → ℝ, Measurable fun y : cube M → ℝ => Complex.exp (Complex.I * ((∑ k, s k * y k : ℝ) : ℂ)) := fun s => (continuous_trig s).measurable
  have trb : ∀ s : cube M → ℝ, ∃ C : ℝ, ∀ y : cube M → ℝ, ‖Complex.exp (Complex.I * ((∑ k, s k * y k : ℝ) : ℂ))‖ ≤ C := fun s => ⟨1, fun y => (norm_trig s y).le⟩
  have e1 := integral_mul_restr_eq_zero (a := fun ξ => (w ξ).re) (Complex.continuous_re.comp_aestronglyMeasurable hw) (fun ξ => (Complex.abs_re_le_norm _).trans (hw1 ξ)) (fun s => by
    have h1 : ∀ ξ, ((w ξ).re : ℂ) * Complex.exp (Complex.I * ((∑ k, s k * restr M ξ k : ℝ) : ℂ)) =
        1 / 2 * (w ξ * Complex.exp (Complex.I * ((∑ k, s k * restr M ξ k : ℝ) : ℂ)) + conj (w ξ) * Complex.exp (Complex.I * ((∑ k, s k * restr M ξ k : ℝ) : ℂ))) := fun ξ => by
      rw [Complex.re_eq_add_conj]; ring
    simp_rw [h1]
    rw [integral_const_mul, integral_add (hbd (tr s) (trb s) hw hw1) (hbd (tr s) (trb s) hwc hwc1), h s, hc s]; ring) hG hGB
  have e2 := integral_mul_restr_eq_zero (a := fun ξ => (w ξ).im) (Complex.continuous_im.comp_aestronglyMeasurable hw) (fun ξ => (Complex.abs_im_le_norm _).trans (hw1 ξ)) (fun s => by
    have h1 : ∀ ξ, ((w ξ).im : ℂ) * Complex.exp (Complex.I * ((∑ k, s k * restr M ξ k : ℝ) : ℂ)) =
        1 / (2 * Complex.I) * (w ξ * Complex.exp (Complex.I * ((∑ k, s k * restr M ξ k : ℝ) : ℂ)) - conj (w ξ) * Complex.exp (Complex.I * ((∑ k, s k * restr M ξ k : ℝ) : ℂ))) := fun ξ => by
      rw [Complex.im_eq_sub_conj]; ring
    simp_rw [h1]
    rw [integral_const_mul, integral_sub (hbd (tr s) (trb s) hw hw1) (hbd (tr s) (trb s) hwc hwc1), h s, hc s]; ring) hG hGB
  have hre : AEStronglyMeasurable (fun ξ => ((w ξ).re : ℂ)) noise := Complex.continuous_ofReal.comp_aestronglyMeasurable (Complex.continuous_re.comp_aestronglyMeasurable hw)
  have him : AEStronglyMeasurable (fun ξ => ((w ξ).im : ℂ)) noise := Complex.continuous_ofReal.comp_aestronglyMeasurable (Complex.continuous_im.comp_aestronglyMeasurable hw)
  have i1 := hbd hG ⟨B, hGB⟩ hre fun ξ => by rw [Complex.norm_real]; exact (Complex.abs_re_le_norm _).trans (hw1 ξ)
  have i2 := (hbd hG ⟨B, hGB⟩ him fun ξ => by rw [Complex.norm_real]; exact (Complex.abs_im_le_norm _).trans (hw1 ξ)).const_mul Complex.I
  have h1 : ∀ ξ, w ξ * G (restr M ξ) = ((w ξ).re : ℂ) * G (restr M ξ) + Complex.I * (((w ξ).im : ℂ) * G (restr M ξ)) := fun ξ => by
    conv_lhs => rw [← Complex.re_add_im (w ξ)]
    ring
  simp_rw [h1]
  rw [integral_add i1 i2, integral_const_mul, e1, e2, mul_zero, add_zero]

end Fourier

section Exists

variable {g L : ℝ}

/-- A function of all variables from one of finitely many variables. -/
def extd (M : ℕ) (y : cube M → ℝ) (k : ℤ × ℤ) : ℝ := if h : k ∈ cube M then y ⟨k, h⟩ else 0

lemma measurable_extd (M : ℕ) : Measurable (extd M) := Measurable.of_eval fun k => by
  by_cases h : k ∈ cube M
  · simp only [extd, h, dite_true]; exact measurable_pi_apply _
  · simp only [extd, h, dite_false]; exact measurable_const

lemma cubicTM_extd (L : ℝ) (M : ℕ) (ξ : Noise) : cubicTM L M (extd M (restr M ξ)) = cubicTM L M ξ := by
  have h1 : ∀ x, field L M (extd M (restr M ξ)) x = field L M ξ x := fun x => Finset.sum_congr rfl fun k hk => by simp only [extd, restr, hk, dite_true]
  rw [cubicTM, cubicTM]; simp_rw [h1]

lemma measurable_cubicTM (hL : 0 < L) (M : ℕ) : Measurable (cubicTM L M) := by
  have h1 : cubicTM L M = fun ξ => (L / ((3 * M + 1 : ℕ) : ℝ)) ^ 2 * ∑ x : Site (3 * M + 1), (pfield L M (cc L) ξ (pos L x) ^ 3 + -(3 * pvar L M (cc L)) * pfield L M (cc L) ξ (pos L x)) := by
    ext ξ
    rw [cubicTM_eq, pcubic, ← (quad_pcubic hL (N := 3 * M + 1) (by omega) (cc L) ξ).eq]
  have h2 : ∀ x, Measurable fun ξ : Noise => pfield L M (cc L) ξ x := fun x =>
    Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).const_mul _).mul_const _
  rw [h1]
  exact (Finset.measurable_sum _ fun x _ => ((h2 _).pow_const 3).add ((h2 _).const_mul _)).const_mul _

/-- **For every coupling `g > 0` and every side `L > 0` the partition function does not vanish at all real functions.** (Otherwise the function `exp (-i g ∫:φ³:)` of modulus one would be zero.) -/
theorem exists_real_ne_zero (hg : 0 < g) (hL : 0 < L) : ∃ u : ℝ × ℝ → ℝ, IsBdd u ∧ Z g L (fun x => (u x : ℂ)) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  -- the same with the normal ordering of the torus
  have hT : ∀ u : ℝ × ℝ → ℝ, IsBdd u → ZT g L (fun x => (u x : ℂ)) = 0 := fun u hu => by
    obtain ⟨B, hB⟩ := hu.bound
    have hu' : IsBdd fun x => u x - 3 * shift L := ⟨hu.measurable.sub_const _, B + |3 * shift L|, fun y => (abs_sub _ _).trans (by gcongr; exact hB y)⟩
    have h1 := hcon _ hu'
    obtain ⟨B', hB'⟩ := hu'.norm_ofReal_le
    rw [Z_eq_ZT g hL hu'.measurable_ofReal hB'] at h1
    rw [← h1]; congr 1; ext x; push_cast; ring
  set w : Noise → ℂ := fun ξ => Complex.exp (-(Complex.I * g * (cubicT L ξ : ℂ))) with hw
  obtain ⟨c1, c2⟩ := cubicT_spec hL
  have hwm : AEStronglyMeasurable w noise := Complex.continuous_exp.comp_aestronglyMeasurable ((Complex.continuous_ofReal.comp_aestronglyMeasurable c1.aestronglyMeasurable).const_mul _).neg
  have hwn : ∀ ξ, ‖w ξ‖ = 1 := fun ξ => by simp only [hw]; rw [Complex.norm_exp]; simp
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  -- the Fourier transform in finitely many variables
  have h0 : ∀ (M : ℕ) (s : cube M → ℝ), ∫ ξ, w ξ * Complex.exp (Complex.I * ((∑ k, s k * restr M ξ k : ℝ) : ℂ)) ∂noise = 0 := fun M s => by
    set z : cube M → ℝ := fun k => -(s k / (g * cc L k)) with hz
    have hf : ∀ k : cube M, IsBdd (mode L (k : ℤ × ℤ)) := fun k => isBdd_mode hL k
    set u : ℝ × ℝ → ℝ := fun x => ∑ k, z k * mode L (k : ℤ × ℤ) x with hu
    have hub : IsBdd u := by
      obtain ⟨B, hB⟩ := bounded_lincomb hf fun k => (z k : ℂ)
      refine ⟨Finset.measurable_sum _ fun k _ => (hf k).measurable.const_mul _, B, fun y => ?_⟩
      have h1 := hB y
      have h2 : ∑ k, (z k : ℂ) * (mode L (k : ℤ × ℤ) y : ℂ) = ((u y : ℝ) : ℂ) := by rw [hu]; push_cast; rfl
      rwa [h2, Complex.norm_real] at h1
    have h1 := hT u hub
    have h2 : (fun x => (u x : ℂ)) = fun x => ∑ k, (z k : ℂ) * (mode L (k : ℤ × ℤ) x : ℂ) := by ext x; rw [hu]; push_cast; rfl
    rw [h2, ZT] at h1
    rw [← h1]
    have h3 : ∀ᵐ ξ ∂noise, ∀ k : cube M, phi L (mode L (k : ℤ × ℤ)) ξ = cc L k * ξ k := ae_all_iff.2 fun k => phi_mode hL k
    refine integral_congr_ae ?_
    filter_upwards [smeared_lincomb hL hf fun k => (z k : ℂ), h3] with ξ e1 e2
    rw [e1]
    simp only [hw]
    rw [← Complex.exp_add]
    congr 1
    have e3 : ∑ k, (z k : ℂ) * (phi L (mode L (k : ℤ × ℤ)) ξ : ℂ) = -(((∑ k, s k * restr M ξ k : ℝ) : ℂ) / g) := by
      push_cast
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (cc L k : ℂ) ≠ 0 := by
        have : 0 < cc L k := Real.sqrt_pos.2 (spec_pos L k)
        exact_mod_cast this.ne'
      rw [e2 k, hz, restr]; push_cast; field_simp
    rw [e3]; field_simp; ring
  -- bounded functions of finitely many variables
  have h1 : ∀ M : ℕ, ∫ ξ, w ξ * Complex.exp (Complex.I * g * (cubicTM L M ξ : ℂ)) ∂noise = 0 := fun M => by
    have h2 := integral_mul_restr_eq_zero' hwm (fun ξ => (hwn ξ).le) (h0 M) (G := fun y => Complex.exp (Complex.I * g * (cubicTM L M (extd M y) : ℂ)))
      (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ((measurable_cubicTM hL M).comp (measurable_extd M))).const_mul _)) (B := 1) fun y => by rw [Complex.norm_exp]; simp
    simpa only [cubicTM_extd] using h2
  -- the limit
  have h2 : Tendsto (fun M : ℕ => ∫ ξ, w ξ * Complex.exp (Complex.I * g * (cubicTM L M ξ : ℂ)) ∂noise) atTop (𝓝 (∫ _, (1 : ℂ) ∂noise)) := by
    have hm : ∀ M, AEStronglyMeasurable (fun ξ => w ξ * Complex.exp (Complex.I * g * (cubicTM L M ξ : ℂ))) noise := fun M =>
      hwm.mul (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (measurable_cubicTM hL M)).const_mul _)).aestronglyMeasurable
    have hn : ∀ M ξ, ‖w ξ * Complex.exp (Complex.I * g * (cubicTM L M ξ : ℂ))‖ = 1 := fun M ξ => by rw [norm_mul, hwn, one_mul, Complex.norm_exp]; simp
    refine tendsto_integral_of_L1' _ (Eventually.of_forall fun M => Integrable.of_bound (hm M) 1 (Eventually.of_forall fun ξ => (hn M ξ).le)) ?_
    have h3 : Tendsto (fun M => ‖g‖ₑ * eLpNorm (cubicTM L M - cubicT L) 2 noise) atTop (𝓝 0) := by simpa using ENNReal.Tendsto.const_mul c2 (Or.inr eNorm_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le) fun M => ?_
    have m1 : AEStronglyMeasurable ((fun ξ => w ξ * Complex.exp (Complex.I * g * (cubicTM L M ξ : ℂ))) - fun _ => (1 : ℂ)) noise := (hm M).sub aestronglyMeasurable_const
    refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_
    rw [← eLpNorm_const_smul]
    refine eLpNorm_mono m1 fun ξ => ?_
    have h4 : w ξ * Complex.exp (Complex.I * g * (cubicTM L M ξ : ℂ)) = Complex.exp (Complex.I * ((g * (cubicTM L M ξ - cubicT L ξ) : ℝ) : ℂ)) := by
      simp only [hw]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [Pi.sub_apply, h4, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  simp_rw [h1] at h2
  have h3 := tendsto_nhds_unique tendsto_const_nhds h2
  rw [integral_const, probReal_univ, one_smul] at h3
  exact zero_ne_one h3

end Exists

section HalfPlane

variable {L g : ℝ} {ζ : ℝ × ℝ → ℂ} {B c : ℝ} {f : ℝ × ℝ → ℝ}

/-- **No zeros in the half-plane, Eq. (4.14), without any premise**: for every coupling `g > 0` and every torus, `Z_L[ζ] ≠ 0` for every bounded measurable function `ζ` with `Im ζ ≥ c > 0`. -/
theorem Z_ne_zero (hg : 0 < g) (hL : 0 < L) (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (hc : 0 < c) (hζ : ∀ y, c ≤ (ζ y).im) : Z g L ζ ≠ 0 := by
  intro h0
  obtain ⟨u, hu, hne⟩ := exists_real_ne_zero hg hL
  obtain ⟨B₁, hB₁⟩ := hu.norm_ofReal_le
  exact hne (Z_eq_zero_of_zero hg hL hm hB hc hζ h0 hu.measurable_ofReal hB₁)

/-- **The sign of the first derivative with respect to a source**: `Im ∂/∂ε log Z_L[ζ + ε f] ≤ 0` for `f ≥ 0`, `Im ζ ≥ c > 0`. -/
theorem im_deriv_nonpos (hg : 0 < g) (hL : 0 < L) (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (hc : 0 < c) (hζ : ∀ y, c ≤ (ζ y).im) (hf : IsBdd f) (hf0 : ∀ y, 0 ≤ f y) :
    (deriv (fun z : ℂ => Z g L fun x => ζ x + z * (f x : ℂ)) 0 / Z g L ζ).im ≤ 0 := by
  have h0 := Z_ne_zero hg hL hm hB hc hζ
  set G : ℂ → ℂ := fun z => Z g L fun x => ζ x + z * (f x : ℂ) with hG
  have h1 : G 0 = Z g L ζ := by simp [hG]
  have h2 : HasDerivAt G (deriv G 0) 0 := ((differentiable_Z_line g hL hm hB hf) 0).hasDerivAt
  have h3 := im_div_nonpos_of_mono h2 (by rw [h1]; exact h0) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    obtain ⟨C, hC⟩ := hf.bound
    have h4 := Z_mono hg hL hm hB hc hζ (f := fun x => t * f x) ⟨hf.measurable.const_mul t, t * C, fun y => by
      rw [abs_mul, abs_of_pos ht0]; exact mul_le_mul_of_nonneg_left (hC y) ht0.le⟩ fun y => mul_nonneg ht0.le (hf0 y)
    have h5 : (fun x => ζ x + Complex.I * ((t * f x : ℝ) : ℂ)) = fun x => ζ x + Complex.I * t * (f x : ℂ) := by ext x; push_cast; ring
    rw [h5] at h4
    rw [h1]; exact h4)
  rwa [h1] at h3

end HalfPlane

end TorusField

/-! ### The logarithm `Γ_L` of the partition function with sources -/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open FalseVacuum (pd mixed srcBall isOpen_srcBall analytic_pd hasDerivAt_line)

set_option linter.style.longLine false

namespace TorusField

/-! #### Analytic logarithms -/

section Log

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {Γ G : E → ℂ}

/-- A continuous logarithm of an analytic function is analytic. -/
lemma analyticOnNhd_of_exp_eq (hU : IsOpen U) (hΓ : ContinuousOn Γ U) (hG : AnalyticOnNhd ℂ G U) (h : ∀ x ∈ U, Complex.exp (Γ x) = G x) : AnalyticOnNhd ℂ Γ U := by
  intro x hx
  have hGx : G x ≠ 0 := by rw [← h x hx]; exact Complex.exp_ne_zero _
  have h1 : Γ =ᶠ[𝓝 x] fun y => Γ x + Complex.log (G y / G x) := by
    have hc : ContinuousAt Γ x := hΓ.continuousAt (hU.mem_nhds hx)
    filter_upwards [Metric.tendsto_nhds.1 hc 1 one_pos, hU.mem_nhds hx] with y hy hyU
    rw [dist_eq_norm] at hy
    have h3 : G y / G x = Complex.exp (Γ y - Γ x) := by rw [Complex.exp_sub, h y hyU, h x hx]
    have h4 := abs_le.1 ((Complex.abs_im_le_norm (Γ y - Γ x)).trans hy.le)
    have h5 := Real.pi_gt_three
    rw [h3, Complex.log_exp (by linarith) (by linarith)]; ring
  refine AnalyticAt.congr ?_ h1.symm
  refine analyticAt_const.add (((hG x hx).div analyticAt_const hGx).clog ?_)
  change G x / G x ∈ Complex.slitPlane
  rw [div_self hGx]; exact Complex.one_mem_slitPlane

/-- **An analytic function without zeros on an open convex set has an analytic logarithm.** -/
theorem exists_analytic_log [NormedSpace ℝ E] (hU : IsOpen U) (hc : Convex ℝ U) {x₀ : E} (h0 : x₀ ∈ U) (hG : AnalyticOnNhd ℂ G U) (hne : ∀ x ∈ U, G x ≠ 0) (hG0 : G x₀ = 1) :
    ∃ Γ : E → ℂ, AnalyticOnNhd ℂ Γ U ∧ (∀ x ∈ U, Complex.exp (Γ x) = G x) ∧ Γ x₀ = 0 := by
  have hs : IsSimplyConnected U := by
    have h1 : ContractibleSpace U := hc.contractibleSpace ⟨x₀, h0⟩
    have h2 : SimplyConnectedSpace U := inferInstance
    exact h2
  obtain ⟨F, hF1, hF2⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs hU hG.continuousOn (by rintro ⟨x, hx, h⟩; exact hne x hx h)
  have h1 : ∀ x ∈ U, Complex.exp (F x) = G x := fun x hx => hF2 hx
  have h2 : ∀ x ∈ U, Complex.exp (F x - F x₀) = G x := fun x hx => by rw [Complex.exp_sub, h1 x hx, h1 x₀ h0, hG0, div_one]
  exact ⟨fun x => F x - F x₀, analyticOnNhd_of_exp_eq hU (hF1.sub continuousOn_const) hG h2, h2, sub_self _⟩

end Log

/-! #### The partition function with sources -/

section Sources2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ × ℝ → ℝ} {g L : ℝ}

omit [DecidableEq ι] in
/-- `(ζ, ε) ↦ Z_L[ζ + ∑ ε_i f_i]` is an entire function of all variables together. -/
theorem analyticOnNhd_Z_srcFun (g : ℝ) (hL : 0 < L) (hf : ∀ i, IsBdd (f i)) : AnalyticOnNhd ℂ (fun p : ℂ × (ι → ℂ) => Z g L (srcFun f p.1 p.2)) univ := by
  have hf' : ∀ k : Option ι, IsBdd ((fun o : Option ι => o.elim one2 f) k) := fun k => by cases k with
    | none => exact isBdd_one2
    | some k => exact hf k
  have h1 := analyticOnNhd_Z g hL hf'
  have h2 : (fun p : ℂ × (ι → ℂ) => Z g L (srcFun f p.1 p.2)) =
      (fun z : Option ι → ℂ => Z g L fun x => ∑ k, z k * (((fun o : Option ι => o.elim one2 f) k x : ℝ) : ℂ)) ∘ fun (p : ℂ × (ι → ℂ)) (o : Option ι) => o.elim p.1 p.2 := by
    ext p
    simp only [Function.comp_apply]
    congr 1; ext x
    rw [Fintype.sum_option]; simp [srcFun, one2]
  have h3 : ∀ p : ℂ × (ι → ℂ), AnalyticAt ℂ (fun (p : ℂ × (ι → ℂ)) (o : Option ι) => (o.elim p.1 p.2 : ℂ)) p := fun p => by
    refine AnalyticAt.pi fun o => ?_
    cases o with
    | none => exact analyticAt_fst
    | some i => exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt p.2).comp analyticAt_snd
  rw [h2]
  exact fun p _ => (h1 _ (mem_univ _)).comp (h3 p)

omit [DecidableEq ι] in
lemma analyticOnNhd_Z_src (g : ℝ) (hL : 0 < L) (hf : ∀ i, IsBdd (f i)) (ζ : ℂ) : AnalyticOnNhd ℂ (fun ε : ι → ℂ => Z g L (srcFun f ζ ε)) univ := fun ε _ =>
  (analyticOnNhd_Z_srcFun g hL hf (ζ, ε) (mem_univ _)).comp ((analyticAt_const (v := ζ)).prod analyticAt_id)

lemma analyticOnNhd_Z_const (g : ℝ) (hL : 0 < L) : AnalyticOnNhd ℂ (fun ζ : ℂ => Z g L fun _ => ζ) univ := fun ζ _ => by
  have h1 := (analyticOnNhd_Z_srcFun g hL (f := fun (_ : Unit) => one2) (fun _ => isBdd_one2) (ζ, 0) (mem_univ _)).comp (f := fun ζ : ℂ => (ζ, (0 : Unit → ℂ))) (analyticAt_id.prod analyticAt_const)
  refine h1.congr (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply]
  congr 1; ext x; simp [srcFun]

omit [DecidableEq ι] in
lemma srcFun_zero (f : ι → ℝ × ℝ → ℝ) (ζ : ℂ) : srcFun f ζ 0 = fun _ => ζ := by ext x; simp [srcFun]

lemma srcFun_add_single (f : ι → ℝ × ℝ → ℝ) (ζ : ℂ) (ε : ι → ℂ) (i : ι) (z : ℂ) : srcFun f ζ (ε + z • (Pi.single i (1 : ℂ) : ι → ℂ)) = fun x => srcFun f ζ ε x + z * (f i x : ℂ) := by
  ext x
  have h1 : ∑ j, z * (Pi.single i (1 : ℂ) : ι → ℂ) j * (f j x : ℂ) = z * (f i x : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  simp only [srcFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, h1]; ring

omit [DecidableEq ι] in
lemma measurable_srcFun (hf : ∀ i, IsBdd (f i)) (ζ : ℂ) (ε : ι → ℂ) : Measurable (srcFun f ζ ε) := measurable_const.add (measurable_lincomb hf ε)

omit [DecidableEq ι] in
lemma bounded_srcFun (hf : ∀ i, IsBdd (f i)) (ζ : ℂ) (ε : ι → ℂ) : ∃ B : ℝ, ∀ x, ‖srcFun f ζ ε x‖ ≤ B := by
  obtain ⟨B, hB⟩ := bounded_lincomb hf ε
  exact ⟨‖ζ‖ + B, fun x => (norm_add_le _ _).trans (by gcongr; exact hB x)⟩

omit [DecidableEq ι] in
/-- The imaginary part stays positive for `∑ |ε_i| < Im ζ`, `|f_i| ≤ 1`. -/
lemma im_srcFun_ge (hf1 : ∀ i x, |f i x| ≤ 1) (ζ : ℂ) (ε : ι → ℂ) (x : ℝ × ℝ) : ζ.im - ∑ i, ‖ε i‖ ≤ (srcFun f ζ ε x).im := by
  have h1 : ‖∑ i, ε i * (f i x : ℂ)‖ ≤ ∑ i, ‖ε i‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_right (norm_nonneg _) (hf1 i x))
  have h2 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h1)).1
  rw [srcFun, Complex.add_im]; linarith

omit [DecidableEq ι] in
lemma convex_srcBall (r : ℝ) : Convex ℝ (srcBall r : Set (ι → ℂ)) := by
  intro x hx y hy a b ha hb hab
  have hx' : ∑ i, ‖x i‖ < r := hx
  have hy' : ∑ i, ‖y i‖ < r := hy
  change ∑ i, ‖(a • x + b • y) i‖ < r
  have h1 : ∑ i, ‖(a • x + b • y) i‖ ≤ a * ∑ i, ‖x i‖ + b * ∑ i, ‖y i‖ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans ?_
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : a * ∑ i, ‖x i‖ + b * ∑ i, ‖y i‖ ≤ max (∑ i, ‖x i‖) (∑ i, ‖y i‖) := by
    calc a * ∑ i, ‖x i‖ + b * ∑ i, ‖y i‖ ≤ a * max (∑ i, ‖x i‖) (∑ i, ‖y i‖) + b * max (∑ i, ‖x i‖) (∑ i, ‖y i‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  exact (h1.trans h2).trans_lt (max_lt hx' hy')

omit [DecidableEq ι] in
lemma zero_mem_srcBall {r : ℝ} (hr : 0 < r) : (0 : ι → ℂ) ∈ (srcBall r : Set (ι → ℂ)) := by
  change ∑ i, ‖(0 : ι → ℂ) i‖ < r; simpa using hr

variable (f g L) in
/-- **`Γ_L(ζ, ε) = log Z_L[ζ + ∑ ε_i f_i] - log Z_L(ζ)`** for `Im ζ > 0`: the analytic logarithm on `∑ |ε_i| < Im ζ` that vanishes at `ε = 0`. -/
noncomputable def gam (ζ : ℂ) : (ι → ℂ) → ℂ := by
  classical
  exact if h : ∃ Γ : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ Γ (srcBall ζ.im) ∧ (∀ ε ∈ srcBall ζ.im, Complex.exp (Γ ε) = Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) ∧ Γ 0 = 0
    then h.choose else 0

variable (hg : 0 < g) (hL : 0 < L) (hf : ∀ i, IsBdd (f i)) (hf1 : ∀ i x, |f i x| ≤ 1) {ζ : ℂ} (hζ : 0 < ζ.im)
include hg hL hf hf1

omit [DecidableEq ι] in
/-- The partition function with sources has no zeros for `∑ |ε_i| < Im ζ`. -/
lemma Z_src_ne_zero {ε : ι → ℂ} (hε : ε ∈ srcBall ζ.im) : Z g L (srcFun f ζ ε) ≠ 0 := by
  obtain ⟨B, hB⟩ := bounded_srcFun hf ζ ε
  exact Z_ne_zero hg hL (measurable_srcFun hf ζ ε) hB (sub_pos.2 hε) (im_srcFun_ge hf1 ζ ε)

include hζ

omit [DecidableEq ι] in
lemma Z_const_ne_zero : Z g L (fun _ => ζ) ≠ 0 := by
  have h1 := Z_src_ne_zero hg hL hf hf1 (zero_mem_srcBall hζ)
  rwa [srcFun_zero] at h1

theorem gam_spec : AnalyticOnNhd ℂ (gam f g L ζ) (srcBall ζ.im) ∧ (∀ ε ∈ srcBall ζ.im, Complex.exp (gam f g L ζ ε) = Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) ∧ gam f g L ζ 0 = 0 := by
  have h0 := Z_const_ne_zero hg hL hf hf1 hζ
  have a1 : AnalyticOnNhd ℂ (fun ε : ι → ℂ => Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) (srcBall ζ.im) := fun ε _ => by
    have a2 := analyticOnNhd_Z_src g hL hf ζ ε (mem_univ _)
    exact a2.div (analyticAt_const (v := Z g L fun _ => ζ)) h0
  have a3 : ∀ ε ∈ (srcBall ζ.im : Set (ι → ℂ)), Z g L (srcFun f ζ ε) / (Z g L fun _ => ζ) ≠ 0 := fun ε hε => div_ne_zero (Z_src_ne_zero hg hL hf hf1 hε) h0
  have a4 : Z g L (srcFun f ζ 0) / (Z g L fun _ => ζ) = 1 := by rw [srcFun_zero]; exact div_self h0
  have h1 : ∃ Γ : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ Γ (srcBall ζ.im) ∧ (∀ ε ∈ srcBall ζ.im, Complex.exp (Γ ε) = Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) ∧ Γ 0 = 0 :=
    exists_analytic_log (E := ι → ℂ) (U := srcBall ζ.im) (x₀ := 0) (G := fun ε => Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) (isOpen_srcBall _) (convex_srcBall _) (zero_mem_srcBall hζ) a1 a3 a4
  have h2 : gam f g L ζ = h1.choose := by unfold gam; exact dite_eq_left h1
  rw [h2]; exact h1.choose_spec

/-- Near `ε = 0` it is the principal branch. -/
lemma gam_eventuallyEq : gam f g L ζ =ᶠ[𝓝 0] logZ g L f ζ := by
  obtain ⟨h1, h2, h3⟩ := gam_spec hg hL hf hf1 hζ
  have h0 := zero_mem_srcBall (ι := ι) hζ
  have hc : ContinuousAt (gam f g L ζ) 0 := (h1 0 h0).continuousAt
  filter_upwards [Metric.tendsto_nhds.1 hc 1 one_pos, (isOpen_srcBall _).mem_nhds h0] with ε h4 h5
  rw [h3, dist_zero_right] at h4
  have h6 := abs_le.1 ((Complex.abs_im_le_norm (gam f g L ζ ε)).trans h4.le)
  have h7 := Real.pi_gt_three
  rw [logZ, ← h2 ε h5, Complex.log_exp (by linarith) (by linarith)]

lemma mixed_gam (l : List ι) : mixed l (gam f g L ζ) 0 = mixed l (logZ g L f ζ) 0 := mixed_congr l (gam_eventuallyEq hg hL hf hf1 hζ)

/-- The first derivatives as logarithmic derivatives of the partition function. -/
theorem pd_gam (i : ι) {ε : ι → ℂ} (hε : ε ∈ srcBall ζ.im) :
    pd i (gam f g L ζ) ε = deriv (fun z : ℂ => Z g L fun x => srcFun f ζ ε x + z * (f i x : ℂ)) 0 / Z g L (srcFun f ζ ε) := by
  obtain ⟨h1, h2, -⟩ := gam_spec hg hL hf hf1 hζ
  have h0 := Z_const_ne_zero hg hL hf hf1 hζ
  have hε0 := Z_src_ne_zero hg hL hf hf1 hε
  obtain ⟨B, hB⟩ := bounded_srcFun hf ζ ε
  set G : ℂ → ℂ := fun z => Z g L fun x => srcFun f ζ ε x + z * (f i x : ℂ) with hG
  have d1 : HasDerivAt G (deriv G 0) 0 := (differentiable_Z_line g hL (measurable_srcFun hf ζ ε) hB (hf i) 0).hasDerivAt
  have hmem : ε + (0 : ℂ) • (Pi.single i (1 : ℂ) : ι → ℂ) ∈ srcBall ζ.im := by rwa [zero_smul, add_zero]
  have d2 := hasDerivAt_line h1 hmem
  have d3 := d2.cexp
  have h3 : (fun t : ℂ => Complex.exp (gam f g L ζ (ε + t • (Pi.single i (1 : ℂ) : ι → ℂ)))) =ᶠ[𝓝 0] fun t => G t / Z g L fun _ => ζ := by
    have hc : ContinuousAt (fun t : ℂ => ε + t • (Pi.single i (1 : ℂ) : ι → ℂ)) 0 := by fun_prop
    filter_upwards [hc.preimage_mem_nhds ((isOpen_srcBall _).mem_nhds hmem)] with t ht
    rw [h2 _ ht, srcFun_add_single]
  have d4 := (d1.div_const (Z g L fun _ => ζ)).unique (d3.congr_of_eventuallyEq h3.symm)
  rw [zero_smul, add_zero, h2 ε hε] at d4
  have h4 : pd i (gam f g L ζ) ε = fderiv ℂ (gam f g L ζ) ε (Pi.single i 1) := rfl
  rw [h4, eq_div_iff hε0]
  field_simp at d4
  linear_combination -d4

/-- **Hypothesis (i)**: the imaginary part of every first derivative is not positive if `0 ≤ f_i ≤ 1`. -/
theorem im_pd_gam_nonpos (hf0 : ∀ i x, 0 ≤ f i x) (i : ι) {ε : ι → ℂ} (hε : ε ∈ srcBall ζ.im) : (pd i (gam f g L ζ) ε).im ≤ 0 := by
  rw [pd_gam hg hL hf hf1 hζ i hε]
  obtain ⟨B, hB⟩ := bounded_srcFun hf ζ ε
  exact im_deriv_nonpos hg hL (measurable_srcFun hf ζ ε) hB (sub_pos.2 hε) (im_srcFun_ge hf1 ζ ε) (hf i) (hf0 i)

/-- **The first derivative at `ε = 0`** is the mean of the source times the derivative with respect to `ζ` (translation invariance). -/
theorem pd_gam_zero (i : ι) : pd i (gam f g L ζ) 0 = ((∫ x in box L, f i x : ℝ) : ℂ) * (DZ g L ζ one2 / L ^ 2 / Z g L fun _ => ζ) := by
  rw [pd_gam hg hL hf hf1 hζ i (zero_mem_srcBall hζ), srcFun_zero, (hasDerivAt_DZ g hL ζ (hf i)).deriv, DZ_eq g hL ζ (hf i)]; ring

end Sources2

end TorusField
