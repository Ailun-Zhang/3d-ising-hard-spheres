import CriticalDroplets.TorusHalfPlane
import CriticalDroplets.FalseVacuumTorus

/-!
# The correlation functions of the `φ³` theory in the infinite plane: Theorem 3 (d) with Proposition 4 as the only premise

* `correlation_functions`: **Theorem 3 (d)** from `WeakCoupling g₀` (Proposition 4 (a), (b)) and `WeakSources g₀` (Proposition 4 (c)): the correlation functions `corr` and the truncated ones `truncCorr` converge for
  `L → ∞`, locally uniformly in `ζ`, to analytic functions; the truncated ones decay exponentially, with a rate that does not depend on the number of sources. Proposition 4 is proved in `WeakCouplingTheorem` and `ClusterSources`.

Steps:
* `norm_le_of_im_nonpos` (Harnack in the half-plane), `norm_wL_I_le`: the first derivatives at `ε = 0` are bounded on compact sets, uniformly in `L` and in the positions;
* `analyticAt_mixed_logZ`: the correlation functions are analytic in `ζ`;
* `trunc_pos`: the result for sources with values in `[0, 1]`, by `FalseVacuum.correlations_decay` (Harnack, Cauchy, Vitali, theorem on two constants);
* `norm_mixed_comp_le`, `mixed_logZ_eq_trunc`: linear changes of the sources; `trunc_decay`: sources of both signs;
* `IsTest.decomp`, `good_mixed_test`: bounded functions of bounded support; `good_mixed_exp`: from the truncated functions to the full ones;
* `mixed_Z_eq_corr`: the derivatives of `Z_L[ζ + ∑ ε_i f_i]/Z_L(ζ)` are the functional integrals `⟨φ(f_1) ⋯ φ(f_n)⟩`;
* `truncCorr_one`, `truncCorr_two`: for one and two sources the truncated functions are the expectation and the covariance.
-/

set_option linter.style.longLine false

/-! ### Bound of the first derivatives, and analyticity of the correlation functions in `ζ` -/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped NNReal ENNReal ComplexConjugate
open FalseVacuum (pd mixed srcBall isOpen_srcBall analytic_pd hasDerivAt_line halfPlaneAndDisc)

set_option linter.style.longLine false

namespace TorusField

/-! #### Harnack's inequality in the half-plane -/

section Harnack

/-- The constant in Harnack's inequality between the points `i` and `ζ`. -/
noncomputable def cay (ζ : ℂ) : ℝ := (1 + ‖(ζ - Complex.I) / (ζ + Complex.I)‖) / (1 - ‖(ζ - Complex.I) / (ζ + Complex.I)‖)

lemma add_I_ne_zero {ζ : ℂ} (hζ : 0 < ζ.im) : ζ + Complex.I ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  rw [Complex.add_im, Complex.I_im, Complex.zero_im] at h1; linarith

lemma norm_cayley_lt_one {ζ : ℂ} (hζ : 0 < ζ.im) : ‖(ζ - Complex.I) / (ζ + Complex.I)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.2 (add_I_ne_zero hζ))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  nlinarith

lemma continuousOn_cay : ContinuousOn cay {ζ : ℂ | 0 < ζ.im} := by
  have h1 : ContinuousOn (fun ζ : ℂ => ‖(ζ - Complex.I) / (ζ + Complex.I)‖) {ζ : ℂ | 0 < ζ.im} :=
    ((by fun_prop : Continuous fun ζ : ℂ => ζ - Complex.I).continuousOn.div (by fun_prop : Continuous fun ζ : ℂ => ζ + Complex.I).continuousOn fun ζ hζ => add_I_ne_zero hζ).norm
  exact (continuousOn_const.add h1).div (continuousOn_const.sub h1) fun ζ hζ => (sub_pos.2 (norm_cayley_lt_one hζ)).ne'

/-- **Harnack's inequality in the half-plane**: an analytic function whose imaginary part is not positive there is at most `cay ζ` times its modulus at `i`. -/
theorem norm_le_of_im_nonpos {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w {ζ : ℂ | 0 < ζ.im}) (hs : ∀ ζ : ℂ, 0 < ζ.im → (w ζ).im ≤ 0) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ‖w ζ‖ ≤ ‖w Complex.I‖ * cay ζ := by
  set a := (ζ - Complex.I) / (ζ + Complex.I) with ha
  have ha1 : ‖a‖ < 1 := norm_cayley_lt_one hζ
  have hadd := add_I_ne_zero hζ
  have hcay : cay ζ = (1 + ‖a‖) / (1 - ‖a‖) := rfl
  rcases (norm_nonneg a).eq_or_lt with h0 | h0
  · have h1 : ζ = Complex.I := by
      have h2 := norm_eq_zero.1 h0.symm
      rw [ha, div_eq_zero_iff] at h2
      exact sub_eq_zero.1 (h2.resolve_right hadd)
    rw [hcay, ← h0, h1]; simp
  have hR : 1 < 1 / ‖a‖ := by rwa [lt_div_iff₀ h0, one_mul]
  have hlt : ∀ t ∈ ball (0 : ℂ) (1 / ‖a‖), ‖t * a‖ < 1 := fun t ht => by
    rw [mem_ball_zero_iff, lt_div_iff₀ h0] at ht
    rwa [norm_mul]
  have hden : ∀ t ∈ ball (0 : ℂ) (1 / ‖a‖), 1 - t * a ≠ 0 := fun t ht h => by
    have h1 := hlt t ht
    rw [← sub_eq_zero.1 h, norm_one] at h1; exact lt_irrefl _ h1
  -- the map of the disc onto the half-plane
  set c : ℂ → ℂ := fun t => Complex.I * ((1 + t * a) / (1 - t * a)) with hc
  have hcim : ∀ t ∈ ball (0 : ℂ) (1 / ‖a‖), 0 < (c t).im := fun t ht => by
    have h1 := hlt t ht
    have h2 : (c t).im = ((1 + t * a) / (1 - t * a)).re := by rw [hc]; simp [Complex.mul_im]
    have h3 : ((1 + t * a) / (1 - t * a)).re = (1 - ‖t * a‖ ^ 2) / Complex.normSq (1 - t * a) := by
      rw [Complex.div_re, ← add_div, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply (t * a)]
      congr 1
      simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.one_re, Complex.one_im]; ring
    rw [h2, h3]
    refine div_pos ?_ (Complex.normSq_pos.2 (hden t ht))
    nlinarith [norm_nonneg (t * a)]
  have hcd : DifferentiableOn ℂ c (ball (0 : ℂ) (1 / ‖a‖)) := by
    refine DifferentiableOn.const_mul (DifferentiableOn.div (by fun_prop) (by fun_prop) hden) _
  have h1 := FalseVacuum.norm_one_le_of_im_nonpos (f := fun t => w (c t)) hR (hw.comp hcd fun t ht => hcim t ht) fun t ht => hs _ (hcim t ht)
  have h2 : c 1 = ζ := by
    have h3 : 1 - 1 * a ≠ 0 := hden 1 (by rw [mem_ball_zero_iff, norm_one]; exact hR)
    have h4 : (1 + 1 * a) / (1 - 1 * a) = -(Complex.I * ζ) := by
      rw [div_eq_iff h3, ha]
      field_simp
      linear_combination 2 * ζ * Complex.I_sq
    simp only [hc]; rw [h4]; linear_combination -ζ * Complex.I_sq
  have h3 : c 0 = Complex.I := by simp [hc]
  beta_reduce at h1
  rw [h2, h3] at h1
  refine h1.trans (le_of_eq ?_)
  have h4 : 1 - ‖a‖ ≠ 0 := (sub_pos.2 ha1).ne'
  have h5 : 1 / ‖a‖ - 1 ≠ 0 := (sub_pos.2 hR).ne'
  rw [hcay, mul_div_assoc]
  congr 1
  rw [div_eq_div_iff h5 h4]
  field_simp

end Harnack

/-! #### The derivative of the free energy with respect to the constant -/

section FirstBound

variable {g L : ℝ}

/-- `L⁻² d/dζ log Z_L(ζ)`. -/
noncomputable def wL (g L : ℝ) (ζ : ℂ) : ℂ := DZ g L ζ one2 / L ^ 2 / Z g L fun _ => ζ

lemma hasDerivAt_Z_const (g : ℝ) (hL : 0 < L) (ζ : ℂ) : HasDerivAt (fun ζ : ℂ => Z g L fun _ => ζ) (DZ g L ζ one2) ζ := by
  have h1 := hasDerivAt_DZ g hL ζ isBdd_one2
  have h2 : HasDerivAt (fun ε : ℂ => Z g L fun x => ζ + ε * (one2 x : ℂ)) (DZ g L ζ one2) (ζ - ζ) := by rwa [sub_self]
  have h3 := h2.comp_sub_const ζ ζ
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  beta_reduce
  congr 1; ext x; simp [one2]

lemma differentiableOn_wL (g : ℝ) (hL : 0 < L) {U : Set ℂ} (hU : ∀ ζ ∈ U, Z g L (fun _ => ζ) ≠ 0) : DifferentiableOn ℂ (wL g L) U := by
  have h1 := analyticOnNhd_Z_const g hL
  have h2 : (fun ζ => DZ g L ζ one2) = deriv fun ζ : ℂ => Z g L fun _ => ζ := funext fun ζ => (hasDerivAt_Z_const g hL ζ).deriv.symm
  intro ζ hζ
  have h3 : DifferentiableAt ℂ (fun ζ => DZ g L ζ one2) ζ := by rw [h2]; exact (h1.deriv ζ (mem_univ _)).differentiableAt
  exact ((h3.div_const _).div (h1 ζ (mem_univ _)).differentiableAt (hU ζ hζ)).differentiableWithinAt

lemma im_wL_nonpos (hg : 0 < g) (hL : 0 < L) {ζ : ℂ} (hζ : 0 < ζ.im) : (wL g L ζ).im ≤ 0 := by
  have h1 := im_deriv_nonpos hg hL (ζ := fun _ => ζ) measurable_const (B := ‖ζ‖) (fun _ => le_rfl) hζ (fun _ => le_rfl) isBdd_one2 fun _ => zero_le_one
  rw [(hasDerivAt_DZ g hL ζ isBdd_one2).deriv] at h1
  have h2 : wL g L ζ = (((L ^ 2)⁻¹ : ℝ) : ℂ) * (DZ g L ζ one2 / Z g L fun _ => ζ) := by rw [wL]; push_cast; ring
  rw [h2, Complex.im_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1

/-- The bound at the point `i` from Proposition 4 (a) (inequalities of Borel, Carathéodory and Cauchy). -/
lemma norm_wL_I_le (hL : 1 ≤ L) {K : ℝ} (hK : 0 ≤ K) (hne : ∀ ζ : ℂ, ‖ζ‖ ≤ 2 → Z g L (fun _ => ζ) ≠ 0) (hb : ∀ ζ : ℂ, ‖ζ‖ ≤ 2 → |Real.log ‖Z g L fun _ => ζ‖| ≤ K * L ^ 2) :
    ‖wL g L Complex.I‖ ≤ 4 * (2 * K + 1) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hL2 : (0 : ℝ) < L ^ 2 := by positivity
  have hball : ∀ z ∈ ball Complex.I 1, ‖z‖ ≤ 2 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - Complex.I) + Complex.I‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - Complex.I‖ + ‖Complex.I‖ := norm_add_le _ _
      _ ≤ 2 := by rw [Complex.norm_I]; linarith
  have hI : Complex.I ∈ ball Complex.I (1 : ℝ) := mem_ball_self one_pos
  have hI0 := hne _ (hball _ hI)
  have a1 : AnalyticOnNhd ℂ (fun ζ : ℂ => Z g L (fun _ => ζ) / Z g L fun _ => Complex.I) (ball Complex.I 1) := fun ζ _ =>
    (analyticOnNhd_Z_const g hL0 ζ (mem_univ _)).div (analyticAt_const (v := Z g L fun _ => Complex.I)) hI0
  obtain ⟨ℓ, l1, l2, l3⟩ := exists_analytic_log (E := ℂ) (U := ball Complex.I 1) (x₀ := Complex.I) (G := fun ζ : ℂ => Z g L (fun _ => ζ) / Z g L fun _ => Complex.I)
    isOpen_ball (convex_ball _ _) hI a1 (fun z hz => div_ne_zero (hne z (hball z hz)) hI0) (div_self hI0)
  set M : ℝ := (2 * K + 1) * L ^ 2 with hM
  have hM0 : 0 < M := by positivity
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, Complex.I + z ∈ ball Complex.I (1 : ℝ) := fun z hz => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball_zero_iff] at hz
  have d1 : DifferentiableOn ℂ (fun z => ℓ (Complex.I + z)) (ball 0 1) := fun z hz =>
    (((l1 _ (hmem z hz)).differentiableAt).comp z ((differentiableAt_const _).add differentiableAt_id)).differentiableWithinAt
  have hre : ∀ z ∈ ball (0 : ℂ) 1, (ℓ (Complex.I + z)).re ≤ M := fun z hz => by
    have h1 : Real.log ‖Complex.exp (ℓ (Complex.I + z))‖ = (ℓ (Complex.I + z)).re := by rw [Complex.norm_exp, Real.log_exp]
    have h2 := hne _ (hball _ (hmem z hz))
    rw [← h1, l2 _ (hmem z hz), norm_div, Real.log_div (norm_ne_zero_iff.2 h2) (norm_ne_zero_iff.2 hI0)]
    have h3 := (abs_le.1 (hb _ (hball _ (hmem z hz)))).2
    have h4 := (abs_le.1 (hb _ (hball _ hI))).1
    rw [hM]; nlinarith
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have h1 : ‖deriv (fun z => ℓ (Complex.I + z)) 0‖ ≤ 2 * M / (1 / 2) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) ⟨d1.mono (ball_subset_ball (by norm_num)), ?_⟩ fun z hz => ?_
    · rw [closure_ball (0 : ℂ) (by norm_num)]; exact (d1.mono hsub).continuousOn
    · have hz1 : ‖z‖ = 1 / 2 := mem_sphere_zero_iff_norm.1 hz
      have h2 := Complex.borelCaratheodory_zero hM0 d1 (fun x hx => hre x hx) one_pos (hsub (sphere_subset_closedBall hz)) (by rw [add_zero]; exact l3)
      rw [hz1] at h2
      refine h2.trans (le_of_eq ?_); ring
  have h2 : deriv (fun z => ℓ (Complex.I + z)) 0 = DZ g L Complex.I one2 / Z g L fun _ => Complex.I := by
    have h3 : HasDerivAt ℓ (deriv ℓ Complex.I) Complex.I := (l1 _ hI).differentiableAt.hasDerivAt
    have h4 : HasDerivAt (fun z => ℓ (Complex.I + z)) (deriv ℓ Complex.I) 0 := by
      have h5 : HasDerivAt ℓ (deriv ℓ Complex.I) (Complex.I + 0) := by rwa [add_zero]
      exact h5.comp_const_add Complex.I 0
    rw [h4.deriv]
    have h5 := h3.cexp
    have h6 : (fun z => Complex.exp (ℓ z)) =ᶠ[𝓝 Complex.I] fun ζ : ℂ => Z g L (fun _ => ζ) / Z g L fun _ => Complex.I := by
      filter_upwards [isOpen_ball.mem_nhds hI] with z hz using l2 z hz
    have h7 := h5.unique (((hasDerivAt_Z_const g hL0 Complex.I).div_const _).congr_of_eventuallyEq h6)
    rwa [l3, Complex.exp_zero, one_mul] at h7
  rw [h2] at h1
  have h3 : ‖wL g L Complex.I‖ = ‖DZ g L Complex.I one2 / Z g L fun _ => Complex.I‖ / L ^ 2 := by
    have h4 : wL g L Complex.I = (DZ g L Complex.I one2 / Z g L fun _ => Complex.I) / ((L ^ 2 : ℝ) : ℂ) := by rw [wL]; push_cast; ring
    rw [h4, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL2]
  rw [h3, div_le_iff₀ hL2]
  refine h1.trans (le_of_eq ?_)
  rw [hM]; ring

/-- The integral of a source over the torus is at most one. -/
lemma abs_integral_source_le {f : ℝ × ℝ → ℝ} (hf : IsSource f) (L : ℝ) : |∫ x in box L, f x| ≤ 1 := by
  obtain ⟨c, hc⟩ := hf.support
  set Q : Set (ℝ × ℝ) := Icc c.1 (c.1 + 1) ×ˢ Icc c.2 (c.2 + 1) with hQ
  have hQm : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQv : volume Q = 1 := by rw [hQ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; simp
  have h1 : ∫ x in box L, f x = ∫ x in box L ∩ Q, f x := by
    rw [← setIntegral_indicator hQm]
    congr 1; ext x
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]; by_contra h; exact hx (hc h)
  have h2 : volume (box L ∩ Q) ≤ 1 := (measure_mono inter_subset_right).trans hQv.le
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (h2.trans_lt ENNReal.one_lt_top) fun x _ => hf.abs_le x).trans ?_
  rw [one_mul]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

lemma IsSource.isBdd {f : ℝ × ℝ → ℝ} (hf : IsSource f) : IsBdd f := ⟨hf.measurable, 1, hf.abs_le⟩

end FirstBound

/-! #### Mixed derivatives depend analytically on `ζ` -/

section Param

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mixed derivatives at `ε = 0` of a function that is analytic in `(ζ, ε)` are analytic in `ζ`. -/
theorem analyticAt_mixed (l : List ι) : ∀ {F : ℂ × (ι → ℂ) → ℂ} {ζ₀ : ℂ}, AnalyticAt ℂ F (ζ₀, 0) → AnalyticAt ℂ (fun ζ => mixed l (fun ε => F (ζ, ε)) 0) ζ₀ := by
  induction l with
  | nil =>
    intro F ζ₀ hF
    exact AnalyticAt.comp (g := F) (f := fun ζ : ℂ => (ζ, (0 : ι → ℂ))) hF (analyticAt_id.prod analyticAt_const)
  | cons j l ih =>
    intro F ζ₀ hF
    -- the derivative in the direction of the source
    set F' : ℂ × (ι → ℂ) → ℂ := fun p => fderiv ℂ F p (0, Pi.single j 1) with hF'
    have h1 : AnalyticAt ℂ F' (ζ₀, 0) := (ContinuousLinearMap.analyticAt (ContinuousLinearMap.apply ℂ ℂ ((0, Pi.single j 1) : ℂ × (ι → ℂ))) _).comp hF.fderiv
    have h2 : ∀ᶠ p in 𝓝 ((ζ₀, 0) : ℂ × (ι → ℂ)), pd j (fun ε => F (p.1, ε)) p.2 = F' p := by
      filter_upwards [hF.eventually_analyticAt] with p hp
      have h3 : HasFDerivAt (fun ε : ι → ℂ => (p.1, ε)) (ContinuousLinearMap.inr ℂ ℂ (ι → ℂ)) p.2 := hasFDerivAt_prodMk_right p.1 p.2
      have h4 : HasFDerivAt F (fderiv ℂ F p) (p.1, p.2) := hp.differentiableAt.hasFDerivAt
      have h5 := (h4.comp p.2 h3).fderiv
      have h6 : pd j (fun ε => F (p.1, ε)) p.2 = fderiv ℂ (F ∘ fun ε : ι → ℂ => (p.1, ε)) p.2 (Pi.single j 1) := rfl
      rw [h6, h5]; simp [hF']
    refine (ih h1).congr ?_
    have h3 : ∀ᶠ ζ in 𝓝 ζ₀, ∀ᶠ ε in 𝓝 (0 : ι → ℂ), pd j (fun ε => F (ζ, ε)) ε = F' (ζ, ε) := by
      have h4 : ∀ᶠ p in 𝓝 ζ₀ ×ˢ 𝓝 (0 : ι → ℂ), pd j (fun ε => F (p.1, ε)) p.2 = F' p := by rwa [← nhds_prod_eq]
      exact h4.curry
    filter_upwards [h3] with ζ hζ
    exact (mixed_congr l (H := pd j fun ε => F (ζ, ε)) (H' := fun ε => F' (ζ, ε)) hζ).symm

/-- **The correlation functions are analytic in `ζ`** wherever `Z_L(ζ) ≠ 0`. -/
theorem analyticAt_mixed_logZ (g : ℝ) {L : ℝ} (hL : 0 < L) {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i, IsBdd (f i)) (l : List ι) {ζ₀ : ℂ} (h0 : Z g L (fun _ => ζ₀) ≠ 0) :
    AnalyticAt ℂ (fun ζ => mixed l (logZ g L f ζ) 0) ζ₀ := by
  set F : ℂ × (ι → ℂ) → ℂ := fun p => Complex.log (Z g L (srcFun f p.1 p.2) / Z g L fun _ => p.1) with hF
  have h1 : AnalyticAt ℂ F (ζ₀, 0) := by
    have h2 := analyticOnNhd_Z_srcFun g hL hf (ζ₀, 0) (mem_univ _)
    have h3 : AnalyticAt ℂ (fun p : ℂ × (ι → ℂ) => Z g L fun _ => p.1) (ζ₀, 0) :=
      AnalyticAt.comp (g := fun ζ : ℂ => Z g L fun _ => ζ) (f := fun p : ℂ × (ι → ℂ) => p.1) (analyticOnNhd_Z_const g hL ζ₀ (mem_univ _)) analyticAt_fst
    refine (h2.div h3 h0).clog ?_
    change Z g L (srcFun f ζ₀ 0) / (Z g L fun _ => ζ₀) ∈ Complex.slitPlane
    rw [srcFun_zero, div_self h0]; exact Complex.one_mem_slitPlane
  exact analyticAt_mixed l h1

end Param

end TorusField

/-! ### Theorem 3 (d) for sources with values in `[0, 1]` -/

open FalseVacuum (pd mixed srcBall isOpen_srcBall analytic_pd hasDerivAt_line halfPlaneAndDisc isOpen_halfPlaneAndDisc isPreconnected_halfPlaneAndDisc)

set_option linter.style.longLine false

namespace TorusField

section Positive

/-- `n` sources with values in `[0, 1]`. -/
def PosSources (n : ℕ) : Type := {f : Fin n → ℝ × ℝ → ℝ // (∀ i, IsSource (f i)) ∧ ∀ i x, 0 ≤ f i x}

/-- `Γ_L(ζ, ε)` in the form of the theorem on the decay: the analytic logarithm for `Im ζ > 0`, the principal branch otherwise; zero if the supports do not lie in `(-L/4, L/4]²`. -/
noncomputable def GamL (g : ℝ) {n : ℕ} (L : ℝ) (q : PosSources n) (ζ : ℂ) : (Fin n → ℂ) → ℂ := by
  classical
  exact if ∀ i, Function.support (q.1 i) ⊆ box (L / 2) then (if 0 < ζ.im then gam q.1 g L ζ else logZ g L q.1 ζ) else 0

lemma pd_zero_fun {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) : pd j (0 : (ι → ℂ) → ℂ) = 0 := by
  ext ε
  have h1 : pd j (0 : (ι → ℂ) → ℂ) ε = fderiv ℂ (fun _ : ι → ℂ => (0 : ℂ)) ε (Pi.single j 1) := rfl
  rw [h1, fderiv_fun_const]; rfl

lemma mixed_zero_fun {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List ι) : mixed l (0 : (ι → ℂ) → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [mixed, pd_zero_fun, ih]

variable {g L : ℝ} {n : ℕ}

lemma mixed_GamL (hg : 0 < g) (hL : 0 < L) (q : PosSources n) (hq : ∀ i, Function.support (q.1 i) ⊆ box (L / 2)) (l : List (Fin n)) (ζ : ℂ) :
    mixed l (GamL g L q ζ) 0 = mixed l (logZ g L q.1 ζ) 0 := by
  rw [GamL, ite_eq_left hq]
  by_cases h : 0 < ζ.im
  · rw [ite_eq_left h]; exact mixed_gam hg hL (fun i => (q.2.1 i).isBdd) (fun i => (q.2.1 i).abs_le) h l
  · rw [ite_eq_right h]

lemma GamL_of_not {q : PosSources n} (hq : ¬ ∀ i, Function.support (q.1 i) ⊆ box (L / 2)) (ζ : ℂ) : GamL g L q ζ = 0 := by rw [GamL, ite_eq_right hq]

lemma srcDiam_nonneg {ι : Type*} (f : ι → ℝ × ℝ → ℝ) : 0 ≤ srcDiam f := diam_nonneg

/-- The supports lie in the square `(-L/4, L/4]²` for large `L`. -/
lemma eventually_support_subset {ι : Type*} [Finite ι] {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i, IsSource (f i)) : ∀ᶠ L : ℝ in atTop, ∀ i, Function.support (f i) ⊆ box (L / 2) := by
  refine eventually_all.2 fun i => ?_
  obtain ⟨c, hc⟩ := (hf i).support
  filter_upwards [eventually_gt_atTop (4 * (|c.1| + |c.2| + 1))] with L hL x hx
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc hx
  have h5 := abs_le.1 (le_refl |c.1|)
  have h6 := abs_le.1 (le_refl |c.2|)
  have h7 := abs_nonneg c.1
  have h8 := abs_nonneg c.2
  exact ⟨⟨by linarith [h5.1], by linarith [h5.2]⟩, ⟨by linarith [h6.1], by linarith [h6.2]⟩⟩

/-- **Theorem 3 (d) for sources with values in `[0, 1]`**, from Proposition 4. For every compact set `K` in the union of the half-plane `Im ζ > 0` and the disc `|ζ| < 1` there is a rate `μ > 0`, the same
for all numbers of sources, such that the truncated correlation functions converge for `L → ∞`, locally uniformly in `ζ`, to an analytic function, and they and their limits are at most
`C exp (-μ R)` for `ζ ∈ K`. -/
theorem trunc_pos {g₀ : ℝ} (h : WeakCoupling g₀) (h' : WeakSources g₀) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ halfPlaneAndDisc) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ n : ℕ, ∃ C L₀ : ℝ, ∀ f : Fin (n + 1) → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → (∀ i x, 0 ≤ f i x) →
      ∃ T : ℂ → ℂ, DifferentiableOn ℂ T halfPlaneAndDisc ∧ TendstoLocallyUniformlyOn (fun L ζ => trunc g₀ L f ζ) T atTop halfPlaneAndDisc ∧
        (∀ L, L₀ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) → ∀ ζ ∈ K, ‖trunc g₀ L f ζ‖ ≤ C * Real.exp (-(μ * srcDiam f))) ∧
        ∀ ζ ∈ K, ‖T ζ‖ ≤ C * Real.exp (-(μ * srcDiam f)) := by
  obtain ⟨ω, hω0, -, hω⟩ := FalseVacuum.correlations_decay hK hKU
  obtain ⟨m₀, hm₀, hdec⟩ := h'.decay
  have hg := h.pos
  -- the constants of Proposition 4 (a)
  obtain ⟨K₁, hK₁⟩ := h.bound
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (h.nonzero g₀ hg le_rfl)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 (hK₁ g₀ hg le_rfl)
  refine ⟨m₀ * ω, mul_pos hm₀ hω0, fun n => ?_⟩
  obtain ⟨Kn, Ln, hKn⟩ := hdec (n + 1)
  set L₀ : ℝ := max (max L₁ L₂) (max Ln 1) with hL₀
  have e1 : ∀ L, L₀ ≤ L → L₁ ≤ L := fun L hL => ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have e2 : ∀ L, L₀ ≤ L → L₂ ≤ L := fun L hL => ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have e3 : ∀ L, L₀ ≤ L → Ln ≤ L := fun L hL => ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have e4 : ∀ L, L₀ ≤ L → 1 ≤ L := fun L hL => ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have pos : ∀ L, L₀ ≤ L → 0 < L := fun L hL => one_pos.trans_le (e4 L hL)
  have hne : ∀ L, L₀ ≤ L → ∀ ζ : ℂ, ‖ζ‖ ≤ 2 → Z g₀ L (fun _ => ζ) ≠ 0 := fun L hL => hL₁ L (e1 L hL)
  have hneU : ∀ L, L₀ ≤ L → ∀ ζ ∈ halfPlaneAndDisc, Z g₀ L (fun _ => ζ) ≠ 0 := fun L hL ζ hζ => by
    rcases hζ with h1 | h1
    · exact Z_ne_zero hg (pos L hL) measurable_const (B := ‖ζ‖) (fun _ => le_rfl) h1 fun _ => le_rfl
    · exact hne L hL ζ (h1.le.trans one_le_two)
  -- the first derivatives
  set K₂ : ℝ := max (K₁ * g₀) 0 with hK₂
  have hwI : ∀ L, L₀ ≤ L → ‖wL g₀ L Complex.I‖ ≤ 4 * (2 * K₂ + 1) := fun L hL =>
    norm_wL_I_le (e4 L hL) (le_max_right _ _) (hne L hL) fun ζ hζ => (hL₂ L (e2 L hL) ζ hζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hl : List.finRange (n + 1) = 0 :: (List.finRange n).map Fin.succ := List.finRange_succ
  -- analytic
  have a1 : ∀ (L : ℝ) (q : PosSources (n + 1)) (ζ : ℂ), L₀ ≤ L → 0 < ζ.im → AnalyticOnNhd ℂ (GamL g₀ L q ζ) (srcBall ζ.im) := by
    intro L q ζ hL hζ
    by_cases hs : ∀ i, Function.support (q.1 i) ⊆ box (L / 2)
    · have h1 : GamL g₀ L q ζ = gam q.1 g₀ L ζ := by rw [GamL, ite_eq_left hs, ite_eq_left hζ]
      rw [h1]; exact (gam_spec hg (pos L hL) (fun i => (q.2.1 i).isBdd) (fun i => (q.2.1 i).abs_le) hζ).1
    · rw [GamL_of_not hs]; exact fun _ _ => analyticAt_const
  -- sign
  have a2 : ∀ (L : ℝ) (q : PosSources (n + 1)) (ζ : ℂ), L₀ ≤ L → 0 < ζ.im → ∀ ε ∈ srcBall ζ.im, ∀ i, (pd i (GamL g₀ L q ζ) ε).im ≤ 0 := by
    intro L q ζ hL hζ ε hε i
    by_cases hs : ∀ i, Function.support (q.1 i) ⊆ box (L / 2)
    · have h1 : GamL g₀ L q ζ = gam q.1 g₀ L ζ := by rw [GamL, ite_eq_left hs, ite_eq_left hζ]
      rw [h1]; exact im_pd_gam_nonpos hg (pos L hL) (fun i => (q.2.1 i).isBdd) (fun i => (q.2.1 i).abs_le) hζ q.2.2 i hε
    · rw [GamL_of_not hs, pd_zero_fun]; simp
  -- first derivatives
  have a3 : ∀ K' : Set ℂ, IsCompact K' → (∀ ζ ∈ K', 0 < ζ.im) → ∃ B, ∀ (L : ℝ) (q : PosSources (n + 1)), L₀ ≤ L → ∀ ζ ∈ K', ‖pd 0 (GamL g₀ L q ζ) 0‖ ≤ B := by
    intro K' hK' hK'im
    obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn (continuousOn_cay.mono fun ζ hζ => hK'im ζ hζ)
    refine ⟨4 * (2 * K₂ + 1) * max M 0, fun L q hL ζ hζ => ?_⟩
    have hB0 : 0 ≤ 4 * (2 * K₂ + 1) := by have : 0 ≤ K₂ := le_max_right _ _; linarith
    by_cases hs : ∀ i, Function.support (q.1 i) ⊆ box (L / 2)
    · have h1 : GamL g₀ L q ζ = gam q.1 g₀ L ζ := by rw [GamL, ite_eq_left hs, ite_eq_left (hK'im ζ hζ)]
      rw [h1, pd_gam_zero hg (pos L hL) (fun i => (q.2.1 i).isBdd) (fun i => (q.2.1 i).abs_le) (hK'im ζ hζ) 0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 := norm_le_of_im_nonpos (w := wL g₀ L) (differentiableOn_wL g₀ (pos L hL) fun ζ hζ => hneU L hL ζ (Or.inl hζ)) (fun ζ hζ => im_wL_nonpos hg (pos L hL) hζ) (hK'im ζ hζ)
      have h3 : cay ζ ≤ max M 0 := (le_abs_self _).trans ((hM ζ hζ).trans (le_max_left _ _))
      calc |∫ x in box L, q.1 0 x| * ‖DZ g₀ L ζ one2 / (L : ℂ) ^ 2 / Z g₀ L fun _ => ζ‖ ≤ 1 * ‖wL g₀ L ζ‖ := mul_le_mul_of_nonneg_right (abs_integral_source_le (q.2.1 0) L) (norm_nonneg _)
        _ ≤ ‖wL g₀ L Complex.I‖ * cay ζ := by rw [one_mul]; exact h2
        _ ≤ ‖wL g₀ L Complex.I‖ * max M 0 := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ ≤ 4 * (2 * K₂ + 1) * max M 0 := mul_le_mul_of_nonneg_right (hwI L hL) (le_max_right _ _)
    · rw [GamL_of_not hs, pd_zero_fun]
      simp only [Pi.zero_apply, norm_zero]
      exact mul_nonneg hB0 (le_max_right _ _)
  -- analytic in `ζ`
  have a4 : ∀ (L : ℝ) (q : PosSources (n + 1)), L₀ ≤ L → DifferentiableOn ℂ (fun ζ => mixed (0 :: (List.finRange n).map Fin.succ) (GamL g₀ L q ζ) 0) halfPlaneAndDisc := by
    intro L q hL
    by_cases hs : ∀ i, Function.support (q.1 i) ⊆ box (L / 2)
    · have h1 : (fun ζ => mixed (0 :: (List.finRange n).map Fin.succ) (GamL g₀ L q ζ) 0) = fun ζ => mixed (0 :: (List.finRange n).map Fin.succ) (logZ g₀ L q.1 ζ) 0 :=
        funext fun ζ => mixed_GamL hg (pos L hL) q hs _ ζ
      rw [h1]
      exact fun ζ hζ => (analyticAt_mixed_logZ g₀ (pos L hL) (fun i => (q.2.1 i).isBdd) _ (hneU L hL ζ hζ)).differentiableAt.differentiableWithinAt
    · have h1 : (fun ζ => mixed (0 :: (List.finRange n).map Fin.succ) (GamL g₀ L q ζ) 0) = fun _ => 0 := funext fun ζ => by rw [GamL_of_not hs, mixed_zero_fun]; rfl
      rw [h1]; exact differentiableOn_const _
  -- decay in the disc
  have a5 : ∀ (L : ℝ) (q : PosSources (n + 1)), L₀ ≤ L → ∀ ζ : ℂ, ‖ζ‖ < 1 → ‖mixed (0 :: (List.finRange n).map Fin.succ) (GamL g₀ L q ζ) 0‖ ≤ max Kn 0 * Real.exp (-(m₀ * srcDiam q.1)) := by
    intro L q hL ζ hζ
    by_cases hs : ∀ i, Function.support (q.1 i) ⊆ box (L / 2)
    · rw [mixed_GamL hg (pos L hL) q hs, ← hl]
      refine (hKn L (e3 L hL) q.1 q.2.1 hs ζ hζ.le).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · rw [GamL_of_not hs, mixed_zero_fun]
      simp only [Pi.zero_apply, norm_zero]
      exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  -- convergence at real points
  have a6 : ∀ (q : PosSources (n + 1)) (x : ℝ), 0 < x → x < 1 → ∃ a, Tendsto (fun L => mixed (0 :: (List.finRange n).map Fin.succ) (GamL g₀ L q x) 0) atTop (𝓝 a) := by
    intro q x hx0 hx1
    obtain ⟨a, ha⟩ := h'.conv (n + 1) q.1 q.2.1 x (by rw [abs_of_pos hx0]; exact hx1.le)
    refine ⟨a, ha.congr' ?_⟩
    filter_upwards [eventually_ge_atTop L₀, eventually_support_subset q.2.1] with L hL hs
    rw [mixed_GamL hg (pos L hL) q hs, trunc, hl]
  obtain ⟨T, C₀, h1, h2, h3⟩ := hω (Q := PosSources (n + 1)) (ι := Fin (n + 1)) (fun L q ζ => GamL g₀ L q ζ) (fun q => srcDiam q.1) 0 ((List.finRange n).map Fin.succ) L₀ (max Kn 0) m₀
    (fun q => srcDiam_nonneg _) hm₀ a1 a2 a3 a4 a5 a6
  refine ⟨C₀, L₀, fun f hf hf0 => ?_⟩
  set q : PosSources (n + 1) := ⟨f, hf, hf0⟩ with hq
  have key : ∀ L, L₀ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) → ∀ ζ, mixed (0 :: (List.finRange n).map Fin.succ) (GamL g₀ L q ζ) 0 = trunc g₀ L f ζ := fun L hL hs ζ => by
    rw [mixed_GamL hg (pos L hL) q hs, trunc, hl]
  refine ⟨T q, (h1 q).1, ?_, fun L hL hs ζ hζ => ?_, fun ζ hζ => h3 q ζ hζ⟩
  · intro u hu x hx
    obtain ⟨t, ht, h4⟩ := (h1 q).2 u hu x hx
    refine ⟨t, ht, ?_⟩
    filter_upwards [h4, eventually_ge_atTop L₀, eventually_support_subset hf] with L h5 hL hs y hy
    have h6 := h5 y hy
    beta_reduce at h6
    rwa [key L hL hs y] at h6
  · rw [← key L hL hs ζ]; exact h2 L q hL ζ hζ

end Positive

end TorusField

/-! ### Mixed derivatives under linear changes of the sources -/

open FalseVacuum (pd mixed srcBall isOpen_srcBall halfPlaneAndDisc isOpen_halfPlaneAndDisc isPreconnected_halfPlaneAndDisc vitali_domain)

set_option linter.style.longLine false

namespace TorusField

section MixedRules

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F G : (ι → ℂ) → ℂ} {ε : ι → ℂ}

lemma analyticAt_pd (hF : AnalyticAt ℂ F ε) (j : ι) : AnalyticAt ℂ (pd j F) ε := by
  have h1 := hF.fderiv
  have h2 : AnalyticAt ℂ (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : ι → ℂ)) (fderiv ℂ F ε) := ContinuousLinearMap.analyticAt _ _
  exact h2.comp h1

lemma pd_add (hF : AnalyticAt ℂ F ε) (hG : AnalyticAt ℂ G ε) (j : ι) : pd j (fun ε => F ε + G ε) ε = pd j F ε + pd j G ε := by
  have h1 : pd j (fun ε => F ε + G ε) ε = fderiv ℂ (fun ε => F ε + G ε) ε (Pi.single j 1) := rfl
  rw [h1, fderiv_fun_add hF.differentiableAt hG.differentiableAt]; rfl

lemma pd_const_mul (hF : AnalyticAt ℂ F ε) (c : ℂ) (j : ι) : pd j (fun ε => c * F ε) ε = c * pd j F ε := by
  have h1 : pd j (fun ε => c * F ε) ε = fderiv ℂ (fun ε => c * F ε) ε (Pi.single j 1) := rfl
  rw [h1, fderiv_const_mul hF.differentiableAt]; rfl

lemma pd_mul (hF : AnalyticAt ℂ F ε) (hG : AnalyticAt ℂ G ε) (j : ι) : pd j (fun ε => F ε * G ε) ε = pd j F ε * G ε + F ε * pd j G ε := by
  have h1 : pd j (fun ε => F ε * G ε) ε = fderiv ℂ (fun ε => F ε * G ε) ε (Pi.single j 1) := rfl
  rw [h1, fderiv_fun_mul hF.differentiableAt hG.differentiableAt]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [show pd j F ε = fderiv ℂ F ε (Pi.single j 1) from rfl, show pd j G ε = fderiv ℂ G ε (Pi.single j 1) from rfl]; ring

lemma mixed_add (l : List ι) : ∀ {F G : (ι → ℂ) → ℂ} {ε : ι → ℂ}, AnalyticAt ℂ F ε → AnalyticAt ℂ G ε → mixed l (fun ε => F ε + G ε) ε = mixed l F ε + mixed l G ε := by
  induction l with
  | nil => intro F G ε _ _; rfl
  | cons j l ih =>
    intro F G ε hF hG
    rw [show mixed (j :: l) (fun ε => F ε + G ε) ε = mixed l (pd j fun ε => F ε + G ε) ε from rfl, mixed_congr l (H' := fun ε => pd j F ε + pd j G ε), ih (analyticAt_pd hF j) (analyticAt_pd hG j)]
    · rfl
    · filter_upwards [hF.eventually_analyticAt, hG.eventually_analyticAt] with x h1 h2 using pd_add h1 h2 j

lemma mixed_const_mul (l : List ι) (c : ℂ) : ∀ {F : (ι → ℂ) → ℂ} {ε : ι → ℂ}, AnalyticAt ℂ F ε → mixed l (fun ε => c * F ε) ε = c * mixed l F ε := by
  induction l with
  | nil => intro F ε _; rfl
  | cons j l ih =>
    intro F ε hF
    rw [show mixed (j :: l) (fun ε => c * F ε) ε = mixed l (pd j fun ε => c * F ε) ε from rfl, mixed_congr l (H' := fun ε => c * pd j F ε), ih (analyticAt_pd hF j)]
    · rfl
    · filter_upwards [hF.eventually_analyticAt] with x h1 using pd_const_mul h1 c j

lemma mixed_zero' (l : List ι) (ε : ι → ℂ) : mixed l (fun _ : ι → ℂ => (0 : ℂ)) ε = 0 := congrFun (mixed_zero_fun l) ε

lemma mixed_sum {κ : Type*} (l : List ι) (s : Finset κ) {F : κ → (ι → ℂ) → ℂ} {ε : ι → ℂ} (hF : ∀ k ∈ s, AnalyticAt ℂ (F k) ε) :
    mixed l (fun ε => ∑ k ∈ s, F k ε) ε = ∑ k ∈ s, mixed l (F k) ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact mixed_zero' l ε
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [mixed_add l (hF k (Finset.mem_insert_self _ _)) (Finset.analyticAt_fun_sum _ fun j hj => hF j (Finset.mem_insert_of_mem hj)), ih fun j hj => hF j (Finset.mem_insert_of_mem hj)]

end MixedRules

section LinearMaps

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The linear map `ε ↦ (∑_i a_ik ε_i)_k` between strengths of sources. -/
noncomputable def linMap (a : ι → κ → ℂ) : (ι → ℂ) →L[ℂ] (κ → ℂ) := ContinuousLinearMap.pi fun k => ∑ i, a i k • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma linMap_apply (a : ι → κ → ℂ) (ε : ι → ℂ) (k : κ) : linMap a ε k = ∑ i, a i k * ε i := by
  rw [linMap, ContinuousLinearMap.pi_apply, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

lemma linMap_single (a : ι → κ → ℂ) (i : ι) : linMap a (Pi.single i 1) = ∑ k, a i k • (Pi.single k (1 : ℂ) : κ → ℂ) := by
  ext k
  rw [linMap_apply, Finset.sum_apply, Finset.sum_eq_single i, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne' hj]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

lemma pd_comp_linMap (a : ι → κ → ℂ) {F : (κ → ℂ) → ℂ} {ε : ι → ℂ} (hF : AnalyticAt ℂ F (linMap a ε)) (i : ι) : pd i (F ∘ linMap a) ε = ∑ k, a i k * pd k F (linMap a ε) := by
  have h1 : pd i (F ∘ linMap a) ε = fderiv ℂ (F ∘ linMap a) ε (Pi.single i 1) := rfl
  rw [h1, (hF.differentiableAt.hasFDerivAt.comp ε (linMap a).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, linMap_single, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]; rfl

/-- One derivative of a function of linear combinations of the sources. -/
lemma mixed_cons_comp_linMap (a : ι → κ → ℂ) {F : (κ → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (i : ι) (l : List ι) :
    mixed (i :: l) (F ∘ linMap a) 0 = ∑ k, a i k * mixed l (pd k F ∘ linMap a) 0 := by
  have h0 : linMap a (0 : ι → ℂ) = 0 := map_zero _
  have hF' : AnalyticAt ℂ F (linMap a 0) := by rwa [h0]
  have hA : ∀ k, AnalyticAt ℂ (pd k F ∘ linMap a) 0 := fun k => (analyticAt_pd hF' k).comp ((linMap a).analyticAt 0)
  rw [show mixed (i :: l) (F ∘ linMap a) 0 = mixed l (pd i (F ∘ linMap a)) 0 from rfl, mixed_congr l (H' := fun ε => ∑ k, a i k * (pd k F ∘ linMap a) ε),
    mixed_sum l Finset.univ (F := fun k ε => a i k * (pd k F ∘ linMap a) ε) fun k _ => analyticAt_const.mul (hA k)]
  · exact Finset.sum_congr rfl fun k _ => mixed_const_mul l _ (hA k)
  · filter_upwards [(linMap a).continuous.continuousAt.eventually hF'.eventually_analyticAt] with x hx using pd_comp_linMap a hx i

/-- **Bound of a mixed derivative after a linear change of the sources.** -/
lemma norm_mixed_comp_le {a : ι → κ → ℂ} {c : ℝ} (hc : ∀ i, ∑ k, ‖a i k‖ ≤ c) (l : List ι) : ∀ {F : (κ → ℂ) → ℂ}, AnalyticAt ℂ F 0 → ∀ {M : ℝ}, 0 ≤ M →
    (∀ m : List κ, List.Forall₂ (fun i k => a i k ≠ 0) l m → ‖mixed m F 0‖ ≤ M) → ‖mixed l (F ∘ linMap a) 0‖ ≤ c ^ l.length * M := by
  induction l with
  | nil =>
    intro F _ M _ h
    have h1 := h [] List.Forall₂.nil
    have h2 : mixed ([] : List ι) (F ∘ linMap a) 0 = mixed ([] : List κ) F 0 := by change F (linMap a 0) = F 0; rw [map_zero]
    rw [h2]; simpa using h1
  | cons i l ih =>
    intro F hF M hM h
    rw [mixed_cons_comp_linMap a hF]
    have hc0 : 0 ≤ c := (Finset.sum_nonneg fun k _ => norm_nonneg _).trans (hc i)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖a i k * mixed l (pd k F ∘ linMap a) 0‖ ≤ ∑ k, ‖a i k‖ * (c ^ l.length * M) := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          by_cases hk : a i k = 0
          · rw [hk, norm_zero, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (ih (analyticAt_pd hF k) hM fun m hm => h (k :: m) (List.Forall₂.cons hk hm)) (norm_nonneg _)
      _ = (∑ k, ‖a i k‖) * (c ^ l.length * M) := (Finset.sum_mul _ _ _).symm
      _ ≤ c * (c ^ l.length * M) := mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _ = c ^ (i :: l).length * M := by rw [List.length_cons, pow_succ]; ring

/-- Renaming the sources. -/
lemma mixed_comp_reindex (r : ι → κ) (l : List ι) : ∀ {F : (κ → ℂ) → ℂ}, AnalyticAt ℂ F 0 → mixed l (F ∘ linMap fun i k => if k = r i then 1 else 0) 0 = mixed (l.map r) F 0 := by
  induction l with
  | nil => intro F _; change F (linMap _ 0) = F 0; rw [map_zero]
  | cons i l ih =>
    intro F hF
    rw [mixed_cons_comp_linMap _ hF, Finset.sum_eq_single (r i)]
    · rw [ite_eq_left rfl, one_mul, ih (analyticAt_pd hF _)]; rfl
    · intro k _ hk; rw [ite_eq_right hk, zero_mul]
    · simp

variable {g L : ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
/-- Linear combinations of sources. -/
lemma srcFun_linMap {f : ι → ℝ × ℝ → ℝ} {h : κ → ℝ × ℝ → ℝ} {a : ι → κ → ℂ} (hfh : ∀ i x, (f i x : ℂ) = ∑ k, a i k * (h k x : ℂ)) (ζ : ℂ) (ε : ι → ℂ) :
    srcFun f ζ ε = srcFun h ζ (linMap a ε) := by
  ext x
  simp only [srcFun, hfh, linMap_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] [DecidableEq κ] in
lemma logZ_linMap {f : ι → ℝ × ℝ → ℝ} {h : κ → ℝ × ℝ → ℝ} {a : ι → κ → ℂ} (hfh : ∀ i x, (f i x : ℂ) = ∑ k, a i k * (h k x : ℂ)) (ζ : ℂ) :
    logZ g L f ζ = logZ g L h ζ ∘ linMap a := by
  ext ε; simp only [logZ, Function.comp_apply, srcFun_linMap hfh]

omit [DecidableEq κ] in
lemma analyticAt_logZ (g : ℝ) (hL : 0 < L) {h : κ → ℝ × ℝ → ℝ} (hh : ∀ k, IsBdd (h k)) {ζ : ℂ} (h0 : Z g L (fun _ => ζ) ≠ 0) : AnalyticAt ℂ (logZ g L h ζ) 0 := by
  have h1 := analyticOnNhd_Z_src g hL hh ζ 0 (mem_univ _)
  refine (h1.div (analyticAt_const (v := Z g L fun _ => ζ)) h0).clog ?_
  change Z g L (srcFun h ζ 0) / (Z g L fun _ => ζ) ∈ Complex.slitPlane
  rw [srcFun_zero, div_self h0]; exact Complex.one_mem_slitPlane

/-- **Mixed derivatives with repetitions are truncated functions of the list of the sources.** -/
theorem mixed_logZ_eq_trunc (g : ℝ) (hL : 0 < L) {h : κ → ℝ × ℝ → ℝ} (hh : ∀ k, IsBdd (h k)) {ζ : ℂ} (h0 : Z g L (fun _ => ζ) ≠ 0) {n : ℕ} (m : List κ) (hm : m.length = n) :
    mixed m (logZ g L h ζ) 0 = trunc g L (fun j : Fin n => h (m.get (Fin.cast hm.symm j))) ζ := by
  subst hm
  have h1 := mixed_comp_reindex (fun j : Fin m.length => m.get j) (List.finRange m.length) (analyticAt_logZ g hL hh h0)
  have h2 : (List.finRange m.length).map (fun j : Fin m.length => m.get j) = m := List.map_get_finRange m
  rw [h2] at h1
  rw [← h1, trunc, logZ_linMap (f := fun j : Fin m.length => h (m.get (Fin.cast rfl j))) (h := h) (a := fun i k => if k = m.get i then 1 else 0)]
  intro i x
  simp

end LinearMaps

end TorusField

/-! ### Signed sources and bounded functions of bounded support -/

set_option linter.style.longLine false

namespace TorusField

/-! #### Families of functions of `ζ` that converge for `L → ∞` -/

section GoodFamilies

/-- A family of functions on `{Im ζ > 0} ∪ {|ζ| < 1}`, analytic for large `L`, bounded on compact sets, and convergent at every point for `L → ∞`. -/
structure Good (F : ℝ → ℂ → ℂ) : Prop where
  conv : ∀ ζ ∈ halfPlaneAndDisc, ∃ a, Tendsto (fun L => F L ζ) atTop (𝓝 a)
  bdd : ∀ K ⊆ halfPlaneAndDisc, IsCompact K → ∃ M, ∀ᶠ L in atTop, ∀ ζ ∈ K, ‖F L ζ‖ ≤ M
  diff : ∀ᶠ L in atTop, DifferentiableOn ℂ (F L) halfPlaneAndDisc

variable {F G : ℝ → ℂ → ℂ}

lemma Good.congr (hF : Good F) (h : ∀ᶠ L in atTop, ∀ ζ ∈ halfPlaneAndDisc, F L ζ = G L ζ) : Good G where
  conv ζ hζ := by
    obtain ⟨a, ha⟩ := hF.conv ζ hζ
    exact ⟨a, ha.congr' (by filter_upwards [h] with L hL using hL ζ hζ)⟩
  bdd K hK hKc := by
    obtain ⟨M, hM⟩ := hF.bdd K hK hKc
    exact ⟨M, by filter_upwards [hM, h] with L h1 h2 ζ hζ; rw [← h2 ζ (hK hζ)]; exact h1 ζ hζ⟩
  diff := by filter_upwards [hF.diff, h] with L h1 h2 using h1.congr fun ζ hζ => (h2 ζ hζ).symm

lemma good_const (c : ℂ) : Good fun _ _ => c where
  conv _ _ := ⟨c, tendsto_const_nhds⟩
  bdd _ _ _ := ⟨‖c‖, Eventually.of_forall fun _ _ _ => le_rfl⟩
  diff := Eventually.of_forall fun _ => differentiableOn_const _

lemma Good.add (hF : Good F) (hG : Good G) : Good fun L ζ => F L ζ + G L ζ where
  conv ζ hζ := by
    obtain ⟨a, ha⟩ := hF.conv ζ hζ
    obtain ⟨b, hb⟩ := hG.conv ζ hζ
    exact ⟨a + b, ha.add hb⟩
  bdd K hK hKc := by
    obtain ⟨M, hM⟩ := hF.bdd K hK hKc
    obtain ⟨M', hM'⟩ := hG.bdd K hK hKc
    exact ⟨M + M', by filter_upwards [hM, hM'] with L h1 h2 ζ hζ using (norm_add_le _ _).trans (add_le_add (h1 ζ hζ) (h2 ζ hζ))⟩
  diff := by filter_upwards [hF.diff, hG.diff] with L h1 h2 using h1.add h2

lemma Good.mul (hF : Good F) (hG : Good G) : Good fun L ζ => F L ζ * G L ζ where
  conv ζ hζ := by
    obtain ⟨a, ha⟩ := hF.conv ζ hζ
    obtain ⟨b, hb⟩ := hG.conv ζ hζ
    exact ⟨a * b, ha.mul hb⟩
  bdd K hK hKc := by
    obtain ⟨M, hM⟩ := hF.bdd K hK hKc
    obtain ⟨M', hM'⟩ := hG.bdd K hK hKc
    refine ⟨max M 0 * max M' 0, ?_⟩
    filter_upwards [hM, hM'] with L h1 h2 ζ hζ
    rw [norm_mul]
    exact mul_le_mul ((h1 ζ hζ).trans (le_max_left _ _)) ((h2 ζ hζ).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  diff := by filter_upwards [hF.diff, hG.diff] with L h1 h2 using h1.mul h2

lemma Good.const_mul (hF : Good F) (c : ℂ) : Good fun L ζ => c * F L ζ := (good_const c).mul hF

lemma good_sum {κ : Type*} (s : Finset κ) {F : κ → ℝ → ℂ → ℂ} (hF : ∀ k ∈ s, Good (F k)) : Good fun L ζ => ∑ k ∈ s, F k L ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_const 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hF k (Finset.mem_insert_self _ _)).add (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-- Such a family converges locally uniformly to an analytic function (theorem of Vitali). -/
theorem Good.exists_limit (hF : Good F) : ∃ T : ℂ → ℂ, DifferentiableOn ℂ T halfPlaneAndDisc ∧ TendstoLocallyUniformlyOn F T atTop halfPlaneAndDisc := by
  have hdisc : ball (0 : ℂ) 1 ⊆ halfPlaneAndDisc := fun ζ hζ => Or.inr (mem_ball_zero_iff.1 hζ)
  refine vitali_domain (l := (atTop : Filter ℝ)) isOpen_halfPlaneAndDisc isPreconnected_halfPlaneAndDisc hF.diff hF.bdd (c := 0) one_pos (hdisc (mem_ball_self one_pos)) fun t ht0 ht => ?_
  rw [zero_add]
  exact hF.conv t (hdisc (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht))

end GoodFamilies

section GoodMixed

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Convergence is preserved by linear changes of the sources. -/
lemma good_mixed_comp (a : ι → κ → ℂ) (l : List ι) : ∀ {F : ℝ → ℂ → (κ → ℂ) → ℂ}, (∀ᶠ L in atTop, ∀ ζ ∈ halfPlaneAndDisc, AnalyticAt ℂ (F L ζ) 0) →
    (∀ m : List κ, m.length = l.length → Good fun L ζ => mixed m (F L ζ) 0) → Good fun L ζ => mixed l (F L ζ ∘ linMap a) 0 := by
  induction l with
  | nil =>
    intro F _ h
    refine (h [] rfl).congr (Eventually.of_forall fun L ζ _ => ?_)
    change F L ζ 0 = F L ζ (linMap a 0); rw [map_zero]
  | cons i l ih =>
    intro F hF h
    have h1 : Good fun L ζ => ∑ k, a i k * mixed l (pd k (F L ζ) ∘ linMap a) 0 := good_sum _ fun k _ =>
      Good.const_mul (ih (F := fun L ζ => pd k (F L ζ)) (by filter_upwards [hF] with L hL ζ hζ using analyticAt_pd (hL ζ hζ) k) fun m hm => h (k :: m) (by simp [hm])) _
    refine h1.congr ?_
    filter_upwards [hF] with L hL ζ hζ
    exact (mixed_cons_comp_linMap a (hL ζ hζ) i l).symm

end GoodMixed

/-! #### Sources with values in `[0, 1]` -/

section FromPositive

variable {g₀ : ℝ}

/-- For large `L` there are no zeros in the union of the half-plane and the disc. -/
lemma eventually_Z_ne_zero (h : WeakCoupling g₀) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L, L₀ ≤ L → ∀ ζ ∈ halfPlaneAndDisc, Z g₀ L (fun _ => ζ) ≠ 0 := by
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (h.nonzero g₀ h.pos le_rfl)
  refine ⟨max L₁ 1, le_max_right _ _, fun L hL ζ hζ => ?_⟩
  have hL1 : 0 < L := one_pos.trans_le ((le_max_right _ _).trans hL)
  have h1 := hL₁ L ((le_max_left _ _).trans hL)
  rcases hζ with h2 | h2
  · exact Z_ne_zero h.pos hL1 measurable_const (B := ‖ζ‖) (fun _ => le_rfl) h2 fun _ => le_rfl
  · exact h1 ζ (h2.le.trans one_le_two)

lemma good_trunc_pos (h : WeakCoupling g₀) (h' : WeakSources g₀) {n : ℕ} {f : Fin (n + 1) → ℝ × ℝ → ℝ} (hf : ∀ i, IsSource (f i)) (hf0 : ∀ i x, 0 ≤ f i x) :
    Good fun L ζ => trunc g₀ L f ζ where
  conv ζ hζ := by
    obtain ⟨μ, -, h1⟩ := trunc_pos h h' (K := ∅) isCompact_empty (empty_subset _)
    obtain ⟨C, L₀, h2⟩ := h1 n
    obtain ⟨T, -, h3, -⟩ := h2 f hf hf0
    exact ⟨T ζ, h3.tendsto_at hζ⟩
  bdd K hK hKc := by
    obtain ⟨μ, hμ, h1⟩ := trunc_pos h h' hKc hK
    obtain ⟨C, L₀, h2⟩ := h1 n
    obtain ⟨T, -, -, h3, -⟩ := h2 f hf hf0
    refine ⟨C * Real.exp (-(μ * srcDiam f)), ?_⟩
    filter_upwards [eventually_ge_atTop L₀, eventually_support_subset hf] with L hL hs ζ hζ using h3 L hL hs ζ hζ
  diff := by
    obtain ⟨L₀, hL₀, h1⟩ := eventually_Z_ne_zero h
    filter_upwards [eventually_ge_atTop L₀] with L hL ζ hζ
    exact (analyticAt_mixed_logZ g₀ (one_pos.trans_le (hL₀.trans hL)) (fun i => (hf i).isBdd) _ (h1 L hL ζ hζ)).differentiableAt.differentiableWithinAt

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- All mixed derivatives, with repetitions, for sources with values in `[0, 1]`. -/
lemma good_mixed_pos (h : WeakCoupling g₀) (h' : WeakSources g₀) {f : κ → ℝ × ℝ → ℝ} (hf : ∀ i, IsSource (f i)) (hf0 : ∀ i x, 0 ≤ f i x) (m : List κ) :
    Good fun L ζ => mixed m (logZ g₀ L f ζ) 0 := by
  obtain ⟨L₀, hL₀, h1⟩ := eventually_Z_ne_zero h
  rcases m with _ | ⟨k, m⟩
  · refine (good_const 0).congr ?_
    filter_upwards [eventually_ge_atTop L₀] with L hL ζ hζ
    change 0 = logZ g₀ L f ζ 0
    rw [logZ, srcFun_zero, div_self (h1 L hL ζ hζ), Complex.log_one]
  · have h2 : (k :: m).length = m.length + 1 := rfl
    refine (good_trunc_pos h h' (n := m.length) (f := fun j => f ((k :: m).get (Fin.cast h2.symm j))) (fun j => hf _) fun j => hf0 _).congr ?_
    filter_upwards [eventually_ge_atTop L₀] with L hL ζ hζ
    exact (mixed_logZ_eq_trunc g₀ (one_pos.trans_le (hL₀.trans hL)) (fun k => (hf k).isBdd) (h1 L hL ζ hζ) (k :: m) h2).symm

end FromPositive

/-! #### Bounded functions of bounded support -/

section Test

/-- A bounded measurable function on the plane whose support is bounded. -/
structure IsTest (f : ℝ × ℝ → ℝ) : Prop where
  measurable : Measurable f
  bound : ∃ B, ∀ x, |f x| ≤ B
  support : Bornology.IsBounded (Function.support f)

lemma IsTest.isBdd {f : ℝ × ℝ → ℝ} (hf : IsTest f) : IsBdd f := ⟨hf.measurable, hf.bound⟩

/-- The unit cell with the lower left corner `c`. -/
def ucell (c : ℤ × ℤ) : Set (ℝ × ℝ) := {x | ⌊x.1⌋ = c.1 ∧ ⌊x.2⌋ = c.2}

lemma measurableSet_ucell (c : ℤ × ℤ) : MeasurableSet (ucell c) :=
  ((Int.measurable_floor.comp measurable_fst) (measurableSet_singleton c.1)).inter ((Int.measurable_floor.comp measurable_snd) (measurableSet_singleton c.2))

/-- The two functions with values in `[0, 1]` and the same support as `f` on a cell, from which `f` is recovered: `f = 3 h₁ - 2 h₂` for `B = 1`. -/
noncomputable def piece (f : ℝ × ℝ → ℝ) (B : ℝ) (k : (ℤ × ℤ) × Bool) : ℝ × ℝ → ℝ :=
  (ucell k.1).indicator fun x => if k.2 then (2 * |f x| + f x) / (3 * B) else |f x| / B

lemma piece_source {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 < B) (hfB : ∀ x, |f x| ≤ B) (k : (ℤ × ℤ) × Bool) : IsSource (piece f B k) ∧ ∀ x, 0 ≤ piece f B k x := by
  have h1 : ∀ x, 0 ≤ (if k.2 then (2 * |f x| + f x) / (3 * B) else |f x| / B) ∧ (if k.2 then (2 * |f x| + f x) / (3 * B) else |f x| / B) ≤ 1 := fun x => by
    have h2 := neg_abs_le (f x)
    have h3 := le_abs_self (f x)
    have h4 := hfB x
    have h5 := abs_nonneg (f x)
    cases k.2 with
    | true => exact ⟨by simp only [ite_true]; exact div_nonneg (by linarith) (by positivity), by simp only [ite_true]; rw [div_le_one (by positivity)]; linarith⟩
    | false => exact ⟨by simp only [Bool.false_eq_true, ite_false]; positivity, by simp only [Bool.false_eq_true, ite_false]; rw [div_le_one hB]; exact h4⟩
  have h2 : ∀ x, 0 ≤ piece f B k x := fun x => indicator_nonneg (fun x _ => (h1 x).1) x
  refine ⟨⟨?_, fun x => ?_, (k.1.1, k.1.2), fun x hx => ?_⟩, h2⟩
  · refine Measurable.indicator ?_ (measurableSet_ucell k.1)
    have habs : Measurable fun x => |f x| := continuous_abs.measurable.comp hf
    cases k.2 with
    | true => simp only [ite_true]; exact ((habs.const_mul 2).add hf).div_const _
    | false => simp only [Bool.false_eq_true, ite_false]; exact habs.div_const _
  · rw [abs_of_nonneg (h2 x)]
    by_cases hx : x ∈ ucell k.1
    · rw [piece, indicator_of_mem hx]; exact (h1 x).2
    · rw [piece, indicator_of_notMem hx]; exact zero_le_one
  · have hx' : x ∈ ucell k.1 := by by_contra h; exact hx (indicator_of_notMem h _)
    have h3 := Int.floor_le x.1
    have h4 := Int.lt_floor_add_one x.1
    have h5 := Int.floor_le x.2
    have h6 := Int.lt_floor_add_one x.2
    rw [hx'.1] at h3 h4
    rw [hx'.2] at h5 h6
    exact ⟨⟨h3, h4.le⟩, ⟨h5, h6.le⟩⟩

/-- **Every bounded function of bounded support is a finite linear combination of sources with values in `[0, 1]`.** -/
lemma IsTest.decomp {f : ℝ × ℝ → ℝ} (hf : IsTest f) : ∃ (s : Finset ((ℤ × ℤ) × Bool)) (a : (ℤ × ℤ) × Bool → ℝ) (h : (ℤ × ℤ) × Bool → ℝ × ℝ → ℝ),
    (∀ k, IsSource (h k) ∧ ∀ x, 0 ≤ h k x) ∧ ∀ x, f x = ∑ k ∈ s, a k * h k x := by
  obtain ⟨B₀, hB₀⟩ := hf.bound
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).1 hf.support
  set B := |B₀| + 1 with hBdef
  have hB : 0 < B := by positivity
  have hfB : ∀ x, |f x| ≤ B := fun x => (hB₀ x).trans (by rw [hBdef]; linarith [le_abs_self B₀])
  set N : ℤ := ⌈|r|⌉ + 1 with hN
  refine ⟨(Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N) ×ˢ Finset.univ, fun k => if k.2 then 3 * B else -(2 * B), piece f B, piece_source hf.measurable hB hfB, fun x => ?_⟩
  rw [Finset.sum_product]
  have h1 : ∀ c : ℤ × ℤ, ∑ b : Bool, (if b then 3 * B else -(2 * B)) * piece f B (c, b) x = if c = (⌊x.1⌋, ⌊x.2⌋) then f x else 0 := fun c => by
    rw [Fintype.sum_bool]
    simp only [piece, ite_true, Bool.false_eq_true, ite_false]
    by_cases hc : c = (⌊x.1⌋, ⌊x.2⌋)
    · have hx : x ∈ ucell c := by rw [hc]; exact ⟨rfl, rfl⟩
      rw [indicator_of_mem hx, indicator_of_mem hx, ite_eq_left hc]; field_simp; ring
    · have hx : x ∉ ucell c := fun hx => hc (Prod.ext hx.1.symm hx.2.symm)
      rw [indicator_of_notMem hx, indicator_of_notMem hx, ite_eq_right hc]; ring
  simp only [h1, Finset.sum_ite_eq']
  by_cases hx : f x = 0
  · simp [hx]
  · have h2 : x ∈ closedBall (0 : ℝ × ℝ) r := hr hx
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have h3 : ∀ t : ℝ, |t| ≤ r → ⌊t⌋ ∈ Finset.Icc (-N) N := fun t ht => by
      have h4 := abs_le.1 (ht.trans (le_abs_self r))
      have h5 := Int.le_ceil |r|
      rw [Finset.mem_Icc]
      constructor
      · rw [Int.le_floor, hN]; push_cast; linarith [h4.1]
      · refine Int.le_of_lt_add_one (Int.floor_lt.2 ?_); rw [hN]; push_cast; linarith [h4.2]
    rw [ite_eq_left (Finset.mem_product.2 ⟨h3 _ h2.1, h3 _ h2.2⟩)]

/-- The same with an abstract finite index set. -/
lemma IsTest.decomp' {f : ℝ × ℝ → ℝ} (hf : IsTest f) : ∃ (n : ℕ) (a : Fin n → ℝ) (h : Fin n → ℝ × ℝ → ℝ), (∀ k, IsSource (h k) ∧ ∀ x, 0 ≤ h k x) ∧ ∀ x, f x = ∑ k, a k * h k x := by
  obtain ⟨s, a, h, h1, h2⟩ := hf.decomp
  refine ⟨s.card, fun k => a (s.equivFin.symm k), fun k => h (s.equivFin.symm k), fun k => h1 _, fun x => ?_⟩
  rw [h2 x, ← Finset.sum_coe_sort s, ← Equiv.sum_comp s.equivFin.symm]

/-- A finite family of such functions is a linear image of one finite family of sources with values in `[0, 1]`. -/
lemma exists_common_sources {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i, IsTest (f i)) : ∃ (n : ι → ℕ) (A : ι → (i : ι) × Fin (n i) → ℂ) (v : (i : ι) × Fin (n i) → ℝ × ℝ → ℝ),
    (∀ k, IsSource (v k) ∧ ∀ x, 0 ≤ v k x) ∧ ∀ i x, (f i x : ℂ) = ∑ k, A i k * (v k x : ℂ) := by
  choose n a u hu hfu using fun i => (hf i).decomp'
  refine ⟨n, fun i k => if k.1 = i then (a k.1 k.2 : ℂ) else 0, fun k => u k.1 k.2, fun k => hu k.1 k.2, fun i x => ?_⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · rw [hfu i x]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [ite_eq_left rfl]
  · intro j _ hj; exact Finset.sum_eq_zero fun k _ => by dsimp only; rw [ite_eq_right hj, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

variable {g₀ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **All mixed derivatives of `log Z_L[ζ + ∑ ε_i f_i]` at `ε = 0` converge for bounded functions `f_i` of bounded support.** -/
theorem good_mixed_test (h : WeakCoupling g₀) (h' : WeakSources g₀) {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i, IsTest (f i)) (l : List ι) : Good fun L ζ => mixed l (logZ g₀ L f ζ) 0 := by
  obtain ⟨n, A, v, hv, h1⟩ := exists_common_sources hf
  obtain ⟨L₀, hL₀, h2⟩ := eventually_Z_ne_zero h
  have h4 : ∀ᶠ L in atTop, ∀ ζ ∈ halfPlaneAndDisc, AnalyticAt ℂ (logZ g₀ L v ζ) 0 := by
    filter_upwards [eventually_ge_atTop L₀] with L hL ζ hζ
    exact analyticAt_logZ g₀ (one_pos.trans_le (hL₀.trans hL)) (fun k => (hv k).1.isBdd) (h2 L hL ζ hζ)
  have h5 := good_mixed_comp A l (F := fun L ζ => logZ g₀ L v ζ) h4 fun m _ => good_mixed_pos h h' (fun k => (hv k).1) (fun k => (hv k).2) m
  refine h5.congr (Eventually.of_forall fun L ζ _ => ?_)
  rw [logZ_linMap h1 ζ]

end Test

end TorusField

/-! ### Theorem 3 (d) -/

set_option linter.style.longLine false

namespace TorusField

/-! #### From the truncated functions to the full ones -/

section Exponential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Families of functions of the sources that are analytic near `ε = 0`. -/
def AnFam (F : ℝ → ℂ → (ι → ℂ) → ℂ) : Prop := ∀ᶠ L in atTop, ∀ ζ ∈ halfPlaneAndDisc, AnalyticAt ℂ (F L ζ) 0

/-- **Leibniz's rule**: if the mixed derivatives of two functions converge, for all sublists of `l`, so does the one of the product. -/
lemma good_mixed_mul (l : List ι) : ∀ {F G : ℝ → ℂ → (ι → ℂ) → ℂ}, AnFam F → AnFam G → (∀ m : List ι, m.Sublist l → Good fun L ζ => mixed m (F L ζ) 0) →
    (∀ m : List ι, m.Sublist l → Good fun L ζ => mixed m (G L ζ) 0) → Good fun L ζ => mixed l (fun ε => F L ζ ε * G L ζ ε) 0 := by
  induction l with
  | nil => intro F G _ _ h1 h2; exact (h1 [] List.Sublist.slnil).mul (h2 [] List.Sublist.slnil)
  | cons j l ih =>
    intro F G hF hG h1 h2
    have hF' : AnFam fun L ζ => pd j (F L ζ) := by filter_upwards [hF] with L hL ζ hζ using analyticAt_pd (hL ζ hζ) j
    have hG' : AnFam fun L ζ => pd j (G L ζ) := by filter_upwards [hG] with L hL ζ hζ using analyticAt_pd (hL ζ hζ) j
    have a1 := ih hF' hG (fun m hm => h1 (j :: m) (hm.cons_cons j)) fun m hm => h2 m (hm.cons j)
    have a2 := ih hF hG' (fun m hm => h1 m (hm.cons j)) fun m hm => h2 (j :: m) (hm.cons_cons j)
    refine (a1.add a2).congr ?_
    filter_upwards [hF, hG, hF', hG'] with L b1 b2 b3 b4 ζ hζ
    have c1 := b1 ζ hζ
    have c2 := b2 ζ hζ
    have e1 : AnalyticAt ℂ (fun ε => pd j (F L ζ) ε * G L ζ ε) 0 := (b3 ζ hζ).mul c2
    have e2 : AnalyticAt ℂ (fun ε => F L ζ ε * pd j (G L ζ) ε) 0 := c1.mul (b4 ζ hζ)
    rw [← mixed_add l e1 e2]
    refine (mixed_congr l (H := pd j fun ε => F L ζ ε * G L ζ ε) ?_).symm
    filter_upwards [c1.eventually_analyticAt, c2.eventually_analyticAt] with x d1 d2 using pd_mul d1 d2 j

/-- **The exponential formula**: if the mixed derivatives of `Γ` and of `H` converge, for all sublists of `l`, so does the one of `H exp Γ`. -/
lemma good_mixed_exp (l : List ι) : ∀ {H Γ : ℝ → ℂ → (ι → ℂ) → ℂ}, AnFam H → AnFam Γ → (∀ᶠ L in atTop, ∀ ζ ∈ halfPlaneAndDisc, Γ L ζ 0 = 0) →
    (∀ m : List ι, m.Sublist l → Good fun L ζ => mixed m (H L ζ) 0) → (∀ m : List ι, m.Sublist l → Good fun L ζ => mixed m (Γ L ζ) 0) →
      Good fun L ζ => mixed l (fun ε => H L ζ ε * Complex.exp (Γ L ζ ε)) 0 := by
  induction l with
  | nil =>
    intro H Γ _ _ h0 h1 _
    refine (h1 [] List.Sublist.slnil).congr ?_
    filter_upwards [h0] with L hL ζ hζ
    change H L ζ 0 = H L ζ 0 * Complex.exp (Γ L ζ 0)
    rw [hL ζ hζ, Complex.exp_zero, mul_one]
  | cons j l ih =>
    intro H Γ hH hΓ h0 h1 h2
    have hH' : AnFam fun L ζ => pd j (H L ζ) := by filter_upwards [hH] with L hL ζ hζ using analyticAt_pd (hL ζ hζ) j
    have hΓ' : AnFam fun L ζ => pd j (Γ L ζ) := by filter_upwards [hΓ] with L hL ζ hζ using analyticAt_pd (hL ζ hζ) j
    have hK : AnFam fun L ζ ε => pd j (H L ζ) ε + H L ζ ε * pd j (Γ L ζ) ε := by
      filter_upwards [hH, hH', hΓ'] with L b1 b2 b3 ζ hζ using (b2 ζ hζ).add ((b1 ζ hζ).mul (b3 ζ hζ))
    have a1 : ∀ m : List ι, m.Sublist l → Good fun L ζ => mixed m (fun ε => pd j (H L ζ) ε + H L ζ ε * pd j (Γ L ζ) ε) 0 := fun m hm => by
      have b1 : Good fun L ζ => mixed m (pd j (H L ζ)) 0 := h1 (j :: m) (hm.cons_cons j)
      have b2 := good_mixed_mul m hH hΓ' (fun m' hm' => h1 m' ((hm'.trans hm).cons j)) fun m' hm' => h2 (j :: m') ((hm'.trans hm).cons_cons j)
      refine (b1.add b2).congr ?_
      filter_upwards [hH, hH', hΓ'] with L c1 c2 c3 ζ hζ
      exact (mixed_add m (c2 ζ hζ) ((c1 ζ hζ).mul (c3 ζ hζ))).symm
    refine (ih hK hΓ h0 a1 fun m hm => h2 m (hm.cons j)).congr ?_
    filter_upwards [hH, hΓ] with L b1 b2 ζ hζ
    refine (mixed_congr l (H := pd j fun ε => H L ζ ε * Complex.exp (Γ L ζ ε)) ?_).symm
    filter_upwards [(b1 ζ hζ).eventually_analyticAt, (b2 ζ hζ).eventually_analyticAt] with x d1 d2
    have d3 : pd j (fun ε => Complex.exp (Γ L ζ ε)) x = Complex.exp (Γ L ζ x) * pd j (Γ L ζ) x := by
      have e1 : pd j (fun ε => Complex.exp (Γ L ζ ε)) x = fderiv ℂ (fun ε => Complex.exp (Γ L ζ ε)) x (Pi.single j 1) := rfl
      rw [e1, d2.differentiableAt.hasFDerivAt.cexp.fderiv]; rfl
    have e3 : AnalyticAt ℂ (fun ε => Complex.exp (Γ L ζ ε)) x := d2.cexp
    rw [pd_mul d1 e3, d3]; ring

end Exponential

/-! #### The derivatives of the partition function are functional integrals -/

section Moments3

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ × ℝ → ℝ} {g L : ℝ}

/-- `E [(∏ φ(f_i)) exp {-i g ∫ (:φ³: + ζ φ)}] / Z_L(ζ)`: **the correlation function `⟨φ(f_1) ⋯ φ(f_n)⟩` on the torus**, for a list of sources. -/
noncomputable def corrL (g L : ℝ) (f : ι → ℝ × ℝ → ℝ) (l : List ι) (ζ : ℂ) : ℂ :=
  (∫ ξ, (l.map fun i => (phi L (f i) ξ : ℂ)).prod * Complex.exp (-(Complex.I * g * (cubic L ξ + smeared L (fun _ => ζ) ξ))) ∂noise) / Z g L fun _ => ζ

/-- Integrable weights with all exponential moments of the smeared fields. -/
lemma mixed_integral (g : ℝ) (hL : 0 < L) (hf : ∀ i, IsBdd (f i)) (l : List ι) : ∀ {A : Noise → ℂ}, AEStronglyMeasurable A noise →
    (∀ r : ℝ, Integrable (fun ξ => ‖A ξ‖ * Real.exp (r * ∑ i, |phi L (f i) ξ|)) noise) → ∀ ε : ι → ℂ,
      mixed l (fun ε => ∫ ξ, A ξ * Complex.exp (srcB g L f ξ ε) ∂noise) ε = ∫ ξ, A ξ * (l.map fun i => -(Complex.I * g * (phi L (f i) ξ : ℂ))).prod * Complex.exp (srcB g L f ξ ε) ∂noise := by
  -- all moments with the linear functional
  have hB := aestronglyMeasurable_srcB g hL hf
  have hdom : ∀ {A : Noise → ℂ}, AEStronglyMeasurable A noise → (∀ r : ℝ, Integrable (fun ξ => ‖A ξ‖ * Real.exp (r * ∑ i, |phi L (f i) ξ|)) noise) → ∀ r : ℝ, 0 ≤ r →
      Integrable (fun ξ => ‖A ξ‖ * Real.exp (r * ‖srcB g L f ξ‖)) noise := fun {A} hA h r hr => by
    refine (h (r * |g|)).mono' (hA.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable (hB.norm.const_mul r))) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_srcB_le g L f ξ) hr
  induction l with
  | nil => intro A _ _ ε; simp [mixed]
  | cons j l ih =>
    intro A hA h ε
    have hXm : AEStronglyMeasurable (fun ξ => -(Complex.I * g * (phi L (f j) ξ : ℂ))) noise :=
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable (memLp_phi hL (hf j)).aestronglyMeasurable).const_mul _).neg
    have hA' : AEStronglyMeasurable (fun ξ => A ξ * -(Complex.I * g * (phi L (f j) ξ : ℂ))) noise := hA.mul hXm
    have hS : AEStronglyMeasurable (fun ξ => ∑ i, |phi L (f i) ξ|) noise := Finset.aestronglyMeasurable_fun_sum _ fun i _ => (memLp_phi hL (hf i)).aestronglyMeasurable.norm
    have hX : ∀ ξ, ‖-(Complex.I * g * (phi L (f j) ξ : ℂ))‖ ≤ |g| * Real.exp (∑ i, |phi L (f i) ξ|) := fun ξ => by
      have h1 : |phi L (f j) ξ| ≤ ∑ i, |phi L (f i) ξ| := Finset.single_le_sum (f := fun i => |phi L (f i) ξ|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 := Real.add_one_le_exp (∑ i, |phi L (f i) ξ|)
      have h3 : ‖-(Complex.I * g * (phi L (f j) ξ : ℂ))‖ = |g| * |phi L (f j) ξ| := by simp
      rw [h3]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h' : ∀ r : ℝ, Integrable (fun ξ => ‖A ξ * -(Complex.I * g * (phi L (f j) ξ : ℂ))‖ * Real.exp (r * ∑ i, |phi L (f i) ξ|)) noise := fun r => by
      refine ((h (r + 1)).const_mul |g|).mono' (hA'.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable (hS.const_mul r))) (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul]
      have h1 : Real.exp ((r + 1) * ∑ i, |phi L (f i) ξ|) = Real.exp (∑ i, |phi L (f i) ξ|) * Real.exp (r * ∑ i, |phi L (f i) ξ|) := by rw [← Real.exp_add]; ring_nf
      calc ‖A ξ‖ * ‖-(Complex.I * g * (phi L (f j) ξ : ℂ))‖ * Real.exp (r * ∑ i, |phi L (f i) ξ|)
          ≤ ‖A ξ‖ * (|g| * Real.exp (∑ i, |phi L (f i) ξ|)) * Real.exp (r * ∑ i, |phi L (f i) ξ|) := by have := hX ξ; gcongr
        _ = |g| * (‖A ξ‖ * Real.exp ((r + 1) * ∑ i, |phi L (f i) ξ|)) := by rw [h1]; ring
    -- one derivative
    have hpd : pd j (fun ε => ∫ ξ, A ξ * Complex.exp (srcB g L f ξ ε) ∂noise) = fun ε => ∫ ξ, A ξ * -(Complex.I * g * (phi L (f j) ξ : ℂ)) * Complex.exp (srcB g L f ξ ε) ∂noise := by
      ext ε
      have a1 : AnalyticOnNhd ℂ (fun ε => ∫ ξ, A ξ * Complex.exp (srcB g L f ξ ε) ∂noise) univ := analyticOnNhd_expMoment hA hB (hdom hA h)
      set H : (ι → ℂ) → ℂ := fun ε => ∫ ξ, A ξ * Complex.exp (srcB g L f ξ ε) ∂noise with hH
      -- the derivative along the line
      have a2 : HasDerivAt (fun t : ℂ => H (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ))) (pd j H ε) 0 := by
        have b1 : HasFDerivAt H (fderiv ℂ H ε) (ε + (0 : ℂ) • (Pi.single j (1 : ℂ) : ι → ℂ)) := by rw [zero_smul, add_zero]; exact (a1 ε (mem_univ _)).differentiableAt.hasFDerivAt
        have b2 : HasDerivAt (fun t : ℂ => ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) (Pi.single j (1 : ℂ)) 0 := by
          have b3 := ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j (1 : ℂ) : ι → ℂ)).const_add ε
          rwa [one_smul] at b3
        exact b1.comp_hasDerivAt 0 b2
      have a3 : HasDerivAt (fun t : ℂ => H (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ))) (∫ ξ, A ξ * Complex.exp (srcB g L f ξ ε) * -(Complex.I * g * (phi L (f j) ξ : ℂ)) ∂noise) 0 := by
        have hE : AEStronglyMeasurable (fun ξ => A ξ * Complex.exp (srcB g L f ξ ε)) noise :=
          hA.mul (Complex.continuous_exp.comp_aestronglyMeasurable ((ContinuousLinearMap.apply ℂ ℂ ε).continuous.comp_aestronglyMeasurable hB))
        have b1 := hasDerivAt_expMoment hE hXm fun r hr => by
          refine (h ((r + ‖ε‖) * |g|)).mono' (hE.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable (hXm.norm.const_mul r))) (Eventually.of_forall fun ξ => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, mul_assoc, Complex.norm_exp, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
          have c1 := (Complex.re_le_norm _).trans (((srcB g L f ξ).le_opNorm ε).trans (mul_le_mul_of_nonneg_right (norm_srcB_le g L f ξ) (norm_nonneg ε)))
          have c2 : ‖-(Complex.I * g * (phi L (f j) ξ : ℂ))‖ = |g| * |phi L (f j) ξ| := by simp
          have c3 : |phi L (f j) ξ| ≤ ∑ i, |phi L (f i) ξ| := Finset.single_le_sum (f := fun i => |phi L (f i) ξ|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
          have c4 : r * (|g| * |phi L (f j) ξ|) ≤ r * (|g| * ∑ i, |phi L (f i) ξ|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c3 (abs_nonneg _)) hr
          rw [c2]; linarith
        refine b1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp only [hH]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        beta_reduce
        have c1 : srcB g L f ξ (Pi.single j 1) = -(Complex.I * g * (phi L (f j) ξ : ℂ)) := by
          rw [srcB_apply, Finset.sum_eq_single j]
          · simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · simp
        rw [map_add, map_smul, Complex.exp_add, smul_eq_mul, c1]; ring
      rw [a2.unique a3]
      exact integral_congr_ae (Eventually.of_forall fun ξ => by ring)
    rw [show mixed (j :: l) (fun ε => ∫ ξ, A ξ * Complex.exp (srcB g L f ξ ε) ∂noise) ε = mixed l (pd j fun ε => ∫ ξ, A ξ * Complex.exp (srcB g L f ξ ε) ∂noise) ε from rfl, hpd, ih hA' h' ε]
    exact integral_congr_ae (Eventually.of_forall fun ξ => by beta_reduce; rw [List.map_cons, List.prod_cons]; ring)

/-- **The mixed derivatives of `Z_L[ζ + ∑ ε_i f_i]/Z_L(ζ)` at `ε = 0` are the correlation functions**: `∂ⁿ/∂ε_1 ⋯ ∂ε_n = (-i g)ⁿ ⟨φ(f_1) ⋯ φ(f_n)⟩`. -/
theorem mixed_Z_eq_corr (g : ℝ) (hL : 0 < L) (hf : ∀ i, IsBdd (f i)) (ζ : ℂ) (l : List ι) :
    mixed l (fun ε => Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) 0 = (-(Complex.I * g)) ^ l.length * corrL g L f l ζ := by
  -- the weight
  set A : Noise → ℂ := fun ξ => weight g L ζ ξ / Z g L (fun _ => ζ) with hA
  have hAm : AEStronglyMeasurable A noise := by
    have h1 := (aestronglyMeasurable_weight g hL ζ).mul_const (Z g L fun _ => ζ)⁻¹
    exact h1.congr (Eventually.of_forall fun ξ => (div_eq_mul_inv _ _).symm)
  have hf' : ∀ k : Option ι, IsBdd ((fun o : Option ι => o.elim one2 f) k) := fun k => by cases k with
    | none => exact isBdd_one2
    | some k => exact hf k
  have hAi : ∀ r : ℝ, Integrable (fun ξ => ‖A ξ‖ * Real.exp (r * ∑ i, |phi L (f i) ξ|)) noise := fun r => by
    have h1 := (integrable_exp_sum_abs_phi hL hf' (|r| + |g| * ‖ζ‖)).const_mul ‖(Z g L fun _ => ζ)⁻¹‖
    have hS : AEStronglyMeasurable (fun ξ => ∑ i, |phi L (f i) ξ|) noise := Finset.aestronglyMeasurable_fun_sum _ fun i _ => (memLp_phi hL (hf i)).aestronglyMeasurable.norm
    refine h1.mono' (hAm.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable (hS.const_mul r))) (Eventually.of_forall fun ξ => ?_)
    have h2 : ‖A ξ‖ ≤ ‖(Z g L fun _ => ζ)⁻¹‖ * Real.exp (|g| * ‖ζ‖ * |phi L one2 ξ|) := by
      simp only [hA]
      rw [div_eq_mul_inv, norm_mul, mul_comm, weight, norm_mul, norm_cubicWeight, one_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      refine (Complex.re_le_norm _).trans (le_of_eq ?_)
      rw [srcB_apply]; simp; ring
    have h3 : ∑ k : Option ι, |phi L ((fun o : Option ι => o.elim one2 f) k) ξ| = |phi L one2 ξ| + ∑ i, |phi L (f i) ξ| := Fintype.sum_option _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), h3]
    have h4 : 0 ≤ ∑ i, |phi L (f i) ξ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h5 : 0 ≤ |phi L one2 ξ| := abs_nonneg _
    calc ‖A ξ‖ * Real.exp (r * ∑ i, |phi L (f i) ξ|) ≤ ‖(Z g L fun _ => ζ)⁻¹‖ * Real.exp (|g| * ‖ζ‖ * |phi L one2 ξ|) * Real.exp (r * ∑ i, |phi L (f i) ξ|) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = ‖(Z g L fun _ => ζ)⁻¹‖ * Real.exp (|g| * ‖ζ‖ * |phi L one2 ξ| + r * ∑ i, |phi L (f i) ξ|) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
          have h6 : r * ∑ i, |phi L (f i) ξ| ≤ |r| * ∑ i, |phi L (f i) ξ| := mul_le_mul_of_nonneg_right (le_abs_self r) h4
          have h7 : 0 ≤ |r| * |phi L one2 ξ| := by positivity
          have h8 : 0 ≤ |g| * ‖ζ‖ * ∑ i, |phi L (f i) ξ| := by positivity
          nlinarith
  -- the partition function as such an integral
  have h1 : (fun ε => Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) = fun ε => ∫ ξ, A ξ * Complex.exp (srcB g L f ξ ε) ∂noise := by
    ext ε
    have h2 := Z_eq_expMoment g hL hf' fun o : Option ι => o.elim ζ ε
    have h3 : (fun x => ∑ k : Option ι, (fun o : Option ι => o.elim ζ ε) k * (((fun o : Option ι => o.elim one2 f) k x : ℝ) : ℂ)) = srcFun f ζ ε := by
      ext x; rw [Fintype.sum_option]; simp [srcFun, one2]
    rw [h3] at h2
    rw [h2, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [hA, weight]
    rw [srcB_apply, srcB_apply, srcB_apply, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, Finset.univ_unique, Finset.sum_singleton]
    have e : Complex.exp (-(Complex.I * g * (ζ * (phi L one2 ξ : ℂ) + ∑ i, ε i * (phi L (f i) ξ : ℂ)))) =
        Complex.exp (-(Complex.I * g * (ζ * (phi L one2 ξ : ℂ)))) * Complex.exp (-(Complex.I * g * ∑ i, ε i * (phi L (f i) ξ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e]; ring
  rw [h1, mixed_integral g hL hf l hAm hAi 0, corrL, ← mul_div_assoc, ← integral_const_mul, ← integral_div]
  -- the integrands
  have h4 : smeared L (fun _ => ζ) =ᵐ[noise] fun ξ => ζ * (phi L one2 ξ : ℂ) := by
    have h5 := smeared_lincomb hL (κ := Unit) (f := fun _ => one2) (fun _ => isBdd_one2) fun _ => ζ
    simpa [one2] using h5
  refine integral_congr_ae ?_
  filter_upwards [h4] with ξ hξ
  have h5 : (l.map fun i => -(Complex.I * g * (phi L (f i) ξ : ℂ))).prod = (-(Complex.I * g)) ^ l.length * (l.map fun i => (phi L (f i) ξ : ℂ)).prod := by
    have h6 : ∀ l : List ι, (l.map fun i => -(Complex.I * g * (phi L (f i) ξ : ℂ))).prod = (-(Complex.I * g)) ^ l.length * (l.map fun i => (phi L (f i) ξ : ℂ)).prod := fun l => by
      induction l with
      | nil => simp
      | cons i l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons, pow_succ]; ring
    exact h6 l
  rw [h5, map_zero, Complex.exp_zero, mul_one, hξ]
  simp only [hA, weight, cubicWeight]
  rw [srcB_apply]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have h7 : Complex.exp (-(Complex.I * g * (cubic L ξ : ℂ))) * Complex.exp (-(Complex.I * g * (ζ * (phi L one2 ξ : ℂ)))) = Complex.exp (-(Complex.I * g * ((cubic L ξ : ℂ) + ζ * (phi L one2 ξ : ℂ)))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h7]; ring

end Moments3

end TorusField

/-! ### Theorem 3 (d) from Proposition 4 -/

set_option linter.style.longLine false

namespace TorusField

/-! #### Sources of both signs -/

section Signed

variable {n : ℕ}

/-- The two functions `(2|f| + f)/3` and `|f|` with values in `[0, 1]` and the support of `f`; `f = 3 (2|f| + f)/3 - 2 |f|`. -/
noncomputable def halves (f : Fin n → ℝ × ℝ → ℝ) (k : Fin n × Bool) (x : ℝ × ℝ) : ℝ := if k.2 then (2 * |f k.1 x| + f k.1 x) / 3 else |f k.1 x|

/-- The coefficients of this decomposition. -/
noncomputable def halfCoef (i : Fin n) (k : Fin n × Bool) : ℂ := if k.1 = i then (if k.2 then 3 else -2) else 0

variable {f : Fin n → ℝ × ℝ → ℝ}

lemma halves_eq (i : Fin n) (x : ℝ × ℝ) : (f i x : ℂ) = ∑ k, halfCoef i k * (halves f k x : ℂ) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Fintype.sum_bool]; simp [halfCoef, halves]; ring
  · intro j _ hj; exact Finset.sum_eq_zero fun b _ => by rw [halfCoef]; dsimp only; rw [ite_eq_right hj, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma sum_norm_halfCoef (i : Fin n) : ∑ k : Fin n × Bool, ‖halfCoef i k‖ ≤ 5 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Fintype.sum_bool]; simp [halfCoef]; norm_num
  · intro j _ hj; exact Finset.sum_eq_zero fun b _ => by rw [halfCoef]; dsimp only; rw [ite_eq_right hj, norm_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma halves_nonneg (k : Fin n × Bool) (x : ℝ × ℝ) : 0 ≤ halves f k x := by
  rw [halves]
  split_ifs
  · have := neg_abs_le (f k.1 x); have := abs_nonneg (f k.1 x); linarith
  · exact abs_nonneg _

lemma support_halves (k : Fin n × Bool) : Function.support (halves f k) = Function.support (f k.1) := by
  ext x
  rw [Function.mem_support, Function.mem_support, not_iff_not, halves]
  split_ifs
  · constructor
    · intro h
      rcases abs_cases (f k.1 x) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at h <;> linarith
    · intro h; rw [h]; simp
  · exact abs_eq_zero

lemma isSource_halves (hf : ∀ i, IsSource (f i)) (k : Fin n × Bool) : IsSource (halves f k) := by
  obtain ⟨c, hc⟩ := (hf k.1).support
  have habs : Measurable fun x => |f k.1 x| := continuous_abs.measurable.comp (hf k.1).measurable
  refine ⟨?_, fun x => ?_, c, by rw [support_halves]; exact hc⟩
  · obtain ⟨i, b⟩ := k
    cases b with
    | true =>
      have h1 : halves f (i, true) = fun x => (2 * |f i x| + f i x) / 3 := by ext x; simp [halves]
      rw [h1]; exact ((habs.const_mul 2).add (hf i).measurable).div_const 3
    | false =>
      have h1 : halves f (i, false) = fun x => |f i x| := by ext x; simp [halves]
      rw [h1]; exact habs
  · rw [abs_of_nonneg (halves_nonneg k x), halves]
    have h1 := (hf k.1).abs_le x
    have h2 := le_abs_self (f k.1 x)
    split_ifs <;> linarith

/-- **The decay for sources of both signs, `|f_i| ≤ 1`**, uniformly in `L ≥ L₀` and in the positions of the supports in `(-L/4, L/4]²`; the rate `μ` does not depend on the number of sources. -/
theorem trunc_decay {g₀ : ℝ} (h : WeakCoupling g₀) (h' : WeakSources g₀) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ halfPlaneAndDisc) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ n : ℕ, ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ f : Fin (n + 1) → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → ∀ L, L₀ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) →
      ∀ ζ ∈ K, ‖trunc g₀ L f ζ‖ ≤ C * Real.exp (-(μ * srcDiam f)) := by
  obtain ⟨μ, hμ, h1⟩ := trunc_pos h h' hK hKU
  obtain ⟨L₁, hL₁, h3⟩ := eventually_Z_ne_zero h
  refine ⟨μ, hμ, fun n => ?_⟩
  obtain ⟨C, L₀, h2⟩ := h1 n
  refine ⟨5 ^ (n + 1) * max C 0, max L₀ L₁, by positivity, fun f hf L hL hs ζ hζ => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le (hL₁.trans ((le_max_right _ _).trans hL))
  have hZ := h3 L ((le_max_right _ _).trans hL) ζ (hKU hζ)
  have hsrc := isSource_halves hf
  have hE : (0 : ℝ) ≤ max C 0 * Real.exp (-(μ * srcDiam f)) := by positivity
  have h4 := norm_mixed_comp_le (sum_norm_halfCoef (n := n + 1)) (List.finRange (n + 1)) (analyticAt_logZ g₀ hL0 (fun k => (hsrc k).isBdd) hZ) hE fun m hm => by
    have hlen : m.length = n + 1 := by rw [← hm.length_eq, List.length_finRange]
    rw [mixed_logZ_eq_trunc g₀ hL0 (fun k => (hsrc k).isBdd) hZ m hlen]
    -- the sources of the list belong to the functions `f_1, …, f_n` in this order
    have h5 : ∀ j : Fin (n + 1), (m.get (Fin.cast hlen.symm j)).1 = j := fun j => by
      have h6 := hm.get (i := j) (by rw [List.length_finRange]; exact j.2) (by rw [hlen]; exact j.2)
      by_contra h7
      apply h6
      rw [halfCoef, ite_eq_right]
      intro h8; apply h7
      rw [show m.get (Fin.cast hlen.symm j) = m.get ⟨j, by rw [hlen]; exact j.2⟩ from rfl, h8]; simp
    have h6 : ∀ j : Fin (n + 1), Function.support (halves f (m.get (Fin.cast hlen.symm j))) = Function.support (f j) := fun j => by rw [support_halves, h5]
    obtain ⟨T, -, -, h7, -⟩ := h2 (fun j => halves f (m.get (Fin.cast hlen.symm j))) (fun j => hsrc _) fun j x => halves_nonneg _ x
    have h8 := h7 L ((le_max_left _ _).trans hL) (fun j => by rw [h6]; exact hs j) ζ hζ
    have h9 : srcDiam (fun j => halves f (m.get (Fin.cast hlen.symm j))) = srcDiam f := by rw [srcDiam, srcDiam]; simp only [h6]
    rw [h9] at h8
    exact h8.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  rw [trunc, logZ_linMap halves_eq ζ]
  refine h4.trans (le_of_eq ?_)
  rw [List.length_finRange]; ring

end Signed

/-! #### The theorem -/

section Final

/-- **The correlation function on the torus of side `L`**, `⟨φ(f_1) ⋯ φ(f_n)⟩ = E [φ(f_1) ⋯ φ(f_n) exp {-i g ∫ (:φ³: + ζ φ)}] / Z_L(ζ)`, a functional integral with respect to the free field. -/
noncomputable def corr {n : ℕ} (g L : ℝ) (f : Fin n → ℝ × ℝ → ℝ) (ζ : ℂ) : ℂ :=
  (∫ ξ, (∏ i, (phi L (f i) ξ : ℂ)) * Complex.exp (-(Complex.I * g * (cubic L ξ + smeared L (fun _ => ζ) ξ))) ∂noise) / Z g L fun _ => ζ

/-- **The truncated correlation function**, Eq. (4.18): `⟨φ(f_1); …; φ(f_n)⟩ = (i/g)ⁿ ∂ⁿ/∂ε_1 ⋯ ∂ε_n log Z_L[ζ + ∑ ε_i f_i]` at `ε = 0`. -/
noncomputable def truncCorr {n : ℕ} (g L : ℝ) (f : Fin n → ℝ × ℝ → ℝ) (ζ : ℂ) : ℂ := (Complex.I / g) ^ n * trunc g L f ζ

lemma corr_eq {n : ℕ} {g L : ℝ} (hg : 0 < g) (hL : 0 < L) {f : Fin n → ℝ × ℝ → ℝ} (hf : ∀ i, IsBdd (f i)) (ζ : ℂ) :
    corr g L f ζ = (Complex.I / g) ^ n * mixed (List.finRange n) (fun ε => Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) 0 := by
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have h1 : corr g L f ζ = corrL g L f (List.finRange n) ζ := by
    rw [corr, corrL]; simp only [Fin.prod_univ_def]
  have h2 : (Complex.I / g) ^ n * (-(Complex.I * g)) ^ n = 1 := by
    rw [← mul_pow, show Complex.I / g * -(Complex.I * g) = 1 by field_simp; rw [Complex.I_sq]; ring, one_pow]
  rw [h1, mixed_Z_eq_corr g hL hf ζ, List.length_finRange, ← mul_assoc, h2, one_mul]

/-- **THEOREM 3 (d) WITH PROPOSITION 4 AS THE ONLY PREMISE.** The `φ³` theory with the coupling `i g₀` on tori of side `L`, in the units of the equilibrium theory; `ζ` in the half-plane `Im ζ > 0` or in the disc
`|ζ| < 1`; real functions `f_i` on the plane, measurable and bounded, with bounded supports. The hypotheses are Proposition 4 (a), (b) (`WeakCoupling`) and Proposition 4 (c) (`WeakSources`).

1. The correlation functions `⟨φ(f_1) ⋯ φ(f_n)⟩` converge for `L → ∞`, locally uniformly in `ζ`, and the limits are analytic in `ζ`.
2. The same holds for the truncated correlation functions.
3. For every compact set `K` of points `ζ` there is a rate `μ > 0`, **which does not depend on `n`**, and for every `n` a constant `C` such that for all `f_1, …, f_n` with `|f_i| ≤ 1`, each supported in a square
   of side one, the truncated correlation functions in the infinite plane are at most `C exp (-μ R)` for all `ζ ∈ K`, where `R` is the diameter of the union of the supports. The same bound holds on all tori of side
   `L ≥ L₀(n)` if the supports lie in `(-L/4, L/4]²`. -/
theorem correlation_functions {g₀ : ℝ} (h : WeakCoupling g₀) (h' : WeakSources g₀) :
    (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ S : ℂ → ℂ, DifferentiableOn ℂ S halfPlaneAndDisc ∧ TendstoLocallyUniformlyOn (fun L ζ => corr g₀ L f ζ) S atTop halfPlaneAndDisc) ∧
    (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ T : ℂ → ℂ, DifferentiableOn ℂ T halfPlaneAndDisc ∧ TendstoLocallyUniformlyOn (fun L ζ => truncCorr g₀ L f ζ) T atTop halfPlaneAndDisc) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ halfPlaneAndDisc → ∃ μ : ℝ, 0 < μ ∧ ∀ n : ℕ, 1 ≤ n → ∃ C L₀ : ℝ, ∀ f : Fin n → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → ∀ ζ ∈ K,
      (∀ a, Tendsto (fun L => truncCorr g₀ L f ζ) atTop (𝓝 a) → ‖a‖ ≤ C * Real.exp (-(μ * srcDiam f))) ∧
      ∀ L, L₀ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) → ‖truncCorr g₀ L f ζ‖ ≤ C * Real.exp (-(μ * srcDiam f)) := by
  have hg := h.pos
  obtain ⟨L₀, hL₀, h2⟩ := eventually_Z_ne_zero h
  refine ⟨fun n f hf => ?_, fun n f hf => ?_, fun K hK hKU => ?_⟩
  · -- the correlation functions
    have a1 : AnFam fun L ζ => logZ g₀ L f ζ := by
      filter_upwards [eventually_ge_atTop L₀] with L hL ζ hζ using analyticAt_logZ g₀ (one_pos.trans_le (hL₀.trans hL)) (fun i => (hf i).isBdd) (h2 L hL ζ hζ)
    have a2 : AnFam fun (_ : ℝ) (_ : ℂ) (_ : Fin n → ℂ) => (1 : ℂ) := Eventually.of_forall fun _ _ _ => analyticAt_const
    have a3 : ∀ᶠ L in atTop, ∀ ζ ∈ halfPlaneAndDisc, logZ g₀ L f ζ 0 = 0 := by
      filter_upwards [eventually_ge_atTop L₀] with L hL ζ hζ
      rw [logZ, srcFun_zero, div_self (h2 L hL ζ hζ), Complex.log_one]
    have a4 : ∀ m : List (Fin n), Good fun (_ : ℝ) (_ : ℂ) => mixed m (fun _ : Fin n → ℂ => (1 : ℂ)) 0 := fun m => good_const _
    have a5 := good_mixed_exp (List.finRange n) a2 a1 a3 (fun m _ => a4 m) fun m _ => good_mixed_test h h' hf m
    have a6 : Good fun L ζ => corr g₀ L f ζ := by
      refine (a5.const_mul ((Complex.I / g₀) ^ n)).congr ?_
      filter_upwards [eventually_ge_atTop L₀] with L hL ζ hζ
      have hL0 : 0 < L := one_pos.trans_le (hL₀.trans hL)
      have hZ := h2 L hL ζ hζ
      rw [corr_eq hg hL0 (fun i => (hf i).isBdd)]
      congr 1
      refine mixed_congr _ ?_
      have hc : ContinuousAt (fun ε : Fin n → ℂ => Z g₀ L (srcFun f ζ ε) / Z g₀ L fun _ => ζ) 0 :=
        ((analyticOnNhd_Z_src g₀ hL0 (fun i => (hf i).isBdd) ζ 0 (mem_univ _)).continuousAt).div_const _
      have h0 : Z g₀ L (srcFun f ζ 0) / (Z g₀ L fun _ => ζ) ≠ 0 := by rw [srcFun_zero, div_self hZ]; exact one_ne_zero
      filter_upwards [hc.eventually_ne h0] with ε hε
      rw [one_mul, logZ, Complex.exp_log hε]
    exact a6.exists_limit
  · -- the truncated ones
    exact ((good_mixed_test h h' hf (List.finRange n)).const_mul ((Complex.I / g₀) ^ n)).exists_limit
  · -- decay
    obtain ⟨μ, hμ, h3⟩ := trunc_decay h h' hK hKU
    refine ⟨μ, hμ, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨C, L₁, hC, h4⟩ := h3 m
    have h5 : ∀ f : Fin (m + 1) → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → ∀ L, L₁ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) → ∀ ζ ∈ K,
        ‖truncCorr g₀ L f ζ‖ ≤ ‖(Complex.I / g₀ : ℂ) ^ (m + 1)‖ * C * Real.exp (-(μ * srcDiam f)) := fun f hf L hL hs ζ hζ => by
      rw [truncCorr, norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h4 f hf L hL hs ζ hζ) (norm_nonneg _)
    refine ⟨‖(Complex.I / g₀ : ℂ) ^ (m + 1)‖ * C, L₁, fun f hf ζ hζ => ⟨fun a ha => ?_, fun L hL hs => h5 f hf L hL hs ζ hζ⟩⟩
    refine le_of_tendsto ha.norm ?_
    filter_upwards [eventually_ge_atTop L₁, eventually_support_subset hf] with L hL hs using h5 f hf L hL hs ζ hζ

end Final

end TorusField

/-! ### Check of the definitions: one and two sources -/

open FalseVacuum (pd mixed)

set_option linter.style.longLine false

namespace TorusField

section Check

variable {g L : ℝ} {ζ : ℂ}

/-- A single source. -/
lemma corr_single {n : ℕ} (hg : 0 < g) (hL : 0 < L) {f : Fin n → ℝ × ℝ → ℝ} (hf : ∀ i, IsBdd (f i)) (ζ : ℂ) (i : Fin n) :
    corr g L (fun _ : Fin 1 => f i) ζ = Complex.I / g * pd i (fun ε => Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) 0 := by
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have h1 : corr g L (fun _ : Fin 1 => f i) ζ = corrL g L f [i] ζ := by simp [corr, corrL]
  have h2 := mixed_Z_eq_corr g hL hf ζ [i]
  have h3 : mixed [i] (fun ε => Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) 0 = pd i (fun ε => Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) 0 := rfl
  rw [h3] at h2
  rw [h1, h2, List.length_singleton, pow_one, ← mul_assoc, show Complex.I / g * -(Complex.I * g) = 1 by field_simp; rw [Complex.I_sq]; ring, one_mul]

/-- Near `ε = 0` the partition function with sources is the exponential of its logarithm, and one derivative is a product. -/
lemma pd_Z_eq {n : ℕ} (g : ℝ) (hL : 0 < L) (hZ : Z g L (fun _ => ζ) ≠ 0) {f : Fin n → ℝ × ℝ → ℝ} (hf : ∀ i, IsBdd (f i)) (i : Fin n) :
    ∀ᶠ ε in 𝓝 (0 : Fin n → ℂ), pd i (fun ε => Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) ε = Z g L (srcFun f ζ ε) / (Z g L fun _ => ζ) * pd i (logZ g L f ζ) ε := by
  have hA := analyticAt_logZ g hL hf hZ
  have hc : ContinuousAt (fun ε : Fin n → ℂ => Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) 0 := ((analyticOnNhd_Z_src g hL hf ζ 0 (mem_univ _)).continuousAt).div_const _
  have h0 : Z g L (srcFun f ζ 0) / (Z g L fun _ => ζ) ≠ 0 := by rw [srcFun_zero, div_self hZ]; exact one_ne_zero
  have h1 : ∀ᶠ ε in 𝓝 (0 : Fin n → ℂ), Z g L (srcFun f ζ ε) / (Z g L fun _ => ζ) = Complex.exp (logZ g L f ζ ε) := by
    filter_upwards [hc.eventually_ne h0] with ε hε
    rw [logZ, Complex.exp_log hε]
  filter_upwards [h1.eventually_nhds, hA.eventually_analyticAt] with ε h2 h3
  have h4 : pd i (fun ε => Z g L (srcFun f ζ ε) / Z g L fun _ => ζ) ε = pd i (fun ε => Complex.exp (logZ g L f ζ ε)) ε := mixed_congr [i] h2
  have h5 : pd i (fun ε => Complex.exp (logZ g L f ζ ε)) ε = fderiv ℂ (fun ε => Complex.exp (logZ g L f ζ ε)) ε (Pi.single i 1) := rfl
  rw [h4, h5, h3.differentiableAt.hasFDerivAt.cexp.fderiv, h2.self_of_nhds]; rfl

/-- **One source**: the truncated function is the expectation. -/
theorem truncCorr_one (hg : 0 < g) (hL : 0 < L) (hZ : Z g L (fun _ => ζ) ≠ 0) {f : Fin 1 → ℝ × ℝ → ℝ} (hf : ∀ i, IsBdd (f i)) : truncCorr g L f ζ = corr g L f ζ := by
  have h1 := (pd_Z_eq g hL hZ hf 0).self_of_nhds
  rw [srcFun_zero, div_self hZ, one_mul] at h1
  have h2 := corr_single hg hL hf ζ 0
  have h3 : (fun _ : Fin 1 => f 0) = f := funext fun i => by rw [Subsingleton.elim i 0]
  rw [h3, h1] at h2
  have h4 : trunc g L f ζ = pd 0 (logZ g L f ζ) 0 := rfl
  rw [h2, truncCorr, h4, pow_one]

/-- **Two sources**: the truncated function is the covariance `⟨φ(f_1) φ(f_2)⟩ - ⟨φ(f_1)⟩ ⟨φ(f_2)⟩`. -/
theorem truncCorr_two (hg : 0 < g) (hL : 0 < L) (hZ : Z g L (fun _ => ζ) ≠ 0) {f : Fin 2 → ℝ × ℝ → ℝ} (hf : ∀ i, IsBdd (f i)) :
    truncCorr g L f ζ = corr g L f ζ - corr g L (fun _ : Fin 1 => f 0) ζ * corr g L (fun _ : Fin 1 => f 1) ζ := by
  set G : (Fin 2 → ℂ) → ℂ := fun ε => Z g L (srcFun f ζ ε) / Z g L fun _ => ζ with hG
  have hA := analyticAt_logZ g hL hf hZ
  have hGa : AnalyticAt ℂ G 0 := (analyticOnNhd_Z_src g hL hf ζ 0 (mem_univ _)).div (analyticAt_const (v := Z g L fun _ => ζ)) hZ
  have hG0 : G 0 = 1 := by simp only [hG]; rw [srcFun_zero, div_self hZ]
  have e1 : ∀ i : Fin 2, pd i G 0 = pd i (logZ g L f ζ) 0 := fun i => by
    have h1 := (pd_Z_eq g hL hZ hf i).self_of_nhds
    rw [srcFun_zero, div_self hZ, one_mul] at h1; exact h1
  have e2 : mixed (List.finRange 2) G 0 = pd 1 G 0 * pd 0 (logZ g L f ζ) 0 + mixed (List.finRange 2) (logZ g L f ζ) 0 := by
    have h1 : mixed (List.finRange 2) G 0 = mixed [(1 : Fin 2)] (pd 0 G) 0 := rfl
    have h2 : mixed (List.finRange 2) (logZ g L f ζ) 0 = pd 1 (pd 0 (logZ g L f ζ)) 0 := rfl
    have h3 : mixed [(1 : Fin 2)] (pd 0 G) 0 = mixed [(1 : Fin 2)] (fun ε => G ε * pd 0 (logZ g L f ζ) ε) 0 := mixed_congr _ (pd_Z_eq g hL hZ hf 0)
    have h4 : mixed [(1 : Fin 2)] (fun ε => G ε * pd 0 (logZ g L f ζ) ε) 0 = pd 1 (fun ε => G ε * pd 0 (logZ g L f ζ) ε) 0 := rfl
    rw [h1, h3, h4, pd_mul hGa (analyticAt_pd hA 0), hG0, h2, one_mul]
  have e3 : corr g L f ζ = (Complex.I / g) ^ 2 * mixed (List.finRange 2) G 0 := corr_eq hg hL hf ζ
  rw [e3, corr_single hg hL hf ζ 0, corr_single hg hL hf ζ 1, e2, truncCorr, trunc, ← e1 0]
  ring

end Check

end TorusField
