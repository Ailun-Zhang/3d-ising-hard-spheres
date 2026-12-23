import Mathlib.Analysis.Complex.Hadamard
import CriticalDroplets.FreeEnergyLimit

/-!
# Correlation functions of the equilibrium state: bounds, infinite volume, exponential decay

In a theory whose free energy has derivatives with a sign, `Im ∂Γ/∂ε j ≤ 0` for **every single** source `ε j`, the truncated correlation
functions are bounded by the first derivatives, whatever the size of the system and the positions of the sources. Together with an
expansion that converges for small `ζ` this gives the correlation functions of the infinite system and their exponential decay in
the whole half-plane `Im ζ > 0`.

* `norm_mixed_le_of_sign`: all mixed derivatives at `ε = 0` are bounded by a first derivative (inequalities of Harnack and Cauchy);
* `two_constants`: a function that is at most `M` in a domain and at most `M δ` in a disc is at most `M δ^ω` on compact sets;
* `decay_extends`: exponential decay extends from a disc to the whole domain, with a rate that depends on the sets only;
* `vitali_domain`: theorem of Vitali on a connected open set;
* `correlations_decay`: the correlation functions of the infinite system, Theorem 3 (d), from its inputs.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate
open FreeEnergy

set_option linter.unusedSectionVars false

namespace FalseVacuum

/-! ### Correlation functions: bounds from the sign of every single derivative -/

section Sources

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative with respect to the source `ε j`. -/
noncomputable def pd (j : ι) (H : (ι → ℂ) → ℂ) (ε : ι → ℂ) : ℂ := fderiv ℂ H ε (Pi.single j 1)

/-- The mixed derivative `∂_{j₁} ∂_{j₂} ⋯` for a list of sources; repetitions are allowed. -/
noncomputable def mixed : List ι → ((ι → ℂ) → ℂ) → (ι → ℂ) → ℂ
  | [], H => H
  | j :: l, H => mixed l (pd j H)

/-- The sources with `∑ |ε j| < r`. -/
def srcBall (r : ℝ) : Set (ι → ℂ) := {ε | ∑ j, ‖ε j‖ < r}

lemma isOpen_srcBall (r : ℝ) : IsOpen (srcBall r : Set (ι → ℂ)) :=
  isOpen_lt (continuous_finsetSum _ fun j _ => (continuous_apply j).norm) continuous_const

lemma analytic_pd {H : (ι → ℂ) → ℂ} {r : ℝ} (hH : AnalyticOnNhd ℂ H (srcBall r)) (j : ι) :
    AnalyticOnNhd ℂ (pd j H) (srcBall r) := fun ε hε => by
  have h1 := (hH.fderiv) ε hε
  exact (ContinuousLinearMap.analyticAt (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))) _).comp h1

lemma hasDerivAt_line {H : (ι → ℂ) → ℂ} {r : ℝ} (hH : AnalyticOnNhd ℂ H (srcBall r)) {ε v : ι → ℂ} {t : ℂ}
    (h : ε + t • v ∈ srcBall r) : HasDerivAt (fun t : ℂ => H (ε + t • v)) (fderiv ℂ H (ε + t • v) v) t := by
  have h1 := (hH _ h).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℂ => ε + t • v) v t := by
    have h3 := ((hasDerivAt_id t).smul_const v).const_add ε
    rwa [one_smul] at h3
  exact h1.comp_hasDerivAt t h2

/-- A function in a disc of radius `R > 1` whose imaginary part is not positive: `|f(1)| ≤ |f(0)| (R + 1)/(R - 1)`.
(Inequality of Borel and Carathéodory with the bound zero.) -/
lemma norm_one_le_of_im_nonpos {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hs : ∀ t ∈ ball (0 : ℂ) R, (f t).im ≤ 0) : ‖f 1‖ ≤ ‖f 0‖ * (R + 1) / (R - 1) := by
  have hR0 : 0 < R := one_pos.trans hR
  have h1s : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; exact hR
  have hn : ∀ t, ‖-Complex.I * f t‖ = ‖f t‖ := fun t => by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have h2 : ∀ M : ℝ, 0 < M → ‖f 1‖ ≤ 2 * M * 1 / (R - 1) + ‖f 0‖ * (R + 1) / (R - 1) := fun M hM => by
    have h3 := Complex.borelCaratheodory (f := fun t => -Complex.I * f t) hM (hf.const_mul _) (fun t ht => by
      have h4 := hs t ht
      change (-Complex.I * f t).re ≤ M
      rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]; exact h4.trans hM.le) hR0 h1s
    rwa [hn, hn, norm_one] at h3
  have h4 : Tendsto (fun M : ℝ => 2 * M * 1 / (R - 1) + ‖f 0‖ * (R + 1) / (R - 1)) (𝓝[>] 0)
      (𝓝 (2 * 0 * 1 / (R - 1) + ‖f 0‖ * (R + 1) / (R - 1))) := by
    have h5 : Continuous fun M : ℝ => 2 * M * 1 / (R - 1) + ‖f 0‖ * (R + 1) / (R - 1) := by fun_prop
    exact (h5.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, zero_mul, zero_div, zero_add] at h4
  exact ge_of_tendsto h4 (by filter_upwards [self_mem_nhdsWithin] with M hM; exact h2 M hM)

lemma smul_mem_srcBall {ε : ι → ℂ} {r : ℝ} {t : ℂ} (h : ‖t‖ * ∑ j, ‖ε j‖ < r) : t • ε ∈ srcBall r := by
  change ∑ j, ‖(t • ε) j‖ < r
  simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  rwa [← Finset.mul_sum]

/-- **Harnack's inequality for a derivative with a sign.** A function that is analytic for `∑ |ε j| < r` and has a
nonpositive imaginary part there is at most `(r + s)/(r - s)` times its modulus at `ε = 0`, `s = ∑ |ε j|`. -/
lemma harnack {F : (ι → ℂ) → ℂ} {r : ℝ} (hr : 0 < r) (hF : AnalyticOnNhd ℂ F (srcBall r))
    (hsign : ∀ ε ∈ srcBall r, (F ε).im ≤ 0) {ε : ι → ℂ} (hε : ε ∈ srcBall r) :
    ‖F ε‖ ≤ ‖F 0‖ * (r + ∑ j, ‖ε j‖) / (r - ∑ j, ‖ε j‖) := by
  have hsr : ∑ j, ‖ε j‖ < r := hε
  have hs0 : 0 ≤ ∑ j, ‖ε j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rcases hs0.eq_or_lt with hs1 | hs1
  · have h1 : ε = 0 := by
      ext j
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg (ε j)).1 hs1.symm j (Finset.mem_univ j)
      exact norm_eq_zero.1 h2
    rw [← hs1, add_zero, sub_zero, mul_div_assoc, div_self hr.ne', mul_one, h1]
  generalize hS : ∑ j, ‖ε j‖ = S at hsr hs0 hs1
  have hmem : ∀ t ∈ ball (0 : ℂ) (r / S), t • ε ∈ srcBall r := fun t ht => by
    refine smul_mem_srcBall ?_
    rw [mem_ball_zero_iff, lt_div_iff₀ hs1] at ht
    rw [hS]; exact ht
  have h3 := norm_one_le_of_im_nonpos (f := fun t : ℂ => F (t • ε)) (R := r / S) (by rwa [lt_div_iff₀ hs1, one_mul])
    (fun t ht => ((hF _ (hmem t ht)).differentiableAt.comp t (differentiableAt_id.smul_const ε)).differentiableWithinAt)
    fun t ht => hsign _ (hmem t ht)
  rw [one_smul, zero_smul] at h3
  refine h3.trans (le_of_eq ?_)
  have h6 : r / S - 1 = (r - S) / S := by field_simp
  have h7 : r / S + 1 = (r + S) / S := by field_simp
  rw [h6, h7]
  have h8 : r - S ≠ 0 := (sub_pos.2 hsr).ne'
  field_simp

/-- **Cauchy's inequality** for one derivative: from `∑ |ε j| < r` to `∑ |ε j| < r - d`. -/
lemma norm_pd_le {H : (ι → ℂ) → ℂ} {r M d : ℝ} (hd : 0 < d) (hH : AnalyticOnNhd ℂ H (srcBall r))
    (hM : ∀ ε ∈ srcBall r, ‖H ε‖ ≤ M) (j : ι) {ε : ι → ℂ} (hε : ε ∈ srcBall (r - d)) : ‖pd j H ε‖ ≤ M / d := by
  have hsum : ∀ t : ℂ, ∑ i, ‖(ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) i‖ ≤ ∑ i, ‖ε i‖ + ‖t‖ := fun t => by
    calc ∑ i, ‖(ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) i‖ ≤ ∑ i, (‖ε i‖ + ‖t * (Pi.single j (1 : ℂ) : ι → ℂ) i‖) :=
          Finset.sum_le_sum fun i _ => norm_add_le _ _
      _ = ∑ i, ‖ε i‖ + ‖t‖ := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · simp
  have hε' : ∑ i, ‖ε i‖ < r - d := hε
  -- a slightly smaller radius
  have key : ∀ d' : ℝ, 0 < d' → d' < d → ‖pd j H ε‖ ≤ M / d' := by
    intro d' hd' hdd
    have hmem : ∀ t : ℂ, ‖t‖ ≤ d' → ε + t • (Pi.single j (1 : ℂ) : ι → ℂ) ∈ srcBall r := fun t ht => by
      have h1 := hsum t
      change ∑ i, ‖(ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) i‖ < r
      linarith
    have h1 : deriv (fun t : ℂ => H (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ))) 0 = pd j H ε := by
      have h2 := (hasDerivAt_line hH (hmem 0 (by rw [norm_zero]; exact hd'.le))).deriv
      rw [h2, zero_smul, add_zero]; rfl
    rw [← h1]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd' ⟨fun t ht => ?_, fun t ht => ?_⟩ fun t ht => ?_
    · exact (hasDerivAt_line hH (hmem t (mem_ball_zero_iff.1 ht).le)).differentiableAt.differentiableWithinAt
    · rw [closure_ball (0 : ℂ) hd'.ne'] at ht
      exact (hasDerivAt_line hH (hmem t (mem_closedBall_zero_iff.1 ht))).continuousAt.continuousWithinAt
    · exact hM _ (hmem t (mem_sphere_zero_iff_norm.1 ht).le)
  have h1 : Tendsto (fun d' : ℝ => M / d') (𝓝[<] d) (𝓝 (M / d)) :=
    ((continuousAt_const.div continuousAt_id hd.ne').tendsto).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hd] with d' hd'
  exact key d' hd'.1 hd'.2

/-- Bounds of all mixed derivatives of a bounded function. -/
lemma norm_mixed_le (l : List ι) : ∀ {H : (ι → ℂ) → ℂ} {r M d : ℝ}, 0 < d → AnalyticOnNhd ℂ H (srcBall r) →
    (∀ ε ∈ srcBall r, ‖H ε‖ ≤ M) → ∀ ε ∈ srcBall (r - l.length * d), ‖mixed l H ε‖ ≤ M / d ^ l.length := by
  induction l with
  | nil =>
    intro H r M d hd hH hM ε hε
    simp only [List.length_nil, Nat.cast_zero, zero_mul, sub_zero] at hε
    simpa [mixed] using hM ε hε
  | cons j l ih =>
    intro H r M d hd hH hM ε hε
    have hsub : (srcBall (r - d) : Set (ι → ℂ)) ⊆ srcBall r := fun x hx => by
      have h1 : ∑ i, ‖x i‖ < r - d := hx
      change ∑ i, ‖x i‖ < r; linarith
    have h1 := ih (H := pd j H) (r := r - d) (M := M / d) hd ((analytic_pd hH j).mono hsub)
      (fun x hx => norm_pd_le hd hH hM j hx) ε (by
        have h2 : r - d - l.length * d = r - (j :: l).length * d := by
          rw [List.length_cons]; push_cast; ring
        rw [h2]; exact hε)
    refine h1.trans (le_of_eq ?_)
    rw [List.length_cons, pow_succ]; field_simp

/-- **Uniform bounds of the truncated correlation functions (Section 4.2, Step 5, "Bounds").** `Γ` is a function of the
sources `ε`, analytic for `∑ |ε j| < r`, and the imaginary part of **every single** derivative `∂Γ/∂ε j` is not positive there.
Then all mixed derivatives at `ε = 0` are bounded by the first derivatives at `ε = 0`:
`|∂_j ∂_{l₁} ⋯ ∂_{l_k} Γ(0)| ≤ 3 (2 (k+1)/r)^k |∂_j Γ(0)|`. The constant does not depend on `Γ`: it is the same for all sizes of the
system and for all positions of the supports. -/
theorem norm_mixed_le_of_sign {Γ : (ι → ℂ) → ℂ} {r : ℝ} (hr : 0 < r) (hΓ : AnalyticOnNhd ℂ Γ (srcBall r))
    (hsign : ∀ ε ∈ srcBall r, ∀ j, (pd j Γ ε).im ≤ 0) (j : ι) (l : List ι) :
    ‖mixed (j :: l) Γ 0‖ ≤ 3 * (2 * (l.length + 1) / r) ^ l.length * ‖pd j Γ 0‖ := by
  have hhalf : (srcBall (r / 2) : Set (ι → ℂ)) ⊆ srcBall r := fun x hx => by
    have h1 : ∑ i, ‖x i‖ < r / 2 := hx
    change ∑ i, ‖x i‖ < r; linarith
  -- Harnack
  have h1 : ∀ ε ∈ srcBall (r / 2), ‖pd j Γ ε‖ ≤ 3 * ‖pd j Γ 0‖ := fun ε hε => by
    have h2 := harnack hr (analytic_pd hΓ j) (fun x hx => hsign x hx j) (hhalf hε)
    have h3 : ∑ i, ‖ε i‖ < r / 2 := hε
    have h4 : 0 ≤ ∑ i, ‖ε i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine h2.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (pd j Γ 0)]
  -- Cauchy
  have hd : 0 < r / 2 / (l.length + 1) := by positivity
  have h2 := norm_mixed_le l hd ((analytic_pd hΓ j).mono hhalf) h1 0 (by
    change ∑ i, ‖(0 : ι → ℂ) i‖ < r / 2 - l.length * (r / 2 / (l.length + 1))
    simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero]
    have h3 : r / 2 - l.length * (r / 2 / (l.length + 1)) = r / 2 / (l.length + 1) := by field_simp; ring
    rw [h3]; exact hd)
  refine h2.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← inv_pow, mul_right_comm]
  congr 3
  field_simp

end Sources


/-! ### Decay: the theorem on two constants -/

section TwoConstants

/-- **Three circles.** An analytic function that is at most `M` for `|z - c| < R` and at most `M δ` for `|z - c| < r` is at most
`M δ^ω` for `|z - c| < ρ`, `ρ < R`, with an exponent `ω > 0` that depends on the radii only. -/
lemma three_circles {r ρ R : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρR : ρ < R) : ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧
    ∀ (c : ℂ) (f : ℂ → ℂ) (M δ : ℝ), DifferentiableOn ℂ f (ball c R) → 0 ≤ M → 0 < δ → δ ≤ 1 →
      (∀ z ∈ ball c R, ‖f z‖ ≤ M) → (∀ z ∈ ball c r, ‖f z‖ ≤ M * δ) → ∀ z ∈ ball c ρ, ‖f z‖ ≤ M * δ ^ ω := by
  -- radii inside the two discs
  set r' : ℝ := min r ρ / 2 with hr'
  set R' : ℝ := (ρ + R) / 2 with hR'
  have hr'0 : 0 < r' := half_pos (lt_min hr hρ)
  have hr'r : r' < r := by have := min_le_left r ρ; have := lt_min hr hρ; rw [hr']; linarith
  have hr'ρ : r' < ρ := by have := min_le_right r ρ; have := lt_min hr hρ; rw [hr']; linarith
  have hρR' : ρ < R' := by rw [hR']; linarith
  have hR'R : R' < R := by rw [hR']; linarith
  have hR'0 : 0 < R' := hρ.trans hρR'
  have hlog : Real.log r' < Real.log R' := Real.log_lt_log hr'0 (hr'ρ.trans hρR')
  have hlogρ : Real.log ρ < Real.log R' := Real.log_lt_log hρ hρR'
  have hlogr : Real.log r' < Real.log ρ := Real.log_lt_log hr'0 hr'ρ
  set ω : ℝ := 1 - (Real.log ρ - Real.log r') / (Real.log R' - Real.log r') with hω
  have hdpos : 0 < Real.log R' - Real.log r' := sub_pos.2 hlog
  have hω0 : 0 < ω := by rw [hω, sub_pos, div_lt_one hdpos]; linarith
  have hω1 : ω ≤ 1 := by
    rw [hω]; have : 0 ≤ (Real.log ρ - Real.log r') / (Real.log R' - Real.log r') := div_nonneg (by linarith) hdpos.le
    linarith
  refine ⟨ω, hω0, hω1, fun c f M δ hf hM hδ hδ1 h1 h2 z hz => ?_⟩
  have hδω : δ ≤ δ ^ ω := by
    calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
      _ ≤ δ ^ ω := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hω1
  have hzρ : ‖z - c‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hz
  rcases le_or_gt ‖z - c‖ r' with h3 | h3
  · refine (h2 z ?_).trans (mul_le_mul_of_nonneg_left hδω hM)
    rw [mem_ball, dist_eq_norm]; exact h3.trans_lt hr'r
  -- the theorem on three lines for `f (c + e^w)`
  have hzc : z - c ≠ 0 := norm_pos_iff.1 (hr'0.trans h3)
  set F : ℂ → ℂ := fun w => f (c + Complex.exp w) with hF
  have hnorm : ∀ w : ℂ, ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp
  have hmem : ∀ w : ℂ, w.re ≤ Real.log R' → c + Complex.exp w ∈ ball c R := fun w hw => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]
    calc Real.exp w.re ≤ Real.exp (Real.log R') := Real.exp_le_exp.2 hw
      _ = R' := Real.exp_log hR'0
      _ < R := hR'R
  have hd : ∀ w : ℂ, w.re ≤ Real.log R' → DifferentiableAt ℂ F w := fun w hw =>
    (hf.differentiableAt (isOpen_ball.mem_nhds (hmem w hw))).comp w (Complex.differentiable_exp.differentiableAt.const_add c)
  set w₀ : ℂ := Complex.log (z - c) with hw₀
  have hw₀re : w₀.re = Real.log ‖z - c‖ := by rw [hw₀, Complex.log_re]
  have hw₀1 : Real.log r' < w₀.re := by rw [hw₀re]; exact Real.log_lt_log hr'0 h3
  have hw₀2 : w₀.re < Real.log ρ := by rw [hw₀re]; exact Real.log_lt_log (hr'0.trans h3) hzρ
  have hFz : F w₀ = f z := by rw [hF]; beta_reduce; rw [hw₀, Complex.exp_log hzc]; congr 1; ring
  have h4 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := F) (z := w₀) (a := M * δ) (b := M)
    hlog ⟨hw₀1.le, (hw₀2.trans hlogρ).le⟩ ⟨fun w hw => ((hd w hw.2.le).differentiableWithinAt), fun w hw => ?_⟩ ?_ ?_ ?_
  · rw [hFz] at h4
    set t : ℝ := (w₀.re - Real.log r') / (Real.log R' - Real.log r') with ht
    have ht0 : 0 < t := div_pos (by linarith) hdpos
    have ht1 : ω ≤ 1 - t := by
      rw [hω, ht]
      have : (w₀.re - Real.log r') / (Real.log R' - Real.log r') ≤ (Real.log ρ - Real.log r') / (Real.log R' - Real.log r') := by
        gcongr
      linarith
    refine h4.trans ?_
    have h5 : (M * δ) ^ (1 - t) * M ^ t = M * δ ^ (1 - t) := by
      rw [Real.mul_rpow hM hδ.le, mul_right_comm, ← Real.rpow_add' hM (by norm_num), sub_add_cancel, Real.rpow_one]
    rw [h5]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ht1) hM
  · -- continuity on the closed strip
    have h5 : w ∈ {w : ℂ | w.re ≤ Real.log R'} := by
      refine closure_minimal (fun w hw => ?_) (isClosed_le Complex.continuous_re continuous_const) hw
      exact hw.2.le
    exact (hd w h5).continuousAt.continuousWithinAt
  · refine ⟨M, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact h1 _ (hmem w hw.2)
  · intro w hw
    have hw' : w.re = Real.log r' := hw
    refine h2 _ ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm, hw', Real.exp_log hr'0]; exact hr'r
  · intro w hw
    have hw' : w.re = Real.log R' := hw
    exact h1 _ (hmem w hw'.le)

/-- **Theorem on two constants (Section 4.2, Step 5, "Decay").** Let `G` be a connected open set, `ball c r ⊆ G` a disc, and
`K ⊆ G` a compact set. There is an exponent `ω > 0`, which depends on these sets only, such that every analytic function
that is at most `M` in `G` and at most `M δ` in the disc is at most `M δ^ω` on `K`. With `δ = e^(-m R)` this is the bound
`M e^(-m ω R)`. -/
theorem two_constants {G : Set ℂ} (hG : IsOpen G) (hGc : IsPreconnected G) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : ball c r ⊆ G) {K : Set ℂ} (hK : IsCompact K) (hKG : K ⊆ G) : ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧
      ∀ (f : ℂ → ℂ) (M δ : ℝ), DifferentiableOn ℂ f G → 0 ≤ M → 0 < δ → δ ≤ 1 → (∀ z ∈ G, ‖f z‖ ≤ M) →
        (∀ z ∈ ball c r, ‖f z‖ ≤ M * δ) → ∀ z ∈ K, ‖f z‖ ≤ M * δ ^ ω := by
  -- the property of a set `t` of points
  set P : Set ℂ → Prop := fun t => ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧ ∀ (f : ℂ → ℂ) (M δ : ℝ), DifferentiableOn ℂ f G → 0 ≤ M → 0 < δ →
    δ ≤ 1 → (∀ z ∈ G, ‖f z‖ ≤ M) → (∀ z ∈ ball c r, ‖f z‖ ≤ M * δ) → ∀ z ∈ t, ‖f z‖ ≤ M * δ ^ ω with hP
  have hPmono : ∀ s t : Set ℂ, s ⊆ t → P t → P s := fun s t hst ⟨ω, h1, h2, h3⟩ =>
    ⟨ω, h1, h2, fun f M δ h4 h5 h6 h7 h8 h9 z hz => h3 f M δ h4 h5 h6 h7 h8 h9 z (hst hz)⟩
  -- the points with a neighbourhood that has the property
  set A : Set ℂ := {z | ∃ ρ > 0, P (ball z ρ)} with hA
  have hAo : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ρ, hρ, h⟩
    refine ⟨ρ, hρ, fun z' hz' => ⟨ρ - dist z' z, sub_pos.2 hz', hPmono _ _ ?_ h⟩⟩
    exact ball_subset_ball' (by linarith)
  have hcA : c ∈ A := ⟨r, hr, 1, one_pos, le_rfl, fun f M δ _ _ _ _ _ h z hz => by rw [Real.rpow_one]; exact h z hz⟩
  have hsub : G ⊆ A := by
    refine hGc.subset_of_closure_inter_subset hAo ⟨c, hB (mem_ball_self hr), hcA⟩ ?_
    rintro z ⟨hzA, hzG⟩
    obtain ⟨R, hR, hRG⟩ := Metric.isOpen_iff.1 hG z hzG
    -- a point of `A` close to `z`
    obtain ⟨z', ⟨ρ', hρ', ω', hω'0, hω'1, h'⟩, hzz'⟩ := Metric.mem_closure_iff.1 hzA (R / 8) (by positivity)
    obtain ⟨ω, hω0, hω1, h⟩ := three_circles (r := ρ') (ρ := R / 4) (R := R / 2) hρ' (by positivity) (by linarith)
    have hb1 : ball z' (R / 2) ⊆ G := by
      refine (ball_subset_ball' ?_).trans hRG
      rw [dist_comm]; linarith
    refine ⟨R / 8, by positivity, ω' * ω, by positivity, by nlinarith, fun f M δ h4 h5 h6 h7 h8 h9 w hw => ?_⟩
    have h10 := h z' f M (δ ^ ω') (h4.mono hb1) h5 (Real.rpow_pos_of_pos h6 _) (Real.rpow_le_one h6.le h7 hω'0.le)
      (fun x hx => h8 x (hb1 hx)) (h' f M δ h4 h5 h6 h7 h8 h9) w (by
        have h11 : dist w z < R / 8 := hw
        rw [mem_ball]
        calc dist w z' ≤ dist w z + dist z z' := dist_triangle _ _ _
          _ < R / 4 := by linarith)
    rwa [← Real.rpow_mul h6.le] at h10
  -- compactness
  refine hK.induction_on (p := P) ?_ (fun s t hst h => hPmono s t hst h) ?_ fun z hz => ?_
  · exact ⟨1, one_pos, le_rfl, fun f M δ _ _ _ _ _ _ z hz => absurd hz (notMem_empty z)⟩
  · rintro s t ⟨ω₁, h1, h1', h2⟩ ⟨ω₂, h3, h3', h4⟩
    refine ⟨min ω₁ ω₂, lt_min h1 h3, (min_le_left _ _).trans h1', fun f M δ h5 h6 h7 h8 h9 h10 z hz => ?_⟩
    rcases hz with hz | hz
    · exact (h2 f M δ h5 h6 h7 h8 h9 h10 z hz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge h7 h8 (min_le_left _ _)) h6)
    · exact (h4 f M δ h5 h6 h7 h8 h9 h10 z hz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge h7 h8 (min_le_right _ _)) h6)
  · obtain ⟨ρ, hρ, h⟩ := hsub (hKG hz)
    exact ⟨ball z ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hρ), h⟩

/-- A family of functions `C s` on `U` is admissible with the decay rate `m`: the functions are analytic, bounded on every
compact subset of `U` uniformly in `s`, and at most `M₀ e^(-m R s)` in the disc `ball c r`. -/
def DecaysInDisc {S : Type*} (U : Set ℂ) (c : ℂ) (r : ℝ) (C : S → ℂ → ℂ) (R : S → ℝ) (m : ℝ) : Prop :=
  (∀ s, 0 ≤ R s) ∧ (∀ s, DifferentiableOn ℂ (C s) U) ∧ (∀ K ⊆ U, IsCompact K → ∃ M, ∀ s, ∀ z ∈ K, ‖C s z‖ ≤ M) ∧
    ∃ M₀, ∀ s, ∀ z ∈ ball c r, ‖C s z‖ ≤ M₀ * Real.exp (-(m * R s))

/-- **Exponential decay extends from a disc to the whole domain.** `U` is a connected open set, `ball c r ⊆ U` a disc and
`K ⊆ U` a compact set. There is `ω > 0`, **which depends on these sets only**, with the following property. Let `C s` be any
family of analytic functions on `U` (`s` stands for the size of the system and the positions of the supports, `R s ≥ 0` for the
diameter of the union of the supports) that is bounded on compact subsets of `U`, uniformly in `s`, and at most `M₀ e^(-m R s)`
in the disc. Then `|C s| ≤ C₀ e^(-m ω R s)` on `K`, with a constant `C₀` that does not depend on `s`. -/
theorem decay_extends.{u} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : ball c r ⊆ U) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) : ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧
      ∀ (S : Type u) (C : S → ℂ → ℂ) (R : S → ℝ) (m : ℝ), 0 < m → DecaysInDisc U c r C R m →
        ∃ C₀, ∀ s, ∀ z ∈ K, ‖C s z‖ ≤ C₀ * Real.exp (-(m * ω * R s)) := by
  set P : Set ℂ → Prop := fun t => ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧
    ∀ (S : Type u) (C : S → ℂ → ℂ) (R : S → ℝ) (m : ℝ), 0 < m → DecaysInDisc U c r C R m →
        ∃ C₀, ∀ s, ∀ z ∈ t, ‖C s z‖ ≤ C₀ * Real.exp (-(m * ω * R s)) with hP
  have hPmono : ∀ s t : Set ℂ, s ⊆ t → P t → P s := fun s t hst ⟨ω, h1, h1', h2⟩ =>
    ⟨ω, h1, h1', fun S C R m hm h => by
      obtain ⟨C₀, h3⟩ := h2 S C R m hm h
      exact ⟨C₀, fun s' z hz => h3 s' z (hst hz)⟩⟩
  set A : Set ℂ := {z | ∃ ρ > 0, P (ball z ρ)} with hA
  have hAo : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ρ, hρ, h⟩
    refine ⟨ρ, hρ, fun z' hz' => ⟨ρ - dist z' z, sub_pos.2 hz', hPmono _ _ ?_ h⟩⟩
    exact ball_subset_ball' (by linarith)
  have hsub : U ⊆ A := by
    refine hUc.subset_of_closure_inter_subset hAo ⟨c, hB (mem_ball_self hr), r, hr, 1, one_pos, le_rfl,
      fun S C R m _ h => by simpa only [mul_one] using h.2.2.2⟩ ?_
    rintro z ⟨hzA, hzU⟩
    obtain ⟨R₁, hR₁, hRU⟩ := Metric.isOpen_iff.1 hU z hzU
    have hcb : closedBall z (R₁ / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hRU
    obtain ⟨z', ⟨ρ', hρ', ω', hω'0, hω'1, h'⟩, hzz'⟩ := Metric.mem_closure_iff.1 hzA (R₁ / 16) (by positivity)
    obtain ⟨ω, hω0, hω1, h⟩ := three_circles (r := ρ') (ρ := R₁ / 8) (R := R₁ / 4) hρ' (by positivity) (by linarith)
    have hb1 : ball z' (R₁ / 4) ⊆ closedBall z (R₁ / 2) := by
      refine (ball_subset_ball' ?_).trans ball_subset_closedBall
      rw [dist_comm]; linarith
    refine ⟨R₁ / 16, by positivity, ω' * ω, by positivity, by nlinarith, fun S C R m hm hfam => ?_⟩
    obtain ⟨C', hC'⟩ := h' S C R m hm hfam
    obtain ⟨M, hM⟩ := hfam.2.2.1 _ hcb (isCompact_closedBall z (R₁ / 2))
    refine ⟨max (max M C') 0, fun s w hw => ?_⟩
    have hexp1 : Real.exp (-(m * ω' * R s)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (hfam.1 s)))
    have h10 := h z' (C s) (max (max M C') 0) (Real.exp (-(m * ω' * R s))) ((hfam.2.1 s).mono (hb1.trans hcb))
      (le_max_right _ _) (Real.exp_pos _) hexp1 (fun x hx => (hM s x (hb1 hx)).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (fun x hx => (hC' s x hx).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_pos _).le))
      w (by
        have h11 : dist w z < R₁ / 16 := hw
        rw [mem_ball]
        calc dist w z' ≤ dist w z + dist z z' := dist_triangle _ _ _
          _ < R₁ / 8 := by linarith)
    refine h10.trans (le_of_eq ?_)
    rw [← Real.exp_mul]; congr 2; ring
  refine hK.induction_on (p := P) ?_ (fun s t hst h => hPmono s t hst h) ?_ fun z hz => ?_
  · exact ⟨1, one_pos, le_rfl, fun S C R m _ _ => ⟨0, fun s z hz => absurd hz (notMem_empty z)⟩⟩
  · rintro s t ⟨ω₁, h1, h1', h2⟩ ⟨ω₂, h3, h3', h4⟩
    refine ⟨min ω₁ ω₂, lt_min h1 h3, (min_le_left _ _).trans h1', fun S C R m hm hfam => ?_⟩
    obtain ⟨C₁, h5⟩ := h2 S C R m hm hfam
    obtain ⟨C₂, h6⟩ := h4 S C R m hm hfam
    refine ⟨max (max C₁ C₂) 0, fun s' z hz => ?_⟩
    have hle : ∀ (C' ω' : ℝ), C' ≤ max (max C₁ C₂) 0 → min ω₁ ω₂ ≤ ω' →
        C' * Real.exp (-(m * ω' * R s')) ≤ max (max C₁ C₂) 0 * Real.exp (-(m * min ω₁ ω₂ * R s')) := fun C' ω' h7 h8 =>
      (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hm.le) (hfam.1 s'))))
        (le_max_right _ _))
    rcases hz with hz | hz
    · exact (h5 s' z hz).trans (hle _ _ ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _))
    · exact (h6 s' z hz).trans (hle _ _ ((le_max_right _ _).trans (le_max_left _ _)) (min_le_right _ _))
  · obtain ⟨ρ, hρ, h⟩ := hsub (hKU hz)
    exact ⟨ball z ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hρ), h⟩

end TwoConstants


/-! ### The correlation functions of the infinite system -/

section VitaliDomain

variable {α : Type*} {l : Filter α}

/-- Theorem of Vitali in a disc with any centre. -/
lemma vitali_ball [l.NeBot] {f : α → ℂ → ℂ} {c : ℂ} {r δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ᶠ n in l, DifferentiableOn ℂ (f n) (ball c r))
    (hb : ∀ s < r, ∃ C, ∀ᶠ n in l, ∀ z ∈ ball c s, ‖f n z‖ ≤ C)
    (hlim : ∀ t : ℝ, 0 < t → t < δ → ∃ a, Tendsto (fun n => f n (c + t)) l (𝓝 a)) :
    ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn f F l (ball c r) := by
  have hmem : ∀ z s, z ∈ ball (0 : ℂ) s → c + z ∈ ball c s := fun z s hz => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hz
  obtain ⟨F, -, hF⟩ := vitali (φ := l) (f := fun n z => f n (c + z)) (r := r) hδ (fun s hs => by
      filter_upwards [hf] with n hn
      exact hn.comp ((differentiable_id.const_add c).differentiableOn) fun z hz =>
        ball_subset_ball hs.le (hmem z s hz))
    (fun s hs => by
      obtain ⟨C, hC⟩ := hb s hs
      exact ⟨C, hC.mono fun n hn z hz => hn _ (hmem z s hz)⟩) hlim
  refine ⟨fun z => F (z - c), ?_⟩
  have h1 := hF.comp (fun z => z - c) (t := ball c r) (fun z hz => by
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz) (continuous_id.sub continuous_const).continuousOn
  refine h1.congr fun n z _ => ?_
  simp only [Function.comp_apply, add_sub_cancel]

/-- **Theorem of Vitali on a connected domain.** Analytic functions that are bounded on compact sets and converge on a short
segment to the right of one point converge locally uniformly in the whole domain to an analytic function. -/
theorem vitali_domain [l.NeBot] {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {f : α → ℂ → ℂ}
    (hf : ∀ᶠ n in l, DifferentiableOn ℂ (f n) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ C, ∀ᶠ n in l, ∀ z ∈ K, ‖f n z‖ ≤ C) {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : c ∈ U)
    (hlim : ∀ t : ℝ, 0 < t → t < r → ∃ a, Tendsto (fun n => f n (c + t)) l (𝓝 a)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ TendstoLocallyUniformlyOn f F l U := by
  -- a disc in which the functions converge on a segment
  have hdisc : ∀ (z : ℂ) (R δ : ℝ), 0 < δ → ball z R ⊆ U →
      (∀ t : ℝ, 0 < t → t < δ → ∃ a, Tendsto (fun n => f n (z + t)) l (𝓝 a)) →
      ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn f F l (ball z R) := fun z R δ hδ hR h =>
    vitali_ball hδ (hf.mono fun n hn => hn.mono hR) (fun s hs => by
      obtain ⟨C, hC⟩ := hb (closedBall z s) ((closedBall_subset_ball hs).trans hR) (isCompact_closedBall z s)
      exact ⟨C, hC.mono fun n hn w hw => hn w (ball_subset_closedBall hw)⟩) h
  set A : Set ℂ := {z | ∃ ρ > 0, ∀ w ∈ ball z ρ, ∃ a, Tendsto (fun n => f n w) l (𝓝 a)} with hA
  have hAo : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ρ, hρ, h⟩
    exact ⟨ρ, hρ, fun z' hz' => ⟨ρ - dist z' z, sub_pos.2 hz', fun w hw =>
      h w (ball_subset_ball' (by linarith) hw)⟩⟩
  have hsub : U ⊆ A := by
    refine hUc.subset_of_closure_inter_subset hAo ⟨c, hc, ?_⟩ ?_
    · obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU c hc
      obtain ⟨F, hF⟩ := hdisc c R r hr hRU hlim
      exact ⟨R, hR, fun w hw => ⟨_, hF.tendsto_at hw⟩⟩
    · rintro z ⟨hzA, hzU⟩
      obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU z hzU
      obtain ⟨z', ⟨ρ, hρ, h⟩, hzz'⟩ := Metric.mem_closure_iff.1 hzA (R / 4) (by positivity)
      obtain ⟨F, hF⟩ := hdisc z' (R / 2) ρ hρ ((ball_subset_ball' (by rw [dist_comm]; linarith)).trans hRU) fun t ht0 ht =>
        h _ (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht)
      refine ⟨R / 4, by positivity, fun w hw => ⟨_, hF.tendsto_at (a := w) ?_⟩⟩
      have h11 : dist w z < R / 4 := hw
      rw [mem_ball]
      calc dist w z' ≤ dist w z + dist z z' := dist_triangle _ _ _
        _ < R / 2 := by linarith
  have hch : ∀ z : ℂ, ∃ a, z ∈ U → Tendsto (fun n => f n z) l (𝓝 a) := fun z => by
    by_cases hz : z ∈ U
    · obtain ⟨ρ, hρ, h⟩ := hsub hz
      obtain ⟨a, ha⟩ := h z (mem_ball_self hρ)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose F hF using hch
  have hloc : TendstoLocallyUniformlyOn f F l U := by
    intro u hu z hz
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU z hz
    obtain ⟨G, hG⟩ := hdisc z R R hR hRU fun t ht0 ht => ⟨_, hF _ (hRU (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht))⟩
    have hGF : EqOn G F (ball z R) := fun w hw => tendsto_nhds_unique (hG.tendsto_at hw) (hF w (hRU hw))
    obtain ⟨t, ht, h1⟩ := (hG.congr_right hGF) u hu z (mem_ball_self hR)
    rw [isOpen_ball.nhdsWithin_eq (mem_ball_self hR)] at ht
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h1⟩
  exact ⟨F, hloc.differentiableOn hf hU, hloc⟩

end VitaliDomain

section Correlations

/-- The union of the half-plane `Im ζ > 0` with the disc `|ζ| < 1`. -/
def halfPlaneAndDisc : Set ℂ := {ζ | 0 < ζ.im ∨ ‖ζ‖ < 1}

lemma isOpen_halfPlaneAndDisc : IsOpen halfPlaneAndDisc := by
  have h1 : halfPlaneAndDisc = {ζ : ℂ | 0 < ζ.im} ∪ {ζ : ℂ | ‖ζ‖ < 1} := by ext ζ; rfl
  rw [h1]
  exact (isOpen_lt continuous_const Complex.continuous_im).union (isOpen_lt continuous_norm continuous_const)

lemma isPreconnected_halfPlaneAndDisc : IsPreconnected halfPlaneAndDisc := by
  have h1 : halfPlaneAndDisc = {ζ : ℂ | 0 < ζ.im} ∪ ball (0 : ℂ) 1 := by
    ext ζ
    change (0 < ζ.im ∨ ‖ζ‖ < 1) ↔ (0 < ζ.im ∨ ζ ∈ ball (0 : ℂ) 1)
    rw [mem_ball_zero_iff]
  rw [h1]
  refine IsPreconnected.union (((1 / 2 : ℝ) : ℂ) * Complex.I) ?_ ?_ (convex_halfSpace_im_gt 0).isPreconnected
    (convex_ball _ _).isPreconnected
  · change 0 < (((1 / 2 : ℝ) : ℂ) * Complex.I).im
    simp
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; norm_num

/-- **Correlation functions in the infinite volume (Theorem 3 (d), Section 4.2, Step 5) from its inputs.** `Γ L q ζ ε` is the
function of Eq. (4.17) of the text, `log Z_L[ζ + ∑ ε j f j] - log Z_L(ζ)`, for a torus of the size `L` and sources `f j ≥ 0` in the positions `q`; `R q` is
the diameter of the union of the supports. The truncated correlation functions are, up to a factor, the mixed derivatives
`mixed (j :: l) (Γ L q ζ) 0`, for any list `j :: l` of sources. Hypotheses, for `L ≥ L₀` and all `q`:
* `hΓ`, `hsign`: for `Im ζ > 0` the function is analytic for `∑ |ε j| < Im ζ`, and `Im ∂Γ/∂ε i ≤ 0` there for **every single** `i`
  (this is Theorem 1 with fields that depend on the site);
* `hfirst`: the first derivative at `ε = 0` is bounded on compact subsets of the half-plane, uniformly in `L` and `q` (translation
  invariance and the convergence of the free energy);
* `hT`: the correlation functions are analytic in `ζ` in the union of the half-plane and the disc `|ζ| < 1`;
* `hdisc`, `hconv` (Proposition 4): in the disc they are at most `M₀ e^(-m₀ R q)`, and they converge for `L → ∞` at real `0 < ζ < 1`.
Conclusion: the correlation functions converge for `L → ∞` in the whole domain, locally uniformly, and the limits `T q` are
analytic. For every compact subset `K` of the domain there is `ω > 0`, **the same for every number of sources** (it is chosen before the index type `ι` of the
sources and the type `Q` of the positions), such that the correlation functions of the finite and of the infinite systems are at most `C₀ e^(-m₀ ω R q)` on `K`. -/
theorem correlations_decay {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ halfPlaneAndDisc) :
    ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧ ∀ {Q ι : Type} [Fintype ι] [DecidableEq ι] (Γ : ℝ → Q → ℂ → (ι → ℂ) → ℂ) (R : Q → ℝ) (j : ι) (l : List ι) (L₀ M₀ m₀ : ℝ),
      (∀ q, 0 ≤ R q) → 0 < m₀ →
      (∀ L q ζ, L₀ ≤ L → 0 < ζ.im → AnalyticOnNhd ℂ (Γ L q ζ) (srcBall ζ.im)) →
      (∀ L q ζ, L₀ ≤ L → 0 < ζ.im → ∀ ε ∈ srcBall ζ.im, ∀ i, (pd i (Γ L q ζ) ε).im ≤ 0) →
      (∀ K' : Set ℂ, IsCompact K' → (∀ ζ ∈ K', 0 < ζ.im) → ∃ B, ∀ L q, L₀ ≤ L → ∀ ζ ∈ K', ‖pd j (Γ L q ζ) 0‖ ≤ B) →
      (∀ L q, L₀ ≤ L → DifferentiableOn ℂ (fun ζ => mixed (j :: l) (Γ L q ζ) 0) halfPlaneAndDisc) →
      (∀ L q, L₀ ≤ L → ∀ ζ : ℂ, ‖ζ‖ < 1 → ‖mixed (j :: l) (Γ L q ζ) 0‖ ≤ M₀ * Real.exp (-(m₀ * R q))) →
      (∀ q, ∀ x : ℝ, 0 < x → x < 1 → ∃ a, Tendsto (fun L => mixed (j :: l) (Γ L q x) 0) atTop (𝓝 a)) →
      ∃ (T : Q → ℂ → ℂ) (C₀ : ℝ),
        (∀ q, DifferentiableOn ℂ (T q) halfPlaneAndDisc ∧
          TendstoLocallyUniformlyOn (fun L ζ => mixed (j :: l) (Γ L q ζ) 0) (T q) atTop halfPlaneAndDisc) ∧
        (∀ L q, L₀ ≤ L → ∀ ζ ∈ K, ‖mixed (j :: l) (Γ L q ζ) 0‖ ≤ C₀ * Real.exp (-(m₀ * ω * R q))) ∧
        ∀ q, ∀ ζ ∈ K, ‖T q ζ‖ ≤ C₀ * Real.exp (-(m₀ * ω * R q)) := by
  have hdiscU : ball (0 : ℂ) 1 ⊆ halfPlaneAndDisc := fun ζ hζ => Or.inr (mem_ball_zero_iff.1 hζ)
  obtain ⟨ω, hω0, hω1, hω⟩ := decay_extends.{0} isOpen_halfPlaneAndDisc isPreconnected_halfPlaneAndDisc one_pos hdiscU hK hKU
  refine ⟨ω, hω0, hω1, ?_⟩
  intro Q ι _ _ Γ R j l L₀ M₀ m₀ hR hm₀ hΓ hsign hfirst hT hdisc hconv
  -- bounds on compact subsets, uniform in the size and the positions
  have hbound : ∀ K' ⊆ halfPlaneAndDisc, IsCompact K' → ∃ M, ∀ L q, L₀ ≤ L → ∀ ζ ∈ K', ‖mixed (j :: l) (Γ L q ζ) 0‖ ≤ M := by
    intro K' hK'U hK'
    -- near the real axis the points of `K'` lie in the disc
    obtain ⟨η, hη, hηdisc⟩ : ∃ η > 0, ∀ ζ ∈ K', ζ.im < η → ‖ζ‖ < 1 := by
      have h1 : IsCompact (K' ∩ {ζ : ℂ | 1 ≤ ‖ζ‖}) := hK'.inter_right (isClosed_le continuous_const continuous_norm)
      by_cases h2 : (K' ∩ {ζ : ℂ | 1 ≤ ‖ζ‖}).Nonempty
      · obtain ⟨ζ₀, hζ₀, hmin⟩ := h1.exists_isMinOn h2 Complex.continuous_im.continuousOn
        have h3 : 0 < ζ₀.im := (hK'U hζ₀.1).resolve_right (not_lt.2 hζ₀.2)
        refine ⟨ζ₀.im, h3, fun ζ hζ h4 => ?_⟩
        by_contra h5
        exact absurd (hmin ⟨hζ, not_lt.1 h5⟩) (not_le.2 h4)
      · refine ⟨1, one_pos, fun ζ hζ _ => ?_⟩
        by_contra h5
        exact h2 ⟨ζ, hζ, not_lt.1 h5⟩
    have hK'' : IsCompact (K' ∩ {ζ : ℂ | η ≤ ζ.im}) := hK'.inter_right (isClosed_le continuous_const Complex.continuous_im)
    obtain ⟨B, hBd⟩ := hfirst _ hK'' fun ζ hζ => hη.trans_le hζ.2
    refine ⟨max (3 * (2 * (l.length + 1) / η) ^ l.length * max B 0) (max M₀ 0), fun L q hL ζ hζ => ?_⟩
    rcases le_or_gt η ζ.im with h1 | h1
    · have h2 : 0 < ζ.im := hη.trans_le h1
      refine le_trans ?_ (le_max_left _ _)
      refine (norm_mixed_le_of_sign h2 (hΓ L q ζ hL h2) (hsign L q ζ hL h2) j l).trans ?_
      have h3 : ‖pd j (Γ L q ζ) 0‖ ≤ max B 0 := (hBd L q hL ζ ⟨hζ, h1⟩).trans (le_max_left _ _)
      gcongr
    · refine le_trans ?_ (le_max_right _ _)
      refine (hdisc L q hL ζ (hηdisc ζ hζ h1)).trans ?_
      have h3 : Real.exp (-(m₀ * R q)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hm₀.le (hR q)))
      calc M₀ * Real.exp (-(m₀ * R q)) ≤ max M₀ 0 * Real.exp (-(m₀ * R q)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ max M₀ 0 * 1 := mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
        _ = max M₀ 0 := mul_one _
  -- decay, for the family labelled by the size and the positions
  obtain ⟨C₀, hC₀⟩ := hω ({L : ℝ // L₀ ≤ L} × Q) (fun s ζ => mixed (j :: l) (Γ s.1 s.2 ζ) 0) (fun s => R s.2) m₀ hm₀
    ⟨fun s => hR s.2, fun s => hT s.1 s.2 s.1.2, fun K' h1 h2 => by
      obtain ⟨M, hM⟩ := hbound K' h1 h2
      exact ⟨M, fun s => hM s.1 s.2 s.1.2⟩, M₀, fun s ζ hζ => hdisc s.1 s.2 s.1.2 ζ (mem_ball_zero_iff.1 hζ)⟩
  -- convergence
  have hconvU : ∀ q, ∃ T : ℂ → ℂ, DifferentiableOn ℂ T halfPlaneAndDisc ∧
      TendstoLocallyUniformlyOn (fun L ζ => mixed (j :: l) (Γ L q ζ) 0) T atTop halfPlaneAndDisc := fun q =>
    vitali_domain (l := (atTop : Filter ℝ)) isOpen_halfPlaneAndDisc isPreconnected_halfPlaneAndDisc
      (by filter_upwards [eventually_ge_atTop L₀] with L hL; exact hT L q hL)
      (fun K' h1 h2 => by
        obtain ⟨M, hM⟩ := hbound K' h1 h2
        exact ⟨M, by filter_upwards [eventually_ge_atTop L₀] with L hL; exact hM L q hL⟩)
      (c := 0) one_pos (hdiscU (mem_ball_self one_pos)) fun t ht0 ht => by rw [zero_add]; exact hconv q t ht0 ht
  choose T hT1 hT2 using hconvU
  have hfin : ∀ L q, L₀ ≤ L → ∀ ζ ∈ K, ‖mixed (j :: l) (Γ L q ζ) 0‖ ≤ C₀ * Real.exp (-(m₀ * ω * R q)) :=
    fun L q hL ζ hζ => hC₀ (⟨L, hL⟩, q) ζ hζ
  refine ⟨T, C₀, fun q => ⟨hT1 q, hT2 q⟩, hfin, fun q ζ hζ => ?_⟩
  refine le_of_tendsto ((hT2 q).tendsto_at (hKU hζ)).norm ?_
  filter_upwards [eventually_ge_atTop L₀] with L hL
  exact hfin L q hL ζ hζ

end Correlations

end FalseVacuum
