import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The decay of the metastable state determines the equation of state

`zeta = log x`, `F zeta = f_- (exp zeta)`; the sector `|arg x| < a` becomes the strip
`|Im zeta| < a`, with `a = pi * (Delta - 1/2)`, so `a > pi` exactly when `Delta > 3/2`.
-/

open Filter Topology Set Complex
open scoped Real

namespace MetastableDecay

/-- The open horizontal strip `|Im z| < a`. -/
def strip (a : ℝ) : Set ℂ := {z | |z.im| < a}

lemma isOpen_strip (a : ℝ) : IsOpen (strip a) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma convex_strip (a : ℝ) : Convex ℝ (strip a) := by
  have h : strip a = Complex.imLm ⁻¹' (Ioo (-a) a) := by
    ext z
    simp [strip, abs_lt]
  rw [h]
  exact (convex_Ioo (-a) a).linear_preimage Complex.imLm

/-- Identity theorem on the strip: a holomorphic function that vanishes on a real interval
vanishes on the whole strip. -/
lemma eq_zero_of_real_interval {b : ℝ} (hb : 0 < b) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (strip b)) {u0 u1 : ℝ} (hu : u0 < u1)
    (h0 : ∀ u : ℝ, u0 < u → u < u1 → G (u : ℂ) = 0) : ∀ z ∈ strip b, G z = 0 := by
  have hA : AnalyticOnNhd ℂ G (strip b) := hG.analyticOnNhd (isOpen_strip b)
  obtain ⟨m, hm0, hm1⟩ := exists_between hu
  have hm : (m : ℂ) ∈ strip b := by simp [strip, hb]
  have ht : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] m) (𝓝[≠] (m : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto m).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  have hev : ∀ᶠ u : ℝ in 𝓝[≠] m, G (u : ℂ) = 0 := by
    have h : ∀ᶠ u : ℝ in 𝓝 m, u0 < u ∧ u < u1 := (eventually_gt_nhds hm0).and (eventually_lt_nhds hm1)
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun u hu => h0 u hu.1 hu.2
  have hfreq : ∃ᶠ z in 𝓝[≠] (m : ℂ), G z = 0 := ht.frequently hev.frequently
  exact fun z hz => hA.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_strip b).isPreconnected hm hfreq hz

/-- Step 1: no decay on an interval of fields implies trivial monodromy on a strip. -/
lemma no_monodromy {a : ℝ} (ha : π < a) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (strip a))
    {u0 u1 : ℝ} (hu : u0 < u1)
    (h1 : ∀ u : ℝ, u0 < u → u < u1 → F ((u : ℂ) + π * I) = F ((u : ℂ) - π * I)) :
    ∀ z ∈ strip (a - π), F (z + π * I) = F (z - π * I) := by
  have hp : ∀ z ∈ strip (a - π), z + π * I ∈ strip a := by
    intro z hz
    simp only [strip, mem_ofPred_eq, abs_lt] at hz ⊢
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    constructor <;> linarith [hz.1, hz.2, Real.pi_pos]
  have hm : ∀ z ∈ strip (a - π), z - π * I ∈ strip a := by
    intro z hz
    simp only [strip, mem_ofPred_eq, abs_lt] at hz ⊢
    simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    constructor <;> linarith [hz.1, hz.2, Real.pi_pos]
  have hd : DifferentiableOn ℂ (fun z => F (z + π * I) - F (z - π * I)) (strip (a - π)) := by
    refine DifferentiableOn.sub ?_ ?_
    · exact hF.comp (differentiableOn_id.add_const _) hp
    · exact hF.comp (differentiableOn_id.sub_const _) hm
  have h := eq_zero_of_real_interval (sub_pos.2 ha) hd hu
    (fun u h0 h1' => sub_eq_zero.2 (h1 u h0 h1'))
  exact fun z hz => sub_eq_zero.1 (h z hz)

lemma log_eq_add {z : ℂ} (hre : z.re < 0) (him : 0 ≤ z.im) :
    Complex.log z = Complex.log (-z) + π * I := by
  have h : arg (-z) = arg z - π := by
    rw [Complex.arg_neg_eq_arg_sub_pi_iff]
    rcases him.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, hre⟩
  simp only [Complex.log]
  rw [norm_neg, h]
  push_cast
  ring

lemma log_eq_sub {z : ℂ} (him : z.im < 0) :
    Complex.log z = Complex.log (-z) - π * I := by
  have h : arg (-z) = arg z + π := Complex.arg_neg_eq_arg_add_pi_of_im_neg him
  simp only [Complex.log]
  rw [norm_neg, h]
  push_cast
  ring

/-- Step 2: with trivial monodromy, `z ↦ F (log z)` is holomorphic on the punctured plane. -/
lemma differentiableAt_comp_log {a : ℝ} (ha : π < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip a))
    (hG : ∀ z ∈ strip (a - π), F (z + π * I) = F (z - π * I)) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun w => F (Complex.log w)) z := by
  have hFat : ∀ w ∈ strip a, DifferentiableAt ℂ F w := fun w hw =>
    hF.differentiableAt ((isOpen_strip a).mem_nhds hw)
  by_cases hs : z ∈ slitPlane
  · have h1 : Complex.log z ∈ strip a := by
      simp only [strip, mem_ofPred_eq, Complex.log_im]
      exact (Complex.abs_arg_le_pi z).trans_lt ha
    exact (hFat _ h1).comp z (Complex.differentiableAt_log hs)
  · have hs' : z.re < 0 ∧ z.im = 0 := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      refine ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩
      intro h
      exact hz (Complex.ext h hs.2)
    have hneg : -z ∈ slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simpa using hs'.1
    have harg : arg (-z) = 0 := by
      rw [Complex.arg_eq_zero_iff]
      constructor
      · simpa using hs'.1.le
      · simpa using hs'.2
    have hcont : ContinuousAt (fun w : ℂ => arg (-w)) z :=
      ContinuousAt.comp (f := fun w : ℂ => -w) (Complex.continuousAt_arg hneg)
        continuous_neg.continuousAt
    have hev1 : ∀ᶠ w in 𝓝 z, |arg (-w)| < a - π := by
      have h : ContinuousAt (fun w : ℂ => |arg (-w)|) z := hcont.abs
      refine h.eventually_lt continuousAt_const ?_
      simp only [harg, abs_zero]
      linarith
    have hev2 : ∀ᶠ w : ℂ in 𝓝 z, w.re < 0 :=
      Complex.continuous_re.continuousAt.eventually_lt continuousAt_const hs'.1
    have hd : DifferentiableAt ℂ (fun w => F (Complex.log (-w) + π * I)) z := by
      have h1 : Complex.log (-z) + π * I ∈ strip a := by
        simp [strip, Complex.log_im, harg, abs_of_pos Real.pi_pos, ha]
      have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (-w) + π * I) z :=
        (DifferentiableAt.comp z (f := fun w : ℂ => -w) (Complex.differentiableAt_log hneg)
          differentiableAt_id.neg).add_const _
      exact DifferentiableAt.comp z (f := fun w : ℂ => Complex.log (-w) + π * I) (hFat _ h1) h2
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hev1, hev2] with w hw1 hw2
    by_cases him : 0 ≤ w.im
    · rw [log_eq_add hw2 him]
    · rw [log_eq_sub (not_le.1 him)]
      have h : Complex.log (-w) ∈ strip (a - π) := by
        simpa [strip, Complex.log_im] using hw1
      exact (hG _ h).symm

lemma growth_tendsto {κ : ℝ} (C L : ℝ) (hκ : κ < 1) :
    Tendsto (fun r : ℝ => (C * Real.exp (κ * Real.log r) + L) / r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => Real.exp ((κ - 1) * Real.log r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Real.tendsto_log_atTop.const_mul_atTop_of_neg (by linarith))
  have h2 : Tendsto (fun r : ℝ => L / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun r : ℝ => C * Real.exp ((κ - 1) * Real.log r) + L / r) atTop (𝓝 0) := by
    simpa using (h1.const_mul C).add h2
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [sub_mul, one_mul, Real.exp_sub, Real.exp_log hr]
  ring

/-- Step 3: a function holomorphic on the punctured plane, bounded near the origin and of
sublinear growth at infinity, is constant (removable singularity and Liouville). -/
lemma const_of_sublinear {g : ℂ → ℂ} (hd : ∀ z, z ≠ 0 → DifferentiableAt ℂ g z)
    {M : ℝ} (hM : ∀ z, z ≠ 0 → ‖z‖ ≤ 1 → ‖g z‖ ≤ M)
    {C κ : ℝ} (hκ : κ < 1) (hC : ∀ z, 1 ≤ ‖z‖ → ‖g z‖ ≤ C * Real.exp (κ * Real.log ‖z‖)) :
    ∃ c, ∀ z, z ≠ 0 → g z = c := by
  obtain ⟨gt, hgt⟩ : ∃ gt : ℂ → ℂ, gt = Function.update g 0 (limUnder (𝓝[≠] (0:ℂ)) g) := ⟨_, rfl⟩
  have hball : DifferentiableOn ℂ gt (Metric.ball 0 1) := by
    rw [hgt]
    refine Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds _ one_pos) ?_ ?_
    · intro z hz
      exact (hd z (by simpa using hz.2)).differentiableWithinAt
    · refine ⟨M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hM z (by simpa using hz.2) (mem_ball_zero_iff.1 hz.1).le
  have hgt_ne : ∀ z, z ≠ 0 → gt z = g z := fun z hz => by
    rw [hgt]; exact Function.update_of_ne hz _ _
  have hent : Differentiable ℂ gt := by
    intro z
    by_cases hz : z = 0
    · subst hz
      exact hball.differentiableAt (Metric.ball_mem_nhds _ one_pos)
    · refine (hd z hz).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact hgt_ne w hw
  have hds : Differentiable ℂ (dslope gt 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).2 hent.differentiableOn
  have hlim : Tendsto (dslope gt 0) (cocompact ℂ) (𝓝 0) := by
    have hnorm : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
    refine squeeze_zero_norm' ?_ ((growth_tendsto C ‖gt 0‖ hκ).comp hnorm)
    filter_upwards [hnorm.eventually (eventually_ge_atTop 1)] with z hz
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le one_pos hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 hzpos
    rw [dslope_of_ne _ hz0, slope_def_field, hgt_ne z hz0, sub_zero, norm_div]
    simp only [Function.comp]
    exact div_le_div_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (hC z hz) le_rfl)) hzpos.le
  have hzero : ∀ z, dslope gt 0 z = 0 := fun z => hds.apply_eq_of_tendsto_cocompact z hlim
  refine ⟨gt 0, fun z hz => ?_⟩
  have h := hzero z
  rw [dslope_of_ne _ hz, slope_def_field, sub_zero, div_eq_zero_iff] at h
  rcases h with h | h
  · rw [← hgt_ne z hz]
    exact sub_eq_zero.1 h
  · exact absurd h hz

/-- **Main theorem.** If the metastable decay vanishes on an interval of fields (`h1`), the
spontaneous magnetization is finite (`h2`) and the critical isotherm has `κ = 1/δ < 1` (`h3`),
then `F` is constant on the strip `|Im ζ| < a`, provided `a > π`. -/
theorem const_of_no_decay {a : ℝ} (ha : π < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip a))
    (h1 : ∃ u0 u1 : ℝ, u0 < u1 ∧
      ∀ u : ℝ, u0 < u → u < u1 → F ((u : ℂ) + π * I) = F ((u : ℂ) - π * I))
    (h2 : ∃ M : ℝ, ∀ z : ℂ, |z.im| ≤ π → z.re ≤ 0 → ‖F z‖ ≤ M)
    (h3 : ∃ C κ : ℝ, κ < 1 ∧
      ∀ z : ℂ, |z.im| ≤ π → 0 ≤ z.re → ‖F z‖ ≤ C * Real.exp (κ * z.re)) :
    ∃ c : ℂ, ∀ z ∈ strip a, F z = c := by
  obtain ⟨u0, u1, hu, h1⟩ := h1
  obtain ⟨M, h2⟩ := h2
  obtain ⟨C, κ, hκ, h3⟩ := h3
  have hG := no_monodromy ha hF hu h1
  obtain ⟨c, hc⟩ := const_of_sublinear (g := fun w => F (Complex.log w)) (M := M) (C := C) (κ := κ)
    (fun z hz => differentiableAt_comp_log ha hF hG hz)
    (fun z hz hz1 => h2 _ (by rw [Complex.log_im]; exact Complex.abs_arg_le_pi z)
      (by rw [Complex.log_re]; exact Real.log_nonpos (norm_nonneg _) hz1))
    hκ
    (fun z hz => by
      have h := h3 (Complex.log z) (by rw [Complex.log_im]; exact Complex.abs_arg_le_pi z)
        (by rw [Complex.log_re]; exact Real.log_nonneg hz)
      rwa [Complex.log_re] at h)
  refine ⟨c, ?_⟩
  have hreal : ∀ u : ℝ, F (u : ℂ) = c := by
    intro u
    have h : F (Complex.log (Complex.exp u)) = c := hc (Complex.exp u) (Complex.exp_ne_zero _)
    rwa [Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])] at h
  have h := eq_zero_of_real_interval (b := a) (Real.pi_pos.trans ha) (G := fun z => F z - c)
    (hF.sub_const c) (u0 := 0) (u1 := 1) one_pos (fun u _ _ => by simp [hreal u])
  exact fun z hz => sub_eq_zero.1 (h z hz)

/-- **Uniqueness.** Two functions that satisfy the hypotheses on the same strip and have the same
metastable decay on an interval of fields differ by a constant. -/
theorem eq_add_const_of_same_decay {a : ℝ} (ha : π < a) {F₁ F₂ : ℂ → ℂ}
    (hF₁ : DifferentiableOn ℂ F₁ (strip a)) (hF₂ : DifferentiableOn ℂ F₂ (strip a))
    (hdisc : ∃ u0 u1 : ℝ, u0 < u1 ∧ ∀ u : ℝ, u0 < u → u < u1 →
      F₁ ((u : ℂ) + π * I) - F₁ ((u : ℂ) - π * I) = F₂ ((u : ℂ) + π * I) - F₂ ((u : ℂ) - π * I))
    (h2₁ : ∃ M : ℝ, ∀ z : ℂ, |z.im| ≤ π → z.re ≤ 0 → ‖F₁ z‖ ≤ M)
    (h2₂ : ∃ M : ℝ, ∀ z : ℂ, |z.im| ≤ π → z.re ≤ 0 → ‖F₂ z‖ ≤ M)
    (h3₁ : ∃ C κ : ℝ, κ < 1 ∧
      ∀ z : ℂ, |z.im| ≤ π → 0 ≤ z.re → ‖F₁ z‖ ≤ C * Real.exp (κ * z.re))
    (h3₂ : ∃ C κ : ℝ, κ < 1 ∧
      ∀ z : ℂ, |z.im| ≤ π → 0 ≤ z.re → ‖F₂ z‖ ≤ C * Real.exp (κ * z.re)) :
    ∃ c : ℂ, ∀ z ∈ strip a, F₁ z = F₂ z + c := by
  obtain ⟨u0, u1, hu, hdisc⟩ := hdisc
  obtain ⟨M₁, hM₁⟩ := h2₁
  obtain ⟨M₂, hM₂⟩ := h2₂
  obtain ⟨C₁, κ₁, hκ₁, hC₁⟩ := h3₁
  obtain ⟨C₂, κ₂, hκ₂, hC₂⟩ := h3₂
  obtain ⟨c, hc⟩ := const_of_no_decay ha (F := fun z => F₁ z - F₂ z) (hF₁.sub hF₂)
    ⟨u0, u1, hu, fun u h0 h1 => by
      have h := hdisc u h0 h1
      linear_combination h⟩
    ⟨M₁ + M₂, fun z hz hz0 =>
      (norm_sub_le _ _).trans (add_le_add (hM₁ z hz hz0) (hM₂ z hz hz0))⟩
    ⟨|C₁| + |C₂|, max κ₁ κ₂, max_lt hκ₁ hκ₂, fun z hz hz0 => by
      have e1 : C₁ * Real.exp (κ₁ * z.re) ≤ |C₁| * Real.exp (max κ₁ κ₂ * z.re) :=
        mul_le_mul (le_abs_self _)
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hz0))
          (Real.exp_pos _).le (abs_nonneg _)
      have e2 : C₂ * Real.exp (κ₂ * z.re) ≤ |C₂| * Real.exp (max κ₁ κ₂ * z.re) :=
        mul_le_mul (le_abs_self _)
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hz0))
          (Real.exp_pos _).le (abs_nonneg _)
      calc ‖F₁ z - F₂ z‖ ≤ ‖F₁ z‖ + ‖F₂ z‖ := norm_sub_le _ _
        _ ≤ |C₁| * Real.exp (max κ₁ κ₂ * z.re) + |C₂| * Real.exp (max κ₁ κ₂ * z.re) :=
            add_le_add ((hC₁ z hz hz0).trans e1) ((hC₂ z hz hz0).trans e2)
        _ = (|C₁| + |C₂|) * Real.exp (max κ₁ κ₂ * z.re) := by ring⟩
  refine ⟨c, fun z hz => ?_⟩
  have h : F₁ z - F₂ z = c := hc z hz
  rw [← h]
  ring

/-- **The amplitude `B` vanishes.** A function that is differentiable at `0` cannot equal
`B (-t)^β` with `0 < β < 1` on `(-e, 0)` unless `B = 0`. The value `A 0 = 0` is not assumed: it
follows from differentiability (hence continuity) at `0`. -/
theorem amplitude_eq_zero {β B e : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (he : 0 < e) {A : ℝ → ℝ}
    (hA : DifferentiableAt ℝ A 0) (hAB : ∀ t ∈ Ioo (-e) 0, A t = B * (-t) ^ β) : B = 0 := by
  have hev : ∀ᶠ t in 𝓝[<] (0:ℝ), A t = B * (-t) ^ β := by
    filter_upwards [Ioo_mem_nhdsLT (show -e < 0 by linarith)] with t ht using hAB t ht
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝 0) := by
    have h := (continuous_neg (G := ℝ)).tendsto 0
    rw [neg_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpow : ∀ p : ℝ, 0 < p → Tendsto (fun t : ℝ => (-t) ^ p) (𝓝[<] 0) (𝓝 0) := by
    intro p hp
    have h := hneg.rpow_const (p := p) (Or.inr hp.le)
    rwa [Real.zero_rpow hp.ne'] at h
  have hA0 : A 0 = 0 := by
    have h1 : Tendsto A (𝓝[<] 0) (𝓝 (A 0)) :=
      hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto A (𝓝[<] 0) (𝓝 0) := by
      have h := (hpow β hβ0).const_mul B
      rw [mul_zero] at h
      exact h.congr' (hev.mono fun t ht => ht.symm)
    exact tendsto_nhds_unique h1 h2
  have hs : Tendsto (slope A 0) (𝓝[<] 0) (𝓝 (deriv A 0)) :=
    (hasDerivAt_iff_tendsto_slope.1 hA.hasDerivAt).mono_left
      (nhdsWithin_mono _ fun t ht => ne_of_lt ht)
  have h3 : Tendsto (fun t => -(slope A 0 t * (-t) ^ (1 - β))) (𝓝[<] 0) (𝓝 0) := by
    have h := (hs.mul (hpow (1 - β) (by linarith))).neg
    simpa using h
  have h4 : Tendsto (fun _ : ℝ => B) (𝓝[<] (0:ℝ)) (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
    have ht0' : 0 < -t := neg_pos.2 ht0
    have ht1 : t ≠ 0 := ne_of_lt ht0
    have hp : (-t) ^ β * (-t) ^ (1 - β) = -t := by
      rw [← Real.rpow_add ht0', add_sub_cancel, Real.rpow_one]
    rw [slope_def_field, hA0, ht, sub_zero, sub_zero]
    calc -(B * (-t) ^ β / t * (-t) ^ (1 - β))
        = -(B * ((-t) ^ β * (-t) ^ (1 - β)) / t) := by ring
      _ = B := by
        rw [hp]
        field_simp
  exact tendsto_nhds_unique tendsto_const_nhds h4

/-- The angle condition: `a = π (Δ - 1/2)` exceeds `π` exactly when `Δ > 3/2`. -/
lemma angle_gt_pi_iff {Δ : ℝ} : π < π * (Δ - 1 / 2) ↔ 3 / 2 < Δ := by
  rw [lt_mul_iff_one_lt_right Real.pi_pos]
  constructor <;> intro h <;> linarith

/-! ### Checks: the hypotheses are satisfiable, and `h1`, `h2`, `κ < 1` cannot be dropped -/

lemma norm_exp_mul (s : ℝ) (z : ℂ) : ‖Complex.exp ((s : ℂ) * z)‖ = Real.exp (s * z.re) := by
  rw [Complex.norm_exp]
  simp

lemma exp_not_const {a s : ℝ} (ha : 0 < a) (hs : s ≠ 0) :
    ¬ ∃ c : ℂ, ∀ z ∈ strip a, Complex.exp ((s : ℂ) * z) = c := by
  rintro ⟨c, hc⟩
  have h0 := hc 0 (by simp [strip, ha])
  have h1 := hc 1 (by simp [strip, ha])
  have h : ‖Complex.exp ((s : ℂ) * 1)‖ = ‖Complex.exp ((s : ℂ) * 0)‖ := by rw [h0, h1]
  rw [norm_exp_mul, norm_exp_mul] at h
  have h' := Real.exp_injective h
  simp at h'
  exact hs h'

/-- `exp ζ` and `exp (-ζ)` take equal values at `u + π i` and `u - π i`. -/
lemma exp_no_decay (s : ℝ) (hs : s = 1 ∨ s = -1) (u : ℝ) :
    Complex.exp ((s : ℂ) * ((u : ℂ) + π * I)) = Complex.exp ((s : ℂ) * ((u : ℂ) - π * I)) := by
  rcases hs with rfl | rfl
  · rw [Complex.ofReal_one, one_mul, one_mul, Complex.exp_add, Complex.exp_sub,
      Complex.exp_pi_mul_I]
    ring
  · have e1 : ((-1 : ℝ) : ℂ) * ((u : ℂ) + π * I) = -(u : ℂ) - π * I := by push_cast; ring
    have e2 : ((-1 : ℝ) : ℂ) * ((u : ℂ) - π * I) = -(u : ℂ) + π * I := by push_cast; ring
    rw [e1, e2, Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring

/-- Without `h1`: `exp (ζ/2)` satisfies `h2` and `h3` with `κ = 1/2` and is not constant. -/
theorem h1_needed {a : ℝ} (ha : 0 < a) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip a) ∧
    (∃ M : ℝ, ∀ z : ℂ, |z.im| ≤ π → z.re ≤ 0 → ‖F z‖ ≤ M) ∧
    (∃ C κ : ℝ, κ < 1 ∧ ∀ z : ℂ, |z.im| ≤ π → 0 ≤ z.re → ‖F z‖ ≤ C * Real.exp (κ * z.re)) ∧
    ¬ ∃ c : ℂ, ∀ z ∈ strip a, F z = c := by
  refine ⟨fun z => Complex.exp (((1 / 2 : ℝ) : ℂ) * z), by fun_prop, ⟨1, fun z _ hz => ?_⟩,
    ⟨1, 1 / 2, by norm_num, fun z _ _ => ?_⟩, exp_not_const ha (by norm_num)⟩
  · show ‖Complex.exp (((1 / 2 : ℝ) : ℂ) * z)‖ ≤ 1
    rw [norm_exp_mul]
    exact Real.exp_le_one_iff.2 (by linarith)
  · show ‖Complex.exp (((1 / 2 : ℝ) : ℂ) * z)‖ ≤ _
    rw [norm_exp_mul, one_mul]

/-- Without `h2`: `exp (-ζ)` satisfies `h1` for all `u` and `h3` with `κ = -1`, and is not
constant. -/
theorem h2_needed {a : ℝ} (ha : 0 < a) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip a) ∧
    (∀ u : ℝ, F ((u : ℂ) + π * I) = F ((u : ℂ) - π * I)) ∧
    (∃ C κ : ℝ, κ < 1 ∧ ∀ z : ℂ, |z.im| ≤ π → 0 ≤ z.re → ‖F z‖ ≤ C * Real.exp (κ * z.re)) ∧
    ¬ ∃ c : ℂ, ∀ z ∈ strip a, F z = c := by
  refine ⟨fun z => Complex.exp (((-1 : ℝ) : ℂ) * z), by fun_prop,
    exp_no_decay (-1) (Or.inr rfl), ⟨1, -1, by norm_num, fun z _ _ => ?_⟩,
    exp_not_const ha (by norm_num)⟩
  show ‖Complex.exp (((-1 : ℝ) : ℂ) * z)‖ ≤ _
  rw [norm_exp_mul, one_mul]

/-- With `κ = 1` allowed: `exp ζ` satisfies `h1` for all `u`, `h2`, and the growth bound with
`κ = 1`, and is not constant. So the condition `κ = 1/δ < 1` is sharp. -/
theorem kappa_lt_one_needed {a : ℝ} (ha : 0 < a) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip a) ∧
    (∀ u : ℝ, F ((u : ℂ) + π * I) = F ((u : ℂ) - π * I)) ∧
    (∃ M : ℝ, ∀ z : ℂ, |z.im| ≤ π → z.re ≤ 0 → ‖F z‖ ≤ M) ∧
    (∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ π → 0 ≤ z.re → ‖F z‖ ≤ C * Real.exp (1 * z.re)) ∧
    ¬ ∃ c : ℂ, ∀ z ∈ strip a, F z = c := by
  refine ⟨fun z => Complex.exp (((1 : ℝ) : ℂ) * z), by fun_prop,
    exp_no_decay 1 (Or.inl rfl), ⟨1, fun z _ hz => ?_⟩, ⟨1, fun z _ _ => ?_⟩,
    exp_not_const ha one_ne_zero⟩
  · show ‖Complex.exp (((1 : ℝ) : ℂ) * z)‖ ≤ 1
    rw [norm_exp_mul]
    exact Real.exp_le_one_iff.2 (by linarith)
  · show ‖Complex.exp (((1 : ℝ) : ℂ) * z)‖ ≤ _
    rw [norm_exp_mul, one_mul, one_mul]

end MetastableDecay
