import CriticalDroplets.TorusFieldConstants
import CriticalDroplets.FalseVacuumCorrelations

/-!
# Sources and truncated correlation functions of the `φ³` theory on the torus: definitions

* `srcFun f ζ ε = ζ + ∑ i, ε i * f i`: a constant `ζ` with sources `f i` of the strengths `ε i`;
* `logZ g L f ζ ε = log (Z_L[ζ + ∑ ε_i f_i]/Z_L(ζ))`, principal branch, which is the analytic one near `ε = 0`;
* `trunc g L f ζ`: the derivative `∂ⁿ/∂ε_1 ⋯ ∂ε_n log Z_L[ζ + ∑ ε_i f_i]` at `ε = 0`, every source once, Eq. (4.12) of Proposition 4 (c). Up to the factor `(i/g)ⁿ` this is the truncated
  correlation function of the smeared fields `φ(f_i)`;
* `IsSource f`: `f` is measurable, `|f| ≤ 1`, and its support lies in a square of side one;
* `srcDiam f`: the diameter of the union of the supports, in the maximum norm;
* `WeakSources g`: **Proposition 4 (c)** as one hypothesis, for one coupling `g`;
* `tendsto_mixed`: mixed derivatives at `ε = 0` converge if the functions converge pointwise and are bounded.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open FalseVacuum (pd mixed srcBall isOpen_srcBall analytic_pd hasDerivAt_line norm_pd_le)

set_option linter.style.longLine false

namespace TorusField

/-! ### Definitions -/

section Defs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The function `ζ + ∑ i, ε i * f i`. -/
noncomputable def srcFun (f : ι → ℝ × ℝ → ℝ) (ζ : ℂ) (ε : ι → ℂ) (x : ℝ × ℝ) : ℂ := ζ + ∑ i, ε i * (f i x : ℂ)

/-- `log (Z_L[ζ + ∑ ε_i f_i]/Z_L(ζ))`, principal branch. -/
noncomputable def logZ (g L : ℝ) (f : ι → ℝ × ℝ → ℝ) (ζ : ℂ) (ε : ι → ℂ) : ℂ := Complex.log (Z g L (srcFun f ζ ε) / Z g L fun _ => ζ)

/-- The derivative `∂ⁿ/∂ε_1 ⋯ ∂ε_n log Z_L[ζ + ∑ ε_i f_i]` at `ε = 0`, every source once. -/
noncomputable def trunc {n : ℕ} (g L : ℝ) (f : Fin n → ℝ × ℝ → ℝ) (ζ : ℂ) : ℂ := mixed (List.finRange n) (logZ g L f ζ) 0

/-- A source: measurable, `|f| ≤ 1`, support in a square of side one. -/
structure IsSource (f : ℝ × ℝ → ℝ) : Prop where
  measurable : Measurable f
  abs_le : ∀ x, |f x| ≤ 1
  support : ∃ c : ℝ × ℝ, Function.support f ⊆ Icc c.1 (c.1 + 1) ×ˢ Icc c.2 (c.2 + 1)

/-- The diameter of the union of the supports, in the maximum norm of the plane. -/
noncomputable def srcDiam (f : ι → ℝ × ℝ → ℝ) : ℝ := diam (⋃ i, Function.support (f i))

/-- **Proposition 4 (c)** for the coupling `g`.
* `decay`: there is a rate `m₀ > 0` such that for every number `n` of sources the derivative is at most `K e^{-m₀ R}` for all `|ζ| ≤ 1`, all large `L` and all positions. The supports lie in the
  square `(-L/4, L/4]²`, so that distances on the torus are distances in the plane.
* `conv`: for fixed sources and real `|x| ≤ 1` the derivative converges for `L → ∞`. (Complex `ζ` are not needed: they follow by the theorem of Vitali.) -/
structure WeakSources (g : ℝ) : Prop where
  decay : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ n : ℕ, ∃ K L₀ : ℝ, ∀ L, L₀ ≤ L → ∀ f : Fin n → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → (∀ i, Function.support (f i) ⊆ box (L / 2)) →
    ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖trunc g L f ζ‖ ≤ K * Real.exp (-(m₀ * srcDiam f))
  conv : ∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsSource (f i)) → ∀ x : ℝ, |x| ≤ 1 → ∃ a, Tendsto (fun L => trunc g L f x) atTop (𝓝 a)

end Defs

/-! ### Convergence of mixed derivatives -/

section Mixed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} {l : Filter α} [l.IsCountablyGenerated]

/-- A derivative converges if the functions converge pointwise and are bounded (Cauchy's formula). -/
lemma tendsto_pd {Hi : α → (ι → ℂ) → ℂ} {H : (ι → ℂ) → ℂ} {r M d : ℝ} (hd : 0 < d) (hHi : ∀ᶠ i in l, AnalyticOnNhd ℂ (Hi i) (srcBall r)) (hH : AnalyticOnNhd ℂ H (srcBall r))
    (hM : ∀ᶠ i in l, ∀ ε ∈ srcBall r, ‖Hi i ε‖ ≤ M) (h : ∀ ε ∈ srcBall r, Tendsto (fun i => Hi i ε) l (𝓝 (H ε))) (j : ι) {ε : ι → ℂ} (hε : ε ∈ srcBall (r - d)) :
    Tendsto (fun i => pd j (Hi i) ε) l (𝓝 (pd j H ε)) := by
  set d' : ℝ := d / 2 with hd'
  have hd0 : 0 < d' := half_pos hd
  have hmem : ∀ t : ℂ, ‖t‖ ≤ d' → ε + t • (Pi.single j (1 : ℂ) : ι → ℂ) ∈ srcBall r := fun t ht => by
    have hε' : ∑ i, ‖ε i‖ < r - d := hε
    have h1 : ∑ i, ‖(ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) i‖ ≤ ∑ i, ‖ε i‖ + ‖t‖ := by
      calc ∑ i, ‖(ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) i‖ ≤ ∑ i, (‖ε i‖ + ‖t * (Pi.single j (1 : ℂ) : ι → ℂ) i‖) := Finset.sum_le_sum fun i _ => norm_add_le _ _
        _ = ∑ i, ‖ε i‖ + ‖t‖ := by
            rw [Finset.sum_add_distrib]; congr 1
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hi; simp [Pi.single_eq_of_ne hi]
            · simp
    change ∑ i, ‖(ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) i‖ < r
    linarith
  -- Cauchy's formula for the derivative
  have hC : ∀ {F : (ι → ℂ) → ℂ}, AnalyticOnNhd ℂ F (srcBall r) →
      pd j F ε = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ t in C(0, d'), ((t - 0) ^ 2)⁻¹ • F (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) := fun {F} hF => by
    have h1 : deriv (fun t : ℂ => F (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ))) 0 = pd j F ε := by
      rw [(hasDerivAt_line hF (hmem 0 (by rw [norm_zero]; exact hd0.le))).deriv, zero_smul, add_zero]; rfl
    rw [← h1]
    refine (Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable (U := {t : ℂ | ε + t • (Pi.single j (1 : ℂ) : ι → ℂ) ∈ srcBall r}) ?_ ?_ ?_ (mem_ball_self hd0)).symm
    · exact (isOpen_srcBall r).preimage (by fun_prop)
    · exact fun t ht => hmem t (mem_closedBall_zero_iff.1 ht)
    · exact fun t ht => (hasDerivAt_line hF ht).differentiableAt.differentiableWithinAt
  rw [hC hH]
  refine Tendsto.congr' (by filter_upwards [hHi] with i hi; exact (hC hi).symm) (Tendsto.const_smul ?_ _)
  -- dominated convergence on the circle
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => d' * ((d' ^ 2)⁻¹ * M)) ?_ ?_ intervalIntegrable_const (Eventually.of_forall fun θ _ => ?_)
  · filter_upwards [hHi] with i hi
    have hc : ContinuousOn (fun t : ℂ => ((t - 0) ^ 2)⁻¹ • Hi i (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ))) (sphere 0 d') := fun t ht => by
      have ht' : ‖t‖ = d' := mem_sphere_zero_iff_norm.1 ht
      have ht0 : (t - 0) ^ 2 ≠ 0 := by rw [sub_zero]; exact pow_ne_zero 2 (norm_pos_iff.1 (by rw [ht']; exact hd0))
      have c1 : ContinuousAt (fun t : ℂ => ((t - 0) ^ 2)⁻¹) t := (by fun_prop : ContinuousAt (fun t : ℂ => (t - 0) ^ 2) t).inv₀ ht0
      exact (c1.smul (hasDerivAt_line hi (hmem t ht'.le)).continuousAt).continuousWithinAt
    have c2 : Continuous fun θ : ℝ => (fun t : ℂ => ((t - 0) ^ 2)⁻¹ • Hi i (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ))) (circleMap 0 d' θ) :=
      hc.comp_continuous (continuous_circleMap 0 d') fun θ => circleMap_mem_sphere 0 hd0.le θ
    have c3 : Continuous fun θ : ℝ => deriv (circleMap 0 d') θ := by simp only [deriv_circleMap]; fun_prop
    exact (c3.smul c2).aestronglyMeasurable
  · filter_upwards [hM] with i hi
    refine Eventually.of_forall fun θ _ => ?_
    have h1 : ‖circleMap 0 d' θ‖ = d' := by simp [abs_of_pos hd0]
    rw [norm_smul, norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one, h1, sub_zero, norm_inv, norm_pow, h1]
    gcongr
    exact hi _ (hmem _ h1.le)
  · have h1 : ‖circleMap 0 d' θ‖ = d' := by simp [abs_of_pos hd0]
    exact ((h _ (hmem _ h1.le)).const_smul _).const_smul _

/-- **Mixed derivatives at `ε = 0` converge** if the functions are analytic and bounded for `∑ |ε_j| < r` and converge pointwise there. -/
theorem tendsto_mixed (L : List ι) : ∀ {Hi : α → (ι → ℂ) → ℂ} {H : (ι → ℂ) → ℂ} {r M : ℝ}, 0 < r → (∀ᶠ i in l, AnalyticOnNhd ℂ (Hi i) (srcBall r)) → AnalyticOnNhd ℂ H (srcBall r) →
    (∀ᶠ i in l, ∀ ε ∈ srcBall r, ‖Hi i ε‖ ≤ M) → (∀ ε ∈ srcBall r, Tendsto (fun i => Hi i ε) l (𝓝 (H ε))) → Tendsto (fun i => mixed L (Hi i) 0) l (𝓝 (mixed L H 0)) := by
  induction L with
  | nil =>
    intro Hi H r M hr _ _ _ h
    exact h 0 (by change ∑ i, ‖(0 : ι → ℂ) i‖ < r; simpa using hr)
  | cons j L ih =>
    intro Hi H r M hr hHi hH hM h
    have hd : 0 < r / 2 := half_pos hr
    have hr2 : r - r / 2 = r / 2 := by ring
    have hsub : (srcBall (r / 2) : Set (ι → ℂ)) ⊆ srcBall r := fun x hx => by
      have h1 : ∑ i, ‖x i‖ < r / 2 := hx
      change ∑ i, ‖x i‖ < r; linarith
    refine ih (Hi := fun i => pd j (Hi i)) (H := pd j H) (r := r / 2) (M := M / (r / 2)) hd ?_ ((analytic_pd hH j).mono hsub) ?_ fun ε hε => ?_
    · filter_upwards [hHi] with i hi; exact (analytic_pd hi j).mono hsub
    · filter_upwards [hHi, hM] with i hi hMi ε hε; exact norm_pd_le hd hi hMi j (by rwa [hr2])
    · exact tendsto_pd hd hHi hH hM h j (by rwa [hr2])

omit [Fintype ι] in
/-- Mixed derivatives depend only on the function near the point. -/
lemma mixed_congr [Fintype ι] (L : List ι) : ∀ {H H' : (ι → ℂ) → ℂ} {ε : ι → ℂ}, H =ᶠ[𝓝 ε] H' → mixed L H ε = mixed L H' ε := by
  induction L with
  | nil => intro H H' ε h; exact h.eq_of_nhds
  | cons j L ih =>
    intro H H' ε h
    refine ih ?_
    filter_upwards [h.eventuallyEq_nhds] with x hx
    rw [pd, pd, hx.fderiv_eq]

end Mixed

end TorusField
