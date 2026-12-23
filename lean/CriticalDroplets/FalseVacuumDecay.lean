import CriticalDroplets.ClusterSources
import CriticalDroplets.TorusChi

/-!
# Theorem 3, (a) to (d), without premises

`theorem_three`: there is one `g₀ > 0` for all four parts. `theorem_three_d`: the correlation functions of the field `χ` and the truncated ones converge in infinite volume for `Im λ > 0`, and the truncated ones decay
exponentially, for every coupling `0 < g ≤ g₀`. `theorem_three_d_phi`: the same for the field `φ` of mass one, also in the disc `|ζ| < 1`.
-/

section Part1

/-!
## Theorem 3 without premises

`weak_coupling_abc` contains the hypotheses of `TorusField.false_vacuum` (Theorem 3 (a) to (c)), of `TorusField.theorem_three_d` (Theorem 3 (d) for the
field `χ` and the linear coupling `λ`), and of `TorusField.correlation_functions` (the same for the field `φ` of mass one and the variable `ζ`).
-/

open MeasureTheory Filter Topology Set
open TorusField

namespace ClusterExpansion

/-- **Theorem 3 (d) for the field `φ` of mass one, without premises.** There is `g₀ > 0` such that for every coupling `0 < g ≤ g₀`, for the `φ³`
theory with the coupling `i g` on tori of side `L`, for `ζ` in the half-plane `Im ζ > 0` or in the disc `|ζ| < 1`:
1. the correlation functions of the fields smeared with bounded measurable functions of bounded support converge for `L → ∞`, locally
   uniformly in `ζ`, to analytic functions of `ζ`;
2. the same holds for the truncated correlation functions;
3. for every compact set `K` of points `ζ` there is a rate `μ > 0`, the same for all numbers `n` of sources, such that the truncated
   correlation functions of `f_1, …, f_n` with `|f_i| ≤ 1`, each supported in a square of side one, are at most `C_n exp (-μ R)` in the
   infinite plane, where `R` is the diameter of the union of the supports; the same bound holds on all tori of side `L ≥ L₀(n)` if the
   supports lie in `(-L/4, L/4]²`. -/
theorem theorem_three_d_phi : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g ≤ g₀ →
    (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ S : ℂ → ℂ, DifferentiableOn ℂ S FalseVacuum.halfPlaneAndDisc ∧
      TendstoLocallyUniformlyOn (fun L ζ => corr g L f ζ) S atTop FalseVacuum.halfPlaneAndDisc) ∧
    (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ T : ℂ → ℂ, DifferentiableOn ℂ T FalseVacuum.halfPlaneAndDisc ∧
      TendstoLocallyUniformlyOn (fun L ζ => truncCorr g L f ζ) T atTop FalseVacuum.halfPlaneAndDisc) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ FalseVacuum.halfPlaneAndDisc → ∃ μ : ℝ, 0 < μ ∧ ∀ n : ℕ, 1 ≤ n → ∃ C L₀ : ℝ,
      ∀ f : Fin n → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → ∀ ζ ∈ K,
        (∀ a, Tendsto (fun L => truncCorr g L f ζ) atTop (𝓝 a) → ‖a‖ ≤ C * Real.exp (-(μ * srcDiam f))) ∧
        ∀ L, L₀ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) → ‖truncCorr g L f ζ‖ ≤ C * Real.exp (-(μ * srcDiam f)) := by
  obtain ⟨g₀, h, h'⟩ := weak_coupling_abc
  exact ⟨g₀, h.pos, fun g hg hg' => correlation_functions (weakCoupling_mono h hg hg') (h' g hg hg')⟩

/-- **THEOREM 3 (d), WITHOUT PREMISES.** There is `g₀ > 0` such that for every coupling `0 < g ≤ g₀` the theory with the potential
`i (:χ³: + λ χ)`, `Im λ > 0`, on tori of side `L` has the following properties. By Eq. (4.4) it is the theory of the field `φ` of mass one with the
coupling `i g` in other units, `χ(y) = φ(y/√g) - i/(6 g)`, `λ = λ(g²) + ζ` (`TorusField.chi`, `TorusField.chiMean`).
1. The correlation functions `⟨χ(f_1) ⋯ χ(f_n)⟩`, `f_i` bounded and measurable with bounded support, converge for `L → ∞`, locally uniformly
   in `λ`, and the limits are analytic in `λ`.
2. The same holds for the truncated correlation functions `⟨χ(f_1); …; χ(f_n)⟩`.
3. For every compact set `K` in the half-plane there is a rate `μ > 0`, the same for all numbers `n`, such that for `|f_i| ≤ 1`, each `f_i`
   supported in a square of side one, the truncated correlation functions in the infinite plane are at most `C_n exp (-μ R)`, where `R` is the
   diameter of the union of the supports; the same bound holds on all tori of side `L ≥ L₀(n)` if the supports lie in `(-L/4, L/4]²`. -/
theorem theorem_three_d : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g ≤ g₀ →
      (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ S : ℂ → ℂ, DifferentiableOn ℂ S {lam | 0 < lam.im} ∧
        TendstoLocallyUniformlyOn (fun L lam => corrChi g L f lam) S atTop {lam | 0 < lam.im}) ∧
      (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ T : ℂ → ℂ, DifferentiableOn ℂ T {lam | 0 < lam.im} ∧
        TendstoLocallyUniformlyOn (fun L lam => truncChi g L f lam) T atTop {lam | 0 < lam.im}) ∧
      ∀ K : Set ℂ, IsCompact K → (∀ lam ∈ K, 0 < lam.im) → ∃ μ : ℝ, 0 < μ ∧ ∀ n : ℕ, 1 ≤ n → ∃ C L₀ : ℝ,
        ∀ f : Fin n → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → ∀ lam ∈ K,
          (∀ a, Tendsto (fun L => truncChi g L f lam) atTop (𝓝 a) → ‖a‖ ≤ C * Real.exp (-(μ * srcDiam f))) ∧
          ∀ L, L₀ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) → ‖truncChi g L f lam‖ ≤ C * Real.exp (-(μ * srcDiam f)) := by
  obtain ⟨g₀, h, h'⟩ := weak_coupling_abc
  exact ⟨g₀, h.pos, fun g hg hg' => TorusField.theorem_three_d (weakCoupling_mono h hg hg') (h' g hg hg')⟩

/-- **THEOREM 3, (a) TO (d), WITHOUT PREMISES, WITH ONE NUMBER `g₀`.** The first part is the statement of `theorem_three_abc`: with `b₀ = g₀²` the
energy density `e b` exists for `0 < b ≤ b₀`; it is given by a function `Φ` that is analytic outside of a cut and singular at the end `lam₀` of the
cut; and it continues analytically to `-π ≤ arg b < 0` with the value of the metastable state at `arg b = -π`. The second part is the statement of
`theorem_three_d` for all couplings `0 < g ≤ g₀`: the correlation functions of the equilibrium state in infinite volume and their exponential decay. -/
theorem theorem_three : ∃ g₀ : ℝ, 0 < g₀ ∧
    (∃ (e : ℝ → ℝ) (lam₀ : ℝ) (Φ : ℂ → ℂ),
      (∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 →
        Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖Z (Real.sqrt b) L fun _ => 0‖)) atTop (𝓝 (e b))) ∧
      DifferentiableOn ℂ Φ (FreeEnergy.cutPlane lam₀) ∧ (∀ x : ℝ, lam₀ < x → (Φ x).im = 0) ∧
      (∀ z : ℂ, 0 < z.im → 0 < (deriv Φ z).im) ∧
      (∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 →
        lam₀ < FalseVacuum.lamR b ∧ (e b : ℂ) = Real.sqrt b * Φ (FalseVacuum.lamR b) - 1 / (108 * b) - 1 / (8 * Real.pi)) ∧
      (¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G lam₀ ∧ ∀ᶠ x : ℝ in 𝓝[>] lam₀, G x = Φ x) ∧
      (∀ w ∈ FalseVacuum.physicalRegion (g₀ ^ 2), AnalyticAt ℂ (FalseVacuum.energyW Φ) w) ∧
      (∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 → FalseVacuum.energyW Φ (Real.log b : ℝ) = e b) ∧
      (∀ ρ : ℝ, 0 < ρ → FalseVacuum.energyW Φ ((Real.log ρ : ℝ) - Real.pi * Complex.I) =
        1 / (108 * ρ) - 1 / (8 * Real.pi) - Complex.I * Real.sqrt ρ * Φ (FalseVacuum.ell ρ + 3 / 8 * Complex.I)) ∧
      ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ ζ : ℂ, (ζ.im ≠ 0 ∨ ‖ζ‖ < 1) →
        Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖Z g L fun _ => ζ‖)) atTop
          (𝓝 (g * (Φ (FalseVacuum.lamR (g ^ 2) + ζ)).re - 1 / (108 * g ^ 2) - 1 / (8 * Real.pi) - ζ.re / 6))) ∧
    ∀ g : ℝ, 0 < g → g ≤ g₀ →
      (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ S : ℂ → ℂ, DifferentiableOn ℂ S {lam | 0 < lam.im} ∧
        TendstoLocallyUniformlyOn (fun L lam => corrChi g L f lam) S atTop {lam | 0 < lam.im}) ∧
      (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ T : ℂ → ℂ, DifferentiableOn ℂ T {lam | 0 < lam.im} ∧
        TendstoLocallyUniformlyOn (fun L lam => truncChi g L f lam) T atTop {lam | 0 < lam.im}) ∧
      ∀ K : Set ℂ, IsCompact K → (∀ lam ∈ K, 0 < lam.im) → ∃ μ : ℝ, 0 < μ ∧ ∀ n : ℕ, 1 ≤ n → ∃ C L₀ : ℝ,
        ∀ f : Fin n → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → ∀ lam ∈ K,
          (∀ a, Tendsto (fun L => truncChi g L f lam) atTop (𝓝 a) → ‖a‖ ≤ C * Real.exp (-(μ * srcDiam f))) ∧
          ∀ L, L₀ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) → ‖truncChi g L f lam‖ ≤ C * Real.exp (-(μ * srcDiam f)) := by
  obtain ⟨g₀, h, h'⟩ := weak_coupling_abc
  exact ⟨g₀, h.pos, false_vacuum h.pos h.nonzero h.bound_zero h.pointwise,
    fun g hg hg' => TorusField.theorem_three_d (weakCoupling_mono h hg hg') (h' g hg hg')⟩

end ClusterExpansion

end Part1
