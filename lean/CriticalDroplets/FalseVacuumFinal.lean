import CriticalDroplets.OscillatorTheorem
import CriticalDroplets.FalseVacuumRate
import CriticalDroplets.FalseVacuumDecay
import CriticalDroplets.TorusUnits

/-!
# The consequences of Theorems 2 and 3 without premises

The theorems of `FalseVacuumRate.lean` for the functions of the text:
* `one_dim_metastable`: **one dimension.** The energy of the metastable state of the cubic oscillator as a function of the coupling `b`: analytic for `|arg b| < 5π/4`, singular at one point of each of the two directions `arg b = ± 5π/4`;
* `two_dim_critical_coupling`: **two dimensions.** With imaginary coupling the energy density of the `φ³` theory continues analytically from weak coupling up to a critical coupling, and it is singular there; for the false vacuum the rate of
  decay in units of the coupling is the same at weak and at strong coupling, and it is stationary at `|b| = 2π/9`;
* `two_dim_correlations`: **Theorem 3 (d) in the units of the text**, for the theory with the potential `i (:χ³: + λ χ)`, where the field `χ` is defined without reference to a small coupling.
-/

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open TorusField

namespace FalseVacuum

/-- **The metastable state in one dimension, without premises.** There are a real number `lam₀ ≤ -1` and a function `E₀`, analytic in the plane without `(-∞, lam₀]`, that gives the vacuum energy of `H = -d²/du² + i (u³ + λ u)`:
`-(1/T) log |Z_T(λ)| → Re E₀(λ)` for the limit `Z_T` of the integrals over closed paths, `λ` outside of `(-∞, -1]`. As a function of the coupling `b`, in the units of Eq. (3.2), the energy is analytic for `|arg b| < 5π/4` at every `|b|`. In the
directions `arg b = ± 5π/4` it is analytic for `|b| > (3 |lam₀|)^(-5/4)`, and the point `|b| = (3 |lam₀|)^(-5/4)` is singular. The metastable state has `arg b = -π`. -/
theorem one_dim_metastable : ∃ (lam₀ : ℝ) (E₀ : ℂ → ℂ), lam₀ ≤ -1 ∧ DifferentiableOn ℂ E₀ (FreeEnergy.cutPlane lam₀) ∧
    (∀ z ∈ FreeEnergy.cutPlane (-1), Tendsto (fun T : ℝ => -(T⁻¹ * Real.log ‖partZ T z‖)) atTop (𝓝 (E₀ z).re)) ∧
    (∀ w : ℂ, |w.im| < 5 * Real.pi / 4 → AnalyticAt ℂ (oscW E₀) w) ∧
      ∀ θ : ℝ, (θ = 5 * Real.pi / 4 ∨ θ = -(5 * Real.pi / 4)) →
        (∀ ρ : ℝ, (3 * |lam₀|) ^ (-(5 / 4) : ℝ) < ρ → AnalyticAt ℂ (oscW E₀) ((Real.log ρ : ℝ) + θ * Complex.I)) ∧
        ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G ((Real.log ((3 * |lam₀|) ^ (-(5 / 4) : ℝ)) : ℝ) + θ * Complex.I) ∧
          ∀ᶠ t : ℝ in 𝓝[>] Real.log ((3 * |lam₀|) ^ (-(5 / 4) : ℝ)), G (t + θ * Complex.I) = oscW E₀ (t + θ * Complex.I) := by
  obtain ⟨lam₀, E₀, N, h1, h2, -, h4, -, h6, -⟩ := false_vacuum_one_dim
  obtain ⟨k1, k2⟩ := one_dim_in_b (show lam₀ < 0 by linarith) h2 h4
  exact ⟨lam₀, E₀, h1, h2, h6, k1, k2⟩

/-- **The critical coupling and the rate of decay in two dimensions, without premises.** `Z (√b) L 0` is the partition function of the `φ³` theory with the coupling `i √b` and mass one on the torus of side `L`. There are `b₀ > 0`, a critical
coupling `bc > b₀`, a function `ε` of `w = log b`, and a function `Φ` such that
* for `0 < b ≤ b₀` the energy density `-lim L⁻² log |Z|` exists and equals `ε (log b)`;
* `ε` is analytic at `log b` for all `0 < b < bc`, and it has no analytic continuation from below to `log bc`;
* `ε` is analytic at `log |b| + i arg b` for `-π ≤ arg b < 0` at every `|b|`; for the false vacuum, `arg b = -π`, the imaginary part in units of the coupling, `Im ε/|b|^(1/2)`, is `-Re Φ(ℓ(|b|) + 3i/8)`; it is the same at two couplings with the same
  `ℓ`, and its derivative vanishes at `|b| = 2π/9`. -/
theorem two_dim_critical_coupling : ∃ (b₀ bc : ℝ) (Φ : ℂ → ℂ), 0 < b₀ ∧ b₀ < bc ∧
    (∀ b : ℝ, 0 < b → b ≤ b₀ → Tendsto (fun L : ℝ => ((-((L ^ 2)⁻¹ * Real.log ‖Z (Real.sqrt b) L fun _ => 0‖) : ℝ) : ℂ)) atTop (𝓝 (energyW Φ (Real.log b : ℝ)))) ∧
    (∀ b : ℝ, 0 < b → b < bc → AnalyticAt ℂ (energyW Φ) (Real.log b : ℝ)) ∧
    (¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G (Real.log bc : ℝ) ∧ ∀ᶠ t : ℝ in 𝓝[<] Real.log bc, G t = energyW Φ t) ∧
    (∀ w : ℂ, -Real.pi ≤ w.im → w.im < 0 → AnalyticAt ℂ (energyW Φ) w) ∧
    (∀ ρ : ℝ, 0 < ρ → (energyW Φ ((Real.log ρ : ℝ) - Real.pi * Complex.I)).im / Real.sqrt ρ = -(Φ (ell ρ + 3 / 8 * Complex.I)).re) ∧
    (∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → 0 < ρ₂ → ell ρ₁ = ell ρ₂ →
      (energyW Φ ((Real.log ρ₁ : ℝ) - Real.pi * Complex.I)).im / Real.sqrt ρ₁ = (energyW Φ ((Real.log ρ₂ : ℝ) - Real.pi * Complex.I)).im / Real.sqrt ρ₂) ∧
    HasDerivAt (fun ρ : ℝ => (energyW Φ ((Real.log ρ : ℝ) - Real.pi * Complex.I)).im / Real.sqrt ρ) 0 (2 * Real.pi / 9) := by
  obtain ⟨g₀, hg₀, e, lam₀, Φ, h1, h2, -, -, h5, h6, h7, h8, -, -⟩ := ClusterExpansion.theorem_three_abc
  obtain ⟨bc, k1, k2, k3, k4⟩ := critical_coupling h2 h6
  have hb₀ : 0 < g₀ ^ 2 := by positivity
  refine ⟨g₀ ^ 2, bc, Φ, hb₀, ?_, fun b hb hb' => ?_, k3, k4, fun w hw hw' => h7 w (Or.inl ⟨hw, hw'⟩), fun ρ hρ => im_energyW_false Φ hρ, fun ρ₁ ρ₂ h₁ h₂ h => dual Φ h₁ h₂ h, rate_stationary h2⟩
  · have h9 := (h5 _ hb₀ le_rfl).1
    rw [← k2] at h9
    exact (lamR_strictAnti.lt_iff_gt k1 hb₀).1 h9
  · rw [h8 b hb hb']
    exact (Complex.continuous_ofReal.tendsto _).comp (h1 b hb hb')

/-- **THEOREM 3 (d) IN THE UNITS OF THE TEXT, WITHOUT PREMISES.** The theory with the potential `i (:χ³: + λ χ)`, `Im λ > 0`, on tori of side `L`. Here `χ` is defined with the coupling `g = 1`, `χ = φ - i/6`, `λ = ζ + 1/12`; by `truncChi_units` every other
coupling gives the same correlation functions. They converge for `L → ∞` to analytic functions of `λ`, and the truncated ones decay exponentially, with a rate that does not depend on their number. -/
theorem two_dim_correlations :
    (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ S : ℂ → ℂ, DifferentiableOn ℂ S {lam | 0 < lam.im} ∧ TendstoLocallyUniformlyOn (fun L lam => corrChi 1 L f lam) S atTop {lam | 0 < lam.im}) ∧
    (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ T : ℂ → ℂ, DifferentiableOn ℂ T {lam | 0 < lam.im} ∧ TendstoLocallyUniformlyOn (fun L lam => truncChi 1 L f lam) T atTop {lam | 0 < lam.im}) ∧
    ∀ K : Set ℂ, IsCompact K → (∀ lam ∈ K, 0 < lam.im) → ∃ μ : ℝ, 0 < μ ∧ ∀ n : ℕ, 1 ≤ n → ∃ C L₀ : ℝ, ∀ f : Fin n → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → ∀ lam ∈ K,
      (∀ a, Tendsto (fun L => truncChi 1 L f lam) atTop (𝓝 a) → ‖a‖ ≤ C * Real.exp (-(μ * srcDiam f))) ∧
      ∀ L, L₀ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) → ‖truncChi 1 L f lam‖ ≤ C * Real.exp (-(μ * srcDiam f)) := by
  obtain ⟨g₀, h, h'⟩ := ClusterExpansion.weak_coupling_abc
  exact theorem_three_d_units h (h' g₀ h.pos le_rfl) one_pos

end FalseVacuum
