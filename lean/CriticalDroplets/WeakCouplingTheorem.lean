import CriticalDroplets.ClusterLimit
import CriticalDroplets.FalseVacuumTorus

/-!
# Cluster expansion, 7: Proposition 4 (a), (b), and Theorem 3 (a) to (c)

`weak_coupling`: there is `g₀ > 0` with `TorusField.WeakCoupling g₀`. `theorem_three_abc`: Theorem 3 (a), (b), (c) without premises.
-/

section Part1

/-!
## Theorem 3 (a), (b), (c) without premises

The statements (a) and (b) of Proposition 4 are theorems (`weak_coupling_a`, `weak_coupling_b`). With them
`TorusField.false_vacuum` has no hypothesis left.
-/

open Filter Topology

namespace ClusterExpansion

/-- **Proposition 4, (a) and (b)**, in the form of the structure `TorusField.WeakCoupling`: for some `g₀ > 0`, all
`0 < g ≤ g₀` and sufficiently large `L` the partition function `Z g L ζ` has no zeros with `|ζ| ≤ 2`, `|log |Z g L ζ|| ≤ K g L²`, and
`L⁻² log |Z g L x|` converges uniformly for real `|x| ≤ 2`. -/
theorem weak_coupling : ∃ g₀ : ℝ, TorusField.WeakCoupling g₀ := by
  obtain ⟨g₁, K, hg₁, _, h1⟩ := weak_coupling_a
  obtain ⟨g₂, hg₂, h2⟩ := weak_coupling_b
  refine ⟨min g₁ g₂, ⟨lt_min hg₁ hg₂, fun g hg hg' => ?_, ⟨K, fun g hg hg' => ?_⟩, fun g hg hg' => ?_⟩⟩
  · filter_upwards [h1] with L hL ζ hζ
    exact (hL ζ hζ g hg (hg'.trans (min_le_left _ _))).1
  · filter_upwards [h1] with L hL ζ hζ
    exact (hL ζ hζ g hg (hg'.trans (min_le_left _ _))).2
  · exact h2 g hg.le (hg'.trans (min_le_right _ _))

/-- **THEOREM 3 (a), (b), (c), WITHOUT PREMISES.** `TorusField.Z g L (fun _ => ζ)` is the partition function of the `φ³` theory with the
coupling `i g` on the torus of side `L`, Eq. (4.10), a functional integral with respect to the free field with mass one. There is
`g₀ > 0` such that, with `b₀ = g₀²`:
* (a) for `0 < b ≤ b₀` the energy density `e b = lim -(1/L²) log |Z|` exists;
* (b) there are a real number `lam₀` and a function `Φ`, analytic on the plane without `(-∞, lam₀]`, real at real points, with
  `Im Φ' > 0` for `Im λ > 0`, such that `e b = b^(1/2) Φ(λ(b)) - 1/(108 b) - 1/(8π)`; `Φ` has no analytic continuation to a
  neighborhood of `lam₀`;
* (c) `e` continues analytically to all `b = ρ e^{iα}` with `ρ > 0` and `-π ≤ α < 0`; at `α = -π` the value is
  `1/(108 ρ) - 1/(8π) - i ρ^(1/2) Φ(ℓ(ρ) + 3i/8)`;
* one function describes all couplings `g ≤ g₀` and all constants `ζ` with `Im ζ ≠ 0` or `|ζ| < 1`. -/
theorem theorem_three_abc : ∃ g₀ : ℝ, 0 < g₀ ∧ ∃ (e : ℝ → ℝ) (lam₀ : ℝ) (Φ : ℂ → ℂ),
      (∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 →
        Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖TorusField.Z (Real.sqrt b) L fun _ => 0‖)) atTop (𝓝 (e b))) ∧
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
        Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖TorusField.Z g L fun _ => ζ‖)) atTop
          (𝓝 (g * (Φ (FalseVacuum.lamR (g ^ 2) + ζ)).re - 1 / (108 * g ^ 2) - 1 / (8 * Real.pi) - ζ.re / 6)) := by
  obtain ⟨g₀, h⟩ := weak_coupling
  exact ⟨g₀, h.pos, TorusField.false_vacuum h.pos h.nonzero h.bound_zero h.pointwise⟩

end ClusterExpansion

end Part1
