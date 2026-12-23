import CriticalDroplets.TorusFieldConstants
import CriticalDroplets.FalseVacuum

/-!
# The false vacuum of `φ³` theory in two dimensions: Theorem 3 (a), (b), (c) with Proposition 4 as the only premise

`FalseVacuum.false_vacuum_two_dim` has the continuum limit of the lattice partition functions and two constants of the free lattice field as hypotheses. They are theorems of `TorusFieldLimit`
and `TorusFieldConstants`. This file puts the parts together.

* `tendsto_latticeZ`: the partition functions of Theorem 1 converge to the functional integral `Z g L (fun _ => ζ)`, Eq. (4.10);
* `false_vacuum`: the theorem;
* `WeakCoupling`: Proposition 4 for constant `ζ` as one hypothesis. It is proved in `WeakCouplingTheorem`.
-/

set_option linter.style.longLine false

/-! ### The false vacuum in two dimensions: the continuum limit and the two constants are theorems -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ComplexConjugate

namespace TorusField

section Assembly

lemma cast_succ_div (L : ℝ) (m : ℕ) : L / ((m : ℝ) + 1) = L / ((m + 1 : ℕ) : ℝ) := by push_cast; rfl

/-- The normalization of `FalseVacuum`. -/
lemma latticeN_eq (L : ℝ) (m : ℕ) : FalseVacuum.latticeN (m + 1) (L / (m + 1)) = lapN (m + 1) L := by
  rw [cast_succ_div]; rfl

/-- The normalized partition function of `FalseVacuum` (the one of Theorem 1) is the expectation in the free lattice field. -/
lemma latticeZ_div {L : ℝ} (hL : 0 < L) (g v : ℝ) (ζ : ℂ) (m : ℕ) :
    FalseVacuum.latticeZ (m + 1) (L / (m + 1)) g v ζ / FalseVacuum.latticeN (m + 1) (L / (m + 1)) = latZ g L (lapLaw (m + 1) L) v fun _ => ζ := by
  rw [latticeN_eq, latZ, integral_lapLaw hL, FalseVacuum.latticeZ]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  have h1 : FalseVacuum.latticeQR (m + 1) ((L / ((m : ℝ) + 1)) ^ 2) χ = lapQ ((L / ((m + 1 : ℕ) : ℝ)) ^ 2) χ := by rw [cast_succ_div]; rfl
  have h2 := FalseVacuum.latticeQ_ofReal (m + 1) ((L / ((m : ℝ) + 1)) ^ 2) χ
  rw [h2, h1, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- **The continuum limit (`hlim`).** The normalized partition functions of Theorem 1 on the lattice, with the normal ordering of the infinite lattice, converge to the
partition function (4.10) on the torus, for every coupling, every side, and every complex constant `ζ`. -/
theorem tendsto_latticeZ (g : ℝ) {L : ℝ} (hL : 0 < L) (ζ : ℂ) :
    Tendsto (fun m : ℕ => FalseVacuum.latticeZ (m + 1) (L / (m + 1)) g (planeVarLat (L / (m + 1))) ζ / FalseVacuum.latticeN (m + 1) (L / (m + 1))) atTop
      (𝓝 (Z g L fun _ => ζ)) := by
  have hN : Tendsto (fun m : ℕ => m + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hv : Tendsto (fun m : ℕ => planeVarLat (L / ((m + 1 : ℕ) : ℝ)) - (∑ k : Site (m + 1), lapSpec L k) / L ^ 2) atTop (𝓝 (-shift L)) :=
    (tendsto_lapVar_sub hL).neg.congr fun m => by ring
  have h1 := tendsto_latZ (α := ℕ) (l := atTop) hL (Li := fun _ => L) tendsto_const_nhds (N := fun m => m + 1) hN
    (s := fun m => lapSpec L) (fun m k => lapSpec_nonneg L k) (fun m k => lapSpec_neg L k) (K := Real.pi ^ 2)
    (Eventually.of_forall fun m k => lapSpec_le hL hL (by linarith) k) (tendsto_lapSpec hL tendsto_const_nhds hN)
    (μ := fun m => lapLaw (m + 1) L) (fun m => isGaussianCov_lapLaw hL) hv (ζ := fun _ => ζ) (integrableOn_const (volume_box_lt_top L).ne)
    (ζi := fun m _ => ζ) (B := ‖ζ‖) (Eventually.of_forall fun m x => le_rfl) (tendsto_coef_const hL tendsto_const_nhds hN ζ) g
  have h2 : ZT g L (fun _ => ζ - 3 * ((-shift L : ℝ) : ℂ)) = Z g L fun _ => ζ := by
    rw [Z_eq_ZT g hL (ζ := fun _ => ζ) (B := ‖ζ‖) measurable_const fun _ => le_rfl]
    congr 1; ext x; push_cast; ring
  rw [h2] at h1
  refine h1.congr fun m => ?_
  rw [latticeZ_div hL, cast_succ_div]

/-- **THEOREM 3 (a), (b), (c) WITH PROPOSITION 4 AS THE ONLY PREMISE.** `Z g L (fun _ => ζ)` is the partition function (4.10) of the `φ³` theory with the coupling `i g` on the torus
of side `L`, a functional integral with respect to the free field. The hypotheses are the three statements of Proposition 4 that the proof uses:
* `hnonzero`: for `0 < g ≤ g₀` and large `L` it has no zero with `|ζ| ≤ 2`;
* `hbound`: `|log |Z g L 0|| ≤ K g L²`, Eq. (4.11);
* `hconv`: for `g = g₀` the free energy per area converges at the real points of this disc.

The conclusion is the one of `FalseVacuum.false_vacuum_two_dim`. Its other premises are theorems here: `hvar` (`tendsto_planeVarLat_log`), `hfree` (`free_energy_limit`),
`hlim` (`tendsto_latticeZ`). -/
theorem false_vacuum {g₀ : ℝ} (hg₀ : 0 < g₀)
    (hnonzero : ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ᶠ L in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ 2 → Z g L (fun _ => ζ) ≠ 0)
    (hbound : ∃ K : ℝ, ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ᶠ L in atTop, |Real.log ‖Z g L fun _ => 0‖| ≤ K * g * L ^ 2)
    (hconv : ∀ x : ℝ, |x| ≤ 2 → ∃ l, Tendsto (fun L : ℝ => (L ^ 2)⁻¹ * Real.log ‖Z g₀ L fun _ => (x : ℂ)‖) atTop (𝓝 l)) :
    ∃ (e : ℝ → ℝ) (lam₀ : ℝ) (Φ : ℂ → ℂ),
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
          (𝓝 (g * (Φ (FalseVacuum.lamR (g ^ 2) + ζ)).re - 1 / (108 * g ^ 2) - 1 / (8 * Real.pi) - ζ.re / 6)) := by
  refine FalseVacuum.false_vacuum_two_dim hg₀ (v := planeVarLat) (Z := fun g L ζ => Z g L fun _ => ζ) tendsto_planeVarLat_log ?_
    (fun g L _ _ hL ζ => tendsto_latticeZ g hL ζ) hnonzero hbound hconv
  obtain ⟨N₀, ε, h1, h2, h3⟩ := free_energy_limit
  refine ⟨N₀, ε, h1, h2, fun L hL => (h3 L hL).congr fun m => ?_⟩
  rw [latticeN_eq, cast_succ_div]

/-- **Proposition 4 for constant `ζ`**, in the form that is fixed with the cluster expansion: for `0 < g ≤ g₀` and sufficiently large `L`
* `nonzero`, `bound`: `Z_{g,L}(ζ) ≠ 0` and `|log |Z_{g,L}(ζ)|| ≤ K g L²` for all complex `|ζ| ≤ 2`;
* `conv`: `L⁻² log |Z_{g,L}(ζ)|` converges for `L → ∞`, uniformly for real `|ζ| ≤ 2`. -/
structure WeakCoupling (g₀ : ℝ) : Prop where
  pos : 0 < g₀
  nonzero : ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ᶠ L in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ 2 → Z g L (fun _ => ζ) ≠ 0
  bound : ∃ K : ℝ, ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ᶠ L in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ 2 → |Real.log ‖Z g L fun _ => ζ‖| ≤ K * g * L ^ 2
  conv : ∀ g : ℝ, 0 < g → g ≤ g₀ → ∃ f : ℝ → ℝ, TendstoUniformlyOn (fun (L x : ℝ) => (L ^ 2)⁻¹ * Real.log ‖Z g L fun _ => (x : ℂ)‖) f atTop (Icc (-2) 2)

/-- The form of the convergence that `false_vacuum` uses. -/
lemma WeakCoupling.pointwise {g₀ : ℝ} (h : WeakCoupling g₀) (x : ℝ) (hx : |x| ≤ 2) :
    ∃ l, Tendsto (fun L : ℝ => (L ^ 2)⁻¹ * Real.log ‖Z g₀ L fun _ => (x : ℂ)‖) atTop (𝓝 l) := by
  obtain ⟨f, hf⟩ := h.conv g₀ h.pos le_rfl
  exact ⟨f x, hf.tendsto_at (abs_le.1 hx)⟩

/-- The bound (4.11) at `ζ = 0`, which `false_vacuum` uses. -/
lemma WeakCoupling.bound_zero {g₀ : ℝ} (h : WeakCoupling g₀) : ∃ K : ℝ, ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ᶠ L in atTop, |Real.log ‖Z g L fun _ => 0‖| ≤ K * g * L ^ 2 := by
  obtain ⟨K, hK⟩ := h.bound
  exact ⟨K, fun g hg hgg => (hK g hg hgg).mono fun L hL => hL 0 (by simp)⟩

end Assembly

end TorusField
