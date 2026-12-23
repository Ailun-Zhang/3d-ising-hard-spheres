import CriticalDroplets.HardSpheres
import CriticalDroplets.LatticeTheorem
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Sym
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Hard bodies of fluctuating size and shape near their critical point

Bodies with a position in a space `E` and a label (their size or shape) may not overlap, and this is their
only interaction. The density of the labels is complex, and its modulus may be much larger than its integral
`Y`. If the label matters only for pairs of bodies that almost touch, and if the integrals of the density
against plane waves are of the order of `Y`, then the gas is a gas of equal bodies with the activity `Y`, up
to the critical point of the equal bodies at negative activity. Near this point the partition function has
a positive density of zeros in the plane of the overall activity.

There are no physical premises: all statements are proved.

| theorem | content |
|---|---|
| `gas_law_log` | the gas law for bodies with fluctuating labels |
| `zeros_in_activity` | zeros in the overall activity near the critical one |
| `zeros_of_family` | the same for a family of densities that depends analytically on a parameter |
| `cluster_series` | the series of the logarithm in connected graphs, for an activity that depends on the position |
| `refZ_hard_le`, `refZ_anti`, `refZ_pos`, `refZ_sub` | equal bodies at a negative activity that depends on the position |
| `insert_le` | overlap factors under the integrals over the labels act as bounded multipliers |
| `ZZ_upper` | bound for the partition function beyond the radius of convergence |
| `linear_inequalities` | the overlap of near bodies is given by linear inequalities for their labels: condition (C3) |
| `size_hyp` | bodies `x + l K`: the conditions follow from bounds on the Fourier transform of the density |
| `logXi_uniform` | the pressure of equal bodies exists for all large regions in the sense of van Hove |
| `le_yc`, `yc_le`, `pE_singular` | the critical activity of equal bodies is finite, negative and a singular point |
| `vanHove_iff_large` | large regions described by the volume of the points close to the boundary |
| `boxes_vanHove` | boxes with independent large sides are large regions |
| `balls_pressure` | for balls the pressure and the critical activity are the ones of hard spheres |

| symbol | meaning |
|---|---|
| `E` | the space, with any norm; two bodies of unit diameter overlap if their distance is below one |
| `Z μ o H` | partition function of particles with the activity `H` that may not overlap (`o`) |
| `ursell o x` | the sum of `(-1)^(number of edges)` over the connected graphs of the bodies `x`, `Φ` in the paper |
| `refZ t χ`, `refC E t` | equal bodies at the activity `-t χ(x)`, `0 ≤ χ ≤ 1`, and the constant `C₁` |
| `Model`, `Model.Hyp` | bodies with labels, and the conditions on the distribution of the labels |
| `Phi` | a list of bodies with integrated labels in the presence of the gas |
| `R t Λ sk` | the gas of equal bodies at the activity `-t` in the presence of a list |
| `ZZ M ν Λ z` | partition function of the bodies with the density `z (f₁ + f₂)` of the labels |
| `OverlapSum`, `Model.C3` | the overlap as a sum of products of test functions with a small remainder, condition (C3) |
| `err` | error of the gas law per volume |
| `pE E`, `yc E` | pressure of the equal bodies, and its radius of convergence |
| `IsLog F ℓ` | `ℓ` is the logarithm of `F` in the disc `|z| ≤ 1` that vanishes at `z = 0` |
| `vanHove E` | large regions: the boundary layer of a fixed width has a small relative volume |
| `ManyZeros f V U N` | `f` has more than `N` zeros in `U`, counted with multiplicity |
-/

set_option linter.unusedSectionVars false

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Droplets

/-! ## 1. Hard-core gases on a measure space -/

section Gas

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- No two of the particles overlap. -/
def Compat (o : 𝒳 → 𝒳 → Prop) {k : ℕ} (x : Fin k → 𝒳) : Prop := ∀ i j, i ≠ j → ¬ o (x i) (x j)

open Classical in
/-- Weight of a configuration: the product of the activities, and zero if two particles overlap. -/
noncomputable def wt (o : 𝒳 → 𝒳 → Prop) (H : 𝒳 → ℂ) {k : ℕ} (x : Fin k → 𝒳) : ℂ :=
  if Compat o x then ∏ i, H (x i) else 0

open Classical in
/-- The activity in the presence of a particle at `y`: zero where it would overlap with this particle. -/
noncomputable def hard (o : 𝒳 → 𝒳 → Prop) (y : 𝒳) (H : 𝒳 → ℂ) : 𝒳 → ℂ :=
  fun x => if o y x then 0 else H x

/-- The integral over the configurations of `k` particles. -/
noncomputable def cfg (μ : Measure 𝒳) (o : 𝒳 → 𝒳 → Prop) (H : 𝒳 → ℂ) (k : ℕ) : ℂ :=
  ∫ x : Fin k → 𝒳, wt o H x ∂Measure.pi fun _ => μ

/-- **The partition function** of a gas of particles whose only interaction is that they may not overlap.
The activity `H` is a complex function on the space of the particles. -/
noncomputable def Z (μ : Measure 𝒳) (o : 𝒳 → 𝒳 → Prop) (H : 𝒳 → ℂ) : ℂ :=
  ∑' k : ℕ, ((k.factorial : ℂ))⁻¹ * cfg μ o H k

/-! ### One particle singled out -/

lemma compat_insertNth {o : 𝒳 → 𝒳 → Prop} (hs : ∀ x y, o x y → o y x) {k : ℕ} (j : Fin (k + 1)) (y : 𝒳)
    (x : Fin k → 𝒳) : Compat o (Fin.insertNth (α := fun _ => 𝒳) j y x) ↔
      (∀ i, ¬ o y (x i)) ∧ Compat o x := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i l hil hi => ?_⟩
    · have := h j (j.succAbove i) (Fin.succAbove_ne j i).symm
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at this
      exact this hi
    · have := h (j.succAbove i) (j.succAbove l) fun h => hil (Fin.succAbove_right_injective h)
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at this
      exact this hi
  · rintro ⟨h1, h2⟩ m n hmn
    rcases Fin.eq_self_or_eq_succAbove j m with h | ⟨i, h⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove j n with h' | ⟨l, h'⟩
    · exact absurd (h.trans h'.symm) hmn
    · rw [h, h', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; exact h1 l
    · rw [h, h', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact fun h3 => h1 i (hs _ _ h3)
    · rw [h, h', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact h2 i l fun h3 => hmn (by rw [h, h', h3])

open Classical in
/-- The product over the other particles vanishes if one of them overlaps with the one at `y`. -/
lemma wt_hard (o : 𝒳 → 𝒳 → Prop) (y : 𝒳) (H : 𝒳 → ℂ) {k : ℕ} (x : Fin k → 𝒳) :
    wt o (hard o y H) x = if (∀ i, ¬ o y (x i)) ∧ Compat o x then ∏ i, H (x i) else 0 := by
  by_cases h1 : ∀ i, ¬ o y (x i)
  · by_cases h2 : Compat o x
    · rw [ite_eq_left ⟨h1, h2⟩, wt, ite_eq_left h2]
      exact Finset.prod_congr rfl fun i _ => by rw [hard, ite_eq_right (h1 i)]
    · rw [ite_eq_right fun h => h2 h.2, wt, ite_eq_right h2]
  · rw [ite_eq_right fun h => h1 h.1]
    push Not at h1
    obtain ⟨i, hi⟩ := h1
    rw [wt]
    split_ifs
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hard, ite_eq_left hi])
    · rfl

/-! ### Measurability and bounds -/

lemma measurableSet_compat {o : 𝒳 → 𝒳 → Prop} (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (k : ℕ) :
    MeasurableSet {x : Fin k → 𝒳 | Compat o x} := by
  have h : {x : Fin k → 𝒳 | Compat o x} = ⋂ i, ⋂ j, {x | i ≠ j → ¬ o (x i) (x j)} := by
    ext x; simp [Compat]
  rw [h]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · have h1 : {x : Fin k → 𝒳 | i ≠ j → ¬ o (x i) (x j)} =
        ((fun x : Fin k → 𝒳 => (x i, x j)) ⁻¹' {p : 𝒳 × 𝒳 | o p.1 p.2})ᶜ := by
      ext x; simp [hij]
    rw [h1]
    exact (((measurable_pi_apply i).prodMk (measurable_pi_apply j)) ho).compl

variable {Θ : Type*} [MeasurableSpace Θ]

lemma measurable_wt {o : 𝒳 → 𝒳 → Prop} (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) {K : Θ → 𝒳 → ℂ}
    (hK : Measurable fun p : Θ × 𝒳 => K p.1 p.2) (k : ℕ) :
    Measurable fun p : Θ × (Fin k → 𝒳) => wt o (K p.1) p.2 := by
  classical
  refine Measurable.ite (measurable_snd (measurableSet_compat ho k)) ?_ measurable_const
  exact Finset.measurable_fun_prod _ fun i _ =>
    hK.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

lemma measurable_hard {o : 𝒳 → 𝒳 → Prop} (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) {K : Θ → 𝒳 → ℂ}
    (hK : Measurable fun p : Θ × 𝒳 => K p.1 p.2) {y : Θ → 𝒳} (hy : Measurable y) :
    Measurable fun p : Θ × 𝒳 => hard o (y p.1) (K p.1) p.2 := by
  classical
  exact Measurable.ite (((hy.comp measurable_fst).prodMk measurable_snd) ho) measurable_const hK

lemma norm_wt_le (o : 𝒳 → 𝒳 → Prop) (H : 𝒳 → ℂ) {k : ℕ} (x : Fin k → 𝒳) :
    ‖wt o H x‖ ≤ ∏ i, ‖H (x i)‖ := by
  classical
  rw [wt]
  split_ifs
  · rw [norm_prod]
  · rw [norm_zero]; exact Finset.prod_nonneg fun _ _ => norm_nonneg _

lemma norm_hard_le (o : 𝒳 → 𝒳 → Prop) (y : 𝒳) (H : 𝒳 → ℂ) (x : 𝒳) : ‖hard o y H x‖ ≤ ‖H x‖ := by
  classical
  rw [hard]; split_ifs
  · rw [norm_zero]; exact norm_nonneg _
  · exact le_rfl

variable {μ : Measure 𝒳} [SigmaFinite μ]

lemma integrable_wt {o : 𝒳 → 𝒳 → Prop} (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) {H : 𝒳 → ℂ}
    (hm : Measurable H) (hi : Integrable H μ) (k : ℕ) :
    Integrable (fun x : Fin k → 𝒳 => wt o H x) (Measure.pi fun _ => μ) := by
  refine Integrable.mono' (Integrable.fintype_prod (f := fun _ : Fin k => fun x => ‖H x‖) fun _ => hi.norm)
    ?_ (Eventually.of_forall fun x => norm_wt_le o H x)
  have h := measurable_wt (Θ := Unit) ho (K := fun _ => H) (hm.comp measurable_snd) k
  exact (h.comp (measurable_const (a := ())|>.prodMk measurable_id)).aestronglyMeasurable

lemma norm_cfg_le (o : 𝒳 → 𝒳 → Prop) {H : 𝒳 → ℂ} (hi : Integrable H μ) (k : ℕ) :
    ‖cfg μ o H k‖ ≤ (∫ x, ‖H x‖ ∂μ) ^ k := by
  have h1 := norm_integral_le_of_norm_le (μ := Measure.pi fun _ : Fin k => μ) (f := fun x => wt o H x)
    (Integrable.fintype_prod (f := fun _ : Fin k => fun x => ‖H x‖) fun _ => hi.norm)
    (Eventually.of_forall fun x => norm_wt_le o H x)
  refine h1.trans (le_of_eq ?_)
  rw [integral_fintype_prod_eq_pow (fun x => ‖H x‖), Fintype.card_fin]

/-- If the activity is smaller than an integrable function, so is every term. -/
lemma norm_cfg_le_of_le (o : 𝒳 → 𝒳 → Prop) {H : 𝒳 → ℂ} {h : 𝒳 → ℝ} (hi : Integrable h μ)
    (hH : ∀ x, ‖H x‖ ≤ h x) (k : ℕ) : ‖cfg μ o H k‖ ≤ (∫ x, h x ∂μ) ^ k := by
  have h1 := norm_integral_le_of_norm_le (μ := Measure.pi fun _ : Fin k => μ) (f := fun x => wt o H x)
    (Integrable.fintype_prod (f := fun _ : Fin k => h) fun _ => hi)
    (Eventually.of_forall fun x => (norm_wt_le o H x).trans
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hH (x i)))
  refine h1.trans (le_of_eq ?_)
  rw [integral_fintype_prod_eq_pow h, Fintype.card_fin]

lemma cfg_zero (o : 𝒳 → 𝒳 → Prop) (H : 𝒳 → ℂ) : cfg μ o H 0 = 1 := by
  classical
  have h : ∀ x : Fin 0 → 𝒳, wt o H x = 1 := fun x => by
    rw [wt, ite_eq_left (show Compat o x from fun i => i.elim0)]; simp
  simp only [cfg, h]
  rw [integral_const, measureReal_def, Measure.pi_univ]
  simp

lemma summable_Z (o : 𝒳 → 𝒳 → Prop) {H : 𝒳 → ℂ} {h : 𝒳 → ℝ} (hi : Integrable h μ) (hH : ∀ x, ‖H x‖ ≤ h x) :
    Summable fun k : ℕ => ‖((k.factorial : ℂ))⁻¹ * cfg μ o H k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (Real.summable_pow_div_factorial (∫ x, h x ∂μ))
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  gcongr
  exact norm_cfg_le_of_le o hi hH k

lemma hasSum_Z (o : 𝒳 → 𝒳 → Prop) {H : 𝒳 → ℂ} {h : 𝒳 → ℝ} (hi : Integrable h μ) (hH : ∀ x, ‖H x‖ ≤ h x) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ))⁻¹ * cfg μ o H k) (Z μ o H) :=
  (summable_Z o hi hH).of_norm.hasSum

/-- `|Ξ| ≤ exp ∫ |H|`. -/
lemma norm_Z_le (o : 𝒳 → 𝒳 → Prop) {H : 𝒳 → ℂ} {h : 𝒳 → ℝ} (hi : Integrable h μ) (hH : ∀ x, ‖H x‖ ≤ h x) :
    ‖Z μ o H‖ ≤ Real.exp (∫ x, h x ∂μ) := by
  have h1 : HasSum (fun k : ℕ => (∫ x, h x ∂μ) ^ k / (k.factorial : ℝ)) (Real.exp (∫ x, h x ∂μ)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (∫ x, h x ∂μ)
  refine tsum_of_norm_bounded h1 fun k => ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  gcongr
  exact norm_cfg_le_of_le o hi hH k

lemma measurable_cfg {o : 𝒳 → 𝒳 → Prop} (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) {K : Θ → 𝒳 → ℂ}
    (hK : Measurable fun p : Θ × 𝒳 => K p.1 p.2) (k : ℕ) : Measurable fun θ => cfg μ o (K θ) k :=
  ((measurable_wt ho hK k).stronglyMeasurable.integral_prod_right').measurable

/-- The partition function depends measurably on parameters. -/
lemma measurable_Z {o : 𝒳 → 𝒳 → Prop} (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) {K : Θ → 𝒳 → ℂ}
    (hK : Measurable fun p : Θ × 𝒳 => K p.1 p.2) {h : Θ → 𝒳 → ℝ} (hi : ∀ θ, Integrable (h θ) μ)
    (hKh : ∀ θ x, ‖K θ x‖ ≤ h θ x) : Measurable fun θ => Z μ o (K θ) := by
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) θ => ∑ k ∈ Finset.range n, ((k.factorial : ℂ))⁻¹ * cfg μ o (K θ) k) (fun n => ?_) ?_
  · exact Finset.measurable_fun_sum _ fun k _ => (measurable_cfg ho hK k).const_mul _
  · rw [tendsto_pi_nhds]
    exact fun θ => (hasSum_Z o (hi θ) (hKh θ)).tendsto_sum_nat

/-- An empty gas: `Ξ = 1`. -/
lemma Z_zero (o : 𝒳 → 𝒳 → Prop) : Z μ o (fun _ => 0) = 1 := by
  classical
  rw [Z, tsum_eq_single 0]
  · rw [cfg_zero]; simp
  · intro k hk
    have h : ∀ x : Fin k → 𝒳, wt o (fun _ => (0 : ℂ)) x = 0 := fun x => by
      rw [wt]; split_ifs
      · rw [Finset.prod_const, zero_pow]; simpa using hk
      · rfl
    simp only [cfg, h]
    simp

end Gas

/-! ## 2. The change of the partition function with the activity -/

section Identity

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ] {o : 𝒳 → 𝒳 → Prop}

/-- Lebesgue measure on the interval `(0, 1]` of the parameter `s`. -/
noncomputable def unitInt : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitInt := ⟨by simp [unitInt]⟩

lemma ae_unitInt : ∀ᵐ s ∂unitInt, s ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc

/-- An activity: measurable and integrable. -/
structure Act (μ : Measure 𝒳) (H : 𝒳 → ℂ) : Prop where
  meas : Measurable H
  int : Integrable H μ

open Classical in
/-- Particle `j` carries the activity `G`, the others `H + s G`. -/
noncomputable def term (o : 𝒳 → 𝒳 → Prop) (H G : 𝒳 → ℂ) {k : ℕ} (j : Fin (k + 1)) (s : ℝ)
    (x : Fin (k + 1) → 𝒳) : ℂ :=
  if Compat o x then G (x j) * ∏ i, (H (x (j.succAbove i)) + s * G (x (j.succAbove i))) else 0

lemma prod_erase_succAbove {k : ℕ} (f : Fin (k + 1) → ℂ) (j : Fin (k + 1)) :
    ∏ i ∈ Finset.univ.erase j, f i = ∏ i, f (j.succAbove i) := by
  rw [← Finset.compl_singleton, ← Fin.image_succAbove_univ,
    Finset.prod_image fun a _ b _ h => Fin.succAbove_right_injective h]

/-- The fundamental theorem of calculus for the product of the activities. -/
lemma wt_add_sub (H G : 𝒳 → ℂ) {k : ℕ} (x : Fin (k + 1) → 𝒳) :
    wt o (fun y => H y + G y) x - wt o H x = ∫ s, ∑ j, term o H G j s x ∂unitInt := by
  classical
  by_cases hx : Compat o x
  swap
  · simp only [wt, term, hx, ite_false, sub_zero, Finset.sum_const_zero, integral_zero]
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ∏ i, (H (x i) + (s : ℂ) * G (x i)))
      (∑ j, term o H G j s x) s := by
    intro s
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
        HasDerivAt (fun s : ℝ => H (x i) + (s : ℂ) * G (x i)) (G (x i)) s := fun i _ => by
      simpa using ((((hasDerivAt_id s).ofReal_comp).mul_const (G (x i))).const_add (H (x i)))
    refine (HasDerivAt.fun_finsetProd h1).congr_deriv (Finset.sum_congr rfl fun j _ => ?_)
    rw [term, ite_eq_left hx, smul_eq_mul, prod_erase_succAbove, mul_comm]
  have hc : Continuous fun s : ℝ => ∑ j, term o H G j s x := by
    simp only [term, hx, ite_true]
    fun_prop
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => hd s)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at h2
  rw [unitInt, h2, wt, wt, ite_eq_left hx, ite_eq_left hx]
  simp

lemma term_insertNth (hs : ∀ x y, o x y → o y x) (H G : 𝒳 → ℂ) {k : ℕ} (j : Fin (k + 1)) (s : ℝ) (y : 𝒳)
    (x : Fin k → 𝒳) : term o H G j s (Fin.insertNth (α := fun _ => 𝒳) j y x) =
      G y * wt o (hard o y fun x => H x + s * G x) x := by
  classical
  rw [term, wt_hard, mul_ite, mul_zero]
  simp only [compat_insertNth hs, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma measurable_term (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) {H G : 𝒳 → ℂ} (hH : Measurable H)
    (hG : Measurable G) {k : ℕ} (j : Fin (k + 1)) :
    Measurable fun p : (Fin (k + 1) → 𝒳) × ℝ => term o H G j p.2 p.1 := by
  classical
  have h1 : ∀ i : Fin (k + 1), Measurable fun p : (Fin (k + 1) → 𝒳) × ℝ => p.1 i := fun i =>
    (measurable_pi_apply i).comp measurable_fst
  refine Measurable.ite (measurable_fst (measurableSet_compat ho _)) ?_ measurable_const
  refine (hG.comp (h1 j)).mul (Finset.measurable_fun_prod _ fun i _ => ?_)
  exact (hH.comp (h1 _)).add ((Complex.measurable_ofReal.comp measurable_snd).mul (hG.comp (h1 _)))

lemma norm_term_le (H G : 𝒳 → ℂ) {k : ℕ} (j : Fin (k + 1)) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (x : Fin (k + 1) → 𝒳) : ‖term o H G j s x‖ ≤ ∏ i, (‖H (x i)‖ + ‖G (x i)‖) := by
  classical
  have h0 : 0 ≤ ∏ i, (‖H (x i)‖ + ‖G (x i)‖) := Finset.prod_nonneg fun _ _ => by positivity
  rw [term]
  split_ifs
  swap
  · rw [norm_zero]; exact h0
  rw [norm_mul, norm_prod, Fin.prod_univ_succAbove (fun i => ‖H (x i)‖ + ‖G (x i)‖) j]
  refine mul_le_mul (by linarith [norm_nonneg (H (x j))]) (Finset.prod_le_prod₀
    (fun _ _ => norm_nonneg _) fun i _ => ?_) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

variable (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x)
include ho hs

/-- **The change of the integral over `k + 1` particles.** -/
lemma cfg_add_sub {H G : 𝒳 → ℂ} (hH : Act μ H) (hG : Act μ G) (k : ℕ) :
    cfg μ o (fun x => H x + G x) (k + 1) - cfg μ o H (k + 1) =
      (k + 1) * ∫ p : ℝ × 𝒳, G p.2 * cfg μ o (hard o p.2 fun x => H x + p.1 * G x) k ∂(unitInt.prod μ) := by
  set b : 𝒳 → ℝ := fun x => ‖H x‖ + ‖G x‖ with hb
  have hbi : Integrable b μ := hH.int.norm.add hG.int.norm
  have hBi : Integrable (fun x : Fin (k + 1) → 𝒳 => ∏ i, b (x i)) (Measure.pi fun _ => μ) :=
    Integrable.fintype_prod (f := fun _ : Fin (k + 1) => b) fun _ => hbi
  -- integrability of the single terms in all variables
  have hT : ∀ j : Fin (k + 1), Integrable (fun p : (Fin (k + 1) → 𝒳) × ℝ => term o H G j p.2 p.1)
      ((Measure.pi fun _ => μ).prod unitInt) := by
    intro j
    have h1 : Integrable (fun p : (Fin (k + 1) → 𝒳) × ℝ => (∏ i, b (p.1 i)) * 1)
        ((Measure.pi fun _ => μ).prod unitInt) := hBi.mul_prod (integrable_const 1)
    refine Integrable.mono' h1 (measurable_term ho hH.meas hG.meas j).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := Measure.pi fun _ : Fin (k + 1) => μ)
      (ν := unitInt)).ae ae_unitInt] with p hp
    rw [mul_one]; exact norm_term_le H G j hp p.1
  -- the integral over the positions of the other particles
  have hin : ∀ (j : Fin (k + 1)), ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫ x, term o H G j s x ∂(Measure.pi fun _ : Fin (k + 1) => μ) =
        ∫ y, G y * cfg μ o (hard o y fun x => H x + s * G x) k ∂μ := by
    intro j s hs1
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) j).symm
    have h1 : Integrable (fun x => term o H G j s x) (Measure.pi fun _ : Fin (k + 1) => μ) :=
      Integrable.mono' hBi ((measurable_term ho hH.meas hG.meas j).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun x => norm_term_le H G j hs1 x)
    have h2 : Integrable (fun q : 𝒳 × (Fin k → 𝒳) =>
        term o H G j s (Fin.insertNth (α := fun _ => 𝒳) j q.1 q.2)) (μ.prod (Measure.pi fun _ => μ)) :=
      (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h1
    have h3 : ∫ x, term o H G j s x ∂(Measure.pi fun _ : Fin (k + 1) => μ) =
        ∫ q : 𝒳 × (Fin k → 𝒳), term o H G j s (Fin.insertNth (α := fun _ => 𝒳) j q.1 q.2)
          ∂(μ.prod (Measure.pi fun _ => μ)) := (hmp.integral_comp' _).symm
    rw [h3, integral_prod _ h2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    simp only [term_insertNth hs]
    rw [integral_const_mul, cfg]
  -- the double integral
  have hJ : Integrable (fun p : ℝ × 𝒳 => G p.2 * cfg μ o (hard o p.2 fun x => H x + p.1 * G x) k)
      (unitInt.prod μ) := by
    have h1 : Integrable (fun p : ℝ × 𝒳 => (1 : ℝ) * (‖G p.2‖ * (∫ x, b x ∂μ) ^ k)) (unitInt.prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod (hG.int.norm.mul_const _)
    refine Integrable.mono' h1 ?_ ?_
    · have hK : Measurable fun q : (ℝ × 𝒳) × 𝒳 => H q.2 + (q.1.1 : ℂ) * G q.2 :=
        (hH.meas.comp measurable_snd).add
          ((Complex.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).mul
            (hG.meas.comp measurable_snd))
      exact ((hG.meas.comp measurable_snd).mul (measurable_cfg ho
        (measurable_hard ho
        (K := fun q : ℝ × 𝒳 => fun x => H x + (q.1 : ℂ) * G x) hK measurable_snd) k)).aestronglyMeasurable
    · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := unitInt) (ν := μ)).ae ae_unitInt] with p hp
      rw [one_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left (norm_cfg_le_of_le o hbi (fun x => ?_) k) (norm_nonneg _)
      refine (norm_hard_le o _ _ x).trans ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hp.2
  have hHG : Act μ fun x => H x + G x := ⟨hH.meas.add hG.meas, hH.int.add hG.int⟩
  calc cfg μ o (fun x => H x + G x) (k + 1) - cfg μ o H (k + 1)
      = ∫ x, (wt o (fun y => H y + G y) x - wt o H x) ∂(Measure.pi fun _ : Fin (k + 1) => μ) := by
        rw [cfg, cfg, integral_sub (integrable_wt ho hHG.meas hHG.int _)
          (integrable_wt ho hH.meas hH.int _)]
    _ = ∫ x, ∫ s, ∑ j, term o H G j s x ∂unitInt ∂(Measure.pi fun _ : Fin (k + 1) => μ) := by
        simp only [wt_add_sub]
    _ = ∫ s, ∫ x, ∑ j, term o H G j s x ∂(Measure.pi fun _ : Fin (k + 1) => μ) ∂unitInt :=
        integral_integral_swap (integrable_finsetSum _ fun j _ => hT j)
    _ = ∫ s, (k + 1) * ∫ y, G y * cfg μ o (hard o y fun x => H x + s * G x) k ∂μ ∂unitInt := by
        refine integral_congr_ae ?_
        filter_upwards [ae_unitInt] with s hs1
        have hTs : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), Integrable (fun x => term o H G j s x)
            (Measure.pi fun _ : Fin (k + 1) => μ) := fun j _ => Integrable.mono' hBi
          ((measurable_term ho hH.meas hG.meas j).comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Eventually.of_forall fun x => norm_term_le H G j hs1 x)
        rw [integral_finsetSum _ hTs, Finset.sum_congr rfl fun j _ => hin j s hs1, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl
    _ = _ := by rw [integral_const_mul, integral_prod _ hJ]

/-- **The change of the partition function with the activity.** The derivative of `Ξ[H + s G]` in `s` is the
integral over the position of one particle with the activity `G`, in the presence of which the others have
the activity `H + s G`. In integrated form. -/
theorem Z_add_sub {H G : 𝒳 → ℂ} (hH : Act μ H) (hG : Act μ G) :
    Z μ o (fun x => H x + G x) - Z μ o H =
      ∫ p : ℝ × 𝒳, G p.2 * Z μ o (hard o p.2 fun x => H x + p.1 * G x) ∂(unitInt.prod μ) := by
  set b : 𝒳 → ℝ := fun x => ‖H x‖ + ‖G x‖ with hb
  have hbi : Integrable b μ := hH.int.norm.add hG.int.norm
  have hb0 : 0 ≤ ∫ x, b x ∂μ := integral_nonneg fun x => by positivity
  have h1 := hasSum_Z (μ := μ) o hbi (H := fun x => H x + G x) fun x => norm_add_le _ _
  have h2 := hasSum_Z (μ := μ) o hbi (H := H) fun x => le_add_of_nonneg_right (norm_nonneg _)
  have h3 := h1.sub h2
  -- the terms with at least one particle
  have h4 : HasSum (fun k : ℕ => ∫ p : ℝ × 𝒳, G p.2 * (((k.factorial : ℂ))⁻¹ *
      cfg μ o (hard o p.2 fun x => H x + p.1 * G x) k) ∂(unitInt.prod μ))
      (Z μ o (fun x => H x + G x) - Z μ o H) := by
    have h5 := (hasSum_nat_add_iff' 1).2 h3
    simp only [Finset.range_one, Finset.sum_singleton, cfg_zero, sub_self, sub_zero] at h5
    refine h5.congr_fun fun k => ?_
    rw [← mul_sub, cfg_add_sub ho hs hH hG k, ← mul_assoc, Nat.factorial_succ]
    have h6 : (((k : ℂ) + 1)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h7 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h8 : (((k + 1) * k.factorial : ℕ) : ℂ)⁻¹ * ((k : ℂ) + 1) = ((k.factorial : ℂ))⁻¹ := by
      push_cast; field_simp
    rw [h8, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  have hae : ∀ᵐ p ∂(unitInt.prod μ), ∀ x, ‖hard o p.2 (fun x => H x + p.1 * G x) x‖ ≤ b x := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := unitInt) (ν := μ)).ae ae_unitInt] with p hp x
    refine (norm_hard_le o _ _ x).trans ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.2
  have hdom : ∀ k : ℕ, Integrable (fun p : ℝ × 𝒳 => (1 : ℝ) * (‖G p.2‖ *
      ((∫ x, b x ∂μ) ^ k / k.factorial))) (unitInt.prod μ) := fun k =>
    (integrable_const (1 : ℝ)).mul_prod (hG.int.norm.mul_const _)
  have hle : ∀ k : ℕ, ∀ᵐ p ∂(unitInt.prod μ), ‖G p.2 * (((k.factorial : ℂ))⁻¹ *
      cfg μ o (hard o p.2 fun x => H x + p.1 * G x) k)‖ ≤
        (1 : ℝ) * (‖G p.2‖ * ((∫ x, b x ∂μ) ^ k / k.factorial)) := by
    intro k
    filter_upwards [hae] with p hp
    rw [one_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    gcongr
    exact norm_cfg_le_of_le o hbi hp k
  have hK : Measurable fun q : (ℝ × 𝒳) × 𝒳 => H q.2 + (q.1.1 : ℂ) * G q.2 :=
    (hH.meas.comp measurable_snd).add
      ((Complex.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).mul (hG.meas.comp measurable_snd))
  have hint : ∀ k : ℕ, Integrable (fun p : ℝ × 𝒳 => G p.2 * (((k.factorial : ℂ))⁻¹ *
      cfg μ o (hard o p.2 fun x => H x + p.1 * G x) k)) (unitInt.prod μ) := fun k =>
    Integrable.mono' (hdom k) ((hG.meas.comp measurable_snd).mul ((measurable_cfg ho
      (measurable_hard ho
        (K := fun q : ℝ × 𝒳 => fun x => H x + (q.1 : ℂ) * G x) hK measurable_snd) k).const_mul _)).aestronglyMeasurable (hle k)
  have hsum : Summable fun k : ℕ => ∫ p : ℝ × 𝒳, ‖G p.2 * (((k.factorial : ℂ))⁻¹ *
      cfg μ o (hard o p.2 fun x => H x + p.1 * G x) k)‖ ∂(unitInt.prod μ) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => (integral_mono_ae (hint k).norm (hdom k) (hle k)).trans (le_of_eq ?_))
      ((Real.summable_pow_div_factorial (∫ x, b x ∂μ)).mul_left (∫ y, ‖G y‖ ∂μ))
    rw [integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun y => ‖G y‖ * ((∫ x, b x ∂μ) ^ k / k.factorial)),
      integral_mul_const]
    simp
  rw [← h4.tsum_eq, integral_tsum_of_summable_integral_norm hint hsum]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [tsum_mul_left, Z]

end Identity

/-! ## 3. Derivatives, real activities, hard spheres -/

section Derivative

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ] {o : 𝒳 → 𝒳 → Prop}

lemma Act.hard (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) {H : 𝒳 → ℂ} (hH : Act μ H) (y : 𝒳) :
    Act μ (Droplets.hard o y H) := by
  have h1 : Measurable (Droplets.hard o y H) := by
    have := measurable_hard (Θ := Unit) ho (K := fun _ => H) (hH.meas.comp measurable_snd)
      (y := fun _ => y) measurable_const
    exact this.comp (measurable_const (a := ()) |>.prodMk measurable_id)
  exact ⟨h1, hH.int.mono h1.aestronglyMeasurable (Eventually.of_forall fun x => norm_hard_le o y H x)⟩

variable (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x)
include ho hs

/-- The partition function is Lipschitz in the activity. -/
lemma norm_Z_add_sub_le {H G : 𝒳 → ℂ} (hH : Act μ H) (hG : Act μ G) :
    ‖Z μ o (fun x => H x + G x) - Z μ o H‖ ≤
      (∫ x, ‖G x‖ ∂μ) * Real.exp (∫ x, (‖H x‖ + ‖G x‖) ∂μ) := by
  have hbi : Integrable (fun x => ‖H x‖ + ‖G x‖) μ := hH.int.norm.add hG.int.norm
  rw [Z_add_sub ho hs hH hG]
  have h1 : Integrable (fun p : ℝ × 𝒳 => (1 : ℝ) * (‖G p.2‖ *
      Real.exp (∫ x, (‖H x‖ + ‖G x‖) ∂μ))) (unitInt.prod μ) :=
    (integrable_const (1 : ℝ)).mul_prod (hG.int.norm.mul_const _)
  refine (norm_integral_le_of_norm_le h1 ?_).trans (le_of_eq ?_)
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := unitInt) (ν := μ)).ae ae_unitInt] with p hp
    rw [one_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left (norm_Z_le o hbi fun x => ?_) (norm_nonneg _)
    refine (norm_hard_le o _ _ x).trans ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.2
  · rw [integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun y => ‖G y‖ *
      Real.exp (∫ x, (‖H x‖ + ‖G x‖) ∂μ)), integral_mul_const]
    simp

/-- A particle with the density `K` in the presence of which the others have the activity `H + s G`. -/
noncomputable def ins (μ : Measure 𝒳) [SigmaFinite μ] (o : 𝒳 → 𝒳 → Prop) (H G K : 𝒳 → ℂ) : ℂ :=
  ∫ p : ℝ × 𝒳, K p.2 * Z μ o (hard o p.2 fun x => H x + p.1 * G x) ∂(unitInt.prod μ)

omit hs in
lemma measurable_Z_hard {H G : 𝒳 → ℂ} (hH : Act μ H) (hG : Act μ G) :
    Measurable fun p : ℝ × 𝒳 => Z μ o (hard o p.2 fun x => H x + p.1 * G x) := by
  have hK : Measurable fun q : (ℝ × 𝒳) × 𝒳 => H q.2 + (q.1.1 : ℂ) * G q.2 :=
    (hH.meas.comp measurable_snd).add ((Complex.measurable_ofReal.comp
      (measurable_fst.comp measurable_fst)).mul (hG.meas.comp measurable_snd))
  refine measurable_Z ho (measurable_hard ho (K := fun q : ℝ × 𝒳 => fun x =>
    H x + (q.1 : ℂ) * G x) hK measurable_snd) (h := fun p x => ‖H x‖ + ‖(p.1 : ℂ) * G x‖)
    (fun p => hH.int.norm.add (hG.int.const_mul _).norm) fun p x => ?_
  exact (norm_hard_le o _ _ x).trans (norm_add_le _ _)

omit ho hs in
lemma norm_hard_add_le {H G : 𝒳 → ℂ} {s : ℝ} (hs1 : s ∈ Ioc (0 : ℝ) 1) (y x : 𝒳) :
    ‖hard o y (fun x => H x + s * G x) x‖ ≤ ‖H x‖ + ‖G x‖ := by
  refine (norm_hard_le o _ _ x).trans ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs1.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs1.2

omit ho hs in
lemma ae_unit_prod : ∀ᵐ p ∂(unitInt.prod μ), p.1 ∈ Ioc (0 : ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst (μ := unitInt) (ν := μ)).ae ae_unitInt

omit ho hs in
lemma integral_unit_prod (g : 𝒳 → ℝ) (c : ℝ) :
    ∫ p : ℝ × 𝒳, (1 : ℝ) * (g p.2 * c) ∂(unitInt.prod μ) = (∫ x, g x ∂μ) * c := by
  rw [integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun y => g y * c), integral_mul_const]
  simp

omit hs in
lemma integrable_ins {H G K : 𝒳 → ℂ} (hH : Act μ H) (hG : Act μ G) (hK : Act μ K) :
    Integrable (fun p : ℝ × 𝒳 => K p.2 * Z μ o (hard o p.2 fun x => H x + p.1 * G x))
      (unitInt.prod μ) := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod (hK.int.norm.mul_const
    (Real.exp (∫ x, (‖H x‖ + ‖G x‖) ∂μ))))
    ((hK.meas.comp measurable_snd).mul (measurable_Z_hard ho hH hG)).aestronglyMeasurable ?_
  filter_upwards [ae_unit_prod] with p hp
  rw [one_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_Z_le o (hH.int.norm.add hG.int.norm)
    (norm_hard_add_le hp p.2)) (norm_nonneg _)

omit hs ho in
lemma norm_ins_le {H G K : 𝒳 → ℂ} (hH : Act μ H) (hG : Act μ G) (hK : Act μ K) :
    ‖ins μ o H G K‖ ≤ (∫ x, ‖K x‖ ∂μ) * Real.exp (∫ x, (‖H x‖ + ‖G x‖) ∂μ) := by
  rw [ins, ← integral_unit_prod (μ := μ) (fun x => ‖K x‖)]
  refine norm_integral_le_of_norm_le ((integrable_const (1 : ℝ)).mul_prod (hK.int.norm.mul_const _)) ?_
  filter_upwards [ae_unit_prod] with p hp
  rw [one_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_Z_le o (hH.int.norm.add hG.int.norm)
    (norm_hard_add_le hp p.2)) (norm_nonneg _)

/-- The dependence of the inserted particle on the activity of the others. -/
lemma norm_ins_sub_le {H G K : 𝒳 → ℂ} (hH : Act μ H) (hG : Act μ G) (hK : Act μ K) :
    ‖ins μ o H G K - ∫ y, K y * Z μ o (hard o y H) ∂μ‖ ≤
      (∫ x, ‖K x‖ ∂μ) * ((∫ x, ‖G x‖ ∂μ) * Real.exp (∫ x, (‖H x‖ + ‖G x‖) ∂μ)) := by
  classical
  have h0 : Act μ fun _ : 𝒳 => (0 : ℂ) := ⟨measurable_const, integrable_zero _ _ _⟩
  have i1 := integrable_ins ho hH hG hK
  have i0 := integrable_ins ho hH h0 hK
  have e0 : ∀ p : ℝ × 𝒳, (fun x => H x + (p.1 : ℂ) * (0 : ℂ)) = H := fun p => by funext x; simp
  simp only [e0] at i0
  have h1 : ∫ y, K y * Z μ o (hard o y H) ∂μ =
      ∫ p : ℝ × 𝒳, K p.2 * Z μ o (hard o p.2 H) ∂(unitInt.prod μ) := by
    rw [integral_prod _ i0]; simp
  rw [ins, h1, ← integral_sub i1 i0, ← integral_unit_prod (μ := μ) (fun x => ‖K x‖)]
  refine norm_integral_le_of_norm_le ((integrable_const (1 : ℝ)).mul_prod (hK.int.norm.mul_const _)) ?_
  filter_upwards [ae_unit_prod] with p hp
  rw [one_mul, ← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h3 : (hard o p.2 fun x => H x + p.1 * G x) =
      fun x => hard o p.2 H x + hard o p.2 (fun x => p.1 * G x) x := by
    funext x; simp only [hard]; split_ifs <;> simp
  have hsG : Act μ (fun x => (p.1 : ℂ) * G x) := ⟨hG.meas.const_mul _, hG.int.const_mul _⟩
  have h4 := norm_Z_add_sub_le ho hs (hH.hard ho p.2) (hsG.hard ho p.2)
  rw [← h3] at h4
  have h5 : ∀ x, ‖hard o p.2 (fun x => (p.1 : ℂ) * G x) x‖ ≤ ‖G x‖ := fun x => by
    refine (norm_hard_le o _ _ x).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.2
  refine h4.trans (mul_le_mul (integral_mono (hsG.hard ho p.2).int.norm hG.int.norm h5)
    (Real.exp_le_exp.2 (integral_mono ((hH.hard ho p.2).int.norm.add (hsG.hard ho p.2).int.norm)
      (hH.int.norm.add hG.int.norm) fun x => add_le_add (norm_hard_le o _ _ x) (h5 x)))
    (Real.exp_pos _).le (integral_nonneg fun _ => norm_nonneg _))

/-- The quadratic remainder of the partition function along a family of activities. -/
lemma norm_Z_remainder_le {H₁ H₀ F' : 𝒳 → ℂ} (h₁ : Act μ H₁) (h₀ : Act μ H₀) (hF' : Act μ F') {ζ : ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hζ : ‖ζ‖ ≤ 1)
    (hR : ∫ x, ‖H₁ x - H₀ x - ζ * F' x‖ ∂μ ≤ C * ‖ζ‖ ^ 2) :
    ‖Z μ o H₁ - Z μ o H₀ - ζ * ∫ y, F' y * Z μ o (hard o y H₀) ∂μ‖ ≤
      (C + (∫ x, ‖F' x‖ ∂μ) * ((∫ x, ‖F' x‖ ∂μ) + C)) *
        Real.exp ((∫ x, ‖H₀ x‖ ∂μ) + ((∫ x, ‖F' x‖ ∂μ) + C)) * ‖ζ‖ ^ 2 := by
  set N : ℝ := ∫ x, ‖F' x‖ ∂μ with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  set B : ℝ := (∫ x, ‖H₀ x‖ ∂μ) + (N + C) with hB
  set r := ‖ζ‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  set G : 𝒳 → ℂ := fun x => H₁ x - H₀ x with hGdef
  have hG : Act μ G := ⟨h₁.meas.sub h₀.meas, h₁.int.sub h₀.int⟩
  set Rm : 𝒳 → ℂ := fun x => H₁ x - H₀ x - ζ * F' x with hRm
  have hRa : Act μ Rm := ⟨hG.meas.sub (hF'.meas.const_mul _), hG.int.sub (hF'.int.const_mul _)⟩
  have hGi : ∫ x, ‖G x‖ ∂μ ≤ r * (N + C) := by
    have h1 : ∫ x, ‖G x‖ ∂μ ≤ ∫ x, (r * ‖F' x‖ + ‖Rm x‖) ∂μ := by
      refine integral_mono hG.int.norm ((hF'.int.norm.const_mul r).add hRa.int.norm) fun x => ?_
      have h2 : G x = ζ * F' x + Rm x := by simp only [hGdef, hRm]; ring
      beta_reduce
      rw [h2]
      exact (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_mul _ _)) le_rfl)
    rw [integral_add (hF'.int.norm.const_mul r) hRa.int.norm, integral_const_mul] at h1
    have h3 : C * r ^ 2 ≤ C * r := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [sq]; exact mul_le_of_le_one_left hr0 hζ
    calc ∫ x, ‖G x‖ ∂μ ≤ r * N + C * r := h1.trans (add_le_add le_rfl (hR.trans h3))
      _ = r * (N + C) := by ring
  have hsumB : Real.exp (∫ x, (‖H₀ x‖ + ‖G x‖) ∂μ) ≤ Real.exp B := by
    rw [integral_add h₀.int.norm hG.int.norm, hB]
    exact Real.exp_le_exp.2 (add_le_add le_rfl (hGi.trans
      (mul_le_of_le_one_left (add_nonneg hN0 hC) hζ)))
  have h1 : Z μ o H₁ - Z μ o H₀ = ins μ o H₀ G G := by
    have h2 := Z_add_sub ho hs h₀ hG
    have h3 : (fun x => H₀ x + G x) = H₁ := by funext x; simp only [hGdef]; ring
    rw [h3] at h2
    exact h2
  have h2 : ins μ o H₀ G G = ins μ o H₀ G Rm + ζ * ins μ o H₀ G F' := by
    rw [ins, ins, ins, ← integral_const_mul, ← integral_add (integrable_ins ho h₀ hG hRa)
      ((integrable_ins ho h₀ hG hF').const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp only [hRm, hGdef]; ring)
  have h3 : Z μ o H₁ - Z μ o H₀ - ζ * ∫ y, F' y * Z μ o (hard o y H₀) ∂μ =
      ins μ o H₀ G Rm + ζ * (ins μ o H₀ G F' - ∫ y, F' y * Z μ o (hard o y H₀) ∂μ) := by
    rw [h1, h2]; ring
  rw [h3]
  have h4 := norm_ins_le (o := o) h₀ hG hRa
  have h5 := norm_ins_sub_le ho hs h₀ hG hF'
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hE : 0 < Real.exp B := Real.exp_pos _
  have h6 : ‖ins μ o H₀ G Rm‖ ≤ C * r ^ 2 * Real.exp B :=
    h4.trans (mul_le_mul hR hsumB (Real.exp_pos _).le (by positivity))
  have h7 : ‖ins μ o H₀ G F' - ∫ y, F' y * Z μ o (hard o y H₀) ∂μ‖ ≤
      N * (r * (N + C) * Real.exp B) :=
    h5.trans (mul_le_mul_of_nonneg_left (mul_le_mul hGi hsumB (Real.exp_pos _).le (by positivity)) hN0)
  calc _ ≤ C * r ^ 2 * Real.exp B + r * (N * (r * (N + C) * Real.exp B)) :=
        add_le_add h6 (mul_le_mul_of_nonneg_left h7 hr0)
    _ = _ := by ring

/-- **Derivative of the partition function along a family of activities.** If
`F(w) = F(w₀) + (w - w₀) F' + O(|w - w₀|²)` in the mean, then `Ξ[F(w)]` has at `w₀` the derivative
`∫ F'(y) Ξ[F(w₀) in the presence of y] dμ(y)`. -/
theorem hasDerivAt_Z {F : ℂ → 𝒳 → ℂ} {F' : 𝒳 → ℂ} {w₀ : ℂ} (hF' : Act μ F') {C δ : ℝ} (hδ : 0 < δ)
    (hC : 0 ≤ C) (hF : ∀ w, ‖w - w₀‖ < δ → Act μ (F w))
    (hR : ∀ w, ‖w - w₀‖ < δ → ∫ x, ‖F w x - F w₀ x - (w - w₀) * F' x‖ ∂μ ≤ C * ‖w - w₀‖ ^ 2) :
    HasDerivAt (fun w => Z μ o (F w)) (∫ y, F' y * Z μ o (hard o y (F w₀)) ∂μ) w₀ := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun w => Z μ o (F w) - Z μ o (F w₀) -
      (w - w₀) • ∫ y, F' y * Z μ o (hard o y (F w₀)) ∂μ) =O[𝓝 w₀] fun w => ‖w - w₀‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound ((C + (∫ x, ‖F' x‖ ∂μ) * ((∫ x, ‖F' x‖ ∂μ) + C)) *
      Real.exp ((∫ x, ‖F w₀ x‖ ∂μ) + ((∫ x, ‖F' x‖ ∂μ) + C))) ?_
    filter_upwards [Metric.ball_mem_nhds w₀ (lt_min hδ one_pos)] with w hw
    rw [mem_ball, dist_eq_norm] at hw
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hw1 := hw.trans_le (min_le_left _ _)
    exact norm_Z_remainder_le ho hs (hF w hw1) (hF w₀ (by simpa using hδ)) hF' hC
      (hw.le.trans (min_le_right _ _)) (hR w hw1)
  refine h1.trans_isLittleO ?_
  have h2 : (fun w : ℂ => ‖w - w₀‖ ^ 2) =o[𝓝 w₀] fun w => ‖w - w₀‖ := by
    have h3 : Tendsto (fun w : ℂ => ‖w - w₀‖) (𝓝 w₀) (𝓝 0) := by
      have : Continuous fun w : ℂ => ‖w - w₀‖ := by fun_prop
      have h4 := this.tendsto w₀
      simpa using h4
    exact (Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto h3
  exact (Asymptotics.isLittleO_norm_right.1 h2)

/-- **The derivative in the overall activity.** -/
theorem hasDerivAt_Z_mul {F : 𝒳 → ℂ} (hF : Act μ F) (z : ℂ) :
    HasDerivAt (fun z : ℂ => Z μ o fun x => z * F x)
      (∫ y, F y * Z μ o (hard o y fun x => z * F x) ∂μ) z := by
  refine hasDerivAt_Z ho hs (F := fun z x => z * F x) hF one_pos le_rfl
    (fun z _ => ⟨hF.meas.const_mul _, hF.int.const_mul _⟩) fun w _ => ?_
  have h1 : ∀ x, ‖w * F x - z * F x - (w - z) * F x‖ = 0 := fun x => by
    rw [norm_eq_zero]; ring
  simp only [h1]
  simp

end Derivative

/-! ## 4. Sums over connected graphs -/

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The pairs of different points of `Y`, that is, the possible edges of a graph on `Y`. -/
def prs (Y : Finset V) : Finset (Sym2 V) := Y.sym2.filter fun e => ¬ e.IsDiag

lemma mem_prs {Y : Finset V} {e : Sym2 V} : e ∈ prs Y ↔ (∀ a ∈ e, a ∈ Y) ∧ ¬ e.IsDiag := by
  rw [prs, Finset.mem_filter, Finset.mem_sym2_iff]

lemma mk_mem_prs {Y : Finset V} {u v : V} : s(u, v) ∈ prs Y ↔ (u ∈ Y ∧ v ∈ Y) ∧ u ≠ v := by
  rw [mem_prs, Sym2.mk_isDiag_iff]
  simp

lemma prs_mono {Y Z : Finset V} (h : Y ⊆ Z) : prs Y ⊆ prs Z := fun e he => by
  rw [mem_prs] at he ⊢; exact ⟨fun a ha => h (he.1 a ha), he.2⟩

/-- The graph with the edges `S`. -/
abbrev eG (S : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))

/-- A property that is transported along all edges holds in the whole component. -/
lemma eG_closed {S : Finset (Sym2 V)} {p : V → Prop} (hp : ∀ u v, s(u, v) ∈ S → p u → p v) {a v : V}
    (h : (eG S).Reachable a v) (ha : p a) : p v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hp _ _ (by simpa using ((SimpleGraph.fromEdgeSet_adj _).1 hadj).1) ha)

lemma eG_step {S : Finset (Sym2 V)} {a u v : V} (h : (eG S).Reachable a u) (he : s(u, v) ∈ S) :
    (eG S).Reachable a v := by
  by_cases huv : u = v
  · rw [← huv]; exact h
  · exact h.trans ((SimpleGraph.fromEdgeSet_adj _).2 ⟨by simpa using he, huv⟩ : (eG S).Adj u v).reachable

lemma eG_mono {S T : Finset (Sym2 V)} (h : S ⊆ T) {a v : V} (h1 : (eG S).Reachable a v) : (eG T).Reachable a v :=
  eG_closed (p := fun v => (eG T).Reachable a v) (fun _ _ he hu => eG_step hu (h he)) h1 (SimpleGraph.Reachable.refl a)

/-- The sum over all graphs on `Y`: the product of `1 + w` over all pairs. -/
def gW (w : Sym2 V → ℝ) (Y : Finset V) : ℝ := ∏ e ∈ prs Y, (1 + w e)

open Classical in
/-- The sum over the graphs on `Y` that connect all points of `Y` with the point `a`. -/
noncomputable def gU (w : Sym2 V → ℝ) (a : V) (Y : Finset V) : ℝ :=
  ∑ S ∈ (prs Y).powerset, if ∀ v ∈ Y, (eG S).Reachable a v then ∏ e ∈ S, w e else 0

/-- **The component of one point.** In the sum over all graphs on `Z` the component `Y` of the point `a` is singled
out: a graph on `Z` consists of a connected graph on `Y` and of a graph on the other points. -/
theorem gW_split (w : Sym2 V → ℝ) {a : V} {Z : Finset V} (ha : a ∈ Z) :
    gW w Z = ∑ Y ∈ Z.powerset.filter (fun Y => a ∈ Y), gU w a Y * gW w (Z \ Y) := by
  classical
  rw [gW, Finset.prod_one_add]
  set cmp : Finset (Sym2 V) → Finset V := fun S => Z.filter fun v => (eG S).Reachable a v with hcmp
  have hmaps : ∀ S ∈ (prs Z).powerset, cmp S ∈ Z.powerset.filter (fun Y => a ∈ Y) := fun S _ =>
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
      Finset.mem_filter.2 ⟨ha, SimpleGraph.Reachable.refl a⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun Y hY => ?_
  obtain ⟨h1, haY⟩ := Finset.mem_filter.1 hY
  have hYZ : Y ⊆ Z := Finset.mem_powerset.1 h1
  rw [gU, gW, Finset.prod_one_add, ← Finset.sum_filter, Finset.sum_mul_sum, ← Finset.sum_product']
  -- an edge does not leave the component
  have hstay : ∀ S ⊆ prs Z, cmp S = Y → ∀ u v, s(u, v) ∈ S → u ∈ Y → v ∈ Y := by
    intro S hS hc u v he hu
    have h2 := mk_mem_prs.1 (hS he)
    rw [← hc] at hu ⊢
    exact Finset.mem_filter.2 ⟨h2.1.2, eG_step (Finset.mem_filter.1 hu).2 he⟩
  refine Finset.sum_nbij' (fun S => (S.filter fun e => e ∈ prs Y, S.filter fun e => e ∈ prs (Z \ Y))) (fun p => p.1 ∪ p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hS
    have h4 := Finset.mem_powerset.1 h2
    refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun e he => (Finset.mem_filter.1 he).2,
      fun v hv => ?_⟩, Finset.mem_powerset.2 fun e he => (Finset.mem_filter.1 he).2⟩
    have h5 : (eG S).Reachable a v := by rw [← h3] at hv; exact (Finset.mem_filter.1 hv).2
    refine (eG_closed (p := fun v => v ∈ Y ∧ (eG (S.filter fun e => e ∈ prs Y)).Reachable a v)
      (fun u v he hu => ?_) h5 ⟨haY, SimpleGraph.Reachable.refl a⟩).2
    have h6 := hstay S h4 h3 u v he hu.1
    exact ⟨h6, eG_step hu.2 (Finset.mem_filter.2 ⟨he, mk_mem_prs.2 ⟨⟨hu.1, h6⟩, (mk_mem_prs.1 (h4 he)).2⟩⟩)⟩
  · intro p hp
    obtain ⟨h2, h3⟩ := Finset.mem_product.1 hp
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h2
    have h6 := Finset.mem_powerset.1 h4
    have h7 := Finset.mem_powerset.1 h3
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.union_subset (h6.trans (prs_mono hYZ))
      (h7.trans (prs_mono Finset.sdiff_subset))), ?_⟩
    ext v
    rw [hcmp, Finset.mem_filter]
    constructor
    · rintro ⟨_, h8⟩
      refine eG_closed (p := fun v => v ∈ Y) (fun u v he hu => ?_) h8 haY
      rcases Finset.mem_union.1 he with h9 | h9
      · exact (mk_mem_prs.1 (h6 h9)).1.2
      · exact absurd hu (Finset.mem_sdiff.1 (mk_mem_prs.1 (h7 h9)).1.1).2
    · exact fun hv => ⟨hYZ hv, eG_mono Finset.subset_union_left (h5 v hv)⟩
  · intro S hS
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hS
    have h4 := Finset.mem_powerset.1 h2
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h5 | h5) <;> exact h5.1
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        have h5 := mk_mem_prs.1 (h4 he)
        by_cases hu : u ∈ Y
        · exact Or.inl ⟨he, mk_mem_prs.2 ⟨⟨hu, hstay S h4 h3 u v he hu⟩, h5.2⟩⟩
        · refine Or.inr ⟨he, mk_mem_prs.2 ⟨⟨Finset.mem_sdiff.2 ⟨h5.1.1, hu⟩,
            Finset.mem_sdiff.2 ⟨h5.1.2, fun hv => hu ?_⟩⟩, h5.2⟩⟩
          exact hstay S h4 h3 v u (by rwa [Sym2.eq_swap]) hv
  · intro p hp
    obtain ⟨h2, h3⟩ := Finset.mem_product.1 hp
    have h6 := Finset.mem_powerset.1 (Finset.mem_filter.1 h2).1
    have h7 := Finset.mem_powerset.1 h3
    have h8 : ∀ e, e ∈ prs Y → e ∈ prs (Z \ Y) → False := fun e => by
      induction e using Sym2.ind with
      | _ u v => exact fun h9 h10 => (Finset.mem_sdiff.1 (mk_mem_prs.1 h10).1.1).2 (mk_mem_prs.1 h9).1.1
    refine Prod.ext ?_ ?_
    · ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun h9 => h9.1.resolve_right fun h10 => h8 e h9.2 (h7 h10), fun h9 => ⟨Or.inl h9, h6 h9⟩⟩
    · ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun h9 => h9.1.resolve_left fun h10 => h8 e (h6 h10) h9.2, fun h9 => ⟨Or.inr h9, h7 h9⟩⟩
  · intro S hS
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hS
    have h4 := Finset.mem_powerset.1 h2
    have h8 : Disjoint (S.filter fun e => e ∈ prs Y) (S.filter fun e => e ∈ prs (Z \ Y)) := by
      refine Finset.disjoint_left.2 fun e => ?_
      induction e using Sym2.ind with
      | _ u v =>
        exact fun h9 h10 => (Finset.mem_sdiff.1 (mk_mem_prs.1 (Finset.mem_filter.1 h10).2).1.1).2
          (mk_mem_prs.1 (Finset.mem_filter.1 h9).2).1.1
    rw [← Finset.prod_union h8]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        have h5 := mk_mem_prs.1 (h4 he)
        by_cases hu : u ∈ Y
        · exact Or.inl ⟨he, mk_mem_prs.2 ⟨⟨hu, hstay S h4 h3 u v he hu⟩, h5.2⟩⟩
        · refine Or.inr ⟨he, mk_mem_prs.2 ⟨⟨Finset.mem_sdiff.2 ⟨h5.1.1, hu⟩,
            Finset.mem_sdiff.2 ⟨h5.1.2, fun hv => hu ?_⟩⟩, h5.2⟩⟩
          exact hstay S h4 h3 v u (by rwa [Sym2.eq_swap]) hv
    · rintro (h5 | h5) <;> exact h5.1

/-! ### Relabelling -/

lemma sum_powerset_map {α β R : Type*} [AddCommMonoid R] (φ : α ↪ β) (s : Finset α) (F : Finset β → R) :
    ∑ T ∈ (s.map φ).powerset, F T = ∑ S ∈ s.powerset, F (S.map φ) := by
  classical
  rw [Finset.map_eq_image, Finset.powerset_image, Finset.sum_image fun x _ y _ h => Finset.image_injective φ.injective h]
  simp only [← Finset.map_eq_image]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma prs_map (f : κ ↪ V) (Y : Finset κ) : prs (Y.map f) = (prs Y).map f.sym2Map := by
  rw [prs, Finset.sym2_map, Finset.filter_map, prs]
  congr 1
  refine Finset.filter_congr fun e _ => not_congr ?_
  exact Sym2.isDiag_map f.injective

lemma reach_map (f : κ ↪ V) (S : Finset (Sym2 κ)) (a v : κ) :
    (eG (S.map f.sym2Map)).Reachable (f a) (f v) ↔ (eG S).Reachable a v := by
  constructor
  · intro h
    have h1 := eG_closed (p := fun u => ∃ v, f v = u ∧ (eG S).Reachable a v) (fun u u' he hu => ?_) h
      ⟨a, rfl, SimpleGraph.Reachable.refl a⟩
    · obtain ⟨v', h2, h3⟩ := h1
      rwa [f.injective h2] at h3
    · obtain ⟨x, rfl, hx⟩ := hu
      obtain ⟨e, he1, he2⟩ := Finset.mem_map.1 he
      induction e using Sym2.ind with
      | _ p q =>
        have h3 : s(f p, f q) = s(f x, u') := he2
        rcases Sym2.eq_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · rw [f.injective h4] at he1
          exact ⟨q, h5, eG_step hx he1⟩
        · rw [f.injective h5, Sym2.eq_swap] at he1
          exact ⟨p, h4, eG_step hx he1⟩
  · intro h
    refine eG_closed (p := fun v => (eG (S.map f.sym2Map)).Reachable (f a) (f v)) (fun u u' he hu => ?_) h
      (SimpleGraph.Reachable.refl _)
    exact eG_step hu (Finset.mem_map.2 ⟨s(u, u'), he, rfl⟩)

/-- The sums do not depend on the names of the points. -/
lemma gW_map (f : κ ↪ V) (w : Sym2 V → ℝ) (Y : Finset κ) : gW w (Y.map f) = gW (fun e => w (e.map f)) Y := by
  rw [gW, prs_map, Finset.prod_map]; rfl

lemma gU_map (f : κ ↪ V) (w : Sym2 V → ℝ) (a : κ) (Y : Finset κ) :
    gU w (f a) (Y.map f) = gU (fun e => w (e.map f)) a Y := by
  classical
  rw [gU, prs_map, sum_powerset_map, gU]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : (∀ v ∈ Y.map f, (eG (S.map f.sym2Map)).Reachable (f a) v) ↔ ∀ v ∈ Y, (eG S).Reachable a v := by
    constructor
    · exact fun h v hv => (reach_map f S a v).1 (h _ (Finset.mem_map_of_mem f hv))
    · intro h v hv
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
      exact (reach_map f S a v').2 (h v' hv')
  simp only [h1, Finset.prod_map]
  rfl

/-! ### The sign -/

/-- Every property that is constant on the classes of `c` and along the edges of `S` is constant: the graph `S` connects
the classes of points with the same label `c`. -/
def Conn (c : V → V) (S : Finset (Sym2 V)) : Prop :=
  ∀ g : V → Prop, (∀ u v, c u = c v → (g u ↔ g v)) → (∀ u v, s(u, v) ∈ S → (g u ↔ g v)) → ∀ u v, (g u ↔ g v)

open Classical in
/-- The sum over the graphs with edges in `P` that connect the classes of `c`. -/
noncomputable def gCon (w : Sym2 V → ℝ) (c : V → V) (P : Finset (Sym2 V)) : ℝ :=
  ∑ S ∈ P.powerset, if Conn c S then ∏ e ∈ S, w e else 0

/-- The classes of `x` and `y` are joined: the edge between them is contracted. -/
def mrg (c : V → V) (x y : V) : V → V := fun v => if c v = c x then c y else c v

lemma conn_insert (c : V → V) (x y : V) (S : Finset (Sym2 V)) : Conn c (insert s(x, y) S) ↔ Conn (mrg c x y) S := by
  constructor
  · intro h g h1 h2
    refine h g (fun u v huv => h1 u v (by simp only [mrg, huv])) fun u v he => ?_
    rcases Finset.mem_insert.1 he with h3 | h3
    · have h4 : g x ↔ g y := h1 x y (by by_cases h5 : c y = c x <;> simp [mrg, h5])
      rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h4
      · exact h4.symm
    · exact h2 u v h3
  · intro h g h1 h2
    have h4 : g x ↔ g y := h2 x y (Finset.mem_insert_self _ _)
    have h5 : ∀ v, c v = c x → (g v ↔ g y) := fun v hv => (h1 v x hv).trans h4
    refine h g (fun u v huv => ?_) fun u v he => h2 u v (Finset.mem_insert_of_mem he)
    simp only [mrg] at huv
    split_ifs at huv with h6 h7 h7
    · exact h1 u v (h6.trans h7.symm)
    · exact (h5 u h6).trans (h1 y v huv)
    · exact (h1 u y huv).trans (h5 v h7).symm
    · exact h1 u v huv

lemma gCon_insert (w : Sym2 V → ℝ) (c : V → V) {x y : V} {P : Finset (Sym2 V)} (h : s(x, y) ∉ P) :
    gCon w c (insert s(x, y) P) = gCon w c P + w s(x, y) * gCon w (mrg c x y) P := by
  classical
  rw [gCon, Finset.sum_powerset_insert h, gCon, gCon, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  have h1 : s(x, y) ∉ S := fun h2 => h (Finset.mem_powerset.1 hS h2)
  simp only [conn_insert]
  split_ifs
  · rw [Finset.prod_insert h1]
  · rw [mul_zero]

/-- **The sign.** If one edge of a graph is removed or contracted, the sums for the three graphs satisfy
`Φ = Φ(removed) - Φ(contracted)`. By induction the sign alternates with the number of the classes. Here the edges have
the weights `w` between `-1` and `0`. -/
theorem gCon_sign [Nonempty V] {w : Sym2 V → ℝ} (hw : ∀ e, -1 ≤ w e ∧ w e ≤ 0) (P : Finset (Sym2 V)) :
    ∀ c : V → V, 0 ≤ (-1) ^ ((Finset.univ.image c).card + 1) * gCon w c P := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro c
    rw [gCon, Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty]
    split_ifs with h
    · obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      have h1 : Finset.univ.image c = {c v₀} := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨u, rfl⟩
          exact ((h (fun u => c u = c v₀) (fun u v huv => by simp only [huv]) (fun u v he => by simp at he) u v₀).2 rfl)
        · rintro rfl; exact ⟨v₀, rfl⟩
      rw [h1, Finset.card_singleton]; norm_num
    · rw [mul_zero]
  | insert e P he ih =>
    intro c
    induction e using Sym2.ind with
    | _ x y =>
      rw [gCon_insert w c he]
      have h1 := ih c
      have h2 := ih (mrg c x y)
      obtain ⟨h3, h4⟩ := hw s(x, y)
      by_cases h5 : c x = c y
      · -- both ends in one class
        have h6 : mrg c x y = c := by funext v; simp only [mrg]; split_ifs with h7 <;> simp [h7, h5]
        rw [h6]
        calc (0 : ℝ) ≤ (1 + w s(x, y)) * ((-1) ^ ((Finset.univ.image c).card + 1) * gCon w c P) :=
              mul_nonneg (by linarith) h1
          _ = _ := by ring
      · -- two classes are joined
        have h6 : Finset.univ.image (mrg c x y) = (Finset.univ.image c).erase (c x) := by
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, mrg]
          constructor
          · rintro ⟨v, rfl⟩
            split_ifs with h7
            · exact ⟨fun h8 => h5 h8.symm, y, rfl⟩
            · exact ⟨h7, v, rfl⟩
          · rintro ⟨h7, v, rfl⟩
            exact ⟨v, by rw [ite_eq_right h7]⟩
        have h7 : (Finset.univ.image c).card = (Finset.univ.image (mrg c x y)).card + 1 := by
          rw [h6, Finset.card_erase_add_one (Finset.mem_image_of_mem c (Finset.mem_univ x))]
        rw [h7] at h1 ⊢
        have h8 : (-1 : ℝ) ^ ((Finset.univ.image (mrg c x y)).card + 1 + 1) = -(-1) ^ ((Finset.univ.image (mrg c x y)).card + 1) := by
          rw [pow_succ]; ring
        calc (0 : ℝ) ≤ (-1) ^ ((Finset.univ.image (mrg c x y)).card + 1 + 1) * gCon w c P +
              -w s(x, y) * ((-1) ^ ((Finset.univ.image (mrg c x y)).card + 1) * gCon w (mrg c x y) P) :=
              add_nonneg h1 (mul_nonneg (by linarith) h2)
          _ = _ := by rw [h8]; ring

lemma conn_id (a : V) (S : Finset (Sym2 V)) : Conn id S ↔ ∀ v ∈ (Finset.univ : Finset V), (eG S).Reachable a v := by
  constructor
  · intro h v _
    exact (h (fun v => (eG S).Reachable a v) (fun u v huv => by rw [show u = v from huv])
      (fun u v he => ⟨fun h1 => eG_step h1 he, fun h1 => eG_step h1 (by rwa [Sym2.eq_swap])⟩) a v).1
        (SimpleGraph.Reachable.refl a)
  · intro h g _ h2 u v
    have h3 : ∀ v, g a ↔ g v := fun v => by
      constructor
      · exact fun ha => eG_closed (p := g) (fun u v he hu => (h2 u v he).1 hu) (h v (Finset.mem_univ v)) ha
      · intro hv
        by_contra ha
        exact eG_closed (p := fun u => ¬ g u) (fun u v he hu hv' => hu ((h2 u v he).2 hv')) (h v (Finset.mem_univ v)) ha hv
    exact (h3 u).symm.trans (h3 v)

/-- For weights between `-1` and `0` the sum over the connected graphs on `k` points has the sign `(-1)^(k-1)`. -/
theorem gU_sign {w : Sym2 V → ℝ} (hw : ∀ e, -1 ≤ w e ∧ w e ≤ 0) (a : V) :
    0 ≤ (-1) ^ (Fintype.card V + 1) * gU w a Finset.univ := by
  classical
  have h1 : gU w a Finset.univ = gCon w id (prs Finset.univ) := by
    rw [gU, gCon]; simp only [conn_id a]
  have h2 : Nonempty V := ⟨a⟩
  have h3 := gCon_sign hw (prs Finset.univ) id
  rwa [Finset.image_id, Finset.card_univ, ← h1] at h3

end Graphs

/-! ## 5. The series of the logarithm for an activity that depends on the position -/

section Points

variable {𝒳 : Type*} {o : 𝒳 → 𝒳 → Prop} {V κ ι : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

open Classical in
/-- The weight of an edge: `-1` if the two bodies overlap, and `0` if not. -/
noncomputable def ew (o : 𝒳 → 𝒳 → Prop) (x : V → 𝒳) (e : Sym2 V) : ℝ :=
  if ∃ u v, e = s(u, v) ∧ o (x u) (x v) then -1 else 0

open Classical in
/-- **The sum `Φ` over the connected graphs.** The graph of the bodies `x` has an edge between any two bodies that overlap,
and `Φ` is the sum of `(-1)^(number of edges)` over its connected spanning subgraphs. -/
noncomputable def ursell (o : 𝒳 → 𝒳 → Prop) (x : V → 𝒳) : ℝ :=
  ∑ S ∈ (prs (Finset.univ : Finset V)).powerset.filter
    (fun S => (∀ e ∈ S, ∃ u v, e = s(u, v) ∧ o (x u) (x v)) ∧ (eG S).Connected), (-1) ^ S.card

lemma ew_mem (x : V → 𝒳) (e : Sym2 V) : -1 ≤ ew o x e ∧ ew o x e ≤ 0 := by
  classical
  rw [ew]; split_ifs <;> norm_num

open Classical in
lemma ew_mk (hs : ∀ x y, o x y → o y x) (x : V → 𝒳) (u v : V) : ew o x s(u, v) = if o (x u) (x v) then -1 else 0 := by
  rw [ew]
  congr 1
  refine propext ⟨?_, fun h => ⟨u, v, rfl, h⟩⟩
  rintro ⟨u', v', h1, h2⟩
  rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2
  · exact hs _ _ h2

lemma ew_map (hs : ∀ x y, o x y → o y x) (f : κ → V) (x : V → 𝒳) (e : Sym2 κ) :
    ew o x (e.map f) = ew o (fun i => x (f i)) e := by
  classical
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.map_mk, ew_mk hs, ew_mk hs]

/-- The product of the weights of the edges is `±1` for a subgraph of the graph of the bodies, and zero otherwise. -/
lemma ursell_eq (x : V → 𝒳) (a : V) : ursell o x = gU (ew o x) a Finset.univ := by
  classical
  rw [ursell, gU, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : (eG S).Connected ↔ ∀ v ∈ (Finset.univ : Finset V), (eG S).Reachable a v := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    constructor
    · rintro ⟨b, hb⟩ v _
      exact (hb a).symm.trans (hb v)
    · exact fun h => ⟨a, fun v => h v (Finset.mem_univ v)⟩
  by_cases h2 : ∀ v ∈ (Finset.univ : Finset V), (eG S).Reachable a v
  · rw [ite_eq_left h2]
    by_cases h3 : ∀ e ∈ S, ∃ u v, e = s(u, v) ∧ o (x u) (x v)
    · rw [ite_eq_left ⟨h3, h1.2 h2⟩, Finset.prod_congr rfl fun e he => show ew o x e = -1 by rw [ew, ite_eq_left (h3 e he)],
        Finset.prod_const]
    · rw [ite_eq_right fun h => h3 h.1]
      push Not at h3
      obtain ⟨e, he, h4⟩ := h3
      refine (Finset.prod_eq_zero he ?_).symm
      rw [ew, ite_eq_right]
      rintro ⟨u, v, h5, h6⟩
      exact h4 u v h5 h6
  · rw [ite_eq_right h2, ite_eq_right fun h => h2 (h1.1 h.2)]

/-- `Φ` does not depend on the names of the bodies. -/
lemma ursell_equiv (hs : ∀ x y, o x y → o y x) (e : κ ≃ V) (x : V → 𝒳) [Nonempty κ] :
    ursell o (fun i => x (e i)) = ursell o x := by
  obtain ⟨a⟩ := (inferInstance : Nonempty κ)
  rw [ursell_eq _ a, ursell_eq x (e a)]
  have h1 := gU_map e.toEmbedding (ew o x) a Finset.univ
  rw [Finset.map_univ_equiv] at h1
  refine Eq.trans ?_ h1.symm
  congr 1
  funext e'
  exact (ew_map hs e x e').symm

/-- **The sign**: `(-1)^(k-1) Φ_k ≥ 0`. -/
lemma ursell_sign (x : V → 𝒳) [Nonempty V] : 0 ≤ (-1) ^ (Fintype.card V + 1) * ursell o x := by
  obtain ⟨a⟩ := (inferInstance : Nonempty V)
  rw [ursell_eq x a]
  exact gU_sign (ew_mem x) a

open Classical in
/-- The sum over all graphs is the indicator function of the configurations without overlap. -/
lemma gW_ew (hs : ∀ x y, o x y → o y x) (x : V → 𝒳) :
    gW (ew o x) Finset.univ = if ∀ i j, i ≠ j → ¬ o (x i) (x j) then 1 else 0 := by
  rw [gW]
  split_ifs with h
  · refine Finset.prod_eq_one fun e he => ?_
    induction e using Sym2.ind with
    | _ u v => rw [ew_mk hs, ite_eq_right (h u v (mk_mem_prs.1 he).2), add_zero]
  · push Not at h
    obtain ⟨i, j, hij, h1⟩ := h
    refine Finset.prod_eq_zero (mk_mem_prs.2 ⟨⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩) ?_
    rw [ew_mk hs, ite_eq_left h1]; ring

/-- The bodies `x` with one more body `a`. -/
def rtd (a : 𝒳) (x : κ → 𝒳) : Option κ → 𝒳 := fun i => i.elim a x

open Classical in
lemma gW_rtd (hs : ∀ x y, o x y → o y x) (a : 𝒳) (x : κ → 𝒳) : gW (ew o (rtd a x)) Finset.univ =
    (∏ i, if o a (x i) then (0 : ℝ) else 1) * gW (ew o x) Finset.univ := by
  rw [gW_ew hs, gW_ew hs]
  by_cases h1 : ∀ i, ¬ o a (x i)
  · rw [Finset.prod_eq_one fun i _ => ite_eq_right (h1 i), one_mul]
    congr 1
    refine propext ⟨fun h i j hij => h (some i) (some j) fun h2 => hij (Option.some_injective _ h2), fun h i j hij => ?_⟩
    match i, j with
    | none, none => exact absurd rfl hij
    | none, some j => exact h1 j
    | some i, none => exact fun h2 => h1 i (hs _ _ h2)
    | some i, some j => exact h i j fun h2 => hij (by rw [h2])
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    rw [Finset.prod_eq_zero (f := fun i => if o a (x i) then (0 : ℝ) else 1) (Finset.mem_univ i) (ite_eq_left hi), zero_mul,
      ite_eq_right]
    exact fun h => h none (some i) (by simp) hi

/-- **The component of the body `a`**, for all sets `Y` of the other bodies. -/
theorem gW_rtd_split (hs : ∀ x y, o x y → o y x) (a : 𝒳) (x : ι → 𝒳) : gW (ew o (rtd a x)) Finset.univ =
    ∑ Y ∈ (Finset.univ : Finset ι).powerset, ursell o (rtd a fun i : {i // i ∈ Y} => x i) *
      gW (ew o fun i : {i // ¬ i ∈ Y} => x i) Finset.univ := by
  classical
  rw [gW_split (ew o (rtd a x)) (Finset.mem_univ (none : Option ι))]
  symm
  refine Finset.sum_nbij' (fun Y => Finset.insertNone Y) (fun Y => Finset.eraseNone Y) (fun Y _ => ?_) (fun Y _ => ?_)
    (fun Y _ => ?_) (fun Y hY => ?_) (fun Y _ => ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.none_mem_insertNone⟩
  · exact Finset.mem_powerset.2 (Finset.subset_univ _)
  · exact Finset.eraseNone_insertNone Y
  · have h1 := (Finset.mem_filter.1 hY).2
    ext i
    cases i with
    | none => simp [h1]
    | some i => simp
  · -- the graphs on `Y` with the point `a`
    set f : Option {i // i ∈ Y} ↪ Option ι := (Function.Embedding.subtype _).optionMap with hf
    set g : {i // ¬ i ∈ Y} ↪ Option ι := (Function.Embedding.subtype _).trans Function.Embedding.some with hg
    have h1 : (Finset.univ : Finset (Option {i // i ∈ Y})).map f = Finset.insertNone Y := by
      ext i
      rw [Finset.mem_map]
      cases i with
      | none => simp only [Finset.none_mem_insertNone, iff_true]; exact ⟨none, Finset.mem_univ _, rfl⟩
      | some i =>
        rw [Finset.some_mem_insertNone]
        constructor
        · rintro ⟨j, _, hj⟩
          match j with
          | none => exact absurd hj (by simp [hf])
          | some j => rw [← Option.some_injective _ (show some (j : ι) = some i from hj)]; exact j.2
        · exact fun hi => ⟨some ⟨i, hi⟩, Finset.mem_univ _, rfl⟩
    have h2 : (Finset.univ : Finset {i // ¬ i ∈ Y}).map g = Finset.univ \ Finset.insertNone Y := by
      ext i
      rw [Finset.mem_map, Finset.mem_sdiff]
      cases i with
      | none =>
        simp only [Finset.none_mem_insertNone, not_true, and_false, iff_false]
        rintro ⟨j, _, hj⟩
        exact absurd hj (by simp [hg])
      | some i =>
        rw [Finset.some_mem_insertNone]
        constructor
        · rintro ⟨j, _, hj⟩
          rw [← Option.some_injective _ (show some (j : ι) = some i from hj)]; exact ⟨Finset.mem_univ _, j.2⟩
        · exact fun hi => ⟨⟨i, hi.2⟩, Finset.mem_univ _, rfl⟩
    have h3 : ursell o (rtd a fun i : {i // i ∈ Y} => x i) = gU (ew o (rtd a x)) none (Finset.insertNone Y) := by
      rw [ursell_eq _ none, ← h1]
      refine Eq.trans ?_ (gU_map f (ew o (rtd a x)) none Finset.univ).symm
      congr 1
      funext e
      rw [ew_map hs]
      congr 1
      funext i
      cases i <;> rfl
    have h4 : gW (ew o fun i : {i // ¬ i ∈ Y} => x i) Finset.univ =
        gW (ew o (rtd a x)) (Finset.univ \ Finset.insertNone Y) := by
      rw [← h2, gW_map]
      congr 1
      funext e
      rw [ew_map hs]; rfl
    rw [h3, h4]

end Points

/-! ### Integration over the positions -/

section Integrals

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ] {o : 𝒳 → 𝒳 → Prop}
  {V κ ι : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {χ : 𝒳 → ℝ}

lemma measurable_ew (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) {Θ : Type*}
    [MeasurableSpace Θ] {X : Θ → V → 𝒳} (hX : ∀ v, Measurable fun θ => X θ v) (e : Sym2 V) :
    Measurable fun θ => ew o (X θ) e := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    simp only [ew_mk hs]
    exact Measurable.ite (((hX u).prodMk (hX v)) ho) measurable_const measurable_const

lemma measurable_gW (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) {Θ : Type*}
    [MeasurableSpace Θ] {X : Θ → V → 𝒳} (hX : ∀ v, Measurable fun θ => X θ v) :
    Measurable fun θ => gW (ew o (X θ)) Finset.univ :=
  Finset.measurable_fun_prod _ fun e _ => measurable_const.add (measurable_ew ho hs hX e)

lemma measurable_ursell (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) [Nonempty V]
    {Θ : Type*} [MeasurableSpace Θ] {X : Θ → V → 𝒳} (hX : ∀ v, Measurable fun θ => X θ v) :
    Measurable fun θ => ursell o (X θ) := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty V)
  simp only [ursell_eq _ a, gU]
  refine Finset.measurable_fun_sum _ fun S _ => ?_
  split_ifs
  · exact Finset.measurable_fun_prod _ fun e _ => measurable_ew ho hs hX e
  · exact measurable_const

lemma gW_bound (hs : ∀ x y, o x y → o y x) (x : V → 𝒳) : ‖gW (ew o x) Finset.univ‖ ≤ 1 := by
  classical
  rw [gW_ew hs]; split_ifs <;> simp

/-- A bound for the sum over the connected graphs on `V`. -/
lemma ursell_bound (o : 𝒳 → 𝒳 → Prop) (x : V → 𝒳) :
    ‖ursell o x‖ ≤ (prs (Finset.univ : Finset V)).powerset.card := by
  classical
  rw [ursell]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_pow, norm_neg, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_filter_le _ _

lemma measurable_rtd {Θ : Type*} [MeasurableSpace Θ] {a : Θ → 𝒳} (ha : Measurable a) {x : Θ → κ → 𝒳}
    (hx : ∀ i, Measurable fun θ => x θ i) (v : Option κ) : Measurable fun θ => rtd (a θ) (x θ) v := by
  cases v with
  | none => exact ha
  | some i => exact hx i

/-- Integrals over the positions of the bodies with the names `ι`. -/
noncomputable def posI (μ : Measure 𝒳) (χ : 𝒳 → ℝ) (ι : Type*) [Fintype ι] (F : (ι → 𝒳) → ℝ) : ℝ :=
  ∫ x, F x * ∏ i, χ (x i) ∂(Measure.pi fun _ : ι => μ)

lemma integrable_pos (hχ : Integrable χ μ) (hχm : Measurable χ) {F : (ι → 𝒳) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) : Integrable (fun x => F x * ∏ i, χ (x i)) (Measure.pi fun _ : ι => μ) := by
  have h1 : Integrable (fun x : ι → 𝒳 => ∏ i, χ (x i)) (Measure.pi fun _ : ι => μ) :=
    Integrable.fintype_prod (f := fun _ : ι => χ) fun _ => hχ
  refine Integrable.mono' (h1.norm.const_mul C) (hF.mul (Finset.measurable_fun_prod _ fun i _ =>
    hχm.comp (measurable_pi_apply i))).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- The integrals do not depend on the names. -/
lemma posI_equiv (e : ι ≃ κ) (F : (κ → 𝒳) → ℝ) : posI μ χ κ F = posI μ χ ι fun x => F fun k => x (e.symm k) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : κ => μ) e
  rw [posI, ← hmp.integral_comp' (f := MeasurableEquiv.piCongrLeft (fun _ : κ => 𝒳) e), posI]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : MeasurableEquiv.piCongrLeft (fun _ : κ => 𝒳) e x = fun k => x (e.symm k) := by
    funext k
    obtain ⟨i, rfl⟩ := e.surjective k
    rw [MeasurableEquiv.piCongrLeft_apply_apply, e.symm_apply_apply]
  beta_reduce
  rw [h1]
  congr 1
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

/-- The bodies with a property `p` and the others are integrated separately. -/
lemma posI_split' (p : ι → Prop) [DecidablePred p] (F : ({i // p i} → 𝒳) → ℝ) (F' : ({i // ¬ p i} → 𝒳) → ℝ) :
    posI μ χ ι (fun x => F (fun i => x i) * F' fun i => x i) = posI μ χ {i // p i} F * posI μ χ {i // ¬ p i} F' := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p
  rw [posI, posI, posI, ← integral_prod_mul]
  refine Eq.trans ?_ (hmp.integral_comp' (f := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => 𝒳) p)
    fun z => (F z.1 * ∏ i, χ (z.1 i)) * (F' z.2 * ∏ i, χ (z.2 i)))
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show F (fun i => x i) * F' (fun i => x i) * ∏ i, χ (x i) = F (fun i => x i) * (∏ i : {i // p i}, χ (x i)) *
    (F' (fun i => x i) * ∏ i : {i // ¬ p i}, χ (x i))
  rw [← Fintype.prod_subtype_mul_prod_subtype p fun i => χ (x i)]
  ring

/-- The bodies in `Y` and the others are integrated separately. -/
lemma posI_split (Y : Finset ι) (F : ({i // i ∈ Y} → 𝒳) → ℝ) (F' : ({i // ¬ i ∈ Y} → 𝒳) → ℝ) :
    posI μ χ ι (fun x => F (fun i => x i) * F' fun i => x i) = posI μ χ {i // i ∈ Y} F * posI μ χ {i // ¬ i ∈ Y} F' := by
  convert posI_split' (μ := μ) (χ := χ) (fun i => i ∈ Y) F F'

/-- The integral of the configurations of `n` bodies without overlap. -/
noncomputable def Aint (μ : Measure 𝒳) (o : 𝒳 → 𝒳 → Prop) (χ : 𝒳 → ℝ) (n : ℕ) : ℝ :=
  posI μ χ (Fin n) fun x => gW (ew o x) Finset.univ

/-- The integral of `Φ` over the positions of all bodies but one. -/
noncomputable def Bint (μ : Measure 𝒳) (o : 𝒳 → 𝒳 → Prop) (χ : 𝒳 → ℝ) (a : 𝒳) (m : ℕ) : ℝ :=
  posI μ χ (Fin m) fun x => ursell o (rtd a x)

/-- **The integrated form.** In the integral over the configurations of `n` bodies in the presence of a body at `a` the
component of this body is singled out. -/
theorem Aint_hard (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) (hχ : Integrable χ μ)
    (hχm : Measurable χ) (a : 𝒳) (n : ℕ) : posI μ χ (Fin n) (fun x => gW (ew o (rtd a x)) Finset.univ) =
      ∑ m ∈ Finset.range (n + 1), n.choose m • (Bint μ o χ a m * Aint μ o χ (n - m)) := by
  classical
  have hF : ∀ Y : Finset (Fin n), Measurable fun x : Fin n → 𝒳 => ursell o (rtd a fun i : {i // i ∈ Y} => x i) *
      gW (ew o fun i : {i // ¬ i ∈ Y} => x i) Finset.univ := fun Y =>
    (measurable_ursell ho hs fun v => measurable_rtd measurable_const
      (fun i : {i // i ∈ Y} => measurable_pi_apply (i : Fin n)) v).mul
      (measurable_gW ho hs fun v : {i // ¬ i ∈ Y} => measurable_pi_apply (v : Fin n))
  have hB : ∀ (Y : Finset (Fin n)) (x : Fin n → 𝒳), ‖ursell o (rtd a fun i : {i // i ∈ Y} => x i) *
      gW (ew o fun i : {i // ¬ i ∈ Y} => x i) Finset.univ‖ ≤
        ((prs (Finset.univ : Finset (Option {i // i ∈ Y}))).powerset.card : ℝ) * 1 := fun Y x => by
    rw [norm_mul]
    exact mul_le_mul (ursell_bound o _) (gW_bound hs _) (norm_nonneg _) (Nat.cast_nonneg _)
  -- every set of names contributes according to its number of elements
  have h1 : ∀ Y : Finset (Fin n), posI μ χ (Fin n) (fun x => ursell o (rtd a fun i : {i // i ∈ Y} => x i) *
      gW (ew o fun i : {i // ¬ i ∈ Y} => x i) Finset.univ) = Bint μ o χ a Y.card * Aint μ o χ (n - Y.card) := by
    intro Y
    have h2 := posI_split (μ := μ) (χ := χ) Y (fun x => ursell o (rtd a x)) fun x => gW (ew o x) Finset.univ
    refine h2.trans ?_
    have e1 : {i // i ∈ Y} ≃ Fin Y.card := Y.equivFin
    have e2 : {i // ¬ i ∈ Y} ≃ Fin (n - Y.card) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])
    congr 1
    · rw [Bint, posI_equiv e1]
      congr 1
      funext x
      have h3 := ursell_equiv hs e1.optionCongr (rtd a fun k => x (e1.symm k))
      refine Eq.trans ?_ h3
      congr 1
      funext i
      cases i with
      | none => rfl
      | some i => show x i = x (e1.symm (e1 i)); rw [e1.symm_apply_apply]
    · rw [Aint, posI_equiv e2]
      congr 1
      funext x
      have h3 := gW_map e2.toEmbedding (ew o fun k => x (e2.symm k)) Finset.univ
      rw [Finset.map_univ_equiv] at h3
      refine Eq.trans ?_ h3.symm
      congr 1
      funext e
      have h4 := ew_map hs e2 (fun k => x (e2.symm k)) e
      refine Eq.trans ?_ h4.symm
      simp only [e2.symm_apply_apply]
  have h2 : posI μ χ (Fin n) (fun x => gW (ew o (rtd a x)) Finset.univ) = ∑ Y ∈ (Finset.univ : Finset (Fin n)).powerset,
      posI μ χ (Fin n) (fun x => ursell o (rtd a fun i : {i // i ∈ Y} => x i) *
        gW (ew o fun i : {i // ¬ i ∈ Y} => x i) Finset.univ) := by
    simp only [posI]
    rw [← integral_finsetSum _ fun Y _ => integrable_pos hχ hχm (hF Y) (hB Y)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [gW_rtd_split hs, Finset.sum_mul]
  rw [h2]
  simp only [h1]
  rw [Finset.sum_powerset_apply_card (fun m => Bint μ o χ a m * Aint μ o χ (n - m)), Finset.card_univ, Fintype.card_fin]

/-! ### The density -/

/-- **The coefficients of the density**: the integrals of `|Φ|` over the positions of all bodies but one, divided by the
factorial. -/
noncomputable def dens (μ : Measure 𝒳) (o : 𝒳 → 𝒳 → Prop) (χ : 𝒳 → ℝ) (a : 𝒳) (m : ℕ) : ℝ :=
  posI μ χ (Fin m) (fun x => |ursell o (rtd a x)|) / m.factorial

/-- **The coefficients of the logarithm**: `(1/k!) ∫ |Φ_k| ∏ χ`. -/
noncomputable def clus (μ : Measure 𝒳) (o : 𝒳 → 𝒳 → Prop) (χ : 𝒳 → ℝ) (k : ℕ) : ℝ :=
  posI μ χ (Fin k) (fun x => |ursell o x|) / k.factorial

lemma abs_ursell_rtd (a : 𝒳) {m : ℕ} (x : Fin m → 𝒳) : |ursell o (rtd a x)| = (-1) ^ m * ursell o (rtd a x) := by
  have h1 := ursell_sign (o := o) (rtd a x)
  have h2 : (-1 : ℝ) ^ (Fintype.card (Option (Fin m)) + 1) = (-1) ^ m := by
    rw [Fintype.card_option, Fintype.card_fin, pow_succ, pow_succ]; ring
  rw [h2] at h1
  rw [← abs_of_nonneg h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

lemma Bint_eq (a : 𝒳) (m : ℕ) : Bint μ o χ a m = (-1) ^ m * (m.factorial * dens μ o χ a m) := by
  have h1 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [dens, mul_div_cancel₀ _ h1, Bint, posI, posI, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  have h2 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [abs_ursell_rtd]
  linear_combination (-(ursell o (rtd a x) * ∏ i, χ (x i))) * h2

/-- The integrated form with the coefficients of the density: a product of two power series. -/
lemma hard_eq_sum (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) (hχ : Integrable χ μ)
    (hχm : Measurable χ) (a : 𝒳) (n : ℕ) :
    posI μ χ (Fin n) (fun x => gW (ew o (rtd a x)) Finset.univ) / n.factorial =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((-1) ^ p.1 * dens μ o χ a p.1) *
        (Aint μ o χ p.2 / p.2.factorial) := by
  rw [Aint_hard ho hs hχ hχm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m l => ((-1) ^ m * dens μ o χ a m) * (Aint μ o χ l / l.factorial)), Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [Bint_eq, nsmul_eq_mul, Nat.cast_choose ℝ hmn]
  have h1 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h3 : ((n - m).factorial : ℝ) ≠ 0 := by exact_mod_cast (n - m).factorial_ne_zero
  field_simp

end Integrals

/-! ### The series of the logarithm -/

section Series

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ] {o : 𝒳 → 𝒳 → Prop} {χ : 𝒳 → ℝ}

lemma posI_nonneg (h0 : ∀ x, 0 ≤ χ x) {ι : Type*} [Fintype ι] {F : (ι → 𝒳) → ℝ} (hF : ∀ x, 0 ≤ F x) :
    0 ≤ posI μ χ ι F :=
  integral_nonneg fun x => mul_nonneg (hF x) (Finset.prod_nonneg fun _ _ => h0 _)

lemma dens_nonneg (h0 : ∀ x, 0 ≤ χ x) (a : 𝒳) (m : ℕ) : 0 ≤ dens μ o χ a m :=
  div_nonneg (posI_nonneg h0 fun _ => abs_nonneg _) (Nat.cast_nonneg _)

lemma clus_nonneg (h0 : ∀ x, 0 ≤ χ x) (k : ℕ) : 0 ≤ clus μ o χ k :=
  div_nonneg (posI_nonneg h0 fun _ => abs_nonneg _) (Nat.cast_nonneg _)

/-- The integrals over the configurations at the activity `ζ χ`. -/
lemma cfg_mul_eq (hs : ∀ x y, o x y → o y x) (ζ : ℂ) (n : ℕ) :
    cfg μ o (fun x => ζ * (χ x : ℂ)) n = ζ ^ n * ((Aint μ o χ n : ℝ) : ℂ) := by
  classical
  rw [cfg, Aint, posI, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [wt, gW_ew hs]
  by_cases h : Compat o x
  · rw [ite_eq_left h, ite_eq_left (show ∀ i j, i ≠ j → ¬ o (x i) (x j) from h), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    push_cast; ring
  · rw [ite_eq_right h, ite_eq_right (show ¬ ∀ i j, i ≠ j → ¬ o (x i) (x j) from h)]; simp

lemma cfg_hard_eq (hs : ∀ x y, o x y → o y x) (ζ : ℂ) (a : 𝒳) (n : ℕ) :
    cfg μ o (hard o a fun x => ζ * (χ x : ℂ)) n =
      ζ ^ n * ((posI μ χ (Fin n) (fun x => gW (ew o (rtd a x)) Finset.univ) : ℝ) : ℂ) := by
  classical
  rw [cfg, posI, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [wt_hard, gW_rtd hs, gW_ew hs]
  by_cases h1 : ∀ i, ¬ o a (x i)
  · rw [Finset.prod_eq_one fun i _ => ite_eq_right (h1 i), one_mul]
    by_cases h : Compat o x
    · rw [ite_eq_left ⟨h1, h⟩, ite_eq_left (show ∀ i j, i ≠ j → ¬ o (x i) (x j) from h), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; ring
    · rw [ite_eq_right fun h2 => h h2.2, ite_eq_right (show ¬ ∀ i j, i ≠ j → ¬ o (x i) (x j) from h)]; simp
  · rw [ite_eq_right fun h2 => h1 h2.1]
    push Not at h1
    obtain ⟨i, hi⟩ := h1
    rw [Finset.prod_eq_zero (f := fun i => if o a (x i) then (0 : ℝ) else 1) (Finset.mem_univ i) (ite_eq_left hi)]; simp

/-- **The density.** If the series converges, a body at `a` changes the partition function by the factor
`∑ (1/m!) ∫ |Φ_(m+1)(a, x)| ∏ (-ζ χ(x_i))`. -/
theorem Z_hard_eq (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) (hχ : Integrable χ μ)
    (hχm : Measurable χ) (h0 : ∀ x, 0 ≤ χ x) (a : 𝒳) {r : ℝ} (hr : Summable fun m => dens μ o χ a m * r ^ m) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ r) : Z μ o (hard o a fun x => ζ * (χ x : ℂ)) =
      (∑' m : ℕ, ((dens μ o χ a m : ℝ) : ℂ) * (-ζ) ^ m) * Z μ o fun x => ζ * (χ x : ℂ) := by
  have h2 : Summable fun k : ℕ => ‖((k.factorial : ℂ))⁻¹ * cfg μ o (fun x => ζ * (χ x : ℂ)) k‖ :=
    summable_Z o (h := fun x => ‖ζ‖ * ‖χ x‖) (hχ.norm.const_mul _) fun x => by rw [norm_mul, Complex.norm_real]
  have h3 : Summable fun m : ℕ => ‖((dens μ o χ a m : ℝ) : ℂ) * (-ζ) ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hr
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dens_nonneg h0 a m)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ m) (dens_nonneg h0 a m)
  rw [Z, Z, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h3 h2]
  refine tsum_congr fun n => ?_
  have h4 := hard_eq_sum (μ := μ) ho hs hχ hχm a n
  have h5 : ((n.factorial : ℂ))⁻¹ * cfg μ o (hard o a fun x => ζ * (χ x : ℂ)) n =
      ζ ^ n * ((posI μ χ (Fin n) (fun x => gW (ew o (rtd a x)) Finset.univ) / n.factorial : ℝ) : ℂ) := by
    rw [cfg_hard_eq hs]; push_cast; ring
  rw [h5, h4]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [cfg_mul_eq hs, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add, neg_pow ζ p.1]
  ring

lemma measurable_dens (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) (hχm : Measurable χ)
    (m : ℕ) : Measurable fun a => dens μ o χ a m := by
  have h1 : Measurable fun q : 𝒳 × (Fin m → 𝒳) => |ursell o (rtd q.1 q.2)| * ∏ i, χ (q.2 i) :=
    (measurable_ursell ho hs fun v => measurable_rtd measurable_fst (fun i => (measurable_pi_apply i).comp
      measurable_snd) v).abs.mul (Finset.measurable_fun_prod _ fun i _ => hχm.comp
        ((measurable_pi_apply i).comp measurable_snd))
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : Fin m => μ)).measurable.div_const _

/-- The coefficients increase with the activity. -/
lemma dens_mono (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) {χ' : 𝒳 → ℝ}
    (hχ : Integrable χ μ) (hχm : Measurable χ) (hχ' : Integrable χ' μ) (hχm' : Measurable χ') (h0 : ∀ x, 0 ≤ χ x)
    (hle : ∀ x, χ x ≤ χ' x) (a : 𝒳) (m : ℕ) : dens μ o χ a m ≤ dens μ o χ' a m := by
  have hF : Measurable fun x : Fin m → 𝒳 => |ursell o (rtd a x)| :=
    (measurable_ursell ho hs fun v => measurable_rtd measurable_const (fun i => measurable_pi_apply i) v).abs
  have hB : ∀ x : Fin m → 𝒳, ‖|ursell o (rtd a x)|‖ ≤ (prs (Finset.univ : Finset (Option (Fin m)))).powerset.card :=
    fun x => by rw [Real.norm_eq_abs, abs_abs]; exact ursell_bound o _
  refine div_le_div_of_nonneg_right (integral_mono (integrable_pos hχ hχm hF hB) (integrable_pos hχ' hχm' hF hB)
    fun x => ?_) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => h0 _) fun i _ => hle _) (abs_nonneg _)

lemma clus_mono (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) {χ' : 𝒳 → ℝ}
    (hχ : Integrable χ μ) (hχm : Measurable χ) (hχ' : Integrable χ' μ) (hχm' : Measurable χ') (h0 : ∀ x, 0 ≤ χ x)
    (hle : ∀ x, χ x ≤ χ' x) (m : ℕ) : clus μ o χ (m + 1) ≤ clus μ o χ' (m + 1) := by
  have hF : Measurable fun x : Fin (m + 1) → 𝒳 => |ursell o x| := (measurable_ursell ho hs fun v => measurable_pi_apply v).abs
  have hB : ∀ x : Fin (m + 1) → 𝒳, ‖|ursell o x|‖ ≤ (prs (Finset.univ : Finset (Fin (m + 1)))).powerset.card :=
    fun x => by rw [Real.norm_eq_abs, abs_abs]; exact ursell_bound o _
  refine div_le_div_of_nonneg_right (integral_mono (integrable_pos hχ hχm hF hB) (integrable_pos hχ' hχm' hF hB)
    fun x => ?_) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => h0 _) fun i _ => hle _) (abs_nonneg _)

open Classical in
/-- `hard` for real activities. -/
noncomputable def hardR (o : 𝒳 → 𝒳 → Prop) (y : 𝒳) (r : 𝒳 → ℝ) : 𝒳 → ℝ := fun x => if o y x then 0 else r x

/-- **The part of the series in which at least one body lies in the neighbourhood of `y`** increases with the
activity. -/
lemma clus_hard_mono (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) {χ' : 𝒳 → ℝ}
    (hχ : Integrable χ μ) (hχm : Measurable χ) (hχ' : Integrable χ' μ) (hχm' : Measurable χ') (h0 : ∀ x, 0 ≤ χ x)
    (hle : ∀ x, χ x ≤ χ' x) (y : 𝒳) (m : ℕ) : clus μ o χ (m + 1) - clus μ o (hardR o y χ) (m + 1) ≤
      clus μ o χ' (m + 1) - clus μ o (hardR o y χ') (m + 1) := by
  classical
  have hF : Measurable fun x : Fin (m + 1) → 𝒳 => |ursell o x| := (measurable_ursell ho hs fun v => measurable_pi_apply v).abs
  have hB : ∀ x : Fin (m + 1) → 𝒳, ‖|ursell o x|‖ ≤ (prs (Finset.univ : Finset (Fin (m + 1)))).powerset.card :=
    fun x => by rw [Real.norm_eq_abs, abs_abs]; exact ursell_bound o _
  have hhm : ∀ {r : 𝒳 → ℝ}, Measurable r → Measurable (hardR o y r) := fun hr =>
    Measurable.ite ((measurable_const.prodMk measurable_id) ho) measurable_const hr
  have hhi : ∀ {r : 𝒳 → ℝ}, Measurable r → Integrable r μ → Integrable (hardR o y r) μ := fun {r} hrm hr => by
    refine hr.mono (hhm hrm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [hardR]; split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  -- the factor of a configuration
  have h1 : ∀ (r : 𝒳 → ℝ) (x : Fin (m + 1) → 𝒳), ∏ i, hardR o y r (x i) = (∏ i, if o y (x i) then 0 else 1) * ∏ i, r (x i) :=
    fun r x => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hardR]; split_ifs <;> simp
  have h2 : ∀ x : Fin (m + 1) → 𝒳, (∏ i, if o y (x i) then (0 : ℝ) else 1) ≤ 1 := fun x =>
    Finset.prod_le_one₀ (fun i _ => by split_ifs <;> norm_num) fun i _ => by split_ifs <;> norm_num
  have h3 : ∀ {r : 𝒳 → ℝ}, Measurable r → Integrable r μ → clus μ o r (m + 1) - clus μ o (hardR o y r) (m + 1) =
      (∫ x : Fin (m + 1) → 𝒳, |ursell o x| * ((1 - ∏ i, if o y (x i) then (0 : ℝ) else 1) * ∏ i, r (x i))
        ∂(Measure.pi fun _ => μ)) / (m + 1).factorial := fun {r} hrm hr => by
    rw [clus, clus, ← sub_div, posI, posI, ← integral_sub (integrable_pos hr hrm hF hB)
      (integrable_pos (hhi hrm hr) (hhm hrm) hF hB)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [h1]; ring
  have h4 : ∀ {r : 𝒳 → ℝ}, Measurable r → Integrable r μ → Integrable (fun x : Fin (m + 1) → 𝒳 =>
      |ursell o x| * ((1 - ∏ i, if o y (x i) then (0 : ℝ) else 1) * ∏ i, r (x i))) (Measure.pi fun _ => μ) :=
    fun {r} hrm hr => by
      refine ((integrable_pos hr hrm hF hB).sub (integrable_pos (hhi hrm hr) (hhm hrm) hF hB)).congr
        (Eventually.of_forall fun x => ?_)
      show |ursell o x| * ∏ i, r (x i) - |ursell o x| * ∏ i, hardR o y r (x i) = _
      rw [h1]; ring
  rw [h3 hχm hχ, h3 hχm' hχ']
  refine div_le_div_of_nonneg_right (integral_mono (h4 hχm hχ) (h4 hχm' hχ') fun x => ?_) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => h0 _) fun i _ => hle _)
    (by linarith [h2 x])) (abs_nonneg _)

/-- The position of one body is integrated last. -/
lemma clus_succ (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) (hχ : Integrable χ μ)
    (hχm : Measurable χ) (m : ℕ) : ((m : ℝ) + 1) * clus μ o χ (m + 1) = ∫ a, χ a * dens μ o χ a m ∂μ := by
  have hF : Measurable fun x : Fin (m + 1) → 𝒳 => |ursell o x| := (measurable_ursell ho hs fun v => measurable_pi_apply v).abs
  have h1 := integrable_pos (μ := μ) hχ hχm hF (C := (prs (Finset.univ : Finset (Fin (m + 1)))).powerset.card) fun x => by
    rw [Real.norm_eq_abs, abs_abs]; exact ursell_bound o x
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm
  have h2 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h1
  have h3 : posI μ χ (Fin (m + 1)) (fun x => |ursell o x|) =
      ∫ a, χ a * posI μ χ (Fin m) (fun x => |ursell o (rtd a x)|) ∂μ := by
    rw [posI]
    refine (hmp.integral_comp' _).symm.trans ((integral_prod _ h2).trans ?_)
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    beta_reduce
    rw [posI, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show |ursell o (Fin.insertNth (α := fun _ => 𝒳) 0 a x)| * ∏ i, χ (Fin.insertNth (α := fun _ => 𝒳) 0 a x i) = _
    have h4 := ursell_equiv hs (finSuccEquiv m) (rtd a x)
    have h5 : (fun i => rtd a x (finSuccEquiv m i)) = Fin.insertNth (α := fun _ => 𝒳) 0 a x := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [finSuccEquiv_zero, Fin.insertNth_zero', Fin.cons_zero]; rfl
      · rw [finSuccEquiv_succ, Fin.insertNth_zero', Fin.cons_succ]; rfl
    rw [h5] at h4
    rw [h4, Fin.prod_univ_succ]
    simp only [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
    ring
  have h4 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h5 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [clus, h3, Nat.factorial_succ]
  simp only [dens, ← mul_div_assoc]
  rw [integral_div]
  push_cast
  field_simp

/-- **The series of the logarithm.** For the activity `ζ χ(x)`, which depends on the position,
`ln Ξ = ∑ (1/k!) ∫ Φ_k ∏ ζ χ(x_i)`, where the terms have the signs `-(-ζ)^k`, as long as the series of the density is
dominated by a convergent series. -/
theorem cluster_series (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) (hχ : Integrable χ μ)
    (hχm : Measurable χ) (h0 : ∀ x, 0 ≤ χ x) {β : ℕ → ℝ} (hβ : ∀ a m, dens μ o χ a m ≤ β m) {r : ℝ}
    (hr : Summable fun m => β m * r ^ m) {ζ : ℂ} (hζ : ‖ζ‖ < r) :
    Z μ o (fun x => ζ * (χ x : ℂ)) = Complex.exp (-∑' m : ℕ, ((clus μ o χ (m + 1) : ℝ) : ℂ) * (-ζ) ^ (m + 1)) := by
  have hr0 : 0 < r := (norm_nonneg ζ).trans_lt hζ
  have hAct : Act μ fun x => ((χ x : ℝ) : ℂ) := ⟨Complex.measurable_ofReal.comp hχm, hχ.ofReal⟩
  have hdi : ∀ m, Integrable (fun a => χ a * dens μ o χ a m) μ := fun m => by
    refine Integrable.mono' (hχ.mul_const (β m)) (hχm.mul (measurable_dens ho hs hχm m)).aestronglyMeasurable
      (Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 a) (dens_nonneg h0 a m))]
    exact mul_le_mul_of_nonneg_left (hβ a m) (h0 a)
  set I := ∫ a, χ a ∂μ with hI
  set e : ℕ → ℝ := fun m => ∫ a, χ a * dens μ o χ a m ∂μ with he
  have he0 : ∀ m, 0 ≤ e m := fun m => integral_nonneg fun a => mul_nonneg (h0 a) (dens_nonneg h0 a m)
  have heI : ∀ m, e m ≤ I * β m := fun m => by
    rw [hI, ← integral_mul_const]
    exact integral_mono (hdi m) (hχ.mul_const _) fun a => mul_le_mul_of_nonneg_left (hβ a m) (h0 a)
  set c : ℕ → ℂ := fun m => (((-1) ^ m * e m : ℝ) : ℂ) with hc
  have hcn : ∀ m, ‖c m‖ = e m := fun m => by
    rw [hc, Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (he0 m)]
  have hcs : Summable fun m => ‖c m‖ * r ^ m := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (hr.mul_left I)
    rw [hcn, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (heI m) (by positivity)
  set L : ℂ → ℂ := fun y => ∑' m : ℕ, c m / (m + 1) * y ^ (m + 1) with hL
  have hL' : ∀ y : ℂ, ‖y‖ < r → HasDerivAt L (∑' m : ℕ, c m * y ^ m) y := fun y hy =>
    HardSpheres.hasDerivAt_series hcs hy
  -- the derivative of the partition function
  have hF' : ∀ y : ℂ, ‖y‖ < r → HasDerivAt (fun y : ℂ => Z μ o fun x => y * (χ x : ℂ))
      ((∑' m : ℕ, c m * y ^ m) * Z μ o fun x => y * (χ x : ℂ)) y := by
    intro y hy
    refine (hasDerivAt_Z_mul ho hs hAct y).congr_deriv ?_
    have hsum : ∀ a, Summable fun m => dens μ o χ a m * ‖y‖ ^ m := fun a =>
      Summable.of_nonneg_of_le (fun m => mul_nonneg (dens_nonneg h0 a m) (by positivity)) (fun m =>
        mul_le_mul (hβ a m) (pow_le_pow_left₀ (norm_nonneg _) hy.le m) (by positivity)
          ((dens_nonneg h0 a m).trans (hβ a m))) hr
    have h1 : ∀ a, (χ a : ℂ) * Z μ o (hard o a fun x => y * (χ x : ℂ)) =
        (∑' m : ℕ, (((χ a * dens μ o χ a m : ℝ) : ℂ) * (-y) ^ m)) * Z μ o fun x => y * (χ x : ℂ) := fun a => by
      rw [Z_hard_eq ho hs hχ hχm h0 a (hsum a) le_rfl, ← mul_assoc, ← tsum_mul_left]
      congr 1
      exact tsum_congr fun m => by push_cast; ring
    simp only [h1]
    rw [integral_mul_const]
    congr 1
    have h2 : ∀ m, Integrable (fun a => ((χ a * dens μ o χ a m : ℝ) : ℂ) * (-y) ^ m) μ := fun m =>
      ((hdi m).ofReal).mul_const _
    have h3 : ∀ m, ∫ a, ‖((χ a * dens μ o χ a m : ℝ) : ℂ) * (-y) ^ m‖ ∂μ = e m * ‖y‖ ^ m := fun m => by
      rw [he, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      beta_reduce
      rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (h0 a) (dens_nonneg h0 a m))]
    rw [← integral_tsum_of_summable_integral_norm h2 (by
      simp only [h3]
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (he0 m) (by positivity)) (fun m => ?_) hcs
      rw [hcn]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy.le m) (he0 m))]
    refine tsum_congr fun m => ?_
    rw [integral_mul_const, integral_complex_ofReal, hc, neg_pow]
    push_cast; ring
  -- `Ξ exp (-L)` is constant
  have hconst : ∀ y ∈ ball (0 : ℂ) r, HasDerivAt
      (fun y => (Z μ o fun x => y * (χ x : ℂ)) * Complex.exp (-L y)) 0 y := by
    intro y hy
    have hy' := mem_ball_zero_iff.1 hy
    have h1 := (hF' y hy').fun_mul (hL' y hy').fun_neg.cexp
    refine h1.congr_deriv ?_
    ring
  have h1 : (Z μ o fun x => ζ * (χ x : ℂ)) * Complex.exp (-L ζ) = (Z μ o fun x => (0 : ℂ) * (χ x : ℂ)) * Complex.exp (-L 0) :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun y hy => (hconst y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hconst y hy).deriv) (mem_ball_zero_iff.2 hζ) (mem_ball_self hr0)
  have h2 : L 0 = 0 := by simp [hL]
  have h3 : (fun x : 𝒳 => (0 : ℂ) * (χ x : ℂ)) = fun _ => 0 := by funext x; ring
  rw [h2, h3, Z_zero, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at h1
  have h4 := Complex.exp_ne_zero (L ζ)
  have h5 : Z μ o (fun x => ζ * (χ x : ℂ)) = Complex.exp (L ζ) := by
    field_simp at h1
    exact h1
  rw [h5]
  congr 1
  rw [hL, ← tsum_neg]
  refine tsum_congr fun m => ?_
  have h6 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have h7 : ((e m : ℝ) : ℂ) = ((m : ℂ) + 1) * ((clus μ o χ (m + 1) : ℝ) : ℂ) := by
    rw [he]; beta_reduce
    rw [← clus_succ ho hs hχ hχm m]; push_cast; ring
  rw [hc]; beta_reduce
  push_cast
  have h8 : (-ζ) ^ (m + 1) = -((-1) ^ m * ζ ^ (m + 1)) := by rw [neg_pow, pow_succ (-1 : ℂ)]; ring
  rw [h7, h8]
  field_simp

end Series

/-! ## 6. The gas of bodies of one size at negative activity -/

section Real

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ] {o : 𝒳 → 𝒳 → Prop}

lemma Z_conj (H : 𝒳 → ℂ) : Z μ o (fun x => conj (H x)) = conj (Z μ o H) := by
  classical
  have h1 : ∀ (k : ℕ) (x : Fin k → 𝒳), wt o (fun x => conj (H x)) x = conj (wt o H x) := fun k x => by
    rw [wt, wt]; split_ifs
    · rw [map_prod]
    · rw [map_zero]
  rw [Z, Z, Complex.conj_tsum]
  refine tsum_congr fun k => ?_
  rw [map_mul, map_inv₀, Complex.conj_natCast]
  congr 1
  simp only [cfg, h1]
  exact integral_conj

/-- The partition function at a real activity. -/
noncomputable def Zre (μ : Measure 𝒳) (o : 𝒳 → 𝒳 → Prop) (r : 𝒳 → ℝ) : ℝ := (Z μ o fun x => (r x : ℂ)).re

lemma Z_ofReal (r : 𝒳 → ℝ) : Z μ o (fun x => (r x : ℂ)) = (Zre μ o r : ℂ) := by
  have h1 := Z_conj (μ := μ) (o := o) fun x => (r x : ℂ)
  simp only [Complex.conj_ofReal] at h1
  exact (Complex.conj_eq_iff_re.1 h1.symm).symm

lemma hard_ofReal (y : 𝒳) (r : 𝒳 → ℝ) : hard o y (fun x => (r x : ℂ)) = fun x => ((hardR o y r x : ℝ) : ℂ) := by
  classical
  funext x; rw [hard, hardR]; split_ifs <;> simp

/-- `Z_add_sub` for real activities. -/
lemma Zre_add_sub (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) {h g : 𝒳 → ℝ}
    (hh : Measurable h) (hhi : Integrable h μ) (hg : Measurable g) (hgi : Integrable g μ) :
    Zre μ o (fun x => h x + g x) - Zre μ o h =
      ∫ p : ℝ × 𝒳, g p.2 * Zre μ o (hardR o p.2 fun x => h x + p.1 * g x) ∂(unitInt.prod μ) := by
  have h1 := Z_add_sub (μ := μ) ho hs (H := fun x => (h x : ℂ)) (G := fun x => (g x : ℂ))
    ⟨Complex.measurable_ofReal.comp hh, hhi.ofReal⟩ ⟨Complex.measurable_ofReal.comp hg, hgi.ofReal⟩
  have h2 : ∀ p : ℝ × 𝒳, (g p.2 : ℂ) * Z μ o (hard o p.2 fun x => (h x : ℂ) + p.1 * (g x : ℂ)) =
      ((g p.2 * Zre μ o (hardR o p.2 fun x => h x + p.1 * g x) : ℝ) : ℂ) := fun p => by
    have h3 : (fun x => (h x : ℂ) + p.1 * (g x : ℂ)) = fun x => ((h x + p.1 * g x : ℝ) : ℂ) := by
      funext x; push_cast; rfl
    rw [h3, hard_ofReal, Z_ofReal]; push_cast; rfl
  have h4 : (fun x => (h x : ℂ) + (g x : ℂ)) = fun x => ((h x + g x : ℝ) : ℂ) := by
    funext x; push_cast; rfl
  simp only [h2] at h1
  rw [h4, Z_ofReal, Z_ofReal, integral_complex_ofReal] at h1
  exact_mod_cast h1

end Real

/-! ### Bodies of unit diameter -/

section Reference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Two bodies of unit diameter with the centres `x`, `y` overlap or touch. -/
def near1 (x y : E) : Prop := dist x y ≤ 1

omit [(volume : Measure E).IsAddHaarMeasure] in
lemma measurableSet_near1 : MeasurableSet {p : E × E | near1 p.1 p.2} := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  exact measurableSet_le (measurable_fst.dist measurable_snd) measurable_const

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
lemma near1_symm (x y : E) (h : near1 x y) : near1 y x := by rwa [near1, dist_comm]

/-- The abstract gas contains the hard spheres of `HardSpheres`. -/
theorem Z_indicator {A : Set E} (hA : MeasurableSet A) (z : ℂ) :
    Z volume near1 (A.indicator fun _ => z) = HardSpheres.Xi 1 A z := by
  classical
  have h1 : ∀ (k : ℕ) (x : Fin k → E), wt near1 (A.indicator fun _ => z) x =
      (HardSpheres.conf 1 A k).indicator (fun _ => z ^ k) x := by
    intro k x
    by_cases hx : x ∈ HardSpheres.conf 1 A k
    · have hc : Compat near1 x := fun i j hij h => absurd (hx.2 i j hij) (not_lt.2 h)
      rw [indicator_of_mem hx, wt, ite_eq_left hc, Finset.prod_congr rfl fun i _ =>
        indicator_of_mem (hx.1 i) _, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [indicator_of_notMem hx, wt]
      split_ifs with hc
      · by_contra h2
        refine hx ⟨fun i => ?_, fun i j hij => not_le.1 (hc i j hij)⟩
        by_contra h3
        exact h2 (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem h3 _))
      · rfl
  rw [Z, HardSpheres.Xi]
  refine tsum_congr fun k => ?_
  simp only [cfg, h1]
  have h2 : (Measure.pi fun _ : Fin k => (volume : Measure E)) = volume := rfl
  rw [h2, integral_indicator (HardSpheres.measurableSet_conf 1 hA k), integral_const,
    measureReal_restrict_apply_univ, Complex.real_smul, HardSpheres.confVol]
  ring

/-- The partition function at the activity `-t χ(x)`, with a weight `χ`. -/
noncomputable def refZ (t : ℝ) (χ : E → ℝ) : ℝ := Zre volume near1 fun x => -(t * χ x)

variable [Nontrivial E] {t : ℝ}

/-- `t` lies below the critical activity: the series of the density converges at some `r > t`. -/
def Below (E : Type*) [NormedAddCommGroup E] [MeasureSpace E] (t : ℝ) : Prop :=
  ∃ r, t < r ∧ Summable fun m => HardSpheres.rhoInf E 1 m * r ^ m

/-- The constant `C₁`: the density at the activity `-t`, divided by the activity. -/
noncomputable def refC (E : Type*) [NormedAddCommGroup E] [MeasureSpace E] (t : ℝ) : ℝ :=
  ∑' m, HardSpheres.rhoInf E 1 m * t ^ m

lemma Below.summable (h : Below E t) (ht : 0 ≤ t) :
    Summable fun m => HardSpheres.rhoInf E 1 m * t ^ m := by
  obtain ⟨r, h1, h2⟩ := h
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (HardSpheres.rhoInf_nonneg one_pos m)
    (pow_nonneg ht m)) (fun m => ?_) h2
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h1.le m) (HardSpheres.rhoInf_nonneg one_pos m)

lemma refC_nonneg (ht : 0 ≤ t) : 0 ≤ refC E t :=
  tsum_nonneg fun m => mul_nonneg (HardSpheres.rhoInf_nonneg one_pos m) (pow_nonneg ht m)

lemma one_le_refC (h : Below E t) (ht : 0 ≤ t) : 1 ≤ refC E t := by
  have h1 := (h.summable ht).le_tsum 0 fun m _ =>
    mul_nonneg (HardSpheres.rhoInf_nonneg one_pos m) (pow_nonneg ht m)
  rwa [HardSpheres.rhoInf_zero one_pos, pow_zero, one_mul] at h1

/-! ### Weights between zero and one -/

/-- A weight on the region `A`. -/
structure IsWeight (A : Set E) (χ : E → ℝ) : Prop where
  meas : Measurable χ
  nonneg : ∀ x, 0 ≤ χ x
  le : ∀ x, χ x ≤ A.indicator (fun _ => 1) x

lemma IsWeight.integrable {A : Set E} {χ : E → ℝ} (h : IsWeight A χ) (hA : MeasurableSet A)
    (hb : Bornology.IsBounded A) : Integrable χ := by
  refine Integrable.mono' ((integrable_indicator_iff hA).2 (integrableOn_const (C := (1 : ℝ))
    hb.measure_lt_top.ne)) h.meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg x)]; exact h.le x

lemma isWeight_indicator {A : Set E} (hA : MeasurableSet A) : IsWeight A (A.indicator fun _ => 1) :=
  ⟨measurable_const.indicator hA, fun x => indicator_nonneg (fun _ _ => zero_le_one) x, fun _ => le_rfl⟩

/-- The weight in the presence of a body at `y`. -/
lemma IsWeight.hardR {A : Set E} {χ : E → ℝ} (h : IsWeight A χ) (y : E) :
    IsWeight (A \ closedBall y 1) (Droplets.hardR near1 y χ) := by
  classical
  refine ⟨Measurable.ite (measurableSet_le (measurable_const.dist measurable_id) measurable_const)
    measurable_const h.meas, fun x => ?_, fun x => ?_⟩
  · rw [Droplets.hardR]; split_ifs
    · exact le_rfl
    · exact h.nonneg x
  · rw [Droplets.hardR]
    split_ifs with h1
    · exact indicator_nonneg (fun _ _ => zero_le_one) x
    · have h2 : x ∉ closedBall y 1 := fun h3 => h1 (by rw [near1, dist_comm]; exact h3)
      by_cases hx : x ∈ A
      · have h4 : x ∈ A \ closedBall y 1 := ⟨hx, h2⟩
        rw [indicator_of_mem h4]; have := h.le x; rwa [indicator_of_mem hx] at this
      · have h4 : x ∉ A \ closedBall y 1 := fun h3 => hx h3.1
        rw [indicator_of_notMem h4]; have := h.le x; rwa [indicator_of_notMem hx] at this

/-- The change of the partition function from the weight `χ'` to the weight `χ`. -/
lemma refZ_sub {A : Set E} (hA : MeasurableSet A) (hb : Bornology.IsBounded A) {χ χ' : E → ℝ}
    (h : IsWeight A χ) (h' : IsWeight A χ') (t : ℝ) : refZ t χ - refZ t χ' =
      ∫ p : ℝ × E, t * (χ' p.2 - χ p.2) *
        refZ t (hardR near1 p.2 fun x => χ' x - p.1 * (χ' x - χ x)) ∂(unitInt.prod volume) := by
  classical
  have h1 := Zre_add_sub (μ := (volume : Measure E)) measurableSet_near1 near1_symm
    (h := fun x => -(t * χ' x)) (g := fun x => t * (χ' x - χ x)) (h'.meas.const_mul t).neg
    ((h'.integrable hA hb).const_mul t).neg ((h'.meas.sub h.meas).const_mul t)
    (((h'.integrable hA hb).sub (h.integrable hA hb)).const_mul t)
  have h2 : (fun x => -(t * χ' x) + t * (χ' x - χ x)) = fun x => -(t * χ x) := by funext x; ring
  rw [h2] at h1
  rw [refZ, refZ, h1]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [refZ]
  congr 2
  funext x
  rw [hardR, hardR]
  split_ifs
  · ring
  · ring

/-! ### The coefficients of the density -/

/-- The configurations without overlap in the region `A`. -/
lemma gW_conf (A : Set E) {n : ℕ} (x : Fin n → E) :
    gW (ew near1 x) Finset.univ * ∏ i, A.indicator (fun _ => (1 : ℝ)) (x i) =
      (HardSpheres.conf 1 A n).indicator (fun _ => 1) x := by
  classical
  rw [gW_ew near1_symm]
  by_cases hA : ∀ i, x i ∈ A
  · rw [Finset.prod_eq_one fun i _ => indicator_of_mem (hA i) _, mul_one]
    by_cases h : ∀ i j, i ≠ j → ¬ near1 (x i) (x j)
    · rw [ite_eq_left h, indicator_of_mem]
      exact ⟨hA, fun i j hij => not_le.1 (h i j hij)⟩
    · rw [ite_eq_right h, indicator_of_notMem]
      exact fun hx => h fun i j hij => not_le.2 (hx.2 i j hij)
  · have h1 : x ∉ HardSpheres.conf 1 A n := fun hx => hA hx.1
    push Not at hA
    obtain ⟨i, hi⟩ := hA
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), mul_zero, indicator_of_notMem h1]

lemma posI_conf {A : Set E} (hA : MeasurableSet A) (n : ℕ) :
    ∫ x : Fin n → E, (HardSpheres.conf 1 A n).indicator (fun _ => (1 : ℝ)) x ∂(Measure.pi fun _ => volume) =
      HardSpheres.confVol 1 A n := by
  have h2 : (Measure.pi fun _ : Fin n => (volume : Measure E)) = volume := rfl
  rw [h2, integral_indicator (HardSpheres.measurableSet_conf 1 hA n), integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, mul_one, HardSpheres.confVol]

/-- For the activity one in a region the coefficients are the ones of the density in this region. -/
lemma dens_indicator {A : Set E} (hA : MeasurableSet A) (hb : Bornology.IsBounded A) (a : E) (m : ℕ) :
    dens volume near1 (A.indicator fun _ => 1) a m =
      PowerSeries.coeff m (HardSpheres.rho 1 A (closedBall a 1)) := by
  classical
  have hw := isWeight_indicator hA
  have hi := hw.integrable hA hb
  set P : PowerSeries ℝ := PowerSeries.mk fun m => dens volume near1 (A.indicator fun _ => 1) a m with hP
  have h1 : ∀ n, Aint volume near1 (A.indicator fun _ => 1) n = HardSpheres.confVol 1 A n := fun n => by
    rw [Aint, posI]; simp only [gW_conf]; exact posI_conf hA n
  have h2 : ∀ n, posI volume (A.indicator fun _ => 1) (Fin n) (fun x => gW (ew near1 (rtd a x)) Finset.univ) =
      HardSpheres.confVol 1 (A \ closedBall a 1) n := fun n => by
    rw [posI, ← posI_conf (hA.diff measurableSet_closedBall) n]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [gW_rtd near1_symm, ← gW_conf, mul_comm (∏ i, _) (gW _ _), mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h3 : near1 a (x i)
    · have h4 : x i ∉ A \ closedBall a 1 := fun h5 => h5.2 (by rw [mem_closedBall, dist_comm]; exact h3)
      rw [ite_eq_left h3, zero_mul, indicator_of_notMem h4]
    · have h4 : x i ∉ closedBall a 1 := fun h5 => h3 (by rw [near1, dist_comm]; exact h5)
      rw [ite_eq_right h3, one_mul]
      by_cases h5 : x i ∈ A
      · rw [indicator_of_mem h5, indicator_of_mem (show x i ∈ A \ closedBall a 1 from ⟨h5, h4⟩)]
      · rw [indicator_of_notMem h5, indicator_of_notMem (show x i ∉ A \ closedBall a 1 from fun h6 => h5 h6.1)]
  have h3 : P * HardSpheres.gas 1 A = HardSpheres.gas 1 (A \ closedBall a 1) := by
    ext n
    have h4 := hard_eq_sum (μ := (volume : Measure E)) measurableSet_near1 near1_symm hi hw.meas a n
    rw [h2] at h4
    rw [PowerSeries.coeff_mul, HardSpheres.coeff_gas, mul_div_assoc, h4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hP, PowerSeries.coeff_mk, HardSpheres.coeff_gas, h1, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    have h5 : ((-1 : ℝ) ^ p.1) * (-1) ^ p.1 = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(dens volume near1 (A.indicator fun _ => 1) a p.1 * ((-1) ^ p.2 *
      HardSpheres.confVol 1 A p.2 / (p.2.factorial : ℝ)))) * h5
  have h4 : P = HardSpheres.rho 1 A (closedBall a 1) := by
    rw [HardSpheres.rho, ← h3, mul_assoc, HardSpheres.gas_mul_inv, mul_one]
  rw [← h4, hP, PowerSeries.coeff_mk]

/-- **The terms of the series.** The integral of `|Φ_(m+1)|` over all positions but one is at most `(m+1)! |b_(m+1)|`. -/
lemma dens_le {A : Set E} (hA : MeasurableSet A) (hb : Bornology.IsBounded A) {χ : E → ℝ} (hχ : IsWeight A χ) (a : E)
    (m : ℕ) : dens volume near1 χ a m ≤ HardSpheres.rhoInf E 1 m := by
  have hw := isWeight_indicator hA
  refine (dens_mono measurableSet_near1 near1_symm (hχ.integrable hA hb) hχ.meas (hw.integrable hA hb) hw.meas hχ.nonneg
    hχ.le a m).trans ?_
  rw [dens_indicator hA hb]
  exact HardSpheres.coeff_rho_le_rhoInf one_pos hA hb a m

/-! ### Positivity, monotony, and one more body -/

/-- **The series of the logarithm** for the activity `-t χ(x)`, which depends on the position:
`ln ψ = -∑ (t^k/k!) ∫ |Φ_k| ∏ χ(x_i)`. -/
theorem refZ_eq_exp (h : Below E t) (ht : 0 ≤ t) {A : Set E} (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    {χ : E → ℝ} (hχ : IsWeight A χ) :
    refZ t χ = Real.exp (-∑' m : ℕ, clus volume near1 χ (m + 1) * t ^ (m + 1)) := by
  obtain ⟨r, h1, h2⟩ := h
  have h3 := cluster_series (μ := (volume : Measure E)) measurableSet_near1 near1_symm (hχ.integrable hA hb) hχ.meas
    hχ.nonneg (dens_le hA hb hχ) h2 (ζ := -(t : ℂ)) (by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]; exact h1)
  have h4 : (fun x => -(t : ℂ) * (χ x : ℂ)) = fun x => ((-(t * χ x) : ℝ) : ℂ) := by funext x; push_cast; ring
  have h5 : (-∑' m : ℕ, ((clus volume near1 χ (m + 1) : ℝ) : ℂ) * (-(-(t : ℂ))) ^ (m + 1)) =
      ((-∑' m : ℕ, clus volume near1 χ (m + 1) * t ^ (m + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun m => ?_
    push_cast; ring
  rw [h4, Z_ofReal, h5, ← Complex.ofReal_exp, Complex.ofReal_inj] at h3
  exact h3

/-- The series converges. -/
lemma summable_clus (h : Below E t) (ht : 0 ≤ t) {A : Set E} (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    {χ : E → ℝ} (hχ : IsWeight A χ) : Summable fun m : ℕ => clus volume near1 χ (m + 1) * t ^ (m + 1) := by
  have hi := hχ.integrable hA hb
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (clus_nonneg hχ.nonneg _) (by positivity)) (fun m => ?_)
    ((h.summable ht).mul_left (t * ∫ x, χ x))
  have h1 := clus_succ (μ := (volume : Measure E)) measurableSet_near1 near1_symm hi hχ.meas m
  have h2 : ∫ a, χ a * dens volume near1 χ a m ≤ (∫ x, χ x) * HardSpheres.rhoInf E 1 m := by
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun a => mul_nonneg (hχ.nonneg a) (dens_nonneg hχ.nonneg a m))
      (hi.mul_const _) (Eventually.of_forall fun a => mul_le_mul_of_nonneg_left (dens_le hA hb hχ a m) (hχ.nonneg a))
  have h3 := clus_nonneg (μ := (volume : Measure E)) (o := near1) hχ.nonneg (m + 1)
  have h4 : clus volume near1 χ (m + 1) ≤ (∫ x, χ x) * HardSpheres.rhoInf E 1 m := by
    rw [← h1] at h2
    refine le_trans ?_ h2
    exact le_mul_of_one_le_left h3 (by linarith [Nat.cast_nonneg (α := ℝ) m])
  calc _ ≤ ((∫ x, χ x) * HardSpheres.rhoInf E 1 m) * t ^ (m + 1) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- **Positivity.** -/
lemma refZ_pos (h : Below E t) (ht : 0 ≤ t) {A : Set E} (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    {χ : E → ℝ} (hχ : IsWeight A χ) : 0 < refZ t χ := by
  rw [refZ_eq_exp h ht hA hb hχ]; exact Real.exp_pos _

/-- **Monotony.** At negative activity the partition function does not increase when the activity `t χ`
increases. -/
lemma refZ_anti (h : Below E t) (ht : 0 ≤ t) {A : Set E} (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    {χ χ' : E → ℝ} (hχ : IsWeight A χ) (hχ' : IsWeight A χ') (hle : ∀ x, χ x ≤ χ' x) :
    refZ t χ' ≤ refZ t χ := by
  rw [refZ_eq_exp h ht hA hb hχ, refZ_eq_exp h ht hA hb hχ']
  refine Real.exp_le_exp.2 (neg_le_neg ((summable_clus h ht hA hb hχ).tsum_le_tsum (fun m => ?_)
    (summable_clus h ht hA hb hχ')))
  exact mul_le_mul_of_nonneg_right (clus_mono measurableSet_near1 near1_symm (hχ.integrable hA hb) hχ.meas
    (hχ'.integrable hA hb) hχ'.meas hχ.nonneg hle _) (by positivity)

/-- **The constant activity.** The ratio is the density at `y` of the gas with the activity `-t`, divided by `-t`. By the
series it is at most `C₁`. -/
lemma refZ_diff_le (h : Below E t) (ht : 0 ≤ t) {A : Set E} (hA : MeasurableSet A)
    (hb : Bornology.IsBounded A) (y : E) :
    refZ t (hardR near1 y (A.indicator fun _ => 1)) ≤ refC E t * refZ t (A.indicator fun _ => 1) := by
  have hw := isWeight_indicator hA
  have hs : Summable fun m => dens volume near1 (A.indicator fun _ => 1) y m * t ^ m :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (dens_nonneg hw.nonneg y m) (by positivity)) (fun m =>
      mul_le_mul_of_nonneg_right (dens_le hA hb hw y m) (by positivity)) (h.summable ht)
  have h1 := Z_hard_eq (μ := (volume : Measure E)) measurableSet_near1 near1_symm (hw.integrable hA hb) hw.meas hw.nonneg y
    hs (ζ := -(t : ℂ)) (by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht])
  have h2 : (fun x => -(t : ℂ) * ((A.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)) =
      fun x => ((-(t * A.indicator (fun _ => (1 : ℝ)) x) : ℝ) : ℂ) := by funext x; push_cast; ring
  have h3 : (∑' m : ℕ, ((dens volume near1 (A.indicator fun _ => 1) y m : ℝ) : ℂ) * (-(-(t : ℂ))) ^ m) =
      ((∑' m : ℕ, dens volume near1 (A.indicator fun _ => 1) y m * t ^ m : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun m => by push_cast; ring
  have h4 : hardR near1 y (fun x => -(t * A.indicator (fun _ => (1 : ℝ)) x)) =
      fun x => -(t * hardR near1 y (A.indicator fun _ => 1) x) := by
    classical
    funext x; simp only [hardR]; split_ifs <;> simp
  rw [h2, h3, hard_ofReal, h4, Z_ofReal, Z_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at h1
  rw [refZ, h1]
  exact mul_le_mul_of_nonneg_right (hs.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_right (dens_le hA hb hw y m)
    (by positivity)) (h.summable ht)) (refZ_pos h ht hA hb hw).le

/-- **One more body** at `y` raises the partition function by a factor of at most `C₁`, for every activity `-t χ(x)` that
depends on the position. The logarithm of the ratio is the
part of the series in which at least one of the bodies lies in the neighbourhood of `y`. It increases with the activity,
so that the constant activity `-t` gives the bound. -/
theorem refZ_hard_le (h : Below E t) (ht : 0 ≤ t) {A : Set E} (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    {χ : E → ℝ} (hχ : IsWeight A χ) (y : E) : refZ t (hardR near1 y χ) ≤ refC E t * refZ t χ := by
  have hw := isWeight_indicator hA
  have hh : ∀ {χ : E → ℝ}, IsWeight A χ → IsWeight A (hardR near1 y χ) := fun {χ} hχ =>
    ⟨(hχ.hardR y).meas, (hχ.hardR y).nonneg, fun x => ((hχ.hardR y).le x).trans
      (indicator_le_indicator_of_subset sdiff_subset (fun _ => zero_le_one) x)⟩
  -- the ratio as an exponential function
  have hr : ∀ {χ : E → ℝ}, IsWeight A χ → refZ t (hardR near1 y χ) = Real.exp (∑' m : ℕ,
      (clus volume near1 χ (m + 1) - clus volume near1 (hardR near1 y χ) (m + 1)) * t ^ (m + 1)) * refZ t χ := by
    intro χ hχ
    rw [refZ_eq_exp h ht hA hb hχ, refZ_eq_exp h ht hA hb (hh hχ), ← Real.exp_add]
    congr 1
    simp only [sub_mul]
    rw [(summable_clus h ht hA hb hχ).tsum_sub (summable_clus h ht hA hb (hh hχ))]
    ring
  have hsum : ∀ {χ : E → ℝ}, IsWeight A χ → Summable fun m : ℕ =>
      (clus volume near1 χ (m + 1) - clus volume near1 (hardR near1 y χ) (m + 1)) * t ^ (m + 1) := fun {χ} hχ => by
    simp only [sub_mul]
    exact (summable_clus h ht hA hb hχ).sub (summable_clus h ht hA hb (hh hχ))
  -- it increases with the activity
  have h1 : Real.exp (∑' m : ℕ, (clus volume near1 χ (m + 1) - clus volume near1 (hardR near1 y χ) (m + 1)) * t ^ (m + 1)) ≤
      Real.exp (∑' m : ℕ, (clus volume near1 (A.indicator fun _ => 1) (m + 1) -
        clus volume near1 (hardR near1 y (A.indicator fun _ => 1)) (m + 1)) * t ^ (m + 1)) := by
    refine Real.exp_le_exp.2 ((hsum hχ).tsum_le_tsum (fun m => mul_le_mul_of_nonneg_right ?_ (by positivity)) (hsum hw))
    exact clus_hard_mono measurableSet_near1 near1_symm (hχ.integrable hA hb) hχ.meas (hw.integrable hA hb) hw.meas
      hχ.nonneg hχ.le y _
  have h2 := refZ_diff_le h ht hA hb y
  rw [hr hw] at h2
  have h3 := le_of_mul_le_mul_right h2 (refZ_pos h ht hA hb hw)
  rw [hr hχ]
  exact mul_le_mul_of_nonneg_right (h1.trans h3) (refZ_pos h ht hA hb hχ).le

end Reference

/-! ## 7. Lists of bodies whose labels are integrated -/

lemma mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb).trans (by rwa [one_mul])

section Overlap

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

open Classical in
/-- `1` if the particles overlap, `0` if not. -/
noncomputable def ov (o : 𝒳 → 𝒳 → Prop) (Y X : 𝒳) : ℝ := if o Y X then 1 else 0

/-- The factor of a particle `X` in the presence of a particle `Y` of the strength `s`: `1 - s` if they
overlap and `1` if not. -/
noncomputable def ex (o : 𝒳 → 𝒳 → Prop) (s : ℝ) (Y X : 𝒳) : ℝ := 1 - s * ov o Y X

variable {o : 𝒳 → 𝒳 → Prop}

lemma ov_nonneg (Y X : 𝒳) : 0 ≤ ov o Y X := by
  classical
  rw [ov]; split_ifs <;> norm_num

lemma ov_le_one (Y X : 𝒳) : ov o Y X ≤ 1 := by
  classical
  rw [ov]; split_ifs <;> norm_num

lemma ov_of {Y X : 𝒳} (h : o Y X) : ov o Y X = 1 := by classical exact ite_eq_left h
lemma ov_of_not {Y X : 𝒳} (h : ¬ o Y X) : ov o Y X = 0 := by classical exact ite_eq_right h

lemma ex_nonneg {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (Y X : 𝒳) : 0 ≤ ex o s Y X := by
  have h2 := ov_nonneg (o := o) Y X; have h3 := ov_le_one (o := o) Y X
  rw [ex]; nlinarith

lemma ex_le_one {s : ℝ} (h0 : 0 ≤ s) (Y X : 𝒳) : ex o s Y X ≤ 1 := by
  have h2 := ov_nonneg (o := o) Y X
  rw [ex]; nlinarith [mul_nonneg h0 h2]

lemma norm_ov_le (Y X : 𝒳) : ‖((ov o Y X : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ov_nonneg Y X)]; exact ov_le_one Y X

lemma norm_ex_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (Y X : 𝒳) : ‖((ex o s Y X : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ex_nonneg h0 h1 Y X)]; exact ex_le_one h0 Y X

lemma norm_ex_le' (s : ℝ) (Y X : 𝒳) : ‖((ex o s Y X : ℝ) : ℂ)‖ ≤ 1 + |s| := by
  rw [Complex.norm_real, Real.norm_eq_abs, ex]
  refine (abs_sub _ _).trans ?_
  rw [abs_one, abs_mul, abs_of_nonneg (ov_nonneg Y X)]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (ov_le_one Y X))

lemma hard_eq (Y : 𝒳) (H : 𝒳 → ℂ) : hard o Y H = fun X => H X * ((ex o 1 Y X : ℝ) : ℂ) := by
  classical
  funext X
  rw [hard, ex, ov]
  split_ifs <;> simp

variable {Θ : Type*} [MeasurableSpace Θ]

lemma measurable_ov (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) {Y X : Θ → 𝒳} (hY : Measurable Y)
    (hX : Measurable X) : Measurable fun θ => ov o (Y θ) (X θ) := by
  classical
  exact Measurable.ite ((hY.prodMk hX) ho) measurable_const measurable_const

lemma measurable_ex (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) {s : Θ → ℝ} (hs : Measurable s) {Y X : Θ → 𝒳}
    (hY : Measurable Y) (hX : Measurable X) : Measurable fun θ => ((ex o (s θ) (Y θ) (X θ) : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp (measurable_const.sub (hs.mul (measurable_ov ho hY hX)))

lemma Act.mul_ex {μ : Measure 𝒳} (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) {H : 𝒳 → ℂ} (hH : Act μ H) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (Y : 𝒳) : Act μ fun X => H X * ((ex o s Y X : ℝ) : ℂ) := by
  have hm : Measurable fun X => H X * ((ex o s Y X : ℝ) : ℂ) :=
    hH.meas.mul (measurable_ex ho measurable_const measurable_const measurable_id)
  refine ⟨hm, hH.int.mono hm.aestronglyMeasurable (Eventually.of_forall fun X => ?_)⟩
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_ex_le h0 h1 Y X)

end Overlap

section Lists

variable {E P : Type} [MeasurableSpace E] [MeasurableSpace P]

/-! ### Labels: integrated or fixed -/

/-- The measure of a label: the one of the gas (`none`), or the unit mass at a fixed label. -/
noncomputable def lμ (ν : Measure P) : Option P → Measure P
  | none => ν
  | some p => Measure.dirac p

/-- The density of a label with respect to this measure: the one of the gas, or `1` for a fixed label. -/
noncomputable def lden (f : P → ℂ) : Option P → P → ℂ
  | none => f
  | some _ => fun _ => 1

instance (ν : Measure P) [SigmaFinite ν] (u : Option P) : SigmaFinite (lμ ν u) := by
  cases u with
  | none => exact inferInstanceAs (SigmaFinite ν)
  | some p => exact inferInstanceAs (SigmaFinite (Measure.dirac p))

lemma act_l {ν : Measure P} {f : P → ℂ} (hf : Act ν f) (u : Option P) : Act (lμ ν u) (lden f u) := by
  cases u with
  | none => exact hf
  | some p => exact ⟨measurable_const, integrable_const (μ := Measure.dirac p) (1 : ℂ)⟩

lemma int_l {ν : Measure P} {f : P → ℂ} (hf : Integrable f ν) (u : Option P) :
    Integrable (lden f u) (lμ ν u) ∧ ∫ p, ‖lden f u p‖ ∂(lμ ν u) ≤ max 1 (∫ p, ‖f p‖ ∂ν) := by
  cases u with
  | none => exact ⟨hf, le_max_right _ _⟩
  | some p =>
    refine ⟨integrable_const (μ := Measure.dirac p) (1 : ℂ), le_trans (le_of_eq ?_) (le_max_left _ _)⟩
    simp [lden, lμ]

lemma meas_l {f : P → ℂ} (hf : Measurable f) (u : Option P) : Measurable (lden f u) := by
  cases u with
  | none => exact hf
  | some p => exact measurable_const

/-- A body at the position `x` that acts on the others with the strength `s`. If `u = none`, its label is
integrated with the density `φ f`, where `f` is the density of the gas and `φ` a test function. If `u = some p`,
the body has the fixed label `p` and the factor `φ p`. -/
structure Body (E P : Type) where
  x : E
  s : ℝ
  u : Option P
  φ : P → ℂ

/-- The bodies of a list, with their labels integrated or fixed, in the presence of a gas with the activity `H`. -/
noncomputable def Phi (lam : Measure (E × P)) (o : E × P → E × P → Prop) (ν : Measure P) (f : P → ℂ) :
    List (Body E P) → (E × P → ℂ) → ℂ
  | [], H => Z lam o H
  | b :: L, H => ∫ p, b.φ p * lden f b.u p *
      Phi lam o ν f L (fun X => H X * ((ex o b.s (b.x, p) X : ℝ) : ℂ)) ∂(lμ ν b.u)

/-- The change of a body by a particle `X` that it may not overlap. -/
noncomputable def upd (o : E × P → E × P → Prop) (X : E × P) (b : Body E P) : Body E P :=
  ⟨b.x, b.s, b.u, fun p => b.φ p * ((ex o b.s (b.x, p) X : ℝ) : ℂ)⟩

/-- The change of a body by a particle `X` that it has to overlap, with a new strength `s`. -/
noncomputable def hit (o : E × P → E × P → Prop) (s : ℝ) (X : E × P) (b : Body E P) : Body E P :=
  ⟨b.x, s, b.u, fun p => b.φ p * ((ov o (b.x, p) X : ℝ) : ℂ)⟩

/-- A body with a strength between zero and one and a test function of modulus at most one. -/
structure Ok (b : Body E P) : Prop where
  s0 : 0 ≤ b.s
  s1 : b.s ≤ 1
  meas : Measurable b.φ
  norm : ∀ p, ‖b.φ p‖ ≤ 1

variable {lam : Measure (E × P)} [SigmaFinite lam] {o : E × P → E × P → Prop} {ν : Measure P} [SigmaFinite ν]
  {f : P → ℂ}

lemma Ok.upd (ho : MeasurableSet {p : (E × P) × (E × P) | o p.1 p.2}) {b : Body E P} (hb : Ok b) (X : E × P) :
    Ok (upd o X b) := by
  refine ⟨hb.s0, hb.s1, hb.meas.mul (measurable_ex ho measurable_const
    (measurable_const.prodMk measurable_id) measurable_const), fun p => ?_⟩
  rw [Droplets.upd, norm_mul]
  exact mul_le_one_aux (hb.norm p) (norm_nonneg _) (norm_ex_le hb.s0 hb.s1 _ _)

lemma Ok.hit (ho : MeasurableSet {p : (E × P) × (E × P) | o p.1 p.2}) {b : Body E P} (hb : Ok b) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (X : E × P) : Ok (hit o s X b) := by
  refine ⟨h0, h1, hb.meas.mul (Complex.measurable_ofReal.comp (measurable_ov ho
    (measurable_const.prodMk measurable_id) measurable_const)), fun p => ?_⟩
  rw [Droplets.hit, norm_mul]
  exact mul_le_one_aux (hb.norm p) (norm_nonneg _) (norm_ov_le _ _)

lemma ok_map_upd (ho : MeasurableSet {p : (E × P) × (E × P) | o p.1 p.2}) {L : List (Body E P)}
    (hL : ∀ b ∈ L, Ok b) (X : E × P) : ∀ b ∈ L.map (upd o X), Ok b := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  exact (hL c hc).upd ho X

/-- The total absolute weight of a label, at least one. -/
noncomputable def kf (ν : Measure P) (f : P → ℂ) : ℝ := max 1 (∫ p, ‖f p‖ ∂ν)

lemma one_le_kf (ν : Measure P) (f : P → ℂ) : 1 ≤ kf ν f := le_max_left _ _

/-- A crude bound. -/
lemma norm_Phi_le (hf : Integrable f ν) {L : List (Body E P)} (hL : ∀ b ∈ L, Ok b) {h : E × P → ℝ}
    (hi : Integrable h lam) : ∀ {H : E × P → ℂ}, (∀ X, ‖H X‖ ≤ h X) →
      ‖Phi lam o ν f L H‖ ≤ kf ν f ^ L.length * Real.exp (∫ X, h X ∂lam) := by
  have hk := zero_le_one.trans (one_le_kf ν f)
  induction L with
  | nil => intro H hH; rw [Phi, List.length_nil, pow_zero, one_mul]; exact norm_Z_le o hi hH
  | cons b L ih =>
    intro H hH
    have hb := hL b List.mem_cons_self
    obtain ⟨hd, hdk⟩ := int_l hf b.u
    rw [Phi, List.length_cons, pow_succ']
    have h1 : ∀ p, ‖b.φ p * lden f b.u p * Phi lam o ν f L (fun X => H X * ((ex o b.s (b.x, p) X : ℝ) : ℂ))‖ ≤
        ‖lden f b.u p‖ * (kf ν f ^ L.length * Real.exp (∫ X, h X ∂lam)) := by
      intro p
      rw [norm_mul, norm_mul]
      refine mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hb.norm p))
        (ih (fun c hc => hL c (List.mem_cons_of_mem _ hc)) fun X => ?_) (norm_nonneg _) (norm_nonneg _)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_ex_le hb.s0 hb.s1 _ _)).trans (hH X)
    refine (norm_integral_le_of_norm_le (hd.norm.mul_const _) (Eventually.of_forall h1)).trans ?_
    rw [integral_mul_const, mul_assoc]
    exact mul_le_mul_of_nonneg_right hdk (by positivity)

variable {Θ : Type} [MeasurableSpace Θ]

/-- A body that depends measurably on a parameter; the kind of its label does not depend on it. -/
structure MBody (b : Θ → Body E P) : Prop where
  x : Measurable fun θ => (b θ).x
  s : Measurable fun θ => (b θ).s
  u : ∃ u : Option P, ∀ θ, (b θ).u = u
  φ : Measurable fun q : Θ × P => (b q.1).φ q.2

/-- `Phi` depends measurably on parameters. -/
lemma measurable_Phi (ho : MeasurableSet {p : (E × P) × (E × P) | o p.1 p.2}) (hf : Measurable f) :
    ∀ (n : ℕ) {Θ : Type} [MeasurableSpace Θ] (L : List (Θ → Body E P)), L.length = n → (∀ b ∈ L, MBody b) →
      ∀ {K : Θ → E × P → ℂ} {h : Θ → E × P → ℝ}, (Measurable fun q : Θ × (E × P) => K q.1 q.2) →
        (∀ θ, Integrable (h θ) lam) → (∀ θ X, ‖K θ X‖ ≤ h θ X) →
          Measurable fun θ => Phi lam o ν f (L.map fun b => b θ) (K θ) := by
  intro n
  induction n with
  | zero =>
    intro Θ _ L hn _ K h hK hi hKh
    rw [List.length_eq_zero_iff] at hn
    subst hn
    simp only [List.map_nil, Phi]
    exact measurable_Z ho hK hi hKh
  | succ n ih =>
    intro Θ _ L hn hL K h hK hi hKh
    match L, hn, hL with
    | b :: L, hn, hL =>
      have hb := hL b List.mem_cons_self
      obtain ⟨u, hu⟩ := hb.u
      have hm1 : ∀ {α : Type} [MeasurableSpace α] {a : α → Θ}, Measurable a → Measurable fun q => (b (a q)).s :=
        fun ha => hb.s.comp ha
      have hm2 : ∀ {α : Type} [MeasurableSpace α] {a : α → Θ}, Measurable a → Measurable fun q => (b (a q)).x :=
        fun ha => hb.x.comp ha
      have h1 : Measurable fun q : Θ × P => Phi lam o ν f (L.map fun c => c q.1)
          (fun X => K q.1 X * ((ex o (b q.1).s ((b q.1).x, q.2) X : ℝ) : ℂ)) := by
        have h2 := ih (Θ := Θ × P) (L.map fun c => fun q : Θ × P => c q.1) (by simpa using hn) (by
          intro c hc
          obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
          have h3 := hL c' (List.mem_cons_of_mem _ hc')
          obtain ⟨u', hu'⟩ := h3.u
          exact ⟨h3.x.comp measurable_fst, h3.s.comp measurable_fst, ⟨u', fun q => hu' q.1⟩,
            h3.φ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)⟩)
          (K := fun q X => K q.1 X * ((ex o (b q.1).s ((b q.1).x, q.2) X : ℝ) : ℂ))
          (h := fun q X => h q.1 X * (1 + |(b q.1).s|)) (by
            refine (hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
              (measurable_ex ho (hm1 (measurable_fst.comp measurable_fst))
                ((hm2 (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
                measurable_snd)) (fun q => (hi q.1).mul_const _) (fun q X => by
            rw [norm_mul]
            exact mul_le_mul (hKh q.1 X) (norm_ex_le' _ _ _) (norm_nonneg _)
              ((norm_nonneg _).trans (hKh q.1 X)))
        simpa only [List.map_map, Function.comp_def] using h2
      have h3 : Measurable fun q : Θ × P => (b q.1).φ q.2 * lden f u q.2 * Phi lam o ν f (L.map fun c => c q.1)
          (fun X => K q.1 X * ((ex o (b q.1).s ((b q.1).x, q.2) X : ℝ) : ℂ)) :=
        (hb.φ.mul ((meas_l hf u).comp measurable_snd)).mul h1
      simp only [List.map_cons, Phi, hu]
      exact h3.stronglyMeasurable.integral_prod_right'.measurable

end Lists

section Identities

variable {E P : Type} [MeasurableSpace E] [MeasurableSpace P]
  {lam : Measure (E × P)} [SigmaFinite lam] {o : E × P → E × P → Prop} {ν : Measure P} [SigmaFinite ν]
  {f : P → ℂ}

/-- The activity of the gas after a particle `X` has been added while the strength of the particle `Y` is
`s`. -/
noncomputable def add (o : E × P → E × P → Prop) (H : E × P → ℂ) (s : ℝ) (Y X : E × P) : E × P → ℂ :=
  fun X' => H X' * ((ex o s Y X' : ℝ) : ℂ) * ((ex o 1 X X' : ℝ) : ℂ)

lemma norm_add_le' {H : E × P → ℂ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (Y X X' : E × P) :
    ‖add o H s Y X X'‖ ≤ ‖H X'‖ := by
  rw [add, norm_mul, norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (norm_ex_le zero_le_one le_rfl _ _)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_ex_le h0 h1 _ _))

lemma norm_mul_ex_le {H : E × P → ℂ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (Y X' : E × P) :
    ‖H X' * ((ex o s Y X' : ℝ) : ℂ)‖ ≤ ‖H X'‖ := by
  rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_ex_le h0 h1 _ _)

variable (ho : MeasurableSet {p : (E × P) × (E × P) | o p.1 p.2}) (hsy : ∀ x y, o x y → o y x)
include ho

/-- The list after a particle `X` has been added, as a function of parameters. -/
lemma mbody_upd {Θ : Type} [MeasurableSpace Θ] {b : Θ → Body E P} (hb : MBody b) {X : Θ → E × P}
    (hX : Measurable X) : MBody fun θ => upd o (X θ) (b θ) := by
  refine ⟨hb.x, hb.s, hb.u, hb.φ.mul ?_⟩
  exact measurable_ex ho (hb.s.comp measurable_fst) ((hb.x.comp measurable_fst).prodMk measurable_snd)
    (hX.comp measurable_fst)

omit ho in
lemma mbody_const {Θ : Type} [MeasurableSpace Θ] {b : Body E P} (hb : Ok b) : MBody fun _ : Θ => b :=
  ⟨measurable_const, measurable_const, ⟨b.u, fun _ => rfl⟩, hb.meas.comp measurable_snd⟩

/-- Measurability of the integrand in the child identity. -/
lemma measurable_child (hf : Measurable f) {L : List (Body E P)} (hL : ∀ b ∈ L, Ok b)
    {Θ : Type} [MeasurableSpace Θ] {H : Θ → E × P → ℂ} {h : Θ → E × P → ℝ}
    (hH : Measurable fun q : Θ × (E × P) => H q.1 q.2) (hi : ∀ θ, Integrable (h θ) lam)
    (hHh : ∀ θ X, ‖H θ X‖ ≤ h θ X) {s : Θ → ℝ} (hs : Measurable s)
    {Y X : Θ → E × P} (hY : Measurable Y) (hX : Measurable X) :
    Measurable fun θ => Phi lam o ν f (L.map (upd o (X θ))) (add o (H θ) (s θ) (Y θ) (X θ)) := by
  have h1 := measurable_Phi (lam := lam) (ν := ν) ho hf _ (L.map fun b => fun θ : Θ => upd o (X θ) b) rfl (by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact mbody_upd ho (mbody_const (hL c hc)) hX) (K := fun θ => add o (H θ) (s θ) (Y θ) (X θ))
    (h := fun θ X' => h θ X' * (1 + |s θ|)) (by
      refine (hH.mul ?_).mul ?_
      · exact measurable_ex ho (hs.comp measurable_fst) (hY.comp measurable_fst) measurable_snd
      · exact measurable_ex ho measurable_const (hX.comp measurable_fst) measurable_snd)
    (fun θ => (hi θ).mul_const _) fun θ X' => by
      rw [add, norm_mul, norm_mul]
      refine (mul_le_of_le_one_right (by positivity) (norm_ex_le zero_le_one le_rfl _ _)).trans ?_
      exact mul_le_mul (hHh θ X') (norm_ex_le' _ _ _) (norm_nonneg _) ((norm_nonneg _).trans (hHh θ X'))
  simpa only [List.map_map, Function.comp_def] using h1

include hsy

/-- **The child identity.** If the strength of a particle `Y` is raised from `0` to `s`, the change of `Phi` is
the integral over the position and label of one particle `X` of the gas that overlaps with `Y`. In its
presence the bodies of the list and the gas may not overlap with `X`. -/
theorem Phi_ex (hf : Act ν f) {L : List (Body E P)} (hL : ∀ b ∈ L, Ok b) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (Y : E × P) : ∀ {H : E × P → ℂ}, Act lam H →
      Phi lam o ν f L (fun X => H X * ((ex o s Y X : ℝ) : ℂ)) = Phi lam o ν f L H -
        s * ∫ q : ℝ × (E × P), H q.2 * ((ov o Y q.2 : ℝ) : ℂ) *
          Phi lam o ν f (L.map (upd o q.2)) (add o H (s * q.1) Y q.2) ∂(unitInt.prod lam) := by
  induction L with
  | nil =>
    intro H hH
    have hG : Act lam fun X => -((s : ℂ) * ((ov o Y X : ℝ) : ℂ) * H X) := by
      have hm : Measurable fun X => -((s : ℂ) * ((ov o Y X : ℝ) : ℂ) * H X) :=
        ((measurable_const.mul (Complex.measurable_ofReal.comp
          (measurable_ov ho measurable_const measurable_id))).mul hH.meas).neg
      refine ⟨hm, hH.int.mono hm.aestronglyMeasurable (Eventually.of_forall fun X => ?_)⟩
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one_aux h1 (norm_nonneg _) (norm_ov_le _ _))
    have h2 := Z_add_sub (μ := lam) ho hsy hH hG
    have h3 : (fun X => H X + -((s : ℂ) * ((ov o Y X : ℝ) : ℂ) * H X)) =
        fun X => H X * ((ex o s Y X : ℝ) : ℂ) := by
      funext X; rw [ex]; push_cast; ring
    have h4 : ∀ q : ℝ × (E × P), hard o q.2 (fun X => H X + q.1 * -((s : ℂ) * ((ov o Y X : ℝ) : ℂ) * H X)) =
        add o H (s * q.1) Y q.2 := by
      intro q
      rw [hard_eq]
      funext X; simp only [add, ex]; push_cast; ring
    simp only [h4] at h2
    rw [h3] at h2
    have h5 : ∫ q : ℝ × (E × P), -((s : ℂ) * ((ov o Y q.2 : ℝ) : ℂ) * H q.2) *
        Z lam o (add o H (s * q.1) Y q.2) ∂(unitInt.prod lam) =
        -(s * ∫ q : ℝ × (E × P), H q.2 * ((ov o Y q.2 : ℝ) : ℂ) *
          Z lam o (add o H (s * q.1) Y q.2) ∂(unitInt.prod lam)) := by
      rw [← integral_const_mul, ← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun q => by ring)
    rw [h5] at h2
    simp only [Phi, List.map_nil]
    linear_combination h2
  | cons b L ih =>
    intro H hH
    have hb := hL b List.mem_cons_self
    have hL' : ∀ c ∈ L, Ok c := fun c hc => hL c (List.mem_cons_of_mem _ hc)
    set g := lden f b.u with hgdef
    set ν' := lμ ν b.u with hν'
    have hg : Act ν' g := act_l hf b.u
    have hHp : ∀ p, Act lam fun X => H X * ((ex o b.s (b.x, p) X : ℝ) : ℂ) := fun p => hH.mul_ex ho hb.s0 hb.s1 _
    set C : ℝ := kf ν f ^ L.length * Real.exp (∫ X, ‖H X‖ ∂lam) with hC
    have hC0 : 0 ≤ C := by have := zero_le_one.trans (one_le_kf ν f); positivity
    -- the integrand
    set Ψ : P → ℝ × (E × P) → ℂ := fun p q => b.φ p * g p * (H q.2 * ((ex o b.s (b.x, p) q.2 : ℝ) : ℂ) *
      ((ov o Y q.2 : ℝ) : ℂ) * Phi lam o ν f (L.map (upd o q.2))
        (add o (fun X => H X * ((ex o b.s (b.x, p) X : ℝ) : ℂ)) (s * q.1) Y q.2)) with hΨ
    have hΨm : Measurable (Function.uncurry Ψ) := by
      have m1 : Measurable fun r : P × (ℝ × (E × P)) => ((ex o b.s (b.x, r.1) r.2.2 : ℝ) : ℂ) :=
        measurable_ex ho measurable_const (measurable_const.prodMk measurable_fst)
          (measurable_snd.comp measurable_snd)
      have m2 : Measurable fun r : P × (ℝ × (E × P)) => ((ov o Y r.2.2 : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp (measurable_ov ho measurable_const (measurable_snd.comp measurable_snd))
      have m3 := measurable_child (lam := lam) (ν := ν) ho hf.meas hL' (Θ := P × (ℝ × (E × P)))
        (H := fun r X => H X * ((ex o b.s (b.x, r.1) X : ℝ) : ℂ)) (h := fun _ X => ‖H X‖)
        ((hH.meas.comp measurable_snd).mul (measurable_ex ho measurable_const
          (measurable_const.prodMk (measurable_fst.comp measurable_fst)) measurable_snd))
        (fun _ => hH.int.norm) (fun r X => norm_mul_ex_le hb.s0 hb.s1 _ _)
        (s := fun r => s * r.2.1) (measurable_const.mul (measurable_fst.comp measurable_snd))
        (Y := fun _ => Y) (X := fun r => r.2.2) measurable_const (measurable_snd.comp measurable_snd)
      exact ((hb.meas.comp measurable_fst).mul (hg.meas.comp measurable_fst)).mul
        ((((hH.meas.comp (measurable_snd.comp measurable_snd)).mul m1).mul m2).mul m3)
    have hΨi : Integrable (Function.uncurry Ψ) (ν'.prod (unitInt.prod lam)) := by
      have i1 : Integrable (fun r : P × (ℝ × (E × P)) => ‖g r.1‖ * ((1 : ℝ) * (‖H r.2.2‖ * C)))
          (ν'.prod (unitInt.prod lam)) :=
        hg.int.norm.mul_prod ((integrable_const (1 : ℝ)).mul_prod (hH.int.norm.mul_const C))
      refine Integrable.mono' i1 hΨm.aestronglyMeasurable ?_
      have h2 : ∀ᵐ r ∂(ν'.prod (unitInt.prod lam)), r.2.1 ∈ Ioc (0 : ℝ) 1 :=
        (Measure.quasiMeasurePreserving_snd (μ := ν') (ν := unitInt.prod lam)).ae ae_unit_prod
      filter_upwards [h2] with r hr
      have h3 : s * r.2.1 ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg h0 hr.1.le, mul_le_one_aux h1 hr.1.le hr.2⟩
      have h4 : ‖Phi lam o ν f (L.map (upd o r.2.2))
          (add o (fun X => H X * ((ex o b.s (b.x, r.1) X : ℝ) : ℂ)) (s * r.2.1) Y r.2.2)‖ ≤ C := by
        have h5 := norm_Phi_le (lam := lam) (o := o) hf.int (ok_map_upd ho hL' r.2.2) hH.int.norm
          (H := add o (fun X => H X * ((ex o b.s (b.x, r.1) X : ℝ) : ℂ)) (s * r.2.1) Y r.2.2)
          fun X => (norm_add_le' h3.1 h3.2 _ _ _).trans (norm_mul_ex_le hb.s0 hb.s1 _ _)
        rwa [List.length_map] at h5
      rw [Function.uncurry_def]
      simp only [hΨ, norm_mul, one_mul]
      refine mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hb.norm _)) (mul_le_mul ?_ h4
        (norm_nonneg _) (norm_nonneg _)) (by positivity) (norm_nonneg _)
      exact (mul_le_of_le_one_right (by positivity) (norm_ov_le _ _)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_ex_le hb.s0 hb.s1 _ _))
    -- the first term
    have hA : Integrable (fun p => b.φ p * g p * Phi lam o ν f L
        (fun X => H X * ((ex o b.s (b.x, p) X : ℝ) : ℂ))) ν' := by
      have m1 := measurable_Phi (lam := lam) (ν := ν) ho hf.meas _ (L.map fun c => fun _ : P => c) rfl (by
        intro c hc
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
        exact mbody_const (hL' c' hc')) (K := fun p X => H X * ((ex o b.s (b.x, p) X : ℝ) : ℂ))
        (h := fun _ X => ‖H X‖) ((hH.meas.comp measurable_snd).mul (measurable_ex ho measurable_const
          (measurable_const.prodMk measurable_fst) measurable_snd)) (fun _ => hH.int.norm)
        fun p X => norm_mul_ex_le hb.s0 hb.s1 _ _
      simp only [List.map_map, Function.comp_def, List.map_id'] at m1
      refine Integrable.mono' (hg.int.norm.mul_const C) ((hb.meas.mul hg.meas).mul m1).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hb.norm _)) (norm_Phi_le hf.int hL' hH.int.norm
        fun X => norm_mul_ex_le hb.s0 hb.s1 _ _) (norm_nonneg _) (norm_nonneg _)
    have hstep : ∀ p, b.φ p * g p * Phi lam o ν f L (fun X => H X * ((ex o s Y X : ℝ) : ℂ) *
        ((ex o b.s (b.x, p) X : ℝ) : ℂ)) = b.φ p * g p * Phi lam o ν f L
          (fun X => H X * ((ex o b.s (b.x, p) X : ℝ) : ℂ)) - s * ∫ q, Ψ p q ∂(unitInt.prod lam) := by
      intro p
      have h2 : (fun X => H X * ((ex o s Y X : ℝ) : ℂ) * ((ex o b.s (b.x, p) X : ℝ) : ℂ)) =
          fun X => H X * ((ex o b.s (b.x, p) X : ℝ) : ℂ) * ((ex o s Y X : ℝ) : ℂ) := by funext X; ring
      rw [h2, ih hL' (hHp p)]
      simp only [hΨ]
      rw [integral_const_mul]
      ring
    have hswap : ∫ p, ∫ q, Ψ p q ∂(unitInt.prod lam) ∂ν' = ∫ q : ℝ × (E × P), H q.2 * ((ov o Y q.2 : ℝ) : ℂ) *
        Phi lam o ν f ((b :: L).map (upd o q.2)) (add o H (s * q.1) Y q.2) ∂(unitInt.prod lam) := by
      rw [integral_integral_swap hΨi]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      beta_reduce
      rw [List.map_cons, Phi, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have h3 : add o (fun X => H X * ((ex o b.s (b.x, p) X : ℝ) : ℂ)) (s * q.1) Y q.2 =
          fun X => add o H (s * q.1) Y q.2 X * ((ex o (upd o q.2 b).s ((upd o q.2 b).x, p) X : ℝ) : ℂ) := by
        funext X; simp only [add, upd]; ring
      simp only [hΨ, h3]
      simp only [upd]
      ring
    have hB : Integrable (fun p => (s : ℂ) * ∫ q, Ψ p q ∂(unitInt.prod lam)) ν' :=
      hΨi.integral_prod_left.const_mul _
    rw [Phi, Phi, ← hswap, ← integral_const_mul, ← integral_sub hA hB]
    exact integral_congr_ae (Eventually.of_forall hstep)

omit hsy in
lemma measurable_Phi_const (hf : Measurable f) {L : List (Body E P)} (hL : ∀ b ∈ L, Ok b) {Θ : Type}
    [MeasurableSpace Θ] {K : Θ → E × P → ℂ} {h : Θ → E × P → ℝ}
    (hK : Measurable fun q : Θ × (E × P) => K q.1 q.2) (hi : ∀ θ, Integrable (h θ) lam)
    (hKh : ∀ θ X, ‖K θ X‖ ≤ h θ X) : Measurable fun θ => Phi lam o ν f L (K θ) := by
  have m1 := measurable_Phi (lam := lam) (ν := ν) ho hf _ (L.map fun c => fun _ : Θ => c) rfl (by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact mbody_const (hL c' hc')) hK hi hKh
  simpa only [List.map_map, Function.comp_def, List.map_id'] using m1

omit hsy in
/-- The order of the bodies in a list does not matter. -/
theorem Phi_perm (hf : Act ν f) {L L' : List (Body E P)} (hp : L.Perm L') :
    (∀ b ∈ L, Ok b) → ∀ {H : E × P → ℂ}, Act lam H → Phi lam o ν f L H = Phi lam o ν f L' H := by
  induction hp with
  | nil => intro _ H _; rfl
  | cons b _ ih =>
    intro hL H hH
    have hb := hL b List.mem_cons_self
    rw [Phi, Phi]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [ih (fun c hc => hL c (List.mem_cons_of_mem _ hc)) (hH.mul_ex ho hb.s0 hb.s1 _)]
  | swap b c L =>
    intro hL H hH
    have hc := hL c List.mem_cons_self
    have hb := hL b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hL' : ∀ c ∈ L, Ok c := fun c hc => hL c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
    set gc := lden f c.u with hgcdef
    set νc := lμ ν c.u with hνc
    have hgc : Act νc gc := act_l hf c.u
    set gb := lden f b.u with hgbdef
    set νb := lμ ν b.u with hνb
    have hgb : Act νb gb := act_l hf b.u
    set C : ℝ := kf ν f ^ L.length * Real.exp (∫ X, ‖H X‖ ∂lam) with hC
    set Ψ : P → P → ℂ := fun p p' => c.φ p * gc p * (b.φ p' * gb p' * Phi lam o ν f L
      (fun X => H X * ((ex o c.s (c.x, p) X : ℝ) : ℂ) * ((ex o b.s (b.x, p') X : ℝ) : ℂ))) with hΨ
    have hle : ∀ r : P × P, ∀ X, ‖H X * ((ex o c.s (c.x, r.1) X : ℝ) : ℂ) *
        ((ex o b.s (b.x, r.2) X : ℝ) : ℂ)‖ ≤ ‖H X‖ := fun r X =>
      (norm_mul_ex_le hb.s0 hb.s1 (H := fun X => H X * ((ex o c.s (c.x, r.1) X : ℝ) : ℂ)) _ _).trans
        (norm_mul_ex_le hc.s0 hc.s1 _ _)
    have m1 := measurable_Phi_const (lam := lam) (ν := ν) (o := o) ho hf.meas hL' (Θ := P × P)
      (K := fun r X => H X * ((ex o c.s (c.x, r.1) X : ℝ) : ℂ) * ((ex o b.s (b.x, r.2) X : ℝ) : ℂ))
      (h := fun _ X => ‖H X‖) (((hH.meas.comp measurable_snd).mul (measurable_ex ho measurable_const
        (measurable_const.prodMk (measurable_fst.comp measurable_fst)) measurable_snd)).mul
          (measurable_ex ho measurable_const (measurable_const.prodMk (measurable_snd.comp measurable_fst))
            measurable_snd)) (fun _ => hH.int.norm) hle
    have hΨi : Integrable (Function.uncurry Ψ) (νc.prod νb) := by
      refine Integrable.mono' (hgc.int.norm.mul_prod (hgb.int.norm.mul_const C))
        (((hc.meas.comp measurable_fst).mul (hgc.meas.comp measurable_fst)).mul
          (((hb.meas.comp measurable_snd).mul (hgb.meas.comp measurable_snd)).mul m1)).aestronglyMeasurable
        (Eventually.of_forall fun r => ?_)
      rw [Function.uncurry_def]
      simp only [hΨ, norm_mul]
      exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hc.norm _))
        (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hb.norm _))
          (norm_Phi_le hf.int hL' hH.int.norm (hle r)) (norm_nonneg _) (norm_nonneg _))
        (by positivity) (norm_nonneg _)
    simp only [Phi]
    calc _ = ∫ p, ∫ p', Ψ p p' ∂νb ∂νc := by simp only [hΨ, integral_const_mul]; rfl
      _ = ∫ p', ∫ p, Ψ p p' ∂νc ∂νb := integral_integral_swap hΨi
      _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun p' => ?_)
        beta_reduce
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        have h3 : (fun X => H X * ((ex o c.s (c.x, p) X : ℝ) : ℂ) * ((ex o b.s (b.x, p') X : ℝ) : ℂ)) =
            fun X => H X * ((ex o b.s (b.x, p') X : ℝ) : ℂ) * ((ex o c.s (c.x, p) X : ℝ) : ℂ) := by
          funext X; ring
        simp only [hΨ, h3]
        ring
  | trans h1 _ ih1 ih2 =>
    intro hL H hH
    rw [ih1 hL hH, ih2 (fun b hb => hL b (h1.mem_iff.2 hb)) hH]

/-- **The child identity for the strength of the first body**, whose label is integrated or fixed. -/
theorem Phi_head (hf : Act ν f) {b : Body E P} (hb : Ok b) {L : List (Body E P)} (hL : ∀ c ∈ L, Ok c)
    {H : E × P → ℂ} (hH : Act lam H) :
    Phi lam o ν f (b :: L) H = (∫ p, b.φ p * lden f b.u p ∂(lμ ν b.u)) * Phi lam o ν f L H -
      b.s * ∫ q : ℝ × (E × P), H q.2 * Phi lam o ν f (hit o (b.s * q.1) q.2 b :: L.map (upd o q.2))
        (fun X => H X * ((ex o 1 q.2 X : ℝ) : ℂ)) ∂(unitInt.prod lam) := by
  set g := lden f b.u with hgdef
  set ν' := lμ ν b.u with hν'
  have hg : Act ν' g := act_l hf b.u
  set C : ℝ := kf ν f ^ L.length * Real.exp (∫ X, ‖H X‖ ∂lam) with hC
  have hC0 : 0 ≤ C := by have := zero_le_one.trans (one_le_kf ν f); positivity
  set Ψ : P → ℝ × (E × P) → ℂ := fun p q => b.φ p * g p * (H q.2 * ((ov o (b.x, p) q.2 : ℝ) : ℂ) *
    Phi lam o ν f (L.map (upd o q.2)) (add o H (b.s * q.1) (b.x, p) q.2)) with hΨ
  have hΨm : Measurable (Function.uncurry Ψ) := by
    have m2 : Measurable fun r : P × (ℝ × (E × P)) => ((ov o (b.x, r.1) r.2.2 : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (measurable_ov ho (measurable_const.prodMk measurable_fst)
        (measurable_snd.comp measurable_snd))
    have m3 := measurable_child (lam := lam) (ν := ν) ho hf.meas hL (Θ := P × (ℝ × (E × P)))
      (H := fun _ X => H X) (h := fun _ X => ‖H X‖) (hH.meas.comp measurable_snd)
      (fun _ => hH.int.norm) (fun _ _ => le_rfl)
      (s := fun r => b.s * r.2.1) (measurable_const.mul (measurable_fst.comp measurable_snd))
      (Y := fun r => (b.x, r.1)) (X := fun r => r.2.2) (measurable_const.prodMk measurable_fst)
      (measurable_snd.comp measurable_snd)
    exact ((hb.meas.comp measurable_fst).mul (hg.meas.comp measurable_fst)).mul
      (((hH.meas.comp (measurable_snd.comp measurable_snd)).mul m2).mul m3)
  have hΨi : Integrable (Function.uncurry Ψ) (ν'.prod (unitInt.prod lam)) := by
    have i1 : Integrable (fun r : P × (ℝ × (E × P)) => ‖g r.1‖ * ((1 : ℝ) * (‖H r.2.2‖ * C)))
        (ν'.prod (unitInt.prod lam)) :=
      hg.int.norm.mul_prod ((integrable_const (1 : ℝ)).mul_prod (hH.int.norm.mul_const C))
    refine Integrable.mono' i1 hΨm.aestronglyMeasurable ?_
    have h2 : ∀ᵐ r ∂(ν'.prod (unitInt.prod lam)), r.2.1 ∈ Ioc (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := ν') (ν := unitInt.prod lam)).ae ae_unit_prod
    filter_upwards [h2] with r hr
    have h3 : b.s * r.2.1 ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hb.s0 hr.1.le, mul_le_one_aux hb.s1 hr.1.le hr.2⟩
    have h4 : ‖Phi lam o ν f (L.map (upd o r.2.2)) (add o H (b.s * r.2.1) (b.x, r.1) r.2.2)‖ ≤ C := by
      have h5 := norm_Phi_le (lam := lam) (o := o) hf.int (ok_map_upd ho hL r.2.2) hH.int.norm
        (H := add o H (b.s * r.2.1) (b.x, r.1) r.2.2) fun X => norm_add_le' h3.1 h3.2 _ _ _
      rwa [List.length_map] at h5
    rw [Function.uncurry_def]
    simp only [hΨ, norm_mul, one_mul]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hb.norm _)) (mul_le_mul
      (mul_le_of_le_one_right (norm_nonneg _) (norm_ov_le _ _)) h4
      (norm_nonneg _) (norm_nonneg _)) (by positivity) (norm_nonneg _)
  have hA : Integrable (fun p => b.φ p * g p * Phi lam o ν f L H) ν' := by
    refine Integrable.mono' (hg.int.norm.mul_const ‖Phi lam o ν f L H‖)
      ((hb.meas.mul hg.meas).mul_const _).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hb.norm _)) (norm_nonneg _)
  have hB : Integrable (fun p => (b.s : ℂ) * ∫ q, Ψ p q ∂(unitInt.prod lam)) ν' :=
    hΨi.integral_prod_left.const_mul _
  have hstep : ∀ p, b.φ p * g p * Phi lam o ν f L (fun X => H X * ((ex o b.s (b.x, p) X : ℝ) : ℂ)) =
      b.φ p * g p * Phi lam o ν f L H - b.s * ∫ q, Ψ p q ∂(unitInt.prod lam) := by
    intro p
    rw [Phi_ex ho hsy hf hL hb.s0 hb.s1 (b.x, p) hH]
    simp only [hΨ]
    rw [integral_const_mul]
    ring
  have hswap : ∫ p, ∫ q, Ψ p q ∂(unitInt.prod lam) ∂ν' = ∫ q : ℝ × (E × P), H q.2 *
      Phi lam o ν f (hit o (b.s * q.1) q.2 b :: L.map (upd o q.2))
        (fun X => H X * ((ex o 1 q.2 X : ℝ) : ℂ)) ∂(unitInt.prod lam) := by
    rw [integral_integral_swap hΨi]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [Phi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have h3 : add o H (b.s * q.1) (b.x, p) q.2 = fun X => H X * ((ex o 1 q.2 X : ℝ) : ℂ) *
        ((ex o (hit o (b.s * q.1) q.2 b).s ((hit o (b.s * q.1) q.2 b).x, p) X : ℝ) : ℂ) := by
      funext X; simp only [add, hit]; ring
    simp only [hΨ, h3]
    simp only [hit]
    ring
  rw [Phi, ← hswap, ← integral_const_mul, ← integral_mul_const, ← integral_sub hA hB]
  exact integral_congr_ae (Eventually.of_forall hstep)

end Identities

/-! ## 8. Bodies with labels -/

section Factor

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {o : 𝒳 → 𝒳 → Prop}

/-- The factor between a body and a new particle: overlap required (`true`) or forbidden with the strength `s`
(`false`). -/
noncomputable def fac (o : 𝒳 → 𝒳 → Prop) (h : Bool) (s : ℝ) (Y X : 𝒳) : ℝ :=
  if h then ov o Y X else ex o s Y X

lemma fac_nonneg {h : Bool} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (Y X : 𝒳) : 0 ≤ fac o h s Y X := by
  rw [fac]; split_ifs
  · exact ov_nonneg _ _
  · exact ex_nonneg h0 h1 _ _

lemma fac_le_one {h : Bool} {s : ℝ} (h0 : 0 ≤ s) (Y X : 𝒳) : fac o h s Y X ≤ 1 := by
  rw [fac]; split_ifs
  · exact ov_le_one _ _
  · exact ex_le_one h0 _ _

lemma norm_fac_le {h : Bool} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (Y X : 𝒳) :
    ‖((fac o h s Y X : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fac_nonneg h0 h1 Y X)]; exact fac_le_one h0 Y X

lemma measurable_fac {Θ : Type*} [MeasurableSpace Θ] (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (h : Bool)
    {s : Θ → ℝ} (hs : Measurable s) {Y X : Θ → 𝒳} (hY : Measurable Y) (hX : Measurable X) :
    Measurable fun θ => ((fac o h (s θ) (Y θ) (X θ) : ℝ) : ℂ) := by
  cases h
  · simpa [fac] using measurable_ex ho hs hY hX
  · have h1 := Complex.measurable_ofReal.comp (measurable_ov ho hY hX)
    simpa [fac, Function.comp_def] using h1

/-- `fac` depends on the labels only through the overlap. -/
lemma fac_eq (h : Bool) (s : ℝ) (Y X : 𝒳) : ((fac o h s Y X : ℝ) : ℂ) =
    (if h then 0 else 1) + (if h then 1 else -(s : ℂ)) * ((ov o Y X : ℝ) : ℂ) := by
  cases h <;> simp [fac, ex, sub_eq_add_neg]

lemma fac_congr {𝒴 : Type*} {o' : 𝒴 → 𝒴 → Prop} {Y X : 𝒳} {Y' X' : 𝒴} (h : ov o Y X = ov o' Y' X') (b : Bool)
    (s : ℝ) : fac o b s Y X = fac o' b s Y' X' := by
  cases b <;> simp [fac, ex, h]

end Factor

/-- A gas of bodies with a position in `E` and a label in `P`, for example the size. -/
structure Model (E P : Type) where
  /-- The bodies at `X = (x, p)` and `Y = (y, p')` overlap or touch. -/
  o : E × P → E × P → Prop
  /-- Radius of a ball that contains the body. -/
  rad : P → ℝ
  /-- The labels of the bodies that are nearly equal to the reference body. -/
  main : Set P
  /-- Density of these labels. -/
  f₁ : P → ℂ
  /-- Density of the labels of all other bodies. -/
  f₂ : P → ℂ
  /-- Test functions of the label. -/
  test : Set (P → ℂ)

/-- Two bodies of nearly unit diameter whose overlap depends on their labels. -/
def Near {E : Type} [Dist E] (ε : ℝ) (x x' : E) : Prop := 1 - ε ≤ dist x x' ∧ dist x x' ≤ 1 + ε

section Hyp

variable {E P : Type} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace P]

/-- **The assumptions on the bodies.** -/
structure Model.Hyp (M : Model E P) (ν : Measure P) (ρ κ₀ ε G : ℝ) : Prop where
  ρ0 : 0 ≤ ρ
  κ1 : 1 ≤ κ₀
  ε0 : 0 ≤ ε
  ε1 : ε ≤ 1 / 10
  G0 : 0 ≤ G
  symm : ∀ X Y, M.o X Y → M.o Y X
  meas_o : MeasurableSet {p : (E × P) × (E × P) | M.o p.1 p.2}
  rad_nonneg : ∀ p, 0 ≤ M.rad p
  rad_meas : Measurable M.rad
  rad_main : ∀ p ∈ M.main, M.rad p ≤ 1
  /-- Bodies that overlap are not farther apart than the sum of their radii. -/
  range : ∀ x p x' p', M.o (x, p) (x', p') → dist x x' ≤ M.rad p + M.rad p'
  /-- Two main bodies overlap if their distance is less than `1 - ε`. -/
  core : ∀ p ∈ M.main, ∀ p' ∈ M.main, ∀ x x', dist x x' < 1 - ε → M.o (x, p) (x', p')
  /-- Two main bodies do not overlap if their distance is larger than `1 + ε`. -/
  shell : ∀ p ∈ M.main, ∀ p' ∈ M.main, ∀ x x', M.o (x, p) (x', p') → dist x x' ≤ 1 + ε
  act₁ : Act ν M.f₁
  main_meas : MeasurableSet M.main
  supp₁ : ∀ p, p ∉ M.main → M.f₁ p = 0
  act₂ : Act ν M.f₂
  supp₂ : ∀ p ∈ M.main, M.f₂ p = 0
  test_meas : ∀ φ ∈ M.test, Measurable φ
  test_norm : ∀ φ ∈ M.test, ∀ p, ‖φ p‖ ≤ 1
  test_one : (fun _ => 1) ∈ M.test
  test_mul : ∀ φ ∈ M.test, ∀ φ' ∈ M.test, (fun p => φ p * φ' p) ∈ M.test
  /-- Overlap with a given body that is not a main body, and its absence, are test functions of the label. -/
  test_ov : ∀ x X, X.2 ∉ M.main → (fun p => ((ov M.o (x, p) X : ℝ) : ℂ)) ∈ M.test
  test_no : ∀ x X, X.2 ∉ M.main → (fun p => 1 - ((ov M.o (x, p) X : ℝ) : ℂ)) ∈ M.test
  /-- **The total activity** of the main bodies is at most `ρ` in modulus. -/
  int_le : ‖∫ p, M.f₁ p ∂ν‖ ≤ ρ
  /-- **The cancellation between the labels** survives multiplication with a test function. -/
  test_int : ∀ φ ∈ M.test, ‖∫ p, φ p * M.f₁ p ∂ν‖ ≤ κ₀ * ρ
  /-- **The overlap** of two near bodies is a superposition of products of test functions, with a remainder that
  is small in the mean: for one fixed label its integral is at most `ρ`, and for no fixed label at most `ρ²`. -/
  split : ∀ x x', Near ε x x' → ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (φ φ' : ι → P → ℂ), (∀ i, φ i ∈ M.test) ∧
    (∀ i, φ' i ∈ M.test) ∧ ∑ i, ‖c i‖ ≤ G ∧
      (∀ p ∈ M.main, ∫ p', ‖((ov M.o (x, p) (x', p') : ℝ) : ℂ) - ∑ i, c i * φ i p * φ' i p'‖ * ‖M.f₁ p'‖ ∂ν ≤ ρ) ∧
      (∀ p' ∈ M.main, ∫ p, ‖((ov M.o (x, p) (x', p') : ℝ) : ℂ) - ∑ i, c i * φ i p * φ' i p'‖ * ‖M.f₁ p‖ ∂ν ≤ ρ) ∧
      ∫ r : P × P, ‖((ov M.o (x, r.1) (x', r.2) : ℝ) : ℂ) - ∑ i, c i * φ i r.1 * φ' i r.2‖ *
        (‖M.f₁ r.1‖ * ‖M.f₁ r.2‖) ∂(ν.prod ν) ≤ ρ ^ 2

variable {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G : ℝ}

lemma Model.Hyp.εh (h : M.Hyp ν ρ κ₀ ε G) : ε ≤ 1 / 2 := h.ε1.trans (by norm_num)

/-- A function of the label that behaves like a test function. -/
structure Good (M : Model E P) (ν : Measure P) (ρ κ₀ : ℝ) (φ : P → ℂ) : Prop where
  meas : Measurable φ
  norm : ∀ p, ‖φ p‖ ≤ 1
  int : ∀ g ∈ M.test, ‖∫ p, g p * (φ p * M.f₁ p) ∂ν‖ ≤ κ₀ * ρ

lemma Good.integrable (hM : M.Hyp ν ρ κ₀ ε G) {φ g : P → ℂ} (hm : Measurable φ) (hn : ∀ p, ‖φ p‖ ≤ 1)
    (hg : Measurable g) (hgn : ∀ p, ‖g p‖ ≤ 1) : Integrable (fun p => g p * (φ p * M.f₁ p)) ν := by
  refine hM.act₁.int.mono (hg.mul (hm.mul hM.act₁.meas)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (hgn p)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hn p))

lemma good_test (hM : M.Hyp ν ρ κ₀ ε G) {φ : P → ℂ} (hφ : φ ∈ M.test) : Good M ν ρ κ₀ φ := by
  refine ⟨hM.test_meas _ hφ, hM.test_norm _ hφ, fun g hg => ?_⟩
  simpa only [mul_assoc] using hM.test_int _ (hM.test_mul g hg φ hφ)

lemma good_one (hM : M.Hyp ν ρ κ₀ ε G) : Good M ν ρ κ₀ fun _ => 1 := good_test hM hM.test_one

lemma Good.mul_test (hM : M.Hyp ν ρ κ₀ ε G) {φ g : P → ℂ} (hφ : Good M ν ρ κ₀ φ) (hg : g ∈ M.test) :
    Good M ν ρ κ₀ fun p => φ p * g p := by
  refine ⟨hφ.meas.mul (hM.test_meas _ hg), fun p => ?_, fun g' hg' => ?_⟩
  · rw [norm_mul]; exact mul_le_one_aux (hφ.norm p) (norm_nonneg _) (hM.test_norm _ hg p)
  · refine le_of_eq_of_le (congrArg _ (integral_congr_ae (Eventually.of_forall fun p => ?_)))
      (hφ.int _ (hM.test_mul g' hg' g hg))
    beta_reduce; ring

lemma Good.mul_ex (hM : M.Hyp ν ρ κ₀ ε G) {φ : P → ℂ} (hφ : Good M ν ρ κ₀ φ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (x : E) {X : E × P} (hX : X.2 ∉ M.main) : Good M ν ρ κ₀ fun p => φ p * ((ex M.o s (x, p) X : ℝ) : ℂ) := by
  have hno := hM.test_no x X hX
  refine ⟨hφ.meas.mul (measurable_ex hM.meas_o measurable_const (measurable_const.prodMk measurable_id)
    measurable_const), fun p => ?_, fun g hg => ?_⟩
  · rw [norm_mul]; exact mul_le_one_aux (hφ.norm p) (norm_nonneg _) (norm_ex_le h0 h1 _ _)
  · have h2 := hφ.int g hg
    have h3 := (hφ.mul_test hM hno).int g hg
    have i2 := Good.integrable hM hφ.meas hφ.norm (hM.test_meas _ hg) (hM.test_norm _ hg)
    have i3 := Good.integrable hM (hφ.mul_test hM hno).meas (hφ.mul_test hM hno).norm (hM.test_meas _ hg)
      (hM.test_norm _ hg)
    have h4 : ∫ p, g p * (φ p * ((ex M.o s (x, p) X : ℝ) : ℂ) * M.f₁ p) ∂ν =
        (1 - s : ℂ) * ∫ p, g p * (φ p * M.f₁ p) ∂ν +
          s * ∫ p, g p * (φ p * (1 - ((ov M.o (x, p) X : ℝ) : ℂ)) * M.f₁ p) ∂ν := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _) (i3.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [ex]; push_cast; ring
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h5 : ‖(1 - s : ℂ)‖ = 1 - s := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    have h6 : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    rw [h5, h6]
    calc (1 - s) * _ + s * _ ≤ (1 - s) * (κ₀ * ρ) + s * (κ₀ * ρ) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (by linarith)) (mul_le_mul_of_nonneg_left h3 h0)
      _ = κ₀ * ρ := by ring

lemma Good.mul_fac (hM : M.Hyp ν ρ κ₀ ε G) {φ : P → ℂ} (hφ : Good M ν ρ κ₀ φ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (h : Bool) (x : E) {X : E × P} (hX : X.2 ∉ M.main) :
    Good M ν ρ κ₀ fun p => φ p * ((fac M.o h s (x, p) X : ℝ) : ℂ) := by
  cases h
  · simpa [fac] using hφ.mul_ex hM h0 h1 x hX
  · simpa [fac] using hφ.mul_test hM (hM.test_ov x X hX)

/-- The function is constant on the main labels. -/
def Plain (M : Model E P) (φ : P → ℂ) : Prop := ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ p ∈ M.main, φ p = c

open Classical in
/-- The price for a test function: `1` for a constant, `κ₀` otherwise. -/
noncomputable def cst (M : Model E P) (κ₀ : ℝ) (φ : P → ℂ) : ℝ := if Plain M φ then 1 else κ₀

lemma cst_of_plain {φ : P → ℂ} (h : Plain M φ) : cst M κ₀ φ = 1 := by classical exact ite_eq_left h

lemma plain_one : Plain M fun _ => 1 := ⟨1, by simp, fun _ _ => rfl⟩

lemma one_le_cst (hκ : 1 ≤ κ₀) (φ : P → ℂ) : 1 ≤ cst M κ₀ φ := by
  classical
  rw [cst]; split_ifs <;> linarith

lemma cst_le (hκ : 1 ≤ κ₀) (φ : P → ℂ) : cst M κ₀ φ ≤ κ₀ := by
  classical
  rw [cst]; split_ifs <;> linarith

/-- The integral of a test function with its price. -/
lemma Good.int_le (hM : M.Hyp ν ρ κ₀ ε G) {φ : P → ℂ} (hφ : Good M ν ρ κ₀ φ) :
    ‖∫ p, φ p * M.f₁ p ∂ν‖ ≤ cst M κ₀ φ * ρ := by
  classical
  rw [cst]
  split_ifs with h
  · obtain ⟨c, hc, h1⟩ := h
    have h2 : ∫ p, φ p * M.f₁ p ∂ν = c * ∫ p, M.f₁ p ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      beta_reduce
      by_cases hp : p ∈ M.main
      · rw [h1 p hp]
      · rw [hM.supp₁ p hp, mul_zero, mul_zero]
    rw [h2, norm_mul]
    exact mul_le_mul hc hM.int_le (norm_nonneg _) zero_le_one
  · simpa using hφ.int _ hM.test_one

/-- Away from contact the overlap of main bodies does not depend on their labels. -/
lemma ov_eq_near1 (hM : M.Hyp ν ρ κ₀ ε G) {x x' : E} (hn : ¬ Near ε x x') {p p' : P} (hp : p ∈ M.main)
    (hp' : p' ∈ M.main) : ov M.o (x, p) (x', p') = ov near1 x x' := by
  have hε := hM.ε0
  rcases lt_or_ge (dist x x') (1 - ε) with h | h
  · rw [ov_of (hM.core p hp p' hp' x x' h), ov_of]
    rw [near1]; linarith
  · have h1 : 1 + ε < dist x x' := by
      by_contra h2
      exact hn ⟨h, not_lt.1 h2⟩
    rw [ov_of_not fun h2 => absurd (hM.shell p hp p' hp' x x' h2) (not_le.2 h1), ov_of_not]
    intro h2; rw [near1] at h2; linarith

/-- Multiplication with a factor that is constant on the main labels does not raise the price. -/
lemma cst_mul_const {φ : P → ℂ} (hκ : 1 ≤ κ₀) {g : P → ℂ} {c : ℂ} (hc : ‖c‖ ≤ 1) (hg : ∀ p ∈ M.main, g p = c) :
    cst M κ₀ (fun p => φ p * g p) ≤ cst M κ₀ φ := by
  classical
  by_cases h : Plain M φ
  · have h1 : Plain M fun p => φ p * g p := by
      obtain ⟨c', hc', h2⟩ := h
      refine ⟨c' * c, ?_, fun p hp => by beta_reduce; rw [h2 p hp, hg p hp]⟩
      rw [norm_mul]; exact mul_le_one_aux hc' (norm_nonneg _) hc
    rw [cst_of_plain h1, cst_of_plain h]
  · have h2 : cst M κ₀ φ = κ₀ := ite_eq_right h
    rw [h2]; exact cst_le hκ _

end Hyp

/-! ## 9. A main body is inserted -/

section Insert

variable {E P : Type} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G : ℝ} {lam : Measure (E × P)} [SigmaFinite lam]

/-- The change of a body by a new particle `X`. -/
noncomputable def chg (o : E × P → E × P → Prop) (h : Bool) (X : E × P) (b : Body E P) : Body E P :=
  ⟨b.x, b.s, b.u, fun p => b.φ p * ((fac o h b.s (b.x, p) X : ℝ) : ℂ)⟩

lemma chg_false (o : E × P → E × P → Prop) (X : E × P) (b : Body E P) : chg o false X b = upd o X b := by
  simp [chg, upd, fac]

lemma chg_true (o : E × P → E × P → Prop) (X : E × P) (b : Body E P) : chg o true X b = hit o b.s X b := by
  simp [chg, hit, fac]

lemma Ok.chg (ho : MeasurableSet {p : (E × P) × (E × P) | M.o p.1 p.2}) {b : Body E P} (hb : Ok b) (h : Bool)
    (X : E × P) : Ok (chg M.o h X b) := by
  cases h
  · rw [chg_false]; exact hb.upd ho X
  · rw [chg_true]; exact hb.hit ho hb.s0 hb.s1 X

/-- A body of a list: strength between zero and one, and a good test function or a fixed main label. -/
structure Fine (M : Model E P) (ν : Measure P) (ρ κ₀ : ℝ) (b : Body E P) : Prop where
  s0 : 0 ≤ b.s
  s1 : b.s ≤ 1
  meas : Measurable b.φ
  norm : ∀ p, ‖b.φ p‖ ≤ 1
  good : b.u = none → Good M ν ρ κ₀ b.φ
  main : ∀ p, b.u = some p → p ∈ M.main

lemma Fine.ok {b : Body E P} (h : Fine M ν ρ κ₀ b) : Ok b := ⟨h.s0, h.s1, h.meas, h.norm⟩

/-- A main body whose label is integrated. -/
lemma fine_int {x : E} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {φ : P → ℂ} (h : Good M ν ρ κ₀ φ) :
    Fine M ν ρ κ₀ ⟨x, s, none, φ⟩ := ⟨h0, h1, h.meas, h.norm, fun _ => h, fun _ h => by simp at h⟩

/-- A change by a body that is not a main body. -/
lemma Fine.chg (hM : M.Hyp ν ρ κ₀ ε G) {b : Body E P} (hb : Fine M ν ρ κ₀ b) (h : Bool) {X : E × P}
    (hX : X.2 ∉ M.main) : Fine M ν ρ κ₀ (chg M.o h X b) := by
  have h1 := hb.ok.chg (M := M) hM.meas_o h X
  exact ⟨h1.s0, h1.s1, h1.meas, h1.norm, fun hu => (hb.good hu).mul_fac hM hb.s0 hb.s1 h b.x hX, hb.main⟩

/-- A body with an additional factor. -/
def Body.mul (b : Body E P) (g : P → ℂ) : Body E P := ⟨b.x, b.s, b.u, fun p => b.φ p * g p⟩

lemma Fine.mul (hM : M.Hyp ν ρ κ₀ ε G) {b : Body E P} (hb : Fine M ν ρ κ₀ b) {g : P → ℂ} (hg : g ∈ M.test) :
    Fine M ν ρ κ₀ (b.mul g) :=
  ⟨hb.s0, hb.s1, hb.meas.mul (hM.test_meas _ hg), fun p => by
    simp only [Body.mul]; rw [norm_mul]; exact mul_le_one_aux (hb.norm p) (norm_nonneg _) (hM.test_norm _ hg p),
    fun hu => (hb.good hu).mul_test hM hg, hb.main⟩

/-- The body with a fixed label. -/
def Body.fix (b : Body E P) (p : P) : Body E P := ⟨b.x, b.s, some p, fun _ => 1⟩

lemma Fine.fix {b : Body E P} (hb : Fine M ν ρ κ₀ b) {p : P} (hp : p ∈ M.main) : Fine M ν ρ κ₀ (b.fix p) :=
  ⟨hb.s0, hb.s1, measurable_const, fun _ => by simp [Body.fix], fun h => by simp [Body.fix] at h, fun p' h => by
    simp only [Body.fix, Option.some.injEq] at h; rwa [← h]⟩

/-- Almost all labels of a body are main labels, or have no weight. -/
lemma Fine.ae_main (hM : M.Hyp ν ρ κ₀ ε G) {b : Body E P} (hb : Fine M ν ρ κ₀ b) :
    ∀ᵐ p ∂(lμ ν b.u), p ∈ M.main ∨ lden M.f₁ b.u p = 0 := by
  have h1 := hb.main
  generalize b.u = u at h1 ⊢
  cases u with
  | none =>
    refine Eventually.of_forall fun p => ?_
    by_cases h : p ∈ M.main
    · exact Or.inl h
    · exact Or.inr (hM.supp₁ p h)
  | some p =>
    have h2 : ∀ᵐ p' ∂(Measure.dirac p), p' ∈ M.main := (ae_dirac_iff hM.main_meas).2 (h1 p rfl)
    exact h2.mono fun p' h => Or.inl h

/-- Position and strength. -/
def Body.pos (b : Body E P) : E × ℝ := (b.x, b.s)

/-- **The weight of a body**: `t` times the price of its test function, or `q` if its label is fixed. -/
noncomputable def bw (M : Model E P) (κ₀ t q : ℝ) (b : Body E P) : ℝ :=
  match b.u with
  | none => t * cst M κ₀ b.φ
  | some _ => q

/-- The largest weight of a body with any test function. -/
noncomputable def bwK (κ₀ t q : ℝ) (b : Body E P) : ℝ :=
  match b.u with
  | none => t * κ₀
  | some _ => q

variable {t q : ℝ}

lemma bw_none {b : Body E P} (h : b.u = none) : bw M κ₀ t q b = t * cst M κ₀ b.φ := by rw [bw, h]
lemma bw_some {b : Body E P} {p : P} (h : b.u = some p) : bw M κ₀ t q b = q := by rw [bw, h]
lemma bwK_none {b : Body E P} (h : b.u = none) : bwK κ₀ t q b = t * κ₀ := by rw [bwK, h]
lemma bwK_some {b : Body E P} {p : P} (h : b.u = some p) : bwK κ₀ t q b = q := by rw [bwK, h]

lemma bw_pos (hκ : 1 ≤ κ₀) (ht : 0 < t) (hq : 0 < q) (b : Body E P) : 0 < bw M κ₀ t q b := by
  cases h : b.u with
  | none => rw [bw_none h]; exact mul_pos ht (zero_lt_one.trans_le (one_le_cst hκ _))
  | some p => rw [bw_some h]; exact hq

lemma bwK_pos (hκ : 1 ≤ κ₀) (ht : 0 < t) (hq : 0 < q) (b : Body E P) : 0 < bwK κ₀ t q b := by
  cases h : b.u with
  | none => rw [bwK_none h]; exact mul_pos ht (zero_lt_one.trans_le hκ)
  | some p => rw [bwK_some h]; exact hq

lemma bw_le_bwK (hκ : 1 ≤ κ₀) (ht : 0 < t) (b : Body E P) : bw M κ₀ t q b ≤ bwK κ₀ t q b := by
  cases h : b.u with
  | none => rw [bw_none h, bwK_none h]; exact mul_le_mul_of_nonneg_left (cst_le hκ _) ht.le
  | some p => rw [bw_some h, bwK_some h]

/-- A change of the test function raises the weight at most by the factor `κ₀`. -/
lemma bw_change (hκ : 1 ≤ κ₀) (ht : 0 < t) (hq : 0 < q) {b b' : Body E P} (h : b'.u = b.u) :
    bw M κ₀ t q b' ≤ κ₀ * bw M κ₀ t q b := by
  have hκ0 : 0 < κ₀ := zero_lt_one.trans_le hκ
  cases hu : b.u with
  | none =>
    rw [bw_none hu, bw_none (h.trans hu)]
    calc t * cst M κ₀ b'.φ ≤ t * κ₀ := mul_le_mul_of_nonneg_left (cst_le hκ _) ht.le
      _ = κ₀ * (t * 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one_le_cst hκ _) ht.le) hκ0.le
  | some p => rw [bw_some hu, bw_some (h.trans hu)]; exact le_mul_of_one_le_left hq.le hκ

/-- A factor that is constant on the main labels does not raise the weight. -/
lemma bw_change_const (hκ : 1 ≤ κ₀) (ht : 0 < t) {b : Body E P} {g : P → ℂ} {c : ℂ} (hc : ‖c‖ ≤ 1)
    (hg : ∀ p ∈ M.main, g p = c) : bw M κ₀ t q (b.mul g) ≤ bw M κ₀ t q b := by
  cases hu : b.u with
  | none =>
    rw [bw_none hu, bw_none (b := b.mul g) hu]
    exact mul_le_mul_of_nonneg_left (cst_mul_const hκ hc hg) ht.le
  | some p => rw [bw_some hu, bw_some (b := b.mul g) hu]

/-- The weight of a list. -/
noncomputable def price (M : Model E P) (κ₀ t q : ℝ) (L : List (Body E P)) : ℝ := (L.map (bw M κ₀ t q)).prod

@[simp] lemma price_nil : price M κ₀ t q ([] : List (Body E P)) = 1 := rfl
@[simp] lemma price_cons (b : Body E P) (L : List (Body E P)) :
    price M κ₀ t q (b :: L) = bw M κ₀ t q b * price M κ₀ t q L := by simp [price]
lemma price_pos (hκ : 1 ≤ κ₀) (ht : 0 < t) (hq : 0 < q) (L : List (Body E P)) : 0 < price M κ₀ t q L := by
  induction L with
  | nil => simp
  | cons b L ih => rw [price_cons]; exact mul_pos (bw_pos hκ ht hq b) ih

lemma price_nonneg (hκ : 1 ≤ κ₀) (ht : 0 < t) (hq : 0 < q) (L : List (Body E P)) : 0 ≤ price M κ₀ t q L :=
  (price_pos hκ ht hq L).le

open Classical in
/-- The number of points of a list that are near to `x'`. -/
noncomputable def nn (ε : ℝ) (x' : E) (L : List E) : ℕ := L.countP fun x => decide (Near ε x x')

omit [MeasurableSpace E] in
@[simp] lemma nn_nil (x' : E) : nn ε x' [] = 0 := rfl
omit [MeasurableSpace E] in
lemma nn_cons_near {x x' : E} (h : Near ε x x') (L : List E) : nn ε x' (x :: L) = nn ε x' L + 1 := by
  classical
  exact List.countP_cons_of_pos (by simpa using h)
omit [MeasurableSpace E] in
lemma nn_cons_far {x x' : E} (h : ¬ Near ε x x') (L : List E) : nn ε x' (x :: L) = nn ε x' L := by
  classical
  exact List.countP_cons_of_neg (by simpa using h)

/-- **The new main body** `N`, with its label integrated or fixed. The bodies `L₁` do not see it, the bodies `L₂`
do: the factors `o` or `1 - s o` between them and `N` are inserted under the averages over the labels. -/
noncomputable def Ins (M : Model E P) (lam : Measure (E × P)) (ν : Measure P) (H : E × P → ℂ) (N : Body E P)
    (L₁ : List (Body E P)) (L₂ : List (Bool × Body E P)) : ℂ :=
  ∫ p', N.φ p' * lden M.f₁ N.u p' * Phi lam M.o ν M.f₁ (L₁ ++ L₂.map fun c => chg M.o c.1 (N.x, p') c.2)
    (fun X => H X * ((ex M.o N.s (N.x, p') X : ℝ) : ℂ)) ∂(lμ ν N.u)

variable (hM : M.Hyp ν ρ κ₀ ε G)
include hM

/-- A change by a body that is not a main body. -/
lemma fine_map_chg {L₂ : List (Bool × Body E P)} (hL₂ : ∀ c ∈ L₂, Fine M ν ρ κ₀ c.2) {X : E × P}
    (hX : X.2 ∉ M.main) : ∀ b ∈ L₂.map (fun c => chg M.o c.1 X c.2), Fine M ν ρ κ₀ b := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  exact (hL₂ c hc).chg hM c.1 hX

lemma ok_map_chg {L₂ : List (Bool × Body E P)} (hL₂ : ∀ c ∈ L₂, Fine M ν ρ κ₀ c.2) (X : E × P) :
    ∀ b ∈ L₂.map (fun c => chg M.o c.1 X c.2), Ok b := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  exact (hL₂ c hc).ok.chg hM.meas_o c.1 X

end Insert

/-! ### Functions of the states of finitely many bodies -/

section StateFun

variable {E P : Type} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace P]
  {ν : Measure P} [SigmaFinite ν] {f : P → ℂ} {n : ℕ}

/-- **A function of the states of `n` bodies.** A function `W` of the labels is integrated with the test function
of every body, or evaluated at its fixed label. -/
noncomputable def Jl (ν : Measure P) (f : P → ℂ) {n : ℕ} (b : Fin n → Body E P) (W : (Fin n → P) → ℂ) : ℂ :=
  ∫ γ, (∏ i, (b i).φ (γ i) * lden f (b i).u (γ i)) * W γ ∂(Measure.pi fun i => lμ ν (b i).u)

/-- A bounded measurable function of the labels. -/
structure Ker {n : ℕ} (W : (Fin n → P) → ℂ) : Prop where
  meas : Measurable W
  bdd : ∃ C : ℝ, ∀ γ, ‖W γ‖ ≤ C

lemma Ker.mul {W W' : (Fin n → P) → ℂ} (h : Ker W) (h' : Ker W') : Ker fun γ => W γ * W' γ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.meas.mul h'.meas, C * C', fun γ => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC γ) (hC' γ) (norm_nonneg _) ((norm_nonneg _).trans (hC γ))

lemma measurable_wJ (hf : Act ν f) {b : Fin n → Body E P} (hb : ∀ i, Ok (b i)) :
    Measurable fun γ : Fin n → P => ∏ i, (b i).φ (γ i) * lden f (b i).u (γ i) :=
  Finset.measurable_fun_prod _ fun i _ => ((hb i).meas.comp (measurable_pi_apply i)).mul
    ((act_l hf (b i).u).meas.comp (measurable_pi_apply i))

lemma integrable_Jl (hf : Act ν f) {b : Fin n → Body E P} (hb : ∀ i, Ok (b i)) {W : (Fin n → P) → ℂ} (hW : Ker W) :
    Integrable (fun γ => (∏ i, (b i).φ (γ i) * lden f (b i).u (γ i)) * W γ)
      (Measure.pi fun i => lμ ν (b i).u) := by
  obtain ⟨C, hC⟩ := hW.bdd
  have h1 : Integrable (fun γ : Fin n → P => ∏ i, ‖lden f (b i).u (γ i)‖) (Measure.pi fun i => lμ ν (b i).u) :=
    Integrable.fintype_prod (f := fun i p => ‖lden f (b i).u p‖) fun i => (act_l hf (b i).u).int.norm
  refine Integrable.mono' (h1.mul_const C) ((measurable_wJ hf hb).mul hW.meas).aestronglyMeasurable
    (Eventually.of_forall fun γ => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_) (hC γ) (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((hb i).norm _)

lemma Jl_const_mul (b : Fin n → Body E P) (c : ℂ) (W : (Fin n → P) → ℂ) :
    Jl ν f b (fun γ => c * W γ) = c * Jl ν f b W := by
  rw [Jl, Jl, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun γ => by ring)

lemma Jl_add (hf : Act ν f) {b : Fin n → Body E P} (hb : ∀ i, Ok (b i)) {W W' : (Fin n → P) → ℂ} (hW : Ker W)
    (hW' : Ker W') : Jl ν f b (fun γ => W γ + W' γ) = Jl ν f b W + Jl ν f b W' := by
  rw [Jl, Jl, Jl, ← integral_add (integrable_Jl hf hb hW) (integrable_Jl hf hb hW')]
  exact integral_congr_ae (Eventually.of_forall fun γ => by ring)

lemma Jl_sum (hf : Act ν f) {b : Fin n → Body E P} (hb : ∀ i, Ok (b i)) {ι : Type*} (s : Finset ι)
    {W : ι → (Fin n → P) → ℂ} (hW : ∀ j ∈ s, Ker (W j)) :
    Jl ν f b (fun γ => ∑ j ∈ s, W j γ) = ∑ j ∈ s, Jl ν f b (W j) := by
  simp only [Jl]
  rw [← integral_finsetSum _ fun j hj => integrable_Jl hf hb (hW j hj)]
  exact integral_congr_ae (Eventually.of_forall fun γ => by beta_reduce; rw [Finset.mul_sum])

/-- A factor that depends on one label can be put into the test function of this body. -/
lemma Jl_mul (b : Fin n → Body E P) (i : Fin n) (g : P → ℂ) (W : (Fin n → P) → ℂ) :
    Jl ν f b (fun γ => g (γ i) * W γ) = Jl ν f (Function.update b i ((b i).mul g)) W := by
  have h1 : ∀ j, (Function.update b i ((b i).mul g) j).u = (b j).u := fun j => by
    by_cases h : j = i
    · subst h; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne h]
  simp only [Jl, h1]
  refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
  beta_reduce
  have h2 : ∏ j ∈ Finset.univ.erase i, (Function.update b i ((b i).mul g) j).φ (γ j) * lden f (b j).u (γ j) =
      ∏ j ∈ Finset.univ.erase i, (b j).φ (γ j) * lden f (b j).u (γ j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (Function.update b i ((b i).mul g) j).φ (γ j) *
      lden f (b j).u (γ j)) (Finset.mem_univ i), h2, Function.update_self]
  simp only [Body.mul]; ring

/-- The label of one body is integrated last. -/
lemma Jl_split (hf : Act ν f) {b : Fin (n + 1) → Body E P} (hb : ∀ i, Ok (b i)) (i : Fin (n + 1))
    {W : (Fin (n + 1) → P) → ℂ} (hW : Ker W) :
    Jl ν f b W = ∫ p, (b i).φ p * lden f (b i).u p *
      Jl ν f (fun j => b (i.succAbove j)) (fun γ => W (Fin.insertNth (α := fun _ => P) i p γ)) ∂(lμ ν (b i).u) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun j => lμ ν (b j).u) i).symm
  have h1 := integrable_Jl hf hb hW
  have h2 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h1
  rw [Jl]
  refine (hmp.integral_comp' _).symm.trans ((integral_prod _ h2).trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [Jl, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
  show (∏ j, (b j).φ (Fin.insertNth (α := fun _ => P) i p γ j) * lden f (b j).u
    (Fin.insertNth (α := fun _ => P) i p γ j)) * W (Fin.insertNth (α := fun _ => P) i p γ) = _
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

lemma measurable_Jl (hf : Act ν f) {b : Fin n → Body E P} (hb : ∀ i, Ok (b i)) {Θ : Type*} [MeasurableSpace Θ]
    {W : Θ → (Fin n → P) → ℂ} (hW : Measurable fun q : Θ × (Fin n → P) => W q.1 q.2) :
    Measurable fun θ => Jl ν f b (W θ) := by
  have h1 : Measurable fun q : Θ × (Fin n → P) => (∏ i, (b i).φ (q.2 i) * lden f (b i).u (q.2 i)) * W q.1 q.2 :=
    ((measurable_wJ hf hb).comp measurable_snd).mul hW
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun i => lμ ν (b i).u)).measurable

lemma ok_fix (b : Body E P) (hb : Ok b) (p : P) : Ok (b.fix p) :=
  ⟨hb.s0, hb.s1, measurable_const, fun _ => by simp [Body.fix]⟩

/-- **Integrated labels.** With a test function in the state of the body `i`, the value is the integral of the values for
fixed labels of this body. The function `h` may depend on this label in another way than on the others. -/
lemma Jl_fix (hf : Act ν f) {b : Fin n → Body E P} (hb : ∀ i, Ok (b i)) (i : Fin n) {h : P → (Fin n → P) → ℂ}
    (hm : Measurable fun q : P × (Fin n → P) => h q.1 q.2) {C : ℝ} (hC : ∀ p γ, ‖h p γ‖ ≤ C) :
    Jl ν f b (fun γ => h (γ i) γ) = ∫ p, (b i).φ p * lden f (b i).u p *
      Jl ν f (Function.update b i ((b i).fix p)) (h p) ∂(lμ ν (b i).u) := by
  obtain _ | n := n
  · exact i.elim0
  have hm1 : Measurable fun γ : Fin (n + 1) → P => h (γ i) γ :=
    Measurable.comp (g := fun q : P × (Fin (n + 1) → P) => h q.1 q.2) (f := fun γ : Fin (n + 1) → P => (γ i, γ)) hm
      ((measurable_pi_apply i).prodMk measurable_id)
  have hW : Ker fun γ : Fin (n + 1) → P => h (γ i) γ := ⟨hm1, C, fun γ => hC _ γ⟩
  rw [Jl_split hf hb i hW]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  congr 1
  have hb' : ∀ j, Ok (Function.update b i ((b i).fix p) j) := fun j => by
    by_cases h : j = i
    · subst h; rw [Function.update_self]; exact ok_fix _ (hb j) p
    · rw [Function.update_of_ne h]; exact hb j
  have hWp : Ker (h p) := ⟨hm.comp measurable_prodMk_left, C, hC p⟩
  have e1 : (fun j => Function.update b i ((b i).fix p) (i.succAbove j)) = fun j => b (i.succAbove j) := by
    funext j; rw [Function.update_of_ne (Fin.succAbove_ne i j)]
  have hins : Measurable fun q : P × (Fin n → P) => Fin.insertNth (α := fun _ => P) i q.1 q.2 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => P) i).symm.measurable
  rw [Jl_split hf hb' i hWp, Function.update_self, e1]
  have h2 : Measurable fun p' : P => Jl ν f (fun j => b (i.succAbove j))
      (fun γ => h p (Fin.insertNth (α := fun _ => P) i p' γ)) :=
    measurable_Jl hf (fun j => hb _) (hWp.meas.comp hins)
  have h3 : Measurable fun p' : P => ((b i).fix p).φ p' * lden f ((b i).fix p).u p' *
      Jl ν f (fun j => b (i.succAbove j)) (fun γ => h p (Fin.insertNth (α := fun _ => P) i p' γ)) :=
    (((ok_fix _ (hb i) p).meas).mul (act_l hf _).meas).mul h2
  have h4 : lμ ν ((b i).fix p).u = Measure.dirac p := rfl
  rw [h4, integral_dirac' _ _ h3.stronglyMeasurable]
  simp only [Fin.insertNth_apply_same]
  show _ = (1 : ℂ) * 1 * _
  ring

end StateFun

section InsertBound

variable {E P : Type} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G : ℝ} {lam : Measure (E × P)} [SigmaFinite lam]

/-- The factor by which the weight grows with every near body. -/
noncomputable def Cn (κ₀ G : ℝ) : ℝ := 2 + G * κ₀

lemma one_le_Cn (hM : M.Hyp ν ρ κ₀ ε G) : 1 ≤ Cn κ₀ G := by
  have h1 := mul_nonneg hM.G0 (zero_le_one.trans hM.κ1)
  rw [Cn]; linarith

/-- **The remainder**, integrated over the labels that are not fixed. -/
lemma remainder_int (hM : M.Hyp ν ρ κ₀ ε G) {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (hqρ : q * ρ ≤ t) {N b : Body E P}
    (hN : Fine M ν ρ κ₀ N) (hb : Fine M ν ρ κ₀ b) (hu : b.u = none ∨ N.u = none) {r' : P × P → ℂ}
    (hr'm : Measurable r') (h1 : ∀ p ∈ M.main, ∫ p', ‖r' (p, p')‖ * ‖M.f₁ p'‖ ∂ν ≤ ρ)
    (h2 : ∀ p' ∈ M.main, ∫ p, ‖r' (p, p')‖ * ‖M.f₁ p‖ ∂ν ≤ ρ)
    (h3 : ∫ r : P × P, ‖r' r‖ * (‖M.f₁ r.1‖ * ‖M.f₁ r.2‖) ∂(ν.prod ν) ≤ ρ ^ 2) :
    q * q * ∫ r : P × P, ‖r' r‖ * (‖lden M.f₁ b.u r.1‖ * ‖lden M.f₁ N.u r.2‖) ∂((lμ ν b.u).prod (lμ ν N.u)) ≤
      bwK κ₀ t q N * bw M κ₀ t q b := by
  have hκ := hM.κ1
  have hκ0 : 0 < κ₀ := zero_lt_one.trans_le hκ
  have hm₁ := hM.act₁.meas
  have hc := one_le_cst (M := M) hκ b.φ
  have ht1 : t ≤ t * cst M κ₀ b.φ := le_mul_of_one_le_right ht.le hc
  have ht2 : t ≤ t * κ₀ := le_mul_of_one_le_right ht.le hκ
  cases hbu : b.u with
  | none =>
    rw [bw_none hbu]
    cases hNu : N.u with
    | none =>
      rw [bwK_none hNu]
      calc _ ≤ q * q * ρ ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (q * ρ) * (q * ρ) := by ring
        _ ≤ t * t := mul_le_mul hqρ hqρ (mul_nonneg hq.le hM.ρ0) ht.le
        _ ≤ _ := mul_le_mul ht2 ht1 ht.le (ht.le.trans ht2)
    | some p' =>
      rw [bwK_some hNu]
      have hp' := hN.main p' hNu
      have h4 : ∫ r : P × P, ‖r' r‖ * (‖lden M.f₁ none r.1‖ * ‖lden M.f₁ (some p') r.2‖)
          ∂((lμ ν none).prod (lμ ν (some p'))) = ∫ p, ‖r' (p, p')‖ * ‖M.f₁ p‖ ∂ν := by
        show ∫ r : P × P, ‖r' r‖ * (‖M.f₁ r.1‖ * ‖(1 : ℂ)‖) ∂(ν.prod (Measure.dirac p')) = _
        have hmp : Measurable fun x : P => (x, p') := measurable_id.prodMk measurable_const
        rw [Measure.prod_dirac, integral_map hmp.aemeasurable]
        · simp
        · exact (hr'm.norm.mul ((hm₁.norm.comp measurable_fst).mul measurable_const)).aestronglyMeasurable
      rw [h4]
      calc _ ≤ q * q * ρ := mul_le_mul_of_nonneg_left (h2 p' hp') (by positivity)
        _ = q * (q * ρ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hqρ.trans ht1) hq.le
  | some p =>
    rw [bw_some hbu]
    have hNu : N.u = none := by
      rcases hu with h | h
      · rw [hbu] at h; exact absurd h (by simp)
      · exact h
    rw [hNu, bwK_none hNu]
    have hp := hb.main p hbu
    have h4 : ∫ r : P × P, ‖r' r‖ * (‖lden M.f₁ (some p) r.1‖ * ‖lden M.f₁ none r.2‖)
        ∂((lμ ν (some p)).prod (lμ ν none)) = ∫ p', ‖r' (p, p')‖ * ‖M.f₁ p'‖ ∂ν := by
      show ∫ r : P × P, ‖r' r‖ * (‖(1 : ℂ)‖ * ‖M.f₁ r.2‖) ∂((Measure.dirac p).prod ν) = _
      rw [Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable]
      · simp
      · exact (hr'm.norm.mul (measurable_const.mul (hm₁.norm.comp measurable_snd))).aestronglyMeasurable
    rw [h4]
    calc _ ≤ q * q * ρ := mul_le_mul_of_nonneg_left (h1 p hp) (by positivity)
      _ = (q * ρ) * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hqρ.trans ht2) hq.le

/-! ### The overlap factors are inserted one after the other -/

variable {n : ℕ}

/-- The weight of the states of `n` bodies, where the body `N` pays for any test function. -/
noncomputable def prN (M : Model E P) (κ₀ t q : ℝ) (N : Fin n) (b : Fin n → Body E P) : ℝ :=
  bwK κ₀ t q (b N) * ∏ i ∈ Finset.univ.erase N, bw M κ₀ t q (b i)

/-- The states with the fixed labels `p` of the body `i` and `p'` of the body `N`. -/
def fix2 (b : Fin n → Body E P) (i N : Fin n) (p p' : P) : Fin n → Body E P :=
  Function.update (Function.update b N ((b N).fix p')) i ((b i).fix p)

lemma fix2_other (b : Fin n → Body E P) {i N j : Fin n} (h1 : j ≠ i) (h2 : j ≠ N) (p p' : P) :
    fix2 b i N p p' j = b j := by
  rw [fix2, Function.update_of_ne h1, Function.update_of_ne h2]

lemma fix2_fst (b : Fin n → Body E P) (i N : Fin n) (p p' : P) : fix2 b i N p p' i = (b i).fix p := by
  rw [fix2, Function.update_self]

lemma fix2_snd (b : Fin n → Body E P) {i N : Fin n} (h : i ≠ N) (p p' : P) : fix2 b i N p p' N = (b N).fix p' := by
  rw [fix2, Function.update_of_ne h.symm, Function.update_self]

/-- **Two labels are fixed.** If the values for fixed main labels of two bodies are at most `A₂`, a factor `g` of
these two labels is integrated with respect to the total variation of the density. -/
lemma norm_Jl_two_le (hM : M.Hyp ν ρ κ₀ ε G) {i N : Fin n} (hne : i ≠ N) {W : (Fin n → P) → ℂ} (hW : Ker W)
    {b : Fin n → Body E P} (hb : ∀ j, Fine M ν ρ κ₀ (b j)) {g : P × P → ℂ} (hg : Measurable g) {B : ℝ}
    (hgB : ∀ r, ‖g r‖ ≤ B) {A₂ : ℝ} (hA : 0 ≤ A₂)
    (h2 : ∀ p ∈ M.main, ∀ p' ∈ M.main, ‖Jl ν M.f₁ (fix2 b i N p p') W‖ ≤ A₂) :
    ‖Jl ν M.f₁ b (fun γ => g (γ i, γ N) * W γ)‖ ≤ (∫ r : P × P, ‖g r‖ *
      (‖lden M.f₁ (b i).u r.1‖ * ‖lden M.f₁ (b N).u r.2‖) ∂((lμ ν (b i).u).prod (lμ ν (b N).u))) * A₂ := by
  have hf := hM.act₁
  have hbo : ∀ j, Ok (b j) := fun j => (hb j).ok
  obtain ⟨C, hC⟩ := hW.bdd
  have hB0 : ∀ r, 0 ≤ ‖g r‖ := fun r => norm_nonneg _
  have hd := act_l hf (b i).u
  have hd' := act_l hf (b N).u
  have hI : Integrable (fun r : P × P => ‖g r‖ * (‖lden M.f₁ (b i).u r.1‖ * ‖lden M.f₁ (b N).u r.2‖))
      ((lμ ν (b i).u).prod (lμ ν (b N).u)) := by
    refine Integrable.mono' ((hd.int.norm.mul_const B).mul_prod hd'.int.norm)
      ((hg.norm.mul ((hd.meas.norm.comp measurable_fst).mul
        (hd'.meas.norm.comp measurable_snd))).aestronglyMeasurable) (Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ B * (‖lden M.f₁ (b i).u r.1‖ * ‖lden M.f₁ (b N).u r.2‖) :=
          mul_le_mul_of_nonneg_right (hgB r) (by positivity)
      _ = _ := by ring
  have h3 : Jl ν M.f₁ b (fun γ => g (γ i, γ N) * W γ) = ∫ p', (b N).φ p' * lden M.f₁ (b N).u p' *
      Jl ν M.f₁ (Function.update b N ((b N).fix p')) (fun γ => g (γ i, p') * W γ) ∂(lμ ν (b N).u) :=
    Jl_fix hf hbo N (h := fun p' γ => g (γ i, p') * W γ)
      ((hg.comp (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)).mul
        (hW.meas.comp measurable_snd)) (C := B * C) fun p' γ => by
          rw [norm_mul]; exact mul_le_mul (hgB _) (hC γ) (norm_nonneg _) ((norm_nonneg _).trans (hgB (p', p')))
  have h4 : ∀ p', Jl ν M.f₁ (Function.update b N ((b N).fix p')) (fun γ => g (γ i, p') * W γ) =
      ∫ p, (b i).φ p * lden M.f₁ (b i).u p * (g (p, p') * Jl ν M.f₁ (fix2 b i N p p') W) ∂(lμ ν (b i).u) := by
    intro p'
    have hb' : ∀ j, Ok (Function.update b N ((b N).fix p') j) := fun j => by
      by_cases h : j = N
      · subst h; rw [Function.update_self]; exact ok_fix _ (hbo j) p'
      · rw [Function.update_of_ne h]; exact hbo j
    have h5 := Jl_fix hf hb' i (h := fun p γ => g (p, p') * W γ)
      ((hg.comp (measurable_fst.prodMk measurable_const)).mul (hW.meas.comp measurable_snd)) (C := B * C)
      fun p γ => by
        rw [norm_mul]; exact mul_le_mul (hgB _) (hC γ) (norm_nonneg _) ((norm_nonneg _).trans (hgB (p', p')))
    have h6 : Function.update b N ((b N).fix p') i = b i := Function.update_of_ne hne _ _
    rw [h6] at h5
    refine h5.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
    beta_reduce
    rw [Jl_const_mul]; rfl
  have h7 : ∀ᵐ p' ∂(lμ ν (b N).u), ‖(b N).φ p' * lden M.f₁ (b N).u p' *
      Jl ν M.f₁ (Function.update b N ((b N).fix p')) (fun γ => g (γ i, p') * W γ)‖ ≤
        (∫ p, ‖g (p, p')‖ * (‖lden M.f₁ (b i).u p‖ * ‖lden M.f₁ (b N).u p'‖) ∂(lμ ν (b i).u)) * A₂ := by
    filter_upwards [(hb N).ae_main hM, hI.prod_left_ae] with p' hp' hint
    rcases hp' with hp' | hp'
    swap
    · rw [hp', mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (integral_nonneg fun p => by positivity) hA
    have hgi : Integrable (fun p => ‖g (p, p')‖ * ‖lden M.f₁ (b i).u p‖) (lμ ν (b i).u) := by
      refine Integrable.mono' (hd.int.norm.const_mul B) ((hg.comp measurable_prodMk_right).norm.mul
        hd.meas.norm).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hgB _) (norm_nonneg _)
    have h8 : ‖∫ p, (b i).φ p * lden M.f₁ (b i).u p * (g (p, p') * Jl ν M.f₁ (fix2 b i N p p') W)
        ∂(lμ ν (b i).u)‖ ≤ ∫ p, ‖g (p, p')‖ * ‖lden M.f₁ (b i).u p‖ * A₂ ∂(lμ ν (b i).u) := by
      refine norm_integral_le_of_norm_le (hgi.mul_const _) ?_
      filter_upwards [(hb i).ae_main hM] with p hp
      rcases hp with hp | hp
      swap
      · rw [hp, mul_zero, zero_mul, norm_zero]; positivity
      rw [norm_mul, norm_mul, norm_mul]
      calc _ ≤ 1 * ‖lden M.f₁ (b i).u p‖ * (‖g (p, p')‖ * A₂) := by
            gcongr
            · exact (hb i).norm _
            · exact h2 p hp p' hp'
        _ = _ := by ring
    rw [h4 p', norm_mul, norm_mul]
    calc _ ≤ 1 * ‖lden M.f₁ (b N).u p'‖ * ∫ p, ‖g (p, p')‖ * ‖lden M.f₁ (b i).u p‖ * A₂ ∂(lμ ν (b i).u) := by
          gcongr
          exact (hb N).norm _
      _ = _ := by
          rw [one_mul, ← integral_const_mul, ← integral_mul_const]
          exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  rw [h3, integral_prod_symm _ hI, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hI.integral_prod_right.mul_const _) h7

lemma prN_nonneg {t q : ℝ} (hκ : 1 ≤ κ₀) (ht : 0 < t) (hq : 0 < q) (N : Fin n) (b : Fin n → Body E P) :
    0 ≤ prN M κ₀ t q N b :=
  mul_nonneg (bwK_pos hκ ht hq _).le (Finset.prod_nonneg fun _ _ => (bw_pos hκ ht hq _).le)

/-- The body `i` is singled out. -/
lemma prN_eq {t q : ℝ} {N i : Fin n} (h : i ≠ N) (b : Fin n → Body E P) : prN M κ₀ t q N b =
    bwK κ₀ t q (b N) * (bw M κ₀ t q (b i) * ∏ j ∈ (Finset.univ.erase N).erase i, bw M κ₀ t q (b j)) := by
  rw [prN, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩)]

lemma Ker.const (c : ℂ) : Ker fun _ : Fin n → P => c := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

lemma Ker.lab {W : (Fin n → P) → ℂ} (hW : Ker W) {g : P → ℂ} (hg : Measurable g) (hg1 : ∀ p, ‖g p‖ ≤ 1) (i : Fin n) :
    Ker fun γ => g (γ i) * W γ :=
  Ker.mul (W := fun γ => g (γ i)) ⟨hg.comp (measurable_pi_apply i), 1, fun _ => hg1 _⟩ hW

lemma Ker.lab2 {W : (Fin n → P) → ℂ} (hW : Ker W) {g : P × P → ℂ} (hg : Measurable g) {B : ℝ} (hgB : ∀ r, ‖g r‖ ≤ B)
    (i j : Fin n) : Ker fun γ => g (γ i, γ j) * W γ :=
  Ker.mul (W := fun γ => g (γ i, γ j)) ⟨hg.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)), B,
    fun _ => hgB _⟩ hW

/-- **One factor is inserted.** Suppose that `|J| ≤ Q 𝗏'(u_N) ∏ 𝗏(u_i)` for all states of bodies with given
positions, where the body `N` pays for any test function. A factor `o` or `1 - s o` between a near body `i` and `N`
raises the bound at most by the factor `2 + G κ₀`: the first two terms come from a constant and from the remainder,
the last one from the products of test functions. -/
lemma insert_one (hM : M.Hyp ν ρ κ₀ ε G) {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (hqρ : q * ρ ≤ t) {i N : Fin n}
    (hne : i ≠ N) {pos : Fin n → E × ℝ} (hn : Near ε (pos i).1 (pos N).1) (h : Bool) {W : (Fin n → P) → ℂ}
    (hW : Ker W) {Q : ℝ} (hQ : 0 ≤ Q)
    (hB : ∀ b : Fin n → Body E P, (∀ j, Fine M ν ρ κ₀ (b j)) → (∀ j, (b j).pos = pos j) →
      ‖Jl ν M.f₁ b W‖ ≤ Q * prN M κ₀ t q N b)
    {b : Fin n → Body E P} (hb : ∀ j, Fine M ν ρ κ₀ (b j)) (hp : ∀ j, (b j).pos = pos j) :
    ‖Jl ν M.f₁ b (fun γ => ((fac M.o h (pos i).2 ((pos i).1, γ i) ((pos N).1, γ N) : ℝ) : ℂ) * W γ)‖ ≤
      Cn κ₀ G * (Q * prN M κ₀ t q N b) := by
  classical
  have hκ := hM.κ1
  have hκ0 : 0 ≤ κ₀ := zero_le_one.trans hκ
  have hf := hM.act₁
  have hbo : ∀ j, Ok (b j) := fun j => (hb j).ok
  have hC1 := one_le_Cn hM
  set R := ∏ j ∈ (Finset.univ.erase N).erase i, bw M κ₀ t q (b j) with hR
  have hR0 : 0 ≤ R := Finset.prod_nonneg fun j _ => (bw_pos hκ ht hq _).le
  set T := Q * prN M κ₀ t q N b with hT
  have hT0 : 0 ≤ T := mul_nonneg hQ (prN_nonneg hκ ht hq N b)
  have hTe : T = Q * (bwK κ₀ t q (b N) * (bw M κ₀ t q (b i) * R)) := by rw [hT, prN_eq hne]
  have hs0 : 0 ≤ (pos i).2 := by rw [← hp i]; exact (hb i).s0
  have hs1 : (pos i).2 ≤ 1 := by rw [← hp i]; exact (hb i).s1
  -- two fixed labels
  have h2 : ∀ p ∈ M.main, ∀ p' ∈ M.main, ‖Jl ν M.f₁ (fix2 b i N p p') W‖ ≤ Q * (q * (q * R)) := by
    intro p hp' p' hp''
    refine (hB (fix2 b i N p p') (fun j => ?_) (fun j => ?_)).trans (le_of_eq ?_)
    · by_cases h1 : j = i
      · rw [h1, fix2_fst]; exact (hb i).fix hp'
      · by_cases h3 : j = N
        · rw [h3, fix2_snd b hne]; exact (hb N).fix hp''
        · rw [fix2_other b h1 h3]; exact hb j
    · rw [← hp j]
      by_cases h1 : j = i
      · rw [h1, fix2_fst]; rfl
      · by_cases h3 : j = N
        · rw [h3, fix2_snd b hne]; rfl
        · rw [fix2_other b h1 h3]
    · have h4 : ∏ j ∈ (Finset.univ.erase N).erase i, bw M κ₀ t q (fix2 b i N p p' j) = R :=
        Finset.prod_congr rfl fun j hj => by
          have h3 := Finset.mem_erase.1 hj
          rw [fix2_other b h3.1 (Finset.mem_erase.1 h3.2).1]
      rw [prN_eq hne, fix2_fst, fix2_snd b hne, bwK_some (b := (b N).fix p') rfl, bw_some (b := (b i).fix p) rfl, h4]
  have hA0 : 0 ≤ Q * (q * (q * R)) := by positivity
  have hfm : Measurable fun r : P × P => ((fac M.o h (pos i).2 ((pos i).1, r.1) ((pos N).1, r.2) : ℝ) : ℂ) :=
    measurable_fac hM.meas_o h measurable_const (measurable_const.prodMk measurable_fst)
      (measurable_const.prodMk measurable_snd)
  by_cases hu : (b i).u = none ∨ (b N).u = none
  swap
  · -- both labels are fixed: the factor is a number between zero and one
    push Not at hu
    obtain ⟨p, hbu⟩ := Option.ne_none_iff_exists'.1 hu.1
    obtain ⟨p', hNu⟩ := Option.ne_none_iff_exists'.1 hu.2
    refine (norm_Jl_two_le hM hne hW hb hfm (fun r => norm_fac_le hs0 hs1 _ _) hA0 h2).trans ?_
    have h4 : ∫ r : P × P, ‖((fac M.o h (pos i).2 ((pos i).1, r.1) ((pos N).1, r.2) : ℝ) : ℂ)‖ *
        (‖lden M.f₁ (b i).u r.1‖ * ‖lden M.f₁ (b N).u r.2‖) ∂((lμ ν (b i).u).prod (lμ ν (b N).u)) ≤ 1 := by
      rw [hbu, hNu]
      show ∫ r : P × P, ‖((fac M.o h (pos i).2 ((pos i).1, r.1) ((pos N).1, r.2) : ℝ) : ℂ)‖ *
        (‖(1 : ℂ)‖ * ‖(1 : ℂ)‖) ∂((Measure.dirac p).prod (Measure.dirac p')) ≤ 1
      refine (integral_mono_of_nonneg (Eventually.of_forall fun r => by positivity) (integrable_const (1 : ℝ))
        (Eventually.of_forall fun r => ?_)).trans (by simp)
      beta_reduce
      rw [norm_one, mul_one, mul_one]; exact norm_fac_le hs0 hs1 _ _
    have h5 : Q * (q * (q * R)) = T := by rw [hTe, bwK_some hNu, bw_some hbu]
    rw [h5]
    calc _ ≤ 1 * T := mul_le_mul_of_nonneg_right h4 hT0
      _ ≤ _ := mul_le_mul_of_nonneg_right hC1 hT0
  obtain ⟨ι, _, c, φs, φs', hφs, hφs', hc, hr1, hr2, hr3⟩ := hM.split (pos i).1 (pos N).1 hn
  set r' : P × P → ℂ := fun r => ((ov M.o ((pos i).1, r.1) ((pos N).1, r.2) : ℝ) : ℂ) -
    ∑ j, c j * φs j r.1 * φs' j r.2 with hr'
  have hr'm : Measurable r' := by
    refine (Complex.measurable_ofReal.comp (measurable_ov hM.meas_o (measurable_const.prodMk measurable_fst)
      (measurable_const.prodMk measurable_snd))).sub (Finset.measurable_fun_sum _ fun j _ => ?_)
    exact (measurable_const.mul ((hM.test_meas _ (hφs j)).comp measurable_fst)).mul
      ((hM.test_meas _ (hφs' j)).comp measurable_snd)
  have hr'b : ∀ r, ‖r' r‖ ≤ 1 + G := by
    intro r
    refine (norm_sub_le _ _).trans (add_le_add (norm_ov_le _ _) ((norm_sum_le _ _).trans
      (le_trans (Finset.sum_le_sum fun j _ => ?_) hc)))
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (hM.test_norm _ (hφs' j) _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hM.test_norm _ (hφs j) _))
  set α : ℂ := if h then 0 else 1 with hα
  set β : ℂ := if h then 1 else -((pos i).2 : ℂ) with hβ
  have hα1 : ‖α‖ ≤ 1 := by rw [hα]; split_ifs <;> simp
  have hβ1 : ‖β‖ ≤ 1 := by
    rw [hβ]; split_ifs
    · simp
    · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1
  -- the kernels of the terms
  have k1 : ∀ j, Ker fun γ => φs j (γ i) * (φs' j (γ N) * W γ) := fun j =>
    (hW.lab (hM.test_meas _ (hφs' j)) (hM.test_norm _ (hφs' j)) N).lab (hM.test_meas _ (hφs j))
      (hM.test_norm _ (hφs j)) i
  have k2 : Ker fun γ => r' (γ i, γ N) * W γ := hW.lab2 hr'm hr'b i N
  have k3 : ∀ j, Ker fun γ => β * c j * (φs j (γ i) * (φs' j (γ N) * W γ)) := fun j => (Ker.const _).mul (k1 j)
  have k4 : Ker fun γ => ∑ j, β * c j * (φs j (γ i) * (φs' j (γ N) * W γ)) := by
    choose C hC using fun j => (k3 j).bdd
    exact ⟨Finset.measurable_fun_sum _ fun j _ => (k3 j).meas, ∑ j, C j, fun γ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hC j γ)⟩
  have k5 : Ker fun γ => β * (r' (γ i, γ N) * W γ) := (Ker.const _).mul k2
  have k6 : Ker fun γ => ∑ j, β * c j * (φs j (γ i) * (φs' j (γ N) * W γ)) + β * (r' (γ i, γ N) * W γ) := by
    obtain ⟨C, hC⟩ := k4.bdd
    obtain ⟨C', hC'⟩ := k5.bdd
    exact ⟨k4.meas.add k5.meas, C + C', fun γ => (norm_add_le _ _).trans (add_le_add (hC γ) (hC' γ))⟩
  have hdec : Jl ν M.f₁ b (fun γ => ((fac M.o h (pos i).2 ((pos i).1, γ i) ((pos N).1, γ N) : ℝ) : ℂ) * W γ) =
      α * Jl ν M.f₁ b W + (∑ j, β * c j * Jl ν M.f₁ b (fun γ => φs j (γ i) * (φs' j (γ N) * W γ)) +
        β * Jl ν M.f₁ b fun γ => r' (γ i, γ N) * W γ) := by
    have e1 : (fun γ => ((fac M.o h (pos i).2 ((pos i).1, γ i) ((pos N).1, γ N) : ℝ) : ℂ) * W γ) = fun γ =>
        α * W γ + (∑ j, β * c j * (φs j (γ i) * (φs' j (γ N) * W γ)) + β * (r' (γ i, γ N) * W γ)) := by
      funext γ
      rw [fac_eq]
      have h4 : ((ov M.o ((pos i).1, γ i) ((pos N).1, γ N) : ℝ) : ℂ) =
          r' (γ i, γ N) + ∑ j, c j * φs j (γ i) * φs' j (γ N) := by
        simp only [hr']; ring
      have h5 : ∑ j, β * c j * (φs j (γ i) * (φs' j (γ N) * W γ)) =
          β * (∑ j, c j * φs j (γ i) * φs' j (γ N)) * W γ := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h4, ← hα, ← hβ, h5]; ring
    rw [e1, Jl_add hf hbo ((Ker.const α).mul hW) k6, Jl_add hf hbo k4 k5, Jl_const_mul, Jl_const_mul,
      Jl_sum hf hbo _ fun j _ => k3 j]
    congr 2
    exact Finset.sum_congr rfl fun j _ => Jl_const_mul _ _ _
  -- the three bounds
  have b0 : ‖Jl ν M.f₁ b W‖ ≤ T := hB b hb hp
  have b1 : ∀ j, ‖Jl ν M.f₁ b (fun γ => φs j (γ i) * (φs' j (γ N) * W γ))‖ ≤ κ₀ * T := fun j => by
    set b₁ := Function.update b i ((b i).mul (φs j)) with hb₁
    have e2 : b₁ N = b N := Function.update_of_ne hne.symm _ _
    rw [Jl_mul b i (φs j) (fun γ => φs' j (γ N) * W γ), ← hb₁, Jl_mul b₁ N (φs' j) W, e2]
    set b₂ := Function.update b₁ N ((b N).mul (φs' j)) with hb₂
    have eN : b₂ N = (b N).mul (φs' j) := Function.update_self _ _ _
    have ei : b₂ i = (b i).mul (φs j) := by rw [hb₂, Function.update_of_ne hne, hb₁, Function.update_self]
    have eo : ∀ l, l ≠ i → l ≠ N → b₂ l = b l := fun l h1 h3 => by
      rw [hb₂, Function.update_of_ne h3, hb₁, Function.update_of_ne h1]
    refine (hB b₂ (fun l => ?_) (fun l => ?_)).trans ?_
    · by_cases h1 : l = i
      · rw [h1, ei]; exact (hb i).mul hM (hφs j)
      · by_cases h3 : l = N
        · rw [h3, eN]; exact (hb N).mul hM (hφs' j)
        · rw [eo l h1 h3]; exact hb l
    · rw [← hp l]
      by_cases h1 : l = i
      · rw [h1, ei]; rfl
      · by_cases h3 : l = N
        · rw [h3, eN]; rfl
        · rw [eo l h1 h3]
    · have h4 : ∏ l ∈ (Finset.univ.erase N).erase i, bw M κ₀ t q (b₂ l) = R :=
        Finset.prod_congr rfl fun l hl => by
          have h3 := Finset.mem_erase.1 hl
          rw [eo l h3.1 (Finset.mem_erase.1 h3.2).1]
      have h6 : bwK κ₀ t q ((b N).mul (φs' j)) = bwK κ₀ t q (b N) := rfl
      have h7 := bw_change (M := M) hκ ht hq (b := b i) (b' := (b i).mul (φs j)) rfl
      have h8 := (bwK_pos hκ ht hq (b N)).le
      rw [prN_eq hne, eN, ei, h4, h6, hTe]
      calc _ ≤ Q * (bwK κ₀ t q (b N) * (κ₀ * bw M κ₀ t q (b i) * R)) := by gcongr
        _ = _ := by ring
  have b2 : ‖Jl ν M.f₁ b fun γ => r' (γ i, γ N) * W γ‖ ≤ T := by
    refine (norm_Jl_two_le hM hne hW hb hr'm hr'b hA0 h2).trans ?_
    have h7 := remainder_int hM ht hq hqρ (hb N) (hb i) hu hr'm hr1 hr2 hr3
    rw [hTe]
    calc _ = Q * R * (q * q * ∫ r : P × P, ‖r' r‖ * (‖lden M.f₁ (b i).u r.1‖ * ‖lden M.f₁ (b N).u r.2‖)
          ∂((lμ ν (b i).u).prod (lμ ν (b N).u))) := by ring
      _ ≤ Q * R * (bwK κ₀ t q (b N) * bw M κ₀ t q (b i)) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by ring
  rw [hdec]
  calc _ ≤ 1 * T + (∑ j, 1 * ‖c j‖ * (κ₀ * T) + 1 * T) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) ?_)))
        · rw [norm_mul]; exact mul_le_mul hα1 b0 (norm_nonneg _) zero_le_one
        · rw [norm_mul, norm_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hβ1 (norm_nonneg _)) (b1 j) (norm_nonneg _) (by positivity)
        · rw [norm_mul]; exact mul_le_mul hβ1 b2 (norm_nonneg _) zero_le_one
    _ = (2 + (∑ j, ‖c j‖) * κ₀) * T := by
        have h9 : ∀ j, 1 * ‖c j‖ * (κ₀ * T) = ‖c j‖ * (κ₀ * T) := fun j => by ring
        simp only [h9]
        rw [← Finset.sum_mul]; ring
    _ ≤ Cn κ₀ G * T := by
        refine mul_le_mul_of_nonneg_right ?_ hT0
        have := mul_le_mul_of_nonneg_right hc hκ0
        rw [Cn]; linarith

/-- The factors between the body `N` and the bodies in `A`. -/
noncomputable def facs (o : E × P → E × P → Prop) (h : Fin n → Bool) (pos : Fin n → E × ℝ) (N : Fin n)
    (A : Finset (Fin n)) (γ : Fin n → P) : ℂ :=
  ∏ i ∈ A, ((fac o (h i) (pos i).2 ((pos i).1, γ i) ((pos N).1, γ N) : ℝ) : ℂ)

lemma ker_facs (ho : MeasurableSet {p : (E × P) × (E × P) | M.o p.1 p.2}) (h : Fin n → Bool) {pos : Fin n → E × ℝ}
    (hs : ∀ i, 0 ≤ (pos i).2 ∧ (pos i).2 ≤ 1) (N : Fin n) (A : Finset (Fin n)) : Ker (facs M.o h pos N A) := by
  refine ⟨Finset.measurable_fun_prod _ fun i _ => measurable_fac ho (h i) measurable_const
    (measurable_const.prodMk (measurable_pi_apply i)) (measurable_const.prodMk (measurable_pi_apply N)), 1, fun γ => ?_⟩
  rw [facs, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_fac_le (hs i).1 (hs i).2 _ _

/-- **The factors are inserted one after the other.** -/
theorem insert_factors (hM : M.Hyp ν ρ κ₀ ε G) {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (hqρ : q * ρ ≤ t) {N : Fin n}
    {pos : Fin n → E × ℝ} (h : Fin n → Bool) {W : (Fin n → P) → ℂ} (hW : Ker W) {Q : ℝ} (hQ : 0 ≤ Q)
    (hB : ∀ b : Fin n → Body E P, (∀ j, Fine M ν ρ κ₀ (b j)) → (∀ j, (b j).pos = pos j) →
      ‖Jl ν M.f₁ b W‖ ≤ Q * prN M κ₀ t q N b) (A : Finset (Fin n)) :
    (∀ i ∈ A, i ≠ N ∧ Near ε (pos i).1 (pos N).1) → ∀ b : Fin n → Body E P, (∀ j, Fine M ν ρ κ₀ (b j)) →
      (∀ j, (b j).pos = pos j) → ‖Jl ν M.f₁ b (fun γ => facs M.o h pos N A γ * W γ)‖ ≤
        Cn κ₀ G ^ A.card * (Q * prN M κ₀ t q N b) := by
  classical
  have hC0 : 0 ≤ Cn κ₀ G := zero_le_one.trans (one_le_Cn hM)
  induction A using Finset.induction_on with
  | empty =>
    intro _ b hb hp
    simp only [facs, Finset.prod_empty, one_mul, Finset.card_empty, pow_zero]
    exact hB b hb hp
  | insert i A hi ih =>
    intro hA b hb hp
    have hs : ∀ j, 0 ≤ (pos j).2 ∧ (pos j).2 ≤ 1 := fun j => by rw [← hp j]; exact ⟨(hb j).s0, (hb j).s1⟩
    have h1 := hA i (Finset.mem_insert_self i A)
    have h2 := ih fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have h3 := insert_one hM ht hq hqρ h1.1 h1.2 (h i) ((ker_facs hM.meas_o h hs N A).mul hW)
      (Q := Cn κ₀ G ^ A.card * Q) (by positivity) (fun b' hb' hp' => by rw [mul_assoc]; exact h2 b' hb' hp') hb hp
    have h4 : (fun γ => facs M.o h pos N (insert i A) γ * W γ) = fun γ =>
        ((fac M.o (h i) (pos i).2 ((pos i).1, γ i) ((pos N).1, γ N) : ℝ) : ℂ) * (facs M.o h pos N A γ * W γ) := by
      funext γ; rw [facs, Finset.prod_insert hi, facs]; ring
    rw [h4, Finset.card_insert_of_notMem hi]
    refine h3.trans (le_of_eq ?_)
    rw [pow_succ]; ring

/-- **The overlap factors as bounded multipliers.** Let `|J| ≤ Q ∏ 𝗏(u_i)` for all states of `n` bodies with given positions. Then the function
obtained from `J` by inserting the factors `o` or `1 - s o` between the body `N` and a set `A` of near bodies under
the integrals over the labels is at most `κ₀ (2 + G κ₀)^|A| Q ∏ 𝗏(u_i)`. -/
theorem insert_le (hM : M.Hyp ν ρ κ₀ ε G) {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (hqρ : q * ρ ≤ t) {N : Fin n}
    {pos : Fin n → E × ℝ} (h : Fin n → Bool) {W : (Fin n → P) → ℂ} (hW : Ker W) {Q : ℝ} (hQ : 0 ≤ Q)
    (hB : ∀ b : Fin n → Body E P, (∀ j, Fine M ν ρ κ₀ (b j)) → (∀ j, (b j).pos = pos j) →
      ‖Jl ν M.f₁ b W‖ ≤ Q * ∏ i, bw M κ₀ t q (b i)) {A : Finset (Fin n)}
    (hA : ∀ i ∈ A, i ≠ N ∧ Near ε (pos i).1 (pos N).1) {b : Fin n → Body E P} (hb : ∀ j, Fine M ν ρ κ₀ (b j))
    (hp : ∀ j, (b j).pos = pos j) : ‖Jl ν M.f₁ b (fun γ => facs M.o h pos N A γ * W γ)‖ ≤
      κ₀ * Cn κ₀ G ^ A.card * (Q * ∏ i, bw M κ₀ t q (b i)) := by
  have hκ := hM.κ1
  have hκ0 : 0 ≤ κ₀ := zero_le_one.trans hκ
  have hC0 : 0 ≤ Cn κ₀ G := zero_le_one.trans (one_le_Cn hM)
  have hr : ∀ b' : Fin n → Body E P, 0 ≤ ∏ i ∈ Finset.univ.erase N, bw M κ₀ t q (b' i) := fun b' =>
    Finset.prod_nonneg fun _ _ => (bw_pos hκ ht hq _).le
  have h1 : ∀ b' : Fin n → Body E P, ∏ i, bw M κ₀ t q (b' i) ≤ prN M κ₀ t q N b' := fun b' => by
    rw [prN, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ N)]
    exact mul_le_mul_of_nonneg_right (bw_le_bwK hκ ht _) (hr b')
  have h2 : prN M κ₀ t q N b ≤ κ₀ * ∏ i, bw M κ₀ t q (b i) := by
    rw [prN, ← Finset.mul_prod_erase Finset.univ (fun i => bw M κ₀ t q (b i)) (Finset.mem_univ N), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hr b)
    cases hu : (b N).u with
    | none =>
      rw [bwK_none hu, bw_none hu]
      have := mul_le_mul_of_nonneg_left (one_le_cst (M := M) hκ (b N).φ) (mul_nonneg hκ0 ht.le)
      linarith
    | some p => rw [bwK_some hu, bw_some hu]; exact le_mul_of_one_le_left hq.le hκ
  refine (insert_factors hM ht hq hqρ h hW hQ (fun b' hb' hp' => (hB b' hb' hp').trans
    (mul_le_mul_of_nonneg_left (h1 b') hQ)) A hA b hb hp).trans ?_
  calc _ ≤ Cn κ₀ G ^ A.card * (Q * (κ₀ * ∏ i, bw M κ₀ t q (b i))) := by gcongr
    _ = _ := by ring

end InsertBound

section InsertGas

variable {E P : Type} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G : ℝ} {lam : Measure (E × P)} [SigmaFinite lam] {n : ℕ}

/-- The partition function of the gas in the presence of `n` bodies, as a function of their labels. -/
noncomputable def gasK (lam : Measure (E × P)) (o : E × P → E × P → Prop) (H : E × P → ℂ) (pos : Fin n → E × ℝ)
    (γ : Fin n → P) : ℂ :=
  Z lam o fun X => H X * ∏ i, ((ex o (pos i).2 ((pos i).1, γ i) X : ℝ) : ℂ)

lemma norm_prod_ex_le {o : E × P → E × P → Prop} {pos : Fin n → E × ℝ} (hs : ∀ i, 0 ≤ (pos i).2 ∧ (pos i).2 ≤ 1)
    (H : E × P → ℂ) (γ : Fin n → P) (X : E × P) :
    ‖H X * ∏ i, ((ex o (pos i).2 ((pos i).1, γ i) X : ℝ) : ℂ)‖ ≤ ‖H X‖ := by
  rw [norm_mul, norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => norm_ex_le (hs i).1 (hs i).2 _ _)

lemma ker_gasK (ho : MeasurableSet {p : (E × P) × (E × P) | M.o p.1 p.2}) {H : E × P → ℂ} (hH : Act lam H)
    {pos : Fin n → E × ℝ} (hs : ∀ i, 0 ≤ (pos i).2 ∧ (pos i).2 ≤ 1) : Ker (gasK lam M.o H pos) := by
  refine ⟨?_, Real.exp (∫ X, ‖H X‖ ∂lam), fun γ => norm_Z_le _ hH.int.norm fun X => norm_prod_ex_le hs H γ X⟩
  refine measurable_Z ho (K := fun (γ : Fin n → P) X => H X * ∏ i, ((ex M.o (pos i).2 ((pos i).1, γ i) X : ℝ) : ℂ))
    ((hH.meas.comp measurable_snd).mul (Finset.measurable_fun_prod _ fun i _ => ?_)) (h := fun _ X => ‖H X‖)
    (fun _ => hH.int.norm) fun γ X => norm_prod_ex_le hs H γ X
  exact measurable_ex ho measurable_const (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_fst))
    measurable_snd

/-- The first body is part of the gas. -/
lemma gasK_cons {o : E × P → E × P → Prop} (H : E × P → ℂ) (pos : Fin (n + 1) → E × ℝ) (p : P) (γ : Fin n → P) :
    gasK lam o H pos (Fin.insertNth (α := fun _ => P) 0 p γ) =
      gasK lam o (fun X => H X * ((ex o (pos 0).2 ((pos 0).1, p) X : ℝ) : ℂ)) (fun i => pos i.succ) γ := by
  have h1 : (fun X => H X * ∏ i, ((ex o (pos i).2 ((pos i).1, Fin.insertNth (α := fun _ => P) 0 p γ i) X : ℝ) : ℂ)) =
      fun X => H X * ((ex o (pos 0).2 ((pos 0).1, p) X : ℝ) : ℂ) *
        ∏ i : Fin n, ((ex o (pos i.succ).2 ((pos i.succ).1, γ i) X : ℝ) : ℂ) := by
    funext X
    rw [Fin.prod_univ_succ, ← mul_assoc]
    simp only [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
  rw [gasK, h1, gasK]

/-- `Phi` is a function of the states of its bodies. -/
lemma Phi_ofFn (ho : MeasurableSet {p : (E × P) × (E × P) | M.o p.1 p.2}) {f : P → ℂ} (hf : Act ν f) :
    ∀ {n : ℕ} (b : Fin n → Body E P), (∀ i, Ok (b i)) → ∀ {H : E × P → ℂ}, Act lam H →
      Phi lam M.o ν f (List.ofFn b) H = Jl ν f b (gasK lam M.o H fun i => (b i).pos) := by
  intro n
  induction n with
  | zero =>
    intro b _ H _
    have h1 : ∀ γ : Fin 0 → P, gasK lam M.o H (fun i => (b i).pos) γ = Z lam M.o H := fun γ => by simp [gasK]
    simp only [List.ofFn_zero, Phi, Jl, Finset.univ_eq_empty, Finset.prod_empty, one_mul, h1]
    rw [integral_const, measureReal_def, Measure.pi_univ]
    simp
  | succ n ih =>
    intro b hb H hH
    have hs : ∀ i, 0 ≤ (b i).pos.2 ∧ (b i).pos.2 ≤ 1 := fun i => ⟨(hb i).s0, (hb i).s1⟩
    rw [List.ofFn_succ, Phi, Jl_split hf hb 0 (ker_gasK ho hH hs)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [ih (fun i => b i.succ) (fun i => hb _) (hH.mul_ex ho (hb 0).s0 (hb 0).s1 _)]
    have h2 : (fun γ => gasK lam M.o H (fun i => (b i).pos) (Fin.insertNth (α := fun _ => P) 0 p γ)) =
        gasK lam M.o (fun X => H X * ((ex M.o (b 0).s ((b 0).x, p) X : ℝ) : ℂ)) fun i => (b i.succ).pos := by
      funext γ; exact gasK_cons H (fun i => (b i).pos) p γ
    rw [h2]
    simp only [Fin.succAbove_zero]

lemma prod_erase_zero {R : Type*} [CommMonoid R] (F : Fin (n + 1) → R) :
    ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), F j = ∏ i : Fin n, F i.succ := by
  rw [Fin.univ_succ, Finset.erase_cons, Finset.prod_map]; rfl

lemma nn_ofFn (x' : E) : ∀ {n : ℕ} (x : Fin n → E), nn ε x' (List.ofFn x) = by
    classical exact (Finset.univ.filter fun i => Near ε (x i) x').card := by
  classical
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [List.ofFn_succ, Fin.card_filter_univ_succ]
    split_ifs with h
    · rw [nn_cons_near h, ih]
    · rw [nn_cons_far h, ih]

lemma price_ofFn {t q : ℝ} (b : Fin n → Body E P) : price M κ₀ t q (List.ofFn b) = ∏ i, bw M κ₀ t q (b i) := by
  rw [price, List.map_ofFn, List.prod_ofFn]; rfl

/-- Only the main labels matter. -/
lemma Jl_congr_main (hM : M.Hyp ν ρ κ₀ ε G) {b : Fin n → Body E P} (hb : ∀ i, Fine M ν ρ κ₀ (b i))
    {W W' : (Fin n → P) → ℂ} (h : ∀ γ, (∀ i, γ i ∈ M.main) → W γ = W' γ) : Jl ν M.f₁ b W = Jl ν M.f₁ b W' := by
  have h1 : ∀ᵐ γ ∂(Measure.pi fun i => lμ ν (b i).u), ∀ i, γ i ∈ M.main ∨ lden M.f₁ (b i).u (γ i) = 0 :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (μ := fun i => lμ ν (b i).u) i).ae ((hb i).ae_main hM)
  refine integral_congr_ae ?_
  filter_upwards [h1] with γ hγ
  by_cases h2 : ∀ i, γ i ∈ M.main
  · rw [h γ h2]
  · push Not at h2
    obtain ⟨i, hi⟩ := h2
    have h3 : ∏ j, (b j).φ (γ j) * lden M.f₁ (b j).u (γ j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [(hγ i).resolve_left hi, mul_zero])
    rw [h3, zero_mul, zero_mul]

/-- The new body and the bodies of the list as one family of bodies. -/
lemma Ins_ofFn (hM : M.Hyp ν ρ κ₀ ε G) {H : E × P → ℂ} (hH : Act lam H) {b : Fin (n + 1) → Body E P}
    (hb : ∀ j, Fine M ν ρ κ₀ (b j)) (h : Fin (n + 1) → Bool) :
    Ins M lam ν H (b 0) [] (List.ofFn fun i : Fin n => (h i.succ, b i.succ)) = Jl ν M.f₁ b
      (fun γ => facs M.o h (fun j => (b j).pos) 0 (Finset.univ.erase 0) γ *
        gasK lam M.o H (fun j => (b j).pos) γ) := by
  have ho := hM.meas_o
  have hs : ∀ i, 0 ≤ (b i).pos.2 ∧ (b i).pos.2 ≤ 1 := fun i => ⟨(hb i).s0, (hb i).s1⟩
  rw [Jl_split hM.act₁ (fun j => (hb j).ok) 0 ((ker_facs ho h hs 0 _).mul (ker_gasK ho hH hs)), Ins]
  refine integral_congr_ae (Eventually.of_forall fun p' => ?_)
  beta_reduce
  have h3 : (List.ofFn fun i : Fin n => (h i.succ, b i.succ)).map (fun c => chg M.o c.1 ((b 0).x, p') c.2) =
      List.ofFn fun i : Fin n => chg M.o (h i.succ) ((b 0).x, p') (b i.succ) := by rw [List.map_ofFn]; rfl
  rw [List.nil_append, h3, Phi_ofFn ho hM.act₁ _ (fun i => (hb i.succ).ok.chg ho (h i.succ) ((b 0).x, p'))
    (hH.mul_ex ho (hb 0).s0 (hb 0).s1 _)]
  congr 1
  simp only [Fin.succAbove_zero]
  have h1 : ∀ γ : Fin n → P, facs M.o h (fun j => (b j).pos) 0 (Finset.univ.erase 0)
      (Fin.insertNth (α := fun _ => P) 0 p' γ) =
        ∏ i : Fin n, ((fac M.o (h i.succ) (b i.succ).s ((b i.succ).x, γ i) ((b 0).x, p') : ℝ) : ℂ) := fun γ => by
    rw [facs, prod_erase_zero]
    simp only [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ, Body.pos]
  have h2 : ∀ γ : Fin n → P, gasK lam M.o H (fun j => (b j).pos) (Fin.insertNth (α := fun _ => P) 0 p' γ) =
      gasK lam M.o (fun X => H X * ((ex M.o (b 0).s ((b 0).x, p') X : ℝ) : ℂ)) (fun i => (b i.succ).pos) γ :=
    fun γ => gasK_cons H (fun j => (b j).pos) p' γ
  simp only [h1, h2]
  have h4 : ∀ i : Fin n, (chg M.o (h i.succ) ((b 0).x, p') (b i.succ)).pos = (b i.succ).pos := fun _ => rfl
  have h5 : ∀ i : Fin n, (chg M.o (h i.succ) ((b 0).x, p') (b i.succ)).u = (b i.succ).u := fun _ => rfl
  simp only [Jl, h4, h5]
  refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
  beta_reduce
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [chg]
  ring

/-- **The sum over the label of a new main body**, from `insert_le`. Suppose that `Phi` is bounded by the weights
for all lists with given positions and strengths. Then the factors `o` or `1 - s o` between the new body and the
bodies of the list cost at most the factor `Cn` for every near body. This holds for integrated and for fixed
labels. -/
theorem ins_le (hM : M.Hyp ν ρ κ₀ ε G) {H : E × P → ℂ} (hH : Act lam H) {t q : ℝ} (ht : 0 < t) (hq : 0 < q)
    (hqρ : q * ρ ≤ t) {L₂ : List (Bool × Body E P)} (hL₂ : ∀ c ∈ L₂, Fine M ν ρ κ₀ c.2) {N : Body E P}
    (hN : Fine M ν ρ κ₀ N) {Q : ℝ} (hQ : 0 ≤ Q)
    (hB : ∀ N', Fine M ν ρ κ₀ N' → N'.pos = N.pos → ∀ L', (∀ b ∈ L', Fine M ν ρ κ₀ b) →
      L'.map Body.pos = (L₂.map fun c => c.2).map Body.pos →
        ‖Phi lam M.o ν M.f₁ (N' :: L') H‖ ≤ Q * bw M κ₀ t q N' * price M κ₀ t q L') :
    ‖Ins M lam ν H N [] L₂‖ ≤ Q * bwK κ₀ t q N * Cn κ₀ G ^ nn ε N.x (L₂.map fun c => c.2.x) *
      price M κ₀ t q (L₂.map fun c => c.2) := by
  classical
  obtain ⟨n, c, rfl⟩ : ∃ (n : ℕ) (c : Fin n → Bool × Body E P), L₂ = List.ofFn c :=
    ⟨L₂.length, L₂.get, (List.ofFn_get L₂).symm⟩
  have hκ := hM.κ1
  have ho := hM.meas_o
  have hc : ∀ i, Fine M ν ρ κ₀ (c i).2 := fun i => hL₂ _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  obtain ⟨b, hb0, hbs⟩ : ∃ b : Fin (n + 1) → Body E P, b 0 = N ∧ ∀ i : Fin n, b i.succ = (c i).2 :=
    ⟨Fin.cons N fun i => (c i).2, rfl, fun _ => rfl⟩
  obtain ⟨h, hhs⟩ : ∃ h : Fin (n + 1) → Bool, ∀ i : Fin n, h i.succ = (c i).1 :=
    ⟨Fin.cons false fun i => (c i).1, fun _ => rfl⟩
  have hce : c = fun i : Fin n => (h i.succ, b i.succ) := by funext i; rw [hhs, hbs]
  have hb : ∀ j, Fine M ν ρ κ₀ (b j) := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hb0]; exact hN
    · rw [hbs]; exact hc i
  set pos : Fin (n + 1) → E × ℝ := fun j => (b j).pos with hpos
  have hs : ∀ i, 0 ≤ (pos i).2 ∧ (pos i).2 ≤ 1 := fun i => ⟨(hb i).s0, (hb i).s1⟩
  set A := (Finset.univ.erase (0 : Fin (n + 1))).filter fun j => Near ε (pos j).1 (pos 0).1 with hA
  set A' := (Finset.univ.erase (0 : Fin (n + 1))).filter fun j => ¬ Near ε (pos j).1 (pos 0).1 with hA'
  have hcard : A.card = nn ε N.x ((List.ofFn c).map fun c => c.2.x) := by
    have h1 : ∀ F : Fin (n + 1) → ℕ, ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), F j = ∑ i : Fin n, F i.succ :=
      fun F => by rw [Fin.univ_succ, Finset.erase_cons, Finset.sum_map]; rfl
    rw [List.map_ofFn, nn_ofFn, hA, Finset.card_filter, h1, Finset.card_filter]
    simp only [hpos, Body.pos, hb0, hbs, Function.comp_def]
  -- the factors of the bodies that are not near are numbers
  set C : ℂ := ∏ j ∈ A', ((fac near1 (h j) (pos j).2 (pos j).1 (pos 0).1 : ℝ) : ℂ) with hC
  have hC1 : ‖C‖ ≤ 1 := by
    rw [hC, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => norm_fac_le (hs j).1 (hs j).2 _ _
  have hfar : Ins M lam ν H N [] (List.ofFn c) =
      C * Jl ν M.f₁ b fun γ => facs M.o h pos 0 A γ * gasK lam M.o H pos γ := by
    have h5 := Ins_ofFn hM hH hb h
    rw [← hce, hb0] at h5
    rw [h5, ← Jl_const_mul]
    refine Jl_congr_main hM hb fun γ hγ => ?_
    rw [facs, ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase 0) fun j => Near ε (pos j).1 (pos 0).1]
    have h2 : ∏ j ∈ A', ((fac M.o (h j) (pos j).2 ((pos j).1, γ j) ((pos 0).1, γ 0) : ℝ) : ℂ) = C :=
      Finset.prod_congr rfl fun j hj => by
        rw [fac_congr (ov_eq_near1 hM (Finset.mem_filter.1 hj).2 (hγ j) (hγ 0))]
    rw [h2, facs]; ring
  have hB' : ∀ b' : Fin (n + 1) → Body E P, (∀ j, Fine M ν ρ κ₀ (b' j)) → (∀ j, (b' j).pos = pos j) →
      ‖Jl ν M.f₁ b' (gasK lam M.o H pos)‖ ≤ Q * prN M κ₀ t q 0 b' := by
    intro b' hb' hp'
    have h1 := hB (b' 0) (hb' 0) (by rw [hp' 0, hpos]; beta_reduce; rw [hb0]) (List.ofFn fun i => b' i.succ) (fun d hd => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd; exact hb' _) (by
      rw [List.map_ofFn, List.map_ofFn, List.map_ofFn]
      congr 1; funext i
      simp only [Function.comp_def, hp', hpos, hbs])
    rw [← List.ofFn_succ, Phi_ofFn ho hM.act₁ b' (fun j => (hb' j).ok) hH, price_ofFn] at h1
    have h2 : (fun i => (b' i).pos) = pos := funext hp'
    rw [h2] at h1
    refine h1.trans ?_
    rw [prN, prod_erase_zero, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bw_le_bwK hκ ht _)
      (Finset.prod_nonneg fun _ _ => (bw_pos hκ ht hq _).le)) hQ
  have h3 := insert_factors hM ht hq hqρ h (ker_gasK ho hH hs) hQ hB' A (fun i hi =>
    ⟨Finset.ne_of_mem_erase (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩) b hb fun _ => rfl
  rw [hfar, norm_mul, ← hcard, List.map_ofFn, price_ofFn]
  refine (mul_le_of_le_one_left (norm_nonneg _) hC1).trans (h3.trans (le_of_eq ?_))
  have h4 : prN M κ₀ t q 0 b = bwK κ₀ t q N * ∏ i, bw M κ₀ t q (((fun c => c.2) ∘ c) i) := by
    rw [prN, prod_erase_zero, hb0]; simp only [hbs, Function.comp_def]
  rw [h4]; ring

/-- A factor that does not depend on the labels, for a body that is not near to any body of the list. -/
lemma Phi_chg_far (hM : M.Hyp ν ρ κ₀ ε G) {o' : E × P → E × P → Prop} {x' : E} {p' : P} (hp' : p' ∈ M.main) :
    ∀ (L₂ : List (Bool × Body E P)), (∀ c ∈ L₂, Fine M ν ρ κ₀ c.2) → (∀ c ∈ L₂, ¬ Near ε c.2.x x') →
      ∀ H : E × P → ℂ, Phi lam o' ν M.f₁ (L₂.map fun c => chg M.o c.1 (x', p') c.2) H =
        (((L₂.map fun c => fac near1 c.1 c.2.s c.2.x x').prod : ℝ) : ℂ) *
          Phi lam o' ν M.f₁ (L₂.map fun c => c.2) H := by
  intro L₂
  induction L₂ with
  | nil => intro _ _ H; simp
  | cons c L₂ ih =>
    intro hL hn H
    have hc := hL c List.mem_cons_self
    simp only [List.map_cons, Phi, List.prod_cons]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hc.ae_main hM] with p hp
    rw [ih (fun d hd => hL d (List.mem_cons_of_mem _ hd)) fun d hd => hn d (List.mem_cons_of_mem _ hd)]
    rcases hp with hp | hp
    · have h1 : fac M.o c.1 c.2.s (c.2.x, p) (x', p') = fac near1 c.1 c.2.s c.2.x x' :=
        fac_congr (ov_eq_near1 hM (hn c List.mem_cons_self) hp hp') _ _
      simp only [chg, h1]; push_cast; ring
    · have h1 : lden M.f₁ (chg M.o c.1 (x', p') c.2).u p = 0 := hp
      rw [h1, hp]; ring

end InsertGas

/-! ## 10. Geometry of the lists -/

section Geometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Volume of the ball of radius one: the volume in which a body of unit diameter excludes others. -/
noncomputable def vb (E : Type) [NormedAddCommGroup E] [MeasureSpace E] : ℝ := volume.real (ball (0 : E) 1)

/-- The dimension. -/
noncomputable def dm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℕ := Module.finrank ℝ E

lemma vb_pos : 0 < vb E := by
  rw [vb, measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

lemma volume_real_closedBall (x : E) {r : ℝ} (hr : 0 ≤ r) : volume.real (closedBall x r) = r ^ dm E * vb E := by
  rw [Measure.addHaar_real_closedBall _ _ hr, dm, vb]

lemma volume_real_ball (x : E) {r : ℝ} (hr : 0 < r) : volume.real (ball x r) = r ^ dm E * vb E := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), dm, vb, measureReal_def]

/-- **Packing**: a ball of radius `R` has room for at most `((R + r) / r)^d` points with mutual distances of at
least `2 r`. -/
lemma packing (s : Finset E) (c : E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hs : ∀ x ∈ s, dist x c ≤ R)
    (hp : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * r ≤ dist x y) : (s.card : ℝ) ≤ ((R + r) / r) ^ dm E := by
  have hv := vb_pos (E := E)
  have h1 : volume.real (⋃ x ∈ s, ball x r) = s.card * (r ^ dm E * vb E) := by
    rw [measureReal_biUnion_finset (fun x hx y hy hxy => ball_disjoint_ball (by
      have := hp x hx y hy hxy; linarith)) (fun x _ => measurableSet_ball)
      (fun x _ => measure_ball_lt_top.ne)]
    rw [Finset.sum_congr rfl fun x _ => volume_real_ball x hr, Finset.sum_const, nsmul_eq_mul]
  have h2 : volume.real (⋃ x ∈ s, ball x r) ≤ (R + r) ^ dm E * vb E := by
    rw [← volume_real_closedBall c (by positivity)]
    refine measureReal_mono (iUnion₂_subset fun x hx y hy => ?_) measure_closedBall_lt_top.ne
    rw [mem_closedBall]
    have h3 := mem_ball.1 hy
    have h4 := hs x hx
    linarith [dist_triangle y x c]
  rw [h1, ← mul_assoc] at h2
  have h3 := le_of_mul_le_mul_right h2 hv
  rwa [div_pow, le_div_iff₀ (by positivity)]

lemma packing_list (L : List E) (c : E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hs : ∀ x ∈ L, dist x c ≤ R)
    (hp : L.Pairwise fun x y => 2 * r ≤ dist x y) : (L.length : ℝ) ≤ ((R + r) / r) ^ dm E := by
  classical
  have h1 : L.Nodup := hp.imp fun {x y} h hxy => by
    rw [hxy, dist_self] at h; linarith
  rw [← List.toFinset_card_of_nodup h1]
  refine packing L.toFinset c hR hr (fun x hx => hs x (List.mem_toFinset.1 hx)) fun x hx y hy hxy => ?_
  have : Std.Symm fun x y : E => 2 * r ≤ dist x y := ⟨fun a b h => by rwa [dist_comm]⟩
  exact hp.forall (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hy) hxy

/-- The constant in the volume of a shell. -/
noncomputable def cs (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] : ℝ :=
  vb E * (dm E * 2 ^ (dm E + 1))

lemma cs_nonneg : 0 ≤ cs E := by have := vb_pos (E := E); rw [cs]; positivity

omit [(volume : Measure E).IsAddHaarMeasure] in
lemma measurableSet_near (ε : ℝ) (x : E) : MeasurableSet {x' : E | Near ε x x'} := by
  have h1 : Measurable fun x' : E => dist x x' := measurable_const.dist measurable_id
  exact (measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)

/-- **The volume of the near positions** is of the order `ε`. -/
lemma volume_near_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) (x : E) :
    volume.real {x' : E | Near ε x x'} ≤ cs E * ε := by
  have hv := vb_pos (E := E)
  have h2 : {x' : E | Near ε x x'} = closedBall x (1 + ε) \ ball x (1 - ε) := by
    ext x'
    simp only [Near, mem_ofPred_eq, Set.mem_sdiff, mem_closedBall, mem_ball, not_lt, dist_comm x' x]
    tauto
  rw [h2, measureReal_sdiff ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)
    measurableSet_ball measure_closedBall_lt_top.ne, volume_real_closedBall x (by linarith),
    volume_real_ball x (by linarith), ← sub_mul]
  have h3 := abs_pow_sub_pow_le (1 + ε) (1 - ε) (dm E)
  have h4 : |1 + ε - (1 - ε)| = 2 * ε := by rw [abs_of_nonneg (by linarith)]; ring
  have h5 : max |1 + ε| |1 - ε| ≤ 2 := by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + ε), abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε)]
    exact max_le (by linarith) (by linarith)
  have h6 : max |1 + ε| |1 - ε| ^ (dm E - 1) ≤ 2 ^ dm E := by
    calc _ ≤ (2 : ℝ) ^ (dm E - 1) := pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) h5 _
      _ ≤ 2 ^ dm E := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h7 : (1 + ε) ^ dm E - (1 - ε) ^ dm E ≤ 2 * ε * dm E * 2 ^ dm E := by
    refine (le_abs_self _).trans (h3.trans ?_)
    rw [h4]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  calc _ ≤ 2 * ε * dm E * 2 ^ dm E * vb E := mul_le_mul_of_nonneg_right h7 hv.le
    _ = cs E * ε := by rw [cs, pow_succ]; ring

lemma volume_near_list {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) (L : List E) :
    volume {x' : E | ∃ x ∈ L, Near ε x x'} ≠ ∞ ∧
      volume.real {x' : E | ∃ x ∈ L, Near ε x x'} ≤ L.length * (cs E * ε) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h2 : {x' : E | ∃ y ∈ x :: L, Near ε y x'} = {x' | Near ε x x'} ∪ {x' | ∃ y ∈ L, Near ε y x'} := by
      ext x'; simp
    have h3 : volume {x' : E | Near ε x x'} ≠ ∞ := by
      have h4 : {x' : E | Near ε x x'} ⊆ closedBall x (1 + ε) := fun x' hx' => by
        rw [mem_closedBall, dist_comm]; exact hx'.2
      exact measure_ne_top_of_subset h4 measure_closedBall_lt_top.ne
    rw [h2]
    refine ⟨measure_union_ne_top h3 ih.1, (measureReal_union_le _ _).trans ?_⟩
    rw [List.length_cons]; push_cast
    linarith [volume_near_le h0 h1 x, ih.2]

/-! ### Admissible lists of positions and strengths -/

/-- A list of positions in `Λ` and strengths. Only the first body may have a strength below one, and the others
keep a distance of `1 - ε` from each other. -/
structure Adm (Λ : Set E) (ε : ℝ) (sk : List (E × ℝ)) : Prop where
  mem : ∀ m ∈ sk, m.1 ∈ Λ
  s0 : ∀ m ∈ sk, 0 ≤ m.2
  s1 : ∀ m ∈ sk, m.2 ≤ 1
  full : ∀ m ∈ sk.tail, m.2 = 1
  sep : sk.tail.Pairwise fun m m' => 1 - ε ≤ dist m.1 m'.1

variable {Λ : Set E} {ε : ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
lemma adm_nil : Adm Λ ε ([] : List (E × ℝ)) :=
  ⟨by simp, by simp, by simp, by simp, by simp⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
lemma Adm.sublist {sk sk' : List (E × ℝ)} (h : Adm Λ ε sk) (hs : sk'.Sublist sk) : Adm Λ ε sk' :=
  ⟨fun m hm => h.mem m (hs.subset hm), fun m hm => h.s0 m (hs.subset hm), fun m hm => h.s1 m (hs.subset hm),
    fun m hm => h.full m (hs.tail.subset hm), h.sep.sublist hs.tail⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- A new body behind the first one. -/
lemma Adm.insert {a : E × ℝ} {l : List (E × ℝ)} (h : Adm Λ ε (a :: l)) {x' : E} (hx : x' ∈ Λ)
    (hd : ∀ m ∈ l, 1 - ε ≤ dist m.1 x') : Adm Λ ε (a :: (x', 1) :: l) := by
  have h1 : ∀ m ∈ a :: (x', (1 : ℝ)) :: l, m ∈ a :: l ∨ m = (x', 1) := fun m hm => by
    simp only [List.mem_cons] at hm ⊢; tauto
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, ?_⟩
  · rcases h1 m hm with h2 | h2
    · exact h.mem m h2
    · rw [h2]; exact hx
  · rcases h1 m hm with h2 | h2
    · exact h.s0 m h2
    · rw [h2]; exact zero_le_one
  · rcases h1 m hm with h2 | h2
    · exact h.s1 m h2
    · rw [h2]
  · rw [List.tail_cons] at hm
    rcases List.mem_cons.1 hm with h2 | h2
    · rw [h2]
    · exact h.full m h2
  · rw [List.tail_cons]
    exact List.pairwise_cons.2 ⟨fun m hm => by rw [dist_comm]; exact hd m hm, h.sep⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The first body with another strength. -/
lemma Adm.strength {x : E} {s s' : ℝ} {l : List (E × ℝ)} (h : Adm Λ ε ((x, s) :: l)) (h0 : 0 ≤ s') (h1 : s' ≤ 1) :
    Adm Λ ε ((x, s') :: l) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, h.full, h.sep⟩ <;>
    rcases List.mem_cons.1 hm with h2 | h2
  · rw [h2]; exact h.mem (x, s) List.mem_cons_self
  · exact h.mem m (List.mem_cons_of_mem _ h2)
  · rw [h2]; exact h0
  · exact h.s0 m (List.mem_cons_of_mem _ h2)
  · rw [h2]; exact h1
  · exact h.s1 m (List.mem_cons_of_mem _ h2)

/-- The number of bodies of the list within the distance `R` of a point. -/
lemma Adm.count_gen {sk : List (E × ℝ)} (h : Adm Λ ε sk) (hε : ε < 1) (c : E) {R : ℝ} (hR : 0 ≤ R)
    (q : E × ℝ → Bool) (hq : ∀ m, q m = true → dist m.1 c ≤ R) :
    (sk.countP q : ℝ) ≤ ((R + (1 - ε) / 2) / ((1 - ε) / 2)) ^ dm E + 1 := by
  have hr : 0 < (1 - ε) / 2 := by linarith
  have key : ∀ l : List (E × ℝ), (l.Pairwise fun m m' => 1 - ε ≤ dist m.1 m'.1) →
      (l.countP q : ℝ) ≤ ((R + (1 - ε) / 2) / ((1 - ε) / 2)) ^ dm E := by
    intro l hl
    rw [List.countP_eq_length_filter, ← List.length_map (f := Prod.fst)]
    refine packing_list _ c hR hr (fun x hx => ?_) ?_
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      exact hq m (List.mem_filter.1 hm).2
    · exact List.pairwise_map.2 ((hl.sublist List.filter_sublist).imp fun {a b} h2 => by linarith)
  cases sk with
  | nil => simp only [List.countP_nil, Nat.cast_zero]; positivity
  | cons a l =>
    have h1 := key l h.sep
    rw [List.countP_cons]
    split_ifs <;> push_cast <;> linarith

lemma Adm.count_le {sk : List (E × ℝ)} (h : Adm Λ ε sk) (hε : ε ≤ 1 / 2) (c : E) {R : ℝ} (hR : 0 ≤ R)
    (q : E × ℝ → Bool) (hq : ∀ m, q m = true → dist m.1 c ≤ R) :
    (sk.countP q : ℝ) ≤ (4 * R + 1) ^ dm E + 1 := by
  refine (h.count_gen (by linarith) c hR q hq).trans (add_le_add (pow_le_pow_left₀ ?_ ?_ _) le_rfl)
  · have : 0 < (1 - ε) / 2 := by linarith
    positivity
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- The number of near bodies is at most `4^d + 1`. -/
lemma Adm.nn_le {sk : List (E × ℝ)} (h : Adm Λ ε sk) (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 10) (x' : E) :
    nn ε x' (sk.map Prod.fst) ≤ 4 ^ dm E + 1 := by
  classical
  have h1 := h.count_gen (by linarith) x' (R := 1 + ε) (by linarith) (fun m => decide (Near ε m.1 x')) (fun m hm => by
    have h2 : Near ε m.1 x' := by simpa using hm
    exact h2.2)
  have h2 : nn ε x' (sk.map Prod.fst) = sk.countP fun m => decide (Near ε m.1 x') := by
    rw [nn, List.countP_map]; rfl
  rw [h2]
  have h3 : ((1 + ε + (1 - ε) / 2) / ((1 - ε) / 2)) ^ dm E ≤ 4 ^ dm E := by
    refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ?_ _
    rw [div_le_iff₀ (by linarith)]; linarith
  have h4 := h1.trans (add_le_add h3 le_rfl)
  exact_mod_cast h4

/-- **The volume of the positions** within the distance `R` of a point that are near to a body of the list. -/
lemma Adm.volume_le {sk : List (E × ℝ)} (h : Adm Λ ε sk) (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (c : E) {R : ℝ} (hR : 0 ≤ R) :
    volume.real {x' : E | dist c x' ≤ R ∧ ∃ m ∈ sk, Near ε m.1 x'} ≤
      ((4 * R + 9) ^ dm E + 1) * (cs E * ε) := by
  classical
  have h2 := volume_near_list (E := E) h0 hε ((sk.filter fun m => decide (dist m.1 c ≤ R + 2)).map Prod.fst)
  have h3 := h.count_le hε c (R := R + 2) (by linarith) (fun m => decide (dist m.1 c ≤ R + 2))
    fun m hm => by simpa using hm
  rw [List.countP_eq_length_filter] at h3
  have h4 : (4 * (R + 2) + 1 : ℝ) = 4 * R + 9 := by ring
  rw [h4] at h3
  refine (measureReal_mono (fun x' hx' => ?_) h2.1).trans (h2.2.trans ?_)
  · obtain ⟨h5, m, hm, h6⟩ := hx'
    refine ⟨m.1, List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, ?_⟩, rfl⟩, h6⟩
    have := dist_triangle_right m.1 c x'
    simpa using (by linarith [h6.2] : dist m.1 c ≤ R + 2)
  · rw [List.length_map]
    exact mul_le_mul_of_nonneg_right h3 (mul_nonneg cs_nonneg h0)

/-- A bounded region has room for a bounded number of bodies. -/
lemma exists_length_le (hΛ : Bornology.IsBounded Λ) (hε : ε ≤ 1 / 2) :
    ∃ N : ℕ, ∀ sk : List (E × ℝ), Adm Λ ε sk → sk.length ≤ N := by
  obtain ⟨r, hr⟩ := hΛ.subset_closedBall 0
  refine ⟨⌈(4 * max r 0 + 1) ^ dm E + 1⌉₊, fun sk h => ?_⟩
  have h1 := h.count_le hε 0 (R := max r 0) (le_max_right _ _) (fun m => decide (dist m.1 0 ≤ max r 0))
    fun m hm => by simpa using hm
  rw [List.countP_eq_length.2 fun m hm => decide_eq_true
    ((mem_closedBall.1 (hr (h.mem m hm))).trans (le_max_left _ _))] at h1
  exact_mod_cast h1.trans (Nat.le_ceil _)

end Geometry

/-! ## 11. The one-size gas in the presence of a list -/

section Weights

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- The weight that the bodies of a list leave to a body at `x`. -/
noncomputable def chiS (Λ : Set E) (sk : List (E × ℝ)) (x : E) : ℝ :=
  Λ.indicator (fun _ => 1) x * (sk.map fun m => ex near1 m.2 m.1 x).prod

/-- The partition function of the one-size gas at the activity `-t` in the presence of a list. -/
noncomputable def R (t : ℝ) (Λ : Set E) (sk : List (E × ℝ)) : ℝ := refZ t (chiS Λ sk)

variable {Λ : Set E} {t : ℝ}

lemma chiS_nil : chiS Λ ([] : List (E × ℝ)) = Λ.indicator fun _ => 1 := by
  funext x; simp [chiS]

lemma chiS_cons (m : E × ℝ) (sk : List (E × ℝ)) (x : E) :
    chiS Λ (m :: sk) x = ex near1 m.2 m.1 x * chiS Λ sk x := by
  simp only [chiS, List.map_cons, List.prod_cons]; ring

lemma chiS_perm {sk sk' : List (E × ℝ)} (h : sk.Perm sk') : chiS Λ sk = chiS Λ sk' := by
  funext x; rw [chiS, chiS, (h.map _).prod_eq]

lemma R_perm {sk sk' : List (E × ℝ)} (h : sk.Perm sk') : R t Λ sk = R t Λ sk' := by rw [R, R, chiS_perm h]

lemma isWeight_chiS (hΛ : MeasurableSet Λ) {sk : List (E × ℝ)} (h : ∀ m ∈ sk, 0 ≤ m.2 ∧ m.2 ≤ 1) :
    IsWeight Λ (chiS Λ sk) := by
  induction sk with
  | nil => rw [chiS_nil]; exact isWeight_indicator hΛ
  | cons m sk ih =>
    have h1 := ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    have h2 := h m List.mem_cons_self
    have h3 : chiS Λ (m :: sk) = fun x => ex near1 m.2 m.1 x * chiS Λ sk x := funext (chiS_cons m sk)
    rw [h3]
    refine ⟨?_, fun x => mul_nonneg (ex_nonneg h2.1 h2.2 _ _) (h1.nonneg x), fun x =>
      (mul_le_of_le_one_left (h1.nonneg x) (ex_le_one h2.1 _ _)).trans (h1.le x)⟩
    exact (measurable_const.sub (measurable_const.mul (measurable_ov measurableSet_near1 measurable_const
      measurable_id))).mul h1.meas

variable (hb : Below E t) (ht : 0 ≤ t) (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ)
include hb ht hΛ hΛb

lemma R_pos {sk : List (E × ℝ)} (h : ∀ m ∈ sk, 0 ≤ m.2 ∧ m.2 ≤ 1) : 0 < R t Λ sk :=
  refZ_pos hb ht hΛ hΛb (isWeight_chiS hΛ h)

/-- A larger strength of the first body: the partition function grows. -/
lemma R_mono_strength {x : E} {s s' : ℝ} {sk : List (E × ℝ)} (h : ∀ m ∈ sk, 0 ≤ m.2 ∧ m.2 ≤ 1) (h0 : 0 ≤ s)
    (hss : s ≤ s') (h1 : s' ≤ 1) : R t Λ ((x, s) :: sk) ≤ R t Λ ((x, s') :: sk) := by
  have h2 := isWeight_chiS hΛ h
  refine refZ_anti hb ht hΛ hΛb (isWeight_chiS hΛ ?_) (isWeight_chiS hΛ ?_) fun y => ?_
  · intro m hm
    rcases List.mem_cons.1 hm with h3 | h3
    · rw [h3]; exact ⟨h0.trans hss, h1⟩
    · exact h m h3
  · intro m hm
    rcases List.mem_cons.1 hm with h3 | h3
    · rw [h3]; exact ⟨h0, hss.trans h1⟩
    · exact h m h3
  · rw [chiS_cons, chiS_cons]
    refine mul_le_mul_of_nonneg_right ?_ (h2.nonneg y)
    simp only [ex]
    have := mul_le_mul_of_nonneg_right hss (ov_nonneg (o := near1) x y)
    linarith

/-- **One more body** raises the partition function by a factor of at most `C₁`. This is `refZ_hard_le` for the activity
in the presence of the other bodies. -/
lemma R_cons_le {m : E × ℝ} (h0 : 0 ≤ m.2) (h1 : m.2 ≤ 1) {sk : List (E × ℝ)}
    (h : ∀ m' ∈ sk, 0 ≤ m'.2 ∧ m'.2 ≤ 1) : R t Λ (m :: sk) ≤ refC E t * R t Λ sk := by
  classical
  have h3 : R t Λ (m :: sk) ≤ R t Λ ((m.1, 1) :: sk) := R_mono_strength hb ht hΛ hΛb h h0 h1 le_rfl
  have h4 : chiS Λ ((m.1, 1) :: sk) = hardR near1 m.1 (chiS Λ sk) := by
    funext x
    rw [chiS_cons, ex, hardR]
    by_cases h5 : near1 m.1 x
    · rw [ite_eq_left h5, ov_of h5]; ring
    · rw [ite_eq_right h5, ov_of_not h5]; ring
  refine h3.trans ?_
  rw [R, R, h4]
  exact refZ_hard_le hb ht hΛ hΛb (isWeight_chiS hΛ h) m.1

omit hb ht in
/-- The density of the change of the partition function with the strength of the first body. -/
lemma R_integrand {x : E} {s : ℝ} {sk : List (E × ℝ)} (p : ℝ × E) :
    t * (chiS Λ sk p.2 - chiS Λ ((x, s) :: sk) p.2) * refZ t (hardR near1 p.2 fun y =>
      chiS Λ sk y - p.1 * (chiS Λ sk y - chiS Λ ((x, s) :: sk) y)) =
      t * (s * ov near1 x p.2 * chiS Λ sk p.2) * R t Λ ((p.2, 1) :: (x, s * p.1) :: sk) := by
  classical
  have h1 : (hardR near1 p.2 fun y => chiS Λ sk y - p.1 * (chiS Λ sk y - chiS Λ ((x, s) :: sk) y)) =
      chiS Λ ((p.2, 1) :: (x, s * p.1) :: sk) := by
    funext y
    simp only [hardR, chiS_cons, ex]
    by_cases h2 : near1 p.2 y
    · rw [ite_eq_left h2, ov_of h2]; ring
    · rw [ite_eq_right h2, ov_of_not h2]; ring
  rw [h1, R, chiS_cons]
  simp only [ex]
  ring

omit hb ht in
/-- **The exact change of the one-size gas** with the strength of the first body. -/
lemma R_sub {x : E} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {sk : List (E × ℝ)} (h : ∀ m ∈ sk, 0 ≤ m.2 ∧ m.2 ≤ 1) :
    R t Λ ((x, s) :: sk) - R t Λ sk = ∫ p : ℝ × E, t * (s * ov near1 x p.2 * chiS Λ sk p.2) *
      R t Λ ((p.2, 1) :: (x, s * p.1) :: sk) ∂(unitInt.prod volume) := by
  have hm : ∀ m ∈ ((x, s) : E × ℝ) :: sk, 0 ≤ m.2 ∧ m.2 ≤ 1 := fun m hm => by
    rcases List.mem_cons.1 hm with h3 | h3
    · rw [h3]; exact ⟨h0, h1⟩
    · exact h m h3
  rw [R, R, refZ_sub hΛ hΛb (isWeight_chiS hΛ hm) (isWeight_chiS hΛ h) t]
  exact integral_congr_ae (Eventually.of_forall fun p => R_integrand hΛ hΛb p)

omit hb ht in
lemma integrable_R {x : E} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {sk : List (E × ℝ)}
    (h : ∀ m ∈ sk, 0 ≤ m.2 ∧ m.2 ≤ 1) : Integrable (fun p : ℝ × E => t * (s * ov near1 x p.2 * chiS Λ sk p.2) *
      R t Λ ((p.2, 1) :: (x, s * p.1) :: sk)) (unitInt.prod volume) := by
  have hm : ∀ m ∈ ((x, s) : E × ℝ) :: sk, 0 ≤ m.2 ∧ m.2 ≤ 1 := fun m hm => by
    rcases List.mem_cons.1 hm with h3 | h3
    · rw [h3]; exact ⟨h0, h1⟩
    · exact h m h3
  have w1 := isWeight_chiS hΛ hm
  have w2 := isWeight_chiS hΛ h
  have i1 := w1.integrable hΛ hΛb
  have i2 := w2.integrable hΛ hΛb
  have hH : Act (volume : Measure E) fun y => ((-(t * chiS Λ sk y) : ℝ) : ℂ) :=
    ⟨Complex.measurable_ofReal.comp (w2.meas.const_mul t).neg, (i2.const_mul t).neg.ofReal⟩
  have hG : Act (volume : Measure E) fun y => ((t * (chiS Λ sk y - chiS Λ ((x, s) :: sk) y) : ℝ) : ℂ) :=
    ⟨Complex.measurable_ofReal.comp ((w2.meas.sub w1.meas).const_mul t), ((i2.sub i1).const_mul t).ofReal⟩
  have h3 := (integrable_ins measurableSet_near1 hH hG hG).re
  refine h3.congr (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [← R_integrand hΛ hΛb p]
  have h4 : (fun y => ((-(t * chiS Λ sk y) : ℝ) : ℂ) +
      p.1 * ((t * (chiS Λ sk y - chiS Λ ((x, s) :: sk) y) : ℝ) : ℂ)) =
      fun y => ((-(t * (chiS Λ sk y - p.1 * (chiS Λ sk y - chiS Λ ((x, s) :: sk) y))) : ℝ) : ℂ) := by
    funext y; push_cast; ring
  rw [h4, hard_ofReal, Z_ofReal, refZ]
  have h5 : hardR near1 p.2 (fun y => -(t * (chiS Λ sk y - p.1 * (chiS Λ sk y - chiS Λ ((x, s) :: sk) y)))) =
      fun y => -(t * hardR near1 p.2 (fun y => chiS Λ sk y - p.1 * (chiS Λ sk y -
        chiS Λ ((x, s) :: sk) y)) y) := by
    classical
    funext y; simp only [hardR]; split_ifs <;> simp
  rw [h5, ← Complex.ofReal_mul]
  simp

end Weights

/-! ## 12. States and their weights -/

section States

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]

/-- Growth of a body with the label `p`: up to a constant the volume that it excludes. -/
noncomputable def gr (M : Model E P) (p : P) : ℝ := (1 + M.rad p) ^ dm E

/-- The weight of a body with the fixed label `p` and the strength `s`. -/
noncomputable def wgt (M : Model E P) (q a : ℝ) (s : ℝ) (p : P) : ℝ := q * Real.exp (q * a * gr M p * s)

/-- The activity of the gas in the presence of other bodies with fixed labels. -/
noncomputable def gasA (o : E × P → E × P → Prop) (H₀ : E × P → ℂ) : List ((E × P) × ℝ) → E × P → ℂ
  | [] => H₀
  | c :: S => fun X => gasA o H₀ S X * ((ex o c.2 c.1 X : ℝ) : ℂ)

/-- The weight of the bodies with fixed labels. -/
noncomputable def wS (M : Model E P) (q a : ℝ) (S : List ((E × P) × ℝ)) : ℝ :=
  (S.map fun c => wgt M q a c.2 c.1.2).prod

/-- **The weight of a state**: main bodies `L`, with labels integrated or fixed, and other bodies `S` with fixed
labels. -/
noncomputable def V (M : Model E P) (κ₀ t q a : ℝ) (Λ : Set E) (S : List ((E × P) × ℝ))
    (L : List (Body E P)) : ℝ :=
  price M κ₀ t q L * R t Λ (L.map Body.pos) * wS M q a S

/-- Bodies with fixed labels that are not main bodies, with strengths between zero and one. -/
def Frn (M : Model E P) (S : List ((E × P) × ℝ)) : Prop := ∀ c ∈ S, (0 ≤ c.2 ∧ c.2 ≤ 1) ∧ c.1.2 ∉ M.main

lemma Frn.st {M : Model E P} {S : List ((E × P) × ℝ)} (h : Frn M S) : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1 :=
  fun c hc => (h c hc).1

lemma Frn.nil {M : Model E P} : Frn M [] := fun _ h => by simp at h

lemma Frn.cons {M : Model E P} {S : List ((E × P) × ℝ)} (h : Frn M S) {Y : E × P} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (hY : Y.2 ∉ M.main) : Frn M ((Y, s) :: S) := fun c hc => by
  rcases List.mem_cons.1 hc with h2 | h2
  · rw [h2]; exact ⟨⟨h0, h1⟩, hY⟩
  · exact h c h2

/-- `Phi` is bounded by `K` times the weight, for all states. -/
def Bnd (M : Model E P) (ν : Measure P) (ρ κ₀ ε t q a : ℝ) (Λ : Set E) (H₀ : E × P → ℂ) (K : ℝ) : Prop :=
  ∀ (S : List ((E × P) × ℝ)) (L : List (Body E P)), Frn M S → (∀ b ∈ L, Fine M ν ρ κ₀ b) → Adm Λ ε (L.map Body.pos) →
    ‖Phi (volume.prod ν) M.o ν M.f₁ L (gasA M.o H₀ S)‖ ≤ K * V M κ₀ t q a Λ S L

/-- The parameters of the estimate. -/
structure Setup (M : Model E P) (ν : Measure P) (ρ κ₀ ε G t a : ℝ) (Λ : Set E) (H₀ : E × P → ℂ) : Prop where
  hM : M.Hyp ν ρ κ₀ ε G
  below : Below E t
  ρ0 : 0 < ρ
  ρt : ρ < t
  a0 : 0 ≤ a
  hΛ : MeasurableSet Λ
  hΛb : Bornology.IsBounded Λ
  act : Act (volume.prod ν) H₀

variable {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ : Set E} {H₀ : E × P → ℂ}

lemma Setup.t0 (h : Setup M ν ρ κ₀ ε G t a Λ H₀) : 0 < t := h.ρ0.trans h.ρt

lemma Setup.q1 (h : Setup M ν ρ κ₀ ε G t a Λ H₀) : 1 < t / ρ := (one_lt_div h.ρ0).2 h.ρt

lemma Setup.q0 (h : Setup M ν ρ κ₀ ε G t a Λ H₀) : 0 < t / ρ := zero_lt_one.trans h.q1

lemma one_le_gr (hM : M.Hyp ν ρ κ₀ ε G) (p : P) : 1 ≤ gr M p :=
  one_le_pow₀ (by linarith [hM.rad_nonneg p])

lemma gr_nonneg (hM : M.Hyp ν ρ κ₀ ε G) (p : P) : 0 ≤ gr M p := zero_le_one.trans (one_le_gr hM p)

lemma measurable_gr (hM : M.Hyp ν ρ κ₀ ε G) : Measurable (gr M) := (measurable_const.add hM.rad_meas).pow_const _

lemma wgt_pos {q : ℝ} (hq : 0 < q) (a s : ℝ) (p : P) : 0 < wgt M q a s p := mul_pos hq (Real.exp_pos _)

lemma one_le_wgt (hM : M.Hyp ν ρ κ₀ ε G) {q a s : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hs : 0 ≤ s) (p : P) :
    1 ≤ wgt M q a s p := by
  have h1 : 0 ≤ q * a * gr M p * s := by have := gr_nonneg hM p; positivity
  calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
    _ ≤ _ := mul_le_mul hq (Real.one_le_exp h1) zero_le_one (by linarith)

lemma wS_nil (q a : ℝ) : wS M q a [] = 1 := rfl

lemma wS_cons (q a : ℝ) (c : (E × P) × ℝ) (S : List ((E × P) × ℝ)) :
    wS M q a (c :: S) = wgt M q a c.2 c.1.2 * wS M q a S := by simp [wS]

lemma one_le_wS (hM : M.Hyp ν ρ κ₀ ε G) {q a : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) {S : List ((E × P) × ℝ)}
    (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1) : 1 ≤ wS M q a S := by
  induction S with
  | nil => rw [wS_nil]
  | cons c S ih =>
    rw [wS_cons]
    have h1 := ih fun d hd => hS d (List.mem_cons_of_mem _ hd)
    have h2 := one_le_wgt hM hq ha (hS c List.mem_cons_self).1 c.1.2
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul h2 h1 zero_le_one (by linarith)

/-- The factor of a particle in the presence of bodies with fixed labels. -/
noncomputable def sig (o : E × P → E × P → Prop) (S : List ((E × P) × ℝ)) (X : E × P) : ℝ :=
  (S.map fun c => ex o c.2 c.1 X).prod

lemma gasA_eq (o : E × P → E × P → Prop) (H₀ : E × P → ℂ) (S : List ((E × P) × ℝ)) (X : E × P) :
    gasA o H₀ S X = H₀ X * ((sig o S X : ℝ) : ℂ) := by
  induction S with
  | nil => simp [gasA, sig]
  | cons c S ih =>
    have h1 : sig o (c :: S) X = ex o c.2 c.1 X * sig o S X := by simp [sig]
    rw [gasA]; beta_reduce; rw [ih, h1]; push_cast; ring

lemma act_gasA (ho : MeasurableSet {p : (E × P) × (E × P) | M.o p.1 p.2}) {lam : Measure (E × P)} (h : Act lam H₀)
    {S : List ((E × P) × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1) : Act lam (gasA M.o H₀ S) := by
  induction S with
  | nil => exact h
  | cons c S ih =>
    have h1 := hS c List.mem_cons_self
    exact (ih fun d hd => hS d (List.mem_cons_of_mem _ hd)).mul_ex ho h1.1 h1.2 _

lemma norm_gasA_le {S : List ((E × P) × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1) (X : E × P) :
    ‖gasA M.o H₀ S X‖ ≤ ‖H₀ X‖ := by
  induction S with
  | nil => exact le_rfl
  | cons c S ih =>
    have h1 := hS c List.mem_cons_self
    exact (norm_mul_ex_le h1.1 h1.2 _ _).trans (ih fun d hd => hS d (List.mem_cons_of_mem _ hd))

lemma pos_mem {L : List (Body E P)} (hL : ∀ b ∈ L, Fine M ν ρ κ₀ b) :
    ∀ m ∈ L.map Body.pos, 0 ≤ m.2 ∧ m.2 ≤ 1 := by
  intro m hm
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
  exact ⟨(hL b hb).s0, (hL b hb).s1⟩

lemma V_perm {κ₀ t q a : ℝ} {S : List ((E × P) × ℝ)} {L L' : List (Body E P)} (h : L.Perm L') :
    V M κ₀ t q a Λ S L = V M κ₀ t q a Λ S L' := by
  rw [V, V, price, price, (h.map _).prod_eq, R_perm (h.map _)]

lemma V_pos (h : Setup M ν ρ κ₀ ε G t a Λ H₀) {S : List ((E × P) × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1)
    {L : List (Body E P)} (hL : ∀ b ∈ L, Fine M ν ρ κ₀ b) : 0 < V M κ₀ t (t / ρ) a Λ S L := by
  have h1 := R_pos h.below h.t0.le h.hΛ h.hΛb (pos_mem hL)
  have h2 := one_le_wS h.hM h.q1.le h.a0 hS
  have h3 := price_pos (M := M) h.hM.κ1 h.t0 h.q0 L
  rw [V]; positivity

/-- A body without weight. -/
lemma Phi_eq_zero {lam : Measure (E × P)} {o : E × P → E × P → Prop} {f : P → ℂ} {L : List (Body E P)}
    (h : ∃ b ∈ L, ∀ᵐ p ∂(lμ ν b.u), b.φ p * lden f b.u p = 0) : ∀ H, Phi lam o ν f L H = 0 := by
  induction L with
  | nil => obtain ⟨b, hb, _⟩ := h; simp at hb
  | cons c L ih =>
    intro H
    obtain ⟨b, hb, h1⟩ := h
    rcases List.mem_cons.1 hb with h2 | h2
    · subst h2
      rw [Phi]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h1] with p hp
      rw [hp, zero_mul]; rfl
    · simp only [Phi, ih ⟨b, h2, h1⟩, mul_zero, integral_zero]

/-- The number of points of a list within the distance `R` of `x'`. -/
noncomputable def ng (R : ℝ) (x' : E) (L : List E) : ℕ := by
  classical exact L.countP fun x => decide (dist x x' ≤ R)

/-- A new body that is not a main body raises the weight of the bodies only that it can touch. -/
lemma price_map_chg_le' (hM : M.Hyp ν ρ κ₀ ε G) {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (x' : E) (p' : P)
    (L₂ : List (Bool × Body E P)) : price M κ₀ t q (L₂.map fun c => chg M.o c.1 (x', p') c.2) ≤
      κ₀ ^ ng (M.rad p' + 1) x' (L₂.map fun c => c.2.x) * price M κ₀ t q (L₂.map fun c => c.2) := by
  classical
  have hκ := hM.κ1
  have hκ0 : 0 ≤ κ₀ := zero_le_one.trans hκ
  induction L₂ with
  | nil => simp [ng]
  | cons c L₂ ih =>
    simp only [List.map_cons, price_cons]
    have h0 := price_nonneg (M := M) hκ ht hq (L₂.map fun c => chg M.o c.1 (x', p') c.2)
    have h2 := (bw_pos (M := M) hκ ht hq c.2).le
    by_cases hn : dist c.2.x x' ≤ M.rad p' + 1
    · have h3 : ng (M.rad p' + 1) x' (c.2.x :: L₂.map fun c => c.2.x) =
          ng (M.rad p' + 1) x' (L₂.map fun c => c.2.x) + 1 := by
        rw [ng, ng]; exact List.countP_cons_of_pos (by simpa using hn)
      rw [h3, pow_succ]
      have h1 := bw_change (M := M) hκ ht hq (b := c.2) (b' := chg M.o c.1 (x', p') c.2) rfl
      calc _ ≤ (κ₀ * bw M κ₀ t q c.2) * (κ₀ ^ ng (M.rad p' + 1) x' (L₂.map fun c => c.2.x) *
            price M κ₀ t q (L₂.map fun c => c.2)) := mul_le_mul h1 ih h0 (by positivity)
        _ = _ := by ring
    · have h3 : ng (M.rad p' + 1) x' (c.2.x :: L₂.map fun c => c.2.x) =
          ng (M.rad p' + 1) x' (L₂.map fun c => c.2.x) := by
        rw [ng, ng]; exact List.countP_cons_of_neg (by simpa using hn)
      rw [h3]
      have h1 : bw M κ₀ t q (chg M.o c.1 (x', p') c.2) ≤ bw M κ₀ t q c.2 := by
        refine bw_change_const (M := M) hκ ht (b := c.2)
          (g := fun p => ((fac M.o c.1 c.2.s (c.2.x, p) (x', p') : ℝ) : ℂ)) (c := if c.1 then 0 else 1)
          (by split_ifs <;> simp) fun p hp => ?_
        have h4 : ov M.o (c.2.x, p) (x', p') = 0 := ov_of_not fun h5 => hn (by
          have := hM.range _ _ _ _ h5
          have := hM.rad_main p hp
          linarith)
        cases c.1 <;> simp [fac, ex, h4]
      calc _ ≤ bw M κ₀ t q c.2 * (κ₀ ^ ng (M.rad p' + 1) x' (L₂.map fun c => c.2.x) *
            price M κ₀ t q (L₂.map fun c => c.2)) := mul_le_mul h1 ih h0 (by positivity)
        _ = _ := by ring

/-- **A new body that is not a main body**, with a fixed label. -/
lemma rest_state (h : Setup M ν ρ κ₀ ε G t a Λ H₀) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : Bnd M ν ρ κ₀ ε t (t / ρ) a Λ H₀ K) {S : List ((E × P) × ℝ)} (hS : Frn M S)
    {L₂ : List (Bool × Body E P)} (hL₂ : ∀ c ∈ L₂, Fine M ν ρ κ₀ c.2)
    (hA : Adm Λ ε ((L₂.map fun c => c.2).map Body.pos)) (x' : E) {p' : P} (hp' : p' ∉ M.main) :
    ‖Phi (volume.prod ν) M.o ν M.f₁ (L₂.map fun c => chg M.o c.1 (x', p') c.2)
      (fun X => gasA M.o H₀ S X * ((ex M.o 1 (x', p') X : ℝ) : ℂ))‖ ≤
        K * V M κ₀ t (t / ρ) a Λ S (L₂.map fun c => c.2) *
          (wgt M (t / ρ) a 1 p' * κ₀ ^ ng (M.rad p' + 1) x' (L₂.map fun c => c.2.x)) := by
  have hpos : (L₂.map fun c => chg M.o c.1 (x', p') c.2).map Body.pos = (L₂.map fun c => c.2).map Body.pos := by
    simp [Body.pos, chg, Function.comp_def]
  have h1 := hK (((x', p'), 1) :: S) (L₂.map fun c => chg M.o c.1 (x', p') c.2)
    (hS.cons zero_le_one le_rfl hp') (fine_map_chg h.hM hL₂ hp') (by rw [hpos]; exact hA)
  refine h1.trans ?_
  have h2 := price_map_chg_le' h.hM h.t0 h.q0 x' p' L₂
  have h3 := R_pos h.below h.t0.le h.hΛ h.hΛb (sk := (L₂.map fun c => c.2).map Body.pos) (pos_mem (by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact hL₂ c hc))
  have h4 := zero_le_one.trans (one_le_wS h.hM h.q1.le h.a0 hS.st)
  have h5 := (wgt_pos (M := M) h.q0 a 1 p').le
  rw [V, V, hpos, wS_cons, mul_assoc K]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  calc _ ≤ (κ₀ ^ ng (M.rad p' + 1) x' (L₂.map fun c => c.2.x) *
        price M κ₀ t (t / ρ) (L₂.map fun c => c.2)) * R t Λ ((L₂.map fun c => c.2).map Body.pos) *
          (wgt M (t / ρ) a 1 p' * wS M (t / ρ) a S) := by gcongr
    _ = _ := by ring

/-- **A new main body.** The sum over its label is bounded by the weight of the state with one more body, with
the factor `Cn` for every near body. -/
lemma ins_state (h : Setup M ν ρ κ₀ ε G t a Λ H₀) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : Bnd M ν ρ κ₀ ε t (t / ρ) a Λ H₀ K) {S : List ((E × P) × ℝ)} (hS : Frn M S)
    {L₂ : List (Bool × Body E P)} (hL₂ : ∀ c ∈ L₂, Fine M ν ρ κ₀ c.2) (hfl : ∀ c ∈ L₂.tail, c.1 = false)
    (hA : Adm Λ ε ((L₂.map fun c => c.2).map Body.pos)) {N : Body E P} (hN : Fine M ν ρ κ₀ N) (hx' : N.x ∈ Λ)
    (hs : N.s = 1) :
    ‖Ins M (volume.prod ν) ν (gasA M.o H₀ S) N [] L₂‖ ≤
      K * (R t Λ (N.pos :: (L₂.map fun c => c.2).map Body.pos) * wS M (t / ρ) a S) *
        bwK κ₀ t (t / ρ) N * Cn κ₀ G ^ nn ε N.x (L₂.map fun c => c.2.x) *
          price M κ₀ t (t / ρ) (L₂.map fun c => c.2) := by
  classical
  have hM := h.hM
  have ht := h.t0
  have hq := h.q0
  have hκ0 : 0 ≤ κ₀ := zero_le_one.trans hM.κ1
  have hNp : N.pos = (N.x, 1) := by rw [Body.pos, hs]
  set sk := (L₂.map fun c => c.2).map Body.pos with hsk
  have hskpos : ∀ m ∈ sk, 0 ≤ m.2 ∧ m.2 ≤ 1 := fun m hm => ⟨hA.s0 m hm, hA.s1 m hm⟩
  have hsk1 : ∀ m ∈ N.pos :: sk, 0 ≤ m.2 ∧ m.2 ≤ 1 := fun m hm => by
    rcases List.mem_cons.1 hm with h2 | h2
    · rw [h2, hNp]; exact ⟨zero_le_one, le_rfl⟩
    · exact hskpos m h2
  have hRpos : 0 < R t Λ (N.pos :: sk) := R_pos h.below ht.le h.hΛ h.hΛb hsk1
  have hw := zero_le_one.trans (one_le_wS hM h.q1.le h.a0 hS.st)
  set Q := K * (R t Λ (N.pos :: sk) * wS M (t / ρ) a S) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hC0 : 0 ≤ Cn κ₀ G := zero_le_one.trans (one_le_Cn hM)
  have hH := act_gasA hM.meas_o h.act hS.st
  by_cases hfar : ∃ c ∈ L₂.tail, dist c.2.x N.x < 1 - ε
  · -- a body of full strength in the way
    obtain ⟨c, hc, hd⟩ := hfar
    have hz : Ins M (volume.prod ν) ν (gasA M.o H₀ S) N [] L₂ = 0 := by
      rw [Ins]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hN.ae_main hM] with p' hp'
      rcases hp' with hp' | hp'
      · rw [Phi_eq_zero, mul_zero]; rfl
        refine ⟨chg M.o c.1 (N.x, p') c.2, ?_, ?_⟩
        · rw [List.nil_append]
          exact List.mem_map.2 ⟨c, List.mem_of_mem_tail hc, rfl⟩
        · have hcf := hL₂ c (List.mem_of_mem_tail hc)
          have h5 : ∀ᵐ p ∂(lμ ν c.2.u), p ∈ M.main ∨ lden M.f₁ c.2.u p = 0 := hcf.ae_main hM
          have h2 : c.2.s = 1 := by
            have h3 : c.2.pos ∈ sk.tail := by
              rw [hsk, ← List.map_tail, ← List.map_tail]
              exact List.mem_map.2 ⟨c.2, List.mem_map.2 ⟨c, hc, rfl⟩, rfl⟩
            exact hA.full _ h3
          have h6 : (chg M.o c.1 (N.x, p') c.2).u = c.2.u := rfl
          rw [h6]
          filter_upwards [h5] with p hp
          rcases hp with hp | hp
          · rw [hfl c hc, chg_false, upd]
            simp only [ex, h2, ov_of (hM.core p hp p' hp' _ _ hd)]
            simp
          · rw [hp, mul_zero]
      · rw [hp', mul_zero, zero_mul]; rfl
    rw [hz, norm_zero]
    have h2 := price_nonneg (M := M) hM.κ1 ht hq (L₂.map fun c => c.2)
    have h3 := (bwK_pos hM.κ1 ht hq N).le
    positivity
  push Not at hfar
  have hqρ : t / ρ * ρ ≤ t := le_of_eq (div_mul_cancel₀ _ h.ρ0.ne')
  have key := ins_le hM hH ht hq hqρ hL₂ hN (Q := Q) hQ0 ?_
  · exact key
  · intro N' hN' hpos' L' hL' hpos
    rw [← hsk] at hpos
    have hV : V M κ₀ t (t / ρ) a Λ S (N' :: L') =
        bw M κ₀ t (t / ρ) N' * price M κ₀ t (t / ρ) L' * R t Λ (N.pos :: sk) * wS M (t / ρ) a S := by
      rw [V, price_cons, List.map_cons, hpos, hpos']
    have hgoal : K * V M κ₀ t (t / ρ) a Λ S (N' :: L') = Q * bw M κ₀ t (t / ρ) N' * price M κ₀ t (t / ρ) L' := by
      rw [hV, hQ]; ring
    rw [← hgoal]
    cases L' with
    | nil =>
      refine hK S _ hS (fun b hb => ?_) ?_
      · rw [List.mem_singleton.1 hb]; exact hN'
      · refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, by simp, by simp⟩ <;>
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm <;> rw [hm, hpos', hNp]
        · exact hx'
        · exact zero_le_one
    | cons b₀ L₀ =>
      have hperm : (N' :: b₀ :: L₀ : List (Body E P)).Perm (b₀ :: N' :: L₀) := List.Perm.swap _ _ _
      have hf : ∀ b ∈ (N' :: b₀ :: L₀ : List (Body E P)), Fine M ν ρ κ₀ b := fun b hb => by
        rcases List.mem_cons.1 hb with h2 | h2
        · rw [h2]; exact hN'
        · exact hL' b h2
      rw [Phi_perm hM.meas_o hM.act₁ hperm (fun b hb => (hf b hb).ok) hH, V_perm hperm]
      refine hK S _ hS (fun b hb => hf b (hperm.mem_iff.2 hb)) ?_
      have h3 : Adm Λ ε (b₀.pos :: L₀.map Body.pos) := by rw [← List.map_cons, hpos]; exact hA
      have h5 : (b₀ :: N' :: L₀ : List (Body E P)).map Body.pos = b₀.pos :: (N.x, 1) :: L₀.map Body.pos := by
        rw [List.map_cons, List.map_cons, hpos', hNp]
      rw [h5]
      refine h3.insert hx' fun m hm => ?_
      have h4 : m ∈ sk.tail := by rw [← hpos]; exact hm
      rw [hsk, ← List.map_tail, ← List.map_tail] at h4
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h4
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      exact hfar c hc

end States

/-! ## 13. The integral over a new body -/

section NewBody

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ : Set E}

/-- The indicator function of the region as a complex number. -/
noncomputable def ind (Λ : Set E) (x : E) : ℂ := ((Λ.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)

lemma norm_ind_le (x : E) : ‖ind Λ x‖ ≤ 1 := by
  rw [ind, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : x ∈ Λ
  · rw [indicator_of_mem h]; simp
  · rw [indicator_of_notMem h]; simp

lemma ind_of_notMem {x : E} (h : x ∉ Λ) : ind Λ x = 0 := by rw [ind, indicator_of_notMem h]; simp

lemma measurable_ind (hΛ : MeasurableSet Λ) : Measurable (ind Λ) :=
  Complex.measurable_ofReal.comp (measurable_const.indicator hΛ)

lemma integrable_ind (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) : Integrable (ind Λ) :=
  ((integrable_indicator_iff hΛ).2 (integrableOn_const (C := (1 : ℝ)) hΛb.measure_lt_top.ne)).ofReal

/-- **The gas**: positions in `Λ`, density `z (f₁ + f₂)` of the labels. -/
noncomputable def act₀ (M : Model E P) (Λ : Set E) (z : ℂ) : E × P → ℂ :=
  fun X => z * (ind Λ X.1 * (M.f₁ X.2 + M.f₂ X.2))

lemma act_act₀ (hM : M.Hyp ν ρ κ₀ ε G) (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) (z : ℂ) :
    Act (volume.prod ν) (act₀ M Λ z) := by
  refine ⟨?_, ?_⟩
  · exact (((measurable_ind hΛ).comp measurable_fst).mul ((hM.act₁.meas.comp measurable_snd).add
      (hM.act₂.meas.comp measurable_snd))).const_mul z
  · exact ((integrable_ind hΛ hΛb).mul_prod (hM.act₁.int.add hM.act₂.int)).const_mul z

/-- The integral over the label first. -/
lemma main_fubini {F : ℝ × (E × P) → ℂ} (hF : Integrable F (unitInt.prod (volume.prod ν))) :
    ∫ q, F q ∂(unitInt.prod (volume.prod ν)) =
      ∫ r : ℝ × E, ∫ p', F (r.1, (r.2, p')) ∂ν ∂(unitInt.prod volume) := by
  have h1 := measurePreserving_prodAssoc unitInt (volume : Measure E) ν
  have h2 : Integrable (fun r : (ℝ × E) × P => F (r.1.1, (r.1.2, r.2))) ((unitInt.prod volume).prod ν) :=
    (h1.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  have h3 : ∫ q, F q ∂(unitInt.prod (volume.prod ν)) =
      ∫ r : (ℝ × E) × P, F (r.1.1, (r.1.2, r.2)) ∂((unitInt.prod volume).prod ν) :=
    (h1.integral_comp' (f := MeasurableEquiv.prodAssoc) F).symm
  rw [h3, integral_prod _ h2]

lemma integrable_main {F : ℝ × (E × P) → ℂ} (hF : Integrable F (unitInt.prod (volume.prod ν))) :
    Integrable (fun r : ℝ × E => ∫ p', F (r.1, (r.2, p')) ∂ν) (unitInt.prod volume) := by
  have h1 := measurePreserving_prodAssoc unitInt (volume : Measure E) ν
  have h2 : Integrable (fun r : (ℝ × E) × P => F (r.1.1, (r.1.2, r.2))) ((unitInt.prod volume).prod ν) :=
    (h1.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  exact h2.integral_prod_left

lemma integrable_child_fun (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) {g : P → ℂ} (hg : Act ν g)
    {ch : ℝ × (E × P) → ℂ} (hm : Measurable ch) {C : ℝ} (hC : ∀ q : ℝ × (E × P), q.1 ∈ Ioc (0 : ℝ) 1 → ‖ch q‖ ≤ C) :
    Integrable (fun q : ℝ × (E × P) => ind Λ q.2.1 * g q.2.2 * ch q) (unitInt.prod (volume.prod ν)) := by
  have h1 : Integrable (fun q : ℝ × (E × P) => (1 : ℝ) * (‖ind Λ q.2.1‖ * (‖g q.2.2‖ * C)))
      (unitInt.prod (volume.prod ν)) :=
    (integrable_const (1 : ℝ)).mul_prod ((integrable_ind hΛ hΛb).norm.mul_prod (hg.int.norm.mul_const C))
  refine Integrable.mono' h1 ((((measurable_ind hΛ).comp (measurable_fst.comp measurable_snd)).mul
    (hg.meas.comp (measurable_snd.comp measurable_snd))).mul hm).aestronglyMeasurable ?_
  filter_upwards [ae_unit_prod] with q hq
  rw [norm_mul, norm_mul, one_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC q hq) (norm_nonneg _)) (norm_nonneg _)

/-- **Away from contact** the sum over the label of a new body gives a list with one more body. -/
lemma ins_far_all (hM : M.Hyp ν ρ κ₀ ε G) {lam : Measure (E × P)} [SigmaFinite lam] {H : E × P → ℂ}
    {N : Body E P} (hN : Fine M ν ρ κ₀ N) {L₂ : List (Bool × Body E P)} (hL₂ : ∀ c ∈ L₂, Fine M ν ρ κ₀ c.2)
    (hn : ∀ c ∈ L₂, ¬ Near ε c.2.x N.x) : Ins M lam ν H N [] L₂ =
      (((L₂.map fun c => fac near1 c.1 c.2.s c.2.x N.x).prod : ℝ) : ℂ) *
        Phi lam M.o ν M.f₁ (N :: L₂.map fun c => c.2) H := by
  rw [Ins, Phi, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hN.ae_main hM] with p' hp'
  rcases hp' with hp' | hp'
  · rw [List.nil_append, Phi_chg_far hM hp' L₂ hL₂ hn]; ring
  · rw [hp']; ring

/-! ### Other bodies, with fixed labels -/

/-- The weight of a new body with the fixed label `p`, together with the price of the bodies that it can
touch. -/
noncomputable def Tw (M : Model E P) (κ₀ q a : ℝ) (p : P) : ℝ :=
  wgt M q a 1 p * Real.exp ((5 ^ dm E * gr M p + 1) * Real.log κ₀)

lemma Tw_pos {q : ℝ} (hq : 0 < q) (p : P) : 0 < Tw M κ₀ q a p := mul_pos (wgt_pos hq _ _ _) (Real.exp_pos _)

lemma measurable_Tw (hM : M.Hyp ν ρ κ₀ ε G) (q a : ℝ) : Measurable (Tw M κ₀ q a) := by
  have h1 := measurable_gr hM
  refine Measurable.mul ?_ ?_
  · exact ((h1.const_mul (q * a)).mul_const 1).exp.const_mul q
  · exact (((h1.const_mul _).add_const 1).mul_const _).exp

/-- The number of bodies that a new body can touch. -/
lemma ng_le (hM : M.Hyp ν ρ κ₀ ε G) {sk : List (E × ℝ)} (hA : Adm Λ ε sk) (x' : E) (p : P) :
    (ng (M.rad p + 1) x' (sk.map Prod.fst) : ℝ) ≤ 5 ^ dm E * gr M p + 1 := by
  classical
  have hr := hM.rad_nonneg p
  have h1 := hA.count_le hM.εh x' (R := M.rad p + 1) (by linarith)
    (fun m => decide (dist m.1 x' ≤ M.rad p + 1)) fun m hm => of_decide_eq_true hm
  have h2 : ng (M.rad p + 1) x' (sk.map Prod.fst) = sk.countP fun m => decide (dist m.1 x' ≤ M.rad p + 1) := by
    rw [ng, List.countP_map]
    exact List.countP_congr fun m _ => by simp
  rw [h2]
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [gr, ← mul_pow]
  refine pow_le_pow_left₀ ?_ ?_ _
  · linarith
  · linarith

/-- The price of a new body with a fixed label. -/
lemma price_factor_le (hM : M.Hyp ν ρ κ₀ ε G) {q : ℝ} (hq : 0 < q) {sk : List (E × ℝ)} (hA : Adm Λ ε sk) (x' : E)
    (p : P) : wgt M q a 1 p * κ₀ ^ ng (M.rad p + 1) x' (sk.map Prod.fst) ≤ Tw M κ₀ q a p := by
  have hκ0 : 0 < κ₀ := zero_lt_one.trans_le hM.κ1
  have h1 := ng_le hM hA x' p
  generalize ng (M.rad p + 1) x' (sk.map Prod.fst) = n at h1 ⊢
  rw [Tw]
  refine mul_le_mul_of_nonneg_left ?_ (wgt_pos hq _ _ _).le
  have h2 : κ₀ ^ n = Real.exp ((n : ℝ) * Real.log κ₀) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hκ0, Real.rpow_natCast]
  rw [h2]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hM.κ1))

/-- The total weight of the bodies with fixed labels. -/
noncomputable def Tail (M : Model E P) (ν : Measure P) (κ₀ q a : ℝ) : ℝ :=
  ∫ p, ‖M.f₂ p‖ * (Tw M κ₀ q a p * gr M p * vb E) ∂ν

/-- The bound for a new body with the fixed label `X.2` that has to overlap with a body at `c`. -/
noncomputable def restB (M : Model E P) (κ₀ q a : ℝ) (c : E) (r₀ : ℝ) (X : E × P) : ℝ :=
  ‖M.f₂ X.2‖ * Tw M κ₀ q a X.2 * (closedBall c (r₀ + M.rad X.2)).indicator (fun _ => 1) X.1

lemma restB_nonneg {q : ℝ} (hq : 0 < q) (c : E) (r₀ : ℝ) (X : E × P) : 0 ≤ restB M κ₀ q a c r₀ X :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (Tw_pos hq _).le) (indicator_nonneg (fun _ _ => zero_le_one) _)

lemma measurable_restB (hM : M.Hyp ν ρ κ₀ ε G) (q a : ℝ) (c : E) (r₀ : ℝ) :
    Measurable (restB M κ₀ q a c r₀) := by
  classical
  refine ((hM.act₂.meas.norm.comp measurable_snd).mul ((measurable_Tw hM q a).comp measurable_snd)).mul ?_
  have h1 : (fun X : E × P => (closedBall c (r₀ + M.rad X.2)).indicator (fun _ => (1 : ℝ)) X.1) =
      fun X => if dist X.1 c ≤ r₀ + M.rad X.2 then 1 else 0 := by
    funext X; simp only [indicator, mem_closedBall]
  rw [h1]
  exact Measurable.ite (measurableSet_le (measurable_fst.dist measurable_const)
    (measurable_const.add (hM.rad_meas.comp measurable_snd))) measurable_const measurable_const

/-- The integral over the position of a new body with the fixed label `p`. -/
lemma restB_section (hM : M.Hyp ν ρ κ₀ ε G) (q a : ℝ) (c : E) {r₀ : ℝ} (hr : 0 ≤ r₀) (p : P) :
    Integrable (fun x => restB M κ₀ q a c r₀ (x, p)) ∧ ∫ x, restB M κ₀ q a c r₀ (x, p) =
      ‖M.f₂ p‖ * Tw M κ₀ q a p * ((r₀ + M.rad p) ^ dm E * vb E) := by
  have h1 : ∀ x, restB M κ₀ q a c r₀ (x, p) = ‖M.f₂ p‖ * Tw M κ₀ q a p *
      (closedBall c (r₀ + M.rad p)).indicator (fun _ => 1) x := fun _ => rfl
  simp only [h1]
  constructor
  · exact ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (C := (1 : ℝ))
      measure_closedBall_lt_top.ne)).const_mul _
  · rw [integral_const_mul, integral_indicator measurableSet_closedBall, integral_const,
      measureReal_restrict_apply_univ, volume_real_closedBall c (add_nonneg hr (hM.rad_nonneg p)), smul_eq_mul,
      mul_one]

lemma restB_le (hM : M.Hyp ν ρ κ₀ ε G) {q : ℝ} (hq : 0 < q) (a : ℝ) {r₀ : ℝ} (hr : 0 ≤ r₀) (p : P) :
    ‖M.f₂ p‖ * Tw M κ₀ q a p * ((r₀ + M.rad p) ^ dm E * vb E) ≤
      (1 + r₀) ^ dm E * (‖M.f₂ p‖ * (Tw M κ₀ q a p * gr M p * vb E)) := by
  have hv := (vb_pos (E := E)).le
  have h5 := hM.rad_nonneg p
  have h4 : (r₀ + M.rad p) ^ dm E ≤ (1 + r₀) ^ dm E * gr M p := by
    rw [gr, ← mul_pow]
    refine pow_le_pow_left₀ (add_nonneg hr h5) ?_ _
    linarith [mul_nonneg hr h5, mul_comm r₀ (M.rad p)]
  have h6 : 0 ≤ ‖M.f₂ p‖ * Tw M κ₀ q a p := mul_nonneg (norm_nonneg _) (Tw_pos hq p).le
  calc _ ≤ ‖M.f₂ p‖ * Tw M κ₀ q a p * ((1 + r₀) ^ dm E * gr M p * vb E) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hv) h6
    _ = _ := by ring

/-- **The integral over a new body with a fixed label** that has to overlap with a given body. -/
lemma restB_integral (hM : M.Hyp ν ρ κ₀ ε G) {q : ℝ} (hq : 0 < q)
    (hT : Integrable (fun p => ‖M.f₂ p‖ * (Tw M κ₀ q a p * gr M p * vb E)) ν) (c : E) {r₀ : ℝ} (hr : 0 ≤ r₀) :
    Integrable (restB M κ₀ q a c r₀) (volume.prod ν) ∧
      ∫ X, restB M κ₀ q a c r₀ X ∂(volume.prod ν) ≤ (1 + r₀) ^ dm E * Tail M ν κ₀ q a := by
  have hm := measurable_restB (κ₀ := κ₀) hM q a c r₀
  have h7 : Integrable (fun p => ∫ x, restB M κ₀ q a c r₀ (x, p)) ν := by
    refine Integrable.mono' (hT.const_mul ((1 + r₀) ^ dm E))
      hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => restB_nonneg hq _ _ _),
      (restB_section hM q a c hr p).2]
    exact restB_le hM hq a hr p
  have hint : Integrable (restB M κ₀ q a c r₀) (volume.prod ν) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun p => (restB_section hM q a c hr p).1, ?_⟩
    refine h7.congr (Eventually.of_forall fun p => integral_congr_ae (Eventually.of_forall fun x => ?_))
    beta_reduce
    rw [Real.norm_eq_abs, abs_of_nonneg (restB_nonneg hq _ _ _)]
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm _ hint, Tail, ← integral_const_mul]
  refine integral_mono h7 (hT.const_mul _) fun p => ?_
  beta_reduce
  rw [(restB_section hM q a c hr p).2]
  exact restB_le hM hq a hr p

end NewBody

/-! ## 14. The step for a main body -/

section MainStep

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ : Set E} {z : ℂ}

/-- The first body with the strength `s' b.s`; a new body has to overlap with it, and it may not overlap with
the others. -/
def LB (b : Body E P) (L : List (Body E P)) (s' : ℝ) : List (Bool × Body E P) :=
  (true, ⟨b.x, b.s * s', b.u, b.φ⟩) :: L.map fun c => (false, c)

lemma LB_snd (b : Body E P) (L : List (Body E P)) (s' : ℝ) :
    (LB b L s').map (fun c => c.2) = ⟨b.x, b.s * s', b.u, b.φ⟩ :: L := by
  simp [LB, Function.comp_def]

lemma LB_x (b : Body E P) (L : List (Body E P)) (s' : ℝ) :
    (LB b L s').map (fun c => c.2.x) = ((b :: L).map Body.pos).map Prod.fst := by
  simp [LB, Function.comp_def, Body.pos]

lemma LB_length (b : Body E P) (L : List (Body E P)) (s' : ℝ) : (LB b L s').length = L.length + 1 := by
  simp [LB]

lemma LB_chg (o : E × P → E × P → Prop) (b : Body E P) (L : List (Body E P)) (s' : ℝ) (X : E × P) :
    (LB b L s').map (fun c => chg o c.1 X c.2) = hit o (b.s * s') X b :: L.map (upd o X) := by
  simp only [LB, List.map_cons, List.map_map, Function.comp_def, chg_true, chg_false]
  rfl

lemma LB_fine {b : Body E P} {L : List (Body E P)} (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) {s' : ℝ}
    (hs : s' ∈ Ioc (0 : ℝ) 1) : ∀ c ∈ LB b L s', Fine M ν ρ κ₀ c.2 := by
  intro c hc
  have hb := hL b List.mem_cons_self
  rcases List.mem_cons.1 hc with h | h
  · rw [h]
    exact ⟨mul_nonneg hb.s0 hs.1.le, mul_le_one_aux hb.s1 hs.1.le hs.2, hb.meas, hb.norm, hb.good, hb.main⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    exact hL d (List.mem_cons_of_mem _ hd)

lemma LB_flag (b : Body E P) (L : List (Body E P)) (s' : ℝ) : ∀ c ∈ (LB b L s').tail, c.1 = false := by
  intro c hc
  rw [LB, List.tail_cons] at hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc
  rfl

lemma LB_adm {b : Body E P} {L : List (Body E P)} (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c)
    (hA : Adm Λ ε ((b :: L).map Body.pos)) {s' : ℝ} (hs : s' ∈ Ioc (0 : ℝ) 1) :
    Adm Λ ε (((LB b L s').map fun c => c.2).map Body.pos) := by
  have hb := hL b List.mem_cons_self
  rw [LB_snd]
  exact Adm.strength (s := b.s) hA (mul_nonneg hb.s0 hs.1.le) (mul_le_one_aux hb.s1 hs.1.le hs.2)

/-- The value of the state with a new body `q.2`, at the strength `q.1 b.s` of the first body. -/
noncomputable def chB (M : Model E P) (ν : Measure P) (H : E × P → ℂ) (b : Body E P) (L : List (Body E P))
    (q : ℝ × (E × P)) : ℂ :=
  Phi (volume.prod ν) M.o ν M.f₁ ((LB b L q.1).map fun c => chg M.o c.1 q.2 c.2)
    (fun X => H X * ((ex M.o 1 q.2 X : ℝ) : ℂ))

lemma measurable_chB (hM : M.Hyp ν ρ κ₀ ε G) {H : E × P → ℂ} (hH : Act (volume.prod ν) H) {b : Body E P}
    {L : List (Body E P)} (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) : Measurable (chB M ν H b L) := by
  have ho := hM.meas_o
  have hb := hL b List.mem_cons_self
  have h1 := measurable_Phi (lam := (volume : Measure E).prod ν) (ν := ν) ho hM.act₁.meas _
    ((fun q : ℝ × (E × P) => hit M.o (b.s * q.1) q.2 b) :: L.map fun c => fun q : ℝ × (E × P) => upd M.o q.2 c)
    rfl (by
      intro c hc
      rcases List.mem_cons.1 hc with h | h
      · rw [h]
        exact ⟨measurable_const, measurable_const.mul measurable_fst, ⟨b.u, fun _ => rfl⟩,
          (hb.meas.comp measurable_snd).mul
          (Complex.measurable_ofReal.comp (measurable_ov ho (measurable_const.prodMk measurable_snd)
            (measurable_snd.comp measurable_fst)))⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
        exact mbody_upd ho (mbody_const (hL d (List.mem_cons_of_mem _ hd)).ok) measurable_snd)
    (K := fun q X => H X * ((ex M.o 1 q.2 X : ℝ) : ℂ)) (h := fun _ X => ‖H X‖)
    ((hH.meas.comp measurable_snd).mul (measurable_ex ho measurable_const (measurable_snd.comp measurable_fst)
      measurable_snd)) (fun _ => hH.int.norm) fun q X => norm_mul_ex_le zero_le_one le_rfl _ _
  have h2 : chB M ν H b L = fun q => chB M ν H b L q := rfl
  rw [h2]
  simpa only [chB, LB_chg, List.map_cons, List.map_map, Function.comp_def] using h1

lemma exists_chB_le (hM : M.Hyp ν ρ κ₀ ε G) {H : E × P → ℂ} (hH : Act (volume.prod ν) H) {b : Body E P}
    {L : List (Body E P)} (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) :
    ∃ C : ℝ, ∀ q : ℝ × (E × P), q.1 ∈ Ioc (0 : ℝ) 1 → ‖chB M ν H b L q‖ ≤ C := by
  refine ⟨kf ν M.f₁ ^ (L.length + 1) * Real.exp (∫ X, ‖H X‖ ∂(volume.prod ν)), fun q hq => ?_⟩
  have h1 := norm_Phi_le (lam := (volume : Measure E).prod ν) (o := M.o) hM.act₁.int
    (ok_map_chg hM (LB_fine hL hq) q.2) hH.int.norm
    (H := fun X => H X * ((ex M.o 1 q.2 X : ℝ) : ℂ)) fun X => norm_mul_ex_le zero_le_one le_rfl _ _
  rwa [List.length_map, LB_length] at h1

/-- The part of the integral over a new main body, as a function of the strength and of its position. -/
noncomputable def newB (M : Model E P) (ν : Measure P) (Λ : Set E) (H : E × P → ℂ) (b : Body E P)
    (L : List (Body E P)) (r : ℝ × E) : ℂ :=
  ind Λ r.2 * Ins M (volume.prod ν) ν H ⟨r.2, 1, none, fun _ => 1⟩ [] (LB b L r.1)

lemma newB_eq (H : E × P → ℂ) (b : Body E P) (L : List (Body E P)) (r : ℝ × E) :
    ∫ p', ind Λ r.2 * M.f₁ p' * chB M ν H b L (r.1, (r.2, p')) ∂ν = newB M ν Λ H b L r := by
  rw [newB, Ins, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p' => ?_)
  simp only [chB, List.nil_append, lden]; ring

/-- **The equation for the first body**, with the new main bodies and the new bodies with other labels
separated. -/
lemma head_split (hM : M.Hyp ν ρ κ₀ ε G) (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) {b : Body E P}
    {L : List (Body E P)} (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) :
    Integrable (newB M ν Λ (act₀ M Λ z) b L) (unitInt.prod volume) ∧
    Integrable (fun q : ℝ × (E × P) => ind Λ q.2.1 * M.f₂ q.2.2 * chB M ν (act₀ M Λ z) b L q)
      (unitInt.prod (volume.prod ν)) ∧
    Phi (volume.prod ν) M.o ν M.f₁ (b :: L) (act₀ M Λ z) =
      (∫ p, b.φ p * lden M.f₁ b.u p ∂(lμ ν b.u)) * Phi (volume.prod ν) M.o ν M.f₁ L (act₀ M Λ z) -
        b.s * (z * ∫ r, newB M ν Λ (act₀ M Λ z) b L r ∂(unitInt.prod volume) +
          z * ∫ q : ℝ × (E × P), ind Λ q.2.1 * M.f₂ q.2.2 * chB M ν (act₀ M Λ z) b L q
            ∂(unitInt.prod (volume.prod ν))) := by
  have hH := act_act₀ hM hΛ hΛb z
  have hb := hL b List.mem_cons_self
  obtain ⟨C, hC⟩ := exists_chB_le hM hH hL
  have hm := measurable_chB hM hH hL
  have i1 := integrable_child_fun hΛ hΛb hM.act₁ hm hC
  have i2 := integrable_child_fun hΛ hΛb hM.act₂ hm hC
  have i3 : Integrable (newB M ν Λ (act₀ M Λ z) b L) (unitInt.prod volume) :=
    (integrable_main i1).congr (Eventually.of_forall fun r => newB_eq _ b L r)
  refine ⟨i3, i2, ?_⟩
  rw [Phi_head hM.meas_o hM.symm hM.act₁ hb.ok (fun c hc => (hL c (List.mem_cons_of_mem _ hc)).ok) hH]
  congr 2
  have h1 : ∫ r, newB M ν Λ (act₀ M Λ z) b L r ∂(unitInt.prod volume) =
      ∫ q : ℝ × (E × P), ind Λ q.2.1 * M.f₁ q.2.2 * chB M ν (act₀ M Λ z) b L q
        ∂(unitInt.prod (volume.prod ν)) := by
    rw [main_fubini i1]
    exact integral_congr_ae (Eventually.of_forall fun r => (newB_eq _ b L r).symm)
  rw [h1, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [chB, LB_chg]
  rw [act₀]
  ring

end MainStep

section MainBounds

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ : Set E} {z : ℂ}

/-- The factor for all near bodies together. -/
noncomputable def Bt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (κ₀ G : ℝ) : ℝ := Cn κ₀ G ^ (4 ^ dm E + 1)

lemma one_le_Bt (hM : M.Hyp ν ρ κ₀ ε G) : 1 ≤ Bt E κ₀ G := one_le_pow₀ (one_le_Cn hM)

lemma Cn_pow_le (hM : M.Hyp ν ρ κ₀ ε G) {n : ℕ} (hn : n ≤ 4 ^ dm E + 1) : Cn κ₀ G ^ n ≤ Bt E κ₀ G :=
  pow_le_pow_right₀ (one_le_Cn hM) hn

open Classical in
/-- `0` if a body of the list is near to `x'`, and `1` if not. -/
noncomputable def farI (ε : ℝ) (sk : List (E × ℝ)) (x' : E) : ℝ := if ∃ m ∈ sk, Near ε m.1 x' then 0 else 1

lemma measurableSet_nearL (ε : ℝ) (sk : List (E × ℝ)) : MeasurableSet {x' : E | ∃ m ∈ sk, Near ε m.1 x'} := by
  induction sk with
  | nil => simp
  | cons m sk ih =>
    have h1 : {x' : E | ∃ m' ∈ m :: sk, Near ε m'.1 x'} = {x' | Near ε m.1 x'} ∪ {x' | ∃ m' ∈ sk, Near ε m'.1 x'} := by
      ext x'; simp
    rw [h1]; exact (measurableSet_near ε m.1).union ih

lemma measurable_farI (ε : ℝ) (sk : List (E × ℝ)) : Measurable (farI ε sk) := by
  classical
  exact Measurable.ite (measurableSet_nearL ε sk) measurable_const measurable_const

lemma farI_of {sk : List (E × ℝ)} {x' : E} (h : ∃ m ∈ sk, Near ε m.1 x') : farI ε sk x' = 0 := by
  classical exact ite_eq_left h

lemma farI_of_not {sk : List (E × ℝ)} {x' : E} (h : ¬ ∃ m ∈ sk, Near ε m.1 x') : farI ε sk x' = 1 := by
  classical exact ite_eq_right h

/-- The part of the new main bodies that are not near to any body of the list. -/
noncomputable def mainB (M : Model E P) (ν : Measure P) (Λ : Set E) (ε : ℝ) (H : E × P → ℂ) (b : Body E P)
    (L : List (Body E P)) (r : ℝ × E) : ℂ :=
  ((farI ε ((b :: L).map Body.pos) r.2 * (ov near1 b.x r.2 * chiS Λ (L.map Body.pos) r.2) : ℝ) : ℂ) *
    Phi (volume.prod ν) M.o ν M.f₁ (⟨r.2, 1, none, fun _ => 1⟩ :: ⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L) H

lemma mainB_eq (hM : M.Hyp ν ρ κ₀ ε G) {H : E × P → ℂ} {b : Body E P}
    {L : List (Body E P)} (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) {r : ℝ × E} (hr : r.1 ∈ Ioc (0 : ℝ) 1) :
    ((farI ε ((b :: L).map Body.pos) r.2 : ℝ) : ℂ) * newB M ν Λ H b L r = mainB M ν Λ ε H b L r := by
  rw [mainB, newB]
  by_cases h : ∃ m ∈ (b :: L).map Body.pos, Near ε m.1 r.2
  · rw [farI_of h]; simp
  · rw [farI_of_not h]
    have hn : ∀ c ∈ LB b L r.1, ¬ Near ε c.2.x r.2 := by
      intro c hc hN
      refine h ?_
      have h1 : c.2.x ∈ (LB b L r.1).map fun c => c.2.x := List.mem_map.2 ⟨c, hc, rfl⟩
      rw [LB_x] at h1
      obtain ⟨m, hm, h2⟩ := List.mem_map.1 h1
      exact ⟨m, hm, by rw [h2]; exact hN⟩
    rw [ins_far_all hM (N := ⟨r.2, 1, none, fun _ => 1⟩) (fine_int zero_le_one le_rfl (good_one hM)) (LB_fine hL hr) hn,
      LB_snd]
    have h2 : ((LB b L r.1).map fun c => fac near1 c.1 c.2.s c.2.x r.2).prod =
        ov near1 b.x r.2 * (L.map fun c => ex near1 c.s c.x r.2).prod := by
      simp [LB, Function.comp_def, fac]
    have h3 : chiS Λ (L.map Body.pos) r.2 = Λ.indicator (fun _ => 1) r.2 *
        (L.map fun c => ex near1 c.s c.x r.2).prod := by
      simp [chiS, Function.comp_def, Body.pos]
    rw [h2, h3, ind]
    push_cast; ring

/-- The first body has to overlap with the new one: nothing if they are too far apart. -/
lemma chg_zero (hM : M.Hyp ν ρ κ₀ ε G) {L₂ : List (Bool × Body E P)} {lam : Measure (E × P)} {H : E × P → ℂ}
    {b : Body E P} (hb : Fine M ν ρ κ₀ b) {s' : ℝ} {L : List (Body E P)} (hL₂ : L₂ = LB b L s') {X : E × P}
    (h : ∀ p ∈ M.main, ¬ M.o (b.x, p) X) : Phi lam M.o ν M.f₁ (L₂.map fun c => chg M.o c.1 X c.2) H = 0 := by
  rw [hL₂, LB_chg]
  refine Phi_eq_zero ⟨_, List.mem_cons_self, ?_⟩ _
  have h1 := hb.ae_main hM
  have h2 : (hit M.o (b.s * s') X b).u = b.u := rfl
  rw [h2]
  filter_upwards [h1] with p hp
  rcases hp with hp | hp
  · simp [hit, ov_of_not (h p hp)]
  · rw [hp, mul_zero]

lemma V_LB_le (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) {b : Body E P} {L : List (Body E P)}
    (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) {s' : ℝ} (hs : s' ∈ Ioc (0 : ℝ) 1) :
    V M κ₀ t (t / ρ) a Λ [] (⟨b.x, b.s * s', b.u, b.φ⟩ :: L) ≤ V M κ₀ t (t / ρ) a Λ [] (b :: L) := by
  have hb := hL b List.mem_cons_self
  have h1 : R t Λ ((b.x, b.s * s') :: L.map Body.pos) ≤ R t Λ ((b.x, b.s) :: L.map Body.pos) :=
    R_mono_strength h.below h.t0.le h.hΛ h.hΛb (pos_mem fun c hc => hL c (List.mem_cons_of_mem _ hc))
      (mul_nonneg hb.s0 hs.1.le) (mul_le_of_le_one_right hb.s0 hs.2) hb.s1
  have h2 := price_nonneg (M := M) h.hM.κ1 h.t0 h.q0 (b :: L)
  have h3 : price M κ₀ t (t / ρ) (⟨b.x, b.s * s', b.u, b.φ⟩ :: L) = price M κ₀ t (t / ρ) (b :: L) := rfl
  rw [V, V, wS_nil, mul_one, mul_one, h3]
  exact mul_le_mul_of_nonneg_left h1 h2

/-- **The near bodies.** -/
lemma near_bound (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z) K) {b : Body E P} {L : List (Body E P)}
    (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) (hA : Adm Λ ε ((b :: L).map Body.pos)) {r : ℝ × E}
    (hr : r.1 ∈ Ioc (0 : ℝ) 1) :
    ‖(1 - ((farI ε ((b :: L).map Body.pos) r.2 : ℝ) : ℂ)) * newB M ν Λ (act₀ M Λ z) b L r‖ ≤
      {x' : E | dist b.x x' ≤ 2 ∧ ∃ m ∈ (b :: L).map Body.pos, Near ε m.1 x'}.indicator
        (fun _ => K * V M κ₀ t (t / ρ) a Λ [] (b :: L) * (t * κ₀ * refC E t * Bt E κ₀ G)) r.2 := by
  classical
  have hM := h.hM
  have hV := (V_pos h (S := []) (by simp) hL).le
  have hB := zero_le_one.trans (one_le_Bt (E := E) hM)
  have hκ0 := zero_le_one.trans hM.κ1
  have ht := h.t0
  have hC0 : 0 ≤ K * V M κ₀ t (t / ρ) a Λ [] (b :: L) * (t * κ₀ * refC E t * Bt E κ₀ G) := by
    have := refC_nonneg (E := E) h.t0.le; positivity
  by_cases h1 : ∃ m ∈ (b :: L).map Body.pos, Near ε m.1 r.2
  swap
  · rw [farI_of_not h1]
    simp only [Complex.ofReal_one, sub_self, zero_mul, norm_zero]
    exact indicator_nonneg (fun _ _ => hC0) _
  rw [farI_of h1, Complex.ofReal_zero, sub_zero, one_mul]
  by_cases h2 : dist b.x r.2 ≤ 2
  swap
  · have h3 : newB M ν Λ (act₀ M Λ z) b L r = 0 := by
      rw [← newB_eq]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun p' => ?_)
      by_cases hp' : p' ∈ M.main
      · have h4 : chB M ν (act₀ M Λ z) b L (r.1, (r.2, p')) = 0 :=
          chg_zero hM (hL b List.mem_cons_self) rfl fun p hp h5 => h2 (by
            have := hM.shell p hp p' hp' _ _ h5; have := hM.ε1; linarith)
        simp [h4]
      · simp [hM.supp₁ p' hp']
    rw [h3, norm_zero]; exact indicator_nonneg (fun _ _ => hC0) _
  have h3 : r.2 ∈ {x' : E | dist b.x x' ≤ 2 ∧ ∃ m ∈ (b :: L).map Body.pos, Near ε m.1 x'} := ⟨h2, h1⟩
  rw [indicator_of_mem h3]
  by_cases h4 : r.2 ∈ Λ
  swap
  · rw [newB, ind_of_notMem h4, zero_mul, norm_zero]; exact hC0
  have h5 := ins_state h hK0 hK (S := []) Frn.nil (LB_fine hL hr) (LB_flag b L r.1) (LB_adm hL hA hr)
    (N := ⟨r.2, 1, none, fun _ => 1⟩) (fine_int zero_le_one le_rfl (good_one hM)) h4 rfl
  have h6 := Cn_pow_le (E := E) hM (hA.nn_le hM.ε0 hM.ε1 r.2)
  have h7 := R_cons_le h.below ht.le h.hΛ h.hΛb (m := (r.2, 1)) zero_le_one le_rfl (sk := ((LB b L r.1).map fun c => c.2).map Body.pos)
    fun m hm => ⟨(LB_adm hL hA hr).s0 m hm, (LB_adm hL hA hr).s1 m hm⟩
  have h8 := V_LB_le h hL hr
  rw [LB_x, LB_snd, wS_nil, mul_one, bwK_none rfl] at h5
  rw [LB_snd] at h7
  have h9 := price_nonneg (M := M) hM.κ1 ht h.q0 (⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L)
  have hBn0 : 0 ≤ Cn κ₀ G := zero_le_one.trans (one_le_Cn hM)
  have hR0 : 0 ≤ R t Λ (List.map Body.pos (⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L)) :=
    (R_pos h.below ht.le h.hΛ h.hΛb (pos_mem fun c hc => by
      have := LB_fine hL hr
      rw [← LB_snd] at hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      exact this d hd)).le
  rw [newB, norm_mul]
  calc _ ≤ 1 * (K * (refC E t * R t Λ (List.map Body.pos (⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L))) * (t * κ₀) *
          Bt E κ₀ G * price M κ₀ t (t / ρ) (⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L)) := by
        refine mul_le_mul (norm_ind_le _) (h5.trans ?_) (norm_nonneg _) zero_le_one
        have h10 := refC_nonneg (E := E) h.t0.le
        gcongr
        exact h7
    _ = K * V M κ₀ t (t / ρ) a Λ [] (⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L) *
          (t * κ₀ * refC E t * Bt E κ₀ G) := by
        rw [V, wS_nil]; ring
    _ ≤ _ := by
        have h10 := refC_nonneg (E := E) h.t0.le
        gcongr

/-- **New bodies that are not main bodies.** -/
lemma rest_bound (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z) K) {b : Body E P} {L : List (Body E P)}
    (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) (hA : Adm Λ ε ((b :: L).map Body.pos)) {q : ℝ × (E × P)}
    (hq : q.1 ∈ Ioc (0 : ℝ) 1) :
    ‖ind Λ q.2.1 * M.f₂ q.2.2 * chB M ν (act₀ M Λ z) b L q‖ ≤
      K * V M κ₀ t (t / ρ) a Λ [] (b :: L) * restB M κ₀ (t / ρ) a b.x 1 q.2 := by
  classical
  have hM := h.hM
  have hV := (V_pos h (S := []) (by simp) hL).le
  have hrB := restB_nonneg (M := M) (κ₀ := κ₀) (a := a) h.q0 b.x 1 q.2
  by_cases h1 : dist b.x q.2.1 ≤ 1 + M.rad q.2.2
  swap
  · have h2 : chB M ν (act₀ M Λ z) b L q = 0 :=
      chg_zero hM (hL b List.mem_cons_self) rfl fun p hp h3 => h1 (by
        have := hM.range _ _ _ _ h3; have := hM.rad_main p hp; linarith)
    rw [h2, mul_zero, norm_zero]; positivity
  have h2 : q.2.1 ∈ closedBall b.x (1 + M.rad q.2.2) := by rw [mem_closedBall, dist_comm]; exact h1
  by_cases hmn : q.2.2 ∈ M.main
  · rw [hM.supp₂ _ hmn, mul_zero, zero_mul, norm_zero]; positivity
  have h3 := rest_state h hK0 hK (S := []) Frn.nil (LB_fine hL hq) (LB_adm hL hA hq) q.2.1 hmn
  have h4 := price_factor_le hM (a := a) h.q0 (LB_adm hL hA hq) q.2.1 q.2.2
  have h5 := V_LB_le h hL hq
  have h6 : ((List.map (fun c => c.2) (LB b L q.1)).map Body.pos).map Prod.fst =
      (LB b L q.1).map fun c => c.2.x := by simp [Function.comp_def, Body.pos]
  rw [h6] at h4
  rw [LB_snd] at h3
  have h7 : 0 ≤ V M κ₀ t (t / ρ) a Λ [] (⟨b.x, b.s * q.1, b.u, b.φ⟩ :: L) := (V_pos h (S := []) (by simp) fun c hc => by
      rw [← LB_snd] at hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      exact LB_fine hL hq d hd).le
  have h8 := (Tw_pos (M := M) (κ₀ := κ₀) (a := a) h.q0 q.2.2).le
  have h9 := (wgt_pos (M := M) h.q0 a 1 q.2.2).le
  have hκ0 := zero_le_one.trans hM.κ1
  rw [restB, indicator_of_mem h2, mul_one, norm_mul, norm_mul]
  calc _ ≤ 1 * ‖M.f₂ q.2.2‖ * (K * V M κ₀ t (t / ρ) a Λ [] (b :: L) * Tw M κ₀ (t / ρ) a q.2.2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_ind_le _) (norm_nonneg _)) (h3.trans ?_)
          (norm_nonneg _) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h5 hK0) h4 (by positivity) (by positivity)
    _ = _ := by ring

end MainBounds

section MainStep2

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ : Set E} {z : ℂ}

/-- The bound for the new main bodies away from contact: the corresponding term of the one-size gas. -/
noncomputable def refB (M : Model E P) (κ₀ t q : ℝ) (Λ : Set E) (b : Body E P) (L : List (Body E P))
    (r : ℝ × E) : ℝ :=
  price M κ₀ t q (b :: L) * (t * (b.s * ov near1 b.x r.2 * chiS Λ (L.map Body.pos) r.2) *
    R t Λ ((r.2, 1) :: (b.x, b.s * r.1) :: L.map Body.pos))

/-- **The new main bodies away from contact.** For any function `g` of the lists that is bounded by the
weights. -/
lemma main_bound (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) {K : ℝ} {b : Body E P} {L : List (Body E P)}
    (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) (hA : Adm Λ ε ((b :: L).map Body.pos)) {r : ℝ × E}
    (hr : r.1 ∈ Ioc (0 : ℝ) 1) {g : ℂ}
    (hg : Adm Λ ε ((⟨b.x, b.s * r.1, b.u, b.φ⟩ :: ⟨r.2, 1, none, fun _ => 1⟩ :: L : List (Body E P)).map Body.pos) →
      ‖g‖ ≤ K * V M κ₀ t (t / ρ) a Λ [] (⟨r.2, 1, none, fun _ => 1⟩ :: ⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L)) :
    ‖(b.s : ℂ) * (((ov near1 b.x r.2 * chiS Λ (L.map Body.pos) r.2 : ℝ) : ℂ) * g)‖ ≤
      K * refB M κ₀ t (t / ρ) Λ b L r := by
  have hM := h.hM
  have hb := hL b List.mem_cons_self
  have hfull : ∀ m ∈ L.map Body.pos, m.2 = 1 := hA.full
  have hχ := isWeight_chiS h.hΛ (sk := L.map Body.pos) (pos_mem fun c hc => hL c (List.mem_cons_of_mem _ hc))
  have ho := ov_nonneg (o := near1) b.x r.2
  by_cases h1 : chiS Λ (L.map Body.pos) r.2 = 0
  · rw [refB, h1]; simp
  have h2 : r.2 ∈ Λ := by
    by_contra h3
    exact h1 (by rw [chiS, indicator_of_notMem h3, zero_mul])
  have h3 : ∀ m ∈ L.map Body.pos, 1 - ε ≤ dist m.1 r.2 := by
    intro m hm
    by_contra h4
    refine h1 ?_
    have h5 : ((L.map Body.pos).map fun m => ex near1 m.2 m.1 r.2).prod = 0 := by
      refine List.prod_eq_zero (List.mem_map.2 ⟨m, hm, ?_⟩)
      have h6 : near1 m.1 r.2 := by rw [near1]; have := hM.ε0; linarith
      rw [hfull m hm, ex, ov_of h6]; ring
    rw [chiS, h5, mul_zero]
  have h4 : Adm Λ ε ((⟨b.x, b.s * r.1, b.u, b.φ⟩ :: ⟨r.2, 1, none, fun _ => 1⟩ :: L : List (Body E P)).map Body.pos) := by
    have h5 : Adm Λ ε ((b.x, b.s * r.1) :: L.map Body.pos) :=
      Adm.strength (s := b.s) hA (mul_nonneg hb.s0 hr.1.le) (mul_le_one_aux hb.s1 hr.1.le hr.2)
    exact h5.insert h2 h3
  have h5 := hg h4
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hb.s0, abs_of_nonneg (mul_nonneg ho (hχ.nonneg _))]
  have h6 : V M κ₀ t (t / ρ) a Λ [] (⟨r.2, 1, none, fun _ => 1⟩ :: ⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L) =
      price M κ₀ t (t / ρ) (b :: L) * (t * R t Λ ((r.2, 1) :: (b.x, b.s * r.1) :: L.map Body.pos)) := by
    have e1 : bw M κ₀ t (t / ρ) (⟨r.2, 1, none, fun _ => 1⟩ : Body E P) = t := by
      rw [bw_none rfl, cst_of_plain plain_one, mul_one]
    have e2 : price M κ₀ t (t / ρ) (⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L) = price M κ₀ t (t / ρ) (b :: L) := rfl
    rw [V, wS_nil, mul_one, price_cons, e1, e2]
    simp only [List.map_cons, Body.pos]
    ring
  rw [h6] at h5
  calc _ ≤ b.s * (ov near1 b.x r.2 * chiS Λ (L.map Body.pos) r.2 * (K * (
        price M κ₀ t (t / ρ) (b :: L) * (t * R t Λ ((r.2, 1) :: (b.x, b.s * r.1) :: L.map Body.pos))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (mul_nonneg ho (hχ.nonneg _))) hb.s0
    _ = _ := by rw [refB]; ring

lemma refB_integral (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) {b : Body E P} {L : List (Body E P)}
    (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) : Integrable (refB M κ₀ t (t / ρ) Λ b L) (unitInt.prod volume) ∧
      ∫ r, refB M κ₀ t (t / ρ) Λ b L r ∂(unitInt.prod volume) = price M κ₀ t (t / ρ) (b :: L) *
        (R t Λ ((b :: L).map Body.pos) - R t Λ (L.map Body.pos)) := by
  have hb := hL b List.mem_cons_self
  have h1 := pos_mem fun c hc => hL c (List.mem_cons_of_mem _ hc)
  have h2 := integrable_R (t := t) h.hΛ h.hΛb (x := b.x) hb.s0 hb.s1 h1
  have h3 := R_sub (t := t) h.hΛ h.hΛb (x := b.x) hb.s0 hb.s1 h1
  refine ⟨h2.const_mul _, ?_⟩
  have h4 : (b :: L).map Body.pos = (b.x, b.s) :: L.map Body.pos := rfl
  rw [h4, h3, ← integral_const_mul]
  rfl

/-- The error of one step for a main body. -/
noncomputable def ηB (M : Model E P) (ν : Measure P) (ρ κ₀ ε G t a : ℝ) : ℝ :=
  t * κ₀ * refC E t * Bt E κ₀ G * ((17 ^ dm E + 1) * (cs E * ε)) +
    2 ^ dm E * Tail M ν κ₀ (t / ρ) a

/-- **The equation for a main body**: first term, new main bodies away from contact, and a small rest. -/
theorem step_main (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) (hz : ‖z‖ ≤ 1) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z) K)
    (hT : Integrable (fun p => ‖M.f₂ p‖ * (Tw M κ₀ (t / ρ) a p * gr M p * vb E)) ν) {b : Body E P}
    {L : List (Body E P)} (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) (hA : Adm Λ ε ((b :: L).map Body.pos)) :
    Integrable (mainB M ν Λ ε (act₀ M Λ z) b L) (unitInt.prod volume) ∧
    ∃ Er : ℂ, ‖Er‖ ≤ K * V M κ₀ t (t / ρ) a Λ [] (b :: L) * ηB M ν ρ κ₀ ε G t a ∧
      Phi (volume.prod ν) M.o ν M.f₁ (b :: L) (act₀ M Λ z) =
        (∫ p, b.φ p * lden M.f₁ b.u p ∂(lμ ν b.u)) * Phi (volume.prod ν) M.o ν M.f₁ L (act₀ M Λ z) -
          z * ∫ r, (b.s : ℂ) * mainB M ν Λ ε (act₀ M Λ z) b L r ∂(unitInt.prod volume) + Er := by
  have hM := h.hM
  have hb := hL b List.mem_cons_self
  have hH := act_act₀ hM h.hΛ h.hΛb z
  obtain ⟨i1, i2, heq⟩ := head_split (z := z) hM h.hΛ h.hΛb hL
  set sk := (b :: L).map Body.pos with hsk
  have hfm := measurable_farI ε sk
  have hfle : ∀ x', ‖((farI ε sk x' : ℝ) : ℂ)‖ ≤ 1 := fun x' => by
    by_cases h1 : ∃ m ∈ sk, Near ε m.1 x'
    · rw [farI_of h1]; simp
    · rw [farI_of_not h1]; simp
  have i3 : Integrable (fun r : ℝ × E => ((farI ε sk r.2 : ℝ) : ℂ) * newB M ν Λ (act₀ M Λ z) b L r)
      (unitInt.prod volume) := by
    refine i1.mono ((Complex.measurable_ofReal.comp (hfm.comp
      measurable_snd)).aestronglyMeasurable.mul i1.aestronglyMeasurable) (Eventually.of_forall fun r => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hfle _)
  have hae : (fun r : ℝ × E => ((farI ε sk r.2 : ℝ) : ℂ) * newB M ν Λ (act₀ M Λ z) b L r) =ᵐ[unitInt.prod volume]
      mainB M ν Λ ε (act₀ M Λ z) b L := by
    filter_upwards [ae_unit_prod] with r hr
    exact mainB_eq hM hL hr
  have i4 : Integrable (mainB M ν Λ ε (act₀ M Λ z) b L) (unitInt.prod volume) := i3.congr hae
  refine ⟨i4, ?_⟩
  set Nn := ∫ r : ℝ × E, (1 - ((farI ε sk r.2 : ℝ) : ℂ)) * newB M ν Λ (act₀ M Λ z) b L r
    ∂(unitInt.prod volume) with hNn
  set Nr := ∫ q : ℝ × (E × P), ind Λ q.2.1 * M.f₂ q.2.2 * chB M ν (act₀ M Λ z) b L q
    ∂(unitInt.prod (volume.prod ν)) with hNr
  have hV := (V_pos h (S := []) (by simp) hL).le
  have hκ0 := zero_le_one.trans hM.κ1
  have ht := h.t0
  have hB := zero_le_one.trans (one_le_Bt (E := E) hM)
  have hsum : ∫ r, newB M ν Λ (act₀ M Λ z) b L r ∂(unitInt.prod volume) =
      ∫ r, mainB M ν Λ ε (act₀ M Λ z) b L r ∂(unitInt.prod volume) + Nn := by
    have i5 : Integrable (fun r : ℝ × E => (1 - ((farI ε sk r.2 : ℝ) : ℂ)) *
        newB M ν Λ (act₀ M Λ z) b L r) (unitInt.prod volume) := by
      refine (i1.sub i3).congr (Eventually.of_forall fun r => ?_)
      simp only [Pi.sub_apply]; ring
    rw [← integral_congr_ae hae, hNn, ← integral_add i3 i5]
    exact integral_congr_ae (Eventually.of_forall fun r => by ring)
  -- the near bodies
  have bN : ‖Nn‖ ≤ K * V M κ₀ t (t / ρ) a Λ [] (b :: L) *
      (t * κ₀ * refC E t * Bt E κ₀ G * ((17 ^ dm E + 1) * (cs E * ε))) := by
    set N : Set E := {x' : E | dist b.x x' ≤ 2 ∧ ∃ m ∈ sk, Near ε m.1 x'} with hN
    have hNm : MeasurableSet N :=
      (measurableSet_le (measurable_const.dist measurable_id) measurable_const).inter (measurableSet_nearL ε sk)
    have hNv : volume N ≠ ∞ := measure_ne_top_of_subset (fun x' hx' => by
      rw [mem_closedBall, dist_comm]; exact hx'.1) (measure_closedBall_lt_top (x := b.x) (r := (2 : ℝ))).ne
    set c := K * V M κ₀ t (t / ρ) a Λ [] (b :: L) * (t * κ₀ * refC E t * Bt E κ₀ G) with hc
    have hc0 : 0 ≤ c := by have := refC_nonneg (E := E) h.t0.le; positivity
    have i6 : Integrable (N.indicator fun _ => c) := (integrable_indicator_iff hNm).2 (integrableOn_const hNv)
    refine (norm_integral_le_of_norm_le (g := fun r : ℝ × E => (1 : ℝ) * N.indicator (fun _ => c) r.2)
      ((integrable_const (1 : ℝ)).mul_prod i6) ?_).trans ?_
    · filter_upwards [ae_unit_prod] with r hr
      rw [one_mul]; exact near_bound h hK0 hK hL hA hr
    · have h4 : ∫ x, N.indicator (fun _ => c) x = volume.real N * c := by
        rw [integral_indicator hNm, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
      rw [integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun x => N.indicator (fun _ => c) x), h4]
      have h1 := hA.volume_le hM.ε0 hM.εh b.x (R := 2) (by norm_num)
      have h2 : (4 * 2 + 9 : ℝ) = 17 := by norm_num
      rw [h2] at h1
      have h3 : ∫ _ : ℝ, (1 : ℝ) ∂unitInt = 1 := by simp
      rw [h3, one_mul]
      calc _ ≤ (17 ^ dm E + 1) * (cs E * ε) * c := mul_le_mul_of_nonneg_right h1 hc0
        _ = _ := by rw [hc]; ring
  -- the bodies with other labels
  have bR : ‖Nr‖ ≤ K * V M κ₀ t (t / ρ) a Λ [] (b :: L) * (2 ^ dm E * Tail M ν κ₀ (t / ρ) a) := by
    obtain ⟨i7, h1⟩ := restB_integral hM h.q0 hT b.x (r₀ := 1) zero_le_one
    refine (norm_integral_le_of_norm_le (g := fun q : ℝ × (E × P) => (1 : ℝ) *
      (K * V M κ₀ t (t / ρ) a Λ [] (b :: L) * restB M κ₀ (t / ρ) a b.x 1 q.2))
      ((integrable_const (1 : ℝ)).mul_prod (i7.const_mul _)) ?_).trans ?_
    · filter_upwards [ae_unit_prod] with q hq
      rw [one_mul]; exact rest_bound h hK0 hK hL hA hq
    · rw [integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun X => K * V M κ₀ t (t / ρ) a Λ [] (b :: L) *
        restB M κ₀ (t / ρ) a b.x 1 X), integral_const_mul]
      have h2 : ((1 : ℝ) + 1) = 2 := by norm_num
      rw [h2] at h1
      have h3 : ∫ _ : ℝ, (1 : ℝ) ∂unitInt = 1 := by simp
      rw [h3, one_mul]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine ⟨-(b.s * (z * Nn + z * Nr)), ?_, ?_⟩
  · rw [norm_neg, ← mul_add, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.s0]
    have h1 : 0 ≤ ‖Nn + Nr‖ := norm_nonneg _
    calc b.s * (‖z‖ * ‖Nn + Nr‖) ≤ 1 * (1 * ‖Nn + Nr‖) := by gcongr; exact hb.s1
      _ ≤ ‖Nn‖ + ‖Nr‖ := by rw [one_mul, one_mul]; exact norm_add_le _ _
      _ ≤ _ := add_le_add bN bR
      _ = _ := by rw [ηB]; ring
  · rw [heq, hsum, integral_const_mul]; ring

end MainStep2

section Contract

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ : Set E} {z : ℂ}

/-- The integral of the bound over all positions and strengths. -/
lemma main_integral_le (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) (hz : ‖z‖ ≤ 1) {K : ℝ}
    {b : Body E P} {L : List (Body E P)} (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) {F : ℝ × E → ℂ}
    (hF : ∀ r : ℝ × E, r.1 ∈ Ioc (0 : ℝ) 1 → ‖F r‖ ≤ K * refB M κ₀ t (t / ρ) Λ b L r) :
    ‖z * ∫ r, F r ∂(unitInt.prod volume)‖ ≤ K * (price M κ₀ t (t / ρ) (b :: L) *
      (R t Λ ((b :: L).map Body.pos) - R t Λ (L.map Body.pos))) := by
  obtain ⟨i1, h1⟩ := refB_integral h hL
  rw [norm_mul, ← h1, ← integral_const_mul]
  have h2 : ‖∫ r, F r ∂(unitInt.prod volume)‖ ≤ ∫ r, K * refB M κ₀ t (t / ρ) Λ b L r ∂(unitInt.prod volume) := by
    refine norm_integral_le_of_norm_le (i1.const_mul K) ?_
    filter_upwards [ae_unit_prod] with r hr
    exact hF r hr
  calc _ ≤ 1 * ‖∫ r, F r ∂(unitInt.prod volume)‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h2

/-- **The gain of the one-size gas**: first term and new bodies away from contact. -/
lemma gain (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) {b : Body E P} {L : List (Body E P)}
    (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) :
    ρ / t * R t Λ (L.map Body.pos) + (R t Λ ((b :: L).map Body.pos) - R t Λ (L.map Body.pos)) ≤
      (1 - (1 - ρ / t) / refC E t) * R t Λ ((b :: L).map Body.pos) := by
  have hb := hL b List.mem_cons_self
  have ht := h.t0
  have hC := one_le_refC h.below ht.le
  have hC0 : 0 < refC E t := zero_lt_one.trans_le hC
  have h1 : R t Λ ((b :: L).map Body.pos) ≤ refC E t * R t Λ (L.map Body.pos) := by
    rw [List.map_cons]
    exact R_cons_le h.below ht.le h.hΛ h.hΛb (m := b.pos) hb.s0 hb.s1 (pos_mem fun c hc => hL c (List.mem_cons_of_mem _ hc))
  have h2 : 0 ≤ 1 - ρ / t := by rw [sub_nonneg, div_le_one ht]; exact h.ρt.le
  have h3 : R t Λ ((b :: L).map Body.pos) / refC E t ≤ R t Λ (L.map Body.pos) := by
    rw [div_le_iff₀ hC0, mul_comm]; exact h1
  have h4 := mul_le_mul_of_nonneg_left h3 h2
  have h5 : (1 - ρ / t) / refC E t * R t Λ ((b :: L).map Body.pos) =
      (1 - ρ / t) * (R t Λ ((b :: L).map Body.pos) / refC E t) := by ring
  linarith [h5]

lemma bnd_new (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) {K : ℝ}
    (hK : Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z) K) {b : Body E P} {L : List (Body E P)}
    (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) {r : ℝ × E} (hr : r.1 ∈ Ioc (0 : ℝ) 1)
    (hA : Adm Λ ε ((⟨b.x, b.s * r.1, b.u, b.φ⟩ :: ⟨r.2, 1, none, fun _ => 1⟩ :: L : List (Body E P)).map Body.pos)) :
    ‖Phi (volume.prod ν) M.o ν M.f₁ (⟨r.2, 1, none, fun _ => 1⟩ :: ⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L) (act₀ M Λ z)‖ ≤
      K * V M κ₀ t (t / ρ) a Λ [] (⟨r.2, 1, none, fun _ => 1⟩ :: ⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L) := by
  have hM := h.hM
  have hb := hL b List.mem_cons_self
  have hperm : (⟨r.2, 1, none, fun _ => 1⟩ :: ⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L : List (Body E P)).Perm
      (⟨b.x, b.s * r.1, b.u, b.φ⟩ :: ⟨r.2, 1, none, fun _ => 1⟩ :: L) := List.Perm.swap _ _ _
  have hf : ∀ c ∈ (⟨r.2, 1, none, fun _ => 1⟩ :: ⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L : List (Body E P)), Fine M ν ρ κ₀ c := by
    intro c hc
    rcases List.mem_cons.1 hc with h1 | h1
    · rw [h1]; exact fine_int zero_le_one le_rfl (good_one hM)
    · rcases List.mem_cons.1 h1 with h2 | h2
      · rw [h2]
        exact ⟨mul_nonneg hb.s0 hr.1.le, mul_le_one_aux hb.s1 hr.1.le hr.2, hb.meas, hb.norm, hb.good, hb.main⟩
      · exact hL c (List.mem_cons_of_mem _ h2)
  rw [Phi_perm hM.meas_o hM.act₁ hperm (fun c hc => (hf c hc).ok) h.act, V_perm hperm]
  exact hK [] _ Frn.nil (fun c hc => hf c (hperm.mem_iff.2 hc)) hA

/-- The total weight of a label. -/
lemma tot_le (hM : M.Hyp ν ρ κ₀ ε G) (hρ : 0 < ρ) (ht : 0 < t) {b : Body E P} (hb : Fine M ν ρ κ₀ b) :
    ‖∫ p, b.φ p * lden M.f₁ b.u p ∂(lμ ν b.u)‖ ≤ bw M κ₀ t (t / ρ) b * (ρ / t) := by
  cases hu : b.u with
  | none =>
    rw [bw_none hu]
    refine ((hb.good hu).int_le hM).trans (le_of_eq ?_)
    field_simp
  | some p =>
    rw [bw_some hu]
    have h1 : t / ρ * (ρ / t) = 1 := by field_simp
    rw [h1]
    have h2 := norm_integral_le_of_norm_le_const (μ := Measure.dirac p) (C := 1)
      (f := fun p' => b.φ p' * lden M.f₁ (some p) p') (Eventually.of_forall fun p' => by
        simp only [lden, mul_one]; exact hb.norm p')
    simpa [lμ] using h2

/-- **Contraction for states with main bodies only.** -/
theorem main_le (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) (hz : ‖z‖ ≤ 1) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z) K)
    (hT : Integrable (fun p => ‖M.f₂ p‖ * (Tw M κ₀ (t / ρ) a p * gr M p * vb E)) ν) {b : Body E P}
    {L : List (Body E P)} (hL : ∀ c ∈ b :: L, Fine M ν ρ κ₀ c) (hA : Adm Λ ε ((b :: L).map Body.pos)) :
    ‖Phi (volume.prod ν) M.o ν M.f₁ (b :: L) (act₀ M Λ z)‖ ≤
      (1 - (1 - ρ / t) / refC E t + ηB M ν ρ κ₀ ε G t a) * (K * V M κ₀ t (t / ρ) a Λ [] (b :: L)) := by
  have hM := h.hM
  have hb := hL b List.mem_cons_self
  have ht := h.t0
  have hL' : ∀ c ∈ L, Fine M ν ρ κ₀ c := fun c hc => hL c (List.mem_cons_of_mem _ hc)
  obtain ⟨_, Er, hEr, heq⟩ := step_main h hz hK0 hK hT hL hA
  have hp := price_nonneg (M := M) hM.κ1 ht h.q0 (b :: L)
  have hpL := price_nonneg (M := M) hM.κ1 ht h.q0 L
  have hc0 := (bw_pos (M := M) hM.κ1 ht h.q0 b).le
  -- the first term
  have n1 : ‖(∫ p, b.φ p * lden M.f₁ b.u p ∂(lμ ν b.u)) * Phi (volume.prod ν) M.o ν M.f₁ L (act₀ M Λ z)‖ ≤
      K * (price M κ₀ t (t / ρ) (b :: L) * (ρ / t * R t Λ (L.map Body.pos))) := by
    have h1 : ‖Phi (volume.prod ν) M.o ν M.f₁ L (act₀ M Λ z)‖ ≤ K * V M κ₀ t (t / ρ) a Λ [] L :=
      hK [] L Frn.nil hL' (hA.sublist (by simp))
    rw [norm_mul]
    have hq' : 0 ≤ ρ / t := (div_pos h.ρ0 ht).le
    calc _ ≤ (bw M κ₀ t (t / ρ) b * (ρ / t)) * (K * V M κ₀ t (t / ρ) a Λ [] L) :=
          mul_le_mul (tot_le hM h.ρ0 ht hb) h1 (norm_nonneg _) (mul_nonneg hc0 hq')
      _ = _ := by rw [V, wS_nil, price_cons]; ring
  -- the new bodies away from contact
  have n2 := main_integral_le h hz (K := K) hL
    (F := fun r => (b.s : ℂ) * mainB M ν Λ ε (act₀ M Λ z) b L r) (fun r hr => by
      have h1 := main_bound h (K := K) hL hA hr
        (g := ((farI ε ((b :: L).map Body.pos) r.2 : ℝ) : ℂ) * Phi (volume.prod ν) M.o ν M.f₁
          (⟨r.2, 1, none, fun _ => 1⟩ :: ⟨b.x, b.s * r.1, b.u, b.φ⟩ :: L) (act₀ M Λ z)) (fun hA' => by
          rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (bnd_new h hK hL hr hA')
          by_cases h2 : ∃ m ∈ (b :: L).map Body.pos, Near ε m.1 r.2
          · rw [farI_of h2]; simp
          · rw [farI_of_not h2]; simp)
      refine le_of_eq_of_le (congrArg _ ?_) h1
      rw [mainB]; push_cast; ring)
  have n3 := gain h hL
  rw [heq]
  have h3 : 0 ≤ K * price M κ₀ t (t / ρ) (b :: L) := by positivity
  calc _ ≤ K * (price M κ₀ t (t / ρ) (b :: L) * (ρ / t * R t Λ (L.map Body.pos))) +
        K * (price M κ₀ t (t / ρ) (b :: L) *
          (R t Λ ((b :: L).map Body.pos) - R t Λ (L.map Body.pos))) +
        K * V M κ₀ t (t / ρ) a Λ [] (b :: L) * ηB M ν ρ κ₀ ε G t a :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add n1 n2)) hEr)
    _ = K * price M κ₀ t (t / ρ) (b :: L) * (ρ / t * R t Λ (L.map Body.pos) +
          (R t Λ ((b :: L).map Body.pos) - R t Λ (L.map Body.pos))) +
        K * V M κ₀ t (t / ρ) a Λ [] (b :: L) * ηB M ν ρ κ₀ ε G t a := by ring
    _ ≤ K * price M κ₀ t (t / ρ) (b :: L) * ((1 - (1 - ρ / t) / refC E t) *
          R t Λ ((b :: L).map Body.pos)) +
        K * V M κ₀ t (t / ρ) a Λ [] (b :: L) * ηB M ν ρ κ₀ ε G t a :=
        add_le_add (mul_le_mul_of_nonneg_left n3 h3) le_rfl
    _ = _ := by
        have h4 : V M κ₀ t (t / ρ) a Λ [] (b :: L) = price M κ₀ t (t / ρ) (b :: L) *
            R t Λ ((b :: L).map Body.pos) := by rw [V, wS_nil, mul_one]
        rw [h4]; ring

/-! ### The step for a body with a fixed label -/

/-- The integral of the exponential weight over the strength. -/
lemma integral_unit_exp (c : ℝ) : Integrable (fun s : ℝ => Real.exp (c * s)) unitInt ∧
    c * ∫ s, Real.exp (c * s) ∂unitInt = Real.exp c - 1 := by
  have hc : Continuous fun s : ℝ => c * Real.exp (c * s) := by fun_prop
  have hc' : Continuous fun s : ℝ => Real.exp (c * s) := by fun_prop
  have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Real.exp (c * s)) (c * Real.exp (c * s)) s := by
    intro s _
    have := ((hasDerivAt_id s).const_mul c).exp
    refine this.congr_deriv ?_
    simp; ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at h2
  refine ⟨((hc'.intervalIntegrable 0 1).1), ?_⟩
  rw [← integral_const_mul, unitInt, h2]
  simp

/-- The bodies of the list, none of which is singled out. -/
def LA (L : List (Body E P)) : List (Bool × Body E P) := L.map fun c => (false, c)

lemma LA_snd (L : List (Body E P)) : (LA L).map (fun c => c.2) = L := by simp [LA, Function.comp_def]

lemma LA_x (L : List (Body E P)) : (LA L).map (fun c => c.2.x) = (L.map Body.pos).map Prod.fst := by
  simp [LA, Function.comp_def, Body.pos]

lemma LA_chg (o : E × P → E × P → Prop) (L : List (Body E P)) (X : E × P) :
    (LA L).map (fun c => chg o c.1 X c.2) = L.map (upd o X) := by
  simp only [LA, List.map_map, Function.comp_def, chg_false]

lemma LA_fine {L : List (Body E P)} (hL : ∀ c ∈ L, Fine M ν ρ κ₀ c) : ∀ c ∈ LA L, Fine M ν ρ κ₀ c.2 := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  exact hL d hd

lemma LA_flag (L : List (Body E P)) : ∀ c ∈ (LA L).tail, c.1 = false := by
  intro c hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 (List.mem_of_mem_tail hc)
  rfl

/-- The factor of a new body in the presence of the bodies with fixed labels, one of which it has to overlap
with, is a good test function of its label. -/
lemma good_sig (hM : M.Hyp ν ρ κ₀ ε G) {S : List ((E × P) × ℝ)} (hS : Frn M S) {Y : E × P} (hY : Y.2 ∉ M.main)
    (x' : E) : Good M ν ρ κ₀ fun p' => ((sig M.o S (x', p') * ov M.o Y (x', p') : ℝ) : ℂ) := by
  have hsym : ∀ Y X : E × P, ov M.o Y X = ov M.o X Y := by
    classical
    intro Y X
    by_cases h : M.o Y X
    · rw [ov_of h, ov_of (hM.symm _ _ h)]
    · rw [ov_of_not h, ov_of_not fun h' => h (hM.symm _ _ h')]
  induction S with
  | nil =>
    have h1 := good_test hM (hM.test_ov x' Y hY)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [sig, List.map_nil, List.prod_nil, one_mul, hsym Y]
    · exact h1.meas
    · exact h1.norm
    · exact h1.int
  | cons c S ih =>
    have h1 := (ih fun d hd => hS d (List.mem_cons_of_mem _ hd)).mul_ex hM (hS c List.mem_cons_self).1.1
      (hS c List.mem_cons_self).1.2 x' (hS c List.mem_cons_self).2
    have h2 : (fun p' => ((sig M.o (c :: S) (x', p') * ov M.o Y (x', p') : ℝ) : ℂ)) =
        fun p' => ((sig M.o S (x', p') * ov M.o Y (x', p') : ℝ) : ℂ) *
          ((ex M.o c.2 (x', p') c.1 : ℝ) : ℂ) := by
      funext p'
      simp only [sig, List.map_cons, List.prod_cons, ex, hsym c.1]
      push_cast; ring
    rw [h2]; exact h1

end Contract

section FixedStep

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ : Set E} {z : ℂ}

lemma V_cons (κ₀ t q a : ℝ) (c : (E × P) × ℝ) (S : List ((E × P) × ℝ)) (L : List (Body E P)) :
    V M κ₀ t q a Λ (c :: S) L = wgt M q a c.2 c.1.2 * V M κ₀ t q a Λ S L := by
  rw [V, V, wS_cons]; ring

lemma sig_nonneg {o : E × P → E × P → Prop} {S : List ((E × P) × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1)
    (X : E × P) : 0 ≤ sig o S X := by
  refine List.prod_nonneg fun r hr => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
  exact ex_nonneg (hS c hc).1 (hS c hc).2 _ _

lemma sig_le_one {o : E × P → E × P → Prop} {S : List ((E × P) × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1)
    (X : E × P) : sig o S X ≤ 1 := by
  induction S with
  | nil => simp [sig]
  | cons c S ih =>
    have h1 : sig o (c :: S) X = ex o c.2 c.1 X * sig o S X := by simp [sig]
    have h2 := fun d hd => hS d (List.mem_cons_of_mem _ hd)
    rw [h1]
    exact mul_le_one_aux (ex_le_one (hS c List.mem_cons_self).1 _ _) (sig_nonneg h2 X) (ih h2)

lemma measurable_sig {o : E × P → E × P → Prop} (ho : MeasurableSet {p : (E × P) × (E × P) | o p.1 p.2})
    (S : List ((E × P) × ℝ)) : Measurable (sig o S) := by
  induction S with
  | nil =>
    have h1 : sig o ([] : List ((E × P) × ℝ)) = fun _ => 1 := by funext X; simp [sig]
    rw [h1]; exact measurable_const
  | cons c S ih =>
    have h1 : sig o (c :: S) = fun X => ex o c.2 c.1 X * sig o S X := by funext X; simp [sig]
    rw [h1]
    exact (measurable_const.sub (measurable_const.mul (measurable_ov ho measurable_const measurable_id))).mul ih

/-- The factor of a new body: it has to overlap with `Y`. -/
noncomputable def sov (M : Model E P) (S : List ((E × P) × ℝ)) (Y X : E × P) : ℂ :=
  ((sig M.o S X * ov M.o Y X : ℝ) : ℂ)

lemma norm_sov_le {S : List ((E × P) × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1) (Y X : E × P) :
    ‖sov M S Y X‖ ≤ 1 := by
  rw [sov, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sig_nonneg hS X) (ov_nonneg _ _))]
  exact mul_le_one_aux (sig_le_one hS X) (ov_nonneg _ _) (ov_le_one _ _)

lemma measurable_sov (hM : M.Hyp ν ρ κ₀ ε G) (S : List ((E × P) × ℝ)) (Y : E × P) : Measurable (sov M S Y) :=
  Complex.measurable_ofReal.comp ((measurable_sig hM.meas_o S).mul
    (measurable_ov hM.meas_o measurable_const measurable_id))

/-- The value of the state with a new body `q.2`, at the strength `s q.1` of the body `Y`. -/
noncomputable def chA (M : Model E P) (ν : Measure P) (H : E × P → ℂ) (S : List ((E × P) × ℝ)) (s : ℝ) (Y : E × P)
    (L : List (Body E P)) (q : ℝ × (E × P)) : ℂ :=
  sov M S Y q.2 * Phi (volume.prod ν) M.o ν M.f₁ (L.map (upd M.o q.2)) (add M.o (gasA M.o H S) (s * q.1) Y q.2)

lemma chA_eq (H : E × P → ℂ) (S : List ((E × P) × ℝ)) (s : ℝ) (Y : E × P) (L : List (Body E P))
    (q : ℝ × (E × P)) : chA M ν H S s Y L q = sov M S Y q.2 * Phi (volume.prod ν) M.o ν M.f₁
      ((LA L).map fun c => chg M.o c.1 q.2 c.2)
        (fun X => gasA M.o H ((Y, s * q.1) :: S) X * ((ex M.o 1 q.2 X : ℝ) : ℂ)) := by
  rw [LA_chg]; rfl

lemma measurable_chA (hM : M.Hyp ν ρ κ₀ ε G) {H : E × P → ℂ} (hH : Act (volume.prod ν) H)
    {S : List ((E × P) × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1) (s : ℝ) (Y : E × P) {L : List (Body E P)}
    (hL : ∀ c ∈ L, Fine M ν ρ κ₀ c) : Measurable (chA M ν H S s Y L) := by
  have hH' := act_gasA hM.meas_o hH hS
  exact ((measurable_sov hM S Y).comp measurable_snd).mul
    (measurable_child (lam := (volume : Measure E).prod ν) (ν := ν) hM.meas_o hM.act₁.meas
      (fun c hc => (hL c hc).ok) (Θ := ℝ × (E × P)) (H := fun _ => gasA M.o H S)
      (h := fun _ X => ‖gasA M.o H S X‖) (hH'.meas.comp measurable_snd) (fun _ => hH'.int.norm)
      (fun _ _ => le_rfl) (s := fun q => s * q.1) (measurable_const.mul measurable_fst) (Y := fun _ => Y)
      (X := fun q => q.2) measurable_const measurable_snd)

lemma exists_chA_le (hM : M.Hyp ν ρ κ₀ ε G) {H : E × P → ℂ} (hH : Act (volume.prod ν) H)
    {S : List ((E × P) × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (Y : E × P)
    {L : List (Body E P)} (hL : ∀ c ∈ L, Fine M ν ρ κ₀ c) :
    ∃ C : ℝ, ∀ q : ℝ × (E × P), q.1 ∈ Ioc (0 : ℝ) 1 → ‖chA M ν H S s Y L q‖ ≤ C := by
  refine ⟨kf ν M.f₁ ^ L.length * Real.exp (∫ X, ‖H X‖ ∂(volume.prod ν)), fun q hq => ?_⟩
  have h2 := norm_Phi_le (lam := (volume : Measure E).prod ν) (o := M.o) hM.act₁.int
    (ok_map_upd hM.meas_o (fun c hc => (hL c hc).ok) q.2) hH.int.norm
    (H := add M.o (gasA M.o H S) (s * q.1) Y q.2) fun X =>
      (norm_add_le' (mul_nonneg h0 hq.1.le) (mul_le_one_aux h1 hq.1.le hq.2) _ _ _).trans (norm_gasA_le hS X)
  rw [List.length_map] at h2
  rw [chA, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_sov_le hS _ _)).trans h2

/-- The part of the integral over a new main body. -/
noncomputable def newA (M : Model E P) (ν : Measure P) (Λ : Set E) (H : E × P → ℂ) (S : List ((E × P) × ℝ)) (s : ℝ)
    (Y : E × P) (L : List (Body E P)) (r : ℝ × E) : ℂ :=
  ind Λ r.2 * Ins M (volume.prod ν) ν (gasA M.o H ((Y, s * r.1) :: S))
    ⟨r.2, 1, none, fun p' => sov M S Y (r.2, p')⟩ [] (LA L)

lemma newA_eq (H : E × P → ℂ) (S : List ((E × P) × ℝ)) (s : ℝ) (Y : E × P) (L : List (Body E P)) (r : ℝ × E) :
    ∫ p', ind Λ r.2 * M.f₁ p' * chA M ν H S s Y L (r.1, (r.2, p')) ∂ν = newA M ν Λ H S s Y L r := by
  rw [newA, Ins, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p' => ?_)
  simp only [chA_eq, List.nil_append, lden]; ring

/-- **The equation for a body that is not a main body.** -/
lemma fixed_split (hM : M.Hyp ν ρ κ₀ ε G) (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ)
    {S : List ((E × P) × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (Y : E × P)
    {L : List (Body E P)} (hL : ∀ c ∈ L, Fine M ν ρ κ₀ c) :
    Integrable (newA M ν Λ (act₀ M Λ z) S s Y L) (unitInt.prod volume) ∧
    Integrable (fun q : ℝ × (E × P) => ind Λ q.2.1 * M.f₂ q.2.2 * chA M ν (act₀ M Λ z) S s Y L q)
      (unitInt.prod (volume.prod ν)) ∧
    Phi (volume.prod ν) M.o ν M.f₁ L (gasA M.o (act₀ M Λ z) ((Y, s) :: S)) =
      Phi (volume.prod ν) M.o ν M.f₁ L (gasA M.o (act₀ M Λ z) S) -
        s * (z * ∫ r, newA M ν Λ (act₀ M Λ z) S s Y L r ∂(unitInt.prod volume) +
          z * ∫ q : ℝ × (E × P), ind Λ q.2.1 * M.f₂ q.2.2 * chA M ν (act₀ M Λ z) S s Y L q
            ∂(unitInt.prod (volume.prod ν))) := by
  have hH := act_act₀ hM hΛ hΛb z
  obtain ⟨C, hC⟩ := exists_chA_le hM hH hS h0 h1 Y hL
  have hm := measurable_chA hM hH hS s Y hL
  have i1 := integrable_child_fun hΛ hΛb hM.act₁ hm hC
  have i2 := integrable_child_fun hΛ hΛb hM.act₂ hm hC
  have i3 : Integrable (newA M ν Λ (act₀ M Λ z) S s Y L) (unitInt.prod volume) :=
    (integrable_main i1).congr (Eventually.of_forall fun r => newA_eq _ S s Y L r)
  refine ⟨i3, i2, ?_⟩
  have h2 := Phi_ex hM.meas_o hM.symm hM.act₁ (fun c hc => (hL c hc).ok) h0 h1 Y (act_gasA hM.meas_o hH hS)
  have h3 : gasA M.o (act₀ M Λ z) ((Y, s) :: S) =
      fun X => gasA M.o (act₀ M Λ z) S X * ((ex M.o s Y X : ℝ) : ℂ) := rfl
  rw [h3, h2]
  congr 2
  have h4 : ∫ r, newA M ν Λ (act₀ M Λ z) S s Y L r ∂(unitInt.prod volume) =
      ∫ q : ℝ × (E × P), ind Λ q.2.1 * M.f₁ q.2.2 * chA M ν (act₀ M Λ z) S s Y L q
        ∂(unitInt.prod (volume.prod ν)) := by
    rw [main_fubini i1]
    exact integral_congr_ae (Eventually.of_forall fun r => (newA_eq _ S s Y L r).symm)
  rw [h4, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [chA, gasA_eq, sov]
  rw [act₀]
  push_cast; ring

end FixedStep

section FixedBounds

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ : Set E} {z : ℂ}

/-- The bound for a new main body in the presence of a body at `c` with a fixed label of radius `r`. -/
noncomputable def mainK (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] (κ₀ ε G t : ℝ)
    (sk : List (E × ℝ)) (c : E) (r : ℝ) (x' : E) : ℝ :=
  t * κ₀ * refC E t * ((closedBall c (r + 1)).indicator (fun _ => 1) x' +
    Bt E κ₀ G * {x' : E | dist c x' ≤ r + 1 ∧ ∃ m ∈ sk, Near ε m.1 x'}.indicator (fun _ => 1) x')

/-- The rate at which a body with a fixed label produces new main bodies. -/
noncomputable def rate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] (κ₀ ε G t : ℝ) : ℝ :=
  t * κ₀ * refC E t * (vb E + Bt E κ₀ G * ((13 ^ dm E + 1) * (cs E * ε)))

lemma mainK_integral (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) {sk : List (E × ℝ)} (hA : Adm Λ ε sk) (c : E)
    (p : P) : Integrable (mainK E κ₀ ε G t sk c (M.rad p)) ∧
      ∫ x', mainK E κ₀ ε G t sk c (M.rad p) x' ≤ gr M p * rate E κ₀ ε G t := by
  have hM := h.hM
  have hr := hM.rad_nonneg p
  have ht := h.t0
  have hκ0 := zero_le_one.trans hM.κ1
  have hB := zero_le_one.trans (one_le_Bt (E := E) hM)
  have hg := one_le_gr hM p
  set N : Set E := {x' : E | dist c x' ≤ M.rad p + 1 ∧ ∃ m ∈ sk, Near ε m.1 x'} with hN
  have hNm : MeasurableSet N :=
    (measurableSet_le (measurable_const.dist measurable_id) measurable_const).inter (measurableSet_nearL ε sk)
  have hNv : volume N ≠ ∞ := measure_ne_top_of_subset (fun x' hx' => by
    rw [mem_closedBall, dist_comm]; exact hx'.1) (measure_closedBall_lt_top (x := c) (r := M.rad p + 1)).ne
  have i1 : Integrable ((closedBall c (M.rad p + 1)).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne)
  have i2 : Integrable (N.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hNm).2 (integrableOn_const hNv)
  refine ⟨(i1.add (i2.const_mul _)).const_mul _, ?_⟩
  have h1 : ∫ x', mainK E κ₀ ε G t sk c (M.rad p) x' =
      t * κ₀ * refC E t * (volume.real (closedBall c (M.rad p + 1)) + Bt E κ₀ G * volume.real N) := by
    simp only [mainK]
    rw [integral_const_mul, integral_add i1 (i2.const_mul _), integral_const_mul,
      integral_indicator measurableSet_closedBall, integral_indicator hNm, integral_const, integral_const,
      measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
    simp
  have h2 := hA.volume_le hM.ε0 hM.εh c (R := M.rad p + 1) (by linarith)
  have h3 : volume.real (closedBall c (M.rad p + 1)) = gr M p * vb E := by
    rw [volume_real_closedBall c (by linarith), gr, add_comm 1]
  have h4 : (4 * (M.rad p + 1) + 9 : ℝ) ^ dm E + 1 ≤ gr M p * (13 ^ dm E + 1) := by
    have h5 : (4 * (M.rad p + 1) + 9 : ℝ) ^ dm E ≤ gr M p * 13 ^ dm E := by
      rw [gr, ← mul_pow]
      refine pow_le_pow_left₀ ?_ ?_ _
      · linarith
      · linarith
    linarith
  have h6 := mul_nonneg (cs_nonneg (E := E)) hM.ε0
  have h7 := refC_nonneg (E := E) ht.le
  rw [h1, h3, rate]
  calc _ ≤ t * κ₀ * refC E t * (gr M p * vb E + Bt E κ₀ G *
        (gr M p * (13 ^ dm E + 1) * (cs E * ε))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h2.trans ?_) hB))
          (by positivity)
        exact mul_le_mul_of_nonneg_right h4 h6
    _ = _ := by ring

/-- **A new main body in the presence of a body with a fixed label.** -/
lemma newA_bound (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z) K) {S : List ((E × P) × ℝ)}
    (hS : Frn M S) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {Y : E × P} (hY : Y.2 ∉ M.main) {L : List (Body E P)}
    (hL : ∀ c ∈ L, Fine M ν ρ κ₀ c) (hA : Adm Λ ε (L.map Body.pos)) {r : ℝ × E} (hr : r.1 ∈ Ioc (0 : ℝ) 1) :
    ‖newA M ν Λ (act₀ M Λ z) S s Y L r‖ ≤ (K * V M κ₀ t (t / ρ) a Λ S L * wgt M (t / ρ) a (s * r.1) Y.2) *
      mainK E κ₀ ε G t (L.map Body.pos) Y.1 (M.rad Y.2) r.2 := by
  have hM := h.hM
  have ht := h.t0
  have hκ0 := zero_le_one.trans hM.κ1
  have hB := zero_le_one.trans (one_le_Bt (E := E) hM)
  have hV := (V_pos h hS.st hL).le
  have hw := (wgt_pos (M := M) h.q0 a (s * r.1) Y.2).le
  have hC := refC_nonneg (E := E) ht.le
  have hmK : 0 ≤ mainK E κ₀ ε G t (L.map Body.pos) Y.1 (M.rad Y.2) r.2 := by
    rw [mainK]
    have h2 : ∀ (A : Set E) (x : E), 0 ≤ A.indicator (fun _ => (1 : ℝ)) x := fun A x =>
      indicator_nonneg (fun _ _ => zero_le_one) x
    have h3 := h2 (closedBall Y.1 (M.rad Y.2 + 1)) r.2
    have h4 := h2 {x' : E | dist Y.1 x' ≤ M.rad Y.2 + 1 ∧ ∃ m ∈ L.map Body.pos, Near ε m.1 x'} r.2
    positivity
  have hS' : Frn M ((Y, s * r.1) :: S) := hS.cons (mul_nonneg h0 hr.1.le) (mul_le_one_aux h1 hr.1.le hr.2) hY
  by_cases h2 : dist Y.1 r.2 ≤ M.rad Y.2 + 1
  swap
  · have h3 : newA M ν Λ (act₀ M Λ z) S s Y L r = 0 := by
      rw [newA, Ins, integral_eq_zero_of_ae, mul_zero]
      refine Eventually.of_forall fun p' => ?_
      by_cases hp' : p' ∈ M.main
      · have h4 : sov M S Y (r.2, p') = 0 := by
          rw [sov, ov_of_not fun h5 => h2 (by
            have := hM.range Y.1 Y.2 _ _ h5; have := hM.rad_main p' hp'; linarith)]
          simp
        simp [h4]
      · have h5 : lden M.f₁ (none : Option P) p' = 0 := hM.supp₁ p' hp'
        simp [h5]
    rw [h3, norm_zero]; positivity
  by_cases h4 : r.2 ∈ Λ
  swap
  · rw [newA, ind_of_notMem h4, zero_mul, norm_zero]; positivity
  have h5 := ins_state h hK0 hK hS' (LA_fine hL) (LA_flag L) (by rw [LA_snd]; exact hA)
    (N := ⟨r.2, 1, none, fun p' => sov M S Y (r.2, p')⟩) (fine_int zero_le_one le_rfl (good_sig hM hS hY r.2)) h4 rfl
  rw [LA_x, LA_snd, wS_cons, bwK_none rfl] at h5
  have h7 := R_cons_le h.below ht.le h.hΛ h.hΛb (m := (r.2, 1)) zero_le_one le_rfl (sk := L.map Body.pos) (pos_mem hL)
  have h8 : Cn κ₀ G ^ nn ε r.2 ((L.map Body.pos).map Prod.fst) ≤
      (closedBall Y.1 (M.rad Y.2 + 1)).indicator (fun _ => 1) r.2 + Bt E κ₀ G *
        {x' : E | dist Y.1 x' ≤ M.rad Y.2 + 1 ∧ ∃ m ∈ L.map Body.pos, Near ε m.1 x'}.indicator
          (fun _ => 1) r.2 := by
    have h9 : r.2 ∈ closedBall Y.1 (M.rad Y.2 + 1) := by rw [mem_closedBall, dist_comm]; exact h2
    rw [indicator_of_mem h9]
    by_cases h10 : ∃ m ∈ L.map Body.pos, Near ε m.1 r.2
    · have h11 : r.2 ∈ {x' : E | dist Y.1 x' ≤ M.rad Y.2 + 1 ∧ ∃ m ∈ L.map Body.pos, Near ε m.1 x'} := ⟨h2, h10⟩
      rw [indicator_of_mem h11, mul_one]
      have := Cn_pow_le (E := E) hM (hA.nn_le hM.ε0 hM.ε1 r.2)
      linarith
    · have h11 : r.2 ∉ {x' : E | dist Y.1 x' ≤ M.rad Y.2 + 1 ∧ ∃ m ∈ L.map Body.pos, Near ε m.1 x'} :=
        fun h12 => h10 h12.2
      have h12 : nn ε r.2 ((L.map Body.pos).map Prod.fst) = 0 := by
        classical
        rw [nn, List.countP_eq_zero]
        intro x hx hx'
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
        exact h10 ⟨m, hm, by simpa using hx'⟩
      rw [h12, pow_zero, indicator_of_notMem h11, mul_zero, add_zero]
  have h9 := price_nonneg (M := M) hM.κ1 ht h.q0 L
  have hR0 : 0 ≤ R t Λ (L.map Body.pos) := (R_pos h.below ht.le h.hΛ h.hΛb (pos_mem hL)).le
  have hwS := zero_le_one.trans (one_le_wS hM h.q1.le h.a0 hS.st)
  have hBn0 : 0 ≤ Cn κ₀ G := zero_le_one.trans (one_le_Cn hM)
  set X1 := (closedBall Y.1 (M.rad Y.2 + 1)).indicator (fun _ => (1 : ℝ)) r.2 + Bt E κ₀ G *
        {x' : E | dist Y.1 x' ≤ M.rad Y.2 + 1 ∧ ∃ m ∈ L.map Body.pos, Near ε m.1 x'}.indicator
          (fun _ => 1) r.2 with hX1
  have hX10 : 0 ≤ X1 := (pow_nonneg hBn0 _).trans h8
  rw [newA, norm_mul]
  calc _ ≤ 1 * (K * ((refC E t * R t Λ (L.map Body.pos)) *
          (wgt M (t / ρ) a (s * r.1) Y.2 * wS M (t / ρ) a S)) * (t * κ₀) * X1 * price M κ₀ t (t / ρ) L) := by
        refine mul_le_mul (norm_ind_le _) (h5.trans ?_) (norm_nonneg _) zero_le_one
        gcongr
        exact h7
    _ = _ := by rw [mainK, ← hX1, V]; ring

/-- **New bodies that are not main bodies, in the presence of such a body.** -/
lemma restA_bound (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z) K) {S : List ((E × P) × ℝ)}
    (hS : Frn M S) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {Y : E × P} (hY : Y.2 ∉ M.main) {L : List (Body E P)}
    (hL : ∀ c ∈ L, Fine M ν ρ κ₀ c) (hA : Adm Λ ε (L.map Body.pos)) {q : ℝ × (E × P)}
    (hq : q.1 ∈ Ioc (0 : ℝ) 1) :
    ‖ind Λ q.2.1 * M.f₂ q.2.2 * chA M ν (act₀ M Λ z) S s Y L q‖ ≤
      (K * V M κ₀ t (t / ρ) a Λ S L * wgt M (t / ρ) a (s * q.1) Y.2) *
        restB M κ₀ (t / ρ) a Y.1 (M.rad Y.2) q.2 := by
  classical
  have hM := h.hM
  have hV := (V_pos h hS.st hL).le
  have hw := (wgt_pos (M := M) h.q0 a (s * q.1) Y.2).le
  have hrB := restB_nonneg (M := M) (κ₀ := κ₀) (a := a) h.q0 Y.1 (M.rad Y.2) q.2
  have hS' : Frn M ((Y, s * q.1) :: S) := hS.cons (mul_nonneg h0 hq.1.le) (mul_le_one_aux h1 hq.1.le hq.2) hY
  by_cases h2 : dist Y.1 q.2.1 ≤ M.rad Y.2 + M.rad q.2.2
  swap
  · have h3 : chA M ν (act₀ M Λ z) S s Y L q = 0 := by
      rw [chA, sov, ov_of_not fun h5 => h2 (hM.range Y.1 Y.2 q.2.1 q.2.2 h5)]
      simp
    rw [h3, mul_zero, norm_zero]; positivity
  have h3 : q.2.1 ∈ closedBall Y.1 (M.rad Y.2 + M.rad q.2.2) := by rw [mem_closedBall, dist_comm]; exact h2
  by_cases hmn : q.2.2 ∈ M.main
  · rw [hM.supp₂ _ hmn, mul_zero, zero_mul, norm_zero]; positivity
  have h4 := rest_state h hK0 hK hS' (LA_fine hL) (by rw [LA_snd]; exact hA) q.2.1 hmn
  have h5 := price_factor_le hM (a := a) h.q0 hA q.2.1 q.2.2
  rw [LA_x, LA_snd, V_cons] at h4
  have h8 := (Tw_pos (M := M) (κ₀ := κ₀) (a := a) h.q0 q.2.2).le
  have hKV : 0 ≤ K * (wgt M (t / ρ) a (s * q.1) Y.2 * V M κ₀ t (t / ρ) a Λ S L) := by positivity
  rw [restB, indicator_of_mem h3, mul_one, norm_mul, norm_mul, chA_eq, norm_mul]
  calc _ ≤ 1 * ‖M.f₂ q.2.2‖ * (1 * (K * (wgt M (t / ρ) a (s * q.1) Y.2 * V M κ₀ t (t / ρ) a Λ S L) *
          Tw M κ₀ (t / ρ) a q.2.2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_ind_le _) (norm_nonneg _))
          (mul_le_mul (norm_sov_le hS.st _ _) (h4.trans (mul_le_mul_of_nonneg_left h5 hKV)) (norm_nonneg _)
            zero_le_one) (by positivity) (by positivity)
    _ = _ := by ring

end FixedBounds

/-! ## 15. One bound for all states -/

section AllStates

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ : Set E} {z : ℂ}

/-- **Contraction for states with fixed labels**: the first of these bodies is removed. -/
theorem fixed_le (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) (hz : ‖z‖ ≤ 1) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z) K)
    (hT : Integrable (fun p => ‖M.f₂ p‖ * (Tw M κ₀ (t / ρ) a p * gr M p * vb E)) ν)
    (ha : rate E κ₀ ε G t + Tail M ν κ₀ (t / ρ) a ≤ a) {Y : E × P} {s : ℝ} {S : List ((E × P) × ℝ)}
    (hS' : Frn M ((Y, s) :: S)) {L : List (Body E P)} (hL : ∀ c ∈ L, Fine M ν ρ κ₀ c)
    (hA : Adm Λ ε (L.map Body.pos)) :
    ‖Phi (volume.prod ν) M.o ν M.f₁ L (gasA M.o (act₀ M Λ z) ((Y, s) :: S))‖ ≤
      ρ / t * (K * V M κ₀ t (t / ρ) a Λ ((Y, s) :: S) L) := by
  have hM := h.hM
  have hS : Frn M S := fun c hc => hS' c (List.mem_cons_of_mem _ hc)
  have h0 : 0 ≤ s := (hS' (Y, s) List.mem_cons_self).1.1
  have h1 : s ≤ 1 := (hS' (Y, s) List.mem_cons_self).1.2
  have hY : Y.2 ∉ M.main := (hS' (Y, s) List.mem_cons_self).2
  have hq := h.q0
  have hV := (V_pos h hS.st hL).le
  have hg := gr_nonneg hM Y.2
  obtain ⟨_, _, heq⟩ := fixed_split (z := z) hM h.hΛ h.hΛb hS.st h0 h1 Y hL
  set c := t / ρ * a * gr M Y.2 * s with hc
  obtain ⟨iE, hE⟩ := integral_unit_exp c
  set I := ∫ s', Real.exp (c * s') ∂unitInt with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have hw : ∀ s', wgt M (t / ρ) a (s * s') Y.2 = t / ρ * Real.exp (c * s') := fun s' => by
    rw [wgt, hc]; congr 2; ring
  set KV := K * V M κ₀ t (t / ρ) a Λ S L with hKV
  have hKV0 : 0 ≤ KV := by positivity
  -- the new main bodies
  obtain ⟨i1, b1⟩ := mainK_integral h hA Y.1 Y.2
  have n1 : ‖∫ r, newA M ν Λ (act₀ M Λ z) S s Y L r ∂(unitInt.prod volume)‖ ≤
      KV * (t / ρ) * I * (gr M Y.2 * rate E κ₀ ε G t) := by
    refine (norm_integral_le_of_norm_le (g := fun r : ℝ × E => (KV * (t / ρ) * Real.exp (c * r.1)) *
      mainK E κ₀ ε G t (L.map Body.pos) Y.1 (M.rad Y.2) r.2)
      ((iE.const_mul (KV * (t / ρ))).mul_prod i1) ?_).trans ?_
    · filter_upwards [ae_unit_prod] with r hr
      refine (newA_bound h hK0 hK hS h0 h1 hY hL hA hr).trans (le_of_eq ?_)
      rw [hw, hKV]; ring
    · rw [integral_prod_mul (fun s' : ℝ => KV * (t / ρ) * Real.exp (c * s'))
        (fun x => mainK E κ₀ ε G t (L.map Body.pos) Y.1 (M.rad Y.2) x), integral_const_mul]
      exact mul_le_mul_of_nonneg_left b1 (by positivity)
  -- the new bodies with other labels
  obtain ⟨i2, b2⟩ := restB_integral hM hq hT Y.1 (hM.rad_nonneg Y.2)
  have n2 : ‖∫ q : ℝ × (E × P), ind Λ q.2.1 * M.f₂ q.2.2 * chA M ν (act₀ M Λ z) S s Y L q
      ∂(unitInt.prod (volume.prod ν))‖ ≤ KV * (t / ρ) * I * (gr M Y.2 * Tail M ν κ₀ (t / ρ) a) := by
    refine (norm_integral_le_of_norm_le (g := fun q : ℝ × (E × P) => (KV * (t / ρ) * Real.exp (c * q.1)) *
      restB M κ₀ (t / ρ) a Y.1 (M.rad Y.2) q.2) ((iE.const_mul (KV * (t / ρ))).mul_prod i2) ?_).trans ?_
    · filter_upwards [ae_unit_prod] with q hq'
      refine (restA_bound h hK0 hK hS h0 h1 hY hL hA hq').trans (le_of_eq ?_)
      rw [hw, hKV]; ring
    · rw [integral_prod_mul (fun s' : ℝ => KV * (t / ρ) * Real.exp (c * s'))
        (fun X => restB M κ₀ (t / ρ) a Y.1 (M.rad Y.2) X), integral_const_mul]
      exact mul_le_mul_of_nonneg_left b2 (by positivity)
  have n0 : ‖Phi (volume.prod ν) M.o ν M.f₁ L (gasA M.o (act₀ M Λ z) S)‖ ≤ KV := hK S L hS hL hA
  have hcI : c * I = Real.exp c - 1 := hE
  rw [heq]
  calc _ ≤ KV + s * (KV * (t / ρ) * I * (gr M Y.2 * rate E κ₀ ε G t) +
        KV * (t / ρ) * I * (gr M Y.2 * Tail M ν κ₀ (t / ρ) a)) := by
        refine (norm_sub_le _ _).trans (add_le_add n0 ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) h0
        · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans n1
        · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans n2
    _ = KV + s * (KV * (t / ρ) * I * gr M Y.2) * (rate E κ₀ ε G t + Tail M ν κ₀ (t / ρ) a) := by ring
    _ ≤ KV + s * (KV * (t / ρ) * I * gr M Y.2) * a :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by positivity))
    _ = KV + KV * (c * I) := by rw [hc]; ring
    _ = KV * Real.exp c := by rw [hcI]; ring
    _ = _ := by
        have h2 : wgt M (t / ρ) a s Y.2 = t / ρ * Real.exp c := by
          rw [wgt, hc]
        have ht := h.t0
        have hρ := h.ρ0
        rw [V_cons, h2, hKV]
        field_simp

/-- The rate of the contraction. -/
noncomputable def th (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] (ρ t : ℝ) : ℝ :=
  max (ρ / t) (1 - (1 - ρ / t) / (2 * refC E t))

lemma th_lt_one (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) : th E ρ t < 1 := by
  have hC := one_le_refC h.below h.t0.le
  have h1 : ρ / t < 1 := (div_lt_one h.t0).2 h.ρt
  refine max_lt h1 ?_
  have : 0 < (1 - ρ / t) / (2 * refC E t) := div_pos (by linarith) (by linarith)
  linarith

lemma th_nonneg (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) : 0 ≤ th E ρ t :=
  (div_pos h.ρ0 h.t0).le.trans (le_max_left _ _)

lemma V_nil (κ₀ t q a : ℝ) : V M κ₀ t q a Λ [] [] = R t Λ [] := by simp [V, wS_nil]

/-- One step of the iteration. -/
lemma bnd_step (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) (hz : ‖z‖ ≤ 1)
    (hT : Integrable (fun p => ‖M.f₂ p‖ * (Tw M κ₀ (t / ρ) a p * gr M p * vb E)) ν)
    (ha : rate E κ₀ ε G t + Tail M ν κ₀ (t / ρ) a ≤ a)
    (hη : ηB M ν ρ κ₀ ε G t a ≤ (1 - ρ / t) / (2 * refC E t)) {K' : ℝ} (hK' : 0 ≤ K')
    (hK : Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z)
      (‖Z (volume.prod ν) M.o (act₀ M Λ z)‖ / R t Λ [] + K')) :
    Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z)
      (‖Z (volume.prod ν) M.o (act₀ M Λ z)‖ / R t Λ [] + th E ρ t * K') := by
  have hR := R_pos h.below h.t0.le h.hΛ h.hΛb (sk := []) (by simp)
  set Z₀ := ‖Z (volume.prod ν) M.o (act₀ M Λ z)‖ / R t Λ [] with hZ₀
  have hZ0 : 0 ≤ Z₀ := by positivity
  have hθ := th_lt_one h
  have hθ0 := th_nonneg h
  have hC := one_le_refC h.below h.t0.le
  have key : ∀ {v : ℝ}, 0 ≤ v → th E ρ t * ((Z₀ + K') * v) ≤ (Z₀ + th E ρ t * K') * v := by
    intro v hv
    have h1 : th E ρ t * Z₀ ≤ Z₀ := mul_le_of_le_one_left hZ0 hθ.le
    calc _ = (th E ρ t * Z₀ + th E ρ t * K') * v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add h1 le_rfl) hv
  intro S L hS hL hA
  have hVn := (V_pos h hS.st hL).le
  cases S with
  | cons c S =>
    obtain ⟨Y, s⟩ := c
    refine (fixed_le h hz (add_nonneg hZ0 hK') hK hT ha hS hL hA).trans (le_trans ?_ (key hVn))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (add_nonneg hZ0 hK') hVn)
  | nil =>
    cases L with
    | nil =>
      rw [V_nil, Phi, gasA]
      have h1 : ‖Z (volume.prod ν) M.o (act₀ M Λ z)‖ = Z₀ * R t Λ [] := by rw [hZ₀]; field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hθ0 hK')) hR.le
    | cons b L =>
      refine (main_le h hz (add_nonneg hZ0 hK') hK hT hL hA).trans (le_trans ?_ (key hVn))
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _))
        (mul_nonneg (add_nonneg hZ0 hK') hVn)
      have h2 : (1 - ρ / t) / refC E t = 2 * ((1 - ρ / t) / (2 * refC E t)) := by
        have : refC E t ≠ 0 := by linarith
        field_simp
      rw [h2]; linarith

/-- A crude bound in a bounded region. -/
lemma exists_bnd (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) :
    ∃ K' : ℝ, 0 ≤ K' ∧ Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z) K' := by
  have hM := h.hM
  have ht := h.t0
  obtain ⟨N, hN⟩ := exists_length_le h.hΛb hM.εh
  have hR := R_pos h.below ht.le h.hΛ h.hΛb (sk := []) (by simp)
  have hk := one_le_kf ν M.f₁
  have hk0 : 0 < kf ν M.f₁ := zero_lt_one.trans_le hk
  set J := Real.exp (∫ X, ‖act₀ M Λ z X‖ ∂((volume : Measure E).prod ν)) with hJ
  set τ := min 1 t with hτ
  have hτ0 : 0 < τ := lt_min one_pos ht
  have hτ1 : τ ≤ 1 := min_le_left _ _
  refine ⟨(kf ν M.f₁ / τ) ^ N * J / R t Λ [], by positivity, fun S L hS hL hA => ?_⟩
  have h1 := norm_Phi_le (lam := (volume : Measure E).prod ν) (o := M.o) hM.act₁.int
    (fun b hb => (hL b hb).ok) h.act.int.norm (norm_gasA_le (M := M) hS.st)
  have h2 : L.length ≤ N := by simpa using hN _ hA
  have h3 : R t Λ [] ≤ R t Λ (L.map Body.pos) := by
    have hw := isWeight_chiS h.hΛ (pos_mem hL)
    rw [R, R, chiS_nil]
    exact refZ_anti h.below ht.le h.hΛ h.hΛb hw (isWeight_indicator h.hΛ) hw.le
  have h4 : τ ^ L.length ≤ price M κ₀ t (t / ρ) L := by
    clear h1 h2 h3 hA
    induction L with
    | nil => simp
    | cons b L ih =>
      rw [List.length_cons, pow_succ', price_cons]
      refine mul_le_mul ?_ (ih fun b hb => hL b (List.mem_cons_of_mem _ hb)) (by positivity)
        (bw_pos hM.κ1 ht h.q0 b).le
      cases hu : b.u with
      | none =>
        rw [bw_none hu]
        exact (min_le_right _ _).trans (le_mul_of_one_le_right ht.le (one_le_cst hM.κ1 _))
      | some p => rw [bw_some hu]; exact hτ1.trans h.q1.le
  have h5 := one_le_wS hM h.q1.le h.a0 hS.st
  have h6 : kf ν M.f₁ ^ L.length ≤ (kf ν M.f₁ / τ) ^ N * τ ^ L.length := by
    have h7 : 1 ≤ kf ν M.f₁ / τ := by rw [le_div_iff₀ hτ0]; linarith
    calc kf ν M.f₁ ^ L.length = (kf ν M.f₁ / τ) ^ L.length * τ ^ L.length := by
          rw [← mul_pow]; congr 1; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h7 h2) (by positivity)
  have h8 := (price_pos (M := M) hM.κ1 ht h.q0 L).le
  have h9 := (R_pos h.below ht.le h.hΛ h.hΛb (pos_mem hL)).le
  refine h1.trans ?_
  calc kf ν M.f₁ ^ L.length * J ≤ (kf ν M.f₁ / τ) ^ N * τ ^ L.length * J :=
        mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    _ = (kf ν M.f₁ / τ) ^ N * J / R t Λ [] * (τ ^ L.length * R t Λ [] * 1) := by field_simp
    _ ≤ (kf ν M.f₁ / τ) ^ N * J / R t Λ [] * V M κ₀ t (t / ρ) a Λ S L := by
        rw [V]; gcongr

/-- **All lists are bounded by the one-size gas**: with `Z₀ = |Ξ| / Ξ₁(-t)` the function `Phi` of every state is at
most `Z₀` times the weight of the state. -/
theorem bnd_all (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) (hz : ‖z‖ ≤ 1)
    (hT : Integrable (fun p => ‖M.f₂ p‖ * (Tw M κ₀ (t / ρ) a p * gr M p * vb E)) ν)
    (ha : rate E κ₀ ε G t + Tail M ν κ₀ (t / ρ) a ≤ a)
    (hη : ηB M ν ρ κ₀ ε G t a ≤ (1 - ρ / t) / (2 * refC E t)) :
    Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z) (‖Z (volume.prod ν) M.o (act₀ M Λ z)‖ / R t Λ []) := by
  obtain ⟨K', hK'0, hK'⟩ := exists_bnd h
  have hR := R_pos h.below h.t0.le h.hΛ h.hΛb (sk := []) (by simp)
  set Z₀ := ‖Z (volume.prod ν) M.o (act₀ M Λ z)‖ / R t Λ [] with hZ₀
  have hZ0 : 0 ≤ Z₀ := by positivity
  have hθ := th_lt_one h
  have hθ0 := th_nonneg h
  have key : ∀ n : ℕ, Bnd M ν ρ κ₀ ε t (t / ρ) a Λ (act₀ M Λ z) (Z₀ + th E ρ t ^ n * K') := by
    intro n
    induction n with
    | zero =>
      intro S L hS hL hA
      refine (hK' S L hS hL hA).trans (mul_le_mul_of_nonneg_right ?_ (V_pos h hS.st hL).le)
      rw [pow_zero, one_mul]; linarith
    | succ n ih =>
      have h1 := bnd_step h hz hT ha hη (mul_nonneg (pow_nonneg hθ0 n) hK'0) ih
      rwa [← mul_assoc, ← pow_succ'] at h1
  intro S L hS hL hA
  have h1 : Tendsto (fun n : ℕ => (Z₀ + th E ρ t ^ n * K') * V M κ₀ t (t / ρ) a Λ S L) atTop
      (𝓝 ((Z₀ + 0 * K') * V M κ₀ t (t / ρ) a Λ S L)) :=
    ((tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ).mul_const K')).mul_const _)
  rw [zero_mul, add_zero] at h1
  exact ge_of_tendsto h1 (Eventually.of_forall fun n => key n S L hS hL hA)

end AllStates

/-! ## 16. Absence of zeros -/

section NoZeros

/-- A solution of `y' = O(y)` that does not vanish at `0` has no zeros. -/
lemma ne_zero_of_deriv_le {y y' : ℝ → ℂ} {A : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt y (y' s) s)
    (h0 : y 0 ≠ 0) (hA : ∀ s ∈ Icc (0 : ℝ) 1, ‖y' s‖ ≤ A * ‖y s‖) : ∀ s ∈ Icc (0 : ℝ) 1, y s ≠ 0 := by
  intro s₁ hs₁ hy
  have h1 : ∀ τ ∈ Icc (0 : ℝ) s₁, s₁ - τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1, hs₁.2]⟩
  have hd : ∀ τ ∈ Icc (0 : ℝ) s₁, HasDerivAt (fun τ => y (s₁ - τ)) (-y' (s₁ - τ)) τ := fun τ hτ =>
    HasDerivAt.comp_const_sub s₁ τ (h (s₁ - τ) (h1 τ hτ))
  have h3 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun τ => y (s₁ - τ))
    (f' := fun τ => -y' (s₁ - τ)) (δ := 0) (K := A) (ε := 0) (a := 0) (b := s₁)
    (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hd τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt) (by simp [hy]) (fun τ hτ => by
      rw [norm_neg, add_zero]; exact hA _ (h1 τ ⟨hτ.1, hτ.2.le⟩)) s₁ ⟨hs₁.1, le_rfl⟩
  rw [gronwallBound_ε0_δ0, sub_self] at h3
  exact h0 (norm_le_zero_iff.1 h3)

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ : Set E} {z : ℂ}

/-- **The partition function** of the bodies with positions in `Λ` and the density `z (f₁ + f₂)` of the labels. -/
noncomputable def ZZ (M : Model E P) (ν : Measure P) (Λ : Set E) (z : ℂ) : ℂ :=
  Z (volume.prod ν) M.o (act₀ M Λ z)

lemma act₀_eq (z : ℂ) : act₀ M Λ z = fun X => z * act₀ M Λ 1 X := by
  funext X; simp [act₀]

lemma ZZ_zero : ZZ M ν Λ 0 = 1 := by
  have h1 : act₀ M Λ 0 = fun _ => 0 := by funext X; simp [act₀]
  rw [ZZ, h1, Z_zero]

/-- A single main body with integrated label. -/
noncomputable def one1 (M : Model E P) (ν : Measure P) (H : E × P → ℂ) (x : E) : ℂ :=
  Phi (volume.prod ν) M.o ν M.f₁ [⟨x, 1, none, fun _ => 1⟩] H

/-- A single body with a fixed label. -/
noncomputable def one2 (M : Model E P) (ν : Measure P) (H : E × P → ℂ) (X : E × P) : ℂ :=
  Z (volume.prod ν) M.o fun X' => H X' * ((ex M.o 1 X X' : ℝ) : ℂ)

lemma measurable_one2 (hM : M.Hyp ν ρ κ₀ ε G) {H : E × P → ℂ} (hH : Act (volume.prod ν) H) :
    Measurable (one2 M ν H) :=
  measurable_Z hM.meas_o (K := fun X X' => H X' * ((ex M.o 1 X X' : ℝ) : ℂ)) (h := fun _ X' => ‖H X'‖)
    ((hH.meas.comp measurable_snd).mul (measurable_ex hM.meas_o measurable_const measurable_fst measurable_snd))
    (fun _ => hH.int.norm) fun _ _ => norm_mul_ex_le zero_le_one le_rfl _ _

lemma norm_one2_le {H : E × P → ℂ} (hH : Act (volume.prod ν) H) (X : E × P) :
    ‖one2 M ν H X‖ ≤ Real.exp (∫ X, ‖H X‖ ∂(volume.prod ν)) :=
  norm_Z_le _ hH.int.norm fun _ => norm_mul_ex_le zero_le_one le_rfl _ _

lemma one1_eq (H : E × P → ℂ) (x : E) : one1 M ν H x = ∫ p, M.f₁ p * one2 M ν H (x, p) ∂ν := by
  simp only [one1, one2, Phi, one_mul, lden, lμ]

lemma integrable_one {g : P → ℂ} (hg : Act ν g) (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ)
    (hM : M.Hyp ν ρ κ₀ ε G) {H : E × P → ℂ} (hH : Act (volume.prod ν) H) :
    Integrable (fun X : E × P => ind Λ X.1 * (g X.2 * one2 M ν H X)) (volume.prod ν) := by
  refine Integrable.mono' ((integrable_ind hΛ hΛb).norm.mul_prod (hg.int.norm.mul_const
    (Real.exp (∫ X, ‖H X‖ ∂(volume.prod ν))))) (((measurable_ind hΛ).comp measurable_fst).mul
      ((hg.meas.comp measurable_snd).mul (measurable_one2 hM hH))).aestronglyMeasurable
    (Eventually.of_forall fun X => ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_one2_le hH X) (norm_nonneg _))
    (norm_nonneg _)

/-- **The derivative of the partition function in the overall activity.** -/
theorem hasDerivAt_ZZ (hM : M.Hyp ν ρ κ₀ ε G) (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) (z : ℂ) :
    Integrable (fun x => ind Λ x * one1 M ν (act₀ M Λ z) x) ∧ HasDerivAt (ZZ M ν Λ)
      ((∫ x, ind Λ x * one1 M ν (act₀ M Λ z) x) +
        ∫ X : E × P, ind Λ X.1 * (M.f₂ X.2 * one2 M ν (act₀ M Λ z) X) ∂(volume.prod ν)) z := by
  have h1 := hasDerivAt_Z_mul (μ := (volume : Measure E).prod ν) hM.meas_o hM.symm (act_act₀ hM hΛ hΛb 1) z
  have hH := act_act₀ hM hΛ hΛb z
  have i1 := integrable_one hM.act₁ hΛ hΛb hM hH
  have i2 := integrable_one hM.act₂ hΛ hΛb hM hH
  have h2 : ∀ x, ∫ p, ind Λ x * (M.f₁ p * one2 M ν (act₀ M Λ z) (x, p)) ∂ν =
      ind Λ x * one1 M ν (act₀ M Λ z) x := fun x => by rw [integral_const_mul, one1_eq]
  refine ⟨i1.integral_prod_left.congr (Eventually.of_forall h2), ?_⟩
  have h3 : (fun z : ℂ => Z ((volume : Measure E).prod ν) M.o fun X => z * act₀ M Λ 1 X) = ZZ M ν Λ := by
    funext z; rw [ZZ, act₀_eq z]
  rw [h3] at h1
  refine h1.congr_deriv ?_
  have h4 : ∫ x, ind Λ x * one1 M ν (act₀ M Λ z) x =
      ∫ X : E × P, ind Λ X.1 * (M.f₁ X.2 * one2 M ν (act₀ M Λ z) X) ∂(volume.prod ν) := by
    rw [integral_prod _ i1]; exact integral_congr_ae (Eventually.of_forall fun x => (h2 x).symm)
  rw [h4, ← integral_add i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  beta_reduce
  rw [← act₀_eq z, hard_eq, one2, act₀]
  ring

lemma Tail_nonneg (hq : 0 < t / ρ) (hM : M.Hyp ν ρ κ₀ ε G) : 0 ≤ Tail M ν κ₀ (t / ρ) a := by
  have hv := (vb_pos (E := E)).le
  refine integral_nonneg fun p => ?_
  have h1 := (Tw_pos (M := M) (κ₀ := κ₀) (a := a) hq p).le
  have h2 := gr_nonneg hM p
  positivity

/-- The assumptions of the main estimate. -/
structure Small (M : Model E P) (ν : Measure P) (ρ κ₀ ε G t a : ℝ) (Λ : Set E) (z : ℂ) : Prop where
  set : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)
  hz : ‖z‖ ≤ 1
  hT : Integrable (fun p => ‖M.f₂ p‖ * (Tw M κ₀ (t / ρ) a p * gr M p * vb E)) ν
  ha : rate E κ₀ ε G t + Tail M ν κ₀ (t / ρ) a ≤ a
  hη : ηB M ν ρ κ₀ ε G t a ≤ (1 - ρ / t) / (2 * refC E t)

lemma norm_one1_le (h : Small M ν ρ κ₀ ε G t a Λ z) {x : E} (hx : x ∈ Λ) :
    ‖one1 M ν (act₀ M Λ z) x‖ ≤ t * refC E t * ‖ZZ M ν Λ z‖ := by
  have hs := h.set
  have hM := hs.hM
  have hR := R_pos hs.below hs.t0.le hs.hΛ hs.hΛb (sk := []) (by simp)
  have h1 := bnd_all hs h.hz h.hT h.ha h.hη [] [⟨x, 1, none, fun _ => 1⟩] Frn.nil (fun b hb => by
    rw [List.mem_singleton.1 hb]; exact fine_int zero_le_one le_rfl (good_one hM)) (by
      refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, by simp, by simp⟩ <;>
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm <;> rw [hm]
      · exact hx
      · exact zero_le_one
      · exact le_rfl)
  have h2 := R_cons_le hs.below hs.t0.le hs.hΛ hs.hΛb (m := (x, 1)) zero_le_one le_rfl (sk := []) (by simp)
  refine h1.trans ?_
  rw [V, wS_nil, price_cons, price_nil, bw_none rfl, cst_of_plain plain_one]
  simp only [List.map_cons, List.map_nil, Body.pos, mul_one]
  have ht := hs.t0
  calc _ ≤ ‖Z (volume.prod ν) M.o (act₀ M Λ z)‖ / R t Λ [] * (t * (refC E t * R t Λ [])) := by gcongr
    _ = _ := by rw [ZZ]; field_simp

lemma norm_one2_le' (h : Small M ν ρ κ₀ ε G t a Λ z) {X : E × P} (hX : X.2 ∉ M.main) :
    ‖one2 M ν (act₀ M Λ z) X‖ ≤ Tw M κ₀ (t / ρ) a X.2 * ‖ZZ M ν Λ z‖ := by
  have hs := h.set
  have hM := hs.hM
  have hR := R_pos hs.below hs.t0.le hs.hΛ hs.hΛb (sk := []) (by simp)
  have h1 := bnd_all hs h.hz h.hT h.ha h.hη [(X, 1)] [] (Frn.nil.cons zero_le_one le_rfl hX) (by simp) adm_nil
  rw [V_cons, V_nil] at h1
  have h2 : wgt M (t / ρ) a 1 X.2 ≤ Tw M κ₀ (t / ρ) a X.2 := by
    rw [Tw]
    refine le_mul_of_one_le_right (wgt_pos hs.q0 _ _ _).le (Real.one_le_exp ?_)
    have := gr_nonneg hM X.2
    have := Real.log_nonneg hM.κ1
    positivity
  have h3 : one2 M ν (act₀ M Λ z) X = Phi (volume.prod ν) M.o ν M.f₁ [] (gasA M.o (act₀ M Λ z) [(X, 1)]) := rfl
  rw [h3]
  refine h1.trans ?_
  calc _ = wgt M (t / ρ) a 1 X.2 * ‖Z (volume.prod ν) M.o (act₀ M Λ z)‖ := by field_simp
    _ ≤ _ := by rw [ZZ]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- The integral over single bodies that are not main bodies. -/
lemma rest_one_le (h : Small M ν ρ κ₀ ε G t a Λ z) :
    ‖∫ X : E × P, ind Λ X.1 * (M.f₂ X.2 * one2 M ν (act₀ M Λ z) X) ∂(volume.prod ν)‖ ≤
      volume.real Λ * (Tail M ν κ₀ (t / ρ) a / vb E) * ‖ZZ M ν Λ z‖ := by
  have hs := h.set
  have hM := hs.hM
  have hv := vb_pos (E := E)
  have hq := hs.q0
  have i1 : Integrable (fun x : E => Λ.indicator (fun _ => (1 : ℝ)) x) :=
    (integrable_indicator_iff hs.hΛ).2 (integrableOn_const hs.hΛb.measure_lt_top.ne)
  have i2 : Integrable (fun p => ‖M.f₂ p‖ * (Tw M κ₀ (t / ρ) a p * gr M p * vb E) / vb E * ‖ZZ M ν Λ z‖) ν :=
    (h.hT.div_const _).mul_const _
  refine (norm_integral_le_of_norm_le (g := fun X : E × P => Λ.indicator (fun _ => (1 : ℝ)) X.1 *
    (‖M.f₂ X.2‖ * (Tw M κ₀ (t / ρ) a X.2 * gr M X.2 * vb E) / vb E * ‖ZZ M ν Λ z‖)) (i1.mul_prod i2)
      (Eventually.of_forall fun X => ?_)).trans (le_of_eq ?_)
  · by_cases hx : X.1 ∈ Λ
    · by_cases hmn : X.2 ∈ M.main
      · have h0 := (Tw_pos (M := M) (κ₀ := κ₀) (a := a) hq X.2).le
        have h0' := gr_nonneg hM X.2
        rw [hM.supp₂ _ hmn, zero_mul, mul_zero, norm_zero, indicator_of_mem hx]
        simp
      rw [indicator_of_mem hx, one_mul, norm_mul, norm_mul]
      have h1 := norm_one2_le' h hmn
      have h2 := one_le_gr hM X.2
      have h3 := (Tw_pos (M := M) (κ₀ := κ₀) (a := a) hq X.2).le
      calc _ ≤ 1 * (‖M.f₂ X.2‖ * (Tw M κ₀ (t / ρ) a X.2 * ‖ZZ M ν Λ z‖)) :=
            mul_le_mul (norm_ind_le _) (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (by positivity)
              zero_le_one
        _ = ‖M.f₂ X.2‖ * (Tw M κ₀ (t / ρ) a X.2 * 1) * ‖ZZ M ν Λ z‖ := by ring
        _ ≤ ‖M.f₂ X.2‖ * (Tw M κ₀ (t / ρ) a X.2 * gr M X.2) * ‖ZZ M ν Λ z‖ := by gcongr
        _ = _ := by field_simp
    · rw [ind_of_notMem hx, indicator_of_notMem hx]; simp
  · rw [integral_prod_mul (fun x : E => Λ.indicator (fun _ => (1 : ℝ)) x)
      (fun p => ‖M.f₂ p‖ * (Tw M κ₀ (t / ρ) a p * gr M p * vb E) / vb E * ‖ZZ M ν Λ z‖), integral_mul_const,
      integral_div, integral_indicator hs.hΛ, integral_const, measureReal_restrict_apply_univ, Tail]
    simp only [smul_eq_mul, mul_one]; ring

/-- The bound for the logarithmic derivative. -/
lemma deriv_ZZ_le (h : Small M ν ρ κ₀ ε G t a Λ z) :
    ‖(∫ x, ind Λ x * one1 M ν (act₀ M Λ z) x) +
      ∫ X : E × P, ind Λ X.1 * (M.f₂ X.2 * one2 M ν (act₀ M Λ z) X) ∂(volume.prod ν)‖ ≤
        volume.real Λ * (t * refC E t + Tail M ν κ₀ (t / ρ) a / vb E) * ‖ZZ M ν Λ z‖ := by
  have hs := h.set
  have i1 : Integrable (fun x : E => Λ.indicator (fun _ => (1 : ℝ)) x) :=
    (integrable_indicator_iff hs.hΛ).2 (integrableOn_const hs.hΛb.measure_lt_top.ne)
  have h1 : ‖∫ x, ind Λ x * one1 M ν (act₀ M Λ z) x‖ ≤
      volume.real Λ * (t * refC E t * ‖ZZ M ν Λ z‖) := by
    refine (norm_integral_le_of_norm_le (i1.mul_const (t * refC E t * ‖ZZ M ν Λ z‖))
      (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
    · by_cases hx : x ∈ Λ
      · rw [indicator_of_mem hx, one_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ind_le _)).trans (norm_one1_le h hx)
      · rw [ind_of_notMem hx, indicator_of_notMem hx]; simp
    · rw [integral_mul_const, integral_indicator hs.hΛ, integral_const, measureReal_restrict_apply_univ]
      simp
  refine (norm_add_le _ _).trans ((add_le_add h1 (rest_one_le h)).trans (le_of_eq ?_))
  ring

lemma Small.smul (h : Small M ν ρ κ₀ ε G t a Λ z) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Small M ν ρ κ₀ ε G t a Λ (s * z) := by
  refine ⟨⟨h.set.hM, h.set.below, h.set.ρ0, h.set.ρt, h.set.a0, h.set.hΛ, h.set.hΛb,
    act_act₀ h.set.hM h.set.hΛ h.set.hΛb _⟩, ?_, h.hT, h.ha, h.hη⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact mul_le_one_aux hs.2 (norm_nonneg _) h.hz

/-- The derivative along a ray. -/
lemma hasDerivAt_ray (h : Small M ν ρ κ₀ ε G t a Λ z) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ZZ M ν Λ (s * z)) (z * deriv (ZZ M ν Λ) (s * z)) s := by
  have h1 := (hasDerivAt_ZZ h.set.hM h.set.hΛ h.set.hΛb ((s : ℂ) * z)).2
  have h2 : HasDerivAt (fun w : ℂ => w * z) z (s : ℂ) := by simpa using (hasDerivAt_id (s : ℂ)).mul_const z
  have h3 := (h1.comp (s : ℂ) h2).comp_ofReal
  rw [h1.deriv]
  refine h3.congr_deriv (by ring)

/-- **The partition function has no zeros** for `|z| ≤ 1`. -/
theorem ZZ_ne_zero (h : Small M ν ρ κ₀ ε G t a Λ z) : ZZ M ν Λ z ≠ 0 := by
  have h1 := ne_zero_of_deriv_le (y := fun s : ℝ => ZZ M ν Λ (s * z))
    (y' := fun s : ℝ => z * deriv (ZZ M ν Λ) (s * z))
    (A := volume.real Λ * (t * refC E t + Tail M ν κ₀ (t / ρ) a / vb E)) (fun s _ => hasDerivAt_ray h s)
    (by simp [ZZ_zero]) (fun s hs => by
      have hs' := h.smul hs
      rw [norm_mul, (hasDerivAt_ZZ h.set.hM h.set.hΛ h.set.hΛb _).2.deriv]
      exact (mul_le_of_le_one_left (norm_nonneg _) h.hz).trans (deriv_ZZ_le hs')) 1 ⟨zero_le_one, le_rfl⟩
  simpa using h1

end NoZeros

/-! ## 17. Comparison of two gases with the same total activity -/

section Compare

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ : Set E} {z : ℂ}

/-- Main bodies with the test function `1`. -/
def pl (P : Type) (sk : List (E × ℝ)) : List (Body E P) := sk.map fun m => ⟨m.1, m.2, none, fun _ => 1⟩

lemma pl_pos (sk : List (E × ℝ)) : (pl P sk).map Body.pos = sk := by
  simp [pl, Function.comp_def, Body.pos]

lemma pl_cons (m : E × ℝ) (sk : List (E × ℝ)) : pl P (m :: sk) = ⟨m.1, m.2, none, fun _ => 1⟩ :: pl P sk := rfl

lemma pl_length (sk : List (E × ℝ)) : (pl P sk).length = sk.length := by simp [pl]

lemma pl_price (q : ℝ) (sk : List (E × ℝ)) : price M κ₀ t q (pl P sk) = t ^ sk.length := by
  induction sk with
  | nil => rfl
  | cons m sk ih =>
    rw [pl_cons, price_cons, ih, bw_none rfl, cst_of_plain plain_one, List.length_cons, pow_succ]; ring

lemma pl_fine (hM : M.Hyp ν ρ κ₀ ε G) {sk : List (E × ℝ)} (h : ∀ m ∈ sk, 0 ≤ m.2 ∧ m.2 ≤ 1) :
    ∀ b ∈ pl P sk, Fine M ν ρ κ₀ b := by
  intro b hb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
  exact fine_int (h m hm).1 (h m hm).2 (good_one hM)

lemma Adm.st {sk : List (E × ℝ)} (h : Adm Λ ε sk) : ∀ m ∈ sk, 0 ≤ m.2 ∧ m.2 ≤ 1 :=
  fun m hm => ⟨h.s0 m hm, h.s1 m hm⟩

/-- The weight of a list relative to the empty list. -/
noncomputable def W (t : ℝ) (Λ : Set E) (sk : List (E × ℝ)) : ℝ := t ^ sk.length * R t Λ sk / R t Λ []

/-- The new main bodies away from contact, for a function `U` of the lists. -/
noncomputable def ker (Λ : Set E) (ε : ℝ) (U : List (E × ℝ) → ℂ) (x : E) (s : ℝ) (sk : List (E × ℝ)) (r : ℝ × E) : ℂ :=
  ((farI ε ((x, s) :: sk) r.2 * (ov near1 x r.2 * chiS Λ sk r.2) : ℝ) : ℂ) * U ((r.2, 1) :: (x, s * r.1) :: sk)

/-- `U` solves the equation of a gas with the total activity `Y` up to an error `η`. -/
structure IsSol (t ε : ℝ) (Λ : Set E) (Y z : ℂ) (η : ℝ) (U : List (E × ℝ) → ℂ) : Prop where
  nil : U [] = 1
  bound : ∀ sk, Adm Λ ε sk → ‖U sk‖ ≤ W t Λ sk
  perm : ∀ sk sk', sk.Perm sk' → (∀ m ∈ sk, 0 ≤ m.2 ∧ m.2 ≤ 1) → U sk = U sk'
  int : ∀ x s sk, Adm Λ ε ((x, s) :: sk) → Integrable (ker Λ ε U x s sk) (unitInt.prod volume)
  eq : ∀ x s sk, Adm Λ ε ((x, s) :: sk) → ‖U ((x, s) :: sk) - (Y * U sk -
    z * ∫ r, (s : ℂ) * ker Λ ε U x s sk r ∂(unitInt.prod volume))‖ ≤ η * W t Λ ((x, s) :: sk)

/-- The normalized function of the lists. -/
noncomputable def Un (M : Model E P) (ν : Measure P) (Λ : Set E) (z : ℂ) (sk : List (E × ℝ)) : ℂ :=
  Phi (volume.prod ν) M.o ν M.f₁ (pl P sk) (act₀ M Λ z) / ZZ M ν Λ z

lemma V_pl (sk : List (E × ℝ)) (q a : ℝ) : V M κ₀ t q a Λ [] (pl P sk) = t ^ sk.length * R t Λ sk := by
  rw [V, pl_price, pl_pos, wS_nil, mul_one]

/-- **The gas solves the equation of the one-size gas up to a small error.** -/
theorem isSol (h : Small M ν ρ κ₀ ε G t a Λ z) :
    IsSol t ε Λ (∫ p, M.f₁ p ∂ν) z (ηB M ν ρ κ₀ ε G t a) (Un M ν Λ z) := by
  have hs := h.set
  have hM := hs.hM
  have hZ := ZZ_ne_zero h
  have hZ' : 0 < ‖ZZ M ν Λ z‖ := norm_pos_iff.2 hZ
  have hR := R_pos hs.below hs.t0.le hs.hΛ hs.hΛb (sk := []) (by simp)
  have hB := bnd_all hs h.hz h.hT h.ha h.hη
  have hb : ∀ sk, Adm Λ ε sk → ‖Un M ν Λ z sk‖ ≤ W t Λ sk := by
    intro sk hA
    have h1 := hB [] (pl P sk) Frn.nil (pl_fine hM hA.st) (by rw [pl_pos]; exact hA)
    rw [V_pl] at h1
    rw [Un, norm_div, div_le_iff₀ hZ']
    refine h1.trans (le_of_eq ?_)
    rw [W, ZZ]; ring
  have hker : ∀ x s sk, Adm Λ ε ((x, s) :: sk) → ker Λ ε (Un M ν Λ z) x s sk = fun r =>
      mainB M ν Λ ε (act₀ M Λ z) ⟨x, s, none, fun _ => 1⟩ (pl P sk) r / ZZ M ν Λ z := by
    intro x s sk _
    funext r
    rw [ker, mainB, Un, List.map_cons, pl_pos, pl_cons, pl_cons, mul_div_assoc]
    rfl
  have hstep := fun x s sk (hA : Adm Λ ε ((x, s) :: sk)) =>
    step_main hs h.hz (K := ‖Z (volume.prod ν) M.o (act₀ M Λ z)‖ / R t Λ []) (by positivity) hB h.hT
      (b := ⟨x, s, none, fun _ => 1⟩) (L := pl P sk) (pl_fine hM (sk := (x, s) :: sk) hA.st)
      (by rw [← pl_cons (P := P) (x, s) sk, pl_pos]; exact hA)
  refine ⟨?_, hb, fun sk sk' hp hm => ?_, fun x s sk hA => ?_, fun x s sk hA => ?_⟩
  · rw [Un]; exact div_self hZ
  · have hp' : (pl P sk).Perm (pl P sk') := hp.map _
    rw [Un, Un, Phi_perm hM.meas_o hM.act₁ hp' (fun b hb => (pl_fine hM hm b hb).ok) hs.act]
  · rw [hker x s sk hA]; exact (hstep x s sk hA).1.div_const _
  · obtain ⟨_, Er, hEr, heq⟩ := hstep x s sk hA
    have h1 : Un M ν Λ z ((x, s) :: sk) - ((∫ p, M.f₁ p ∂ν) * Un M ν Λ z sk -
        z * ∫ r, (s : ℂ) * ker Λ ε (Un M ν Λ z) x s sk r ∂(unitInt.prod volume)) = Er / ZZ M ν Λ z := by
      rw [hker x s sk hA]
      have h2 : ∫ r, (s : ℂ) * (mainB M ν Λ ε (act₀ M Λ z) ⟨x, s, none, fun _ => 1⟩ (pl P sk) r / ZZ M ν Λ z)
          ∂(unitInt.prod volume) = (∫ r, (s : ℂ) * mainB M ν Λ ε (act₀ M Λ z) ⟨x, s, none, fun _ => 1⟩ (pl P sk) r
            ∂(unitInt.prod volume)) / ZZ M ν Λ z := by
        rw [← integral_div]
        exact integral_congr_ae (Eventually.of_forall fun r => by ring)
      rw [h2, Un, Un, pl_cons, heq]
      simp only [one_mul, lden, lμ]
      ring
    rw [h1, norm_div, div_le_iff₀ hZ']
    refine hEr.trans (le_of_eq ?_)
    have h3 : V M κ₀ t (t / ρ) a Λ [] (⟨x, s, none, fun _ => 1⟩ :: pl P sk) =
        t ^ ((x, s) :: sk).length * R t Λ ((x, s) :: sk) := V_pl (P := P) ((x, s) :: sk) _ _
    rw [h3, W, ZZ]; ring

/-- **Two solutions of the same equation are close to each other.** -/
theorem compare (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) (hz : ‖z‖ ≤ 1) {Y : ℂ} (hY : ‖Y‖ ≤ ρ) {η₁ η₂ : ℝ}
    (h₁ : 0 ≤ η₁) (h₂ : 0 ≤ η₂) {U U' : List (E × ℝ) → ℂ} (hU : IsSol t ε Λ Y z η₁ U)
    (hU' : IsSol t ε Λ Y z η₂ U') {sk : List (E × ℝ)} (hA : Adm Λ ε sk) :
    ‖U sk - U' sk‖ ≤ (η₁ + η₂) * refC E t / (1 - ρ / t) * W t Λ sk := by
  have hM := h.hM
  have ht := h.t0
  have hC := one_le_refC h.below ht.le
  have hC0 : 0 < refC E t := zero_lt_one.trans_le hC
  have hR := R_pos h.below ht.le h.hΛ h.hΛb (sk := []) (by simp)
  have hq : 0 < 1 - ρ / t := by rw [sub_pos]; exact (div_lt_one ht).2 h.ρt
  have hW : ∀ {sk}, Adm Λ ε sk → 0 ≤ W t Λ sk := fun {sk} hA => by
    have := (R_pos h.below ht.le h.hΛ h.hΛb hA.st).le
    rw [W]; positivity
  set Kst := (η₁ + η₂) * refC E t / (1 - ρ / t) with hKst
  have hKst0 : 0 ≤ Kst := by positivity
  set θ := 1 - (1 - ρ / t) / refC E t with hθ
  have hθ1 : θ < 1 := by have : 0 < (1 - ρ / t) / refC E t := by positivity
                         linarith
  have hθ0 : 0 ≤ θ := by
    have h1 : (1 - ρ / t) / refC E t ≤ 1 := by
      rw [div_le_one hC0]
      have : 0 < ρ / t := div_pos h.ρ0 ht
      linarith
    linarith
  have hfix : θ * Kst + (η₁ + η₂) = Kst := by
    have h1 : t - ρ ≠ 0 := (sub_pos.2 h.ρt).ne'
    have h2 : (1 - ρ / t) / refC E t * Kst = η₁ + η₂ := by rw [hKst]; field_simp
    rw [hθ, sub_mul, one_mul, h2]; ring
  -- the iteration
  have key : ∀ K' : ℝ, 0 ≤ K' → (∀ sk, Adm Λ ε sk → ‖U sk - U' sk‖ ≤ (Kst + K') * W t Λ sk) →
      ∀ sk, Adm Λ ε sk → ‖U sk - U' sk‖ ≤ (Kst + θ * K') * W t Λ sk := by
    intro K' hK' hP sk hA
    cases sk with
    | nil =>
      rw [hU.nil, hU'.nil, sub_self, norm_zero]
      exact mul_nonneg (add_nonneg hKst0 (mul_nonneg hθ0 hK')) (hW hA)
    | cons m sk =>
      obtain ⟨x, s⟩ := m
      have hA' : Adm Λ ε sk := hA.sublist (by simp)
      have hL := pl_fine (P := P) hM hA.st
      have hposA : Adm Λ ε ((pl P ((x, s) :: sk)).map Body.pos) := by rw [pl_pos]; exact hA
      set K := (Kst + K') / R t Λ [] with hK
      -- the difference of the integrals
      have i1 := hU.int x s sk hA
      have i2 := hU'.int x s sk hA
      have n2 := main_integral_le h hz (K := K) (b := ⟨x, s, none, fun _ => 1⟩) (L := pl P sk) hL
        (F := fun r => (s : ℂ) * (ker Λ ε U x s sk r - ker Λ ε U' x s sk r)) (fun r hr => by
          have h1 := main_bound h (K := K) (b := ⟨x, s, none, fun _ => 1⟩) (L := pl P sk) hL hposA hr
            (g := ((farI ε ((x, s) :: sk) r.2 : ℝ) : ℂ) * (U ((r.2, 1) :: (x, s * r.1) :: sk) -
              U' ((r.2, 1) :: (x, s * r.1) :: sk))) (fun hA2 => by
              have hA3 : Adm Λ ε ((x, s * r.1) :: (r.2, 1) :: sk) := by
                have h2 : ((⟨x, s * r.1, none, fun _ => 1⟩ :: ⟨r.2, 1, none, fun _ => 1⟩ :: pl P sk :
                    List (Body E P))).map Body.pos = (x, s * r.1) :: (r.2, 1) :: sk :=
                  pl_pos (P := P) ((x, s * r.1) :: (r.2, 1) :: sk)
                rw [← h2]; exact hA2
              have hst : ∀ m ∈ (r.2, (1 : ℝ)) :: (x, s * r.1) :: sk, 0 ≤ m.2 ∧ m.2 ≤ 1 := fun m hm =>
                hA3.st m ((List.Perm.swap _ _ _).mem_iff.1 hm)
              have h3 := hP _ hA3
              rw [← hU.perm _ _ (List.Perm.swap _ _ _) hst, ← hU'.perm _ _ (List.Perm.swap _ _ _) hst] at h3
              have h4 : V M κ₀ t (t / ρ) a Λ [] (⟨r.2, 1, none, fun _ => 1⟩ :: ⟨x, s * r.1, none, fun _ => 1⟩ :: pl P sk) =
                  t ^ ((x, s * r.1) :: (r.2, 1) :: sk).length * R t Λ ((x, s * r.1) :: (r.2, 1) :: sk) := by
                have h5 := V_pl (M := M) (κ₀ := κ₀) (t := t) (Λ := Λ) (P := P)
                  ((r.2, 1) :: (x, s * r.1) :: sk) (t / ρ) a
                rw [R_perm (List.Perm.swap (x, s * r.1) (r.2, 1) sk)] at h5
                exact h5
              rw [norm_mul, h4]
              have h6 : ‖((farI ε ((x, s) :: sk) r.2 : ℝ) : ℂ)‖ ≤ 1 := by
                by_cases h7 : ∃ m ∈ (x, s) :: sk, Near ε m.1 r.2
                · rw [farI_of h7]; simp
                · rw [farI_of_not h7]; simp
              refine (mul_le_of_le_one_left (norm_nonneg _) h6).trans (h3.trans (le_of_eq ?_))
              rw [W, hK]; ring)
          rw [pl_pos] at h1
          refine le_of_eq_of_le (congrArg _ ?_) h1
          rw [ker, ker]; push_cast; ring)
      have n1 : ‖Y * (U sk - U' sk)‖ ≤ K * (t ^ (sk.length + 1) * (ρ / t * R t Λ sk)) := by
        rw [norm_mul]
        calc _ ≤ ρ * ((Kst + K') * W t Λ sk) := mul_le_mul hY (hP sk hA') (norm_nonneg _) h.ρ0.le
          _ = _ := by rw [W, hK, pow_succ]; field_simp
      have n3 := gain h (b := ⟨x, s, none, fun _ => 1⟩) (L := pl P sk) hL
      have e1 := hU.eq x s sk hA
      have e2 := hU'.eq x s sk hA
      have hpos1 : ((⟨x, s, none, fun _ => 1⟩ :: pl P sk : List (Body E P))).map Body.pos = (x, s) :: sk :=
        pl_pos (P := P) ((x, s) :: sk)
      have hpr : price M κ₀ t (t / ρ) (⟨x, s, none, fun _ => 1⟩ :: pl P sk : List (Body E P)) = t ^ (sk.length + 1) :=
        pl_price (P := P) (t / ρ) ((x, s) :: sk)
      rw [hpos1, pl_pos] at n3
      rw [hpos1, pl_pos, hpr] at n2
      have hint : ∫ r, (s : ℂ) * (ker Λ ε U x s sk r - ker Λ ε U' x s sk r) ∂(unitInt.prod volume) =
          (∫ r, (s : ℂ) * ker Λ ε U x s sk r ∂(unitInt.prod volume)) -
            ∫ r, (s : ℂ) * ker Λ ε U' x s sk r ∂(unitInt.prod volume) := by
        rw [← integral_sub (i1.const_mul _) (i2.const_mul _)]
        exact integral_congr_ae (Eventually.of_forall fun r => by ring)
      have hdec : U ((x, s) :: sk) - U' ((x, s) :: sk) = Y * (U sk - U' sk) -
          z * ∫ r, (s : ℂ) * (ker Λ ε U x s sk r - ker Λ ε U' x s sk r) ∂(unitInt.prod volume) +
          ((U ((x, s) :: sk) - (Y * U sk - z * ∫ r, (s : ℂ) * ker Λ ε U x s sk r ∂(unitInt.prod volume))) -
           (U' ((x, s) :: sk) - (Y * U' sk -
             z * ∫ r, (s : ℂ) * ker Λ ε U' x s sk r ∂(unitInt.prod volume)))) := by
        rw [hint]; ring
      have hKt : 0 ≤ K * t ^ (sk.length + 1) := by positivity
      rw [hdec]
      calc _ ≤ K * (t ^ (sk.length + 1) * (ρ / t * R t Λ sk)) +
            K * (t ^ (sk.length + 1) * (R t Λ ((x, s) :: sk) - R t Λ sk)) +
            (η₁ * W t Λ ((x, s) :: sk) + η₂ * W t Λ ((x, s) :: sk)) :=
            (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add n1 n2))
              ((norm_sub_le _ _).trans (add_le_add e1 e2)))
        _ = K * t ^ (sk.length + 1) * (ρ / t * R t Λ sk + (R t Λ ((x, s) :: sk) - R t Λ sk)) +
            (η₁ + η₂) * W t Λ ((x, s) :: sk) := by ring
        _ ≤ K * t ^ (sk.length + 1) * (θ * R t Λ ((x, s) :: sk)) + (η₁ + η₂) * W t Λ ((x, s) :: sk) :=
            add_le_add (mul_le_mul_of_nonneg_left n3 hKt) le_rfl
        _ = (θ * Kst + (η₁ + η₂) + θ * K') * W t Λ ((x, s) :: sk) := by
            have h8 : K * t ^ (sk.length + 1) * (θ * R t Λ ((x, s) :: sk)) =
                (Kst + K') * θ * W t Λ ((x, s) :: sk) := by
              rw [W, hK, List.length_cons]; ring
            rw [h8]; ring
        _ = _ := by rw [hfix]
  have iter : ∀ n : ℕ, ∀ sk, Adm Λ ε sk → ‖U sk - U' sk‖ ≤ (Kst + θ ^ n * 2) * W t Λ sk := by
    intro n
    induction n with
    | zero =>
      intro sk hA
      have h1 := (norm_sub_le (U sk) (U' sk)).trans (add_le_add (hU.bound sk hA) (hU'.bound sk hA))
      have h2 := hW hA
      rw [pow_zero, one_mul]
      nlinarith
    | succ n ih =>
      intro sk hA
      have h1 := key (θ ^ n * 2) (by positivity) ih sk hA
      rwa [← mul_assoc, ← pow_succ'] at h1
  have h1 : Tendsto (fun n : ℕ => (Kst + θ ^ n * 2) * W t Λ sk) atTop (𝓝 ((Kst + 0 * 2) * W t Λ sk)) :=
    ((tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const 2)).mul_const _)
  rw [zero_mul, add_zero] at h1
  exact ge_of_tendsto h1 (Eventually.of_forall fun n => iter n sk hA)

end Compare

/-! ## 18. The gas law in a finite region -/

section Log

/-- A non-vanishing function with a small logarithmic derivative. -/
lemma exists_log {q q' : ℝ → ℂ} {A : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt q (q' s) s)
    (hc : ContinuousOn q' (Icc 0 1)) (h0 : q 0 = 1) (hne : ∀ s ∈ Icc (0 : ℝ) 1, q s ≠ 0)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ‖q' s‖ ≤ A * ‖q s‖) : ∃ L : ℂ, q 1 = Complex.exp L ∧ ‖L‖ ≤ A := by
  set pr : ℝ → ℝ := fun s => max 0 (min 1 s) with hpr
  have hpm : ∀ s, pr s ∈ Icc (0 : ℝ) 1 := fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hpc : Continuous pr := by fun_prop
  have hpe : ∀ s ∈ Icc (0 : ℝ) 1, pr s = s := fun s hs => by
    simp only [hpr]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hqc : ContinuousOn q (Icc 0 1) := fun s hs => (h s hs).continuousAt.continuousWithinAt
  set g : ℝ → ℂ := fun s => q' (pr s) / q (pr s) with hg
  have hgc : Continuous g := by
    refine Continuous.div ?_ ?_ fun s => hne _ (hpm s)
    · exact hc.comp_continuous hpc hpm
    · exact hqc.comp_continuous hpc hpm
  have hgA : ∀ s, ‖g s‖ ≤ A := fun s => by
    have h1 := hA _ (hpm s)
    have h2 := norm_pos_iff.2 (hne _ (hpm s))
    simp only [hg]
    rw [norm_div, div_le_iff₀ h2]; exact h1
  set I : ℝ → ℂ := fun s => ∫ u in (0 : ℝ)..s, g u with hI
  have hId : ∀ s, HasDerivAt I (g s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have hF : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => q s * Complex.exp (-I s)) 0 s := by
    intro s hs
    have h1 := (h s hs).fun_mul (hId s).fun_neg.cexp
    refine h1.congr_deriv ?_
    have h2 := hne s hs
    simp only [hg, hpe s hs]
    field_simp
    ring
  have h1 := constant_of_has_deriv_right_zero (f := fun s => q s * Complex.exp (-I s)) (a := 0) (b := 1)
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hF s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have h2 : I 0 = 0 := by simp [hI]
  simp only [h2, h0, neg_zero, Complex.exp_zero, mul_one] at h1
  refine ⟨I 1, ?_, ?_⟩
  · rw [Complex.exp_neg] at h1
    have h3 := Complex.exp_ne_zero (I 1)
    field_simp at h1
    exact h1
  · have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := A) (f := g)
      fun s _ => hgA s
    simpa using h3

/-- Two entire functions without zeros on a ray, with nearly the same logarithmic derivative. -/
lemma exists_log_ratio {F F' : ℂ → ℂ} (hF : Differentiable ℂ F) (hF' : Differentiable ℂ F') (h0 : F 0 = 1)
    (h0' : F' 0 = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : ∀ s ∈ Icc (0 : ℝ) 1, F (s * z) ≠ 0)
    (hne' : ∀ s ∈ Icc (0 : ℝ) 1, F' (s * z) ≠ 0) {A : ℝ}
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv F (s * z) / F (s * z) - deriv F' (s * z) / F' (s * z)‖ ≤ A) :
    ∃ L : ℂ, ‖L‖ ≤ A ∧ F z = F' z * Complex.exp L := by
  have ray : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ s : ℝ,
      HasDerivAt (fun s : ℝ => f (s * z)) (z * deriv f (s * z)) s := by
    intro f hf s
    have h2 : HasDerivAt (fun w : ℂ => w * z) z (s : ℂ) := by simpa using (hasDerivAt_id (s : ℂ)).mul_const z
    exact ((hf ((s : ℂ) * z)).hasDerivAt.comp (s : ℂ) h2).comp_ofReal.congr_deriv (by ring)
  have cZ : Continuous (deriv F) := (hF.contDiff (n := 1)).continuous_deriv le_rfl
  have cZ' : Continuous (deriv F') := (hF'.contDiff (n := 1)).continuous_deriv le_rfl
  have hray : Continuous fun s : ℝ => (s : ℂ) * z := by fun_prop
  have c1 : Continuous fun s : ℝ => F (s * z) := hF.continuous.comp hray
  have c2 : Continuous fun s : ℝ => F' (s * z) := hF'.continuous.comp hray
  have c3 : Continuous fun s : ℝ => z * deriv F (s * z) := continuous_const.mul (cZ.comp hray)
  have c4 : Continuous fun s : ℝ => z * deriv F' (s * z) := continuous_const.mul (cZ'.comp hray)
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => F (s * z) / F' (s * z))
      ((z * deriv F (s * z) * F' (s * z) - F (s * z) * (z * deriv F' (s * z))) / F' (s * z) ^ 2) s :=
    fun s hs => (ray hF s).fun_div (ray hF' s) (hne' s hs)
  have hc : ContinuousOn (fun s : ℝ => (z * deriv F (s * z) * F' (s * z) -
      F (s * z) * (z * deriv F' (s * z))) / F' (s * z) ^ 2) (Icc 0 1) := by
    have c5 : Continuous fun s : ℝ => z * deriv F (s * z) * F' (s * z) - F (s * z) * (z * deriv F' (s * z)) :=
      (c3.mul c2).sub (c1.mul c4)
    have c6 : Continuous fun s : ℝ => F' (s * z) ^ 2 := c2.pow 2
    exact c5.continuousOn.div c6.continuousOn fun s hs => pow_ne_zero 2 (hne' s hs)
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖(z * deriv F (s * z) * F' (s * z) - F (s * z) * (z * deriv F' (s * z))) /
      F' (s * z) ^ 2‖ ≤ A * ‖F (s * z) / F' (s * z)‖ := by
    intro s hs
    have h3 := hA s hs
    have h4 := hne s hs
    have h5 := hne' s hs
    generalize F (s * z) = u at h3 h4 ⊢
    generalize F' (s * z) = v at h3 h5 ⊢
    generalize deriv F (s * z) = u' at h3 ⊢
    generalize deriv F' (s * z) = v' at h3 ⊢
    have h6 : (z * u' * v - u * (z * v')) / v ^ 2 = z * (u' / u - v' / v) * (u / v) := by field_simp
    rw [h6, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans h3
  obtain ⟨L, h1, h2⟩ := exists_log hd hc (by simp [h0, h0'])
    (fun s hs => div_ne_zero (hne s hs) (hne' s hs)) hb
  have h3 : ((1 : ℝ) : ℂ) * z = z := by simp
  have h4 := hne' 1 ⟨zero_le_one, le_rfl⟩
  rw [h3] at h1 h4
  exact ⟨L, h2, by rw [← h1, mul_div_cancel₀ _ h4]⟩

end Log

section Reference

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- **Bodies of one size**, as a gas with a trivial label. -/
noncomputable def refM (E : Type) [NormedAddCommGroup E] (Y : ℂ) : Model E Unit where
  o X X' := near1 X.1 X'.1
  rad _ := 1 / 2
  main := univ
  f₁ _ := Y
  f₂ _ := 0
  test := {φ | ∃ c : ℂ, ‖c‖ ≤ 1 ∧ φ = fun _ => c}

lemma refM_hyp {Y : ℂ} {ρ ε : ℝ} (hY : ‖Y‖ ≤ ρ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 10) :
    (refM E Y).Hyp (Measure.dirac ()) ρ 1 ε 1 where
  ρ0 := (norm_nonneg _).trans hY
  κ1 := le_rfl
  ε0 := h0
  ε1 := h1
  G0 := zero_le_one
  symm := fun X X' h => near1_symm _ _ h
  meas_o := (measurable_fst.fst.prodMk measurable_snd.fst) (measurableSet_near1 (E := E))
  rad_nonneg := fun _ => by norm_num [refM]
  rad_meas := measurable_const
  rad_main := fun _ _ => by norm_num [refM]
  range := fun x p x' p' h => by
    have h2 : dist x x' ≤ 1 := h
    norm_num [refM]; exact h2
  core := fun _ _ _ _ x x' h => by
    show dist x x' ≤ 1
    linarith
  shell := fun _ _ _ _ x x' h => by
    have h2 : dist x x' ≤ 1 := h
    linarith
  act₁ := ⟨measurable_const, integrable_const _⟩
  main_meas := MeasurableSet.univ
  supp₁ := fun p hp => absurd (mem_univ p) hp
  supp₂ := fun _ _ => rfl
  act₂ := ⟨measurable_const, integrable_zero _ _ _⟩
  test_meas := fun φ ⟨c, _, h⟩ => by rw [h]; exact measurable_const
  test_norm := fun φ ⟨c, hc, h⟩ p => by rw [h]; exact hc
  test_one := ⟨1, by simp, rfl⟩
  test_mul := fun φ ⟨c, hc, h⟩ φ' ⟨c', hc', h'⟩ => ⟨c * c', by
    rw [norm_mul]; exact mul_le_one_aux hc (norm_nonneg _) hc', by rw [h, h']⟩
  test_ov := fun x X hX => absurd (mem_univ X.2) hX
  test_no := fun x X hX => absurd (mem_univ X.2) hX
  int_le := by simpa [refM] using hY
  test_int := fun φ ⟨c, hc, h⟩ => by
    have h1 : ∫ p, φ p * (refM E Y).f₁ p ∂(Measure.dirac ()) = c * Y := by rw [h]; simp [refM]
    rw [h1, norm_mul, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hY
  split := fun x x' _ => by
    have hρ : 0 ≤ ρ := (norm_nonneg _).trans hY
    have h2 : ∀ p p' : Unit, ‖((ov (refM E Y).o (x, p) (x', p') : ℝ) : ℂ) -
        ∑ _i : Fin 1, ((ov near1 x x' : ℝ) : ℂ) * 1 * 1‖ = 0 := fun p p' => by
      have h3 : ov (refM E Y).o (x, p) (x', p') = ov near1 x x' := rfl
      rw [h3]; simp
    refine ⟨Fin 1, inferInstance, fun _ => ((ov near1 x x' : ℝ) : ℂ), fun _ _ => 1, fun _ _ => 1,
      fun _ => ⟨1, by simp, rfl⟩, fun _ => ⟨1, by simp, rfl⟩, by simpa using norm_ov_le (o := near1) x x', ?_, ?_, ?_⟩
    · intro p _; simp only [h2, zero_mul, integral_zero]; exact hρ
    · intro p _; simp only [h2, zero_mul, integral_zero]; exact hρ
    · simp only [h2, zero_mul, integral_zero]; exact sq_nonneg _

/-- The partition function of the reference gas is the one of `HardSpheres`. -/
theorem ZZ_ref {Λ : Set E} (hΛ : MeasurableSet Λ) (Y z : ℂ) :
    ZZ (refM E Y) (Measure.dirac ()) Λ z = HardSpheres.Xi 1 Λ (z * Y) := by
  have ho : MeasurableSet {p : (E × Unit) × (E × Unit) | (refM E Y).o p.1 p.2} :=
    (measurable_fst.fst.prodMk measurable_snd.fst) (measurableSet_near1 (E := E))
  have hg : MeasurePreserving (fun x : E => (x, ())) volume ((volume : Measure E).prod (Measure.dirac ())) :=
    ⟨measurable_id.prodMk measurable_const, by rw [Measure.prod_dirac]⟩
  have hF : Measurable (act₀ (refM E Y) Λ z) :=
    (((measurable_ind hΛ).comp measurable_fst).mul (measurable_const.add measurable_const)).const_mul z
  rw [← Z_indicator hΛ, ZZ, Z, Z]
  refine tsum_congr fun k => ?_
  congr 1
  have h1 := measurePreserving_pi (fun _ : Fin k => (volume : Measure E))
    (fun _ : Fin k => (volume : Measure E).prod (Measure.dirac ())) (fun _ => hg)
  have hwm : Measurable fun x : Fin k → E × Unit => wt (refM E Y).o (act₀ (refM E Y) Λ z) x :=
    (measurable_wt (Θ := Unit) ho (K := fun _ => act₀ (refM E Y) Λ z) (hF.comp measurable_snd) k).comp
      (measurable_const (a := ()) |>.prodMk measurable_id)
  rw [cfg, cfg, ← h1.map_eq, integral_map h1.measurable.aemeasurable hwm.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h2 : act₀ (refM E Y) Λ z = fun X => Λ.indicator (fun _ => z * Y) X.1 := by
    funext X
    rw [act₀, ind]
    by_cases hx : X.1 ∈ Λ
    · rw [indicator_of_mem hx, indicator_of_mem hx]; simp [refM]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  rw [h2]
  rfl

end Reference

section GasLaw

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ : Set E} {z : ℂ}

lemma Bt_ref_le (hM : M.Hyp ν ρ κ₀ ε G) (hG : 1 ≤ G) : Bt E 1 1 ≤ Bt E κ₀ G := by
  refine pow_le_pow_left₀ (by rw [Cn]; norm_num) ?_ _
  have h4 : 1 ≤ G * κ₀ := one_le_mul_of_one_le_of_one_le hG hM.κ1
  rw [Cn, Cn]; linarith

lemma Tail_ref (Y : ℂ) (q a : ℝ) : Tail (refM E Y) (Measure.dirac ()) 1 q a = 0 := by
  simp [Tail, refM]

/-- The reference gas satisfies the assumptions of the estimate as well. -/
lemma small_ref (h : Small M ν ρ κ₀ ε G t a Λ z) (hG : 1 ≤ G) {Y : ℂ} (hY : ‖Y‖ ≤ ρ) :
    Small (refM E Y) (Measure.dirac ()) ρ 1 ε 1 t a Λ z := by
  have hs := h.set
  have hM := hs.hM
  have hM' := refM_hyp (E := E) hY hM.ε0 hM.ε1
  have ht := hs.t0
  have hκ := hM.κ1
  have hB := Bt_ref_le (E := E) hM hG
  have hB0 := zero_le_one.trans (one_le_Bt (E := E) hM')
  have hB1 := hB0.trans hB
  have hv := (vb_pos (E := E)).le
  have hcs := mul_nonneg (cs_nonneg (E := E)) hM.ε0
  have hC := refC_nonneg (E := E) ht.le
  have hT := Tail_nonneg (a := a) hs.q0 hM
  refine ⟨⟨hM', hs.below, hs.ρ0, hs.ρt, hs.a0, hs.hΛ, hs.hΛb, act_act₀ hM' hs.hΛ hs.hΛb z⟩, h.hz, ?_, ?_, ?_⟩
  · simp [refM]
  · rw [Tail_ref, add_zero]
    refine le_trans ?_ ((le_add_of_nonneg_right hT).trans h.ha)
    rw [rate, rate]
    gcongr
  · refine le_trans ?_ h.hη
    rw [ηB, ηB, Tail_ref, mul_zero, add_zero]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    gcongr

/-- The error of the gas law per volume. -/
noncomputable def errA (M : Model E P) (ν : Measure P) (ρ κ₀ ε G t a : ℝ) : ℝ :=
  t * refC E t * (2 * ηB M ν ρ κ₀ ε G t a * refC E t / (1 - ρ / t)) + Tail M ν κ₀ (t / ρ) a / vb E

lemma ηB_nonneg (h : Setup M ν ρ κ₀ ε G t a Λ (act₀ M Λ z)) : 0 ≤ ηB M ν ρ κ₀ ε G t a := by
  have hM := h.hM
  have ht := h.t0
  have hκ := zero_le_one.trans hM.κ1
  have hB := zero_le_one.trans (one_le_Bt (E := E) hM)
  have hcs := mul_nonneg (cs_nonneg (E := E)) hM.ε0
  have hC := refC_nonneg (E := E) ht.le
  have hT := Tail_nonneg (a := a) h.q0 hM
  rw [ηB]; positivity

/-- **The difference of the logarithmic derivatives of the two gases.** -/
lemma log_deriv_sub_le (h : Small M ν ρ κ₀ ε G t a Λ z) (hG : 1 ≤ G) :
    ‖deriv (ZZ M ν Λ) z / ZZ M ν Λ z - deriv (ZZ (refM E (∫ p, M.f₁ p ∂ν)) (Measure.dirac ()) Λ) z /
      ZZ (refM E (∫ p, M.f₁ p ∂ν)) (Measure.dirac ()) Λ z‖ ≤
        volume.real Λ * errA M ν ρ κ₀ ε G t a := by
  set Y := ∫ p, M.f₁ p ∂ν with hYdef
  have hs := h.set
  have hM := hs.hM
  have hY : ‖Y‖ ≤ ρ := hM.int_le
  have h' := small_ref h hG hY
  have hs' := h'.set
  have hM' := hs'.hM
  have ht := hs.t0
  have hZ := ZZ_ne_zero h
  have hZ' := ZZ_ne_zero h'
  have hR := R_pos hs.below ht.le hs.hΛ hs.hΛb (sk := []) (by simp)
  have hC0 := zero_le_one.trans (one_le_refC hs.below ht.le)
  have hη0 := ηB_nonneg hs
  have hη' : ηB (refM E Y) (Measure.dirac ()) ρ 1 ε 1 t a ≤ ηB M ν ρ κ₀ ε G t a := by
    have hB := Bt_ref_le (E := E) hM hG
    have hB0 := zero_le_one.trans (one_le_Bt (E := E) hM')
    have hB1 := hB0.trans hB
    have hκ := hM.κ1
    have hcs := mul_nonneg (cs_nonneg (E := E)) hM.ε0
    have hC := refC_nonneg (E := E) ht.le
    have hT := Tail_nonneg (a := a) hs.q0 hM
    rw [ηB, ηB, Tail_ref, mul_zero, add_zero]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    gcongr
  have hη'0 := ηB_nonneg hs'
  have hq : 0 < 1 - ρ / t := by rw [sub_pos]; exact (div_lt_one ht).2 hs.ρt
  obtain ⟨i1, d1⟩ := hasDerivAt_ZZ hM hs.hΛ hs.hΛb z
  obtain ⟨i2, d2⟩ := hasDerivAt_ZZ hM' hs.hΛ hs.hΛb z
  have hrest : ∫ X : E × Unit, ind Λ X.1 * ((refM E Y).f₂ X.2 * one2 (refM E Y) (Measure.dirac ())
      (act₀ (refM E Y) Λ z) X) ∂((volume : Measure E).prod (Measure.dirac ())) = 0 := by simp [refM]
  rw [hrest, add_zero] at d2
  rw [d1.deriv, d2.deriv]
  -- the single main bodies
  have hU := isSol h
  have hU' : IsSol t ε Λ Y z (ηB (refM E Y) (Measure.dirac ()) ρ 1 ε 1 t a) (Un (refM E Y) (Measure.dirac ()) Λ z) := by
    have h1 := isSol h'
    have h2 : ∫ p, (refM E Y).f₁ p ∂(Measure.dirac ()) = Y := by simp [refM]
    rwa [h2] at h1
  have hcmp : ∀ x ∈ Λ, ‖one1 M ν (act₀ M Λ z) x / ZZ M ν Λ z -
      one1 (refM E Y) (Measure.dirac ()) (act₀ (refM E Y) Λ z) x / ZZ (refM E Y) (Measure.dirac ()) Λ z‖ ≤
        t * refC E t * (2 * ηB M ν ρ κ₀ ε G t a * refC E t / (1 - ρ / t)) := by
    intro x hx
    have hA : Adm Λ ε [(x, (1 : ℝ))] := by
      refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, by simp, by simp⟩ <;>
        rw [List.mem_singleton.1 hm]
      · exact hx
      · exact zero_le_one
    have h1 := compare hs h.hz hY hη0 hη'0 hU hU' hA
    have h2 := R_cons_le hs.below ht.le hs.hΛ hs.hΛb (m := (x, 1)) zero_le_one le_rfl (sk := []) (by simp)
    have h3 : W t Λ [(x, 1)] ≤ t * refC E t := by
      rw [W, div_le_iff₀ hR]
      simp only [List.length_cons, List.length_nil, zero_add, pow_one]
      calc _ ≤ t * (refC E t * R t Λ []) := mul_le_mul_of_nonneg_left h2 ht.le
        _ = _ := by ring
    have h4 : (ηB M ν ρ κ₀ ε G t a + ηB (refM E Y) (Measure.dirac ()) ρ 1 ε 1 t a) * refC E t / (1 - ρ / t) ≤
        2 * ηB M ν ρ κ₀ ε G t a * refC E t / (1 - ρ / t) := by
      have : ηB M ν ρ κ₀ ε G t a + ηB (refM E Y) (Measure.dirac ()) ρ 1 ε 1 t a ≤
          2 * ηB M ν ρ κ₀ ε G t a := by linarith
      gcongr
    refine le_trans h1 ?_
    rw [mul_comm (t * refC E t)]
    have hW0 : 0 ≤ W t Λ [(x, 1)] := by
      have := (R_pos hs.below ht.le hs.hΛ hs.hΛb hA.st).le
      rw [W]; positivity
    exact mul_le_mul h4 h3 hW0 (by positivity)
  set KK := t * refC E t * (2 * ηB M ν ρ κ₀ ε G t a * refC E t / (1 - ρ / t)) with hKK
  have hKK0 : 0 ≤ KK := by positivity
  have i3 : Integrable (fun x : E => Λ.indicator (fun _ => (1 : ℝ)) x) :=
    (integrable_indicator_iff hs.hΛ).2 (integrableOn_const hs.hΛb.measure_lt_top.ne)
  have hI : ‖(∫ x, ind Λ x * one1 M ν (act₀ M Λ z) x) / ZZ M ν Λ z -
      (∫ x, ind Λ x * one1 (refM E Y) (Measure.dirac ()) (act₀ (refM E Y) Λ z) x) /
        ZZ (refM E Y) (Measure.dirac ()) Λ z‖ ≤ volume.real Λ * KK := by
    rw [← integral_div, ← integral_div, ← integral_sub (i1.div_const _) (i2.div_const _)]
    refine (norm_integral_le_of_norm_le (i3.mul_const KK) (Eventually.of_forall fun x => ?_)).trans
      (le_of_eq ?_)
    · rw [mul_div_assoc, mul_div_assoc, ← mul_sub, norm_mul]
      by_cases hx : x ∈ Λ
      · rw [indicator_of_mem hx]
        exact mul_le_mul (norm_ind_le x) (hcmp x hx) (norm_nonneg _) zero_le_one
      · rw [ind_of_notMem hx, indicator_of_notMem hx]; simp
    · rw [integral_mul_const, integral_indicator hs.hΛ, integral_const, measureReal_restrict_apply_univ]
      simp
  have hJ : ‖(∫ X : E × P, ind Λ X.1 * (M.f₂ X.2 * one2 M ν (act₀ M Λ z) X) ∂(volume.prod ν)) /
      ZZ M ν Λ z‖ ≤ volume.real Λ * (Tail M ν κ₀ (t / ρ) a / vb E) := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hZ)]; exact rest_one_le h
  rw [add_div, add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add hI hJ).trans (le_of_eq ?_))
  rw [errA]; ring

/-- **The gas law in a finite region.** The partition function of bodies with fluctuating labels is the one of
the bodies of unit diameter at the total activity of the main bodies, up to a factor whose logarithm is
small per volume. In particular it has no zeros. -/
theorem gas_law (h : Small M ν ρ κ₀ ε G t a Λ z) (hG : 1 ≤ G) :
    HardSpheres.Xi 1 Λ (z * ∫ p, M.f₁ p ∂ν) ≠ 0 ∧ ∃ L : ℂ, ‖L‖ ≤ volume.real Λ * errA M ν ρ κ₀ ε G t a ∧
      ZZ M ν Λ z = HardSpheres.Xi 1 Λ (z * ∫ p, M.f₁ p ∂ν) * Complex.exp L := by
  set Y := ∫ p, M.f₁ p ∂ν with hYdef
  have hs := h.set
  have hY : ‖Y‖ ≤ ρ := hs.hM.int_le
  have h' := small_ref h hG hY
  have dZ : Differentiable ℂ (ZZ M ν Λ) := fun w =>
    (hasDerivAt_ZZ hs.hM hs.hΛ hs.hΛb w).2.differentiableAt
  have dZ' : Differentiable ℂ (ZZ (refM E Y) (Measure.dirac ()) Λ) := fun w =>
    (hasDerivAt_ZZ h'.set.hM hs.hΛ hs.hΛb w).2.differentiableAt
  obtain ⟨L, h1, h2⟩ := exists_log_ratio dZ dZ' ZZ_zero ZZ_zero h.hz
    (fun s hs => ZZ_ne_zero (h.smul hs)) (fun s hs => ZZ_ne_zero (h'.smul hs))
    (fun s hs => log_deriv_sub_le (h.smul hs) hG)
  have h3 := ZZ_ne_zero h'
  rw [ZZ_ref hs.hΛ] at h2 h3
  exact ⟨h3, L, h1, h2⟩

end GasLaw

/-! ## 19. Uniform constants -/

section Uniform

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- **The price of contact**, `[2(1+G)]^M κ₀^(M+1)` with `M = 4^d + 1`. -/
noncomputable def BB (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (κ₀ G : ℝ) : ℝ :=
  (2 * (1 + G)) ^ (4 ^ dm E + 1) * κ₀ ^ (4 ^ dm E + 2)

/-- **The weight of the bodies that are not main bodies**: exponential in `κ₀` times the volume that they exclude. -/
noncomputable def tail {P : Type} [MeasurableSpace P] (M : Model E P) (ν : Measure P) (κ₀ C : ℝ) : ℝ :=
  ∫ p, ‖M.f₂ p‖ * Real.exp (C * κ₀ * gr M p) ∂ν

/-- **The error of the gas law**: width of the main labels, with the price of contact, and total weight of
all other labels. -/
noncomputable def err {P : Type} [MeasurableSpace P] (M : Model E P) (ν : Measure P) (κ₀ ε G C : ℝ) : ℝ :=
  BB E κ₀ G * ε + tail M ν κ₀ C

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] in
lemma BB_pos {κ₀ G : ℝ} (hκ : 1 ≤ κ₀) (hG : 1 ≤ G) : 0 < BB E κ₀ G := by
  have : 0 < κ₀ := zero_lt_one.trans_le hκ
  rw [BB]; positivity

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] in
lemma Bt_le_BB {κ₀ G : ℝ} (hκ : 1 ≤ κ₀) (hG : 1 ≤ G) : κ₀ * Bt E κ₀ G ≤ BB E κ₀ G := by
  have hκ0 : 0 < κ₀ := zero_lt_one.trans_le hκ
  have h1 : Cn κ₀ G ≤ κ₀ * (2 * (1 + G)) := by
    rw [Cn]
    have : 0 ≤ (κ₀ - 1) * (2 + G) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h2 : 0 ≤ Cn κ₀ G := by rw [Cn]; positivity
  calc κ₀ * Bt E κ₀ G ≤ κ₀ * (κ₀ * (2 * (1 + G))) ^ (4 ^ dm E + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 _) hκ0.le
    _ = BB E κ₀ G := by rw [BB, mul_pow, pow_succ κ₀ (4 ^ dm E + 1)]; ring

/-- **Constants that do not depend on the bodies.** They depend on the norm of `E` and on the bound `ρ` for the
total activity only. -/
theorem exists_small {ρ t : ℝ} (hρ : 0 < ρ) (hρt : ρ < t) (hb : Below E t) :
    ∃ (C₂ C δ : ℝ) (a : ℝ → ℝ), 0 < C₂ ∧ 0 < C ∧ 0 < δ ∧ ∀ {P : Type} [MeasurableSpace P] (M : Model E P)
      (ν : Measure P) [SigmaFinite ν] {κ₀ ε G : ℝ}, M.Hyp ν ρ κ₀ ε G → 1 ≤ G →
        Integrable (fun p => ‖M.f₂ p‖ * Real.exp (C₂ * κ₀ * gr M p)) ν → err M ν κ₀ ε G C₂ ≤ δ →
          (∀ {Λ : Set E}, MeasurableSet Λ → Bornology.IsBounded Λ → ∀ {z : ℂ}, ‖z‖ ≤ 1 →
            Small M ν ρ κ₀ ε G t (a κ₀) Λ z) ∧ errA M ν ρ κ₀ ε G t (a κ₀) ≤ C * err M ν κ₀ ε G C₂ := by
  have ht : 0 < t := hρ.trans hρt
  have hq : 0 < t / ρ := div_pos ht hρ
  have hv := vb_pos (E := E)
  have hcs := cs_nonneg (E := E)
  have hC1 := one_le_refC hb ht.le
  have hC0 : 0 < refC E t := zero_lt_one.trans_le hC1
  have h1ρ : 0 < 1 - ρ / t := by rw [sub_pos]; exact (div_lt_one ht).2 hρt
  set A := t * refC E t with hA
  have hA0 : 0 < A := by positivity
  set a₀ := A * (vb E + 1) + 1 with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  set C₂ := t / ρ * a₀ + 5 ^ dm E + 2 with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set c₂ := t / ρ * vb E with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set c₁ := (17 ^ dm E + 1) * cs E with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set c₃ := A * c₁ + 2 ^ dm E * c₂ with hc₃
  have hc₃0 : 0 < c₃ := by positivity
  set gap := (1 - ρ / t) / (2 * refC E t) with hgap
  have hgap0 : 0 < gap := by positivity
  set δ := min (1 / (c₁ + 1)) (min (1 / c₂) (gap / c₃)) with hδ
  have hδ0 : 0 < δ := by positivity
  set C := t * refC E t * (2 * c₃ * refC E t / (1 - ρ / t)) + c₂ / vb E with hC
  have hC' : 0 < C := by positivity
  refine ⟨C₂, C, δ, fun κ₀ => A * κ₀ * (vb E + 1) + 1, hC₂0, hC', hδ0, fun {P} _ M ν _ {κ₀ ε G} hM hG hT herr => ?_⟩
  beta_reduce
  have hκ := hM.κ1
  have hκ0 : 0 < κ₀ := zero_lt_one.trans_le hκ
  have hlog := Real.log_nonneg hκ
  have hε := hM.ε0
  set a := A * κ₀ * (vb E + 1) + 1 with ha
  have ha0 : 0 < a := by positivity
  have haa : a ≤ a₀ * κ₀ := by rw [ha, ha₀]; linarith [mul_comm κ₀ (A * (vb E + 1))]
  -- the bodies that are not main bodies
  have hTw : ∀ p, Tw M κ₀ (t / ρ) a p * gr M p * vb E ≤ c₂ * Real.exp (C₂ * κ₀ * gr M p) := by
    intro p
    have hg1 := one_le_gr hM p
    have hg := gr_nonneg hM p
    have h1 : gr M p ≤ Real.exp (κ₀ * gr M p) := by
      calc gr M p ≤ gr M p + 1 := le_add_of_nonneg_right zero_le_one
        _ ≤ Real.exp (gr M p) := Real.add_one_le_exp _
        _ ≤ _ := Real.exp_le_exp.2 (le_mul_of_one_le_left hg hκ)
    have h2 : t / ρ * a * gr M p * 1 ≤ t / ρ * a₀ * κ₀ * gr M p := by
      calc _ = t / ρ * (a * gr M p) := by ring
        _ ≤ t / ρ * (a₀ * κ₀ * gr M p) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haa hg) hq.le
        _ = _ := by ring
    have h3 : (5 ^ dm E * gr M p + 1) * Real.log κ₀ ≤ (5 ^ dm E + 1) * κ₀ * gr M p := by
      calc _ ≤ (5 ^ dm E * gr M p + gr M p) * κ₀ :=
            mul_le_mul (by linarith) (Real.log_le_self hκ0.le) hlog (by positivity)
        _ = _ := by ring
    have h4 : Tw M κ₀ (t / ρ) a p ≤ t / ρ * Real.exp ((t / ρ * a₀ + (5 ^ dm E + 1)) * κ₀ * gr M p) := by
      have h5 : (t / ρ * a₀ + (5 ^ dm E + 1)) * κ₀ * gr M p =
          t / ρ * a₀ * κ₀ * gr M p + (5 ^ dm E + 1) * κ₀ * gr M p := by ring
      rw [Tw, wgt, h5, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 h2) (Real.exp_le_exp.2 h3)
        (Real.exp_pos _).le (Real.exp_pos _).le) hq.le
    have h6 : Real.exp (C₂ * κ₀ * gr M p) =
        Real.exp ((t / ρ * a₀ + (5 ^ dm E + 1)) * κ₀ * gr M p) * Real.exp (κ₀ * gr M p) := by
      rw [← Real.exp_add]; congr 1; rw [hC₂]; ring
    rw [h6, hc₂]
    calc _ ≤ t / ρ * Real.exp ((t / ρ * a₀ + (5 ^ dm E + 1)) * κ₀ * gr M p) * Real.exp (κ₀ * gr M p) * vb E := by
          gcongr
      _ = _ := by ring
  have hTi : Integrable (fun p => ‖M.f₂ p‖ * (Tw M κ₀ (t / ρ) a p * gr M p * vb E)) ν := by
    refine Integrable.mono' (hT.const_mul c₂) ((hM.act₂.meas.norm.mul (((measurable_Tw hM _ _).mul
      (measurable_gr hM)).mul_const _)).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    have h1 := (Tw_pos (M := M) (κ₀ := κ₀) (a := a) hq p).le
    have h2 := gr_nonneg hM p
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ ‖M.f₂ p‖ * (c₂ * Real.exp (C₂ * κ₀ * gr M p)) := mul_le_mul_of_nonneg_left (hTw p) (norm_nonneg _)
      _ = _ := by ring
  have hTail : Tail M ν κ₀ (t / ρ) a ≤ c₂ * tail M ν κ₀ C₂ := by
    rw [Tail, tail, ← integral_const_mul]
    refine integral_mono hTi (hT.const_mul c₂) fun p => ?_
    calc _ ≤ ‖M.f₂ p‖ * (c₂ * Real.exp (C₂ * κ₀ * gr M p)) := mul_le_mul_of_nonneg_left (hTw p) (norm_nonneg _)
      _ = _ := by ring
  have htail0 : 0 ≤ tail M ν κ₀ C₂ := integral_nonneg fun p => by positivity
  -- the near bodies
  have hBB := Bt_le_BB (E := E) hκ hG
  have hBB0 := BB_pos (E := E) hκ hG
  have hBt0 := zero_le_one.trans (one_le_Bt (E := E) hM)
  set e₁ := BB E κ₀ G * ε with he₁
  have he₁0 : 0 ≤ e₁ := by positivity
  have herr' : e₁ + tail M ν κ₀ C₂ ≤ δ := herr
  have hBε : κ₀ * Bt E κ₀ G * ε ≤ e₁ := mul_le_mul_of_nonneg_right hBB hε
  have hη : ηB M ν ρ κ₀ ε G t a ≤ c₃ * (e₁ + tail M ν κ₀ C₂) := by
    rw [ηB]
    calc _ = A * c₁ * (κ₀ * Bt E κ₀ G * ε) + 2 ^ dm E * Tail M ν κ₀ (t / ρ) a := by rw [hA, hc₁]; ring
      _ ≤ A * c₁ * e₁ + 2 ^ dm E * (c₂ * tail M ν κ₀ C₂) := by gcongr
      _ = A * c₁ * e₁ + 2 ^ dm E * c₂ * tail M ν κ₀ C₂ := by ring
      _ ≤ c₃ * e₁ + c₃ * tail M ν κ₀ C₂ := by
          have h1 : A * c₁ ≤ c₃ := by rw [hc₃]; exact le_add_of_nonneg_right (by positivity)
          have h2 : 2 ^ dm E * c₂ ≤ c₃ := by rw [hc₃]; exact le_add_of_nonneg_left (by positivity)
          gcongr
      _ = _ := by ring
  have herr0 : 0 ≤ e₁ + tail M ν κ₀ C₂ := add_nonneg he₁0 htail0
  have hrate : rate E κ₀ ε G t + Tail M ν κ₀ (t / ρ) a ≤ a := by
    have h1 : c₂ * tail M ν κ₀ C₂ ≤ 1 := by
      have h2 : tail M ν κ₀ C₂ ≤ 1 / c₂ := (le_add_of_nonneg_left he₁0).trans
        (herr'.trans ((min_le_right _ _).trans (min_le_left _ _)))
      calc _ ≤ c₂ * (1 / c₂) := mul_le_mul_of_nonneg_left h2 hc₂0.le
        _ = 1 := by field_simp
    have h2 : (13 ^ dm E + 1) * cs E * (κ₀ * Bt E κ₀ G * ε) ≤ 1 := by
      have h3 : e₁ ≤ 1 / (c₁ + 1) := (le_add_of_nonneg_right htail0).trans (herr'.trans (min_le_left _ _))
      have h4 : (13 : ℝ) ^ dm E ≤ 17 ^ dm E := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc _ ≤ ((17 ^ dm E + 1) * cs E) * e₁ := by gcongr
        _ ≤ c₁ * (1 / (c₁ + 1)) := mul_le_mul_of_nonneg_left h3 hc₁0
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    rw [rate]
    calc _ = A * κ₀ * vb E + A * ((13 ^ dm E + 1) * cs E * (κ₀ * Bt E κ₀ G * ε)) + Tail M ν κ₀ (t / ρ) a := by
          rw [hA]; ring
      _ ≤ A * κ₀ * vb E + A * 1 + 1 := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hA0.le))
          (hTail.trans h1)
      _ ≤ A * κ₀ * vb E + A * κ₀ + 1 := by have := mul_le_mul_of_nonneg_left hκ hA0.le; linarith
      _ = a := by rw [ha]; ring
  have hηgap : ηB M ν ρ κ₀ ε G t a ≤ gap := by
    refine hη.trans ?_
    calc _ ≤ c₃ * (gap / c₃) := mul_le_mul_of_nonneg_left
          (herr'.trans ((min_le_right _ _).trans (min_le_right _ _))) hc₃0.le
      _ = gap := by field_simp
  refine ⟨fun {Λ} hΛ hΛb {z} hz => ⟨⟨hM, hb, hρ, hρt, ha0.le, hΛ, hΛb, act_act₀ hM hΛ hΛb z⟩, hz, hTi, hrate, hηgap⟩, ?_⟩
  have hηn : 0 ≤ ηB M ν ρ κ₀ ε G t a := by
    have hT0 := Tail_nonneg (a := a) hq hM
    have hcs' := mul_nonneg hcs hε
    rw [ηB]; positivity
  rw [errA, err, ← he₁]
  calc _ ≤ t * refC E t * (2 * (c₃ * (e₁ + tail M ν κ₀ C₂)) * refC E t / (1 - ρ / t)) +
        c₂ * (e₁ + tail M ν κ₀ C₂) / vb E := by
        have h1 : Tail M ν κ₀ (t / ρ) a ≤ c₂ * (e₁ + tail M ν κ₀ C₂) :=
          hTail.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he₁0) hc₂0.le)
        gcongr
    _ = _ := by rw [hC]; ring

/-- **The gas law up to the branch of the logarithm.** Let the total activity of the nearly equal bodies
be at most `ρ` in modulus, where `ρ` lies below the critical activity of the bodies of unit diameter. If
the error `err` is small, then the partition function has no zeros, and its logarithm differs from the one
of the bodies of unit diameter at the activity `z Y` by at most `C |Λ| err`, in every bounded region and
for all complex `z` with `|z| ≤ 1`. -/
theorem fluctuating_gas_law {ρ t : ℝ} (hρ : 0 < ρ) (hρt : ρ < t) (hb : Below E t) :
    ∃ C₂ C δ : ℝ, 0 < C₂ ∧ 0 < C ∧ 0 < δ ∧ ∀ {P : Type} [MeasurableSpace P] (M : Model E P) (ν : Measure P)
      [SigmaFinite ν] {κ₀ ε G : ℝ}, M.Hyp ν ρ κ₀ ε G → 1 ≤ G →
        Integrable (fun p => ‖M.f₂ p‖ * Real.exp (C₂ * κ₀ * gr M p)) ν → err M ν κ₀ ε G C₂ ≤ δ →
          ∀ {Λ : Set E}, MeasurableSet Λ → Bornology.IsBounded Λ → ∀ {z : ℂ}, ‖z‖ ≤ 1 →
            HardSpheres.Xi 1 Λ (z * ∫ p, M.f₁ p ∂ν) ≠ 0 ∧
              ∃ L : ℂ, ‖L‖ ≤ C * volume.real Λ * err M ν κ₀ ε G C₂ ∧
                ZZ M ν Λ z = HardSpheres.Xi 1 Λ (z * ∫ p, M.f₁ p ∂ν) * Complex.exp L := by
  obtain ⟨C₂, C, δ, a, h1, h2, h3, h4⟩ := exists_small (E := E) hρ hρt hb
  refine ⟨C₂, C, δ, h1, h2, h3, fun {P} _ M ν _ {κ₀ ε G} hM hG hT herr {Λ} hΛ hΛb {z} hz => ?_⟩
  obtain ⟨h5, h6⟩ := h4 M ν hM hG hT herr
  obtain ⟨h7, L, h8, h9⟩ := gas_law (h5 hΛ hΛb hz) hG
  refine ⟨h7, L, h8.trans ?_, h9⟩
  calc _ ≤ volume.real Λ * (C * err M ν κ₀ ε G C₂) := mul_le_mul_of_nonneg_left h6 measureReal_nonneg
    _ = _ := by ring

end Uniform

/-! ## 20. A step function as a sum of plane waves -/

section Step

/-- The Fourier series of the second Bernoulli polynomial. -/
lemma hasSum_cos_sq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * x)) (Real.pi ^ 2 * (x ^ 2 - x + 6⁻¹)) := by
  have h1 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have h2 : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x = x ^ 2 - x + 6⁻¹ :=
    bernoulliFun_two x
  rw [h2] at h1
  have h3 : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ) = Real.pi ^ 2 := by
    have h4 : ((2 * 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [h4]; ring
  rw [h3] at h1
  simpa using h1

/-- The Fourier coefficients of a step of width `2 η`. -/
noncomputable def aS (η : ℝ) (n : ℕ) : ℝ :=
  (1 - (-1) ^ n) * Real.sin (2 * Real.pi * n * η) / (2 * η * Real.pi ^ 2 * n ^ 2)

lemma hasSum_step {η x : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 4) (h2 : η ≤ x) (h3 : x ≤ 1 / 4) :
    HasSum (fun n : ℕ => aS η n * Real.sin (2 * Real.pi * n * x)) (1 / 2) := by
  have s1 := hasSum_cos_sq (x := x + 1 / 2 + η) ⟨by linarith, by linarith⟩
  have s2 := hasSum_cos_sq (x := x + 1 / 2 - η) ⟨by linarith, by linarith⟩
  have s3 := hasSum_cos_sq (x := x + η) ⟨by linarith, by linarith⟩
  have s4 := hasSum_cos_sq (x := x - η) ⟨by linarith, by linarith⟩
  have s5 := (((s1.sub s2).sub s3).add s4).mul_left (1 / (4 * η * Real.pi ^ 2))
  have hπ := Real.pi_pos
  have h4 : 1 / (4 * η * Real.pi ^ 2) * (Real.pi ^ 2 * ((x + 1 / 2 + η) ^ 2 - (x + 1 / 2 + η) + 6⁻¹) -
      Real.pi ^ 2 * ((x + 1 / 2 - η) ^ 2 - (x + 1 / 2 - η) + 6⁻¹) -
      Real.pi ^ 2 * ((x + η) ^ 2 - (x + η) + 6⁻¹) + Real.pi ^ 2 * ((x - η) ^ 2 - (x - η) + 6⁻¹)) = 1 / 2 := by
    field_simp; ring
  rw [h4] at s5
  refine s5.congr_fun fun n => ?_
  have e1 : Real.cos (2 * Real.pi * n * (x + 1 / 2 + η)) =
      (-1) ^ n * Real.cos (2 * Real.pi * n * (x + η)) := by
    rw [← Real.cos_add_nat_mul_pi]; congr 1; ring
  have e2 : Real.cos (2 * Real.pi * n * (x + 1 / 2 - η)) =
      (-1) ^ n * Real.cos (2 * Real.pi * n * (x - η)) := by
    rw [← Real.cos_add_nat_mul_pi]; congr 1; ring
  have e3 : Real.cos (2 * Real.pi * n * (x + η)) = Real.cos (2 * Real.pi * n * x) * Real.cos (2 * Real.pi * n * η) -
      Real.sin (2 * Real.pi * n * x) * Real.sin (2 * Real.pi * n * η) := by
    rw [← Real.cos_add]; congr 1; ring
  have e4 : Real.cos (2 * Real.pi * n * (x - η)) = Real.cos (2 * Real.pi * n * x) * Real.cos (2 * Real.pi * n * η) +
      Real.sin (2 * Real.pi * n * x) * Real.sin (2 * Real.pi * n * η) := by
    rw [← Real.cos_sub]; congr 1; ring
  rw [e1, e2, e3, e4, aS]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have h5 : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp
    ring

lemma abs_aS_le {η : ℝ} (h0 : 0 < η) (n : ℕ) : |aS η n| ≤ 1 / (η * Real.pi ^ 2) * ((n : ℝ) ^ 2)⁻¹ ∧
    |aS η n| ≤ (n : ℝ)⁻¹ := by
  have hπ := Real.pi_pos
  have h1 : |(1 - (-1 : ℝ) ^ n)| ≤ 2 := by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num
  have h2 : |Real.sin (2 * Real.pi * n * η)| ≤ 1 := Real.abs_sin_le_one _
  have h3 : |Real.sin (2 * Real.pi * n * η)| ≤ 2 * Real.pi * n * η := by
    refine (Real.abs_sin_le_abs).trans (le_of_eq (abs_of_nonneg (by positivity)))
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [aS]
  · have h5 : 0 < (n : ℝ) := by exact_mod_cast h
    have h6 : |aS η n| = |(1 - (-1 : ℝ) ^ n)| * |Real.sin (2 * Real.pi * n * η)| /
        (2 * η * Real.pi ^ 2 * n ^ 2) := by
      rw [aS, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * η * Real.pi ^ 2 * (n : ℝ) ^ 2)]
    rw [h6]
    constructor
    · calc _ ≤ 2 * 1 / (2 * η * Real.pi ^ 2 * n ^ 2) := by gcongr
        _ = _ := by field_simp
    · calc _ ≤ 2 * (2 * Real.pi * n * η) / (2 * η * Real.pi ^ 2 * n ^ 2) := by gcongr
        _ = 2 / Real.pi * (n : ℝ)⁻¹ := by field_simp
        _ ≤ 1 * (n : ℝ)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one hπ]; exact Real.two_le_pi
        _ = _ := one_mul _

/-- The truncated series. -/
lemma step_trunc {η x : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 4) (h2 : η ≤ x) (h3 : x ≤ 1 / 4) {N : ℕ} (hN : 1 ≤ N)
    (hN' : 1 / η ^ 2 ≤ N) :
    |1 / 2 - ∑ n ∈ Finset.range N, aS η n * Real.sin (2 * Real.pi * n * x)| ≤ η := by
  have hs := (hasSum_step h0 h1 h2 h3).tendsto_sum_nat
  have hπ := Real.pi_gt_three
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h4 : Tendsto (fun m => |∑ n ∈ Finset.range m, aS η n * Real.sin (2 * Real.pi * n * x) -
      ∑ n ∈ Finset.range N, aS η n * Real.sin (2 * Real.pi * n * x)|) atTop
      (𝓝 |1 / 2 - ∑ n ∈ Finset.range N, aS η n * Real.sin (2 * Real.pi * n * x)|) :=
    (hs.sub_const _).abs
  refine le_of_tendsto h4 ((eventually_ge_atTop N).mono fun m hm => ?_)
  rw [← Finset.sum_Ico_eq_sub _ hm]
  have h5 : ∑ i ∈ Finset.Ico N m, ((i : ℝ) ^ 2)⁻¹ ≤ 2 / N := by
    have h6 := sum_Ioo_inv_sq_le (α := ℝ) (N - 1) m
    have h7 : Finset.Ico N m = Finset.Ioo (N - 1) m := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega
    have h8 : (((N - 1 : ℕ) : ℝ) + 1) = N := by
      rw [Nat.cast_sub hN]; push_cast; ring
    rw [h7]; rwa [h8] at h6
  calc _ ≤ ∑ i ∈ Finset.Ico N m, 1 / (η * Real.pi ^ 2) * ((i : ℝ) ^ 2)⁻¹ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (abs_aS_le h0 i).1
    _ ≤ 1 / (η * Real.pi ^ 2) * (2 / N) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h5 (by positivity)
    _ ≤ 1 / (η * Real.pi ^ 2) * (2 * η ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ hN0]
        rw [div_le_iff₀ (by positivity)] at hN'
        linarith
    _ = 2 / Real.pi ^ 2 * η := by field_simp
    _ ≤ 1 * η := by
        refine mul_le_mul_of_nonneg_right ?_ h0.le
        rw [div_le_one (by positivity)]; nlinarith
    _ = η := one_mul η

lemma sum_aS_le {η : ℝ} (h0 : 0 < η) (N : ℕ) : ∑ n ∈ Finset.range N, |aS η n| ≤ 1 + Real.log N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have h1 : ∑ n ∈ Finset.range N, |aS η n| ≤ ∑ n ∈ Finset.range N, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum fun n _ => (abs_aS_le h0 n).2
    refine h1.trans ?_
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, inv_zero, add_zero]
    have h2 : (∑ i ∈ Finset.range m, (((i + 1 : ℕ)) : ℝ)⁻¹) = (harmonic m : ℝ) := by
      rw [harmonic]; push_cast; rfl
    rw [h2]
    refine (harmonic_le_one_add_log m).trans (add_le_add le_rfl ?_)
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · exact Real.log_le_log (by exact_mod_cast h) (by push_cast; linarith)

/-- The weights of the plane waves. -/
noncomputable def wc (η : ℝ) (N : ℕ) : Option (Fin N × Bool) → ℂ
  | none => 1 / 2
  | some (j, true) => ((aS η j : ℝ) : ℂ) / (2 * Complex.I)
  | some (j, false) => -(((aS η j : ℝ) : ℂ) / (2 * Complex.I))

/-- The wave numbers. -/
noncomputable def wk (N : ℕ) : Option (Fin N × Bool) → ℝ
  | none => 0
  | some (j, true) => 2 * Real.pi * (j : ℕ) / 8
  | some (j, false) => -(2 * Real.pi * (j : ℕ) / 8)

lemma sum_wc (η : ℝ) (N : ℕ) : ∑ i, ‖wc η N i‖ = 1 / 2 + ∑ n ∈ Finset.range N, |aS η n| := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun n => |aS η n|)]
  congr 1
  · simp [wc]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    simp only [wc, norm_neg]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    simp

lemma sum_wave (η : ℝ) (N : ℕ) (y : ℝ) : ∑ i, wc η N i * Complex.exp (Complex.I * (wk N i * y)) =
    ((1 / 2 + ∑ n ∈ Finset.range N, aS η n * Real.sin (2 * Real.pi * n * (y / 8)) : ℝ) : ℂ) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun n => aS η n * Real.sin (2 * Real.pi * n * (y / 8)))]
  rw [Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · simp [wc, wk]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    simp only [wc, wk]
    have h1 : Complex.I * (((2 * Real.pi * (j : ℕ) / 8 : ℝ) : ℂ) * y) =
        ((2 * Real.pi * (j : ℕ) * (y / 8) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : Complex.I * (((-(2 * Real.pi * (j : ℕ) / 8) : ℝ) : ℂ) * y) =
        -((2 * Real.pi * (j : ℕ) * (y / 8) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2]
    generalize 2 * Real.pi * (j : ℕ) * (y / 8) = θ
    rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]
    generalize Complex.exp ((θ : ℂ) * Complex.I) = u
    generalize Complex.exp (-(θ : ℂ) * Complex.I) = v
    have h3 : (2 * Complex.I)⁻¹ = -Complex.I / 2 := by
      rw [mul_inv, Complex.inv_I]; ring
    rw [div_eq_mul_inv, h3]; ring

/-- **A step function is a finite sum of plane waves** of logarithmic total weight, up to an error `η`, outside
an interval of the width `16 η`. -/
theorem step_waves {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 4) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (k : ι → ℝ), ∑ i, ‖c i‖ ≤ 3 + 2 * Real.log (1 / η) ∧
      ∀ y : ℝ, |y| ≤ 2 → 8 * η ≤ |y| →
        ‖(((if 0 ≤ y then 1 else 0 : ℝ)) : ℂ) - ∑ i, c i * Complex.exp (Complex.I * (k i * y))‖ ≤ η := by
  set N := ⌈1 / η ^ 2⌉₊ with hN
  have hη2 : 1 ≤ 1 / η ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hN' : 1 / η ^ 2 ≤ N := Nat.le_ceil _
  have hN1 : 1 ≤ N := by exact_mod_cast hη2.trans hN'
  refine ⟨Option (Fin N × Bool), inferInstance, wc η N, wk N, ?_, fun y hy hy' => ?_⟩
  · rw [sum_wc]
    have h3 := sum_aS_le h0 N
    have h4 : Real.log N ≤ 1 + 2 * Real.log (1 / η) := by
      have h5 : (N : ℝ) ≤ 2 * (1 / η) ^ 2 := by
        have h6 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / η ^ 2)).le
        calc (N : ℝ) ≤ 1 / η ^ 2 + 1 := h6
          _ ≤ 1 / η ^ 2 + 1 / η ^ 2 := by linarith
          _ = _ := by rw [div_pow, one_pow]; ring
      have h7 : (0 : ℝ) < N := by exact_mod_cast hN1
      calc Real.log N ≤ Real.log (2 * (1 / η) ^ 2) := Real.log_le_log h7 h5
        _ = Real.log 2 + 2 * Real.log (1 / η) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [sum_wave, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h] at hy hy'
      have h2 := step_trunc h0 h1 (x := y / 8) (by linarith) (by linarith) hN1 hN'
      rw [ite_eq_left h]
      convert h2 using 2
      ring
    · rw [abs_of_neg h] at hy hy'
      have h2 := step_trunc h0 h1 (x := -y / 8) (by linarith) (by linarith) hN1 hN'
      rw [ite_eq_right (not_le.2 h)]
      have h3 : ∑ n ∈ Finset.range N, aS η n * Real.sin (2 * Real.pi * n * (-y / 8)) =
          -∑ n ∈ Finset.range N, aS η n * Real.sin (2 * Real.pi * n * (y / 8)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        have : 2 * Real.pi * n * (-y / 8) = -(2 * Real.pi * n * (y / 8)) := by ring
        rw [this, Real.sin_neg]; ring
      rw [h3] at h2
      rw [abs_le] at h2 ⊢
      constructor <;> linarith [h2.1, h2.2]

end Step

section Ramp

lemma norm_osc (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The step function. -/
noncomputable def stp (y : ℝ) : ℝ := if 0 ≤ y then 1 else 0

lemma stp_mem (y : ℝ) : 0 ≤ stp y ∧ stp y ≤ 1 := by rw [stp]; split_ifs <;> norm_num

lemma measurable_stp : Measurable stp := Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- The ramp: the mean of the step function over an interval of the length `2 η`. -/
noncomputable def ramp (η y : ℝ) : ℝ := (2 * η)⁻¹ * ∫ s in Ioc (-η) η, stp (y - s)

lemma integrableOn_stp (η y : ℝ) : IntegrableOn (fun s => stp (y - s)) (Ioc (-η) η) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ (Eventually.of_forall fun s => ?_)
  · exact (measurable_stp.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (stp_mem _).1]; exact (stp_mem _).2

lemma volume_window {η : ℝ} (h0 : 0 < η) : volume.real (Ioc (-η) η) = 2 * η := by
  have h1 : -η ≤ η := by linarith
  rw [Real.volume_real_Ioc_of_le h1]; ring

lemma ramp_mem {η : ℝ} (h0 : 0 < η) (y : ℝ) : 0 ≤ ramp η y ∧ ramp η y ≤ 1 := by
  have h1 : 0 ≤ ∫ s in Ioc (-η) η, stp (y - s) := integral_nonneg fun s => (stp_mem _).1
  have h2 : ∫ s in Ioc (-η) η, stp (y - s) ≤ 2 * η := by
    calc ∫ s in Ioc (-η) η, stp (y - s) ≤ ∫ _s in Ioc (-η) η, (1 : ℝ) :=
          integral_mono (integrableOn_stp η y) (integrable_const _) fun s => (stp_mem _).2
      _ = 2 * η := by rw [setIntegral_const, volume_window h0, smul_eq_mul, mul_one]
  constructor
  · exact mul_nonneg (by positivity) h1
  · rw [ramp, inv_mul_le_iff₀ (by positivity), mul_one]; exact h2

lemma ramp_one {η : ℝ} (h0 : 0 < η) {y : ℝ} (hy : η < y) : ramp η y = 1 := by
  have h1 : ∫ s in Ioc (-η) η, stp (y - s) = 2 * η := by
    calc ∫ s in Ioc (-η) η, stp (y - s) = ∫ _s in Ioc (-η) η, (1 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs => by
            show stp (y - s) = 1
            rw [stp, ite_eq_left]; linarith [hs.2]
      _ = 2 * η := by rw [setIntegral_const, volume_window h0, smul_eq_mul, mul_one]
  rw [ramp, h1]; field_simp

lemma ramp_zero {η : ℝ} {y : ℝ} (hy : y < -η) : ramp η y = 0 := by
  have h1 : ∫ s in Ioc (-η) η, stp (y - s) = 0 := by
    refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioc fun s hs => ?_).trans (by simp)
    show stp (y - s) = 0
    rw [stp, ite_eq_right]; linarith [hs.1]
  rw [ramp, h1, mul_zero]

/-- **A ramp is a finite sum of plane waves** of logarithmic total weight, up to a uniform error. The number `N ≥ 1`
sets the error `η / (4 N)`. -/
theorem ramp_waves {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 4) {N : ℝ} (hN : 1 ≤ N) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (k : ι → ℝ), ∑ i, ‖c i‖ ≤ (11 + 4 * Real.log (260 * N)) * Real.log (1 / η) ∧
      ∀ y : ℝ, |y| ≤ 1 → ‖((ramp η y : ℝ) : ℂ) - ∑ i, c i * Complex.exp (Complex.I * (k i * y))‖ ≤ η / (4 * N) := by
  -- the scale of the step function
  set s₀ : ℝ := η ^ 2 / (260 * N) with hs₀
  have hs0 : 0 < s₀ := by positivity
  have hs1 : s₀ ≤ 1 / 260 := by
    rw [hs₀, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set θ : ℝ := s₀ ^ 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 4 := by rw [hθ]; nlinarith
  obtain ⟨ι, hι, c, k, hc, hst⟩ := step_waves hθ0 hθ1
  set G : ℝ := 3 + 2 * Real.log (1 / θ) with hG
  have hG0 : 0 ≤ G := (Finset.sum_nonneg fun i _ => norm_nonneg _).trans hc
  -- the logarithms
  have hlog4 : 1 ≤ Real.log (1 / η) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h2 : (4 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ h0]; linarith
    linarith [Real.exp_one_lt_d9]
  have hlogN : 0 ≤ Real.log (260 * N) := Real.log_nonneg (by linarith)
  have hlogθ : Real.log (1 / θ) = 4 * Real.log (1 / η) + 2 * Real.log (260 * N) := by
    have e1 : 1 / θ = ((1 / η) ^ 2 * (260 * N)) ^ 2 := by rw [hθ, hs₀]; field_simp
    rw [e1, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hG1 : G ≤ (11 + 4 * Real.log (260 * N)) * Real.log (1 / η) := by
    rw [hG, hlogθ]; nlinarith
  -- the logarithm against the square root
  have hroot : θ * G ≤ 7 * s₀ := by
    have h2 : Real.log (1 / θ) = 2 * Real.log (1 / s₀) := by
      rw [hθ, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
    have h3 : Real.log (1 / s₀) ≤ 1 / s₀ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h4 : s₀ * Real.log (1 / s₀) ≤ 1 := by
      calc s₀ * Real.log (1 / s₀) ≤ s₀ * (1 / s₀ - 1) := mul_le_mul_of_nonneg_left h3 hs0.le
        _ = 1 - s₀ := by field_simp
        _ ≤ 1 := by linarith
    rw [hG, h2, hθ]
    calc s₀ ^ 2 * (3 + 2 * (2 * Real.log (1 / s₀))) = s₀ * (3 * s₀ + 4 * (s₀ * Real.log (1 / s₀))) := by ring
      _ ≤ s₀ * 7 := mul_le_mul_of_nonneg_left (by linarith) hs0.le
      _ = 7 * s₀ := by ring
  -- the averages of the plane waves
  have havg : ∀ i, ‖(((2 * η)⁻¹ : ℝ) : ℂ) * ∫ s in Ioc (-η) η, Complex.exp (Complex.I * (k i * ((-s : ℝ) : ℂ)))‖ ≤ 1 := fun i => by
    have h2 : ‖∫ s in Ioc (-η) η, Complex.exp (Complex.I * (k i * ((-s : ℝ) : ℂ)))‖ ≤ 1 * volume.real (Ioc (-η) η) := by
      refine norm_setIntegral_le_of_norm_le_const (by simp) fun s _ => ?_
      rw [show Complex.I * (k i * ((-s : ℝ) : ℂ)) = Complex.I * ((k i * (-s) : ℝ) : ℂ) by push_cast; ring, norm_osc]
    rw [volume_window h0, one_mul] at h2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    exact h2
  refine ⟨ι, hι, fun i => c i * ((((2 * η)⁻¹ : ℝ) : ℂ) * ∫ s in Ioc (-η) η, Complex.exp (Complex.I * (k i * ((-s : ℝ) : ℂ)))), k,
    ?_, fun y hy => ?_⟩
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hc.trans hG1)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (havg i)
  -- the difference is an average
  have hcont : ∀ i, Continuous fun s : ℝ => Complex.exp (Complex.I * (k i * ((y - s : ℝ) : ℂ))) := fun i => by fun_prop
  have hint1 : IntegrableOn (fun s => ((stp (y - s) : ℝ) : ℂ)) (Ioc (-η) η) := (integrableOn_stp η y).ofReal
  have hint2 : IntegrableOn (fun s : ℝ => ∑ i, c i * Complex.exp (Complex.I * (k i * ((y - s : ℝ) : ℂ)))) (Ioc (-η) η) := by
    have : Continuous fun s : ℝ => ∑ i, c i * Complex.exp (Complex.I * (k i * ((y - s : ℝ) : ℂ))) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (hcont i)
    exact (this.integrableOn_Icc (a := -η) (b := η)).mono_set Ioc_subset_Icc_self
  have e1 : ((ramp η y : ℝ) : ℂ) - ∑ i, c i * ((((2 * η)⁻¹ : ℝ) : ℂ) *
      ∫ s in Ioc (-η) η, Complex.exp (Complex.I * (k i * ((-s : ℝ) : ℂ)))) * Complex.exp (Complex.I * (k i * y)) =
        (((2 * η)⁻¹ : ℝ) : ℂ) * ∫ s in Ioc (-η) η, (((stp (y - s) : ℝ) : ℂ) -
          ∑ i, c i * Complex.exp (Complex.I * (k i * ((y - s : ℝ) : ℂ)))) := by
    rw [integral_sub hint1 hint2, mul_sub]
    congr 1
    · rw [ramp, Complex.ofReal_mul, ← integral_complex_ofReal]
    · have hi : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun s : ℝ => c i * Complex.exp (Complex.I *
          (k i * ((y - s : ℝ) : ℂ)))) (volume.restrict (Ioc (-η) η)) := fun i _ =>
        ((continuous_const.mul (hcont i)).integrableOn_Icc (a := -η) (b := η)).mono_set Ioc_subset_Icc_self
      rw [integral_finsetSum _ hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      have e2 : ∀ s : ℝ, Complex.exp (Complex.I * (k i * ((y - s : ℝ) : ℂ))) =
          Complex.exp (Complex.I * (k i * ((-s : ℝ) : ℂ))) * Complex.exp (Complex.I * (k i * y)) := fun s => by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [e2]
      rw [integral_mul_const]; ring
  rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  -- the exceptional set of `s`
  set S : Set ℝ := Ioo (y - 8 * θ) (y + 8 * θ) with hS
  have hSv : volume.real S = 16 * θ := by rw [hS, Real.volume_real_Ioo_of_le (by linarith)]; ring
  have hle : ∀ s ∈ Ioc (-η) η, ‖((stp (y - s) : ℝ) : ℂ) - ∑ i, c i * Complex.exp (Complex.I * (k i * ((y - s : ℝ) : ℂ)))‖ ≤
      θ + S.indicator (fun _ => 1 + G) s := fun s hs => by
    by_cases hsS : s ∈ S
    · rw [indicator_of_mem hsS]
      have h2 : ‖((stp (y - s) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (stp_mem _).1]; exact (stp_mem _).2
      have h3 : ‖∑ i, c i * Complex.exp (Complex.I * (k i * ((y - s : ℝ) : ℂ)))‖ ≤ G := by
        refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) hc)
        rw [norm_mul, show Complex.I * (k i * ((y - s : ℝ) : ℂ)) = Complex.I * ((k i * (y - s) : ℝ) : ℂ) by push_cast; ring,
          norm_osc, mul_one]
      linarith [norm_sub_le (((stp (y - s) : ℝ) : ℂ)) (∑ i, c i * Complex.exp (Complex.I * (k i * ((y - s : ℝ) : ℂ))))]
    · rw [indicator_of_notMem hsS, add_zero]
      have h2 : |y - s| ≤ 2 := by
        rw [abs_le] at hy ⊢
        constructor <;> linarith [hs.1, hs.2, hy.1, hy.2]
      refine hst (y - s) h2 ?_
      rw [hS, mem_Ioo, not_and_or, not_lt, not_lt] at hsS
      rcases hsS with h3 | h3
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
  have hind : IntegrableOn (S.indicator fun _ => 1 + G) (Ioc (-η) η) :=
    (integrable_const (1 + G)).indicator measurableSet_Ioo
  calc ‖∫ s in Ioc (-η) η, (((stp (y - s) : ℝ) : ℂ) - ∑ i, c i * Complex.exp (Complex.I * (k i * ((y - s : ℝ) : ℂ))))‖
      ≤ ∫ s in Ioc (-η) η, (θ + S.indicator (fun _ => 1 + G) s) := by
        refine norm_integral_le_of_norm_le ((integrable_const _).add hind) ?_
        exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hle)
    _ = θ * (2 * η) + ∫ s in Ioc (-η) η, S.indicator (fun _ => 1 + G) s := by
        rw [integral_add (integrable_const _) hind, setIntegral_const, volume_window h0, smul_eq_mul, mul_comm]
    _ ≤ θ * (2 * η) + 16 * θ * (1 + G) := by
        refine add_le_add le_rfl ?_
        rw [setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        rw [← hSv]
        exact measureReal_mono inter_subset_right (by rw [hS]; simp)
    _ ≤ 2 * η * (η / (4 * N)) := by
        have h2 : θ ≤ s₀ := by rw [hθ]; nlinarith
        have h3 : θ * (2 * η) ≤ s₀ := by nlinarith
        have h4 : 16 * θ * (1 + G) ≤ 128 * s₀ := by nlinarith
        have h5 : 2 * η * (η / (4 * N)) = 130 * s₀ := by rw [hs₀]; field_simp; norm_num
        rw [h5]; linarith

end Ramp

/-! ## 21. Overlap that is given by linear inequalities for the labels -/

section Linear

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type} [Fintype ι]

/-! ### Coordinates, slabs and balls -/

/-- The vector with given coordinates. -/
noncomputable def crd (b : OrthonormalBasis ι ℝ V) (v : ι → ℝ) : V := b.repr.symm (WithLp.toLp 2 v)

lemma crd_preserving (b : OrthonormalBasis ι ℝ V) : MeasurePreserving (crd b) volume volume :=
  b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp ι)

lemma crd_embedding (b : OrthonormalBasis ι ℝ V) : MeasurableEmbedding (crd b) :=
  b.repr.symm.toHomeomorph.measurableEmbedding.comp (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding

lemma continuous_crd (b : OrthonormalBasis ι ℝ V) : Continuous (crd b) :=
  b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 _)

lemma inner_crd (b : OrthonormalBasis ι ℝ V) (v : ι → ℝ) (j : ι) : ⟪b j, crd b v⟫_ℝ = v j := by
  rw [← b.repr_apply_apply, crd, b.repr.apply_symm_apply]

lemma exists_basis_with {N : V} (hN : ‖N‖ = 1) : ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) (j₀ : Fin (Module.finrank ℝ V)),
    b j₀ = N := by
  have hN0 : N ≠ 0 := fun h => by rw [h, norm_zero] at hN; exact zero_ne_one hN
  have hpos : 0 < Module.finrank ℝ V := Module.finrank_pos_iff_exists_ne_zero.2 ⟨N, hN0⟩
  set j₀ : Fin (Module.finrank ℝ V) := ⟨0, hpos⟩ with hj₀
  have horth : Orthonormal ℝ (({j₀} : Set (Fin (Module.finrank ℝ V))).domRestrict fun _ => N) :=
    ⟨fun i => hN, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, j₀, hb j₀ rfl⟩

lemma abs_inner_basis_le {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ V) (v : V) (j : κ) : |⟪b j, v⟫_ℝ| ≤ ‖v‖ := by
  have := abs_real_inner_le_norm (b j) v
  rwa [b.norm_eq_one, one_mul] at this

/-- **A slab in a ball** has at most the volume width times the area of a section. -/
lemma volume_slab_ball {N : V} (hN : ‖N‖ = 1) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (c : ℝ) :
    volume.real {γ : V | ‖γ‖ ≤ ε ∧ |⟪N, γ⟫_ℝ - c| < δ} ≤ 2 * δ * (2 * ε) ^ (Module.finrank ℝ V - 1) := by
  obtain ⟨b, j₀, hb⟩ := exists_basis_with hN
  set S := {γ : V | ‖γ‖ ≤ ε ∧ |⟪N, γ⟫_ℝ - c| < δ} with hS
  set s : Fin (Module.finrank ℝ V) → Set ℝ := fun j => if j = j₀ then ball c δ else Icc (-ε) ε with hs
  have h1 : volume S = volume (crd b ⁻¹' S) := ((crd_preserving b).measure_preimage_emb (crd_embedding b) S).symm
  have h2 : crd b ⁻¹' S ⊆ Set.univ.pi s := by
    intro v hv j _
    obtain ⟨hv1, hv2⟩ := hv
    simp only [hs]
    split_ifs with hj
    · rw [mem_ball, Real.dist_eq, hj, ← inner_crd b v j₀, hb]; exact hv2
    · rw [← inner_crd b v j]; exact abs_le.1 ((abs_inner_basis_le b _ j).trans hv1)
  have h3 : volume (Set.univ.pi s) = ENNReal.ofReal (2 * δ * (2 * ε) ^ (Module.finrank ℝ V - 1)) := by
    rw [volume_pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have e1 : volume (s j₀) = ENNReal.ofReal (2 * δ) := by simp only [hs, ite_true]; exact Real.volume_ball c δ
    have e2 : ∏ j ∈ Finset.univ.erase j₀, volume (s j) = ENNReal.ofReal ((2 * ε) ^ (Module.finrank ℝ V - 1)) := by
      have e3 : ∏ j ∈ Finset.univ.erase j₀, volume (s j) = ∏ _j ∈ Finset.univ.erase j₀, ENNReal.ofReal (2 * ε) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp only [hs]
        rw [ite_eq_right (Finset.ne_of_mem_erase hj), Real.volume_Icc]; congr 1; ring
      rw [e3, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow (by positivity)]
    rw [e1, e2, ← ENNReal.ofReal_mul (by positivity)]
  rw [measureReal_def, h1]
  refine (ENNReal.toReal_mono (by rw [h3]; exact ENNReal.ofReal_ne_top) (measure_mono h2)).trans ?_
  rw [h3, ENNReal.toReal_ofReal (by positivity)]

/-- The volume of a ball. -/
lemma volume_ball_le {ε : ℝ} (hε : 0 ≤ ε) : volume.real (closedBall (0 : V) ε) ≤ (2 * ε) ^ Module.finrank ℝ V := by
  set b := stdOrthonormalBasis ℝ V with hb
  have h1 : volume (closedBall (0 : V) ε) = volume (crd b ⁻¹' closedBall (0 : V) ε) :=
    ((crd_preserving b).measure_preimage_emb (crd_embedding b) _).symm
  have h2 : crd b ⁻¹' closedBall (0 : V) ε ⊆ Set.univ.pi fun _ => Icc (-ε) ε := by
    intro v hv j _
    rw [← inner_crd b v j]
    exact abs_le.1 ((abs_inner_basis_le b _ j).trans (mem_closedBall_zero_iff.1 hv))
  have h3 : volume (Set.univ.pi fun _ : Fin (Module.finrank ℝ V) => Icc (-ε) ε) = ENNReal.ofReal ((2 * ε) ^ Module.finrank ℝ V) := by
    rw [volume_pi_pi]
    simp only [Real.volume_Icc]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by linarith)]
    congr 2; ring
  rw [measureReal_def, h1]
  refine (ENNReal.toReal_mono (by rw [h3]; exact ENNReal.ofReal_ne_top) (measure_mono h2)).trans ?_
  rw [h3, ENNReal.toReal_ofReal (by positivity)]

/-- The slab `|ξ·γ + b| ≤ η` in a ball with any centre. -/
lemma volume_slab_le {ξ : V} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hξ : δ₀ ≤ ‖ξ‖) (γ₀ : V) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) (b : ℝ) :
    volume.real (closedBall γ₀ ε ∩ {γ | |⟪ξ, γ⟫_ℝ + b| ≤ η}) ≤ 4 * η / δ₀ * (2 * ε) ^ (Module.finrank ℝ V - 1) := by
  have hξ0 : 0 < ‖ξ‖ := hδ₀.trans_le hξ
  have hN : ‖(‖ξ‖⁻¹ • ξ)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξ0.ne']
  set c := -(‖ξ‖⁻¹ * (⟪ξ, γ₀⟫_ℝ + b)) with hc
  have h1 := volume_slab_ball hN hε (show 0 ≤ 2 * (η / δ₀) by positivity) c
  have h2 : closedBall γ₀ ε ∩ {γ | |⟪ξ, γ⟫_ℝ + b| ≤ η} ⊆
      (fun γ => γ + -γ₀) ⁻¹' {γ : V | ‖γ‖ ≤ ε ∧ |⟪‖ξ‖⁻¹ • ξ, γ⟫_ℝ - c| < 2 * (η / δ₀)} := by
    rintro γ ⟨h3, h4⟩
    refine ⟨by show ‖γ + -γ₀‖ ≤ ε; rw [← sub_eq_add_neg]; exact mem_closedBall_iff_norm.1 h3, ?_⟩
    beta_reduce
    have h5 : ⟪‖ξ‖⁻¹ • ξ, γ + -γ₀⟫_ℝ - c = ‖ξ‖⁻¹ * (⟪ξ, γ⟫_ℝ + b) := by
      rw [hc, real_inner_smul_left, inner_add_right, inner_neg_right]; ring
    rw [h5, abs_mul, abs_of_pos (inv_pos.2 hξ0)]
    calc ‖ξ‖⁻¹ * |⟪ξ, γ⟫_ℝ + b| ≤ δ₀⁻¹ * η := mul_le_mul (inv_anti₀ hδ₀ hξ) h4 (abs_nonneg _) (by positivity)
      _ = η / δ₀ := by rw [mul_comm, div_eq_mul_inv]
      _ < 2 * (η / δ₀) := by have : 0 < η / δ₀ := by positivity
                             linarith
  have h3 : volume {γ : V | ‖γ‖ ≤ ε ∧ |⟪‖ξ‖⁻¹ • ξ, γ⟫_ℝ - c| < 2 * (η / δ₀)} ≠ ∞ :=
    measure_ne_top_of_subset (fun γ hγ => mem_closedBall_zero_iff.2 hγ.1) (measure_closedBall_lt_top (x := (0 : V)) (r := ε)).ne
  have h4 := measure_mono (μ := volume) h2
  rw [measure_preimage_add_right] at h4
  calc _ ≤ volume.real {γ : V | ‖γ‖ ≤ ε ∧ |⟪‖ξ‖⁻¹ • ξ, γ⟫_ℝ - c| < 2 * (η / δ₀)} := ENNReal.toReal_mono h3 h4
    _ ≤ _ := h1
    _ = _ := by ring

lemma volume_ball_le' (γ₀ : V) {ε : ℝ} (hε : 0 ≤ ε) : volume.real (closedBall γ₀ ε) ≤ (2 * ε) ^ Module.finrank ℝ V := by
  rw [measureReal_def, Measure.addHaar_closedBall_center]; exact volume_ball_le hε

/-- Products of numbers of modulus at most one and at most `G`. -/
lemma prod_diff_le {ι : Type} (s : Finset ι) {a b : ι → ℂ} {G : ℝ} (hG : 1 ≤ G) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hb : ∀ j, ‖b j‖ ≤ G) : ‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ ≤ G ^ s.card * ∑ j ∈ s, ‖a j - b j‖ := by
  classical
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have h1 : a j * ∏ x ∈ s, a x - b j * ∏ x ∈ s, b x =
        a j * (∏ x ∈ s, a x - ∏ x ∈ s, b x) + (a j - b j) * ∏ x ∈ s, b x := by ring
    have h2 : ‖∏ x ∈ s, b x‖ ≤ G ^ s.card := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun x _ => hb x).trans (by rw [Finset.prod_const])
    have h3 : 0 ≤ ∑ x ∈ s, ‖a x - b x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [h1]
    calc _ ≤ 1 * (G ^ s.card * ∑ x ∈ s, ‖a x - b x‖) + ‖a j - b j‖ * G ^ s.card := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul (ha j) ih (norm_nonneg _) zero_le_one) (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = G ^ s.card * (‖a j - b j‖ + ∑ x ∈ s, ‖a x - b x‖) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG (Nat.le_succ _)) (by positivity)

/-! ### Condition (C3) -/

/-- **The overlap of two near bodies as a function of their labels**, condition (C3) for one pair of positions: up to a
remainder it is a finite sum of products of test functions of the total weight `G`. The remainder is at most two, and
small in the mean. `ovl γ γ'` says that the bodies with these labels overlap, `f` is the weight of the main labels `S`, and
`ρ` stands for the modulus of its integral. -/
def OverlapSum {P : Type} [MeasurableSpace P] (ν : Measure P) (f : P → ℂ) (S : Set P) (T : Set (P → ℂ)) (ovl : P → P → Prop)
    (ρ om G : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (φ φ' : ι → P → ℂ), (∀ i, φ i ∈ T) ∧ (∀ i, φ' i ∈ T) ∧ ∑ i, ‖c i‖ ≤ G ∧
    (∀ γ ∈ S, ∀ γ' ∈ S, ‖((ov ovl γ γ' : ℝ) : ℂ) - ∑ i, c i * φ i γ * φ' i γ'‖ ≤ 2) ∧
    (∀ γ ∈ S, ∫ γ', ‖((ov ovl γ γ' : ℝ) : ℂ) - ∑ i, c i * φ i γ * φ' i γ'‖ * ‖f γ'‖ ∂ν ≤ om * ρ) ∧
    ∀ γ' ∈ S, ∫ γ, ‖((ov ovl γ γ' : ℝ) : ℂ) - ∑ i, c i * φ i γ * φ' i γ'‖ * ‖f γ‖ ∂ν ≤ om * ρ

/-- What the general theorem needs from condition (C3): the remainder is small in the mean over both labels, too. -/
lemma OverlapSum.split {P : Type} [MeasurableSpace P] {ν : Measure P} [SigmaFinite ν] {f : P → ℂ} (hf : Act ν f) {S : Set P}
    {T : Set (P → ℂ)} {ovl : P → P → Prop} {ρ om G : ℝ} (h : OverlapSum ν f S T ovl ρ om G) (hom : om ≤ 1) (hρ : 0 ≤ ρ)
    (hF : (∫ γ, ‖f γ‖ ∂ν) * om ≤ ρ) (hf0 : ∀ γ ∉ S, f γ = 0) (hovl : MeasurableSet {r : P × P | ovl r.1 r.2})
    (hTm : ∀ φ ∈ T, Measurable φ) (hTn : ∀ φ ∈ T, ∀ γ, ‖φ γ‖ ≤ 1) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (φ φ' : ι → P → ℂ), (∀ i, φ i ∈ T) ∧ (∀ i, φ' i ∈ T) ∧ ∑ i, ‖c i‖ ≤ G ∧
      (∀ γ ∈ S, ∫ γ', ‖((ov ovl γ γ' : ℝ) : ℂ) - ∑ i, c i * φ i γ * φ' i γ'‖ * ‖f γ'‖ ∂ν ≤ ρ) ∧
      (∀ γ' ∈ S, ∫ γ, ‖((ov ovl γ γ' : ℝ) : ℂ) - ∑ i, c i * φ i γ * φ' i γ'‖ * ‖f γ‖ ∂ν ≤ ρ) ∧
      ∫ r : P × P, ‖((ov ovl r.1 r.2 : ℝ) : ℂ) - ∑ i, c i * φ i r.1 * φ' i r.2‖ * (‖f r.1‖ * ‖f r.2‖) ∂(ν.prod ν) ≤ ρ ^ 2 := by
  obtain ⟨ι, hι, c, φ, φ', b1, b2, b3, _, b6, b7⟩ := h
  have hY : om * ρ ≤ ρ := mul_le_of_le_one_left hρ hom
  refine ⟨ι, hι, c, φ, φ', b1, b2, b3, fun γ hγ => (b6 γ hγ).trans hY, fun γ hγ => (b7 γ hγ).trans hY, ?_⟩
  set r : P × P → ℂ := fun q => ((ov ovl q.1 q.2 : ℝ) : ℂ) - ∑ i, c i * φ i q.1 * φ' i q.2 with hr
  have hrm : Measurable r := (Complex.measurable_ofReal.comp (measurable_ov (o := ovl) hovl measurable_fst measurable_snd)).sub
    (Finset.measurable_sum _ fun i _ => (((hTm _ (b1 i)).comp measurable_fst).const_mul (c i)).mul ((hTm _ (b2 i)).comp measurable_snd))
  have hrn : ∀ q, ‖r q‖ ≤ 1 + ∑ i, ‖c i‖ := fun q => by
    refine (norm_sub_le _ _).trans (add_le_add (norm_ov_le _ _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
    rw [norm_mul, norm_mul]
    calc ‖c i‖ * ‖φ i q.1‖ * ‖φ' i q.2‖ ≤ ‖c i‖ * 1 * 1 := by
          have := hTn _ (b1 i) q.1
          have := hTn _ (b2 i) q.2
          gcongr
      _ = ‖c i‖ := by ring
  have i1 : Integrable (fun q : P × P => ‖r q‖ * (‖f q.1‖ * ‖f q.2‖)) (ν.prod ν) := by
    refine ((hf.int.norm.mul_prod hf.int.norm).const_mul (1 + ∑ i, ‖c i‖)).mono' (hrm.norm.mul
      ((hf.meas.norm.comp measurable_fst).mul (hf.meas.norm.comp measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hrn q) (by positivity)
  show ∫ q, ‖r q‖ * (‖f q.1‖ * ‖f q.2‖) ∂(ν.prod ν) ≤ ρ ^ 2
  rw [integral_prod _ i1]
  have e1 : ∀ p, ∫ p', ‖r (p, p')‖ * (‖f p‖ * ‖f p'‖) ∂ν = ‖f p‖ * ∫ p', ‖r (p, p')‖ * ‖f p'‖ ∂ν := fun p => by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p' => by ring)
  simp only [e1]
  have hnn : ∀ p, 0 ≤ ∫ p', ‖r (p, p')‖ * ‖f p'‖ ∂ν := fun p => integral_nonneg fun p' => by positivity
  refine (integral_mono_of_nonneg (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _) (hnn p))
    (hf.int.norm.mul_const (om * ρ)) (Eventually.of_forall fun p => ?_)).trans ?_
  · show ‖f p‖ * ∫ p', ‖r (p, p')‖ * ‖f p'‖ ∂ν ≤ ‖f p‖ * (om * ρ)
    by_cases hp : p ∈ S
    · exact mul_le_mul_of_nonneg_left (b6 p hp) (norm_nonneg _)
    · rw [hf0 p hp, norm_zero, zero_mul, zero_mul]
  · rw [integral_mul_const, ← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right hF hρ

/-- **Condition (C3)** for a gas of bodies: one number `om ≤ 1` for all near bodies, whose product with the total variation of
the weights is at most `ρ`. In the paper `ρ = |Y|`, and the condition reads `κ om ≤ 1`. -/
def Model.C3 {E P : Type} [NormedAddCommGroup E] [MeasurableSpace P] (M : Model E P) (ν : Measure P) (ρ ε G : ℝ) : Prop :=
  ∃ om : ℝ, 0 ≤ om ∧ om ≤ 1 ∧ (∫ p, ‖M.f₁ p‖ ∂ν) * om ≤ ρ ∧ ∀ x x' : E, Near ε x x' →
    OverlapSum ν M.f₁ M.main M.test (fun p p' => M.o (x, p) (x', p')) ρ om G

/-- Condition (C3) as it enters the general theorem. -/
lemma Model.C3.split {E P : Type} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace P] {M : Model E P} {ν : Measure P}
    [SigmaFinite ν] {ρ ε G : ℝ} (h : M.C3 ν ρ ε G) (hρ : 0 ≤ ρ) (hf : Act ν M.f₁) (hf0 : ∀ p ∉ M.main, M.f₁ p = 0)
    (ho : MeasurableSet {p : (E × P) × (E × P) | M.o p.1 p.2}) (hTm : ∀ φ ∈ M.test, Measurable φ)
    (hTn : ∀ φ ∈ M.test, ∀ p, ‖φ p‖ ≤ 1) (x x' : E) (hn : Near ε x x') :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (φ φ' : ι → P → ℂ), (∀ i, φ i ∈ M.test) ∧ (∀ i, φ' i ∈ M.test) ∧ ∑ i, ‖c i‖ ≤ G ∧
      (∀ p ∈ M.main, ∫ p', ‖((ov M.o (x, p) (x', p') : ℝ) : ℂ) - ∑ i, c i * φ i p * φ' i p'‖ * ‖M.f₁ p'‖ ∂ν ≤ ρ) ∧
      (∀ p' ∈ M.main, ∫ p, ‖((ov M.o (x, p) (x', p') : ℝ) : ℂ) - ∑ i, c i * φ i p * φ' i p'‖ * ‖M.f₁ p‖ ∂ν ≤ ρ) ∧
      ∫ r : P × P, ‖((ov M.o (x, r.1) (x', r.2) : ℝ) : ℂ) - ∑ i, c i * φ i r.1 * φ' i r.2‖ *
        (‖M.f₁ r.1‖ * ‖M.f₁ r.2‖) ∂(ν.prod ν) ≤ ρ ^ 2 := by
  obtain ⟨om, -, h2, h3, h4⟩ := h
  have hm : Measurable fun r : P × P => (((x, r.1), (x', r.2)) : (E × P) × (E × P)) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  exact (h4 x x' hn).split hf h2 hρ h3 hf0 (hm ho) hTm hTn

/-- The plane wave `e^(i ξ·γ)`. -/
noncomputable def pw (ξ γ : V) : ℂ := Complex.exp (Complex.I * ((⟪ξ, γ⟫_ℝ : ℝ) : ℂ))

/-- The constant of the lemma that depends on the number `k` of inequalities. -/
noncomputable def linC (k : ℕ) : ℝ := 11 + 4 * Real.log (260 * (k + 1))

lemma one_le_linC (k : ℕ) : 1 ≤ linC k := by
  have : 0 ≤ Real.log (260 * ((k : ℝ) + 1)) := Real.log_nonneg (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                                                                   linarith)
  rw [linC]; linarith

/-- The constant of the lemma that depends on the dimension `m`, on `k` and on the smallest slope `δ₀`. -/
noncomputable def linc (m k : ℕ) (δ₀ : ℝ) : ℝ := (2 ^ (2 * m + 1) * (1 + 2 * k / δ₀))⁻¹

lemma linc_pos (m k : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : 0 < linc m k δ₀ := by rw [linc]; positivity

/-- The product of the ramps is a finite sum of products of plane waves. -/
lemma linear_waves {k n : ℕ} (hn : n ≤ k) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 4) (ξ ξ' : Fin n → V) (b : Fin n → ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (q q' : ι → V), ∑ i, ‖c i‖ ≤ (linC k * Real.log (1 / η)) ^ k ∧
      ∀ γ γ' : V, (∀ j, |⟪ξ j, γ⟫_ℝ + ⟪ξ' j, γ'⟫_ℝ + b j| ≤ 1) →
        ‖((∏ j, ramp η (⟪ξ j, γ⟫_ℝ + ⟪ξ' j, γ'⟫_ℝ + b j) : ℝ) : ℂ) - ∑ i, c i * pw (q i) γ * pw (q' i) γ'‖ ≤ η := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨ι, hι, c, κ, hc, hr⟩ := ramp_waves h0 h1 (N := k + 1) (by linarith)
  have hlog4 : 1 ≤ Real.log (1 / η) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h2 : (4 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ h0]; linarith
    linarith [Real.exp_one_lt_d9]
  have hG1 : 1 ≤ linC k * Real.log (1 / η) := by nlinarith [one_le_linC k]
  have hc' : ∑ i, ‖c i‖ ≤ linC k * Real.log (1 / η) := hc
  refine ⟨Fin n → ι, inferInstance, fun σ => ∏ j, (c (σ j) * Complex.exp (Complex.I * ((κ (σ j) * b j : ℝ) : ℂ))),
    fun σ => ∑ j, κ (σ j) • ξ j, fun σ => ∑ j, κ (σ j) • ξ' j, ?_, fun γ γ' hl => ?_⟩
  · -- the total weight
    calc ∑ σ : Fin n → ι, ‖∏ j, (c (σ j) * Complex.exp (Complex.I * ((κ (σ j) * b j : ℝ) : ℂ)))‖ =
        ∑ σ : Fin n → ι, ∏ j, ‖c (σ j)‖ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [norm_prod]
          exact Finset.prod_congr rfl fun j _ => by rw [norm_mul, norm_osc, mul_one]
      _ = (∑ i, ‖c i‖) ^ n := by
          have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset ι)) fun _ i => ‖c i‖).symm
          rw [Fintype.piFinset_univ] at this
          rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (linC k * Real.log (1 / η)) ^ n := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hc' n
      _ ≤ _ := pow_le_pow_right₀ hG1 hn
  · -- the error
    set l : Fin n → ℝ := fun j => ⟪ξ j, γ⟫_ℝ + ⟪ξ' j, γ'⟫_ℝ + b j with hldef
    have e1 : ∑ σ : Fin n → ι, (∏ j, (c (σ j) * Complex.exp (Complex.I * ((κ (σ j) * b j : ℝ) : ℂ)))) *
        pw (∑ j, κ (σ j) • ξ j) γ * pw (∑ j, κ (σ j) • ξ' j) γ' =
          ∏ j, ∑ i, c i * Complex.exp (Complex.I * (κ i * l j)) := by
      have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset ι))
        fun j i => c i * Complex.exp (Complex.I * (κ i * l j))
      rw [Fintype.piFinset_univ] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum, mul_assoc, mul_assoc, pw, pw,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      rw [sum_inner, sum_inner, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hldef, real_inner_smul_left, real_inner_smul_left]; push_cast; ring
    rw [e1, Complex.ofReal_prod]
    set e₁ := η / (4 * ((k : ℝ) + 1)) with he₁
    have he0 : 0 < e₁ := by positivity
    have h2 : ∀ j, ‖((ramp η (l j) : ℝ) : ℂ)‖ ≤ 1 := fun j => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ramp_mem h0 _).1]; exact (ramp_mem h0 _).2
    have h3 : ∀ j, ‖((ramp η (l j) : ℝ) : ℂ) - ∑ i, c i * Complex.exp (Complex.I * (κ i * l j))‖ ≤ e₁ := fun j => hr _ (hl j)
    have h4 : ∀ j, ‖∑ i, c i * Complex.exp (Complex.I * (κ i * l j))‖ ≤ 1 + e₁ := fun j => by
      have h5 := norm_sub_norm_le (∑ i, c i * Complex.exp (Complex.I * (κ i * l j))) ((ramp η (l j) : ℝ) : ℂ)
      rw [norm_sub_rev] at h5
      linarith [h2 j, h3 j]
    refine (prod_diff_le Finset.univ (by linarith) h2 h4).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    have h5 : ∑ j, ‖((ramp η (l j) : ℝ) : ℂ) - ∑ i, c i * Complex.exp (Complex.I * (κ i * l j))‖ ≤ n * e₁ := by
      refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h6 : (n : ℝ) * e₁ ≤ η / 4 := by
      have : (n : ℝ) ≤ k + 1 := by have : (n : ℝ) ≤ k := by exact_mod_cast hn
                                   linarith
      calc (n : ℝ) * e₁ ≤ (k + 1) * e₁ := mul_le_mul_of_nonneg_right this he0.le
        _ = η / 4 := by rw [he₁]; field_simp
    have h7 : (1 + e₁) ^ n ≤ 2 := by
      calc (1 + e₁) ^ n ≤ Real.exp e₁ ^ n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp e₁]) n
        _ = Real.exp (n * e₁) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
        _ ≤ 2 := by
            have h8 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    calc _ ≤ 2 * (η / 4) := mul_le_mul h7 (h5.trans h6) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
      _ ≤ η := by linarith

/-- **The remainder for one pair of bodies**: outside `k` slabs the overlap is the product of the ramps. -/
lemma overlapSum_of_linear [Nontrivial V] {k n : ℕ} (hn : n ≤ k) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {f : V → ℂ} {S : Set V} {γ₀ : V}
    {ε η κ₁ ρ : ℝ} (hε : 0 ≤ ε) (h0 : 0 < η) (h1 : η ≤ 1 / 4) (hκρ : 0 ≤ κ₁ * ρ) (hS : S ⊆ closedBall γ₀ ε)
    (hf0 : ∀ γ ∉ S, f γ = 0) (hf : ∀ γ ∈ S, ‖f γ‖ ≤ κ₁ * ρ) {T : Set (V → ℂ)} (hT : ∀ ξ : V, pw ξ ∈ T) {ovl : V → V → Prop}
    {ξ ξ' : Fin n → V} {b : Fin n → ℝ} (hξ : ∀ j, δ₀ ≤ ‖ξ j‖ ∧ δ₀ ≤ ‖ξ' j‖)
    (hl : ∀ γ ∈ S, ∀ γ' ∈ S, (∀ j, |⟪ξ j, γ⟫_ℝ + ⟪ξ' j, γ'⟫_ℝ + b j| ≤ 1) ∧
      ((∀ j, η < ⟪ξ j, γ⟫_ℝ + ⟪ξ' j, γ'⟫_ℝ + b j) → ovl γ γ') ∧ ((∃ j, ⟪ξ j, γ⟫_ℝ + ⟪ξ' j, γ'⟫_ℝ + b j < -η) → ¬ ovl γ γ')) :
    OverlapSum volume f S T ovl ρ (κ₁ * (η * (2 * ε) ^ Module.finrank ℝ V + k * (4 * η / δ₀ * (2 * ε) ^ (Module.finrank ℝ V - 1))))
      ((linC k * Real.log (1 / η)) ^ k) := by
  classical
  obtain ⟨ι, hι, c, q, q', hc, hr⟩ := linear_waves hn h0 h1 ξ ξ' b
  set l : Fin n → V → V → ℝ := fun j γ γ' => ⟪ξ j, γ⟫_ℝ + ⟪ξ' j, γ'⟫_ℝ + b j with hldef
  set r : V → V → ℂ := fun γ γ' => ((ov ovl γ γ' : ℝ) : ℂ) - ∑ i, c i * pw (q i) γ * pw (q' i) γ' with hrdef
  -- the remainder
  have hrem : ∀ γ ∈ S, ∀ γ' ∈ S, ‖r γ γ'‖ ≤ η + if ∃ j, |l j γ γ'| ≤ η then 1 else 0 := fun γ hγ γ' hγ' => by
    obtain ⟨a1, a2, a3⟩ := hl γ hγ γ' hγ'
    have b1 := hr γ γ' a1
    have b2 : ‖((ov ovl γ γ' : ℝ) : ℂ) - ((∏ j, ramp η (l j γ γ') : ℝ) : ℂ)‖ ≤ if ∃ j, |l j γ γ'| ≤ η then 1 else 0 := by
      have c1 : 0 ≤ ∏ j, ramp η (l j γ γ') := Finset.prod_nonneg fun j _ => (ramp_mem h0 _).1
      have c2 : ∏ j, ramp η (l j γ γ') ≤ 1 := Finset.prod_le_one₀ (fun j _ => (ramp_mem h0 _).1) fun j _ => (ramp_mem h0 _).2
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      split_ifs with hex
      · rw [abs_le]
        constructor <;> linarith [ov_nonneg (o := ovl) γ γ', ov_le_one (o := ovl) γ γ']
      · push Not at hex
        by_cases hneg : ∃ j, l j γ γ' < -η
        · obtain ⟨j, hj⟩ := hneg
          rw [ov_of_not (a3 ⟨j, hj⟩), Finset.prod_eq_zero (Finset.mem_univ j) (ramp_zero hj), sub_self, abs_zero]
        · push Not at hneg
          have hpos : ∀ j, η < l j γ γ' := fun j => by
            rcases lt_abs.1 (hex j) with h2 | h2
            · exact h2
            · linarith [hneg j]
          rw [ov_of (a2 hpos), Finset.prod_eq_one fun j _ => ramp_one h0 (hpos j), sub_self, abs_zero]
    have b3 : r γ γ' = (((ov ovl γ γ' : ℝ) : ℂ) - ((∏ j, ramp η (l j γ γ') : ℝ) : ℂ)) +
        (((∏ j, ramp η (l j γ γ') : ℝ) : ℂ) - ∑ i, c i * pw (q i) γ * pw (q' i) γ') := by rw [hrdef]; ring
    rw [b3]
    linarith [norm_add_le (((ov ovl γ γ' : ℝ) : ℂ) - ((∏ j, ramp η (l j γ γ') : ℝ) : ℂ))
      (((∏ j, ramp η (l j γ γ') : ℝ) : ℂ) - ∑ i, c i * pw (q i) γ * pw (q' i) γ')]
  -- the integral over one label
  have hB : volume (closedBall γ₀ ε) ≠ ∞ := measure_closedBall_lt_top.ne
  have key : ∀ (g : V → ℂ) (ζ : Fin n → V) (b' : Fin n → ℝ), (∀ j, δ₀ ≤ ‖ζ j‖) →
      (∀ γ ∈ S, ‖g γ‖ ≤ η + if ∃ j, |⟪ζ j, γ⟫_ℝ + b' j| ≤ η then 1 else 0) → ∫ γ, ‖g γ‖ * ‖f γ‖ ≤
        κ₁ * (η * (2 * ε) ^ Module.finrank ℝ V + k * (4 * η / δ₀ * (2 * ε) ^ (Module.finrank ℝ V - 1))) * ρ := by
    intro g ζ b' hζ hg
    set A : Fin n → Set V := fun j => closedBall γ₀ ε ∩ {γ | |⟪ζ j, γ⟫_ℝ + b' j| ≤ η} with hA
    have hAm : ∀ j, MeasurableSet (A j) := fun j => by
      refine measurableSet_closedBall.inter (measurableSet_le ?_ measurable_const)
      fun_prop
    have hAf : ∀ j, volume (A j) ≠ ∞ := fun j => measure_ne_top_of_subset inter_subset_left hB
    have i1 : Integrable ((closedBall γ₀ ε).indicator fun _ : V => (1 : ℝ)) :=
      (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hB)
    have i2 : ∀ j, Integrable ((A j).indicator fun _ : V => (1 : ℝ)) := fun j =>
      (integrable_indicator_iff (hAm j)).2 (integrableOn_const (hAf j))
    have i3 : Integrable fun γ => κ₁ * ρ * (η * (closedBall γ₀ ε).indicator (fun _ => (1 : ℝ)) γ +
        ∑ j, (A j).indicator (fun _ => (1 : ℝ)) γ) :=
      ((i1.const_mul η).add (integrable_finsetSum _ fun j _ => i2 j)).const_mul _
    have hle : ∀ γ, ‖g γ‖ * ‖f γ‖ ≤ κ₁ * ρ * (η * (closedBall γ₀ ε).indicator (fun _ => (1 : ℝ)) γ +
        ∑ j, (A j).indicator (fun _ => (1 : ℝ)) γ) := by
      intro γ
      have hn0 : 0 ≤ ∑ j, (A j).indicator (fun _ => (1 : ℝ)) γ :=
        Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _
      by_cases hγ : γ ∈ S
      · rw [indicator_of_mem (hS hγ), mul_one, mul_comm]
        refine mul_le_mul (hf γ hγ) ((hg γ hγ).trans (add_le_add le_rfl ?_)) (norm_nonneg _) hκρ
        split_ifs with hex
        · obtain ⟨j, hj⟩ := hex
          have hmem : γ ∈ A j := ⟨hS hγ, hj⟩
          calc (1 : ℝ) = (A j).indicator (fun _ => (1 : ℝ)) γ := by rw [indicator_of_mem hmem]
            _ ≤ _ := Finset.single_le_sum (f := fun j => (A j).indicator (fun _ => (1 : ℝ)) γ)
              (fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ j)
        · exact hn0
      · rw [hf0 γ hγ, norm_zero, mul_zero]
        have : 0 ≤ (closedBall γ₀ ε).indicator (fun _ => (1 : ℝ)) γ := indicator_nonneg (fun _ _ => zero_le_one) _
        positivity
    refine (integral_mono_of_nonneg (Eventually.of_forall fun γ => by positivity) i3 (Eventually.of_forall hle)).trans ?_
    rw [integral_const_mul, integral_add (i1.const_mul η) (integrable_finsetSum _ fun j _ => i2 j), integral_const_mul,
      integral_finsetSum _ fun j _ => i2 j, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
    have h2 : ∀ j, ∫ γ, (A j).indicator (fun _ => (1 : ℝ)) γ ≤ 4 * η / δ₀ * (2 * ε) ^ (Module.finrank ℝ V - 1) := fun j => by
      rw [integral_indicator (hAm j), setIntegral_const, smul_eq_mul, mul_one]
      exact volume_slab_le hδ₀ (hζ j) γ₀ hε h0 (b' j)
    have h3 : ∑ j, ∫ γ, (A j).indicator (fun _ => (1 : ℝ)) γ ≤ k * (4 * η / δ₀ * (2 * ε) ^ (Module.finrank ℝ V - 1)) := by
      refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    calc κ₁ * ρ * (η * volume.real (closedBall γ₀ ε) + ∑ j, ∫ γ, (A j).indicator (fun _ => (1 : ℝ)) γ) ≤
        κ₁ * ρ * (η * (2 * ε) ^ Module.finrank ℝ V + k * (4 * η / δ₀ * (2 * ε) ^ (Module.finrank ℝ V - 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (volume_ball_le' γ₀ hε) h0.le) h3) hκρ
      _ = _ := by ring
  refine ⟨ι, hι, c, fun i => pw (q i), fun i => pw (q' i), fun i => hT _, fun i => hT _, hc, fun γ hγ γ' hγ' => ?_,
    fun γ hγ => ?_, fun γ' hγ' => ?_⟩
  · refine (hrem γ hγ γ' hγ').trans ?_
    split_ifs <;> linarith
  · refine key (fun γ' => r γ γ') ξ' (fun j => ⟪ξ j, γ⟫_ℝ + b j) (fun j => (hξ j).2) fun γ' hγ' => (hrem γ hγ γ' hγ').trans
      (le_of_eq ?_)
    have : ∀ j, l j γ γ' = ⟪ξ' j, γ'⟫_ℝ + (⟪ξ j, γ⟫_ℝ + b j) := fun j => by rw [hldef]; ring
    simp only [this]
  · refine key (fun γ => r γ γ') ξ (fun j => ⟪ξ' j, γ'⟫_ℝ + b j) (fun j => (hξ j).1) fun γ hγ => (hrem γ hγ γ' hγ').trans
      (le_of_eq ?_)
    have : ∀ j, l j γ γ' = ⟪ξ j, γ⟫_ℝ + (⟪ξ' j, γ'⟫_ℝ + b j) := fun j => by rw [hldef]; ring
    simp only [this]

/-- **Linear inequalities.** Let the main labels `S` lie in a ball of the radius `ε ≤ 1/2` in a space of the dimension
`m ≥ 1`, let their weight `f` be at most `κ₁ ρ`, where `ρ` stands for the modulus of its integral, and let the set `T` of test
functions contain the plane waves. Let `δ₀ > 0` and `0 < η ≤ 1/4`. Suppose that for a pair of bodies there are at most `k`
functions `ℓ_j(γ, γ') = ξ_j·γ + ξ'_j·γ' + b_j` with `|ξ_j|, |ξ'_j| ≥ δ₀` and `|ℓ_j| ≤ 1`, such that the bodies overlap if all `ℓ_j`
are larger than `η`, and do not overlap if one of them is smaller than `-η`. If `κ₁² ε^(2m-1) η ≤ c`, then condition (C3)
holds with `G = (C ln (1/η))^k`: there is one number `ω ≤ 1` with `|f|(S) ω ≤ ρ` for all such pairs. The constants
`c = linc m k δ₀` and `C = linC k` depend only on `m`, `k` and `δ₀`. -/
theorem linear_inequalities [Nontrivial V] (k : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {f : V → ℂ} {S : Set V} {γ₀ : V} {ε η κ₁ ρ : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (h0 : 0 < η) (h1 : η ≤ 1 / 4) (hκ : 0 ≤ κ₁) (hρ : 0 ≤ ρ) (hS : S ⊆ closedBall γ₀ ε)
    (hf0 : ∀ γ ∉ S, f γ = 0) (hf : ∀ γ ∈ S, ‖f γ‖ ≤ κ₁ * ρ) {T : Set (V → ℂ)} (hT : ∀ ξ : V, pw ξ ∈ T)
    (hsmall : κ₁ ^ 2 * ε ^ (2 * Module.finrank ℝ V - 1) * η ≤ linc (Module.finrank ℝ V) k δ₀) :
    ∃ om : ℝ, 0 ≤ om ∧ om ≤ 1 ∧ (∫ γ, ‖f γ‖) * om ≤ ρ ∧ ∀ ovl : V → V → Prop,
      (∃ n ≤ k, ∃ (ξ ξ' : Fin n → V) (b : Fin n → ℝ), (∀ j, δ₀ ≤ ‖ξ j‖ ∧ δ₀ ≤ ‖ξ' j‖) ∧ ∀ γ ∈ S, ∀ γ' ∈ S,
        (∀ j, |⟪ξ j, γ⟫_ℝ + ⟪ξ' j, γ'⟫_ℝ + b j| ≤ 1) ∧ ((∀ j, η < ⟪ξ j, γ⟫_ℝ + ⟪ξ' j, γ'⟫_ℝ + b j) → ovl γ γ') ∧
          ((∃ j, ⟪ξ j, γ⟫_ℝ + ⟪ξ' j, γ'⟫_ℝ + b j < -η) → ¬ ovl γ γ')) →
        OverlapSum volume f S T ovl ρ om ((linC k * Real.log (1 / η)) ^ k) := by
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ V = m + 1 := ⟨Module.finrank ℝ V - 1, by have := Module.finrank_pos (R := ℝ) (M := V); omega⟩
  have hκρ : 0 ≤ κ₁ * ρ := mul_nonneg hκ hρ
  set om₀ := κ₁ * (η * (2 * ε) ^ Module.finrank ℝ V + k * (4 * η / δ₀ * (2 * ε) ^ (Module.finrank ℝ V - 1))) with hom₀
  have hom0 : 0 ≤ om₀ := by positivity
  set A := 1 + 2 * k / δ₀ with hA
  have hA0 : 0 < A := by positivity
  -- the total variation
  have hB : volume (closedBall γ₀ ε) ≠ ∞ := measure_closedBall_lt_top.ne
  have hF : ∫ γ, ‖f γ‖ ≤ κ₁ * ρ * (2 * ε) ^ (m + 1) := by
    have i1 : Integrable ((closedBall γ₀ ε).indicator fun _ : V => κ₁ * ρ) :=
      (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hB)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun γ => norm_nonneg _) i1 (Eventually.of_forall fun γ => ?_)).trans ?_
    · show ‖f γ‖ ≤ (closedBall γ₀ ε).indicator (fun _ : V => κ₁ * ρ) γ
      by_cases hγ : γ ∈ S
      · rw [indicator_of_mem (hS hγ)]; exact hf γ hγ
      · rw [hf0 γ hγ, norm_zero]; exact indicator_nonneg (fun _ _ => hκρ) _
    · rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm, ← hm]
      exact mul_le_mul_of_nonneg_left (volume_ball_le' γ₀ hε) hκρ
  have hF0 : 0 ≤ ∫ γ, ‖f γ‖ := integral_nonneg fun _ => norm_nonneg _
  -- the product of the total variation and the remainder
  have hom1 : om₀ ≤ κ₁ * η * (2 ^ (m + 1) * ε ^ m) * A := by
    have e1 : (2 * ε) ^ (m + 1) ≤ 2 ^ (m + 1) * ε ^ m := by
      rw [mul_pow, pow_succ ε]
      have : ε ^ m * ε ≤ ε ^ m * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (m + 1)]
    have e2 : om₀ = κ₁ * (η * (2 * ε) ^ (m + 1) + k * (4 * η / δ₀ * (2 * ε) ^ m)) := by
      rw [hom₀, hm, Nat.add_sub_cancel]
    rw [e2]
    calc _ ≤ κ₁ * (η * (2 ^ (m + 1) * ε ^ m) + k * (4 * η / δ₀ * (2 * ε) ^ m)) := by gcongr
      _ = _ := by rw [hA, mul_pow, pow_succ]; field_simp; ring
  have hsm : κ₁ * ρ * (2 * ε) ^ (m + 1) * om₀ ≤ ρ / 2 := by
    have e1 : κ₁ ^ 2 * ε ^ (2 * m + 1) * η ≤ (2 ^ (2 * (m + 1) + 1) * A)⁻¹ := by
      have := hsmall
      rw [hm, linc, ← hA] at this
      have e2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rwa [e2] at this
    calc κ₁ * ρ * (2 * ε) ^ (m + 1) * om₀ ≤ κ₁ * ρ * (2 * ε) ^ (m + 1) * (κ₁ * η * (2 ^ (m + 1) * ε ^ m) * A) :=
          mul_le_mul_of_nonneg_left hom1 (by positivity)
      _ = ρ * (2 ^ (2 * (m + 1)) * A) * (κ₁ ^ 2 * ε ^ (2 * m + 1) * η) := by rw [mul_pow]; ring
      _ ≤ ρ * (2 ^ (2 * (m + 1)) * A) * (2 ^ (2 * (m + 1) + 1) * A)⁻¹ := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = ρ / 2 := by rw [pow_succ (2 : ℝ) (2 * (m + 1))]; field_simp
  have hprod : (∫ γ, ‖f γ‖) * om₀ ≤ ρ / 2 := (mul_le_mul_of_nonneg_right hF hom0).trans hsm
  by_cases hcase : om₀ ≤ 1
  · refine ⟨om₀, hom0, hcase, by linarith, fun ovl ⟨n, hn, ξ, ξ', b, hξ, hl⟩ => ?_⟩
    exact overlapSum_of_linear hn hδ₀ hε h0 h1 hκρ hS hf0 hf hT hξ hl
  · -- the weight of the main bodies is small
    rw [not_le] at hcase
    have hF3 : 2 * (κ₁ * ρ * (2 * ε) ^ (m + 1)) ≤ ρ := by
      have e4 : 0 ≤ κ₁ * ρ * (2 * ε) ^ (m + 1) := by positivity
      nlinarith
    refine ⟨1, zero_le_one, le_rfl, by linarith, fun ovl ⟨n, hn, ξ, ξ', b, hξ, hl⟩ => ?_⟩
    obtain ⟨ι, hι, c, φ, φ', a1, a2, a3, a4, -, -⟩ := overlapSum_of_linear hn hδ₀ hε h0 h1 hκρ hS hf0 hf hT hξ hl
    have key : ∀ g : V → ℂ, (∀ γ ∈ S, ‖g γ‖ ≤ 2) → ∫ γ, ‖g γ‖ * ‖f γ‖ ≤ 1 * ρ := fun g hg => by
      have i1 : Integrable ((closedBall γ₀ ε).indicator fun _ : V => κ₁ * ρ) :=
        (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hB)
      refine (integral_mono_of_nonneg (Eventually.of_forall fun γ => by positivity) (i1.const_mul 2)
        (Eventually.of_forall fun γ => ?_)).trans ?_
      · show ‖g γ‖ * ‖f γ‖ ≤ 2 * (closedBall γ₀ ε).indicator (fun _ : V => κ₁ * ρ) γ
        by_cases hγ : γ ∈ S
        · rw [indicator_of_mem (hS hγ)]; exact mul_le_mul (hg γ hγ) (hf γ hγ) (norm_nonneg _) zero_le_two
        · rw [hf0 γ hγ, norm_zero, mul_zero]
          exact mul_nonneg zero_le_two (indicator_nonneg (fun _ _ => hκρ) _)
      · rw [integral_const_mul, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, one_mul]
        refine le_trans ?_ hF3
        rw [mul_comm (volume.real _), ← hm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (volume_ball_le' γ₀ hε) hκρ) zero_le_two
    exact ⟨ι, hι, c, φ, φ', a1, a2, a3, a4, fun γ hγ => key _ fun γ' hγ' => a4 γ hγ γ' hγ',
      fun γ' hγ' => key _ fun γ hγ => a4 γ hγ γ' hγ'⟩

end Linear

/-! ## 22. Similar bodies of fluctuating size -/

section Sizes

/-- Plane waves on intervals. -/
def waves : Set (ℝ → ℂ) := {φ | ∃ (c : ℂ) (k : ℝ) (J : Set ℝ), ‖c‖ ≤ 1 ∧ J.OrdConnected ∧
  φ = J.indicator fun l => c * Complex.exp (Complex.I * (k * l))}

lemma norm_wave (k l : ℝ) : ‖Complex.exp (Complex.I * (k * l))‖ = 1 := by
  have h1 : Complex.I * (k * l) = ((k * l : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.norm_exp_ofReal_mul_I]

lemma measurable_wave (k : ℝ) : Measurable fun l : ℝ => Complex.exp (Complex.I * (k * l)) := by fun_prop

/-- **Bodies `x + l K`** of the sizes `l`, where `K = -K` is convex and has unit diameter in the norm of `E`. The
sizes in `[1 - ε, 1 + ε]` are the main labels. -/
noncomputable def sizeM (E : Type) [NormedAddCommGroup E] (f : ℝ → ℂ) (ε : ℝ) : Model E ℝ where
  o X X' := dist X.1 X'.1 ≤ (X.2 + X'.2) / 2
  rad l := |l| / 2
  main := Icc (1 - ε) (1 + ε)
  f₁ := (Icc (1 - ε) (1 + ε)).indicator f
  f₂ := (Icc (1 - ε) (1 + ε))ᶜ.indicator f
  test := waves

/-- **The conditions on the density of the sizes.** `X₀` is the ratio of the maximum of the density to its
integral; it enters the result only through its logarithm. -/
structure SizeDensity (f : ℝ → ℂ) (ρ κ₀ ε X₀ : ℝ) : Prop where
  ρ0 : 0 < ρ
  ε0 : 0 ≤ ε
  ε1 : ε ≤ 1 / 10
  κ1 : 1 ≤ κ₀
  X1 : 1 ≤ X₀
  meas : Measurable f
  int : Integrable f
  /-- The total activity of the main sizes. -/
  total : ‖∫ l in Icc (1 - ε) (1 + ε), f l‖ ≤ ρ
  /-- The density oscillates: its Fourier transform on every interval is of the order of its integral. -/
  osc : ∀ (k : ℝ) (J : Set ℝ), J.OrdConnected →
    ‖∫ l in J ∩ Icc (1 - ε) (1 + ε), Complex.exp (Complex.I * (k * l)) * f l‖ ≤ κ₀ * ρ
  /-- A crude bound for the density. -/
  sup : ∀ l ∈ Icc (1 - ε) (1 + ε), ‖f l‖ ≤ X₀ * ρ

/-- The number `η` with which the lemma on linear inequalities is applied to the sizes. -/
noncomputable def ηX (X₀ : ℝ) : ℝ := linc 1 1 1 / X₀ ^ 2

/-- The total weight of the plane waves. -/
noncomputable def GX (X₀ : ℝ) : ℝ := linC 1 * Real.log (1 / ηX X₀)

lemma linc_one : linc 1 1 1 = 1 / 24 := by rw [linc]; norm_num

lemma ηX_pos {X₀ : ℝ} (h : 1 ≤ X₀) : 0 < ηX X₀ := by
  have := linc_pos 1 1 one_pos
  rw [ηX]; positivity

lemma ηX_le {X₀ : ℝ} (h : 1 ≤ X₀) : ηX X₀ ≤ 1 / 4 := by
  rw [ηX, linc_one, div_le_iff₀ (by positivity)]
  nlinarith

lemma log_ηX {X₀ : ℝ} (h : 1 ≤ X₀) : Real.log (1 / ηX X₀) = Real.log 24 + 2 * Real.log X₀ := by
  have h1 : 1 / ηX X₀ = 24 * X₀ ^ 2 := by rw [ηX, linc_one]; field_simp
  rw [h1, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num

lemma one_le_GX {X₀ : ℝ} (h : 1 ≤ X₀) : 1 ≤ GX X₀ := by
  have h1 : 1 ≤ Real.log 24 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_nonneg h
  rw [GX, log_ηX h]
  nlinarith [one_le_linC 1]

/-- The total weight grows like the logarithm of `X₀`. -/
lemma GX_le {X₀ a l : ℝ} (h : 1 ≤ X₀) (ha : 0 ≤ a) (hl : 1 ≤ l) (hX : Real.log X₀ ≤ a + l) :
    GX X₀ ≤ linC 1 * (6 + 2 * a) * l := by
  have h1 : Real.log 24 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h3 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    rw [h3]; exact le_trans (by norm_num) h4
  rw [GX, log_ηX h, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (one_le_linC 1))
  nlinarith

lemma wave_mem (k : ℝ) : (fun l : ℝ => Complex.exp (Complex.I * (k * l))) ∈ waves :=
  ⟨1, k, univ, by simp, ordConnected_univ, by funext l; simp⟩

lemma pw_mem (k : ℝ) : pw k ∈ waves := by
  have : pw k = fun l : ℝ => Complex.exp (Complex.I * (k * l)) := by
    funext l
    have h1 : ⟪k, l⟫_ℝ = l * k := rfl
    rw [pw, h1]; push_cast; ring_nf
  rw [this]; exact wave_mem k

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

lemma ov_size (f : ℝ → ℂ) (ε : ℝ) (x x' : E) (l l' : ℝ) :
    ov (sizeM E f ε).o (x, l) (x', l') = if 0 ≤ l + l' - 2 * dist x x' then 1 else 0 := by
  classical
  have h1 : (sizeM E f ε).o (x, l) (x', l') ↔ 0 ≤ l + l' - 2 * dist x x' := by
    show dist x x' ≤ (l + l') / 2 ↔ _
    constructor <;> intro h <;> linarith
  by_cases h : (sizeM E f ε).o (x, l) (x', l')
  · rw [ov_of h, ite_eq_left (h1.1 h)]
  · rw [ov_of_not h, ite_eq_right fun h2 => h (h1.2 h2)]

/-- **Condition (C3) for sizes**, from the lemma on linear inequalities with one inequality in one parameter: near bodies
overlap if `l + l' - 2 |x - x'| ≥ 0`. -/
theorem size_C3 {f : ℝ → ℂ} {ρ κ₀ ε X₀ : ℝ} (hf : SizeDensity f ρ κ₀ ε X₀) : (sizeM E f ε).C3 volume ρ ε (GX X₀) := by
  have hε := hf.ε0
  have hε1 := hf.ε1
  have hX := zero_lt_one.trans_le hf.X1
  have hlin := linc_pos 1 1 one_pos
  have hball : Icc (1 - ε) (1 + ε) ⊆ closedBall (1 : ℝ) ε := by rw [Real.closedBall_eq_Icc]
  have hsmall : X₀ ^ 2 * ε ^ (2 * Module.finrank ℝ ℝ - 1) * ηX X₀ ≤ linc (Module.finrank ℝ ℝ) 1 1 := by
    rw [Module.finrank_self, ηX]
    have e1 : X₀ ^ 2 * ε ^ (2 * 1 - 1) * (linc 1 1 1 / X₀ ^ 2) = ε * linc 1 1 1 := by field_simp; ring
    rw [e1]; exact mul_le_of_le_one_left hlin.le (by linarith)
  obtain ⟨om, h1, h2, h3, h4⟩ := linear_inequalities (V := ℝ) 1 one_pos hε (by linarith) (ηX_pos hf.X1) (ηX_le hf.X1) hX.le
    hf.ρ0.le hball (f := (Icc (1 - ε) (1 + ε)).indicator f) (fun l hl => indicator_of_notMem hl _)
    (fun l hl => by rw [indicator_of_mem hl]; exact hf.sup l hl) (T := waves) pw_mem hsmall
  refine ⟨om, h1, h2, h3, fun x x' hn => ?_⟩
  have h5 := h4 (fun l l' => dist x x' ≤ (l + l') / 2) ⟨1, le_rfl, fun _ => 1, fun _ => 1, fun _ => -2 * dist x x',
    fun _ => by simp, fun l hl l' hl' => ?_⟩
  · rw [pow_one] at h5; exact h5
  · have e1 : ⟪(1 : ℝ), l⟫_ℝ + ⟪(1 : ℝ), l'⟫_ℝ + -2 * dist x x' = l + l' - 2 * dist x x' := by
      have h6 : ⟪(1 : ℝ), l⟫_ℝ = l * 1 := rfl
      have h7 : ⟪(1 : ℝ), l'⟫_ℝ = l' * 1 := rfl
      rw [h6, h7]; ring
    have h8 := ηX_pos hf.X1
    simp only [e1]
    refine ⟨fun _ => ?_, fun h => ?_, fun ⟨_, h⟩ => ?_⟩
    · rw [abs_le]
      constructor <;> linarith [hl.1, hl.2, hl'.1, hl'.2, hn.1, hn.2]
    · linarith [h 0]
    · rw [not_le]; linarith

/-- **Similar bodies satisfy the conditions of the general theorem.** -/
theorem size_hyp {f : ℝ → ℂ} {ρ κ₀ ε X₀ : ℝ} (hf : SizeDensity f ρ κ₀ ε X₀) :
    (sizeM E f ε).Hyp volume ρ κ₀ ε (GX X₀) where
  ρ0 := hf.ρ0.le
  κ1 := hf.κ1
  ε0 := hf.ε0
  ε1 := hf.ε1
  G0 := zero_le_one.trans (one_le_GX hf.X1)
  symm := fun X Y h => by
    have h1 : dist X.1 Y.1 ≤ (X.2 + Y.2) / 2 := h
    show dist Y.1 X.1 ≤ (Y.2 + X.2) / 2
    rw [dist_comm]; linarith
  meas_o := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    exact measurableSet_le (measurable_fst.fst.dist measurable_snd.fst)
      ((measurable_fst.snd.add measurable_snd.snd).div_const 2)
  rad_nonneg := fun l => by show 0 ≤ |l| / 2; positivity
  rad_meas := (measurable_id.abs).div_const 2
  rad_main := fun l hl => by
    have h1 := hf.ε1
    have h2 : 0 ≤ l := by linarith [hl.1]
    show |l| / 2 ≤ 1
    rw [abs_of_nonneg h2]; linarith [hl.2]
  range := fun x l x' l' h => by
    have h1 : dist x x' ≤ (l + l') / 2 := h
    show dist x x' ≤ |l| / 2 + |l'| / 2
    linarith [le_abs_self l, le_abs_self l']
  core := fun l hl l' hl' x x' h => by
    show dist x x' ≤ (l + l') / 2
    linarith [hl.1, hl'.1]
  shell := fun l hl l' hl' x x' h => by
    have h1 : dist x x' ≤ (l + l') / 2 := h
    linarith [hl.2, hl'.2]
  act₁ := ⟨hf.meas.indicator measurableSet_Icc, hf.int.indicator measurableSet_Icc⟩
  main_meas := measurableSet_Icc
  supp₁ := fun l hl => indicator_of_notMem hl _
  supp₂ := fun l hl => indicator_of_notMem (fun h : l ∈ (Icc (1 - ε) (1 + ε))ᶜ => h hl) _
  act₂ := ⟨hf.meas.indicator measurableSet_Icc.compl, hf.int.indicator measurableSet_Icc.compl⟩
  test_meas := fun φ ⟨c, k, J, _, hJ, h⟩ => by
    rw [h]; exact ((measurable_wave k).const_mul c).indicator hJ.measurableSet
  test_norm := fun φ ⟨c, k, J, hc, _, h⟩ l => by
    rw [h]
    by_cases hl : l ∈ J
    · rw [indicator_of_mem hl, norm_mul, norm_wave, mul_one]; exact hc
    · rw [indicator_of_notMem hl, norm_zero]; exact zero_le_one
  test_one := ⟨1, 0, univ, by simp, ordConnected_univ, by funext l; simp⟩
  test_mul := fun φ ⟨c, k, J, hc, hJ, h⟩ φ' ⟨c', k', J', hc', hJ', h'⟩ =>
    ⟨c * c', k + k', J ∩ J', by rw [norm_mul]; exact mul_le_one_aux hc (norm_nonneg _) hc', hJ.inter hJ', by
      funext l
      rw [h, h']
      by_cases hl : l ∈ J
      · by_cases hl' : l ∈ J'
        · have h3 : l ∈ J ∩ J' := ⟨hl, hl'⟩
          rw [indicator_of_mem hl, indicator_of_mem hl', indicator_of_mem h3]
          have h4 : Complex.I * (((k + k' : ℝ) : ℂ) * l) = Complex.I * (k * l) + Complex.I * (k' * l) := by
            push_cast; ring
          rw [h4, Complex.exp_add]; ring
        · have h3 : l ∉ J ∩ J' := fun h => hl' h.2
          rw [indicator_of_notMem hl', indicator_of_notMem h3, mul_zero]
      · have h3 : l ∉ J ∩ J' := fun h => hl h.1
        rw [indicator_of_notMem hl, indicator_of_notMem h3, zero_mul]⟩
  test_ov := fun x X _ => ⟨1, 0, Ici (2 * dist x X.1 - X.2), by simp, ordConnected_Ici, by
    funext l
    have h1 := ov_size f ε x X.1 l X.2
    have h2 : (X.1, X.2) = X := rfl
    rw [h2] at h1
    rw [h1]
    by_cases hl : l ∈ Ici (2 * dist x X.1 - X.2)
    · have h3 : 0 ≤ l + X.2 - 2 * dist x X.1 := by have := mem_Ici.1 hl; linarith
      rw [indicator_of_mem hl, ite_eq_left h3]; simp
    · have h3 : ¬ 0 ≤ l + X.2 - 2 * dist x X.1 := fun h => hl (mem_Ici.2 (by linarith))
      rw [indicator_of_notMem hl, ite_eq_right h3]; simp⟩
  test_no := fun x X _ => ⟨1, 0, Iio (2 * dist x X.1 - X.2), by simp, ordConnected_Iio, by
    funext l
    have h1 := ov_size f ε x X.1 l X.2
    have h2 : (X.1, X.2) = X := rfl
    rw [h2] at h1
    rw [h1]
    by_cases hl : l ∈ Iio (2 * dist x X.1 - X.2)
    · have h3 : ¬ 0 ≤ l + X.2 - 2 * dist x X.1 := by have := mem_Iio.1 hl; linarith
      rw [indicator_of_mem hl, ite_eq_right h3]; simp
    · have h3 : 0 ≤ l + X.2 - 2 * dist x X.1 := by
        by_contra h; exact hl (mem_Iio.2 (by linarith))
      rw [indicator_of_notMem hl, ite_eq_left h3]; simp⟩
  int_le := by
    show ‖∫ l, (Icc (1 - ε) (1 + ε)).indicator f l‖ ≤ ρ
    rw [integral_indicator measurableSet_Icc]; exact hf.total
  test_int := fun φ ⟨c, k, J, hc, hJ, h⟩ => by
    show ‖∫ l, φ l * (Icc (1 - ε) (1 + ε)).indicator f l‖ ≤ κ₀ * ρ
    have h1 : ∀ l, φ l * (Icc (1 - ε) (1 + ε)).indicator f l =
        c * (J ∩ Icc (1 - ε) (1 + ε)).indicator (fun l => Complex.exp (Complex.I * (k * l)) * f l) l := by
      intro l
      rw [h]
      by_cases hl : l ∈ J
      · by_cases hl' : l ∈ Icc (1 - ε) (1 + ε)
        · have h3 : l ∈ J ∩ Icc (1 - ε) (1 + ε) := ⟨hl, hl'⟩
          rw [indicator_of_mem hl, indicator_of_mem hl', indicator_of_mem h3]; ring
        · have h3 : l ∉ J ∩ Icc (1 - ε) (1 + ε) := fun h => hl' h.2
          rw [indicator_of_notMem hl', indicator_of_notMem h3, mul_zero, mul_zero]
      · have h3 : l ∉ J ∩ Icc (1 - ε) (1 + ε) := fun h => hl h.1
        rw [indicator_of_notMem hl, indicator_of_notMem h3, zero_mul, mul_zero]
    simp only [h1]
    rw [integral_const_mul, integral_indicator (hJ.measurableSet.inter measurableSet_Icc), norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hf.osc k J hJ)
  split := (size_C3 (E := E) hf).split hf.ρ0.le ⟨hf.meas.indicator measurableSet_Icc, hf.int.indicator measurableSet_Icc⟩
    (fun l hl => indicator_of_notMem hl _)
    (by
      have : ProperSpace E := FiniteDimensional.proper ℝ E
      exact measurableSet_le (measurable_fst.fst.dist measurable_snd.fst)
        ((measurable_fst.snd.add measurable_snd.snd).div_const 2))
    (fun φ ⟨c, k, J, _, hJ, h⟩ => by rw [h]; exact ((measurable_wave k).const_mul c).indicator hJ.measurableSet)
    (fun φ ⟨c, k, J, hc, _, h⟩ l => by
      rw [h]
      by_cases hl : l ∈ J
      · rw [indicator_of_mem hl, norm_mul, norm_wave, mul_one]; exact hc
      · rw [indicator_of_notMem hl, norm_zero]; exact zero_le_one)

end Sizes

/-! ## 23. A bound beyond the critical activity: bodies at fixed positions -/

section Pairs

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {o : 𝒳 → 𝒳 → Prop}

/-- The product of `1 - o` over all pairs of bodies. -/
noncomputable def pairs (o : 𝒳 → 𝒳 → Prop) : ∀ {n : ℕ}, (Fin n → 𝒳) → ℝ
  | 0, _ => 1
  | _ + 1, X => (∏ i, ex o 1 (X (Fin.succ i)) (X 0)) * pairs o fun i => X (Fin.succ i)

lemma ex_one_of {Y X : 𝒳} (h : o Y X) : ex o 1 Y X = 0 := by rw [ex, ov_of h]; ring
lemma ex_one_of_not {Y X : 𝒳} (h : ¬ o Y X) : ex o 1 Y X = 1 := by rw [ex, ov_of_not h]; ring

open Classical in
/-- It is one if no two bodies overlap, and zero otherwise. -/
lemma pairs_eq (hs : ∀ x y, o x y → o y x) : ∀ {n : ℕ} (X : Fin n → 𝒳), pairs o X = if Compat o X then 1 else 0 := by
  intro n
  induction n with
  | zero => intro X; rw [pairs, ite_eq_left]; exact fun i => i.elim0
  | succ n ih =>
    intro X
    have h1 : Compat o X ↔ (∀ i : Fin n, ¬ o (X 0) (X i.succ)) ∧ Compat o fun i : Fin n => X i.succ := by
      have h2 := compat_insertNth hs 0 (X 0) fun i : Fin n => X i.succ
      have h3 : (Fin.cons (X 0) fun i : Fin n => X i.succ : Fin (n + 1) → 𝒳) = X := Fin.cons_self_tail X
      rwa [Fin.insertNth_zero', h3] at h2
    rw [pairs, ih]
    by_cases h3 : ∀ i : Fin n, ¬ o (X 0) (X i.succ)
    · have h4 : ∏ i : Fin n, ex o 1 (X i.succ) (X 0) = 1 :=
        Finset.prod_eq_one fun i _ => ex_one_of_not fun h => h3 i (hs _ _ h)
      rw [h4, one_mul]
      by_cases h5 : Compat o fun i : Fin n => X i.succ
      · rw [ite_eq_left h5, ite_eq_left (h1.2 ⟨h3, h5⟩)]
      · rw [ite_eq_right h5, ite_eq_right fun h => h5 (h1.1 h).2]
    · rw [ite_eq_right fun h => h3 (h1.1 h).1]
      push Not at h3
      obtain ⟨i, hi⟩ := h3
      have h4 : ∏ i : Fin n, ex o 1 (X i.succ) (X 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ex_one_of (hs _ _ hi))
      rw [h4, zero_mul]

lemma measurable_pairs (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) {n : ℕ} :
    Measurable fun X : Fin n → 𝒳 => pairs o X := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine (Finset.measurable_fun_prod _ fun i _ => measurable_const.sub (measurable_const.mul
      (measurable_ov ho (measurable_pi_apply _) (measurable_pi_apply _)))).mul
        (ih.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _))

lemma pairs_nonneg {n : ℕ} (X : Fin n → 𝒳) : 0 ≤ pairs o X := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (Finset.prod_nonneg fun i _ => ex_nonneg zero_le_one le_rfl _ _) (ih _)

lemma pairs_le_one {n : ℕ} (X : Fin n → 𝒳) : pairs o X ≤ 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact mul_le_one_aux (Finset.prod_le_one₀ (fun i _ => ex_nonneg zero_le_one le_rfl _ _)
      fun i _ => ex_le_one zero_le_one _ _) (pairs_nonneg _) (ih _)

end Pairs

section Fixed

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G : ℝ} {n : ℕ}

/-- A list of bodies of full strength in `Λ` that keep a distance of `1 - ε` from each other. -/
structure Sep (Λ : Set E) (ε : ℝ) (sk : List (E × ℝ)) : Prop where
  mem : ∀ m ∈ sk, m.1 ∈ Λ
  full : ∀ m ∈ sk, m.2 = 1
  sep : sk.Pairwise fun m m' => 1 - ε ≤ dist m.1 m'.1

lemma Sep.adm {Λ : Set E} {sk : List (E × ℝ)} (h : Sep Λ ε sk) : Adm Λ ε sk :=
  ⟨h.mem, fun m hm => by rw [h.full m hm]; exact zero_le_one, fun m hm => (h.full m hm).le,
    fun m hm => h.full m (List.mem_of_mem_tail hm), h.sep.sublist (List.tail_sublist _)⟩

open Classical in
/-- **The factor `B_k`** of a body at `x` in the presence of bodies at `y`: `B` if one of them is near, and `1` if not.
It is zero if one of them is so close that the bodies overlap for all labels. -/
noncomputable def Bk (ε B : ℝ) (x : E) (y : Fin n → E) : ℝ :=
  if ∃ i, dist (y i) x < 1 - ε then 0 else if ∃ i, Near ε (y i) x then B else 1

/-- The product of the factors of all bodies. -/
noncomputable def Bprod (ε B : ℝ) : ∀ {n : ℕ}, (Fin n → E) → ℝ
  | 0, _ => 1
  | _ + 1, x => Bk ε B (x 0) (fun i => x (Fin.succ i)) * Bprod ε B fun i => x (Fin.succ i)

lemma Bk_nonneg {B : ℝ} (hB : 0 ≤ B) (x : E) (y : Fin n → E) : 0 ≤ Bk ε B x y := by
  classical
  rw [Bk]; split_ifs
  · exact le_rfl
  · exact hB
  · exact zero_le_one

lemma Bprod_nonneg {B : ℝ} (hB : 0 ≤ B) (x : Fin n → E) : 0 ≤ Bprod ε B x := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (Bk_nonneg hB _ _) (ih _)

/-- The factors vanish unless the positions keep the distance `1 - ε`. -/
lemma Bprod_sep {B : ℝ} {Λ : Set E} {x : Fin n → E} (h : Bprod ε B x ≠ 0) (hx : ∀ i, x i ∈ Λ) :
    Sep Λ ε (List.ofFn fun i => (x i, (1 : ℝ))) := by
  classical
  induction n with
  | zero => simp only [List.ofFn_zero]; exact ⟨by simp, by simp, by simp⟩
  | succ n ih =>
    rw [Bprod] at h
    have h1 := ih (right_ne_zero_of_mul h) fun i => hx i.succ
    have h2 : ¬ ∃ i : Fin n, dist (x i.succ) (x 0) < 1 - ε := fun h3 =>
      left_ne_zero_of_mul h (by rw [Bk]; exact ite_eq_left h3)
    push Not at h2
    rw [List.ofFn_succ]
    refine ⟨fun m hm => ?_, fun m hm => ?_, List.pairwise_cons.2 ⟨fun m hm => ?_, h1.sep⟩⟩
    · rcases List.mem_cons.1 hm with h3 | h3
      · rw [h3]; exact hx 0
      · exact h1.mem m h3
    · rcases List.mem_cons.1 hm with h3 | h3
      · rw [h3]
      · exact h1.full m h3
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
      rw [dist_comm]; exact h2 i

/-- The integral of a test function. -/
lemma int_state_le (hM : M.Hyp ν ρ κ₀ ε G) {t q : ℝ} (hρt : ρ ≤ t) (hq : 1 ≤ q) {b : Body E P}
    (hb : Fine M ν ρ κ₀ b) : ‖∫ p, b.φ p * lden M.f₁ b.u p ∂(lμ ν b.u)‖ ≤ bw M κ₀ t q b := by
  cases hu : b.u with
  | none =>
    rw [bw_none hu, mul_comm t]
    exact ((hb.good hu).int_le hM).trans (mul_le_mul_of_nonneg_left hρt (zero_le_one.trans (one_le_cst hM.κ1 _)))
  | some p =>
    rw [bw_some hu]
    have h2 := norm_integral_le_of_norm_le_const (μ := Measure.dirac p) (C := 1)
      (f := fun p' => b.φ p' * lden M.f₁ (some p) p') (Eventually.of_forall fun p' => by
        simp only [lden, mul_one]; exact hb.norm p')
    exact (by simpa [lμ] using h2 : ‖∫ p', b.φ p' * lden M.f₁ (some p) p' ∂(lμ ν (some p))‖ ≤ 1).trans hq

/-- **Bodies at fixed positions**: the integral `J_N` of the product of all `1 - o` over the labels. -/
noncomputable def JN (M : Model E P) (ν : Measure P) (b : Fin n → Body E P) : ℂ :=
  Jl ν M.f₁ b fun γ => ((pairs M.o fun i => ((b i).x, γ i) : ℝ) : ℂ)

lemma ker_pairs (ho : MeasurableSet {p : (E × P) × (E × P) | M.o p.1 p.2}) (x : Fin n → E) :
    Ker fun γ : Fin n → P => ((pairs M.o fun i => (x i, γ i) : ℝ) : ℂ) := by
  refine ⟨Complex.measurable_ofReal.comp ((measurable_pairs ho).comp
    (measurable_pi_iff.2 fun i => measurable_const.prodMk (measurable_pi_apply i))), 1, fun γ => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pairs_nonneg _)]
  exact pairs_le_one _

lemma JN_zero (b : Fin 0 → Body E P) : JN M ν b = 1 := by
  simp only [JN, Jl, pairs, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Complex.ofReal_one]
  rw [integral_const, measureReal_def, Measure.pi_univ]
  simp

/-- **The recursion from `N - 1` to `N` bodies.** For all states the integral over the labels of `n` bodies of full
strength at fixed positions is at most the product of the weights `B_k 𝗏(u_k)`. The step is `insert_le` for the product of
the function for the other bodies and the integral for the new body alone. -/
theorem JN_le (hM : M.Hyp ν ρ κ₀ ε G) {t q : ℝ} (ht : 0 < t) (hq : 1 ≤ q) (hqρ : q * ρ ≤ t) :
    ∀ {n : ℕ} (b : Fin n → Body E P), (∀ i, Fine M ν ρ κ₀ (b i)) → (∀ i, (b i).s = 1) →
      ‖JN M ν b‖ ≤ Bprod ε (κ₀ * Bt E κ₀ G) (fun i => (b i).x) * ∏ i, bw M κ₀ t q (b i) := by
  classical
  have hκ := hM.κ1
  have hκ0 : 0 ≤ κ₀ := zero_le_one.trans hκ
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hρt : ρ ≤ t := (le_mul_of_one_le_left hM.ρ0 hq).trans hqρ
  have ho := hM.meas_o
  have hC1 := one_le_Cn hM
  have hBt := one_le_Bt (E := E) hM
  set B := κ₀ * Bt E κ₀ G with hB
  have hB0 : 0 ≤ B := mul_nonneg hκ0 (zero_le_one.trans hBt)
  intro n
  induction n with
  | zero => intro b _ _; rw [JN_zero, norm_one]; simp [Bprod]
  | succ n ih =>
    intro b hb hs
    set x : Fin (n + 1) → E := fun i => (b i).x with hx
    set Q := Bprod ε B fun i : Fin n => x i.succ with hQ
    have hQ0 : 0 ≤ Q := Bprod_nonneg hB0 _
    set pos : Fin (n + 1) → E × ℝ := fun i => (x i, 1) with hpos
    have hbp : ∀ j, (b j).pos = pos j := fun j => by rw [Body.pos, hs j]
    set W : (Fin (n + 1) → P) → ℂ := fun γ => ((pairs M.o fun i : Fin n => (x i.succ, γ i.succ) : ℝ) : ℂ) with hW
    have hWk : Ker W := by
      obtain ⟨h1, C, h2⟩ := ker_pairs (n := n) ho fun i => x i.succ
      exact ⟨h1.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _), C, fun γ => h2 _⟩
    have hprod : ∀ b' : Fin (n + 1) → Body E P, 0 ≤ ∏ i, bw M κ₀ t q (b' i) := fun b' =>
      Finset.prod_nonneg fun _ _ => (bw_pos hκ ht hq0 _).le
    -- the product of the function for the other bodies and the integral for the new body alone
    have h1 : ∀ b' : Fin (n + 1) → Body E P, (∀ j, Fine M ν ρ κ₀ (b' j)) → (∀ j, (b' j).pos = pos j) →
        ‖Jl ν M.f₁ b' W‖ ≤ Q * ∏ i, bw M κ₀ t q (b' i) := by
      intro b' hb' hp'
      have hx' : ∀ j, (b' j).x = x j := fun j => congrArg Prod.fst (hp' j)
      have hs' : ∀ j, (b' j).s = 1 := fun j => congrArg Prod.snd (hp' j)
      have h2 : Jl ν M.f₁ b' W = (∫ p, (b' 0).φ p * lden M.f₁ (b' 0).u p ∂(lμ ν (b' 0).u)) *
          JN M ν fun i : Fin n => b' i.succ := by
        rw [Jl_split hM.act₁ (fun j => (hb' j).ok) 0 hWk, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        beta_reduce
        congr 1
        simp only [Fin.succAbove_zero, hW, JN, Fin.insertNth_zero', Fin.cons_succ, hx']
      rw [h2, norm_mul, Fin.prod_univ_succ]
      have h3 := ih (fun i => b' i.succ) (fun i => hb' _) fun i => hs' _
      have h4 : (fun i : Fin n => (b' i.succ).x) = fun i => x i.succ := funext fun i => hx' _
      rw [h4] at h3
      calc _ ≤ bw M κ₀ t q (b' 0) * (Q * ∏ i : Fin n, bw M κ₀ t q (b' i.succ)) :=
            mul_le_mul (int_state_le hM hρt hq (hb' 0)) h3 (norm_nonneg _) (bw_pos hκ ht hq0 _).le
        _ = _ := by ring
    set h : Fin (n + 1) → Bool := fun _ => false with hh
    have h5 : JN M ν b = Jl ν M.f₁ b fun γ => facs M.o h pos 0 (Finset.univ.erase 0) γ * W γ := by
      rw [JN]
      congr 1
      funext γ
      rw [facs, prod_erase_zero, pairs]
      push_cast
      simp only [fac, hh, hpos, hW, Bool.false_eq_true, ite_false]
      rfl
    rw [Bprod, ← hQ, h5]
    by_cases h6 : ∃ i : Fin n, dist (x i.succ) (x 0) < 1 - ε
    · -- two bodies overlap for all labels
      obtain ⟨i, hi⟩ := h6
      have h7 : Jl ν M.f₁ b (fun γ => facs M.o h pos 0 (Finset.univ.erase 0) γ * W γ) = 0 := by
        rw [Jl_congr_main hM hb (W' := fun _ => 0 * 0) fun γ hγ => ?_, Jl_const_mul, zero_mul]
        rw [facs, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩), zero_mul, zero_mul]
        have h8 : ex M.o 1 (x i.succ, γ i.succ) (x 0, γ 0) = 0 := ex_one_of (hM.core _ (hγ _) _ (hγ _) _ _ hi)
        simp only [fac, hh, hpos, Bool.false_eq_true, ite_false, h8, Complex.ofReal_zero]
      rw [h7, norm_zero]
      exact mul_nonneg (mul_nonneg (Bk_nonneg hB0 _ _) hQ0) (hprod b)
    -- only the near bodies matter
    set A := (Finset.univ.erase (0 : Fin (n + 1))).filter fun j => Near ε (pos j).1 (pos 0).1 with hA
    have h7 : Jl ν M.f₁ b (fun γ => facs M.o h pos 0 (Finset.univ.erase 0) γ * W γ) =
        Jl ν M.f₁ b fun γ => facs M.o h pos 0 A γ * W γ := by
      refine Jl_congr_main hM hb fun γ hγ => ?_
      rw [facs, ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase 0) fun j => Near ε (pos j).1 (pos 0).1,
        facs]
      have h8 : ∏ j ∈ (Finset.univ.erase (0 : Fin (n + 1))).filter (fun j => ¬ Near ε (pos j).1 (pos 0).1),
          ((fac M.o (h j) (pos j).2 ((pos j).1, γ j) ((pos 0).1, γ 0) : ℝ) : ℂ) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        obtain ⟨h9, h10⟩ := Finset.mem_filter.1 hj
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Finset.ne_of_mem_erase h9)
        have h11 : ¬ M.o (x i.succ, γ i.succ) (x 0, γ 0) := fun h12 =>
          h10 ⟨not_lt.1 fun h13 => h6 ⟨i, h13⟩, hM.shell _ (hγ _) _ (hγ _) _ _ h12⟩
        simp only [fac, hh, hpos, Bool.false_eq_true, ite_false, ex_one_of_not h11, Complex.ofReal_one]
      rw [h8, mul_one]
    rw [h7]
    by_cases h8 : ∃ i : Fin n, Near ε (x i.succ) (x 0)
    · -- the overlap factors are inserted
      have h9 : Bk ε B (x 0) (fun i : Fin n => x i.succ) = B := by rw [Bk, ite_eq_right h6, ite_eq_left h8]
      rw [h9]
      by_cases hQz : Q = 0
      · have h10 := insert_le hM ht hq0 hqρ h hWk hQ0 h1 (A := A) (fun i hi =>
          ⟨Finset.ne_of_mem_erase (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩) hb hbp
        rw [hQz, zero_mul, mul_zero] at h10
        rw [hQz, mul_zero, zero_mul]; exact h10
      have h10 : A.card ≤ 4 ^ dm E + 1 := by
        have h11 := (Bprod_sep (Λ := univ) hQz fun _ => mem_univ _).adm.nn_le hM.ε0 hM.ε1 (x 0)
        rw [List.map_ofFn, nn_ofFn] at h11
        refine le_of_eq_of_le ?_ h11
        have h12 : ∀ F : Fin (n + 1) → ℕ, ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), F j = ∑ i : Fin n, F i.succ :=
          fun F => by rw [Fin.univ_succ, Finset.erase_cons, Finset.sum_map]; rfl
        rw [hA, Finset.card_filter, h12, Finset.card_filter]
        rfl
      refine (insert_le hM ht hq0 hqρ h hWk hQ0 h1 (A := A) (fun i hi =>
        ⟨Finset.ne_of_mem_erase (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩) hb hbp).trans ?_
      calc _ ≤ κ₀ * Bt E κ₀ G * (Q * ∏ i, bw M κ₀ t q (b i)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Cn_pow_le hM h10) hκ0)
              (mul_nonneg hQ0 (hprod b))
        _ = _ := by rw [hB]; ring
    · -- no near body
      have h9 : Bk ε B (x 0) (fun i : Fin n => x i.succ) = 1 := by rw [Bk, ite_eq_right h6, ite_eq_right h8]
      have h10 : A = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun j hj h11 => ?_
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Finset.ne_of_mem_erase hj)
        exact h8 ⟨i, h11⟩
      rw [h9, h10, one_mul]
      simp only [facs, Finset.prod_empty, one_mul]
      exact h1 b hb hbp

end Fixed

/-! ### Integration over the positions -/

section Positions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] {Λ : Set E} {ε : ℝ} {n : ℕ}

lemma measurable_Bk (B : ℝ) : Measurable fun q : E × (Fin n → E) => Bk ε B q.1 q.2 := by
  classical
  have h0 : ∀ i : Fin n, Measurable fun q : E × (Fin n → E) => dist (q.2 i) q.1 := fun i =>
    ((measurable_pi_apply i).comp measurable_snd).dist measurable_fst
  have h1 : MeasurableSet {q : E × (Fin n → E) | ∃ i, dist (q.2 i) q.1 < 1 - ε} := by
    have h2 : {q : E × (Fin n → E) | ∃ i, dist (q.2 i) q.1 < 1 - ε} = ⋃ i, {q | dist (q.2 i) q.1 < 1 - ε} := by
      ext q; simp
    rw [h2]; exact MeasurableSet.iUnion fun i => measurableSet_lt (h0 i) measurable_const
  have h3 : MeasurableSet {q : E × (Fin n → E) | ∃ i, Near ε (q.2 i) q.1} := by
    have h2 : {q : E × (Fin n → E) | ∃ i, Near ε (q.2 i) q.1} =
        ⋃ i, ({q | 1 - ε ≤ dist (q.2 i) q.1} ∩ {q | dist (q.2 i) q.1 ≤ 1 + ε}) := by ext q; simp [Near]
    rw [h2]
    exact MeasurableSet.iUnion fun i => (measurableSet_le measurable_const (h0 i)).inter
      (measurableSet_le (h0 i) measurable_const)
  exact Measurable.ite h1 measurable_const (Measurable.ite h3 measurable_const measurable_const)

lemma measurable_Bprod (B : ℝ) : ∀ {n : ℕ}, Measurable fun x : Fin n → E => Bprod ε B x := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable fun x : Fin (n + 1) → E => fun i : Fin n => x i.succ :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    exact ((measurable_Bk B).comp ((measurable_pi_apply (0 : Fin (n + 1))).prodMk h1)).mul (ih.comp h1)

lemma Bprod_le {B : ℝ} (hB : 1 ≤ B) (x : Fin n → E) : Bprod ε B x ≤ B ^ n := by
  classical
  induction n with
  | zero => simp [Bprod]
  | succ n ih =>
    rw [Bprod, pow_succ']
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    refine mul_le_mul ?_ (ih _) (Bprod_nonneg hB0 _) hB0
    rw [Bk]; split_ifs
    · exact hB0
    · exact le_rfl
    · exact hB

/-- The product of the indicator functions of the region. -/
noncomputable def indP (Λ : Set E) (x : Fin n → E) : ℝ := ∏ i, Λ.indicator (fun _ => (1 : ℝ)) (x i)

lemma indP_nonneg (x : Fin n → E) : 0 ≤ indP Λ x :=
  Finset.prod_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

lemma indP_mem {x : Fin n → E} (h : indP Λ x ≠ 0) (i : Fin n) : x i ∈ Λ := by
  by_contra h1
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem h1 _))

lemma integrable_positions (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) {B : ℝ} (hB : 1 ≤ B) :
    Integrable (fun x : Fin n → E => indP Λ x * Bprod ε B x) (Measure.pi fun _ => volume) := by
  have j1 : Integrable (Λ.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hΛ).2 (integrableOn_const hΛb.measure_lt_top.ne)
  have h1 : Integrable (fun x : Fin n → E => indP Λ x) (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod (f := fun _ : Fin n => Λ.indicator fun _ => (1 : ℝ)) fun _ => j1
  refine Integrable.mono' (h1.mul_const (B ^ n)) (h1.aestronglyMeasurable.mul
    (measurable_Bprod B).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  have h2 := Bprod_nonneg (ε := ε) (zero_le_one.trans hB) x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (indP_nonneg x) h2)]
  exact mul_le_mul_of_nonneg_left (Bprod_le hB x) (indP_nonneg x)

/-- **The integral over the positions.** The integral of `B_N` over the position of the last body is at most
`|Λ| + B N c ε`, where `N` bounds the number of bodies for which the region has room. -/
theorem integral_positions (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) {B : ℝ} (hB : 1 ≤ B) (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1 / 2) {N : ℝ} (hN : ∀ sk, Sep Λ ε sk → (sk.length : ℝ) ≤ N) : ∀ n : ℕ,
      ∫ x : Fin n → E, indP Λ x * Bprod ε B x ∂(Measure.pi fun _ => volume) ≤
        (volume.real Λ + B * (N * (cs E * ε))) ^ n := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hN0 : 0 ≤ N := by have := hN [] ⟨by simp, by simp, by simp⟩; simpa using this
  have hcs := mul_nonneg (cs_nonneg (E := E)) h0
  set c := volume.real Λ + B * (N * (cs E * ε)) with hc
  have hc0 : 0 ≤ c := by positivity
  have j1 : Integrable (Λ.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hΛ).2 (integrableOn_const hΛb.measure_lt_top.ne)
  intro n
  induction n with
  | zero =>
    simp only [indP, Bprod, Finset.univ_eq_empty, Finset.prod_empty, one_mul, pow_zero]
    rw [integral_const, measureReal_def, Measure.pi_univ]
    simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure E)) 0).symm
    have h2 := integrable_positions (n := n + 1) (ε := ε) hΛ hΛb hB
    have h3 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h2
    refine le_of_eq_of_le ((hmp.integral_comp' _).symm.trans (integral_prod_symm _ h3)) ?_
    -- the integral over the last position
    have h4 : ∀ y : Fin n → E, ∫ x : E, ((fun x : Fin (n + 1) → E => indP Λ x * Bprod ε B x) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm) (x, y) =
          indP Λ y * Bprod ε B y * ∫ x : E, Λ.indicator (fun _ => (1 : ℝ)) x * Bk ε B x y := by
      intro y
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show indP Λ (Fin.insertNth (α := fun _ => E) 0 x y) * Bprod ε B (Fin.insertNth (α := fun _ => E) 0 x y) = _
      rw [indP, Fin.prod_univ_succ, Bprod]
      simp only [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ, indP]
      ring
    have h5 : ∀ y : Fin n → E, indP Λ y * Bprod ε B y * ∫ x : E, Λ.indicator (fun _ => (1 : ℝ)) x * Bk ε B x y ≤
        indP Λ y * Bprod ε B y * c := by
      intro y
      have hy0 : 0 ≤ indP Λ y * Bprod ε B y := mul_nonneg (indP_nonneg y) (Bprod_nonneg hB0 y)
      by_cases hy : indP Λ y * Bprod ε B y = 0
      · rw [hy, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ hy0
      have h6 := hN _ (Bprod_sep (right_ne_zero_of_mul hy) (indP_mem (left_ne_zero_of_mul hy)))
      rw [List.length_ofFn] at h6
      set S : Set E := {x' : E | ∃ x ∈ List.ofFn y, Near ε x x'} with hS
      obtain ⟨h7, h8⟩ := volume_near_list (E := E) h0 h1 (List.ofFn y)
      rw [List.length_ofFn] at h8
      have hSm : MeasurableSet S := by
        have h9 : S = ⋃ i, {x' | Near ε (y i) x'} := by ext x'; simp [hS]
        rw [h9]; exact MeasurableSet.iUnion fun i => measurableSet_near ε _
      have j2 : Integrable (S.indicator fun _ => (1 : ℝ)) := (integrable_indicator_iff hSm).2 (integrableOn_const h7)
      have h10 : ∫ x : E, Λ.indicator (fun _ => (1 : ℝ)) x * Bk ε B x y ≤
          ∫ x : E, (Λ.indicator (fun _ => (1 : ℝ)) x + B * S.indicator (fun _ => (1 : ℝ)) x) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (indicator_nonneg
          (fun _ _ => zero_le_one) _) (Bk_nonneg hB0 x y)) (j1.add (j2.const_mul B)) (Eventually.of_forall fun x => ?_)
        beta_reduce
        have h11 : 0 ≤ S.indicator (fun _ => (1 : ℝ)) x := indicator_nonneg (fun _ _ => zero_le_one) _
        by_cases hx : x ∈ Λ
        · rw [indicator_of_mem hx, one_mul]
          classical
          rw [Bk]
          split_ifs with h12 h13
          · positivity
          · obtain ⟨i, hi⟩ := h13
            have h14 : x ∈ S := ⟨y i, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩
            rw [indicator_of_mem h14]; linarith
          · have := mul_nonneg hB0 h11; linarith
        · rw [indicator_of_notMem hx, zero_mul]; positivity
      refine h10.trans ?_
      rw [integral_add j1 (j2.const_mul B), integral_const_mul, integral_indicator hΛ, integral_indicator hSm,
        integral_const, integral_const, measureReal_restrict_apply_univ, measureReal_restrict_apply_univ, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one, hc]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (h8.trans ?_) hB0)
      exact mul_le_mul_of_nonneg_right h6 hcs
    have h6 := integrable_positions (n := n) (ε := ε) hΛ hΛb hB
    calc _ ≤ ∫ y : Fin n → E, indP Λ y * Bprod ε B y * c ∂(Measure.pi fun _ => volume) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) (h6.mul_const c)
            (Eventually.of_forall fun y => (h4 y).le.trans (h5 y))
          exact (mul_nonneg (mul_nonneg (indP_nonneg y) (Bprod_nonneg hB0 y)) (integral_nonneg fun x =>
            mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (Bk_nonneg hB0 x y))).trans_eq (h4 y).symm
      _ = (∫ y : Fin n → E, indP Λ y * Bprod ε B y ∂(Measure.pi fun _ => volume)) * c := integral_mul_const _ _
      _ ≤ c ^ n * c := mul_le_mul_of_nonneg_right ih hc0
      _ = c ^ (n + 1) := (pow_succ c n).symm

end Positions

/-! ### The labels that are not main labels, and the sum over the number of bodies -/

section Upper

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G : ℝ} {Λ : Set E} {z : ℂ} {n : ℕ}

/-- The price of a body with a fixed label that is not a main label: a factor `κ₀` for every main body that it can
touch. -/
noncomputable def wU (M : Model E P) (κ₀ : ℝ) (p : P) : ℝ := Real.exp ((5 ^ dm E * gr M p + 1) * Real.log κ₀)

/-- The price of a list of such bodies. -/
noncomputable def WS (M : Model E P) (κ₀ : ℝ) (S : List ((E × P) × ℝ)) : ℝ := (S.map fun c => wU M κ₀ c.1.2).prod

lemma one_le_wU (hM : M.Hyp ν ρ κ₀ ε G) (p : P) : 1 ≤ wU M κ₀ p :=
  Real.one_le_exp (mul_nonneg (by have := gr_nonneg hM p; positivity) (Real.log_nonneg hM.κ1))

lemma WS_cons (c : (E × P) × ℝ) (S : List ((E × P) × ℝ)) : WS M κ₀ (c :: S) = wU M κ₀ c.1.2 * WS M κ₀ S := by
  simp [WS]

lemma one_le_WS (hM : M.Hyp ν ρ κ₀ ε G) (S : List ((E × P) × ℝ)) : 1 ≤ WS M κ₀ S := by
  induction S with
  | nil => simp [WS]
  | cons c S ih =>
    rw [WS_cons]
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul (one_le_wU hM _) ih zero_le_one (zero_le_one.trans (one_le_wU hM _))

lemma pow_ng_le (hM : M.Hyp ν ρ κ₀ ε G) {sk : List (E × ℝ)} (hA : Adm Λ ε sk) (x' : E) (p : P) :
    κ₀ ^ ng (M.rad p + 1) x' (sk.map Prod.fst) ≤ wU M κ₀ p := by
  have hκ0 : 0 < κ₀ := zero_lt_one.trans_le hM.κ1
  have h1 := ng_le hM hA x' p
  generalize ng (M.rad p + 1) x' (sk.map Prod.fst) = n at h1 ⊢
  have h2 : κ₀ ^ n = Real.exp ((n : ℝ) * Real.log κ₀) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hκ0, Real.rpow_natCast]
  rw [h2]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hM.κ1))

/-- A main body in the presence of bodies `S` with fixed labels: its state is a test function. -/
noncomputable def bSt (M : Model E P) (S : List ((E × P) × ℝ)) (x : E) : Body E P :=
  ⟨x, 1, none, fun p => ((sig M.o S (x, p) : ℝ) : ℂ)⟩

/-- **By (C4)** the factor of a new body in the presence of the bodies with fixed labels is a good test function. -/
lemma good_sig' (hM : M.Hyp ν ρ κ₀ ε G) {S : List ((E × P) × ℝ)} (hS : Frn M S) (x' : E) :
    Good M ν ρ κ₀ fun p' => ((sig M.o S (x', p') : ℝ) : ℂ) := by
  have hsym : ∀ Y X : E × P, ov M.o Y X = ov M.o X Y := by
    classical
    intro Y X
    by_cases h : M.o Y X
    · rw [ov_of h, ov_of (hM.symm _ _ h)]
    · rw [ov_of_not h, ov_of_not fun h' => h (hM.symm _ _ h')]
  induction S with
  | nil =>
    have h1 : (fun p' : P => ((sig M.o ([] : List ((E × P) × ℝ)) (x', p') : ℝ) : ℂ)) = fun _ => 1 := by
      funext p'; simp [sig]
    rw [h1]; exact good_one hM
  | cons c S ih =>
    have h1 := (ih fun d hd => hS d (List.mem_cons_of_mem _ hd)).mul_ex hM (hS c List.mem_cons_self).1.1
      (hS c List.mem_cons_self).1.2 x' (hS c List.mem_cons_self).2
    have h2 : (fun p' => ((sig M.o (c :: S) (x', p') : ℝ) : ℂ)) =
        fun p' => ((sig M.o S (x', p') : ℝ) : ℂ) * ((ex M.o c.2 (x', p') c.1 : ℝ) : ℂ) := by
      funext p'
      simp only [sig, List.map_cons, List.prod_cons, ex, hsym c.1]
      push_cast; ring
    rw [h2]; exact h1

lemma fine_bSt (hM : M.Hyp ν ρ κ₀ ε G) {S : List ((E × P) × ℝ)} (hS : Frn M S) (x : E) : Fine M ν ρ κ₀ (bSt M S x) :=
  fine_int zero_le_one le_rfl (good_sig' hM hS x)

lemma ng_ofFn (R : ℝ) (x' : E) : ∀ {n : ℕ} (x : Fin n → E), ng R x' (List.ofFn x) = by
    classical exact (Finset.univ.filter fun i => dist (x i) x' ≤ R).card := by
  classical
  intro n
  induction n with
  | zero => intro x; simp [ng]
  | succ n ih =>
    intro x
    rw [List.ofFn_succ, Fin.card_filter_univ_succ, ← ih, ng, ng]
    split_ifs with h
    · exact List.countP_cons_of_pos (by simpa using h)
    · exact List.countP_cons_of_neg (by simpa using h)

/-- **A body of size `l` changes the states of the main bodies only that it can touch**, and each of these weights
grows at most by the factor `κ₀`. -/
lemma prod_bSt_le (hM : M.Hyp ν ρ κ₀ ε G) (hρ : 0 < ρ) {S : List ((E × P) × ℝ)} {x : Fin n → E}
    (hA : Adm Λ ε (List.ofFn fun i => (x i, (1 : ℝ)))) :
    ∏ i, bw M κ₀ ρ 1 (bSt M S (x i)) ≤ WS M κ₀ S * ρ ^ n := by
  classical
  have hκ := hM.κ1
  have hκ0 : 0 ≤ κ₀ := zero_le_one.trans hκ
  have hb : ∀ (S : List ((E × P) × ℝ)) i, 0 ≤ bw M κ₀ ρ 1 (bSt M S (x i)) := fun S i => (bw_pos hκ hρ one_pos _).le
  induction S with
  | nil =>
    have h1 : ∀ i, bw M κ₀ ρ 1 (bSt M [] (x i)) = ρ := fun i => by
      have h2 : Plain M (bSt M [] (x i)).φ := ⟨1, by simp, fun p _ => by simp [bSt, sig]⟩
      rw [bw_none rfl, cst_of_plain h2, mul_one]
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, WS, List.map_nil, List.prod_nil, one_mul]
    exact le_rfl
  | cons c S ih =>
    set T : Fin n → Prop := fun i => dist (x i) c.1.1 ≤ M.rad c.1.2 + 1 with hT
    have h1 : ∀ i, bw M κ₀ ρ 1 (bSt M (c :: S) (x i)) ≤ (if T i then κ₀ else 1) * bw M κ₀ ρ 1 (bSt M S (x i)) := by
      intro i
      split_ifs with h2
      · exact bw_change hκ hρ one_pos rfl
      · rw [one_mul]
        have h3 : bSt M (c :: S) (x i) = (bSt M S (x i)).mul fun p => ((ex M.o c.2 c.1 (x i, p) : ℝ) : ℂ) := by
          simp only [bSt, Body.mul, sig, List.map_cons, List.prod_cons]
          congr 1; funext p; push_cast; ring
        rw [h3]
        refine bw_change_const hκ hρ (c := 1) (by simp) fun p hp => ?_
        have h4 : ov M.o c.1 (x i, p) = 0 := ov_of_not fun h5 => h2 (by
          have h6 := hM.range c.1.1 c.1.2 (x i) p h5
          have := hM.rad_main p hp
          show dist (x i) c.1.1 ≤ M.rad c.1.2 + 1
          rw [dist_comm]; linarith)
        rw [ex, h4]; simp
    have h2 : ∏ i, (if T i then κ₀ else 1) = κ₀ ^ ng (M.rad c.1.2 + 1) c.1.1 ((List.ofFn fun i => (x i, (1 : ℝ))).map
        Prod.fst) := by
      rw [List.map_ofFn, ng_ofFn, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
      rfl
    calc _ ≤ ∏ i, ((if T i then κ₀ else 1) * bw M κ₀ ρ 1 (bSt M S (x i))) :=
          Finset.prod_le_prod₀ (fun i _ => hb _ i) fun i _ => h1 i
      _ = κ₀ ^ ng (M.rad c.1.2 + 1) c.1.1 ((List.ofFn fun i => (x i, (1 : ℝ))).map Prod.fst) *
          ∏ i, bw M κ₀ ρ 1 (bSt M S (x i)) := by rw [Finset.prod_mul_distrib, h2]
      _ ≤ wU M κ₀ c.1.2 * (WS M κ₀ S * ρ ^ n) := mul_le_mul (pow_ng_le hM hA _ _) ih
          (Finset.prod_nonneg fun i _ => hb _ i) (zero_le_one.trans (one_le_wU hM _))
      _ = _ := by rw [WS_cons]; ring

/-- The activity of the main bodies, and the one of the others. -/
noncomputable def H1 (M : Model E P) (Λ : Set E) (z : ℂ) : E × P → ℂ := fun X => z * (ind Λ X.1 * M.f₁ X.2)
noncomputable def H2 (M : Model E P) (Λ : Set E) (z : ℂ) : E × P → ℂ := fun X => z * (ind Λ X.1 * M.f₂ X.2)

lemma act_H1 (hM : M.Hyp ν ρ κ₀ ε G) (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) (z : ℂ) :
    Act (volume.prod ν) (H1 M Λ z) :=
  ⟨(((measurable_ind hΛ).comp measurable_fst).mul (hM.act₁.meas.comp measurable_snd)).const_mul z,
    ((integrable_ind hΛ hΛb).mul_prod hM.act₁.int).const_mul z⟩

lemma act_H2 (hM : M.Hyp ν ρ κ₀ ε G) (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) (z : ℂ) :
    Act (volume.prod ν) (H2 M Λ z) :=
  ⟨(((measurable_ind hΛ).comp measurable_fst).mul (hM.act₂.meas.comp measurable_snd)).const_mul z,
    ((integrable_ind hΛ hΛb).mul_prod hM.act₂.int).const_mul z⟩

/-- **The main bodies**, with the bodies `S` fixed: first the labels are integrated, then the positions. -/
theorem cfg_main_le (hM : M.Hyp ν ρ κ₀ ε G) (hρ : 0 < ρ) (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ)
    (hz : ‖z‖ ≤ 1) {N : ℝ} (hN : ∀ sk, Sep Λ ε sk → (sk.length : ℝ) ≤ N) {S : List ((E × P) × ℝ)} (hS : Frn M S)
    (n : ℕ) : ‖cfg (volume.prod ν) M.o (gasA M.o (H1 M Λ z) S) n‖ ≤
      WS M κ₀ S * (ρ * (volume.real Λ + κ₀ * Bt E κ₀ G * (N * (cs E * ε)))) ^ n := by
  classical
  have ho := hM.meas_o
  set B := κ₀ * Bt E κ₀ G with hB
  have hB1 : 1 ≤ B := by
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ B := mul_le_mul hM.κ1 (one_le_Bt (E := E) hM) zero_le_one (zero_le_one.trans hM.κ1)
  have hW0 : 0 ≤ WS M κ₀ S := zero_le_one.trans (one_le_WS hM S)
  have hH := act_gasA ho (act_H1 hM hΛ hΛb z) hS.st
  have hmp := (measurePreserving_arrowProdEquivProdArrow E P (Fin n) (fun _ => (volume : Measure E)) fun _ => ν).symm
  have h1 := integrable_wt ho hH.meas hH.int n
  have h2 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h1
  have h3 : cfg (volume.prod ν) M.o (gasA M.o (H1 M Λ z) S) n = ∫ x : Fin n → E, ∫ γ : Fin n → P,
      wt M.o (gasA M.o (H1 M Λ z) S) (fun i => (x i, γ i)) ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => volume) :=
    (hmp.integral_comp' _).symm.trans (integral_prod _ h2)
  -- the integral over the labels at fixed positions
  have h4 : ∀ x : Fin n → E, ∫ γ : Fin n → P, wt M.o (gasA M.o (H1 M Λ z) S) (fun i => (x i, γ i))
      ∂(Measure.pi fun _ => ν) = (∏ i, z * ind Λ (x i)) * JN M ν fun i => bSt M S (x i) := by
    intro x
    rw [JN, Jl, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
    beta_reduce
    have h5 : wt M.o (gasA M.o (H1 M Λ z) S) (fun i => (x i, γ i)) =
        (∏ i, gasA M.o (H1 M Λ z) S (x i, γ i)) * ((pairs M.o fun i => (x i, γ i) : ℝ) : ℂ) := by
      rw [wt, pairs_eq hM.symm]; split_ifs <;> simp
    rw [h5, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gasA_eq, H1]
    show z * (ind Λ (x i) * M.f₁ (γ i)) * ((sig M.o S (x i, γ i) : ℝ) : ℂ) =
      z * ind Λ (x i) * (((sig M.o S (x i, γ i) : ℝ) : ℂ) * M.f₁ (γ i))
    ring
  have h5 : ∀ x : Fin n → E, ‖(∏ i, z * ind Λ (x i)) * JN M ν fun i => bSt M S (x i)‖ ≤
      WS M κ₀ S * ρ ^ n * (indP Λ x * Bprod ε B x) := by
    intro x
    have h6 : ‖∏ i, z * ind Λ (x i)‖ ≤ indP Λ x := by
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [norm_mul, ind, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg
        (fun _ _ => zero_le_one) _)]
      exact mul_le_of_le_one_left (indicator_nonneg (fun _ _ => zero_le_one) _) hz
    have h7 := JN_le hM (t := ρ) (q := 1) hρ le_rfl (by rw [one_mul]) (fun i => bSt M S (x i)) (fun i => fine_bSt hM hS _)
      fun _ => rfl
    have hB0 := Bprod_nonneg (ε := ε) (zero_le_one.trans hB1) x
    rw [norm_mul]
    by_cases h8 : indP Λ x * Bprod ε B x = 0
    · rw [h8, mul_zero]
      rcases mul_eq_zero.1 h8 with h9 | h9
      · rw [h9] at h6
        rw [le_antisymm h6 (norm_nonneg _), zero_mul]
      · have h10 : Bprod ε B (fun i => (bSt M S (x i)).x) = 0 := h9
        rw [h10, zero_mul] at h7
        rw [le_antisymm h7 (norm_nonneg _), mul_zero]
    have h9 := (Bprod_sep (right_ne_zero_of_mul h8) (indP_mem (left_ne_zero_of_mul h8))).adm
    calc _ ≤ indP Λ x * (Bprod ε B x * (WS M κ₀ S * ρ ^ n)) :=
          mul_le_mul h6 (h7.trans (mul_le_mul_of_nonneg_left (prod_bSt_le hM hρ h9) hB0)) (norm_nonneg _) (indP_nonneg x)
      _ = _ := by ring
  rw [h3]
  simp only [h4]
  refine (norm_integral_le_of_norm_le ((integrable_positions (ε := ε) hΛ hΛb hB1).const_mul _)
    (Eventually.of_forall h5)).trans ?_
  rw [integral_const_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_positions hΛ hΛb hB1 hM.ε0 hM.εh hN n) (by positivity)

/-- The integral of a power over the strength. -/
lemma integral_unit_pow (a c : ℝ) (k : ℕ) : Integrable (fun s : ℝ => (a + s * c) ^ k) unitInt ∧
    ((k : ℝ) + 1) * (c * ∫ s, (a + s * c) ^ k ∂unitInt) = (a + c) ^ (k + 1) - a ^ (k + 1) := by
  have hc : Continuous fun s : ℝ => ((k : ℝ) + 1) * (c * (a + s * c) ^ k) := by fun_prop
  have hc' : Continuous fun s : ℝ => (a + s * c) ^ k := by fun_prop
  have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (a + s * c) ^ (k + 1))
      (((k : ℝ) + 1) * (c * (a + s * c) ^ k)) s := by
    intro s _
    have h2 := (((hasDerivAt_id s).mul_const c).const_add a).pow (k + 1)
    refine h2.congr_deriv ?_
    simp; ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at h2
  refine ⟨((hc'.intervalIntegrable 0 1).1), ?_⟩
  rw [← integral_const_mul, ← integral_const_mul, unitInt, h2]
  simp

/-- **The bodies with other labels are fixed first**: every one of them costs `|Λ| ∫ |f₂| κ₀^(M (1 + l)^d)`. -/
theorem cfg_le (hM : M.Hyp ν ρ κ₀ ε G) (hρ : 0 < ρ) (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ)
    (hz : ‖z‖ ≤ 1) {N : ℝ} (hN : ∀ sk, Sep Λ ε sk → (sk.length : ℝ) ≤ N)
    (hP : Integrable (fun p => ‖M.f₂ p‖ * wU M κ₀ p) ν) : ∀ (k : ℕ) {S : List ((E × P) × ℝ)}, Frn M S →
      ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ‖cfg (volume.prod ν) M.o (gasA M.o (fun X => H1 M Λ z X + s * H2 M Λ z X) S) k‖ ≤
          WS M κ₀ S * (ρ * (volume.real Λ + κ₀ * Bt E κ₀ G * (N * (cs E * ε))) +
            s * (volume.real Λ * ∫ p, ‖M.f₂ p‖ * wU M κ₀ p ∂ν)) ^ k := by
  have ho := hM.meas_o
  have hκ0 : 0 ≤ κ₀ := zero_le_one.trans hM.κ1
  have hN0 : 0 ≤ N := by have := hN [] ⟨by simp, by simp, by simp⟩; simpa using this
  have hcs := mul_nonneg (cs_nonneg (E := E)) hM.ε0
  have hBt := zero_le_one.trans (one_le_Bt (E := E) hM)
  set a := ρ * (volume.real Λ + κ₀ * Bt E κ₀ G * (N * (cs E * ε))) with ha
  have ha0 : 0 ≤ a := by positivity
  set I := ∫ p, ‖M.f₂ p‖ * wU M κ₀ p ∂ν with hI
  have hw0 : ∀ p, 0 ≤ wU M κ₀ p := fun p => zero_le_one.trans (one_le_wU hM p)
  have hI0 : 0 ≤ I := integral_nonneg fun p => mul_nonneg (norm_nonneg _) (hw0 p)
  set bb := volume.real Λ * I with hbb
  have hb0 : 0 ≤ bb := by positivity
  have j1 : Integrable (Λ.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hΛ).2 (integrableOn_const hΛb.measure_lt_top.ne)
  have i1 := act_H1 hM hΛ hΛb z
  have i2 := act_H2 hM hΛ hΛb z
  intro k
  induction k with
  | zero =>
    intro S _ s _
    rw [cfg_zero, norm_one, pow_zero, mul_one]; exact one_le_WS hM S
  | succ k ih =>
    intro S hS s hs
    have hW0 : 0 ≤ WS M κ₀ S := zero_le_one.trans (one_le_WS hM S)
    have g1 := act_gasA ho i1 hS.st
    have g2 : Act (volume.prod ν) fun X => (s : ℂ) * gasA M.o (H2 M Λ z) S X := by
      have := act_gasA ho i2 hS.st
      exact ⟨this.meas.const_mul _, this.int.const_mul _⟩
    have h1 := cfg_add_sub (μ := (volume : Measure E).prod ν) ho hM.symm g1 g2 k
    have h2 : (fun X => gasA M.o (H1 M Λ z) S X + (s : ℂ) * gasA M.o (H2 M Λ z) S X) =
        gasA M.o (fun X => H1 M Λ z X + s * H2 M Λ z X) S := by
      funext X; rw [gasA_eq, gasA_eq, gasA_eq]; ring
    rw [h2] at h1
    have h3 : ∀ q : ℝ × (E × P), hard M.o q.2 (fun X => gasA M.o (H1 M Λ z) S X +
        (q.1 : ℂ) * ((s : ℂ) * gasA M.o (H2 M Λ z) S X)) =
          gasA M.o (fun X => H1 M Λ z X + ((q.1 * s : ℝ) : ℂ) * H2 M Λ z X) ((q.2, 1) :: S) := by
      intro q
      rw [hard_eq]
      funext X
      rw [gasA]; beta_reduce
      rw [gasA_eq, gasA_eq, gasA_eq]; push_cast; ring
    simp only [h3] at h1
    have h4 := cfg_main_le hM hρ hΛ hΛb hz hN hS (k + 1)
    obtain ⟨j2, h5⟩ := integral_unit_pow a (s * bb) k
    -- the integral over the new body
    have h6 : ‖∫ q : ℝ × (E × P), (s : ℂ) * gasA M.o (H2 M Λ z) S q.2 * cfg (volume.prod ν) M.o
        (gasA M.o (fun X => H1 M Λ z X + ((q.1 * s : ℝ) : ℂ) * H2 M Λ z X) ((q.2, 1) :: S)) k
          ∂(unitInt.prod (volume.prod ν))‖ ≤ WS M κ₀ S * (s * bb * ∫ s', (a + s' * (s * bb)) ^ k ∂unitInt) := by
      refine (norm_integral_le_of_norm_le (g := fun q : ℝ × (E × P) => (WS M κ₀ S * s * (a + q.1 * (s * bb)) ^ k) *
        (Λ.indicator (fun _ => (1 : ℝ)) q.2.1 * (‖M.f₂ q.2.2‖ * wU M κ₀ q.2.2)))
        ((j2.const_mul (WS M κ₀ S * s)).mul_prod (j1.mul_prod hP)) ?_).trans (le_of_eq ?_)
      · filter_upwards [ae_unit_prod] with q hq
        have hi0 : 0 ≤ Λ.indicator (fun _ => (1 : ℝ)) q.2.1 := indicator_nonneg (fun _ _ => zero_le_one) _
        have hs0 := hs.1
        have hq0 := hq.1.le
        have hpw : 0 ≤ (a + q.1 * (s * bb)) ^ k := by positivity
        have hwq := hw0 q.2.2
        by_cases hmn : q.2.2 ∈ M.main
        · have h7 : gasA M.o (H2 M Λ z) S q.2 = 0 := by rw [gasA_eq, H2, hM.supp₂ _ hmn]; ring
          rw [h7, mul_zero, zero_mul, norm_zero]; positivity
        have h7 : ‖gasA M.o (H2 M Λ z) S q.2‖ ≤ Λ.indicator (fun _ => (1 : ℝ)) q.2.1 * ‖M.f₂ q.2.2‖ := by
          refine (norm_gasA_le (M := M) hS.st q.2).trans ?_
          rw [H2, norm_mul, norm_mul, ind, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hi0]
          exact mul_le_of_le_one_left (by positivity) hz
        have h8 := ih (hS.cons zero_le_one le_rfl hmn) (s := q.1 * s)
          ⟨mul_nonneg hq0 hs.1, mul_le_one_aux hq.2 hs.1 hs.2⟩
        rw [WS_cons, mul_assoc q.1] at h8
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
        calc _ ≤ s * (Λ.indicator (fun _ => (1 : ℝ)) q.2.1 * ‖M.f₂ q.2.2‖) *
              (wU M κ₀ q.2.2 * WS M κ₀ S * (a + q.1 * (s * bb)) ^ k) := by gcongr
          _ = _ := by ring
      · rw [integral_prod_mul (fun s' : ℝ => WS M κ₀ S * s * (a + s' * (s * bb)) ^ k) (fun X : E × P =>
          Λ.indicator (fun _ => (1 : ℝ)) X.1 * (‖M.f₂ X.2‖ * wU M κ₀ X.2)), integral_const_mul,
          integral_prod_mul (fun x : E => Λ.indicator (fun _ => (1 : ℝ)) x) (fun p => ‖M.f₂ p‖ * wU M κ₀ p),
          integral_indicator hΛ, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one, hbb]
        ring
    have h7 : cfg (volume.prod ν) M.o (gasA M.o (fun X => H1 M Λ z X + s * H2 M Λ z X) S) (k + 1) =
        cfg (volume.prod ν) M.o (gasA M.o (H1 M Λ z) S) (k + 1) + ((k : ℂ) + 1) *
          ∫ q : ℝ × (E × P), (s : ℂ) * gasA M.o (H2 M Λ z) S q.2 * cfg (volume.prod ν) M.o
            (gasA M.o (fun X => H1 M Λ z X + ((q.1 * s : ℝ) : ℂ) * H2 M Λ z X) ((q.2, 1) :: S)) k
              ∂(unitInt.prod (volume.prod ν)) := by linear_combination h1
    have h8 : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      have : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; ring
    rw [h7]
    calc _ ≤ WS M κ₀ S * a ^ (k + 1) +
          ((k : ℝ) + 1) * (WS M κ₀ S * (s * bb * ∫ s', (a + s' * (s * bb)) ^ k ∂unitInt)) := by
          refine (norm_add_le _ _).trans (add_le_add h4 ?_)
          rw [norm_mul, h8]
          exact mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = WS M κ₀ S * (a ^ (k + 1) + ((k : ℝ) + 1) * (s * bb * ∫ s', (a + s' * (s * bb)) ^ k ∂unitInt)) := by ring
      _ = _ := by rw [h5]; ring

/-- **The sum over the number of bodies** for a region with room for at most `N` bodies. -/
theorem ZZ_le (hM : M.Hyp ν ρ κ₀ ε G) (hρ : 0 < ρ) (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ)
    (hz : ‖z‖ ≤ 1) {N : ℝ} (hN : ∀ sk, Sep Λ ε sk → (sk.length : ℝ) ≤ N)
    (hP : Integrable (fun p => ‖M.f₂ p‖ * wU M κ₀ p) ν) :
    ‖ZZ M ν Λ z‖ ≤ Real.exp (ρ * (volume.real Λ + κ₀ * Bt E κ₀ G * (N * (cs E * ε))) +
      volume.real Λ * ∫ p, ‖M.f₂ p‖ * wU M κ₀ p ∂ν) := by
  set c := ρ * (volume.real Λ + κ₀ * Bt E κ₀ G * (N * (cs E * ε))) +
    volume.real Λ * ∫ p, ‖M.f₂ p‖ * wU M κ₀ p ∂ν with hc
  have h1 : HasSum (fun k : ℕ => c ^ k / (k.factorial : ℝ)) (Real.exp c) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp c
  have h2 : act₀ M Λ z = gasA M.o (fun X => H1 M Λ z X + ((1 : ℝ) : ℂ) * H2 M Λ z X) [] := by
    funext X; rw [gasA, act₀, H1, H2]; push_cast; ring
  refine tsum_of_norm_bounded h1 fun k => ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, h2]
  gcongr
  have h3 := cfg_le hM hρ hΛ hΛb hz hN hP k (S := []) Frn.nil (s := 1) ⟨zero_le_one, le_rfl⟩
  rw [one_mul] at h3
  simpa [WS] using h3

end Upper

/-! ## 24. Zeros near a singular point -/

/-- The function `f` has **more than `N` zeros in `U`**, counted with multiplicity: for a family `s` of more than `N`
points of `U`, not necessarily different, the product of the factors `v - w`, `w ∈ s`, divides `f` in `V`, with an
analytic quotient. The lemma on zeros near a singular point is `LatticeTheorem.many_zeros`. -/
def ManyZeros (f : ℂ → ℂ) (V U : Set ℂ) (N : ℝ) : Prop :=
  ∃ s : Multiset ℂ, N < s.card ∧ (∀ w ∈ s, w ∈ U) ∧
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E V ∧ ∀ v ∈ V, f v = E v * (s.map fun w => v - w).prod

/-! ## 25. Bodies of unit diameter near their critical activity -/

section Pressure

open HardSpheres (rhoInf rhoInf_nonneg SingularPoint)

section Defs

variable (E : Type) [NormedAddCommGroup E] [MeasureSpace E]

/-- **The coefficients of the pressure** of equal bodies `x + K`, where `K - K` is the unit ball of `E`. -/
noncomputable def bE : ℕ → ℝ
  | 0 => 0
  | m + 1 => (-1) ^ m * rhoInf E 1 m / (m + 1)

/-- **The pressure** of equal bodies as a function of their activity. -/
noncomputable def pE (z : ℂ) : ℂ := ∑' n : ℕ, (bE E n : ℂ) * z ^ n

/-- **The critical activity** of equal bodies is `-yc`, where `yc` is the radius of convergence of the pressure. -/
noncomputable def yc : ℝ := sSup {r : ℝ | 0 ≤ r ∧ Summable fun n : ℕ => |bE E n| * r ^ n}

end Defs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [Nontrivial E] in
lemma bE_succ (m : ℕ) : bE E (m + 1) = (-1) ^ m * rhoInf E 1 m / (m + 1) := rfl

lemma abs_bE_succ (m : ℕ) : |bE E (m + 1)| = rhoInf E 1 m / (m + 1) := by
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [bE_succ, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (rhoInf_nonneg one_pos m), abs_of_pos h1]

lemma summable_bE_of_rho {r : ℝ} (hr : 0 ≤ r) (h : Summable fun m => rhoInf E 1 m * r ^ m) :
    Summable fun n => |bE E n| * r ^ n := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h.mul_left r)
  rw [abs_bE_succ, pow_succ]
  have h1 := rhoInf_nonneg (E := E) one_pos m
  have h2 : rhoInf E 1 m / ((m : ℝ) + 1) ≤ rhoInf E 1 m :=
    div_le_self h1 (by linarith [Nat.cast_nonneg (α := ℝ) m])
  calc rhoInf E 1 m / ((m : ℝ) + 1) * (r ^ m * r) ≤ rhoInf E 1 m * (r ^ m * r) := by gcongr
    _ = r * (rhoInf E 1 m * r ^ m) := by ring

lemma summable_rho_of_bE {r r' : ℝ} (hr' : 0 ≤ r') (hrr' : r' < r) (h : Summable fun n => |bE E n| * r ^ n) :
    Summable fun m => rhoInf E 1 m * r' ^ m := by
  have hr : 0 < r := hr'.trans_lt hrr'
  rw [← summable_nat_add_iff 1] at h
  set q := r' / r with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hr).2 hrr'
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (rhoInf_nonneg one_pos m) (pow_nonneg hr' m))
    (fun m => ?_) (h.mul_left (1 / (1 - q) / r))
  have h1 : ((m : ℝ) + 1) * q ^ m ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ (by linarith)]
    have h2 : ((m : ℝ) + 1) * q ^ m ≤ ∑ k ∈ Finset.range (m + 1), q ^ k := by
      calc ((m : ℝ) + 1) * q ^ m = ∑ _k ∈ Finset.range (m + 1), q ^ m := by simp
        _ ≤ ∑ k ∈ Finset.range (m + 1), q ^ k := Finset.sum_le_sum fun k hk =>
            pow_le_pow_of_le_one hq0 hq1.le (by rw [Finset.mem_range] at hk; omega)
    have h3 := mul_neg_geom_sum q (m + 1)
    have h4 : 0 ≤ q ^ (m + 1) := pow_nonneg hq0 _
    calc ((m : ℝ) + 1) * q ^ m * (1 - q) ≤ (∑ k ∈ Finset.range (m + 1), q ^ k) * (1 - q) := by
          gcongr
      _ ≤ 1 := by rw [mul_comm, h3]; linarith
  have h5 : r' ^ m = q ^ m * r ^ m := by rw [hq, div_pow, div_mul_cancel₀ _ (pow_ne_zero m hr.ne')]
  have h6 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h7 := rhoInf_nonneg (E := E) one_pos m
  rw [abs_bE_succ, h5]
  calc rhoInf E 1 m * (q ^ m * r ^ m) =
        (((m : ℝ) + 1) * q ^ m) * (rhoInf E 1 m / ((m : ℝ) + 1) * r ^ m) := by field_simp
    _ ≤ 1 / (1 - q) * (rhoInf E 1 m / ((m : ℝ) + 1) * r ^ m) := by gcongr
    _ = 1 / (1 - q) / r * (rhoInf E 1 m / ((m : ℝ) + 1) * r ^ (m + 1)) := by
        rw [pow_succ]; field_simp

omit [Nontrivial E] in
lemma halfBall_pos : 0 < volume.real (ball (0 : E) (1 / 2)) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne

lemma le_of_mem_radii {r : ℝ} (h : Summable fun n => |bE E n| * r ^ n) :
    r ≤ 1 / volume.real (ball (0 : E) (1 / 2)) := by
  have hs := halfBall_pos (E := E)
  refine le_of_forall_lt_imp_le_of_dense fun r' hr' => ?_
  rcases le_or_gt r' 0 with h0 | h0
  · exact h0.trans (by positivity)
  · have h1 : Summable fun m : ℕ => (volume.real (ball (0 : E) (1 / 2)) * r') ^ m := by
      refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (summable_rho_of_bE h0.le hr' h)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (HardSpheres.pow_le_rhoInf one_pos m) (pow_nonneg h0.le m)
    have h2 := summable_geometric_iff_norm_lt_one.1 h1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
    rw [le_div_iff₀ hs, mul_comm]; exact h2.le

lemma bddAbove_radii : BddAbove {r : ℝ | 0 ≤ r ∧ Summable fun n : ℕ => |bE E n| * r ^ n} :=
  ⟨_, fun _ hr => le_of_mem_radii hr.2⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [Nontrivial E] in
lemma zero_mem_radii : (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ Summable fun n : ℕ => |bE E n| * r ^ n} := by
  refine ⟨le_rfl, summable_of_ne_finset_zero (s := {0}) fun n hn => ?_⟩
  rw [Finset.mem_singleton] at hn
  rw [zero_pow hn, mul_zero]

/-- **The critical activity is not zero**: `yc ≥ 1 / (e v)`, where `v` is the volume of the unit ball. -/
theorem le_yc : 1 / (Real.exp 1 * volume.real (closedBall (0 : E) 1)) ≤ yc E := by
  have hv : 0 < volume.real (closedBall (0 : E) 1) := HardSpheres.exclusionVolume_pos one_pos
  have h0 : 0 ≤ yc E := Real.sSup_nonneg fun r hr => hr.1
  refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
  rcases le_or_gt t 0 with h1 | h1
  · exact h1.trans h0
  · exact le_csSup bddAbove_radii
      ⟨h1.le, summable_bE_of_rho h1.le (HardSpheres.summable_rhoInf_of_lt one_pos h1.le ht)⟩

lemma yc_pos : 0 < yc E := by
  have hv : 0 < volume.real (closedBall (0 : E) 1) := HardSpheres.exclusionVolume_pos one_pos
  exact lt_of_lt_of_le (by positivity) le_yc

/-- **The critical activity is finite**: `yc ≤ 1 / s`, where `s` is the volume of the ball of unit diameter. -/
theorem yc_le : yc E ≤ 1 / volume.real (ball (0 : E) (1 / 2)) :=
  csSup_le ⟨0, zero_mem_radii⟩ fun _ hr => le_of_mem_radii hr.2

/-- Below the critical activity. -/
lemma below_of_lt {t : ℝ} (ht : 0 ≤ t) (h : t < yc E) : Below E t := by
  obtain ⟨r, hr, hxr⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_radii⟩ h
  obtain ⟨r', h1, h2⟩ := exists_between hxr
  exact ⟨r', h1, summable_rho_of_bE (ht.trans h1.le) h2 hr.2⟩

lemma summable_bE_of_lt {r : ℝ} (hr : 0 ≤ r) (h : r < yc E) : Summable fun n => |bE E n| * r ^ n := by
  obtain ⟨r', h1, h2⟩ := below_of_lt hr h
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_bE_of_rho (hr.trans h1.le) h2)
  gcongr

lemma not_summable_bE {r : ℝ} (h : yc E < r) : ¬ Summable fun n => |bE E n| * r ^ n := fun h1 =>
  absurd (le_csSup bddAbove_radii ⟨yc_pos.le.trans h.le, h1⟩) (not_le.2 h)

lemma hasSum_pE {z : ℂ} (hz : ‖z‖ < yc E) : HasSum (fun n : ℕ => (bE E n : ℂ) * z ^ n) (pE E z) := by
  refine Summable.hasSum (Summable.of_norm ?_)
  refine (summable_bE_of_lt (norm_nonneg z) hz).congr fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

/-- **The pressure is analytic for `|z| < yc`.** -/
theorem pE_analytic : AnalyticOnNhd ℂ (pE E) (ball 0 (yc E)) := by
  intro z hz
  obtain ⟨r, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hz)
  have hr : 0 < r := (norm_nonneg z).trans_lt h1
  have h := (HardSpheres.hasFPowerSeriesOnBall_of_series hr
    ((summable_bE_of_lt hr.le h2).congr fun n => by rw [Complex.norm_real, Real.norm_eq_abs])
    fun z hz => hasSum_pE (hz.trans h2)).analyticOnNhd
  rw [eball_ofReal] at h
  exact h z (mem_ball_zero_iff.2 h1)

/-- With `z = -t` the series of `-p` has nonnegative coefficients. -/
lemma bE_mul_neg_pow (n : ℕ) (t : ℂ) : (bE E n : ℂ) * (-t) ^ n = -((|bE E n| : ℝ) * t ^ n) := by
  cases n with
  | zero => simp [bE]
  | succ m =>
    rw [abs_bE_succ, bE_succ, neg_pow t]
    have h : ((-1 : ℂ) ^ m) * (-1) ^ (m + 1) = -1 := by
      rw [← pow_add, show m + (m + 1) = 2 * m + 1 by ring, pow_succ, pow_mul]; norm_num
    push_cast
    linear_combination ((rhoInf E 1 m : ℂ) / (m + 1) * t ^ (m + 1)) * h

/-- **The first singularity of the pressure lies on the negative axis** (Groeneveld, Pringsheim): `-p(-z)` has no
analytic continuation to a neighbourhood of `z = yc`. -/
theorem pE_singular : SingularPoint (fun z => -pE E (-z)) (ball 0 (yc E)) ((yc E : ℝ) : ℂ) := by
  have hf : ∀ z : ℂ, ‖z‖ < yc E → HasSum (fun n : ℕ => ((|bE E n| : ℝ) : ℂ) * z ^ n) (-pE E (-z)) := by
    intro z hz
    have h := (hasSum_pE (E := E) (z := -z) (by rwa [norm_neg])).neg
    refine h.congr_fun fun n => ?_
    rw [bE_mul_neg_pow, neg_neg]
  exact HardSpheres.pringsheim (fun n => abs_nonneg (bE E n)) yc_pos
    (fun r hr hrR => summable_bE_of_lt hr hrR) (fun r hr => not_summable_bE hr) hf

/-- `g(v) = -p(-yc e^(-v))`: minus the pressure in the local coordinate at the critical activity. -/
noncomputable def gE (E : Type) [NormedAddCommGroup E] [MeasureSpace E] (v : ℂ) : ℂ :=
  -pE E (-(yc E : ℂ) * Complex.exp (-v))

/-- `g` is analytic for `Re v > 0`, and `v = 0` is a singular point, because `-yc` is a singular point of the pressure. -/
lemma gE_facts : DifferentiableOn ℂ (gE E) {v | 0 < v.re} ∧ LatticeTheorem.SingularPoint (gE E) {v | 0 < v.re} 0 := by
  have hp : DifferentiableOn ℂ (fun z => -pE E (-z)) (ball 0 (yc E)) := by
    intro z hz
    have h1 : -z ∈ ball (0 : ℂ) (yc E) := by simpa using hz
    have h2 := (pE_analytic _ h1).differentiableAt
    exact (h2.comp z differentiableAt_id.neg).neg.differentiableWithinAt
  have hs : LatticeTheorem.SingularPoint (fun z => -pE E (-z)) (ball 0 (yc E)) ((yc E : ℝ) : ℂ) := pE_singular
  have h2 : (fun v => -pE E (-(((yc E : ℝ) : ℂ) * Complex.exp (-v)))) = gE E := by
    funext v; rw [gE, neg_mul]
  rw [← h2]
  exact ⟨LatticeTheorem.differentiableOn_local_exp yc_pos hp, hs.local_exp yc_pos⟩

end Pressure

/-! ### Large regions -/

section VanHove

open HardSpheres (rhoInf rhoInf_nonneg logXi insertion rho)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **The boundary layer** of the width `n`: all points whose distance from the region and from its complement is
below `n`. -/
def layer (Λ : Set E) (n : ℝ) : Set E := thickening n Λ ∩ thickening n Λᶜ

lemma layer_mono (Λ : Set E) {n n' : ℝ} (h : n ≤ n') : layer Λ n ⊆ layer Λ n' :=
  inter_subset_inter (thickening_mono h _) (thickening_mono h _)

lemma volume_layer_ne_top {Λ : Set E} (hΛ : Bornology.IsBounded Λ) (n : ℝ) : volume (layer Λ n) ≠ ∞ :=
  measure_ne_top_of_subset inter_subset_left (hΛ.thickening.measure_lt_top).ne

/-- **Large regions in the sense of van Hove.** A statement holds for all large regions if there are a width `n`
and a number `η > 0` such that it holds for all bounded measurable regions `Λ` of positive volume whose
boundary layer of the width `n` has at most the volume `η |Λ|`. -/
def vanHove (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] : Filter (Set E) where
  sets := {S | ∃ n : ℝ, ∃ η > 0, ∀ Λ : Set E, MeasurableSet Λ → Bornology.IsBounded Λ → 0 < volume.real Λ →
    volume.real (layer Λ n) ≤ η * volume.real Λ → Λ ∈ S}
  univ_sets := ⟨0, 1, one_pos, fun _ _ _ _ _ => mem_univ _⟩
  sets_of_superset := fun {_ _} ⟨n, η, hη, h⟩ hST => ⟨n, η, hη, fun Λ h1 h2 h3 h4 => hST (h Λ h1 h2 h3 h4)⟩
  inter_sets := fun {_ _} ⟨n, η, hη, h⟩ ⟨n', η', hη', h'⟩ => ⟨max n n', min η η', lt_min hη hη',
    fun Λ h1 h2 h3 h4 => ⟨h Λ h1 h2 h3 ((measureReal_mono (layer_mono Λ (le_max_left _ _))
      (volume_layer_ne_top h2 _)).trans (h4.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h3.le))),
      h' Λ h1 h2 h3 ((measureReal_mono (layer_mono Λ (le_max_right _ _))
        (volume_layer_ne_top h2 _)).trans (h4.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h3.le)))⟩⟩

lemma eventually_vanHove {p : Set E → Prop} : (∀ᶠ Λ in vanHove E, p Λ) ↔ ∃ n : ℝ, ∃ η > 0, ∀ Λ : Set E,
    MeasurableSet Λ → Bornology.IsBounded Λ → 0 < volume.real Λ → volume.real (layer Λ n) ≤ η * volume.real Λ →
      p Λ := Iff.rfl

lemma vanHove_region : ∀ᶠ Λ in vanHove E, MeasurableSet Λ ∧ Bornology.IsBounded Λ ∧ 0 < volume.real Λ :=
  eventually_vanHove.2 ⟨0, 1, one_pos, fun _ h1 h2 h3 _ => ⟨h1, h2, h3⟩⟩

lemma vanHove_layer (n : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Λ in vanHove E, volume.real (layer Λ n) ≤ η * volume.real Λ :=
  eventually_vanHove.2 ⟨n, η, hη, fun _ _ _ _ h => h⟩

lemma thickening_subset (Λ : Set E) {n : ℝ} (hn : 0 < n) : thickening n Λ ⊆ Λ ∪ layer Λ n := fun x hx => by
  by_cases h : x ∈ Λ
  · exact Or.inl h
  · exact Or.inr ⟨hx, self_subset_thickening hn _ h⟩

/-- **Room in a region**: if the boundary layer of the width one has at most the volume of the region, the number of
bodies of nearly unit diameter is at most of the order of the volume. -/
lemma room_le {Λ : Set E} (hb : Bornology.IsBounded Λ) (h2 : volume.real (layer Λ 1) ≤ volume.real Λ) {ε : ℝ}
    (hε : ε ≤ 1 / 2) {sk : List (E × ℝ)} (h : Sep Λ ε sk) :
    (sk.length : ℝ) ≤ 2 * 4 ^ dm E / vb E * volume.real Λ := by
  classical
  have hv := vb_pos (E := E)
  set l := sk.map Prod.fst with hl
  have hp : l.Pairwise fun x y => 1 / 2 ≤ dist x y :=
    List.pairwise_map.2 (h.sep.imp fun {a b} h2 => by linarith)
  have hnd : l.Nodup := hp.imp fun {x y} h1 hxy => by rw [hxy, dist_self] at h1; norm_num at h1
  have hsym : Std.Symm fun x y : E => 1 / 2 ≤ dist x y := ⟨fun a b h => by rwa [dist_comm]⟩
  have hlen : (sk.length : ℝ) = (l.toFinset.card : ℝ) := by
    rw [List.toFinset_card_of_nodup hnd, hl, List.length_map]
  have h4 : volume.real (⋃ x ∈ l.toFinset, ball x (1 / 4)) = l.toFinset.card * ((1 / 4) ^ dm E * vb E) := by
    rw [measureReal_biUnion_finset (fun x hx y hy hxy => ball_disjoint_ball (by
      have := hp.forall (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hy) hxy; linarith))
      (fun x _ => measurableSet_ball) (fun x _ => measure_ball_lt_top.ne)]
    rw [Finset.sum_congr rfl fun x _ => volume_real_ball x (by norm_num : (0 : ℝ) < 1 / 4), Finset.sum_const,
      nsmul_eq_mul]
  have h5 : (⋃ x ∈ l.toFinset, ball x (1 / 4)) ⊆ Λ ∪ layer Λ 1 := by
    refine iUnion₂_subset fun x hx y hy => thickening_subset Λ one_pos (mem_thickening_iff.2 ⟨x, ?_, ?_⟩)
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact h.mem m hm
    · linarith [mem_ball.1 hy]
  have h6 : volume.real (⋃ x ∈ l.toFinset, ball x (1 / 4)) ≤ 2 * volume.real Λ := by
    refine (measureReal_mono h5 (measure_union_ne_top hb.measure_lt_top.ne (volume_layer_ne_top hb 1))).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    linarith
  rw [h4] at h6
  have h7 : (4 : ℝ) ^ dm E * (1 / 4) ^ dm E = 1 := by rw [← mul_pow]; norm_num
  rw [hlen]
  have h8 : 0 < (1 / 4 : ℝ) ^ dm E * vb E := by positivity
  refine le_of_mul_le_mul_right (h6.trans (le_of_eq ?_)) h8
  calc 2 * volume.real Λ = 2 * volume.real Λ * ((4 : ℝ) ^ dm E * (1 / 4) ^ dm E) := by rw [h7, mul_one]
    _ = _ := by field_simp

variable [Nontrivial E]

lemma coeff_insertion_le {Λ : Set E} (hΛ : MeasurableSet Λ) (hb : Bornology.IsBounded Λ) (m : ℕ) :
    PowerSeries.coeff m (insertion 1 Λ Λ) ≤ volume.real Λ * rhoInf E 1 m := by
  have hv := hb.measure_lt_top (μ := (volume : Measure E)).ne
  rw [HardSpheres.coeff_insertion]
  have h1 : ∫ y in Λ, PowerSeries.coeff m (rho 1 Λ (closedBall y 1)) ≤ ∫ _y in Λ, rhoInf E 1 m :=
    integral_mono (HardSpheres.integrableOn_coeff_rho hΛ hv hv m) (integrableOn_const hv)
      fun y => HardSpheres.coeff_rho_le_rhoInf one_pos hΛ hb y m
  simpa using h1

/-- **The thermodynamic limit of the coefficients.** -/
lemma tendsto_insertion (m : ℕ) : Tendsto (fun Λ : Set E => PowerSeries.coeff m (insertion 1 Λ Λ) / volume.real Λ)
    (vanHove E) (𝓝 (rhoInf E 1 m)) := by
  set R₀ := rhoInf E 1 m with hR₀
  have hR0 : 0 ≤ R₀ := rhoInf_nonneg one_pos m
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · filter_upwards [vanHove_region] with Λ h1
      exact ha0.trans_le (div_nonneg (HardSpheres.coeff_insertion_nonneg one_pos h1.1 h1.2.1.measure_lt_top.ne _ m)
        h1.2.2.le)
    set δ := (R₀ - a) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hRδ : 0 ≤ R₀ - δ := by rw [hδ]; linarith
    obtain ⟨n, hn⟩ := HardSpheres.rhoInf_approx (E := E) one_pos m hδ0
    filter_upwards [vanHove_region, vanHove_layer (E := E) (n + 1) (η := δ / (2 * (R₀ + 1))) (by positivity)]
      with Λ h1 h2
    obtain ⟨hΛ, hb, h3⟩ := h1
    have hv := hb.measure_lt_top (μ := (volume : Measure E)).ne
    set I : Set E := Λ \ thickening (n + 1) Λᶜ with hI
    have hIm : MeasurableSet I := hΛ.diff isOpen_thickening.measurableSet
    have hIΛ : I ⊆ Λ := sdiff_subset
    have hin : ∀ y ∈ I, ball y (n : ℝ) ⊆ Λ := fun y hy x hx => by
      by_contra h
      refine hy.2 (mem_thickening_iff.2 ⟨x, h, ?_⟩)
      rw [dist_comm]; linarith [mem_ball.1 hx]
    have hIv : volume.real Λ - volume.real (layer Λ (n + 1)) ≤ volume.real I := by
      have h4 : Λ ⊆ I ∪ layer Λ (n + 1) := fun x hx => by
        by_cases h : x ∈ thickening (n + 1) Λᶜ
        · exact Or.inr ⟨self_subset_thickening (by positivity) _ hx, h⟩
        · exact Or.inl ⟨hx, h⟩
      have h5 := (measureReal_mono h4 (measure_union_ne_top (measure_ne_top_of_subset hIΛ hv)
        (volume_layer_ne_top hb _))).trans (measureReal_union_le _ _)
      linarith
    have hint := HardSpheres.integrableOn_coeff_rho (D := 1) hΛ hv hv m
    have h6 : (R₀ - δ) * volume.real I ≤ PowerSeries.coeff m (insertion 1 Λ Λ) := by
      calc (R₀ - δ) * volume.real I = ∫ _y in I, (R₀ - δ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in I, PowerSeries.coeff m (rho 1 Λ (closedBall y 1)) :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top_of_subset hIΛ hv)) (hint.mono_set hIΛ) hIm
              fun y hy => hn _ hΛ hv y (hin y hy)
        _ ≤ ∫ y in Λ, PowerSeries.coeff m (rho 1 Λ (closedBall y 1)) :=
            setIntegral_mono_set hint (Eventually.of_forall fun y => HardSpheres.coeff_rho_nonneg one_pos hΛ hv
              measurableSet_closedBall isBounded_closedBall m) (Eventually.of_forall hIΛ)
        _ = PowerSeries.coeff m (insertion 1 Λ Λ) := (HardSpheres.coeff_insertion _ _ _ _).symm
    rw [lt_div_iff₀ h3]
    refine lt_of_lt_of_le ?_ h6
    have h7 : (R₀ - δ) * (volume.real Λ - δ / (2 * (R₀ + 1)) * volume.real Λ) ≤ (R₀ - δ) * volume.real I :=
      mul_le_mul_of_nonneg_left (by linarith) hRδ
    refine lt_of_lt_of_le ?_ h7
    have h8 : (R₀ - δ) * (δ / (2 * (R₀ + 1))) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h9 : a = R₀ - δ - δ := by rw [hδ]; ring
    calc a * volume.real Λ < (R₀ - δ - δ / 2) * volume.real Λ :=
          mul_lt_mul_of_pos_right (by rw [h9]; linarith) h3
      _ ≤ (R₀ - δ - (R₀ - δ) * (δ / (2 * (R₀ + 1)))) * volume.real Λ :=
          mul_le_mul_of_nonneg_right (by linarith) h3.le
      _ = _ := by ring
  · filter_upwards [vanHove_region] with Λ h1
    refine lt_of_le_of_lt ?_ hb
    rw [div_le_iff₀ h1.2.2, mul_comm]
    exact coeff_insertion_le h1.1 h1.2.1 m

/-- Below the critical activity the partition function of every region is the exponential of its series. -/
lemma exp_logXi {Λ : Set E} (hΛ : MeasurableSet Λ) (hb : Bornology.IsBounded Λ) {z : ℂ} (hz : ‖z‖ < yc E) :
    Complex.exp (logXi 1 Λ z) = HardSpheres.Xi 1 Λ z := by
  have hv := hb.measure_lt_top (μ := (volume : Measure E)).ne
  obtain ⟨r, h1, h2⟩ := below_of_lt (norm_nonneg z) hz
  have hr : 0 ≤ r := (norm_nonneg z).trans h1.le
  refine HardSpheres.exp_logXi one_pos hΛ hv (r := r) ?_ h1
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (HardSpheres.coeff_insertion_nonneg one_pos hΛ hv _ m)
    (pow_nonneg hr _)) (fun m => ?_) (h2.mul_left (volume.real Λ))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_insertion_le hΛ hb m) (pow_nonneg hr _)

/-- **Existence of the pressure**: below the critical activity the logarithm of the partition function per volume
converges to `p`, uniformly in the activity, for all large regions in the sense of van Hove. -/
theorem logXi_uniform {r : ℝ} (hr : 0 ≤ r) (h : r < yc E) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Λ in vanHove E, ∀ z : ℂ, ‖z‖ ≤ r → ‖logXi 1 Λ z / (volume.real Λ : ℂ) - pE E z‖ ≤ δ := by
  obtain ⟨r', h1, h2⟩ := below_of_lt hr h
  have hr' : 0 ≤ r' := hr.trans h1.le
  set c : Set E → ℕ → ℝ := fun Λ m => PowerSeries.coeff m (insertion 1 Λ Λ) / volume.real Λ with hc
  set R₁ : ℕ → ℝ := fun m => rhoInf E 1 m with hR₁
  have hc0 : ∀ Λ : Set E, MeasurableSet Λ → Bornology.IsBounded Λ → 0 < volume.real Λ → ∀ m, 0 ≤ c Λ m ∧
      c Λ m ≤ R₁ m := fun Λ hΛ hb hV m =>
    ⟨div_nonneg (HardSpheres.coeff_insertion_nonneg one_pos hΛ hb.measure_lt_top.ne _ m) hV.le, by
      simp only [hc]
      rw [div_le_iff₀ hV, mul_comm]
      exact coeff_insertion_le hΛ hb m⟩
  have hR0 : ∀ m, 0 ≤ R₁ m := fun m => rhoInf_nonneg one_pos m
  -- the total error
  have ht : Tendsto (fun Λ : Set E => ∑' m, |c Λ m - R₁ m| * r' ^ (m + 1)) (vanHove E)
      (𝓝 (∑' _m : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun m => r' * (R₁ m * r' ^ m)) (h2.mul_left r')
      (fun m => ?_) ?_
    · have h3 := (tendsto_insertion (E := E) m).sub_const (R₁ m)
      have h4 := (h3.abs).mul_const (r' ^ (m + 1))
      simpa [hR₁] using h4
    · filter_upwards [vanHove_region] with Λ hL m
      obtain ⟨h3, h4⟩ := hc0 Λ hL.1 hL.2.1 hL.2.2 m
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h5 : |c Λ m - R₁ m| ≤ R₁ m := by rw [abs_le]; constructor <;> linarith [hR0 m]
      calc _ ≤ R₁ m * r' ^ (m + 1) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = _ := by rw [pow_succ]; ring
  rw [tsum_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ), vanHove_region] with Λ hL hL0 z hz
  have hc0' := hc0 Λ hL0.1 hL0.2.1 hL0.2.2
  have hz' : ‖z‖ < yc E := hz.trans_lt h
  have hs2 : Summable fun m => R₁ m * r' ^ (m + 1) := (h2.mul_left r').congr fun m => by rw [pow_succ]; ring
  have e1 : logXi 1 Λ z / (volume.real Λ : ℂ) =
      ∑' m : ℕ, ((((-1) ^ m * c Λ m : ℝ) : ℂ)) / (m + 1) * z ^ (m + 1) := by
    rw [logXi, ← tsum_div_const]
    refine tsum_congr fun m => ?_
    simp only [hc]; push_cast; ring
  have e2 : pE E z = ∑' m : ℕ, ((((-1) ^ m * R₁ m : ℝ) : ℂ)) / (m + 1) * z ^ (m + 1) := by
    have h4 := hasSum_pE hz'
    rw [← h4.tsum_eq, h4.summable.tsum_eq_zero_add]
    have h5 : ((bE E 0 : ℝ) : ℂ) = 0 := by simp [bE]
    rw [h5, zero_mul, zero_add]
    refine tsum_congr fun m => ?_
    rw [bE_succ]; simp only [hR₁]; push_cast; ring
  have hterm : ∀ a : ℕ → ℝ, ∀ m, ‖((((-1) ^ m * a m : ℝ) : ℂ)) / (m + 1) * z ^ (m + 1)‖ ≤ |a m| * r' ^ (m + 1) := by
    intro a m
    have h7 : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
      have : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; ring
    rw [norm_mul, norm_div, Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_eq_abs, h7, norm_pow]
    refine mul_le_mul (div_le_self (abs_nonneg _) ?_) (pow_le_pow_left₀ (norm_nonneg z) (hz.trans h1.le) _)
      (by positivity) (abs_nonneg _)
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have s1 : Summable fun m : ℕ => ((((-1) ^ m * c Λ m : ℝ) : ℂ)) / (m + 1) * z ^ (m + 1) := by
    refine Summable.of_norm_bounded hs2 fun m => (hterm (c Λ) m).trans ?_
    rw [abs_of_nonneg (hc0' m).1]
    exact mul_le_mul_of_nonneg_right (hc0' m).2 (by positivity)
  have s2 : Summable fun m : ℕ => ((((-1) ^ m * R₁ m : ℝ) : ℂ)) / (m + 1) * z ^ (m + 1) := by
    refine Summable.of_norm_bounded hs2 fun m => (hterm R₁ m).trans ?_
    rw [abs_of_nonneg (hR0 m)]
  have s3 : Summable fun m => |c Λ m - R₁ m| * r' ^ (m + 1) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hs2
    obtain ⟨h3, h4⟩ := hc0' m
    have h5 : |c Λ m - R₁ m| ≤ R₁ m := by rw [abs_le]; constructor <;> linarith [hR0 m]
    exact mul_le_mul_of_nonneg_right h5 (by positivity)
  rw [e1, e2, ← s1.tsum_sub s2]
  refine (tsum_of_norm_bounded s3.hasSum fun m => ?_).trans hL.le
  have h8 := hterm (fun m => c Λ m - R₁ m) m
  refine le_of_eq_of_le (congrArg _ ?_) h8
  push_cast; ring

end VanHove

/-! ## 26. Zeros near the critical point -/

section Scaling

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]
  {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G : ℝ}

/-- All densities multiplied by the number `c`. -/
noncomputable def Model.scale (M : Model E P) (c : ℂ) : Model E P :=
  { M with f₁ := fun p => c * M.f₁ p, f₂ := fun p => c * M.f₂ p }

lemma hyp_scale (h : M.Hyp ν ρ κ₀ ε G) (c : ℂ) : (M.scale c).Hyp ν (‖c‖ * ρ) κ₀ ε G where
  ρ0 := mul_nonneg (norm_nonneg _) h.ρ0
  κ1 := h.κ1
  ε0 := h.ε0
  ε1 := h.ε1
  G0 := h.G0
  symm := h.symm
  meas_o := h.meas_o
  rad_nonneg := h.rad_nonneg
  rad_meas := h.rad_meas
  rad_main := h.rad_main
  range := h.range
  core := h.core
  shell := h.shell
  act₁ := ⟨h.act₁.meas.const_mul c, h.act₁.int.const_mul c⟩
  supp₁ := fun p hp => by
    have h1 : (M.scale c).f₁ p = c * M.f₁ p := rfl
    rw [h1, h.supp₁ p hp, mul_zero]
  main_meas := h.main_meas
  act₂ := ⟨h.act₂.meas.const_mul c, h.act₂.int.const_mul c⟩
  supp₂ := fun p hp => by
    have h1 : (M.scale c).f₂ p = c * M.f₂ p := rfl
    rw [h1, h.supp₂ p hp, mul_zero]
  test_meas := h.test_meas
  test_norm := h.test_norm
  test_one := h.test_one
  test_mul := h.test_mul
  test_ov := h.test_ov
  test_no := h.test_no
  int_le := by
    show ‖∫ p, c * M.f₁ p ∂ν‖ ≤ ‖c‖ * ρ
    rw [integral_const_mul, norm_mul]; exact mul_le_mul_of_nonneg_left h.int_le (norm_nonneg _)
  test_int := fun φ hφ => by
    show ‖∫ p, φ p * (c * M.f₁ p) ∂ν‖ ≤ κ₀ * (‖c‖ * ρ)
    have h1 : ∫ p, φ p * (c * M.f₁ p) ∂ν = c * ∫ p, φ p * M.f₁ p ∂ν := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun p => by ring)
    rw [h1, norm_mul]
    calc _ ≤ ‖c‖ * (κ₀ * ρ) := mul_le_mul_of_nonneg_left (h.test_int φ hφ) (norm_nonneg _)
      _ = _ := by ring
  split := fun x x' hn => by
    obtain ⟨ι, hι, c', φ, φ', h1, h2, h3, e1, e2, h4⟩ := h.split x x' hn
    refine ⟨ι, hι, c', φ, φ', h1, h2, h3, fun p hp => ?_, fun p' hp' => ?_, ?_⟩
    · show ∫ p', ‖((ov M.o (x, p) (x', p') : ℝ) : ℂ) - ∑ i, c' i * φ i p * φ' i p'‖ * ‖c * M.f₁ p'‖ ∂ν ≤ ‖c‖ * ρ
      have h5 : ∀ p', ‖((ov M.o (x, p) (x', p') : ℝ) : ℂ) - ∑ i, c' i * φ i p * φ' i p'‖ * ‖c * M.f₁ p'‖ =
          ‖c‖ * (‖((ov M.o (x, p) (x', p') : ℝ) : ℂ) - ∑ i, c' i * φ i p * φ' i p'‖ * ‖M.f₁ p'‖) := fun p' => by
        rw [norm_mul]; ring
      simp only [h5]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (e1 p hp) (norm_nonneg _)
    · show ∫ p, ‖((ov M.o (x, p) (x', p') : ℝ) : ℂ) - ∑ i, c' i * φ i p * φ' i p'‖ * ‖c * M.f₁ p‖ ∂ν ≤ ‖c‖ * ρ
      have h5 : ∀ p, ‖((ov M.o (x, p) (x', p') : ℝ) : ℂ) - ∑ i, c' i * φ i p * φ' i p'‖ * ‖c * M.f₁ p‖ =
          ‖c‖ * (‖((ov M.o (x, p) (x', p') : ℝ) : ℂ) - ∑ i, c' i * φ i p * φ' i p'‖ * ‖M.f₁ p‖) := fun p => by
        rw [norm_mul]; ring
      simp only [h5]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (e2 p' hp') (norm_nonneg _)
    show ∫ r : P × P, ‖((ov M.o (x, r.1) (x', r.2) : ℝ) : ℂ) - ∑ i, c' i * φ i r.1 * φ' i r.2‖ *
        (‖c * M.f₁ r.1‖ * ‖c * M.f₁ r.2‖) ∂(ν.prod ν) ≤ (‖c‖ * ρ) ^ 2
    have h5 : ∀ r : P × P, ‖((ov M.o (x, r.1) (x', r.2) : ℝ) : ℂ) - ∑ i, c' i * φ i r.1 * φ' i r.2‖ *
        (‖c * M.f₁ r.1‖ * ‖c * M.f₁ r.2‖) = ‖c‖ ^ 2 * (‖((ov M.o (x, r.1) (x', r.2) : ℝ) : ℂ) -
          ∑ i, c' i * φ i r.1 * φ' i r.2‖ * (‖M.f₁ r.1‖ * ‖M.f₁ r.2‖)) := fun r => by
      rw [norm_mul, norm_mul]; ring
    simp only [h5]
    rw [integral_const_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)

lemma hyp_mono (h : M.Hyp ν ρ κ₀ ε G) {ρ' : ℝ} (hρ : ρ ≤ ρ') : M.Hyp ν ρ' κ₀ ε G :=
  { h with
    ρ0 := h.ρ0.trans hρ
    int_le := h.int_le.trans hρ
    test_int := fun φ hφ => (h.test_int φ hφ).trans
      (mul_le_mul_of_nonneg_left hρ (zero_le_one.trans h.κ1))
    split := fun x x' hn => by
      obtain ⟨ι, hι, c', φ, φ', h1, h2, h3, e1, e2, h4⟩ := h.split x x' hn
      exact ⟨ι, hι, c', φ, φ', h1, h2, h3, fun p hp => (e1 p hp).trans hρ, fun p hp => (e2 p hp).trans hρ,
        h4.trans (pow_le_pow_left₀ h.ρ0 hρ 2)⟩ }

lemma ZZ_scale (Λ : Set E) (c z : ℂ) : ZZ (M.scale c) ν Λ z = ZZ M ν Λ (c * z) := by
  have h1 : act₀ (M.scale c) Λ z = act₀ M Λ (c * z) := by
    funext X
    have h2 : (M.scale c).f₁ X.2 = c * M.f₁ X.2 := rfl
    have h3 : (M.scale c).f₂ X.2 = c * M.f₂ X.2 := rfl
    rw [act₀, act₀, h2, h3]; ring
  rw [ZZ, ZZ, h1]; rfl

lemma integrable_exp_mono (hM : M.Hyp ν ρ κ₀ ε G) {C C' : ℝ} (hC : C ≤ C')
    (h : Integrable (fun p => ‖M.f₂ p‖ * Real.exp (C' * κ₀ * gr M p)) ν) :
    Integrable (fun p => ‖M.f₂ p‖ * Real.exp (C * κ₀ * gr M p)) ν ∧ tail M ν κ₀ C ≤ tail M ν κ₀ C' := by
  have hκ0 : 0 ≤ κ₀ := zero_le_one.trans hM.κ1
  have h1 : ∀ p, ‖M.f₂ p‖ * Real.exp (C * κ₀ * gr M p) ≤ ‖M.f₂ p‖ * Real.exp (C' * κ₀ * gr M p) := fun p =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hκ0) (gr_nonneg hM p))) (norm_nonneg _)
  have h2 : Integrable (fun p => ‖M.f₂ p‖ * Real.exp (C * κ₀ * gr M p)) ν := by
    refine Integrable.mono' h ((hM.act₂.meas.norm.mul ((measurable_gr hM).const_mul (C * κ₀)).exp).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h1 p
  exact ⟨h2, integral_mono h2 h h1⟩

/-- The constant `C` in the bound beyond the radius of convergence: the volume of the near positions of one body, times the number of bodies per volume. -/
noncomputable def CU (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] : ℝ :=
  2 * 4 ^ dm E / vb E * cs E

lemma CU_nonneg : 0 ≤ CU E := by
  have := vb_pos (E := E); have := cs_nonneg (E := E); rw [CU]; positivity

/-- **A bound beyond the radius of convergence.** Let the assumptions hold, where `ρ` is the modulus of the total
activity or any larger number. For every region whose boundary layer of the width one has at most the volume of the
region, in particular for all `L`-large regions with `L ≥ 1`, and for `|z| ≤ 1`
`|Ξ_Λ[z f]| ≤ exp {|Λ| [ρ (1 + C B ε) + τ]}`. The numbers `C` and `C₂` in `τ` depend on the norm only. -/
theorem ZZ_upper (hM : M.Hyp ν ρ κ₀ ε G) (hG : 1 ≤ G) {Λ : Set E} (hΛ : MeasurableSet Λ)
    (hΛb : Bornology.IsBounded Λ) (hL : volume.real (layer Λ 1) ≤ volume.real Λ) {C₂ : ℝ}
    (hC₂ : 5 ^ dm E + 1 ≤ C₂) (hT : Integrable (fun p => ‖M.f₂ p‖ * Real.exp (C₂ * κ₀ * gr M p)) ν) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ‖ZZ M ν Λ z‖ ≤ Real.exp (volume.real Λ * (ρ * (1 + CU E * BB E κ₀ G * ε) + tail M ν κ₀ C₂)) := by
  have hκ := hM.κ1
  have hκ0 : 0 < κ₀ := zero_lt_one.trans_le hκ
  have hcs := cs_nonneg (E := E)
  have hε := hM.ε0
  have hlog := Real.log_nonneg hκ
  have hV0 : 0 ≤ volume.real Λ := measureReal_nonneg
  have hv := vb_pos (E := E)
  have hBB := Bt_le_BB (E := E) hκ hG
  -- the price of the bodies with other labels
  have hw : ∀ p, wU M κ₀ p ≤ Real.exp (C₂ * κ₀ * gr M p) := fun p => by
    have hg1 := one_le_gr hM p
    have hg := gr_nonneg hM p
    refine Real.exp_le_exp.2 ?_
    calc (5 ^ dm E * gr M p + 1) * Real.log κ₀ ≤ (5 ^ dm E * gr M p + gr M p) * κ₀ :=
          mul_le_mul (by linarith) (Real.log_le_self hκ0.le) hlog (by positivity)
      _ = (5 ^ dm E + 1) * κ₀ * gr M p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ hκ0.le) hg
  have hwm : Measurable (wU M κ₀) := (((measurable_gr hM).const_mul _).add_const 1).mul_const _ |>.exp
  have hP : Integrable (fun p => ‖M.f₂ p‖ * wU M κ₀ p) ν := by
    refine Integrable.mono' hT (hM.act₂.meas.norm.mul hwm).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have h1 : 0 ≤ ‖M.f₂ p‖ * wU M κ₀ p := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    exact mul_le_mul_of_nonneg_left (hw p) (norm_nonneg _)
  have hPt : ∫ p, ‖M.f₂ p‖ * wU M κ₀ p ∂ν ≤ tail M ν κ₀ C₂ :=
    integral_mono hP hT fun p => mul_le_mul_of_nonneg_left (hw p) (norm_nonneg _)
  -- for a positive bound of the total activity
  have key : ∀ ρ' : ℝ, 0 < ρ' → M.Hyp ν ρ' κ₀ ε G → ‖ZZ M ν Λ z‖ ≤
      Real.exp (volume.real Λ * (ρ' * (1 + CU E * BB E κ₀ G * ε) + tail M ν κ₀ C₂)) := by
    intro ρ' hρ' hM'
    refine (ZZ_le hM' hρ' hΛ hΛb hz (fun sk h => room_le hΛb hL hM.εh h) hP).trans (Real.exp_le_exp.2 ?_)
    have h1 : κ₀ * Bt E κ₀ G * (2 * 4 ^ dm E / vb E * volume.real Λ * (cs E * ε)) ≤
        volume.real Λ * (CU E * BB E κ₀ G * ε) := by
      calc _ ≤ BB E κ₀ G * (2 * 4 ^ dm E / vb E * volume.real Λ * (cs E * ε)) :=
            mul_le_mul_of_nonneg_right hBB (by positivity)
        _ = _ := by rw [CU]; ring
    calc _ ≤ ρ' * (volume.real Λ + volume.real Λ * (CU E * BB E κ₀ G * ε)) + volume.real Λ * tail M ν κ₀ C₂ := by
          gcongr
      _ = _ := by ring
  rcases hM.ρ0.eq_or_lt with h0 | h0
  swap
  · exact key ρ h0 hM
  -- the limit of a vanishing total activity
  have h1 : Tendsto (fun ρ' : ℝ => Real.exp (volume.real Λ * (ρ' * (1 + CU E * BB E κ₀ G * ε) + tail M ν κ₀ C₂)))
      (𝓝[>] 0) (𝓝 (Real.exp (volume.real Λ * (0 * (1 + CU E * BB E κ₀ G * ε) + tail M ν κ₀ C₂)))) := by
    refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
    fun_prop
  rw [← h0]
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with ρ' hρ'
  exact key ρ' hρ' (hyp_mono hM (by rw [← h0]; exact (mem_Ioi.1 hρ').le))

end Scaling

section Family

open HardSpheres (logXi)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- **Zeros near the critical point, for a family of gases.** The gases depend on a parameter `v` in the disc
`|v - v₀| ≤ 5/2 v₀` with `v₀ ≤ 1/8`, their total activity is `-yc e^(-v)` up to the error `δ₁`, and their partition
functions are analytic in `v`. If the errors of the gas law are at most `δ₁`, then the partition function of every large
region `Λ` has more than `κ |Λ|` zeros in the disc. The numbers `C₂`, `δ₁`, `κ` and the meaning of large depend on
the norm and on `v₀` only. This is `LatticeTheorem.many_zeros` with `g(v) = -p(-yc e^(-v))` and `A = 2 yc`. The first
condition follows from `ZZ_upper`, the second one and the third one from the gas law. -/
theorem zeros_of_family {v₀ : ℝ} (hv₀ : 0 < v₀) (hv₁ : v₀ ≤ 1 / 8) :
    ∃ C₂ δ₁ κ : ℝ, 0 < C₂ ∧ 0 < δ₁ ∧ 0 < κ ∧ ∀ᶠ Λ in vanHove E, ∀ {P : Type} [MeasurableSpace P] (ν : Measure P)
      [SigmaFinite ν] (M : ℂ → Model E P) {κ₀ ε G : ℝ}, 1 ≤ G →
        (∀ v ∈ closedBall (v₀ : ℂ) (5 / 2 * v₀), (M v).Hyp ν ‖∫ p, (M v).f₁ p ∂ν‖ κ₀ ε G ∧
          Integrable (fun p => ‖(M v).f₂ p‖ * Real.exp (C₂ * κ₀ * gr (M v) p)) ν ∧ err (M v) ν κ₀ ε G C₂ ≤ δ₁ ∧
            ‖∫ p, (M v).f₁ p ∂ν - -(yc E : ℂ) * Complex.exp (-v)‖ ≤ δ₁) →
        DifferentiableOn ℂ (fun v => ZZ (M v) ν Λ 1) (ball (v₀ : ℂ) (3 * v₀)) →
          ManyZeros (fun v => ZZ (M v) ν Λ 1) (ball (v₀ : ℂ) (3 * v₀))
            (ball (v₀ : ℂ) (5 / 2 * v₀)) (κ * volume.real Λ) := by
  set y := yc E with hy
  have hy0 : 0 < y := yc_pos
  set ρ₂ := 3 / 2 * y with hρ₂
  have hρ₂0 : 0 < ρ₂ := by positivity
  set ρ₁ := y * Real.exp (-(v₀ / 8)) with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hρ₁y : ρ₁ < y := by
    have : Real.exp (-(v₀ / 8)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    rw [hρ₁]; nlinarith
  set t := (ρ₁ + y) / 2 with ht
  have hρ₁t : ρ₁ < t := by rw [ht]; linarith
  have hb : Below E t := below_of_lt (by rw [ht]; positivity) (by rw [ht, ← hy]; linarith)
  obtain ⟨C₂', C, δ, hC₂'0, hC0, hδ0, hgas⟩ := fluctuating_gas_law (E := E) hρ₁0 hρ₁t hb
  have hv := vb_pos (E := E)
  set C₂ := C₂' + (5 ^ dm E + 1) with hC₂
  have hC₂a : C₂' ≤ C₂ := by
    have : (0 : ℝ) ≤ 5 ^ dm E + 1 := by positivity
    rw [hC₂]; linarith
  have hC₂b : 5 ^ dm E + 1 ≤ C₂ := by rw [hC₂]; linarith
  have hCU := CU_nonneg (E := E)
  obtain ⟨hgd, hsing⟩ := gE_facts (E := E)
  obtain ⟨ε₀, hε₀, _, hzeros⟩ := LatticeTheorem.many_zeros hgd hsing hv₀ (A := 2 * y) (by positivity)
  -- uniform continuity of the pressure
  have hcont : UniformContinuousOn (pE E) (closedBall 0 ρ₁) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (pE_analytic.continuousOn.mono (closedBall_subset_ball (by rw [← hy]; exact hρ₁y)))
  obtain ⟨δp, hδp, hpc⟩ := Metric.uniformContinuousOn_iff.1 hcont (ε₀ / 2) (by positivity)
  set gap := y * (Real.exp (-(v₀ / 8)) - Real.exp (-(v₀ / 4))) with hgap
  have hgap0 : 0 < gap := by
    have : Real.exp (-(v₀ / 4)) < Real.exp (-(v₀ / 8)) := Real.exp_lt_exp.2 (by linarith)
    rw [hgap]; exact mul_pos hy0 (by linarith)
  set δ₁ := min (min (min (y / 8) (1 / (8 * (CU E + 1)))) δ) (min (min (δp / 2) gap) (ε₀ / C)) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hd0 : δ₁ ≤ y / 8 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd1 : CU E * δ₁ ≤ 1 / 8 := by
    have h1 : δ₁ ≤ 1 / (8 * (CU E + 1)) := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hd2 : δ₁ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hd3 : δ₁ ≤ δp / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd4 : δ₁ ≤ gap := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd5 : C * δ₁ ≤ ε₀ := by
    have h1 : δ₁ ≤ ε₀ / C := (min_le_right _ _).trans (min_le_right _ _)
    calc _ ≤ C * (ε₀ / C) := mul_le_mul_of_nonneg_left h1 hC0.le
      _ = ε₀ := by field_simp
  refine ⟨C₂, δ₁, ε₀ / 3, hC₂'0.trans_le hC₂a, hδ₁0, by positivity, ?_⟩
  filter_upwards [vanHove_region, vanHove_layer (E := E) 1 one_pos,
    logXi_uniform (E := E) hρ₁0.le (by rw [← hy]; exact hρ₁y) (δ := ε₀ / 2) (by positivity)]
    with Λ hreg hlay hL₁ P _ ν _ M κ₀ ε G hG hfam hdiff
  obtain ⟨hΛ, hΛb, hV0⟩ := hreg
  set Vol := volume.real Λ with hVol
  have hYn : ∀ v : ℂ, ‖-(y : ℂ) * Complex.exp (-v)‖ = y * Real.exp (-v.re) := fun v => by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, Complex.norm_exp, Complex.neg_re]
  have hre : ∀ {v : ℂ} {s : ℝ}, v ∈ closedBall (v₀ : ℂ) s → v₀ - s ≤ v.re := fun {v s} hv => by
    have h1 : ‖v - (v₀ : ℂ)‖ ≤ s := by rw [← dist_eq_norm]; exact hv
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm (v - v₀)).trans h1)).1
    rw [Complex.sub_re, Complex.ofReal_re] at h2; linarith
  -- the total activity below the critical one
  have hlow : ∀ v ∈ closedBall (v₀ : ℂ) (5 / 2 * v₀), v₀ / 4 ≤ v.re → ‖∫ p, (M v).f₁ p ∂ν‖ ≤ ρ₁ ∧
      ‖-(y : ℂ) * Complex.exp (-v)‖ ≤ ρ₁ := by
    intro v hv hvr
    obtain ⟨_, _, _, h4⟩ := hfam v hv
    have h5 : ‖-(y : ℂ) * Complex.exp (-v)‖ ≤ y * Real.exp (-(v₀ / 4)) := by
      rw [hYn]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hy0.le
    have h6 : y * Real.exp (-(v₀ / 4)) + gap = ρ₁ := by rw [hgap, hρ₁]; ring
    refine ⟨?_, by linarith⟩
    have h7 := norm_le_norm_add_norm_sub' (∫ p, (M v).f₁ p ∂ν) (-(y : ℂ) * Complex.exp (-v))
    linarith
  -- the gas law there
  have hlaw : ∀ v ∈ closedBall (v₀ : ℂ) (5 / 2 * v₀), v₀ / 4 ≤ v.re →
      HardSpheres.Xi 1 Λ (∫ p, (M v).f₁ p ∂ν) ≠ 0 ∧ ∃ l : ℂ, ‖l‖ ≤ ε₀ * Vol ∧
        ZZ (M v) ν Λ 1 = HardSpheres.Xi 1 Λ (∫ p, (M v).f₁ p ∂ν) * Complex.exp l := by
    intro v hv hvr
    obtain ⟨h1, h2, h3, _⟩ := hfam v hv
    obtain ⟨h5, h6⟩ := integrable_exp_mono h1 hC₂a h2
    have h7 : err (M v) ν κ₀ ε G C₂' ≤ δ₁ := le_trans (by rw [err, err]; linarith) h3
    obtain ⟨h8, l, h9, h10⟩ := hgas (M v) ν (hyp_mono h1 (hlow v hv hvr).1) hG h5 (h7.trans hd2) hΛ hΛb
      (z := 1) (by simp)
    rw [one_mul] at h8 h10
    refine ⟨h8, l, h9.trans ?_, h10⟩
    calc _ ≤ C * Vol * δ₁ := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = (C * δ₁) * Vol := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd5 (by positivity)
  refine hzeros Vol hV0 _ isOpen_ball (closedBall_subset_ball (by linarith)) _ hdiff (fun v hv => ?_)
    (fun v hv hvr => ?_) fun v hv => ?_
  · -- the bound in the whole disc
    obtain ⟨h1, h2, h3, h4⟩ := hfam v hv
    have h5 : ‖∫ p, (M v).f₁ p ∂ν‖ ≤ ρ₂ := by
      have h6 : ‖-(y : ℂ) * Complex.exp (-v)‖ ≤ y * (4 / 3) := by
        rw [hYn]
        have h7 := hre hv
        have h8 : Real.exp (-v.re) ≤ 4 / 3 := by
          have h9 : Real.exp (-v.re) ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 (by linarith)
          have h10 := Real.add_one_le_exp (-(1 / 4) : ℝ)
          have h11 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by rw [← Real.exp_add]; norm_num
          have h12 := Real.exp_pos (1 / 4 : ℝ)
          nlinarith
        exact mul_le_mul_of_nonneg_left h8 hy0.le
      have h7 := norm_le_norm_add_norm_sub' (∫ p, (M v).f₁ p ∂ν) (-(y : ℂ) * Complex.exp (-v))
      rw [hρ₂]; linarith
    refine (ZZ_upper (hyp_mono h1 h5) hG hΛ hΛb (by rwa [one_mul] at hlay) hC₂b h2 (z := 1) (by simp)).trans
      (Real.exp_le_exp.2 ?_)
    have h6 : 0 ≤ tail (M v) ν κ₀ C₂ := integral_nonneg fun p => by positivity
    have h7 : 0 ≤ BB E κ₀ G * ε := mul_nonneg (BB_pos h1.κ1 hG).le h1.ε0
    rw [err] at h3
    have h9 : CU E * BB E κ₀ G * ε ≤ 1 / 8 := by
      calc _ = CU E * (BB E κ₀ G * ε) := by ring
        _ ≤ CU E * δ₁ := mul_le_mul_of_nonneg_left (by linarith) hCU
        _ ≤ _ := hd1
    rw [mul_comm (2 * y)]
    refine mul_le_mul_of_nonneg_left ?_ hV0.le
    calc _ ≤ ρ₂ * (1 + 1 / 8) + y / 8 := add_le_add (mul_le_mul_of_nonneg_left (by linarith) hρ₂0.le) (by linarith)
      _ ≤ 2 * y := by rw [hρ₂]; linarith
  · obtain ⟨h1, l, _, h2⟩ := hlaw v hv hvr
    rw [h2]; exact mul_ne_zero h1 (Complex.exp_ne_zero _)
  · -- close to the reference gas
    have hv' : v ∈ closedBall (v₀ : ℂ) (5 / 2 * v₀) := closedBall_subset_closedBall (by linarith) hv
    have hvr : v₀ / 4 ≤ v.re := by have := hre hv; linarith
    obtain ⟨h1, l, h2, h3⟩ := hlaw v hv' hvr
    obtain ⟨h4, h5⟩ := hlow v hv' hvr
    obtain ⟨_, _, _, h6⟩ := hfam v hv'
    set Y := ∫ p, (M v).f₁ p ∂ν with hYdef
    have h7 : Complex.exp (logXi 1 Λ Y) = HardSpheres.Xi 1 Λ Y :=
      exp_logXi hΛ hΛb (h4.trans_lt (by rw [← hy]; exact hρ₁y))
    have h8 := hL₁ Y h4
    have h9 := (hpc Y (mem_closedBall_zero_iff.2 h4) (-(y : ℂ) * Complex.exp (-v))
      (mem_closedBall_zero_iff.2 h5) (by rw [dist_eq_norm]; linarith)).le
    rw [dist_eq_norm] at h9
    have h10 : Real.log ‖ZZ (M v) ν Λ 1‖ = (logXi 1 Λ Y).re + l.re := by
      rw [h3, ← h7, ← Complex.exp_add, Complex.norm_exp, Real.log_exp, Complex.add_re]
    have h11 : Real.log ‖ZZ (M v) ν Λ 1‖ / Vol + (gE E v).re =
        (logXi 1 Λ Y / (Vol : ℂ) - pE E Y).re +
          (pE E Y - pE E (-(y : ℂ) * Complex.exp (-v))).re + l.re / Vol := by
      rw [h10, gE, Complex.sub_re, Complex.sub_re, Complex.div_ofReal_re, Complex.neg_re]; ring
    rw [h11]
    have h13 : |l.re / Vol| ≤ ε₀ := by
      rw [abs_div, abs_of_pos hV0, div_le_iff₀ hV0]
      exact (Complex.abs_re_le_norm l).trans h2
    refine (abs_add_three _ _ _).trans ?_
    have h14 := (Complex.abs_re_le_norm (logXi 1 Λ Y / (Vol : ℂ) - pE E Y)).trans h8
    have h15 := (Complex.abs_re_le_norm (pE E Y - pE E (-(y : ℂ) * Complex.exp (-v)))).trans h9
    linarith

end Family

section Activity

/-- **Zeros and a change of the coordinate.** Let `φ` be analytic and injective in the open set `V`, with
`φ' ≠ 0`, and let `F` be analytic in an open set `W` that contains `φ(V)`. If `F ∘ φ` has more than `N`
zeros in `U ⊆ V`, then `F` has more than `N` zeros in `φ(U)`. -/
theorem ManyZeros.comp {φ F f : ℂ → ℂ} {U V W : Set ℂ} {N : ℝ} (hV : IsOpen V) (hW : IsOpen W)
    (hφ : DifferentiableOn ℂ φ V) (hinj : InjOn φ V) (hφ' : ∀ v ∈ V, deriv φ v ≠ 0) (hmap : MapsTo φ V W)
    (hF : DifferentiableOn ℂ F W) (hUV : U ⊆ V) (hf : ∀ v ∈ V, f v = F (φ v)) (h : ManyZeros f V U N) :
    ManyZeros F W (φ '' U) N := by
  obtain ⟨s, hs, hsU, E, hE, hfE⟩ := h
  suffices key : ∀ s : Multiset ℂ, (∀ w ∈ s, w ∈ U) → ∀ F : ℂ → ℂ, DifferentiableOn ℂ F W →
      ∀ E : ℂ → ℂ, DifferentiableOn ℂ E V → (∀ v ∈ V, F (φ v) = E v * (s.map fun w => v - w).prod) →
        ∃ E' : ℂ → ℂ, DifferentiableOn ℂ E' W ∧
          ∀ z ∈ W, F z = E' z * ((s.map φ).map fun w => z - w).prod by
    obtain ⟨E', h1, h2⟩ := key s hsU F hF E hE fun v hv => by rw [← hf v hv]; exact hfE v hv
    refine ⟨s.map φ, by rwa [Multiset.card_map], fun w hw => ?_, E', h1, h2⟩
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hw
    exact ⟨u, hsU u hu, rfl⟩
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _ F hF E _ _
    exact ⟨F, hF, by simp⟩
  | cons w₁ s ih =>
    intro hsU F hF E hE hFE
    have hw₁ : w₁ ∈ V := hUV (hsU w₁ (Multiset.mem_cons_self _ _))
    have hz₁ : φ w₁ ∈ W := hmap hw₁
    have h0 : F (φ w₁) = 0 := by rw [hFE w₁ hw₁]; simp
    -- the quotients
    set F₁ := dslope F (φ w₁) with hF₁
    have hF₁d : DifferentiableOn ℂ F₁ W := (Complex.differentiableOn_dslope (hW.mem_nhds hz₁)).2 hF
    have hFF₁ : ∀ z, F z = (z - φ w₁) * F₁ z := fun z => by
      have h2 := sub_smul_dslope F (φ w₁) z
      rw [h0, sub_zero, smul_eq_mul] at h2; exact h2.symm
    set u := dslope φ w₁ with hu
    have hud : DifferentiableOn ℂ u V := (Complex.differentiableOn_dslope (hV.mem_nhds hw₁)).2 hφ
    have hφu : ∀ v, φ v - φ w₁ = (v - w₁) * u v := fun v => (sub_smul_dslope φ w₁ v).symm
    have hune : ∀ v ∈ V, u v ≠ 0 := by
      intro v hv h1
      by_cases h2 : v = w₁
      · rw [h2, hu, dslope_same] at h1; exact hφ' w₁ hw₁ h1
      · have h3 := hφu v
        rw [h1, mul_zero, sub_eq_zero] at h3
        exact h2 (hinj hv hw₁ h3)
    have hEu : DifferentiableOn ℂ (fun v => E v / u v) V := hE.div hud hune
    -- the factorization of `F₁ ∘ φ`
    have h3 : ∀ v ∈ V, F₁ (φ v) = E v / u v * (s.map fun w => v - w).prod := by
      have hc1 : ContinuousOn (fun v => F₁ (φ v)) V := hF₁d.continuousOn.comp hφ.continuousOn hmap
      have hc2 : ContinuousOn (fun v => E v / u v * (s.map fun w => v - w).prod) V := by
        refine hEu.continuousOn.mul (Continuous.continuousOn ?_)
        have : ∀ s : Multiset ℂ, Continuous fun v : ℂ => (s.map fun w => v - w).prod := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simpa using continuous_const
          | cons w s ih => simp only [Multiset.map_cons, Multiset.prod_cons]; fun_prop
        exact this s
      have hne : ∀ v ∈ V, v ≠ w₁ → F₁ (φ v) = E v / u v * (s.map fun w => v - w).prod := by
        intro v hv hvw
        have h4 := hFE v hv
        rw [hFF₁, hφu, Multiset.map_cons, Multiset.prod_cons] at h4
        have h5 : v - w₁ ≠ 0 := sub_ne_zero.2 hvw
        have h6 := hune v hv
        have h7 : u v * F₁ (φ v) = E v * (s.map fun w => v - w).prod :=
          mul_left_cancel₀ h5 (by linear_combination h4)
        field_simp
        linear_combination h7
      intro v hv
      by_cases hvw : v = w₁
      · subst hvw
        have h4 : (𝓝[≠] v).NeBot := inferInstance
        have h5 : ∀ᶠ x in 𝓝[≠] v, F₁ (φ x) = E x / u x * (s.map fun w => x - w).prod := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hv)] with x hx1 hx2
          exact hne x hx2 hx1
        have h6 := ((hc1.continuousAt (hV.mem_nhds hv)).tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[≠] v) _)
        have h7 := ((hc2.continuousAt (hV.mem_nhds hv)).tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[≠] v) _)
        exact tendsto_nhds_unique (h6.congr' h5) h7
      · exact hne v hv hvw
    obtain ⟨E', h4, h5⟩ := ih (fun w hw => hsU w (Multiset.mem_cons_of_mem hw)) F₁ hF₁d _ hEu h3
    refine ⟨E', h4, fun z hz => ?_⟩
    rw [hFF₁, h5 z hz, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons]; ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- **Zeros in the activity.** Let the total activity of the main bodies be normalized to one. For every
`δ > 0` there are positive numbers `C₂`, `δ₁` and `κ`, which depend on the norm and on `δ` only, such that for `err ≤ δ₁` the partition function of every large region `Λ` has, as an entire function of the overall
activity `z`, more than `κ |Λ|` zeros with `|z + yc| < δ`. Here `-yc` is the critical activity of the bodies of
unit diameter. -/
theorem zeros_in_activity {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₂ δ₁ κ : ℝ, 0 < C₂ ∧ 0 < δ₁ ∧ 0 < κ ∧ ∀ᶠ Λ in vanHove E, ∀ {P : Type} [MeasurableSpace P] (ν : Measure P)
      [SigmaFinite ν] (M : Model E P) {κ₀ ε G : ℝ}, 1 ≤ G → M.Hyp ν 1 κ₀ ε G → ∫ p, M.f₁ p ∂ν = 1 →
        Integrable (fun p => ‖M.f₂ p‖ * Real.exp (C₂ * κ₀ * gr M p)) ν → err M ν κ₀ ε G C₂ ≤ δ₁ →
          ManyZeros (ZZ M ν Λ) univ (ball (-(yc E : ℂ)) δ) (κ * volume.real Λ) := by
  set y := yc E with hy
  have hy0 : 0 < y := yc_pos
  -- a small disc
  obtain ⟨v₀, hv₀, hv₁, hv₂⟩ : ∃ v₀ : ℝ, 0 < v₀ ∧ v₀ ≤ 1 / 8 ∧ ∀ v ∈ ball (v₀ : ℂ) (5 / 2 * v₀),
      -(y : ℂ) * Complex.exp (-v) ∈ ball (-(y : ℂ)) δ := by
    have hc : ContinuousAt (fun v : ℂ => -(y : ℂ) * Complex.exp (-v)) 0 := by fun_prop
    have h1 : -(y : ℂ) * Complex.exp (-0) = -y := by simp
    obtain ⟨r, hr, h2⟩ := Metric.continuousAt_iff.1 hc δ hδ
    refine ⟨min (r / 4) (1 / 8), by positivity, min_le_right _ _, fun v hv => ?_⟩
    have h3 : dist v 0 < r := by
      have h4 := dist_triangle v ((min (r / 4) (1 / 8) : ℝ) : ℂ) 0
      have h5 := mem_ball.1 hv
      have h6 : dist ((min (r / 4) (1 / 8) : ℝ) : ℂ) 0 = min (r / 4) (1 / 8) := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h7 : min (r / 4) (1 / 8) ≤ r / 4 := min_le_left _ _
      rw [h6] at h4; linarith
    have h4 := h2 h3
    rw [h1] at h4; exact mem_ball.2 h4
  obtain ⟨C₂, δ₁, κ, h1, h2, h3, h4⟩ := zeros_of_family (E := E) hv₀ hv₁
  set m := max 1 (y * Real.exp (2 * v₀)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := zero_lt_one.trans_le hm1
  refine ⟨C₂, δ₁ / m, κ, h1, by positivity, h3, ?_⟩
  filter_upwards [h4, vanHove_region] with Λ h4 hreg P _ ν _ M κ₀ ε G hG hM hY hT herr
  obtain ⟨hΛ, hΛb, _⟩ := hreg
  set φ : ℂ → ℂ := fun v => -(y : ℂ) * Complex.exp (-v) with hφ
  have hYc : -(y : ℂ) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast hy0.ne')
  have hint : ∀ v, ∫ p, (M.scale (φ v)).f₁ p ∂ν = φ v := fun v => by
    show ∫ p, φ v * M.f₁ p ∂ν = φ v
    rw [integral_const_mul, hY, mul_one]
  have hZd : Differentiable ℂ (ZZ M ν Λ) := fun z => (hasDerivAt_ZZ hM hΛ hΛb z).2.differentiableAt
  have hφd : Differentiable ℂ φ := by simp only [hφ]; fun_prop
  have hQ : ∀ v, ZZ (M.scale (φ v)) ν Λ 1 = ZZ M ν Λ (φ v) := fun v => by rw [ZZ_scale, mul_one]
  have key := h4 ν (fun v => M.scale (φ v)) hG (fun v hv => by
    have hv' : ‖φ v‖ ≤ y * Real.exp (2 * v₀) := by
      have h5 : ‖v - (v₀ : ℂ)‖ ≤ 5 / 2 * v₀ := by rw [← dist_eq_norm]; exact hv
      have h6 := (abs_le.1 ((Complex.abs_re_le_norm (v - v₀)).trans h5)).1
      rw [Complex.sub_re, Complex.ofReal_re] at h6
      simp only [hφ]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, Complex.norm_exp, Complex.neg_re]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hy0.le
    have hgr : gr (M.scale (φ v)) = gr M := rfl
    have hf₂ : ∀ p, ‖(M.scale (φ v)).f₂ p‖ = ‖φ v‖ * ‖M.f₂ p‖ := fun p => norm_mul _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h5 := hyp_scale hM (φ v)
      rw [hint, ← mul_one ‖φ v‖]; exact h5
    · refine (hT.const_mul ‖φ v‖).congr (Eventually.of_forall fun p => ?_)
      beta_reduce; rw [hf₂, hgr]; ring
    · have h5 : tail (M.scale (φ v)) ν κ₀ C₂ = ‖φ v‖ * tail M ν κ₀ C₂ := by
        rw [tail, tail, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun p => by beta_reduce; rw [hf₂, hgr]; ring)
      have h6 : 0 ≤ tail M ν κ₀ C₂ := integral_nonneg fun p => by positivity
      have h7 : 0 ≤ BB E κ₀ G * ε := mul_nonneg (BB_pos hM.κ1 hG).le hM.ε0
      have h8 : ‖φ v‖ ≤ m := hv'.trans (le_max_right _ _)
      rw [err, h5]
      rw [err] at herr
      calc _ ≤ m * (BB E κ₀ G * ε) + m * tail M ν κ₀ C₂ :=
            add_le_add (le_mul_of_one_le_left h7 hm1) (mul_le_mul_of_nonneg_right h8 h6)
        _ = m * (BB E κ₀ G * ε + tail M ν κ₀ C₂) := by ring
        _ ≤ m * (δ₁ / m) := mul_le_mul_of_nonneg_left herr hm0.le
        _ = δ₁ := by field_simp
    · rw [hint]; simp only [hφ, ← hy, sub_self, norm_zero]; exact h2.le) (by
      simp only [hQ]; exact (hZd.comp hφd).differentiableOn)
  have hsub : ball (v₀ : ℂ) (5 / 2 * v₀) ⊆ ball (v₀ : ℂ) (3 * v₀) := ball_subset_ball (by linarith)
  have hinj : InjOn φ (ball (v₀ : ℂ) (3 * v₀)) := by
    intro v hv v' hv' h
    have h5 : Complex.exp (-v) = Complex.exp (-v') := mul_left_cancel₀ hYc h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
    have h6 : n = 0 := by
      by_contra hn0
      have h7 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h8 : ‖v' - v‖ = |(n : ℝ)| * (2 * Real.pi) := by
        have h9 : v' - v = n * (2 * Real.pi * Complex.I) := by linear_combination hn
        rw [h9]
        simp only [norm_mul, Complex.norm_intCast, Complex.norm_real, Complex.norm_I, mul_one,
          Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have h9 : ‖v' - v‖ < 6 * v₀ := by
        rw [← dist_eq_norm]
        have h10 := dist_triangle_right v' v (v₀ : ℂ)
        linarith [mem_ball.1 hv, mem_ball.1 hv']
      have h10 := Real.pi_gt_three
      nlinarith
    rw [h6] at hn; simpa using hn
  have hder : ∀ v ∈ ball (v₀ : ℂ) (3 * v₀), deriv φ v ≠ 0 := by
    intro v _
    have h5 : HasDerivAt φ (-(y : ℂ) * (Complex.exp (-v) * -1)) v :=
      ((hasDerivAt_id v).fun_neg.cexp).const_mul _
    rw [h5.deriv]
    exact mul_ne_zero hYc (mul_ne_zero (Complex.exp_ne_zero _) (by norm_num))
  obtain ⟨s, hs, hsU, F, hF, hfF⟩ := key.comp (φ := φ) (F := ZZ M ν Λ) (W := univ) isOpen_ball isOpen_univ
    hφd.differentiableOn hinj hder (fun _ _ => mem_univ _) hZd.differentiableOn hsub (fun v _ => hQ v)
  refine ⟨s, hs, fun w hw => ?_, F, hF, hfF⟩
  obtain ⟨v, hv, rfl⟩ := hsU w hw
  exact hv₂ v hv

end Activity

/-! ## 27. The logarithm of the partition function -/

section Branch

/-- **The logarithm** `ℓ` of a partition function `F` in the disc `|z| ≤ 1` of activities: the continuous branch that
vanishes at activity zero. -/
structure IsLog (F ℓ : ℂ → ℂ) : Prop where
  cont : ContinuousOn ℓ (closedBall 0 1)
  zero : ℓ 0 = 0
  exp : ∀ z ∈ closedBall (0 : ℂ) 1, Complex.exp (ℓ z) = F z

/-- There is at most one logarithm. -/
lemma IsLog.unique {F ℓ ℓ' : ℂ → ℂ} (h : IsLog F ℓ) (h' : IsLog F ℓ') : ∀ z ∈ closedBall (0 : ℂ) 1, ℓ z = ℓ' z := by
  have h1 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  exact HardSpheres.log_unique (convex_closedBall _ _).isPreconnected h.cont h'.cont
    (fun z hz => by rw [h.exp z hz, h'.exp z hz]) h1 (by rw [h.zero, h'.zero])

/-- An entire function without zeros in the closed disc has a logarithm there. If its logarithmic derivative is close
to the derivative of `ℓ₀`, then the logarithm is close to `ℓ₀`. -/
lemma exists_isLog {F ℓ₀ ℓ₀' : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 = 1)
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, F z ≠ 0) (h₀ : ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt ℓ₀ (ℓ₀' z) z)
    (h₀0 : ℓ₀ 0 = 0) {B : ℝ} (hB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖deriv F z / F z - ℓ₀' z‖ ≤ B) :
    ∃ ℓ : ℂ → ℂ, IsLog F ℓ ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ‖ℓ z - ℓ₀ z‖ ≤ B := by
  have hopen : IsOpen {z : ℂ | F z ≠ 0} := isOpen_ne_fun hF.continuous continuous_const
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hopen hne
  rw [thickening_closedBall hδ zero_le_one] at hsub
  have hr : 0 < δ + 1 := by positivity
  obtain ⟨g, hg, hge⟩ := LatticeTheorem.exists_log_on_ball hr hF.differentiableOn fun z hz => hsub hz
  have hin : closedBall (0 : ℂ) 1 ⊆ ball 0 (δ + 1) := closedBall_subset_ball (by linarith)
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) (δ + 1) := mem_ball_self hr
  have hder : ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt (fun z => g z - g 0) (deriv F z / F z) z := by
    intro z hz
    have h1 := (hg.differentiableAt (isOpen_ball.mem_nhds (hin hz))).hasDerivAt
    have h2 : HasDerivAt F (Complex.exp (g z) * deriv g z) z := by
      refine h1.cexp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (hin hz)] with y hy using (hge y hy).symm
    have h3 : deriv F z / F z = deriv g z := by
      rw [h2.deriv, hge z (hin hz)]; exact mul_div_cancel_left₀ _ (hne z hz)
    rw [h3]; exact h1.sub_const _
  refine ⟨fun z => g z - g 0, ⟨fun z hz => (hder z hz).continuousAt.continuousWithinAt, sub_self _, fun z hz => ?_⟩,
    fun z hz => ?_⟩
  · rw [Complex.exp_sub, hge z (hin hz), hge 0 h0m, h0, div_one]
  · have h1 := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => (g z - g 0) - ℓ₀ z) (f' := fun z => deriv F z / F z - ℓ₀' z) (C := B)
      (fun x hx => ((hder x hx).sub (h₀ x hx)).hasDerivWithinAt) hB (mem_closedBall_self zero_le_one) hz
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self zero_le_one))
    simp only [sub_self, h₀0, sub_zero] at h1
    exact h1.trans (mul_le_of_le_one_right hB0 (mem_closedBall_zero_iff.1 hz))

open HardSpheres (rhoInf rhoInf_nonneg logXi insertion)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

lemma lt_yc_of_below {t : ℝ} (ht : 0 ≤ t) (hb : Below E t) : t < yc E := by
  obtain ⟨r, h1, h2⟩ := hb
  exact h1.trans_le (le_csSup bddAbove_radii ⟨ht.trans h1.le, summable_bE_of_rho (ht.trans h1.le) h2⟩)

/-- **The logarithm of the partition function of equal bodies** is differentiable below the critical activity, and
its derivative is at most of the order of the volume. -/
lemma hasDerivAt_logXi {Λ : Set E} (hΛ : MeasurableSet Λ) (hb : Bornology.IsBounded Λ) {r : ℝ} (hr : 0 ≤ r)
    (hry : r < yc E) {z : ℂ} (hz : ‖z‖ ≤ r) : ∃ D : ℂ, HasDerivAt (logXi 1 Λ) D z ∧
      ‖D‖ ≤ volume.real Λ * refC E r := by
  have hv := hb.measure_lt_top (μ := (volume : Measure E)).ne
  have hV : 0 ≤ volume.real Λ := measureReal_nonneg
  have hbel := below_of_lt hr hry
  obtain ⟨r', h1, h2⟩ := hbel
  have hr' : 0 ≤ r' := hr.trans h1.le
  have hc0 := fun m => HardSpheres.coeff_insertion_nonneg (E := E) one_pos hΛ hv Λ m
  have hn : ∀ m, ‖(((-1) ^ m * PowerSeries.coeff m (insertion 1 Λ Λ) : ℝ) : ℂ)‖ =
      PowerSeries.coeff m (insertion 1 Λ Λ) := fun m => by
    rw [Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (hc0 m)]
  have hs : Summable fun m => ‖(((-1) ^ m * PowerSeries.coeff m (insertion 1 Λ Λ) : ℝ) : ℂ)‖ * r' ^ m := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h2.mul_left (volume.real Λ))
    rw [hn, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coeff_insertion_le hΛ hb m) (by positivity)
  have hd := HardSpheres.hasDerivAt_series hs (hz.trans_lt h1)
  refine ⟨_, hd, ?_⟩
  have hs2 : Summable fun m => rhoInf E 1 m * r ^ m := Below.summable ⟨r', h1, h2⟩ hr
  rw [refC, ← tsum_mul_left]
  refine tsum_of_norm_bounded (hs2.mul_left _).hasSum fun m => ?_
  rw [norm_mul, hn, norm_pow, ← mul_assoc]
  exact mul_le_mul (coeff_insertion_le hΛ hb m) (pow_le_pow_left₀ (norm_nonneg _) hz m) (by positivity)
    (mul_nonneg hV (rhoInf_nonneg one_pos m))

/-- The logarithm of the partition function of equal bodies is Lipschitz in the activity. -/
lemma logXi_lipschitz {Λ : Set E} (hΛ : MeasurableSet Λ) (hb : Bornology.IsBounded Λ) {r : ℝ} (hr : 0 ≤ r)
    (hry : r < yc E) {Y Y' : ℂ} (hY : ‖Y‖ ≤ r) (hY' : ‖Y'‖ ≤ r) :
    ‖logXi 1 Λ Y' - logXi 1 Λ Y‖ ≤ volume.real Λ * refC E r * ‖Y' - Y‖ := by
  have h1 : ∀ z : ℂ, ∃ D : ℂ, z ∈ closedBall (0 : ℂ) r → HasDerivAt (logXi 1 Λ) D z ∧
      ‖D‖ ≤ volume.real Λ * refC E r := fun z => by
    by_cases hz : z ∈ closedBall (0 : ℂ) r
    · obtain ⟨D, h2⟩ := hasDerivAt_logXi hΛ hb hr hry (mem_closedBall_zero_iff.1 hz)
      exact ⟨D, fun _ => h2⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose D hD using h1
  exact (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hD x hx).1.hasDerivWithinAt) (fun x hx => (hD x hx).2) (mem_closedBall_zero_iff.2 hY)
    (mem_closedBall_zero_iff.2 hY')

/-- For equal bodies the logarithm is the series of the pressure in the region. -/
lemma isLog_logXi {Λ : Set E} (hΛ : MeasurableSet Λ) (hb : Bornology.IsBounded Λ) {Y : ℂ} (hY : ‖Y‖ < yc E) :
    IsLog (fun z => HardSpheres.Xi 1 Λ (z * Y)) fun z => logXi 1 Λ (z * Y) := by
  have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖z * Y‖ ≤ ‖Y‖ := fun z hz => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)
  refine ⟨fun z hz => ?_, by simp [HardSpheres.logXi_zero], fun z hz => exp_logXi hΛ hb ((h1 z hz).trans_lt hY)⟩
  obtain ⟨D, hD, _⟩ := hasDerivAt_logXi hΛ hb (norm_nonneg _) hY (h1 z hz)
  have h2 : ContinuousAt (fun z : ℂ => z * Y) z := by fun_prop
  have h3 : ContinuousAt (logXi 1 Λ ∘ fun z : ℂ => z * Y) z :=
    ContinuousAt.comp (f := fun z : ℂ => z * Y) (g := logXi 1 Λ) (x := z) hD.continuousAt h2
  exact h3.continuousWithinAt

/-- **The gas law for bodies with fluctuating labels.** Let the total activity `Y` of the nearly equal bodies
be at most `ρ` in modulus, where `ρ` lies below the critical activity of the bodies of unit diameter. If the
error `err` is small, then the partition function `Ξ[z]` has no zeros for `|z| ≤ 1`, and its logarithm differs
from the logarithm of the partition function of the bodies of unit diameter at the activity `z Y` by at most
`C |Λ| err`, in every bounded region `Λ`. The logarithms vanish at `z = 0`. -/
theorem gas_law_log {ρ : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc E) :
    ∃ C₂ C δ : ℝ, 0 < C₂ ∧ 0 < C ∧ 0 < δ ∧ ∀ {P : Type} [MeasurableSpace P] (M : Model E P) (ν : Measure P)
      [SigmaFinite ν] {κ₀ ε G : ℝ}, M.Hyp ν ρ κ₀ ε G → 1 ≤ G →
        Integrable (fun p => ‖M.f₂ p‖ * Real.exp (C₂ * κ₀ * gr M p)) ν → err M ν κ₀ ε G C₂ ≤ δ →
          ∀ {Λ : Set E}, MeasurableSet Λ → Bornology.IsBounded Λ → ∃ ℓ : ℂ → ℂ, IsLog (ZZ M ν Λ) ℓ ∧
            ∀ z ∈ closedBall (0 : ℂ) 1, ‖ℓ z - logXi 1 Λ (z * ∫ p, M.f₁ p ∂ν)‖ ≤
              C * volume.real Λ * err M ν κ₀ ε G C₂ := by
  set t := (ρ + yc E) / 2 with ht
  have hρt : ρ < t := by rw [ht]; linarith
  have hb : Below E t := below_of_lt (hρ.trans hρt).le (by rw [ht]; linarith)
  obtain ⟨C₂, C, δ, af, h1, h2, h3, h4⟩ := exists_small (E := E) hρ hρt hb
  refine ⟨C₂, C, δ, h1, h2, h3, fun {P} _ M ν _ {κ₀ ε G} hM hG hT herr {Λ} hΛ hΛb => ?_⟩
  obtain ⟨h5, h6⟩ := h4 M ν hM hG hT herr
  set a := af κ₀ with ha
  set Y := ∫ p, M.f₁ p ∂ν with hYdef
  have hY : ‖Y‖ ≤ ρ := hM.int_le
  have hsm : ∀ z ∈ closedBall (0 : ℂ) 1, Small M ν ρ κ₀ ε G t a Λ z := fun z hz =>
    h5 hΛ hΛb (mem_closedBall_zero_iff.1 hz)
  have hzY : ∀ z ∈ closedBall (0 : ℂ) 1, ‖z * Y‖ ≤ ρ := fun z hz => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)).trans hY
  -- the logarithm of the reference gas
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt (fun z => logXi 1 Λ (z * Y))
      (deriv (ZZ (refM E Y) (Measure.dirac ()) Λ) z / ZZ (refM E Y) (Measure.dirac ()) Λ z) z := by
    intro z hz
    obtain ⟨D, hD, _⟩ := hasDerivAt_logXi hΛ hΛb hρ.le hρy (hzY z hz)
    have e1 : HasDerivAt (fun z : ℂ => z * Y) Y z := by simpa using (hasDerivAt_id z).mul_const Y
    have e2 : HasDerivAt (logXi 1 Λ ∘ fun z : ℂ => z * Y) (D * Y) z :=
      HasDerivAt.comp (h := fun z : ℂ => z * Y) (h₂ := logXi 1 Λ) z hD e1
    have e3 : HasDerivAt (ZZ (refM E Y) (Measure.dirac ()) Λ)
        (Complex.exp (logXi 1 Λ (z * Y)) * (D * Y)) z := by
      refine e2.cexp.congr_of_eventuallyEq ?_
      have e4 : ∀ᶠ y : ℂ in 𝓝 z, ‖y * Y‖ < yc E := by
        have e5 : ContinuousAt (fun y : ℂ => ‖y * Y‖) z := by fun_prop
        exact e5.eventually (gt_mem_nhds ((hzY z hz).trans_lt hρy))
      filter_upwards [e4] with y hy
      rw [ZZ_ref hΛ]
      exact (exp_logXi hΛ hΛb hy).symm
    have e6 : ZZ (refM E Y) (Measure.dirac ()) Λ z = Complex.exp (logXi 1 Λ (z * Y)) := by
      rw [ZZ_ref hΛ, exp_logXi hΛ hΛb ((hzY z hz).trans_lt hρy)]
    rw [e3.deriv, e6, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    exact e2
  obtain ⟨ℓ, h7, h8⟩ := exists_isLog (F := ZZ M ν Λ) (ℓ₀ := fun z => logXi 1 Λ (z * Y))
    (fun w => (hasDerivAt_ZZ hM hΛ hΛb w).2.differentiableAt) ZZ_zero (fun z hz => ZZ_ne_zero (hsm z hz)) hd
    (by simp [HardSpheres.logXi_zero]) (fun z hz => log_deriv_sub_le (hsm z hz) hG)
  refine ⟨ℓ, h7, fun z hz => (h8 z hz).trans ?_⟩
  calc _ ≤ volume.real Λ * (C * err M ν κ₀ ε G C₂) := mul_le_mul_of_nonneg_left h6 measureReal_nonneg
    _ = _ := by ring

end Branch

/-! ## 28. Boxes with independent sides -/

section Boxes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {ι : Type} [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Fintype ι] in
/-- **The box** with the sides `a i` along the coordinates `e`. -/
def boxE (e : E ≃L[ℝ] (ι → ℝ)) (a : ι → ℝ) : Set E := {x | ∀ i, 0 ≤ e x i ∧ e x i < a i}

/-- The volume of a box is proportional to the product of its sides. -/
lemma volume_slab (e : E ≃L[ℝ] (ι → ℝ)) : ∃ c : ℝ, 0 < c ∧ ∀ u b : ι → ℝ, (∀ i, 0 ≤ b i) →
    MeasurableSet {x : E | ∀ i, u i ≤ e x i ∧ e x i < u i + b i} ∧
      volume {x : E | ∀ i, u i ≤ e x i ∧ e x i < u i + b i} ≠ ∞ ∧
        volume.real {x : E | ∀ i, u i ≤ e x i ∧ e x i < u i + b i} = c * ∏ i, b i := by
  have : ((volume : Measure E).map e).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  set c := Measure.addHaarScalarFactor ((volume : Measure E).map e) (volume : Measure (ι → ℝ)) with hc
  have h1 : (volume : Measure E).map e = c • (volume : Measure (ι → ℝ)) := Measure.isAddLeftInvariant_eq_smul _ _
  have hc0 : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨c, by exact_mod_cast hc0, fun u b hb => ?_⟩
  have h2 : {x : E | ∀ i, u i ≤ e x i ∧ e x i < u i + b i} = e ⁻¹' (Set.pi univ fun i => Ico (u i) (u i + b i)) := by
    ext x; simp [Set.mem_pi]
  have hm : MeasurableSet (Set.pi univ fun i => Ico (u i) (u i + b i)) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have h3 : volume {x : E | ∀ i, u i ≤ e x i ∧ e x i < u i + b i} = c * ENNReal.ofReal (∏ i, b i) := by
    rw [h2, ← Measure.map_apply e.continuous.measurable hm, h1, smul_apply, Real.volume_pi_Ico,
      ENNReal.ofReal_prod_of_nonneg fun i _ => hb i]
    simp only [add_sub_cancel_left]; rfl
  refine ⟨by rw [h2]; exact e.continuous.measurable hm, ?_, ?_⟩
  · rw [h3]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  · rw [measureReal_def, h3, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hb i)]; rfl

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
lemma isBounded_boxE (e : E ≃L[ℝ] (ι → ℝ)) (a : ι → ℝ) : Bornology.IsBounded (boxE e a) := by
  have h1 : boxE e a ⊆ e.symm '' (Icc 0 a) := fun x hx =>
    ⟨e x, ⟨fun i => (hx i).1, fun i => (hx i).2.le⟩, e.symm_apply_apply x⟩
  exact ((isCompact_Icc.image e.symm.continuous).isBounded).subset h1

/-- **Boxes all of whose sides are large are large regions** in the sense of van Hove. -/
theorem boxes_vanHove (e : E ≃L[ℝ] (ι → ℝ)) {p : Set E → Prop} (h : ∀ᶠ Λ in vanHove E, p Λ) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ a : ι → ℝ, (∀ i, L₀ ≤ a i) → p (boxE e a) := by
  obtain ⟨n, η, hη, hp⟩ := eventually_vanHove.1 h
  obtain ⟨c, hc, hvol⟩ := volume_slab e
  set C := ‖(e : E →L[ℝ] (ι → ℝ))‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  have hCx : ∀ x y i, |e x i - e y i| ≤ C * dist x y := fun x y i => by
    have h1 : |(e (x - y)) i| ≤ ‖e (x - y)‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (e (x - y)) i
    have h2 : ‖e (x - y)‖ ≤ C * ‖x - y‖ := (e : E →L[ℝ] (ι → ℝ)).le_opNorm (x - y)
    rw [map_sub, Pi.sub_apply, ← map_sub] at h1
    rw [dist_eq_norm]; exact h1.trans h2
  set s := C * max n 1 + 1 with hs
  have hn1 : 0 < max n 1 := lt_max_of_lt_right one_pos
  have hs0 : 0 < s := by positivity
  set k := Fintype.card ι with hk
  -- a small relative width
  have hcont : ContinuousAt (fun x : ℝ => (1 + x) ^ k - (1 - x) ^ k) 0 := by fun_prop
  obtain ⟨r, hr, hr'⟩ := Metric.continuousAt_iff.1 hcont η hη
  set x₀ := min (r / 2) (1 / 2) with hx₀
  have hx0 : 0 < x₀ := by positivity
  have hx1 : x₀ ≤ 1 / 2 := min_le_right _ _
  have hx2 : (1 + x₀) ^ k - (1 - x₀) ^ k ≤ η := by
    have h1 := hr' (x := x₀) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; linarith [min_le_left (r / 2) (1 / 2 : ℝ)])
    simp only [Real.dist_eq, add_zero, sub_zero, one_pow, sub_self] at h1
    exact (le_abs_self _).trans h1.le
  refine ⟨2 * s / x₀, by positivity, fun a ha => ?_⟩
  have hsa : ∀ i, 2 * s ≤ x₀ * a i := fun i => by
    have h1 := (div_le_iff₀ hx0).1 (ha i)
    linarith [mul_comm x₀ (a i)]
  have ha0 : ∀ i, 0 < a i := fun i => lt_of_lt_of_le (by positivity) (ha i)
  have hP : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha0 i
  obtain ⟨hm, hf, hv⟩ := hvol 0 a fun i => (ha0 i).le
  have hbox : {x : E | ∀ i, (0 : ι → ℝ) i ≤ e x i ∧ e x i < (0 : ι → ℝ) i + a i} = boxE e a := by
    ext x; simp [boxE]
  rw [hbox] at hm hf hv
  refine hp _ hm (isBounded_boxE e a) (by rw [hv]; positivity) ?_
  -- the layer lies between two boxes
  obtain ⟨m₁, f₁, v₁⟩ := hvol (fun _ => -s) (fun i => a i + 2 * s) fun i => by linarith [ha0 i]
  obtain ⟨m₂, f₂, v₂⟩ := hvol (fun _ => s) (fun i => a i - 2 * s) fun i => by nlinarith [hsa i, ha0 i]
  set O : Set E := {x | ∀ i, -s ≤ e x i ∧ e x i < -s + (a i + 2 * s)} with hO
  set I : Set E := {x | ∀ i, s ≤ e x i ∧ e x i < s + (a i - 2 * s)} with hI
  have hIO : I ⊆ O := fun x hx i => by
    have := hx i; constructor <;> linarith [this.1, this.2]
  have hsn : ∀ {x y : E}, dist x y < n → ∀ i, |e x i - e y i| < s := fun {x y} hxy i => by
    refine (hCx x y i).trans_lt ?_
    have h1 : C * dist x y ≤ C * max n 1 := mul_le_mul_of_nonneg_left (hxy.le.trans (le_max_left _ _)) hC0
    linarith
  have hsub : layer (boxE e a) n ⊆ O \ I := by
    rintro x ⟨h1, h2⟩
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 h1
    obtain ⟨y', hy', hxy'⟩ := mem_thickening_iff.1 h2
    refine ⟨fun i => ?_, fun hxI => (Set.mem_compl_iff _ _).1 hy' fun i => ?_⟩
    · have h3 := abs_lt.1 (hsn hxy i)
      have h4 := hy i
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    · have h3 := abs_lt.1 (hsn hxy' i)
      have h4 := hxI i
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have h1 : volume.real (layer (boxE e a) n) ≤ c * ∏ i, (a i + 2 * s) - c * ∏ i, (a i - 2 * s) := by
    rw [← v₁, ← v₂, ← measureReal_sdiff hIO m₂ f₁]
    exact measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset f₁)
  have h2 : ∏ i, (a i + 2 * s) ≤ (1 + x₀) ^ k * ∏ i, a i := by
    have h3 : (1 + x₀) ^ k * ∏ i, a i = ∏ i, ((1 + x₀) * a i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [h3]
    exact Finset.prod_le_prod₀ (fun i _ => by linarith [ha0 i]) fun i _ => by linarith [hsa i]
  have h3 : (1 - x₀) ^ k * ∏ i, a i ≤ ∏ i, (a i - 2 * s) := by
    have h4 : (1 - x₀) ^ k * ∏ i, a i = ∏ i, ((1 - x₀) * a i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [h4]
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by linarith) (ha0 i).le) fun i _ => by linarith [hsa i]
  rw [hv]
  calc _ ≤ c * ((1 + x₀) ^ k * ∏ i, a i) - c * ((1 - x₀) ^ k * ∏ i, a i) :=
        h1.trans (sub_le_sub (mul_le_mul_of_nonneg_left h2 hc.le) (mul_le_mul_of_nonneg_left h3 hc.le))
    _ = ((1 + x₀) ^ k - (1 - x₀) ^ k) * (c * ∏ i, a i) := by ring
    _ ≤ η * (c * ∏ i, a i) := mul_le_mul_of_nonneg_right hx2 (by positivity)

/-- The points whose distance from the boundary is below `n` are the boundary layer, up to the choice of `n`. -/
lemma layer_subset_frontier {Λ : Set E} {n L : ℝ} (hn : n ≤ L) :
    layer Λ n ⊆ {x | infDist x (frontier Λ) ≤ L} := by
  rintro x ⟨h1, h2⟩
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 h1
  obtain ⟨y', hy', hxy'⟩ := mem_thickening_iff.1 h2
  have key : ∀ u v : E, u ∈ Λ → v ∈ Λᶜ → ∃ p ∈ segment ℝ u v, p ∈ frontier Λ := fun u v hu hv => by
    obtain ⟨p, hp1, hp2⟩ := isPreconnected_closed_iff.1 (convex_segment u v).isPreconnected (closure Λ) (closure Λᶜ)
      isClosed_closure isClosed_closure (fun q _ => by
        by_cases hq : q ∈ Λ
        · exact Or.inl (subset_closure hq)
        · exact Or.inr (subset_closure hq))
      ⟨u, left_mem_segment ℝ u v, subset_closure hu⟩ ⟨v, right_mem_segment ℝ u v, subset_closure hv⟩
    exact ⟨p, hp1, by rw [frontier_eq_closure_inter_closure]; exact hp2⟩
  have hle : ∀ {u p : E}, dist x u < n → p ∈ segment ℝ x u → dist x p ≤ L := fun {u p} hu hp => by
    have h3 : segment ℝ x u ⊆ closedBall x (dist x u) :=
      (convex_closedBall x _).segment_subset (mem_closedBall_self dist_nonneg) (by
        rw [mem_closedBall, dist_comm])
    have h4 := mem_closedBall.1 (h3 hp)
    rw [dist_comm]; linarith
  show infDist x (frontier Λ) ≤ L
  by_cases hx : x ∈ Λ
  · obtain ⟨p, hp1, hp2⟩ := key x y' hx hy'
    exact (infDist_le_dist_of_mem hp2).trans (hle hxy' hp1)
  · obtain ⟨p, hp1, hp2⟩ := key y x hy hx
    rw [segment_symm] at hp1
    exact (infDist_le_dist_of_mem hp2).trans (hle hxy hp1)

/-- **Large regions with one parameter.** A region is `L`-large if the points at a distance of at most `L` from its
boundary have at most the volume `|Λ| / L`. A statement holds for all large regions if and only if it holds for
all `L`-large regions with some `L`. -/
theorem vanHove_iff_large [Nontrivial E] {p : Set E → Prop} : (∀ᶠ Λ in vanHove E, p Λ) ↔ ∃ L > 0, ∀ Λ : Set E,
    MeasurableSet Λ → Bornology.IsBounded Λ → 0 < volume.real Λ →
      volume.real {x | infDist x (frontier Λ) ≤ L} ≤ volume.real Λ / L → p Λ := by
  have hfr : ∀ Λ : Set E, Bornology.IsBounded Λ → 0 < volume.real Λ → (frontier Λ).Nonempty := fun Λ hb hV => by
    refine nonempty_frontier_iff.2 ⟨?_, fun h => NormedSpace.unbounded_univ ℝ E (h ▸ hb)⟩
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, measureReal_empty] at hV; exact lt_irrefl _ hV
  constructor
  · intro h
    obtain ⟨n, η, hη, hp⟩ := eventually_vanHove.1 h
    have hL1 : 0 < max (max n (1 / η)) 1 := lt_max_of_lt_right one_pos
    refine ⟨max (max n (1 / η)) 1, hL1, fun Λ h1 h2 h3 h4 => hp Λ h1 h2 h3 ?_⟩
    have hf := hfr Λ h2 h3
    have h5 : {x | infDist x (frontier Λ) ≤ max (max n (1 / η)) 1} ⊆
        thickening (max (max n (1 / η)) 1 + 1) (frontier Λ) := fun x hx => by
      have hx' : infDist x (frontier Λ) < max (max n (1 / η)) 1 + 1 := lt_of_le_of_lt hx (by linarith)
      obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hf).1 hx'
      exact mem_thickening_iff.2 ⟨y, hy, hxy⟩
    have h6 : volume {x | infDist x (frontier Λ) ≤ max (max n (1 / η)) 1} ≠ ∞ :=
      measure_ne_top_of_subset h5 ((h2.closure.subset frontier_subset_closure).thickening.measure_lt_top).ne
    refine (measureReal_mono (layer_subset_frontier ((le_max_left _ _).trans (le_max_left _ _))) h6).trans
      (h4.trans ?_)
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ h3.le
    rw [inv_le_comm₀ hL1 hη, inv_eq_one_div]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rintro ⟨L, hL, hp⟩
    refine eventually_vanHove.2 ⟨L + 1, 1 / L, by positivity, fun Λ h1 h2 h3 h4 => hp Λ h1 h2 h3 ?_⟩
    have hf := hfr Λ h2 h3
    have h5 : {x | infDist x (frontier Λ) ≤ L} ⊆ layer Λ (L + 1) := by
      intro x hx
      have hx' : infDist x (frontier Λ) < L + 1 := lt_of_le_of_lt hx (by linarith)
      obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hf).1 hx'
      rw [frontier_eq_closure_inter_closure] at hy
      have key : ∀ S : Set E, y ∈ closure S → x ∈ thickening (L + 1) S := fun S hS => by
        have h6 : 0 < L + 1 - dist x y := by linarith
        obtain ⟨s, hs, h7⟩ := Metric.mem_closure_iff.1 hS _ h6
        exact mem_thickening_iff.2 ⟨s, hs, by linarith [dist_triangle x y s]⟩
      exact ⟨key Λ hy.1, key Λᶜ hy.2⟩
    refine (measureReal_mono h5 (volume_layer_ne_top h2 _)).trans (h4.trans (le_of_eq ?_))
    ring

/-- The boundary layer of the width one of an `L`-large region with `L ≥ 1` has at most the volume of the region. -/
lemma layer_le_of_large [Nontrivial E] {Λ : Set E} (hb : Bornology.IsBounded Λ) {L : ℝ} (hL : 1 ≤ L)
    (h : volume.real {x | infDist x (frontier Λ) ≤ L} ≤ volume.real Λ / L) :
    volume.real (layer Λ 1) ≤ volume.real Λ := by
  rcases Λ.eq_empty_or_nonempty with h0 | h0
  · have h1 : layer (∅ : Set E) 1 = ∅ := by rw [layer, thickening_empty, empty_inter]
    rw [h0, h1]
  have hf : (frontier Λ).Nonempty :=
    nonempty_frontier_iff.2 ⟨h0, fun h1 => NormedSpace.unbounded_univ ℝ E (h1 ▸ hb)⟩
  have h5 : {x | infDist x (frontier Λ) ≤ L} ⊆ thickening (L + 1) (frontier Λ) := fun x hx => by
    have hx' : infDist x (frontier Λ) < L + 1 := lt_of_le_of_lt hx (by linarith)
    obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hf).1 hx'
    exact mem_thickening_iff.2 ⟨y, hy, hxy⟩
  have h6 : volume {x | infDist x (frontier Λ) ≤ L} ≠ ∞ :=
    measure_ne_top_of_subset h5 ((hb.closure.subset frontier_subset_closure).thickening.measure_lt_top).ne
  exact (measureReal_mono (layer_subset_frontier hL) h6).trans (h.trans (div_le_self measureReal_nonneg hL))

/-- There are large regions. -/
instance : (vanHove E).NeBot := by
  refine neBot_iff.2 fun h => ?_
  have h1 : ∀ᶠ Λ in vanHove E, False := by rw [h]; exact eventually_bot
  obtain ⟨L₀, _, h2⟩ := boxes_vanHove (Module.finBasis ℝ E).equivFunL h1
  exact h2 (fun _ => L₀) fun _ => le_rfl

end Boxes

/-! ### Balls: the norm of the Euclidean space -/

section Balls

open HardSpheres (Space)

variable {d : ℕ}

lemma bE_space (hd : 0 < d) (n : ℕ) : bE (Space d) n = HardSpheres.b d n := by
  cases n with
  | zero => exact (HardSpheres.b_zero hd).symm
  | succ m => exact (HardSpheres.b_succ hd m).symm

/-- For balls the pressure and the critical activity are the ones of hard spheres of unit diameter. -/
theorem balls_pressure (hd : 0 < d) : pE (Space d) = HardSpheres.pressure d ∧ -yc (Space d) = HardSpheres.Yc d := by
  constructor
  · funext z
    rw [pE, HardSpheres.pressure]
    exact tsum_congr fun n => by rw [bE_space hd]
  · rw [yc, HardSpheres.Yc]
    simp only [bE_space hd]

end Balls

end Droplets
