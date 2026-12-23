import CriticalDroplets.TorusFieldLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The two constants of the free lattice field, and the normal ordering of the plane

* `Z_eq_ZT`: the partition function (4.10), with the normal ordering of the infinite plane, is the one with the variance of the torus at `ζ + 3 shift L`;
  `tendsto_shift`: `shift L → 0` for large tori;
* `tendsto_lapVar_sub`: the variance of the free lattice field on the torus minus the one of the infinite lattice tends to the same number `shift L` as with a sharp cutoff
  in the continuum;
* `sum_log_sn`, `integral_log_sin`, `integral_inv_sin`: exact sums and integrals over one component of the momentum;
* `tendsto_planeVarLat_log`: **the first constant**, the variance of the infinite lattice is `-(1/2π) log a + c + o(1)`;
* `tendsto_lapVar_log`: on the torus of side `L` the constant is `c + shift L`;
* `tendsto_plane_energy`, `sum_log_eig`, `free_energy_limit`: **the second constant**, the vacuum energy per area of the free field with mass one, together with the normal ordering, is
  `-1/(8π) + ε(L)`, `ε(L) → 0`.
-/

set_option linter.style.longLine false

/-! ### The variance on the torus and in the plane: one estimate for a cell of momenta -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ComplexConjugate Interval

namespace TorusField

/-! #### One cell -/

section Cell

/-- The propagators `1/(1 + x²)` at two points whose components differ by at most `η`. -/
lemma abs_inv_sub_inv_le {η x₁ x₂ y₁ y₂ : ℝ} (hη : 0 ≤ η) (h₁ : |x₁ - y₁| ≤ η) (h₂ : |x₂ - y₂| ≤ η) :
    |(1 + x₁ ^ 2 + x₂ ^ 2)⁻¹ - (1 + y₁ ^ 2 + y₂ ^ 2)⁻¹| ≤ 4 * η * (1 + 2 * η) ^ 3 * Real.sqrt (1 + x₁ ^ 2 + x₂ ^ 2)⁻¹ ^ 3 := by
  set A := 1 + x₁ ^ 2 + x₂ ^ 2 with hA
  set B := 1 + y₁ ^ 2 + y₂ ^ 2 with hB
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith [sq_nonneg x₁, sq_nonneg x₂]
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith [sq_nonneg y₁, sq_nonneg y₂]
  set a := Real.sqrt A with ha
  set b := Real.sqrt B with hb
  have ha2 : a ^ 2 = A := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = B := Real.sq_sqrt (by linarith)
  have ha1 : 1 ≤ a := Real.one_le_sqrt.2 hA1
  have hb1 : 1 ≤ b := Real.one_le_sqrt.2 hB1
  have x1a : |x₁| ≤ a := abs_le_of_sq_le_sq (by rw [ha2, hA]; nlinarith [sq_nonneg x₂]) (by linarith)
  have x2a : |x₂| ≤ a := abs_le_of_sq_le_sq (by rw [ha2, hA]; nlinarith [sq_nonneg x₁]) (by linarith)
  have y1b : |y₁| ≤ b := abs_le_of_sq_le_sq (by rw [hb2, hB]; nlinarith [sq_nonneg y₂]) (by linarith)
  have y2b : |y₂| ≤ b := abs_le_of_sq_le_sq (by rw [hb2, hB]; nlinarith [sq_nonneg y₁]) (by linarith)
  -- the difference of the denominators
  have hdiff : |B - A| ≤ 2 * η * (a + b) := by
    have e1 : B - A = -((x₁ - y₁) * (x₁ + y₁)) + -((x₂ - y₂) * (x₂ + y₂)) := by rw [hA, hB]; ring
    have e2 : |(x₁ - y₁) * (x₁ + y₁)| ≤ η * (a + b) := by
      rw [abs_mul]; exact mul_le_mul h₁ ((abs_add_le _ _).trans (add_le_add x1a y1b)) (abs_nonneg _) hη
    have e3 : |(x₂ - y₂) * (x₂ + y₂)| ≤ η * (a + b) := by
      rw [abs_mul]; exact mul_le_mul h₂ ((abs_add_le _ _).trans (add_le_add x2a y2b)) (abs_nonneg _) hη
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg]; linarith
  -- the two square roots are comparable
  have key : ∀ {p q : ℝ}, 1 ≤ p → 1 ≤ q → |q ^ 2 - p ^ 2| ≤ 2 * η * (p + q) → p ≤ (1 + 2 * η) * q := by
    intro p q hp hq h
    have h3 := (abs_le.1 h).1
    have h4 : (p - q) * (p + q) ≤ 2 * η * (p + q) := by nlinarith
    have h5 : p - q ≤ 2 * η := le_of_mul_le_mul_right h4 (by linarith)
    nlinarith
  have hab : a ≤ (1 + 2 * η) * b := key ha1 hb1 (by rw [ha2, hb2]; exact hdiff)
  have hba : b ≤ (1 + 2 * η) * a := key hb1 ha1 (by rw [ha2, hb2, abs_sub_comm, add_comm b a]; exact hdiff)
  have hs : Real.sqrt A⁻¹ = a⁻¹ := by rw [Real.sqrt_inv]
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by linarith
  rw [hs]
  have e4 : A⁻¹ - B⁻¹ = (B - A) / (a ^ 2 * b ^ 2) := by rw [ha2, hb2]; field_simp
  rw [e4, abs_div, abs_of_pos (by positivity : 0 < a ^ 2 * b ^ 2), div_le_iff₀ (by positivity)]
  refine hdiff.trans ?_
  -- `a + b ≤ 2 (1 + 2 η)³ b²/a`
  have h6 : a ^ 2 ≤ (1 + 2 * η) ^ 2 * b ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hapos.le hab 2
  have h7 : a + b ≤ 2 * (1 + 2 * η) * a := by nlinarith
  have h8 : (a + b) * a ≤ 2 * (1 + 2 * η) ^ 3 * b ^ 2 := by
    calc (a + b) * a ≤ 2 * (1 + 2 * η) * a * a := by gcongr
      _ = 2 * (1 + 2 * η) * a ^ 2 := by ring
      _ ≤ 2 * (1 + 2 * η) * ((1 + 2 * η) ^ 2 * b ^ 2) := by gcongr
      _ = _ := by ring
  have h9 : 4 * η * (1 + 2 * η) ^ 3 * a⁻¹ ^ 3 * (a ^ 2 * b ^ 2) = 2 * η * (2 * (1 + 2 * η) ^ 3 * b ^ 2) / a := by field_simp; ring
  rw [h9, le_div_iff₀ hapos]
  calc 2 * η * (a + b) * a = 2 * η * ((a + b) * a) := by ring
    _ ≤ 2 * η * (2 * (1 + 2 * η) ^ 3 * b ^ 2) := by gcongr

/-- The integral over the unit square around the integer point `k`. -/
noncomputable def cellInt (f : ℝ → ℝ → ℝ) (k : ℤ × ℤ) : ℝ :=
  ∫ x in ((k.1 : ℝ) - 1 / 2)..((k.1 : ℝ) + 1 / 2), ∫ y in ((k.2 : ℝ) - 1 / 2)..((k.2 : ℝ) + 1 / 2), f x y

/-- The inverse of a positive continuous function is continuous. -/
lemma cont_inv {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) (h : ∀ x, 0 < f x) : Continuous fun x => (f x)⁻¹ := hf.inv₀ fun x => (h x).ne'

lemma continuous_inner {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (a b : ℝ) : Continuous fun x => ∫ y in a..b, f x y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b

/-- The value in the centre minus the mean over the cell. -/
lemma abs_sub_cellInt_le {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (k : ℤ × ℤ) {C : ℝ}
    (h : ∀ x y : ℝ, |k.1 - x| ≤ 1 / 2 → |k.2 - y| ≤ 1 / 2 → |f k.1 k.2 - f x y| ≤ C) : |f k.1 k.2 - cellInt f k| ≤ C := by
  have hu : ∀ {c x : ℝ}, x ∈ Ι (c - 1 / 2) (c + 1 / 2) → |c - x| ≤ 1 / 2 := fun {c x} hx => by
    rw [uIoc_of_le (by linarith)] at hx
    exact abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h0 : ∀ c d : ℝ, ∫ _ in (c - 1 / 2)..(c + 1 / 2), d = d := fun c d => by rw [intervalIntegral.integral_const]; simp; ring
  have h1 : f k.1 k.2 - cellInt f k = ∫ x in ((k.1 : ℝ) - 1 / 2)..((k.1 : ℝ) + 1 / 2), ∫ y in ((k.2 : ℝ) - 1 / 2)..((k.2 : ℝ) + 1 / 2), (f k.1 k.2 - f x y) := by
    have h2 : ∀ x : ℝ, ∫ y in ((k.2 : ℝ) - 1 / 2)..((k.2 : ℝ) + 1 / 2), (f k.1 k.2 - f x y) =
        f k.1 k.2 - ∫ y in ((k.2 : ℝ) - 1 / 2)..((k.2 : ℝ) + 1 / 2), f x y := fun x => by
      have hfx : Continuous fun y => f x y := hf.comp (Continuous.prodMk_right x)
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hfx.intervalIntegrable _ _), h0]
    simp_rw [h2]
    rw [intervalIntegral.integral_sub intervalIntegrable_const ((continuous_inner hf _ _).intervalIntegrable _ _), h0, cellInt]
  rw [h1, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun x hx => ?_).trans (le_of_eq ?_)
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun y hy => ?_).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; exact h x y (hu hx) (hu hy)
    · have : (k.2 : ℝ) + 1 / 2 - (k.2 - 1 / 2) = 1 := by ring
      rw [this, abs_one, mul_one]
  · have : (k.1 : ℝ) + 1 / 2 - (k.1 - 1 / 2) = 1 := by ring
    rw [this, abs_one, mul_one]

end Cell

/-! #### The continuum -/

section Continuum

/-- The propagator `1/(1 + |p|²)` as a function of `x = p L/(2π)`. -/
noncomputable def contS (L x y : ℝ) : ℝ := (1 + (2 * Real.pi / L * x) ^ 2 + (2 * Real.pi / L * y) ^ 2)⁻¹

lemma contS_int (L : ℝ) (k : ℤ × ℤ) : contS L k.1 k.2 = spec L k := by rw [contS, spec, psq]; congr 1; ring

lemma continuous_contS (L : ℝ) : Continuous (Function.uncurry (contS L)) := by
  exact cont_inv (f := fun p : ℝ × ℝ => 1 + (2 * Real.pi / L * p.1) ^ 2 + (2 * Real.pi / L * p.2) ^ 2) (by fun_prop) fun p => by positivity

/-- The constant in the estimate for one cell. -/
noncomputable def cellC (L : ℝ) : ℝ := 4 * (Real.pi / L) * (1 + 2 * (Real.pi / L)) ^ 3

lemma cellC_nonneg {L : ℝ} (hL : 0 < L) : 0 ≤ cellC L := by unfold cellC; have := Real.pi_pos; positivity

lemma abs_spec_sub_cellInt_le {L : ℝ} (hL : 0 < L) (k : ℤ × ℤ) : |spec L k - cellInt (contS L) k| ≤ cellC L * cc L k ^ 3 := by
  have hpi := Real.pi_pos
  rw [← contS_int]
  refine abs_sub_cellInt_le (continuous_contS L) k fun x y hx hy => ?_
  have hη : ∀ {c z : ℝ}, |c - z| ≤ 1 / 2 → |2 * Real.pi / L * c - 2 * Real.pi / L * z| ≤ Real.pi / L := fun {c z} h => by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc 2 * Real.pi / L * |c - z| ≤ 2 * Real.pi / L * (1 / 2) := by gcongr
      _ = Real.pi / L := by ring
  refine (abs_inv_sub_inv_le (by positivity) (hη hx) (hη hy)).trans (le_of_eq ?_)
  have h1 : (1 + (2 * Real.pi / L * k.1) ^ 2 + (2 * Real.pi / L * k.2) ^ 2)⁻¹ = spec L k := contS_int L k
  rw [h1, cellC, cc]

/-- **The difference of the variances on the torus and in the plane**: `L⁻² ∑_k [1/(|p_k|² + 1) - mean over the cell of p_k]`. -/
noncomputable def shift (L : ℝ) : ℝ := (∑' k, (spec L k - cellInt (contS L) k)) / L ^ 2

lemma summable_shift {L : ℝ} (hL : 0 < L) : Summable fun k => spec L k - cellInt (contS L) k :=
  Summable.of_norm_bounded ((summable_cc_cube hL).mul_left (cellC L)) fun k => by rw [Real.norm_eq_abs]; exact abs_spec_sub_cellInt_le hL k

/-- Unit intervals around the integers from `-M` to `M`. -/
lemma sum_Icc_intervals {g : ℝ → ℝ} (hg : Continuous g) (M : ℕ) :
    ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), g x = ∫ x in (-((M : ℝ) + 1 / 2))..((M : ℝ) + 1 / 2), g x := by
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume) (a := fun j : ℕ => (j : ℝ) - ((M : ℝ) + 1 / 2)) (n := 2 * M + 1)
    fun k _ => hg.intervalIntegrable _ _
  have h2 : ((2 * M + 1 : ℕ) : ℝ) - ((M : ℝ) + 1 / 2) = (M : ℝ) + 1 / 2 := by push_cast; ring
  have h3 : ((0 : ℕ) : ℝ) - ((M : ℝ) + 1 / 2) = -((M : ℝ) + 1 / 2) := by push_cast; ring
  rw [h2, h3] at h1
  rw [← h1]
  symm
  refine Finset.sum_nbij (fun j : ℕ => (j : ℤ) - M) (fun j hj => ?_) (fun a _ b _ h => ?_) (fun n hn => ?_) fun j _ => ?_
  · rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · simpa using h
  · rw [Finset.mem_coe, Finset.mem_Icc] at hn
    exact ⟨(n + M).toNat, by rw [Finset.mem_coe, Finset.mem_range]; omega, by change (((n + M).toNat : ℕ) : ℤ) - M = n; omega⟩
  · congr 1 <;> push_cast <;> ring

/-- The cells of the momenta `|k₁|, |k₂| ≤ M` fill a square. -/
lemma sum_cellInt {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (M : ℕ) :
    ∑ k ∈ cube M, cellInt f k = ∫ x in (-((M : ℝ) + 1 / 2))..((M : ℝ) + 1 / 2), ∫ y in (-((M : ℝ) + 1 / 2))..((M : ℝ) + 1 / 2), f x y := by
  rw [cube, Finset.sum_product]
  have h1 : ∀ n : ℤ, ∑ m ∈ Finset.Icc (-(M : ℤ)) M, cellInt f (n, m) =
      ∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), ∫ y in (-((M : ℝ) + 1 / 2))..((M : ℝ) + 1 / 2), f x y := fun n => by
    simp only [cellInt]
    rw [← intervalIntegral.integral_finsetSum fun m _ => (continuous_inner hf _ _).intervalIntegrable _ _]
    exact intervalIntegral.integral_congr fun x _ => sum_Icc_intervals (hf.comp (Continuous.prodMk_right x)) M
  simp_rw [h1]
  exact sum_Icc_intervals (continuous_inner hf _ _) M

/-- The variance in the plane with a sharp cutoff as an integral over the cells. -/
lemma planeVar_cutoff {L : ℝ} (hL : 0 < L) (M : ℕ) : planeVar (cutoff L M) = (∑ k ∈ cube M, cellInt (contS L) k) / L ^ 2 := by
  have hpi := Real.pi_pos
  set c : ℝ := 2 * Real.pi / L with hc
  have hc0 : 0 < c := by positivity
  have hcut : cutoff L M = c * ((M : ℝ) + 1 / 2) := by rw [cutoff, hc]; ring
  have hcut0 : 0 ≤ cutoff L M := by rw [hcut]; positivity
  set G : ℝ → ℝ → ℝ := fun p q => (p ^ 2 + q ^ 2 + 1)⁻¹ / (2 * Real.pi) ^ 2 with hG
  have hGc : Continuous (Function.uncurry G) :=
    (cont_inv (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 + 1) (by fun_prop) fun p => by positivity).div_const _
  have h1 : planeVar (cutoff L M) = ∫ p in (-(cutoff L M))..(cutoff L M), ∫ q in (-(cutoff L M))..(cutoff L M), G p q := by
    rw [planeVar, Measure.volume_eq_prod, setIntegral_prod (f := fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2 + 1)⁻¹ / (2 * Real.pi) ^ 2)
      (by rw [← Measure.volume_eq_prod]; exact (show Continuous fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2 + 1)⁻¹ / (2 * Real.pi) ^ 2 from hGc).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  have h2 : ∀ g : ℝ → ℝ, ∫ p in (-(cutoff L M))..(cutoff L M), g p = c * ∫ x in (-((M : ℝ) + 1 / 2))..((M : ℝ) + 1 / 2), g (c * x) := fun g => by
    rw [intervalIntegral.integral_comp_mul_left (fun x => g x) hc0.ne', hcut, mul_neg, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  rw [h1, h2, sum_cellInt (continuous_contS L)]
  simp_rw [h2]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, eq_div_iff (by positivity)]
  have h3 : ∀ x y : ℝ, G (c * x) (c * y) = ((2 * Real.pi) ^ 2)⁻¹ * contS L x y := fun x y => by
    rw [hG, contS]; dsimp only; rw [div_eq_inv_mul]; congr 2; ring
  simp_rw [h3, intervalIntegral.integral_const_mul]
  rw [hc]; field_simp

/-- **`shift L` is the limit of the differences of the variances with the same cutoff.** -/
theorem tendsto_var_sub {L : ℝ} (hL : 0 < L) : Tendsto (fun M => torusVar L M - planeVar (cutoff L M)) atTop (𝓝 (shift L)) := by
  have h1 := ((summable_shift hL).hasSum.comp tendsto_cube).div_const (L ^ 2)
  refine h1.congr fun M => ?_
  rw [Function.comp_apply, planeVar_cutoff hL, torusVar, Finset.sum_sub_distrib, sub_div]

end Continuum

end TorusField

/-! ### The variance of the lattice field against the infinite lattice; the two normal orderings; large tori -/

namespace TorusField

/-! #### The lattice -/

section LatticeVariance

/-- **The variance of the free lattice field in the infinite plane**, lattice of spacing `a`, mass one:
`(2π)⁻² ∫∫ ds dt / (a² + 4 sin² (s/2) + 4 sin² (t/2))` over `|s|, |t| ≤ π`. -/
noncomputable def planeVarLat (a : ℝ) : ℝ :=
  (∫ s in (-Real.pi)..Real.pi, ∫ t in (-Real.pi)..Real.pi, (a ^ 2 + 4 * Real.sin (s / 2) ^ 2 + 4 * Real.sin (t / 2) ^ 2)⁻¹) / (2 * Real.pi) ^ 2

/-- The lattice propagator `1/(1 + k̂²)` as a function of a real momentum `x = k`. -/
noncomputable def latS (L : ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  (1 + (2 * (N / L) * Real.sin (Real.pi * x / N)) ^ 2 + (2 * (N / L) * Real.sin (Real.pi * y / N)) ^ 2)⁻¹

lemma continuous_latS (L : ℝ) (N : ℕ) : Continuous (Function.uncurry (latS L N)) := by
  exact cont_inv (f := fun p : ℝ × ℝ => 1 + (2 * (N / L) * Real.sin (Real.pi * p.1 / N)) ^ 2 + (2 * (N / L) * Real.sin (Real.pi * p.2 / N)) ^ 2) (by fun_prop)
    fun p => by positivity

lemma latS_rep (L : ℝ) {N : ℕ} (k : Site N) : latS L N (rep k).1 (rep k).2 = lapSpec L k := by
  rw [latS, lapSpec, rep]; congr 1; ring

lemma latS_nonneg (L : ℝ) (N : ℕ) (x y : ℝ) : 0 ≤ latS L N x y := by unfold latS; positivity

lemma latS_le_one (L : ℝ) (N : ℕ) (x y : ℝ) : latS L N x y ≤ 1 :=
  inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (2 * (N / L) * Real.sin (Real.pi * x / N)), sq_nonneg (2 * (N / L) * Real.sin (Real.pi * y / N))])

/-- The estimate for one cell on the lattice, uniform in the number of points. -/
lemma abs_lapSpec_sub_cellInt_le {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N] (k : Site N) :
    |lapSpec L k - cellInt (latS L N) (rep k)| ≤ cellC L * Real.pi ^ 3 * cc L (rep k) ^ 3 := by
  have hpi := Real.pi_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h0 : |lapSpec L k - cellInt (latS L N) (rep k)| ≤ cellC L * Real.sqrt (lapSpec L k) ^ 3 := by
    rw [← latS_rep]
    refine abs_sub_cellInt_le (continuous_latS L N) (rep k) fun x y hx hy => ?_
    have hη : ∀ {c z : ℝ}, |c - z| ≤ 1 / 2 → |2 * (N / L) * Real.sin (Real.pi * c / N) - 2 * (N / L) * Real.sin (Real.pi * z / N)| ≤ Real.pi / L := fun {c z} h => by
      have hNL : 0 < 2 * ((N : ℝ) / L) := by positivity
      have hpN : 0 < Real.pi / N := by positivity
      rw [← mul_sub, abs_mul, abs_of_pos hNL]
      have h1 := Real.abs_sin_sub_sin_le (Real.pi * c / N) (Real.pi * z / N)
      have h2 : |Real.pi * c / N - Real.pi * z / N| = Real.pi / N * |c - z| := by
        rw [show Real.pi * c / N - Real.pi * z / N = Real.pi / N * (c - z) by ring, abs_mul, abs_of_pos hpN]
      have h3 : |Real.sin (Real.pi * c / N) - Real.sin (Real.pi * z / N)| ≤ Real.pi / N * (1 / 2) :=
        h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left h hpN.le)
      calc 2 * (N / L) * |Real.sin (Real.pi * c / N) - Real.sin (Real.pi * z / N)| ≤ 2 * (N / L) * (Real.pi / N * (1 / 2)) := mul_le_mul_of_nonneg_left h3 hNL.le
        _ = Real.pi / L := by field_simp
    exact (abs_inv_sub_inv_le (by positivity) (hη hx) (hη hy)).trans (le_of_eq (by rw [cellC]; rfl))
  refine h0.trans ?_
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 3) (cellC_nonneg hL)
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg hpi.le (cc_nonneg _ _), ?_⟩
  rw [mul_pow, cc_sq]
  exact lapSpec_le hL hL (by linarith) k

/-- Unit intervals around the representatives of `ℤ/N` fill a period. -/
lemma sum_zmod_intervals {g : ℝ → ℝ} (hg : Continuous g) {N : ℕ} [NeZero N] (hp : Function.Periodic g N) :
    ∑ n : ZMod N, ∫ x in ((n.valMinAbs : ℝ) - 1 / 2)..((n.valMinAbs : ℝ) + 1 / 2), g x = ∫ x in (-((N : ℝ) / 2))..((N : ℝ) / 2), g x := by
  have h1 : ∀ n : ZMod N, ∫ x in ((n.valMinAbs : ℝ) - 1 / 2)..((n.valMinAbs : ℝ) + 1 / 2), g x = ∫ x in ((n.val : ℝ) - 1 / 2)..((n.val : ℝ) + 1 / 2), g x := fun n => by
    rw [ZMod.valMinAbs_def_pos]
    split_ifs
    · norm_cast
    · have h2 := intervalIntegral.integral_comp_sub_right (a := (n.val : ℝ) - 1 / 2) (b := (n.val : ℝ) + 1 / 2) g (N : ℝ)
      simp only [hp.sub_eq] at h2
      rw [h2]; congr 1 <;> push_cast <;> ring
  have h3 : ∑ n : ZMod N, ∫ x in ((n.val : ℝ) - 1 / 2)..((n.val : ℝ) + 1 / 2), g x = ∑ j ∈ Finset.range N, ∫ x in ((j : ℝ) - 1 / 2)..(((j + 1 : ℕ) : ℝ) - 1 / 2), g x := by
    refine Finset.sum_nbij ZMod.val (fun n _ => Finset.mem_range.2 (ZMod.val_lt n)) (fun a _ b _ h => ZMod.val_injective N h) (fun j hj => ?_) fun n _ => ?_
    · exact ⟨(j : ZMod N), Finset.mem_coe.2 (Finset.mem_univ _), ZMod.val_natCast_of_lt (Finset.mem_range.1 (Finset.mem_coe.1 hj))⟩
    · congr 1; push_cast; ring
  rw [Finset.sum_congr rfl fun n _ => h1 n, h3,
    intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) - 1 / 2) fun k _ => hg.intervalIntegrable _ _]
  have h4 := hp.intervalIntegral_add_eq (((0 : ℕ) : ℝ) - 1 / 2) (-((N : ℝ) / 2))
  have h5 : ((0 : ℕ) : ℝ) - 1 / 2 + N = (N : ℝ) - 1 / 2 := by push_cast; ring
  have h6 : -((N : ℝ) / 2) + N = (N : ℝ) / 2 := by ring
  rw [h5, h6] at h4
  exact h4

lemma latS_periodic {N : ℕ} [NeZero N] (x : ℝ) : Real.sin (Real.pi * (x + N) / N) ^ 2 = Real.sin (Real.pi * x / N) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : Real.pi * (x + N) / N = Real.pi * x / N + Real.pi := by field_simp
  rw [h1, Real.sin_add_pi, neg_sq]

/-- The cells of all lattice momenta fill the Brillouin zone. -/
lemma sum_cellInt_latS (L : ℝ) {N : ℕ} [NeZero N] :
    ∑ k : Site N, cellInt (latS L N) (rep k) = ∫ x in (-((N : ℝ) / 2))..((N : ℝ) / 2), ∫ y in (-((N : ℝ) / 2))..((N : ℝ) / 2), latS L N x y := by
  have hf := continuous_latS L N
  have p1 : ∀ x, Function.Periodic (fun y => latS L N x y) N := fun x y => by
    simp only [latS, mul_pow, latS_periodic]
  have p2 : ∀ x y, latS L N (x + N) y = latS L N x y := fun x y => by simp only [latS, mul_pow, latS_periodic]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ n : ZMod N, ∑ m : ZMod N, cellInt (latS L N) (rep ((n, m) : Site N)) =
      ∫ x in ((n.valMinAbs : ℝ) - 1 / 2)..((n.valMinAbs : ℝ) + 1 / 2), ∫ y in (-((N : ℝ) / 2))..((N : ℝ) / 2), latS L N x y := fun n => by
    simp only [cellInt, rep]
    rw [← intervalIntegral.integral_finsetSum fun m _ => (continuous_inner hf _ _).intervalIntegrable _ _]
    exact intervalIntegral.integral_congr fun x _ => sum_zmod_intervals (hf.comp (Continuous.prodMk_right x)) (p1 x)
  simp_rw [h1]
  refine sum_zmod_intervals (continuous_inner hf _ _) fun x => ?_
  exact intervalIntegral.integral_congr fun y _ => p2 x y

/-- The variance of the infinite lattice as an integral over the cells. -/
lemma planeVarLat_eq {L : ℝ} (hL : 0 < L) (N : ℕ) [NeZero N] : planeVarLat (L / N) = (∑ k : Site N, cellInt (latS L N) (rep k)) / L ^ 2 := by
  have hpi := Real.pi_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set c : ℝ := 2 * Real.pi / N with hc
  have hc0 : 0 < c := by positivity
  have h1 : ∀ g : ℝ → ℝ, ∫ s in (-Real.pi)..Real.pi, g s = c * ∫ x in (-((N : ℝ) / 2))..((N : ℝ) / 2), g (c * x) := fun g => by
    have h2 : c * ((N : ℝ) / 2) = Real.pi := by rw [hc]; field_simp
    rw [intervalIntegral.integral_comp_mul_left (fun x => g x) hc0.ne', mul_neg, h2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  have h3 : ∀ x y : ℝ, ((L / N) ^ 2 + 4 * Real.sin (c * x / 2) ^ 2 + 4 * Real.sin (c * y / 2) ^ 2)⁻¹ = (N / L) ^ 2 * latS L N x y := fun x y => by
    have e1 : ∀ z : ℝ, c * z / 2 = Real.pi * z / N := fun z => by rw [hc]; ring
    rw [e1, e1, latS]
    have e2 : 1 + (2 * (N / L) * Real.sin (Real.pi * x / N)) ^ 2 + (2 * (N / L) * Real.sin (Real.pi * y / N)) ^ 2 =
        (N / L) ^ 2 * ((L / N) ^ 2 + 4 * Real.sin (Real.pi * x / N) ^ 2 + 4 * Real.sin (Real.pi * y / N) ^ 2) := by field_simp; ring
    rw [e2, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [sum_cellInt_latS, planeVarLat, h1]
  simp_rw [h1, h3, intervalIntegral.integral_const_mul]
  rw [hc]; field_simp

/-- A sum over the lattice momenta as a sum over `ℤ²`. -/
lemma sum_site_eq_tsum {N : ℕ} [NeZero N] (G : ℤ × ℤ → ℝ) : ∑ k : Site N, G (rep k) = ∑' q : ℤ × ℤ, if rep (red N q) = q then G q else 0 := by
  rw [tsum_eq_sum (s := Finset.univ.map ⟨rep, rep_injective (N := N)⟩)]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ => by simp only [Function.Embedding.coeFn_mk, red_rep, ite_true]
  · intro q hq
    rw [ite_eq_right]
    intro h
    exact hq (Finset.mem_map.2 ⟨red N q, Finset.mem_univ _, h⟩)

lemma tendsto_latS {L : ℝ} (x y : ℝ) : Tendsto (fun n : ℕ => latS L (n + 1) x y) atTop (𝓝 (contS L x y)) := by
  have h1 : ∀ z : ℝ, Tendsto (fun n : ℕ => 2 * (((n + 1 : ℕ) : ℝ) / L) * Real.sin (Real.pi * z / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (2 * Real.pi / L * z)) := fun z => by
    have h2 := (tendsto_mul_sin (tendsto_add_atTop_nat 1) (Real.pi * z)).const_mul (2 / L)
    have h3 : 2 / L * (Real.pi * z) = 2 * Real.pi / L * z := by ring
    rw [h3] at h2
    exact h2.congr fun n => by ring
  exact ((((h1 x).pow 2).const_add 1).add ((h1 y).pow 2)).inv₀ (by positivity)

lemma tendsto_cellInt_latS (L : ℝ) (q : ℤ × ℤ) : Tendsto (fun n : ℕ => cellInt (latS L (n + 1)) q) atTop (𝓝 (cellInt (contS L) q)) := by
  have hb : ∀ (n : ℕ) (x y : ℝ), ‖latS L (n + 1) x y‖ ≤ 1 := fun n x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (latS_nonneg _ _ _ _)]; exact latS_le_one _ _ _ _
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun n => (continuous_inner (continuous_latS L (n + 1)) _ _).aestronglyMeasurable) (Eventually.of_forall fun n => Eventually.of_forall fun x _ => ?_)
    intervalIntegrable_const (Eventually.of_forall fun x _ => ?_)
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun y _ => hb n x y).trans (le_of_eq ?_)
    have : (q.2 : ℝ) + 1 / 2 - (q.2 - 1 / 2) = 1 := by ring
    rw [this, abs_one, mul_one]
  · exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun n => ((continuous_latS L (n + 1)).comp (Continuous.prodMk_right x)).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun y _ => hb n x y) intervalIntegrable_const (Eventually.of_forall fun y _ => tendsto_latS x y)

/-- **The variance of the free lattice field on the torus, minus the one on the infinite lattice of the same spacing, tends to `shift L`**, the same number as
with a sharp cutoff in the continuum. -/
theorem tendsto_lapVar_sub {L : ℝ} (hL : 0 < L) :
    Tendsto (fun n : ℕ => (∑ k : Site (n + 1), lapSpec L k) / L ^ 2 - planeVarLat (L / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (shift L)) := by
  have h1 : ∀ n : ℕ, (∑ k : Site (n + 1), lapSpec L k) / L ^ 2 - planeVarLat (L / ((n + 1 : ℕ) : ℝ)) =
      (∑' q : ℤ × ℤ, if rep (red (n + 1) q) = q then latS L (n + 1) q.1 q.2 - cellInt (latS L (n + 1)) q else 0) / L ^ 2 := fun n => by
    rw [planeVarLat_eq hL, ← sub_div, ← Finset.sum_sub_distrib, ← sum_site_eq_tsum fun q => latS L (n + 1) q.1 q.2 - cellInt (latS L (n + 1)) q]
    simp_rw [latS_rep]
  simp_rw [h1]
  refine Tendsto.div_const (tendsto_tsum_of_dominated_convergence ((summable_cc_cube hL).mul_left (cellC L * Real.pi ^ 3)) (fun q => ?_)
    (Eventually.of_forall fun n q => ?_)) _
  · have h2 := (tendsto_latS (L := L) (q.1 : ℝ) q.2).sub (tendsto_cellInt_latS L q)
    rw [contS_int] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * sup q)] with n hn
    rw [ite_eq_left (rep_red (by omega))]
  · by_cases h : rep (red (n + 1) q) = q
    · rw [ite_eq_left h, Real.norm_eq_abs]
      have h3 := abs_lapSpec_sub_cellInt_le hL (red (n + 1) q)
      rw [← latS_rep, h] at h3
      exact h3
    · rw [ite_eq_right h, norm_zero]
      have h3 := cellC_nonneg hL
      have h4 := cc_nonneg L q
      have := Real.pi_pos
      positivity

end LatticeVariance

/-! #### The two normal orderings -/

section Orderings

variable {L : ℝ}

/-- The limit in `L²` is unique. -/
lemma L2lim_ae_eq {E : Type*} [NormedAddCommGroup E] {f : ℕ → Noise → E} {F : Noise → E} (hF : MemLp F 2 noise)
    (h : Tendsto (fun n => eLpNorm (f n - F) 2 noise) atTop (𝓝 0)) : L2lim f =ᵐ[noise] F := by
  have hex : ∃ F : Noise → E, MemLp F 2 noise ∧ Tendsto (fun n => eLpNorm (f n - F) 2 noise) atTop (𝓝 0) := ⟨F, hF, h⟩
  have h1 : L2lim f = hex.choose := by unfold L2lim; exact dite_eq_left hex
  obtain ⟨h2, h3⟩ := hex.choose_spec
  rw [← h1] at h2 h3
  have h4 : Tendsto (fun n => eLpNorm (f n - L2lim f) 2 noise + eLpNorm (f n - F) 2 noise) atTop (𝓝 0) := by simpa using h3.add h
  have h5 : eLpNorm (L2lim f - F) 2 noise = 0 := by
    refine le_antisymm (ge_of_tendsto h4 (Eventually.of_forall fun n => ?_)) bot_le
    have h6 : L2lim f - F = -(f n - L2lim f) + (f n - F) := by abel
    rw [h6]
    refine (eLpNorm_add_le one_le_two).trans (le_of_eq ?_)
    rw [eLpNorm_neg]
  have h7 := (eLpNorm_eq_zero_iff two_ne_zero).1 h5
  filter_upwards [h7] with ξ hξ
  exact sub_eq_zero.1 hξ

lemma spec_zero (L : ℝ) : cc L 0 = 1 := by simp [cc, spec, psq]

lemma integral_mode (hL : 0 < L) (k : ℤ × ℤ) : ∫ x in box L, mode L k x = if k = 0 then L else 0 := by
  simp_rw [mode_eq]
  rw [integral_div, int_wave hL]
  split_ifs
  · field_simp
  · simp

/-- The integral of the field over the torus is `L ξ_0`. -/
lemma integral_field (hL : 0 < L) (M : ℕ) (ξ : Noise) : ∫ x in box L, field L M ξ x = L * ξ 0 := by
  simp only [field]
  rw [integral_finsetSum _ fun k _ => (integrableOn_box (continuous_mode L k) L).const_mul _]
  simp_rw [integral_const_mul, integral_mode hL]
  rw [Finset.sum_eq_single (0 : ℤ × ℤ)]
  · have h1 := spec_zero L
    rw [cc] at h1
    rw [h1, ite_eq_left rfl]; ring
  · intro k _ hk; rw [ite_eq_right hk, mul_zero]
  · intro h; exact absurd (mem_cube.2 (by simp [sup])) h

lemma continuous_field (L : ℝ) (M : ℕ) (ξ : Noise) : Continuous (field L M ξ) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_mode L k)

/-- The two normal orderings with cutoff. -/
lemma cubicM_eq (hL : 0 < L) (M : ℕ) (ξ : Noise) :
    cubicM L M ξ = cubicTM L M ξ + 3 * (torusVar L M - planeVar (cutoff L M)) * (L * ξ 0) := by
  have hc := continuous_field L M ξ
  have h1 : ∀ v : ℝ, ∫ x in box L, (field L M ξ x ^ 3 - 3 * v * field L M ξ x) = (∫ x in box L, field L M ξ x ^ 3) - 3 * v * (L * ξ 0) := fun v => by
    have i1 : IntegrableOn (fun x => field L M ξ x ^ 3) (box L) := integrableOn_box (hc.pow 3) L
    have i2 : IntegrableOn (fun x => 3 * v * field L M ξ x) (box L) := (integrableOn_box hc L).const_mul _
    rw [integral_sub i1 i2, integral_const_mul, integral_field hL]
  rw [cubicM, cubicTM, h1, h1]; ring

lemma memLp_xi_zero : MemLp (fun ξ : Noise => ξ 0) 2 noise := by
  have h1 := stdNormal_xi.memLp_lin_pow {0} (fun _ => 1) 1
  simpa [lin, xi] using h1

/-- **The cubic term with the normal ordering of the plane** is the one of the torus plus `3 shift L ∫ φ`. -/
theorem cubic_ae_eq (hL : 0 < L) : cubic L =ᵐ[noise] fun ξ => cubicT L ξ + 3 * shift L * (L * ξ 0) := by
  obtain ⟨c1, c2⟩ := cubicT_spec hL
  have hx : MemLp (fun ξ : Noise => L * ξ 0) 2 noise := memLp_xi_zero.const_mul L
  refine L2lim_ae_eq (c1.add (hx.const_mul (3 * shift L))) ?_
  have h1 : ∀ M, cubicM L M - (fun ξ => cubicT L ξ + 3 * shift L * (L * ξ 0)) =
      (cubicTM L M - cubicT L) + (3 * ((torusVar L M - planeVar (cutoff L M)) - shift L)) • fun ξ : Noise => L * ξ 0 := fun M => by
    ext ξ; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cubicM_eq hL]; ring
  have h2 : Tendsto (fun M => ‖3 * ((torusVar L M - planeVar (cutoff L M)) - shift L)‖ₑ * eLpNorm (fun ξ : Noise => L * ξ 0) 2 noise) atTop (𝓝 0) := by
    have h3 : Tendsto (fun M => 3 * ((torusVar L M - planeVar (cutoff L M)) - shift L)) atTop (𝓝 0) := by
      simpa using ((tendsto_var_sub hL).sub_const (shift L)).const_mul 3
    have h4 := (continuous_eNorm.tendsto _).comp h3
    rw [eNorm_zero] at h4
    have h5 := ENNReal.Tendsto.mul_const h4 (Or.inr hx.ne) (b := eLpNorm (fun ξ : Noise => L * ξ 0) 2 noise)
    simpa using h5
  have h6 := c2.add h2
  rw [add_zero] at h6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ => bot_le) fun M => ?_
  dsimp only
  rw [h1 M]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl (eLpNorm_const_smul_le))

/-- Bounded measurable functions satisfy the inequality of Bessel. -/
lemma bessel_of_bounded (hL : 0 < L) {ζ : ℝ × ℝ → ℂ} {B : ℝ} (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (M : ℕ) :
    ∑ k ∈ cube M, ‖fc L ζ k‖ ^ 2 ≤ L ^ 2 * B ^ 2 := by
  refine bessel_of_tendsto (α := ℕ) (l := atTop) hL (Li := fun _ => L) tendsto_const_nhds (N := fun n => n + 1) (tendsto_add_atTop_nat 1)
    (ζi := fun n => cellMean L ζ) (Eventually.of_forall fun n x => norm_cellMean_le hL hB x) (fun k => ?_) M
  refine (tendsto_coef_cellMean (α := ℕ) (l := atTop) hL (Li := fun _ => L) tendsto_const_nhds (N := fun n => n + 1) (tendsto_add_atTop_nat 1) hm hB k).congr fun n => ?_
  exact (lfc_red hL _ _).symm

/-- A constant added to `ζ`. -/
theorem smeared_add_const (hL : 0 < L) {ζ : ℝ × ℝ → ℂ} {B : ℝ} (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) (c : ℂ) :
    smeared L (fun x => ζ x + c) =ᵐ[noise] fun ξ => smeared L ζ ξ + c * ((L * ξ 0 : ℝ) : ℂ) := by
  have hζ := integrableOn_of_bounded hm hB L
  obtain ⟨s1, s2⟩ := smeared_spec hL hζ (bessel_of_bounded hL hm hB)
  have hx : MemLp (fun ξ : Noise => ((L * ξ 0 : ℝ) : ℂ)) 2 noise := (memLp_xi_zero.const_mul L).ofReal (K := ℂ)
  refine L2lim_ae_eq (s1.add (hx.const_mul c)) (s2.congr fun M => ?_)
  congr 1
  ext ξ
  have hc : Continuous fun x => (field L M ξ x : ℂ) := Complex.continuous_ofReal.comp (continuous_field L M ξ)
  have h1 : IntegrableOn (fun x => ζ x * (field L M ξ x : ℂ)) (box L) := by
    have h2 : ∀ x, ζ x * (field L M ξ x : ℂ) = ∑ k ∈ cube M, (Real.sqrt (spec L k) * ξ k : ℂ) * (ζ x * (mode L k x : ℂ)) := fun x => by
      rw [field, Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by push_cast; ring
    simp_rw [h2]
    exact integrable_finsetSum _ fun k _ => (integrable_mul_mode hζ k).const_mul _
  have h3 : smearedM L (fun x => ζ x + c) M ξ = smearedM L ζ M ξ + c * ((L * ξ 0 : ℝ) : ℂ) := by
    simp only [smearedM, add_mul]
    rw [integral_add h1 ((integrableOn_box hc L).const_mul c), integral_const_mul, integral_complex_ofReal, integral_field hL]
  simp only [Pi.sub_apply, h3]; ring

/-- **The partition function of the paper and the one with the normal ordering of the torus**: `Z_{g,L}[ζ] = ZT_{g,L}[ζ + 3 shift L]`. -/
theorem Z_eq_ZT (g : ℝ) (hL : 0 < L) {ζ : ℝ × ℝ → ℂ} {B : ℝ} (hm : Measurable ζ) (hB : ∀ y, ‖ζ y‖ ≤ B) :
    Z g L ζ = ZT g L fun x => ζ x + ((3 * shift L : ℝ) : ℂ) := by
  refine integral_congr_ae ?_
  filter_upwards [cubic_ae_eq hL, smeared_add_const hL hm hB ((3 * shift L : ℝ) : ℂ)] with ξ h1 h2
  rw [h1, h2]; congr 3; push_cast; ring

end Orderings

/-! #### Large tori -/

section LargeTori

lemma sum_inv_sq_le {L : ℝ} (hL : 1 ≤ L) (m : ℕ) : ∑ n ∈ Finset.range m, ((L + n) ^ 2)⁻¹ ≤ 2 / L := by
  have h1 : ∑ n ∈ Finset.range m, ((L + n) ^ 2)⁻¹ ≤ (L - 1 / 2)⁻¹ - (L + m - 1 / 2)⁻¹ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h2 : ((L + m) ^ 2)⁻¹ ≤ (L + m - 1 / 2)⁻¹ - (L + ((m + 1 : ℕ) : ℝ) - 1 / 2)⁻¹ := by
        have h3 : 0 < L + m - 1 / 2 := by linarith
        have h4 : L + ((m + 1 : ℕ) : ℝ) - 1 / 2 = L + m + 1 / 2 := by push_cast; ring
        have h5 : 0 < L + m + 1 / 2 := by linarith
        rw [h4, inv_sub_inv h3.ne' h5.ne', inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  refine h1.trans ?_
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : 0 < (L + m - 1 / 2)⁻¹ := inv_pos.2 (by linarith)
  have h3 : (L - 1 / 2)⁻¹ ≤ 2 / L := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  linarith

/-- `L⁻² ∑_k (|p_k|² + 1)^(-3/2)` is bounded for `L ≥ 1`. -/
lemma tsum_cc_cube_le {L : ℝ} (hL : 1 ≤ L) : ∑' k, cc L k ^ 3 ≤ 64 * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hpi := Real.pi_pos
  -- one term
  have h1 : ∀ k : ℤ × ℤ, cc L k ^ 3 ≤ 4 * L ^ 3 * ((L + sup k) ^ 3)⁻¹ := fun k => by
    set n : ℝ := (sup k : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have h2 : cc L k ≤ (3 / 2) * (L / (L + n)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h3 := sup_sq_le k
      have h4 : 0 < psq L k + 1 := by have := psq_nonneg L k; linarith
      rw [spec, inv_eq_one_div, mul_pow, div_pow L (L + n) 2, div_le_iff₀ h4]
      have h5 : n ^ 2 / L ^ 2 ≤ psq L k := by
        rw [psq, div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
        have e1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
        have e2 : 0 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by positivity
        calc n ^ 2 ≤ 1 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by rw [one_mul]; exact h3
          _ ≤ (2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := mul_le_mul_of_nonneg_right e1 e2
      have h6 : (1 : ℝ) ≤ (3 / 2) ^ 2 * (L ^ 2 / (L + n) ^ 2) * (n ^ 2 / L ^ 2 + 1) := by
        have h7 : (3 / 2 : ℝ) ^ 2 * (L ^ 2 / (L + n) ^ 2) * (n ^ 2 / L ^ 2 + 1) = 9 / 4 * (n ^ 2 + L ^ 2) / (L + n) ^ 2 := by field_simp; ring
        rw [h7, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (L - n)]
      refine h6.trans ?_
      gcongr
    calc cc L k ^ 3 ≤ ((3 / 2) * (L / (L + n))) ^ 3 := pow_le_pow_left₀ (cc_nonneg L k) h2 3
      _ = 27 / 8 * L ^ 3 * ((L + n) ^ 3)⁻¹ := by rw [mul_pow, div_pow L (L + n) 3, div_eq_mul_inv]; norm_num; ring
      _ ≤ 4 * L ^ 3 * ((L + n) ^ 3)⁻¹ := by gcongr; norm_num
  -- finite sums
  refine (summable_cc_cube hL0).tsum_le_of_sum_le fun S => ?_
  obtain ⟨M, hM⟩ := (tendsto_cube.eventually (eventually_ge_atTop S)).exists
  have h2 : ∑ k ∈ S, cc L k ^ 3 ≤ ∑ k ∈ cube M, 4 * L ^ 3 * ((L + sup k) ^ 3)⁻¹ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hM fun k _ _ => pow_nonneg (cc_nonneg L k) 3).trans (Finset.sum_le_sum fun k _ => h1 k)
  refine h2.trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := sup) (t := Finset.range (M + 1)) fun k hk => Finset.mem_range.2 (Nat.lt_succ_of_le (mem_cube.1 hk))]
  have h3 : ∀ n ∈ Finset.range (M + 1), ∑ k ∈ cube M with sup k = n, ((L + sup k) ^ 3)⁻¹ ≤ 8 * ((L + n) ^ 2)⁻¹ := fun n _ => by
    have h4 : ∑ k ∈ cube M with sup k = n, ((L + sup k) ^ 3)⁻¹ = ((cube M).filter fun k => sup k = n).card * ((L + n) ^ 3)⁻¹ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
    have h5 : (((cube M).filter fun k => sup k = n).card : ℝ) ≤ 8 * ((n : ℝ) + 1) := by
      have h6 : ((cube M).filter fun k => sup k = n) ⊆ Finset.box n := fun k hk => Int.mem_box.2 (Finset.mem_filter.1 hk).2
      have h7 : ((Finset.box (α := ℤ × ℤ) n).card : ℝ) ≤ 8 * ((n : ℝ) + 1) := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp
        · rw [Int.card_box h.ne']; push_cast; linarith
      exact (by exact_mod_cast Finset.card_le_card h6 : (((cube M).filter fun k => sup k = n).card : ℝ) ≤ _).trans h7
    rw [h4]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h8 : 0 < L + n := by linarith
    calc (((cube M).filter fun k => sup k = n).card : ℝ) * ((L + n) ^ 3)⁻¹ ≤ 8 * (L + n) * ((L + n) ^ 3)⁻¹ := by
          refine mul_le_mul_of_nonneg_right (h5.trans ?_) (by positivity); linarith
      _ = 8 * ((L + n) ^ 2)⁻¹ := by field_simp
  calc 4 * L ^ 3 * ∑ n ∈ Finset.range (M + 1), ∑ k ∈ cube M with sup k = n, ((L + sup k) ^ 3)⁻¹
      ≤ 4 * L ^ 3 * ∑ n ∈ Finset.range (M + 1), 8 * ((L + n) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h3) (by positivity)
    _ ≤ 4 * L ^ 3 * (8 * (2 / L)) := by rw [← Finset.mul_sum]; gcongr; exact sum_inv_sq_le hL _
    _ = 64 * L ^ 2 := by field_simp; ring

/-- **The difference of the two normal orderings vanishes for large tori**: `|shift L| ≤ C/L`. -/
theorem abs_shift_le {L : ℝ} (hL : 1 ≤ L) : |shift L| ≤ 256 * Real.pi * (1 + 2 * Real.pi) ^ 3 / L := by
  have hL0 : 0 < L := by linarith
  have hpi := Real.pi_pos
  have h1 : |∑' k, (spec L k - cellInt (contS L) k)| ≤ cellC L * ∑' k, cc L k ^ 3 := by
    rw [← Real.norm_eq_abs, ← tsum_mul_left]
    exact tsum_of_norm_bounded ((summable_cc_cube hL0).mul_left _).hasSum fun k => by rw [Real.norm_eq_abs]; exact abs_spec_sub_cellInt_le hL0 k
  have h2 : cellC L ≤ 4 * (Real.pi / L) * (1 + 2 * Real.pi) ^ 3 := by
    have h3 : Real.pi / L ≤ Real.pi := div_le_self hpi.le hL
    rw [cellC]; gcongr
  rw [shift, abs_div, abs_of_pos (by positivity : 0 < L ^ 2), div_le_iff₀ (by positivity)]
  calc |∑' k, (spec L k - cellInt (contS L) k)| ≤ cellC L * ∑' k, cc L k ^ 3 := h1
    _ ≤ 4 * (Real.pi / L) * (1 + 2 * Real.pi) ^ 3 * (64 * L ^ 2) :=
        mul_le_mul h2 (tsum_cc_cube_le hL) (tsum_nonneg fun k => pow_nonneg (cc_nonneg L k) 3) (by positivity)
    _ = 256 * Real.pi * (1 + 2 * Real.pi) ^ 3 / L * L ^ 2 := by ring

theorem tendsto_shift : Tendsto shift atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := 256 * Real.pi * (1 + 2 * Real.pi) ^ 3)).div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop 1] with L hL
  rw [Real.norm_eq_abs]; exact abs_shift_le hL

end LargeTori

end TorusField

/-! ### Exact sums over one component of the momentum -/

namespace TorusField

/-! #### The function `u(A)` with `2 cosh u = 2 + A` -/

section Rapidity

/-- The solution `u ≥ 0` of `2 cosh u = 2 + A`, that is, `4 sinh² (u/2) = A`. -/
noncomputable def uu (A : ℝ) : ℝ := 2 * Real.arsinh (Real.sqrt A / 2)

/-- `1/√(A (A + 4))`, the derivative of `u(A)`. -/
noncomputable def uu' (A : ℝ) : ℝ := (Real.sqrt (A * (A + 4)))⁻¹

lemma continuous_uu : Continuous uu := continuous_const.mul (Real.continuous_arsinh.comp (Real.continuous_sqrt.div_const 2))

lemma cosh_uu {A : ℝ} (hA : 0 ≤ A) : Real.cosh (uu A) = 1 + A / 2 := by
  rw [uu, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh, div_pow, Real.sq_sqrt hA]; ring

lemma uu_pos {A : ℝ} (hA : 0 < A) : 0 < uu A := by
  have h1 : 0 < Real.arsinh (Real.sqrt A / 2) := Real.arsinh_pos_iff.2 (by have := Real.sqrt_pos.2 hA; positivity)
  rw [uu]; linarith

lemma uu_zero : uu 0 = 0 := by simp [uu]

lemma exp_uu_add {A : ℝ} (hA : 0 ≤ A) : Real.exp (uu A) + (Real.exp (uu A))⁻¹ = 2 + A := by
  have h1 := cosh_uu hA
  rw [Real.cosh_eq, Real.exp_neg] at h1; linarith

lemma hasDerivAt_uu {A : ℝ} (hA : 0 < A) : HasDerivAt uu (uu' A) A := by
  have h1 := (Real.hasDerivAt_arsinh (Real.sqrt A / 2)).comp A ((Real.hasDerivAt_sqrt hA.ne').div_const 2)
  have h2 := h1.const_mul 2
  refine h2.congr_deriv ?_
  have hs := Real.sqrt_pos.2 hA
  have h3 : Real.sqrt (1 + (Real.sqrt A / 2) ^ 2) = Real.sqrt (A + 4) / 2 := by
    rw [div_pow, Real.sq_sqrt hA.le, show (1 : ℝ) + A / 2 ^ 2 = (A + 4) / 2 ^ 2 by ring, Real.sqrt_div' _ (by positivity), Real.sqrt_sq two_pos.le]
  have h4 : 0 < Real.sqrt (A + 4) := Real.sqrt_pos.2 (by linarith)
  rw [h3, uu', Real.sqrt_mul hA.le]
  field_simp

lemma uu'_nonneg (A : ℝ) : 0 ≤ uu' A := inv_nonneg.2 (Real.sqrt_nonneg _)

lemma uu'_le {A : ℝ} (hA : 0 < A) : uu' A ≤ (2 * Real.sqrt A)⁻¹ := by
  have hs := Real.sqrt_pos.2 hA
  have h1 : 2 * Real.sqrt A = Real.sqrt (A * 4) := by
    rw [Real.sqrt_mul hA.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]; ring
  rw [uu', h1]
  exact inv_anti₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (by nlinarith))

/-- `u(A) ≥ √A/4` for `A ≤ 9`. -/
lemma uu_ge {A : ℝ} (hA9 : A ≤ 9) : Real.sqrt A / 4 ≤ uu A := by
  set r := Real.sqrt A with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr3 : r ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; exact hA9⟩
  have h1 : 1 + r ≤ Real.exp (uu A) := by
    have h2 : Real.exp (uu A) = (r / 2 + Real.sqrt (1 + (r / 2) ^ 2)) ^ 2 := by
      rw [uu, ← hr, ← Real.exp_arsinh, ← Real.exp_nat_mul]; norm_cast
    have h3 : 1 ≤ Real.sqrt (1 + (r / 2) ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (r / 2)])
    rw [h2]; nlinarith
  have h2 : Real.log (1 + r) ≤ uu A := by rw [← Real.log_exp (uu A)]; exact Real.log_le_log (by linarith) h1
  have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + r by linarith)
  have h4 : r / 4 ≤ 1 - (1 + r)⁻¹ := by
    have h5 : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp; ring
    rw [h5]; exact div_le_div_of_nonneg_left hr0 (by linarith) (by linarith)
  linarith

end Rapidity

/-! #### The product over one component -/

section Product

variable {N : ℕ} [NeZero N]

/-- `∏_k (z - e^{2π i k/N}) = z^N - 1`. -/
lemma prod_sub_char (z : ℂ) : ∏ k : ZMod N, (z - ZMod.stdAddChar k) = z ^ N - 1 := by
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hprim := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have h1 := congrArg (Polynomial.eval z) (Polynomial.X_pow_sub_one_eq_prod hN hprim)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C] at h1
  rw [h1]
  have h2 : ∀ k : ZMod N, (ZMod.stdAddChar k : ℂ) ∈ Polynomial.nthRootsFinset N (1 : ℂ) := fun k => by
    rw [Polynomial.mem_nthRootsFinset hN, ← AddChar.map_nsmul_eq_pow]; simp
  have h3 : Finset.univ.image (fun k : ZMod N => (ZMod.stdAddChar k : ℂ)) = Polynomial.nthRootsFinset N (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hw; exact h2 k
    · rw [hprim.card_nthRootsFinset, Finset.card_image_of_injective _ ZMod.injective_stdAddChar, Finset.card_univ, ZMod.card]
  rw [← h3, Finset.prod_image fun a _ b _ h => ZMod.injective_stdAddChar h]

/-- `4 sin² (π k/N)` for a component `k` of a lattice momentum. -/
noncomputable def sn (k : ZMod N) : ℝ := 4 * Real.sin (Real.pi * k.valMinAbs / N) ^ 2

omit [NeZero N] in
lemma sn_nonneg (k : ZMod N) : 0 ≤ sn k := by unfold sn; positivity

/-- `∏_k (A + 4 sin² (π k/N)) = (e^{Nu} - 1)² e^{-Nu}`. -/
lemma prod_sn {A : ℝ} (hA : 0 < A) : Real.exp (uu A) ^ N * ∏ k : ZMod N, (A + sn k) = (Real.exp (uu A) ^ N - 1) ^ 2 := by
  set X := Real.exp (uu A) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have h1 : ∀ k : ZMod N, X * (A + sn k) = Complex.normSq ((X : ℂ) - ZMod.stdAddChar k) := fun k => by
    have h2 : Complex.normSq (ZMod.stdAddChar k : ℂ) = 1 := by rw [Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe]; norm_num
    rw [Complex.normSq_sub, h2, Complex.normSq_ofReal, Complex.re_ofReal_mul, Complex.conj_re]
    have h3 := two_sub_ec k
    have h4 := exp_uu_add hA.le
    rw [← hX] at h4
    have h5 : X ^ 2 + 1 = (2 + A) * X := by rw [← h4]; field_simp
    rw [sn]; linear_combination (-X) * h3 - h5
  have h6 : X ^ N * ∏ k : ZMod N, (A + sn k) = ∏ k : ZMod N, X * (A + sn k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
  rw [h6, Finset.prod_congr rfl fun k _ => h1 k, ← map_prod, prod_sub_char]
  have h7 : (X : ℂ) ^ N - 1 = ((X ^ N - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [h7, Complex.normSq_ofReal, sq]

/-- The correction `h(x) = -2 log (1 - e^{-x})` of a finite length. -/
noncomputable def hh (x : ℝ) : ℝ := -(2 * Real.log (1 - Real.exp (-x)))

/-- **Exact sum over one component of the momentum**: `∑_k log (A + 4 sin² (π k/N)) = N u(A) - h(N u(A))`. -/
theorem sum_log_sn {A : ℝ} (hA : 0 < A) : ∑ k : ZMod N, Real.log (A + sn k) = N * uu A - hh (N * uu A) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hu := uu_pos hA
  have h0 : ∀ k : ZMod N, A + sn k ≠ 0 := fun k => by have := sn_nonneg k; linarith
  have h1 := prod_sn (N := N) hA
  have h2 : Real.exp (uu A) ^ N = Real.exp (N * uu A) := by rw [Real.exp_nat_mul]
  rw [h2] at h1
  have h3 : 0 < 1 - Real.exp (-(N * uu A)) := by
    have : Real.exp (-(N * uu A)) < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos hN hu; linarith)
    linarith
  have h4 : Real.exp (N * uu A) - 1 = Real.exp (N * uu A) * (1 - Real.exp (-(N * uu A))) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 := congrArg Real.log h1
  rw [h4, Real.log_mul (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.2 fun k _ => h0 k), Real.log_prod fun k _ => h0 k, Real.log_exp, Real.log_pow,
    Real.log_mul (Real.exp_pos _).ne' h3.ne', Real.log_exp] at h5
  rw [hh]; push_cast at h5; linarith

/-- `0 ≤ h(x) ≤ 4/x²`. -/
lemma hh_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ hh x := by
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 := Real.log_nonpos (show 0 ≤ 1 - Real.exp (-x) by linarith) (by linarith [Real.exp_pos (-x)])
  rw [hh]; linarith

lemma hh_le {x : ℝ} (hx : 0 < x) : hh x ≤ 4 / x ^ 2 := by
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - Real.exp (-x) by linarith)
  have h3 : (1 - Real.exp (-x))⁻¹ - 1 = (Real.exp x - 1)⁻¹ := by
    rw [Real.exp_neg]
    have h4 : 1 < Real.exp x := Real.one_lt_exp_iff.2 hx
    have h5 : Real.exp x - 1 ≠ 0 := by linarith
    have h6 : 1 - (Real.exp x)⁻¹ ≠ 0 := by
      have : (Real.exp x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h4
      linarith
    field_simp; ring
  have h4 : x ^ 2 / 2 ≤ Real.exp x - 1 := by have := Real.quadratic_le_exp_of_nonneg hx.le; linarith
  have h5 : (Real.exp x - 1)⁻¹ ≤ 2 / x ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by have := pow_pos hx 2; linarith) (by positivity)]; linarith
  rw [hh]
  have h6 : (4 : ℝ) / x ^ 2 = 2 * (2 / x ^ 2) := by ring
  rw [h6]; linarith

lemma continuousAt_hh {x : ℝ} (hx : 0 < x) : ContinuousAt hh x := by
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : ContinuousAt (fun x : ℝ => 1 - Real.exp (-x)) x := by fun_prop
  exact ((h2.log (by linarith)).const_mul 2).neg

lemma measurable_hh : Measurable hh := by unfold hh; fun_prop

end Product

/-! #### The integral over one component -/

section Integral

lemma continuous_log_sin {A : ℝ} (hA : 0 < A) : Continuous fun φ : ℝ => Real.log (A + 4 * Real.sin (φ / 2) ^ 2) :=
  Continuous.log (by fun_prop) fun φ => by positivity

/-- **`(1/2π) ∫ log (A + 4 sin² (φ/2)) dφ = u(A)`**, from the exact sum in the limit `N → ∞`. -/
theorem integral_log_sin {A : ℝ} (hA : 0 < A) : ∫ φ in (-Real.pi)..Real.pi, Real.log (A + 4 * Real.sin (φ / 2) ^ 2) = 2 * Real.pi * uu A := by
  have hpi := Real.pi_pos
  set G : ℝ → ℝ := fun φ => Real.log (A + 4 * Real.sin (φ / 2) ^ 2) with hG
  -- the function is Lipschitz continuous
  have hlip : ∀ φ ψ : ℝ, |G φ - G ψ| ≤ 4 / A * |φ - ψ| := fun φ ψ => by
    have key : ∀ a b : ℝ, A ≤ a → A ≤ b → Real.log a - Real.log b ≤ |a - b| / A := fun a b ha hb => by
      have hb0 : 0 < b := by linarith
      have ha0 : 0 < a := by linarith
      rw [← Real.log_div ha0.ne' hb0.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
      have h2 : a / b - 1 = (a - b) / b := by field_simp
      rw [h2] at h1
      refine h1.trans ((div_le_div_of_nonneg_right (le_abs_self _) hb0.le).trans ?_)
      exact div_le_div_of_nonneg_left (abs_nonneg _) hA hb
    have h1 : ∀ x : ℝ, A ≤ A + 4 * Real.sin (x / 2) ^ 2 := fun x => by nlinarith [sq_nonneg (Real.sin (x / 2))]
    have h2 : |(A + 4 * Real.sin (φ / 2) ^ 2) - (A + 4 * Real.sin (ψ / 2) ^ 2)| ≤ 4 * |φ - ψ| := by
      have h3 : (A + 4 * Real.sin (φ / 2) ^ 2) - (A + 4 * Real.sin (ψ / 2) ^ 2) = 4 * ((Real.sin (φ / 2) - Real.sin (ψ / 2)) * (Real.sin (φ / 2) + Real.sin (ψ / 2))) := by ring
      have h4 := Real.abs_sin_sub_sin_le (φ / 2) (ψ / 2)
      have h5 : |Real.sin (φ / 2) + Real.sin (ψ / 2)| ≤ 2 := (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one (φ / 2), Real.abs_sin_le_one (ψ / 2)])
      have h6 : φ / 2 - ψ / 2 = (φ - ψ) / 2 := by ring
      rw [h6, abs_div, abs_two] at h4
      rw [h3, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc 4 * (|Real.sin (φ / 2) - Real.sin (ψ / 2)| * |Real.sin (φ / 2) + Real.sin (ψ / 2)|) ≤ 4 * (|φ - ψ| / 2 * 2) := by gcongr
        _ = 4 * |φ - ψ| := by ring
    have h7 : 4 / A * |φ - ψ| = 4 * |φ - ψ| / A := by ring
    rw [h7, abs_le]
    constructor
    · have := key _ _ (h1 ψ) (h1 φ)
      rw [abs_sub_comm] at this
      have h8 := div_le_div_of_nonneg_right h2 hA.le
      rw [hG]; dsimp only; linarith
    · exact (key _ _ (h1 φ) (h1 ψ)).trans (div_le_div_of_nonneg_right h2 hA.le)
  have hGc : Continuous G := continuous_log_sin hA
  -- Riemann sums
  have h1 : ∀ n : ℕ, |uu A - hh ((n + 1 : ℕ) * uu A) / (n + 1 : ℕ) - (∫ φ in (-Real.pi)..Real.pi, G φ) / (2 * Real.pi)| ≤ 4 * Real.pi / A / (n + 1 : ℕ) := fun n => by
    set N := n + 1 with hN'
    have hN : (0 : ℝ) < (N : ℕ) := by rw [hN']; positivity
    set c : ℝ := 2 * Real.pi / N with hc
    have hc0 : 0 < c := by positivity
    have e1 : ∫ φ in (-Real.pi)..Real.pi, G φ = c * ∫ x in (-((N : ℝ) / 2))..((N : ℝ) / 2), G (c * x) := by
      have h2 : c * ((N : ℝ) / 2) = Real.pi := by rw [hc]; field_simp
      rw [intervalIntegral.integral_comp_mul_left (fun x => G x) hc0.ne', mul_neg, h2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
    have hper : Function.Periodic (fun x => G (c * x)) N := fun x => by
      have h2 : c * (x + N) / 2 = c * x / 2 + Real.pi := by rw [hc]; field_simp
      simp only [hG, h2, Real.sin_add_pi, neg_sq]
    have hgc : Continuous fun x => G (c * x) := hGc.comp (continuous_const.mul continuous_id)
    have e2 : ∀ k : ZMod N, G (c * k.valMinAbs) = Real.log (A + sn k) := fun k => by
      have h2 : c * (k.valMinAbs : ℝ) / 2 = Real.pi * k.valMinAbs / N := by rw [hc]; ring
      simp only [hG, h2, sn]
    have e3 : ∀ k : ZMod N, |Real.log (A + sn k) - ∫ x in ((k.valMinAbs : ℝ) - 1 / 2)..((k.valMinAbs : ℝ) + 1 / 2), G (c * x)| ≤ 4 / A * (c / 2) := fun k => by
      have h0 : ∫ _ in ((k.valMinAbs : ℝ) - 1 / 2)..((k.valMinAbs : ℝ) + 1 / 2), G (c * k.valMinAbs) = G (c * k.valMinAbs) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← e2, ← Real.norm_eq_abs]
      nth_rewrite 1 [← h0]
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hgc.intervalIntegrable _ _)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 / A * (c / 2)) fun x hx => ?_).trans (le_of_eq ?_)
      · rw [Real.norm_eq_abs]
        refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← mul_sub, abs_mul, abs_of_pos hc0]
        rw [uIoc_of_le (by linarith)] at hx
        have h3 : |(k.valMinAbs : ℝ) - x| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
        calc c * |(k.valMinAbs : ℝ) - x| ≤ c * (1 / 2) := by gcongr
          _ = c / 2 := by ring
      · have : (k.valMinAbs : ℝ) + 1 / 2 - (k.valMinAbs - 1 / 2) = 1 := by ring
        rw [this, abs_one, mul_one]
    have e4 : |(N * uu A - hh (N * uu A)) - ∫ x in (-((N : ℝ) / 2))..((N : ℝ) / 2), G (c * x)| ≤ N * (4 / A * (c / 2)) := by
      rw [← sum_log_sn hA, ← sum_zmod_intervals hgc hper, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => e3 k).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have e5 : uu A - hh (N * uu A) / N - (∫ φ in (-Real.pi)..Real.pi, G φ) / (2 * Real.pi) =
        ((N * uu A - hh (N * uu A)) - ∫ x in (-((N : ℝ) / 2))..((N : ℝ) / 2), G (c * x)) / N := by
      rw [e1, hc]; field_simp
    rw [e5, abs_div, abs_of_pos hN, div_le_div_iff_of_pos_right hN]
    refine e4.trans (le_of_eq ?_)
    rw [hc]; field_simp
  -- the limit
  have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun n : ℕ => hh ((n + 1 : ℕ) * uu A) / (n + 1 : ℕ)) atTop (𝓝 0) := by
    have hu := uu_pos hA
    refine squeeze_zero (fun n => ?_) (fun n => ?_) ((tendsto_const_nhds (x := 4 / uu A ^ 2)).div_atTop h2)
    · have : 0 < ((n + 1 : ℕ) : ℝ) * uu A := by positivity
      exact div_nonneg (hh_nonneg this) (Nat.cast_nonneg _)
    · have h4 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h5 : uu A ≤ ((n + 1 : ℕ) : ℝ) * uu A := by nlinarith
      refine div_le_div_of_nonneg_right ((hh_le (by positivity)).trans ?_) (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hu.le h5 2)
  have h4 : Tendsto (fun n : ℕ => uu A - hh ((n + 1 : ℕ) * uu A) / (n + 1 : ℕ) - (∫ φ in (-Real.pi)..Real.pi, G φ) / (2 * Real.pi)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact h1 n) ((tendsto_const_nhds (x := 4 * Real.pi / A)).div_atTop h2)
  have h5 := (h3.const_sub (uu A)).sub_const ((∫ φ in (-Real.pi)..Real.pi, G φ) / (2 * Real.pi))
  have h6 := tendsto_nhds_unique h4 h5
  rw [sub_zero] at h6
  have h7 : (∫ φ in (-Real.pi)..Real.pi, G φ) / (2 * Real.pi) = uu A := by linarith
  rw [div_eq_iff (by positivity)] at h7
  rw [h7]; ring

/-- **`(1/2π) ∫ dφ/(A + 4 sin² (φ/2)) = 1/√(A (A + 4))`.** -/
theorem integral_inv_sin {A : ℝ} (hA : 0 < A) : ∫ φ in (-Real.pi)..Real.pi, (A + 4 * Real.sin (φ / 2) ^ 2)⁻¹ = 2 * Real.pi * uu' A := by
  have h1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := -Real.pi) (b := Real.pi)
    (F := fun x φ => Real.log (x + 4 * Real.sin (φ / 2) ^ 2)) (F' := fun x φ => (x + 4 * Real.sin (φ / 2) ^ 2)⁻¹) (x₀ := A) (s := Ioi (A / 2)) (bound := fun _ => (A / 2)⁻¹)
    (Ioi_mem_nhds (by linarith)) ?_ ((continuous_log_sin hA).intervalIntegrable _ _)
    (cont_inv (f := fun φ : ℝ => A + 4 * Real.sin (φ / 2) ^ 2) (by fun_prop) fun φ => by positivity).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · have h2 : HasDerivAt (fun x => ∫ φ in (-Real.pi)..Real.pi, Real.log (x + 4 * Real.sin (φ / 2) ^ 2)) (2 * Real.pi * uu' A) A := by
      refine ((hasDerivAt_uu hA).const_mul (2 * Real.pi)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hA] with x hx
      exact integral_log_sin hx
    exact h1.unique h2
  · filter_upwards [Ioi_mem_nhds hA] with x hx
    exact (continuous_log_sin hx).aestronglyMeasurable
  · refine Eventually.of_forall fun φ _ x hx => ?_
    have hx' : A / 2 < x := hx
    have h2 : 0 ≤ 4 * Real.sin (φ / 2) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by have : 0 < x := by linarith
                                            positivity)]
    exact inv_anti₀ (by linarith) (by linarith)
  · refine Eventually.of_forall fun φ _ x hx => ?_
    have hx' : A / 2 < x := hx
    have h2 : 0 ≤ 4 * Real.sin (φ / 2) ^ 2 := by positivity
    have h3 := ((hasDerivAt_id x).add_const (4 * Real.sin (φ / 2) ^ 2)).log (by simp only [id]; linarith)
    simpa using h3

end Integral

end TorusField

/-! ### The two constants of the free lattice field -/

namespace TorusField

/-! #### The variance diverges like `(1/2π) log (1/a)` -/

section Variance

lemma continuousAt_uu' {A : ℝ} (hA : 0 < A) : ContinuousAt uu' A := by
  have h1 : ContinuousAt (fun A : ℝ => Real.sqrt (A * (A + 4))) A := by fun_prop
  exact h1.inv₀ (Real.sqrt_pos.2 (by positivity)).ne'

lemma continuous_uu'_sin {x : ℝ} (hx : 0 < x) : Continuous fun s : ℝ => uu' (x + 4 * Real.sin (s / 2) ^ 2) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  exact ContinuousAt.comp (g := uu') (f := fun s : ℝ => x + 4 * Real.sin (s / 2) ^ 2) (continuousAt_uu' (by positivity)) (by fun_prop)

/-- The variance of the infinite lattice as a one-dimensional integral. -/
lemma planeVarLat_eq_one {a : ℝ} (ha : 0 < a) : planeVarLat a = (∫ s in (-Real.pi)..Real.pi, uu' (a ^ 2 + 4 * Real.sin (s / 2) ^ 2)) / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have h1 : ∀ s : ℝ, ∫ t in (-Real.pi)..Real.pi, (a ^ 2 + 4 * Real.sin (s / 2) ^ 2 + 4 * Real.sin (t / 2) ^ 2)⁻¹ = 2 * Real.pi * uu' (a ^ 2 + 4 * Real.sin (s / 2) ^ 2) := fun s =>
    integral_inv_sin (by positivity)
  rw [planeVarLat]
  simp_rw [h1, intervalIntegral.integral_const_mul]
  field_simp

lemma four_sin_sq_le (s : ℝ) : 4 * Real.sin (s / 2) ^ 2 ≤ s ^ 2 := by
  have h1 : Real.sin (s / 2) ^ 2 ≤ (s / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (s / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  nlinarith

lemma four_sin_sq_ge {s : ℝ} (hs : |s| ≤ Real.pi) : 4 / Real.pi ^ 2 * s ^ 2 ≤ 4 * Real.sin (s / 2) ^ 2 := by
  have hpi := Real.pi_pos
  have h1 : 2 / Real.pi * (|s| / 2) ≤ Real.sin (|s| / 2) := Real.mul_le_sin (by positivity) (by linarith)
  have h2 : Real.sin (s / 2) ^ 2 = Real.sin (|s| / 2) ^ 2 := by
    rcases abs_choice s with h | h
    · rw [h]
    · rw [h, neg_div, Real.sin_neg, neg_sq]
  have h3 : (2 / Real.pi * (|s| / 2)) ^ 2 ≤ Real.sin (|s| / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 : (2 / Real.pi * (|s| / 2)) ^ 2 = s ^ 2 / Real.pi ^ 2 := by rw [mul_pow, div_pow, div_pow, sq_abs]; ring
  rw [h2]
  rw [h4] at h3
  have h5 : 4 / Real.pi ^ 2 * s ^ 2 = 4 * (s ^ 2 / Real.pi ^ 2) := by ring
  rw [h5]; linarith

lemma sq_sub_four_sin_sq_le (s : ℝ) : s ^ 2 - 4 * Real.sin (s / 2) ^ 2 ≤ s ^ 4 := by
  have h0 : 4 * Real.sin (s / 2) ^ 2 = 2 - 2 * Real.cos s := by
    have h1 := Real.cos_two_mul (s / 2)
    have h2 := Real.sin_sq_add_cos_sq (s / 2)
    rw [mul_div_cancel₀ s two_ne_zero] at h1
    linarith
  rcases le_or_gt |s| 1 with h | h
  · have h1 := (abs_le.1 (Real.cos_bound h)).2
    have h2 : |s| ^ 4 = s ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [h2] at h1
    have h3 : 0 ≤ s ^ 4 := by positivity
    rw [h0]; linarith
  · have h1 : 1 ≤ s ^ 2 := by rw [← sq_abs]; nlinarith
    have h2 : 0 ≤ 4 * Real.sin (s / 2) ^ 2 := by positivity
    nlinarith

/-- The lattice propagator after one integration against its continuum form. -/
lemma abs_uu'_sub_le {A R : ℝ} (hA : 0 < A) (hAR : A ≤ R) (hR3 : R ≤ 3 * A) (hRA : R - A ≤ R ^ 2) : |uu' A - (2 * Real.sqrt R)⁻¹| ≤ Real.sqrt R := by
  have hR : 0 < R := hA.trans_le hAR
  set r := Real.sqrt R with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hR
  have hr2 : r ^ 2 = R := Real.sq_sqrt hR.le
  set p := Real.sqrt (A * (A + 4)) with hp
  have hp0 : 0 < p := Real.sqrt_pos.2 (by positivity)
  have hp2 : p ^ 2 = A * (A + 4) := Real.sq_sqrt (by positivity)
  have hpr : r ≤ p := by
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  have h1 : uu' A - (2 * r)⁻¹ = ((2 * r) ^ 2 - p ^ 2) / (p * (2 * r) * (p + 2 * r)) := by
    rw [uu', ← hp]; field_simp; ring
  rw [h1, abs_div, abs_of_pos (by positivity : 0 < p * (2 * r) * (p + 2 * r)), div_le_iff₀ (by positivity)]
  have h2 : |(2 * r) ^ 2 - p ^ 2| ≤ 5 * r ^ 4 := by
    have h3 : (2 * r) ^ 2 - p ^ 2 = 4 * (R - A) - A ^ 2 := by rw [mul_pow, hr2, hp2]; ring
    have h4 : r ^ 4 = R ^ 2 := by rw [← hr2]; ring
    rw [h3, h4, abs_le]
    constructor
    · nlinarith
    · nlinarith [sq_nonneg A]
  refine h2.trans ?_
  have h5 : r * (r * (2 * r) * (r + 2 * r)) ≤ r * (p * (2 * r) * (p + 2 * r)) := by gcongr
  have h6 : r * (r * (2 * r) * (r + 2 * r)) = 6 * r ^ 4 := by ring
  have h7 : 0 ≤ r ^ 4 := by positivity
  linarith

/-- `∫_{-π}^{π} ds/(2 √(a² + s²)) = arsinh (π/a)`. -/
lemma integral_inv_sqrt {a : ℝ} (ha : 0 < a) : ∫ s in (-Real.pi)..Real.pi, (2 * Real.sqrt (a ^ 2 + s ^ 2))⁻¹ = Real.arsinh (Real.pi / a) := by
  have h1 : ∀ s ∈ uIcc (-Real.pi) Real.pi, HasDerivAt (fun s : ℝ => 1 / 2 * Real.arsinh (s / a)) (2 * Real.sqrt (a ^ 2 + s ^ 2))⁻¹ s := fun s _ => by
    have h2 := ((Real.hasDerivAt_arsinh (s / a)).comp s ((hasDerivAt_id s).div_const a)).const_mul (1 / 2)
    refine h2.congr_deriv ?_
    have h3 : Real.sqrt (1 + (s / a) ^ 2) = Real.sqrt (a ^ 2 + s ^ 2) / a := by
      rw [show 1 + (s / a) ^ 2 = (a ^ 2 + s ^ 2) / a ^ 2 by field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq ha.le]
    have h4 : 0 < Real.sqrt (a ^ 2 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [h3]; field_simp
  have hc : Continuous fun s : ℝ => (2 * Real.sqrt (a ^ 2 + s ^ 2))⁻¹ :=
    cont_inv (f := fun s : ℝ => 2 * Real.sqrt (a ^ 2 + s ^ 2)) (by fun_prop) fun s => mul_pos two_pos (Real.sqrt_pos.2 (by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hc.intervalIntegrable _ _), neg_div, Real.arsinh_neg]; ring

lemma arsinh_add_log {a : ℝ} (ha : 0 < a) : Real.arsinh (Real.pi / a) + Real.log a = Real.log (Real.pi + Real.sqrt (a ^ 2 + Real.pi ^ 2)) := by
  have hpi := Real.pi_pos
  have h1 : 0 < Real.pi / a + Real.sqrt (1 + (Real.pi / a) ^ 2) := by positivity
  rw [Real.arsinh, ← Real.log_mul h1.ne' ha.ne']
  congr 1
  have h3 : Real.sqrt (1 + (Real.pi / a) ^ 2) = Real.sqrt (a ^ 2 + Real.pi ^ 2) / a := by
    rw [show 1 + (Real.pi / a) ^ 2 = (a ^ 2 + Real.pi ^ 2) / a ^ 2 by field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq ha.le]
  rw [h3]; field_simp

/-- **The first constant (`hvar`).** The variance of the free lattice field in the infinite plane is `-(1/2π) log a + c + o(1)`. -/
theorem tendsto_planeVarLat_log : ∃ c, Tendsto (fun a : ℝ => planeVarLat a + 1 / (2 * Real.pi) * Real.log a) (𝓝[>] 0) (𝓝 c) := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ → ℝ := fun a s => uu' (a ^ 2 + 4 * Real.sin (s / 2) ^ 2) - (2 * Real.sqrt (a ^ 2 + s ^ 2))⁻¹ with hg
  have hc2 : ∀ a : ℝ, 0 < a → Continuous fun s : ℝ => (2 * Real.sqrt (a ^ 2 + s ^ 2))⁻¹ := fun a ha =>
    cont_inv (f := fun s : ℝ => 2 * Real.sqrt (a ^ 2 + s ^ 2)) (by fun_prop) fun s => mul_pos two_pos (Real.sqrt_pos.2 (by positivity))
  have hc1 : ∀ a : ℝ, 0 < a → Continuous fun s : ℝ => uu' (a ^ 2 + 4 * Real.sin (s / 2) ^ 2) := fun a ha => continuous_uu'_sin (by positivity)
  -- the exact formula
  have h1 : ∀ a : ℝ, 0 < a → planeVarLat a + 1 / (2 * Real.pi) * Real.log a =
      1 / (2 * Real.pi) * ((∫ s in (-Real.pi)..Real.pi, g a s) + Real.log (Real.pi + Real.sqrt (a ^ 2 + Real.pi ^ 2))) := fun a ha => by
    rw [planeVarLat_eq_one ha, ← arsinh_add_log ha, ← integral_inv_sqrt ha, hg]
    simp only
    rw [intervalIntegral.integral_sub ((hc1 a ha).intervalIntegrable _ _) ((hc2 a ha).intervalIntegrable _ _)]
    ring
  -- the bound of the integrand
  have hbound : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ s : ℝ, |s| ≤ Real.pi → |g a s| ≤ Real.sqrt (1 + Real.pi ^ 2) := fun a ha ha1 s hs => by
    have e1 := four_sin_sq_le s
    have e2 := four_sin_sq_ge hs
    have e3 := sq_sub_four_sin_sq_le s
    have e4 : s ^ 2 ≤ Real.pi ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hpi2 : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_le_four, Real.pi_lt_d2]
    have e5 : s ^ 2 ≤ 3 * (4 * Real.sin (s / 2) ^ 2) := by
      have e6 : 1 / 3 * s ^ 2 ≤ 4 / Real.pi ^ 2 * s ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    refine (abs_uu'_sub_le (A := a ^ 2 + 4 * Real.sin (s / 2) ^ 2) (R := a ^ 2 + s ^ 2) (by positivity) (by linarith) (by nlinarith [sq_nonneg a]) ?_).trans ?_
    · have e7 : s ^ 4 ≤ (a ^ 2 + s ^ 2) ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg s, mul_nonneg (sq_nonneg a) (sq_nonneg s)]
      linarith
    · exact Real.sqrt_le_sqrt (by nlinarith)
  -- the limit of the integral
  have h2 : Tendsto (fun a => ∫ s in (-Real.pi)..Real.pi, g a s) (𝓝[>] 0) (𝓝 (∫ s in (-Real.pi)..Real.pi, g 0 s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Real.sqrt (1 + Real.pi ^ 2)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact ((hc1 a ha).sub (hc2 a ha)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with a ha
      refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le (by linarith)] at hs
      rw [Real.norm_eq_abs]
      exact hbound a ha.1 ha.2.le s (abs_le.2 ⟨hs.1.le, hs.2⟩)
    · have h3 : ∀ᵐ s : ℝ, s ≠ 0 := by
        have h4 : volume ({0} : Set ℝ) = 0 := Real.volume_singleton
        exact compl_mem_ae_iff.2 h4
      filter_upwards [h3] with s hs0 hs
      rw [uIoc_of_le (by linarith)] at hs
      have h5 : 0 < 4 * Real.sin (s / 2) ^ 2 := lt_of_lt_of_le (by positivity) (four_sin_sq_ge (abs_le.2 ⟨hs.1.le, hs.2⟩))
      have h6 : ContinuousAt (fun a : ℝ => g a s) 0 := by
        have h7 : ContinuousAt (fun a : ℝ => uu' (a ^ 2 + 4 * Real.sin (s / 2) ^ 2)) 0 :=
          ContinuousAt.comp (g := uu') (f := fun a : ℝ => a ^ 2 + 4 * Real.sin (s / 2) ^ 2) (continuousAt_uu' (by simpa using h5)) (by fun_prop)
        have h9 : ContinuousAt (fun a : ℝ => 2 * Real.sqrt (a ^ 2 + s ^ 2)) 0 := by fun_prop
        have h8 : ContinuousAt (fun a : ℝ => (2 * Real.sqrt (a ^ 2 + s ^ 2))⁻¹) 0 :=
          h9.inv₀ (mul_pos two_pos (Real.sqrt_pos.2 (by positivity))).ne'
        exact h7.sub h8
      exact h6.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun a : ℝ => Real.log (Real.pi + Real.sqrt (a ^ 2 + Real.pi ^ 2))) (𝓝[>] 0) (𝓝 (Real.log (Real.pi + Real.sqrt (0 ^ 2 + Real.pi ^ 2)))) := by
    have h4 : ContinuousAt (fun a : ℝ => Real.log (Real.pi + Real.sqrt (a ^ 2 + Real.pi ^ 2))) 0 :=
      ContinuousAt.log (by fun_prop) (by positivity)
    exact h4.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨_, ((h2.add h3).const_mul (1 / (2 * Real.pi))).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (h1 a ha).symm

/-- **Wish (a).** The variance of the free lattice field on the torus is `-(1/2π) log a + c + shift L + o(1)`, with the constant `c` of the infinite plane and
`shift L → 0` for `L → ∞`. -/
theorem tendsto_lapVar_log : ∃ c, Tendsto (fun a : ℝ => planeVarLat a + 1 / (2 * Real.pi) * Real.log a) (𝓝[>] 0) (𝓝 c) ∧ Tendsto shift atTop (𝓝 0) ∧
    ∀ L : ℝ, 0 < L → Tendsto (fun n : ℕ => (∑ k : Site (n + 1), lapSpec L k) / L ^ 2 + 1 / (2 * Real.pi) * Real.log (L / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (c + shift L)) := by
  obtain ⟨c, hc⟩ := tendsto_planeVarLat_log
  refine ⟨c, hc, tendsto_shift, fun L hL => ?_⟩
  have h1 : Tendsto (fun n : ℕ => L / ((n + 1 : ℕ) : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)), Eventually.of_forall fun n => ?_⟩
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact div_pos hL this
  have h2 := (hc.comp h1).add (tendsto_lapVar_sub hL)
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]; ring

end Variance

end TorusField

/-! ### The vacuum energy of the free lattice field -/

namespace TorusField

attribute [local irreducible] uu uu' hh

/-! #### The energy in the infinite plane: the constant `-1/(8π)` -/

section PlaneEnergy

/-- The energy per site of the infinite lattice, `I(x) = (1/2π) ∫ u(x + 4 sin² (s/2)) ds`, which is `(2π)⁻² ∫∫ log (x + 4 sin² (s/2) + 4 sin² (t/2))`. -/
noncomputable def planeI (x : ℝ) : ℝ := (∫ s in (-Real.pi)..Real.pi, uu (x + 4 * Real.sin (s / 2) ^ 2)) / (2 * Real.pi)

lemma continuous_planeI : Continuous planeI := by
  have h1 : Continuous (Function.uncurry fun (x s : ℝ) => uu (x + 4 * Real.sin (s / 2) ^ 2)) := continuous_uu.comp (by fun_prop)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 _ _).div_const _

/-- The derivative of the energy with respect to the square of the mass is the variance. -/
lemma hasDerivAt_planeI {x : ℝ} (hx : 0 < x) : HasDerivAt planeI (planeVarLat (Real.sqrt x)) x := by
  have hpi := Real.pi_pos
  have h1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := -Real.pi) (b := Real.pi)
    (F := fun y s => uu (y + 4 * Real.sin (s / 2) ^ 2)) (F' := fun y s => uu' (y + 4 * Real.sin (s / 2) ^ 2)) (x₀ := x) (s := Ioi (x / 2)) (bound := fun _ => (2 * Real.sqrt (x / 2))⁻¹)
    (Ioi_mem_nhds (by linarith)) (Eventually.of_forall fun y => (continuous_uu.comp (by fun_prop)).aestronglyMeasurable)
    ((continuous_uu.comp (by fun_prop : Continuous fun s : ℝ => x + 4 * Real.sin (s / 2) ^ 2)).intervalIntegrable _ _)
    (continuous_uu'_sin hx).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · rw [planeVarLat_eq_one (Real.sqrt_pos.2 hx), Real.sq_sqrt hx.le]
    exact h1.div_const _
  · refine Eventually.of_forall fun s _ y hy => ?_
    have hy' : x / 2 < y := hy
    have h2 : 0 ≤ 4 * Real.sin (s / 2) ^ 2 := by positivity
    have h3 : 0 < y + 4 * Real.sin (s / 2) ^ 2 := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (uu'_nonneg _)]
    have h4 : 0 < Real.sqrt (x / 2) := Real.sqrt_pos.2 (by linarith)
    have h5 : Real.sqrt (x / 2) ≤ Real.sqrt (y + 4 * Real.sin (s / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    exact (uu'_le h3).trans (inv_anti₀ (mul_pos two_pos h4) (mul_le_mul_of_nonneg_left h5 two_pos.le))
  · refine Eventually.of_forall fun s _ y hy => ?_
    have hy' : x / 2 < y := hy
    have h2 : 0 ≤ 4 * Real.sin (s / 2) ^ 2 := by positivity
    have h3 : 0 < y + 4 * Real.sin (s / 2) ^ 2 := by linarith
    exact (hasDerivAt_uu h3).comp_add_const y (4 * Real.sin (s / 2) ^ 2)

/-- **The constant `-1/(8π)`**: energy per area of the infinite lattice with mass one relative to mass zero, together with the normal ordering. -/
theorem tendsto_plane_energy : Tendsto (fun a : ℝ => planeVarLat a / 2 - (planeI (a ^ 2) - planeI 0) / (2 * a ^ 2)) (𝓝[>] 0) (𝓝 (-(1 / (8 * Real.pi)))) := by
  have hpi := Real.pi_pos
  obtain ⟨c, hc⟩ := tendsto_planeVarLat_log
  -- the variance as a function of the square of the spacing
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [Real.sqrt_zero] at h1
    · filter_upwards [self_mem_nhdsWithin] with x hx; exact Real.sqrt_pos.2 hx
  have hV : Tendsto (fun x : ℝ => planeVarLat (Real.sqrt x) + 1 / (4 * Real.pi) * Real.log x) (𝓝[>] 0) (𝓝 c) := by
    refine (hc.comp hsqrt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Function.comp_apply, Real.log_sqrt (le_of_lt hx)]; ring
  -- a function with vanishing derivative at the origin
  set K : ℝ → ℝ := fun x => planeI x + 1 / (4 * Real.pi) * (x * Real.log x - x) - c * x with hK
  have hKd : ∀ x : ℝ, 0 < x → HasDerivAt K (planeVarLat (Real.sqrt x) + 1 / (4 * Real.pi) * Real.log x - c) x := fun x hx => by
    have h1 := (((hasDerivAt_planeI hx).add (((Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id x)).const_mul (1 / (4 * Real.pi)))).sub ((hasDerivAt_id x).const_mul c))
    refine h1.congr_deriv ?_
    ring
  have hKc : Continuous K := (continuous_planeI.add (continuous_const.mul (Real.continuous_mul_log.sub continuous_id))).sub (continuous_const.mul continuous_id)
  have hK0 : HasDerivWithinAt K 0 (Ici 0) 0 := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0) (fun x hx => (hKd x hx).differentiableAt.differentiableWithinAt) hKc.continuousWithinAt self_mem_nhdsWithin ?_
    have h1 := hV.sub_const c
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hKd x hx).deriv.symm
  have hslope : Tendsto (slope K 0) (𝓝[>] 0) (𝓝 0) := by
    have h1 := hK0.mono (Ioi_subset_Ici_self (a := (0 : ℝ)))
    exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h1
  -- the combination of the two limits
  have h2 : Tendsto (fun x : ℝ => planeVarLat (Real.sqrt x) / 2 - (planeI x - planeI 0) / (2 * x)) (𝓝[>] 0) (𝓝 (-(1 / (8 * Real.pi)))) := by
    have h3 := (((hV.sub_const c).sub hslope).const_mul (1 / 2)).sub_const (1 / (8 * Real.pi))
    have h4 : 1 / 2 * (c - c - 0) - 1 / (8 * Real.pi) = -(1 / (8 * Real.pi)) := by ring
    rw [h4] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := (ne_of_gt hx)
    have h5 : slope K 0 x = (planeI x - planeI 0) / x + 1 / (4 * Real.pi) * (Real.log x - 1) - c := by
      rw [slope_def_field, hK]; simp only [mul_zero, sub_zero, zero_mul, add_zero]; field_simp; ring
    rw [h5]; field_simp; ring
  have hsq : Tendsto (fun a : ℝ => a ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun a : ℝ => a ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha; exact pow_pos (show 0 < a from ha) 2
  refine (h2.comp hsq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [Function.comp_apply, Real.sqrt_sq (le_of_lt ha)]

end PlaneEnergy

/-! #### The energy of the finite torus -/

section FiniteSize

/-- The correction of a finite torus for one momentum: `h(N u(a² + 4 sin² (π x/N)))`, `a = L/N`. -/
noncomputable def fN (L : ℝ) (N : ℕ) (x : ℝ) : ℝ := hh (N * uu ((L / N) ^ 2 + 4 * Real.sin (Real.pi * x / N) ^ 2))

/-- Its limit `h(√(L² + (2π x)²))`. -/
noncomputable def fL (L x : ℝ) : ℝ := hh (Real.sqrt (L ^ 2 + (2 * Real.pi * x) ^ 2))

lemma sin_sq_ge_real {N : ℕ} [NeZero N] {x : ℝ} (hx : |x| ≤ N / 2) : 4 * x ^ 2 ≤ (N : ℝ) ^ 2 * Real.sin (Real.pi * x / N) ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpi := Real.pi_pos
  have h1 : |2 * Real.pi * x / N| ≤ Real.pi := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hN, div_le_iff₀ hN]; nlinarith
  have h2 := four_sin_sq_ge h1
  have h3 : 2 * Real.pi * x / N / 2 = Real.pi * x / N := by ring
  rw [h3] at h2
  have h4 : 4 / Real.pi ^ 2 * (2 * Real.pi * x / N) ^ 2 = 16 * x ^ 2 / (N : ℝ) ^ 2 := by field_simp; ring
  rw [h4, div_le_iff₀ (by positivity)] at h2
  linarith

/-- The argument is at least `√(L² + 16 x²)/4`. -/
lemma arg_ge {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N] (hLN : L ≤ N) {x : ℝ} (hx : |x| ≤ N / 2) :
    Real.sqrt (L ^ 2 + 16 * x ^ 2) / 4 ≤ N * uu ((L / N) ^ 2 + 4 * Real.sin (Real.pi * x / N) ^ 2) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set A := (L / N) ^ 2 + 4 * Real.sin (Real.pi * x / N) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 : (L / N) ^ 2 ≤ 1 := by
    have : L / N ≤ 1 := (div_le_one hN).2 hLN
    exact pow_le_one₀ (by positivity) this
  have hA9 : A ≤ 9 := by have := Real.sin_sq_le_one (Real.pi * x / N); rw [hA]; linarith
  have h2 : Real.sqrt (L ^ 2 + 16 * x ^ 2) ≤ N * Real.sqrt A := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hA0, hA, mul_add, div_pow, mul_div_cancel₀ _ (by positivity)]
    have h3 := sin_sq_ge_real hx
    linarith
  calc Real.sqrt (L ^ 2 + 16 * x ^ 2) / 4 ≤ N * Real.sqrt A / 4 := by gcongr
    _ = N * (Real.sqrt A / 4) := by ring
    _ ≤ N * uu A := mul_le_mul_of_nonneg_left (uu_ge hA9) hN.le

lemma hh_bound {L x y : ℝ} (hL : 0 < L) (h : Real.sqrt (L ^ 2 + 16 * x ^ 2) / 4 ≤ y) : 0 ≤ hh y ∧ hh y ≤ 64 / (L ^ 2 + 16 * x ^ 2) := by
  have h1 : 0 < Real.sqrt (L ^ 2 + 16 * x ^ 2) / 4 := by have := Real.sqrt_pos.2 (by positivity : 0 < L ^ 2 + 16 * x ^ 2); positivity
  have hy : 0 < y := h1.trans_le h
  refine ⟨hh_nonneg hy, (hh_le hy).trans ?_⟩
  have h2 : (Real.sqrt (L ^ 2 + 16 * x ^ 2) / 4) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h1.le h 2
  rw [div_pow, Real.sq_sqrt (by positivity)] at h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma fN_bound {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N] (hLN : L ≤ N) {x : ℝ} (hx : |x| ≤ N / 2) : 0 ≤ fN L N x ∧ fN L N x ≤ 64 / (L ^ 2 + 16 * x ^ 2) :=
  hh_bound hL (arg_ge hL hLN hx)

lemma fL_bound {L : ℝ} (hL : 0 < L) (x : ℝ) : 0 ≤ fL L x ∧ fL L x ≤ 64 / (L ^ 2 + 16 * x ^ 2) := by
  refine hh_bound hL ?_
  have h1 : Real.sqrt (L ^ 2 + 16 * x ^ 2) ≤ Real.sqrt (L ^ 2 + (2 * Real.pi * x) ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    have h2 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have h3 : (4 : ℝ) ^ 2 ≤ (2 * Real.pi) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    rw [mul_pow]; nlinarith [sq_nonneg x]
  have h4 : 0 ≤ Real.sqrt (L ^ 2 + 16 * x ^ 2) := Real.sqrt_nonneg _
  linarith

/-- The argument converges to `√(L² + (2π x)²)`. -/
lemma tendsto_arg (L x : ℝ) : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * uu ((L / ((n + 1 : ℕ) : ℝ)) ^ 2 + 4 * Real.sin (Real.pi * x / ((n + 1 : ℕ) : ℝ)) ^ 2)) atTop
    (𝓝 (Real.sqrt (L ^ 2 + (2 * Real.pi * x) ^ 2))) := by
  have hN : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  -- `N √A`
  set r : ℕ → ℝ := fun n => Real.sqrt (L ^ 2 + 4 * (((n + 1 : ℕ) : ℝ) * Real.sin (Real.pi * x / ((n + 1 : ℕ) : ℝ))) ^ 2) with hr
  have h1 : Tendsto r atTop (𝓝 (Real.sqrt (L ^ 2 + (2 * Real.pi * x) ^ 2))) := by
    refine (Real.continuous_sqrt.tendsto _).comp ?_
    have h2 := (((tendsto_mul_sin (tendsto_add_atTop_nat 1) (Real.pi * x)).pow 2).const_mul 4).const_add (L ^ 2)
    have h3 : L ^ 2 + 4 * (Real.pi * x) ^ 2 = L ^ 2 + (2 * Real.pi * x) ^ 2 := by ring
    rwa [h3] at h2
  have h2 : ∀ n : ℕ, Real.sqrt ((L / ((n + 1 : ℕ) : ℝ)) ^ 2 + 4 * Real.sin (Real.pi * x / ((n + 1 : ℕ) : ℝ)) ^ 2) / 2 = r n / (2 * ((n + 1 : ℕ) : ℝ)) := fun n => by
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h3 : (L / ((n + 1 : ℕ) : ℝ)) ^ 2 + 4 * Real.sin (Real.pi * x / ((n + 1 : ℕ) : ℝ)) ^ 2 =
        (L ^ 2 + 4 * (((n + 1 : ℕ) : ℝ) * Real.sin (Real.pi * x / ((n + 1 : ℕ) : ℝ))) ^ 2) / ((n + 1 : ℕ) : ℝ) ^ 2 := by field_simp
    rw [h3, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hn.le, hr]; field_simp
  -- `arsinh y = y · dslope`
  have h4 : ContinuousAt (dslope Real.arsinh 0) 0 := continuousAt_dslope_same.2 (Real.hasDerivAt_arsinh 0).differentiableAt
  have h5 : dslope Real.arsinh 0 0 = 1 := by rw [dslope_same, (Real.hasDerivAt_arsinh 0).deriv]; simp
  have h6 : Tendsto (fun n : ℕ => r n / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := h1.div_atTop (hN.const_mul_atTop two_pos)
  have h7 : Tendsto (fun n : ℕ => r n * dslope Real.arsinh 0 (r n / (2 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 (Real.sqrt (L ^ 2 + (2 * Real.pi * x) ^ 2) * 1)) := by
    have h8 := h4.tendsto.comp h6
    rw [h5] at h8
    exact h1.mul h8
  rw [mul_one] at h7
  refine h7.congr fun n => ?_
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h8 := sub_smul_dslope Real.arsinh 0 (r n / (2 * ((n + 1 : ℕ) : ℝ)))
  rw [sub_zero, smul_eq_mul, Real.arsinh_zero, sub_zero] at h8
  rw [uu, h2, ← h8]; field_simp

lemma tendsto_fN {L : ℝ} (hL : 0 < L) (x : ℝ) : Tendsto (fun n : ℕ => fN L (n + 1) x) atTop (𝓝 (fL L x)) :=
  (continuousAt_hh (Real.sqrt_pos.2 (by positivity))).tendsto.comp (tendsto_arg L x)

lemma integrable_majorant {L : ℝ} (hL : 0 < L) : Integrable fun x : ℝ => 64 / (L ^ 2 + 16 * x ^ 2) := by
  have h1 := (integrable_inv_one_add_sq.comp_mul_left' (show (4 / L : ℝ) ≠ 0 by positivity)).const_mul (64 / L ^ 2)
  refine h1.congr (Eventually.of_forall fun x => ?_)
  beta_reduce
  have h2 : 1 + (4 / L * x) ^ 2 = (L ^ 2 + 16 * x ^ 2) / L ^ 2 := by field_simp; ring
  rw [h2, inv_div]; field_simp

lemma summable_majorant {L : ℝ} (hL : 0 < L) : Summable fun q : ℤ => 64 / (L ^ 2 + 16 * (q : ℝ) ^ 2) := by
  have h1 : Summable fun q : ℤ => 4 * (1 / (q : ℝ) ^ 2) := (Real.summable_one_div_int_pow.2 one_lt_two).mul_left 4
  refine Summable.of_norm_bounded_eventually h1 ?_
  have h2 : ∀ᶠ q : ℤ in cofinite, q ≠ 0 := by
    have : ({0} : Set ℤ).Finite := finite_singleton 0
    filter_upwards [this.compl_mem_cofinite] with q hq; simpa using hq
  filter_upwards [h2] with q hq
  have hq' : (0 : ℝ) < (q : ℝ) ^ 2 := by have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
                                         positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) hq']
  nlinarith [sq_nonneg L]

/-- The finite-size correction `∑_k h(ω_k) + ∫ h(ω(x)) dx`, `ω(x) = √(L² + (2π x)²)`. -/
noncomputable def finH (L : ℝ) : ℝ := ∑' q : ℤ, fL L q + ∫ x : ℝ, fL L x

lemma finH_bound {L : ℝ} (hL : 1 ≤ L) : 0 ≤ finH L ∧ finH L ≤ ∑' q : ℤ, 64 / ((1 : ℝ) ^ 2 + 16 * (q : ℝ) ^ 2) + ∫ x : ℝ, 64 / ((1 : ℝ) ^ 2 + 16 * x ^ 2) := by
  have hL0 : 0 < L := by linarith
  have h1 : ∀ x : ℝ, fL L x ≤ 64 / ((1 : ℝ) ^ 2 + 16 * x ^ 2) := fun x => by
    refine (fL_bound hL0 x).2.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    have : (1 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ zero_le_one hL 2
    linarith
  have hs : Summable fun q : ℤ => fL L q := Summable.of_nonneg_of_le (fun q => (fL_bound hL0 q).1) (fun q => h1 q) (summable_majorant one_pos)
  constructor
  · exact add_nonneg (tsum_nonneg fun q => (fL_bound hL0 q).1) (integral_nonneg fun x => (fL_bound hL0 x).1)
  · refine add_le_add (hs.tsum_le_tsum (fun q => h1 q) (summable_majorant one_pos)) ?_
    exact integral_mono_of_nonneg (Eventually.of_forall fun x => (fL_bound hL0 x).1) (integrable_majorant one_pos) (Eventually.of_forall h1)

lemma measurable_fN (L : ℝ) (N : ℕ) : Measurable (fN L N) :=
  measurable_hh.comp ((continuous_const.mul (continuous_uu.comp (by fun_prop))).measurable)

/-- The sum over the lattice momenta of one component converges. -/
lemma tendsto_sum_fN {L : ℝ} (hL : 0 < L) : Tendsto (fun n : ℕ => ∑ k : ZMod (n + 1), fN L (n + 1) k.valMinAbs) atTop (𝓝 (∑' q : ℤ, fL L q)) := by
  have h1 : ∀ n : ℕ, ∑ k : ZMod (n + 1), fN L (n + 1) k.valMinAbs = ∑' q : ℤ, if ((q : ZMod (n + 1)).valMinAbs = q) then fN L (n + 1) q else 0 := fun n => by
    rw [tsum_eq_sum (s := Finset.univ.map ⟨(ZMod.valMinAbs : ZMod (n + 1) → ℤ), ZMod.injective_valMinAbs⟩)]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun k _ => by simp only [Function.Embedding.coeFn_mk, ZMod.coe_valMinAbs, ite_true]
    · intro q hq
      rw [ite_eq_right]
      intro h
      exact hq (Finset.mem_map.2 ⟨(q : ZMod (n + 1)), Finset.mem_univ _, h⟩)
  simp_rw [h1]
  refine tendsto_tsum_of_dominated_convergence (summable_majorant hL) (fun q => ?_) ?_
  · refine (tendsto_fN hL q).congr' ?_
    filter_upwards [eventually_ge_atTop (2 * q.natAbs)] with n hn
    rw [ite_eq_left ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩)]
  · obtain ⟨m, hm⟩ := exists_nat_ge L
    filter_upwards [eventually_ge_atTop m] with n hn q
    have hLN : L ≤ ((n + 1 : ℕ) : ℝ) := hm.trans (by exact_mod_cast Nat.le_succ_of_le hn)
    by_cases h : (q : ZMod (n + 1)).valMinAbs = q
    · rw [ite_eq_left h]
      have h2 : |(q : ℝ)| ≤ ((n + 1 : ℕ) : ℝ) / 2 := by
        have h3 := ZMod.natAbs_valMinAbs_le (q : ZMod (n + 1))
        rw [h] at h3
        have h4 : (q.natAbs : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 2 := by
          rw [le_div_iff₀ two_pos]; exact_mod_cast (Nat.le_div_iff_mul_le two_pos).1 h3
        rwa [Nat.cast_natAbs, Int.cast_abs] at h4
      have h5 := fN_bound hL hLN h2
      rw [Real.norm_eq_abs, abs_of_nonneg h5.1]; exact h5.2
    · rw [ite_eq_right h, norm_zero]; positivity

/-- The integral over the Brillouin zone converges. -/
lemma tendsto_integral_fN {L : ℝ} (hL : 0 < L) :
    Tendsto (fun n : ℕ => ∫ x in (-(((n + 1 : ℕ) : ℝ) / 2))..(((n + 1 : ℕ) : ℝ) / 2), fN L (n + 1) x) atTop (𝓝 (∫ x : ℝ, fL L x)) := by
  have h1 : ∀ n : ℕ, ∫ x in (-(((n + 1 : ℕ) : ℝ) / 2))..(((n + 1 : ℕ) : ℝ) / 2), fN L (n + 1) x =
      ∫ x : ℝ, (Ioc (-(((n + 1 : ℕ) : ℝ) / 2)) (((n + 1 : ℕ) : ℝ) / 2)).indicator (fN L (n + 1)) x := fun n => by
    have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Ioc]
  simp_rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => 64 / (L ^ 2 + 16 * x ^ 2))
    (Eventually.of_forall fun n => ((measurable_fN L (n + 1)).indicator measurableSet_Ioc).aestronglyMeasurable) ?_ (integrable_majorant hL) (Eventually.of_forall fun x => ?_)
  · obtain ⟨m, hm⟩ := exists_nat_ge L
    filter_upwards [eventually_ge_atTop m] with n hn
    refine Eventually.of_forall fun x => ?_
    have hLN : L ≤ ((n + 1 : ℕ) : ℝ) := hm.trans (by exact_mod_cast Nat.le_succ_of_le hn)
    by_cases h : x ∈ Ioc (-(((n + 1 : ℕ) : ℝ) / 2)) (((n + 1 : ℕ) : ℝ) / 2)
    · rw [indicator_of_mem h]
      have h5 := fN_bound hL hLN (abs_le.2 ⟨h.1.le, h.2⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg h5.1]; exact h5.2
    · rw [indicator_of_notMem h, norm_zero]; positivity
  · refine (tendsto_fN hL x).congr' ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (2 * |x| + 1)
    filter_upwards [eventually_ge_atTop m] with n hn
    have h2 : 2 * |x| + 1 ≤ ((n + 1 : ℕ) : ℝ) := hm.trans (by exact_mod_cast Nat.le_succ_of_le hn)
    rw [indicator_of_mem]
    have h3 := abs_lt.1 (show |x| < ((n + 1 : ℕ) : ℝ) / 2 by linarith)
    exact ⟨h3.1, h3.2.le⟩

/-- The sum of `u` over one component of the momentum: the integral `N I(x)` minus an exact correction. -/
lemma sum_uu_sn {N : ℕ} [NeZero N] {x : ℝ} (hx : 0 < x) :
    ∑ k : ZMod N, uu (x + sn k) = N * planeI x - (∫ φ in (-Real.pi)..Real.pi, hh (N * uu (x + 4 * Real.sin (φ / 2) ^ 2))) / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsn : ∀ k : ZMod N, 0 < x + sn k := fun k => by have := sn_nonneg k; linarith
  have h3 : ∀ k : ZMod N, uu (x + sn k) = (∫ φ in (-Real.pi)..Real.pi, Real.log (x + sn k + 4 * Real.sin (φ / 2) ^ 2)) / (2 * Real.pi) := fun k => by
    rw [integral_log_sin (hsn k)]; field_simp
  have hpos : ∀ φ : ℝ, 0 < x + 4 * Real.sin (φ / 2) ^ 2 := fun φ => by positivity
  have h4 : ∀ φ : ℝ, ∑ k : ZMod N, Real.log (x + sn k + 4 * Real.sin (φ / 2) ^ 2) =
      N * uu (x + 4 * Real.sin (φ / 2) ^ 2) - hh (N * uu (x + 4 * Real.sin (φ / 2) ^ 2)) := fun φ => by
    rw [← sum_log_sn (N := N) (hpos φ)]
    exact Finset.sum_congr rfl fun k _ => by rw [add_right_comm]
  have hcA : Continuous fun φ : ℝ => x + 4 * Real.sin (φ / 2) ^ 2 := by fun_prop
  have hcu : Continuous fun φ : ℝ => (N : ℝ) * uu (x + 4 * Real.sin (φ / 2) ^ 2) := continuous_const.mul (continuous_uu.comp hcA)
  have hch : Continuous fun φ : ℝ => hh (N * uu (x + 4 * Real.sin (φ / 2) ^ 2)) := continuous_iff_continuousAt.2 fun φ =>
    ContinuousAt.comp (g := hh) (f := fun φ : ℝ => (N : ℝ) * uu (x + 4 * Real.sin (φ / 2) ^ 2)) (continuousAt_hh (mul_pos hN (uu_pos (hpos φ)))) hcu.continuousAt
  simp_rw [h3]
  rw [← Finset.sum_div, ← intervalIntegral.integral_finsetSum fun k _ => (continuous_log_sin (hsn k)).intervalIntegrable _ _]
  simp_rw [h4]
  rw [intervalIntegral.integral_sub (hcu.intervalIntegrable _ _) (hch.intervalIntegrable _ _), intervalIntegral.integral_const_mul, planeI]
  ring

/-- **The energy of the torus**: `∑_k log (4 sin² (π k₁/N) + 4 sin² (π k₂/N) + a²) = N² I(a²) - ∑_k h - ∫ h`, exactly. -/
theorem sum_log_eig {L : ℝ} (hL : 0 < L) (N : ℕ) [NeZero N] : ∑ k : Site N, Real.log (eig k + (L / N) ^ 2) =
    (N : ℝ) ^ 2 * planeI ((L / N) ^ 2) - (∑ k : ZMod N, fN L N k.valMinAbs + ∫ x in (-((N : ℝ) / 2))..((N : ℝ) / 2), fN L N x) := by
  have hpi := Real.pi_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha : 0 < (L / N) ^ 2 := by positivity
  have hsn : ∀ k : ZMod N, 0 < (L / N) ^ 2 + sn k := fun k => by have := sn_nonneg k; linarith
  have hfN : ∀ k : ZMod N, fN L N k.valMinAbs = hh (N * uu ((L / N) ^ 2 + sn k)) := fun k => by rw [fN, sn]
  -- the sum over the second component
  have h1 : ∑ k : Site N, Real.log (eig k + (L / N) ^ 2) = ∑ k : ZMod N, (N * uu ((L / N) ^ 2 + sn k) - fN L N k.valMinAbs) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfN, ← sum_log_sn (N := N) (hsn k)]
    refine Finset.sum_congr rfl fun l _ => congrArg Real.log ?_
    rw [eig, sn, sn]; ring
  -- the integral in the variable `x = N φ/(2π)`
  have h5 : ∫ φ in (-Real.pi)..Real.pi, hh (N * uu ((L / N) ^ 2 + 4 * Real.sin (φ / 2) ^ 2)) = 2 * Real.pi / N * ∫ x in (-((N : ℝ) / 2))..((N : ℝ) / 2), fN L N x := by
    have hc0 : 0 < 2 * Real.pi / N := by positivity
    have h6 : 2 * Real.pi / N * ((N : ℝ) / 2) = Real.pi := by field_simp
    have h7 : ∀ x : ℝ, fN L N x = hh (N * uu ((L / N) ^ 2 + 4 * Real.sin (2 * Real.pi / N * x / 2) ^ 2)) := fun x => by
      have h8 : 2 * Real.pi / N * x / 2 = Real.pi * x / N := by ring
      rw [h8, fN]
    simp_rw [h7]
    rw [intervalIntegral.integral_comp_mul_left (fun φ => hh (N * uu ((L / N) ^ 2 + 4 * Real.sin (φ / 2) ^ 2))) hc0.ne', mul_neg, h6, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hc0.ne', one_mul]
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_uu_sn ha, h5]
  field_simp; ring

/-- **The second constant (`hfree`).** With the numbers `N₀ n = exp {(N²/2) log (2π) - (N²/2) I(0)}`, `N = n + 1` (the massless field in the infinite plane), the free
energy per area of the free lattice field with mass one, together with the normal ordering, tends to `-1/(8π) + ε(L)`, `ε(L) = finH L/(2 L²) → 0`. -/
theorem free_energy_limit : ∃ (N₀ : ℕ → ℝ) (ε : ℝ → ℝ), (∀ m, 0 < N₀ m) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ L : ℝ, 0 < L →
    Tendsto (fun m : ℕ => planeVarLat (L / ((m + 1 : ℕ) : ℝ)) / 2 + (L ^ 2)⁻¹ * Real.log (lapN (m + 1) L / N₀ m)) atTop (𝓝 (-(1 / (8 * Real.pi)) + ε L)) := by
  refine ⟨fun m => Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 / 2 * Real.log (2 * Real.pi) - ((m + 1 : ℕ) : ℝ) ^ 2 / 2 * planeI 0), fun L => finH L / (2 * L ^ 2), fun m => Real.exp_pos _, ?_, fun L hL => ?_⟩
  · set C : ℝ := ∑' q : ℤ, 64 / ((1 : ℝ) ^ 2 + 16 * (q : ℝ) ^ 2) + ∫ x : ℝ, 64 / ((1 : ℝ) ^ 2 + 16 * x ^ 2) with hC
    have h1 : Tendsto (fun L : ℝ => C / (2 * L ^ 2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).const_mul_atTop two_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with L hL; exact div_nonneg (finH_bound hL).1 (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with L hL; exact div_le_div_of_nonneg_right (finH_bound hL).2 (by positivity)
  · have h1 : Tendsto (fun n : ℕ => L / ((n + 1 : ℕ) : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)), Eventually.of_forall fun n => ?_⟩
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      exact div_pos hL this
    have h2 := (tendsto_plane_energy.comp h1).add (((tendsto_sum_fN hL).add (tendsto_integral_fN hL)).div_const (2 * L ^ 2))
    refine h2.congr fun m => ?_
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    simp only [Function.comp_apply]
    rw [Real.log_div (lapN_pos hL).ne' (Real.exp_pos _).ne', Real.log_exp, log_lapN hL, sum_log_eig hL]
    field_simp
    ring

end FiniteSize

end TorusField
