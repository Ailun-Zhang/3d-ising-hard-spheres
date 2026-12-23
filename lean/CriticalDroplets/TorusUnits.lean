import CriticalDroplets.TorusChi

/-!
# In units of `g` the theory depends on `λ` only

The theory with the potential `i (:χ³: + λ χ)` is defined in `TorusChi` through the field `φ` of mass one with a coupling `i g`. This file shows that the result does not depend on `g`: for all `g, g' > 0`,
every side `L > 0`, `Im λ > 0`, without any premise.

* `Zc_shift`, `latZ_massless`: on the lattice the shift `φ = χ + i/(6 g)`, for a function `ζ`: the dependence on the sources is that of one massless theory, and `g` enters only through
  `σ = λ + (3/4π) log g - 3 v`, `v` the number in the normal ordering;
* `tendsto_latZ_units`, `tendsto_normal_ordering`: the limits for two couplings, with the same `σ`;
* `Z_units`: **the partition functions with an arbitrary bounded function in the linear term agree in the continuum**, up to the factor from the shift of the field;
* `mixed_expMoment`, `corrChi_eq_mixed`: the correlation functions of `χ` are the derivatives of the generating function `⟨exp (-i ∑ ε_i χ(f_i))⟩`;
* `corrChi_units`, `truncChi_units`: **the correlation functions of `χ` depend on `λ` only**;
* `theorem_three_d_units`: **Theorem 3 (d) for every normalization**, in particular for `g = 1`, where `χ = φ - i/6`, `λ = ζ + 1/12`.
-/

set_option linter.style.longLine false

/-! ### The shift `φ = χ + i/(6 g)` on the lattice for functions `ζ` -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ComplexConjugate
open LeeYangCubic (Zc Stable Zc_indep)
open FalseVacuum (torusM torusM_symm quadR_torusM_ge quad_torusM latticeQ lamR)

set_option linter.style.longLine false

namespace TorusField

section Shift

variable {N : ℕ} [NeZero N]

/-- The massless theory on the lattice with the fields `s x`: `∫ exp {-½ ∑ (∇χ)² - i γ ∑ (χ³ + s χ)}` over `χ ∈ ℝ - i`. -/
noncomputable def massless (γ : ℝ) (s : Site N → ℂ) : ℂ := Zc (torusM N 0) (fun _ => γ) 1 fun x => -(Complex.I * γ * s x)

/-- **The shift `φ = χ + i/(6 g)` with a function `ζ`** (for constant `ζ`: `FalseVacuum.lattice_shift`). -/
theorem Zc_shift {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (v : ℝ) (ζ : Site N → ℂ) :
    Zc (torusM N (a ^ 2)) (fun _ => g * a ^ 2) 0 (fun x => -(Complex.I * ((g * a ^ 2 : ℝ) : ℂ) * (((-(3 * v) : ℝ) : ℂ) + ζ x))) =
      Complex.exp (∑ x, (a : ℂ) ^ 2 * (1 / (108 * (g : ℂ) ^ 2) + (ζ x - 3 * v) / 6)) * massless (g * a ^ 2) fun x => 1 / (12 * (g : ℂ) ^ 2) + (ζ x - 3 * v) := by
  have hγ : 0 < g * a ^ 2 := by positivity
  have hstab : ∀ κ : ℝ, 0 < κ → Stable (torusM N 0) (fun _ => g * a ^ 2) κ (3 * κ * (g * a ^ 2)) := fun κ hκ χ => by
    have h1 := quadR_torusM_ge N 0 χ
    rw [zero_div, zero_mul] at h1
    rw [LeeYangCubic.sq, ← Finset.mul_sum]; nlinarith
  -- the line of integration
  have hind : massless (g * a ^ 2) (fun x : Site N => 1 / (12 * (g : ℂ) ^ 2) + (ζ x - 3 * v)) =
      Zc (torusM N 0) (fun _ => g * a ^ 2) (1 / (6 * g)) fun x => -(Complex.I * ((g * a ^ 2 : ℝ) : ℂ) * (1 / (12 * (g : ℂ) ^ 2) + (ζ x - 3 * v))) := by
    rw [massless]
    have h6 : 0 < 1 / (6 * g) := by positivity
    rcases le_total 1 (1 / (6 * g)) with h | h
    · exact Zc_indep (torusM_symm N 0) (fun _ => hγ) zero_le_one h (by positivity) (hstab 1 one_pos) _
    · exact (Zc_indep (torusM_symm N 0) (fun _ => hγ) h6.le h (by positivity) (hstab _ h6) _).symm
  rw [hind, Zc, Zc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [LeeYangCubic.cubic, LeeYangCubic.cubic, LeeYangCubic.gauss, LeeYangCubic.gauss, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, quad_torusM, quad_torusM]
  congr 1
  -- the identity of the exponents, site by site
  rw [latticeQ, latticeQ]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [LeeYangCubic.shift]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  push_cast
  field_simp
  ring_nf
  simp only [hI2, hI3, hI4]
  ring

/-- The variable of the massless theory that belongs to `λ`, the coupling `g` and the number `v` in the normal ordering. -/
noncomputable def sig (g v : ℝ) (lam : ℂ) : ℂ := lam + ((3 / (8 * Real.pi) * Real.log (g ^ 2) - 3 * v : ℝ) : ℂ)

/-- **The lattice theory of `φ` in terms of the massless theory**: the dependence on the function `η` is `exp (a²/6 ∑ η) M₀(σ + η)`, and `M₀` depends on the coupling only through `σ`. The torus of `φ` has the
side `L/√g`, so that `g a² = (L/N)²`. -/
theorem latZ_massless {g L : ℝ} (hg : 0 < g) (hL : 0 < L) (v : ℝ) (lam : ℂ) :
    ∃ P : ℂ, ∀ η : Site N → ℂ, latZ g (L / Real.sqrt g) (lapLaw N (L / Real.sqrt g)) v (fun x => lam - lamR (g ^ 2) + η x) =
      P * Complex.exp ((L / N) ^ 2 / (6 * g) * ∑ x, η x) * massless ((L / N) ^ 2) fun x : Site N => sig g v lam + η x := by
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set a : ℝ := L / Real.sqrt g / N with ha
  have ha0 : 0 < a := by positivity
  have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg.le
  have hγ : g * a ^ 2 = (L / N) ^ 2 := by rw [ha, div_pow, div_pow, hsq]; field_simp
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hac : (a : ℂ) ^ 2 = ((L / N : ℝ) : ℂ) ^ 2 / g := by
    have h1 : a ^ 2 = (L / N) ^ 2 / g := by rw [← hγ]; field_simp
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) h1
  refine ⟨Complex.exp (∑ _x : Site N, (a : ℂ) ^ 2 * (1 / (108 * (g : ℂ) ^ 2) + (lam - lamR (g ^ 2) - 3 * v) / 6)) / lapN N (L / Real.sqrt g), fun η => ?_⟩
  have h1 := latZ_lap_eq (N := N) (div_pos hL hs) g v fun x => lam - lamR (g ^ 2) + η x
  have h2 := Zc_shift (N := N) ha0 hg v fun x => lam - lamR (g ^ 2) + η x
  have h3 : (hfld g (L / Real.sqrt g) v fun x : Site N => lam - lamR (g ^ 2) + η x) = fun x => -(Complex.I * ((g * a ^ 2 : ℝ) : ℂ) * (((-(3 * v) : ℝ) : ℂ) + (lam - lamR (g ^ 2) + η x))) := rfl
  rw [h1, h3, h2, hγ]
  have h4 : (fun x : Site N => 1 / (12 * (g : ℂ) ^ 2) + (lam - lamR (g ^ 2) + η x - 3 * v)) = fun x => sig g v lam + η x := by
    ext x
    rw [sig, lamR]; push_cast; ring
  have h5 : ∑ x : Site N, (a : ℂ) ^ 2 * (1 / (108 * (g : ℂ) ^ 2) + (lam - lamR (g ^ 2) + η x - 3 * v) / 6) =
      ∑ _x : Site N, (a : ℂ) ^ 2 * (1 / (108 * (g : ℂ) ^ 2) + (lam - lamR (g ^ 2) - 3 * v) / 6) + (L / N) ^ 2 / (6 * g) * ∑ x, η x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hac]; push_cast; field_simp; ring
  rw [h4, h5, Complex.exp_add]
  ring

end Shift

end TorusField

/-! ### The theory of `χ` does not depend on the coupling `g` -/

open FalseVacuum (lamR)

set_option linter.style.longLine false

namespace TorusField

section Units

variable {g L : ℝ}

/-- The change of variables `y = √g x`. -/
lemma integral_box_scale (hg : 0 < g) (L : ℝ) (H : ℝ × ℝ → ℂ) : ∫ x in box (L / Real.sqrt g), H (Real.sqrt g * x.1, Real.sqrt g * x.2) = ((1 / g : ℝ) : ℂ) * ∫ y in box L, H y := by
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  have hmem : ∀ x : ℝ × ℝ, Real.sqrt g • x ∈ box L ↔ x ∈ box (L / Real.sqrt g) := fun x => by
    have e1 : ∀ t : ℝ, Real.sqrt g * t ∈ Ioc (-(L / 2)) (L / 2) ↔ t ∈ Ioc (-(L / Real.sqrt g / 2)) (L / Real.sqrt g / 2) := fun t => by
      have e2 : L / Real.sqrt g / 2 = L / 2 / Real.sqrt g := by ring
      have e3 : -(L / 2 / Real.sqrt g) = -(L / 2) / Real.sqrt g := by ring
      rw [mem_Ioc, mem_Ioc, e2, e3, div_lt_iff₀ hs, le_div_iff₀ hs, mul_comm t]
    exact and_congr (e1 x.1) (e1 x.2)
  have h1 := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ)) ((box L).indicator H) (Real.sqrt g)
  have h2 : (fun x : ℝ × ℝ => (box L).indicator H (Real.sqrt g • x)) = (box (L / Real.sqrt g)).indicator fun x => H (Real.sqrt g * x.1, Real.sqrt g * x.2) := by
    ext x
    by_cases hx : x ∈ box (L / Real.sqrt g)
    · rw [indicator_of_mem hx, indicator_of_mem ((hmem x).2 hx)]; rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx ((hmem x).1 h)]
  rw [h2, integral_indicator (measurableSet_box _), integral_indicator (measurableSet_box _)] at h1
  rw [h1, Module.finrank_prod, Module.finrank_self, Real.sq_sqrt hg.le, abs_of_pos (inv_pos.2 hg), Complex.real_smul, one_div]

/-- The modes in the two units. -/
lemma mode_scale (hg : 0 < g) (hL : 0 < L) {N : ℕ} [NeZero N] (k : ℤ × ℤ) (x : Site N) : mode (L / Real.sqrt g) k (pos (L / Real.sqrt g) x) = Real.sqrt g * mode L k (pos L x) := by
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  rw [mode_eq, mode_eq, wave_pos (div_pos hL hs), wave_pos hL]; field_simp

lemma mode_scale' (hg : 0 < g) (hL : 0 < L) (k : ℤ × ℤ) (x : ℝ × ℝ) : mode (L / Real.sqrt g) k x = Real.sqrt g * mode L k (Real.sqrt g * x.1, Real.sqrt g * x.2) := by
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  rw [mode, mode]
  have h1 : 2 * Real.pi / (L / Real.sqrt g) * (k.1 * x.1 + k.2 * x.2) = 2 * Real.pi / L * (k.1 * (Real.sqrt g * x.1) + k.2 * (Real.sqrt g * x.2)) := by field_simp
  rw [h1]; field_simp

/-- **The limit of the lattice theories in the units of `χ`**: the function `F` is given in the units of `χ`, and the number in the normal ordering is that of the infinite plane. -/
theorem tendsto_latZ_units (hg : 0 < g) (hL : 0 < L) {F : ℝ × ℝ → ℂ} {B : ℝ} (hF : Measurable F) (hB : ∀ y, ‖F y‖ ≤ B) (ζ : ℂ) {v : ℕ → ℝ}
    (hv : Tendsto (fun n => v n - (∑ k : Site (n + 1), lapSpec (L / Real.sqrt g) k) / (L / Real.sqrt g) ^ 2) atTop (𝓝 (-shift (L / Real.sqrt g)))) :
    Tendsto (fun n => latZ g (L / Real.sqrt g) (lapLaw (n + 1) (L / Real.sqrt g)) (v n) fun x => ζ + cellMean L F x) atTop
      (𝓝 (Z g (L / Real.sqrt g) fun x => ζ + F (Real.sqrt g * x.1, Real.sqrt g * x.2))) := by
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  have hl : 0 < L / Real.sqrt g := div_pos hL hs
  have hN : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  set Ψ : ℝ × ℝ → ℂ := fun x => ζ + F (Real.sqrt g * x.1, Real.sqrt g * x.2) with hΨ
  have hΨm : Measurable Ψ := measurable_const.add (hF.comp ((measurable_fst.const_mul _).prodMk (measurable_snd.const_mul _)))
  have hΨB : ∀ y, ‖Ψ y‖ ≤ ‖ζ‖ + B := fun y => (norm_add_le _ _).trans (by gcongr; exact hB _)
  have hgs : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg.le
  -- the Fourier coefficients
  have hcoef : ∀ k : ℤ × ℤ, Tendsto (fun n : ℕ => (((L / Real.sqrt g) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 * ∑ x : Site (n + 1), (ζ + cellMean L F x) * (mode (L / Real.sqrt g) k (pos (L / Real.sqrt g) x) : ℂ)) atTop
      (𝓝 (∫ x in box (L / Real.sqrt g), Ψ x * (mode (L / Real.sqrt g) k x : ℂ))) := fun k => by
    have h1 := tendsto_coef_const (α := ℕ) (l := atTop) hl (Li := fun _ => L / Real.sqrt g) tendsto_const_nhds (N := fun n => n + 1) hN ζ k
    have h2 := (tendsto_coef_cellMean (α := ℕ) (l := atTop) hL (Li := fun _ => L) tendsto_const_nhds (N := fun n => n + 1) hN hF hB k).const_mul (((1 / Real.sqrt g : ℝ)) : ℂ)
    have h3 : ∫ x in box (L / Real.sqrt g), Ψ x * (mode (L / Real.sqrt g) k x : ℂ) =
        (∫ x in box (L / Real.sqrt g), ζ * (mode (L / Real.sqrt g) k x : ℂ)) + ((1 / Real.sqrt g : ℝ) : ℂ) * ∫ x in box L, F x * (mode L k x : ℂ) := by
      have i1 : IntegrableOn (fun x => ζ * (mode (L / Real.sqrt g) k x : ℂ)) (box (L / Real.sqrt g)) := ((isBdd_mode hl k).integrableOn _).const_mul ζ
      have i2 : IntegrableOn (fun x : ℝ × ℝ => F (Real.sqrt g * x.1, Real.sqrt g * x.2) * (mode (L / Real.sqrt g) k x : ℂ)) (box (L / Real.sqrt g)) :=
        integrable_mul_mode (integrableOn_of_bounded (hF.comp ((measurable_fst.const_mul _).prodMk (measurable_snd.const_mul _))) (fun y => hB _) _) k
      have e1 : ∀ x : ℝ × ℝ, Ψ x * (mode (L / Real.sqrt g) k x : ℂ) = ζ * (mode (L / Real.sqrt g) k x : ℂ) + F (Real.sqrt g * x.1, Real.sqrt g * x.2) * (mode (L / Real.sqrt g) k x : ℂ) := fun x => by
        rw [hΨ]; ring
      simp_rw [e1]
      rw [integral_add i1 i2]
      congr 1
      have e2 := integral_box_scale hg L fun y => F y * ((Real.sqrt g : ℂ) * (mode L k y : ℂ))
      have e3 : ∀ x : ℝ × ℝ, F (Real.sqrt g * x.1, Real.sqrt g * x.2) * (mode (L / Real.sqrt g) k x : ℂ) =
          F (Real.sqrt g * x.1, Real.sqrt g * x.2) * ((Real.sqrt g : ℂ) * (mode L k (Real.sqrt g * x.1, Real.sqrt g * x.2) : ℂ)) := fun x => by
        rw [mode_scale' hg hL]; push_cast; ring
      simp_rw [e3]
      rw [e2]
      have e4 : ∀ y, F y * ((Real.sqrt g : ℂ) * (mode L k y : ℂ)) = (Real.sqrt g : ℂ) * (F y * (mode L k y : ℂ)) := fun y => by ring
      simp_rw [e4]
      rw [integral_const_mul (Real.sqrt g : ℂ), ← mul_assoc]
      congr 1
      rw [← Complex.ofReal_mul]; congr 1
      nth_rewrite 1 [← hgs]; field_simp
    rw [h3]
    refine (h1.add h2).congr fun n => ?_
    simp_rw [add_mul, Finset.sum_add_distrib, mode_scale hg hL]
    rw [mul_add]
    congr 1
    have e1 : (((1 / Real.sqrt g : ℝ)) : ℂ) * ((L / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = (((L / Real.sqrt g) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 * (Real.sqrt g : ℂ) := by
      have e2 : 1 / Real.sqrt g * (L / ((n + 1 : ℕ) : ℝ)) ^ 2 = ((L / Real.sqrt g) / ((n + 1 : ℕ) : ℝ)) ^ 2 * Real.sqrt g := by field_simp
      exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) e2
    rw [← mul_assoc, e1, mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by push_cast; ring
  have h1 := tendsto_latZ (α := ℕ) (l := atTop) hl (Li := fun _ => L / Real.sqrt g) tendsto_const_nhds (N := fun n => n + 1) hN
    (s := fun n => lapSpec (L / Real.sqrt g)) (fun n k => lapSpec_nonneg _ k) (fun n k => lapSpec_neg _ k) (K := Real.pi ^ 2)
    (Eventually.of_forall fun n k => lapSpec_le hl hl (by linarith) k) (tendsto_lapSpec hl tendsto_const_nhds hN)
    (μ := fun n => lapLaw (n + 1) (L / Real.sqrt g)) (fun n => isGaussianCov_lapLaw hl) hv (ζ := Ψ) (integrableOn_of_bounded hΨm hΨB _)
    (ζi := fun n x => ζ + cellMean L F x) (B := ‖ζ‖ + B) (Eventually.of_forall fun n x => (norm_add_le _ _).trans (by gcongr; exact norm_cellMean_le hL hB x)) hcoef g
  have h2 : ZT g (L / Real.sqrt g) (fun x => Ψ x - 3 * ((-shift (L / Real.sqrt g) : ℝ) : ℂ)) = Z g (L / Real.sqrt g) Ψ := by
    rw [Z_eq_ZT g hl hΨm hΨB]; congr 1; ext x; push_cast; ring
  rwa [h2] at h1

/-- The numbers in the normal ordering for two couplings, chosen such that the massless theory is the same. -/
lemma tendsto_normal_ordering {g' : ℝ} (hg : 0 < g) (hg' : 0 < g') (hL : 0 < L) :
    Tendsto (fun n : ℕ => ((∑ k : Site (n + 1), lapSpec (L / Real.sqrt g) k) / (L / Real.sqrt g) ^ 2 - shift (L / Real.sqrt g) + 1 / (4 * Real.pi) * (Real.log g' - Real.log g)) -
      (∑ k : Site (n + 1), lapSpec (L / Real.sqrt g') k) / (L / Real.sqrt g') ^ 2) atTop (𝓝 (-shift (L / Real.sqrt g'))) := by
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  have hs' : 0 < Real.sqrt g' := Real.sqrt_pos.2 hg'
  obtain ⟨c, -, -, h1⟩ := tendsto_lapVar_log
  have h2 := h1 (L / Real.sqrt g) (div_pos hL hs)
  have h3 := h1 (L / Real.sqrt g') (div_pos hL hs')
  have h4 := (h2.sub h3).sub_const (shift (L / Real.sqrt g))
  have h5 : c + shift (L / Real.sqrt g) - (c + shift (L / Real.sqrt g')) - shift (L / Real.sqrt g) = -shift (L / Real.sqrt g') := by ring
  rw [h5] at h4
  refine h4.congr fun n => ?_
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [Real.log_div (div_pos hL hs).ne' hn.ne', Real.log_div (div_pos hL hs').ne' hn.ne', Real.log_div hL.ne' hs.ne', Real.log_div hL.ne' hs'.ne', Real.log_sqrt hg.le, Real.log_sqrt hg'.le]
  have hpi := Real.pi_pos
  field_simp
  ring

/-- **In units of `g` the theory depends on `λ` only**, for the partition functions with a function `F` in the linear term, in the continuum: for all couplings `g, g' > 0`, every `L > 0`, every complex `λ`, and every
bounded measurable function `F` in the units of `χ`. -/
theorem Z_units {g' : ℝ} (hg : 0 < g) (hg' : 0 < g') (hL : 0 < L) {F : ℝ × ℝ → ℂ} {B : ℝ} (hF : Measurable F) (hB : ∀ y, ‖F y‖ ≤ B) (lam : ℂ) :
    Z g (L / Real.sqrt g) (fun x => lam - lamR (g ^ 2) + F (Real.sqrt g * x.1, Real.sqrt g * x.2)) * Z g' (L / Real.sqrt g') (fun _ => lam - lamR (g' ^ 2)) * Complex.exp (-((∫ y in box L, F y) / (6 * g))) =
      Z g' (L / Real.sqrt g') (fun x => lam - lamR (g' ^ 2) + F (Real.sqrt g' * x.1, Real.sqrt g' * x.2)) * Z g (L / Real.sqrt g) (fun _ => lam - lamR (g ^ 2)) *
        Complex.exp (-((∫ y in box L, F y) / (6 * g'))) := by
  set v : ℕ → ℝ := fun n => (∑ k : Site (n + 1), lapSpec (L / Real.sqrt g) k) / (L / Real.sqrt g) ^ 2 - shift (L / Real.sqrt g) with hv
  set v' : ℕ → ℝ := fun n => v n + 1 / (4 * Real.pi) * (Real.log g' - Real.log g) with hv'
  have t1 : Tendsto (fun n => v n - (∑ k : Site (n + 1), lapSpec (L / Real.sqrt g) k) / (L / Real.sqrt g) ^ 2) atTop (𝓝 (-shift (L / Real.sqrt g))) := by
    refine tendsto_const_nhds.congr fun n => ?_
    rw [hv]; ring
  have t2 : Tendsto (fun n => v' n - (∑ k : Site (n + 1), lapSpec (L / Real.sqrt g') k) / (L / Real.sqrt g') ^ 2) atTop (𝓝 (-shift (L / Real.sqrt g'))) := tendsto_normal_ordering hg hg' hL
  -- the four limits
  have a1 := tendsto_latZ_units hg hL hF hB (lam - lamR (g ^ 2)) t1
  have a2 := tendsto_latZ_units hg' hL hF hB (lam - lamR (g' ^ 2)) t2
  have a3 := tendsto_latZ_units hg hL (F := fun _ => 0) (B := 0) measurable_const (fun _ => by simp) (lam - lamR (g ^ 2)) t1
  have a4 := tendsto_latZ_units hg' hL (F := fun _ => 0) (B := 0) measurable_const (fun _ => by simp) (lam - lamR (g' ^ 2)) t2
  have hc0 : ∀ (n : ℕ) (x : Site (n + 1)), cellMean L (fun _ => (0 : ℂ)) x = 0 := fun n x => by simp [cellMean]
  simp only [hc0, add_zero] at a3 a4
  have b1 := (a1.mul a4).mul_const (Complex.exp (-((∫ y in box L, F y) / (6 * g))))
  have b2 := (a2.mul a3).mul_const (Complex.exp (-((∫ y in box L, F y) / (6 * g'))))
  refine tendsto_nhds_unique b1 (b2.congr fun n => ?_)
  -- the identity on the lattice
  obtain ⟨P, hP⟩ := latZ_massless (N := n + 1) hg hL (v n) lam
  obtain ⟨P', hP'⟩ := latZ_massless (N := n + 1) hg' hL (v' n) lam
  have hsig : sig g' (v' n) lam = sig g (v n) lam := by
    rw [sig, sig]; congr 2
    rw [hv', Real.log_pow, Real.log_pow]
    have hpi := Real.pi_pos
    push_cast; field_simp; ring
  have hsum : ((L / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 * ∑ x : Site (n + 1), cellMean L F x = ∫ y in box L, F y := by
    have h1 := sum_cellMean hL (integrableOn_of_bounded hF hB L) (N := n + 1) fun _ => 1
    simpa using h1
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hgc' : (g' : ℂ) ≠ 0 := by exact_mod_cast hg'.ne'
  have e0 : ∀ γ : ℂ, γ ≠ 0 → ((L : ℂ) / ((n + 1 : ℕ) : ℂ)) ^ 2 / (6 * γ) * ∑ x : Site (n + 1), cellMean L F x = (∫ y in box L, F y) / (6 * γ) := fun γ hγ => by
    rw [← hsum]; push_cast; field_simp
  have e1 := hP fun x => cellMean L F x
  have e2 := hP' fun x => cellMean L F x
  have e3 := hP fun _ => 0
  have e4 := hP' fun _ => 0
  simp only [add_zero, Finset.sum_const_zero, mul_zero, Complex.exp_zero, mul_one] at e3 e4
  rw [hsig] at e2 e4
  rw [e0 g hgc] at e1
  rw [e0 g' hgc'] at e2
  rw [e1, e2, e3, e4]
  have x1 : Complex.exp ((∫ y in box L, F y) / (6 * g)) * Complex.exp (-((∫ y in box L, F y) / (6 * g))) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have x2 : Complex.exp ((∫ y in box L, F y) / (6 * g')) * Complex.exp (-((∫ y in box L, F y) / (6 * g'))) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination P' * massless ((L / ((n + 1 : ℕ) : ℝ)) ^ 2) (fun x : Site (n + 1) => sig g (v n) lam + cellMean L F x) * (P * massless ((L / ((n + 1 : ℕ) : ℝ)) ^ 2) fun _ : Site (n + 1) => sig g (v n) lam) * (x2 - x1)

end Units

end TorusField

/-! ### The correlation functions of `χ` do not depend on the coupling `g`; Theorem 3 (d) for every normalization -/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open FalseVacuum (pd mixed lamR)

set_option linter.style.longLine false

namespace TorusField

/-! #### Mixed derivatives of exponential moments -/

section Moments4

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℂ}

/-- `∂ⁿ/∂ε_1 ⋯ ∂ε_n E [A exp (∑ ε_i X_i)] = E [A X_1 ⋯ X_n exp (∑ ε_i X_i)]` for random variables with all exponential moments. -/
theorem mixed_expMoment (hX : ∀ i, AEStronglyMeasurable (X i) P) (l : List ι) : ∀ {A : Ω → ℂ}, AEStronglyMeasurable A P →
    (∀ r : ℝ, Integrable (fun ω => ‖A ω‖ * Real.exp (r * ∑ i, ‖X i ω‖)) P) → ∀ ε : ι → ℂ,
      mixed l (fun ε => ∫ ω, A ω * Complex.exp (∑ i, ε i * X i ω) ∂P) ε = ∫ ω, A ω * (l.map fun i => X i ω).prod * Complex.exp (∑ i, ε i * X i ω) ∂P := by
  set B : Ω → (ι → ℂ) →L[ℂ] ℂ := fun ω => ∑ i, X i ω • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i with hBdef
  have hBa : ∀ ω ε, B ω ε = ∑ i, ε i * X i ω := fun ω ε => by
    rw [hBdef]; dsimp only
    rw [_root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  have hBn : ∀ ω, ‖B ω‖ ≤ ∑ i, ‖X i ω‖ := fun ω => by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun z => ?_
    rw [hBa]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (norm_nonneg _)
  have hB : AEStronglyMeasurable B P := Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hX i).smul_const _
  have hS : AEStronglyMeasurable (fun ω => ∑ i, ‖X i ω‖) P := Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hX i).norm
  have hdom : ∀ {A : Ω → ℂ}, AEStronglyMeasurable A P → (∀ r : ℝ, Integrable (fun ω => ‖A ω‖ * Real.exp (r * ∑ i, ‖X i ω‖)) P) → ∀ r : ℝ, 0 ≤ r →
      Integrable (fun ω => ‖A ω‖ * Real.exp (r * ‖B ω‖)) P := fun {A} hA h r hr => by
    refine (h r).mono' (hA.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable (hB.norm.const_mul r))) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hBn ω) hr)) (norm_nonneg _)
  simp_rw [← hBa]
  induction l with
  | nil => intro A _ _ ε; simp [mixed]
  | cons j l ih =>
    intro A hA h ε
    have hA' : AEStronglyMeasurable (fun ω => A ω * X j ω) P := hA.mul (hX j)
    have hXj : ∀ ω, ‖X j ω‖ ≤ ∑ i, ‖X i ω‖ := fun ω => Finset.single_le_sum (f := fun i => ‖X i ω‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
    have h' : ∀ r : ℝ, Integrable (fun ω => ‖A ω * X j ω‖ * Real.exp (r * ∑ i, ‖X i ω‖)) P := fun r => by
      refine (h (r + 1)).mono' (hA'.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable (hS.const_mul r))) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h1 : Real.exp ((r + 1) * ∑ i, ‖X i ω‖) = Real.exp (∑ i, ‖X i ω‖) * Real.exp (r * ∑ i, ‖X i ω‖) := by rw [← Real.exp_add]; ring_nf
      rw [h1]
      exact mul_le_mul_of_nonneg_right ((hXj ω).trans (by linarith [Real.add_one_le_exp (∑ i, ‖X i ω‖)])) (Real.exp_pos _).le
    have hpd : pd j (fun ε => ∫ ω, A ω * Complex.exp (B ω ε) ∂P) = fun ε => ∫ ω, A ω * X j ω * Complex.exp (B ω ε) ∂P := by
      ext ε
      have a1 : AnalyticOnNhd ℂ (fun ε => ∫ ω, A ω * Complex.exp (B ω ε) ∂P) univ := analyticOnNhd_expMoment hA hB (hdom hA h)
      set H : (ι → ℂ) → ℂ := fun ε => ∫ ω, A ω * Complex.exp (B ω ε) ∂P with hH
      have a2 : HasDerivAt (fun t : ℂ => H (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ))) (pd j H ε) 0 := by
        have b1 : HasFDerivAt H (fderiv ℂ H ε) (ε + (0 : ℂ) • (Pi.single j (1 : ℂ) : ι → ℂ)) := by rw [zero_smul, add_zero]; exact (a1 ε (mem_univ _)).differentiableAt.hasFDerivAt
        have b2 : HasDerivAt (fun t : ℂ => ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) (Pi.single j (1 : ℂ)) 0 := by
          have b3 := ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j (1 : ℂ) : ι → ℂ)).const_add ε
          rwa [one_smul] at b3
        exact b1.comp_hasDerivAt 0 b2
      have a3 : HasDerivAt (fun t : ℂ => H (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ))) (∫ ω, A ω * Complex.exp (B ω ε) * X j ω ∂P) 0 := by
        have hE : AEStronglyMeasurable (fun ω => A ω * Complex.exp (B ω ε)) P :=
          hA.mul (Complex.continuous_exp.comp_aestronglyMeasurable ((ContinuousLinearMap.apply ℂ ℂ ε).continuous.comp_aestronglyMeasurable hB))
        have b1 := hasDerivAt_expMoment hE (hX j) fun r hr => by
          refine (h (r + ‖ε‖)).mono' (hE.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable ((hX j).norm.const_mul r))) (Eventually.of_forall fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, mul_assoc, Complex.norm_exp, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
          have c1 := (Complex.re_le_norm _).trans (((B ω).le_opNorm ε).trans (mul_le_mul_of_nonneg_right (hBn ω) (norm_nonneg ε)))
          have c4 : r * ‖X j ω‖ ≤ r * ∑ i, ‖X i ω‖ := mul_le_mul_of_nonneg_left (hXj ω) hr
          linarith
        refine b1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp only [hH]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        beta_reduce
        have c1 : B ω (Pi.single j 1) = X j ω := by
          rw [hBa, Finset.sum_eq_single j]
          · simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · simp
        rw [map_add, map_smul, Complex.exp_add, smul_eq_mul, c1]; ring
      rw [a2.unique a3]
      exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
    rw [show mixed (j :: l) (fun ε => ∫ ω, A ω * Complex.exp (B ω ε) ∂P) ε = mixed l (pd j fun ε => ∫ ω, A ω * Complex.exp (B ω ε) ∂P) ε from rfl, hpd, ih hA' h' ε]
    exact integral_congr_ae (Eventually.of_forall fun ω => by beta_reduce; rw [List.map_cons, List.prod_cons]; ring)

end Moments4

/-! #### The correlation functions of `χ` as derivatives of the generating function -/

section Derivative

variable {g L : ℝ} {n : ℕ} {f : Fin n → ℝ × ℝ → ℝ}

theorem corrChi_eq_mixed (hL : 0 < L / Real.sqrt g) (hf : ∀ i, IsBdd (scale g (f i))) (lam : ℂ) :
    corrChi g L f lam = Complex.I ^ n * mixed (List.finRange n) (fun ε => chiMean g L lam fun ξ => Complex.exp (-(Complex.I * ∑ i, ε i * chi g L (f i) ξ))) 0 := by
  set ℓ := L / Real.sqrt g with hℓ
  set ζ : ℂ := lam - lamR (g ^ 2) with hζ
  set W : Noise → ℂ := fun ξ => Complex.exp (-(Complex.I * g * (cubic ℓ ξ + smeared ℓ (fun _ => ζ) ξ))) with hW
  set A : Noise → ℂ := fun ξ => W ξ / Z g ℓ fun _ => ζ with hA
  set X : Fin n → Noise → ℂ := fun i ξ => -(Complex.I * chi g L (f i) ξ) with hXdef
  have hphi : ∀ i, AEStronglyMeasurable (phi ℓ (scale g (f i))) noise := fun i => (memLp_phi hL (hf i)).aestronglyMeasurable
  have hX : ∀ i, AEStronglyMeasurable (X i) noise := fun i =>
    ((((Complex.continuous_ofReal.comp_aestronglyMeasurable (hphi i)).const_mul _).sub aestronglyMeasurable_const).const_mul _).neg
  have hWi := integrable_prod_weight g hL hf ζ ∅
  simp only [Finset.prod_empty, one_mul] at hWi
  have hAm : AEStronglyMeasurable A noise := (hWi.aestronglyMeasurable.mul_const (Z g ℓ fun _ => ζ)⁻¹).congr (Eventually.of_forall fun ξ => (div_eq_mul_inv _ _).symm)
  have hf' : ∀ k : Option (Fin n), IsBdd ((fun o : Option (Fin n) => o.elim one2 fun i => scale g (f i)) k) := fun k => by cases k with
    | none => exact isBdd_one2
    | some k => exact hf k
  have h3 := smeared_lincomb hL (κ := Unit) (f := fun _ => one2) (fun _ => isBdd_one2) fun _ => ζ
  have h4 : (fun x => ∑ _k : Unit, ζ * ((one2 x : ℝ) : ℂ)) = fun _ => ζ := by ext x; simp [one2]
  rw [h4] at h3
  -- the exponential moments
  set D : ℝ := ∑ i, ‖Complex.I / (6 * g) * ((∫ y in box L, f i y : ℝ) : ℂ)‖ with hD
  have hXn : ∀ ξ, ∑ i, ‖X i ξ‖ ≤ |g| * ∑ i, |phi ℓ (scale g (f i)) ξ| + D := fun ξ => by
    rw [Finset.mul_sum, hD, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [hXdef]
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, chi]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) le_rfl)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hAi : ∀ r : ℝ, Integrable (fun ξ => ‖A ξ‖ * Real.exp (r * ∑ i, ‖X i ξ‖)) noise := fun r => by
    have h1 := (integrable_exp_sum_abs_phi hL hf' (|g| * ‖ζ‖ + |r| * |g|)).const_mul (‖(Z g ℓ fun _ => ζ)⁻¹‖ * Real.exp (|r| * D))
    have hS : AEStronglyMeasurable (fun ξ => ∑ i, ‖X i ξ‖) noise := Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hX i).norm
    refine h1.mono' (hAm.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable (hS.const_mul r))) ?_
    filter_upwards [h3] with ξ e
    have e1 : ‖A ξ‖ ≤ ‖(Z g ℓ fun _ => ζ)⁻¹‖ * Real.exp (|g| * ‖ζ‖ * |phi ℓ one2 ξ|) := by
      simp only [hA, hW]
      rw [div_eq_mul_inv, norm_mul, mul_comm, e, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have e3 : (-(Complex.I * g * (cubic ℓ ξ + ∑ _k : Unit, ζ * (phi ℓ one2 ξ : ℂ)))).re = (-(Complex.I * g * (ζ * (phi ℓ one2 ξ : ℂ)))).re := by simp [Complex.mul_re, Complex.mul_im]
      rw [e3]
      refine (Complex.re_le_norm _).trans (le_of_eq ?_)
      simp; ring
    have e4 : ∑ k : Option (Fin n), |phi ℓ ((fun o : Option (Fin n) => o.elim one2 fun i => scale g (f i)) k) ξ| = |phi ℓ one2 ξ| + ∑ i, |phi ℓ (scale g (f i)) ξ| := Fintype.sum_option _
    have e5 : 0 ≤ ∑ i, |phi ℓ (scale g (f i)) ξ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have e6 : 0 ≤ ∑ i, ‖X i ξ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have e7 := abs_nonneg (phi ℓ one2 ξ)
    have e8 : r * ∑ i, ‖X i ξ‖ ≤ |r| * (|g| * ∑ i, |phi ℓ (scale g (f i)) ξ| + D) := (mul_le_mul_of_nonneg_right (le_abs_self r) e6).trans (mul_le_mul_of_nonneg_left (hXn ξ) (abs_nonneg r))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), e4]
    calc ‖A ξ‖ * Real.exp (r * ∑ i, ‖X i ξ‖) ≤ ‖(Z g ℓ fun _ => ζ)⁻¹‖ * Real.exp (|g| * ‖ζ‖ * |phi ℓ one2 ξ|) * Real.exp (|r| * (|g| * ∑ i, |phi ℓ (scale g (f i)) ξ| + D)) :=
          mul_le_mul e1 (Real.exp_le_exp.2 e8) (Real.exp_pos _).le (by positivity)
      _ = ‖(Z g ℓ fun _ => ζ)⁻¹‖ * Real.exp (|r| * D) * Real.exp (|g| * ‖ζ‖ * |phi ℓ one2 ξ| + |r| * |g| * ∑ i, |phi ℓ (scale g (f i)) ξ|) := by
          have e9 : Real.exp (|g| * ‖ζ‖ * |phi ℓ one2 ξ|) * Real.exp (|r| * (|g| * ∑ i, |phi ℓ (scale g (f i)) ξ| + D)) =
              Real.exp (|r| * D) * Real.exp (|g| * ‖ζ‖ * |phi ℓ one2 ξ| + |r| * |g| * ∑ i, |phi ℓ (scale g (f i)) ξ|) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linear_combination ‖(Z g ℓ fun _ => ζ)⁻¹‖ * e9
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have f1 : 0 ≤ |r| * |g| * |phi ℓ one2 ξ| := by positivity
          have f2 : 0 ≤ |g| * ‖ζ‖ * ∑ i, |phi ℓ (scale g (f i)) ξ| := by positivity
          nlinarith
  have h5 : (fun ε : Fin n → ℂ => chiMean g L lam fun ξ => Complex.exp (-(Complex.I * ∑ i, ε i * chi g L (f i) ξ))) = fun ε => ∫ ξ, A ξ * Complex.exp (∑ i, ε i * X i ξ) ∂noise := by
    ext ε
    rw [chiMean, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have h6 : ∑ i, ε i * X i ξ = -(Complex.I * ∑ i, ε i * chi g L (f i) ξ) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp only [hXdef]; ring
    beta_reduce
    rw [h6]; simp only [hA, hW]; ring
  rw [h5, mixed_expMoment hX (List.finRange n) hAm hAi 0, corrChi, chiMean, ← integral_div, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  have h7 : ((List.finRange n).map fun i => X i ξ).prod = (-Complex.I) ^ n * ∏ i, chi g L (f i) ξ := by
    rw [← Fin.prod_univ_def]
    have h8 : ∀ i, X i ξ = -Complex.I * chi g L (f i) ξ := fun i => by simp only [hXdef]; ring
    simp_rw [h8]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h9 : Complex.I ^ n * (-Complex.I) ^ n = 1 := by rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  rw [h7]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.exp_zero, mul_one]
  simp only [hA, hW]
  linear_combination -(∏ i, chi g L (f i) ξ) * Complex.exp (-(Complex.I * g * (cubic ℓ ξ + smeared ℓ (fun _ => ζ) ξ))) / (Z g ℓ fun _ => ζ) * h9

end Derivative

/-! #### Independence of the coupling -/

section Independence

variable {g g' L : ℝ} {n : ℕ} {f : Fin n → ℝ × ℝ → ℝ}

lemma isBdd_scale (g : ℝ) {h : ℝ × ℝ → ℝ} (hh : IsBdd h) : IsBdd (scale g h) := by
  obtain ⟨B, hB⟩ := hh.bound
  exact ⟨measurable_scale hh.measurable, B, fun x => hB _⟩

/-- **The generating function of the correlation functions of `χ` does not depend on the coupling `g`** through which `χ` is defined. -/
theorem chiMean_exp_units (hg : 0 < g) (hg' : 0 < g') (hL : 0 < L) (hf : ∀ i, IsBdd (f i)) {lam : ℂ} (hl : 0 < lam.im) (ε : Fin n → ℂ) :
    chiMean g L lam (fun ξ => Complex.exp (-(Complex.I * ∑ i, ε i * chi g L (f i) ξ))) = chiMean g' L lam (fun ξ => Complex.exp (-(Complex.I * ∑ i, ε i * chi g' L (f i) ξ))) := by
  have hℓ : 0 < L / Real.sqrt g := div_pos hL (Real.sqrt_pos.2 hg)
  have hℓ' : 0 < L / Real.sqrt g' := div_pos hL (Real.sqrt_pos.2 hg')
  have hZ : Z g (L / Real.sqrt g) (fun _ => lam - lamR (g ^ 2)) ≠ 0 := Z_ne_zero hg hℓ measurable_const (B := ‖lam - lamR (g ^ 2)‖) (fun _ => le_rfl) hl fun _ => by simp
  have hZ' : Z g' (L / Real.sqrt g') (fun _ => lam - lamR (g' ^ 2)) ≠ 0 := Z_ne_zero hg' hℓ' measurable_const (B := ‖lam - lamR (g' ^ 2)‖) (fun _ => le_rfl) hl fun _ => by simp
  rw [chiMean_exp g L hℓ (fun i => isBdd_scale g (hf i)) hg.ne', chiMean_exp g' L hℓ' (fun i => isBdd_scale g' (hf i)) hg'.ne']
  obtain ⟨B, hB⟩ := bounded_lincomb hf ε
  have h1 := Z_units hg hg' hL (F := fun y => ∑ i, ε i * (f i y : ℂ)) (measurable_lincomb hf ε) hB lam
  have hint : ∫ y in box L, ∑ i, ε i * (f i y : ℂ) = ∑ i, ε i * ((∫ y in box L, f i y : ℝ) : ℂ) := by
    rw [integral_finsetSum _ fun i _ => ((hf i).integrableOn L).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∫ y in box L, ((f i y : ℝ) : ℂ) = ((∫ y in box L, f i y : ℝ) : ℂ) := integral_ofReal
    rw [integral_const_mul, h2]
  have hexp : ∀ γ : ℝ, ∑ i, -(((∫ y in box L, f i y : ℝ) : ℂ) / (6 * γ)) * ε i = -((∫ y in box L, ∑ i, ε i * (f i y : ℂ)) / (6 * γ)) := fun γ => by
    rw [hint, Finset.sum_div, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, hexp]
  have e1 : srcFun (fun i => scale g (f i)) (lam - lamR (g ^ 2)) ε = fun x : ℝ × ℝ => lam - lamR (g ^ 2) + ∑ i, ε i * (f i (Real.sqrt g * x.1, Real.sqrt g * x.2) : ℂ) := rfl
  have e2 : srcFun (fun i => scale g' (f i)) (lam - lamR (g' ^ 2)) ε = fun x : ℝ × ℝ => lam - lamR (g' ^ 2) + ∑ i, ε i * (f i (Real.sqrt g' * x.1, Real.sqrt g' * x.2) : ℂ) := rfl
  rw [e1, e2, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hZ hZ']
  linear_combination h1

/-- **The truncated correlation functions of `χ` depend on `λ` only.** -/
theorem truncChi_units (hg : 0 < g) (hg' : 0 < g') (hL : 0 < L) (hf : ∀ i, IsBdd (f i)) {lam : ℂ} (hl : 0 < lam.im) : truncChi g L f lam = truncChi g' L f lam := by
  rw [truncChi, truncChi]; simp_rw [chiMean_exp_units hg hg' hL hf hl]

/-- **The correlation functions of `χ` depend on `λ` only.** -/
theorem corrChi_units (hg : 0 < g) (hg' : 0 < g') (hL : 0 < L) (hf : ∀ i, IsBdd (f i)) {lam : ℂ} (hl : 0 < lam.im) : corrChi g L f lam = corrChi g' L f lam := by
  rw [corrChi_eq_mixed (div_pos hL (Real.sqrt_pos.2 hg)) (fun i => isBdd_scale g (hf i)), corrChi_eq_mixed (div_pos hL (Real.sqrt_pos.2 hg')) fun i => isBdd_scale g' (hf i)]
  simp_rw [chiMean_exp_units hg hg' hL hf hl]

lemma tendstoLocallyUniformlyOn_congr {F G : ℝ → ℂ → ℂ} {T : ℂ → ℂ} {s : Set ℂ} (h : TendstoLocallyUniformlyOn F T atTop s) (he : ∀ᶠ L in atTop, ∀ z ∈ s, F L z = G L z) :
    TendstoLocallyUniformlyOn G T atTop s := fun u hu z hz => by
  obtain ⟨t, ht, h1⟩ := h u hu z hz
  refine ⟨t ∩ s, inter_mem ht self_mem_nhdsWithin, ?_⟩
  filter_upwards [h1, he] with L e1 e2 y hy
  rw [← e2 y hy.2]; exact e1 y hy.1

/-- **THEOREM 3 (d) FOR EVERY NORMALIZATION.** The same as `theorem_three_d`, for the field `χ` that is defined through the theory of `φ` with an **arbitrary** coupling `g > 0`; for `g = 1`: `χ = φ - i/6`,
`λ = ζ + 1/12`, and the units of `φ` and `χ` agree. Proposition 4 is used at the small coupling `g₀`; the correlation functions of `χ` do not depend on this choice (`corrChi_units`, `truncChi_units`). -/
theorem theorem_three_d_units {g₀ : ℝ} (h : WeakCoupling g₀) (h' : WeakSources g₀) (hg : 0 < g) :
    (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ S : ℂ → ℂ, DifferentiableOn ℂ S {lam | 0 < lam.im} ∧ TendstoLocallyUniformlyOn (fun L lam => corrChi g L f lam) S atTop {lam | 0 < lam.im}) ∧
    (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ T : ℂ → ℂ, DifferentiableOn ℂ T {lam | 0 < lam.im} ∧ TendstoLocallyUniformlyOn (fun L lam => truncChi g L f lam) T atTop {lam | 0 < lam.im}) ∧
    ∀ K : Set ℂ, IsCompact K → (∀ lam ∈ K, 0 < lam.im) → ∃ μ : ℝ, 0 < μ ∧ ∀ n : ℕ, 1 ≤ n → ∃ C L₀ : ℝ, ∀ f : Fin n → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → ∀ lam ∈ K,
      (∀ a, Tendsto (fun L => truncChi g L f lam) atTop (𝓝 a) → ‖a‖ ≤ C * Real.exp (-(μ * srcDiam f))) ∧
      ∀ L, L₀ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) → ‖truncChi g L f lam‖ ≤ C * Real.exp (-(μ * srcDiam f)) := by
  obtain ⟨h1, h2, h3⟩ := theorem_three_d h h'
  refine ⟨fun n f hf => ?_, fun n f hf => ?_, fun K hK hKim => ?_⟩
  · obtain ⟨S, hS, hc⟩ := h1 n f hf
    refine ⟨S, hS, tendstoLocallyUniformlyOn_congr hc ?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL lam hl using corrChi_units h.pos hg hL (fun i => (hf i).isBdd) hl
  · obtain ⟨T, hT, hc⟩ := h2 n f hf
    refine ⟨T, hT, tendstoLocallyUniformlyOn_congr hc ?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL lam hl using truncChi_units h.pos hg hL (fun i => (hf i).isBdd) hl
  · obtain ⟨μ, hμ, h4⟩ := h3 K hK hKim
    refine ⟨μ, hμ, fun n hn => ?_⟩
    obtain ⟨C, L₀, h5⟩ := h4 n hn
    refine ⟨C, max L₀ 1, fun f hf lam hl => ⟨fun a ha => ?_, fun L hL hsupp => ?_⟩⟩
    · refine (h5 f hf lam hl).1 a (ha.congr' ?_)
      filter_upwards [eventually_gt_atTop 0] with L hL using truncChi_units hg h.pos hL (fun i => (hf i).isBdd) (hKim lam hl)
    · have hL0 : 0 < L := one_pos.trans_le ((le_max_right _ _).trans hL)
      rw [truncChi_units hg h.pos hL0 (fun i => (hf i).isBdd) (hKim lam hl)]
      exact (h5 f hf lam hl).2 L ((le_max_left _ _).trans hL) hsupp

end Independence

end TorusField
