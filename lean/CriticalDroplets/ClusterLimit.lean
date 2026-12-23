import CriticalDroplets.ClusterLattice
import CriticalDroplets.TorusFieldConstants

/-!
# Cluster expansion, 6: statements (a) and (b) of Proposition 4

`latZ_translate` is the translation (B.1); the limit of the lattice is the theorem `TorusField.tendsto_latZ`. `weak_coupling_a`: no zeros, and `|log |Z_L(ζ)|| ≤ K g L²`, for all complex constants `|ζ| ≤ 2`.
For the infinite volume the torus is divided into blocks: `partition_blocks`, `free_energy_block` (Eq. (B.14)), and `ZT_cauchy`, the comparison of two tori. `weak_coupling_b`: `L⁻² log |Z_L(ζ)|` converges,
uniformly for real `|ζ| ≤ 2`, for every `g ≤ g₀`.
-/

section Part1

/-!
## The link with the field on the torus

The field with levels has the law of the free lattice field of `TorusField` (action `½ a² (φ, (-Δ + 1) φ)`), by uniqueness of Gaussian
laws. A constant complex `ζ` is reduced to real coefficients by the translation `φ → φ + g Im ζ`. In the limit of the lattice this
gives statement (a) of Proposition 4.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace ClusterExpansion

section Link

variable {N : ℕ} [NeZero N]

lemma rk_eq {L : ℝ} (hL : 0 < L) (k : Site N) : (L / N) ^ 2 * rk (L / N) k = TorusField.lapSpec L k := by
  have h1 := TorusField.two_sub_ec k.1
  have h2 := TorusField.two_sub_ec k.2
  have h3 : (L / N) ^ 2 + 4 * (1 - lam k) = TorusField.eig k + (L / N) ^ 2 := by
    rw [TorusField.eig, lam, cosp, cosp]; linarith
  rw [TorusField.lapSpec_eq hL, rk, h3]

/-- The characteristic function of a linear form. -/
lemma integral_cexp_lin {T : Type*} [Fintype T] (l : T → ℝ) :
    ∫ ξ, Complex.exp (Complex.I * ((∑ t, l t * ξ t : ℝ) : ℂ)) ∂gam T = Complex.exp ((-(1 / 2) * ∑ t, l t ^ 2 : ℝ) : ℂ) := by
  have h1 : ∫ ξ, Complex.exp (Complex.I * ((∑ t, l t * ξ t : ℝ) : ℂ)) ∂gam T =
      ∫ y, Complex.exp (Complex.I * (y : ℂ)) ∂((gam T).map fun ξ => ∑ t, l t * ξ t) := by
    have hm : Measurable fun ξ : T → ℝ => ∑ t, l t * ξ t := by fun_prop
    rw [integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have h2 := charFun_gaussianReal (μ := 0) (v := (∑ t, l t ^ 2).toNNReal) 1
  rw [charFun_apply_real] at h2
  rw [h1, map_lin]
  have h3 : ∀ y : ℝ, Complex.exp (Complex.I * (y : ℂ)) = Complex.exp (((1 : ℝ) : ℂ) * y * Complex.I) := fun y => by
    congr 1; push_cast; ring
  simp_rw [h3, h2]
  congr 1
  rw [Real.coe_toNNReal _ (sum_nonneg fun t _ => sq_nonneg _)]
  push_cast; ring

end Link

section Law

variable {M r : ℕ} [NeZero M] [NeZero r] {q s : ℝ}

/-- The law of the full lattice field, built from its levels. -/
noncomputable def fieldLaw (q : ℝ) (r M : ℕ) [NeZero M] [NeZero r] : Measure (Site (M * r) → ℝ) :=
  (gam (Fin M × Site (M * r))).map fun ξ x => fld (amp q r M) levT M x ξ

lemma measurable_full : Measurable fun (ξ : Fin M × Site (M * r) → ℝ) (x : Site (M * r)) => fld (amp q r M) levT M x ξ :=
  measurable_pi_iff.2 fun x => measurable_fld _ _ _ x

lemma cut_full (x : Site (M * r)) (t : Fin M × Site (M * r)) : cut (amp q r M) levT M x t = amp q r M x t := by
  rw [cut, ite_eq_left (show levT t < M from t.1.2)]

/-- The covariance of the full field. -/
lemma sum_amp_mul (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 < s) (hq : (q + q⁻¹) / 2 = 1 + (s / r) ^ 2 / 4) (x y : Site (M * r)) :
    ∑ t, amp q r M x t * amp q r M y t = TorusField.specCov (M * s) (TorusField.lapSpec (M * s)) x y := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hN : (0 : ℝ) < ((M * r : ℕ) : ℝ) := by push_cast; positivity
  have hL : 0 < (M : ℝ) * s := by positivity
  have ha : (M : ℝ) * s / ((M * r : ℕ) : ℝ) = s / r := by push_cast; field_simp
  have e1 : ∀ t : Fin M × Site (M * r), amp q r M x t * amp q r M y t =
      lev q r M t.1 (lam t.2) * (lm t.2 x * lm t.2 y / ((M * r : ℕ) : ℝ) ^ 2) := fun t => by
    have h1 := Real.mul_self_sqrt (lev_nonneg hq0 hq1 (abs_lam_le t.2) r M t.1)
    unfold amp
    calc _ = Real.sqrt (lev q r M t.1 (lam t.2)) * Real.sqrt (lev q r M t.1 (lam t.2)) *
          (lm t.2 x * lm t.2 y / ((M * r : ℕ) : ℝ) ^ 2) := by ring
      _ = _ := by rw [h1]
  simp_rw [e1]
  rw [sum_all hq0 hq1 hq (Nat.one_le_iff_ne_zero.2 (NeZero.ne M)) fun k => lm k x * lm k y / ((M * r : ℕ) : ℝ) ^ 2]
  have e2 : TorusField.specCov (M * s) (TorusField.lapSpec (M * s)) x y =
      (∑ k, TorusField.lapSpec (M * s) k * (lm k x * lm k y)) / (M * s) ^ 2 := by
    have h1 := TorusField.sum_lm_mul (s := TorusField.lapSpec (M * s)) (fun k => TorusField.lapSpec_neg _ k) x y
    have h2 : ∑ k, TorusField.lapSpec (M * s) k * (lm k x * lm k y) =
        ∑ k, TorusField.lapSpec (M * s) k * (TorusField.lm k x * TorusField.lm k y) := rfl
    rw [h2, h1, TorusField.specCov]
    simp_rw [TorusField.ec_re]
  rw [e2, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [← rk_eq hL k, ha]
  have h3 : ((M * r : ℕ) : ℝ) = M * r := by push_cast; ring
  rw [h3]; field_simp

theorem isGaussianCov_fieldLaw (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 < s) (hq : (q + q⁻¹) / 2 = 1 + (s / r) ^ 2 / 4) :
    TorusField.IsGaussianCov (fieldLaw q r M) (TorusField.specCov (M * s) (TorusField.lapSpec (M * s))) where
  isProbabilityMeasure := (Measure.isProbabilityMeasure_map_iff measurable_full.aemeasurable).2 inferInstance
  charFun_eq τ := by
    rw [fieldLaw, integral_map measurable_full.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have e1 : ∀ ξ : Fin M × Site (M * r) → ℝ, ∑ x, τ x * fld (amp q r M) levT M x ξ = ∑ t, (∑ x, τ x * amp q r M x t) * ξ t := fun ξ => by
      unfold fld
      simp_rw [cut_full, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun x _ => by ring
    simp_rw [e1]
    rw [integral_cexp_lin]
    congr 3
    have e2 : ∀ t : Fin M × Site (M * r), (∑ x, τ x * amp q r M x t) ^ 2 =
        ∑ x, ∑ y, τ x * τ y * (amp q r M x t * amp q r M y t) := fun t => by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    simp_rw [e2]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum, sum_amp_mul hq0 hq1 hs hq]; ring

/-- The two constructions of the free lattice field agree. -/
theorem fieldLaw_eq (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 < s) (hq : (q + q⁻¹) / 2 = 1 + (s / r) ^ 2 / 4) :
    fieldLaw q r M = TorusField.lapLaw (M * r) (M * s) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  exact (isGaussianCov_fieldLaw hq0 hq1 hs hq).unique (TorusField.isGaussianCov_lapLaw (by positivity))

/-- The variance of the full field. -/
lemma vr_full (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 < s) (hq : (q + q⁻¹) / 2 = 1 + (s / r) ^ 2 / 4) (x : Site (M * r)) :
    vr (amp q r M) levT M x = (∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2 := by
  unfold vr
  simp_rw [cut_full, sq (amp q r M x _)]
  rw [sum_amp_mul hq0 hq1 hs hq, TorusField.specCov]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp

end Law

/-! ### The action with a quadratic term -/

/-- The expectation of `exp (-i g a² ∑ x, [φ³ - 3 v φ + β (φ² - v) + ζ φ])` with real functions `β`, `ζ`. -/
noncomputable def LP {N : ℕ} [NeZero N] (g a : ℝ) (μ : Measure (Site N → ℝ)) (v : ℝ) (β ζ : Site N → ℝ) : ℂ :=
  ∫ φ, Complex.exp (Complex.I * ((-(g * (a ^ 2 * ∑ x, (φ x ^ 3 - 3 * v * φ x + β x * (φ x ^ 2 - v) + ζ x * φ x))) : ℝ) : ℂ)) ∂μ

section Product

variable {T X J : Type*} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

/-- The product of the factors is the exponential of the whole action. -/
lemma prod_Fc (b : X → T → ℝ) (lev : T → ℕ) (sq : X → J) (f3 f2 f1 : X → ℝ) (g : ℝ) (i : ℕ) (ξ : T → ℝ) :
    ∏ k, Fc b lev sq f3 f2 f1 g k i ξ = Complex.exp (Complex.I * ((-(g * ∑ x, (f3 x * (fld b lev i x ξ ^ 3 - 3 * vr b lev i x * fld b lev i x ξ) +
      f2 x * (fld b lev i x ξ ^ 2 - vr b lev i x) + f1 x * fld b lev i x ξ)) : ℝ) : ℂ)) := by
  unfold Fc act actv
  rw [← Complex.exp_sum, ← mul_sum, ← Complex.ofReal_sum, sum_neg_distrib, ← mul_sum]
  congr 4
  exact congrArg _ (sum_fiberwise univ sq _)

end Product

/-- **The bounds for real coefficients**, for the free lattice field of `TorusField`. -/
theorem LP_bounds (B : ℝ) : ∃ g₀ K : ℝ, 0 < g₀ ∧ 0 ≤ K ∧ ∀ (M r : ℕ) [NeZero M] [NeZero r] (s : ℝ), 1 ≤ s → s ≤ 2 →
    ∀ β ζ : Site (M * r) → ℝ, (∀ x, |β x| ≤ B) → (∀ x, |ζ x| ≤ B) → ∀ g : ℝ, 0 ≤ g → g ≤ g₀ →
    Real.exp (-(K * g * M ^ 2)) ≤ ‖LP g (s / r) (TorusField.lapLaw (M * r) (M * s))
      ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2) β ζ‖ ∧
    ‖LP g (s / r) (TorusField.lapLaw (M * r) (M * s))
      ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2) β ζ‖ ≤ Real.exp (K * g * M ^ 2) := by
  obtain ⟨g₀, K, hg₀, hK, H⟩ := lattice_partition_bounds B
  refine ⟨g₀, K, hg₀, hK, fun M r _ _ s hs1 hs2 β ζ hβ hζ g hg hg' => ?_⟩
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne r)
  have hs0 : 0 < s := by linarith
  have ha : 0 < s / r := by positivity
  have ha2 : s / r ≤ 2 := (div_le_self hs0.le hr).trans hs2
  obtain ⟨q, hq4, hq1, hq, hqa⟩ := exists_q ha ha2
  have hq0 : 0 < q := by linarith
  have h := H M r s q hs1 hs2 hq4 hq1 hq hqa β ζ hβ hζ g hg hg' fun _ => M
  have e : ∫ ξ, ∏ k, Fc (amp q r M) levT sqr (fun _ => (s / r) ^ 2) (fun x => (s / r) ^ 2 * β x)
      (fun x => (s / r) ^ 2 * ζ x) g k M ξ ∂gam (Fin M × Site (M * r)) =
      LP g (s / r) (TorusField.lapLaw (M * r) (M * s)) ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2) β ζ := by
    rw [← fieldLaw_eq hq0 hq1 hs0 hq, LP, fieldLaw, integral_map measurable_full.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [prod_Fc]
    simp_rw [vr_full hq0 hq1 hs0 hq]
    refine congrArg (fun t : ℝ => Complex.exp (Complex.I * ((-(g * t) : ℝ) : ℂ))) ?_
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [e] at h
  exact h

end ClusterExpansion

end Part1

section Part2

/-!
## Complex constants and the limit of the lattice

For a constant `ζ` the translation `φ → φ + h`, `h = g Im ζ`, of the lattice field gives
`Z(ζ) = exp (½ h² L²) · (phase) · E exp (-i g a² ∑ [:φ³: + 3 h :φ²: + (Re ζ + 3 h²) φ])`,
so that the bounds for real coefficients apply. They are uniform in the lattice and pass to the limit.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace ClusterExpansion

section Translation

variable {N : ℕ} [NeZero N]

lemma card_site : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by rw [Fintype.card_prod, ZMod.card]; push_cast; ring

lemma lapQ_add (μ h : ℝ) (χ : Site N → ℝ) : TorusField.lapQ μ (fun x => χ x + h) =
    TorusField.lapQ μ χ + μ * h * ∑ x, χ x + μ * h ^ 2 * N ^ 2 / 2 := by
  have h1 : ∑ x, ((χ (x + (1, 0)) + h - (χ x + h)) ^ 2 + (χ (x + (0, 1)) + h - (χ x + h)) ^ 2 + μ * (χ x + h) ^ 2) =
      ∑ x, ((χ (x + (1, 0)) - χ x) ^ 2 + (χ (x + (0, 1)) - χ x) ^ 2 + μ * χ x ^ 2) + 2 * μ * h * ∑ x, χ x + N ^ 2 * (μ * h ^ 2) := by
    have h2 : ∀ x, ((χ (x + (1, 0)) + h - (χ x + h)) ^ 2 + (χ (x + (0, 1)) + h - (χ x + h)) ^ 2 + μ * (χ x + h) ^ 2) =
        ((χ (x + (1, 0)) - χ x) ^ 2 + (χ (x + (0, 1)) - χ x) ^ 2 + μ * χ x ^ 2) + 2 * μ * h * χ x + μ * h ^ 2 := fun x => by ring
    rw [sum_congr rfl fun x _ => h2 x, sum_add_distrib, sum_add_distrib (f := fun x => (χ (x + (1, 0)) - χ x) ^ 2 +
      (χ (x + (0, 1)) - χ x) ^ 2 + μ * χ x ^ 2), ← mul_sum, sum_const, card_univ, nsmul_eq_mul, card_site]
  unfold TorusField.lapQ
  beta_reduce
  rw [h1]; ring

/-- The weight of the action with constant coefficients `β`, `ζ` of the quadratic and the linear term. -/
noncomputable def wA (g a v β ζ : ℝ) (φ : Site N → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((-(g * (a ^ 2 * ∑ x, (φ x ^ 3 - 3 * v * φ x + β * (φ x ^ 2 - v) + ζ * φ x))) : ℝ) : ℂ))

/-- The constant factor of the translation. -/
noncomputable def tcst (N : ℕ) (g L : ℝ) (ζ : ℂ) : ℂ :=
  ((Real.exp ((g * ζ.im) ^ 2 * L ^ 2 / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((-(g * ((L / N) ^ 2 * (N ^ 2 * ((g * ζ.im) ^ 3 + ζ.re * (g * ζ.im))))) : ℝ) : ℂ))

lemma norm_tcst (N : ℕ) (g L : ℝ) (ζ : ℂ) : ‖tcst N g L ζ‖ = Real.exp ((g * ζ.im) ^ 2 * L ^ 2 / 2) := by
  rw [tcst, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **The translation of the field by the constant `g Im ζ`**, for one configuration: it makes the coefficients of the action real. -/
lemma translate_key {L : ℝ} (hL : 0 < L) (g v : ℝ) (ζ : ℂ) (χ : Site N → ℝ) :
    ((Real.exp (-TorusField.lapQ ((L / N) ^ 2) (fun x => χ x + g * ζ.im)) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * g * (((L / N : ℝ) : ℂ) ^ 2 * ∑ x, (((χ x + g * ζ.im : ℝ) : ℂ) ^ 3 - 3 * v * ((χ x + g * ζ.im : ℝ) : ℂ) +
        ζ * ((χ x + g * ζ.im : ℝ) : ℂ))))) =
    tcst N g L ζ * (((Real.exp (-TorusField.lapQ ((L / N) ^ 2) χ) : ℝ) : ℂ) * wA g (L / N) v (3 * (g * ζ.im)) (ζ.re + 3 * (g * ζ.im) ^ 2) χ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold tcst wA
  set h : ℝ := g * ζ.im with hh
  set a : ℝ := L / N with ha
  have haN : a ^ 2 * (N : ℝ) ^ 2 = L ^ 2 := by rw [ha]; field_simp
  set θ : ℝ := -(g * (a ^ 2 * (N ^ 2 * (h ^ 3 + ζ.re * h)))) with hθ
  rw [lapQ_add]
  simp only [Complex.ofReal_exp]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hζ : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
  have e1 : ∑ x, (((χ x + h : ℝ) : ℂ) ^ 3 - 3 * v * ((χ x + h : ℝ) : ℂ) + ζ * ((χ x + h : ℝ) : ℂ)) =
      ((∑ x, (χ x ^ 3 - 3 * v * χ x + 3 * h * (χ x ^ 2 - v) + (ζ.re + 3 * h ^ 2) * χ x) + N ^ 2 * (h ^ 3 + ζ.re * h) : ℝ) : ℂ) +
        Complex.I * ((ζ.im * (∑ x, χ x + N ^ 2 * h) : ℝ) : ℂ) := by
    have e2 : ∀ x, (((χ x + h : ℝ) : ℂ) ^ 3 - 3 * v * ((χ x + h : ℝ) : ℂ) + ζ * ((χ x + h : ℝ) : ℂ)) =
        (((χ x ^ 3 - 3 * v * χ x + 3 * h * (χ x ^ 2 - v) + (ζ.re + 3 * h ^ 2) * χ x) : ℝ) : ℂ) + ((h ^ 3 + ζ.re * h : ℝ) : ℂ) +
          Complex.I * ((ζ.im * χ x : ℝ) : ℂ) + Complex.I * ((ζ.im * h : ℝ) : ℂ) := fun x => by
      conv_lhs => rw [hζ]
      push_cast; ring
    have hc : (Fintype.card (Site N) : ℂ) = (N : ℂ) ^ 2 := by exact_mod_cast card_site (N := N)
    have s1 : ∑ x, (((χ x ^ 3 - 3 * v * χ x + 3 * h * (χ x ^ 2 - v) + (ζ.re + 3 * h ^ 2) * χ x) : ℝ) : ℂ) =
        ((∑ x, (χ x ^ 3 - 3 * v * χ x + 3 * h * (χ x ^ 2 - v) + (ζ.re + 3 * h ^ 2) * χ x) : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
    have s3 : ∑ x, Complex.I * ((ζ.im * χ x : ℝ) : ℂ) = Complex.I * ((ζ.im * ∑ x, χ x : ℝ) : ℂ) := by
      rw [← mul_sum, ← Complex.ofReal_sum, ← mul_sum]
    rw [sum_congr rfl fun x _ => e2 x, sum_add_distrib, sum_add_distrib, sum_add_distrib, s1, s3, sum_const, sum_const,
      card_univ, nsmul_eq_mul, nsmul_eq_mul, hc]
    generalize ∑ x, (χ x ^ 3 - 3 * v * χ x + 3 * h * (χ x ^ 2 - v) + (ζ.re + 3 * h ^ 2) * χ x) = S
    generalize ∑ x, χ x = S'
    push_cast; ring
  rw [e1, hθ, ← haN, hh, ha]
  push_cast
  linear_combination -(g * ((L : ℂ) / N) ^ 2 * ζ.im * (∑ x, (χ x : ℂ) + N ^ 2 * (g * ζ.im))) * Complex.I_sq

/-- **Translation of the field by a constant.** -/
theorem latZ_translate {L : ℝ} (hL : 0 < L) (g v : ℝ) (ζ : ℂ) :
    ‖TorusField.latZ g L (TorusField.lapLaw N L) v (fun _ => ζ)‖ = Real.exp ((g * ζ.im) ^ 2 * L ^ 2 / 2) *
      ‖LP g (L / N) (TorusField.lapLaw N L) v (fun _ => 3 * (g * ζ.im)) (fun _ => ζ.re + 3 * (g * ζ.im) ^ 2)‖ := by
  set F : (Site N → ℝ) → ℂ := fun φ => Complex.exp (-(Complex.I * g * (((L / N : ℝ) : ℂ) ^ 2 * ∑ x, ((φ x : ℂ) ^ 3 - 3 * v * φ x + ζ * φ x)))) with hF
  have hint : ∫ χ : Site N → ℝ, ((Real.exp (-TorusField.lapQ ((L / N) ^ 2) χ) : ℝ) : ℂ) * F χ = tcst N g L ζ *
      ∫ χ : Site N → ℝ, ((Real.exp (-TorusField.lapQ ((L / N) ^ 2) χ) : ℝ) : ℂ) * wA g (L / N) v (3 * (g * ζ.im)) (ζ.re + 3 * (g * ζ.im) ^ 2) χ := by
    rw [← integral_const_mul, ← integral_add_right_eq_self (μ := (volume : Measure (Site N → ℝ))) _ (fun _ => g * ζ.im)]
    exact integral_congr_ae (Eventually.of_forall fun χ => translate_key hL g v ζ χ)
  have e3 : TorusField.latZ g L (TorusField.lapLaw N L) v (fun _ => ζ) = ∫ φ, F φ ∂TorusField.lapLaw N L := by
    rw [TorusField.latZ, hF]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    beta_reduce; push_cast; rfl
  have e4 : LP g (L / N) (TorusField.lapLaw N L) v (fun _ => 3 * (g * ζ.im)) (fun _ => ζ.re + 3 * (g * ζ.im) ^ 2) =
      ∫ φ, wA g (L / N) v (3 * (g * ζ.im)) (ζ.re + 3 * (g * ζ.im) ^ 2) φ ∂TorusField.lapLaw N L := rfl
  rw [e3, e4, TorusField.integral_lapLaw hL, TorusField.integral_lapLaw hL, hint, mul_div_assoc, norm_mul, norm_tcst]

end Translation

lemma comb_bounds {Q e c d : ℝ} (h1 : Real.exp (-c) ≤ Q) (h2 : Q ≤ Real.exp c) (he0 : 0 ≤ e) (he : e ≤ d) :
    Real.exp (-(c + d)) ≤ Real.exp e * Q ∧ Real.exp e * Q ≤ Real.exp (c + d) := by
  have hQ : 0 ≤ Q := (Real.exp_pos _).le.trans h1
  constructor
  · calc Real.exp (-(c + d)) ≤ Real.exp (-c) := Real.exp_le_exp.2 (by linarith)
      _ ≤ Q := h1
      _ ≤ Real.exp e * Q := le_mul_of_one_le_left hQ (Real.one_le_exp he0)
  · calc Real.exp e * Q ≤ Real.exp d * Real.exp c := mul_le_mul (Real.exp_le_exp.2 he) h2 hQ (Real.exp_pos _).le
      _ = Real.exp (c + d) := by rw [← Real.exp_add]; congr 1; ring

/-- The factor from the translation costs at most `2 B² g M²`. -/
lemma shift_cost {g y B M s : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) (hy : |y| ≤ B) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    0 ≤ (g * y) ^ 2 * (M * s) ^ 2 / 2 ∧ (g * y) ^ 2 * (M * s) ^ 2 / 2 ≤ 2 * B ^ 2 * g * M ^ 2 := by
  refine ⟨by positivity, ?_⟩
  have h6 : y ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [abs_le.1 hy]) (abs_le.1 hy).2
  have h5 : (g * y) ^ 2 ≤ g * B ^ 2 := by
    calc (g * y) ^ 2 = g * (g * y ^ 2) := by ring
      _ ≤ g * (1 * B ^ 2) := by gcongr
      _ = g * B ^ 2 := by ring
  have h7 : s ^ 2 ≤ 4 := by nlinarith
  calc (g * y) ^ 2 * (M * s) ^ 2 / 2 = (g * y) ^ 2 * (M ^ 2 * s ^ 2) / 2 := by ring
    _ ≤ g * B ^ 2 * (M ^ 2 * 4) / 2 := by gcongr
    _ = 2 * B ^ 2 * g * M ^ 2 := by ring

/-- **The bounds on the lattice for complex constants** `|ζ| ≤ B`, uniformly in the lattice. -/
theorem latZ_bounds {B : ℝ} (hB : 0 ≤ B) : ∃ g₀ K : ℝ, 0 < g₀ ∧ 0 ≤ K ∧ ∀ (M r : ℕ) [NeZero M] [NeZero r] (s : ℝ), 1 ≤ s → s ≤ 2 →
    ∀ ζ : ℂ, ‖ζ‖ ≤ B → ∀ g : ℝ, 0 ≤ g → g ≤ g₀ →
    Real.exp (-(K * g * M ^ 2)) ≤ ‖TorusField.latZ g (M * s) (TorusField.lapLaw (M * r) (M * s))
      ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2) (fun _ => ζ)‖ ∧
    ‖TorusField.latZ g (M * s) (TorusField.lapLaw (M * r) (M * s))
      ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2) (fun _ => ζ)‖ ≤ Real.exp (K * g * M ^ 2) := by
  obtain ⟨g₀, K, hg₀, hK, H⟩ := LP_bounds (3 * B + 3 * B ^ 2)
  refine ⟨min g₀ 1, K + 2 * B ^ 2, lt_min hg₀ one_pos, by positivity, fun M r _ _ s hs1 hs2 ζ hζ g hg hg' => ?_⟩
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hs0 : 0 < s := by linarith
  have hg1 : g ≤ 1 := hg'.trans (min_le_right _ _)
  have hre : |ζ.re| ≤ B := (Complex.abs_re_le_norm ζ).trans hζ
  have him : |ζ.im| ≤ B := (Complex.abs_im_le_norm ζ).trans hζ
  have hh : |g * ζ.im| ≤ B := by
    rw [abs_mul, abs_of_nonneg hg]
    calc g * |ζ.im| ≤ 1 * B := mul_le_mul hg1 him (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  have hh2 : (g * ζ.im) ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [abs_le.1 hh]) (abs_le.1 hh).2
  obtain ⟨β, hβ⟩ : ∃ β, β = 3 * (g * ζ.im) := ⟨_, rfl⟩
  obtain ⟨ζ', hζ'⟩ : ∃ ζ', ζ' = ζ.re + 3 * (g * ζ.im) ^ 2 := ⟨_, rfl⟩
  have b1 : |β| ≤ 3 * B + 3 * B ^ 2 := by
    rw [hβ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; nlinarith [sq_nonneg B]
  have b2 : |ζ'| ≤ 3 * B + 3 * B ^ 2 := by
    rw [hζ']
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * (g * ζ.im) ^ 2)]; linarith
  have h1 := H M r s hs1 hs2 (fun _ => β) (fun _ => ζ') (fun _ => b1) (fun _ => b2) g hg (hg'.trans (min_le_left _ _))
  have ha : (M : ℝ) * s / ((M * r : ℕ) : ℝ) = s / r := by push_cast; field_simp
  have h2 := latZ_translate (N := M * r) (L := M * s) (by positivity) g
    ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2) ζ
  rw [ha, ← hβ, ← hζ'] at h2
  rw [h2]
  have h34 := shift_cost (M := (M : ℝ)) hg hg1 him (by linarith) hs2
  have h3 := h34.1
  have h4 := h34.2
  have h8 := comb_bounds h1.1 h1.2 h3 h4
  have h9 : K * g * (M : ℝ) ^ 2 + 2 * B ^ 2 * g * M ^ 2 = (K + 2 * B ^ 2) * g * M ^ 2 := by ring
  rw [h9] at h8
  exact h8

/-- The lattices with the sides `M (i + 1)` approximate the torus. -/
theorem tendsto_latZ_const {L : ℝ} (hL : 0 < L) (M : ℕ) [NeZero M] (g : ℝ) (ζ : ℂ) :
    Tendsto (fun i : ℕ => TorusField.latZ g L (TorusField.lapLaw (M * (i + 1)) L)
      ((∑ k : Site (M * (i + 1)), TorusField.lapSpec L k) / L ^ 2) (fun _ => ζ)) atTop (𝓝 (TorusField.ZT g L fun _ => ζ)) := by
  have hN : Tendsto (fun i : ℕ => M * (i + 1)) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne M)))) tendsto_id
  have h1 := TorusField.tendsto_latZ (α := ℕ) (l := atTop) hL (Li := fun _ => L) tendsto_const_nhds (N := fun i => M * (i + 1)) hN
    (s := fun _ => TorusField.lapSpec L) (fun i k => TorusField.lapSpec_nonneg L k) (fun i k => TorusField.lapSpec_neg L k) (K := Real.pi ^ 2)
    (Eventually.of_forall fun i k => TorusField.lapSpec_le hL hL (by linarith) k) (TorusField.tendsto_lapSpec hL tendsto_const_nhds hN)
    (μ := fun i => TorusField.lapLaw (M * (i + 1)) L) (fun i => TorusField.isGaussianCov_lapLaw hL)
    (v := fun i => (∑ k : Site (M * (i + 1)), TorusField.lapSpec L k) / L ^ 2) (d := 0) (by simp only [sub_self]; exact tendsto_const_nhds)
    (ζ := fun _ => ζ) (integrableOn_const (TorusField.volume_box_lt_top L).ne) (ζi := fun _ _ => ζ) (B := ‖ζ‖)
    (Eventually.of_forall fun _ _ => le_rfl) (TorusField.tendsto_coef_const hL tendsto_const_nhds hN ζ) g
  simpa only [Complex.ofReal_zero, mul_zero, sub_zero] using h1

/-- **Statement (a) of Proposition 4, with the normal ordering of the torus.** For every `B` there are `g₀ > 0` and
`K` such that for `0 ≤ g ≤ g₀`, all sides `L ≥ 1` and all complex constants `|ζ| ≤ B`:
`exp (-K g L²) ≤ |ZT g L ζ| ≤ exp (K g L²)`; in particular there are no zeros. -/
theorem ZT_bounds {B : ℝ} (hB : 0 ≤ B) : ∃ g₀ K : ℝ, 0 < g₀ ∧ 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∀ ζ : ℂ, ‖ζ‖ ≤ B → ∀ g : ℝ, 0 ≤ g → g ≤ g₀ →
    Real.exp (-(K * g * L ^ 2)) ≤ ‖TorusField.ZT g L fun _ => ζ‖ ∧ ‖TorusField.ZT g L fun _ => ζ‖ ≤ Real.exp (K * g * L ^ 2) := by
  obtain ⟨g₀, K, hg₀, hK, H⟩ := latZ_bounds hB
  refine ⟨g₀, K, hg₀, hK, fun L hL ζ hζ g hg hg' => ?_⟩
  have hL0 : 0 < L := by linarith
  set M : ℕ := ⌊L⌋₊ with hM
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hL)
  have : NeZero M := ⟨by omega⟩
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hML : (M : ℝ) ≤ L := Nat.floor_le hL0.le
  have hLM : L < M + 1 := Nat.lt_floor_add_one L
  have hs1 : 1 ≤ L / M := by rw [le_div_iff₀ (by linarith)]; linarith
  have hs2 : L / M ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hMs : (M : ℝ) * (L / M) = L := by field_simp
  have hlim := (tendsto_latZ_const hL0 M g ζ).norm
  have h1 : ∀ i : ℕ, Real.exp (-(K * g * M ^ 2)) ≤ ‖TorusField.latZ g L (TorusField.lapLaw (M * (i + 1)) L)
      ((∑ k : Site (M * (i + 1)), TorusField.lapSpec L k) / L ^ 2) (fun _ => ζ)‖ ∧
      ‖TorusField.latZ g L (TorusField.lapLaw (M * (i + 1)) L)
      ((∑ k : Site (M * (i + 1)), TorusField.lapSpec L k) / L ^ 2) (fun _ => ζ)‖ ≤ Real.exp (K * g * M ^ 2) := fun i => by
    have h2 := H M (i + 1) (L / M) hs1 hs2 ζ hζ g hg hg'
    rwa [hMs] at h2
  have h3 : K * g * M ^ 2 ≤ K * g * L ^ 2 := by gcongr
  constructor
  · exact (Real.exp_le_exp.2 (by linarith)).trans (ge_of_tendsto' hlim fun i => (h1 i).1)
  · exact (le_of_tendsto' hlim fun i => (h1 i).2).trans (Real.exp_le_exp.2 h3)

end ClusterExpansion

end Part2

section Part3

/-!
## Statement (a) of Proposition 4

`Z g L ζ` is the partition function of the paper, with the variance of the plane in the normal ordering. It is `ZT g L (ζ + 3 shift L)`,
and `shift L → 0` for `L → ∞` (`TorusField`).
-/

open Filter Topology

namespace ClusterExpansion

lemma Z_const {L : ℝ} (hL : 0 < L) (g : ℝ) (ζ : ℂ) :
    TorusField.Z g L (fun _ => ζ) = TorusField.ZT g L fun _ => ζ + ((3 * TorusField.shift L : ℝ) : ℂ) :=
  TorusField.Z_eq_ZT g hL (ζ := fun _ => ζ) (B := ‖ζ‖) measurable_const fun _ => le_rfl

/-- **Statement (a).** There are `g₀ > 0` and `K` such that for all sufficiently large `L`, all complex constants `|ζ| ≤ 2` and all
`0 < g ≤ g₀`: `Z g L ζ ≠ 0` and `|log |Z g L ζ|| ≤ K g L²`. -/
theorem weak_coupling_a : ∃ g₀ K : ℝ, 0 < g₀ ∧ 0 ≤ K ∧ ∀ᶠ L : ℝ in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ 2 → ∀ g : ℝ, 0 < g → g ≤ g₀ →
    TorusField.Z g L (fun _ => ζ) ≠ 0 ∧ |Real.log ‖TorusField.Z g L fun _ => ζ‖| ≤ K * g * L ^ 2 := by
  obtain ⟨g₀, K, hg₀, hK, H⟩ := ZT_bounds (B := 3) (by norm_num)
  refine ⟨g₀, K, hg₀, hK, ?_⟩
  have h1 : ∀ᶠ L : ℝ in atTop, |TorusField.shift L| < 1 / 3 := by
    have h2 := TorusField.tendsto_shift.abs
    rw [abs_zero] at h2
    exact h2.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h1, eventually_ge_atTop 1] with L hL1 hL2 ζ hζ g hg hg'
  have hL0 : 0 < L := by linarith
  have h3 : ‖ζ + ((3 * TorusField.shift L : ℝ) : ℂ)‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  obtain ⟨h4, h5⟩ := H L hL2 _ h3 g hg.le hg'
  rw [← Z_const hL0] at h4 h5
  have h6 : 0 < ‖TorusField.Z g L fun _ => ζ‖ := (Real.exp_pos _).trans_le h4
  refine ⟨norm_pos_iff.1 h6, abs_le.2 ⟨?_, ?_⟩⟩
  · rw [Real.le_log_iff_exp_le h6]; exact h4
  · rw [Real.log_le_iff_le_exp h6]; exact h5

end ClusterExpansion

end Part3

section Part4

/-!
## The covariance inside a block does not depend on the size of the torus

`uk m` is the kernel of `Psi_m(P)` on the infinite lattice `ℤ²`. On a torus with `N²` points the kernel agrees with it as long as no
path of `m` steps winds around the torus. Hence the covariances of the levels `j < l` between the points of a block of `l × l` squares
are the same on all tori with at least `2 l` squares per side.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset

namespace ClusterExpansion

/-- The kernel of `Psi_m(P)` on `ℤ²`, `P` the mean over the four neighbors. -/
noncomputable def uk : ℕ → ℤ × ℤ → ℝ
  | 0 => fun _ => 0
  | 1 => fun z => if z = 0 then 1 else 0
  | (m + 2) => fun z => (uk (m + 1) (z + (1, 0)) + uk (m + 1) (z - (1, 0)) + (uk (m + 1) (z + (0, 1)) + uk (m + 1) (z - (0, 1)))) / 2 -
      uk m z + 2 * (if z = 0 then 1 else 0)

section Torus

variable {N : ℕ} [NeZero N]

/-- The recursion of the kernels on the torus. -/
lemma Ker_Psi_rec (m : ℕ) (x y : Site N) : Ker (fun k => Psi (lam k) (m + 2)) x y =
    (Ker (fun k => Psi (lam k) (m + 1)) (x + (1, 0)) y + Ker (fun k => Psi (lam k) (m + 1)) (x - (1, 0)) y +
      (Ker (fun k => Psi (lam k) (m + 1)) (x + (0, 1)) y + Ker (fun k => Psi (lam k) (m + 1)) (x - (0, 1)) y)) / 2 -
      Ker (fun k => Psi (lam k) m) x y + 2 * (if x = y then (N : ℝ) ^ 2 else 0) := by
  have h1 : Ker (fun k => Psi (lam k) (m + 2)) x y = 2 * Ker (fun k => lam k * Psi (lam k) (m + 1)) x y -
      Ker (fun k => Psi (lam k) m) x y + 2 * ∑ k, lm k x * lm k y := by
    unfold Ker
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by simp only [Psi_add_two]; ring
  have h2 := four_Ker (fun k => Psi (lam k) (m + 1)) x y
  rw [h1, sum_lm_mul]
  linarith

lemma eq_zero_of_cast {z : ℤ} (h : (z : ZMod N) = 0) (hz : z.natAbs + 1 ≤ N) : z = 0 := by
  have h1 : (N : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
  have h2 : N ∣ z.natAbs := Int.natCast_dvd.1 h1
  have h3 : z.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
  exact Int.natAbs_eq_zero.1 h3

/-- **No winding:** if `z` represents `x - y` and `|z| + m ≤ N`, then the kernel on the torus is the one on `ℤ²`. -/
theorem Ker_eq_uk (m : ℕ) : ∀ (x y : Site N) (z : ℤ × ℤ), (z.1 : ZMod N) = x.1 - y.1 → (z.2 : ZMod N) = x.2 - y.2 →
    z.1.natAbs + m ≤ N → z.2.natAbs + m ≤ N → Ker (fun k => Psi (lam k) m) x y = (N : ℝ) ^ 2 * uk m z := by
  have hdelta : ∀ (x y : Site N) (z : ℤ × ℤ), (z.1 : ZMod N) = x.1 - y.1 → (z.2 : ZMod N) = x.2 - y.2 →
      z.1.natAbs + 1 ≤ N → z.2.natAbs + 1 ≤ N → (if x = y then (N : ℝ) ^ 2 else 0) = (N : ℝ) ^ 2 * (if z = 0 then 1 else 0) := by
    intro x y z h1 h2 h3 h4
    have h5 : x = y ↔ z = 0 := by
      constructor
      · rintro rfl
        rw [sub_self] at h1 h2
        exact Prod.ext (eq_zero_of_cast h1 h3) (eq_zero_of_cast h2 h4)
      · rintro rfl
        simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero] at h1 h2
        exact Prod.ext (sub_eq_zero.1 h1.symm) (sub_eq_zero.1 h2.symm)
    by_cases h6 : z = 0
    · simp [h5.2 h6, h6]
    · simp [mt h5.1 h6, h6]
  induction m using Nat.twoStepInduction with
  | zero => intro x y z _ _ _ _; simp [Ker, uk]
  | one =>
    intro x y z h1 h2 h3 h4
    simp only [Ker, Psi_one, one_mul]
    rw [sum_lm_mul, hdelta x y z h1 h2 h3 h4]
    rfl
  | more m ih1 ih2 =>
    intro x y z h1 h2 h3 h4
    have c1 : ((z.1 + 1 : ℤ) : ZMod N) = x.1 + 1 - y.1 := by push_cast; rw [h1]; ring
    have c2 : ((z.1 - 1 : ℤ) : ZMod N) = x.1 - 1 - y.1 := by push_cast; rw [h1]; ring
    have c3 : ((z.2 + 1 : ℤ) : ZMod N) = x.2 + 1 - y.2 := by push_cast; rw [h2]; ring
    have c4 : ((z.2 - 1 : ℤ) : ZMod N) = x.2 - 1 - y.2 := by push_cast; rw [h2]; ring
    have e1 := ih2 (x + (1, 0)) y (z + (1, 0)) (by simpa using c1) (by simpa using h2) (by simp only [Prod.fst_add]; omega)
      (by simp only [Prod.snd_add]; omega)
    have e2 := ih2 (x - (1, 0)) y (z - (1, 0)) (by simpa using c2) (by simpa using h2) (by simp only [Prod.fst_sub]; omega)
      (by simp only [Prod.snd_sub]; omega)
    have e3 := ih2 (x + (0, 1)) y (z + (0, 1)) (by simpa using h1) (by simpa using c3) (by simp only [Prod.fst_add]; omega)
      (by simp only [Prod.snd_add]; omega)
    have e4 := ih2 (x - (0, 1)) y (z - (0, 1)) (by simpa using h1) (by simpa using c4) (by simp only [Prod.fst_sub]; omega)
      (by simp only [Prod.snd_sub]; omega)
    rw [Ker_Psi_rec, e1, e2, e3, e4, ih1 x y z h1 h2 (by omega) (by omega), hdelta x y z h1 h2 (by omega) (by omega)]
    simp only [uk]
    ring

end Torus

section Levels

variable {M r : ℕ} [NeZero M] [NeZero r]

/-- The covariance of the level `j` as a function of the difference of the points. -/
noncomputable def lc (q : ℝ) (r j : ℕ) (z : ℤ × ℤ) : ℝ :=
  (1 - q) / (2 * (1 + q)) * ∑ i ∈ range r, q ^ (i + (j * r + 1)) * uk (i + (j * r + 1)) z

/-- The covariance of one level on the torus. -/
theorem level_cov {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x x' : Site (M * r)} {z : ℤ × ℤ} {j : ℕ} (hj : j + 1 < M)
    (h1 : (z.1 : ZMod (M * r)) = x.1 - x'.1) (h2 : (z.2 : ZMod (M * r)) = x.2 - x'.2) (h3 : z.1.natAbs + (j + 1) * r ≤ M * r)
    (h4 : z.2.natAbs + (j + 1) * r ≤ M * r) :
    ∑ t : Fin M × Site (M * r), (if levT t = j then amp q r M x t * amp q r M x' t else 0) = lc q r j z := by
  have hN : ((M * r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (M * r)
  have e1 : ∀ t : Fin M × Site (M * r), amp q r M x t * amp q r M x' t =
      lev q r M t.1 (lam t.2) * (lm t.2 x * lm t.2 x') / ((M * r : ℕ) : ℝ) ^ 2 := fun t => by
    have h1 := Real.mul_self_sqrt (lev_nonneg hq0 hq1 (abs_lam_le t.2) r M t.1)
    unfold amp
    calc _ = Real.sqrt (lev q r M t.1 (lam t.2)) * Real.sqrt (lev q r M t.1 (lam t.2)) * (lm t.2 x * lm t.2 x') /
          ((M * r : ℕ) : ℝ) ^ 2 := by ring
      _ = _ := by rw [h1]
  simp_rw [e1]
  rw [sum_level j fun j k => lev q r M j (lam k) * (lm k x * lm k x') / ((M * r : ℕ) : ℝ) ^ 2, ite_eq_left (by omega), ← sum_div]
  have e2 : ∑ k : Site (M * r), lev q r M j (lam k) * (lm k x * lm k x') =
      (1 - q) / (2 * (1 + q)) * ∑ i ∈ range r, q ^ (i + (j * r + 1)) * Ker (fun k => Psi (lam k) (i + (j * r + 1))) x x' := by
    unfold Ker
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [lev_of_lt hq0 hq1 (abs_lam_le k) hj, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have e3 : ∀ i ∈ range r, q ^ (i + (j * r + 1)) * Ker (fun k => Psi (lam k) (i + (j * r + 1))) x x' =
      ((M * r : ℕ) : ℝ) ^ 2 * (q ^ (i + (j * r + 1)) * uk (i + (j * r + 1)) z) := fun i hi => by
    have hi' := mem_range.1 hi
    have h5 : (j + 1) * r = j * r + r := by ring
    rw [Ker_eq_uk _ x x' z h1 h2 (by omega) (by omega)]; ring
  rw [e2, sum_congr rfl e3, ← mul_sum, lc]
  field_simp

/-- The covariance of the fields with the levels below `n` and `n'`. -/
theorem cut_cov {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x x' : Site (M * r)} {z : ℤ × ℤ} {n n' l : ℕ} (hl : l + 1 ≤ M) (hn : min n n' ≤ l)
    (h1 : (z.1 : ZMod (M * r)) = x.1 - x'.1) (h2 : (z.2 : ZMod (M * r)) = x.2 - x'.2) (h3 : z.1.natAbs + l * r ≤ M * r)
    (h4 : z.2.natAbs + l * r ≤ M * r) :
    ∑ t, cut (amp q r M) levT n x t * cut (amp q r M) levT n' x' t = ∑ j ∈ range (min n n'), lc q r j z := by
  have e1 : ∀ t : Fin M × Site (M * r), cut (amp q r M) levT n x t * cut (amp q r M) levT n' x' t =
      if levT t < min n n' then amp q r M x t * amp q r M x' t else 0 := fun t => by
    unfold cut
    by_cases c1 : levT t < n <;> by_cases c2 : levT t < n' <;> simp [c1, c2]
  simp_rw [e1]
  rw [sum_lev_lt]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  have h5 : (j + 1) * r ≤ l * r := Nat.mul_le_mul_right r (by omega)
  exact level_cov hq0 hq1 (by omega) h1 h2 (by omega) (by omega)

end Levels

/-! ### Laws that depend on the covariance only -/

/-- Linear forms in independent normal variables are Gaussian with the matrix of the scalar products as covariance. -/
theorem isGaussianCov_lin {ι T : Type*} [Fintype ι] [Fintype T] (u : ι → T → ℝ) :
    TorusField.IsGaussianCov ((gam T).map fun ξ i => ∑ t, u i t * ξ t) (fun i j => ∑ t, u i t * u j t) where
  isProbabilityMeasure := (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance
  charFun_eq τ := by
    have hm : Measurable fun (ξ : T → ℝ) (i : ι) => ∑ t, u i t * ξ t := by fun_prop
    rw [integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have e1 : ∀ ξ : T → ℝ, ∑ i, τ i * ∑ t, u i t * ξ t = ∑ t, (∑ i, τ i * u i t) * ξ t := fun ξ => by
      simp_rw [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring
    simp_rw [e1]
    rw [integral_cexp_lin]
    congr 3
    have e2 : ∀ t : T, (∑ i, τ i * u i t) ^ 2 = ∑ i, ∑ j, τ i * τ j * (u i t * u j t) := fun t => by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp_rw [e2]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]; ring

/-- Two families of linear forms with the same scalar products have the same law. -/
theorem map_lin_eq {ι T T' : Type*} [Fintype ι] [Fintype T] [Fintype T'] {u : ι → T → ℝ} {u' : ι → T' → ℝ}
    (h : ∀ i j, ∑ t, u i t * u j t = ∑ t, u' i t * u' j t) :
    ((gam T).map fun ξ i => ∑ t, u i t * ξ t) = (gam T').map fun ξ i => ∑ t, u' i t * ξ t := by
  have h1 := isGaussianCov_lin u
  have h2 := isGaussianCov_lin u'
  have h3 : (fun i j => ∑ t, u i t * u j t) = fun i j => ∑ t, u' i t * u' j t := by ext i j; exact h i j
  rw [h3] at h1
  exact h1.unique h2

end ClusterExpansion

end Part4

section Part5

/-!
## Blocks

The torus with `M²` squares is divided into blocks of `l × l` squares. The label of a square in a complete block is its distance from
the complement of the block, minus one; the squares left over get the label zero. Then squares of different blocks are never linked,
and the expectation factorizes. The labels removed cost at most `16 M² W₁/l + 8 M l W`, `W = ∑ w i`, `W₁ = ∑ i w i`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

section Classes

variable {J : Type*} [Fintype J] [DecidableEq J] {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
variable {d : J → J → ℕ} {Φ : J → ℕ → Ω → E} {F : J → ℕ → Ω → ℂ}

/-- The expectation of a product over two separated groups of squares. -/
lemma integral_prod_two (h : Separated d Φ μ) (hF : Adapted Φ F μ) (n : J → ℕ) (A B : Finset J)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, min (n a) (n b) < d a b) :
    ∫ ω, (∏ k ∈ A, F k (n k) ω) * ∏ k ∈ B, F k (n k) ω ∂μ = (∫ ω, ∏ k ∈ A, F k (n k) ω ∂μ) * ∫ ω, ∏ k ∈ B, F k (n k) ω ∂μ := by
  choose f f' hf hf' e e' using hF.fac
  have m1 : ∀ S : Finset J, Measurable fun v : S → E => ∏ k : S, f k (n k) (v k) := fun S =>
    Finset.measurable_prod _ fun k _ => (hf k (n k)).comp (measurable_pi_apply k)
  have h1 := ((h.indep A B n hAB).comp (m1 A) (m1 B)).integral_fun_mul_eq_mul_integral
    ((m1 A).comp (measurable_pi_iff.2 fun k : A => h.meas k (n k))).aestronglyMeasurable
    ((m1 B).comp (measurable_pi_iff.2 fun k : B => h.meas k (n k))).aestronglyMeasurable
  have e2 : ∀ (S : Finset J) (ω : Ω), ∏ k : S, f k (n k) (Φ k (n k) ω) = ∏ k ∈ S, F k (n k) ω := fun S ω => by
    rw [← prod_coe_sort S fun k => F k (n k) ω]
    exact prod_congr rfl fun k _ => by rw [e]
  simp only [Function.comp_apply, e2] at h1
  exact h1

/-- **Factorization over classes.** If squares of different classes are separated, the expectation is a product over the classes. -/
theorem integral_prod_classes (h : Separated d Φ μ) (hF : Adapted Φ F μ) [IsProbabilityMeasure μ] {ι : Type*} [DecidableEq ι]
    (c : J → ι) (n : J → ℕ) (hc : ∀ k k', c k ≠ c k' → min (n k) (n k') < d k k') (S : Finset ι) :
    ∫ ω, ∏ k ∈ univ.filter (fun k => c k ∈ S), F k (n k) ω ∂μ =
      ∏ i ∈ S, ∫ ω, ∏ k ∈ univ.filter (fun k => c k = i), F k (n k) ω ∂μ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have e1 : univ.filter (fun k => c k ∈ insert i S) = univ.filter (fun k => c k = i) ∪ univ.filter (fun k => c k ∈ S) := by
      ext k; simp [mem_insert]
    have hd : Disjoint (univ.filter fun k => c k = i) (univ.filter fun k => c k ∈ S) :=
      disjoint_left.2 fun k hk hk' => hi ((mem_filter.1 hk).2 ▸ (mem_filter.1 hk').2)
    rw [prod_insert hi, ← ih, ← integral_prod_two h hF n]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      beta_reduce
      rw [e1, prod_union hd]
    · intro a ha b hb
      refine hc a b fun hab => hi ?_
      rw [← (mem_filter.1 ha).2, hab]; exact (mem_filter.1 hb).2

end Classes

section Labels

variable {M : ℕ} [NeZero M]

/-- On the circle: the distance from the complement of the block, for complete blocks; one for the rest. -/
def dp (l : ℕ) (κ : ZMod M) : ℕ := if κ.val / l < M / l then min (κ.val % l + 1) (l - κ.val % l) else 1

/-- The label of the square `k`. -/
def lbl (l : ℕ) (k : Site M) : ℕ := min (dp l k.1) (dp l k.2) - 1

/-- The block of the square `k`. -/
def cls (l : ℕ) (k : Site M) : ℕ × ℕ := (k.1.val / l, k.2.val / l)

lemma one_le_dp {l : ℕ} (hl : 1 ≤ l) (κ : ZMod M) : 1 ≤ dp l κ := by
  have := Nat.mod_lt κ.val hl
  unfold dp; split_ifs <;> omega

/-- The distance on the circle in terms of the representatives. -/
lemma cd_cases (κ κ' : ZMod M) : (cd κ κ' : ℤ) = |(κ.val : ℤ) - κ'.val| ∨ (cd κ κ' : ℤ) = M - |(κ.val : ℤ) - κ'.val| := by
  have hv := ZMod.val_lt κ
  have hv' := ZMod.val_lt κ'
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set δ : ℤ := (κ - κ').valMinAbs with hδ
  have h1 : (((κ.val : ℤ) - κ'.val - δ : ℤ) : ZMod M) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hδ, ZMod.coe_valMinAbs]; ring
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have h2 : δ.natAbs ≤ M / 2 := cd_le_half κ κ'
  have h3 : (cd κ κ' : ℤ) = |δ| := by rw [cd, ← hδ, Int.natCast_natAbs]
  have h4 : |δ| ≤ M / 2 := by rw [← h3]; exact_mod_cast h2
  have h5 := abs_le.1 h4
  have hz1 : z < 2 := by
    by_contra hcon
    have : (M : ℤ) * 2 ≤ M * z := by nlinarith
    omega
  have hz2 : -2 < z := by
    by_contra hcon
    have : (M : ℤ) * z ≤ M * (-2) := by nlinarith
    omega
  rw [h3]
  have hzc : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hzc with rfl | rfl | rfl
  · right
    rcases abs_cases δ with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases ((κ.val : ℤ) - κ'.val) with ⟨a2, _⟩ | ⟨a2, _⟩ <;> omega
  · left
    have : δ = (κ.val : ℤ) - κ'.val := by omega
    rw [this]
  · right
    rcases abs_cases δ with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases ((κ.val : ℤ) - κ'.val) with ⟨a2, _⟩ | ⟨a2, _⟩ <;> omega

/-- Points of different blocks are at least `dp` apart. -/
lemma dp_le_cd {l : ℕ} (hl : 1 ≤ l) {κ κ' : ZMod M} (h : κ.val / l ≠ κ'.val / l) : dp l κ ≤ cd κ κ' := by
  have hv := ZMod.val_lt κ
  have hv' := ZMod.val_lt κ'
  have hne : κ ≠ κ' := fun hh => h (by rw [hh])
  have h1 : 1 ≤ cd κ κ' := Nat.one_le_iff_ne_zero.2 fun h0 => hne (cd_eq_zero h0)
  unfold dp
  split_ifs with hb
  · have ht := Nat.mod_lt κ.val hl
    have e1 := Nat.div_add_mod κ.val l
    have e2 : l * (κ.val / l + 1) ≤ M := (Nat.mul_le_mul_left l hb).trans (Nat.mul_div_le M l)
    rw [Nat.mul_add, Nat.mul_one] at e2
    -- the point `κ'` lies outside of the block
    have e3 : κ'.val < l * (κ.val / l) ∨ l * (κ.val / l) + l ≤ κ'.val := by
      by_contra hcon
      push Not at hcon
      refine h (Nat.div_eq_of_lt_le ?_ ?_).symm
      · rw [mul_comm]; exact hcon.1
      · rw [mul_comm, Nat.mul_add, Nat.mul_one]; exact hcon.2
    generalize l * (κ.val / l) = A at e1 e2 e3
    rcases cd_cases κ κ' with h2 | h2 <;> rcases abs_cases ((κ.val : ℤ) - κ'.val) with ⟨a2, _⟩ | ⟨a2, _⟩ <;> omega
  · exact h1

/-- **Squares of different blocks are not linked.** -/
lemma lbl_sep {l : ℕ} (hl : 1 ≤ l) (k k' : Site M) (h : cls l k ≠ cls l k') : min (lbl l k) (lbl l k') < dsq k k' := by
  have h1 := one_le_dp hl k.1
  have h2 := one_le_dp hl k.2
  by_cases h3 : k.1.val / l = k'.1.val / l
  · have h4 : k.2.val / l ≠ k'.2.val / l := fun h4 => h (Prod.ext h3 h4)
    have h5 := dp_le_cd hl h4
    unfold lbl dsq; omega
  · have h5 := dp_le_cd hl h3
    unfold lbl dsq; omega

/-- The labels are smaller than the side of the block. -/
lemma lbl_lt {l : ℕ} (hl : 1 ≤ l) (k : Site M) : lbl l k < l := by
  have h1 : dp l k.1 ≤ l := by
    have := Nat.mod_lt k.1.val hl
    unfold dp; split_ifs <;> omega
  have h2 := one_le_dp hl k.1
  have h3 := one_le_dp hl k.2
  unfold lbl; omega

/-- The labels in the incomplete blocks are zero. -/
lemma lbl_eq_zero {l : ℕ} (k : Site M) (h : ¬ (k.1.val / l < M / l ∧ k.2.val / l < M / l)) : lbl l k = 0 := by
  unfold lbl dp
  by_cases h1 : k.1.val / l < M / l
  · have h2 : ¬ k.2.val / l < M / l := fun h2 => h ⟨h1, h2⟩
    simp only [h2, ite_false]; omega
  · simp only [h1, ite_false]; omega

/-- The number of points of the circle with `dp ≤ i`. -/
lemma card_dp_le {l : ℕ} (hl : 1 ≤ l) (i : ℕ) : (univ.filter fun κ : ZMod M => dp l κ ≤ i).card ≤ 2 * i * (M / l) + l := by
  set m := M / l with hm
  set S : Finset ℕ := ((range m ×ˢ range i).image fun p => l * p.1 + p.2) ∪ ((range m ×ˢ range i).image fun p => l * p.1 + (l - 1 - p.2)) ∪
    Ico (l * m) M with hS
  have h1 : (univ.filter fun κ : ZMod M => dp l κ ≤ i).card ≤ S.card := by
    refine card_le_card_of_injOn ZMod.val (fun κ hκ => ?_) fun κ _ κ' _ h => ZMod.val_injective M h
    have h2 : dp l κ ≤ i := by simpa using hκ
    have hv := ZMod.val_lt κ
    have ht := Nat.mod_lt κ.val hl
    have e1 := Nat.div_add_mod κ.val l
    rw [hS, mem_coe, mem_union, mem_union]
    by_cases hb : κ.val / l < m
    · left
      unfold dp at h2
      rw [ite_eq_left hb] at h2
      rcases min_le_iff.1 h2 with h3 | h3
      · left
        exact mem_image.2 ⟨(κ.val / l, κ.val % l), mem_product.2 ⟨mem_range.2 hb, mem_range.2 (by simp only []; omega)⟩, e1⟩
      · right
        refine mem_image.2 ⟨(κ.val / l, l - 1 - κ.val % l), mem_product.2 ⟨mem_range.2 hb, mem_range.2 (by simp only []; omega)⟩, ?_⟩
        simp only []; omega
    · right
      rw [mem_Ico]
      refine ⟨?_, hv⟩
      calc l * m ≤ l * (κ.val / l) := Nat.mul_le_mul_left l (not_lt.1 hb)
        _ ≤ κ.val := Nat.mul_div_le _ _
  have h3 : S.card ≤ m * i + m * i + (M - l * m) := by
    rw [hS]
    refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ?_ ?_)) (by rw [Nat.card_Ico]))
    · exact card_image_le.trans (by rw [card_product, card_range, card_range])
    · exact card_image_le.trans (by rw [card_product, card_range, card_range])
  have h4 : M - l * m ≤ l := by
    have e1 := Nat.div_add_mod M l
    have e2 := Nat.mod_lt M hl
    rw [← hm] at e1; omega
  calc _ ≤ _ := h1
    _ ≤ _ := h3
    _ ≤ 2 * i * m + l := by nlinarith

/-- **The cost of the labels.** -/
theorem cost_lbl_le {l : ℕ} (hl : 1 ≤ l) {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {W W₁ : ℝ} (hW : ∀ N : ℕ, ∑ i ∈ Icc 1 N, w i ≤ W)
    (hW₁ : ∀ N : ℕ, ∑ i ∈ Icc 1 N, ((i : ℕ) : ℝ) * w i ≤ W₁) :
    cost (fun _ i => 4 * w i) (lbl l) (fun _ : Site M => M) ≤ 16 * (M : ℝ) ^ 2 * W₁ / l + 8 * M * l * W := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hW0 : 0 ≤ W := by simpa using hW 0
  have hW10 : 0 ≤ W₁ := by simpa using hW₁ 0
  -- the cost for one coordinate
  set T : ZMod M → ℝ := fun κ => ∑ i ∈ Icc 1 M, if dp l κ ≤ i then w i else 0 with hT
  have hT0 : ∀ κ, 0 ≤ T κ := fun κ => sum_nonneg fun i _ => by split_ifs; exacts [hw i, le_rfl]
  have h1 : ∀ k : Site M, ∑ i ∈ Ioc (lbl l k) M, 4 * w i ≤ 4 * (T k.1 + T k.2) := by
    intro k
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have a1 := one_le_dp hl k.1
    have a2 := one_le_dp hl k.2
    have key : ∀ κ : ZMod M, 1 ≤ dp l κ → ∑ i ∈ Icc (dp l κ) M, w i ≤ T κ := fun κ hκ => by
      rw [hT]
      beta_reduce
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hw i
      rw [mem_Icc] at hi
      exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hi.2⟩, hi.1⟩
    rcases le_total (dp l k.1) (dp l k.2) with h2 | h2
    · have e : Ioc (lbl l k) M = Icc (dp l k.1) M := by ext i; simp only [mem_Ioc, mem_Icc, lbl]; omega
      rw [e]; linarith [key k.1 a1, hT0 k.2]
    · have e : Ioc (lbl l k) M = Icc (dp l k.2) M := by ext i; simp only [mem_Ioc, mem_Icc, lbl]; omega
      rw [e]; linarith [key k.2 a2, hT0 k.1]
  have h2 : ∑ κ, T κ ≤ 2 * (M / l) * W₁ + l * W := by
    have e1 : ∑ κ, T κ = ∑ i ∈ Icc 1 M, ((univ.filter fun κ : ZMod M => dp l κ ≤ i).card : ℝ) * w i := by
      rw [hT]
      beta_reduce
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [e1]
    calc ∑ i ∈ Icc 1 M, ((univ.filter fun κ : ZMod M => dp l κ ≤ i).card : ℝ) * w i
        ≤ ∑ i ∈ Icc 1 M, (2 * (M / l) * ((i : ℝ) * w i) + l * w i) := by
          refine sum_le_sum fun i _ => ?_
          have h3 : ((univ.filter fun κ : ZMod M => dp l κ ≤ i).card : ℝ) ≤ 2 * i * (M / l) + l := by
            have h4 : ((univ.filter fun κ : ZMod M => dp l κ ≤ i).card : ℝ) ≤ ((2 * i * (M / l) + l : ℕ) : ℝ) := by
              exact_mod_cast card_dp_le hl i
            refine h4.trans ?_
            push_cast
            have h5 : ((M / l : ℕ) : ℝ) ≤ (M : ℝ) / l := Nat.cast_div_le
            gcongr
          calc _ ≤ (2 * (i : ℝ) * (M / l) + l) * w i := mul_le_mul_of_nonneg_right h3 (hw i)
            _ = _ := by ring
      _ = 2 * (M / l) * ∑ i ∈ Icc 1 M, (i : ℝ) * w i + l * ∑ i ∈ Icc 1 M, w i := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ _ := by gcongr; exacts [hW₁ M, hW M]
  have hcard : (Fintype.card (ZMod M) : ℝ) = M := by rw [ZMod.card]
  unfold cost
  calc ∑ k : Site M, ∑ i ∈ Ioc (lbl l k) M, 4 * w i ≤ ∑ k : Site M, 4 * (T k.1 + T k.2) := sum_le_sum fun k _ => h1 k
    _ = 8 * M * ∑ κ, T κ := by
        rw [← mul_sum, sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hcard]
        ring
    _ ≤ 8 * M * (2 * (M / l) * W₁ + l * W) := by gcongr
    _ = 16 * (M : ℝ) ^ 2 * W₁ / l + 8 * M * l * W := by field_simp; ring

end Labels

end ClusterExpansion

end Part5

section Part6

/-!
## The expectation of a block

With the labels `lbl` the expectation of the factors of a complete block of `l × l` squares depends on `l`, on the lattice inside
the squares and on the constants in the action, but not on the position of the block and not on the size of the torus.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

section Block

variable {M r : ℕ} [NeZero M] [NeZero r]

/-- The point of the block `b` with the coordinates `u` inside of the block. -/
def pt (M l r : ℕ) (b : ℕ × ℕ) (u : Fin (l * r) × Fin (l * r)) : Site (M * r) :=
  (((b.1 * (l * r) + u.1 : ℕ) : ZMod (M * r)), ((b.2 * (l * r) + u.2 : ℕ) : ZMod (M * r)))

/-- The label at the point `u` of a block. -/
def nu (l r : ℕ) (u : Fin (l * r) × Fin (l * r)) : ℕ :=
  min (min (u.1 / r + 1) (l - u.1 / r)) (min (u.2 / r + 1) (l - u.2 / r)) - 1

/-- The label of the square of a point. -/
lemma sqc_val (a : ZMod (M * r)) : (sqc a).val = a.val / r := by
  rw [sqc, ZMod.val_natCast, Nat.mod_eq_of_lt]
  exact Nat.div_lt_of_lt_mul ((ZMod.val_lt a).trans_eq (mul_comm M r))

variable {l : ℕ}

lemma block_lt {b : ℕ} (hb : b < M / l) (u : Fin (l * r)) : b * (l * r) + u < M * r := by
  have h1 : (b + 1) * l ≤ M := (Nat.mul_le_mul_right l hb).trans (Nat.div_mul_le_self M l)
  have h2 : (b + 1) * l * r ≤ M * r := Nat.mul_le_mul_right r h1
  have h3 : (b + 1) * l * r = b * (l * r) + l * r := by ring
  have := u.2
  omega

lemma val_cast_block {b : ℕ} (hb : b < M / l) (u : Fin (l * r)) :
    (((b * (l * r) + u : ℕ) : ZMod (M * r))).val = b * (l * r) + u := ZMod.val_natCast_of_lt (block_lt hb u)

lemma div_block (_hl : 1 ≤ l) (b : ℕ) (u : Fin (l * r)) : (b * (l * r) + u) / r = b * l + u / r ∧ u / r < l := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  constructor
  · rw [show b * (l * r) + (u : ℕ) = u + b * l * r by ring, Nat.add_mul_div_right _ _ hr]; ring
  · exact Nat.div_lt_of_lt_mul (u.2.trans_eq (mul_comm l r))

lemma sqc_block (hl : 1 ≤ l) {b : ℕ} (hb : b < M / l) (u : Fin (l * r)) :
    (sqc ((b * (l * r) + u : ℕ) : ZMod (M * r))).val / l = b ∧ (sqc ((b * (l * r) + u : ℕ) : ZMod (M * r))).val % l = u / r := by
  obtain ⟨h1, h2⟩ := div_block (r := r) hl b u
  rw [sqc_val, val_cast_block hb, h1]
  constructor
  · rw [mul_comm b l, Nat.mul_add_div hl, Nat.div_eq_of_lt h2, add_zero]
  · rw [mul_comm b l, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]

lemma cls_pt (hl : 1 ≤ l) {b : ℕ × ℕ} (h1 : b.1 < M / l) (h2 : b.2 < M / l) (u : Fin (l * r) × Fin (l * r)) :
    cls l (sqr (pt M l r b u)) = b := Prod.ext (sqc_block hl h1 u.1).1 (sqc_block hl h2 u.2).1

lemma lbl_pt (hl : 1 ≤ l) {b : ℕ × ℕ} (h1 : b.1 < M / l) (h2 : b.2 < M / l) (u : Fin (l * r) × Fin (l * r)) :
    lbl l (sqr (pt M l r b u)) = nu l r u := by
  have a1 := sqc_block hl h1 u.1
  have a2 := sqc_block hl h2 u.2
  unfold lbl nu
  have e1 : dp l (sqr (pt M l r b u)).1 = min (u.1 / r + 1) (l - u.1 / r) := by
    unfold dp sqr pt
    simp only []
    rw [a1.1, a1.2, ite_eq_left h1]
  have e2 : dp l (sqr (pt M l r b u)).2 = min (u.2 / r + 1) (l - u.2 / r) := by
    unfold dp sqr pt
    simp only []
    rw [a2.1, a2.2, ite_eq_left h2]
  rw [e1, e2]

/-- The sum over the points of a complete block. -/
lemma sum_block (hl : 1 ≤ l) {b : ℕ × ℕ} (h1 : b.1 < M / l) (h2 : b.2 < M / l) (f : Site (M * r) → ℝ) :
    ∑ x ∈ univ.filter (fun x : Site (M * r) => cls l (sqr x) = b), f x = ∑ u, f (pt M l r b u) := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hlr : 0 < l * r := Nat.mul_pos hl hr
  symm
  refine sum_bij (fun u _ => pt M l r b u) (fun u _ => mem_filter.2 ⟨mem_univ _, cls_pt hl h1 h2 u⟩) (fun u _ u' _ h => ?_)
    (fun x hx => ?_) fun _ _ => rfl
  · have e1 := congrArg (fun x : Site (M * r) => x.1.val) h
    have e2 := congrArg (fun x : Site (M * r) => x.2.val) h
    simp only [pt] at e1 e2
    rw [val_cast_block h1, val_cast_block h1] at e1
    rw [val_cast_block h2, val_cast_block h2] at e2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have hx' : cls l (sqr x) = b := (mem_filter.1 hx).2
    have c1 : x.1.val / (l * r) = b.1 := by
      rw [← hx', cls, sqr]; simp only []; rw [sqc_val, Nat.div_div_eq_div_mul, mul_comm r l]
    have c2 : x.2.val / (l * r) = b.2 := by
      rw [← hx', cls, sqr]; simp only []; rw [sqc_val, Nat.div_div_eq_div_mul, mul_comm r l]
    refine ⟨(⟨x.1.val % (l * r), Nat.mod_lt _ hlr⟩, ⟨x.2.val % (l * r), Nat.mod_lt _ hlr⟩), mem_univ _, ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [pt]
      have e : b.1 * (l * r) + x.1.val % (l * r) = x.1.val := by rw [← c1, Nat.mul_comm]; exact Nat.div_add_mod _ _
      rw [e, ZMod.natCast_zmod_val]
    · simp only [pt]
      have e : b.2 * (l * r) + x.2.val % (l * r) = x.2.val := by rw [← c2, Nat.mul_comm]; exact Nat.div_add_mod _ _
      rw [e, ZMod.natCast_zmod_val]

/-- The expectation of the factors of the squares in the block `b`. -/
noncomputable def BE (M r : ℕ) [NeZero M] [NeZero r] (l : ℕ) (q f3 f2 f1 g : ℝ) (b : ℕ × ℕ) : ℂ :=
  ∫ ξ, ∏ k ∈ univ.filter (fun k : Site M => cls l k = b), Fc (amp q r M) levT sqr (fun _ => f3) (fun _ => f2) (fun _ => f1) g k (lbl l k) ξ
    ∂gam (Fin M × Site (M * r))

/-- The covariances of the fields with the labels `nu` in a block. -/
noncomputable def Gb (l r : ℕ) (q : ℝ) (u u' : Fin (l * r) × Fin (l * r)) : ℝ :=
  ∑ j ∈ range (min (nu l r u) (nu l r u')), lc q r j ((u.1 : ℤ) - u'.1, (u.2 : ℤ) - u'.2)

lemma nu_lt (hl : 1 ≤ l) (u : Fin (l * r) × Fin (l * r)) : nu l r u < l := by
  have h1 := (div_block (r := r) hl 0 u.1).2
  have h2 := (div_block (r := r) hl 0 u.2).2
  unfold nu; omega

/-- The covariances in a block do not depend on its position and on the torus. -/
lemma gram_block {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hl : 1 ≤ l) (hM : 2 * l ≤ M) (b : ℕ × ℕ) (u u' : Fin (l * r) × Fin (l * r)) :
    ∑ t, cut (amp q r M) levT (nu l r u) (pt M l r b u) t * cut (amp q r M) levT (nu l r u') (pt M l r b u') t = Gb l r q u u' := by
  have h1 := nu_lt hl u
  have hM' : l * r + l * r ≤ M * r := by
    calc l * r + l * r = 2 * l * r := by ring
      _ ≤ M * r := Nat.mul_le_mul_right r hM
  have a1 := u.1.2
  have a2 := u'.1.2
  have a3 := u.2.2
  have a4 := u'.2.2
  refine cut_cov (z := ((u.1 : ℤ) - u'.1, (u.2 : ℤ) - u'.2)) (l := l) hq0 hq1 (by omega) (by omega) ?_ ?_ ?_ ?_
  · simp only [pt]; push_cast; ring
  · simp only [pt]; push_cast; ring
  · simp only []; omega
  · simp only []; omega

/-- The product of the factors of a block as a function of the fields at its points. -/
lemma prod_block_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hl : 1 ≤ l) (hM : 2 * l ≤ M) (f3 f2 f1 g : ℝ) {b : ℕ × ℕ} (h1 : b.1 < M / l) (h2 : b.2 < M / l)
    (ξ : Fin M × Site (M * r) → ℝ) :
    ∏ k ∈ univ.filter (fun k : Site M => cls l k = b), Fc (amp q r M) levT sqr (fun _ => f3) (fun _ => f2) (fun _ => f1) g k (lbl l k) ξ =
      Complex.exp (Complex.I * ((-(g * ∑ u, (f3 * ((∑ t, cut (amp q r M) levT (nu l r u) (pt M l r b u) t * ξ t) ^ 3 - 3 * Gb l r q u u *
        (∑ t, cut (amp q r M) levT (nu l r u) (pt M l r b u) t * ξ t)) + f2 * ((∑ t, cut (amp q r M) levT (nu l r u) (pt M l r b u) t * ξ t) ^ 2 -
          Gb l r q u u) + f1 * (∑ t, cut (amp q r M) levT (nu l r u) (pt M l r b u) t * ξ t))) : ℝ) : ℂ)) := by
  unfold Fc act actv
  rw [← Complex.exp_sum, ← mul_sum, ← Complex.ofReal_sum, sum_neg_distrib, ← mul_sum]
  refine congrArg (fun t : ℝ => Complex.exp (Complex.I * ((-(g * t) : ℝ) : ℂ))) ?_
  -- the sum over the squares of the block and their points
  have e1 : ∑ k ∈ univ.filter (fun k : Site M => cls l k = b), ∑ x ∈ univ.filter (fun x : Site (M * r) => sqr x = k),
      (f3 * (fld (amp q r M) levT (lbl l k) x ξ ^ 3 - 3 * vr (amp q r M) levT (lbl l k) x * fld (amp q r M) levT (lbl l k) x ξ) +
        f2 * (fld (amp q r M) levT (lbl l k) x ξ ^ 2 - vr (amp q r M) levT (lbl l k) x) + f1 * fld (amp q r M) levT (lbl l k) x ξ) =
      ∑ x ∈ univ.filter (fun x : Site (M * r) => cls l (sqr x) = b),
        (f3 * (fld (amp q r M) levT (lbl l (sqr x)) x ξ ^ 3 - 3 * vr (amp q r M) levT (lbl l (sqr x)) x * fld (amp q r M) levT (lbl l (sqr x)) x ξ) +
        f2 * (fld (amp q r M) levT (lbl l (sqr x)) x ξ ^ 2 - vr (amp q r M) levT (lbl l (sqr x)) x) + f1 * fld (amp q r M) levT (lbl l (sqr x)) x ξ) := by
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun x : Site (M * r) => cls l (sqr x) = b)
      (t := univ.filter fun k : Site M => cls l k = b) (g := sqr) fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩]
    refine sum_congr rfl fun k hk => ?_
    have hk' := (mem_filter.1 hk).2
    refine sum_congr ?_ fun x hx => ?_
    · ext x
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hx; exact ⟨by rw [hx]; exact hk', hx⟩
      · exact fun hx => hx.2
    · rw [(mem_filter.1 hx).2]
  rw [e1, sum_block hl h1 h2]
  refine sum_congr rfl fun u _ => ?_
  have e2 : vr (amp q r M) levT (nu l r u) (pt M l r b u) = Gb l r q u u := by
    rw [← gram_block hq0 hq1 hl hM b u u, vr]
    exact sum_congr rfl fun t _ => sq _
  rw [lbl_pt hl h1 h2, e2]
  rfl

/-- The block expectation as an expectation of a function of the fields at the points of the block. -/
lemma BE_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hl : 1 ≤ l) (hM : 2 * l ≤ M) (f3 f2 f1 g : ℝ) {b : ℕ × ℕ} (h1 : b.1 < M / l) (h2 : b.2 < M / l) :
    BE M r l q f3 f2 f1 g b = ∫ φ : Fin (l * r) × Fin (l * r) → ℝ, Complex.exp (Complex.I * ((-(g * ∑ u, (f3 * (φ u ^ 3 - 3 * Gb l r q u u * φ u) +
      f2 * (φ u ^ 2 - Gb l r q u u) + f1 * φ u)) : ℝ) : ℂ))
      ∂((gam (Fin M × Site (M * r))).map fun ξ u => ∑ t, cut (amp q r M) levT (nu l r u) (pt M l r b u) t * ξ t) := by
  have hm : Measurable fun (ξ : Fin M × Site (M * r) → ℝ) (u : Fin (l * r) × Fin (l * r)) =>
      ∑ t, cut (amp q r M) levT (nu l r u) (pt M l r b u) t * ξ t := by fun_prop
  rw [integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), BE]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  exact prod_block_eq hq0 hq1 hl hM f3 f2 f1 g h1 h2 ξ

/-- **The expectation of a complete block is the same for all positions and all tori** with at least `2 l` squares per side. -/
theorem BE_indep {M' : ℕ} [NeZero M'] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hl : 1 ≤ l) (hM : 2 * l ≤ M) (hM' : 2 * l ≤ M') (f3 f2 f1 g : ℝ)
    {b b' : ℕ × ℕ} (h1 : b.1 < M / l) (h2 : b.2 < M / l) (h1' : b'.1 < M' / l) (h2' : b'.2 < M' / l) :
    BE M r l q f3 f2 f1 g b = BE M' r l q f3 f2 f1 g b' := by
  rw [BE_eq hq0 hq1 hl hM f3 f2 f1 g h1 h2, BE_eq hq0 hq1 hl hM' f3 f2 f1 g h1' h2',
    map_lin_eq (u := fun (u : Fin (l * r) × Fin (l * r)) t => cut (amp q r M) levT (nu l r u) (pt M l r b u) t)
      (u' := fun (u : Fin (l * r) × Fin (l * r)) t => cut (amp q r M') levT (nu l r u) (pt M' l r b' u) t)
      fun u u' => by rw [gram_block hq0 hq1 hl hM, gram_block hq0 hq1 hl hM']]

/-- An incomplete block contributes the factor one. -/
lemma BE_rest (q f3 f2 f1 g : ℝ) {b : ℕ × ℕ} (h : ¬ (b.1 < M / l ∧ b.2 < M / l)) : BE M r l q f3 f2 f1 g b = 1 := by
  unfold BE
  have h1 : ∀ (ξ : Fin M × Site (M * r) → ℝ), ∏ k ∈ univ.filter (fun k : Site M => cls l k = b),
      Fc (amp q r M) levT sqr (fun _ => f3) (fun _ => f2) (fun _ => f1) g k (lbl l k) ξ = 1 := fun ξ =>
    prod_eq_one fun k hk => by
      have h2 : cls l k = b := (mem_filter.1 hk).2
      rw [lbl_eq_zero k (by rw [← h2] at h; exact h), Fc_zero]
  simp [h1]

/-- **The partition function with the labels of the blocks is a power of the expectation of one block.** -/
theorem partition_blocks {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hl : 1 ≤ l) (hM : 2 * l ≤ M) (f3 f2 f1 g : ℝ) :
    ∫ ξ, ∏ k : Site M, Fc (amp q r M) levT sqr (fun _ => f3) (fun _ => f2) (fun _ => f1) g k (lbl l k) ξ ∂gam (Fin M × Site (M * r)) =
      BE M r l q f3 f2 f1 g (0, 0) ^ ((M / l) ^ 2) := by
  set m := M / l with hm
  have hm1 : 0 < m := Nat.div_pos (by omega) hl
  have hsep := separated_Fld (b := amp q r M) (lev := levT) (sq := sqr) (d := dsq (M := M)) fun x x' j h => amp_range hq0 hq1 x x' j h
  have hF := adapted_Fc (b := amp q r M) (lev := levT) (sq := sqr (M := M) (r := r)) (f3 := fun _ => f3) (f2 := fun _ => f2) (f1 := fun _ => f1) g
  have h1 := integral_prod_classes hsep hF (cls l) (lbl l) (fun k k' h => lbl_sep hl k k' h) (range (m + 1) ×ˢ range (m + 1))
  have h2 : (univ.filter fun k : Site M => cls l k ∈ range (m + 1) ×ˢ range (m + 1)) = univ := by
    refine filter_true_of_mem fun k _ => mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt k.1).le)
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt k.2).le)
  rw [h2] at h1
  rw [h1]
  have h3 : ∀ b ∈ range (m + 1) ×ˢ range (m + 1), BE M r l q f3 f2 f1 g b =
      if b ∈ range m ×ˢ range m then BE M r l q f3 f2 f1 g (0, 0) else 1 := by
    intro b _
    split_ifs with hb
    · obtain ⟨b1, b2⟩ := mem_product.1 hb
      exact BE_indep hq0 hq1 hl hM hM f3 f2 f1 g (mem_range.1 b1) (mem_range.1 b2) hm1 hm1
    · exact BE_rest q f3 f2 f1 g fun h => hb (mem_product.2 ⟨mem_range.2 h.1, mem_range.2 h.2⟩)
  calc ∏ b ∈ range (m + 1) ×ˢ range (m + 1), BE M r l q f3 f2 f1 g b
      = ∏ b ∈ range (m + 1) ×ˢ range (m + 1), if b ∈ range m ×ˢ range m then BE M r l q f3 f2 f1 g (0, 0) else 1 := prod_congr rfl h3
    _ = ∏ b ∈ range m ×ˢ range m, BE M r l q f3 f2 f1 g (0, 0) := by
        rw [prod_ite_mem, inter_eq_right.2 (product_subset_product (range_subset_range.2 (Nat.le_succ m)) (range_subset_range.2 (Nat.le_succ m)))]
    _ = BE M r l q f3 f2 f1 g (0, 0) ^ (m ^ 2) := by rw [prod_const, card_product, card_range, sq]

end Block

end ClusterExpansion

end Part6

section Part7

/-!
## The free energy per square is a Cauchy sequence, uniformly in the lattice and in the side of the squares
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace ClusterExpansion

/-- The partition function on the lattice with the labels `n`. -/
noncomputable def Zl (M r : ℕ) [NeZero M] [NeZero r] (q a g : ℝ) (β ζ : Site (M * r) → ℝ) (n : Site M → ℕ) : ℂ :=
  ∫ ξ, ∏ k, Fc (amp q r M) levT sqr (fun _ => a ^ 2) (fun x => a ^ 2 * β x) (fun x => a ^ 2 * ζ x) g k (n k) ξ ∂gam (Fin M × Site (M * r))

/-- **The ratios of the partition functions on the lattice for different labels.** The numbers `g₀`, `K₁` depend on `B` only. -/
theorem lattice_ratio (B : ℝ) : ∃ g₀ K₁ : ℝ, 0 < g₀ ∧ 0 ≤ K₁ ∧ (∀ N : ℕ, ∑ i ∈ Icc 1 N, (ce i : ℝ) * wt B i ≤ K₁) ∧
    ∀ (M r : ℕ) [NeZero M] [NeZero r] (q s a : ℝ), Data M r q s a → ∀ β ζ : Site (M * r) → ℝ, (∀ x, |β x| ≤ B) → (∀ x, |ζ x| ≤ B) →
    ∀ g : ℝ, 0 ≤ g → g ≤ g₀ → ∀ n' n : Site M → ℕ, n' ≤ n →
    ‖Zl M r q a g β ζ n'‖ ≤ Real.exp (cost (fun _ i => 4 * (g * wt B i)) n' n) * ‖Zl M r q a g β ζ n‖ ∧
    ‖Zl M r q a g β ζ n‖ ≤ Real.exp (cost (fun _ i => 4 * (g * wt B i)) n' n) * ‖Zl M r q a g β ζ n'‖ := by
  set K₁ : ℝ := ∑' i : ℕ, (ce i : ℝ) * (wt B i * Real.exp (i / 24)) with hK₁
  have hterm : ∀ i : ℕ, 0 ≤ (ce i : ℝ) * (wt B i * Real.exp (i / 24)) := fun i => by have := wt_nonneg B i; positivity
  have hK₁0 : 0 ≤ K₁ := tsum_nonneg hterm
  have hle : ∀ N : ℕ, ∑ i ∈ Icc 1 N, (ce i : ℝ) * wt B i ≤ K₁ := fun N =>
    (sum_le_sum fun i _ => by
      have h1 := wt_nonneg B i
      have h2 : 1 ≤ Real.exp ((i : ℝ) / 24) := Real.one_le_exp (by positivity)
      gcongr
      exact le_mul_of_one_le_right h1 h2).trans ((summable_wt B).sum_le_tsum _ fun i _ => hterm i)
  refine ⟨1 / (32 * (K₁ + 1)), K₁, by positivity, hK₁0, hle, ?_⟩
  intro M r _ _ q s a hD β ζ hβ hζ g hg hg0 n' n hn
  have ha := hD.a0
  have hLB := lattice_levelBound (B := B) hD (f2 := fun x => a ^ 2 * β x) (f1 := fun x => a ^ 2 * ζ x)
    (fun x => by rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hβ x) (by positivity))
    (fun x => by rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hζ x) (by positivity))
  have e1 : ∀ i : ℕ, g * (18 * (4 * (qe i : ℝ)) ^ 3) * Real.sqrt (84 * Real.exp (-(1 / 3 * ((i - 1 : ℕ) : ℝ) / 2)) * (12544 + 224 * B ^ 2)) =
      g * wt B i := fun i => by unfold wt; ring
  have hs : ∀ N : ℕ, ∑ i ∈ Icc 1 N, (ce i : ℝ) * (g * wt B i) ≤ 1 / 32 := fun N => by
    calc ∑ i ∈ Icc 1 N, (ce i : ℝ) * (g * wt B i) = g * ∑ i ∈ Icc 1 N, (ce i : ℝ) * wt B i := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ 1 / (32 * (K₁ + 1)) * (K₁ + 1) := by
          gcongr
          · exact sum_nonneg fun i _ => by have := wt_nonneg B i; positivity
          · exact (hle N).trans (by linarith)
      _ = 1 / 32 := by field_simp
  obtain ⟨cl, hcl, hG⟩ := geometry_torus (M := M)
  have h := (ratio_bounds (w := fun _ i => g * wt B i) hG
    (separated_Fld (b := amp q r M) (lev := levT) (sq := sqr) (d := dsq (M := M)) fun x x' j h => amp_range hD.q0 hD.q1 x x' j h)
    (adapted_Fc (f3 := fun _ => a ^ 2) (f2 := fun x => a ^ 2 * β x) (f1 := fun x => a ^ 2 * ζ x) g) (fun k ξ => Fc_zero g k ξ)
    (fun _ i => mul_nonneg hg (wt_nonneg B i))
    (small_of_uniform (b := fun i => (ce i : ℝ)) (fun i => mul_nonneg hg (wt_nonneg B i)) (fun y i => by exact_mod_cast card_dsq_le y i) hs)
    (fun k i hi => by rw [hcl, ← e1 i]; exact norm_Fc_sub_le hLB hg (one_le_qe i) k hi)).2 n' n hn
  have e2 : ∀ m : Site M → ℕ, Zf (Fc (amp q r M) levT sqr (fun _ => a ^ 2) (fun x => a ^ 2 * β x) (fun x => a ^ 2 * ζ x) g)
      (gam (Fin M × Site (M * r))) ∅ m = Zl M r q a g β ζ m := fun m => by simp [Zf, Zl]
  rw [e2, e2] at h
  exact h

/-- The labels zero give the number one. -/
lemma Zl_zero (M r : ℕ) [NeZero M] [NeZero r] (q a g : ℝ) (β ζ : Site (M * r) → ℝ) : Zl M r q a g β ζ 0 = 1 := by
  simp [Zl, Fc_zero]

lemma abs_log_le {x y c : ℝ} (hy : 0 < y) (h1 : x ≤ Real.exp c * y) (h2 : y ≤ Real.exp c * x) : 0 < x ∧ |Real.log x - Real.log y| ≤ c := by
  have hx : 0 < x := by
    by_contra hcon
    have h3 : Real.exp c * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos c).le (not_lt.1 hcon)
    linarith
  refine ⟨hx, abs_le.2 ⟨?_, ?_⟩⟩
  · have h3 := Real.log_le_log hy h2
    rw [Real.log_mul (Real.exp_pos c).ne' hx.ne', Real.log_exp] at h3
    linarith
  · have h3 := Real.log_le_log hx h1
    rw [Real.log_mul (Real.exp_pos c).ne' hy.ne', Real.log_exp] at h3
    linarith

/-- The difference between the exact number of blocks and `M²/l²`. -/
lemma block_count {M l : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) : 0 ≤ 1 / (l : ℝ) ^ 2 - (((M / l) ^ 2 : ℕ) : ℝ) / M ^ 2 ∧
    1 / (l : ℝ) ^ 2 - (((M / l) ^ 2 : ℕ) : ℝ) / M ^ 2 ≤ 2 / (l * M) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have e1 : (l : ℝ) * ((M / l : ℕ) : ℝ) + ((M % l : ℕ) : ℝ) = M := by exact_mod_cast Nat.div_add_mod M l
  have e2 : ((M % l : ℕ) : ℝ) ≤ l := by exact_mod_cast (Nat.mod_lt M hl).le
  have e3 : (0 : ℝ) ≤ ((M % l : ℕ) : ℝ) := Nat.cast_nonneg _
  have e4 : (0 : ℝ) ≤ ((M / l : ℕ) : ℝ) := Nat.cast_nonneg _
  have e5 : (((M / l) ^ 2 : ℕ) : ℝ) = ((M / l : ℕ) : ℝ) ^ 2 := by push_cast; ring
  rw [e5]
  generalize ((M / l : ℕ) : ℝ) = m at e1 e4
  generalize ((M % l : ℕ) : ℝ) = ρ at e1 e2 e3
  have e6 : 1 / (l : ℝ) ^ 2 - m ^ 2 / M ^ 2 = (M ^ 2 - (l * m) ^ 2) / (l ^ 2 * M ^ 2) := by field_simp
  have e7 : (l : ℝ) * m = M - ρ := by linarith
  have e8 : 0 ≤ (l : ℝ) * m := by positivity
  rw [e6, e7]
  constructor
  · apply div_nonneg _ (by positivity)
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e9 : (M : ℝ) ^ 2 - (M - ρ) ^ 2 ≤ 2 * M * l := by nlinarith
    calc ((M : ℝ) ^ 2 - (M - ρ) ^ 2) * (l * M) ≤ 2 * M * l * (l * M) := by gcongr
      _ = 2 * (l ^ 2 * M ^ 2) := by ring

/-- **The free energy per square, compared with the one of a block of `l × l` squares.** -/
theorem free_energy_block (B : ℝ) : ∃ g₀ K₁ : ℝ, 0 < g₀ ∧ 0 ≤ K₁ ∧ ∀ (r : ℕ) [NeZero r] (l : ℕ) (q s a β ζ g : ℝ), 1 ≤ l → |β| ≤ B → |ζ| ≤ B →
    0 ≤ g → g ≤ g₀ → (∀ M : ℕ, 1 ≤ M → Data M r q s a) → ∃ e : ℝ, ∀ (M : ℕ) [NeZero M], 2 * l ≤ M →
    0 < ‖Zl M r q a g (fun _ => β) (fun _ => ζ) (fun _ => M)‖ ∧
    |Real.log ‖Zl M r q a g (fun _ => β) (fun _ => ζ) (fun _ => M)‖ / M ^ 2 - e| ≤ 16 * g * K₁ * (1 / l + l / M) := by
  obtain ⟨g₀, K₁, hg₀, hK₁, hsum, H⟩ := lattice_ratio B
  refine ⟨g₀, K₁, hg₀, hK₁, fun r _ l q s a β ζ g hl hβ hζ hg hg' hD => ?_⟩
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hW : ∀ N : ℕ, ∑ i ∈ Icc 1 N, g * wt B i ≤ g * K₁ := fun N => by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => ?_).trans (hsum N)) hg
    have h1 : (1 : ℝ) ≤ ce i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by unfold ce; positivity : ce i ≠ 0)
    exact le_mul_of_one_le_left (wt_nonneg B i) h1
  have hW₁ : ∀ N : ℕ, ∑ i ∈ Icc 1 N, ((i : ℕ) : ℝ) * (g * wt B i) ≤ g * K₁ := fun N => by
    calc ∑ i ∈ Icc 1 N, ((i : ℕ) : ℝ) * (g * wt B i) = g * ∑ i ∈ Icc 1 N, ((i : ℕ) : ℝ) * wt B i := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ g * K₁ := by
          refine mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => ?_).trans (hsum N)) hg
          have h1 : (i : ℝ) ≤ ce i := by
            have : i ≤ ce i := by unfold ce; nlinarith
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right h1 (wt_nonneg B i)
  have hw0 : ∀ i, 0 ≤ g * wt B i := fun i => mul_nonneg hg (wt_nonneg B i)
  -- the expectation of one block
  have : NeZero (2 * l) := ⟨by omega⟩
  set z : ℂ := BE (2 * l) r l q (a ^ 2) (a ^ 2 * β) (a ^ 2 * ζ) g (0, 0) with hz
  have hpow : ∀ (M : ℕ) [NeZero M], 2 * l ≤ M → Zl M r q a g (fun _ => β) (fun _ => ζ) (lbl l) = z ^ ((M / l) ^ 2) := by
    intro M _ hM
    have hDM := hD M (by omega)
    have h1 := partition_blocks (M := M) (r := r) (l := l) hDM.q0 hDM.q1 hl hM (a ^ 2) (a ^ 2 * β) (a ^ 2 * ζ) g
    have h2 := BE_indep (M := M) (M' := 2 * l) (r := r) (l := l) hDM.q0 hDM.q1 hl hM le_rfl (a ^ 2) (a ^ 2 * β) (a ^ 2 * ζ) g
      (b := (0, 0)) (b' := (0, 0)) (Nat.div_pos (by omega) hl) (Nat.div_pos (by omega) hl) (Nat.div_pos (by omega) hl) (Nat.div_pos (by omega) hl)
    rw [h2] at h1
    exact h1
  -- its logarithm
  have hzlog : 0 < ‖z‖ ∧ |Real.log ‖z‖| ≤ 4 * g * K₁ * l ^ 2 := by
    have hD2 := hD (2 * l) (by omega)
    obtain ⟨h1, h2⟩ := H (2 * l) r q s a hD2 (fun _ => β) (fun _ => ζ) (fun _ => hβ) (fun _ => hζ) g hg hg' 0 (lbl l) fun _ => Nat.zero_le _
    rw [Zl_zero, norm_one] at h1 h2
    have h3 : cost (fun _ i => 4 * (g * wt B i)) (0 : Site (2 * l) → ℕ) (lbl l) ≤ 16 * g * K₁ * l ^ 2 := by
      unfold cost
      have hcard : (Fintype.card (Site (2 * l)) : ℝ) = 4 * l ^ 2 := by rw [Fintype.card_prod, ZMod.card]; push_cast; ring
      calc ∑ k : Site (2 * l), ∑ i ∈ Ioc ((0 : Site (2 * l) → ℕ) k) (lbl l k), 4 * (g * wt B i) ≤ ∑ _k : Site (2 * l), 4 * (g * K₁) := by
            refine sum_le_sum fun k _ => ?_
            rw [← mul_sum]
            have e : Ioc ((0 : Site (2 * l) → ℕ) k) (lbl l k) = Icc 1 (lbl l k) := by
              ext i; simp only [mem_Ioc, mem_Icc, Pi.zero_apply]; omega
            rw [e]; linarith [hW (lbl l k)]
        _ = 16 * g * K₁ * l ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul, hcard]; ring
    have h4 := abs_log_le (x := 1) (y := ‖Zl (2 * l) r q a g (fun _ => β) (fun _ => ζ) (lbl l)‖)
      (c := cost (fun _ i => 4 * (g * wt B i)) (0 : Site (2 * l) → ℕ) (lbl l)) (by
        by_contra hcon
        have h5 : ‖Zl (2 * l) r q a g (fun _ => β) (fun _ => ζ) (lbl l)‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
        rw [h5, mul_zero] at h1
        linarith) h1 h2
    have h5 : (2 * l) / l = 2 := Nat.mul_div_cancel _ hl
    rw [hpow (2 * l) le_rfl, h5, norm_pow, Real.log_one, zero_sub, abs_neg] at h4
    have h6 : 0 < ‖z‖ := by
      rw [norm_pos_iff]
      rintro h0
      have h7 := hpow (2 * l) le_rfl
      rw [h0, h5] at h7
      rw [h7] at h1
      simp at h1
      linarith
    refine ⟨h6, ?_⟩
    have h8 := h4.2
    rw [Real.log_pow, abs_mul] at h8
    norm_num at h8
    nlinarith
  refine ⟨Real.log ‖z‖ / l ^ 2, fun M _ hM => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hDM := hD M hM1
  have hle : lbl l ≤ fun _ : Site M => M := fun k => by have := lbl_lt hl k; beta_reduce; omega
  obtain ⟨h1, h2⟩ := H M r q s a hDM (fun _ => β) (fun _ => ζ) (fun _ => hβ) (fun _ => hζ) g hg hg' (lbl l) (fun _ => M) hle
  have hcost := cost_lbl_le (M := M) hl hw0 hW hW₁
  have hy : 0 < ‖Zl M r q a g (fun _ => β) (fun _ => ζ) (lbl l)‖ := by rw [hpow M hM, norm_pow]; exact pow_pos hzlog.1 _
  obtain ⟨h3, h4⟩ := abs_log_le hy h2 h1
  refine ⟨h3, ?_⟩
  rw [hpow M hM, norm_pow, Real.log_pow] at h4
  set X := Real.log ‖Zl M r q a g (fun _ => β) (fun _ => ζ) (fun _ => M)‖ with hX
  set Y := Real.log ‖z‖ with hY
  set m2 : ℝ := (((M / l) ^ 2 : ℕ) : ℝ) with hm2
  obtain ⟨c1, c2⟩ := block_count hl hM1
  rw [← hm2] at c1 c2
  have s1 : |X / M ^ 2 - m2 * Y / M ^ 2| ≤ 16 * g * K₁ / l + 8 * g * K₁ * l / M := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ) ^ 2), div_le_iff₀ (by positivity)]
    calc |X - m2 * Y| ≤ 16 * (M : ℝ) ^ 2 * (g * K₁) / l + 8 * M * l * (g * K₁) := h4.trans hcost
      _ = (16 * g * K₁ / l + 8 * g * K₁ * l / M) * M ^ 2 := by field_simp
  have s2 : |m2 * Y / M ^ 2 - Y / l ^ 2| ≤ 8 * g * K₁ * l / M := by
    have e : m2 * Y / M ^ 2 - Y / l ^ 2 = -((1 / (l : ℝ) ^ 2 - m2 / M ^ 2) * Y) := by ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg c1]
    calc (1 / (l : ℝ) ^ 2 - m2 / M ^ 2) * |Y| ≤ 2 / (l * M) * (4 * g * K₁ * l ^ 2) := mul_le_mul c2 hzlog.2 (abs_nonneg _) (by positivity)
      _ = 8 * g * K₁ * l / M := by field_simp; ring
  calc |X / M ^ 2 - Y / l ^ 2| = |(X / M ^ 2 - m2 * Y / M ^ 2) + (m2 * Y / M ^ 2 - Y / l ^ 2)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ (16 * g * K₁ / l + 8 * g * K₁ * l / M) + 8 * g * K₁ * l / M := add_le_add s1 s2
    _ = 16 * g * K₁ * (1 / l + l / M) := by ring

end ClusterExpansion

end Part7

section Part8

/-!
## Statement (b) of Proposition 4: the free energy per area in infinite volume
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace ClusterExpansion

section Lattice

variable {M r : ℕ} [NeZero M] [NeZero r]

/-- The product over the squares is the expectation in the free lattice field of `TorusField`. -/
lemma Zl_eq_LP {q s : ℝ} (hD : Data M r q s (s / r)) (g : ℝ) (β ζ : Site (M * r) → ℝ) :
    Zl M r q (s / r) g β ζ (fun _ => M) = LP g (s / r) (TorusField.lapLaw (M * r) (M * s))
      ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2) β ζ := by
  have hs0 : 0 < s := by linarith [hD.s1]
  rw [← fieldLaw_eq hD.q0 hD.q1 hs0 hD.hq, LP, fieldLaw, integral_map measurable_full.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), Zl]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [prod_Fc]
  simp_rw [vr_full hD.q0 hD.q1 hs0 hD.hq]
  refine congrArg (fun t : ℝ => Complex.exp (Complex.I * ((-(g * t) : ℝ) : ℂ))) ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- For a real constant the translation is trivial. -/
lemma norm_Zl_const {q s : ℝ} (hD : Data M r q s (s / r)) (g c : ℝ) :
    ‖Zl M r q (s / r) g (fun _ => 0) (fun _ => c) (fun _ => M)‖ = ‖TorusField.latZ g (M * s) (TorusField.lapLaw (M * r) (M * s))
      ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2) (fun _ => (c : ℂ))‖ := by
  have hs0 : 0 < s := by linarith [hD.s1]
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hr : (0 : ℝ) < r := hD.r0
  have ha : (M : ℝ) * s / ((M * r : ℕ) : ℝ) = s / r := by push_cast; field_simp
  have h2 := latZ_translate (N := M * r) (L := M * s) (by positivity) g
    ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2) (c : ℂ)
  rw [ha] at h2
  rw [h2, Zl_eq_LP hD]
  simp

end Lattice

/-- **The free energy per square on the torus is a Cauchy sequence**, uniformly in the side `s` of the squares and in the real
constant `c`. -/
theorem ZT_cauchy {B : ℝ} (hB : 0 ≤ B) : ∃ g₀ K₁ : ℝ, 0 < g₀ ∧ 0 ≤ K₁ ∧ ∀ (l : ℕ) (s c g : ℝ), 1 ≤ l → 1 ≤ s → s ≤ 2 → |c| ≤ B → 0 ≤ g → g ≤ g₀ →
    ∀ M M' : ℕ, 2 * l ≤ M → 2 * l ≤ M' →
    |Real.log ‖TorusField.ZT g (M * s) fun _ => (c : ℂ)‖ / M ^ 2 - Real.log ‖TorusField.ZT g (M' * s) fun _ => (c : ℂ)‖ / M' ^ 2| ≤
      16 * g * K₁ * (1 / l + l / M) + 16 * g * K₁ * (1 / l + l / M') := by
  obtain ⟨g₁, K₁, hg₁, hK₁, H⟩ := free_energy_block B
  obtain ⟨g₂, K₂, hg₂, hK₂, H₂⟩ := ZT_bounds hB
  refine ⟨min g₁ g₂, K₁, lt_min hg₁ hg₂, hK₁, fun l s c g hl hs1 hs2 hc hg hg' M M' hM hM' => ?_⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero M' := ⟨by omega⟩
  have hs0 : 0 < s := by linarith
  -- the limit of the lattice for one torus
  have hlim : ∀ (m : ℕ) [NeZero m], Tendsto (fun i : ℕ => Real.log ‖TorusField.latZ g (m * s) (TorusField.lapLaw (m * (i + 1)) (m * s))
      ((∑ k : Site (m * (i + 1)), TorusField.lapSpec (m * s) k) / (m * s) ^ 2) (fun _ => (c : ℂ))‖ / m ^ 2) atTop
      (𝓝 (Real.log ‖TorusField.ZT g (m * s) fun _ => (c : ℂ)‖ / m ^ 2)) := by
    intro m _
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
    have hL : 1 ≤ (m : ℝ) * s := by nlinarith
    have h1 := (H₂ (m * s) hL c (by rwa [Complex.norm_real, Real.norm_eq_abs]) g hg (hg'.trans (min_le_right _ _))).1
    have h2 : ‖TorusField.ZT g (m * s) fun _ => (c : ℂ)‖ ≠ 0 := ((Real.exp_pos _).trans_le h1).ne'
    exact ((tendsto_latZ_const (by linarith) m g c).norm.log h2).div_const _
  refine le_of_tendsto ((hlim M).sub (hlim M')).abs (Eventually.of_forall fun i => ?_)
  -- one lattice
  have hr : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i)
  have ha : 0 < s / ((i + 1 : ℕ) : ℝ) := by positivity
  have ha2 : s / ((i + 1 : ℕ) : ℝ) ≤ 2 := (div_le_self hs0.le hr).trans hs2
  obtain ⟨q, hq4, hq1, hq, hqa⟩ := exists_q ha ha2
  have hD : ∀ m : ℕ, 1 ≤ m → Data m (i + 1) q s (s / ((i + 1 : ℕ) : ℝ)) := fun m _ =>
    ⟨hq4, hq1, hq, ha, hs1, hs2, div_mul_cancel₀ s (by linarith), hqa⟩
  obtain ⟨e, he⟩ := H (i + 1) l q s (s / ((i + 1 : ℕ) : ℝ)) 0 c g hl (by simpa using hB) hc hg (hg'.trans (min_le_left _ _)) hD
  have h1 := (he M hM).2
  have h2 := (he M' hM').2
  rw [norm_Zl_const (hD M (by omega))] at h1
  rw [norm_Zl_const (hD M' (by omega))] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Joint continuity in the side of the torus and in the constant.** -/
theorem continuousOn_ZT_const (g : ℝ) : ContinuousOn (fun p : ℝ × ℂ => TorusField.ZT g p.1 fun _ => p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  rintro ⟨L, c⟩ ⟨hL, _⟩
  have hL' : (0 : ℝ) < L := hL
  refine ContinuousAt.continuousWithinAt (tendsto_of_seq_tendsto fun u hu => ?_)
  have hu1 : Tendsto (fun n => (u n).1) atTop (𝓝 L) := (continuous_fst.tendsto _).comp hu
  have hu2 : Tendsto (fun n => (u n).2) atTop (𝓝 c) := (continuous_snd.tendsto _).comp hu
  -- fine lattices for every element of the sequence
  have h1 : ∀ n : ℕ, ∃ i : ℕ, n ≤ i ∧ (0 < (u n).1 → dist (TorusField.latZ g (u n).1 (TorusField.lapLaw (1 * (i + 1)) (u n).1)
      ((∑ k : Site (1 * (i + 1)), TorusField.lapSpec (u n).1 k) / (u n).1 ^ 2) (fun _ => (u n).2))
      (TorusField.ZT g (u n).1 fun _ => (u n).2) < 1 / ((n : ℝ) + 1)) := by
    intro n
    by_cases hn : 0 < (u n).1
    · have h2 := (Metric.tendsto_atTop.1 (tendsto_latZ_const hn 1 g (u n).2)) (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨i, hi⟩ := h2
      exact ⟨max n i, le_max_left _ _, fun _ => hi _ (le_max_right _ _)⟩
    · exact ⟨n, le_rfl, fun h => absurd h hn⟩
  choose i hi hdist using h1
  have hpos : ∀ᶠ n in atTop, 0 < (u n).1 := hu1.eventually (lt_mem_nhds hL')
  have hN : Tendsto (fun n => 1 * (i n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n => by have := hi n; simp only [id]; omega) tendsto_id
  -- the limit along the diagonal
  have h3 : Tendsto (fun n => TorusField.latZ g (u n).1 (TorusField.lapLaw (1 * (i n + 1)) (u n).1)
      ((∑ k : Site (1 * (i n + 1)), TorusField.lapSpec (u n).1 k) / (u n).1 ^ 2) (fun _ => (u n).2)) atTop (𝓝 (TorusField.ZT g L fun _ => c)) := by
    -- where the side is not positive we may change the law
    set μ : ∀ n, Measure (TorusField.Site (1 * (i n + 1)) → ℝ) := fun n => TorusField.noise.map fun (ξ : TorusField.Noise)
      (x : TorusField.Site (1 * (i n + 1))) => TorusField.lfield (u n).1 (TorusField.lapSpec (u n).1) ξ x with hμ
    have hμ' : ∀ n, TorusField.IsGaussianCov (μ n) (TorusField.specCov (u n).1 (TorusField.lapSpec (u n).1)) := fun n =>
      TorusField.isGaussianCov_lfield _ (fun k => TorusField.lapSpec_nonneg _ k) fun k => TorusField.lapSpec_neg _ k
    have h4 := TorusField.tendsto_latZ (α := ℕ) (l := atTop) hL' (Li := fun n => (u n).1) hu1 (N := fun n => 1 * (i n + 1)) hN
      (s := fun n => TorusField.lapSpec (u n).1) (fun n k => TorusField.lapSpec_nonneg _ k) (fun n k => TorusField.lapSpec_neg _ k)
      (K := Real.pi ^ 2) (by
        filter_upwards [hpos, hu1.eventually (gt_mem_nhds (show L < 2 * L by linarith))] with n h1 h2 k
        exact TorusField.lapSpec_le hL' h1 h2.le k) (TorusField.tendsto_lapSpec hL' hu1 hN)
      (μ := μ) hμ' (v := fun n => (∑ k : Site (1 * (i n + 1)), TorusField.lapSpec (u n).1 k) / (u n).1 ^ 2) (d := 0)
      (by simp only [sub_self]; exact tendsto_const_nhds) (ζ := fun _ => c) (integrableOn_const (TorusField.volume_box_lt_top L).ne)
      (ζi := fun n _ => (u n).2) (B := ‖c‖ + 1) (by
        filter_upwards [hu2.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))] with n h1 _
        exact h1.le) (fun k => by
        have h5 := hu2.mul (TorusField.tendsto_coef_const hL' hu1 hN 1 k)
        have h6 : c * ∫ x in TorusField.box L, 1 * (TorusField.mode L k x : ℂ) = ∫ x in TorusField.box L, c * (TorusField.mode L k x : ℂ) := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; rw [one_mul])
        rw [h6] at h5
        refine h5.congr fun n => ?_
        simp only [one_mul]
        rw [← mul_sum]; ring) g
    simp only [Complex.ofReal_zero, mul_zero, sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hpos] with n hn
    rw [(hμ' n).unique (TorusField.isGaussianCov_lapLaw hn)]
  refine tendsto_of_tendsto_of_dist h3 ?_
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hpos] with n hn
  exact (hdist n hn).le

end ClusterExpansion

end Part8

section Part9

/-!
## Statement (b): uniform convergence of the free energy per area
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace ClusterExpansion

/-- The free energy per area is continuous where the partition function does not vanish. -/
lemma continuousOn_energy {G : ℝ × ℂ → ℂ} (hG : ContinuousOn G (Set.Ioi 0 ×ˢ Set.univ)) {m : ℝ} (hm : 0 < m)
    (hne : ∀ p ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-3 : ℝ) 3, G (m * p.1, (p.2 : ℂ)) ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => (p.1 ^ 2)⁻¹ * (Real.log ‖G (m * p.1, (p.2 : ℂ))‖ / m ^ 2)) (Set.Icc 1 2 ×ˢ Set.Icc (-3) 3) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => G (m * p.1, (p.2 : ℂ))) (Set.Icc 1 2 ×ˢ Set.Icc (-3) 3) := by
    refine hG.comp (f := fun p : ℝ × ℝ => (m * p.1, (p.2 : ℂ))) (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨?_, Set.mem_univ _⟩
    have h2 : (1 : ℝ) ≤ p.1 := hp.1.1
    exact mul_pos hm (by linarith)
  have h4 : Continuous fun p : ℝ × ℝ => p.1 ^ 2 := by fun_prop
  have h3 : ContinuousOn (fun p : ℝ × ℝ => (p.1 ^ 2)⁻¹) (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-3 : ℝ) 3) :=
    h4.continuousOn.inv₀ fun p hp => by
      have h2 : (1 : ℝ) ≤ p.1 := hp.1.1
      exact pow_ne_zero 2 (by linarith)
  exact h3.mul ((h1.norm.log fun p hp => norm_ne_zero_iff.2 (hne p hp)).div_const _)

/-- **Statement (b) of Proposition 4.** There is `g₀ > 0` such that for every `0 ≤ g ≤ g₀` the free energy per area
`L⁻² log |Z g L x|` converges for `L → ∞`, uniformly for real `|x| ≤ 2`. -/
theorem weak_coupling_b : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 ≤ g → g ≤ g₀ → ∃ f : ℝ → ℝ,
    TendstoUniformlyOn (fun (L x : ℝ) => (L ^ 2)⁻¹ * Real.log ‖TorusField.Z g L fun _ => (x : ℂ)‖) f atTop (Set.Icc (-2) 2) := by
  obtain ⟨g₁, K₁, hg₁, hK₁, H⟩ := ZT_cauchy (B := 3) (by norm_num)
  obtain ⟨g₂, K₂, hg₂, _, H₂⟩ := ZT_bounds (B := 3) (by norm_num)
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun g hg hg' => ?_⟩
  have hgK : 0 ≤ 16 * g * K₁ := by positivity
  set F : ℝ → ℝ → ℝ := fun L x => (L ^ 2)⁻¹ * Real.log ‖TorusField.Z g L fun _ => (x : ℂ)‖ with hF
  -- it is enough to show that the functions form a Cauchy family
  suffices hC : ∀ ε : ℝ, 0 < ε → ∃ h : ℝ → ℝ, ∀ᶠ L in atTop, ∀ x ∈ Set.Icc (-2 : ℝ) 2, |F L x - h x| < ε by
    have hU : UniformCauchySeqOn F atTop (Set.Icc (-2) 2) := by
      intro u hu
      obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
      obtain ⟨h, hh⟩ := hC (ε / 2) (by positivity)
      filter_upwards [hh.prod_mk hh] with p hp x hx
      have a1 := abs_lt.1 (hp.1 x hx)
      have a2 := abs_lt.1 (hp.2 x hx)
      refine hεu ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have hpt : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∃ y, Tendsto (fun L => F L x) atTop (𝓝 y) := fun x hx =>
      cauchy_map_iff_exists_tendsto.1 (hU.cauchy_map hx)
    choose! f hf using hpt
    exact ⟨f, hU.tendstoUniformlyOn_of_tendsto fun x hx => hf x hx⟩
  intro ε hε
  -- the size of the blocks and of the torus of comparison
  obtain ⟨l, hl1, hl2⟩ : ∃ l : ℕ, 1 ≤ l ∧ 16 * g * K₁ * (1 / l) < ε / 16 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (16 * g * K₁ * (16 / ε))
    refine ⟨n + 1, by omega, ?_⟩
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [mul_one_div, div_lt_iff₀ h1]
    push_cast
    have h2 : 16 * g * K₁ * (16 / ε) * (ε / 16) = 16 * g * K₁ := by field_simp
    have h3 : 16 * g * K₁ * (16 / ε) * (ε / 16) < (n + 1) * (ε / 16) := by gcongr; linarith
    linarith
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, 2 * l ≤ m ∧ ∀ M : ℕ, m ≤ M → 16 * g * K₁ * ((l : ℝ) / M) ≤ ε / 16 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (16 * g * K₁ * l * (16 / ε))
    refine ⟨max (2 * l) (n + 1), le_max_left _ _, fun M hM => ?_⟩
    have h0 : n + 1 ≤ M := (le_max_right _ _).trans hM
    have h1 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have h4 : (n : ℝ) ≤ M := by exact_mod_cast (by omega : n ≤ M)
    rw [← mul_div_assoc, div_le_iff₀ h1]
    have h2 : 16 * g * K₁ * l * (16 / ε) * (ε / 16) = 16 * g * K₁ * l := by field_simp
    have h3 : 16 * g * K₁ * l * (16 / ε) * (ε / 16) ≤ M * (ε / 16) := by gcongr; linarith
    linarith
  have hm0 : 1 ≤ m := by omega
  have hm0' : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  -- the function of comparison
  set h : ℝ × ℝ → ℝ := fun p => (p.1 ^ 2)⁻¹ * (Real.log ‖TorusField.ZT g (m * p.1) fun _ => (p.2 : ℂ)‖ / m ^ 2) with hh
  set S : Set (ℝ × ℝ) := Set.Icc 1 2 ×ˢ Set.Icc (-3) 3 with hS
  have hne : ∀ p ∈ S, ‖TorusField.ZT g (m * p.1) fun _ => (p.2 : ℂ)‖ ≠ 0 := by
    rintro ⟨s, c⟩ ⟨hs, hc⟩
    have h1 : 1 ≤ (m : ℝ) * s := by nlinarith [hs.1]
    have h2 : ‖(c : ℂ)‖ ≤ 3 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hc
    exact ((Real.exp_pos _).trans_le (H₂ _ h1 _ h2 g hg (hg'.trans (min_le_right _ _))).1).ne'
  have hcont : ContinuousOn h S :=
    continuousOn_energy (G := fun p : ℝ × ℂ => TorusField.ZT g p.1 fun _ => p.2) (continuousOn_ZT_const g) (by linarith)
      fun p hp => norm_ne_zero_iff.1 (hne p hp)
  have hcomp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc (ε / 4) (by positivity)
  refine ⟨fun x => h (1, x), ?_⟩
  -- the side of the squares tends to one, and the shift to zero
  have hshift : ∀ᶠ L : ℝ in atTop, |3 * TorusField.shift L| < min δ 1 := by
    have h2 := (TorusField.tendsto_shift.const_mul 3).abs
    rw [mul_zero, abs_zero] at h2
    exact h2.eventually (gt_mem_nhds (lt_min hδ one_pos))
  have hside : ∀ᶠ L : ℝ in atTop, 1 / ((⌊L⌋₊ : ℕ) : ℝ) < δ := by
    have h2 : Tendsto (fun L : ℝ => 1 / ((⌊L⌋₊ : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop)
    exact h2.eventually (gt_mem_nhds hδ)
  filter_upwards [hshift, hside, eventually_ge_atTop (m : ℝ), eventually_ge_atTop 1] with L hL1 hL2 hL3 hL4 x hx
  have hL0 : 0 < L := by linarith
  set M : ℕ := ⌊L⌋₊ with hM
  have hmM : m ≤ M := Nat.le_floor hL3
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hm0.trans hmM
  have hML : (M : ℝ) ≤ L := Nat.floor_le hL0.le
  have hLM : L < M + 1 := Nat.lt_floor_add_one L
  set s : ℝ := L / M with hs
  have hs1 : 1 ≤ s := by rw [hs, le_div_iff₀ (by linarith)]; linarith
  have hs2 : s ≤ 2 := by rw [hs, div_le_iff₀ (by linarith)]; linarith
  have hsδ : |s - 1| < δ := by
    rw [abs_of_nonneg (by linarith)]
    have h1 : s - 1 = (L - M) / M := by rw [hs]; field_simp
    rw [h1]
    refine lt_of_le_of_lt ?_ hL2
    gcongr
    linarith
  have hMs : (M : ℝ) * s = L := by rw [hs]; field_simp
  set c : ℝ := x + 3 * TorusField.shift L with hc
  have hcδ : |c - x| < δ := by rw [hc, add_sub_cancel_left]; exact hL1.trans_le (min_le_left _ _)
  have hc1 : |c - x| < 1 := by rw [hc, add_sub_cancel_left]; exact hL1.trans_le (min_le_right _ _)
  have hc3 : c ∈ Set.Icc (-3 : ℝ) 3 := by
    have a1 := abs_lt.1 hc1
    exact ⟨by linarith [a1.1, hx.1], by linarith [a1.2, hx.2]⟩
  -- the partition function of the paper
  have e1 : F L x = (s ^ 2)⁻¹ * (Real.log ‖TorusField.ZT g (M * s) fun _ => (c : ℂ)‖ / M ^ 2) := by
    rw [hF]
    beta_reduce
    rw [Z_const hL0, hMs]
    have h1 : (x : ℂ) + ((3 * TorusField.shift L : ℝ) : ℂ) = (c : ℂ) := by rw [hc]; push_cast; ring
    rw [h1, ← hMs]
    field_simp
  -- comparison with the torus of the size `m`
  have h1 := H l s c g hl1 hs1 hs2 (abs_le.2 hc3) hg (hg'.trans (min_le_left _ _)) M m (hm1.trans hmM) hm1
  have h2 : |F L x - h (s, c)| ≤ ε / 4 := by
    have e2 : F L x - h (s, c) = (s ^ 2)⁻¹ * (Real.log ‖TorusField.ZT g (M * s) fun _ => (c : ℂ)‖ / M ^ 2 -
        Real.log ‖TorusField.ZT g (m * s) fun _ => (c : ℂ)‖ / m ^ 2) := by rw [e1, hh]; ring
    have h3 : (s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    rw [e2, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul h3 h1 (abs_nonneg _) zero_le_one).trans ?_
    have h4 := hm2 M hmM
    have h5 := hm2 m le_rfl
    rw [one_mul, mul_add, mul_add]
    linarith
  have h3 := hδ' (s, c) ⟨⟨hs1, hs2⟩, hc3⟩ (1, x) ⟨⟨le_rfl, by norm_num⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨hsδ, hcδ⟩)
  rw [Real.dist_eq] at h3
  calc |F L x - h (1, x)| = |(F L x - h (s, c)) + (h (s, c) - h (1, x))| := by congr 1; ring
    _ ≤ |F L x - h (s, c)| + |h (s, c) - h (1, x)| := abs_add_le _ _
    _ < ε := by linarith

end ClusterExpansion

end Part9
