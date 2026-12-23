import CriticalDroplets.LeeYangCubic

/-!
# The theorem of Lee and Yang for limits of polynomials times Gaussian functions

The proof of `LeeYangCubic` applies to a whole class of single-site weights. Spins on a finite set of sites interact through a
ferromagnetic quadratic form, and the weight of one spin is, on the line `ℝ - i κ`, a limit of functions
`K ∏ (φ + c j) exp (-d φ²/2 + e φ)` with `Re c j ≥ 0` and `Re e ≥ 0`, dominated by a Gaussian function (`LimitWeight`). If all fields have
positive real parts, then the partition function is not zero, and `Re ∂ log Z/∂h x ≥ 0` for **every single** site `x`
(`lee_yang_weights`).

The class contains the Gaussian weights `exp (-b φ²)` for every real `b` (`limitWeight_gaussian`), the cubic weight `exp (-i g φ³)`,
`g > 0` (`limitWeight_cubic`), and the quartic weight `exp (-a φ⁴)`, `a > 0` (`limitWeight_quartic`), and it is closed under products
(`LimitWeight.mul`). The quartic weight comes from

`(1 + θ² φ²)^N exp (-N θ² φ²) → exp (-a φ⁴)`,  `N θ⁴ = 2 a`,  `1 + θ² φ² = θ² (φ + i/θ) (φ - i/θ)`,

so that all constants `c j = ± i/θ` have the real part zero.

* `theorem_one`, `theorem_one_zeros`: **Theorem 1 (a), (b) as printed**, for the partition function (2.2) with the quartic term
  `ε ∑ (φ x)⁴`, `ε ≥ 0`. For `ε = 0` it is the function `Z` of `LeeYangCubic` (`Ze_zero`);
* `lee_yang_quartic_cubic`: single-site weights `exp (-a x φ⁴ - i g x φ³ - b x φ²)` with `a x, g x ≥ 0` and real `b x`;
* `lee_yang_quartic`: real spins with a quartic potential, any real quadratic part (Simon and Griffiths 1973, there for the zeros);
* `Zq_indep`, `Ze_indep`: the integrals do not depend on the line `ℝ - i κ` (theorem of Cauchy);
* `magnet`: **the magnet behind the cubic theory**, Eq. (2.9). On the line `κ = g/(4 ε)` the cubic terms cancel;
* `tendsto_Ze`: the cubic theory is the limit `ε → 0` of these magnets.

Step 1 of the proof is Eqs. (2.4) and (2.5) (`facMom_identity`, `facMom_ne_zero_and_pos`), the limits are Eq. (2.6)
(`tendsto_wt`, `tendsto_qwt`), the inequality for the limit is Eq. (2.7) (`re_mul_conj_nonneg_weights`), and the last step is
`srcZ_ne_zero`.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

set_option linter.unusedSectionVars false

namespace LeeYangCubic

/-! ### Products of arbitrary linear factors -/

section Factors

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [DecidableEq β]

/-- The product `∏_{j ∈ s} (φ (site j) + c j)` times the Gaussian weight, on the line `φ = χ - i κ`. -/
noncomputable def facInt (M : ι → ι → ℝ) (κ : ℝ) (h : ι → ℂ) (site : β → ι) (c : β → ℂ) (s : Finset β) (χ : ι → ℝ) : ℂ :=
  (∏ j ∈ s, (shift κ χ (site j) + c j)) * gauss M h (shift κ χ)

/-- `⟨F⟩`, the integral of the product of the factors in `s`. -/
noncomputable def facMom (M : ι → ι → ℝ) (κ : ℝ) (h : ι → ℂ) (site : β → ι) (c : β → ℂ) (s : Finset β) : ℂ :=
  ∫ χ : ι → ℝ, facInt M κ h site c s χ

/-- `⟨φ x F⟩`. -/
noncomputable def facMom₁ (M : ι → ι → ℝ) (κ : ℝ) (h : ι → ℂ) (site : β → ι) (c : β → ℂ) (s : Finset β) (x : ι) : ℂ :=
  ∫ χ : ι → ℝ, shift κ χ x * facInt M κ h site c s χ

lemma continuous_facInt (M : ι → ι → ℝ) (κ : ℝ) (h : ι → ℂ) (site : β → ι) (c : β → ℂ) (s : Finset β) :
    Continuous (facInt M κ h site c s) := by
  refine Continuous.mul ?_ (continuous_gauss M h κ)
  exact continuous_finsetProd _ fun j _ => ((continuous_apply (site j)).comp (continuous_shift κ)).add continuous_const

/-- One factor is at most a multiple of `exp (∑ |χ x|)`. -/
lemma norm_factor_le (κ : ℝ) (χ : ι → ℝ) (x : ι) (a : ℂ) :
    ‖shift κ χ x + a‖ ≤ Real.exp (|κ| + ‖a‖) * Real.exp (ab χ) := by
  have h1 : |χ x| ≤ ab χ := Finset.single_le_sum (f := fun x => |χ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  rw [← Real.exp_add]
  have h2 := norm_add_le (shift κ χ x) a
  have h3 := norm_shift_le κ χ x
  linarith [Real.add_one_le_exp (|κ| + ‖a‖ + ab χ)]

lemma norm_facInt_le {M : ι → ι → ℝ} {ε : ℝ} (hpos : ∀ χ, ε * sq χ ≤ quadR M χ) (κ : ℝ) (h : ι → ℂ) (site : β → ι)
    (c : β → ℂ) (s : Finset β) : ∃ C b : ℝ, ∀ χ : ι → ℝ,
      ‖facInt M κ h site c s χ‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ) := by
  obtain ⟨b, -, hb⟩ := exists_bound h
  refine ⟨(∏ j ∈ s, Real.exp (|κ| + ‖c j‖)) * Real.exp (κ ^ 2 * quadR M 1 + Fintype.card ι * (|κ| * b)), s.card + b,
    fun χ => ?_⟩
  rw [facInt, norm_mul, norm_prod]
  have h1 : ∏ j ∈ s, ‖shift κ χ (site j) + c j‖ ≤ (∏ j ∈ s, Real.exp (|κ| + ‖c j‖)) * Real.exp (s.card * ab χ) := by
    refine (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => norm_factor_le κ χ (site j) (c j)).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul]
  refine (mul_le_mul h1 (norm_gauss_le hb κ χ) (norm_nonneg _) (by positivity)).trans ?_
  have h2 : Real.exp (s.card * ab χ) * Real.exp (-quadR M χ + b * ab χ) ≤ Real.exp (-(ε * sq χ) + (s.card + b) * ab χ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hpos χ])
  calc _ = (∏ j ∈ s, Real.exp (|κ| + ‖c j‖)) * Real.exp (κ ^ 2 * quadR M 1 + Fintype.card ι * (|κ| * b)) *
        (Real.exp (s.card * ab χ) * Real.exp (-quadR M χ + b * ab χ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma integrable_facInt {M : ι → ι → ℝ} {ε : ℝ} (hε : 0 < ε) (hpos : ∀ χ, ε * sq χ ≤ quadR M χ) (κ : ℝ) (h : ι → ℂ)
    (site : β → ι) (c : β → ℂ) (s : Finset β) : Integrable (facInt M κ h site c s) := by
  obtain ⟨C, b, hC⟩ := norm_facInt_le hpos κ h site c s
  exact integrable_of_bound (continuous_facInt M κ h site c s) hε hC

lemma integrable_facInt₁ {M : ι → ι → ℝ} {ε : ℝ} (hε : 0 < ε) (hpos : ∀ χ, ε * sq χ ≤ quadR M χ) (κ : ℝ) (h : ι → ℂ)
    (site : β → ι) (c : β → ℂ) (s : Finset β) (x : ι) : Integrable fun χ => shift κ χ x * facInt M κ h site c s χ := by
  obtain ⟨C, b, hC⟩ := norm_facInt_le hpos κ h site c s
  refine integrable_of_bound (((continuous_apply x).comp (continuous_shift κ)).mul (continuous_facInt M κ h site c s)) hε
    (b := b + 1) (C := Real.exp |κ| * C) fun χ => ?_
  rw [norm_mul]
  have h1 := norm_factor_le κ χ x 0
  rw [add_zero, norm_zero, add_zero] at h1
  have hC0 : 0 ≤ C * Real.exp (-(ε * sq χ) + b * ab χ) := (norm_nonneg _).trans (hC χ)
  refine (mul_le_mul h1 (hC χ) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [show -(ε * sq χ) + (b + 1) * ab χ = (-(ε * sq χ) + b * ab χ) + ab χ by ring, Real.exp_add (_ + _) (ab χ)]
  ring

lemma facInt_erase (M : ι → ι → ℝ) (κ : ℝ) (h : ι → ℂ) (site : β → ι) (c : β → ℂ) {s : Finset β} {j : β} (hj : j ∈ s)
    (χ : ι → ℝ) : facInt M κ h site c s χ = (shift κ χ (site j) + c j) * facInt M κ h site c (s.erase j) χ := by
  rw [facInt, facInt, ← Finset.mul_prod_erase s _ hj, mul_assoc]

/-- The derivative with respect to one spin: every factor at this site is removed once. -/
lemma hasDerivAt_facInt {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (κ : ℝ) (h : ι → ℂ) (site : β → ι) (c : β → ℂ)
    (s : Finset β) (χ : ι → ℝ) (x : ι) :
    HasDerivAt (fun t : ℝ => facInt M κ h site c s (χ + t • Pi.single x (1 : ℝ)))
      (∑ j ∈ s, (if site j = x then facInt M κ h site c (s.erase j) χ else 0) + h x * facInt M κ h site c s χ -
        ∑ y, (M x y : ℂ) * (shift κ χ y * facInt M κ h site c s χ)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ∏ j ∈ s, (shift κ (χ + t • Pi.single x (1 : ℝ)) (site j) + c j))
      (∑ j ∈ s, (∏ i ∈ s.erase j, (shift κ χ (site i) + c i)) * (if site j = x then 1 else 0)) 0 := by
    have h0 : ∀ j ∈ s, HasDerivAt (fun t : ℝ => shift κ (χ + t • Pi.single x (1 : ℝ)) (site j) + c j)
        ((fun j => if site j = x then (1 : ℂ) else 0) j) (0 : ℝ) := fun j _ =>
      (hasDerivAt_shift κ χ x (site j)).add_const (c j)
    have h2 := HasDerivAt.fun_finsetProd (𝕜 := ℝ) (𝔸' := ℂ) (u := s) (x := (0 : ℝ))
      (f := fun (j : β) (t : ℝ) => shift κ (χ + t • Pi.single x (1 : ℝ)) (site j) + c j) h0
    refine h2.congr_deriv (Finset.sum_congr rfl fun j _ => ?_)
    rw [smul_eq_mul]
    simp only [shift_zero]
  have h3 := h1.mul (hasDerivAt_gauss hM h κ χ x)
  refine h3.congr_deriv ?_
  simp only [shift_zero]
  have h4 : (∑ j ∈ s, (∏ i ∈ s.erase j, (shift κ χ (site i) + c i)) * (if site j = x then 1 else 0)) * gauss M h (shift κ χ) =
      ∑ j ∈ s, (if site j = x then facInt M κ h site c (s.erase j) χ else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [mul_one, facInt]
    · rw [mul_zero, zero_mul]
  have h5 : ∑ y, (M x y : ℂ) * (shift κ χ y * facInt M κ h site c s χ) =
      (∑ y, (M x y : ℂ) * shift κ χ y) * facInt M κ h site c s χ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h4, h5, facInt]; ring

/-- **Integration by parts**: `∑ y, M x y ⟨φ y F⟩ = h x ⟨F⟩ + ∑_{j : site j = x} ⟨F without its factor j⟩`. -/
lemma facMom_identity {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ χ, ε * sq χ ≤ quadR M χ) (κ : ℝ) (h : ι → ℂ) (site : β → ι) (c : β → ℂ) (s : Finset β) (x : ι) :
    ∑ y, (M x y : ℂ) * facMom₁ M κ h site c s y = h x * facMom M κ h site c s +
      ∑ j ∈ s, if site j = x then facMom M κ h site c (s.erase j) else 0 := by
  have hi := fun s => integrable_facInt hε hpos κ h site c s
  have hi1 := fun y => integrable_facInt₁ hε hpos κ h site c s y
  have hi2 : Integrable fun χ => ∑ j ∈ s, (if site j = x then facInt M κ h site c (s.erase j) χ else 0) :=
    integrable_finsetSum _ fun j _ => by split_ifs; exacts [hi _, integrable_zero _ _ _]
  have hi3 : Integrable fun χ => ∑ y, (M x y : ℂ) * (shift κ χ y * facInt M κ h site c s χ) :=
    integrable_finsetSum _ fun y _ => (hi1 y).const_mul _
  have hi4 : Integrable fun χ => ∑ j ∈ s, (if site j = x then facInt M κ h site c (s.erase j) χ else 0) +
      h x * facInt M κ h site c s χ := hi2.add ((hi s).const_mul (h x))
  have h1 := integral_lineDeriv_eq_zero x (hi s) ((hi2.add ((hi s).const_mul (h x))).sub hi3)
    fun χ => hasDerivAt_facInt hM κ h site c s χ x
  have h2 : ∫ χ, (∑ j ∈ s, (if site j = x then facInt M κ h site c (s.erase j) χ else 0) + h x * facInt M κ h site c s χ -
      ∑ y, (M x y : ℂ) * (shift κ χ y * facInt M κ h site c s χ)) = 0 := h1
  rw [integral_sub hi4 hi3, integral_add hi2 ((hi s).const_mul _), integral_const_mul,
    integral_finsetSum _ fun j _ => by split_ifs; exacts [hi _, integrable_zero _ _ _],
    integral_finsetSum _ fun y _ => (hi1 y).const_mul _, sub_eq_zero] at h2
  simp_rw [integral_const_mul] at h2
  have h3 : ∑ j ∈ s, ∫ χ, (if site j = x then facInt M κ h site c (s.erase j) χ else 0) =
      ∑ j ∈ s, if site j = x then facMom M κ h site c (s.erase j) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · exact integral_zero _ _
  rw [h3] at h2
  have h4 : ∑ y, (M x y : ℂ) * facMom₁ M κ h site c s y =
      ∑ y, (M x y : ℂ) * ∫ χ, shift κ χ y * facInt M κ h site c s χ := rfl
  have h5 : facMom M κ h site c s = ∫ χ, facInt M κ h site c s χ := rfl
  rw [h4, ← h2, h5]; ring

/-- **Step 1 of the proof, for arbitrary factors.** `M` is positive definite with nonpositive off-diagonal elements, the fields
have positive real parts, and `F` is a product of factors `φ (site j) + c j` with `Re (c j) ≥ 0`. Then `⟨F⟩ ≠ 0`, and
`Re ⟨φ x F⟩/⟨F⟩ > 0` for every site `x`. -/
theorem facMom_ne_zero_and_pos {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (hoff : ∀ x y, x ≠ y → M x y ≤ 0)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ χ, ε * sq χ ≤ quadR M χ) (κ : ℝ) {h : ι → ℂ} (hh : ∀ x, 0 < (h x).re)
    (site : β → ι) {c : β → ℂ} (hc : ∀ j, 0 ≤ (c j).re) (s : Finset β) :
    facMom M κ h site c s ≠ 0 ∧ ∀ x, 0 < (facMom₁ M κ h site c s x / facMom M κ h site c s).re := by
  have hpos' : ∀ χ : ι → ℝ, χ ≠ 0 → 0 < quadR M χ := fun χ hχ => by
    refine lt_of_lt_of_le (mul_pos hε ?_) (hpos χ)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hχ
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ x, by have : χ x ≠ 0 := hx; positivity⟩
  induction hk : s.card using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    -- one factor less
    have hstep : ∀ j ∈ s, facMom M κ h site c (s.erase j) ≠ 0 ∧
        0 < (facMom M κ h site c s / facMom M κ h site c (s.erase j)).re := fun j hj => by
      obtain ⟨h1, h2⟩ := ih _ (by rw [← hk]; exact Finset.card_erase_lt_of_mem hj) (s.erase j) rfl
      refine ⟨h1, ?_⟩
      have h3 : facMom M κ h site c s = facMom₁ M κ h site c (s.erase j) (site j) + c j * facMom M κ h site c (s.erase j) := by
        have hi := integrable_facInt hε hpos κ h site c (s.erase j)
        rw [facMom, facMom₁, facMom, ← integral_const_mul, ← integral_add (integrable_facInt₁ hε hpos κ h site c _ _)
          (hi.const_mul _)]
        exact integral_congr_ae (Eventually.of_forall fun χ => by beta_reduce; rw [facInt_erase M κ h site c hj]; ring)
      rw [h3, add_div, mul_div_assoc, div_self h1, mul_one, Complex.add_re]
      exact add_pos_of_pos_of_nonneg (h2 (site j)) (hc j)
    have h0 : facMom M κ h site c s ≠ 0 := by
      rcases s.eq_empty_or_nonempty with hs | ⟨j, hj⟩
      · have h1 := moment_zero_ne_zero hM hε hpos κ h 0
        have h2 : facMom M κ h site c s = moment M κ h 0 0 := by
          rw [hs, facMom, moment]
          exact integral_congr_ae (Eventually.of_forall fun χ => by simp [facInt, integrand])
        rw [h2]; exact h1
      · intro h1
        have h2 := (hstep j hj).2
        rw [h1, zero_div, Complex.zero_re] at h2
        exact lt_irrefl _ h2
    refine ⟨h0, fun x => ?_⟩
    -- the linear system for the real parts
    have hsys : ∀ x, ∑ y, (M x y : ℂ) * (facMom₁ M κ h site c s y / facMom M κ h site c s) = h x +
        ∑ j ∈ s, if site j = x then facMom M κ h site c (s.erase j) / facMom M κ h site c s else 0 := fun x => by
      have h1 := facMom_identity hM hε hpos κ h site c s x
      have h2 : ∑ y, (M x y : ℂ) * (facMom₁ M κ h site c s y / facMom M κ h site c s) =
          (∑ y, (M x y : ℂ) * facMom₁ M κ h site c s y) / facMom M κ h site c s := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by ring
      rw [h2, h1, add_div, mul_div_assoc, div_self h0, mul_one, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by split_ifs; exacts [rfl, zero_div _]
    refine pos_of_mulVec_pos hoff hpos' (ρ := fun y => (facMom₁ M κ h site c s y / facMom M κ h site c s).re) (fun x => ?_) x
    have h1 : ∑ y, M x y * (facMom₁ M κ h site c s y / facMom M κ h site c s).re =
        (∑ y, (M x y : ℂ) * (facMom₁ M κ h site c s y / facMom M κ h site c s)).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_ofReal_mul]
    rw [h1, hsys, Complex.add_re, Complex.re_sum]
    refine add_pos_of_pos_of_nonneg (hh x) (Finset.sum_nonneg fun j hj => ?_)
    split_ifs
    · rw [← inv_div, Complex.inv_re]
      exact div_nonneg (hstep j hj).2.le (Complex.normSq_nonneg _)
    · exact le_rfl

end Factors

end LeeYangCubic

open MeasureTheory Filter Topology FourierTransform
open scoped ComplexConjugate RealInnerProductSpace

namespace LeeYangCubic

/-! ### No zeros, from the sign of the derivatives -/

section Abstract

variable {ι : Type*} [Fintype ι]

/-- `∫ w(χ) exp (∑ h x φ x)` for a weight `w` of the spins, `φ = χ - i κ`. -/
noncomputable def srcZ (w : (ι → ℝ) → ℂ) (κ : ℝ) (h : ι → ℂ) : ℂ := ∫ χ, w χ * Complex.exp (src κ h χ)

/-- The same integral with the additional factor `φ x`. -/
noncomputable def srcZ₁ (w : (ι → ℝ) → ℂ) (κ : ℝ) (h : ι → ℂ) (x : ι) : ℂ :=
  ∫ χ, shift κ χ x * (w χ * Complex.exp (src κ h χ))

variable {w : (ι → ℝ) → ℂ} {C ε b : ℝ}

lemma src_add (κ : ℝ) (h v : ι → ℂ) (ζ : ℂ) (χ : ι → ℝ) :
    src κ (fun x => h x + ζ * v x) χ = src κ h χ + ζ * src κ v χ := by
  rw [src, src, src, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- A weight with a Gaussian bound keeps such a bound if a source is added. -/
lemma norm_mul_src_le (hC : 0 ≤ C) (hb : ∀ χ, ‖w χ‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ)) (κ : ℝ) (h : ι → ℂ)
    (χ : ι → ℝ) : ‖w χ * Complex.exp (src κ h χ)‖ ≤
      C * Real.exp ((∑ x, ‖h x‖) * |κ|) * Real.exp (-(ε * sq χ) + (b + ∑ x, ‖h x‖) * ab χ) := by
  have h1 : ‖Complex.exp (src κ h χ)‖ ≤ Real.exp ((∑ x, ‖h x‖) * ab χ + (∑ x, ‖h x‖) * |κ|) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (norm_src_le κ h χ))
  rw [norm_mul]
  refine (mul_le_mul (hb χ) h1 (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)).trans (le_of_eq ?_)
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf

lemma integrable_srcZ (hw : Continuous w) (hε : 0 < ε) (hC : 0 ≤ C)
    (hb : ∀ χ, ‖w χ‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ)) (κ : ℝ) (h : ι → ℂ) :
    Integrable fun χ => w χ * Complex.exp (src κ h χ) :=
  integrable_of_bound (hw.mul (Complex.continuous_exp.comp (continuous_src κ h))) hε (norm_mul_src_le hC hb κ h)

lemma integrable_srcZ₁ (hw : Continuous w) (hε : 0 < ε) (hC : 0 ≤ C)
    (hb : ∀ χ, ‖w χ‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ)) (κ : ℝ) (h : ι → ℂ) (x : ι) :
    Integrable fun χ => shift κ χ x * (w χ * Complex.exp (src κ h χ)) := by
  classical
  refine integrable_of_bound (((continuous_apply x).comp (continuous_shift κ)).mul
    (hw.mul (Complex.continuous_exp.comp (continuous_src κ h)))) hε (b := b + ∑ x, ‖h x‖ + 1)
    (C := Real.exp |κ| * (C * Real.exp ((∑ x, ‖h x‖) * |κ|))) fun χ => ?_
  rw [norm_mul]
  have h1 := norm_factor_le κ χ x 0
  rw [add_zero, norm_zero, add_zero] at h1
  refine (mul_le_mul h1 (norm_mul_src_le hC hb κ h χ) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [show -(ε * sq χ) + (b + ∑ x, ‖h x‖ + 1) * ab χ = (-(ε * sq χ) + (b + ∑ x, ‖h x‖) * ab χ) + ab χ by ring,
    Real.exp_add (_ + _) (ab χ)]
  ring

/-- The derivative along a complex line of fields. -/
lemma hasDerivAt_srcZ (hw : Continuous w) (hε : 0 < ε) (hC : 0 ≤ C)
    (hb : ∀ χ, ‖w χ‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ)) (κ : ℝ) (h v : ι → ℂ) (ζ₀ : ℂ) :
    HasDerivAt (fun ζ : ℂ => srcZ w κ fun x => h x + ζ * v x)
      (∑ x, v x * srcZ₁ w κ (fun x => h x + ζ₀ * v x) x) ζ₀ := by
  have h0 : ∀ (ζ : ℂ) (χ : ι → ℝ), w χ * Complex.exp (src κ (fun x => h x + ζ * v x) χ) =
      w χ * Complex.exp (src κ h χ) * Complex.exp (ζ * src κ v χ) := fun ζ χ => by
    rw [src_add, Complex.exp_add, mul_assoc]
  have hw1 : Continuous fun χ => w χ * Complex.exp (src κ h χ) := hw.mul (Complex.continuous_exp.comp (continuous_src κ h))
  have h1 := hasDerivAt_source hw1 hε (norm_mul_src_le hC hb κ h) κ v ζ₀
  have h2 : (fun ζ : ℂ => srcZ w κ fun x => h x + ζ * v x) =
      fun ζ : ℂ => ∫ χ, w χ * Complex.exp (src κ h χ) * Complex.exp (ζ * src κ v χ) := by
    ext ζ; rw [srcZ]; simp_rw [h0]
  rw [h2]
  refine h1.congr_deriv ?_
  have h3 : ∀ χ : ι → ℝ, w χ * Complex.exp (src κ h χ) * (src κ v χ * Complex.exp (ζ₀ * src κ v χ)) =
      ∑ x, v x * (shift κ χ x * (w χ * Complex.exp (src κ (fun x => h x + ζ₀ * v x) χ))) := fun χ => by
    have h4 : ∑ x, v x * (shift κ χ x * (w χ * Complex.exp (src κ (fun x => h x + ζ₀ * v x) χ))) =
        src κ v χ * (w χ * Complex.exp (src κ (fun x => h x + ζ₀ * v x) χ)) := by
      generalize w χ * Complex.exp (src κ (fun x => h x + ζ₀ * v x) χ) = a
      rw [src, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h4, h0]; ring
  simp_rw [h3]
  rw [integral_finsetSum _ fun x _ => (integrable_srcZ₁ hw hε hC hb κ _ x).const_mul _]
  exact Finset.sum_congr rfl fun x _ => by rw [integral_const_mul]; rfl

/-- The integral does not vanish for all imaginary changes of the fields (Fourier inversion). -/
lemma exists_srcZ_ne_zero (hw : Continuous w) (hw0 : ∃ χ, w χ ≠ 0) (hε : 0 < ε) (hC : 0 ≤ C)
    (hb : ∀ χ, ‖w χ‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ)) (κ : ℝ) (h : ι → ℂ) :
    ∃ t : ι → ℝ, srcZ w κ (fun x => h x + Complex.I * t x) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set f : EuclideanSpace ℝ ι → ℂ := fun y => w (WithLp.ofLp y) * Complex.exp (src κ h (WithLp.ofLp y)) with hf
  have hcont : Continuous fun χ : ι → ℝ => w χ * Complex.exp (src κ h χ) :=
    hw.mul (Complex.continuous_exp.comp (continuous_src κ h))
  have hmp := PiLp.volume_preserving_ofLp ι
  have hemb : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding
  have hf_cont : Continuous f := hcont.comp (PiLp.continuous_ofLp 2 _)
  have hf_int : Integrable f :=
    (hmp.integrable_comp hcont.aestronglyMeasurable).2 (integrable_srcZ hw hε hC hb κ h)
  have hF : 𝓕 f = 0 := by
    ext ξ
    rw [Real.fourier_eq', Pi.zero_apply]
    set t : ι → ℝ := fun x => -2 * Real.pi * ξ x with ht
    set G : (ι → ℝ) → ℂ := fun χ => Complex.exp (((-2 * Real.pi * ∑ x, χ x * ξ x : ℝ) : ℂ) * Complex.I) *
      (w χ * Complex.exp (src κ h χ)) with hG
    have h1 : ∀ y : EuclideanSpace ℝ ι, Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I) • f y =
        G (WithLp.ofLp y) := fun y => by
      have h2 : ⟪y, ξ⟫ = ∑ x, y x * ξ x := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun x _ => by simp [mul_comm]
      rw [hG, hf, h2, smul_eq_mul]
    have h3 : ∫ y : EuclideanSpace ℝ ι, G (WithLp.ofLp y) = ∫ χ : ι → ℝ, G χ := hmp.integral_comp hemb G
    simp_rw [h1]
    rw [h3]
    have h4 : ∀ χ, G χ = Complex.exp (-(κ * ∑ x, (t x : ℂ))) *
        (w χ * Complex.exp (src κ (fun x => h x + Complex.I * t x) χ)) := by
      intro χ
      rw [src_add κ h (fun x => (t x : ℂ)) Complex.I χ, hG]
      beta_reduce
      rw [Complex.exp_add, mul_left_comm (Complex.exp (-(κ * ∑ x, (t x : ℂ)))), mul_left_comm _ (Complex.exp (src κ h χ)),
        ← mul_assoc (w χ), ← Complex.exp_add, mul_comm]
      congr 2
      rw [src, ht]
      push_cast
      simp only [shift, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      linear_combination -(2 * (Real.pi : ℂ) * ξ x * κ) * Complex.I_sq
    simp_rw [h4]
    rw [integral_const_mul]
    have h5 := hcon t
    rw [srcZ] at h5
    rw [h5, mul_zero]
  have h1 := hf_cont.fourierInv_fourier_eq hf_int (by rw [hF]; exact integrable_zero _ _ _)
  rw [hF] at h1
  obtain ⟨χ₀, hχ₀⟩ := hw0
  have h2 := congrFun h1 (WithLp.toLp 2 χ₀)
  have h3 : (𝓕⁻ (0 : EuclideanSpace ℝ ι → ℂ)) (WithLp.toLp 2 χ₀) = 0 := by
    rw [Real.fourierInv_eq]; simp
  rw [h3, hf] at h2
  exact mul_ne_zero hχ₀ (Complex.exp_ne_zero _) h2.symm

/-- **Step 3 of the proof, for any weight.** The weight `w` is continuous, has a Gaussian bound, and does not vanish identically. If
`Re (∂Z/∂h x · conj Z) ≥ 0` for every `x` whenever all fields have positive real parts, then `Z ≠ 0` for such fields. -/
theorem srcZ_ne_zero (hw : Continuous w) (hw0 : ∃ χ, w χ ≠ 0) (hε : 0 < ε) (hC : 0 ≤ C)
    (hb : ∀ χ, ‖w χ‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ)) (κ : ℝ)
    (hsign : ∀ h : ι → ℂ, (∀ x, 0 < (h x).re) → ∀ x, 0 ≤ (srcZ₁ w κ h x * conj (srcZ w κ h)).re) {h : ι → ℂ}
    (hh : ∀ x, 0 < (h x).re) : srcZ w κ h ≠ 0 := by
  -- the modulus does not decrease if nonnegative numbers are added to the fields
  have hmono : ∀ h : ι → ℂ, (∀ x, 0 < (h x).re) → ∀ v : ι → ℝ, (∀ x, 0 ≤ v x) → ∀ t : ℝ, 0 ≤ t →
      Complex.normSq (srcZ w κ h) ≤ Complex.normSq (srcZ w κ fun x => h x + t * v x) := by
    intro h hh v hv t ht
    set F : ℝ → ℂ := fun t => srcZ w κ fun x => h x + (t : ℂ) * v x with hF
    have hd : ∀ t : ℝ, HasDerivAt F (∑ x, (v x : ℂ) * srcZ₁ w κ (fun x => h x + (t : ℂ) * v x) x) t := fun t =>
      (hasDerivAt_srcZ hw hε hC hb κ h (fun x => (v x : ℂ)) (t : ℂ)).comp_ofReal
    have hd2 : ∀ t : ℝ, HasDerivAt (fun t => Complex.normSq (F t))
        (2 * ((∑ x, (v x : ℂ) * srcZ₁ w κ (fun x => h x + (t : ℂ) * v x) x) * conj (F t)).re) t := fun t => by
      have h3 : HasDerivAt (fun t : ℝ => (F t).re) _ t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t)
      have h4 : HasDerivAt (fun t : ℝ => (F t).im) _ t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t)
      refine (((h3.mul h3).add (h4.mul h4)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · rw [Complex.normSq_apply]; rfl
      · simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
    have hm : MonotoneOn (fun t => Complex.normSq (F t)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (hd2 s).continuousAt.continuousWithinAt)
        (fun s _ => (hd2 s).differentiableAt.differentiableWithinAt) fun s hs' => ?_
      have hs0 : 0 ≤ s := interior_subset hs'
      rw [(hd2 s).deriv]
      refine mul_nonneg zero_le_two ?_
      rw [Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_nonneg fun x _ => ?_
      rw [mul_assoc, Complex.re_ofReal_mul]
      refine mul_nonneg (hv x) (hsign _ (fun y => ?_) x)
      rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact add_pos_of_pos_of_nonneg (hh y) (mul_nonneg hs0 (hv y))
    have h1 := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    beta_reduce at h1
    have h2 : F 0 = srcZ w κ h := by rw [hF]; simp
    rwa [h2] at h1
  -- a zero spreads to complex lines
  have hline : ∀ h : ι → ℂ, (∀ x, 0 < (h x).re) → srcZ w κ h = 0 → ∀ v : ι → ℝ, (∀ x, 0 ≤ v x) → ∀ ζ : ℂ,
      srcZ w κ (fun x => h x + ζ * v x) = 0 := by
    intro h hh h0 v hv ζ
    have h1 : AnalyticOnNhd ℂ (fun ζ : ℂ => srcZ w κ fun x => h x + ζ * v x) Set.univ := fun ζ _ =>
      (show Differentiable ℂ fun ζ : ℂ => srcZ w κ fun x => h x + ζ * v x from fun ζ =>
        (hasDerivAt_srcZ hw hε hC hb κ h (fun x => (v x : ℂ)) ζ).differentiableAt).analyticAt ζ
    refine h1.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0) ?_ (Set.mem_univ ζ)
    have h2 : Tendsto (fun s : ℝ => ((-s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : Continuous fun s : ℝ => ((-s : ℝ) : ℂ) := by fun_prop
        have h4 := h3.tendsto 0
        rw [neg_zero, Complex.ofReal_zero] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs' h4
        have hs0 : (0 : ℝ) < s := hs'
        have h5 : ((-s : ℝ) : ℂ) = 0 := h4
        have h6 : -s = 0 := by exact_mod_cast h5
        linarith
    refine h2.frequently (Eventually.frequently ?_)
    have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x, 0 < (h x).re - s * v x := by
      refine eventually_all.2 fun x => ?_
      have h4 : Continuous fun s : ℝ => (h x).re - s * v x := by fun_prop
      have h5 := (h4.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [zero_mul, sub_zero] at h5
      exact h5.eventually (lt_mem_nhds (hh x))
    filter_upwards [h3, self_mem_nhdsWithin] with s hs1 hs2
    have hs0 : (0 : ℝ) < s := hs2
    have h4 := hmono (fun x => h x + ((-s : ℝ) : ℂ) * v x) (fun x => by
      rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]; linarith [hs1 x]) v hv s hs0.le
    have h5 : (fun x => h x + ((-s : ℝ) : ℂ) * v x + (s : ℂ) * v x) = h := by
      ext x; push_cast; ring
    rw [h5, h0, map_zero] at h4
    exact Complex.normSq_eq_zero.1 (le_antisymm h4 (Complex.normSq_nonneg _))
  intro h0
  obtain ⟨t, ht⟩ := exists_srcZ_ne_zero hw hw0 hε hC hb κ h
  apply ht
  have h1 := hline h hh h0 (fun x => max (t x) 0) (fun x => le_max_right _ _) Complex.I
  have h2 := hline (fun x => h x + Complex.I * ((max (t x) 0 : ℝ) : ℂ)) (fun x => by
    rw [Complex.add_re, mul_comm, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]; exact hh x) h1
    (fun x => max (-t x) 0) (fun x => le_max_right _ _) (-Complex.I)
  rw [← h2]
  congr 1
  ext x
  have h3 : ((t x : ℝ) : ℂ) = ((max (t x) 0 : ℝ) : ℂ) - ((max (-t x) 0 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub]
    congr 1
    rcases le_total (t x) 0 with h4 | h4
    · rw [max_eq_right h4, max_eq_left (neg_nonneg.2 h4)]; ring
    · rw [max_eq_left h4, max_eq_right (neg_nonpos.2 h4)]; ring
  rw [h3]; ring

end Abstract

/-! ### Weights that are limits of polynomials times Gaussian functions -/

section LimitWeights

/-- The function `K ∏_{j < n} (φ + c j) exp (-d φ²/2 + e φ)`. -/
noncomputable def polyGauss (n : ℕ) (c : ℕ → ℂ) (K : ℂ) (d : ℝ) (e φ : ℂ) : ℂ :=
  K * (∏ j ∈ Finset.range n, (φ + c j)) * Complex.exp (-((d : ℂ) * φ ^ 2 / 2) + e * φ)

/-- **The class of single-site weights.** On the line `φ = χ - i κ` the weight `W` is the limit of functions
`K ∏ (φ + c j) exp (-d φ²/2 + e φ)` whose zeros `-c j` have nonpositive real parts, `Re c j ≥ 0`, with `Re e ≥ 0`. The functions are
dominated by the Gaussian function `C exp (-s χ²)`, and their own Gaussian factor decreases at least as fast, `d ≥ 2 s`. The number `s`
may be negative. -/
def LimitWeight (κ s : ℝ) (W : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (K : ℕ → ℂ) (d : ℕ → ℝ) (e : ℕ → ℂ) (C : ℝ),
    (∀ N j, 0 ≤ (c N j).re) ∧ (∀ N, 0 ≤ (e N).re) ∧
    (∀ᶠ N in atTop, K N ≠ 0 ∧ 2 * s ≤ d N ∧ ∀ χ : ℝ,
      ‖polyGauss (n N) (c N) (K N) (d N) (e N) ((χ : ℂ) - κ * Complex.I)‖ ≤ C * Real.exp (-(s * χ ^ 2))) ∧
    ∀ χ : ℝ, Tendsto (fun N => polyGauss (n N) (c N) (K N) (d N) (e N) ((χ : ℂ) - κ * Complex.I)) atTop
      (𝓝 (W ((χ : ℂ) - κ * Complex.I)))

lemma continuous_polyGauss (n : ℕ) (c : ℕ → ℂ) (K : ℂ) (d : ℝ) (e : ℂ) : Continuous (polyGauss n c K d e) := by
  unfold polyGauss
  refine (continuous_const.mul (continuous_finsetProd _ fun j _ => continuous_id.add continuous_const)).mul
    (Complex.continuous_exp.comp ?_)
  fun_prop

/-- The limit has the same Gaussian bound. -/
lemma LimitWeight.bound {κ s : ℝ} {W : ℂ → ℂ} (h : LimitWeight κ s W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ χ : ℝ, ‖W ((χ : ℂ) - κ * Complex.I)‖ ≤ C * Real.exp (-(s * χ ^ 2)) := by
  obtain ⟨n, c, K, d, e, C, -, -, h1, h2⟩ := h
  have h3 : ∀ χ : ℝ, ‖W ((χ : ℂ) - κ * Complex.I)‖ ≤ C * Real.exp (-(s * χ ^ 2)) := fun χ =>
    le_of_tendsto (h2 χ).norm (h1.mono fun N hN => hN.2.2 χ)
  refine ⟨C, ?_, h3⟩
  have h4 := (norm_nonneg _).trans (h3 0)
  exact nonneg_of_mul_nonneg_left h4 (Real.exp_pos _)

variable {ι : Type*} [Fintype ι]

/-- The weight of the spins without fields: `exp (-½ φ·Mφ) ∏ x, W x (φ x)`. -/
noncomputable def siteWeight (M : ι → ι → ℝ) (W : ι → ℂ → ℂ) (κ : ℝ) (χ : ι → ℝ) : ℂ :=
  gauss M 0 (shift κ χ) * ∏ x, W x (shift κ χ x)

lemma gauss_src (M : ι → ι → ℝ) (κ : ℝ) (h : ι → ℂ) (χ : ι → ℝ) :
    gauss M h (shift κ χ) = gauss M 0 (shift κ χ) * Complex.exp (src κ h χ) := by
  rw [gauss, gauss, ← Complex.exp_add, src]
  congr 1; simp

lemma norm_siteWeight_le {M : ι → ι → ℝ} {W : ι → ℂ → ℂ} {κ ε : ℝ} {s : ι → ℝ} {C : ι → ℝ}
    (hC : ∀ x, ∀ χ : ℝ, ‖W x ((χ : ℂ) - κ * Complex.I)‖ ≤ C x * Real.exp (-(s x * χ ^ 2)))
    (hs : ∀ χ : ι → ℝ, ε * sq χ ≤ quadR M χ + ∑ x, s x * χ x ^ 2) (hC0 : ∀ x, 0 ≤ C x) (χ : ι → ℝ) :
    ‖siteWeight M W κ χ‖ ≤ (Real.exp (κ ^ 2 * quadR M 1) * ∏ x, C x) * Real.exp (-(ε * sq χ) + 0 * ab χ) := by
  have h1 : ‖gauss M 0 (shift κ χ)‖ = Real.exp (κ ^ 2 * quadR M 1) * Real.exp (-quadR M χ) := by
    rw [norm_gauss, ← Real.exp_add]; congr 1; simp; ring
  have h2 : ∏ x, ‖W x (shift κ χ x)‖ ≤ (∏ x, C x) * Real.exp (-∑ x, s x * χ x ^ 2) := by
    refine (Finset.prod_le_prod₀ (fun x _ => norm_nonneg _) fun x _ => hC x (χ x)).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [siteWeight, norm_mul, norm_prod, h1]
  have hP : 0 ≤ ∏ x, C x := Finset.prod_nonneg fun x _ => hC0 x
  calc Real.exp (κ ^ 2 * quadR M 1) * Real.exp (-quadR M χ) * ∏ x, ‖W x (shift κ χ x)‖
      ≤ Real.exp (κ ^ 2 * quadR M 1) * Real.exp (-quadR M χ) * ((∏ x, C x) * Real.exp (-∑ x, s x * χ x ^ 2)) := by gcongr
    _ = (Real.exp (κ ^ 2 * quadR M 1) * ∏ x, C x) * Real.exp (-quadR M χ + -∑ x, s x * χ x ^ 2) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hs χ])) (by positivity)

/-- **The sign of every single derivative for limit weights.** -/
theorem re_mul_conj_nonneg_weights {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (hoff : ∀ x y, x ≠ y → M x y ≤ 0)
    {W : ι → ℂ → ℂ} {κ ε : ℝ} {s : ι → ℝ} (hW : ∀ x, LimitWeight κ (s x) (W x)) (hε : 0 < ε)
    (hs : ∀ χ : ι → ℝ, ε * sq χ ≤ quadR M χ + ∑ x, s x * χ x ^ 2) {h : ι → ℂ} (hh : ∀ x, 0 < (h x).re) (x : ι) :
    0 ≤ (srcZ₁ (siteWeight M W κ) κ h x * conj (srcZ (siteWeight M W κ) κ h)).re := by
  classical
  choose n c K d e C hc he hev hlim using hW
  have hev' : ∀ᶠ N in atTop, ∀ x, K x N ≠ 0 ∧ 2 * s x ≤ d x N ∧ ∀ χ : ℝ,
      ‖polyGauss (n x N) (c x N) (K x N) (d x N) (e x N) ((χ : ℂ) - κ * Complex.I)‖ ≤ C x * Real.exp (-(s x * χ ^ 2)) :=
    eventually_all.2 hev
  have hC0 : ∀ x, 0 ≤ C x := fun x => by
    obtain ⟨N, hN⟩ := (hev x).exists
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hN.2.2 0)) (Real.exp_pos _)
  -- the approximating weights
  set V : ℕ → ι → ℂ → ℂ := fun N x => polyGauss (n x N) (c x N) (K x N) (d x N) (e x N) with hV
  set A : ℝ := Real.exp (κ ^ 2 * quadR M 1) * ∏ x, C x with hA
  have hA0 : 0 ≤ A := mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => hC0 x)
  have hbound : ∀ᶠ N in atTop, ∀ χ, ‖siteWeight M (V N) κ χ‖ ≤ A * Real.exp (-(ε * sq χ) + 0 * ab χ) :=
    hev'.mono fun N hN χ => norm_siteWeight_le (fun x => (hN x).2.2) hs hC0 χ
  have hcont : ∀ N, Continuous (siteWeight M (V N) κ) := fun N =>
    (continuous_gauss M 0 κ).mul (continuous_finsetProd _ fun x _ =>
      (continuous_polyGauss _ _ _ _ _).comp ((continuous_apply x).comp (continuous_shift κ)))
  have hpt : ∀ χ, Tendsto (fun N => siteWeight M (V N) κ χ) atTop (𝓝 (siteWeight M W κ χ)) := fun χ =>
    Tendsto.const_mul _ (tendsto_finsetProd _ fun x _ => hlim x (χ x))
  -- the two limits
  have hlim0 : Tendsto (fun N => srcZ (siteWeight M (V N) κ) κ h) atTop (𝓝 (srcZ (siteWeight M W κ) κ h)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun χ => A * Real.exp ((∑ x, ‖h x‖) * |κ|) * Real.exp (-(ε * sq χ) + (0 + ∑ x, ‖h x‖) * ab χ))
      (Eventually.of_forall fun N => ((hcont N).mul (Complex.continuous_exp.comp (continuous_src κ h))).aestronglyMeasurable)
      (hbound.mono fun N hN => Eventually.of_forall fun χ => norm_mul_src_le hA0 hN κ h χ)
      ((integrable_dom hε _).const_mul _) (Eventually.of_forall fun χ => (hpt χ).mul_const _)
  have hlim1 : Tendsto (fun N => srcZ₁ (siteWeight M (V N) κ) κ h x) atTop (𝓝 (srcZ₁ (siteWeight M W κ) κ h x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun χ => Real.exp |κ| * (A * Real.exp ((∑ x, ‖h x‖) * |κ|)) * Real.exp (-(ε * sq χ) + (0 + ∑ x, ‖h x‖ + 1) * ab χ))
      (Eventually.of_forall fun N => (((continuous_apply x).comp (continuous_shift κ)).mul
        ((hcont N).mul (Complex.continuous_exp.comp (continuous_src κ h)))).aestronglyMeasurable)
      (hbound.mono fun N hN => Eventually.of_forall fun χ => ?_)
      ((integrable_dom hε _).const_mul _) (Eventually.of_forall fun χ => ((hpt χ).mul_const _).const_mul _)
    rw [norm_mul]
    have h1 := norm_factor_le κ χ x 0
    rw [add_zero, norm_zero, add_zero] at h1
    refine (mul_le_mul h1 (norm_mul_src_le hA0 hN κ h χ) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show -(ε * sq χ) + (0 + ∑ x, ‖h x‖ + 1) * ab χ = (-(ε * sq χ) + (0 + ∑ x, ‖h x‖) * ab χ) + ab χ by ring,
      Real.exp_add (_ + _) (ab χ)]
    ring
  -- the sign for finite `N`
  have hlim2 := (Complex.continuous_re.tendsto _).comp (hlim1.mul ((Complex.continuous_conj.tendsto _).comp hlim0))
  refine ge_of_tendsto hlim2 ?_
  filter_upwards [hev'] with N hN
  set M' := addDiag M fun x => d x N with hM'
  set h' : ι → ℂ := fun x => h x + e x N with hh'
  set S : Finset (Σ _ : ι, ℕ) := Finset.univ.sigma fun x => Finset.range (n x N) with hS
  set site : (Σ _ : ι, ℕ) → ι := fun p => p.1 with hsite
  set cc : (Σ _ : ι, ℕ) → ℂ := fun p => c p.1 N p.2 with hcc
  set KK : ℂ := ∏ x, K x N with hKK
  have hid : ∀ χ, siteWeight M (V N) κ χ * Complex.exp (src κ h χ) = KK * facInt M' κ h' site cc S χ := by
    intro χ
    have h1 : ∏ x, V N x (shift κ χ x) = KK * (∏ p ∈ S, (shift κ χ (site p) + cc p)) *
        Complex.exp (∑ x, (-((d x N : ℂ) * shift κ χ x ^ 2 / 2) + e x N * shift κ χ x)) := by
      rw [hS, Finset.prod_sigma, hKK, Complex.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x _ => rfl
    have h2 : gauss M' h' (shift κ χ) = gauss M 0 (shift κ χ) * Complex.exp (src κ h χ) *
        Complex.exp (∑ x, (-((d x N : ℂ) * shift κ χ x ^ 2 / 2) + e x N * shift κ χ x)) := by
      rw [← gauss_src, gauss, gauss, ← Complex.exp_add]
      congr 1
      rw [quad_addDiag, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have h3 : ∑ x, h' x * shift κ χ x = ∑ x, h x * shift κ χ x + ∑ x, e x N * shift κ χ x := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by rw [hh']; ring
      rw [h3]; ring
    rw [siteWeight, h1, facInt, h2]; ring
  have hM's : ∀ x y, M' x y = M' y x := fun x y => by
    rw [hM', addDiag, addDiag, hM x y]
    by_cases hxy : x = y
    · rw [hxy]
    · have hyx : ¬ y = x := fun h => hxy h.symm
      simp only [hxy, hyx, ite_false]
  have hoff' : ∀ x y, x ≠ y → M' x y ≤ 0 := fun x y hxy => by
    rw [hM', addDiag]; simp only [hxy, ite_false, add_zero]; exact hoff x y hxy
  have hpos' : ∀ χ, ε * sq χ ≤ quadR M' χ := fun χ => by
    rw [hM', quadR_addDiag]
    refine (hs χ).trans (add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_))
    have h1 := mul_le_mul_of_nonneg_right (hN x).2.1 (sq_nonneg (χ x))
    linarith
  obtain ⟨h1, h2⟩ := facMom_ne_zero_and_pos hM's hoff' hε hpos' κ (h := h') (fun x => by
    rw [hh']; beta_reduce; rw [Complex.add_re]; exact add_pos_of_pos_of_nonneg (hh x) (he x N)) site (c := cc)
    (fun p => hc p.1 N p.2) S
  have h3 : srcZ (siteWeight M (V N) κ) κ h = KK * facMom M' κ h' site cc S := by
    rw [srcZ, facMom, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hid)
  have h4 : srcZ₁ (siteWeight M (V N) κ) κ h x = KK * facMom₁ M' κ h' site cc S x := by
    rw [srcZ₁, facMom₁, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun χ => by beta_reduce; rw [hid]; ring)
  rw [Function.comp_apply, Function.comp_apply, h3, h4]
  have h6 : KK * facMom₁ M' κ h' site cc S x * conj (KK * facMom M' κ h' site cc S) =
      ((Complex.normSq (KK * facMom M' κ h' site cc S) : ℝ) : ℂ) * (facMom₁ M' κ h' site cc S x / facMom M' κ h' site cc S) := by
    rw [← Complex.mul_conj]; field_simp
  rw [h6, Complex.re_ofReal_mul]
  exact mul_nonneg (Complex.normSq_nonneg _) (h2 x).le

/-- **The theorem of Lee and Yang for limit weights.** Spins on a finite set of sites interact through `½ φ·Mφ` with a symmetric matrix
`M` whose off-diagonal elements are not positive. The single-site weight `W x` is, on the line `ℝ - i κ`, a limit of polynomials with
zeros `-c`, `Re c ≥ 0`, times Gaussian functions, dominated by `C exp (-s x χ²)`; it is continuous there and does not vanish
identically. The numbers `s x` make the form `½ χ·Mχ + ∑ s x (χ x)²` positive definite. If all fields have positive real parts, then the
partition function is not zero, and `Re ∂ log Z/∂h x ≥ 0` for **every single** `x`. -/
theorem lee_yang_weights {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (hoff : ∀ x y, x ≠ y → M x y ≤ 0)
    {W : ι → ℂ → ℂ} {κ ε : ℝ} {s : ι → ℝ} (hW : ∀ x, LimitWeight κ (s x) (W x))
    (hcont : ∀ x, Continuous fun χ : ℝ => W x ((χ : ℂ) - κ * Complex.I))
    (hne : ∀ x, ∃ χ : ℝ, W x ((χ : ℂ) - κ * Complex.I) ≠ 0) (hε : 0 < ε)
    (hs : ∀ χ : ι → ℝ, ε * sq χ ≤ quadR M χ + ∑ x, s x * χ x ^ 2) {h : ι → ℂ} (hh : ∀ x, 0 < (h x).re) :
    srcZ (siteWeight M W κ) κ h ≠ 0 ∧
      ∀ x, 0 ≤ (srcZ₁ (siteWeight M W κ) κ h x / srcZ (siteWeight M W κ) κ h).re := by
  choose C hC0 hC using fun x => (hW x).bound
  have hw : Continuous (siteWeight M W κ) :=
    (continuous_gauss M 0 κ).mul (continuous_finsetProd _ fun x _ => (hcont x).comp (continuous_apply x))
  have hw0 : ∃ χ, siteWeight M W κ χ ≠ 0 := by
    choose χ₀ hχ₀ using hne
    exact ⟨χ₀, mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.2 fun x _ => hχ₀ x)⟩
  have hb := norm_siteWeight_le hC hs hC0
  have hA0 : 0 ≤ Real.exp (κ ^ 2 * quadR M 1) * ∏ x, C x :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => hC0 x)
  have hsign := fun (h : ι → ℂ) (hh : ∀ x, 0 < (h x).re) => re_mul_conj_nonneg_weights hM hoff hW hε hs hh
  refine ⟨srcZ_ne_zero hw hw0 hε hA0 hb κ hsign hh, fun x => ?_⟩
  have h2 : srcZ₁ (siteWeight M W κ) κ h x / srcZ (siteWeight M W κ) κ h =
      (((Complex.normSq (srcZ (siteWeight M W κ) κ h))⁻¹ : ℝ) : ℂ) *
        (srcZ₁ (siteWeight M W κ) κ h x * conj (srcZ (siteWeight M W κ) κ h)) := by
    rw [div_eq_mul_inv, Complex.inv_def]; ring
  rw [h2, Complex.re_ofReal_mul]
  exact mul_nonneg (inv_nonneg.2 (Complex.normSq_nonneg _)) (hsign h hh x)

end LimitWeights


/-! ### Examples of limit weights -/

section Examples

lemma polyGauss_mul (n₁ n₂ : ℕ) (c₁ c₂ : ℕ → ℂ) (K₁ K₂ : ℂ) (d₁ d₂ : ℝ) (e₁ e₂ φ : ℂ) :
    polyGauss n₁ c₁ K₁ d₁ e₁ φ * polyGauss n₂ c₂ K₂ d₂ e₂ φ =
      polyGauss (n₁ + n₂) (fun j => if j < n₁ then c₁ j else c₂ (j - n₁)) (K₁ * K₂) (d₁ + d₂) (e₁ + e₂) φ := by
  rw [polyGauss, polyGauss, polyGauss, Finset.prod_range_add]
  have h1 : ∏ j ∈ Finset.range n₁, (φ + if j < n₁ then c₁ j else c₂ (j - n₁)) = ∏ j ∈ Finset.range n₁, (φ + c₁ j) :=
    Finset.prod_congr rfl fun j hj => by simp only [Finset.mem_range.1 hj, ite_true]
  have h2 : ∏ j ∈ Finset.range n₂, (φ + if n₁ + j < n₁ then c₁ (n₁ + j) else c₂ (n₁ + j - n₁)) =
      ∏ j ∈ Finset.range n₂, (φ + c₂ j) := Finset.prod_congr rfl fun j _ => by
    have h3 : ¬ n₁ + j < n₁ := by omega
    simp only [h3, ite_false, Nat.add_sub_cancel_left]
  have h4 : Complex.exp (-(((d₁ + d₂ : ℝ) : ℂ) * φ ^ 2 / 2) + (e₁ + e₂) * φ) =
      Complex.exp (-((d₁ : ℂ) * φ ^ 2 / 2) + e₁ * φ) * Complex.exp (-((d₂ : ℂ) * φ ^ 2 / 2) + e₂ * φ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, h2, h4]; ring

/-- **The class is closed under products.** -/
theorem LimitWeight.mul {κ s₁ s₂ : ℝ} {W₁ W₂ : ℂ → ℂ} (h₁ : LimitWeight κ s₁ W₁) (h₂ : LimitWeight κ s₂ W₂) :
    LimitWeight κ (s₁ + s₂) fun φ => W₁ φ * W₂ φ := by
  obtain ⟨n₁, c₁, K₁, d₁, e₁, C₁, hc₁, he₁, hev₁, hlim₁⟩ := h₁
  obtain ⟨n₂, c₂, K₂, d₂, e₂, C₂, hc₂, he₂, hev₂, hlim₂⟩ := h₂
  refine ⟨fun N => n₁ N + n₂ N, fun N j => if j < n₁ N then c₁ N j else c₂ N (j - n₁ N), fun N => K₁ N * K₂ N,
    fun N => d₁ N + d₂ N, fun N => e₁ N + e₂ N, C₁ * C₂, fun N j => ?_, fun N => ?_, ?_, fun χ => ?_⟩
  · beta_reduce; split_ifs; exacts [hc₁ N j, hc₂ N _]
  · rw [Complex.add_re]; exact add_nonneg (he₁ N) (he₂ N)
  · filter_upwards [hev₁, hev₂] with N hN₁ hN₂
    refine ⟨mul_ne_zero hN₁.1 hN₂.1, by linarith [hN₁.2.1, hN₂.2.1], fun χ => ?_⟩
    rw [← polyGauss_mul, norm_mul]
    have h1 : 0 ≤ C₁ * Real.exp (-(s₁ * χ ^ 2)) := (norm_nonneg _).trans (hN₁.2.2 χ)
    refine (mul_le_mul (hN₁.2.2 χ) (hN₂.2.2 χ) (norm_nonneg _) h1).trans (le_of_eq ?_)
    rw [show -((s₁ + s₂) * χ ^ 2) = -(s₁ * χ ^ 2) + -(s₂ * χ ^ 2) by ring, Real.exp_add]; ring
  · refine ((hlim₁ χ).mul (hlim₂ χ)).congr fun N => ?_
    rw [polyGauss_mul]

/-- Gaussian weights `exp (-b φ²)` with any real `b`. -/
theorem limitWeight_gaussian (κ b : ℝ) : LimitWeight κ b fun φ => Complex.exp (-((b : ℂ) * φ ^ 2)) := by
  have h1 : ∀ φ : ℂ, polyGauss 0 (fun _ => 0) 1 (2 * b) 0 φ = Complex.exp (-((b : ℂ) * φ ^ 2)) := fun φ => by
    rw [polyGauss, Finset.prod_range_zero, one_mul, one_mul]
    congr 1; push_cast; ring
  refine ⟨fun _ => 0, fun _ _ => 0, fun _ => 1, fun _ => 2 * b, fun _ => 0, Real.exp (b * κ ^ 2), fun _ _ => le_rfl,
    fun _ => le_rfl, Eventually.of_forall fun N => ⟨one_ne_zero, le_rfl, fun χ => ?_⟩, fun χ => ?_⟩
  · rw [h1, Complex.norm_exp, ← Real.exp_add]
    refine le_of_eq (congrArg Real.exp ?_)
    have h2 : (b : ℂ) * ((χ : ℂ) - κ * Complex.I) ^ 2 =
        ((b * (χ ^ 2 - κ ^ 2) : ℝ) : ℂ) + ((-(2 * b * χ * κ) : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination ((b : ℂ) * κ ^ 2) * Complex.I_sq
    rw [h2, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; ring
  · exact tendsto_const_nhds.congr fun N => (h1 _).symm

/-- **The cubic weight** `exp (-i g φ³)`, `g > 0`, on the line `ℝ - i κ`, `κ ≥ 0`: dominated by `C exp (-s χ²)` for every
`s < 3 g κ`. -/
theorem limitWeight_cubic {g κ : ℝ} (hg : 0 < g) (hκ : 0 ≤ κ) {η : ℝ} (hη : 0 < η) :
    LimitWeight κ (3 * g * κ - η) fun φ => Complex.exp (-(Complex.I * g * φ ^ 3)) := by
  have h1 : ∀ N : ℕ, 0 < N → ∀ φ : ℂ, polyGauss N (fun _ => -(Complex.I / del g N)) ((Complex.I * del g N) ^ N)
      (N * del g N ^ 2) (-(Complex.I * N * del g N)) φ = wt g N φ := by
    intro N hN φ
    have hδ : (del g N : ℂ) ≠ 0 := by exact_mod_cast (del_pos hg hN).ne'
    rw [polyGauss, wt, Finset.prod_const, Finset.card_range, ← mul_pow]
    congr 2
    · field_simp; linear_combination -Complex.I_sq
    · push_cast; ring
  refine ⟨fun N => N, fun N _ => -(Complex.I / del g N), fun N => (Complex.I * del g N) ^ N, fun N => N * del g N ^ 2,
    fun N => -(Complex.I * N * del g N), Real.exp (g * κ ^ 3), fun N j => ?_, fun N => ?_, ?_, fun χ => ?_⟩
  · beta_reduce; rw [Complex.neg_re, Complex.div_ofReal_re]; simp
  · rw [Complex.neg_re]; simp
  · have h2 : ∀ᶠ N : ℕ in atTop, 9 / 2 * g * κ ^ 2 * del g N ≤ η := by
      have h3 := (tendsto_del g).const_mul (9 / 2 * g * κ ^ 2)
      rw [mul_zero] at h3
      exact h3.eventually (ge_mem_nhds hη)
    filter_upwards [h2, (tendsto_diag hg).eventually_ge_atTop (2 * (3 * g * κ - η)), eventually_gt_atTop 0] with N hN1 hN2 hN
    have hδ : (del g N : ℂ) ≠ 0 := by exact_mod_cast (del_pos hg hN).ne'
    refine ⟨pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero hδ), hN2, fun χ => ?_⟩
    rw [h1 N hN]
    refine (norm_wt_le hg hκ hN χ).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_right hN1 (sq_nonneg χ)
    nlinarith
  · refine (tendsto_wt hg _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (h1 N hN _).symm

end Examples

/-! ### The quartic weight -/

section Quartic

/-- `θ = (2 a/N)^(1/4)`, so that `N θ⁴ = 2 a`. -/
noncomputable def thq (a : ℝ) (N : ℕ) : ℝ := (2 * a / N) ^ (1 / 4 : ℝ)

lemma thq_pos {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N) : 0 < thq a N := Real.rpow_pos_of_pos (by positivity) _

lemma thq_pow {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N) : N * thq a N ^ 4 = 2 * a := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [thq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  field_simp

lemma tendsto_thq (a : ℝ) : Tendsto (thq a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => 2 * a / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 := h1.rpow_const (p := (1 / 4 : ℝ)) (Or.inr (by norm_num))
  rwa [Real.zero_rpow (by norm_num)] at h2

/-- The function `(1 + θ² φ²)^N exp (-N θ² φ²)`: a polynomial with two zeros `± i/θ` of high order on the imaginary axis, times a
Gaussian function. -/
noncomputable def qwt (a : ℝ) (N : ℕ) (φ : ℂ) : ℂ :=
  (1 + (thq a N : ℂ) ^ 2 * φ ^ 2) ^ N * Complex.exp (-(N * (thq a N : ℂ) ^ 2 * φ ^ 2))

/-- `1 + u ≤ exp (u - u²/(2 (1 + |u|)))` for `u > -1`. -/
lemma one_add_le_exp_sub {u : ℝ} (hu : -1 < u) : 1 + u ≤ Real.exp (u - u ^ 2 / (2 * (1 + |u|))) := by
  have h1u : 0 < 1 + u := by linarith
  rw [← Real.log_le_iff_le_exp h1u]
  rcases le_total 0 u with h0 | h0
  · rw [abs_of_nonneg h0]
    have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x : ℝ => x - x ^ 2 / (2 * (1 + x)) - Real.log (1 + x))
        (x ^ 2 / (2 * (1 + x) ^ 2)) x := fun x hx => by
      have h2 : (1 : ℝ) + x ≠ 0 := by positivity
      have h3 : (2 : ℝ) * (1 + x) ≠ 0 := by positivity
      have h4 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div (((hasDerivAt_id x).const_add 1).const_mul 2) h3)).sub
        (((hasDerivAt_id x).const_add 1).log h2)
      refine h4.congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    have h1 : MonotoneOn (fun x : ℝ => x - x ^ 2 / (2 * (1 + x)) - Real.log (1 + x)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx' : 0 ≤ x := interior_subset hx
      rw [(hd x hx').deriv]; positivity
    have h2 := h1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h0) h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero, Real.log_one] at h2
    linarith
  · have hd : ∀ x : ℝ, -1 < x → HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 - Real.log (1 + x)) (-(x ^ 2 / (1 + x))) x := fun x hx => by
      have h2 : (1 : ℝ) + x ≠ 0 := by linarith
      have h4 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).sub (((hasDerivAt_id x).const_add 1).log h2)
      refine h4.congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    have h1 : AntitoneOn (fun x : ℝ => x - x ^ 2 / 2 - Real.log (1 + x)) (Set.Icc u 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u 0)
        (fun x hx => (hd x (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (hu.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx' : -1 < x := hu.trans_le (interior_subset hx).1
      rw [(hd x hx').deriv]
      have : 0 < 1 + x := by linarith
      exact neg_nonpos.2 (by positivity)
    have h2 := h1 (Set.left_mem_Icc.2 h0) (Set.right_mem_Icc.2 h0) h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero, Real.log_one] at h2
    have h3 : u ^ 2 / (2 * (1 + |u|)) ≤ u ^ 2 / 2 := by
      have := abs_nonneg u
      gcongr; linarith
    linarith

/-- The modulus of the approximating weight on the line `φ = χ - i κ`, if `θ² κ² ≤ 1/2`. -/
lemma norm_qwt_le {a : ℝ} (ha : 0 < a) (κ : ℝ) {N : ℕ} (hN : 0 < N) (hκ : thq a N ^ 2 * κ ^ 2 ≤ 1 / 2) (χ : ℝ) :
    ‖qwt a N ((χ : ℂ) - κ * Complex.I)‖ ≤
      Real.exp (-(a * (χ ^ 2 - κ ^ 2) ^ 2 / (3 / 2 + thq a N ^ 2 * χ ^ 2)) + 16 * a * κ ^ 2 * χ ^ 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hθ4 := thq_pow ha hN
  set θ := thq a N with hθ
  set u : ℝ := θ ^ 2 * (χ ^ 2 - κ ^ 2) with hu
  set q : ℝ := 4 * θ ^ 4 * χ ^ 2 * κ ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hu1 : -(1 / 2) ≤ u := by rw [hu]; nlinarith [mul_nonneg (sq_nonneg θ) (sq_nonneg χ)]
  have hv : 0 < 1 + u := by linarith
  -- the polynomial factor
  have h1 : 1 + (θ : ℂ) ^ 2 * ((χ : ℂ) - κ * Complex.I) ^ 2 =
      ((1 + u : ℝ) : ℂ) + ((-(2 * θ ^ 2 * χ * κ) : ℝ) : ℂ) * Complex.I := by
    rw [hu]; push_cast; linear_combination ((θ : ℂ) ^ 2 * κ ^ 2) * Complex.I_sq
  have h2 : ‖1 + (θ : ℂ) ^ 2 * ((χ : ℂ) - κ * Complex.I) ^ 2‖ ≤ Real.exp (u - u ^ 2 / (2 * (1 + |u|)) + 2 * q) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I, ← Real.exp_nat_mul]
    have h3 : (1 + u) ^ 2 + (-(2 * θ ^ 2 * χ * κ)) ^ 2 = (1 + u) ^ 2 * (q / (1 + u) ^ 2 + 1) := by
      rw [hq]; field_simp; ring
    have h4 : q / (1 + u) ^ 2 ≤ 4 * q := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / 4 ≤ (1 + u) ^ 2 := by nlinarith
      nlinarith
    have h5 : ((2 : ℕ) : ℝ) * (u - u ^ 2 / (2 * (1 + |u|)) + 2 * q) =
        ((2 : ℕ) : ℝ) * (u - u ^ 2 / (2 * (1 + |u|))) + 4 * q := by push_cast; ring
    rw [h3, h5, Real.exp_add, Real.exp_nat_mul]
    refine mul_le_mul (pow_le_pow_left₀ hv.le (one_add_le_exp_sub (by linarith)) 2) ?_ (by positivity) (by positivity)
    exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 h4)
  -- the Gaussian factor
  have h6 : (-(N * (θ : ℂ) ^ 2 * ((χ : ℂ) - κ * Complex.I) ^ 2)).re = -(N * u) := by
    have h7 : N * (θ : ℂ) ^ 2 * ((χ : ℂ) - κ * Complex.I) ^ 2 =
        ((N * u : ℝ) : ℂ) + ((-(2 * N * θ ^ 2 * χ * κ) : ℝ) : ℂ) * Complex.I := by
      rw [hu]; push_cast; linear_combination ((N : ℂ) * (θ : ℂ) ^ 2 * κ ^ 2) * Complex.I_sq
    rw [h7, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; ring
  rw [qwt, norm_mul, norm_pow, Complex.norm_exp, h6]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 N) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h8 : N * (2 * q) = 16 * a * κ ^ 2 * χ ^ 2 := by
    have : N * (2 * q) = 8 * (N * θ ^ 4) * χ ^ 2 * κ ^ 2 := by rw [hq]; ring
    rw [this, hθ4]; ring
  have h9 : N * (u ^ 2 / (2 * (1 + |u|))) = a * (χ ^ 2 - κ ^ 2) ^ 2 / (1 + |u|) := by
    have h10 : N * u ^ 2 = 2 * a * (χ ^ 2 - κ ^ 2) ^ 2 := by
      have : N * u ^ 2 = N * θ ^ 4 * (χ ^ 2 - κ ^ 2) ^ 2 := by rw [hu]; ring
      rw [this, hθ4]
    have h11 : 0 < 1 + |u| := by have := abs_nonneg u; linarith
    rw [mul_div_assoc', h10]; field_simp
  have h12 : |u| ≤ 1 / 2 + θ ^ 2 * χ ^ 2 := by
    rw [abs_le, hu]; constructor <;> nlinarith [mul_nonneg (sq_nonneg θ) (sq_nonneg χ), mul_nonneg (sq_nonneg θ) (sq_nonneg κ)]
  have h13 : a * (χ ^ 2 - κ ^ 2) ^ 2 / (3 / 2 + θ ^ 2 * χ ^ 2) ≤ a * (χ ^ 2 - κ ^ 2) ^ 2 / (1 + |u|) := by
    have h14 : 0 < 1 + |u| := by have := abs_nonneg u; linarith
    exact div_le_div_of_nonneg_left (by positivity) h14 (by linarith)
  rw [← h9] at h13
  have h15 : N * (u - u ^ 2 / (2 * (1 + |u|)) + 2 * q) + -(N * u) = -(N * (u ^ 2 / (2 * (1 + |u|)))) + N * (2 * q) := by ring
  rw [h15, h8]; linarith

/-- The limit of the weights is the quartic weight. -/
lemma tendsto_qwt {a : ℝ} (ha : 0 < a) (φ : ℂ) : Tendsto (fun N => qwt a N φ) atTop (𝓝 (Complex.exp (-((a : ℂ) * φ ^ 4)))) := by
  set w : ℕ → ℂ := fun N => (thq a N : ℂ) ^ 2 * φ ^ 2 with hw
  set r : ℕ → ℂ := fun N => Complex.log (1 + w N) - (w N - w N ^ 2 / 2) with hr
  have hn : ∀ N, ‖w N‖ = thq a N ^ 2 * ‖φ‖ ^ 2 := fun N => by
    rw [hw]; beta_reduce
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hlim : Tendsto (fun N => thq a N ^ 2 * ‖φ‖ ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_thq a).pow 2).mul_const (‖φ‖ ^ 2)
    rwa [zero_pow two_ne_zero, zero_mul] at this
  have hsmall : ∀ᶠ N in atTop, ‖w N‖ ≤ 1 / 2 := by
    filter_upwards [hlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with N hN
    rw [hn]; exact hN
  have h1 : ∀ᶠ N in atTop, qwt a N φ = Complex.exp (-((a : ℂ) * φ ^ 4) + N * r N) := by
    filter_upwards [hsmall, eventually_gt_atTop 0] with N hN hN0
    have h2 : 1 + w N ≠ 0 := fun h => by
      have h3 : w N = -1 := by linear_combination h
      rw [h3, norm_neg, norm_one] at hN; norm_num at hN
    have h4 : (N : ℂ) * (thq a N : ℂ) ^ 4 = 2 * a := by exact_mod_cast thq_pow ha hN0
    have h5 : qwt a N φ = (1 + w N) ^ N * Complex.exp (-(N * w N)) := by
      rw [qwt, hw]; beta_reduce; congr 2; ring
    rw [h5]
    nth_rw 1 [← Complex.exp_log h2]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [hr, hw]; beta_reduce
    linear_combination -(φ ^ 4 / 2) * h4
  have h2 : Tendsto (fun N : ℕ => (N : ℂ) * r N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun N => 2 * a * ‖φ‖ ^ 6 * thq a N ^ 2) atTop (𝓝 0) := by
      have := ((tendsto_thq a).pow 2).const_mul (2 * a * ‖φ‖ ^ 6)
      rwa [zero_pow two_ne_zero, mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ h3
    filter_upwards [hsmall, eventually_gt_atTop 0] with N hN hN0
    have h4 : ‖r N‖ ≤ ‖w N‖ ^ 3 := by
      have h5 := Complex.norm_log_sub_logTaylor_le 2 (z := w N) (by linarith)
      have h6 : Complex.logTaylor (2 + 1) (w N) = w N - w N ^ 2 / 2 := by
        simp [Complex.logTaylor, Finset.sum_range_succ]; ring
      rw [h6] at h5
      refine h5.trans ?_
      have h7 : (1 - ‖w N‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h8 : 0 ≤ ‖w N‖ ^ 3 := by positivity
      rw [div_le_iff₀ (by norm_num)]
      have h9 : ‖w N‖ ^ (2 + 1) * (1 - ‖w N‖)⁻¹ ≤ ‖w N‖ ^ (2 + 1) * 2 := by gcongr
      norm_num at h9 ⊢
      linarith
    rw [norm_mul, Complex.norm_natCast]
    calc (N : ℝ) * ‖r N‖ ≤ N * (thq a N ^ 2 * ‖φ‖ ^ 2) ^ 3 := by
          gcongr; rw [← hn]; exact h4
      _ = (N * thq a N ^ 4) * ‖φ‖ ^ 6 * thq a N ^ 2 := by ring
      _ = _ := by rw [thq_pow ha hN0]
  have h3 : Tendsto (fun N : ℕ => Complex.exp (-((a : ℂ) * φ ^ 4) + N * r N)) atTop
      (𝓝 (Complex.exp (-((a : ℂ) * φ ^ 4) + 0))) :=
    (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.add h2)
  rw [add_zero] at h3
  exact h3.congr' (h1.mono fun N hN => hN.symm)

/-- **The quartic weight** `exp (-a φ⁴)`, `a > 0`, on any line `ℝ - i κ`: dominated by `C exp (-s χ²)` for **every** real `s`. -/
theorem limitWeight_quartic {a : ℝ} (ha : 0 < a) (κ s : ℝ) : LimitWeight κ s fun φ => Complex.exp (-((a : ℂ) * φ ^ 4)) := by
  have h1 : ∀ N : ℕ, 0 < N → ∀ φ : ℂ, polyGauss (N + N) (fun j => if j < N then Complex.I / thq a N else -(Complex.I / thq a N))
      (((thq a N : ℂ) ^ 2) ^ N) (2 * (N * thq a N ^ 2)) 0 φ = qwt a N φ := by
    intro N hN φ
    have hθ : (thq a N : ℂ) ≠ 0 := by exact_mod_cast (thq_pos ha hN).ne'
    rw [polyGauss, qwt, Finset.prod_range_add]
    have h2 : ∏ j ∈ Finset.range N, (φ + if j < N then Complex.I / thq a N else -(Complex.I / thq a N)) =
        (φ + Complex.I / thq a N) ^ N := by
      have h : ∀ j ∈ Finset.range N, (φ + if j < N then Complex.I / thq a N else -(Complex.I / thq a N)) =
          φ + Complex.I / thq a N := fun j hj => by simp only [Finset.mem_range.1 hj, ite_true]
      rw [Finset.prod_congr rfl h, Finset.prod_const, Finset.card_range]
    have h3 : ∏ j ∈ Finset.range N, (φ + if N + j < N then Complex.I / thq a N else -(Complex.I / thq a N)) =
        (φ + -(Complex.I / thq a N)) ^ N := by
      have h : ∀ j ∈ Finset.range N, (φ + if N + j < N then Complex.I / thq a N else -(Complex.I / thq a N)) =
          φ + -(Complex.I / thq a N) := fun j _ => by
        have h4 : ¬ N + j < N := by omega
        simp only [h4, ite_false]
      rw [Finset.prod_congr rfl h, Finset.prod_const, Finset.card_range]
    rw [h2, h3, ← mul_pow, ← mul_pow]
    congr 2
    · field_simp; linear_combination -Complex.I_sq
    · push_cast; ring
  set B : ℝ := |s| + 16 * a * κ ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set c₀ : ℝ := (2 * a * κ ^ 2 + 3 / 2 * B) ^ 2 / (3 * a) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hθ2 : Tendsto (fun N => thq a N ^ 2) atTop (𝓝 0) := by
    have := (tendsto_thq a).pow 2
    rwa [zero_pow two_ne_zero] at this
  refine ⟨fun N => N + N, fun N j => if j < N then Complex.I / thq a N else -(Complex.I / thq a N), fun N => ((thq a N : ℂ) ^ 2) ^ N,
    fun N => 2 * (N * thq a N ^ 2), fun _ => 0, Real.exp c₀, fun N j => ?_, fun _ => le_rfl, ?_, fun χ => ?_⟩
  · beta_reduce
    split_ifs
    · rw [Complex.div_ofReal_re]; simp
    · rw [Complex.neg_re, Complex.div_ofReal_re]; simp
  · have h2 : ∀ᶠ N : ℕ in atTop, thq a N ^ 2 * κ ^ 2 ≤ 1 / 2 := by
      have h3 := hθ2.mul_const (κ ^ 2)
      rw [zero_mul] at h3
      exact h3.eventually (ge_mem_nhds (by norm_num))
    have h3 : ∀ᶠ N : ℕ in atTop, thq a N ^ 2 * B ≤ a / 2 := by
      have h4 := hθ2.mul_const B
      rw [zero_mul] at h4
      exact h4.eventually (ge_mem_nhds (by positivity))
    -- `N θ² = 2 a/θ² → ∞`
    have h4 : ∀ᶠ N : ℕ in atTop, s ≤ N * thq a N ^ 2 := by
      have h5 : ∀ᶠ N : ℕ in atTop, thq a N ^ 2 * |s| ≤ 2 * a := by
        have h6 := hθ2.mul_const |s|
        rw [zero_mul] at h6
        exact h6.eventually (ge_mem_nhds (by positivity))
      filter_upwards [h5, eventually_gt_atTop 0] with N hN hN0
      have h6 := thq_pow ha hN0
      have h7 : 0 < thq a N ^ 2 := by have := thq_pos ha hN0; positivity
      have h8 : thq a N ^ 2 * |s| ≤ thq a N ^ 2 * (N * thq a N ^ 2) := by
        have : thq a N ^ 2 * (N * thq a N ^ 2) = N * thq a N ^ 4 := by ring
        rw [this, h6]; exact hN
      exact (le_abs_self s).trans (le_of_mul_le_mul_left h8 h7)
    filter_upwards [h2, h3, h4, eventually_gt_atTop 0] with N hN2 hN3 hN4 hN
    have hθ : (thq a N : ℂ) ≠ 0 := by exact_mod_cast (thq_pos ha hN).ne'
    refine ⟨pow_ne_zero _ (pow_ne_zero _ hθ), by linarith, fun χ => ?_⟩
    rw [h1 N hN]
    refine (norm_qwt_le ha κ hN hN2 χ).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    set θ2 := thq a N ^ 2 with hθ2def
    set t := χ ^ 2 with ht
    have ht0 : 0 ≤ t := sq_nonneg χ
    have hθ20 : 0 ≤ θ2 := sq_nonneg _
    -- the elementary inequality
    have h5 : B * t - c₀ ≤ a * (t - κ ^ 2) ^ 2 / (3 / 2 + θ2 * t) := by
      have h6 : 0 < 3 / 2 + θ2 * t := by positivity
      rw [le_div_iff₀ h6]
      have h7 : (B * t - c₀) * (3 / 2 + θ2 * t) ≤ 3 / 2 * B * t - 3 / 2 * c₀ + a / 2 * t ^ 2 := by
        have h8 : θ2 * B * t ^ 2 ≤ a / 2 * t ^ 2 := mul_le_mul_of_nonneg_right hN3 (sq_nonneg t)
        have h9 : 0 ≤ c₀ * (θ2 * t) := by positivity
        nlinarith
      have h10 : 3 / 2 * c₀ = (2 * a * κ ^ 2 + 3 / 2 * B) ^ 2 / (2 * a) := by rw [hc₀]; field_simp
      have h11 : 0 ≤ (a * t - (2 * a * κ ^ 2 + 3 / 2 * B)) ^ 2 / (2 * a) := by positivity
      have h12 : (a * t - (2 * a * κ ^ 2 + 3 / 2 * B)) ^ 2 / (2 * a) =
          a / 2 * t ^ 2 - (2 * a * κ ^ 2 + 3 / 2 * B) * t + (2 * a * κ ^ 2 + 3 / 2 * B) ^ 2 / (2 * a) := by field_simp; ring
      have h13 : 0 ≤ a * κ ^ 4 := by positivity
      rw [h12, ← h10] at h11
      nlinarith
    have h14 : (s + 16 * a * κ ^ 2) * t ≤ B * t := mul_le_mul_of_nonneg_right (by rw [hB]; linarith [le_abs_self s]) ht0
    linarith
  · refine (tendsto_qwt ha _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (h1 N hN _).symm

end Quartic


/-! ### The theorem for quartic and cubic potentials -/

section QuarticCubic

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The partition function with quartic and cubic terms,
`∫ ∏ dφ x exp {-Q(φ) - ∑ a x (φ x)⁴ - i ∑ g x (φ x)³ + ∑ h x φ x}`, `φ x = χ x - i κ`. Quadratic terms `b x (φ x)²` of the single-site
weights are contained in the numbers `A x` of the form `Q`. -/
noncomputable def Zq (A : ι → ℝ) (J : ι → ι → ℝ) (a g : ι → ℝ) (κ : ℝ) (h : ι → ℂ) : ℂ :=
  ∫ χ : ι → ℝ, Complex.exp (-Q A J (fun x => (χ x : ℂ) - κ * Complex.I) -
    ∑ x, (a x : ℂ) * ((χ x : ℂ) - κ * Complex.I) ^ 4 - Complex.I * ∑ x, (g x : ℂ) * ((χ x : ℂ) - κ * Complex.I) ^ 3 +
      ∑ x, h x * ((χ x : ℂ) - κ * Complex.I))

/-- The condition of absolute convergence: `Q(χ) + 3 κ ∑ g x (χ x)² + B ∑_{a x > 0} (χ x)²` is positive definite for some number `B`. At
sites with `a x > 0` nothing is required; at the other sites `κ g x > 0` helps. -/
def Convergent (A : ι → ℝ) (J : ι → ι → ℝ) (a g : ι → ℝ) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∃ ε > 0, ∃ B : ℝ, ∀ χ : ι → ℝ,
    ε * ∑ x, χ x ^ 2 ≤ QR A J χ + ∑ x, (3 * κ * g x + if 0 < a x then B else 0) * χ x ^ 2

/-- The single-site weight `exp (-a φ⁴ - i g φ³)`. -/
noncomputable def qcW (a g : ℝ) (φ : ℂ) : ℂ :=
  Complex.exp (-((a : ℂ) * φ ^ 4)) * Complex.exp (-(Complex.I * g * φ ^ 3))

lemma limitWeight_one (κ : ℝ) : LimitWeight κ 0 fun _ => 1 := by
  have h1 := limitWeight_gaussian κ 0
  have h2 : (fun φ : ℂ => Complex.exp (-(((0 : ℝ) : ℂ) * φ ^ 2))) = fun _ => 1 := by ext φ; simp
  rwa [h2] at h1

lemma limitWeight_qcW {a g κ : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hκ : 0 ≤ κ) {η : ℝ} (hη : 0 < η) (B : ℝ) :
    LimitWeight κ ((if 0 < a then B else 0) + if 0 < g then 3 * g * κ - η else 0) (qcW a g) := by
  have h1 : LimitWeight κ (if 0 < a then B else 0) fun φ => Complex.exp (-((a : ℂ) * φ ^ 4)) := by
    split_ifs with h
    · exact limitWeight_quartic h κ B
    · have h0 : a = 0 := le_antisymm (not_lt.1 h) ha
      have h2 : (fun φ : ℂ => Complex.exp (-((a : ℂ) * φ ^ 4))) = fun _ => 1 := by ext φ; rw [h0]; simp
      rw [h2]; exact limitWeight_one κ
  have h3 : LimitWeight κ (if 0 < g then 3 * g * κ - η else 0) fun φ => Complex.exp (-(Complex.I * g * φ ^ 3)) := by
    split_ifs with h
    · exact limitWeight_cubic h hκ hη
    · have h0 : g = 0 := le_antisymm (not_lt.1 h) hg
      have h2 : (fun φ : ℂ => Complex.exp (-(Complex.I * g * φ ^ 3))) = fun _ => 1 := by ext φ; rw [h0]; simp
      rw [h2]; exact limitWeight_one κ
  exact h1.mul h3

lemma Zq_eq (A : ι → ℝ) (J : ι → ι → ℝ) (a g : ι → ℝ) (κ : ℝ) (h : ι → ℂ) :
    Zq A J a g κ h = srcZ (siteWeight (mat A J) (fun x => qcW (a x) (g x)) κ) κ h := by
  rw [Zq, srcZ]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  change Complex.exp (-Q A J (shift κ χ) - ∑ x, (a x : ℂ) * shift κ χ x ^ 4 - Complex.I * ∑ x, (g x : ℂ) * shift κ χ x ^ 3 +
    ∑ x, h x * shift κ χ x) = siteWeight (mat A J) (fun x => qcW (a x) (g x)) κ χ * Complex.exp (src κ h χ)
  have h1 : ∏ x, qcW (a x) (g x) (shift κ χ x) = Complex.exp (-∑ x, (a x : ℂ) * shift κ χ x ^ 4) *
      Complex.exp (-(Complex.I * ∑ x, (g x : ℂ) * shift κ χ x ^ 3)) := by
    simp only [qcW]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum, Finset.sum_neg_distrib, Finset.sum_neg_distrib,
      Finset.mul_sum]
    congr 3
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [siteWeight, h1, gauss, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, quad_mat, src]
  congr 1
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  ring

/-- The data that enter the general theorem. -/
lemma Convergent.weights {A : ι → ℝ} {J : ι → ι → ℝ} {a g : ι → ℝ} (ha : ∀ x, 0 ≤ a x) (hg : ∀ x, 0 ≤ g x) {κ : ℝ}
    (hconv : Convergent A J a g κ) : ∃ s : ι → ℝ, ∃ ε > 0, (∀ x, LimitWeight κ (s x) (qcW (a x) (g x))) ∧
      ∀ χ : ι → ℝ, ε * sq χ ≤ quadR (mat A J) χ + ∑ x, s x * χ x ^ 2 := by
  obtain ⟨hκ, ε, hε, B, hB⟩ := hconv
  refine ⟨fun x => (if 0 < a x then B else 0) + if 0 < g x then 3 * g x * κ - ε / 2 else 0, ε / 2, half_pos hε,
    fun x => limitWeight_qcW (ha x) (hg x) hκ (half_pos hε) B, fun χ => ?_⟩
  have h1 := hB χ
  have h2 : ∑ x, (3 * κ * g x + if 0 < a x then B else 0) * χ x ^ 2 - ε / 2 * ∑ x, χ x ^ 2 ≤
      ∑ x, ((if 0 < a x then B else 0) + if 0 < g x then 3 * g x * κ - ε / 2 else 0) * χ x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h3 := sq_nonneg (χ x)
    by_cases h4 : 0 < g x
    · simp only [h4, ite_true]; nlinarith
    · have h5 : g x = 0 := le_antisymm (not_lt.1 h4) (hg x)
      simp only [h5, lt_irrefl, ite_false]; nlinarith
  rw [quadR_mat, sq]; linarith

lemma continuous_qcW (a g κ : ℝ) : Continuous fun χ : ℝ => qcW a g ((χ : ℂ) - κ * Complex.I) := by
  simp only [qcW]; fun_prop

lemma qcW_ne_zero (a g : ℝ) (φ : ℂ) : qcW a g φ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- The derivative with respect to one field is the integral with the additional factor `φ x`. -/
lemma hasDerivAt_Zq {A : ι → ℝ} {J : ι → ι → ℝ} {a g : ι → ℝ} (ha : ∀ x, 0 ≤ a x) (hg : ∀ x, 0 ≤ g x) {κ : ℝ}
    (hconv : Convergent A J a g κ) (h : ι → ℂ) (x : ι) (t : ℂ) :
    HasDerivAt (fun t => Zq A J a g κ (Function.update h x t))
      (srcZ₁ (siteWeight (mat A J) (fun x => qcW (a x) (g x)) κ) κ (Function.update h x t) x) t := by
  obtain ⟨s, ε, hε, hlw, hsum⟩ := hconv.weights ha hg
  choose C hC0 hC using fun x => (hlw x).bound
  have hw : Continuous (siteWeight (mat A J) (fun x => qcW (a x) (g x)) κ) :=
    (continuous_gauss _ 0 κ).mul (continuous_finsetProd _ fun x _ => (continuous_qcW _ _ κ).comp (continuous_apply x))
  have hA0 : 0 ≤ Real.exp (κ ^ 2 * quadR (mat A J) 1) * ∏ x, C x :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => hC0 x)
  have h3 := hasDerivAt_srcZ hw hε hA0 (norm_siteWeight_le hC hsum hC0) κ (Function.update h x t)
    (fun y => if y = x then 1 else 0) 0
  have h4 : ∀ s : ℂ, (fun y => Function.update h x t y + s * (if y = x then (1 : ℂ) else 0)) = Function.update h x (t + s) :=
    fun s => by
      ext y
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
  simp only [h4, add_zero] at h3
  have h5 : HasDerivAt (fun t' : ℂ => t' - t) 1 t := (hasDerivAt_id _).sub_const _
  have h6 := HasDerivAt.comp_of_eq t h3 h5 (sub_self _).symm
  refine (h6.congr_of_eventuallyEq (Eventually.of_forall fun t' => ?_)).congr_deriv ?_
  · simp only [Function.comp_apply]; rw [Zq_eq, add_sub_cancel]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · simp

/-- **The theorem of Lee and Yang for quartic and cubic potentials.** `J x y ≥ 0`; the single-site weights are
`exp (-a x φ⁴ - i g x φ³ - b x φ²)` with `a x ≥ 0`, `g x ≥ 0` and real `b x` (contained in `Q`); `φ x` runs over the line `ℝ - i κ`, `κ ≥ 0`, and the
integral converges absolutely (`Convergent`). If all fields `h x` have positive real parts, then `Z ≠ 0`, and
`Re ∂ log Z/∂h x ≥ 0` for **every single** `x`. -/
theorem lee_yang_quartic_cubic {A : ι → ℝ} {J : ι → ι → ℝ} (hJ : ∀ x y, x < y → 0 ≤ J x y) {a g : ι → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hg : ∀ x, 0 ≤ g x) {κ : ℝ} (hconv : Convergent A J a g κ) {h : ι → ℂ} (hh : ∀ x, 0 < (h x).re) :
    Zq A J a g κ h ≠ 0 ∧
      ∀ x, 0 ≤ (deriv (fun t => Zq A J a g κ (Function.update h x t)) (h x) / Zq A J a g κ h).re := by
  obtain ⟨s, ε, hε, hlw, hsum⟩ := hconv.weights ha hg
  obtain ⟨h1, h2⟩ := lee_yang_weights (mat_symm A J) (mat_nonpos (A := A) hJ) hlw (fun x => continuous_qcW _ _ κ)
    (fun x => ⟨0, qcW_ne_zero _ _ _⟩) hε hsum hh
  refine ⟨by rw [Zq_eq]; exact h1, fun x => ?_⟩
  rw [(hasDerivAt_Zq ha hg hconv h x (h x)).deriv, Function.update_eq_self, Zq_eq]
  exact h2 x

/-- A lower bound of the quadratic form. -/
lemma QR_ge (A : ι → ℝ) (J : ι → ι → ℝ) (χ : ι → ℝ) :
    -((∑ x, |A x| + ∑ x, ∑ y, |J x y|) * ∑ x, χ x ^ 2) ≤ QR A J χ := by
  have hS : 0 ≤ ∑ x, χ x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0 : ∀ x, χ x ^ 2 ≤ ∑ x, χ x ^ 2 := fun x =>
    Finset.single_le_sum (f := fun x => χ x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have h1 : -((∑ x, |A x|) * ∑ x, χ x ^ 2) ≤ ∑ x, A x * χ x ^ 2 := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h2 := mul_le_mul_of_nonneg_right (neg_abs_le (A x)) (sq_nonneg (χ x))
    have h3 := mul_le_mul_of_nonneg_left (h0 x) (abs_nonneg (A x))
    linarith
  have h2 : (∑ x, ∑ y, if x < y then J x y * χ x * χ y else 0) ≤ (∑ x, ∑ y, |J x y|) * ∑ x, χ x ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · have h3 : |χ x * χ y| ≤ ∑ x, χ x ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith [h0 x, h0 y, sq_nonneg (χ x + χ y), sq_nonneg (χ x - χ y)]
      calc J x y * χ x * χ y ≤ |J x y * (χ x * χ y)| := by rw [mul_assoc]; exact le_abs_self _
        _ = |J x y| * |χ x * χ y| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    · positivity
  rw [QR, add_mul]; linarith

/-- With a quartic term at every site the integral converges for every quadratic form. -/
lemma convergent_of_quartic (A : ι → ℝ) (J : ι → ι → ℝ) {a g : ι → ℝ} (ha : ∀ x, 0 < a x) (hg : ∀ x, 0 ≤ g x) {κ : ℝ}
    (hκ : 0 ≤ κ) : Convergent A J a g κ := by
  refine ⟨hκ, 1, one_pos, ∑ x, |A x| + ∑ x, ∑ y, |J x y| + 1, fun χ => ?_⟩
  have h1 := QR_ge A J χ
  have h2 : (∑ x, |A x| + ∑ x, ∑ y, |J x y| + 1) * ∑ x, χ x ^ 2 ≤
      ∑ x, (3 * κ * g x + if 0 < a x then ∑ x, |A x| + ∑ x, ∑ y, |J x y| + 1 else 0) * χ x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [ha x, ite_true]
    have h3 : 0 ≤ 3 * κ * g x := by have := hg x; positivity
    nlinarith [sq_nonneg (χ x), mul_nonneg h3 (sq_nonneg (χ x))]
  linarith

/-- **The theorem of Lee and Yang for quartic spins (Simon and Griffiths 1973).** Real spins with the weight
`exp {-Q(χ) - ∑ a x (χ x)⁴ + ∑ h x χ x}`, `J x y ≥ 0`, `a x > 0`, and **any** real `A x` (double wells are allowed). If all fields `h x` have
positive real parts, then the partition function is not zero, and `Re ∂ log Z/∂h x ≥ 0` for every single `x`. -/
theorem lee_yang_quartic {A : ι → ℝ} {J : ι → ι → ℝ} (hJ : ∀ x y, x < y → 0 ≤ J x y) {a : ι → ℝ} (ha : ∀ x, 0 < a x)
    {h : ι → ℂ} (hh : ∀ x, 0 < (h x).re) :
    (∫ χ : ι → ℝ, Complex.exp (((-QR A J χ - ∑ x, a x * χ x ^ 4 : ℝ) : ℂ) + ∑ x, h x * χ x)) ≠ 0 ∧
      ∀ x, 0 ≤ (deriv (fun t => ∫ χ : ι → ℝ, Complex.exp (((-QR A J χ - ∑ x, a x * χ x ^ 4 : ℝ) : ℂ) +
          ∑ y, Function.update h x t y * χ y)) (h x) /
        ∫ χ : ι → ℝ, Complex.exp (((-QR A J χ - ∑ x, a x * χ x ^ 4 : ℝ) : ℂ) + ∑ x, h x * χ x)).re := by
  have h1 : ∀ h : ι → ℂ, (∫ χ : ι → ℝ, Complex.exp (((-QR A J χ - ∑ x, a x * χ x ^ 4 : ℝ) : ℂ) + ∑ x, h x * χ x)) =
      Zq A J a 0 0 h := fun h => by
    rw [Zq]
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    beta_reduce
    congr 1
    have h2 : Q A J (fun x => (χ x : ℂ)) = ((QR A J χ : ℝ) : ℂ) := by
      rw [Q, QR]; push_cast
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> push_cast <;> rfl
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, Pi.zero_apply, Finset.sum_const_zero, mul_zero]
    rw [h2]; push_cast; ring
  simp_rw [h1]
  exact lee_yang_quartic_cubic hJ (fun x => (ha x).le) (fun _ => le_rfl)
    (convergent_of_quartic A J ha (fun _ => le_rfl) le_rfl) hh

/-- The cubic partition function of Theorem 1 is the case without quartic terms. -/
theorem Z_eq_Zq (A : ι → ℝ) (J : ι → ι → ℝ) (g : ℝ) (r : ι → ℝ) (κ : ℝ) (lam : ι → ℂ) :
    Z A J g r κ lam = Zq A J 0 (fun _ => g) κ (field g r lam) := by
  rw [Z, Zq]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  congr 1
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, sub_zero, field]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ x, -(Complex.I * g * (r x + lam x)) * ((χ x : ℂ) - κ * Complex.I) =
      -(Complex.I * g * ∑ x, (r x + lam x) * ((χ x : ℂ) - κ * Complex.I)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1]; ring

end QuarticCubic


/-! ### The theorem in the printed form, with the quartic term -/

section Printed

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Eq. (2.2): the partition function
`Z(λ) = ∫ ∏ dφ x exp {-Q(φ) - e ∑ (φ x)⁴ - i g ∑ [(φ x)³ + (r x + λ x) φ x]}`, `φ x = χ x - i κ`, `χ x ∈ ℝ`. The cubic theory is the case `e = 0`. -/
noncomputable def Ze (A : ι → ℝ) (J : ι → ι → ℝ) (e g : ℝ) (r : ι → ℝ) (κ : ℝ) (lam : ι → ℂ) : ℂ :=
  ∫ χ : ι → ℝ, Complex.exp (-Q A J (fun x => (χ x : ℂ) - κ * Complex.I) - e * ∑ x, ((χ x : ℂ) - κ * Complex.I) ^ 4 -
    Complex.I * g * ∑ x, (((χ x : ℂ) - κ * Complex.I) ^ 3 + (r x + lam x) * ((χ x : ℂ) - κ * Complex.I)))

lemma Ze_zero (A : ι → ℝ) (J : ι → ι → ℝ) (g : ℝ) (r : ι → ℝ) (κ : ℝ) (lam : ι → ℂ) : Ze A J 0 g r κ lam = Z A J g r κ lam := by
  rw [Ze, Z]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  rw [Complex.ofReal_zero, zero_mul, sub_zero]

lemma Ze_eq (A : ι → ℝ) (J : ι → ι → ℝ) (e g : ℝ) (r : ι → ℝ) (κ : ℝ) (lam : ι → ℂ) :
    Ze A J e g r κ lam = Zq A J (fun _ => e) (fun _ => g) κ (field g r lam) := by
  rw [Ze, Zq]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  congr 1
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ x, field g r lam x * ((χ x : ℂ) - κ * Complex.I) =
      -(Complex.I * g * ∑ x, (r x + lam x) * ((χ x : ℂ) - κ * Complex.I)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [field]; ring
  rw [h1]; ring

/-- The conditions of convergence of the text: `κ > 0` and `Q` positive semidefinite, or `κ ≥ 0` and `Q` positive definite; for `e > 0` every
real form `Q` and every `κ ≥ 0`. -/
lemma convergent_printed {A : ι → ℝ} {J : ι → ι → ℝ} {e g κ : ℝ} (hg : 0 < g)
    (h : Admissible A J κ ∨ (0 ≤ κ ∧ 0 < e)) : Convergent A J (fun _ : ι => e) (fun _ : ι => g) κ := by
  rcases h with h | ⟨h, h'⟩
  · obtain ⟨ε, hε, hs⟩ := h.stable hg
    refine ⟨h.nonneg, ε, hε, 0, fun χ => (hs χ).trans (le_of_eq ?_)⟩
    rw [quadR_mat, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  · exact convergent_of_quartic A J (fun _ => h') (fun _ => hg.le) h

lemma field_update (g : ℝ) (r : ι → ℝ) (lam : ι → ℂ) (x : ι) (t : ℂ) :
    field g r (Function.update lam x t) = Function.update (field g r lam) x (-(Complex.I * g * (r x + t))) := by
  ext y
  by_cases hy : y = x
  · subst hy; simp [field]
  · simp [field, hy]

/-- The derivative with respect to one field `λ x`. -/
lemma hasDerivAt_Ze {A : ι → ℝ} {J : ι → ι → ℝ} {e g κ : ℝ} (he : 0 ≤ e) (hg : 0 < g)
    (h : Admissible A J κ ∨ (0 ≤ κ ∧ 0 < e)) (r : ι → ℝ) (lam : ι → ℂ) (x : ι) (t : ℂ) :
    HasDerivAt (fun t => Ze A J e g r κ (Function.update lam x t))
      (-(Complex.I * g) * srcZ₁ (siteWeight (mat A J) (fun _ => qcW e g) κ) κ (field g r (Function.update lam x t)) x) t := by
  have h1 := hasDerivAt_Zq (fun _ => he) (fun _ => hg.le) (convergent_printed hg h) (field g r lam) x
    (-(Complex.I * g * (r x + t)))
  rw [← field_update] at h1
  have h2 : HasDerivAt (fun t : ℂ => -(Complex.I * g * (r x + t))) (-(Complex.I * g)) t := by
    have h3 := (((hasDerivAt_id t).const_add (r x : ℂ)).const_mul (Complex.I * g)).neg
    exact h3.congr_deriv (by ring)
  have h0 : (fun t => Ze A J e g r κ (Function.update lam x t)) = fun t =>
      Zq A J (fun _ => e) (fun _ => g) κ (Function.update (field g r lam) x (-(Complex.I * g * (r x + t)))) := by
    ext t; rw [Ze_eq, field_update]
  rw [h0]
  generalize srcZ₁ (siteWeight (mat A J) (fun _ => qcW e g) κ) κ (field g r (Function.update lam x t)) x = D at h1 ⊢
  generalize Zq A J (fun _ => e) (fun _ => g) κ = G at h1 ⊢
  have h4 := HasDerivAt.comp_of_eq t h1 h2 rfl
  exact h4.congr_deriv (mul_comm _ _)

/-- **Theorem 1 (a), as printed.** `J x y ≥ 0`, `g > 0`, `e ≥ 0`, real `A x` and `r x`; `φ x` runs over `ℝ - i κ`. For `e = 0` the form `Q` is positive
semidefinite and `κ > 0`, or `Q` is positive definite and `κ ≥ 0`; for `e > 0` it is arbitrary and `κ ≥ 0`. If `Im λ x > 0` for all `x`, then
`Z(λ) ≠ 0`, and `Im ∂ log Z/∂ λ x ≤ 0` for every single site `x`. No further hypothesis is used. -/
theorem theorem_one {A : ι → ℝ} {J : ι → ι → ℝ} (hJ : ∀ x y, x < y → 0 ≤ J x y) {e g : ℝ} (he : 0 ≤ e) (hg : 0 < g) (r : ι → ℝ)
    {κ : ℝ} (h : Admissible A J κ ∨ (0 ≤ κ ∧ 0 < e)) {lam : ι → ℂ} (hlam : ∀ x, 0 < (lam x).im) :
    Ze A J e g r κ lam ≠ 0 ∧
      ∀ x, (deriv (fun t => Ze A J e g r κ (Function.update lam x t)) (lam x) / Ze A J e g r κ lam).im ≤ 0 := by
  have hconv := convergent_printed (A := A) (J := J) hg h
  have hh : ∀ x, 0 < (field g r lam x).re := fun x => by rw [field_re]; exact mul_pos hg (hlam x)
  obtain ⟨h1, h2⟩ := lee_yang_quartic_cubic hJ (fun _ => he) (fun _ => hg.le) hconv hh
  refine ⟨by rw [Ze_eq]; exact h1, fun x => ?_⟩
  have h3 := h2 x
  rw [(hasDerivAt_Zq (fun _ => he) (fun _ => hg.le) hconv (field g r lam) x _).deriv, Function.update_eq_self] at h3
  rw [(hasDerivAt_Ze he hg h r lam x (lam x)).deriv, Function.update_eq_self, Ze_eq, mul_div_assoc, neg_mul, Complex.neg_im,
    mul_assoc, Complex.I_mul_im, Complex.re_ofReal_mul]
  have := mul_nonneg hg.le h3
  linarith

/-- `exp (-½ φ·Mφ - ∑ a x φ x⁴ - i ∑ g x φ x³ + ∑ h x φ x)`. -/
noncomputable def quart (M : ι → ι → ℝ) (a g : ι → ℝ) (h φ : ι → ℂ) : ℂ :=
  cubic M g h φ * Complex.exp (-∑ x, (a x : ℂ) * φ x ^ 4)

lemma Zq_eq_quart (A : ι → ℝ) (J : ι → ι → ℝ) (a g : ι → ℝ) (κ : ℝ) (h : ι → ℂ) :
    Zq A J a g κ h = ∫ χ : ι → ℝ, quart (mat A J) a g h (shift κ χ) := by
  rw [Zq]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  change Complex.exp (-Q A J (shift κ χ) - ∑ x, (a x : ℂ) * shift κ χ x ^ 4 - Complex.I * ∑ x, (g x : ℂ) * shift κ χ x ^ 3 +
    ∑ x, h x * shift κ χ x) = quart (mat A J) a g h (shift κ χ)
  rw [quart, cubic, gauss, ← Complex.exp_add, ← Complex.exp_add, quad_mat]
  congr 1; ring

lemma quart_neg_conj (M : ι → ι → ℝ) (a g : ι → ℝ) (h φ : ι → ℂ) :
    quart M a g (fun x => -conj (h x)) (fun x => -conj (φ x)) = conj (quart M a g h φ) := by
  have h1 : ∑ x, (a x : ℂ) * (-conj (φ x)) ^ 4 = conj (∑ x, (a x : ℂ) * φ x ^ 4) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul, map_pow, Complex.conj_ofReal]; ring
  rw [quart, quart, cubic_neg_conj, h1, map_mul, ← Complex.exp_conj, map_neg]

/-- **Symmetry**, by the reflection `χ → -χ`. -/
theorem Zq_symm (A : ι → ℝ) (J : ι → ι → ℝ) (a g : ι → ℝ) (κ : ℝ) (h : ι → ℂ) :
    Zq A J a g κ (fun x => -conj (h x)) = conj (Zq A J a g κ h) := by
  have h0 : ∀ χ : ι → ℝ, shift κ (-χ) = fun x => -conj (shift κ χ x) := fun χ => by
    ext x
    rw [shift, shift, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Pi.neg_apply]
    push_cast; ring
  have h1 : ∀ χ : ι → ℝ, quart (mat A J) a g (fun x => -conj (h x)) (shift κ (-χ)) =
      conj (quart (mat A J) a g h (shift κ χ)) := fun χ => by
    rw [h0, quart_neg_conj]
  have h2 : ∫ χ : ι → ℝ, quart (mat A J) a g (fun x => -conj (h x)) (shift κ (-χ)) =
      ∫ χ : ι → ℝ, quart (mat A J) a g (fun x => -conj (h x)) (shift κ χ) :=
    integral_neg_eq_self (fun χ : ι → ℝ => quart (mat A J) a g (fun x => -conj (h x)) (shift κ χ)) volume
  rw [Zq_eq_quart, Zq_eq_quart, ← h2, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall h1)

/-- `Z(conj λ) = conj Z(λ)`. -/
theorem Ze_conj (A : ι → ℝ) (J : ι → ι → ℝ) (e g : ℝ) (r : ι → ℝ) (κ : ℝ) (lam : ι → ℂ) :
    Ze A J e g r κ (fun x => conj (lam x)) = conj (Ze A J e g r κ lam) := by
  rw [Ze_eq, Ze_eq, ← Zq_symm]
  congr 1
  ext x
  rw [field, field, map_neg, map_mul, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  ring

/-- **Theorem 1 (b), as printed.** If all `λ x` have the same value, the zeros of `Z` in this variable are real. -/
theorem theorem_one_zeros {A : ι → ℝ} {J : ι → ι → ℝ} (hJ : ∀ x y, x < y → 0 ≤ J x y) {e g : ℝ} (he : 0 ≤ e) (hg : 0 < g)
    (r : ι → ℝ) {κ : ℝ} (h : Admissible A J κ ∨ (0 ≤ κ ∧ 0 < e)) {z : ℂ} (hz : Ze A J e g r κ (fun _ => z) = 0) : z.im = 0 := by
  by_contra h1
  rcases lt_or_gt_of_ne h1 with h2 | h2
  · have h3 := (theorem_one hJ he hg r h (lam := fun _ => conj z) fun _ => by rw [Complex.conj_im]; linarith).1
    rw [Ze_conj A J e g r κ fun _ => z, hz, map_zero] at h3
    exact h3 rfl
  · exact (theorem_one hJ he hg r h (lam := fun _ => z) fun _ => h2).1 hz

/-! ### The magnet behind the cubic theory -/

/-- One spin on the line on which the cubic term cancels. -/
lemma site_magnet (a c χ : ℝ) : Complex.I * (4 * a * c : ℝ) * ((χ : ℂ) - c * Complex.I) ^ 3 + a * ((χ : ℂ) - c * Complex.I) ^ 4 =
    ((a * χ ^ 4 + 6 * a * c ^ 2 * χ ^ 2 : ℝ) : ℂ) - Complex.I * (8 * a * c ^ 3 : ℝ) * χ - (3 * a * c ^ 4 : ℝ) := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  push_cast
  linear_combination (-6 * (a : ℂ) * c ^ 2 * χ ^ 2) * Complex.I_sq + (8 * (a : ℂ) * c ^ 3 * χ) * hI3 - (3 * (a : ℂ) * c ^ 4) * hI4

/-- **Eq. (2.9).** On the line `φ x = χ x - i c` with `c = g/(4 e)` the cubic terms cancel. The partition function is a constant times the one of a
ferromagnet with quartic spins in the fields `h' x = h x + i (8 e c³ + 2 c q x)`, `2 q x = ∑_y M x y = 2 A x - ∑_{y ≠ x} J x y`. The real parts
of these fields are again `g Im λ x`. -/
theorem magnet (A : ι → ℝ) (J : ι → ι → ℝ) {e g : ℝ} (he : 0 < e) (r : ι → ℝ) (lam : ι → ℂ) {c : ℝ} (hc : c = g / (4 * e)) :
    ∃ K : ℂ, K ≠ 0 ∧ Ze A J e g r c lam = K * ∫ χ : ι → ℝ, Complex.exp (
      ((-QR A J χ - ∑ x, (e * χ x ^ 4 + 6 * e * c ^ 2 * χ x ^ 2) : ℝ) : ℂ) +
        ∑ x, (field g r lam x + Complex.I * (8 * e * c ^ 3 + c * ∑ y, mat A J x y : ℝ)) * χ x) := by
  have hg : g = 4 * e * c := by rw [hc]; field_simp
  refine ⟨Complex.exp (c ^ 2 * ((quadR (mat A J) 1 : ℝ) : ℂ) - c * Complex.I * ∑ x, field g r lam x) *
    Complex.exp (∑ _x : ι, ((3 * e * c ^ 4 : ℝ) : ℂ)), mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), ?_⟩
  rw [Ze_eq, Zq_eq_quart, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  have h1 : ∑ x, (g : ℂ) * shift c χ x ^ 3 * Complex.I + ∑ x, (e : ℂ) * shift c χ x ^ 4 =
      ((∑ x, (e * χ x ^ 4 + 6 * e * c ^ 2 * χ x ^ 2) : ℝ) : ℂ) - ∑ x, Complex.I * (8 * e * c ^ 3 : ℝ) * χ x -
        ∑ _x : ι, ((3 * e * c ^ 4 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← site_magnet e c (χ x), shift, hg]; ring
  have h2 : quad (mat A J) (shift 0 χ) = ((QR A J χ : ℝ) : ℂ) := by
    rw [← quadR_mat, quad, quadR]
    simp only [shift, Complex.ofReal_zero, zero_mul, sub_zero]
    push_cast; rfl
  have h3 : ∑ x, (field g r lam x + Complex.I * (8 * e * c ^ 3 + c * ∑ y, mat A J x y : ℝ)) * (χ x : ℂ) =
      ∑ x, (field g r lam x + c * Complex.I * ((∑ y, mat A J x y : ℝ) : ℂ)) * shift 0 χ x +
        ∑ x, Complex.I * (8 * e * c ^ 3 : ℝ) * χ x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [shift, Complex.ofReal_zero, zero_mul, sub_zero]
    push_cast; ring
  have h4 : ∑ x, (g : ℂ) * shift c χ x ^ 3 * Complex.I = Complex.I * ∑ x, (g : ℂ) * shift c χ x ^ 3 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [h4] at h1
  rw [quart, cubic, gauss_shift (mat_symm A J), gauss, h2, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, h3]
  congr 1
  push_cast at h1 ⊢
  linear_combination -h1

end Printed


/-! ### The line of integration, and the limit without the quartic term -/

section Lines

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Cauchy's theorem on lines**, from bounds of the function and of its partial derivatives. `G κ χ` is the function at the point
`χ - i κ`, and `P x κ χ` is its derivative with respect to the coordinate `x`. -/
lemma integral_line_indep {G : ℝ → (ι → ℝ) → ℂ} {P : ι → ℝ → (ι → ℝ) → ℂ} {κ₁ κ₂ : ℝ} (h12 : κ₁ ≤ κ₂)
    {bd : (ι → ℝ) → ℝ} (hbd : Integrable bd) (hcG : ∀ κ, Continuous (G κ)) (hcP : ∀ x κ, Continuous (P x κ))
    (hG : ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ χ, ‖G κ χ‖ ≤ bd χ) (hP : ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ x χ, ‖P x κ χ‖ ≤ bd χ)
    (hsite : ∀ κ χ x, HasDerivAt (fun t : ℝ => G κ (χ + t • Pi.single x (1 : ℝ))) (P x κ χ) 0)
    (hkappa : ∀ κ χ, HasDerivAt (fun κ => G κ χ) (∑ x, -Complex.I * P x κ χ) κ) : ∫ χ, G κ₁ χ = ∫ χ, G κ₂ χ := by
  rcases h12.eq_or_lt with h12 | h12
  · rw [h12]
  have hiG : ∀ κ ∈ Set.Icc κ₁ κ₂, Integrable (G κ) := fun κ hκ =>
    hbd.mono' (hcG κ).aestronglyMeasurable (Eventually.of_forall (hG κ hκ))
  have hiP : ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ x, Integrable (P x κ) := fun κ hκ x =>
    hbd.mono' (hcP x κ).aestronglyMeasurable (Eventually.of_forall (hP κ hκ x))
  have hd : ∀ κ ∈ Set.Ioo κ₁ κ₂, HasDerivAt (fun κ => ∫ χ, G κ χ) 0 κ := by
    intro κ hκ
    have hκ' := Set.Ioo_subset_Icc_self hκ
    have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := (volume : Measure (ι → ℝ)))
      (F := G) (F' := fun κ χ => ∑ x, -Complex.I * P x κ χ) (bound := fun χ => ∑ _x : ι, bd χ)
      (Ioo_mem_nhds hκ.1 hκ.2) (Eventually.of_forall fun κ => (hcG κ).aestronglyMeasurable) (hiG κ hκ')
      (continuous_finsetSum _ fun x _ => continuous_const.mul (hcP x κ)).aestronglyMeasurable
      (Eventually.of_forall fun χ κ' h' => norm_sum_le_of_le _ fun x _ => by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hP κ' (Set.Ioo_subset_Icc_self h') x χ)
      (integrable_finsetSum _ fun x _ => hbd) (Eventually.of_forall fun χ κ' _ => hkappa κ' χ)).2
    refine h1.congr_deriv ?_
    rw [integral_finsetSum _ fun x _ => (hiP κ hκ' x).const_mul _]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [integral_const_mul, integral_lineDeriv_eq_zero x (hiG κ hκ') (hiP κ hκ' x) fun χ => hsite κ χ x, mul_zero]
  have hcont : ContinuousOn (fun κ => ∫ χ, G κ χ) (Set.Icc κ₁ κ₂) :=
    continuousOn_of_dominated (fun κ _ => (hcG κ).aestronglyMeasurable) (fun κ hκ => Eventually.of_forall (hG κ hκ)) hbd
      (Eventually.of_forall fun χ => fun κ _ => (hkappa κ χ).continuousAt.continuousWithinAt)
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (∫ χ, G κ₂ χ) = L (∫ χ, G κ₁ χ) := by
    intro L
    have hd' : ∀ κ ∈ Set.Ioo κ₁ κ₂, HasDerivAt (fun κ => L (∫ χ, G κ χ)) 0 κ := fun κ hκ => by
      have := L.hasFDerivAt.comp_hasDerivAt κ (hd κ hκ)
      rwa [map_zero] at this
    obtain ⟨c, hc, h1⟩ := exists_deriv_eq_slope (fun κ => L (∫ χ, G κ χ)) h12 (L.continuous.comp_continuousOn hcont)
      fun κ hκ => (hd' κ hκ).differentiableAt.differentiableWithinAt
    rw [(hd' c hc).deriv, eq_comm, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · linarith
    · exact absurd h1 (sub_pos.2 h12).ne'
  exact Complex.ext (key Complex.reCLM).symm (key Complex.imCLM).symm

/-- The logarithmic derivative of the weight with respect to `φ x`. -/
noncomputable def force4 (M : ι → ι → ℝ) (a g : ι → ℝ) (h φ : ι → ℂ) (x : ι) : ℂ := force M g h φ x - 4 * a x * φ x ^ 3

lemma continuous_quartic_factor (a : ι → ℝ) (κ : ℝ) :
    Continuous fun χ : ι → ℝ => Complex.exp (-∑ x, (a x : ℂ) * shift κ χ x ^ 4) :=
  Complex.continuous_exp.comp (continuous_finsetSum _ fun x _ =>
    continuous_const.mul (((continuous_apply x).comp (continuous_shift κ)).pow 4)).neg

lemma continuous_quart (M : ι → ι → ℝ) (a g : ι → ℝ) (h : ι → ℂ) (κ : ℝ) :
    Continuous fun χ : ι → ℝ => quart M a g h (shift κ χ) :=
  (continuous_cubic M g h κ).mul (continuous_quartic_factor a κ)

lemma hasDerivAt_quart_site {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (a g : ι → ℝ) (h : ι → ℂ) (κ : ℝ) (χ : ι → ℝ)
    (x : ι) : HasDerivAt (fun t : ℝ => quart M a g h (shift κ (χ + t • Pi.single x (1 : ℝ))))
      (force4 M a g h (shift κ χ) x * quart M a g h (shift κ χ)) 0 := by
  have h1 := hasDerivAt_cubic_site hM g h κ χ x
  have h2 : HasDerivAt (fun t : ℝ => ∑ y, (a y : ℂ) * shift κ (χ + t • Pi.single x (1 : ℝ)) y ^ 4)
      (4 * a x * shift κ χ x ^ 3) 0 := by
    have h3 := HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => ((hasDerivAt_shift κ χ x y).pow 4).const_mul (a y : ℂ)
    refine h3.congr_deriv ?_
    simp only [shift_zero]
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hy; simp [hy]
    · simp
  have h3 := h1.mul (h2.neg.cexp)
  refine h3.congr_deriv ?_
  simp only [Pi.neg_apply, shift_zero, quart, force4]
  ring

lemma hasDerivAt_quart_kappa {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (a g : ι → ℝ) (h : ι → ℂ) (κ : ℝ) (χ : ι → ℝ) :
    HasDerivAt (fun κ : ℝ => quart M a g h (shift κ χ))
      (∑ x, -Complex.I * (force4 M a g h (shift κ χ) x * quart M a g h (shift κ χ))) κ := by
  have hs : ∀ x, HasDerivAt (fun κ : ℝ => shift κ χ x) (-Complex.I) κ := fun x => by
    unfold shift
    have h1 := (((hasDerivAt_id (κ : ℂ)).mul_const Complex.I).const_sub (χ x : ℂ)).comp_ofReal
    refine h1.congr_deriv ?_
    simp
  have h1 := hasDerivAt_cubic_kappa hM g h κ χ
  have h2 : HasDerivAt (fun κ : ℝ => ∑ x, (a x : ℂ) * shift κ χ x ^ 4) (∑ x, (a x : ℂ) * (4 * shift κ χ x ^ 3 * -Complex.I)) κ := by
    refine HasDerivAt.fun_sum fun x _ => ?_
    have h4 := ((hs x).pow 4).const_mul (a x : ℂ)
    refine h4.congr_deriv ?_
    norm_num
  have h3 := h1.mul (h2.neg.cexp)
  refine h3.congr_deriv ?_
  have h5 : ∑ x, -Complex.I * (force4 M a g h (shift κ χ) x * quart M a g h (shift κ χ)) =
      (∑ x, -Complex.I * (force M g h (shift κ χ) x * cubic M g h (shift κ χ))) * Complex.exp (-∑ x, (a x : ℂ) * shift κ χ x ^ 4) +
        cubic M g h (shift κ χ) * (Complex.exp (-∑ x, (a x : ℂ) * shift κ χ x ^ 4) *
          -∑ x, (a x : ℂ) * (4 * shift κ χ x ^ 3 * -Complex.I)) := by
    rw [quart]
    generalize Complex.exp (-∑ x, (a x : ℂ) * shift κ χ x ^ 4) = E
    generalize cubic M g h (shift κ χ) = c
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [force4]; ring
  rw [h5]
  simp only [Pi.neg_apply]

lemma re_shift_pow_four (κ : ℝ) (χ : ι → ℝ) (x : ι) : (shift κ χ x ^ 4).re = χ x ^ 4 - 6 * κ ^ 2 * χ x ^ 2 + κ ^ 4 := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h1 : shift κ χ x ^ 4 = ((χ x ^ 4 - 6 * κ ^ 2 * χ x ^ 2 + κ ^ 4 : ℝ) : ℂ) +
      ((4 * κ ^ 3 * χ x - 4 * κ * χ x ^ 3 : ℝ) : ℂ) * Complex.I := by
    rw [shift]; push_cast
    linear_combination (6 * (χ x : ℂ) ^ 2 * κ ^ 2) * Complex.I_sq - (4 * (χ x : ℂ) * κ ^ 3) * hI3 + (κ : ℂ) ^ 4 * hI4
  rw [h1, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; ring

lemma norm_quartic_factor (a : ι → ℝ) (κ : ℝ) (χ : ι → ℝ) : ‖Complex.exp (-∑ x, (a x : ℂ) * shift κ χ x ^ 4)‖ =
    Real.exp (-∑ x, a x * (χ x ^ 4 - 6 * κ ^ 2 * χ x ^ 2 + κ ^ 4)) := by
  rw [Complex.norm_exp, Complex.neg_re, Complex.re_sum]
  congr 2
  exact Finset.sum_congr rfl fun x _ => by rw [Complex.re_ofReal_mul, re_shift_pow_four]

/-- Bounds of the weight and of its derivatives that are uniform for `κ` in an interval. -/
lemma norm_quart_le {A : ι → ℝ} {J : ι → ι → ℝ} {a g : ι → ℝ} (ha : ∀ x, 0 ≤ a x) (hg : ∀ x, 0 ≤ g x) {κ₁ κ₂ : ℝ}
    (hconv : Convergent A J a g κ₁) (h : ι → ℂ) : ∃ ε > 0, ∃ C b : ℝ, ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ χ : ι → ℝ,
      ‖quart (mat A J) a g h (shift κ χ)‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ) ∧
      ∀ x, ‖force4 (mat A J) a g h (shift κ χ) x * quart (mat A J) a g h (shift κ χ)‖ ≤ C * Real.exp (-(ε * sq χ) + b * ab χ) := by
  obtain ⟨hκ₁, ε, hε, B, hB⟩ := hconv
  obtain ⟨b, hb0, hb⟩ := exists_bound h
  set M := mat A J with hM
  set S : ℝ := ∑ x, (B + 6 * a x * κ₂ ^ 2) ^ 2 / (4 * a x) with hS
  have hB' : 0 ≤ |B| := abs_nonneg B
  set C₀ : ℝ := Real.exp (κ₂ ^ 2 * |quadR M 1| + Fintype.card ι * (κ₂ * b) + κ₂ ^ 3 * ∑ x, g x +
    ∑ x, (|B| + 6 * a x * κ₂ ^ 2) ^ 2 / (4 * a x)) with hC₀
  set D : ℝ := b + ∑ x, ∑ y, |M x y| + ∑ x, 6 * g x + ∑ x, 24 * a x with hD
  have hg' : 0 ≤ ∑ x, 6 * g x := Finset.sum_nonneg fun x _ => by have := hg x; positivity
  have ha' : 0 ≤ ∑ x, 24 * a x := Finset.sum_nonneg fun x _ => by have := ha x; positivity
  have hM' : 0 ≤ ∑ x, ∑ y, |M x y| := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _
  have hD0 : 0 ≤ D := by positivity
  refine ⟨ε, hε, C₀ + D * Real.exp κ₂ * C₀, b + 1, fun κ hκ χ => ?_⟩
  have hκ0 : 0 ≤ κ := hκ₁.trans hκ.1
  have hκ2 : 0 ≤ κ₂ := hκ0.trans hκ.2
  have hG : 0 ≤ ∑ x, g x := Finset.sum_nonneg fun x _ => hg x
  have hab := ab_nonneg χ
  -- the weight
  have h1 : ‖quart M a g h (shift κ χ)‖ ≤ C₀ * Real.exp (-(ε * sq χ) + b * ab χ) := by
    rw [quart, cubic, norm_mul, norm_mul, norm_exp_cube, norm_quartic_factor]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_gauss_le hb κ χ) (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [abs_of_nonneg hκ0]
    have h2 : κ ^ 2 * quadR M 1 ≤ κ₂ ^ 2 * |quadR M 1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ0 hκ.2 2) (abs_nonneg _))
    have h3 : (Fintype.card ι : ℝ) * (κ * b) ≤ Fintype.card ι * (κ₂ * b) := by gcongr; exact hκ.2
    have h4 : κ ^ 3 * ∑ x, g x ≤ κ₂ ^ 3 * ∑ x, g x := by gcongr; exact hκ.2
    -- the quartic terms
    have h5 : ∑ x, (3 * κ₁ * g x + if 0 < a x then B else 0) * χ x ^ 2 ≤ 3 * κ * ∑ x, g x * χ x ^ 2 +
        ∑ x, a x * (χ x ^ 4 - 6 * κ ^ 2 * χ x ^ 2 + κ ^ 4) + ∑ x, (|B| + 6 * a x * κ₂ ^ 2) ^ 2 / (4 * a x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have h6 := sq_nonneg (χ x)
      have h7 : 3 * κ₁ * g x * χ x ^ 2 ≤ 3 * κ * (g x * χ x ^ 2) := by
        have := mul_le_mul_of_nonneg_right hκ.1 (mul_nonneg (hg x) h6); linarith
      rcases (ha x).eq_or_lt with h8 | h8
      · rw [← h8]; simp only [lt_irrefl, ite_false]; norm_num; linarith
      · simp only [h8, ite_true]
        have h9 : 0 ≤ (2 * a x * χ x ^ 2 - (|B| + 6 * a x * κ₂ ^ 2)) ^ 2 / (4 * a x) := by positivity
        have h10 : (2 * a x * χ x ^ 2 - (|B| + 6 * a x * κ₂ ^ 2)) ^ 2 / (4 * a x) =
            a x * χ x ^ 4 - (|B| + 6 * a x * κ₂ ^ 2) * χ x ^ 2 + (|B| + 6 * a x * κ₂ ^ 2) ^ 2 / (4 * a x) := by field_simp; ring
        have h11 : B * χ x ^ 2 ≤ |B| * χ x ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self B) h6
        have h12 : a x * κ ^ 2 * χ x ^ 2 ≤ a x * κ₂ ^ 2 * χ x ^ 2 := by gcongr; exact hκ.2
        have h13 : 0 ≤ a x * κ ^ 4 := by positivity
        nlinarith
    have h6 := hB χ
    rw [← quadR_mat] at h6
    have h7 : sq χ = ∑ x, χ x ^ 2 := rfl
    rw [h7]
    linarith
  have hexp : Real.exp (-(ε * sq χ) + b * ab χ) ≤ Real.exp (-(ε * sq χ) + (b + 1) * ab χ) :=
    Real.exp_le_exp.2 (by linarith)
  have hφ : ∀ y, ‖shift κ χ y‖ ≤ ab χ + κ₂ := fun y => by
    have h2 : |χ y| ≤ ab χ := Finset.single_le_sum (f := fun x => |χ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
    have h3 := norm_shift_le κ χ y
    rw [abs_of_nonneg hκ0] at h3
    linarith [hκ.2]
  have hC0 : 0 < C₀ := Real.exp_pos _
  refine ⟨h1.trans ?_, fun x => ?_⟩
  · refine (mul_le_mul_of_nonneg_left hexp hC0.le).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : 0 ≤ D * Real.exp κ₂ * C₀ := by positivity
    linarith
  · have hE : ab χ + κ₂ + 1 ≤ Real.exp (ab χ + κ₂) := Real.add_one_le_exp _
    have hE1 : 1 ≤ Real.exp (ab χ + κ₂) := Real.one_le_exp (by positivity)
    have hE2 : (ab χ + κ₂) ^ 2 ≤ 2 * Real.exp (ab χ + κ₂) := by
      have := pow_le_exp (t := ab χ + κ₂) (by positivity) 2
      simpa using this
    have hE3 : (ab χ + κ₂) ^ 3 ≤ 6 * Real.exp (ab χ + κ₂) := by
      have := pow_le_exp (t := ab χ + κ₂) (by positivity) 3
      norm_num [Nat.factorial] at this
      exact this
    have hf : ‖force4 M a g h (shift κ χ) x‖ ≤ D * Real.exp (ab χ + κ₂) := by
      rw [force4, force]
      have h2 : ‖∑ y, (M x y : ℂ) * shift κ χ y‖ ≤ (∑ x, ∑ y, |M x y|) * Real.exp (ab χ + κ₂) := by
        have h3 : ‖∑ y, (M x y : ℂ) * shift κ χ y‖ ≤ (∑ y, |M x y|) * Real.exp (ab χ + κ₂) := by
          rw [Finset.sum_mul]
          refine norm_sum_le_of_le _ fun y _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
          linarith [hφ y]
        refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        exact Finset.single_le_sum (f := fun x => ∑ y, |M x y|)
          (fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _) (Finset.mem_univ x)
      have h4 : ‖Complex.I * (3 * g x * shift κ χ x ^ 2)‖ ≤ (∑ x, 6 * g x) * Real.exp (ab χ + κ₂) := by
        rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hg x)]
        have h5 : ‖shift κ χ x‖ ^ 2 ≤ 2 * Real.exp (ab χ + κ₂) :=
          (pow_le_pow_left₀ (norm_nonneg _) (hφ x) 2).trans hE2
        have h6 : 6 * g x ≤ ∑ x, 6 * g x := Finset.single_le_sum (f := fun x => 6 * g x)
          (fun x _ => by have := hg x; positivity) (Finset.mem_univ x)
        have h7 : ‖(3 : ℂ)‖ = 3 := by norm_num
        rw [h7]
        have h8 := hg x
        calc 3 * g x * ‖shift κ χ x‖ ^ 2 ≤ 3 * g x * (2 * Real.exp (ab χ + κ₂)) := by gcongr
          _ = 6 * g x * Real.exp (ab χ + κ₂) := by ring
          _ ≤ _ := by gcongr
      have h4' : ‖4 * (a x : ℂ) * shift κ χ x ^ 3‖ ≤ (∑ x, 24 * a x) * Real.exp (ab χ + κ₂) := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha x)]
        have h5 : ‖shift κ χ x‖ ^ 3 ≤ 6 * Real.exp (ab χ + κ₂) :=
          (pow_le_pow_left₀ (norm_nonneg _) (hφ x) 3).trans hE3
        have h6 : 24 * a x ≤ ∑ x, 24 * a x := Finset.single_le_sum (f := fun x => 24 * a x)
          (fun x _ => by have := ha x; positivity) (Finset.mem_univ x)
        have h7 : ‖(4 : ℂ)‖ = 4 := by norm_num
        rw [h7]
        have h8 := ha x
        calc 4 * a x * ‖shift κ χ x‖ ^ 3 ≤ 4 * a x * (6 * Real.exp (ab χ + κ₂)) := by gcongr
          _ = 24 * a x * Real.exp (ab χ + κ₂) := by ring
          _ ≤ _ := by gcongr
      have h5 : ‖h x‖ ≤ b * Real.exp (ab χ + κ₂) := (hb x).trans (le_mul_of_one_le_right hb0 hE1)
      calc ‖h x - ∑ y, (M x y : ℂ) * shift κ χ y - Complex.I * (3 * g x * shift κ χ x ^ 2) - 4 * (a x : ℂ) * shift κ χ x ^ 3‖
          ≤ ‖h x‖ + ‖∑ y, (M x y : ℂ) * shift κ χ y‖ + ‖Complex.I * (3 * g x * shift κ χ x ^ 2)‖ +
              ‖4 * (a x : ℂ) * shift κ χ x ^ 3‖ :=
            (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
        _ ≤ D * Real.exp (ab χ + κ₂) := by rw [hD, add_mul, add_mul, add_mul]; linarith
    rw [norm_mul]
    refine (mul_le_mul hf h1 (norm_nonneg _) (by positivity)).trans ?_
    have h2 : D * Real.exp (ab χ + κ₂) * (C₀ * Real.exp (-(ε * sq χ) + b * ab χ)) =
        D * Real.exp κ₂ * C₀ * Real.exp (-(ε * sq χ) + (b + 1) * ab χ) := by
      rw [show -(ε * sq χ) + (b + 1) * ab χ = (-(ε * sq χ) + b * ab χ) + ab χ by ring, Real.exp_add (_ + _) (ab χ),
        Real.exp_add (ab χ) κ₂]; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    linarith

lemma continuous_force4 (M : ι → ι → ℝ) (a g : ι → ℝ) (h : ι → ℂ) (κ : ℝ) (x : ι) :
    Continuous fun χ : ι → ℝ => force4 M a g h (shift κ χ) x := by
  unfold force4
  exact (continuous_force M g h κ x).sub (continuous_const.mul (((continuous_apply x).comp (continuous_shift κ)).pow 3))

/-- **Cauchy's theorem for quartic and cubic potentials.** If the integral converges absolutely on the line `ℝ - i κ₁`, then it does so for
every `κ₂ ≥ κ₁` and has the same value. -/
theorem Zq_indep {A : ι → ℝ} {J : ι → ι → ℝ} {a g : ι → ℝ} (ha : ∀ x, 0 ≤ a x) (hg : ∀ x, 0 ≤ g x) {κ₁ κ₂ : ℝ} (h12 : κ₁ ≤ κ₂)
    (hconv : Convergent A J a g κ₁) (h : ι → ℂ) : Zq A J a g κ₁ h = Zq A J a g κ₂ h := by
  obtain ⟨ε, hε, C, b, hC⟩ := norm_quart_le (κ₂ := κ₂) ha hg hconv h
  rw [Zq_eq_quart, Zq_eq_quart]
  exact integral_line_indep (G := fun κ χ => quart (mat A J) a g h (shift κ χ))
    (P := fun x κ χ => force4 (mat A J) a g h (shift κ χ) x * quart (mat A J) a g h (shift κ χ)) h12
    ((integrable_dom (ι := ι) hε b).const_mul C) (continuous_quart (mat A J) a g h)
    (fun x κ => (continuous_force4 (mat A J) a g h κ x).mul (continuous_quart (mat A J) a g h κ)) (fun κ hκ χ => (hC κ hκ χ).1)
    (fun κ hκ x χ => (hC κ hκ χ).2 x) (fun κ χ x => hasDerivAt_quart_site (mat_symm A J) a g h κ χ x)
    fun κ χ => hasDerivAt_quart_kappa (mat_symm A J) a g h κ χ

/-- `Z` of Eq. (2.2) does not depend on `κ`. -/
theorem Ze_indep {A : ι → ℝ} {J : ι → ι → ℝ} {e g : ℝ} (he : 0 ≤ e) (hg : 0 < g) (r : ι → ℝ) {κ₁ κ₂ : ℝ}
    (h1 : Admissible A J κ₁ ∨ (0 ≤ κ₁ ∧ 0 < e)) (h2 : Admissible A J κ₂ ∨ (0 ≤ κ₂ ∧ 0 < e)) (lam : ι → ℂ) :
    Ze A J e g r κ₁ lam = Ze A J e g r κ₂ lam := by
  rw [Ze_eq, Ze_eq]
  rcases le_total κ₁ κ₂ with h12 | h12
  · exact Zq_indep (fun _ => he) (fun _ => hg.le) h12 (convergent_printed hg h1) _
  · exact (Zq_indep (fun _ => he) (fun _ => hg.le) h12 (convergent_printed hg h2) _).symm

/-- A small quartic term changes an absolutely convergent integral by a small amount. -/
lemma tendsto_quartic {F : (ι → ℝ) → ℂ} (hFc : Continuous F) (hF : Integrable F) (κ : ℝ) :
    Tendsto (fun e : ℝ => ∫ χ : ι → ℝ, F χ * Complex.exp (-∑ x, (e : ℂ) * shift κ χ x ^ 4)) (𝓝[>] 0) (𝓝 (∫ χ, F χ)) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (∑ _x : ι, 8 * κ ^ 4) := ⟨_, rfl⟩
  have hbd : Integrable fun χ => ‖F χ‖ * K := hF.norm.mul_const K
  have hmeas : ∀ e : ℝ, AEStronglyMeasurable (fun χ : ι → ℝ => F χ * Complex.exp (-∑ x, (e : ℂ) * shift κ χ x ^ 4)) volume :=
    fun e => (hFc.mul (continuous_quartic_factor (fun _ => e) κ)).aestronglyMeasurable
  refine tendsto_integral_filter_of_dominated_convergence (fun χ => ‖F χ‖ * K) (Eventually.of_forall hmeas) ?_ hbd
    (Eventually.of_forall fun χ => ?_)
  · have h2 : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    filter_upwards [h2, self_mem_nhdsWithin] with e he he0
    have he0' : (0 : ℝ) < e := he0
    refine Eventually.of_forall fun χ => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_quartic_factor (fun _ => e) κ χ, hK]
    refine Real.exp_le_exp.2 ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h3 := mul_nonneg he0'.le (sq_nonneg (χ x ^ 2 - 3 * κ ^ 2))
    have h4 : 0 ≤ (1 - e) * (8 * κ ^ 4) := mul_nonneg (by linarith) (by positivity)
    nlinarith
  · have h3 : Continuous fun e : ℝ => F χ * Complex.exp (-∑ x, (e : ℂ) * shift κ χ x ^ 4) := by
      refine continuous_const.mul (Complex.continuous_exp.comp ?_)
      exact (continuous_finsetSum _ fun x _ => Complex.continuous_ofReal.mul continuous_const).neg
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h4

/-- **The cubic theory is the limit `e → 0`.** -/
theorem tendsto_Ze {A : ι → ℝ} {J : ι → ι → ℝ} {g : ℝ} (hg : 0 < g) (r : ι → ℝ) {κ : ℝ} (h : Admissible A J κ) (lam : ι → ℂ) :
    Tendsto (fun e : ℝ => Ze A J e g r κ lam) (𝓝[>] 0) (𝓝 (Z A J g r κ lam)) := by
  obtain ⟨ε, hε, hs⟩ := h.stable hg
  have h1 : (fun e : ℝ => Ze A J e g r κ lam) = fun e : ℝ => ∫ χ : ι → ℝ,
      cubic (mat A J) (fun _ => g) (field g r lam) (shift κ χ) * Complex.exp (-∑ x, (e : ℂ) * shift κ χ x ^ 4) := by
    ext e; rw [Ze_eq, Zq_eq_quart]; rfl
  rw [h1, Z_eq, Zc]
  exact tendsto_quartic (continuous_cubic _ _ _ κ) (integrable_cubic hε hs _) κ

end Lines

end LeeYangCubic
