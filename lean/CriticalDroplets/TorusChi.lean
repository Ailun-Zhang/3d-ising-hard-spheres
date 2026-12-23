import CriticalDroplets.TorusCorrelations

/-!
# Theorem 3 (d) in the variables of the text, and the theorem of Lee and Yang on a torus

* `leeYang_Z`, `Z_zeros_real`: **all zeros of the partition function `Z_L(ζ)` in the plane of constant `ζ` are real**, for every coupling `g > 0` and every torus, without any premise;
* `theorem_three_d`: **Theorem 3 (d) as printed**, for the theory with the potential `i (:χ³: + λ χ)`, `Im λ > 0`, with Proposition 4 as the only premise (`WeakCoupling g₀`, `WeakSources g₀`), which is proved in `WeakCouplingTheorem` and `ClusterSources`.

The field `χ` is defined by Eq. (4.4): `χ(y) = φ(y/√g) - i/(6 g)`, where `φ` is the field of mass one with the coupling `i g` on the torus of side `L/√g`, and `λ = λ(g²) + ζ`:
* `chi g L f`: the smeared field `χ(f) = ∫ f χ d²y`; `chiMean g L λ X`: the expectation `⟨X⟩`; `corrChi`, `truncChi`: the correlation functions `⟨χ(f_1) ⋯ χ(f_n)⟩` and `⟨χ(f_1); …; χ(f_n)⟩`;
* `chiMean_exp`: the generating function `⟨exp (-i ∑ ε_i χ(f_i))⟩`; `mixed_log_chiMean`, `corrChi_eq`: the relation to the correlation functions of `φ`.

A square of side one in the units of `χ` has the side `g^(-1/2)` in the units of `φ`:
* `trunc_decay_side`: the decay for sources in squares of any side `s`; the rate does not depend on `s`; `trunc_eq_zero`: a source that vanishes gives zero.
-/

set_option linter.style.longLine false

/-! ### The theorem of Lee and Yang for the functional integral on a torus -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ComplexConjugate

set_option linter.style.longLine false

namespace TorusField

section Zeros

variable {g L : ℝ}

/-- **The partition function of the `φ³` theory on a torus has the Lee–Yang property as a function of the constant `ζ`**, for every coupling `g > 0` and every side `L > 0`: it is entire, real at real `ζ`, and its modulus
does not decrease when `ζ` moves away from the real axis. (The property holds on the lattice by Theorem 1 and is preserved in the continuum limit.) -/
theorem leeYang_Z (hg : 0 < g) (hL : 0 < L) : FreeEnergy.LeeYang fun ζ : ℂ => Z g L fun _ => ζ := by
  have h1 : ∀ m : ℕ, FreeEnergy.LeeYang fun ζ : ℂ =>
      FalseVacuum.latticeZ (m + 1) (L / (m + 1)) g (planeVarLat (L / (m + 1))) ζ / FalseVacuum.latticeN (m + 1) (L / (m + 1)) := fun m => by
    have h2 := (FalseVacuum.leeYang_latticeZ (m + 1) (a := L / (m + 1)) (g := g) (by positivity) hg (planeVarLat (L / (m + 1)))).const_mul (FalseVacuum.latticeN (m + 1) (L / (m + 1)))⁻¹
    have h3 : (fun ζ : ℂ => FalseVacuum.latticeZ (m + 1) (L / (m + 1)) g (planeVarLat (L / (m + 1))) ζ / FalseVacuum.latticeN (m + 1) (L / (m + 1))) =
        fun ζ : ℂ => (((FalseVacuum.latticeN (m + 1) (L / (m + 1)))⁻¹ : ℝ) : ℂ) * FalseVacuum.latticeZ (m + 1) (L / (m + 1)) g (planeVarLat (L / (m + 1))) ζ := by
      ext ζ; push_cast; ring
    rw [h3]; exact h2
  exact FreeEnergy.LeeYang.of_tendsto (l := atTop) (Eventually.of_forall h1) (fun ζ => (analyticOnNhd_Z_const g hL ζ (mem_univ _)).differentiableAt) fun ζ => tendsto_latticeZ g hL ζ

/-- **All zeros of the partition function in the plane of constant `ζ` are real**, for every coupling `g > 0` and every torus. -/
theorem Z_zeros_real (hg : 0 < g) (hL : 0 < L) {ζ : ℂ} (h : Z g L (fun _ => ζ) = 0) : ζ.im = 0 := by
  by_contra hζ
  have h1 : Z g L (fun _ => Complex.I) ≠ 0 := Z_ne_zero hg hL measurable_const (B := 1) (fun _ => by simp) one_pos fun _ => by simp
  exact (leeYang_Z hg hL).ne_zero ⟨Complex.I, h1⟩ hζ h

end Zeros

end TorusField

/-! ### Sources that are supported in squares of any side -/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open FalseVacuum (pd mixed halfPlaneAndDisc)

set_option linter.style.longLine false

namespace TorusField

section Sides

/-- A source: measurable, `|f| ≤ 1`, support in a square of side `s`. For `s = 1` this is `IsSource`. -/
structure IsSourceOf (s : ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  measurable : Measurable f
  abs_le : ∀ x, |f x| ≤ 1
  support : ∃ c : ℝ × ℝ, Function.support f ⊆ Icc c.1 (c.1 + s) ×ˢ Icc c.2 (c.2 + s)

lemma IsSourceOf.isBdd {s : ℝ} {f : ℝ × ℝ → ℝ} (hf : IsSourceOf s f) : IsBdd f := ⟨hf.measurable, 1, hf.abs_le⟩

lemma IsSource.isSourceOf {f : ℝ × ℝ → ℝ} (hf : IsSource f) : IsSourceOf 1 f := ⟨hf.measurable, hf.abs_le, hf.support⟩

lemma IsSourceOf.dist_le {s : ℝ} {f : ℝ × ℝ → ℝ} (hf : IsSourceOf s f) {x y : ℝ × ℝ} (hx : x ∈ Function.support f) (hy : y ∈ Function.support f) : dist x y ≤ s := by
  obtain ⟨c, hc⟩ := hf.support
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc hx
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hc hy
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, _root_.abs_le, _root_.abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma IsSourceOf.isBounded {s : ℝ} {f : ℝ × ℝ → ℝ} (hf : IsSourceOf s f) : Bornology.IsBounded (Function.support f) :=
  isBounded_iff.2 ⟨s, fun _ hx _ hy => hf.dist_le hx hy⟩

variable {g L : ℝ} {n : ℕ}

/-- If one of the sources vanishes, the truncated function vanishes. -/
lemma trunc_eq_zero (g : ℝ) (hL : 0 < L) {f : Fin n → ℝ × ℝ → ℝ} (hf : ∀ i, IsBdd (f i)) {ζ : ℂ} (hZ : Z g L (fun _ => ζ) ≠ 0) {j : Fin n} (hj : ∀ x, f j x = 0) : trunc g L f ζ = 0 := by
  set A : Fin n → Fin n → ℂ := fun i k => if i = j then 0 else if k = i then 1 else 0 with hA
  have h1 : ∀ i x, (f i x : ℂ) = ∑ k, A i k * (f k x : ℂ) := fun i x => by
    by_cases hi : i = j
    · rw [hi, hj x]; simp [hA]
    · simp [hA, hi]
  have h2 : ∀ i, ∑ k, ‖A i k‖ ≤ 1 := fun i => by
    by_cases hi : i = j
    · simp [hA, hi]
    · rw [Finset.sum_eq_single i]
      · simp [hA, hi]
      · intro k _ hk; simp [hA, hi, hk]
      · simp
  have h3 := norm_mixed_comp_le h2 (List.finRange n) (analyticAt_logZ g hL hf hZ) (M := 0) le_rfl fun m hm => by
    have h4 := hm.get (i := j) (by rw [List.length_finRange]; exact j.2) (by rw [← hm.length_eq, List.length_finRange]; exact j.2)
    exfalso; apply h4; simp [hA]
  rw [mul_zero] at h3
  rw [trunc, logZ_linMap h1 ζ]
  exact norm_le_zero_iff.1 h3

/-- The unit cells of a square with the corner `c`. -/
def scell (c : ℝ × ℝ) (a : ℕ × ℕ) : Set (ℝ × ℝ) := Ico (c.1 + a.1) (c.1 + a.1 + 1) ×ˢ Ico (c.2 + a.2) (c.2 + a.2 + 1)

/-- The truncated functions decrease with the diameter of the supports also for sources in squares of side `s`: only the constant depends on `s`. -/
theorem trunc_decay_side {g₀ : ℝ} (h : WeakCoupling g₀) (h' : WeakSources g₀) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ halfPlaneAndDisc) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ s : ℝ, 0 ≤ s → ∀ n : ℕ, ∃ C L₀ : ℝ, 0 ≤ C ∧ 0 < L₀ ∧ ∀ f : Fin (n + 1) → ℝ × ℝ → ℝ, (∀ i, IsSourceOf s (f i)) → ∀ L, L₀ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) →
      ∀ ζ ∈ K, ‖trunc g₀ L f ζ‖ ≤ C * Real.exp (-(μ * srcDiam f)) := by
  obtain ⟨μ, hμ, h1⟩ := trunc_decay h h' hK hKU
  obtain ⟨L₁, hL₁, h3⟩ := eventually_Z_ne_zero h
  refine ⟨μ, hμ, fun s hs n => ?_⟩
  obtain ⟨C, L₀, hC, h2⟩ := h1 n
  set q : ℕ := ⌊s⌋₊ + 1 with hq
  refine ⟨((q * q : ℕ) : ℝ) ^ (n + 1) * (C * Real.exp (2 * μ * s)), max L₀ L₁, by positivity, one_pos.trans_le (hL₁.trans (le_max_right _ _)), fun f hf L hL hsupp ζ hζ => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le (hL₁.trans ((le_max_right _ _).trans hL))
  have hZ := h3 L ((le_max_right _ _).trans hL) ζ (hKU hζ)
  choose c hc using fun i => (hf i).support
  -- the pieces
  set u : Fin (n + 1) × (Fin q × Fin q) → ℝ × ℝ → ℝ := fun k => (scell (c k.1) (k.2.1, k.2.2)).indicator (f k.1) with hu
  set A : Fin (n + 1) → Fin (n + 1) × (Fin q × Fin q) → ℂ := fun i k => if k.1 = i then 1 else 0 with hA
  have usub : ∀ k, Function.support (u k) ⊆ Function.support (f k.1) := fun k x hx => by
    have h4 : x ∈ scell (c k.1) (k.2.1, k.2.2) := by by_contra h5; exact hx (indicator_of_notMem h5 _)
    rw [Function.mem_support, hu] at hx
    dsimp only at hx
    rwa [indicator_of_mem h4] at hx
  have usrc : ∀ k, IsSource (u k) := fun k => by
    refine ⟨(hf k.1).measurable.indicator (measurableSet_Ico.prod measurableSet_Ico), fun x => ?_, ((c k.1).1 + (k.2.1 : ℕ), (c k.1).2 + (k.2.2 : ℕ)), fun x hx => ?_⟩
    · by_cases h4 : x ∈ scell (c k.1) (k.2.1, k.2.2)
      · simp only [hu]; rw [indicator_of_mem h4]; exact (hf k.1).abs_le x
      · simp only [hu]; rw [indicator_of_notMem h4, abs_zero]; exact zero_le_one
    · have h4 : x ∈ scell (c k.1) (k.2.1, k.2.2) := by by_contra h5; exact hx (indicator_of_notMem h5 _)
      exact ⟨Ico_subset_Icc_self h4.1, Ico_subset_Icc_self h4.2⟩
  -- the cells cover the squares
  have hcell : ∀ t c₀ : ℝ, c₀ ≤ t → t ≤ c₀ + s → ∀ b : Fin q, t ∈ Ico (c₀ + ((b : ℕ) : ℝ)) (c₀ + ((b : ℕ) : ℝ) + 1) ↔ (b : ℕ) = ⌊t - c₀⌋₊ := fun t c₀ h4 h5 b => by
    rw [eq_comm, Nat.floor_eq_iff (sub_nonneg.2 h4), mem_Ico]
    constructor
    · rintro ⟨h6, h7⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h6, h7⟩; exact ⟨by linarith, by linarith⟩
  have hfl : ∀ t c₀ : ℝ, t ≤ c₀ + s → ⌊t - c₀⌋₊ < q := fun t c₀ h5 => Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith))
  have hsum : ∀ i x, (f i x : ℂ) = ∑ k, A i k * (u k x : ℂ) := fun i x => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · by_cases hx : f i x = 0
      · rw [hx]; symm
        rw [Complex.ofReal_zero]
        refine Finset.sum_eq_zero fun a _ => ?_
        have h4 : u (i, a) x = 0 := by by_contra h5; exact usub (i, a) h5 hx
        rw [h4, Complex.ofReal_zero, mul_zero]
      · obtain ⟨⟨h4, h5⟩, h6, h7⟩ := hc i hx
        set a₀ : Fin q × Fin q := (⟨⌊x.1 - (c i).1⌋₊, hfl _ _ h5⟩, ⟨⌊x.2 - (c i).2⌋₊, hfl _ _ h7⟩) with ha₀
        have h8 : ∀ a : Fin q × Fin q, x ∈ scell (c i) (a.1, a.2) ↔ a = a₀ := fun a => by
          have e1 := hcell x.1 (c i).1 h4 h5 a.1
          have e2 := hcell x.2 (c i).2 h6 h7 a.2
          rw [scell, mem_prod, e1, e2, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
        rw [Finset.sum_eq_single a₀]
        · simp only [hA, hu, ite_true]; rw [indicator_of_mem ((h8 a₀).2 rfl), one_mul]
        · intro a _ ha
          simp only [hu]; rw [indicator_of_notMem fun h9 => ha ((h8 a).1 h9), Complex.ofReal_zero, mul_zero]
        · intro h9; exact absurd (Finset.mem_univ _) h9
    · intro j _ hj; exact Finset.sum_eq_zero fun a _ => by simp only [hA]; rw [ite_eq_right hj, zero_mul]
    · intro h4; exact absurd (Finset.mem_univ i) h4
  have hAn : ∀ i, ∑ k, ‖A i k‖ ≤ ((q * q : ℕ) : ℝ) := fun i => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [hA]
    · intro j _ hj; exact Finset.sum_eq_zero fun a _ => by simp only [hA]; rw [ite_eq_right hj, norm_zero]
    · intro h4; exact absurd (Finset.mem_univ i) h4
  have hM : (0 : ℝ) ≤ C * Real.exp (2 * μ * s) * Real.exp (-(μ * srcDiam f)) := by positivity
  have h4 := norm_mixed_comp_le hAn (List.finRange (n + 1)) (analyticAt_logZ g₀ hL0 (fun k => (usrc k).isBdd) hZ) hM fun m hm => by
    have hlen : m.length = n + 1 := by rw [← hm.length_eq, List.length_finRange]
    rw [mixed_logZ_eq_trunc g₀ hL0 (fun k => (usrc k).isBdd) hZ m hlen]
    have h5 : ∀ j : Fin (n + 1), (m.get (Fin.cast hlen.symm j)).1 = j := fun j => by
      have h6 := hm.get (i := j) (by rw [List.length_finRange]; exact j.2) (by rw [hlen]; exact j.2)
      by_contra h7
      apply h6
      simp only [hA]
      rw [ite_eq_right]
      intro h8; apply h7
      rw [show m.get (Fin.cast hlen.symm j) = m.get ⟨j, by rw [hlen]; exact j.2⟩ from rfl, h8]; simp
    set v : Fin (n + 1) → ℝ × ℝ → ℝ := fun j => u (m.get (Fin.cast hlen.symm j)) with hv
    have hvsub : ∀ j, Function.support (v j) ⊆ Function.support (f j) := fun j => by
      have h6 := usub (m.get (Fin.cast hlen.symm j))
      rwa [h5] at h6
    by_cases hz : ∃ j, ∀ x, v j x = 0
    · obtain ⟨j, hj⟩ := hz
      rw [trunc_eq_zero g₀ hL0 (f := v) (fun j => (usrc _).isBdd) hZ hj, norm_zero]; exact hM
    · push Not at hz
      -- the diameters
      have hbd : Bornology.IsBounded (⋃ i, Function.support (v i)) := by
        rw [Bornology.isBounded_iUnion]; exact fun i => (hf i).isBounded.subset (hvsub i)
      have hdiam : srcDiam f ≤ srcDiam v + 2 * s := by
        refine diam_le_of_forall_dist_le (add_nonneg (srcDiam_nonneg v) (by positivity)) fun x hx y hy => ?_
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        obtain ⟨x', hx'⟩ := hz i
        obtain ⟨y', hy'⟩ := hz j
        have d1 := (hf i).dist_le hi (hvsub i hx')
        have d2 := (hf j).dist_le (hvsub j hy') hj
        have d3 : dist x' y' ≤ srcDiam v := dist_le_diam_of_mem hbd (mem_iUnion.2 ⟨i, hx'⟩) (mem_iUnion.2 ⟨j, hy'⟩)
        have d4 := dist_triangle4 x x' y' y
        linarith
      refine (h2 v (fun j => usrc _) L ((le_max_left _ _).trans hL) (fun j => (hvsub j).trans (hsupp j)) ζ hζ).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
      nlinarith
  rw [trunc, logZ_linMap hsum ζ]
  refine h4.trans (le_of_eq ?_)
  rw [List.length_finRange]; ring

end Sides

end TorusField

/-! ### Theorem 3 (d) in the variables of the text: the field `χ` and the linear coupling `λ` -/

open FalseVacuum (pd mixed halfPlaneAndDisc lamR)

set_option linter.style.longLine false

namespace TorusField

/-! #### Definitions -/

section ChiDefs

/-- A function of the coordinates `y = √g x` as a function of `x`. -/
noncomputable def scale (g : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := f (Real.sqrt g * x.1, Real.sqrt g * x.2)

/-- **The smeared field `χ(f) = ∫ f χ d²y`** on the torus of side `L`, in the units of the theory with the potential `i (:χ³: + λ χ)`. By Eq. (4.4) `χ(y) = φ(y/√g) - i/(6 g)`, where `φ` is the field of mass one with
the coupling `i g` on the torus of side `L/√g`. -/
noncomputable def chi (g L : ℝ) (f : ℝ × ℝ → ℝ) (ξ : Noise) : ℂ := g * (phi (L / Real.sqrt g) (scale g f) ξ : ℂ) - Complex.I / (6 * g) * ((∫ y in box L, f y : ℝ) : ℂ)

/-- **The expectation `⟨X⟩` in the theory with the potential `i (:χ³: + λ χ)` on the torus of side `L`**: the functional integral of `φ` with `ζ = λ - λ(g²)`, Eq. (4.4). -/
noncomputable def chiMean (g L : ℝ) (lam : ℂ) (X : Noise → ℂ) : ℂ :=
  (∫ ξ, X ξ * Complex.exp (-(Complex.I * g * (cubic (L / Real.sqrt g) ξ + smeared (L / Real.sqrt g) (fun _ => lam - lamR (g ^ 2)) ξ))) ∂noise) / Z g (L / Real.sqrt g) fun _ => lam - lamR (g ^ 2)

/-- The correlation function `⟨χ(f_1) ⋯ χ(f_n)⟩`. -/
noncomputable def corrChi {n : ℕ} (g L : ℝ) (f : Fin n → ℝ × ℝ → ℝ) (lam : ℂ) : ℂ := chiMean g L lam fun ξ => ∏ i, chi g L (f i) ξ

/-- The truncated correlation function `⟨χ(f_1); …; χ(f_n)⟩ = iⁿ ∂ⁿ/∂ε_1 ⋯ ∂ε_n log ⟨exp (-i ∑ ε_i χ(f_i))⟩` at `ε = 0`. -/
noncomputable def truncChi {n : ℕ} (g L : ℝ) (f : Fin n → ℝ × ℝ → ℝ) (lam : ℂ) : ℂ :=
  Complex.I ^ n * mixed (List.finRange n) (fun ε => Complex.log (chiMean g L lam fun ξ => Complex.exp (-(Complex.I * ∑ i, ε i * chi g L (f i) ξ)))) 0

end ChiDefs

/-! #### The change of units -/

section Scale

variable {g : ℝ} {f : ℝ × ℝ → ℝ}

lemma measurable_scale (hf : Measurable f) : Measurable (scale g f) :=
  hf.comp ((measurable_fst.const_mul _).prodMk (measurable_snd.const_mul _))

lemma isTest_scale (hg : 0 < g) (hf : IsTest f) : IsTest (scale g f) := by
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  obtain ⟨B, hB⟩ := hf.bound
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).1 hf.support
  refine ⟨measurable_scale hf.measurable, ⟨B, fun x => hB _⟩, (isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).2 ⟨r / Real.sqrt g, fun x hx => ?_⟩⟩
  have h1 : (Real.sqrt g * x.1, Real.sqrt g * x.2) ∈ closedBall (0 : ℝ × ℝ) r := hr hx
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs] at h1
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, le_div_iff₀ hs, le_div_iff₀ hs]
  exact ⟨by rw [mul_comm]; exact h1.1, by rw [mul_comm]; exact h1.2⟩

lemma isSourceOf_scale (hg : 0 < g) (hf : IsSource f) : IsSourceOf (1 / Real.sqrt g) (scale g f) := by
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  obtain ⟨c, hc⟩ := hf.support
  refine ⟨measurable_scale hf.measurable, fun x => hf.abs_le _, (c.1 / Real.sqrt g, c.2 / Real.sqrt g), fun x hx => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc (show (Real.sqrt g * x.1, Real.sqrt g * x.2) ∈ Function.support f from hx)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [div_le_iff₀ hs, mul_comm]; exact h1
  · dsimp only; rw [← add_div, le_div_iff₀ hs, mul_comm]; exact h2
  · rw [div_le_iff₀ hs, mul_comm]; exact h3
  · dsimp only; rw [← add_div, le_div_iff₀ hs, mul_comm]; exact h4

lemma support_scale_subset (hg : 0 < g) {L : ℝ} (hf : Function.support f ⊆ box (L / 2)) : Function.support (scale g f) ⊆ box (L / Real.sqrt g / 2) := fun x hx => by
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hf (show (Real.sqrt g * x.1, Real.sqrt g * x.2) ∈ Function.support f from hx)
  have e1 : L / Real.sqrt g / 2 / 2 = L / 2 / 2 / Real.sqrt g := by ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [e1, ← neg_div, div_lt_iff₀ hs, mul_comm]; exact h1
  · rw [e1, le_div_iff₀ hs, mul_comm]; exact h2
  · rw [e1, ← neg_div, div_lt_iff₀ hs, mul_comm]; exact h3
  · rw [e1, le_div_iff₀ hs, mul_comm]; exact h4

/-- Distances in the two units. -/
lemma srcDiam_scale (hg : 0 < g) {ι : Type*} [Finite ι] {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i, IsSource (f i)) : srcDiam f ≤ Real.sqrt g * srcDiam fun i => scale g (f i) := by
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  have hbd : Bornology.IsBounded (⋃ i, Function.support (scale g (f i))) := by
    rw [Bornology.isBounded_iUnion]; exact fun i => (isSourceOf_scale hg (hf i)).isBounded
  refine diam_le_of_forall_dist_le (mul_nonneg hs.le (srcDiam_nonneg _)) fun x hx y hy => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  have hin : ∀ (k : ι) (z : ℝ × ℝ), z ∈ Function.support (f k) → ((z.1 / Real.sqrt g, z.2 / Real.sqrt g) : ℝ × ℝ) ∈ ⋃ i, Function.support (scale g (f i)) := fun k z hz => by
    refine mem_iUnion.2 ⟨k, ?_⟩
    change f k (Real.sqrt g * (z.1 / Real.sqrt g), Real.sqrt g * (z.2 / Real.sqrt g)) ≠ 0
    rw [mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']; exact hz
  have h1 : dist ((x.1 / Real.sqrt g, x.2 / Real.sqrt g) : ℝ × ℝ) (y.1 / Real.sqrt g, y.2 / Real.sqrt g) ≤ srcDiam fun i => scale g (f i) := dist_le_diam_of_mem hbd (hin i x hi) (hin j y hj)
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, ← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hs, div_le_iff₀ hs, div_le_iff₀ hs] at h1
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by rw [mul_comm]; exact h1.1, by rw [mul_comm]; exact h1.2⟩

/-- For large `L` the integral over the torus is the integral over the plane. -/
lemma eventually_integral_box (hf : IsTest f) : ∀ᶠ L : ℝ in atTop, ∫ y in box L, f y = ∫ y, f y := by
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).1 hf.support
  filter_upwards [eventually_gt_atTop (2 * |r|)] with L hL
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  by_contra h
  apply hx
  have h1 : x ∈ closedBall (0 : ℝ × ℝ) r := hr h
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 := abs_le.1 (h1.1.trans (le_abs_self r))
  have h3 := abs_le.1 (h1.2.trans (le_abs_self r))
  exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩

end Scale

end TorusField

/-! ### The correlation functions of `χ` -/

set_option linter.style.longLine false

namespace TorusField

section Generating

variable {g L : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ × ℝ → ℝ}

omit [DecidableEq ι] in
/-- The linear term of the exponent with sources. -/
lemma smeared_srcFun (hL : 0 < L) (hf : ∀ i, IsBdd (f i)) (ζ : ℂ) (ε : ι → ℂ) :
    ∀ᵐ ξ ∂noise, smeared L (srcFun f ζ ε) ξ = smeared L (fun _ => ζ) ξ + ∑ i, ε i * (phi L (f i) ξ : ℂ) := by
  have hf' : ∀ k : Option ι, IsBdd ((fun o : Option ι => o.elim one2 f) k) := fun k => by cases k with
    | none => exact isBdd_one2
    | some k => exact hf k
  have h1 := smeared_lincomb hL hf' fun o : Option ι => o.elim ζ ε
  have h2 : (fun x => ∑ k : Option ι, (fun o : Option ι => o.elim ζ ε) k * (((fun o : Option ι => o.elim one2 f) k x : ℝ) : ℂ)) = srcFun f ζ ε := by
    ext x; rw [Fintype.sum_option]; simp [srcFun, one2]
  rw [h2] at h1
  have h3 := smeared_lincomb hL (κ := Unit) (f := fun _ => one2) (fun _ => isBdd_one2) fun _ => ζ
  have h4 : (fun x => ∑ _k : Unit, ζ * ((one2 x : ℝ) : ℂ)) = fun _ => ζ := by ext x; simp [one2]
  rw [h4] at h3
  filter_upwards [h1, h3] with ξ e1 e2
  rw [e1, e2, Fintype.sum_option]; simp

omit [DecidableEq ι] in
/-- **The generating function of `χ`**: `⟨exp (-i ∑ ε_i χ(f_i))⟩ = Z[ζ + ∑ ε_i f_i]/Z(ζ) · exp (-∑ ε_i ∫ f_i/(6 g))`. -/
theorem chiMean_exp (g L : ℝ) (hL : 0 < L / Real.sqrt g) (hf : ∀ i, IsBdd (scale g (f i))) (hg : g ≠ 0) (lam : ℂ) (ε : ι → ℂ) :
    chiMean g L lam (fun ξ => Complex.exp (-(Complex.I * ∑ i, ε i * chi g L (f i) ξ))) =
      Z g (L / Real.sqrt g) (srcFun (fun i => scale g (f i)) (lam - lamR (g ^ 2)) ε) / (Z g (L / Real.sqrt g) fun _ => lam - lamR (g ^ 2)) *
        Complex.exp (∑ i, -(((∫ y in box L, f i y : ℝ) : ℂ) / (6 * g)) * ε i) := by
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg
  have key : ∫ ξ, Complex.exp (-(Complex.I * ∑ i, ε i * chi g L (f i) ξ)) *
        Complex.exp (-(Complex.I * g * (cubic (L / Real.sqrt g) ξ + smeared (L / Real.sqrt g) (fun _ => lam - lamR (g ^ 2)) ξ))) ∂noise =
      Z g (L / Real.sqrt g) (srcFun (fun i => scale g (f i)) (lam - lamR (g ^ 2)) ε) * Complex.exp (∑ i, -(((∫ y in box L, f i y : ℝ) : ℂ) / (6 * g)) * ε i) := by
    rw [Z, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [smeared_srcFun hL hf (lam - lamR (g ^ 2)) ε] with ξ hξ
    rw [hξ, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have h1 : ∑ i, ε i * chi g L (f i) ξ = g * ∑ i, ε i * (phi (L / Real.sqrt g) (scale g (f i)) ξ : ℂ) + ∑ i, -(Complex.I / (6 * g) * ((∫ y in box L, f i y : ℝ) : ℂ)) * ε i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [chi]; ring
    have h2 : ∑ i, -(Complex.I / (6 * g) * ((∫ y in box L, f i y : ℝ) : ℂ)) * ε i = Complex.I * ∑ i, -(((∫ y in box L, f i y : ℝ) : ℂ) / (6 * g)) * ε i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]
    linear_combination -(∑ i, -(((∫ y in box L, f i y : ℝ) : ℂ) / (6 * g)) * ε i) * Complex.I_sq
  rw [chiMean, key]; ring

/-! #### Linear functions of the sources -/

lemma pd_linear (c : ι → ℂ) (j : ι) (ε : ι → ℂ) : pd j (fun ε => ∑ i, c i * ε i) ε = c j := by
  set A : (ι → ℂ) →L[ℂ] ℂ := ∑ i, c i • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i with hA
  have h1 : (fun ε : ι → ℂ => ∑ i, c i * ε i) = A := by
    ext ε; rw [hA, _root_.sum_apply]; exact Finset.sum_congr rfl fun i _ => by rw [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have h2 : pd j (A : (ι → ℂ) → ℂ) ε = fderiv ℂ A ε (Pi.single j 1) := rfl
  rw [h1, h2, ContinuousLinearMap.fderiv, ← h1]
  beta_reduce
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · simp

omit [DecidableEq ι] in
lemma analyticAt_linear (c : ι → ℂ) (ε : ι → ℂ) : AnalyticAt ℂ (fun ε : ι → ℂ => ∑ i, c i * ε i) ε :=
  Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt ε)

lemma mixed_linear_two (c : ι → ℂ) (i j : ι) (l : List ι) : mixed (i :: j :: l) (fun ε => ∑ i, c i * ε i) 0 = 0 := by
  have h1 : pd i (fun ε : ι → ℂ => ∑ i, c i * ε i) = fun _ => c i := funext fun ε => pd_linear c i ε
  have h2 : pd j (fun _ : ι → ℂ => c i) = 0 := by
    ext ε
    have h3 : pd j (fun _ : ι → ℂ => c i) ε = fderiv ℂ (fun _ : ι → ℂ => c i) ε (Pi.single j 1) := rfl
    rw [h3, fderiv_fun_const]; rfl
  rw [show mixed (i :: j :: l) (fun ε : ι → ℂ => ∑ i, c i * ε i) 0 = mixed l (pd j (pd i fun ε => ∑ i, c i * ε i)) 0 from rfl, h1, h2, mixed_zero_fun]; rfl

/-- **The truncated functions of `χ` and of `φ`** differ by a term of first order only. -/
theorem mixed_log_chiMean (g L : ℝ) (hL : 0 < L / Real.sqrt g) (hf : ∀ i, IsBdd (scale g (f i))) (hg : g ≠ 0) {lam : ℂ} (hZ : Z g (L / Real.sqrt g) (fun _ => lam - lamR (g ^ 2)) ≠ 0) (l : List ι) :
    mixed l (fun ε => Complex.log (chiMean g L lam fun ξ => Complex.exp (-(Complex.I * ∑ i, ε i * chi g L (f i) ξ)))) 0 =
      mixed l (logZ g (L / Real.sqrt g) (fun i => scale g (f i)) (lam - lamR (g ^ 2))) 0 + mixed l (fun ε => ∑ i, -(((∫ y in box L, f i y : ℝ) : ℂ) / (6 * g)) * ε i) 0 := by
  set c : ι → ℂ := fun i => -(((∫ y in box L, f i y : ℝ) : ℂ) / (6 * g)) with hc
  set Γ := logZ g (L / Real.sqrt g) (fun i => scale g (f i)) (lam - lamR (g ^ 2)) with hΓ
  have a1 : AnalyticAt ℂ Γ 0 := analyticAt_logZ g hL hf hZ
  have a2 := analyticAt_linear c 0
  rw [← mixed_add l a1 a2]
  refine mixed_congr l ?_
  -- near `ε = 0` the ratio is not zero, and the exponent is small
  have h1 : ContinuousAt (fun ε : ι → ℂ => Z g (L / Real.sqrt g) (srcFun (fun i => scale g (f i)) (lam - lamR (g ^ 2)) ε) / Z g (L / Real.sqrt g) fun _ => lam - lamR (g ^ 2)) 0 :=
    ((analyticOnNhd_Z_src g hL hf _ 0 (mem_univ _)).continuousAt).div_const _
  have h2 : Z g (L / Real.sqrt g) (srcFun (fun i => scale g (f i)) (lam - lamR (g ^ 2)) 0) / (Z g (L / Real.sqrt g) fun _ => lam - lamR (g ^ 2)) ≠ 0 := by
    rw [srcFun_zero, div_self hZ]; exact one_ne_zero
  have h3 : ContinuousAt (fun ε => Γ ε + ∑ i, c i * ε i) 0 := a1.continuousAt.add a2.continuousAt
  have h4 : Γ 0 + ∑ i, c i * (0 : ι → ℂ) i = 0 := by rw [hΓ, logZ, srcFun_zero, div_self hZ, Complex.log_one]; simp
  filter_upwards [h1.eventually_ne h2, Metric.tendsto_nhds.1 h3 1 one_pos] with ε e1 e2
  rw [h4, dist_zero_right] at e2
  have e3 := abs_le.1 ((Complex.abs_im_le_norm (Γ ε + ∑ i, c i * ε i)).trans e2.le)
  have e4 := Real.pi_gt_three
  have e5 : Complex.exp (Γ ε) = Z g (L / Real.sqrt g) (srcFun (fun i => scale g (f i)) (lam - lamR (g ^ 2)) ε) / Z g (L / Real.sqrt g) fun _ => lam - lamR (g ^ 2) := by
    rw [hΓ, logZ, Complex.exp_log e1]
  rw [chiMean_exp g L hL hf hg, ← e5, ← Complex.exp_add, Complex.log_exp (by linarith) (by linarith)]

end Generating

/-! #### The full correlation functions -/

section Full

variable {g L : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ × ℝ → ℝ}

omit [DecidableEq ι] in
/-- Products of smeared fields are integrable with the weight. -/
lemma integrable_prod_weight (g : ℝ) (hL : 0 < L) (hf : ∀ i, IsBdd (f i)) (ζ : ℂ) (t : Finset ι) :
    Integrable (fun ξ => (∏ i ∈ t, (phi L (f i) ξ : ℂ)) * Complex.exp (-(Complex.I * g * (cubic L ξ + smeared L (fun _ => ζ) ξ)))) noise := by
  have hf' : ∀ k : Option ι, IsBdd ((fun o : Option ι => o.elim one2 f) k) := fun k => by cases k with
    | none => exact isBdd_one2
    | some k => exact hf k
  have h3 := smeared_lincomb hL (κ := Unit) (f := fun _ => one2) (fun _ => isBdd_one2) fun _ => ζ
  have h4 : (fun x => ∑ _k : Unit, ζ * ((one2 x : ℝ) : ℂ)) = fun _ => ζ := by ext x; simp [one2]
  rw [h4] at h3
  have hm1 : AEStronglyMeasurable (smeared L fun _ => ζ) noise :=
    (((Complex.continuous_ofReal.comp_aestronglyMeasurable (memLp_phi hL isBdd_one2).aestronglyMeasurable).const_mul ζ)).congr (by filter_upwards [h3] with ξ e; rw [e]; simp)
  have hm2 : AEStronglyMeasurable (fun ξ => ∏ i ∈ t, (phi L (f i) ξ : ℂ)) noise :=
    Finset.aestronglyMeasurable_fun_prod t fun i _ => Complex.continuous_ofReal.comp_aestronglyMeasurable (memLp_phi hL (hf i)).aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (fun ξ => Complex.exp (-(Complex.I * g * (cubic L ξ + smeared L (fun _ => ζ) ξ)))) noise :=
    Complex.continuous_exp.comp_aestronglyMeasurable (((Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_cubic hL)).add hm1).const_mul _).neg
  refine (integrable_exp_sum_abs_phi hL hf' (1 + |g| * ‖ζ‖)).mono' (hm2.mul hm3) ?_
  filter_upwards [h3] with ξ e
  rw [norm_mul, e]
  have e1 : ‖∏ i ∈ t, (phi L (f i) ξ : ℂ)‖ ≤ Real.exp (∑ i, |phi L (f i) ξ|) := by
    rw [norm_prod]
    calc ∏ i ∈ t, ‖(phi L (f i) ξ : ℂ)‖ ≤ ∏ i ∈ t, Real.exp |phi L (f i) ξ| := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
          rw [Complex.norm_real, Real.norm_eq_abs]; linarith [Real.add_one_le_exp |phi L (f i) ξ|]
      _ = Real.exp (∑ i ∈ t, |phi L (f i) ξ|) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _)
  have e2 : ‖Complex.exp (-(Complex.I * g * (cubic L ξ + ∑ _k : Unit, ζ * (phi L one2 ξ : ℂ))))‖ ≤ Real.exp (|g| * ‖ζ‖ * |phi L one2 ξ|) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have e3 : (-(Complex.I * g * (cubic L ξ + ∑ _k : Unit, ζ * (phi L one2 ξ : ℂ)))).re = (-(Complex.I * g * (ζ * (phi L one2 ξ : ℂ)))).re := by simp [Complex.mul_re, Complex.mul_im]
    rw [e3]
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    simp; ring
  have e4 : ∑ k : Option ι, |phi L ((fun o : Option ι => o.elim one2 f) k) ξ| = |phi L one2 ξ| + ∑ i, |phi L (f i) ξ| := Fintype.sum_option _
  refine (mul_le_mul e1 e2 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, e4]
  refine Real.exp_le_exp.2 ?_
  have e5 : 0 ≤ ∑ i, |phi L (f i) ξ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e6 : 0 ≤ |g| * ‖ζ‖ * ∑ i, |phi L (f i) ξ| := by positivity
  have e7 := abs_nonneg (phi L one2 ξ)
  nlinarith

/-- **The correlation functions of `χ` are finite sums of those of `φ`.** -/
theorem corrChi_eq (g L : ℝ) (hL : 0 < L / Real.sqrt g) {n : ℕ} {f : Fin n → ℝ × ℝ → ℝ} (hf : ∀ i, IsBdd (scale g (f i))) (lam : ℂ) :
    corrChi g L f lam = ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, (g : ℂ) ^ t.card * (∏ i ∈ Finset.univ \ t, -(Complex.I / (6 * g) * ((∫ y in box L, f i y : ℝ) : ℂ))) *
      corrL g (L / Real.sqrt g) (fun i => scale g (f i)) t.toList (lam - lamR (g ^ 2)) := by
  have h1 : ∀ ξ, ∏ i, chi g L (f i) ξ = ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
      (g : ℂ) ^ t.card * (∏ i ∈ Finset.univ \ t, -(Complex.I / (6 * g) * ((∫ y in box L, f i y : ℝ) : ℂ))) * ∏ i ∈ t, (phi (L / Real.sqrt g) (scale g (f i)) ξ : ℂ) := fun ξ => by
    have h2 : ∀ i, chi g L (f i) ξ = g * (phi (L / Real.sqrt g) (scale g (f i)) ξ : ℂ) + -(Complex.I / (6 * g) * ((∫ y in box L, f i y : ℝ) : ℂ)) := fun i => by rw [chi]; ring
    simp_rw [h2]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]; ring
  rw [corrChi, chiMean]
  simp_rw [h1, Finset.sum_mul]
  have h3 : ∀ t : Finset (Fin n), Integrable (fun ξ => (g : ℂ) ^ t.card * (∏ i ∈ Finset.univ \ t, -(Complex.I / (6 * g) * ((∫ y in box L, f i y : ℝ) : ℂ))) *
      (∏ i ∈ t, (phi (L / Real.sqrt g) (scale g (f i)) ξ : ℂ)) * Complex.exp (-(Complex.I * g * (cubic (L / Real.sqrt g) ξ + smeared (L / Real.sqrt g) (fun _ => lam - lamR (g ^ 2)) ξ)))) noise := fun t => by
    refine ((integrable_prod_weight g hL hf (lam - lamR (g ^ 2)) t).const_mul ((g : ℂ) ^ t.card * ∏ i ∈ Finset.univ \ t, -(Complex.I / (6 * g) * ((∫ y in box L, f i y : ℝ) : ℂ)))).congr
      (Eventually.of_forall fun ξ => ?_)
    beta_reduce; ring
  rw [integral_finsetSum _ fun t _ => h3 t, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [corrL, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [Finset.prod_map_toList]; ring

end Full

end TorusField

/-! ### Theorem 3 (d) as printed -/

set_option linter.style.longLine false

namespace TorusField

section Transfer

/-- A family that converges in the variables of `φ` converges in the variables of `χ`: `L` is replaced by `L/r` and `ζ` by `λ - a`. -/
lemma Good.transfer {H : ℝ → ℂ → ℂ} (hH : Good H) {r : ℝ} (hr : 0 < r) (a : ℝ) {H' : ℝ → ℂ → ℂ} (he : ∀ᶠ L in atTop, ∀ lam : ℂ, 0 < lam.im → H' L lam = H (L / r) (lam - a)) :
    ∃ S : ℂ → ℂ, DifferentiableOn ℂ S {lam | 0 < lam.im} ∧ TendstoLocallyUniformlyOn H' S atTop {lam | 0 < lam.im} := by
  obtain ⟨T, hT, hc⟩ := hH.exists_limit
  have hmap : ∀ lam : ℂ, 0 < lam.im → lam - a ∈ halfPlaneAndDisc := fun lam hl => Or.inl (by simpa using hl)
  refine ⟨fun lam => T (lam - a), hT.comp (differentiableOn_id.sub_const _) fun lam hl => hmap lam hl, fun u hu lam hl => ?_⟩
  obtain ⟨t, ht, h1⟩ := hc u hu (lam - a) (hmap lam hl)
  have hcont : ContinuousWithinAt (fun lam : ℂ => lam - (a : ℂ)) {lam | 0 < lam.im} lam := (by fun_prop : Continuous fun lam : ℂ => lam - (a : ℂ)).continuousWithinAt
  have ht' : (fun lam : ℂ => lam - (a : ℂ)) ⁻¹' t ∈ 𝓝[{lam : ℂ | 0 < lam.im}] lam := (hcont.tendsto_nhdsWithin fun lam hl => hmap lam hl) ht
  refine ⟨(fun lam : ℂ => lam - (a : ℂ)) ⁻¹' t ∩ {lam | 0 < lam.im}, inter_mem ht' self_mem_nhdsWithin, ?_⟩
  have h2 : Tendsto (fun L : ℝ => L / r) atTop atTop := tendsto_id.atTop_div_const hr
  filter_upwards [h2.eventually h1, he] with L e1 e2 y hy
  rw [e2 y hy.2]; exact e1 _ hy.1

variable {g₀ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The correlation functions of `φ` for every list of sources. -/
lemma good_corrL (h : WeakCoupling g₀) (h' : WeakSources g₀) {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i, IsTest (f i)) (l : List ι) : Good fun L ζ => corrL g₀ L f l ζ := by
  obtain ⟨L₀, hL₀, h2⟩ := eventually_Z_ne_zero h
  have a1 : AnFam fun L ζ => logZ g₀ L f ζ := by
    filter_upwards [eventually_ge_atTop L₀] with L hL ζ hζ using analyticAt_logZ g₀ (one_pos.trans_le (hL₀.trans hL)) (fun i => (hf i).isBdd) (h2 L hL ζ hζ)
  have a2 : AnFam fun (_ : ℝ) (_ : ℂ) (_ : ι → ℂ) => (1 : ℂ) := Eventually.of_forall fun _ _ _ => analyticAt_const
  have a3 : ∀ᶠ L in atTop, ∀ ζ ∈ halfPlaneAndDisc, logZ g₀ L f ζ 0 = 0 := by
    filter_upwards [eventually_ge_atTop L₀] with L hL ζ hζ
    rw [logZ, srcFun_zero, div_self (h2 L hL ζ hζ), Complex.log_one]
  have a5 := good_mixed_exp l a2 a1 a3 (fun m _ => good_const _) fun m _ => good_mixed_test h h' hf m
  have hgc : (-(Complex.I * g₀) : ℂ) ≠ 0 := neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h.pos.ne'))
  refine (a5.const_mul (((-(Complex.I * g₀)) ^ l.length)⁻¹)).congr ?_
  filter_upwards [eventually_ge_atTop L₀] with L hL ζ hζ
  have hL0 : 0 < L := one_pos.trans_le (hL₀.trans hL)
  have hZ := h2 L hL ζ hζ
  have e1 := mixed_Z_eq_corr g₀ hL0 (fun i => (hf i).isBdd) ζ l
  have e2 : mixed l (fun ε => 1 * Complex.exp (logZ g₀ L f ζ ε)) 0 = mixed l (fun ε => Z g₀ L (srcFun f ζ ε) / Z g₀ L fun _ => ζ) 0 := by
    refine mixed_congr _ ?_
    have hc : ContinuousAt (fun ε : ι → ℂ => Z g₀ L (srcFun f ζ ε) / Z g₀ L fun _ => ζ) 0 := ((analyticOnNhd_Z_src g₀ hL0 (fun i => (hf i).isBdd) ζ 0 (mem_univ _)).continuousAt).div_const _
    have h0 : Z g₀ L (srcFun f ζ 0) / (Z g₀ L fun _ => ζ) ≠ 0 := by rw [srcFun_zero, div_self hZ]; exact one_ne_zero
    filter_upwards [hc.eventually_ne h0] with ε hε
    rw [one_mul, logZ, Complex.exp_log hε]
  rw [e2, e1, inv_mul_cancel_left₀ (pow_ne_zero _ hgc)]

end Transfer

section Printed

variable {g : ℝ}

/-- The truncated functions of `χ` in terms of those of `φ`, for `Im λ > 0` and every `L > 0`. -/
lemma truncChi_eq (hg : 0 < g) {L : ℝ} (hL : 0 < L) {n : ℕ} {f : Fin n → ℝ × ℝ → ℝ} (hf : ∀ i, IsBdd (scale g (f i))) {lam : ℂ} (hl : 0 < lam.im) :
    truncChi g L f lam = Complex.I ^ n * (trunc g (L / Real.sqrt g) (fun i => scale g (f i)) (lam - lamR (g ^ 2)) +
      mixed (List.finRange n) (fun ε => ∑ i, -(((∫ y in box L, f i y : ℝ) : ℂ) / (6 * g)) * ε i) 0) := by
  have hL' : 0 < L / Real.sqrt g := div_pos hL (Real.sqrt_pos.2 hg)
  have hZ : Z g (L / Real.sqrt g) (fun _ => lam - lamR (g ^ 2)) ≠ 0 :=
    Z_ne_zero hg hL' measurable_const (B := ‖lam - lamR (g ^ 2)‖) (fun _ => le_rfl) hl fun _ => by simp
  rw [truncChi, mixed_log_chiMean g L hL' hf hg.ne' hZ, trunc]

/-- **THEOREM 3 (d) AS PRINTED, WITH PROPOSITION 4 AS THE ONLY PREMISE.** The theory with the potential `i (:χ³: + λ χ)` on tori of side `L`, `Im λ > 0`. By Eq. (4.4) it is the theory of `φ` with mass one and the coupling
`i g₀` in other units, `χ(y) = φ(y/√g₀) - i/(6 g₀)`, `λ = λ(g₀²) + ζ` (`chi`, `chiMean`).
1. For bounded measurable functions `f_1, …, f_n` of bounded support the correlation functions `⟨χ(f_1) ⋯ χ(f_n)⟩` converge for `L → ∞`, locally uniformly in `λ`, and the limits are analytic in `λ`.
2. The same holds for the truncated correlation functions `⟨χ(f_1); …; χ(f_n)⟩`.
3. For every compact set `K` in the half-plane there is a rate `μ > 0` that does not depend on `n`, and for every `n` a constant `C`, such that for `|f_i| ≤ 1`, each supported in a square of side one, the truncated functions in
   the infinite plane are at most `C exp (-μ R)` for all `λ ∈ K`, `R` the diameter of the union of the supports. The same holds on all tori of side `L ≥ L₀(n)` if the supports lie in `(-L/4, L/4]²`. -/
theorem theorem_three_d {g₀ : ℝ} (h : WeakCoupling g₀) (h' : WeakSources g₀) :
    (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ S : ℂ → ℂ, DifferentiableOn ℂ S {lam | 0 < lam.im} ∧ TendstoLocallyUniformlyOn (fun L lam => corrChi g₀ L f lam) S atTop {lam | 0 < lam.im}) ∧
    (∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsTest (f i)) → ∃ T : ℂ → ℂ, DifferentiableOn ℂ T {lam | 0 < lam.im} ∧ TendstoLocallyUniformlyOn (fun L lam => truncChi g₀ L f lam) T atTop {lam | 0 < lam.im}) ∧
    ∀ K : Set ℂ, IsCompact K → (∀ lam ∈ K, 0 < lam.im) → ∃ μ : ℝ, 0 < μ ∧ ∀ n : ℕ, 1 ≤ n → ∃ C L₀ : ℝ, ∀ f : Fin n → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → ∀ lam ∈ K,
      (∀ a, Tendsto (fun L => truncChi g₀ L f lam) atTop (𝓝 a) → ‖a‖ ≤ C * Real.exp (-(μ * srcDiam f))) ∧
      ∀ L, L₀ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) → ‖truncChi g₀ L f lam‖ ≤ C * Real.exp (-(μ * srcDiam f)) := by
  have hg := h.pos
  have hs : 0 < Real.sqrt g₀ := Real.sqrt_pos.2 hg
  refine ⟨fun n f hf => ?_, fun n f hf => ?_, fun K hK hKim => ?_⟩
  · -- the correlation functions
    have hf' : ∀ i, IsTest (scale g₀ (f i)) := fun i => isTest_scale hg (hf i)
    have h1 : Good fun L ζ => ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, (g₀ : ℂ) ^ t.card * (∏ i ∈ Finset.univ \ t, -(Complex.I / (6 * g₀) * ((∫ y, f i y : ℝ) : ℂ))) *
        corrL g₀ L (fun i => scale g₀ (f i)) t.toList ζ := good_sum _ fun t _ => (good_corrL h h' hf' t.toList).const_mul _
    refine h1.transfer hs (lamR (g₀ ^ 2)) ?_
    filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i => eventually_integral_box (hf i)] with L hL hbox lam _
    rw [corrChi_eq g₀ L (div_pos hL hs) (fun i => (hf' i).isBdd)]
    simp only [hbox]
  · -- the truncated ones
    have hf' : ∀ i, IsTest (scale g₀ (f i)) := fun i => isTest_scale hg (hf i)
    have h1 : Good fun L ζ => Complex.I ^ n * (mixed (List.finRange n) (logZ g₀ L (fun i => scale g₀ (f i)) ζ) 0 +
        mixed (List.finRange n) (fun ε => ∑ i, -(((∫ y, f i y : ℝ) : ℂ) / (6 * g₀)) * ε i) 0) :=
      ((good_mixed_test h h' hf' (List.finRange n)).add (good_const _)).const_mul _
    refine h1.transfer hs (lamR (g₀ ^ 2)) ?_
    filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i => eventually_integral_box (hf i)] with L hL hbox lam hl
    rw [truncChi_eq hg hL (fun i => (hf' i).isBdd) hl, trunc]
    simp only [hbox]
  · -- decay
    have hK' : IsCompact ((fun lam : ℂ => lam - (lamR (g₀ ^ 2) : ℂ)) '' K) := hK.image (by fun_prop)
    have hKU : (fun lam : ℂ => lam - (lamR (g₀ ^ 2) : ℂ)) '' K ⊆ halfPlaneAndDisc := by
      rintro _ ⟨lam, hl, rfl⟩; exact Or.inl (by simpa using hKim lam hl)
    obtain ⟨μ₀, hμ₀, hd⟩ := trunc_decay_side h h' hK' hKU
    set μ := μ₀ / Real.sqrt g₀ with hμ
    have hμ0 : 0 < μ := div_pos hμ₀ hs
    refine ⟨μ, hμ0, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨C, L₁, hC, hL₁, hb⟩ := hd (1 / Real.sqrt g₀) (by positivity) m
    have key : ∀ f : Fin (m + 1) → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → ∀ L, Real.sqrt g₀ * L₁ ≤ L → (∀ i, Function.support (f i) ⊆ box (L / 2)) → ∀ lam ∈ K,
        ‖truncChi g₀ L f lam‖ ≤ (C + Real.exp μ / (6 * g₀)) * Real.exp (-(μ * srcDiam f)) := fun f hf L hL hsupp lam hl => by
      have hL0 : 0 < L := (mul_pos hs hL₁).trans_le hL
      have hL2 : L₁ ≤ L / Real.sqrt g₀ := by rw [le_div_iff₀ hs, mul_comm]; exact hL
      have hsc := fun i => isSourceOf_scale hg (hf i)
      rw [truncChi_eq hg hL0 (fun i => (hsc i).isBdd) (hKim lam hl), norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · -- the truncated function of `φ`
        refine (hb _ hsc _ hL2 (fun i => support_scale_subset hg (hsupp i)) _ ⟨lam, hl, rfl⟩).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC)
        have h1 := srcDiam_scale hg hf
        calc μ * srcDiam f ≤ μ * (Real.sqrt g₀ * srcDiam fun i => scale g₀ (f i)) := mul_le_mul_of_nonneg_left h1 hμ0.le
          _ = μ₀ * srcDiam fun i => scale g₀ (f i) := by rw [hμ]; field_simp
      · -- the shift of the field contributes for one source only
        rcases m with _ | k
        · have h1 : List.finRange 1 = [(0 : Fin 1)] := rfl
          have h2 : mixed (List.finRange (0 + 1)) (fun ε : Fin (0 + 1) → ℂ => ∑ i, -(((∫ y in box L, f i y : ℝ) : ℂ) / (6 * g₀)) * ε i) 0 = -(((∫ y in box L, f 0 y : ℝ) : ℂ) / (6 * g₀)) :=
            pd_linear (fun i => -(((∫ y in box L, f i y : ℝ) : ℂ) / (6 * g₀))) 0 0
          rw [h2, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs]
          have h3 : ‖(6 * g₀ : ℂ)‖ = 6 * g₀ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]; norm_num
          have h4 : srcDiam f ≤ 1 := by
            refine diam_le_of_forall_dist_le zero_le_one fun x hx y hy => ?_
            obtain ⟨i, hi⟩ := mem_iUnion.1 hx
            obtain ⟨j, hj⟩ := mem_iUnion.1 hy
            have hij : j = i := Fin.ext (by have h7 := i.2; have h8 := j.2; omega)
            rw [hij] at hj
            exact (hf i).isSourceOf.dist_le hi hj
          have h5 : (1 : ℝ) ≤ Real.exp μ * Real.exp (-(μ * srcDiam f)) := by
            rw [← Real.exp_add]; refine Real.one_le_exp ?_; nlinarith
          rw [h3, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right ((abs_integral_source_le (hf 0) L).trans h5) (by positivity)
        · have h1 : List.finRange (k + 1 + 1) = 0 :: Fin.succ 0 :: ((List.finRange k).map Fin.succ).map Fin.succ := by rw [List.finRange_succ, List.finRange_succ, List.map_cons]
          rw [h1, mixed_linear_two, norm_zero]; positivity
    refine ⟨C + Real.exp μ / (6 * g₀), Real.sqrt g₀ * L₁, fun f hf lam hl => ⟨fun a ha => ?_, fun L hL hsupp => key f hf L hL hsupp lam hl⟩⟩
    refine le_of_tendsto ha.norm ?_
    filter_upwards [eventually_ge_atTop (Real.sqrt g₀ * L₁), eventually_support_subset hf] with L hL hsupp using key f hf L hL hsupp lam hl

end Printed

end TorusField
