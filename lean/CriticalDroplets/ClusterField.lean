import CriticalDroplets.ClusterInduction
import CriticalDroplets.WickMoments
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration

/-!
# Cluster expansion, 4: Gaussian fields with levels

Lemma 7 of Appendix B and its use in the induction. `Zf` is `Z(Y, n)` of Eq. (B.5), `Zf_rec` is Eq. (B.6), `Zf_factor` is Eq. (B.7). `holder_classes` and `norm_prod_diff_le` contain
the colors and Hölder's inequality, `norm_Fc_sub_le` the norms of the differences `Δ_n F_k`. The conclusion is `ratio_bounds`, Eq. (B.11).
-/

section Part1

/-!
## Decoupling

`Φ k i` is the field in the square `k` with all ranges up to the label `i`. The only property of the measure that is used is
`Separated`: the fields of two groups of squares are independent if for every pair the smaller label is less than the distance.

* `holder_classes`: the expectation of a product of nonnegative functions of the fields `Φ y (n y)` is at most the product of their
  norms in `L^p`. Hölder's inequality is applied to classes of squares with a common exponent `p`; the members of a class are
  independent, and the sum of the `1/p` over the classes is at most one.
* `exists_geometry`: classes with the same label and the same color, for exponents that depend on the label only.
* `Zf_rec`, `Zf_factor`: the recursion and the factorization of the expectations.
* `ratio_bounds`: the conclusion of the induction for such a system.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A coloring with `c` colors in which squares at distance at most `m` have different colors (greedy algorithm). -/
lemma exists_coloring (d : J → J → ℕ) (hd0 : ∀ x, d x x = 0) (hds : ∀ x y, d x y = d y x) (m c : ℕ)
    (hc : ∀ x, (univ.filter fun y => d x y ≤ m).card ≤ c) :
    ∃ col : J → ℕ, (∀ x, col x < c) ∧ ∀ x y, x ≠ y → d x y ≤ m → col x ≠ col y := by
  have hpos : ∀ a, 0 < (univ.filter fun y => d a y ≤ m).card := fun a => card_pos.2 ⟨a, by simp [hd0]⟩
  suffices H : ∀ S : Finset J, ∃ col : J → ℕ, (∀ x, col x < c) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d x y ≤ m → col x ≠ col y by
    obtain ⟨col, h1, h2⟩ := H univ
    exact ⟨col, h1, fun x y => h2 x (mem_univ _) y (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun x => (hpos x).trans_le (hc x), by simp⟩
  | insert a S ha ih =>
    obtain ⟨col, h1, h2⟩ := ih
    have h3 : (((univ.filter fun y => d a y ≤ m).erase a).image col).card < (range c).card := by
      rw [card_range]
      refine lt_of_le_of_lt card_image_le ?_
      rw [card_erase_of_mem (by simp [hd0])]
      have h4 := hc a
      have h5 := hpos a
      omega
    obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card h3
    have key : ∀ y ∈ S, d a y ≤ m → i ≠ col y := fun y hy hay h =>
      hi' (mem_image.2 ⟨y, mem_erase.2 ⟨ne_of_mem_of_not_mem hy ha, by simp [hay]⟩, h.symm⟩)
    refine ⟨Function.update col a i, fun x => ?_, ?_⟩
    · by_cases hx : x = a
      · subst hx; simpa using mem_range.1 hi
      · rw [Function.update_of_ne hx]; exact h1 x
    · intro x hx y hy hxy hd
      rcases mem_insert.1 hx with hxa | hx'
      · rcases mem_insert.1 hy with hya | hy'
        · exact absurd (hxa.trans hya.symm) hxy
        · subst hxa
          rw [Function.update_self, Function.update_of_ne hxy.symm]; exact key y hy' hd
      · rcases mem_insert.1 hy with hya | hy'
        · subst hya
          rw [Function.update_self, Function.update_of_ne hxy]; exact (key x hx' (by rw [hds]; exact hd)).symm
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hx' ha), Function.update_of_ne (ne_of_mem_of_not_mem hy' ha)]
          exact h2 x hx' y hy' hxy hd

section Measure

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}

/-- Hölder's inequality with exponents whose sum is at most one, for a probability measure. -/
lemma holder_le_one [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i))
    {l : ι → ℝ} (hl : ∀ i ∈ s, 0 ≤ l i) (hs : ∑ i ∈ s, l i ≤ 1) :
    ∫⁻ ω, ∏ i ∈ s, f i ω ^ l i ∂μ ≤ ∏ i ∈ s, (∫⁻ ω, f i ω ∂μ) ^ l i := by
  classical
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := μ) (insertNone s)
    (f := fun i : Option ι => i.elim (fun _ => 1) f) (p := fun i => i.elim (1 - ∑ i ∈ s, l i) l)
    (fun i hi => by
      cases i with
      | none => exact aemeasurable_const
      | some i => exact (hf i (by simpa using hi)).aemeasurable)
    (by rw [sum_insertNone]; simp)
    (fun i hi => by
      cases i with
      | none => simpa using hs
      | some i => exact hl i (by simpa using hi))
  simpa [prod_insertNone] using h

/-- The fields of two groups of squares are independent if for every pair the smaller label is less than the distance. -/
structure Separated (d : J → J → ℕ) (Φ : J → ℕ → Ω → E) (μ : Measure Ω) : Prop where
  meas : ∀ k i, Measurable (Φ k i)
  indep : ∀ (A B : Finset J) (n : J → ℕ), (∀ a ∈ A, ∀ b ∈ B, min (n a) (n b) < d a b) →
    IndepFun (fun ω (a : A) => Φ a (n a) ω) (fun ω (b : B) => Φ b (n b) ω) μ

variable {d : J → J → ℕ} {Φ : J → ℕ → Ω → E}

/-- In a class of pairwise separated squares the expectation of a product is the product of the expectations. -/
lemma lintegral_prod_class (h : Separated d Φ μ) [IsProbabilityMeasure μ] (n : J → ℕ) {g : J → E → ℝ≥0∞}
    (hg : ∀ k, Measurable (g k)) (I : Finset J) (hI : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → min (n x) (n y) < d x y) :
    ∫⁻ ω, ∏ y ∈ I, g y (Φ y (n y) ω) ∂μ = ∏ y ∈ I, ∫⁻ ω, g y (Φ y (n y) ω) ∂μ := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hind := h.indep {a} I n fun a' ha' b hb => by
      rw [mem_singleton] at ha'; subst ha'
      exact hI _ (mem_insert_self _ _) b (mem_insert_of_mem hb) (ne_of_mem_of_not_mem hb ha).symm
    have m1 : Measurable fun v : ({a} : Finset J) → E => g a (v ⟨a, mem_singleton_self a⟩) :=
      (hg a).comp (measurable_pi_apply _)
    have m2 : Measurable fun v : I → E => ∏ b : I, g b (v b) :=
      Finset.measurable_prod _ fun b _ => (hg b).comp (measurable_pi_apply b)
    have h1 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun ((hg a).comp (h.meas a (n a)))
      (m2.comp (measurable_pi_iff.2 fun b : I => h.meas b (n b))) (hind.comp m1 m2)
    have h2 : ∀ ω, ∏ b : I, g b (Φ b (n b) ω) = ∏ b ∈ I, g b (Φ b (n b) ω) := fun ω =>
      prod_coe_sort I fun b => g b (Φ b (n b) ω)
    simp only [Pi.mul_apply, Function.comp_apply, h2] at h1
    rw [prod_insert ha, ← ih fun x hx y hy => hI x (mem_insert_of_mem hx) y (mem_insert_of_mem hy), ← h1]
    exact lintegral_congr fun ω => prod_insert ha

/-- The numerical data of the decoupling: a distance and classes of pairs (square, label). The class `c` has the exponent `pc c`; two
different squares of one class are separated, and the sum of `1/pc c` over the classes is at most one. -/
structure Geometry (d : J → J → ℕ) {𝒞 : Type*} [DecidableEq 𝒞] (cl : J → ℕ → 𝒞) (pc : 𝒞 → ℝ) : Prop where
  self : ∀ x, d x x = 0
  pos : ∀ x y, x ≠ y → 1 ≤ d x y
  p_pos : ∀ x i, 1 ≤ i → 0 < pc (cl x i)
  sep : ∀ x y i j, x ≠ y → 1 ≤ i → 1 ≤ j → cl x i = cl y j → min i j < d x y
  sum_le : ∀ s : Finset 𝒞, (∀ c ∈ s, ∃ x i, 1 ≤ i ∧ cl x i = c) → ∑ c ∈ s, 1 / pc c ≤ 1

variable {𝒞 : Type*} [DecidableEq 𝒞] {cl : J → ℕ → 𝒞} {pc : 𝒞 → ℝ}

/-- **Decoupling.** `E ∏ g y ≤ ∏ ‖g y‖_p`, `p = pc (cl y (n y))`, for nonnegative functions `g y` of the fields `Φ y (n y)`. -/
theorem holder_classes (h : Separated d Φ μ) [IsProbabilityMeasure μ] (hG : Geometry d cl pc) (n : J → ℕ) (Y : Finset J) (hY : ∀ y ∈ Y, 1 ≤ n y)
    {g : J → E → ℝ≥0∞} (hg : ∀ k, Measurable (g k)) :
    ∫⁻ ω, ∏ y ∈ Y, g y (Φ y (n y) ω) ∂μ ≤ ∏ y ∈ Y, (∫⁻ ω, g y (Φ y (n y) ω) ^ pc (cl y (n y)) ∂μ) ^ (1 / pc (cl y (n y))) := by
  set κ : J → 𝒞 := fun y => cl y (n y) with hκdef
  set s : Finset 𝒞 := Y.image κ with hs
  have hκ : ∀ y ∈ Y, κ y ∈ s := fun y hy => mem_image_of_mem κ hy
  have hs1 : ∀ i ∈ s, 0 < pc i := fun i hi => by
    obtain ⟨y, hy, hyi⟩ := mem_image.1 hi
    rw [← hyi]; exact hG.p_pos y _ (hY y hy)
  have hgp : ∀ k, Measurable fun e => g k e ^ pc (κ k) := fun k => (hg k).pow_const _
  set f : 𝒞 → Ω → ℝ≥0∞ := fun i ω => ∏ y ∈ Y with κ y = i, g y (Φ y (n y) ω) ^ pc (κ y) with hf
  have hfm : ∀ i, Measurable (f i) := fun i => Finset.measurable_prod _ fun y _ => (hgp y).comp (h.meas y (n y))
  have e1 : ∀ ω, ∏ y ∈ Y, g y (Φ y (n y) ω) = ∏ i ∈ s, f i ω ^ (1 / pc i) := by
    intro ω
    rw [← prod_fiberwise_of_maps_to hκ]
    refine prod_congr rfl fun i hi => ?_
    have hpi := hs1 i hi
    rw [hf, ← ENNReal.prod_rpow_of_nonneg (by positivity)]
    refine prod_congr rfl fun y hy => ?_
    have hi1 : κ y = i := (mem_filter.1 hy).2
    rw [hi1, ← ENNReal.rpow_mul, mul_one_div_cancel hpi.ne', ENNReal.rpow_one]
  have hsum : ∑ i ∈ s, 1 / pc i ≤ 1 := hG.sum_le s fun c hc => by
    obtain ⟨y, hy, hyc⟩ := mem_image.1 hc
    exact ⟨y, n y, hY y hy, hyc⟩
  calc ∫⁻ ω, ∏ y ∈ Y, g y (Φ y (n y) ω) ∂μ = ∫⁻ ω, ∏ i ∈ s, f i ω ^ (1 / pc i) ∂μ := lintegral_congr e1
    _ ≤ ∏ i ∈ s, (∫⁻ ω, f i ω ∂μ) ^ (1 / pc i) :=
        holder_le_one s (fun i _ => hfm i) (fun i hi => by have := hs1 i hi; positivity) hsum
    _ = ∏ i ∈ s, ∏ y ∈ Y with κ y = i, (∫⁻ ω, g y (Φ y (n y) ω) ^ pc (κ y) ∂μ) ^ (1 / pc (κ y)) := by
        refine prod_congr rfl fun i hi => ?_
        have hpi := hs1 i hi
        rw [hf, lintegral_prod_class h n (g := fun k e => g k e ^ pc (κ k)) hgp _ fun x hx y hy hxy => ?_,
          ← ENNReal.prod_rpow_of_nonneg (by positivity)]
        · refine prod_congr rfl fun y hy => ?_
          rw [(mem_filter.1 hy).2]
        · -- two squares of one class are separated
          exact hG.sep x y _ _ hxy (hY x (mem_filter.1 hx).1) (hY y (mem_filter.1 hy).1) ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
    _ = _ := prod_fiberwise_of_maps_to hκ _

/-- **Classes by label and color.** If the exponents `p m` depend on the label only, and `∑ c m / p m ≤ 1`, where `c m` bounds the
number of squares at distance at most `m`, then the classes of squares with the same label and the same color are admissible. -/
theorem exists_geometry (hd0 : ∀ x, d x x = 0) (hds : ∀ x y, d x y = d y x) (hd1 : ∀ x y, x ≠ y → 1 ≤ d x y)
    {c : ℕ → ℕ} (hc : ∀ x m, (univ.filter fun y => d x y ≤ m).card ≤ c m) {p : ℕ → ℝ} (hp : ∀ m, 1 ≤ m → 0 < p m)
    (hcp : ∀ S : Finset ℕ, (∀ m ∈ S, 1 ≤ m) → ∑ m ∈ S, (c m : ℝ) / p m ≤ 1) :
    ∃ cl : J → ℕ → ℕ × ℕ, (∀ y i, (cl y i).1 = i) ∧ Geometry d cl fun c => p c.1 := by
  choose col hcol1 hcol2 using fun m => exists_coloring d hd0 hds m (c m) fun x => hc x m
  refine ⟨fun y i => (i, col i y), fun _ _ => rfl, hd0, hd1, fun _ i hi => hp i hi, fun x y i j hxy _ _ h => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    subst h1
    rw [min_self]
    by_contra hcon
    exact hcol2 i x y hxy (not_lt.1 hcon) h2
  · have h1 : ∀ m ∈ s.image Prod.fst, 1 ≤ m := fun m hm => by
      obtain ⟨c', hc', rfl⟩ := mem_image.1 hm
      obtain ⟨x, i, hi, rfl⟩ := hs c' hc'
      exact hi
    calc ∑ c' ∈ s, 1 / p c'.1 = ∑ m ∈ s.image Prod.fst, ∑ c' ∈ s with c'.1 = m, 1 / p c'.1 :=
          (sum_fiberwise_of_maps_to (fun c' hc' => mem_image_of_mem Prod.fst hc') _).symm
      _ ≤ ∑ m ∈ s.image Prod.fst, (c m : ℝ) / p m := by
          refine sum_le_sum fun m hm => ?_
          have h2 : ∑ c' ∈ s with c'.1 = m, 1 / p c'.1 = ((s.filter fun c' => c'.1 = m).card : ℝ) * (1 / p m) := by
            rw [sum_congr rfl fun c' hc' => by rw [(mem_filter.1 hc').2], sum_const, nsmul_eq_mul]
          have h3 : (s.filter fun c' => c'.1 = m).card ≤ (range (c m)).card := by
            refine card_le_card_of_injOn Prod.snd (fun c' hc' => ?_) fun a ha b hb hab => ?_
            · obtain ⟨h4, h5⟩ := mem_filter.1 hc'
              obtain ⟨x, i, _, rfl⟩ := hs c' h4
              simp only at h5
              subst h5
              exact mem_coe.2 (mem_range.2 (hcol1 _ _))
            · exact Prod.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) hab
          rw [card_range] at h3
          have h4 := hp m (h1 m hm)
          rw [h2, mul_one_div]
          gcongr
      _ ≤ 1 := hcp _ h1

/-! ### The expectations -/

/-- The expectation of the product of the differences in `Y` and of the full factors outside of `Y`. -/
noncomputable def Zf (F : J → ℕ → Ω → ℂ) (μ : Measure Ω) (Y : Finset J) (n : J → ℕ) : ℂ :=
  ∫ ω, (∏ y ∈ Y, (F y (n y) ω - F y (n y - 1) ω)) * ∏ k ∈ Yᶜ, F k (n k) ω ∂μ

/-- The factor `F k i` and the one with the label `i - 1` are functions of the field `Φ k i`, and all their moments are finite. -/
structure Adapted (Φ : J → ℕ → Ω → E) (F : J → ℕ → Ω → ℂ) (μ : Measure Ω) : Prop where
  fac : ∀ k i, ∃ f f' : E → ℂ, Measurable f ∧ Measurable f' ∧ (∀ ω, F k i ω = f (Φ k i ω)) ∧ ∀ ω, F k (i - 1) ω = f' (Φ k i ω)
  memLp : ∀ k i, ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (F k i) p μ

/-- A product of finitely many functions with finite moments is integrable. -/
lemma integrable_prod_of_memLp [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) {G : ι → Ω → ℂ}
    (hG : ∀ i ∈ s, ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (G i) p μ) : Integrable (fun ω => ∏ i ∈ s, G i ω) μ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have h1 := MemLp.fun_prod (μ := μ) (s := s) (f := G) (p := fun _ => (s.card : ℝ≥0∞)) fun i hi => hG i hi _ (by simp)
    have h2 : (∑ _i ∈ s, ((s.card : ℝ≥0∞))⁻¹)⁻¹ = 1 := by
      rw [sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel (by simpa using hs.ne_empty) (by simp), inv_one]
    rw [h2] at h1
    exact memLp_one_iff_integrable.1 h1

variable {F : J → ℕ → Ω → ℂ}

lemma Adapted.memLp_sub (hF : Adapted Φ F μ) (k : J) (i : ℕ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω => F k i ω - F k (i - 1) ω) p μ := (hF.memLp k i p hp).sub (hF.memLp k (i - 1) p hp)

/-- The factor of the square `k` in the state `(Y, n)`. -/
lemma integrand_eq (F : J → ℕ → Ω → ℂ) (Y : Finset J) (n : J → ℕ) (ω : Ω) :
    (∏ y ∈ Y, (F y (n y) ω - F y (n y - 1) ω)) * ∏ k ∈ Yᶜ, F k (n k) ω =
      ∏ k, if k ∈ Y then F k (n k) ω - F k (n k - 1) ω else F k (n k) ω := by
  rw [← prod_mul_prod_compl Y]
  congr 1
  · exact prod_congr rfl fun k hk => by rw [ite_eq_left hk]
  · exact prod_congr rfl fun k hk => by rw [ite_eq_right (mem_compl.1 hk)]

lemma Adapted.integrable (hF : Adapted Φ F μ) [IsProbabilityMeasure μ] (Y : Finset J) (n : J → ℕ) :
    Integrable (fun ω => (∏ y ∈ Y, (F y (n y) ω - F y (n y - 1) ω)) * ∏ k ∈ Yᶜ, F k (n k) ω) μ := by
  simp_rw [integrand_eq]
  refine integrable_prod_of_memLp univ fun k _ p hp => ?_
  by_cases hk : k ∈ Y
  · simp only [hk, ite_true]; exact hF.memLp_sub k _ p hp
  · simp only [hk, ite_false]; exact hF.memLp k _ p hp

/-- The recursion: `F k (n k) = F k (n k - 1) + (F k (n k) - F k (n k - 1))`. -/
lemma Zf_rec (hF : Adapted Φ F μ) [IsProbabilityMeasure μ] (Y : Finset J) (n : J → ℕ) (k : J) (hk : k ∉ Y) (_hn : 1 ≤ n k) :
    Zf F μ Y n = Zf F μ Y (lower n k) + Zf F μ (insert k Y) n := by
  unfold Zf
  rw [← integral_add (hF.integrable Y (lower n k)) (hF.integrable (insert k Y) n)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  beta_reduce
  have hk' : k ∈ Yᶜ := mem_compl.2 hk
  have e1 : ∏ y ∈ Y, (F y (lower n k y) ω - F y (lower n k y - 1) ω) = ∏ y ∈ Y, (F y (n y) ω - F y (n y - 1) ω) :=
    prod_congr rfl fun y hy => by rw [lower_of_ne n (ne_of_mem_of_not_mem hy hk)]
  have e2 : ∏ l ∈ Yᶜ, F l (lower n k l) ω = F k (n k - 1) ω * ∏ l ∈ (Yᶜ).erase k, F l (n l) ω := by
    rw [← mul_prod_erase _ _ hk', lower_self]
    congr 1
    exact prod_congr rfl fun l hl => by rw [lower_of_ne n (ne_of_mem_erase hl)]
  rw [e1, e2, prod_insert hk, compl_insert, ← mul_prod_erase _ (fun l => F l (n l) ω) hk']
  ring

/-- Unlinked squares are separated. -/
lemma sep_of_unlinked (hd1 : ∀ x y, x ≠ y → 1 ≤ d x y) {Y : Finset J} {n : J → ℕ}
    (ht : ∀ k, k ∉ Y → 1 ≤ n k → ¬ Linked d Y n k (n k)) : ∀ a ∈ Y, ∀ b ∈ Yᶜ, min (n a) (n b) < d a b := by
  intro a ha b hb
  have hb' := mem_compl.1 hb
  by_cases h0 : 1 ≤ n b
  · by_contra hcon
    exact ht b hb' h0 ⟨a, ha, not_lt.1 hcon⟩
  · have h1 := hd1 a b (ne_of_mem_of_not_mem ha hb')
    have h2 : n b = 0 := by omega
    rw [h2, Nat.min_zero]; omega

/-- **The factorization:** if no square is linked to `Y`, then the expectation is a product. -/
lemma Zf_factor (h : Separated d Φ μ) (hF : Adapted Φ F μ) (hd1 : ∀ x y, x ≠ y → 1 ≤ d x y) {Y : Finset J}
    {n : J → ℕ} (ht : ∀ k, k ∉ Y → 1 ≤ n k → ¬ Linked d Y n k (n k)) :
    Zf F μ Y n = (∫ ω, ∏ y ∈ Y, (F y (n y) ω - F y (n y - 1) ω) ∂μ) * ∫ ω, ∏ k ∈ Yᶜ, F k (n k) ω ∂μ := by
  choose f f' hf hf' e e' using hF.fac
  have hind := h.indep Y Yᶜ n (sep_of_unlinked hd1 ht)
  have m1 : Measurable fun v : Y → E => ∏ y : Y, (f y (n y) (v y) - f' y (n y) (v y)) :=
    Finset.measurable_prod _ fun y _ => ((hf y (n y)).comp (measurable_pi_apply y)).sub ((hf' y (n y)).comp (measurable_pi_apply y))
  have m2 : Measurable fun v : (Yᶜ : Finset J) → E => ∏ k : (Yᶜ : Finset J), f k (n k) (v k) :=
    Finset.measurable_prod _ fun k _ => (hf k (n k)).comp (measurable_pi_apply k)
  have h1 := (hind.comp m1 m2).integral_fun_mul_eq_mul_integral
    (m1.comp (measurable_pi_iff.2 fun y : Y => h.meas y (n y))).aestronglyMeasurable
    (m2.comp (measurable_pi_iff.2 fun k : (Yᶜ : Finset J) => h.meas k (n k))).aestronglyMeasurable
  have e1 : ∀ ω, ∏ y : Y, (f y (n y) (Φ y (n y) ω) - f' y (n y) (Φ y (n y) ω)) = ∏ y ∈ Y, (F y (n y) ω - F y (n y - 1) ω) :=
    fun ω => by
      rw [← prod_coe_sort Y fun y => F y (n y) ω - F y (n y - 1) ω]
      exact prod_congr rfl fun y _ => by rw [e, e']
  have e2 : ∀ ω, ∏ k : (Yᶜ : Finset J), f k (n k) (Φ k (n k) ω) = ∏ k ∈ Yᶜ, F k (n k) ω := fun ω => by
    rw [← prod_coe_sort (Yᶜ) fun k => F k (n k) ω]
    exact prod_congr rfl fun k _ => by rw [e]
  simp only [Function.comp_apply, e1, e2] at h1
  exact h1

/-- If the factors with the label zero are equal to one, the squares of `Y` can be removed. -/
lemma Zf_zeroOn (hF0 : ∀ k ω, F k 0 ω = 1) (Y : Finset J) (n : J → ℕ) :
    Zf F μ ∅ (zeroOn Y n) = ∫ ω, ∏ k ∈ Yᶜ, F k (n k) ω ∂μ := by
  unfold Zf
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [prod_empty, one_mul, compl_empty, ← prod_mul_prod_compl Y]
  have e1 : ∏ k ∈ Y, F k (zeroOn Y n k) ω = 1 := prod_eq_one fun k hk => by simp [zeroOn, hk, hF0]
  rw [e1, one_mul]
  exact prod_congr rfl fun k hk => by simp [zeroOn, mem_compl.1 hk]

variable {w : J → ℕ → ℝ}

/-- The expectation of a product of differences is at most the product of the `w y (n y)`. -/
lemma norm_prod_diff_le (hG : Geometry d cl pc) (h : Separated d Φ μ) (hF : Adapted Φ F μ) [IsProbabilityMeasure μ]
    (hw : ∀ k i, 0 ≤ w k i) (Y : Finset J) (n : J → ℕ)
    (hm : ∀ k ∈ Y, 1 ≤ n k → (∫⁻ ω, ‖F k (n k) ω - F k (n k - 1) ω‖ₑ ^ pc (cl k (n k)) ∂μ) ^ (1 / pc (cl k (n k))) ≤ ENNReal.ofReal (w k (n k))) :
    ‖∫ ω, ∏ y ∈ Y, (F y (n y) ω - F y (n y - 1) ω) ∂μ‖ ≤ ∏ y ∈ Y, w y (n y) := by
  have hP : 0 ≤ ∏ y ∈ Y, w y (n y) := prod_nonneg fun _ _ => hw _ _
  by_cases h0 : ∀ y ∈ Y, 1 ≤ n y
  · choose f f' hf hf' e e' using hF.fac
    have hg : ∀ k, Measurable fun v : E => ‖f k (n k) v - f' k (n k) v‖ₑ := fun k => ((hf k _).sub (hf' k _)).eNorm
    have h1 := holder_classes h hG n Y h0 hg
    simp only [← e, ← e'] at h1
    rw [← ENNReal.ofReal_le_ofReal_iff hP, ofReal_norm]
    calc ‖∫ ω, ∏ y ∈ Y, (F y (n y) ω - F y (n y - 1) ω) ∂μ‖ₑ
        ≤ ∫⁻ ω, ‖∏ y ∈ Y, (F y (n y) ω - F y (n y - 1) ω)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ ω, ∏ y ∈ Y, ‖F y (n y) ω - F y (n y - 1) ω‖ₑ ∂μ := by
          refine lintegral_congr fun ω => ?_
          simp only [← ofReal_norm, norm_prod]
          exact ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _
      _ ≤ _ := h1
      _ ≤ ∏ y ∈ Y, ENNReal.ofReal (w y (n y)) := prod_le_prod fun y hy => hm y hy (h0 y hy)
      _ = ENNReal.ofReal (∏ y ∈ Y, w y (n y)) := (ENNReal.ofReal_prod_of_nonneg fun _ _ => hw _ _).symm
  · push Not at h0
    obtain ⟨y, hy, hny⟩ := h0
    have h1 : ∀ ω, ∏ y ∈ Y, (F y (n y) ω - F y (n y - 1) ω) = 0 := fun ω =>
      prod_eq_zero hy (by have : n y = 0 := by omega
                          simp [this])
    simp only [h1, integral_zero, norm_zero]
    exact hP

/-- **The conclusion of the induction for a system of separated fields.** Inputs: the independence of separated squares, factors
that are equal to one for the label zero, and the norms of the differences in `L^p`, at most `w k i`, with small weights `w`.
Conclusion: a change of the labels from `n'` to `n ≥ n'` changes the modulus of the expectation of the product at most by the factor
`exp (4 ∑ k, ∑ i ∈ (n' k, n k], w k i)`, in both directions. -/
theorem ratio_bounds (hG : Geometry d cl pc) (h : Separated d Φ μ) (hF : Adapted Φ F μ) [IsProbabilityMeasure μ]
    (hF0 : ∀ k ω, F k 0 ω = 1) (hw : ∀ k i, 0 ≤ w k i) (hs : Small d w)
    (hm : ∀ k i, 1 ≤ i → (∫⁻ ω, ‖F k i ω - F k (i - 1) ω‖ₑ ^ pc (cl k i) ∂μ) ^ (1 / pc (cl k i)) ≤ ENNReal.ofReal (w k i)) :
    (∀ (n : J → ℕ) (k : J), 1 ≤ n k → ‖Zf F μ ∅ (lower n k)‖ ≤ Real.exp (4 * w k (n k)) * ‖Zf F μ ∅ n‖ ∧
      ‖Zf F μ ∅ n‖ ≤ Real.exp (4 * w k (n k)) * ‖Zf F μ ∅ (lower n k)‖) ∧
    ∀ n' n : J → ℕ, n' ≤ n → ‖Zf F μ ∅ n'‖ ≤ Real.exp (cost (fun k i => 4 * w k i) n' n) * ‖Zf F μ ∅ n‖ ∧
      ‖Zf F μ ∅ n‖ ≤ Real.exp (cost (fun k i => 4 * w k i) n' n) * ‖Zf F μ ∅ n'‖ := by
  refine ratio_of_small (d := d) hG.self hw hs (fun Y n k hk hn => Zf_rec hF Y n k hk hn) fun Y n ht => ?_
  rw [Zf_factor h hF hG.pos ht, Zf_zeroOn hF0, norm_mul]
  gcongr
  exact norm_prod_diff_le hG h hF hw Y n fun k _ hk => hm k _ hk

/-- The partition function is not zero, with a lower and an upper bound. -/
theorem partition_bounds (hG : Geometry d cl pc) (h : Separated d Φ μ) (hF : Adapted Φ F μ) [IsProbabilityMeasure μ]
    (hF0 : ∀ k ω, F k 0 ω = 1) (hw : ∀ k i, 0 ≤ w k i) (hs : Small d w)
    (hm : ∀ k i, 1 ≤ i → (∫⁻ ω, ‖F k i ω - F k (i - 1) ω‖ₑ ^ pc (cl k i) ∂μ) ^ (1 / pc (cl k i)) ≤ ENNReal.ofReal (w k i))
    {W : ℝ} (hW : ∀ k N, ∑ i ∈ Icc 1 N, w k i ≤ W) (n : J → ℕ) :
    Real.exp (-(4 * W * Fintype.card J)) ≤ ‖∫ ω, ∏ k, F k (n k) ω ∂μ‖ ∧
      ‖∫ ω, ∏ k, F k (n k) ω ∂μ‖ ≤ Real.exp (4 * W * Fintype.card J) := by
  obtain ⟨h1, h2⟩ := (ratio_bounds hG h hF hF0 hw hs hm).2 0 n fun _ => Nat.zero_le _
  have e0 : Zf F μ ∅ 0 = 1 := by simp [Zf, hF0]
  have e1 : Zf F μ ∅ n = ∫ ω, ∏ k, F k (n k) ω ∂μ := by simp [Zf]
  have hcost : cost (fun k i => 4 * w k i) 0 n ≤ 4 * W * Fintype.card J := by
    unfold cost
    calc ∑ k, ∑ i ∈ Ioc ((0 : J → ℕ) k) (n k), 4 * w k i ≤ ∑ _k : J, 4 * W := by
          refine sum_le_sum fun k _ => ?_
          rw [← mul_sum]
          have : Ioc ((0 : J → ℕ) k) (n k) = Icc 1 (n k) := by ext i; simp [Nat.succ_le_iff, Nat.pos_iff_ne_zero]
          rw [this]
          linarith [hW k (n k)]
      _ = 4 * W * Fintype.card J := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [e0, e1, norm_one] at h1 h2
  constructor
  · have h3 : Real.exp (-(4 * W * Fintype.card J)) * Real.exp (cost (fun k i => 4 * w k i) 0 n) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
    have h4 := norm_nonneg (∫ ω, ∏ k, F k (n k) ω ∂μ)
    calc Real.exp (-(4 * W * Fintype.card J))
        ≤ Real.exp (-(4 * W * Fintype.card J)) * (Real.exp (cost (fun k i => 4 * w k i) 0 n) * ‖∫ ω, ∏ k, F k (n k) ω ∂μ‖) :=
          le_mul_of_one_le_right (Real.exp_pos _).le h1
      _ = Real.exp (-(4 * W * Fintype.card J)) * Real.exp (cost (fun k i => 4 * w k i) 0 n) * ‖∫ ω, ∏ k, F k (n k) ω ∂μ‖ := by ring
      _ ≤ 1 * ‖∫ ω, ∏ k, F k (n k) ω ∂μ‖ := by gcongr
      _ = _ := one_mul _
  · rw [mul_one] at h2
    exact h2.trans (Real.exp_le_exp.2 hcost)

end Measure

end ClusterExpansion

end Part1

section Part2

/-!
## A Gaussian field with levels

`b x t` are the amplitudes of the independent standard normal variables `ξ t` in the field at the site `x`. Every variable has a
level `lev t`; `fld b lev i x` contains the levels `j < i`. The site `x` lies in the square `sq x`. If the part of the covariance
with the level `j` vanishes between squares at distance larger than `j + 1`, then the fields are separated in the sense of `Separated`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The covariance of two linear forms. -/
lemma cov_lin (l l' : T → ℝ) :
    cov[fun ξ : T → ℝ => ∑ t, l t * ξ t, fun ξ : T → ℝ => ∑ t, l' t * ξ t; gam T] = ∑ t, l t * l' t := by
  have hm : ∀ l : T → ℝ, MemLp (fun ξ : T → ℝ => ∑ t, l t * ξ t) 2 (gam T) := fun l =>
    memLp_finsetSum _ fun t _ => (memLp_coord t (by simp)).const_mul (l t)
  have h0 : ∀ l : T → ℝ, ∫ ξ : T → ℝ, ∑ t, l t * ξ t ∂gam T = 0 := fun l =>
    integral_odd fun ξ => by simp [sum_neg_distrib]
  rw [covariance_eq_sub (hm l) (hm l'), h0, zero_mul, sub_zero]
  have h1 : ∀ ξ : T → ℝ, ((fun ξ : T → ℝ => ∑ t, l t * ξ t) * fun ξ : T → ℝ => ∑ t, l' t * ξ t) ξ =
      ∑ t, ∑ s, l t * l' s * (ξ t * ξ s) := fun ξ => by
    simp only [Pi.mul_apply, sum_mul_sum]
    exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun s _ => (integrable_coord2 t s).const_mul _]
  refine sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ fun s _ => (integrable_coord2 t s).const_mul _]
  simp_rw [integral_const_mul, integral_coord2]
  simp

/-- Families of linear forms with vanishing covariances are independent. -/
lemma indep_lin {ι κ : Type*} [Fintype ι] [Fintype κ] (u : ι → T → ℝ) (v : κ → T → ℝ) (h : ∀ i j, ∑ t, u i t * v j t = 0) :
    IndepFun (fun (ξ : T → ℝ) i => ∑ t, u i t * ξ t) (fun (ξ : T → ℝ) j => ∑ t, v j t * ξ t) (gam T) := by
  let L : (T → ℝ) →ₗ[ℝ] (ι → ℝ) × (κ → ℝ) :=
    { toFun := fun ξ => (fun i => ∑ t, u i t * ξ t, fun j => ∑ t, v j t * ξ t)
      map_add' := fun ξ η => by
        ext i <;> simp [mul_add, sum_add_distrib]
      map_smul' := fun c ξ => by
        ext i <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk, mul_sum] <;>
          exact sum_congr rfl fun t _ => by ring }
  have hL := (hasGaussianLaw_gam T).map_fun (LinearMap.toContinuousLinearMap L)
  exact HasGaussianLaw.indepFun_of_covariance_eval (X := fun i (ξ : T → ℝ) => ∑ t, u i t * ξ t)
    (Y := fun j (ξ : T → ℝ) => ∑ t, v j t * ξ t) hL fun i j => by rw [cov_lin, h]

section Levels

variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

/-- The amplitudes with the levels `j < i`. -/
def cut (b : X → T → ℝ) (lev : T → ℕ) (i : ℕ) (x : X) (t : T) : ℝ := if lev t < i then b x t else 0

/-- The field with the levels `j < i`. -/
def fld (b : X → T → ℝ) (lev : T → ℕ) (i : ℕ) (x : X) (ξ : T → ℝ) : ℝ := ∑ t, cut b lev i x t * ξ t

lemma cut_zero (b : X → T → ℝ) (lev : T → ℕ) (x : X) (t : T) : cut b lev 0 x t = 0 := by simp [cut]

lemma measurable_fld (b : X → T → ℝ) (lev : T → ℕ) (i : ℕ) (x : X) : Measurable (fld b lev i x) := by
  unfold fld; fun_prop

/-- The fields in the square `k` with the labels `i` and `i - 1`. -/
def Fld (b : X → T → ℝ) (lev : T → ℕ) (sq : X → J) (k : J) (i : ℕ) (ξ : T → ℝ) : X × Bool → ℝ :=
  fun z => if sq z.1 = k then fld b lev (if z.2 then i else i - 1) z.1 ξ else 0

/-- Sums over the levels below `m`. -/
lemma sum_lev_lt (lev : T → ℕ) (m : ℕ) (f : T → ℝ) :
    ∑ t, (if lev t < m then f t else 0) = ∑ j ∈ range m, ∑ t, if lev t = j then f t else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_ite_eq (range m) (lev t) fun _ => f t]
  simp

/-- **The field with levels is separated**, if the part of the covariance with the level `j` has the range `j + 1`. -/
theorem separated_Fld {b : X → T → ℝ} {lev : T → ℕ} {sq : X → J} {d : J → J → ℕ}
    (hR : ∀ x x' j, j + 1 < d (sq x) (sq x') → ∑ t, (if lev t = j then b x t * b x' t else 0) = 0) :
    Separated d (Fld b lev sq) (gam T) where
  meas k i := by
    refine measurable_pi_iff.2 fun z => ?_
    unfold Fld
    by_cases h : sq z.1 = k
    · simp only [h, ite_true]; exact measurable_fld b lev _ _
    · simp only [h, ite_false]; exact measurable_const
  indep A B n hsep := by
    -- the coefficients of the linear forms
    let u : ∀ S : Finset J, S × (X × Bool) → T → ℝ := fun S z t =>
      if sq z.2.1 = z.1 then cut b lev (if z.2.2 then n z.1 else n z.1 - 1) z.2.1 t else 0
    have hu : ∀ (S : Finset J) (ξ : T → ℝ) (k : S) (z : X × Bool), Fld b lev sq k (n k) ξ z = ∑ t, u S (k, z) t * ξ t := by
      intro S ξ k z
      simp only [Fld, fld, u]
      by_cases h : sq z.1 = k
      · simp only [h, ite_true]
      · simp only [h, ite_false, zero_mul, sum_const_zero]
    have h0 : ∀ i j, ∑ t, u A i t * u B j t = 0 := by
      rintro ⟨⟨a, ha⟩, x, δ⟩ ⟨⟨a', ha'⟩, x', δ'⟩
      simp only [u]
      by_cases h1 : sq x = a
      · by_cases h2 : sq x' = a'
        · simp only [h1, h2, ite_true]
          have hs := hsep a ha a' ha'
          set m := if δ then n a else n a - 1 with hm
          set m' := if δ' then n a' else n a' - 1 with hm'
          have hma : m ≤ n a := by rw [hm]; split_ifs <;> omega
          have hma' : m' ≤ n a' := by rw [hm']; split_ifs <;> omega
          have e1 : ∀ t, cut b lev m x t * cut b lev m' x' t = if lev t < min m m' then b x t * b x' t else 0 := fun t => by
            unfold cut
            by_cases c1 : lev t < m <;> by_cases c2 : lev t < m' <;> simp [c1, c2]
          simp_rw [e1]
          rw [sum_lev_lt]
          refine sum_eq_zero fun j hj => hR x x' j ?_
          have hj' := mem_range.1 hj
          rw [h1, h2]
          omega
        · simp only [h2, ite_false, mul_zero, sum_const_zero]
      · simp only [h1, ite_false, zero_mul, sum_const_zero]
    have hind := indep_lin (u A) (u B) h0
    have hcur : ∀ S : Finset J, Measurable fun (v : S × (X × Bool) → ℝ) (k : S) (z : X × Bool) => v (k, z) := fun S =>
      measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun z => measurable_pi_apply _
    have h1 := hind.comp (hcur A) (hcur B)
    have e : ∀ S : Finset J, (fun (v : S × (X × Bool) → ℝ) (k : S) (z : X × Bool) => v (k, z)) ∘
        (fun (ξ : T → ℝ) i => ∑ t, u S i t * ξ t) = fun ξ (k : S) => Fld b lev sq k (n k) ξ := fun S => by
      ext ξ k z
      exact (hu S ξ k z).symm
    rwa [e, e] at h1

end Levels

end ClusterExpansion

end Part2

section Part3

/-!
## The cubic action

`act k i` is the action of the square `k` for the field with the levels `j < i`,
`∑ x ∈ k, f3 x :φ³: + f2 x :φ²: + f1 x φ`, normal ordered with its own variance. The factor `exp (-i g act)` has the modulus one.
The difference of the actions with the labels `i` and `i - 1` is a Wick polynomial whose coefficients contain the level `i - 1` at
least once. This gives its norms in `L^p`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

variable {T : Type*} [Fintype T] [DecidableEq T]

/-! ### Wick powers of a linear form -/

lemma Q3_prod (u ξ : T → ℝ) : Q3 (fun a b e => u a * u b * u e) ξ =
    (∑ t, u t * ξ t) ^ 3 - 3 * (∑ t, u t ^ 2) * ∑ t, u t * ξ t := by
  set L := ∑ t, u t * ξ t with hL
  set V := ∑ t, u t ^ 2 with hV
  unfold Q3
  have h1 : ∀ e b, ∑ a, u a * u b * u e * (ξ a * ξ b * ξ e - (if a = b then 1 else 0) * ξ e - (if a = e then 1 else 0) * ξ b -
      (if b = e then 1 else 0) * ξ a) = L * (u b * ξ b * (u e * ξ e)) - u b ^ 2 * (u e * ξ e) - u e ^ 2 * (u b * ξ b) -
        (if b = e then u b * u e * L else 0) := by
    intro e b
    have e1 : ∀ a, u a * u b * u e * (ξ a * ξ b * ξ e - (if a = b then 1 else 0) * ξ e - (if a = e then 1 else 0) * ξ b -
        (if b = e then 1 else 0) * ξ a) = u a * ξ a * (u b * ξ b * (u e * ξ e)) - (if a = b then u a * u b * (u e * ξ e) else 0) -
          (if a = e then u a * u e * (u b * ξ b) else 0) - u a * ξ a * (if b = e then u b * u e else 0) := by
      intro a; split_ifs <;> ring
    simp_rw [e1]
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, sum_ite_eq' univ b, sum_ite_eq' univ e, ← hL]
    simp only [mem_univ, ite_true]
    split_ifs <;> ring
  simp_rw [h1]
  have h2 : ∀ e, ∑ b, (L * (u b * ξ b * (u e * ξ e)) - u b ^ 2 * (u e * ξ e) - u e ^ 2 * (u b * ξ b) -
      (if b = e then u b * u e * L else 0)) = L * L * (u e * ξ e) - V * (u e * ξ e) - 2 * L * u e ^ 2 := by
    intro e
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_ite_eq' univ e, ← mul_sum, ← sum_mul, ← sum_mul, ← mul_sum,
      ← hL, ← hV]
    simp only [mem_univ, ite_true]
    ring
  simp_rw [h2]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← hL, ← hV]
  ring

lemma Q2_prod (u ξ : T → ℝ) : Q2 (fun a b => u a * u b) ξ = (∑ t, u t * ξ t) ^ 2 - ∑ t, u t ^ 2 := by
  set L := ∑ t, u t * ξ t with hL
  unfold Q2
  have h1 : ∀ b, ∑ a, u a * u b * (ξ a * ξ b - if a = b then 1 else 0) = L * (u b * ξ b) - u b ^ 2 := by
    intro b
    have e1 : ∀ a, u a * u b * (ξ a * ξ b - if a = b then 1 else 0) = u a * ξ a * (u b * ξ b) - if a = b then u a * u b else 0 := by
      intro a; split_ifs <;> ring
    simp_rw [e1]
    rw [sum_sub_distrib, ← sum_mul, sum_ite_eq' univ b, ← hL]
    simp only [mem_univ, ite_true]; ring
  simp_rw [h1]
  rw [sum_sub_distrib, ← mul_sum, ← hL]; ring

lemma Q3_sum {X : Type*} (s : Finset X) (g : X → ℝ) (c : X → T → T → T → ℝ) (ξ : T → ℝ) :
    Q3 (fun a b e => ∑ x ∈ s, g x * c x a b e) ξ = ∑ x ∈ s, g x * Q3 (c x) ξ := by
  unfold Q3
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm' (s := s) (t := fun _ => univ) (t' := univ) (s' := fun _ => s) (by simp)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm' (s := s) (t := fun _ => univ) (t' := univ) (s' := fun _ => s) (by simp)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by ring

lemma Q2_sum {X : Type*} (s : Finset X) (g : X → ℝ) (c : X → T → T → ℝ) (ξ : T → ℝ) :
    Q2 (fun a b => ∑ x ∈ s, g x * c x a b) ξ = ∑ x ∈ s, g x * Q2 (c x) ξ := by
  unfold Q2
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm' (s := s) (t := fun _ => univ) (t' := univ) (s' := fun _ => s) (by simp)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by ring

lemma Q3_sub (c c' : T → T → T → ℝ) (ξ : T → ℝ) : Q3 c ξ - Q3 c' ξ = Q3 (fun a b e => c a b e - c' a b e) ξ := by
  unfold Q3
  simp_rw [← sum_sub_distrib, sub_mul]

lemma Q2_sub (c c' : T → T → ℝ) (ξ : T → ℝ) : Q2 c ξ - Q2 c' ξ = Q2 (fun a b => c a b - c' a b) ξ := by
  unfold Q2
  simp_rw [← sum_sub_distrib, sub_mul]

/-! ### Sums of three functions in `L^p` -/

lemma enn_sq3 (x y z : ℝ≥0∞) : (x + y + z) ^ (2 : ℝ) ≤ 3 * (x ^ (2 : ℝ) + y ^ (2 : ℝ) + z ^ (2 : ℝ)) := by
  by_cases h : x = ∞ ∨ y = ∞ ∨ z = ∞
  · have : 3 * (x ^ (2 : ℝ) + y ^ (2 : ℝ) + z ^ (2 : ℝ)) = ∞ := by
      rcases h with h | h | h <;> simp [h, ENNReal.mul_top]
    rw [this]; exact le_top
  · push Not at h
    obtain ⟨hx, hy, hz⟩ := h
    lift x to ℝ≥0 using hx
    lift y to ℝ≥0 using hy
    lift z to ℝ≥0 using hz
    simp only [ENNReal.rpow_two]
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [sq_nonneg ((x : ℝ) - y), sq_nonneg ((y : ℝ) - z), sq_nonneg ((x : ℝ) - z)]

lemma N2_add3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f1 f2 f3 : Ω → ℝ} (h1 : Measurable f1) (h2 : Measurable f2)
    (h3 : Measurable f3) {p : ℝ} (hp : 1 ≤ p) :
    N2 p (fun ω => f1 ω + f2 ω + f3 ω) μ ≤ 3 * (N2 p f1 μ + N2 p f2 μ + N2 p f3 μ) := by
  have hp0 : 0 < p := by linarith
  have e : ∀ f : Ω → ℝ, N2 p f μ = ((∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ) ^ (1 / p)) ^ (2 : ℝ) := fun f => by
    rw [N2, ← ENNReal.rpow_mul]; congr 1; ring
  rw [e, e, e, e]
  refine le_trans ?_ (enn_sq3 _ _ _)
  gcongr
  have s1 : (∫⁻ ω, ‖f1 ω + f2 ω + f3 ω‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ ω, (((fun ω => ‖f1 ω‖ₑ) + fun ω => ‖f2 ω‖ₑ) + fun ω => ‖f3 ω‖ₑ) ω ^ p ∂μ) ^ (1 / p) := by
    gcongr with ω
    simp only [Pi.add_apply]
    exact (eNorm_add_le _ _).trans (by gcongr; exact eNorm_add_le _ _)
  refine s1.trans ((ENNReal.lintegral_Lp_add_le (h1.eNorm.add h2.eNorm).aemeasurable h3.eNorm.aemeasurable hp).trans ?_)
  gcongr
  exact ENNReal.lintegral_Lp_add_le h1.eNorm.aemeasurable h2.eNorm.aemeasurable hp

section Action

variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

/-- The variance of the field with the levels `j < i`. -/
def vr (b : X → T → ℝ) (lev : T → ℕ) (i : ℕ) (x : X) : ℝ := ∑ t, cut b lev i x t ^ 2

/-- The action of the square `k` for the values `φ` of the field and the variance `v`. -/
def actv (sq : X → J) (f3 f2 f1 : X → ℝ) (k : J) (v φ : X → ℝ) : ℝ :=
  ∑ x ∈ univ.filter (fun x => sq x = k), (f3 x * (φ x ^ 3 - 3 * v x * φ x) + f2 x * (φ x ^ 2 - v x) + f1 x * φ x)

/-- The action of the square `k` for the field with the levels `j < i`, normal ordered with its own variance. -/
def act (b : X → T → ℝ) (lev : T → ℕ) (sq : X → J) (f3 f2 f1 : X → ℝ) (k : J) (i : ℕ) (ξ : T → ℝ) : ℝ :=
  actv sq f3 f2 f1 k (vr b lev i) fun x => fld b lev i x ξ

/-- The factor `exp (-i g act)`. -/
noncomputable def Fc (b : X → T → ℝ) (lev : T → ℕ) (sq : X → J) (f3 f2 f1 : X → ℝ) (g : ℝ) (k : J) (i : ℕ) (ξ : T → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((-(g * act b lev sq f3 f2 f1 k i ξ) : ℝ) : ℂ))

variable {b : X → T → ℝ} {lev : T → ℕ} {sq : X → J} {f3 f2 f1 : X → ℝ}

/-- The coefficients of the cubic, the quadratic, and the linear part. -/
def C3 (b : X → T → ℝ) (lev : T → ℕ) (sq : X → J) (f3 : X → ℝ) (k : J) (i : ℕ) (a b' e : T) : ℝ :=
  ∑ x ∈ univ.filter (fun x => sq x = k), f3 x * (cut b lev i x a * cut b lev i x b' * cut b lev i x e)
def C2 (b : X → T → ℝ) (lev : T → ℕ) (sq : X → J) (f2 : X → ℝ) (k : J) (i : ℕ) (a b' : T) : ℝ :=
  ∑ x ∈ univ.filter (fun x => sq x = k), f2 x * (cut b lev i x a * cut b lev i x b')
def C1 (b : X → T → ℝ) (lev : T → ℕ) (sq : X → J) (f1 : X → ℝ) (k : J) (i : ℕ) (a : T) : ℝ :=
  ∑ x ∈ univ.filter (fun x => sq x = k), f1 x * cut b lev i x a

lemma act_eq (k : J) (i : ℕ) (ξ : T → ℝ) : act b lev sq f3 f2 f1 k i ξ =
    Q3 (C3 b lev sq f3 k i) ξ + Q2 (C2 b lev sq f2 k i) ξ + ∑ t, C1 b lev sq f1 k i t * ξ t := by
  have e3 : Q3 (C3 b lev sq f3 k i) ξ = ∑ x ∈ univ.filter (fun x => sq x = k), f3 x * (fld b lev i x ξ ^ 3 -
      3 * vr b lev i x * fld b lev i x ξ) := by
    unfold C3
    rw [Q3_sum (univ.filter fun x => sq x = k) f3 fun x a b' e => cut b lev i x a * cut b lev i x b' * cut b lev i x e]
    exact sum_congr rfl fun x _ => by rw [Q3_prod]; rfl
  have e2 : Q2 (C2 b lev sq f2 k i) ξ = ∑ x ∈ univ.filter (fun x => sq x = k), f2 x * (fld b lev i x ξ ^ 2 - vr b lev i x) := by
    unfold C2
    rw [Q2_sum (univ.filter fun x => sq x = k) f2 fun x a b' => cut b lev i x a * cut b lev i x b']
    exact sum_congr rfl fun x _ => by rw [Q2_prod]; rfl
  have e1 : ∑ t, C1 b lev sq f1 k i t * ξ t = ∑ x ∈ univ.filter (fun x => sq x = k), f1 x * fld b lev i x ξ := by
    unfold C1 fld
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => by ring
  rw [e3, e2, e1, ← sum_add_distrib, ← sum_add_distrib]
  rfl

/-! ### The coefficients of the differences -/

/-- The full coefficients. -/
def S3 (b : X → T → ℝ) (sq : X → J) (f3 : X → ℝ) (k : J) (a b' e : T) : ℝ :=
  ∑ x ∈ univ.filter (fun x => sq x = k), f3 x * (b x a * b x b' * b x e)
def S2 (b : X → T → ℝ) (sq : X → J) (f2 : X → ℝ) (k : J) (a b' : T) : ℝ :=
  ∑ x ∈ univ.filter (fun x => sq x = k), f2 x * (b x a * b x b')
def S1 (b : X → T → ℝ) (sq : X → J) (f1 : X → ℝ) (k : J) (a : T) : ℝ := ∑ x ∈ univ.filter (fun x => sq x = k), f1 x * b x a

/-- The sums of the squares of the coefficients with one index at the level `j` are at most `η j`. -/
structure LevelBound (b : X → T → ℝ) (lev : T → ℕ) (sq : X → J) (f3 f2 f1 : X → ℝ) (η : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ η j
  cubic : ∀ k j, ∑ a, ∑ b', ∑ e, (if lev a = j then S3 b sq f3 k a b' e ^ 2 else 0) ≤ η j
  quadratic : ∀ k j, ∑ a, ∑ b', (if lev a = j then S2 b sq f2 k a b' ^ 2 else 0) ≤ η j
  linear : ∀ k j, ∑ a, (if lev a = j then S1 b sq f1 k a ^ 2 else 0) ≤ η j

lemma C3_eq (k : J) (i : ℕ) (a b' e : T) : C3 b lev sq f3 k i a b' e =
    if lev a < i ∧ lev b' < i ∧ lev e < i then S3 b sq f3 k a b' e else 0 := by
  unfold C3 S3 cut
  by_cases h1 : lev a < i <;> by_cases h2 : lev b' < i <;> by_cases h3 : lev e < i <;> simp [h1, h2, h3]

lemma C2_eq (k : J) (i : ℕ) (a b' : T) : C2 b lev sq f2 k i a b' =
    if lev a < i ∧ lev b' < i then S2 b sq f2 k a b' else 0 := by
  unfold C2 S2 cut
  by_cases h1 : lev a < i <;> by_cases h2 : lev b' < i <;> simp [h1, h2]

lemma C1_eq (k : J) (i : ℕ) (a : T) : C1 b lev sq f1 k i a = if lev a < i then S1 b sq f1 k a else 0 := by
  unfold C1 S1 cut
  by_cases h1 : lev a < i <;> simp [h1]

lemma sum_C3_le {η : ℕ → ℝ} (h : LevelBound b lev sq f3 f2 f1 η) (k : J) (j : ℕ) :
    ∑ a, ∑ b', ∑ e, (C3 b lev sq f3 k (j + 1) a b' e - C3 b lev sq f3 k j a b' e) ^ 2 ≤ 3 * η j := by
  have hsymm1 : ∀ a b' e, S3 b sq f3 k a b' e = S3 b sq f3 k b' a e := fun a b' e =>
    sum_congr rfl fun x _ => by ring
  have hsymm2 : ∀ a b' e, S3 b sq f3 k a b' e = S3 b sq f3 k e b' a := fun a b' e =>
    sum_congr rfl fun x _ => by ring
  have h1 : ∀ a b' e, (C3 b lev sq f3 k (j + 1) a b' e - C3 b lev sq f3 k j a b' e) ^ 2 ≤
      (if lev a = j then S3 b sq f3 k a b' e ^ 2 else 0) + (if lev b' = j then S3 b sq f3 k a b' e ^ 2 else 0) +
        (if lev e = j then S3 b sq f3 k a b' e ^ 2 else 0) := by
    intro a b' e
    rw [C3_eq, C3_eq]
    have hS := sq_nonneg (S3 b sq f3 k a b' e)
    split_ifs <;> first | (exfalso; omega) | (simp only [sub_self, sub_zero]; nlinarith)
  have s2 : ∑ a, ∑ b', ∑ e, (if lev b' = j then S3 b sq f3 k a b' e ^ 2 else 0) ≤ η j := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) (h.cubic k j)
    exact sum_congr rfl fun b' _ => sum_congr rfl fun a _ => sum_congr rfl fun e _ => by rw [hsymm1]
  have s3 : ∑ a, ∑ b', ∑ e, (if lev e = j then S3 b sq f3 k a b' e ^ 2 else 0) ≤ η j := by
    have e1 : ∑ a, ∑ b', ∑ e, (if lev e = j then S3 b sq f3 k a b' e ^ 2 else 0) =
        ∑ e, ∑ b', ∑ a, (if lev e = j then S3 b sq f3 k e b' a ^ 2 else 0) := by
      rw [sum_comm' (s := univ) (t := fun _ => univ) (t' := univ) (s' := fun _ => univ) (by simp)]
      rw [sum_congr rfl fun b' _ => sum_comm, sum_comm]
      exact sum_congr rfl fun e _ => sum_congr rfl fun b' _ => sum_congr rfl fun a _ => by rw [hsymm2]
    rw [e1]; exact h.cubic k j
  calc ∑ a, ∑ b', ∑ e, (C3 b lev sq f3 k (j + 1) a b' e - C3 b lev sq f3 k j a b' e) ^ 2
      ≤ ∑ a, ∑ b', ∑ e, ((if lev a = j then S3 b sq f3 k a b' e ^ 2 else 0) + (if lev b' = j then S3 b sq f3 k a b' e ^ 2 else 0) +
        (if lev e = j then S3 b sq f3 k a b' e ^ 2 else 0)) :=
        sum_le_sum fun a _ => sum_le_sum fun b' _ => sum_le_sum fun e _ => h1 a b' e
    _ = ∑ a, ∑ b', ∑ e, (if lev a = j then S3 b sq f3 k a b' e ^ 2 else 0) +
        ∑ a, ∑ b', ∑ e, (if lev b' = j then S3 b sq f3 k a b' e ^ 2 else 0) +
        ∑ a, ∑ b', ∑ e, (if lev e = j then S3 b sq f3 k a b' e ^ 2 else 0) := by simp only [sum_add_distrib]
    _ ≤ 3 * η j := by linarith [h.cubic k j]

lemma sum_C2_le {η : ℕ → ℝ} (h : LevelBound b lev sq f3 f2 f1 η) (k : J) (j : ℕ) :
    ∑ a, ∑ b', (C2 b lev sq f2 k (j + 1) a b' - C2 b lev sq f2 k j a b') ^ 2 ≤ 2 * η j := by
  have hsymm : ∀ a b', S2 b sq f2 k a b' = S2 b sq f2 k b' a := fun a b' => sum_congr rfl fun x _ => by ring
  have h1 : ∀ a b', (C2 b lev sq f2 k (j + 1) a b' - C2 b lev sq f2 k j a b') ^ 2 ≤
      (if lev a = j then S2 b sq f2 k a b' ^ 2 else 0) + (if lev b' = j then S2 b sq f2 k a b' ^ 2 else 0) := by
    intro a b'
    rw [C2_eq, C2_eq]
    have hS := sq_nonneg (S2 b sq f2 k a b')
    split_ifs <;> first | (exfalso; omega) | (simp only [sub_self, sub_zero]; nlinarith)
  have s2 : ∑ a, ∑ b', (if lev b' = j then S2 b sq f2 k a b' ^ 2 else 0) ≤ η j := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) (h.quadratic k j)
    exact sum_congr rfl fun b' _ => sum_congr rfl fun a _ => by rw [hsymm]
  calc ∑ a, ∑ b', (C2 b lev sq f2 k (j + 1) a b' - C2 b lev sq f2 k j a b') ^ 2
      ≤ ∑ a, ∑ b', ((if lev a = j then S2 b sq f2 k a b' ^ 2 else 0) + (if lev b' = j then S2 b sq f2 k a b' ^ 2 else 0)) :=
        sum_le_sum fun a _ => sum_le_sum fun b' _ => h1 a b'
    _ = ∑ a, ∑ b', (if lev a = j then S2 b sq f2 k a b' ^ 2 else 0) + ∑ a, ∑ b', (if lev b' = j then S2 b sq f2 k a b' ^ 2 else 0) := by
        simp only [sum_add_distrib]
    _ ≤ 2 * η j := by linarith [h.quadratic k j]

lemma sum_C1_le {η : ℕ → ℝ} (h : LevelBound b lev sq f3 f2 f1 η) (k : J) (j : ℕ) :
    ∑ a, (C1 b lev sq f1 k (j + 1) a - C1 b lev sq f1 k j a) ^ 2 ≤ η j := by
  refine le_trans (sum_le_sum fun a _ => ?_) (h.linear k j)
  rw [C1_eq, C1_eq]
  have hS := sq_nonneg (S1 b sq f1 k a)
  split_ifs <;> first | (exfalso; omega) | (simp only [sub_self, sub_zero]; nlinarith)

/-! ### The norms of the differences -/

lemma sum_enorm_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ∑ i ∈ s, ‖f i‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∑ i ∈ s, f i ^ 2) := by
  simp_rw [enorm_sq_eq]
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]

/-- `‖act k (j+1) - act k j‖_{2q}² ≤ (18 (4 q)³)² η j`. -/
theorem N2_act_sub_le {η : ℕ → ℝ} (h : LevelBound b lev sq f3 f2 f1 η) {q : ℕ} (hq : 1 ≤ q) (k : J) (j : ℕ) :
    N2 ((2 * q : ℕ) : ℝ) (fun ξ => act b lev sq f3 f2 f1 k (j + 1) ξ - act b lev sq f3 f2 f1 k j ξ) (gam T) ≤
      ENNReal.ofReal ((18 * (4 * q) ^ 3) ^ 2 * η j) := by
  set p : ℝ := ((2 * q : ℕ) : ℝ) with hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp2 : 2 ≤ p := by rw [hp]; push_cast; linarith
  have hη := h.nonneg j
  set D3 : T → T → T → ℝ := fun a b' e => C3 b lev sq f3 k (j + 1) a b' e - C3 b lev sq f3 k j a b' e with hD3
  set D2 : T → T → ℝ := fun a b' => C2 b lev sq f2 k (j + 1) a b' - C2 b lev sq f2 k j a b' with hD2
  set D1 : T → ℝ := fun a => C1 b lev sq f1 k (j + 1) a - C1 b lev sq f1 k j a with hD1
  have e1 : (fun ξ => act b lev sq f3 f2 f1 k (j + 1) ξ - act b lev sq f3 f2 f1 k j ξ) =
      fun ξ => Q3 D3 ξ + Q2 D2 ξ + ∑ t, D1 t * ξ t := by
    ext ξ
    rw [act_eq, act_eq, hD3, hD2, hD1, ← Q3_sub, ← Q2_sub]
    simp only [sub_mul, sum_sub_distrib]
    ring
  -- the moments
  set m : ℝ≥0∞ := mom p ^ (2 / p) with hm
  have hm' : m ≤ ENNReal.ofReal ((4 * q) ^ 2) := by
    have h1 := mom_le hq
    calc m ≤ ENNReal.ofReal ((4 * q) ^ (2 * q)) ^ (2 / p) := by rw [hm]; gcongr
      _ = ENNReal.ofReal ((4 * q) ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast (4 * (q : ℝ)) (2 * q), ← Real.rpow_mul (by positivity), ← hp]
        rw [show p * (2 / p) = (2 : ℕ) by field_simp; norm_num, Real.rpow_natCast]
  have t3 : N2 p (Q3 D3) (gam T) ≤ ENNReal.ofReal (96 * (4 * q) ^ 6 * η j) := by
    refine (N2_Q3 D3 hp2).trans ?_
    have h1 : ∑ a, ∑ b', ∑ e, ‖D3 a b' e‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (3 * η j) := by
      have s1 : ∀ a, ∑ b', ENNReal.ofReal (∑ e, D3 a b' e ^ 2) = ENNReal.ofReal (∑ b', ∑ e, D3 a b' e ^ 2) := fun a =>
        (ENNReal.ofReal_sum_of_nonneg fun b' _ => sum_nonneg fun e _ => sq_nonneg _).symm
      simp_rw [sum_enorm_sq, s1]
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => sum_nonneg fun b' _ => sum_nonneg fun e _ => sq_nonneg _]
      exact ENNReal.ofReal_le_ofReal (sum_C3_le h k j)
    calc 32 * m ^ 3 * ∑ a, ∑ b', ∑ e, ‖D3 a b' e‖ₑ ^ (2 : ℝ)
        ≤ 32 * ENNReal.ofReal ((4 * q) ^ 2) ^ 3 * ENNReal.ofReal (3 * η j) := by gcongr
      _ = ENNReal.ofReal (96 * (4 * q) ^ 6 * η j) := by
        rw [← ENNReal.ofReal_pow (by positivity), show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  have t2 : N2 p (Q2 D2) (gam T) ≤ ENNReal.ofReal (8 * (4 * q) ^ 4 * η j) := by
    refine (N2_Q2 D2 hp2).trans ?_
    have h1 : ∑ a, ∑ b', ‖D2 a b'‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 * η j) := by
      simp_rw [sum_enorm_sq]
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => sum_nonneg fun b' _ => sq_nonneg _]
      exact ENNReal.ofReal_le_ofReal (sum_C2_le h k j)
    calc 4 * m ^ 2 * ∑ a, ∑ b', ‖D2 a b'‖ₑ ^ (2 : ℝ)
        ≤ 4 * ENNReal.ofReal ((4 * q) ^ 2) ^ 2 * ENNReal.ofReal (2 * η j) := by gcongr
      _ = ENNReal.ofReal (8 * (4 * q) ^ 4 * η j) := by
        rw [← ENNReal.ofReal_pow (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  have t1 : N2 p (fun ξ : T → ℝ => ∑ t, D1 t * ξ t) (gam T) ≤ ENNReal.ofReal ((4 * q) ^ 2 * η j) := by
    rw [N2_lin D1 hp2, sum_enorm_sq, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact sum_C1_le h k j
  rw [e1]
  refine (N2_add3 (measurable_Q3 D3) (measurable_Q2 D2) (by fun_prop) (by linarith)).trans ?_
  have hQ : (1 : ℝ) ≤ 4 * q := by linarith
  calc 3 * (N2 p (Q3 D3) (gam T) + N2 p (Q2 D2) (gam T) + N2 p (fun ξ : T → ℝ => ∑ t, D1 t * ξ t) (gam T))
      ≤ 3 * (ENNReal.ofReal (96 * (4 * q) ^ 6 * η j) + ENNReal.ofReal (8 * (4 * q) ^ 4 * η j) +
          ENNReal.ofReal ((4 * q) ^ 2 * η j)) := by gcongr
    _ = ENNReal.ofReal (3 * (96 * (4 * q) ^ 6 * η j + 8 * (4 * q) ^ 4 * η j + (4 * q) ^ 2 * η j)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ ENNReal.ofReal ((18 * (4 * q) ^ 3) ^ 2 * η j) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 : (4 * (q : ℝ)) ^ 4 ≤ (4 * q) ^ 6 := pow_le_pow_right₀ hQ (by norm_num)
        have h2 : (4 * (q : ℝ)) ^ 2 ≤ (4 * q) ^ 6 := pow_le_pow_right₀ hQ (by norm_num)
        have h6 : (18 * (4 * (q : ℝ)) ^ 3) ^ 2 = 324 * (4 * q) ^ 6 := by ring
        rw [h6]
        have h7 : 3 * (96 * (4 * (q : ℝ)) ^ 6 + 8 * (4 * q) ^ 4 + (4 * q) ^ 2) ≤ 324 * (4 * q) ^ 6 := by
          have : (0 : ℝ) ≤ (4 * q) ^ 6 := by positivity
          linarith
        calc 3 * (96 * (4 * (q : ℝ)) ^ 6 * η j + 8 * (4 * q) ^ 4 * η j + (4 * q) ^ 2 * η j)
            = 3 * (96 * (4 * (q : ℝ)) ^ 6 + 8 * (4 * q) ^ 4 + (4 * q) ^ 2) * η j := by ring
          _ ≤ 324 * (4 * q) ^ 6 * η j := by gcongr

lemma norm_exp_sub_le (x y : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have h1 : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  have h2 : ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I y
  rw [h1, norm_mul, h2, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma norm_Fc (g : ℝ) (k : J) (i : ℕ) (ξ : T → ℝ) : ‖Fc b lev sq f3 f2 f1 g k i ξ‖ = 1 := by
  rw [Fc, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-- **The norms of the differences of the factors:** at most `w i = 18 g (4 q i)³ (η (i - 1))^(1/2)` in `L^(2 q i)`. -/
theorem norm_Fc_sub_le {η : ℕ → ℝ} (h : LevelBound b lev sq f3 f2 f1 η) {g : ℝ} (hg : 0 ≤ g) {q : ℕ} (hq : 1 ≤ q) (k : J) {i : ℕ}
    (hi : 1 ≤ i) :
    (∫⁻ ξ, ‖Fc b lev sq f3 f2 f1 g k i ξ - Fc b lev sq f3 f2 f1 g k (i - 1) ξ‖ₑ ^ ((2 * q : ℕ) : ℝ) ∂gam T) ^ (1 / ((2 * q : ℕ) : ℝ)) ≤
      ENNReal.ofReal (g * (18 * (4 * q) ^ 3) * Real.sqrt (η (i - 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set p : ℝ := ((2 * q : ℕ) : ℝ) with hp
  have hp0 : 0 < p := by rw [hp]; exact_mod_cast (by omega : 0 < 2 * q)
  set D : (T → ℝ) → ℝ := fun ξ => act b lev sq f3 f2 f1 k (j + 1) ξ - act b lev sq f3 f2 f1 k j ξ with hD
  have h1 : ∀ ξ, ‖Fc b lev sq f3 f2 f1 g k (j + 1) ξ - Fc b lev sq f3 f2 f1 g k j ξ‖ₑ ≤ ENNReal.ofReal g * ‖D ξ‖ₑ := by
    intro ξ
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hg]
    refine ENNReal.ofReal_le_ofReal ((norm_exp_sub_le _ _).trans (le_of_eq ?_))
    rw [hD, Real.norm_eq_abs, ← abs_of_nonneg hg, ← abs_mul, abs_of_nonneg hg, ← abs_neg]
    congr 1; ring
  have h2 := N2_act_sub_le h hq k j
  have h3 : (∫⁻ ξ, ‖D ξ‖ₑ ^ p ∂gam T) ^ (1 / p) ≤ ENNReal.ofReal (18 * (4 * q) ^ 3 * Real.sqrt (η j)) := by
    have e1 : (∫⁻ ξ, ‖D ξ‖ₑ ^ p ∂gam T) ^ (1 / p) = N2 p D (gam T) ^ (1 / 2 : ℝ) := by
      rw [N2, ← ENNReal.rpow_mul]; congr 1; field_simp
    rw [e1]
    calc N2 p D (gam T) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((18 * (4 * q) ^ 3) ^ 2 * η j) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (18 * (4 * q) ^ 3 * Real.sqrt (η j)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by have := h.nonneg j; positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  calc (∫⁻ ξ, ‖Fc b lev sq f3 f2 f1 g k (j + 1) ξ - Fc b lev sq f3 f2 f1 g k j ξ‖ₑ ^ p ∂gam T) ^ (1 / p)
      ≤ (∫⁻ ξ, (ENNReal.ofReal g * ‖D ξ‖ₑ) ^ p ∂gam T) ^ (1 / p) := by gcongr with ξ; exact h1 ξ
    _ = ENNReal.ofReal g * (∫⁻ ξ, ‖D ξ‖ₑ ^ p ∂gam T) ^ (1 / p) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top), ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal g * ENNReal.ofReal (18 * (4 * q) ^ 3 * Real.sqrt (η j)) := by gcongr
    _ = ENNReal.ofReal (g * (18 * (4 * q) ^ 3) * Real.sqrt (η j)) := by rw [← ENNReal.ofReal_mul hg]; congr 1; ring

/-- The factors are functions of the fields in the square. -/
lemma adapted_Fc (g : ℝ) : Adapted (Fld b lev sq) (Fc b lev sq f3 f2 f1 g) (gam T) where
  fac k i := by
    have key : ∀ (δ : Bool) (i' : ℕ), i' = (if δ then i else i - 1) →
        ∃ f : (X × Bool → ℝ) → ℂ, Measurable f ∧ ∀ ξ, Fc b lev sq f3 f2 f1 g k i' ξ = f (Fld b lev sq k i ξ) := by
      intro δ i' hi'
      refine ⟨fun v => Complex.exp (Complex.I * ((-(g * actv sq f3 f2 f1 k (vr b lev i') fun x => v (x, δ)) : ℝ) : ℂ)), ?_, fun ξ => ?_⟩
      · unfold actv; fun_prop
      · unfold Fc act
        have : actv sq f3 f2 f1 k (vr b lev i') (fun x => fld b lev i' x ξ) =
            actv sq f3 f2 f1 k (vr b lev i') fun x => Fld b lev sq k i ξ (x, δ) := by
          unfold actv
          refine sum_congr rfl fun x hx => ?_
          have hx' : sq x = k := (mem_filter.1 hx).2
          have : Fld b lev sq k i ξ (x, δ) = fld b lev i' x ξ := by simp only [Fld, hx', ite_true, hi']
          beta_reduce
          rw [this]
        rw [this]
    obtain ⟨f, hf, h1⟩ := key true i (by simp)
    obtain ⟨f', hf', h2⟩ := key false (i - 1) (by simp)
    exact ⟨f, f', hf, hf', h1, h2⟩
  memLp k i p _ := by
    refine MemLp.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun ξ => (norm_Fc g k i ξ).le)
    have : Measurable (act b lev sq f3 f2 f1 k i) := by
      unfold act actv
      exact Finset.measurable_sum _ fun x _ => by
        have := measurable_fld b lev i x
        fun_prop
    unfold Fc
    exact (by fun_prop : Measurable _).aestronglyMeasurable

lemma Fc_zero (g : ℝ) (k : J) (ξ : T → ℝ) : Fc b lev sq f3 f2 f1 g k 0 ξ = 1 := by
  have h1 : act b lev sq f3 f2 f1 k 0 ξ = 0 := by
    unfold act actv
    refine sum_eq_zero fun x _ => ?_
    simp [fld, vr, cut_zero]
  simp [Fc, h1]

/-- **Statement (a) for a Gaussian field with levels.** Hypotheses: the level `j` of the covariance has the range `j + 1` (`hR`), the
coefficients satisfy `LevelBound`, and the numbers `w i = 18 g (4 q i)³ (η (i-1))^(1/2)` are small. Conclusion: the partition function
lies between `exp (- 4 W |J|)` and `exp (4 W |J|)` in modulus, where `W` bounds the sums of the `w i`. In particular it is not zero. -/
theorem gauss_partition_bounds {d : J → J → ℕ} {cl : J → ℕ → ℕ × ℕ} {q : ℕ → ℕ} {η : ℕ → ℝ} {g W : ℝ} (hg : 0 ≤ g) (hq : ∀ i, 1 ≤ q i)
    (hcl : ∀ y i, (cl y i).1 = i) (hG : Geometry d cl fun c => ((2 * q c.1 : ℕ) : ℝ))
    (hR : ∀ x x' j, j + 1 < d (sq x) (sq x') → ∑ t, (if lev t = j then b x t * b x' t else 0) = 0)
    (h : LevelBound b lev sq f3 f2 f1 η) (hs : Small d fun _ i => g * (18 * (4 * q i) ^ 3) * Real.sqrt (η (i - 1)))
    (hW : ∀ N, ∑ i ∈ Icc 1 N, g * (18 * (4 * q i) ^ 3) * Real.sqrt (η (i - 1)) ≤ W) (n : J → ℕ) :
    Real.exp (-(4 * W * Fintype.card J)) ≤ ‖∫ ξ, ∏ k, Fc b lev sq f3 f2 f1 g k (n k) ξ ∂gam T‖ ∧
      ‖∫ ξ, ∏ k, Fc b lev sq f3 f2 f1 g k (n k) ξ ∂gam T‖ ≤ Real.exp (4 * W * Fintype.card J) :=
  partition_bounds (w := fun _ i => g * (18 * (4 * q i) ^ 3) * Real.sqrt (η (i - 1))) hG (separated_Fld hR) (adapted_Fc g)
    (fun k ξ => Fc_zero g k ξ) (fun _ i => by positivity) hs
    (fun k i hi => by rw [hcl]; exact norm_Fc_sub_le h hg (hq i) k hi) (fun _ => hW) n

end Action

end ClusterExpansion

end Part3
