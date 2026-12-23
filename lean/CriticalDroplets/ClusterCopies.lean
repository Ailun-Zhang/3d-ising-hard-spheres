import CriticalDroplets.ClusterLimit

/-!
# Cluster expansion, 8: sources, and the influence of one label

The paragraph "Sources" of Appendix B, on the lattice. The sources are additional sites with the factors `1 + ε_i X_i`. The normalized expectation of the factor of a source changes only a little if the label
of one other site is lowered: `System.step_bound`. The difference of the two quotients is an expectation over two independent copies of the field with a factor that is odd under their exchange, as in
Eq. (B.16); clusters that do not connect the two sites cancel. The sum over all labels of a second source gives the exponential decay, and the sum over the labels beyond the wall of a block the convergence for
large tori (`System.total_bound`). `lattice_sources` contains the bounds on the lattice; `g₀` does not depend on the number of the sources. `PP_window_eq`: with labels that see one block only the expectations
are the same on two tori.
-/

section Part1

/-!
## Two independent copies and an odd factor

If the factor of the site `k₀` changes its sign under an exchange that leaves the factors of all other sites except `s₀` invariant, then
only clusters that connect `k₀` with `s₀` contribute, and the expectation of the product decays exponentially with the distance of
the two sites (`odd_bound`). The exchange will be the one of two independent copies of a system; `Separated.double` shows that the
fields of two copies are separated if those of one copy are.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

/-! ### Two copies -/

section Double

/-- Rearrangement of four independent variables. -/
lemma map_comm4 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : ((P.prod Q).prod (P.prod Q)).map (fun z : (α × β) × (α × β) => ((z.1.1, z.2.1), (z.1.2, z.2.2))) =
      (P.prod P).prod (Q.prod Q) := by
  have hm : Measurable fun z : (α × β) × (α × β) => ((z.1.1, z.2.1), (z.1.2, z.2.2)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf1 : Measurable fun z : (α × β) × (α × β) => f ((z.1.1, z.2.1), (z.1.2, z.2.2)) := hf.comp hm
  rw [lintegral_map hf hm, lintegral_prod _ hf1.aemeasurable, lintegral_prod _ hf.aemeasurable,
    lintegral_prod _ (hf1.lintegral_prod_right').aemeasurable, lintegral_prod _ (hf.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun a => ?_
  have h1 : ∀ b, ∫⁻ y : α × β, f ((a, y.1), (b, y.2)) ∂P.prod Q = ∫⁻ a', ∫⁻ b', f ((a, a'), (b, b')) ∂Q ∂P := fun b => by
    rw [lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
  have h2 : ∀ a', ∫⁻ y : β × β, f ((a, a'), y) ∂Q.prod Q = ∫⁻ b, ∫⁻ b', f ((a, a'), (b, b')) ∂Q ∂Q := fun a' => by
    rw [lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
  simp only [h1, h2]
  have h3 : Measurable fun z : β × α => ∫⁻ b', f ((a, z.2), (z.1, b')) ∂Q := by
    have : Measurable fun z : (β × α) × β => f ((a, z.1.2), (z.1.1, z.2)) := by fun_prop
    exact this.lintegral_prod_right'
  exact lintegral_lintegral_swap h3.aemeasurable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The law of a variable together with an independent copy. -/
lemma map_double {γ : Type*} [MeasurableSpace γ] {Z : Ω → γ} (hZ : Measurable Z) :
    (μ.prod μ).map (fun p : Ω × Ω => (Z p.1, Z p.2)) = (μ.map Z).prod (μ.map Z) := by
  rw [Measure.map_prod_map _ _ hZ hZ]; rfl

/-- Independent variables remain independent if both are taken together with an independent copy. -/
lemma indep_double {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {U : Ω → α} {V : Ω → β} (h : IndepFun U V μ)
    (hU : Measurable U) (hV : Measurable V) :
    IndepFun (fun p : Ω × Ω => (U p.1, U p.2)) (fun p : Ω × Ω => (V p.1, V p.2)) (μ.prod μ) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hU.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hV.aemeasurable).2 inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 h
  have h2 : (μ.prod μ).map (fun p : Ω × Ω => ((U p.1, U p.2), (V p.1, V p.2))) =
      ((μ.map fun ω => (U ω, V ω)).prod (μ.map fun ω => (U ω, V ω))).map
        (fun z : (α × β) × (α × β) => ((z.1.1, z.2.1), (z.1.2, z.2.2))) := by
    rw [Measure.map_prod_map _ _ (hU.prodMk hV) (hU.prodMk hV), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h2, h1, map_comm4, map_double hU, map_double hV]

variable {J E : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace E] {d : J → J → ℕ} {Φ : J → ℕ → Ω → E}

/-- The fields of two independent copies are separated. -/
theorem Separated.double (h : Separated d Φ μ) :
    Separated d (fun k i (p : Ω × Ω) => (Φ k i p.1, Φ k i p.2)) (μ.prod μ) where
  meas k i := ((h.meas k i).comp measurable_fst).prodMk ((h.meas k i).comp measurable_snd)
  indep A B n hAB := by
    have h1 := indep_double (h.indep A B n hAB) (measurable_pi_iff.2 fun a : A => h.meas a (n a)) (measurable_pi_iff.2 fun b : B => h.meas b (n b))
    have hm : ∀ S : Finset J, Measurable fun (v : (S → E) × (S → E)) (a : S) => (v.1 a, v.2 a) := fun S => by
      refine measurable_pi_iff.2 fun a => ?_
      exact ((measurable_pi_apply a).comp measurable_fst).prodMk ((measurable_pi_apply a).comp measurable_snd)
    exact h1.comp (hm A) (hm B)

/-- The exchange of the two copies. -/
lemma mp_swap : MeasurePreserving (Prod.swap : Ω × Ω → Ω × Ω) (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap

end Double

/-! ### The odd factor -/

section Odd

variable {J : Type*} [Fintype J] [DecidableEq J] {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : J → J → ℕ} {Φ : J → ℕ → Ω → E} {F : J → ℕ → Ω → ℂ} {𝒞 : Type*} [DecidableEq 𝒞] {cl : J → ℕ → 𝒞} {pc : 𝒞 → ℝ}

/-- The factor of the site `k₀` is replaced by one. -/
def without (F : J → ℕ → Ω → ℂ) (k₀ : J) : J → ℕ → Ω → ℂ := fun k => if k = k₀ then fun _ _ => 1 else F k

lemma without_self (F : J → ℕ → Ω → ℂ) (k₀ : J) (i : ℕ) (ω : Ω) : without F k₀ k₀ i ω = 1 := by simp [without]

lemma without_of_ne (F : J → ℕ → Ω → ℂ) {k₀ k : J} (h : k ≠ k₀) : without F k₀ k = F k := by simp [without, h]

lemma Adapted.without (hF : Adapted Φ F μ) (k₀ : J) : Adapted Φ (without F k₀) μ where
  fac k i := by
    by_cases h : k = k₀
    · subst h
      exact ⟨fun _ => 1, fun _ => 1, measurable_const, measurable_const, fun ω => without_self F _ _ ω, fun ω => without_self F _ _ ω⟩
    · rw [without_of_ne F h]; exact hF.fac k i
  memLp k i p hp := by
    by_cases h : k = k₀
    · subst h
      have : ClusterExpansion.without F k k i = fun _ => 1 := by ext ω; exact without_self F _ _ ω
      rw [this]; exact memLp_const 1
    · rw [without_of_ne F h]; exact hF.memLp k i p hp

/-- A family of factors with one of them multiplied by a constant. -/
def scaled (F : J → ℕ → Ω → ℂ) (k₀ : J) (l : ℝ) : J → ℕ → Ω → ℂ := fun k => if k = k₀ then fun i ω => (l : ℂ) * F k i ω else F k

lemma scaled_self (F : J → ℕ → Ω → ℂ) (k₀ : J) (l : ℝ) (i : ℕ) (ω : Ω) : scaled F k₀ l k₀ i ω = l * F k₀ i ω := by simp [scaled]

lemma scaled_of_ne (F : J → ℕ → Ω → ℂ) {k₀ k : J} (l : ℝ) (h : k ≠ k₀) : scaled F k₀ l k = F k := by simp [scaled, h]

lemma Adapted.scaled (hF : Adapted Φ F μ) (k₀ : J) (l : ℝ) : Adapted Φ (scaled F k₀ l) μ where
  fac k i := by
    by_cases h : k = k₀
    · subst h
      obtain ⟨f, f', hf, hf', e, e'⟩ := hF.fac k i
      exact ⟨fun v => l * f v, fun v => l * f' v, hf.const_mul _, hf'.const_mul _, fun ω => by rw [scaled_self, e],
        fun ω => by rw [scaled_self, e']⟩
    · rw [scaled_of_ne F l h]; exact hF.fac k i
  memLp k i p hp := by
    by_cases h : k = k₀
    · subst h
      have : ClusterExpansion.scaled F k l k i = fun ω => (l : ℂ) * F k i ω := by ext ω; exact scaled_self F _ l _ ω
      rw [this]; exact (hF.memLp k i p hp).const_mul _
    · rw [scaled_of_ne F l h]; exact hF.memLp k i p hp

/-- The factor by which a linked square with the label `i` can change the weight `exp (-c dist)`. -/
noncomputable def kap (c : ℝ) (i : ℕ) : ℝ := 2 * Real.exp (c * (i + 2))

lemma one_le_kap {c : ℝ} (hc : 0 ≤ c) (i : ℕ) : 1 ≤ kap c i := by
  have : 1 ≤ Real.exp (c * (i + 2)) := Real.one_le_exp (by positivity)
  unfold kap; linarith

/-- The smallness of a sum of two families of weights. -/
lemma Small.mono {v v' : J → ℕ → ℝ} (h : Small d v') (hv : ∀ k i, v k i ≤ v' k i) : Small d v := fun y N =>
  (sum_le_sum fun k _ => sum_le_sum fun i _ => by split_ifs; exacts [hv k i, le_rfl]).trans (h y N)

/-- **Clusters that do not reach the site `s₀` cancel** (auxiliary form: all weights are small). -/
lemma odd_bound_aux (hG : Geometry d cl pc) (h : Separated d Φ μ) (hF : Adapted Φ F μ) {S : Ω → Ω} (hS : MeasurePreserving S μ μ)
    {k₀ s₀ : J} (hodd : ∀ i ω, F k₀ i (S ω) = -F k₀ i ω) (heven : ∀ k, k ≠ k₀ → k ≠ s₀ → ∀ i ω, F k i (S ω) = F k i ω)
    (h00 : ∀ ω, F k₀ 0 ω = 0) (h01 : ∀ k, k ≠ k₀ → ∀ ω, F k 0 ω = 1) {w : J → ℕ → ℝ} (hw : ∀ k i, 0 ≤ w k i)
    (hm : ∀ k i, 1 ≤ i → (∫⁻ ω, ‖F k i ω - F k (i - 1) ω‖ₑ ^ pc (cl k i) ∂μ) ^ (1 / pc (cl k i)) ≤ ENNReal.ofReal (w k i))
    {D : J → ℕ} (hD0 : D s₀ = 0) (hD : ∀ y k i, y ≠ k → d y k ≤ i → D y ≤ D k + i + 2) {c : ℝ} (hc : 0 ≤ c)
    (hs : Small d fun k i => w k i * kap c i) (n : J → ℕ) :
    ‖∫ ω, ∏ k, F k (n k) ω ∂μ‖ ≤ (∑ i ∈ Icc 1 (n k₀), w k₀ i) * (2 * Real.exp (-(c * D k₀))) * ‖∫ ω, ∏ k ∈ univ.erase k₀, F k (n k) ω ∂μ‖ := by
  have hκ1 : ∀ i, 1 ≤ kap c i := one_le_kap hc
  have hκ0 : ∀ i, 0 ≤ kap c i := fun i => zero_le_one.trans (hκ1 i)
  have hF' := hF.without k₀
  -- the partition functions without the odd factor
  have hws : Small d w := hs.mono fun k i => le_mul_of_one_le_right (hw k i) (hκ1 i)
  have hratio := (ratio_bounds hG h hF' (fun k ω => by
      by_cases hk : k = k₀
      · subst hk; exact without_self F _ _ ω
      · rw [without_of_ne F hk]; exact h01 k hk ω) hw hws (fun k i hi => by
      by_cases hk : k = k₀
      · subst hk
        have hp := hG.p_pos k i hi
        simp only [without_self, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp, lintegral_zero]
        rw [ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
      · rw [without_of_ne F hk]; exact hm k i hi)).1
  set Q : (J → ℕ) → ℝ := fun m => ‖Zf (ClusterExpansion.without F k₀) μ ∅ m‖ with hQ
  set θ : Finset J → ℝ := fun Y => ∑ y ∈ Y, Real.exp (-(c * D y)) with hθ
  have hθ0 : ∀ Y, 0 ≤ θ Y := fun Y => sum_nonneg fun _ _ => (Real.exp_pos _).le
  -- the terminal states
  have hterm : ∀ Y n, ({k₀} : Finset J) ⊆ Y → (∀ k, k ∉ Y → 1 ≤ n k → ¬ Linked d Y n k (n k)) →
      ‖Zf F μ Y n‖ ≤ (∏ y ∈ Y, w y (n y)) * θ Y * Q (zeroOn Y n) := by
    intro Y n hY ht
    have hk₀ : k₀ ∈ Y := hY (mem_singleton_self _)
    have hP : 0 ≤ ∏ y ∈ Y, w y (n y) := prod_nonneg fun _ _ => hw _ _
    have e1 : ∫ ω, ∏ k ∈ Yᶜ, F k (n k) ω ∂μ = Zf (ClusterExpansion.without F k₀) μ ∅ (zeroOn Y n) := by
      rw [Zf_zeroOn (F := ClusterExpansion.without F k₀) fun k ω => by
        by_cases hk : k = k₀
        · subst hk; exact without_self F _ _ ω
        · rw [without_of_ne F hk]; exact h01 k hk ω]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      refine prod_congr rfl fun k hk => ?_
      have hkk : k ≠ k₀ := fun hkk => mem_compl.1 hk (by rw [hkk]; exact hk₀)
      rw [without_of_ne F hkk]
    rw [Zf_factor h hF hG.pos ht, e1, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hs₀ : s₀ ∈ Y
    · -- the cluster contains both sites
      have h1 : 1 ≤ θ Y := by
        have h2 := single_le_sum (f := fun y => Real.exp (-(c * D y))) (fun y _ => (Real.exp_pos _).le) hs₀
        simpa [hD0] using h2
      exact (norm_prod_diff_le hG h hF hw Y n fun k _ hk => hm k _ hk).trans (le_mul_of_one_le_right hP h1)
    · -- the exchange gives zero
      set f : Ω → ℂ := fun ω => ∏ y ∈ Y, (F y (n y) ω - F y (n y - 1) ω) with hf
      have hfm : AEStronglyMeasurable f μ := by
        have := (integrable_prod_of_memLp (μ := μ) Y (G := fun y ω => F y (n y) ω - F y (n y - 1) ω) fun y _ p hp => hF.memLp_sub y _ p hp)
        exact this.aestronglyMeasurable
      have h1 : ∀ ω, f (S ω) = -f ω := fun ω => by
        rw [hf]
        beta_reduce
        rw [← mul_prod_erase _ _ hk₀, ← mul_prod_erase _ (fun y => F y (n y) ω - F y (n y - 1) ω) hk₀, hodd, hodd]
        rw [prod_congr rfl fun y hy => by
          rw [heven y (ne_of_mem_erase hy) fun hy' => hs₀ (hy' ▸ mem_of_mem_erase hy),
            heven y (ne_of_mem_erase hy) fun hy' => hs₀ (hy' ▸ mem_of_mem_erase hy)]]
        ring
      have h2 : ∫ ω, f ω ∂μ = 0 := by
        have h3 : ∫ ω, f (S ω) ∂μ = ∫ ω, f ω ∂μ := by
          rw [← integral_map hS.aemeasurable (by rw [hS.map_eq]; exact hfm), hS.map_eq]
        simp_rw [h1, integral_neg] at h3
        exact self_eq_neg.1 h3.symm
      rw [h2, norm_zero]
      exact mul_nonneg hP (hθ0 Y)
  -- the weight
  have hθs : ∀ Y (n : J → ℕ) k, ({k₀} : Finset J) ⊆ Y → k ∉ Y → Linked d Y n k (n k) → θ (insert k Y) ≤ kap c (n k) * θ Y := by
    intro Y n k _ hk hl
    obtain ⟨y, hy, hyk⟩ := hl
    have h1 := hD y k (n k) (ne_of_mem_of_not_mem hy hk) (hyk.trans (min_le_right _ _))
    have h2 : Real.exp (-(c * D k)) ≤ Real.exp (c * (n k + 2)) * Real.exp (-(c * D y)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h3 : (D y : ℝ) ≤ D k + n k + 2 := by exact_mod_cast h1
      nlinarith
    have h4 : Real.exp (-(c * D y)) ≤ θ Y := single_le_sum (f := fun y => Real.exp (-(c * D y))) (fun y _ => (Real.exp_pos _).le) hy
    have h5 : 1 ≤ Real.exp (c * (n k + 2)) := Real.one_le_exp (by positivity)
    rw [hθ]
    beta_reduce
    rw [sum_insert hk]
    unfold kap
    have h6 := hθ0 Y
    calc Real.exp (-(c * D k)) + θ Y ≤ Real.exp (c * (n k + 2)) * θ Y + Real.exp (c * (n k + 2)) * θ Y := by
          refine add_le_add (h2.trans (by gcongr)) (le_mul_of_one_le_left h6 h5)
      _ = 2 * Real.exp (c * (n k + 2)) * θ Y := by ring
  -- states that begin at `k₀`
  have hstart : ∀ n : J → ℕ, ‖Zf F μ {k₀} n‖ ≤ w k₀ (n k₀) * Real.exp (-(c * D k₀)) * Real.exp (1 / 4) * Q (zeroOn {k₀} n) := by
    intro n
    have h1 := cluster_bound_of_small (d := d) (W := Zf F μ) (Q := Q) (w := w) (κ := fun _ i => kap c i) (θ := θ) (Y₀ := {k₀})
      hG.self (fun _ => norm_nonneg _) hw (fun _ i => hκ0 i) hθ0 hs
      (fun Y n k _ hk hn => by rw [Zf_rec hF Y n k hk hn]; exact norm_add_le _ _) hterm hθs
      (fun m k hk => ((hratio m k hk).1).trans (by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have := le_mul_of_one_le_right (hw k (m k)) (hκ1 (m k))
        linarith)) {k₀} n (Subset.refl _)
    simpa [hθ] using h1
  -- all labels of the odd factor
  have hall : ∀ t : ℕ, ‖Zf F μ ∅ (Function.update n k₀ t)‖ ≤
      (∑ i ∈ Icc 1 t, w k₀ i) * (Real.exp (-(c * D k₀)) * Real.exp (1 / 4) * Q (zeroOn {k₀} n)) := by
    intro t
    induction t with
    | zero =>
      have : Zf F μ ∅ (Function.update n k₀ 0) = 0 := by
        unfold Zf
        have h1 : ∀ ω, ∏ k ∈ (∅ : Finset J)ᶜ, F k (Function.update n k₀ 0 k) ω = 0 := fun ω =>
          prod_eq_zero (mem_compl.2 (notMem_empty k₀)) (by rw [Function.update_self, h00])
        simp only [prod_empty, one_mul, h1, integral_zero]
      simp [this]
    | succ t ih =>
      have h1 := Zf_rec hF ∅ (Function.update n k₀ (t + 1)) k₀ (notMem_empty _) (by rw [Function.update_self]; omega)
      have h2 : lower (Function.update n k₀ (t + 1)) k₀ = Function.update n k₀ t := by
        rw [lower, Function.update_idem, Function.update_self]; rfl
      have h3 : zeroOn {k₀} (Function.update n k₀ (t + 1)) = zeroOn {k₀} n := by
        ext k
        by_cases hk : k = k₀
        · subst hk; simp [zeroOn]
        · simp [zeroOn, hk, Function.update_of_ne hk]
      have h4 := hstart (Function.update n k₀ (t + 1))
      rw [h3, Function.update_self] at h4
      rw [h1, h2, sum_Icc_succ_top (by omega), add_mul]
      refine (norm_add_le _ _).trans (add_le_add ih (h4.trans (le_of_eq (by simp only [insert_empty_eq] at *; ring))))
  have e1 : Zf F μ ∅ (Function.update n k₀ (n k₀)) = ∫ ω, ∏ k, F k (n k) ω ∂μ := by rw [Function.update_eq_self]; simp [Zf]
  have e2 : Q (zeroOn {k₀} n) = ‖∫ ω, ∏ k ∈ univ.erase k₀, F k (n k) ω ∂μ‖ := by
    rw [hQ]
    beta_reduce
    rw [Zf_zeroOn (F := ClusterExpansion.without F k₀) fun k ω => by
      by_cases hk : k = k₀
      · subst hk; exact without_self F _ _ ω
      · rw [without_of_ne F hk]; exact h01 k hk ω]
    have h1 : ({k₀} : Finset J)ᶜ = univ.erase k₀ := by ext k; simp
    rw [h1]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact prod_congr rfl fun k hk => by rw [without_of_ne F (ne_of_mem_erase hk)]
  have h1 := hall (n k₀)
  rw [e1, e2] at h1
  refine h1.trans ?_
  have h2 : Real.exp (1 / 4) ≤ 2 := by
    refine le_trans (Real.exp_le_exp.2 (by norm_num)) exp_three_eighths
  have h3 : 0 ≤ ∑ i ∈ Icc 1 (n k₀), w k₀ i := sum_nonneg fun i _ => hw k₀ i
  calc (∑ i ∈ Icc 1 (n k₀), w k₀ i) * (Real.exp (-(c * D k₀)) * Real.exp (1 / 4) * ‖∫ ω, ∏ k ∈ univ.erase k₀, F k (n k) ω ∂μ‖)
      ≤ (∑ i ∈ Icc 1 (n k₀), w k₀ i) * (Real.exp (-(c * D k₀)) * 2 * ‖∫ ω, ∏ k ∈ univ.erase k₀, F k (n k) ω ∂μ‖) := by gcongr
    _ = _ := by ring

/-- **Decay with the distance.** The factor of the site `k₀` is odd, the ones of all other sites except `s₀` are even under a measure
preserving map. The weights of the sites `k ≠ k₀`, multiplied by `kap c i = 2 exp (c (i + 2))`, are small, and the sum of the
weights `w k₀ i kap c i` is at most `A`. Then the expectation of the product is at most `2 A exp (-c D k₀)` times the one without the odd
factor, where `D k` is the distance of `k` from `s₀`. -/
theorem odd_bound (hG : Geometry d cl pc) (h : Separated d Φ μ) (hF : Adapted Φ F μ) {S : Ω → Ω} (hS : MeasurePreserving S μ μ)
    {k₀ s₀ : J} (hodd : ∀ i ω, F k₀ i (S ω) = -F k₀ i ω) (heven : ∀ k, k ≠ k₀ → k ≠ s₀ → ∀ i ω, F k i (S ω) = F k i ω)
    (h00 : ∀ ω, F k₀ 0 ω = 0) (h01 : ∀ k, k ≠ k₀ → ∀ ω, F k 0 ω = 1) {w : J → ℕ → ℝ} (hw : ∀ k i, 0 ≤ w k i)
    (hm : ∀ k i, 1 ≤ i → (∫⁻ ω, ‖F k i ω - F k (i - 1) ω‖ₑ ^ pc (cl k i) ∂μ) ^ (1 / pc (cl k i)) ≤ ENNReal.ofReal (w k i))
    {D : J → ℕ} (hD0 : D s₀ = 0) (hD : ∀ y k i, y ≠ k → d y k ≤ i → D y ≤ D k + i + 2) {c A : ℝ} (hc : 0 ≤ c) (hA : 0 < A)
    (hs : ∀ (y : J) (N : ℕ), ∑ k ∈ univ.erase k₀, ∑ i ∈ Icc 1 N, (if d y k ≤ i then w k i * kap c i else 0) ≤ 1 / 64)
    (hs₀ : ∀ N : ℕ, ∑ i ∈ Icc 1 N, w k₀ i * kap c i ≤ A) (n : J → ℕ) :
    ‖∫ ω, ∏ k, F k (n k) ω ∂μ‖ ≤ 2 * A * Real.exp (-(c * D k₀)) * ‖∫ ω, ∏ k ∈ univ.erase k₀, F k (n k) ω ∂μ‖ := by
  set l : ℝ := 1 / (64 * A) with hl
  have hl0 : 0 < l := by positivity
  have hκ0 : ∀ i, 0 ≤ kap c i := fun i => zero_le_one.trans (one_le_kap hc i)
  -- the scaled factor has small weights
  set w' : J → ℕ → ℝ := fun k i => if k = k₀ then l * w k i else w k i with hw'
  have hw'0 : ∀ k i, 0 ≤ w' k i := fun k i => by
    rw [hw']; beta_reduce; split_ifs; exacts [mul_nonneg hl0.le (hw k i), hw k i]
  have hsm : Small d fun k i => w' k i * kap c i := by
    intro y N
    rw [← add_sum_erase _ _ (mem_univ k₀)]
    have h1 : ∑ i ∈ Icc 1 N, (if d y k₀ ≤ i then w' k₀ i * kap c i else 0) ≤ 1 / 64 := by
      calc ∑ i ∈ Icc 1 N, (if d y k₀ ≤ i then w' k₀ i * kap c i else 0) ≤ ∑ i ∈ Icc 1 N, l * (w k₀ i * kap c i) := by
            refine sum_le_sum fun i _ => ?_
            have h2 : w' k₀ i * kap c i = l * (w k₀ i * kap c i) := by rw [hw']; simp only [ite_true]; ring
            have h3 : 0 ≤ l * (w k₀ i * kap c i) := mul_nonneg hl0.le (mul_nonneg (hw _ _) (hκ0 i))
            split_ifs
            · exact h2.le
            · exact h3
        _ = l * ∑ i ∈ Icc 1 N, w k₀ i * kap c i := by rw [mul_sum]
        _ ≤ l * A := by gcongr; exact hs₀ N
        _ = 1 / 64 := by rw [hl]; field_simp
    have h2 : ∑ k ∈ univ.erase k₀, ∑ i ∈ Icc 1 N, (if d y k ≤ i then w' k i * kap c i else 0) ≤ 1 / 64 := by
      refine le_trans (le_of_eq ?_) (hs y N)
      refine sum_congr rfl fun k hk => sum_congr rfl fun i _ => ?_
      have : w' k i = w k i := by rw [hw']; simp only [ne_of_mem_erase hk, ite_false]
      rw [this]
    linarith
  have h1 := odd_bound_aux (F := scaled F k₀ l) (w := w') hG h (hF.scaled k₀ l) hS (k₀ := k₀) (s₀ := s₀)
    (fun i ω => by rw [scaled_self, scaled_self, hodd]; ring) (fun k hk hk' i ω => by rw [scaled_of_ne F l hk]; exact heven k hk hk' i ω)
    (fun ω => by rw [scaled_self, h00, mul_zero]) (fun k hk ω => by rw [scaled_of_ne F l hk]; exact h01 k hk ω) hw'0
    (fun k i hi => by
      by_cases hk : k = k₀
      · subst hk
        have hp := hG.p_pos k i hi
        have e : ∀ ω, ‖scaled F k l k i ω - scaled F k l k (i - 1) ω‖ₑ = ENNReal.ofReal l * ‖F k i ω - F k (i - 1) ω‖ₑ := fun ω => by
          rw [scaled_self, scaled_self, ← mul_sub, eNorm_mul, ← ofReal_norm (l : ℂ), Complex.norm_real, Real.norm_of_nonneg hl0.le]
        have hw'' : w' k i = l * w k i := by rw [hw']; simp only [ite_true]
        simp_rw [e, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one, hw'', ENNReal.ofReal_mul hl0.le]
        gcongr
        exact hm k i hi
      · have hw'' : w' k i = w k i := by rw [hw']; simp only [hk, ite_false]
        rw [scaled_of_ne F l hk, hw'']; exact hm k i hi) hD0 hD hc hsm n
  -- remove the factor `l`
  have e1 : ∀ ω, ∏ k, scaled F k₀ l k (n k) ω = l * ∏ k, F k (n k) ω := fun ω => by
    rw [← mul_prod_erase _ _ (mem_univ k₀), ← mul_prod_erase _ (fun k => F k (n k) ω) (mem_univ k₀), scaled_self,
      prod_congr rfl fun k hk => by rw [scaled_of_ne F l (ne_of_mem_erase hk)]]
    ring
  have e2 : ∀ ω, ∏ k ∈ univ.erase k₀, scaled F k₀ l k (n k) ω = ∏ k ∈ univ.erase k₀, F k (n k) ω := fun ω =>
    prod_congr rfl fun k hk => by rw [scaled_of_ne F l (ne_of_mem_erase hk)]
  have e3 : ∑ i ∈ Icc 1 (n k₀), w' k₀ i ≤ l * A := by
    calc ∑ i ∈ Icc 1 (n k₀), w' k₀ i ≤ ∑ i ∈ Icc 1 (n k₀), l * (w k₀ i * kap c i) := by
          refine sum_le_sum fun i _ => ?_
          have : w' k₀ i = l * w k₀ i := by rw [hw']; simp only [ite_true]
          rw [this]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hw _ _) (one_le_kap hc i)) hl0.le
      _ = l * ∑ i ∈ Icc 1 (n k₀), w k₀ i * kap c i := by rw [mul_sum]
      _ ≤ l * A := by gcongr; exact hs₀ _
  simp_rw [e1, e2, integral_const_mul, norm_mul] at h1
  rw [Complex.norm_real, Real.norm_of_nonneg hl0.le] at h1
  set X := ‖∫ ω, ∏ k, F k (n k) ω ∂μ‖
  set R := ‖∫ ω, ∏ k ∈ univ.erase k₀, F k (n k) ω ∂μ‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg _
  have h2 : l * X ≤ l * (2 * A * Real.exp (-(c * D k₀)) * R) := by
    refine h1.trans ?_
    calc (∑ i ∈ Icc 1 (n k₀), w' k₀ i) * (2 * Real.exp (-(c * D k₀))) * R ≤ l * A * (2 * Real.exp (-(c * D k₀))) * R := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h2 hl0

end Odd

end ClusterExpansion

end Part1

section Part2

/-!
## The influence of one label on a normalized expectation

`PP H n = E ∏ k, H k (n k)`. The observable sits in the factor of the site `t`: `RR H t n = PP H n / PP H (n with the label zero at t)`
is the normalized expectation of the factor `H t (n t)`. If the label of a site `a ≠ t` is lowered by one, `RR` changes at most by
`64 w kap exp (-c D a)`, where `w` is the weight of this label and `D a` the distance of `a` from `t` (`step_bound`). In the proof the
difference of the two quotients is written with two independent copies; the factor of the site `a` is odd under their exchange.
`total_bound` is the sum over all labels between two families `n' ≤ n`: it contains the exponential decay of the influence of a source
(remove all labels of its site) and the convergence for large tori (labels that see a finite block only).
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

variable {J : Type*} [Fintype J] [DecidableEq J] {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : J → J → ℕ} {Φ : J → ℕ → Ω → E} {H : J → ℕ → Ω → ℂ} {𝒞 : Type*} [DecidableEq 𝒞] {cl : J → ℕ → 𝒞} {pc : 𝒞 → ℝ}

/-- The expectation of the product of all factors with the labels `n`. -/
noncomputable def PP (H : J → ℕ → Ω → ℂ) (μ : Measure Ω) (n : J → ℕ) : ℂ := ∫ ω, ∏ k, H k (n k) ω ∂μ

/-- The normalized expectation of the factor of the site `t`. -/
noncomputable def RR (H : J → ℕ → Ω → ℂ) (μ : Measure Ω) (t : J) (n : J → ℕ) : ℂ := PP H μ n / PP H μ (Function.update n t 0)

lemma Zf_empty (H : J → ℕ → Ω → ℂ) (n : J → ℕ) : Zf H μ ∅ n = PP H μ n := by simp [Zf, PP]

/-- The hypotheses on a system: the norms of the factors of the site `k` with labels `j ≤ i` in `L^(2p)` are at most `A k i`, the norms of
the differences, multiplied by `A k i`, are at most `w k i`, and the weights, multiplied by `4 kap c i`, are small. (`p` is the exponent of
the site `k` with the label `i`. For the squares the factors have modulus one, and `A = 1`.) -/
structure System (d : J → J → ℕ) (Φ : J → ℕ → Ω → E) (H : J → ℕ → Ω → ℂ) (μ : Measure Ω) (cl : J → ℕ → 𝒞) (pc : 𝒞 → ℝ)
    (w A : J → ℕ → ℝ) (c : ℝ) : Prop where
  geo : Geometry d cl pc
  sep : Separated d Φ μ
  ada : Adapted Φ H μ
  zero : ∀ k ω, H k 0 ω = 1
  nonneg : ∀ k i, 0 ≤ w k i
  c0 : 0 ≤ c
  one_le : ∀ k i, 1 ≤ A k i
  diff : ∀ k i, 1 ≤ i → (∫⁻ ω, ‖H k i ω - H k (i - 1) ω‖ₑ ^ (2 * pc (cl k i)) ∂μ) ^ (1 / (2 * pc (cl k i))) * ENNReal.ofReal (A k i) ≤
    ENNReal.ofReal (w k i)
  size : ∀ k i j, 1 ≤ i → j ≤ i → (∫⁻ ω, ‖H k j ω‖ₑ ^ (2 * pc (cl k i)) ∂μ) ^ (1 / (2 * pc (cl k i))) ≤ ENNReal.ofReal (A k i)
  small : ∀ (y : J) (N : ℕ), ∑ k, ∑ i ∈ Icc 1 N, (if d y k ≤ i then 4 * w k i * kap c i else 0) ≤ 1 / 64

/-- The norm in `L^p` is at most the one in `L^(2p)`. -/
lemma norm_le_double {f : Ω → ℂ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ) ^ (1 / p) ≤ (∫⁻ ω, ‖f ω‖ₑ ^ (2 * p) ∂μ) ^ (1 / (2 * p)) :=
  eLpNorm'_le_eLpNorm'_of_exponent_le hp (by linarith) μ hf

/-- Hölder's inequality for a product of two functions. -/
lemma norm_mul_le_double {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {f g : Ω' → ℂ} (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g ν) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, ‖f ω * g ω‖ₑ ^ p ∂ν) ^ (1 / p) ≤
      (∫⁻ ω, ‖f ω‖ₑ ^ (2 * p) ∂ν) ^ (1 / (2 * p)) * (∫⁻ ω, ‖g ω‖ₑ ^ (2 * p) ∂ν) ^ (1 / (2 * p)) := by
  have h2 : ∀ x : ℝ≥0∞, (x ^ p) ^ (2 : ℝ) = x ^ (2 * p) := fun x => by rw [← ENNReal.rpow_mul]; congr 1; ring
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.two_two) (hf.eNorm.pow_const p) (hg.eNorm.pow_const p)
  simp only [Pi.mul_apply, h2] at h1
  calc (∫⁻ ω, ‖f ω * g ω‖ₑ ^ p ∂ν) ^ (1 / p) = (∫⁻ ω, ‖f ω‖ₑ ^ p * ‖g ω‖ₑ ^ p ∂ν) ^ (1 / p) := by
        congr 1
        refine lintegral_congr fun ω => ?_
        rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    _ ≤ ((∫⁻ ω, ‖f ω‖ₑ ^ (2 * p) ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ ω, ‖g ω‖ₑ ^ (2 * p) ∂ν) ^ (1 / 2 : ℝ)) ^ (1 / p) := by gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2 <;> field_simp

/-- Integrals of functions of one of the two copies. -/
lemma lintegral_fst {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) : ∫⁻ p : Ω × Ω, f p.1 ∂μ.prod μ = ∫⁻ ω, f ω ∂μ :=
  (measurePreserving_fst (μ := μ) (ν := μ)).lintegral_comp' hf

lemma lintegral_snd {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) : ∫⁻ p : Ω × Ω, f p.2 ∂μ.prod μ = ∫⁻ ω, f ω ∂μ :=
  (measurePreserving_snd (μ := μ) (ν := μ)).lintegral_comp' hf

/-- The norm of `f(ω) g(ω') + g'(ω) f'(ω')`. -/
lemma norm_cross_le {f g g' f' : Ω → ℂ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (hg' : AEStronglyMeasurable g' μ)
    (hf' : AEStronglyMeasurable f' μ) {p : ℝ} (hp : 1 ≤ p) {u : ℝ} (hu : 0 ≤ u) {U A : ℝ≥0∞} (hUA : U * A ≤ ENNReal.ofReal u)
    (h1 : (∫⁻ ω, ‖f ω‖ₑ ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ U) (h2 : (∫⁻ ω, ‖g ω‖ₑ ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ A)
    (h3 : (∫⁻ ω, ‖g' ω‖ₑ ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ A) (h4 : (∫⁻ ω, ‖f' ω‖ₑ ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ U) :
    (∫⁻ z : Ω × Ω, ‖f z.1 * g z.2 + g' z.1 * f' z.2‖ₑ ^ p ∂μ.prod μ) ^ (1 / p) ≤ ENNReal.ofReal (4 * u) := by
  have hp0 : 0 < p := by linarith
  have mf : AEStronglyMeasurable (fun z : Ω × Ω => f z.1) (μ.prod μ) := hf.comp_measurePreserving measurePreserving_fst
  have mg : AEStronglyMeasurable (fun z : Ω × Ω => g z.2) (μ.prod μ) := hg.comp_measurePreserving measurePreserving_snd
  have mg' : AEStronglyMeasurable (fun z : Ω × Ω => g' z.1) (μ.prod μ) := hg'.comp_measurePreserving measurePreserving_fst
  have mf' : AEStronglyMeasurable (fun z : Ω × Ω => f' z.2) (μ.prod μ) := hf'.comp_measurePreserving measurePreserving_snd
  have a1 := norm_mul_le_double mf mg hp0
  have a2 := norm_mul_le_double mg' mf' hp0
  rw [lintegral_fst (hf.eNorm.pow_const _), lintegral_snd (hg.eNorm.pow_const _)] at a1
  rw [lintegral_fst (hg'.eNorm.pow_const _), lintegral_snd (hf'.eNorm.pow_const _)] at a2
  have a3 := ENNReal.lintegral_Lp_add_le (mf.mul mg).eNorm (mg'.mul mf').eNorm hp
  calc (∫⁻ z : Ω × Ω, ‖f z.1 * g z.2 + g' z.1 * f' z.2‖ₑ ^ p ∂μ.prod μ) ^ (1 / p)
      ≤ (∫⁻ z : Ω × Ω, ((fun z : Ω × Ω => ‖f z.1 * g z.2‖ₑ) + fun z : Ω × Ω => ‖g' z.1 * f' z.2‖ₑ) z ^ p ∂μ.prod μ) ^ (1 / p) := by
        gcongr with z; exact eNorm_add_le _ _
    _ ≤ _ := a3
    _ ≤ U * A + A * U := add_le_add (a1.trans (by gcongr)) (a2.trans (by gcongr))
    _ ≤ ENNReal.ofReal u + ENNReal.ofReal u := add_le_add hUA (by rwa [mul_comm])
    _ = ENNReal.ofReal (u + u) := (ENNReal.ofReal_add hu hu).symm
    _ ≤ ENNReal.ofReal (4 * u) := ENNReal.ofReal_le_ofReal (by linarith)

/-- The fields of a system in which the labels of the site `a` are cut at `j`. -/
def capped (Φ : J → ℕ → Ω → E) (a : J) (j : ℕ) : J → ℕ → Ω → E := fun k i => if k = a then Φ a (min i j) else Φ k i

lemma Separated.capped (h : Separated d Φ μ) (a : J) (j : ℕ) : Separated d (capped Φ a j) μ where
  meas k i := by
    unfold ClusterExpansion.capped; split_ifs; exacts [h.meas _ _, h.meas _ _]
  indep A B n hAB := by
    set n' : J → ℕ := fun k => if k = a then min (n a) j else n k with hn'
    have hle : ∀ k, n' k ≤ n k := fun k => by
      rw [hn']; beta_reduce; split_ifs with hk
      · subst hk; exact min_le_left _ _
      · exact le_rfl
    have h1 := h.indep A B n' fun x hx y hy => lt_of_le_of_lt (min_le_min (hle x) (hle y)) (hAB x hx y hy)
    have e : ∀ k, ClusterExpansion.capped Φ a j k (n k) = Φ k (n' k) := fun k => by
      rw [hn']; unfold ClusterExpansion.capped; beta_reduce; split_ifs with hk
      · subst hk; rfl
      · rfl
    simp only [e]
    exact h1

/-- If every step costs at most `β k (n k)`, then the difference between two families of labels is at most the sum. -/
theorem change_of_step {R : (J → ℕ) → ℂ} {β : J → ℕ → ℝ} (hR : ∀ (n : J → ℕ) (k : J), 1 ≤ n k → ‖R n - R (lower n k)‖ ≤ β k (n k))
    {n' n : J → ℕ} (h : n' ≤ n) : ‖R n - R n'‖ ≤ cost β n' n := by
  induction hs : (∑ l, (n l - n' l)) using Nat.strong_induction_on generalizing n with
  | _ N ih =>
    by_cases he : n = n'
    · subst he; simp [cost]
    · obtain ⟨k, hk⟩ : ∃ k, n' k < n k := by
        by_contra hcon
        push Not at hcon
        exact he (le_antisymm hcon h)
      have hle : n' ≤ lower n k := by
        intro l
        by_cases hl : l = k
        · subst hl; rw [lower_self]; exact Nat.le_sub_one_of_lt hk
        · rw [lower_of_ne n hl]; exact h l
      have hlt : ∑ l, (lower n k l - n' l) < N := by
        rw [← hs]
        refine sum_lt_sum (fun l _ => Nat.sub_le_sub_right (lower_le n k l) _) ⟨k, mem_univ _, ?_⟩
        rw [lower_self]; omega
      have h1 := ih _ hlt hle rfl
      have h2 := hR n k (by omega)
      have hcost : cost β n' n = cost β n' (lower n k) + β k (n k) := by
        unfold cost
        rw [← add_sum_erase _ _ (mem_univ k),
          ← add_sum_erase _ (fun l => ∑ i ∈ Ioc (n' l) (lower n k l), β l i) (mem_univ k)]
        have h1 : ∑ l ∈ univ.erase k, ∑ i ∈ Ioc (n' l) (lower n k l), β l i = ∑ l ∈ univ.erase k, ∑ i ∈ Ioc (n' l) (n l), β l i :=
          sum_congr rfl fun l hl => by rw [lower_of_ne n (ne_of_mem_erase hl)]
        obtain ⟨t, ht⟩ : ∃ t, n k = t + 1 := ⟨n k - 1, by omega⟩
        have h2 : ∑ i ∈ Ioc (n' k) (n k), β k i = ∑ i ∈ Ioc (n' k) (lower n k k), β k i + β k (n k) := by
          rw [lower_self, ht, Nat.add_sub_cancel, sum_Ioc_succ_top (by omega)]
        rw [h1, h2]; ring
      calc ‖R n - R n'‖ = ‖(R n - R (lower n k)) + (R (lower n k) - R n')‖ := by congr 1; ring
        _ ≤ β k (n k) + cost β n' (lower n k) := (norm_add_le _ _).trans (add_le_add h2 h1)
        _ = _ := by rw [hcost]; ring

section Step

variable {w A : J → ℕ → ℝ} {c : ℝ}

namespace System

lemma small' (h : System d Φ H μ cl pc w A c) : Small d w := by
  intro y N
  refine le_trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_) ((h.small y N).trans (by norm_num))
  have h1 := h.nonneg k i
  have h2 := one_le_kap h.c0 i
  split_ifs
  · nlinarith
  · exact le_rfl

lemma aesm (h : System d Φ H μ cl pc w A c) (k : J) (i : ℕ) : AEStronglyMeasurable (H k i) μ := (h.ada.memLp k i 1 (by simp)).aestronglyMeasurable

lemma diff' (h : System d Φ H μ cl pc w A c) (k : J) (i : ℕ) (hi : 1 ≤ i) :
    (∫⁻ ω, ‖H k i ω - H k (i - 1) ω‖ₑ ^ pc (cl k i) ∂μ) ^ (1 / pc (cl k i)) ≤ ENNReal.ofReal (w k i) :=
  (norm_le_double ((h.aesm k i).sub (h.aesm k (i - 1))) (h.geo.p_pos k i hi)).trans
    (le_trans (le_mul_of_one_le_right zero_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (h.one_le k i))) (h.diff k i hi))

/-- The ratios of the partition functions of the system. -/
lemma ratio (h : System d Φ H μ cl pc w A c) {n' n : J → ℕ} (hn : n' ≤ n) :
    ‖PP H μ n'‖ ≤ Real.exp (cost (fun k i => 4 * w k i) n' n) * ‖PP H μ n‖ ∧ ‖PP H μ n‖ ≤ Real.exp (cost (fun k i => 4 * w k i) n' n) * ‖PP H μ n'‖ := by
  have h1 := (ratio_bounds h.geo h.sep h.ada h.zero h.nonneg h.small' h.diff').2 n' n hn
  rwa [Zf_empty, Zf_empty] at h1

lemma ne_zero (h : System d Φ H μ cl pc w A c) (n : J → ℕ) : PP H μ n ≠ 0 := by
  have h1 := (h.ratio (n' := 0) (n := n) fun _ => Nat.zero_le _).1
  have h2 : PP H μ 0 = 1 := by simp [PP, h.zero]
  rw [h2, norm_one] at h1
  intro h3
  rw [h3, norm_zero, mul_zero] at h1
  linarith

/-- The removal of one site costs at most a factor two. -/
lemma remove (h : System d Φ H μ cl pc w A c) (n : J → ℕ) (k : J) :
    ‖PP H μ (Function.update n k 0)‖ ≤ 2 * ‖PP H μ n‖ ∧ ‖PP H μ n‖ ≤ 2 * ‖PP H μ (Function.update n k 0)‖ := by
  have hle : Function.update n k 0 ≤ n := fun l => by
    by_cases hl : l = k
    · subst hl; simp
    · rw [Function.update_of_ne hl]
  have hc : cost (fun k i => 4 * w k i) (Function.update n k 0) n ≤ 1 / 8 := by
    unfold cost
    rw [← add_sum_erase _ _ (mem_univ k)]
    have h1 : ∑ l ∈ univ.erase k, ∑ i ∈ Ioc (Function.update n k 0 l) (n l), 4 * w l i = 0 := sum_eq_zero fun l hl => by
      rw [Function.update_of_ne (ne_of_mem_erase hl)]; simp
    have h2 : Ioc (Function.update n k 0 k) (n k) = Icc 1 (n k) := by ext i; rw [Function.update_self]; simp only [mem_Ioc, mem_Icc]; omega
    rw [h1, h2, add_zero, ← mul_sum]
    linarith [h.small'.sum_le h.geo.self h.nonneg k (n k)]
  have he : Real.exp (cost (fun k i => 4 * w k i) (Function.update n k 0) n) ≤ 2 := by
    refine (Real.exp_le_exp.2 (hc.trans ?_)).trans exp_three_eighths
    norm_num
  obtain ⟨h1, h2⟩ := h.ratio hle
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

lemma norm_RR_le (h : System d Φ H μ cl pc w A c) (t : J) (n : J → ℕ) : ‖RR H μ t n‖ ≤ 2 := by
  rw [RR, norm_div, div_le_iff₀ (norm_pos_iff.2 (h.ne_zero _))]
  exact (h.remove n t).2

/-- The factors on two copies: at the site `t` the factor of the first copy, at the site `a` the odd combination with the label
`j`, at all other sites the product of both copies. -/
noncomputable def dbl (H : J → ℕ → Ω → ℂ) (a t : J) (j : ℕ) : J → ℕ → Ω × Ω → ℂ := fun k i z =>
  if k = a then (if i < j then 0 else H a j z.1 * H a (j - 1) z.2 - H a (j - 1) z.1 * H a j z.2)
  else if k = t then H t i z.1 else H k i z.1 * H k i z.2

lemma dbl_a (H : J → ℕ → Ω → ℂ) (a t : J) {j i : ℕ} (hi : j ≤ i) (z : Ω × Ω) :
    dbl H a t j a i z = H a j z.1 * H a (j - 1) z.2 - H a (j - 1) z.1 * H a j z.2 := by simp [dbl, not_lt.2 hi]

lemma dbl_a0 (H : J → ℕ → Ω → ℂ) (a t : J) {j i : ℕ} (hi : i < j) (z : Ω × Ω) : dbl H a t j a i z = 0 := by simp [dbl, hi]

lemma dbl_t (H : J → ℕ → Ω → ℂ) {a t : J} (hat : a ≠ t) (j i : ℕ) (z : Ω × Ω) : dbl H a t j t i z = H t i z.1 := by simp [dbl, hat.symm]

lemma dbl_k (H : J → ℕ → Ω → ℂ) {a t k : J} (hka : k ≠ a) (hkt : k ≠ t) (j i : ℕ) (z : Ω × Ω) :
    dbl H a t j k i z = H k i z.1 * H k i z.2 := by simp [dbl, hka, hkt]

/-- A function of the first copy times a function of the second one has finite moments. -/
lemma memLp_mul2 {f g : Ω → ℂ} (hf : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p μ) (hg : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp g p μ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : Ω × Ω => f z.1 * g z.2) p (μ.prod μ) := by
  have h1 : MemLp (fun z : Ω × Ω => f z.1) (2 * p) (μ.prod μ) :=
    (hf (2 * p) (ENNReal.mul_ne_top (by simp) hp)).comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun z : Ω × Ω => g z.2) (2 * p) (μ.prod μ) :=
    (hg (2 * p) (ENNReal.mul_ne_top (by simp) hp)).comp_measurePreserving measurePreserving_snd
  have h3 : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  exact h1.mul h2

lemma adapted_dbl (h : System d Φ H μ cl pc w A c) {a t : J} (hat : a ≠ t) {j : ℕ} :
    Adapted (fun k i (z : Ω × Ω) => (capped Φ a j k i z.1, capped Φ a j k i z.2)) (dbl H a t j) (μ.prod μ) where
  fac k i := by
    by_cases hk : k = a
    · subst hk
      obtain ⟨f, f', hf, hf', e, e'⟩ := h.ada.fac k j
      set F : E × E → ℂ := fun v => f v.1 * f' v.2 - f' v.1 * f v.2 with hF
      have hFm : Measurable F := by fun_prop
      have key : ∀ i' i, i' ≤ i → ∃ g : E × E → ℂ, Measurable g ∧ ∀ z : Ω × Ω, dbl H k t j k i' z = g (ClusterExpansion.capped Φ k j k i z.1, ClusterExpansion.capped Φ k j k i z.2) := by
        intro i' i hi
        by_cases hj : i' < j
        · exact ⟨fun _ => 0, measurable_const, fun z => dbl_a0 H k t hj z⟩
        · refine ⟨F, hFm, fun z => ?_⟩
          have : min i j = j := min_eq_right ((not_lt.1 hj).trans hi)
          rw [dbl_a H k t (not_lt.1 hj)]
          simp only [ClusterExpansion.capped, ite_true, this, hF, e, e']
      obtain ⟨g, hg, h1⟩ := key i i le_rfl
      obtain ⟨g', hg', h2⟩ := key (i - 1) i (Nat.sub_le _ _)
      exact ⟨g, g', hg, hg', h1, h2⟩
    · obtain ⟨f, f', hf, hf', e, e'⟩ := h.ada.fac k i
      have hcap : ∀ z, ClusterExpansion.capped Φ a j k i z = Φ k i z := fun z => by simp [ClusterExpansion.capped, hk]
      by_cases hkt : k = t
      · subst hkt
        exact ⟨fun v => f v.1, fun v => f' v.1, by fun_prop, by fun_prop, fun z => by rw [dbl_t H hat, e, hcap],
          fun z => by rw [dbl_t H hat, e', hcap]⟩
      · exact ⟨fun v => f v.1 * f v.2, fun v => f' v.1 * f' v.2, by fun_prop, by fun_prop,
          fun z => by rw [dbl_k H hk hkt, e, e, hcap, hcap], fun z => by rw [dbl_k H hk hkt, e', e', hcap, hcap]⟩
  memLp k i p hp := by
    by_cases hk : k = a
    · subst hk
      by_cases hj : i < j
      · have : dbl H k t j k i = fun _ => 0 := by ext z; exact dbl_a0 H k t hj z
        rw [this]; exact memLp_const 0
      · have : dbl H k t j k i = fun z => H k j z.1 * H k (j - 1) z.2 - H k (j - 1) z.1 * H k j z.2 := by
          ext z; exact dbl_a H k t (not_lt.1 hj) z
        rw [this]
        exact (memLp_mul2 (h.ada.memLp k j) (h.ada.memLp k (j - 1)) p hp).sub (memLp_mul2 (h.ada.memLp k (j - 1)) (h.ada.memLp k j) p hp)
    · by_cases hkt : k = t
      · subst hkt
        have : dbl H a k j k i = fun z => H k i z.1 := by ext z; exact dbl_t H hat j i z
        rw [this]; exact (h.ada.memLp k i p hp).comp_measurePreserving measurePreserving_fst
      · have : dbl H a t j k i = fun z => H k i z.1 * H k i z.2 := by ext z; exact dbl_k H hk hkt j i z
        rw [this]; exact memLp_mul2 (h.ada.memLp k i) (h.ada.memLp k i) p hp

/-- The weights on two copies. -/
noncomputable def dblw (w : J → ℕ → ℝ) (a : J) (j : ℕ) : J → ℕ → ℝ := fun k i => if k = a then (if i = j then 4 * w a j else 0) else 4 * w k i

lemma dblw_nonneg (h : System d Φ H μ cl pc w A c) (a : J) (j : ℕ) (k : J) (i : ℕ) : 0 ≤ dblw w a j k i := by
  have h1 := h.nonneg a j
  have h2 := h.nonneg k i
  unfold dblw; split_ifs <;> positivity

lemma norm_dbl (h : System d Φ H μ cl pc w A c) (hp1 : ∀ k i, 1 ≤ i → 1 ≤ pc (cl k i)) {a t : J} (hat : a ≠ t) {j : ℕ} (hj : 1 ≤ j) (k : J) (i : ℕ)
    (hi : 1 ≤ i) : (∫⁻ z, ‖dbl H a t j k i z - dbl H a t j k (i - 1) z‖ₑ ^ pc (cl k i) ∂μ.prod μ) ^ (1 / pc (cl k i)) ≤ ENNReal.ofReal (dblw w a j k i) := by
  have hp0 := h.geo.p_pos k i hi
  have hzero : ∀ f : Ω × Ω → ℂ, (∀ z, f z = 0) → ∀ x : ℝ, (∫⁻ z, ‖f z‖ₑ ^ pc (cl k i) ∂μ.prod μ) ^ (1 / pc (cl k i)) ≤ ENNReal.ofReal x := fun f hf x => by
    simp only [hf, eNorm_zero, ENNReal.zero_rpow_of_pos hp0, lintegral_zero]
    rw [ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
  by_cases hk : k = a
  · subst hk
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact hzero _ (fun z => by rw [dbl_a0 H k t h1, dbl_a0 H k t (by omega), sub_zero]) _
    · subst h1
      have e : ∀ z, dbl H k t i k i z - dbl H k t i k (i - 1) z =
          (H k i z.1 - H k (i - 1) z.1) * H k (i - 1) z.2 + H k (i - 1) z.1 * (-(H k i z.2 - H k (i - 1) z.2)) := fun z => by
        rw [dbl_a H k t le_rfl, dbl_a0 H k t (by omega)]; ring
      have hw : dblw w k i k i = 4 * w k i := by simp [dblw]
      simp_rw [e]
      rw [hw]
      refine norm_cross_le (f := fun ω => H k i ω - H k (i - 1) ω) (g := H k (i - 1)) (g' := H k (i - 1))
        (f' := fun ω => -(H k i ω - H k (i - 1) ω)) ((h.aesm k i).sub (h.aesm k (i - 1))) (h.aesm k _) (h.aesm k _)
        ((h.aesm k i).sub (h.aesm k (i - 1))).neg (hp1 k i hi) (h.nonneg k i) (h.diff k i hi) le_rfl (h.size k i _ hi (Nat.sub_le _ _))
        (h.size k i _ hi (Nat.sub_le _ _)) ?_
      simp only [eNorm_neg]
      exact le_rfl
    · exact hzero _ (fun z => by rw [dbl_a H k t h1.le, dbl_a H k t (by omega), sub_self]) _
  · have hw : dblw w a j k i = 4 * w k i := by simp [dblw, hk]
    rw [hw]
    by_cases hkt : k = t
    · subst hkt
      simp_rw [dbl_t H hat]
      rw [lintegral_fst (f := fun ω => ‖H k i ω - H k (i - 1) ω‖ₑ ^ pc (cl k i)) (((h.aesm k i).sub (h.aesm k (i - 1))).eNorm.pow_const _)]
      refine (h.diff' k i hi).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith [h.nonneg k i]
    · have e : ∀ z, dbl H a t j k i z - dbl H a t j k (i - 1) z =
          (H k i z.1 - H k (i - 1) z.1) * H k i z.2 + H k (i - 1) z.1 * (H k i z.2 - H k (i - 1) z.2) := fun z => by
        rw [dbl_k H hk hkt, dbl_k H hk hkt]; ring
      simp_rw [e]
      exact norm_cross_le (f := fun ω => H k i ω - H k (i - 1) ω) (g := H k i) (g' := H k (i - 1)) (f' := fun ω => H k i ω - H k (i - 1) ω)
        ((h.aesm k i).sub (h.aesm k (i - 1))) (h.aesm k _) (h.aesm k _) ((h.aesm k i).sub (h.aesm k (i - 1))) (hp1 k i hi) (h.nonneg k i)
        (h.diff k i hi) le_rfl (h.size k i _ hi le_rfl) (h.size k i _ hi (Nat.sub_le _ _)) le_rfl

/-- **The influence of one label.** If the label `j = n a` of the site `a ≠ t` is lowered by one, the normalized expectation of the
factor of the site `t` changes at most by `64 w a j kap c j exp (-c D a)`, where `D` measures the distance from `t`. -/
theorem step_bound (h : System d Φ H μ cl pc w A c) (hp1 : ∀ k i, 1 ≤ i → 1 ≤ pc (cl k i)) {a t : J} (hat : a ≠ t) {D : J → ℕ} (hD0 : D t = 0)
    (hD : ∀ y k i, y ≠ k → d y k ≤ i → D y ≤ D k + i + 2) (n : J → ℕ) (hn : 1 ≤ n a) :
    ‖RR H μ t n - RR H μ t (lower n a)‖ ≤ 64 * (w a (n a) * kap c (n a)) * Real.exp (-(c * D a)) := by
  set j := n a with hj
  have hκ1 := one_le_kap h.c0
  have hwκ : 0 ≤ w a j * kap c j := mul_nonneg (h.nonneg a j) (zero_le_one.trans (hκ1 j))
  -- the expectation on two copies
  set F := dbl H a t j with hF
  have hodd := fun (A : ℝ) (hA0 : 0 < A) (hA : 4 * (w a j * kap c j) ≤ A) =>
    odd_bound (μ := μ.prod μ) (F := F) (w := dblw w a j) h.geo (h.sep.capped a j).double (h.adapted_dbl hat) mp_swap
    (k₀ := a) (s₀ := t) (fun i z => by
      by_cases hi : i < j
      · rw [hF, dbl_a0 H a t hi, dbl_a0 H a t hi, neg_zero]
      · rw [hF, dbl_a H a t (not_lt.1 hi), dbl_a H a t (not_lt.1 hi)]; simp only [Prod.fst_swap, Prod.snd_swap]; ring)
    (fun k hk hkt i z => by rw [hF, dbl_k H hk hkt, dbl_k H hk hkt]; simp only [Prod.fst_swap, Prod.snd_swap]; ring)
    (fun z => dbl_a0 H a t (by omega) z) (fun k hk z => by
      by_cases hkt : k = t
      · subst hkt; rw [hF, dbl_t H hat, h.zero]
      · rw [hF, dbl_k H hk hkt, h.zero, h.zero, one_mul]) (h.dblw_nonneg a j) (h.norm_dbl hp1 hat hn) (D := D) hD0 hD (c := c) (A := A) h.c0 hA0
    (fun y N => by
      refine le_trans ?_ (h.small y N)
      refine le_trans (le_of_eq (sum_congr rfl fun k hk => sum_congr rfl fun i _ => ?_)) (sum_le_sum_of_subset_of_nonneg (erase_subset a univ) fun k _ _ =>
        sum_nonneg fun i _ => ?_)
      · have : dblw w a j k i = 4 * w k i := by simp [dblw, ne_of_mem_erase hk]
        rw [this]
      · have h1 := h.nonneg k i
        have h2 := zero_le_one.trans (hκ1 i)
        split_ifs <;> positivity)
    (fun N => by
      refine le_trans ?_ hA
      have e : ∀ i, dblw w a j a i * kap c i = if i = j then 4 * (w a j * kap c j) else 0 := fun i => by
        by_cases hi : i = j
        · subst hi; simp [dblw]; ring
        · simp [dblw, hi]
      simp_rw [e]
      rw [sum_ite_eq']
      split_ifs
      · exact le_rfl
      · linarith) n
  -- the left-hand side
  set P := PP H μ n with hP
  set P' := PP H μ (lower n a) with hP'
  set N := PP H μ (Function.update n t 0) with hN
  set N' := PP H μ (Function.update (lower n a) t 0) with hN'
  set N0 := PP H μ (Function.update (Function.update n t 0) a 0) with hN0
  set P0 := PP H μ (Function.update n a 0) with hP0
  have hprod : ∀ m m' : J → ℕ, ∫ z : Ω × Ω, (∏ k, H k (m k) z.1) * ∏ k, H k (m' k) z.2 ∂μ.prod μ = PP H μ m * PP H μ m' := fun m m' =>
    integral_prod_mul (fun ω => ∏ k, H k (m k) ω) fun ω => ∏ k, H k (m' k) ω
  have hint : ∀ m m' : J → ℕ, Integrable (fun z : Ω × Ω => (∏ k, H k (m k) z.1) * ∏ k, H k (m' k) z.2) (μ.prod μ) := fun m m' =>
    (integrable_prod_of_memLp univ fun k _ p hp => h.ada.memLp k _ p hp).mul_prod (integrable_prod_of_memLp univ fun k _ p hp => h.ada.memLp k _ p hp)
  -- products with two sites split off
  have split2 : ∀ f : J → ℂ, ∏ k, f k = f a * (f t * ∏ k ∈ (univ.erase a).erase t, f k) := fun f => by
    rw [← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase _ _ (mem_erase.2 ⟨hat.symm, mem_univ t⟩)]
  have hne : ∀ k ∈ (univ.erase a).erase t, k ≠ a ∧ k ≠ t := fun k hk =>
    ⟨ne_of_mem_erase (mem_of_mem_erase hk), ne_of_mem_erase hk⟩
  have e1 : ∫ z, ∏ k, F k (n k) z ∂μ.prod μ = P * N' - P' * N := by
    rw [hP, hN', hP', hN, ← hprod, ← hprod, ← integral_sub (hint _ _) (hint _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    beta_reduce
    have g1 : ∀ m m' : J → ℕ, (∀ k, k ≠ a → k ≠ t → m k = n k ∧ m' k = n k) → m t = n t → m' t = 0 →
        (∏ k, H k (m k) z.1) * ∏ k, H k (m' k) z.2 =
          H a (m a) z.1 * H a (m' a) z.2 * (H t (n t) z.1 * ∏ k ∈ (univ.erase a).erase t, (H k (n k) z.1 * H k (n k) z.2)) := by
      intro m m' hm ht ht'
      have p1 : ∏ k ∈ (univ.erase a).erase t, H k (m k) z.1 = ∏ k ∈ (univ.erase a).erase t, H k (n k) z.1 :=
        prod_congr rfl fun k hk => by rw [(hm k (hne k hk).1 (hne k hk).2).1]
      have p2 : ∏ k ∈ (univ.erase a).erase t, H k (m' k) z.2 = ∏ k ∈ (univ.erase a).erase t, H k (n k) z.2 :=
        prod_congr rfl fun k hk => by rw [(hm k (hne k hk).1 (hne k hk).2).2]
      rw [split2 fun k => H k (m k) z.1, split2 fun k => H k (m' k) z.2]
      beta_reduce
      rw [p1, p2, ht, ht', h.zero, prod_mul_distrib]
      ring
    rw [g1 n (Function.update (lower n a) t 0) (fun k hk hkt => ⟨rfl, by rw [Function.update_of_ne hkt, lower_of_ne n hk]⟩) rfl (Function.update_self _ _ _),
      g1 (lower n a) (Function.update n t 0) (fun k hk hkt => ⟨lower_of_ne n hk, by rw [Function.update_of_ne hkt]⟩) (lower_of_ne n hat.symm)
        (Function.update_self _ _ _), split2 fun k => F k (n k) z]
    have p3 : ∏ k ∈ (univ.erase a).erase t, F k (n k) z = ∏ k ∈ (univ.erase a).erase t, (H k (n k) z.1 * H k (n k) z.2) :=
      prod_congr rfl fun k hk => dbl_k H (hne k hk).1 (hne k hk).2 j (n k) z
    beta_reduce
    rw [p3, hF, dbl_a H a t (le_of_eq hj), dbl_t H hat, Function.update_of_ne hat, Function.update_of_ne hat, lower_self, ← hj]
    ring
  -- the right-hand side
  have e2 : ∫ z, ∏ k ∈ univ.erase a, F k (n k) z ∂μ.prod μ = P0 * N0 := by
    rw [hP0, hN0, ← hprod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    beta_reduce
    have p1 : ∏ k ∈ (univ.erase a).erase t, H k (Function.update n a 0 k) z.1 = ∏ k ∈ (univ.erase a).erase t, H k (n k) z.1 :=
      prod_congr rfl fun k hk => by rw [Function.update_of_ne (hne k hk).1]
    have p2 : ∏ k ∈ (univ.erase a).erase t, H k (Function.update (Function.update n t 0) a 0 k) z.2 =
        ∏ k ∈ (univ.erase a).erase t, H k (n k) z.2 :=
      prod_congr rfl fun k hk => by rw [Function.update_of_ne (hne k hk).1, Function.update_of_ne (hne k hk).2]
    have p3 : ∏ k ∈ (univ.erase a).erase t, F k (n k) z = ∏ k ∈ (univ.erase a).erase t, (H k (n k) z.1 * H k (n k) z.2) :=
      prod_congr rfl fun k hk => dbl_k H (hne k hk).1 (hne k hk).2 j (n k) z
    rw [split2 fun k => H k (Function.update n a 0 k) z.1, split2 fun k => H k (Function.update (Function.update n t 0) a 0 k) z.2,
      ← mul_prod_erase _ _ (mem_erase.2 ⟨hat.symm, mem_univ t⟩)]
    beta_reduce
    rw [p1, p2, p3, Function.update_self, Function.update_self, h.zero, h.zero, Function.update_of_ne hat.symm, Function.update_of_ne hat.symm,
      Function.update_self, h.zero, hF, dbl_t H hat, prod_mul_distrib]
    ring
  -- the quotients
  have n1 : N ≠ 0 := h.ne_zero _
  have n2 : N' ≠ 0 := h.ne_zero _
  have q1 : RR H μ t n - RR H μ t (lower n a) = (P * N' - P' * N) / (N * N') := by
    change P / N - P' / N' = _
    rw [div_sub_div _ _ n1 n2, mul_comm N P']
  have b1 : ‖P0‖ ≤ 2 * ‖N0‖ := by
    have h1 := (h.remove (Function.update n a 0) t).2
    rwa [Function.update_comm hat] at h1
  have b2 : ‖N0‖ ≤ 2 * ‖N‖ := (h.remove (Function.update n t 0) a).1
  have b3 : ‖N0‖ ≤ 2 * ‖N'‖ := by
    have h1 := (h.remove (Function.update (lower n a) t 0) a).1
    have e : Function.update (Function.update (lower n a) t 0) a 0 = Function.update (Function.update n t 0) a 0 := by
      rw [lower, Function.update_comm hat, Function.update_idem, Function.update_comm hat.symm]
    rwa [e] at h1
  have p1 : 0 < ‖N‖ := norm_pos_iff.2 n1
  have p2 : 0 < ‖N'‖ := norm_pos_iff.2 n2
  rw [q1, norm_div, norm_mul, div_le_iff₀ (mul_pos p1 p2)]
  have hE := Real.exp_pos (-(c * D a))
  have key : ∀ A : ℝ, 0 < A → 4 * (w a j * kap c j) ≤ A → ‖P * N' - P' * N‖ ≤ 16 * A * Real.exp (-(c * D a)) * (‖N‖ * ‖N'‖) := by
    intro A hA0 hA
    have h1 := hodd A hA0 hA
    rw [e1, e2, norm_mul] at h1
    refine h1.trans ?_
    calc 2 * A * Real.exp (-(c * D a)) * (‖P0‖ * ‖N0‖) ≤ 2 * A * Real.exp (-(c * D a)) * (2 * (2 * ‖N‖) * (2 * ‖N'‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (b1.trans (by gcongr)) b3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set X := Real.exp (-(c * D a)) * (‖N‖ * ‖N'‖) with hX
  have hX0 : 0 < X := mul_pos hE (mul_pos p1 p2)
  have h1 := key (4 * (w a j * kap c j) + ε / (16 * X)) (by positivity) (by linarith [show 0 < ε / (16 * X) by positivity])
  refine h1.trans (le_of_eq ?_)
  have h2 : 16 * (ε / (16 * X)) * X = ε := by field_simp
  calc 16 * (4 * (w a j * kap c j) + ε / (16 * X)) * Real.exp (-(c * D a)) * (‖N‖ * ‖N'‖)
      = 64 * (w a j * kap c j) * X + 16 * (ε / (16 * X)) * X := by rw [hX]; ring
    _ = _ := by rw [h2, hX]; ring

/-- The states that begin at the site `t`. -/
lemma start_bound (h : System d Φ H μ cl pc w A c) (t : J) (n : J → ℕ) :
    ‖PP H μ n - PP H μ (lower n t)‖ ≤ 2 * w t (n t) * ‖PP H μ (Function.update n t 0)‖ := by
  by_cases hn : 1 ≤ n t
  · have hstep := (ratio_bounds h.geo h.sep h.ada h.zero h.nonneg h.small' h.diff').1
    have h1 := cluster_bound_of_small (d := d) (W := Zf H μ) (Q := fun m => ‖Zf H μ ∅ m‖) (w := w) (κ := fun _ _ => 1) (θ := fun _ => 1)
      (Y₀ := {t}) h.geo.self (fun _ => norm_nonneg _) h.nonneg (fun _ _ => zero_le_one) (fun _ => zero_le_one) (by simpa using h.small')
      (fun Y n k _ hk hn => by rw [Zf_rec h.ada Y n k hk hn]; exact norm_add_le _ _)
      (fun Y n _ ht => by
        rw [Zf_factor h.sep h.ada h.geo.pos ht, Zf_zeroOn h.zero, norm_mul, mul_one]
        exact mul_le_mul_of_nonneg_right (norm_prod_diff_le h.geo h.sep h.ada h.nonneg Y n fun k _ hk => h.diff' k _ hk) (norm_nonneg _))
      (fun _ _ _ _ _ _ => by simp) (fun m k hk => by simpa using (hstep m k hk).1) {t} n (Subset.refl _)
    have h2 : Zf H μ ∅ n = Zf H μ ∅ (lower n t) + Zf H μ {t} n := by
      have := Zf_rec h.ada ∅ n t (notMem_empty _) hn
      rwa [insert_empty_eq] at this
    have h3 : zeroOn {t} n = Function.update n t 0 := by
      ext k
      by_cases hk : k = t
      · subst hk; simp [zeroOn]
      · simp [zeroOn, hk]
    have h4 : Real.exp (1 / 4) ≤ 2 := le_trans (Real.exp_le_exp.2 (by norm_num)) exp_three_eighths
    rw [Zf_empty, Zf_empty] at h2
    rw [h3] at h1
    simp only [prod_singleton, card_singleton, Nat.cast_one, mul_one, Zf_empty] at h1
    rw [h2, add_sub_cancel_left]
    refine h1.trans ?_
    have h5 := h.nonneg t (n t)
    have h6 := norm_nonneg (PP H μ (Function.update n t 0))
    calc w t (n t) * Real.exp (1 / 4) * ‖PP H μ (Function.update n t 0)‖ ≤ w t (n t) * 2 * ‖PP H μ (Function.update n t 0)‖ := by gcongr
      _ = _ := by ring
  · have h0 : n t = 0 := by omega
    have h1 : lower n t = n := by
      ext k
      by_cases hk : k = t
      · subst hk; rw [lower_self, h0]
      · rw [lower_of_ne n hk]
    rw [h1, sub_self, norm_zero]
    have h5 := h.nonneg t (n t)
    positivity

/-- The change of the normalized expectation if the label of the site `t` itself is lowered. -/
lemma step_self (h : System d Φ H μ cl pc w A c) (t : J) (n : J → ℕ) : ‖RR H μ t n - RR H μ t (lower n t)‖ ≤ 2 * w t (n t) := by
  have h1 : Function.update (lower n t) t 0 = Function.update n t 0 := by rw [lower, Function.update_idem]
  have h2 := norm_pos_iff.2 (h.ne_zero (Function.update n t 0))
  rw [RR, RR, h1, ← sub_div, norm_div, div_le_iff₀ h2]
  exact h.start_bound t n

/-- **The change of the normalized expectation between two families of labels** `n' ≤ n`: every label `i ∈ (n' a, n a]` of the site `a`
costs at most `64 w a i kap c i exp (-c D a)`, where `D a` is the distance from the site `t`. -/
theorem total_bound (h : System d Φ H μ cl pc w A c) (hp1 : ∀ k i, 1 ≤ i → 1 ≤ pc (cl k i)) {t : J} {D : J → ℕ} (hD0 : D t = 0)
    (hD : ∀ y k i, y ≠ k → d y k ≤ i → D y ≤ D k + i + 2) {n' n : J → ℕ} (hn : n' ≤ n) :
    ‖RR H μ t n - RR H μ t n'‖ ≤ cost (fun a i => 64 * (w a i * kap c i) * Real.exp (-(c * D a))) n' n := by
  have hstep : ∀ (m : J → ℕ) (a : J), 1 ≤ m a →
      ‖RR H μ t m - RR H μ t (lower m a)‖ ≤ 64 * (w a (m a) * kap c (m a)) * Real.exp (-(c * D a)) := fun m a ha => by
    by_cases hat : a = t
    · subst hat
      refine (h.step_self a m).trans ?_
      have h1 := h.nonneg a (m a)
      have h2 := one_le_kap h.c0 (m a)
      rw [hD0]
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      nlinarith
    · exact h.step_bound hp1 hat hD0 hD m ha
  exact change_of_step (R := RR H μ t) hstep hn

/-- The normalized expectation is close to one. -/
lemma norm_RR_sub_one_le (h : System d Φ H μ cl pc w A c) (t : J) (n : J → ℕ) : ‖RR H μ t n - 1‖ ≤ 1 / 2 := by
  have h0 : ∀ m : J → ℕ, m t = 0 → RR H μ t m = 1 := fun m hm => by
    have h1 : Function.update m t 0 = m := by rw [← hm]; exact Function.update_eq_self _ _
    rw [RR, h1, div_self (h.ne_zero m)]
  have h1 : ∀ i : ℕ, ‖RR H μ t (Function.update n t i) - 1‖ ≤ 2 * ∑ j ∈ Icc 1 i, w t j := by
    intro i
    induction i with
    | zero => rw [h0 _ (Function.update_self _ _ _)]; simp
    | succ i ih =>
      have h2 := h.step_self t (Function.update n t (i + 1))
      have h3 : lower (Function.update n t (i + 1)) t = Function.update n t i := by
        rw [lower, Function.update_idem, Function.update_self]; rfl
      rw [h3, Function.update_self] at h2
      rw [sum_Icc_succ_top (by omega)]
      calc ‖RR H μ t (Function.update n t (i + 1)) - 1‖
          = ‖(RR H μ t (Function.update n t (i + 1)) - RR H μ t (Function.update n t i)) + (RR H μ t (Function.update n t i) - 1)‖ := by
            congr 1; ring
        _ ≤ 2 * w t (i + 1) + 2 * ∑ j ∈ Icc 1 i, w t j := (norm_add_le _ _).trans (add_le_add h2 ih)
        _ = _ := by ring
  have h2 := h1 (n t)
  rw [Function.update_eq_self] at h2
  linarith [h.small'.sum_le h.geo.self h.nonneg t (n t)]

end System

end Step

end ClusterExpansion

end Part2

section Part3

/-!
## Squares and sources as one system

The sites are the squares `k : J` and the sources `t : S`. The source `t` has a position `P t : J`; its factor is `1 + ε t X_t`,
`X_t = -i g ∑ x, h t x φ x`, where `h t` vanishes unless `x` lies in a square at distance at most one from `P t`. The distances between
different sites are `max 1 (d - r - r')` with `r = 0` for squares and `r = 1` for sources. The sources have classes of their own in
Hölder's inequality, with exponents proportional to the number of the sources; so the conditions on the squares do not depend on
this number.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

section Sources

variable {T X J S : Type*} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

/-! ### Positions and distances -/

/-- The square of a site. -/
def psn (P : S → J) : J ⊕ S → J := Sum.elim id P

/-- The radius of a site: zero for a square, one for a source. -/
def rds : J ⊕ S → ℕ := Sum.elim (fun _ => 0) fun _ => 1

lemma rds_le (z : J ⊕ S) : rds z ≤ 1 := by cases z <;> simp [rds]

/-- The distances of the sites. -/
def dS (d : J → J → ℕ) (P : S → J) (z z' : J ⊕ S) : ℕ := if z = z' then 0 else max 1 (d (psn P z) (psn P z') - rds z - rds z')

/-- The amplitudes at the points that belong to the site. -/
def bS (b : X → T → ℝ) (sq : X → J) (d : J → J → ℕ) (P : S → J) (p : (J ⊕ S) × X) (t : T) : ℝ :=
  if d (psn P p.1) (sq p.2) ≤ rds p.1 then b p.2 t else 0

variable {b : X → T → ℝ} {lev : T → ℕ} {sq : X → J} {f3 f2 f1 : X → ℝ} {d : J → J → ℕ} {P : S → J}

lemma dS_self (z : J ⊕ S) : dS d P z z = 0 := by simp [dS]

lemma dS_pos {z z' : J ⊕ S} (h : z ≠ z') : 1 ≤ dS d P z z' := by simp [dS, h]

/-- The distance of the positions is at most the distance of the sites plus the radii. -/
lemma dist_le_dS (hd0 : ∀ x, d x x = 0) (z z' : J ⊕ S) : d (psn P z) (psn P z') ≤ dS d P z z' + rds z + rds z' := by
  by_cases h : z = z'
  · subst h; rw [hd0]; exact Nat.zero_le _
  · rw [dS, ite_eq_right h]; omega

/-- The range of the levels of the field between two sites. -/
lemma range_bS (hds : ∀ x y, d x y = d y x) (hdt : ∀ x y z, d x z ≤ d x y + d y z)
    (hR : ∀ x x' j, j + 1 < d (sq x) (sq x') → ∑ t, (if lev t = j then b x t * b x' t else 0) = 0)
    (p p' : (J ⊕ S) × X) (j : ℕ) (h : j + 1 < dS d P p.1 p'.1) :
    ∑ t, (if lev t = j then bS b sq d P p t * bS b sq d P p' t else 0) = 0 := by
  have hne : p.1 ≠ p'.1 := fun h1 => by rw [h1, dS_self] at h; omega
  rw [dS, ite_eq_right hne] at h
  by_cases h1 : d (psn P p.1) (sq p.2) ≤ rds p.1
  · by_cases h2 : d (psn P p'.1) (sq p'.2) ≤ rds p'.1
    · have h3 := hdt (psn P p.1) (sq p.2) (psn P p'.1)
      have h4 := hdt (sq p.2) (sq p'.2) (psn P p'.1)
      have h5 := hds (sq p'.2) (psn P p'.1)
      refine Eq.trans (sum_congr rfl fun t _ => ?_) (hR p.2 p'.2 j (by omega))
      simp only [bS, h1, h2, ite_true]
    · refine sum_eq_zero fun t _ => ?_
      simp only [bS, h2, ite_false, mul_zero, ite_self]
  · refine sum_eq_zero fun t _ => ?_
    simp only [bS, h1, ite_false, zero_mul, ite_self]

/-! ### The factors -/

/-- The linear form of the source `h` for the field with the levels `j < i`. -/
def lin1 (b : X → T → ℝ) (lev : T → ℕ) (h : X → ℝ) (i : ℕ) (ξ : T → ℝ) : ℝ := ∑ x, h x * fld b lev i x ξ

/-- The coefficients of this form. -/
def lco (b : X → T → ℝ) (lev : T → ℕ) (h : X → ℝ) (i : ℕ) (t : T) : ℝ := if lev t < i then ∑ x, h x * b x t else 0

lemma lin1_eq (h : X → ℝ) (i : ℕ) (ξ : T → ℝ) : lin1 b lev h i ξ = ∑ t, lco b lev h i t * ξ t := by
  unfold lin1 fld
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  unfold lco cut
  by_cases ht : lev t < i
  · simp only [ht, ite_true, sum_mul]; exact sum_congr rfl fun x _ => by ring
  · simp [ht]

/-- The factors of the sites: `exp (-i g act)` for a square, `1 - i g ε ∑ x, h x φ x` for a source. -/
noncomputable def HS (b : X → T → ℝ) (lev : T → ℕ) (sq : X → J) (f3 f2 f1 : X → ℝ) (g : ℝ) (h : S → X → ℝ) (ε : S → ℂ) :
    J ⊕ S → ℕ → (T → ℝ) → ℂ
  | Sum.inl k => Fc b lev sq f3 f2 f1 g k
  | Sum.inr t => fun i ξ => 1 + ε t * (-(Complex.I * g) * (lin1 b lev (h t) i ξ : ℂ))

variable {g : ℝ} {h : S → X → ℝ} {ε : S → ℂ}

lemma HS_zero (z : J ⊕ S) (ξ : T → ℝ) : HS b lev sq f3 f2 f1 g h ε z 0 ξ = 1 := by
  cases z with
  | inl k => exact Fc_zero g k ξ
  | inr t => simp [HS, lin1, fld, cut_zero]

lemma fld_bS {p : (J ⊕ S) × X} (hp : d (psn P p.1) (sq p.2) ≤ rds p.1) (i : ℕ) (ξ : T → ℝ) :
    fld (bS b sq d P) lev i p ξ = fld b lev i p.2 ξ := by
  unfold fld cut bS
  simp only [hp, ite_true]

/-- The factors are functions of the fields of the sites, with finite moments. -/
lemma adapted_HS (hd0 : ∀ x, d x x = 0) (hh : ∀ t x, h t x ≠ 0 → d (P t) (sq x) ≤ 1) :
    Adapted (Fld (bS b sq d P) lev Prod.fst) (HS b lev sq f3 f2 f1 g h ε) (gam T) where
  fac z i := by
    -- the field of the site at a point that belongs to the site
    have hF : ∀ (δ : Bool) (ξ : T → ℝ) (x : X), d (psn P z) (sq x) ≤ rds z →
        Fld (bS b sq d P) lev Prod.fst z i ξ ((z, x), δ) = fld b lev (if δ then i else i - 1) x ξ := fun δ ξ x hx => by
      simp only [Fld, ite_true]
      exact fld_bS (p := (z, x)) hx _ ξ
    cases z with
    | inl k =>
      have key : ∀ (δ : Bool) (i' : ℕ), i' = (if δ then i else i - 1) → ∃ f : (((J ⊕ S) × X) × Bool → ℝ) → ℂ, Measurable f ∧
          ∀ ξ, HS b lev sq f3 f2 f1 g h ε (Sum.inl k) i' ξ = f (Fld (bS b sq d P) lev Prod.fst (Sum.inl k) i ξ) := by
        intro δ i' hi'
        refine ⟨fun v => Complex.exp (Complex.I * ((-(g * actv sq f3 f2 f1 k (vr b lev i') fun x => v ((Sum.inl k, x), δ)) : ℝ) : ℂ)), ?_,
          fun ξ => ?_⟩
        · unfold actv; fun_prop
        · have h1 : actv sq f3 f2 f1 k (vr b lev i') (fun x => fld b lev i' x ξ) =
              actv sq f3 f2 f1 k (vr b lev i') fun x => Fld (bS b sq d P) lev Prod.fst (Sum.inl k) i ξ ((Sum.inl k, x), δ) := by
            unfold actv
            refine sum_congr rfl fun x hx => ?_
            have hx' : sq x = k := (mem_filter.1 hx).2
            have h2 := hF δ ξ x (by simp [psn, hx', hd0])
            rw [← hi'] at h2
            beta_reduce
            rw [h2]
          simp only [HS]
          unfold Fc act
          rw [h1]
      obtain ⟨f, hf, h1⟩ := key true i (by simp)
      obtain ⟨f', hf', h2⟩ := key false (i - 1) (by simp)
      exact ⟨f, f', hf, hf', h1, h2⟩
    | inr t =>
      have key : ∀ (δ : Bool) (i' : ℕ), i' = (if δ then i else i - 1) → ∃ f : (((J ⊕ S) × X) × Bool → ℝ) → ℂ, Measurable f ∧
          ∀ ξ, HS b lev sq f3 f2 f1 g h ε (Sum.inr t) i' ξ = f (Fld (bS b sq d P) lev Prod.fst (Sum.inr t) i ξ) := by
        intro δ i' hi'
        refine ⟨fun v => 1 + ε t * (-(Complex.I * g) * ((∑ x, h t x * v ((Sum.inr t, x), δ) : ℝ) : ℂ)), by fun_prop, fun ξ => ?_⟩
        have h1 : lin1 b lev (h t) i' ξ = ∑ x, h t x * Fld (bS b sq d P) lev Prod.fst (Sum.inr t) i ξ ((Sum.inr t, x), δ) := by
          unfold lin1
          refine sum_congr rfl fun x _ => ?_
          by_cases hx : h t x = 0
          · rw [hx, zero_mul, zero_mul]
          · have h2 := hF δ ξ x (by simpa [psn, rds] using hh t x hx)
            rw [← hi'] at h2
            rw [h2]
        simp only [HS]
        rw [h1]
      obtain ⟨f, hf, h1⟩ := key true i (by simp)
      obtain ⟨f', hf', h2⟩ := key false (i - 1) (by simp)
      exact ⟨f, f', hf, hf', h1, h2⟩
  memLp z i p hp := by
    cases z with
    | inl k => exact (adapted_Fc (b := b) (lev := lev) (sq := sq) (f3 := f3) (f2 := f2) (f1 := f1) g).memLp k i p hp
    | inr t =>
      have h1 : MemLp (fun ξ : T → ℝ => lin1 b lev (h t) i ξ) p (gam T) := by
        simp_rw [lin1_eq]
        exact memLp_finsetSum _ fun s _ => (memLp_coord s hp).const_mul _
      exact (memLp_const 1).add ((h1.ofReal.const_mul _).const_mul _)

/-! ### The norms -/

omit [DecidableEq T] in
/-- The norm of a linear form in `L^(2q)`. -/
lemma norm_lin_le (l : T → ℝ) {B : ℝ} (hl : ∑ t, l t ^ 2 ≤ B) {q : ℕ} (hq : 1 ≤ q) :
    (∫⁻ ξ, ‖∑ t, l t * ξ t‖ₑ ^ ((2 * q : ℕ) : ℝ) ∂gam T) ^ (1 / ((2 * q : ℕ) : ℝ)) ≤ ENNReal.ofReal (4 * q * Real.sqrt B) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set p : ℝ := ((2 * q : ℕ) : ℝ) with hp
  have hp2 : 2 ≤ p := by rw [hp]; push_cast; linarith
  have hB : 0 ≤ B := (sum_nonneg fun t _ => sq_nonneg (l t)).trans hl
  have h1 : N2 p (fun ξ : T → ℝ => ∑ t, l t * ξ t) (gam T) ≤ ENNReal.ofReal ((4 * q) ^ 2 * B) := by
    rw [N2_lin l hp2, ENNReal.ofReal_mul (by positivity)]
    have h2 : mom p ^ (2 / p) ≤ ENNReal.ofReal ((4 * q) ^ 2) := by
      calc mom p ^ (2 / p) ≤ ENNReal.ofReal ((4 * q) ^ (2 * q)) ^ (2 / p) := by gcongr; exact mom_le hq
        _ = ENNReal.ofReal ((4 * q) ^ 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          congr 1
          rw [← Real.rpow_natCast (4 * (q : ℝ)) (2 * q), ← Real.rpow_mul (by positivity), ← hp]
          rw [show p * (2 / p) = (2 : ℕ) by field_simp; norm_num, Real.rpow_natCast]
    have h3 : ∑ t, ‖l t‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal B := by
      rw [sum_enorm_sq]; exact ENNReal.ofReal_le_ofReal hl
    exact mul_le_mul' h2 h3
  have e1 : (∫⁻ ξ, ‖∑ t, l t * ξ t‖ₑ ^ p ∂gam T) ^ (1 / p) = N2 p (fun ξ : T → ℝ => ∑ t, l t * ξ t) (gam T) ^ (1 / 2 : ℝ) := by
    rw [N2, ← ENNReal.rpow_mul]; congr 1; field_simp
  rw [e1]
  calc N2 p (fun ξ : T → ℝ => ∑ t, l t * ξ t) (gam T) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((4 * q) ^ 2 * B) ^ (1 / 2 : ℝ) := by gcongr
    _ = ENNReal.ofReal (4 * q * Real.sqrt B) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]

/-- The norm of a multiple of a real function. -/
lemma norm_const_mul_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (c : ℂ) (f : Ω → ℝ) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, ‖c * (f ω : ℂ)‖ₑ ^ p ∂μ) ^ (1 / p) = ENNReal.ofReal ‖c‖ * (∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ) ^ (1 / p) := by
  have e : ∀ ω, ‖c * (f ω : ℂ)‖ₑ ^ p = ENNReal.ofReal ‖c‖ ^ p * ‖f ω‖ₑ ^ p := fun ω => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, eNorm_mul, ofReal_norm]
    congr 2
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- The bounds of the coefficients of a source: the level `j` contributes at most `ηs j`, all levels together at most `V`. -/
structure SrcBound (b : X → T → ℝ) (lev : T → ℕ) (h : S → X → ℝ) (ηs : ℕ → ℝ) (V : ℝ) : Prop where
  level : ∀ t j, ∑ τ, (if lev τ = j then (∑ x, h t x * b x τ) ^ 2 else 0) ≤ ηs j
  total : ∀ t i, ∑ τ, lco b lev (h t) i τ ^ 2 ≤ V

lemma sum_lco_sub_le {ηs : ℕ → ℝ} {V : ℝ} (hs : SrcBound b lev h ηs V) (t : S) (j : ℕ) :
    ∑ τ, (lco b lev (h t) (j + 1) τ - lco b lev (h t) j τ) ^ 2 ≤ ηs j := by
  refine le_trans (sum_le_sum fun τ _ => ?_) (hs.level t j)
  unfold lco
  have hS := sq_nonneg (∑ x, h t x * b x τ)
  split_ifs <;> first | (exfalso; omega) | (simp only [sub_self, sub_zero]; nlinarith)

/-- The difference of the factors of a source. -/
lemma norm_src_sub_le {ηs : ℕ → ℝ} {V κ : ℝ} (hs : SrcBound b lev h ηs V) (hg : 0 ≤ g) (t : S) (hκ : ‖ε t‖ * g ≤ κ) {q : ℕ} (hq : 1 ≤ q)
    {i : ℕ} (hi : 1 ≤ i) :
    (∫⁻ ξ, ‖HS b lev sq f3 f2 f1 g h ε (Sum.inr t) i ξ - HS b lev sq f3 f2 f1 g h ε (Sum.inr t) (i - 1) ξ‖ₑ ^ ((2 * q : ℕ) : ℝ) ∂gam T) ^
      (1 / ((2 * q : ℕ) : ℝ)) ≤ ENNReal.ofReal (κ * (4 * q * Real.sqrt (ηs (i - 1)))) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hp0 : (0 : ℝ) < ((2 * q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * q)
  have e : ∀ ξ, HS b lev sq f3 f2 f1 g h ε (Sum.inr t) (j + 1) ξ - HS b lev sq f3 f2 f1 g h ε (Sum.inr t) j ξ =
      ε t * -(Complex.I * g) * ((∑ τ, (lco b lev (h t) (j + 1) τ - lco b lev (h t) j τ) * ξ τ : ℝ) : ℂ) := fun ξ => by
    simp only [HS, lin1_eq, sub_mul, sum_sub_distrib]; push_cast; ring
  simp_rw [e]
  rw [norm_const_mul_ofReal _ _ hp0]
  have h1 := norm_lin_le _ (sum_lco_sub_le hs t j) hq
  have h2 : ‖ε t * -(Complex.I * g)‖ = ‖ε t‖ * g := by
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hg]
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  rw [h2, ENNReal.ofReal_mul hκ0]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hκ) h1

/-- The norm of the factor of a source. -/
lemma norm_src_le {ηs : ℕ → ℝ} {V κ : ℝ} (hs : SrcBound b lev h ηs V) (hg : 0 ≤ g) (t : S) (hκ : ‖ε t‖ * g ≤ κ) {q : ℕ} (hq : 1 ≤ q)
    (i : ℕ) : (∫⁻ ξ, ‖HS b lev sq f3 f2 f1 g h ε (Sum.inr t) i ξ‖ₑ ^ ((2 * q : ℕ) : ℝ) ∂gam T) ^
      (1 / ((2 * q : ℕ) : ℝ)) ≤ ENNReal.ofReal (1 + κ * (4 * q * Real.sqrt V)) := by
  have hp1 : (1 : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q)
  have hp0 : (0 : ℝ) < ((2 * q : ℕ) : ℝ) := by linarith
  set p : ℝ := ((2 * q : ℕ) : ℝ) with hp
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  set L : (T → ℝ) → ℂ := fun ξ => ε t * -(Complex.I * g) * ((∑ τ, lco b lev (h t) i τ * ξ τ : ℝ) : ℂ) with hL
  have hLm : Measurable L := by rw [hL]; fun_prop
  have e : ∀ ξ, HS b lev sq f3 f2 f1 g h ε (Sum.inr t) i ξ = 1 + L ξ := fun ξ => by simp only [HS, lin1_eq, hL]; ring
  have h2 : ‖ε t * -(Complex.I * g)‖ = ‖ε t‖ * g := by
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hg]
  have h1 : (∫⁻ ξ, ‖L ξ‖ₑ ^ p ∂gam T) ^ (1 / p) ≤ ENNReal.ofReal (κ * (4 * q * Real.sqrt V)) := by
    rw [hL, norm_const_mul_ofReal _ _ hp0, h2, ENNReal.ofReal_mul hκ0]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hκ) (norm_lin_le _ (hs.total t i) hq)
  calc (∫⁻ ξ, ‖HS b lev sq f3 f2 f1 g h ε (Sum.inr t) i ξ‖ₑ ^ p ∂gam T) ^ (1 / p)
      ≤ (∫⁻ ξ, ((fun _ : T → ℝ => (1 : ℝ≥0∞)) + fun ξ => ‖L ξ‖ₑ) ξ ^ p ∂gam T) ^ (1 / p) := by
        gcongr with ξ
        rw [e]
        refine (eNorm_add_le _ _).trans (le_of_eq ?_)
        simp
    _ ≤ (∫⁻ _ξ : T → ℝ, (1 : ℝ≥0∞) ^ p ∂gam T) ^ (1 / p) + (∫⁻ ξ, ‖L ξ‖ₑ ^ p ∂gam T) ^ (1 / p) :=
        ENNReal.lintegral_Lp_add_le aemeasurable_const hLm.eNorm.aemeasurable hp1
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (κ * (4 * q * Real.sqrt V)) := by
        gcongr
        simp
    _ = _ := (ENNReal.ofReal_add zero_le_one (by positivity)).symm

/-! ### The classes -/

lemma sum_src_inv_le (K : ℕ) : ∑ i ∈ Icc 1 K, 1 / ((i : ℝ) + 1) ^ 2 ≤ 1 - 1 / ((K : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h1 : (0 : ℝ) < K + 1 := by positivity
    have h2 : 1 / (((K + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((K : ℝ) + 1) - 1 / (((K + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have h3 : 1 / ((K : ℝ) + 1) - 1 / ((K : ℝ) + 1 + 1) = 1 / (((K : ℝ) + 1) * (K + 1 + 1)) := by field_simp; ring
      rw [h3]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

variable {𝒞 : Type*} [DecidableEq 𝒞]

/-- The classes: those of the squares, and one class for every source and label. -/
def clS (cl : J → ℕ → 𝒞) : J ⊕ S → ℕ → 𝒞 ⊕ (S × ℕ)
  | Sum.inl k, i => Sum.inl (cl k i)
  | Sum.inr t, i => Sum.inr (t, i)

/-- Half of the exponent `2 pc` of a source with the label `i`, for `N` sources. -/
def qs (N i : ℕ) : ℕ := 4 * N * (i + 1) ^ 2

/-- The exponents: twice the exponents of the squares, and `4 N (i + 1)²` for the sources. -/
noncomputable def pcS (N : ℕ) (pc : 𝒞 → ℝ) : 𝒞 ⊕ (S × ℕ) → ℝ := Sum.elim (fun c => 2 * pc c) fun c => (qs N c.2 : ℝ)

/-- The sources use the other half of Hölder's inequality. -/
theorem geometry_sources {cl : J → ℕ → 𝒞} {pc : 𝒞 → ℝ} (hG : Geometry d cl pc) :
    Geometry (dS d P) (clS (S := S) cl) (pcS (Fintype.card S) pc) where
  self := dS_self
  pos _ _ := dS_pos
  p_pos z i hi := by
    cases z with
    | inl k => have := hG.p_pos k i hi; simp only [clS, pcS, Sum.elim_inl]; positivity
    | inr t =>
      have : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨t⟩
      simp only [clS, pcS, Sum.elim_inr]
      exact_mod_cast (by unfold qs; positivity : 0 < qs (Fintype.card S) i)
  sep z z' i j hne hi hj h := by
    cases z with
    | inl k =>
      cases z' with
      | inl k' =>
        have hk : k ≠ k' := fun hk => hne (by rw [hk])
        have h1 := hG.sep k k' i j hk hi hj (Sum.inl.inj h)
        rw [dS, ite_eq_right hne]
        simp only [psn, rds, Sum.elim_inl, id, Nat.sub_zero]
        omega
      | inr t' => simp [clS] at h
    | inr t =>
      cases z' with
      | inl k' => simp [clS] at h
      | inr t' =>
        have h1 := Sum.inr.inj h
        exact absurd (by rw [(Prod.mk.inj h1).1]) hne
  sum_le s hs := by
    rw [← toLeft_disjSum_toRight (u := s), sum_disjSum]
    have h1 : ∑ c ∈ s.toLeft, 1 / pcS (S := S) (Fintype.card S) pc (Sum.inl c) ≤ 1 / 2 := by
      have h2 := hG.sum_le s.toLeft fun c hc => by
        obtain ⟨z, i, hi, hz⟩ := hs (Sum.inl c) (mem_toLeft.1 hc)
        cases z with
        | inl k => exact ⟨k, i, hi, Sum.inl.inj hz⟩
        | inr t => simp [clS] at hz
      calc ∑ c ∈ s.toLeft, 1 / pcS (S := S) (Fintype.card S) pc (Sum.inl c) = 1 / 2 * ∑ c ∈ s.toLeft, 1 / pc c := by
            rw [mul_sum]
            refine sum_congr rfl fun c _ => ?_
            simp only [pcS, Sum.elim_inl, one_div, mul_inv]
        _ ≤ 1 / 2 * 1 := by gcongr
        _ = 1 / 2 := by norm_num
    have h2 : ∑ c ∈ s.toRight, 1 / pcS (S := S) (Fintype.card S) pc (Sum.inr c) ≤ 1 / 4 := by
      set K : ℕ := s.toRight.sup Prod.snd with hK
      have h3 : s.toRight ⊆ (univ : Finset S) ×ˢ Icc 1 K := fun c hc => by
        obtain ⟨z, i, hi, hz⟩ := hs (Sum.inr c) (mem_toRight.1 hc)
        have h4 : 1 ≤ c.2 := by
          cases z with
          | inl k => simp [clS] at hz
          | inr t => rw [← Sum.inr.inj hz]; exact hi
        exact mem_product.2 ⟨mem_univ _, mem_Icc.2 ⟨h4, le_sup (f := Prod.snd) hc⟩⟩
      have h5 : ∀ c : S × ℕ, 1 / pcS (S := S) (Fintype.card S) pc (Sum.inr c) = 1 / (4 * Fintype.card S : ℝ) * (1 / ((c.2 : ℝ) + 1) ^ 2) := fun c => by
        simp only [pcS, Sum.elim_inr, qs]; push_cast; rw [one_div_mul_one_div]
      calc ∑ c ∈ s.toRight, 1 / pcS (S := S) (Fintype.card S) pc (Sum.inr c)
          ≤ ∑ c ∈ (univ : Finset S) ×ˢ Icc 1 K, 1 / (4 * Fintype.card S : ℝ) * (1 / ((c.2 : ℝ) + 1) ^ 2) := by
            rw [sum_congr rfl fun c _ => h5 c]
            exact sum_le_sum_of_subset_of_nonneg h3 fun _ _ _ => by positivity
        _ = (Fintype.card S : ℝ) * (1 / (4 * Fintype.card S : ℝ) * ∑ i ∈ Icc 1 K, 1 / ((i : ℝ) + 1) ^ 2) := by
            rw [sum_product]
            simp only []
            rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        _ ≤ (Fintype.card S : ℝ) * (1 / (4 * Fintype.card S : ℝ) * 1) := by
            gcongr
            have h6 := sum_src_inv_le K
            have h7 : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
            linarith
        _ ≤ 1 / 4 := by
            rcases Nat.eq_zero_or_pos (Fintype.card S) with h8 | h8
            · rw [h8]; norm_num
            · have : (0 : ℝ) < Fintype.card S := by exact_mod_cast h8
              rw [mul_one]
              apply le_of_eq
              field_simp
    linarith

/-! ### The system -/

/-- The weights of the sites. -/
def wS (w ws : ℕ → ℝ) : J ⊕ S → ℕ → ℝ := Sum.elim (fun _ => w) fun _ => ws

/-- The bounds of the norms of the factors. -/
def aS (as : ℕ → ℝ) : J ⊕ S → ℕ → ℝ := Sum.elim (fun _ _ => 1) fun _ => as

/-- **Squares and sources form a system.** Hypotheses: the ones of the expansion for the squares, with weights `w i` for exponents that
are twice as large (`hw`), small for the slightly larger balls `d ≤ i + 1` (`hs1`); the sources have support near their positions
(`hh`), coefficients with `SrcBound`, and strengths with `|ε t| g ≤ κ`; their weights `ws i = κ 4 q (ηs (i-1))^(1/2) (1 + κ 4 q V^(1/2))`,
`q = 4 N (i+1)²`, are small if they are multiplied by the number `N` of the sources (`hs2`). -/
theorem system_sources {cl : J → ℕ → ℕ × ℕ} {q : ℕ → ℕ} {η ηs : ℕ → ℝ} {V κ c : ℝ} (hg : 0 ≤ g) (hq : ∀ i, 1 ≤ q i) (hc : 0 ≤ c)
    (hcl : ∀ y i, (cl y i).1 = i) (hG : Geometry d cl fun c => ((2 * q c.1 : ℕ) : ℝ)) (hds : ∀ x y, d x y = d y x)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z)
    (hR : ∀ x x' j, j + 1 < d (sq x) (sq x') → ∑ t, (if lev t = j then b x t * b x' t else 0) = 0)
    (hL : LevelBound b lev sq f3 f2 f1 η) (hh : ∀ t x, h t x ≠ 0 → d (P t) (sq x) ≤ 1) (hsb : SrcBound b lev h ηs V)
    (hκ : ∀ t, ‖ε t‖ * g ≤ κ) (hκ0 : 0 ≤ κ)
    {w ws : ℕ → ℝ} (hw : ∀ i, w i = g * (18 * (4 * (4 * q i : ℕ)) ^ 3) * Real.sqrt (η (i - 1)))
    (hws : ∀ i, ws i = κ * (4 * (qs (Fintype.card S) i : ℕ) * Real.sqrt (ηs (i - 1))) * (1 + κ * (4 * (qs (Fintype.card S) i : ℕ) * Real.sqrt V)))
    (hs1 : ∀ (y : J) (N : ℕ), ∑ k, ∑ i ∈ Icc 1 N, (if d y k ≤ i + 1 then 4 * w i * kap c i else 0) ≤ 1 / 128)
    (hs2 : ∀ N : ℕ, (Fintype.card S : ℝ) * ∑ i ∈ Icc 1 N, 4 * ws i * kap c i ≤ 1 / 128) :
    System (dS d P) (Fld (bS b sq d P) lev Prod.fst) (HS b lev sq f3 f2 f1 g h ε) (gam T) (clS cl)
      (pcS (Fintype.card S) fun c => ((2 * q c.1 : ℕ) : ℝ)) (wS w ws)
      (aS fun i => 1 + κ * (4 * (qs (Fintype.card S) i : ℕ) * Real.sqrt V)) c := by
  have hd0 : ∀ x, d x x = 0 := hG.self
  have hw0 : ∀ i, 0 ≤ w i := fun i => by rw [hw]; positivity
  have hws0 : ∀ i, 0 ≤ ws i := fun i => by rw [hws]; positivity
  have hkap : ∀ i, 0 ≤ kap c i := fun i => zero_le_one.trans (one_le_kap hc i)
  have hqs : ∀ (t : S) i, 1 ≤ qs (Fintype.card S) i := fun t i => by
    have : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨t⟩
    exact Nat.one_le_iff_ne_zero.2 (by unfold qs; positivity)
  -- the exponents
  have e1 : ∀ (k : J) i, 2 * pcS (S := S) (Fintype.card S) (fun c : ℕ × ℕ => ((2 * q c.1 : ℕ) : ℝ)) (clS cl (Sum.inl k) i) = ((2 * (4 * q i) : ℕ) : ℝ) :=
    fun k i => by simp only [clS, pcS, Sum.elim_inl, hcl]; push_cast; ring
  have e2 : ∀ (t : S) i, 2 * pcS (S := S) (Fintype.card S) (fun c : ℕ × ℕ => ((2 * q c.1 : ℕ) : ℝ)) (clS cl (Sum.inr t) i) =
      ((2 * qs (Fintype.card S) i : ℕ) : ℝ) := fun t i => by simp only [clS, pcS, Sum.elim_inr]; push_cast; ring
  exact
  { geo := geometry_sources hG
    sep := separated_Fld fun p p' j hj => range_bS hds hdt hR p p' j hj
    ada := adapted_HS hd0 hh
    zero := HS_zero
    nonneg := fun z i => by cases z <;> simp only [wS, Sum.elim_inl, Sum.elim_inr]; exacts [hw0 i, hws0 i]
    c0 := hc
    one_le := fun z i => by
      cases z with
      | inl k => simp [aS]
      | inr t => simp only [aS, Sum.elim_inr]; have : 0 ≤ κ * (4 * (qs (Fintype.card S) i : ℕ) * Real.sqrt V) := by positivity
                 linarith
    diff := fun z i hi => by
      cases z with
      | inl k =>
        rw [e1]
        simp only [aS, wS, Sum.elim_inl, ENNReal.ofReal_one, mul_one, HS]
        rw [hw]
        exact norm_Fc_sub_le hL hg (by have := hq i; omega) k hi
      | inr t =>
        rw [e2]
        simp only [aS, wS, Sum.elim_inr]
        rw [hws, ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' (norm_src_sub_le hsb hg t (hκ t) (hqs t i) hi) le_rfl
    size := fun z i j hi _ => by
      cases z with
      | inl k =>
        rw [e1]
        simp only [aS, Sum.elim_inl, ENNReal.ofReal_one, HS]
        have h1 : ∀ ξ, ‖Fc b lev sq f3 f2 f1 g k j ξ‖ₑ = 1 := fun ξ => by rw [← ofReal_norm, norm_Fc, ENNReal.ofReal_one]
        simp [h1]
      | inr t =>
        rw [e2]
        simp only [aS, Sum.elim_inr]
        exact norm_src_le hsb hg t (hκ t) (hqs t i) j
    small := fun y N => by
      rw [Fintype.sum_sum_type]
      have h1 : ∑ k : J, ∑ i ∈ Icc 1 N, (if dS d P y (Sum.inl k) ≤ i then 4 * wS (S := S) w ws (Sum.inl k) i * kap c i else 0) ≤ 1 / 128 := by
        refine le_trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_) (hs1 (psn P y) N)
        have h2 := dist_le_dS (P := P) hd0 y (Sum.inl k)
        have h3 := rds_le y
        have h4 : 0 ≤ 4 * w i * kap c i := mul_nonneg (mul_nonneg (by norm_num) (hw0 i)) (hkap i)
        have e1 : wS (S := S) w ws (Sum.inl k) i = w i := rfl
        have e2 : psn P (Sum.inl k) = k := rfl
        have e3 : rds (J := J) (S := S) (Sum.inl k) = 0 := rfl
        rw [e2, e3] at h2
        rw [e1]
        by_cases h5 : dS d P y (Sum.inl k) ≤ i
        · rw [ite_eq_left h5, ite_eq_left (show d (psn P y) k ≤ i + 1 by omega)]
        · rw [ite_eq_right h5]
          by_cases h6 : d (psn P y) k ≤ i + 1
          · rw [ite_eq_left h6]; exact h4
          · rw [ite_eq_right h6]
      have h2 : ∑ t : S, ∑ i ∈ Icc 1 N, (if dS d P y (Sum.inr t) ≤ i then 4 * wS (J := J) w ws (Sum.inr t) i * kap c i else 0) ≤ 1 / 128 := by
        refine le_trans ?_ (hs2 N)
        calc ∑ t : S, ∑ i ∈ Icc 1 N, (if dS d P y (Sum.inr t) ≤ i then 4 * wS (J := J) w ws (Sum.inr t) i * kap c i else 0)
            ≤ ∑ _t : S, ∑ i ∈ Icc 1 N, 4 * ws i * kap c i := by
              refine sum_le_sum fun t _ => sum_le_sum fun i _ => ?_
              have h4 : 0 ≤ 4 * ws i * kap c i := mul_nonneg (mul_nonneg (by norm_num) (hws0 i)) (hkap i)
              simp only [wS, Sum.elim_inr]
              split_ifs
              · exact le_rfl
              · exact h4
          _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
      linarith }

end Sources

end ClusterExpansion

end Part3

section Part4

/-!
## Sources on the lattice: uniform bounds of the normalized expectations

The constants depend on the bound `B` of the functions `β`, `ζ` and, for `κ` and `C`, on the number of the sources, but not on the
torus, the lattice, and the positions of the sources. The number `g₀` does not depend on the number of the sources.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

section Coefficients

variable {M r : ℕ} [NeZero M] [NeZero r] {q s a : ℝ}

/-- One level of a linear form. -/
lemma src_level (hD : Data M r q s a) (g : Site (M * r) → ℝ) (j : ℕ) :
    ∑ τ, (if levT τ = j then (∑ x, g x * amp q r M x τ) ^ 2 else 0) ≤ 84 * Real.exp (-(1 / 3 * (j : ℝ) / 2)) * (1 / a ^ 2 * ∑ x, g x ^ 2) := by
  have ha := hD.a0
  have hN0 := hD.N0
  set N : ℝ := ((M * r : ℕ) : ℝ) with hN
  have e1 : ∀ t : Fin M × Site (M * r), (∑ x, g x * amp q r M x t) ^ 2 = lev q r M t.1 (lam t.2) * ((∑ x, g x * lm t.2 x) ^ 2 / N ^ 2) := by
    intro t
    have h3 : ∑ x, g x * amp q r M x t = Real.sqrt (lev q r M t.1 (lam t.2)) * ((∑ x, g x * lm t.2 x) / N) := by
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      unfold amp
      rw [← hN]; field_simp
    rw [h3, mul_pow, hD.sqrt_sq, div_pow]
  simp_rw [e1]
  refine (sum_level_le hD.q4 hD.q1 hD.hq ha hD.sigma j (h := fun l => (∑ x, g x * lm l x) ^ 2 / N ^ 2) fun l => by positivity).trans ?_
  have e3 : ∑ l, rk a l * ((∑ x, g x * lm l x) ^ 2 / N ^ 2) = (∑ l, rk a l * (∑ x, g x * lm l x) ^ 2) / N ^ 2 := by
    rw [sum_div]; exact sum_congr rfl fun l _ => by ring
  rw [e3]
  have h3 := linear_form_le (N := M * r) ha g
  rw [← hN] at h3
  have h6 : (∑ l, rk a l * (∑ x, g x * lm l x) ^ 2) / N ^ 2 ≤ 1 / a ^ 2 * ∑ x, g x ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    refine h3.trans (le_of_eq ?_)
    ring
  gcongr

/-- All levels of a linear form together. -/
lemma src_total (hD : Data M r q s a) (g : Site (M * r) → ℝ) (i : ℕ) : ∑ τ, lco (amp q r M) levT g i τ ^ 2 ≤ 1 / a ^ 2 * ∑ x, g x ^ 2 := by
  have ha := hD.a0
  have hN0 := hD.N0
  set N : ℝ := ((M * r : ℕ) : ℝ) with hN
  have e1 : ∀ t : Fin M × Site (M * r), (∑ x, g x * amp q r M x t) ^ 2 = lev q r M t.1 (lam t.2) * ((∑ x, g x * lm t.2 x) ^ 2 / N ^ 2) := by
    intro t
    have h3 : ∑ x, g x * amp q r M x t = Real.sqrt (lev q r M t.1 (lam t.2)) * ((∑ x, g x * lm t.2 x) / N) := by
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      unfold amp
      rw [← hN]; field_simp
    rw [h3, mul_pow, hD.sqrt_sq, div_pow]
  calc ∑ τ, lco (amp q r M) levT g i τ ^ 2 ≤ ∑ τ, (∑ x, g x * amp q r M x τ) ^ 2 := by
        refine sum_le_sum fun τ _ => ?_
        unfold lco
        split_ifs
        · exact le_rfl
        · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    _ = ∑ t : Fin M × Site (M * r), lev q r M t.1 (lam t.2) * ((∑ x, g x * lm t.2 x) ^ 2 / N ^ 2) := sum_congr rfl fun t _ => e1 t
    _ = ∑ l, rk a l * ((∑ x, g x * lm l x) ^ 2 / N ^ 2) := sum_all hD.q0 hD.q1 hD.hq hD.M1 fun l => (∑ x, g x * lm l x) ^ 2 / N ^ 2
    _ = (∑ l, rk a l * (∑ x, g x * lm l x) ^ 2) / N ^ 2 := by rw [sum_div]; exact sum_congr rfl fun l _ => by ring
    _ ≤ 1 / a ^ 2 * ∑ x, g x ^ 2 := by
        have h3 := linear_form_le (N := M * r) ha g
        rw [← hN] at h3
        rw [div_le_iff₀ (by positivity)]
        refine h3.trans (le_of_eq ?_)
        ring

/-- The squares of the weights of a source: at most nine squares. -/
lemma sum_src_sq_le (hD : Data M r q s a) {p : Site M} {g : Site (M * r) → ℝ} (hg : ∀ x, |g x| ≤ a ^ 2) (hs : ∀ x, g x ≠ 0 → dsq p (sqr x) ≤ 1) :
    1 / a ^ 2 * ∑ x, g x ^ 2 ≤ 36 := by
  have ha := hD.a0
  have h1 : ∀ x, g x ^ 2 ≤ ∑ k ∈ univ.filter (fun k : Site M => dsq p k ≤ 1), if sqr x = k then (a ^ 2) ^ 2 else 0 := fun x => by
    by_cases h : g x = 0
    · rw [h]
      refine le_trans (by norm_num) (sum_nonneg fun k _ => ?_)
      split_ifs <;> positivity
    · have hm : sqr x ∈ univ.filter fun k : Site M => dsq p k ≤ 1 := mem_filter.2 ⟨mem_univ _, hs x h⟩
      rw [sum_ite_eq (univ.filter fun k : Site M => dsq p k ≤ 1) (sqr x), ite_eq_left hm]
      exact sq_le_sq' (by linarith [(abs_le.1 (hg x)).1]) (abs_le.1 (hg x)).2
  have h2 : ∑ x, g x ^ 2 ≤ 9 * ((r : ℝ) ^ 2 * (a ^ 2) ^ 2) := by
    calc ∑ x, g x ^ 2 ≤ ∑ x, ∑ k ∈ univ.filter (fun k : Site M => dsq p k ≤ 1), if sqr x = k then (a ^ 2) ^ 2 else 0 := sum_le_sum fun x _ => h1 x
      _ = ∑ k ∈ univ.filter (fun k : Site M => dsq p k ≤ 1), ((univ.filter fun x : Site (M * r) => sqr x = k).card : ℝ) * (a ^ 2) ^ 2 := by
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ _k ∈ univ.filter (fun k : Site M => dsq p k ≤ 1), (r : ℝ) ^ 2 * (a ^ 2) ^ 2 := by
          refine sum_le_sum fun k _ => ?_
          gcongr
          exact_mod_cast card_sqr_le k
      _ = ((univ.filter fun k : Site M => dsq p k ≤ 1).card : ℝ) * ((r : ℝ) ^ 2 * (a ^ 2) ^ 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 9 * ((r : ℝ) ^ 2 * (a ^ 2) ^ 2) := by
          gcongr
          have := card_dsq_le p 1
          norm_num at this
          exact_mod_cast this
  have h3 := hD.ar
  calc 1 / a ^ 2 * ∑ x, g x ^ 2 ≤ 1 / a ^ 2 * (9 * ((r : ℝ) ^ 2 * (a ^ 2) ^ 2)) := by gcongr
    _ = 9 * (a ^ 2 * (r : ℝ) ^ 2) := by field_simp
    _ ≤ 36 := by linarith

/-- The bounds of the coefficients of the sources. -/
lemma src_bound {ι : Type*} (hD : Data M r q s a) {P : ι → Site M} {h : ι → Site (M * r) → ℝ} (hh : ∀ t x, |h t x| ≤ a ^ 2)
    (hs : ∀ t x, h t x ≠ 0 → dsq (P t) (sqr x) ≤ 1) :
    SrcBound (amp q r M) levT h (fun j => 84 * Real.exp (-(1 / 3 * (j : ℝ) / 2)) * 36) 36 where
  level t j := (src_level hD (h t) j).trans (mul_le_mul_of_nonneg_left (sum_src_sq_le hD (hh t) (hs t)) (by positivity))
  total t i := (src_total hD (h t) i).trans (sum_src_sq_le hD (hh t) (hs t))

end Coefficients

/-! ### The numbers -/

section Numbers

/-- The constant `K₁ = ∑ ce i * wt B i * exp (i/24)`. -/
noncomputable def Kw (B : ℝ) : ℝ := ∑' i : ℕ, (ce i : ℝ) * (wt B i * Real.exp (i / 24))

lemma wt_term_nonneg (B : ℝ) (i : ℕ) : 0 ≤ (ce i : ℝ) * (wt B i * Real.exp (i / 24)) := by have := wt_nonneg B i; positivity

lemma Kw_nonneg (B : ℝ) : 0 ≤ Kw B := tsum_nonneg (wt_term_nonneg B)

lemma sum_le_Kw (B : ℝ) (s : Finset ℕ) : ∑ i ∈ s, (ce i : ℝ) * (wt B i * Real.exp (i / 24)) ≤ Kw B :=
  (summable_wt B).sum_le_tsum s fun i _ => wt_term_nonneg B i

lemma one_le_ce (i : ℕ) : (1 : ℝ) ≤ ce i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by unfold ce; positivity : ce i ≠ 0)

lemma wt_le_Kw (B : ℝ) (i : ℕ) : wt B i * Real.exp (i / 24) ≤ Kw B := by
  have h1 := sum_le_Kw B {i}
  rw [sum_singleton] at h1
  have h2 : 0 ≤ wt B i * Real.exp (i / 24) := by have := wt_nonneg B i; positivity
  exact (le_mul_of_one_le_left h2 (one_le_ce i)).trans h1

lemma sum_wt_le (B : ℝ) (s : Finset ℕ) : ∑ i ∈ s, wt B i * Real.exp (i / 24) ≤ Kw B :=
  (sum_le_sum fun i _ => le_mul_of_one_le_left (by have := wt_nonneg B i; positivity) (one_le_ce i)).trans (sum_le_Kw B s)

/-- The rate `1/48`. -/
lemma kap_le (i : ℕ) : kap (1 / 48) i ≤ 4 * Real.exp (i / 48) := by
  unfold kap
  have h1 : Real.exp (1 / 48 * ((i : ℝ) + 2)) = Real.exp (i / 48) * Real.exp (1 / 24) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (1 / 24) ≤ 2 := (Real.exp_le_exp.2 (by norm_num)).trans exp_three_eighths
  rw [h1]
  have h3 := Real.exp_pos ((i : ℝ) / 48)
  nlinarith

lemma exp_48_le (i : ℕ) : Real.exp ((i : ℝ) / 48) ≤ Real.exp (i / 24) := Real.exp_le_exp.2 (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)

lemma wt_kap_le (B : ℝ) (i : ℕ) : wt B i * kap (1 / 48) i ≤ 4 * (wt B i * Real.exp (i / 24)) := by
  have h1 := wt_nonneg B i
  calc wt B i * kap (1 / 48) i ≤ wt B i * (4 * Real.exp (i / 24)) := by
        gcongr; exact (kap_le i).trans (mul_le_mul_of_nonneg_left (exp_48_le i) (by norm_num))
    _ = _ := by ring

/-- The weights decay: `wt B i * kap i ≤ 4 K₁ exp (-i/48)`. -/
lemma wt_kap_decay (B : ℝ) (i : ℕ) : wt B i * kap (1 / 48) i ≤ 4 * Kw B * Real.exp (-((i : ℝ) / 48)) := by
  have h1 := wt_nonneg B i
  have h2 : Real.exp ((i : ℝ) / 48) = Real.exp (i / 24) * Real.exp (-((i : ℝ) / 48)) := by rw [← Real.exp_add]; congr 1; ring
  calc wt B i * kap (1 / 48) i ≤ wt B i * (4 * Real.exp (i / 48)) := by gcongr; exact kap_le i
    _ = 4 * (wt B i * Real.exp (i / 24)) * Real.exp (-((i : ℝ) / 48)) := by rw [h2]; ring
    _ ≤ 4 * Kw B * Real.exp (-((i : ℝ) / 48)) := by gcongr; exact wt_le_Kw B i

/-- The sum of `exp (-i/96)`. -/
noncomputable def Ke : ℝ := ∑' i : ℕ, Real.exp (-((i : ℝ) / 96))

lemma summable_exp96 : Summable fun i : ℕ => Real.exp (-((i : ℝ) / 96)) := by
  have h1 : (fun i : ℕ => Real.exp (-((i : ℝ) / 96))) = fun i : ℕ => Real.exp (-(1 / 96)) ^ i := by
    ext i; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h1]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num))

lemma Ke_nonneg : 0 ≤ Ke := tsum_nonneg fun _ => (Real.exp_pos _).le

/-- The weights of the labels above `m`. -/
lemma tail_le (B : ℝ) (m n : ℕ) : ∑ i ∈ Ioc m n, wt B i * kap (1 / 48) i ≤ 4 * Kw B * Ke * Real.exp (-((m : ℝ) / 96)) := by
  have hK := Kw_nonneg B
  calc ∑ i ∈ Ioc m n, wt B i * kap (1 / 48) i ≤ ∑ i ∈ Ioc m n, 4 * Kw B * Real.exp (-((m : ℝ) / 96)) * Real.exp (-((i : ℝ) / 96)) := by
        refine sum_le_sum fun i hi => (wt_kap_decay B i).trans ?_
        have h1 : (m : ℝ) ≤ i := by exact_mod_cast (mem_Ioc.1 hi).1.le
        have h2 : Real.exp (-((i : ℝ) / 48)) = Real.exp (-((i : ℝ) / 96)) * Real.exp (-((i : ℝ) / 96)) := by rw [← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (-((i : ℝ) / 96)) ≤ Real.exp (-((m : ℝ) / 96)) := Real.exp_le_exp.2 (by linarith)
        rw [h2, mul_assoc (4 * Kw B)]
        gcongr
    _ = 4 * Kw B * Real.exp (-((m : ℝ) / 96)) * ∑ i ∈ Ioc m n, Real.exp (-((i : ℝ) / 96)) := by rw [mul_sum]
    _ ≤ 4 * Kw B * Real.exp (-((m : ℝ) / 96)) * Ke := by
        gcongr; exact summable_exp96.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
    _ = _ := by ring

/-- The sum over the squares of `exp (-d/96)`. -/
noncomputable def Kd : ℝ := ∑' j : ℕ, (ce j : ℝ) * Real.exp (-((j : ℝ) / 96))

lemma summable_ce96 : Summable fun j : ℕ => (ce j : ℝ) * Real.exp (-((j : ℝ) / 96)) := by
  set ρ : ℝ := Real.exp (-(1 / 96)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ‖ρ‖ < 1 := by rw [Real.norm_of_nonneg hρ0.le, hρ, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  have h2 := (summable_pow_mul_geometric_of_norm_lt_one 2 hρ1).mul_left 4
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hρ1).mul_left 4
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hρ1
  refine ((h2.add h1).add h0).congr fun j => ?_
  have e1 : Real.exp (-((j : ℝ) / 96)) = ρ ^ j := by rw [hρ, ← Real.exp_nat_mul]; congr 1; ring
  rw [e1, ce]; push_cast; ring

lemma Kd_nonneg : 0 ≤ Kd := tsum_nonneg fun _ => by positivity

lemma sum_dsq_le {M : ℕ} [NeZero M] (p : Site M) : ∑ k : Site M, Real.exp (-((dsq p k : ℝ) / 96)) ≤ Kd := by
  calc ∑ k : Site M, Real.exp (-((dsq p k : ℝ) / 96))
      = ∑ j ∈ range (M + 1), ∑ k ∈ univ.filter (fun k : Site M => dsq p k = j), Real.exp (-((dsq p k : ℝ) / 96)) :=
        (sum_fiberwise_of_maps_to (fun k _ => mem_range.2 (by have := dsq_le p k; omega)) _).symm
    _ ≤ ∑ j ∈ range (M + 1), (ce j : ℝ) * Real.exp (-((j : ℝ) / 96)) := by
        refine sum_le_sum fun j _ => ?_
        rw [sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2], sum_const, nsmul_eq_mul]
        gcongr
        refine (card_le_card fun k hk => ?_).trans (card_dsq_le p j)
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2.le⟩
    _ ≤ Kd := summable_ce96.sum_le_tsum _ fun _ _ => by positivity

/-- The weights of the sources are at most a multiple of the weights of the squares. -/
lemma ws_le (B : ℝ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    κ * (4 * (qs N i : ℕ) * Real.sqrt (84 * Real.exp (-(1 / 3 * ((i - 1 : ℕ) : ℝ) / 2)) * 36)) * (1 + κ * (4 * (qs N i : ℕ) * Real.sqrt 36)) ≤
      κ * (2 * N ^ 2) * wt B i := by
  set R : ℝ := Real.sqrt (84 * Real.exp (-(1 / 3 * ((i - 1 : ℕ) : ℝ) / 2)) * (12544 + 224 * B ^ 2)) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have h1 : Real.sqrt (84 * Real.exp (-(1 / 3 * ((i - 1 : ℕ) : ℝ) / 2)) * 36) ≤ R := by
    apply Real.sqrt_le_sqrt
    gcongr
    nlinarith [sq_nonneg B]
  have h2 : Real.sqrt 36 = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set z : ℝ := ((i : ℝ) + 1) ^ 2 with hz
  have hz1 : 1 ≤ z := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; rw [hz]; nlinarith
  have h3 : ((qs N i : ℕ) : ℝ) = 4 * N * z := by rw [qs, hz]; push_cast; ring
  have h4 : z ≤ (qe i : ℝ) := by
    have h5 : (1 : ℝ) ≤ (2 * (i : ℝ) + 1) ^ 2 := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; nlinarith
    rw [qe, hz]; push_cast
    nlinarith [sq_nonneg ((i : ℝ) + 1)]
  have h6 : wt B i = 18 * (4 * qe i) ^ 3 * R := rfl
  have h7 : 1152 * z ^ 2 ≤ 18 * (4 * (qe i : ℝ)) ^ 3 := by
    have h8 : z ^ 2 ≤ z ^ 3 := pow_le_pow_right₀ hz1 (by norm_num)
    have h9 : z ^ 3 ≤ (qe i : ℝ) ^ 3 := by gcongr
    calc 1152 * z ^ 2 ≤ 1152 * (qe i : ℝ) ^ 3 := by linarith
      _ = _ := by ring
  rw [h2, h3, h6]
  have hNz : 1 ≤ (N : ℝ) * z := by nlinarith
  have h10 : 1 + κ * (4 * (4 * N * z) * 6) ≤ 97 * (N * z) := by
    have : κ * (4 * (4 * N * z) * 6) ≤ 1 * (4 * (4 * N * z) * 6) := by gcongr
    nlinarith
  calc κ * (4 * (4 * N * z) * Real.sqrt (84 * Real.exp (-(1 / 3 * ((i - 1 : ℕ) : ℝ) / 2)) * 36)) * (1 + κ * (4 * (4 * N * z) * 6))
      ≤ κ * (4 * (4 * N * z) * R) * (97 * (N * z)) := by gcongr
    _ = κ * N ^ 2 * (1552 * z ^ 2) * R := by ring
    _ ≤ κ * N ^ 2 * (2 * (18 * (4 * (qe i : ℝ)) ^ 3)) * R := by
        have : 1552 * z ^ 2 ≤ 2 * (18 * (4 * (qe i : ℝ)) ^ 3) := by nlinarith [sq_nonneg z]
        gcongr
    _ = _ := by ring

end Numbers

/-! ### The lattice system -/

section Lattice

/-- The normalized expectations on the lattice with sources. -/
theorem lattice_sources (B : ℝ) : ∃ g₀ : ℝ, 0 < g₀ ∧ g₀ ≤ 1 ∧ ∀ N : ℕ, ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι = N → ∀ (M r : ℕ) [NeZero M] [NeZero r] (q s a : ℝ), Data M r q s a →
    ∀ β ζ : Site (M * r) → ℝ, (∀ x, |β x| ≤ B) → (∀ x, |ζ x| ≤ B) → ∀ (P : ι → Site M) (h : ι → Site (M * r) → ℝ),
    (∀ t x, |h t x| ≤ a ^ 2) → (∀ t x, h t x ≠ 0 → dsq (P t) (sqr x) ≤ 1) → ∀ g : ℝ, 0 ≤ g → g ≤ g₀ → ∀ ε : ι → ℂ, (∀ t, ‖ε t‖ ≤ κ) →
    ∀ H, H = HS (amp q r M) levT sqr (fun _ => a ^ 2) (fun x => a ^ 2 * β x) (fun x => a ^ 2 * ζ x) g h ε →
    (∀ n, PP H (gam (Fin M × Site (M * r))) n ≠ 0) ∧
    (∀ n t, ‖RR H (gam (Fin M × Site (M * r))) (Sum.inr t) n - 1‖ ≤ 1 / 2) ∧
    (∀ n s t, s ≠ t → ‖RR H (gam (Fin M × Site (M * r))) (Sum.inr t) n -
      RR H (gam (Fin M × Site (M * r))) (Sum.inr t) (Function.update n (Sum.inr s) 0)‖ ≤ Real.exp (-((dsq (P s) (P t) : ℝ) / 48))) ∧
    ∀ (n n' : Site M ⊕ ι → ℕ) (t : ι) (m : ℕ), n' ≤ n → (∀ k, m ≤ n' (Sum.inl k) + dsq k (P t)) → (∀ s, m ≤ n' (Sum.inr s)) →
      ‖RR H (gam (Fin M × Site (M * r))) (Sum.inr t) n - RR H (gam (Fin M × Site (M * r))) (Sum.inr t) n'‖ ≤ C * Real.exp (-((m : ℝ) / 96)) := by
  have hK := Kw_nonneg B
  have hKe := Ke_nonneg
  have hKd := Kd_nonneg
  set g₀ : ℝ := 1 / (2 ^ 21 * (Kw B + 1)) with hg₀
  refine ⟨g₀, by positivity, ?_, fun N => ?_⟩
  · rw [hg₀, div_le_one (by positivity)]; nlinarith
  set κ : ℝ := 1 / (4096 * (N ^ 3 * Kw B + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one (by positivity)]
    have : 0 ≤ (N : ℝ) ^ 3 * Kw B := by positivity
    linarith
  have hκN : κ * (N ^ 3 * Kw B) ≤ 1 / 4096 := by
    have : 0 ≤ (N : ℝ) ^ 3 * Kw B := by positivity
    calc κ * (N ^ 3 * Kw B) ≤ κ * (N ^ 3 * Kw B + 1) := by gcongr; linarith
      _ = 1 / 4096 := by rw [hκ]; field_simp
  refine ⟨κ, 2 ^ 14 * Kw B * Ke * Kd + N * (2 ^ 9 * N ^ 2 * Kw B * Ke), hκ0, by positivity, ?_⟩
  intro ι _ _ hcard M r _ _ q s a hD β ζ hβ hζ P h hh hs g hg hg' ε hε H hH
  have ha := hD.a0
  have hg1 : g ≤ 1 := hg'.trans (by rw [hg₀, div_le_one (by positivity)]; nlinarith)
  have hgK : g * Kw B ≤ 1 / 2 ^ 21 := by
    calc g * Kw B ≤ g₀ * (Kw B + 1) := by gcongr; linarith
      _ = 1 / 2 ^ 21 := by rw [hg₀]; field_simp
  have hLB := lattice_levelBound (M := M) (r := r) (q := q) (s := s) (a := a) (B := B) hD (f2 := fun x => a ^ 2 * β x) (f1 := fun x => a ^ 2 * ζ x)
    (fun x => by rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hβ x) (by positivity))
    (fun x => by rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hζ x) (by positivity))
  obtain ⟨cl, hcl, hG⟩ := geometry_torus (M := M)
  -- the weights
  set w : ℕ → ℝ := fun i => g * (64 * wt B i) with hw
  set ws : ℕ → ℝ := fun i => κ * (4 * (qs (Fintype.card ι) i : ℕ) * Real.sqrt (84 * Real.exp (-(1 / 3 * ((i - 1 : ℕ) : ℝ) / 2)) * 36)) *
    (1 + κ * (4 * (qs (Fintype.card ι) i : ℕ) * Real.sqrt 36)) with hws
  have hkap : ∀ i, 0 ≤ kap (1 / 48) i := fun i => zero_le_one.trans (one_le_kap (by norm_num) i)
  have hwt := wt_nonneg B
  have hws' : ∀ (_t : ι) i, ws i ≤ κ * (2 * N ^ 2) * wt B i := fun t i => by
    have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨t⟩
    have h2 := ws_le B hκ0.le hκ1 h1 i
    rw [hcard] at h2
    rw [hws]; simp only []; rw [hcard]; exact h2
  have hws0 : ∀ i, 0 ≤ ws i := fun i => by rw [hws]; positivity
  have hs1 : ∀ (y : Site M) (K : ℕ), ∑ k, ∑ i ∈ Icc 1 K, (if dsq y k ≤ i + 1 then 4 * w i * kap (1 / 48) i else 0) ≤ 1 / 128 := by
    intro y K
    rw [sum_comm]
    calc ∑ i ∈ Icc 1 K, ∑ k, (if dsq y k ≤ i + 1 then 4 * w i * kap (1 / 48) i else 0)
        ≤ ∑ i ∈ Icc 1 K, 9216 * g * ((ce i : ℝ) * (wt B i * Real.exp (i / 24))) := by
          refine sum_le_sum fun i _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have h1 : ((univ.filter fun k => dsq y k ≤ i + 1).card : ℝ) ≤ 9 * ce i := by
            have h2 := card_dsq_le y (i + 1)
            have h3 : (2 * (i + 1) + 1) ^ 2 ≤ 9 * ce i := by
              calc (2 * (i + 1) + 1) ^ 2 ≤ (3 * (2 * i + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                _ = 9 * ce i := by unfold ce; ring
            exact_mod_cast h2.trans h3
          have h4 := wt_kap_le B i
          have h5 := hwt i
          have h6 := hkap i
          calc ((univ.filter fun k => dsq y k ≤ i + 1).card : ℝ) * (4 * w i * kap (1 / 48) i)
              ≤ 9 * ce i * (4 * w i * kap (1 / 48) i) := by gcongr
            _ = 2304 * g * ce i * (wt B i * kap (1 / 48) i) := by rw [hw]; ring
            _ ≤ 2304 * g * ce i * (4 * (wt B i * Real.exp (i / 24))) := by gcongr
            _ = _ := by ring
      _ = 9216 * g * ∑ i ∈ Icc 1 K, (ce i : ℝ) * (wt B i * Real.exp (i / 24)) := by rw [mul_sum]
      _ ≤ 9216 * g * Kw B := by gcongr; exact sum_le_Kw B _
      _ = 9216 * (g * Kw B) := by ring
      _ ≤ 9216 * (1 / 2 ^ 21) := by gcongr
      _ ≤ 1 / 128 := by norm_num
  have hs2' : ∀ (_t : ι) (S : Finset ℕ), ∑ i ∈ S, 4 * ws i * kap (1 / 48) i ≤ 32 * κ * N ^ 2 * Kw B := fun t S => by
    calc ∑ i ∈ S, 4 * ws i * kap (1 / 48) i ≤ ∑ i ∈ S, 32 * κ * N ^ 2 * (wt B i * Real.exp (i / 24)) := by
          refine sum_le_sum fun i _ => ?_
          have h4 := wt_kap_le B i
          have h6 := hkap i
          calc 4 * ws i * kap (1 / 48) i ≤ 4 * (κ * (2 * N ^ 2) * wt B i) * kap (1 / 48) i := by gcongr; exact hws' t i
            _ = 8 * κ * N ^ 2 * (wt B i * kap (1 / 48) i) := by ring
            _ ≤ 8 * κ * N ^ 2 * (4 * (wt B i * Real.exp (i / 24))) := by gcongr
            _ = _ := by ring
      _ = 32 * κ * N ^ 2 * ∑ i ∈ S, wt B i * Real.exp (i / 24) := by rw [mul_sum]
      _ ≤ _ := by gcongr; exact sum_wt_le B S
  have hs2 : ∀ K : ℕ, (Fintype.card ι : ℝ) * ∑ i ∈ Icc 1 K, 4 * ws i * kap (1 / 48) i ≤ 1 / 128 := fun K => by
    rcases isEmpty_or_nonempty ι with h1 | ⟨⟨t⟩⟩
    · rw [Fintype.card_eq_zero]; norm_num
    · rw [hcard]
      calc (N : ℝ) * ∑ i ∈ Icc 1 K, 4 * ws i * kap (1 / 48) i ≤ N * (32 * κ * N ^ 2 * Kw B) := by gcongr; exact hs2' t _
        _ = 32 * (κ * (N ^ 3 * Kw B)) := by ring
        _ ≤ 32 * (1 / 4096) := by gcongr
        _ = 1 / 128 := by norm_num
  have hSys := system_sources (S := ι) (P := P) (ε := ε) (κ := κ) (c := 1 / 48) (w := w) (ws := ws) hg one_le_qe (by norm_num) hcl hG dsq_comm dsq_triangle
    (fun x x' j h => amp_range hD.q0 hD.q1 x x' j h) hLB hs (src_bound hD hh hs)
    (fun t => (mul_le_of_le_one_right (norm_nonneg _) hg1).trans (hε t)) hκ0.le (fun i => by rw [hw]; unfold wt; push_cast; ring) (fun i => rfl) hs1 hs2
  rw [← hH] at hSys
  have hp1 : ∀ (z : Site M ⊕ ι) i, 1 ≤ i → 1 ≤ pcS (S := ι) (Fintype.card ι) (fun c : ℕ × ℕ => ((2 * qe c.1 : ℕ) : ℝ)) (clS cl z i) := fun z i _ => by
    cases z with
    | inl k =>
      simp only [clS, pcS, Sum.elim_inl]
      have h1 : (1 : ℝ) ≤ ((2 * qe (cl k i).1 : ℕ) : ℝ) := by have := one_le_qe (cl k i).1; exact_mod_cast (by omega : 1 ≤ 2 * qe (cl k i).1)
      linarith
    | inr t =>
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨t⟩
      simp only [clS, pcS, Sum.elim_inr]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by unfold qs; positivity : qs (Fintype.card ι) i ≠ 0)
  -- the distances from a source
  have hDt : ∀ t : ι, ∀ y k i, y ≠ k → dS dsq P y k ≤ i → dsq (psn P y) (P t) ≤ dsq (psn P k) (P t) + i + 2 := fun t y k i _ hyk => by
    have h1 := dist_le_dS (P := P) (dsq_self (M := M)) y k
    have h2 := dsq_triangle (psn P y) (psn P k) (P t)
    have h3 := rds_le y
    have h4 := rds_le k
    omega
  refine ⟨fun n => hSys.ne_zero n, fun n t => hSys.norm_RR_sub_one_le _ n, fun n s t hst => ?_, fun n n' t m hn hsq hsr => ?_⟩
  · -- the removal of the source `s`
    have hle : Function.update n (Sum.inr s) 0 ≤ n := fun z => by
      by_cases hz : z = Sum.inr s
      · subst hz; simp
      · rw [Function.update_of_ne hz]
    have h1 := hSys.total_bound hp1 (t := Sum.inr t) (D := fun z => dsq (psn P z) (P t)) (dsq_self _) (hDt t) hle
    refine h1.trans ?_
    unfold cost
    rw [← add_sum_erase _ _ (mem_univ (Sum.inr s)), sum_eq_zero (s := univ.erase (Sum.inr s)) fun z hz => by
      rw [Function.update_of_ne (ne_of_mem_erase hz)]; simp, add_zero, Function.update_self]
    have e1 : ∀ i, 64 * (wS (J := Site M) (S := ι) w ws (Sum.inr s) i * kap (1 / 48) i) * Real.exp (-(1 / 48 * (dsq (psn P (Sum.inr s)) (P t) : ℝ))) =
        16 * Real.exp (-((dsq (P s) (P t) : ℝ) / 48)) * (4 * ws i * kap (1 / 48) i) := fun i => by
      have h2 : -(1 / 48 * (dsq (psn P (Sum.inr s)) (P t) : ℝ)) = -((dsq (P s) (P t) : ℝ) / 48) := by simp only [psn, Sum.elim_inr]; ring
      rw [h2]; simp only [wS, Sum.elim_inr]; ring
    rw [sum_congr rfl fun i _ => e1 i, ← mul_sum]
    have h2 := hs2' s (Ioc 0 (n (Sum.inr s)))
    have hN1 : (1 : ℝ) ≤ N := by
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨s⟩
      rw [← hcard]; exact_mod_cast this
    have h3 : 32 * κ * (N : ℝ) ^ 2 * Kw B ≤ 1 / 128 := by
      have h4 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
      calc 32 * κ * (N : ℝ) ^ 2 * Kw B ≤ 32 * κ * (N : ℝ) ^ 3 * Kw B := by gcongr
        _ = 32 * (κ * (N ^ 3 * Kw B)) := by ring
        _ ≤ 32 * (1 / 4096) := by gcongr
        _ = 1 / 128 := by norm_num
    have hE := Real.exp_pos (-((dsq (P s) (P t) : ℝ) / 48))
    calc 16 * Real.exp (-((dsq (P s) (P t) : ℝ) / 48)) * ∑ i ∈ Ioc 0 (n (Sum.inr s)), 4 * ws i * kap (1 / 48) i
        ≤ 16 * Real.exp (-((dsq (P s) (P t) : ℝ) / 48)) * (1 / 128) := by gcongr; exact h2.trans h3
      _ ≤ _ := by linarith
  · -- labels that see a finite region only
    have h1 := hSys.total_bound hp1 (t := Sum.inr t) (D := fun z => dsq (psn P z) (P t)) (dsq_self _) (hDt t) hn
    refine h1.trans ?_
    unfold cost
    rw [Fintype.sum_sum_type]
    set E : ℝ := Real.exp (-((m : ℝ) / 96)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hsq' : ∑ k : Site M, ∑ i ∈ Ioc (n' (Sum.inl k)) (n (Sum.inl k)), 64 * (wS (J := Site M) (S := ι) w ws (Sum.inl k) i * kap (1 / 48) i) *
        Real.exp (-(1 / 48 * (dsq (psn P (Sum.inl k)) (P t) : ℝ))) ≤ 2 ^ 14 * Kw B * Ke * Kd * E := by
      have h2 : ∀ k : Site M, ∑ i ∈ Ioc (n' (Sum.inl k)) (n (Sum.inl k)), 64 * (wS (J := Site M) (S := ι) w ws (Sum.inl k) i * kap (1 / 48) i) *
          Real.exp (-(1 / 48 * (dsq (psn P (Sum.inl k)) (P t) : ℝ))) ≤ 2 ^ 14 * Kw B * Ke * E * Real.exp (-((dsq (P t) k : ℝ) / 96)) := fun k => by
        have h3 := tail_le B (n' (Sum.inl k)) (n (Sum.inl k))
        have h4 : (m : ℝ) ≤ n' (Sum.inl k) + dsq (P t) k := by rw [dsq_comm]; exact_mod_cast hsq k
        have h5 : Real.exp (-((n' (Sum.inl k) : ℝ) / 96)) * Real.exp (-((dsq (P t) k : ℝ) / 48)) ≤ E * Real.exp (-((dsq (P t) k : ℝ) / 96)) := by
          rw [hE, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
        have e1 : ∀ i, 64 * (wS (J := Site M) (S := ι) w ws (Sum.inl k) i * kap (1 / 48) i) * Real.exp (-(1 / 48 * (dsq (psn P (Sum.inl k)) (P t) : ℝ))) =
            4096 * g * Real.exp (-((dsq (P t) k : ℝ) / 48)) * (wt B i * kap (1 / 48) i) := fun i => by
          have h6 : -(1 / 48 * (dsq (psn P (Sum.inl k)) (P t) : ℝ)) = -((dsq (P t) k : ℝ) / 48) := by
            simp only [psn, Sum.elim_inl, id]; rw [dsq_comm]; ring
          rw [h6]; simp only [wS, Sum.elim_inl, hw]; ring
        rw [sum_congr rfl fun i _ => e1 i, ← mul_sum]
        calc 4096 * g * Real.exp (-((dsq (P t) k : ℝ) / 48)) * ∑ i ∈ Ioc (n' (Sum.inl k)) (n (Sum.inl k)), wt B i * kap (1 / 48) i
            ≤ 4096 * g * Real.exp (-((dsq (P t) k : ℝ) / 48)) * (4 * Kw B * Ke * Real.exp (-((n' (Sum.inl k) : ℝ) / 96))) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = g * (2 ^ 14 * Kw B * Ke * (Real.exp (-((n' (Sum.inl k) : ℝ) / 96)) * Real.exp (-((dsq (P t) k : ℝ) / 48)))) := by ring
          _ ≤ 1 * (2 ^ 14 * Kw B * Ke * (Real.exp (-((n' (Sum.inl k) : ℝ) / 96)) * Real.exp (-((dsq (P t) k : ℝ) / 48)))) :=
              mul_le_mul_of_nonneg_right hg1 (by positivity)
          _ = 2 ^ 14 * Kw B * Ke * (Real.exp (-((n' (Sum.inl k) : ℝ) / 96)) * Real.exp (-((dsq (P t) k : ℝ) / 48))) := one_mul _
          _ ≤ 2 ^ 14 * Kw B * Ke * (E * Real.exp (-((dsq (P t) k : ℝ) / 96))) := by gcongr
          _ = _ := by ring
      calc _ ≤ ∑ k : Site M, 2 ^ 14 * Kw B * Ke * E * Real.exp (-((dsq (P t) k : ℝ) / 96)) := sum_le_sum fun k _ => h2 k
        _ = 2 ^ 14 * Kw B * Ke * E * ∑ k : Site M, Real.exp (-((dsq (P t) k : ℝ) / 96)) := by rw [mul_sum]
        _ ≤ 2 ^ 14 * Kw B * Ke * E * Kd := by gcongr; exact sum_dsq_le _
        _ = _ := by ring
    have hsr' : ∑ s : ι, ∑ i ∈ Ioc (n' (Sum.inr s)) (n (Sum.inr s)), 64 * (wS (J := Site M) (S := ι) w ws (Sum.inr s) i * kap (1 / 48) i) *
        Real.exp (-(1 / 48 * (dsq (psn P (Sum.inr s)) (P t) : ℝ))) ≤ N * (2 ^ 9 * N ^ 2 * Kw B * Ke) * E := by
      have h2 : ∀ s : ι, ∑ i ∈ Ioc (n' (Sum.inr s)) (n (Sum.inr s)), 64 * (wS (J := Site M) (S := ι) w ws (Sum.inr s) i * kap (1 / 48) i) *
          Real.exp (-(1 / 48 * (dsq (psn P (Sum.inr s)) (P t) : ℝ))) ≤ 2 ^ 9 * N ^ 2 * Kw B * Ke * E := fun s => by
        have h3 := tail_le B (n' (Sum.inr s)) (n (Sum.inr s))
        have h4 : (m : ℝ) ≤ n' (Sum.inr s) := by exact_mod_cast hsr s
        have h5 : Real.exp (-((n' (Sum.inr s) : ℝ) / 96)) ≤ E := Real.exp_le_exp.2 (by linarith)
        have e1 : ∀ i ∈ Ioc (n' (Sum.inr s)) (n (Sum.inr s)), 64 * (wS (J := Site M) (S := ι) w ws (Sum.inr s) i * kap (1 / 48) i) *
            Real.exp (-(1 / 48 * (dsq (psn P (Sum.inr s)) (P t) : ℝ))) ≤ 128 * N ^ 2 * (wt B i * kap (1 / 48) i) := fun i _ => by
          have h6 : Real.exp (-(1 / 48 * (dsq (psn P (Sum.inr s)) (P t) : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by
            have : (0 : ℝ) ≤ (dsq (psn P (Sum.inr s)) (P t) : ℝ) := Nat.cast_nonneg _
            linarith)
          have h7 := hws' s i
          have h8 := hkap i
          have h9 := hwt i
          have h10 := hws0 i
          simp only [wS, Sum.elim_inr]
          calc 64 * (ws i * kap (1 / 48) i) * Real.exp (-(1 / 48 * (dsq (psn P (Sum.inr s)) (P t) : ℝ))) ≤ 64 * (ws i * kap (1 / 48) i) * 1 := by gcongr
            _ ≤ 64 * (1 * (2 * N ^ 2) * wt B i * kap (1 / 48) i) * 1 := by gcongr; exact h7.trans (by gcongr)
            _ = _ := by ring
        refine (sum_le_sum e1).trans ?_
        rw [← mul_sum]
        calc 128 * (N : ℝ) ^ 2 * ∑ i ∈ Ioc (n' (Sum.inr s)) (n (Sum.inr s)), wt B i * kap (1 / 48) i
            ≤ 128 * (N : ℝ) ^ 2 * (4 * Kw B * Ke * E) := by gcongr; exact h3.trans (by gcongr)
          _ = _ := by ring
      calc _ ≤ ∑ _s : ι, 2 ^ 9 * N ^ 2 * Kw B * Ke * E := sum_le_sum fun s _ => h2 s
        _ = _ := by rw [sum_const, card_univ, hcard, nsmul_eq_mul]; ring
    calc _ ≤ 2 ^ 14 * Kw B * Ke * Kd * E + N * (2 ^ 9 * N ^ 2 * Kw B * Ke) * E := add_le_add hsq' hsr'
      _ = _ := by ring

end Lattice

end ClusterExpansion

end Part4

section Part5

/-!
## Two tori with the same sources

The labels `nW` are those of the block `(0, 0)` of `l × l` squares, `l` for the sources, and zero for all other squares. With these
labels the expectation of the squares and the sources depends on the fields in the block only, and it is the same on all tori with at
least `2 l` squares per side (`PP_window_eq`). The labels satisfy the hypothesis of the last bound in `lattice_sources` with
`m = l₀ - 1 - d (P t, z₀)`, where `z₀ = (l₀, l₀)` is the center of the block, `l = 2 l₀` (`window_label`).
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ClusterExpansion

section Window

variable {M r l : ℕ} [NeZero M] [NeZero r] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The labels of the window. -/
def nW (M l : ℕ) [NeZero M] : Site M ⊕ ι → ℕ := Sum.elim (fun k => if cls l k = (0, 0) then lbl l k else 0) fun _ => l

lemma nW_le (hl : 1 ≤ l) (hM : 2 * l ≤ M) : (nW M l : Site M ⊕ ι → ℕ) ≤ fun _ => M := fun z => by
  cases z with
  | inl k =>
    simp only [nW, Sum.elim_inl]
    have := lbl_lt hl k
    split_ifs <;> omega
  | inr t => simp only [nW, Sum.elim_inr]; omega

/-- The fields at the points of the window: with the labels of the squares and with the label `l`. -/
def nU (l r : ℕ) (u : (Fin (l * r) × Fin (l * r)) × Bool) : ℕ := if u.2 then l else nu l r u.1

/-- The covariances in the window do not depend on the torus. -/
lemma gram_window {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hl : 1 ≤ l) (hM : 2 * l ≤ M) (u u' : (Fin (l * r) × Fin (l * r)) × Bool) :
    ∑ t, cut (amp q r M) levT (nU l r u) (pt M l r (0, 0) u.1) t * cut (amp q r M) levT (nU l r u') (pt M l r (0, 0) u'.1) t =
      ∑ j ∈ range (min (nU l r u) (nU l r u')), lc q r j ((u.1.1 : ℤ) - u'.1.1, (u.1.2 : ℤ) - u'.1.2) := by
  have hn : ∀ u : (Fin (l * r) × Fin (l * r)) × Bool, nU l r u ≤ l := fun u => by
    have := nu_lt hl u.1
    unfold nU; split_ifs <;> omega
  have h1 := hn u
  have hM' : l * r + l * r ≤ M * r := by
    calc l * r + l * r = 2 * l * r := by ring
      _ ≤ M * r := Nat.mul_le_mul_right r hM
  have a1 := u.1.1.2
  have a2 := u'.1.1.2
  have a3 := u.1.2.2
  have a4 := u'.1.2.2
  refine cut_cov (z := ((u.1.1 : ℤ) - u'.1.1, (u.1.2 : ℤ) - u'.1.2)) (l := l) hq0 hq1 (by omega) (by omega) ?_ ?_ ?_ ?_
  · simp only [pt]; push_cast; ring
  · simp only [pt]; push_cast; ring
  · simp only []; omega
  · simp only []; omega

/-- The expectation with the labels of the window as an expectation of a function of the fields in the window. -/
lemma PP_window {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hl : 1 ≤ l) (hM : 2 * l ≤ M) (f3 f2 f1 g : ℝ) (ε : ι → ℂ) {h : ι → Site (M * r) → ℝ}
    (hs : ∀ t x, h t x ≠ 0 → cls l (sqr x) = (0, 0)) :
    PP (HS (amp q r M) levT sqr (fun _ => f3) (fun _ => f2) (fun _ => f1) g h ε) (gam (Fin M × Site (M * r))) (nW M l) =
      ∫ φ : (Fin (l * r) × Fin (l * r)) × Bool → ℝ,
        Complex.exp (Complex.I * ((-(g * ∑ u, (f3 * (φ (u, false) ^ 3 - 3 * Gb l r q u u * φ (u, false)) +
          f2 * (φ (u, false) ^ 2 - Gb l r q u u) + f1 * φ (u, false))) : ℝ) : ℂ)) *
        ∏ t, (1 + ε t * (-(Complex.I * g) * ((∑ u, h t (pt M l r (0, 0) u) * φ (u, true) : ℝ) : ℂ)))
      ∂((gam (Fin M × Site (M * r))).map fun ξ u => ∑ t, cut (amp q r M) levT (nU l r u) (pt M l r (0, 0) u.1) t * ξ t) := by
  have hm : Measurable fun (ξ : Fin M × Site (M * r) → ℝ) (u : (Fin (l * r) × Fin (l * r)) × Bool) =>
      ∑ t, cut (amp q r M) levT (nU l r u) (pt M l r (0, 0) u.1) t * ξ t := by fun_prop
  have hb : 0 < M / l := Nat.div_pos (by omega) hl
  rw [integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), PP]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [Fintype.prod_sum_type]
  congr 1
  · -- the squares
    have h1 := prod_block_eq hq0 hq1 hl hM f3 f2 f1 g (b := (0, 0)) hb hb ξ
    have h2 : ∀ u, nU l r (u, false) = nu l r u := fun u => rfl
    simp only [h2]
    rw [← h1, ← prod_filter_mul_prod_filter_not univ (fun k : Site M => cls l k = (0, 0))]
    have h3 : ∏ k ∈ univ.filter (fun k : Site M => ¬ cls l k = (0, 0)), HS (amp q r M) levT sqr (fun _ => f3) (fun _ => f2) (fun _ => f1) g h ε
        (Sum.inl k) (nW M l (Sum.inl k)) ξ = 1 := prod_eq_one fun k hk => by
      have h4 : nW (ι := ι) M l (Sum.inl k) = 0 := by simp only [nW, Sum.elim_inl]; rw [ite_eq_right (mem_filter.1 hk).2]
      rw [h4, HS_zero]
    rw [h3, mul_one]
    refine prod_congr rfl fun k hk => ?_
    have h4 : nW (ι := ι) M l (Sum.inl k) = lbl l k := by simp only [nW, Sum.elim_inl]; rw [ite_eq_left (mem_filter.1 hk).2]
    rw [h4]
    rfl
  · -- the sources
    refine prod_congr rfl fun t _ => ?_
    have h1 : lin1 (amp q r M) levT (h t) l ξ = ∑ u, h t (pt M l r (0, 0) u) * ∑ τ, cut (amp q r M) levT l (pt M l r (0, 0) u) τ * ξ τ := by
      unfold lin1
      rw [← sum_block hl hb hb (b := (0, 0)) fun x => h t x * ∑ τ, cut (amp q r M) levT l x τ * ξ τ, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : h t x = 0
      · rw [hx, zero_mul, zero_mul, ite_self]
      · rw [ite_eq_left (hs t x hx)]; rfl
    have h2 : nW (ι := ι) M l (Sum.inr t) = l := rfl
    rw [h2]
    simp only [HS]
    rw [h1]
    rfl

/-- **The expectation with the labels of the window is the same on all tori** with at least `2 l` squares per side. -/
theorem PP_window_eq {M' : ℕ} [NeZero M'] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hl : 1 ≤ l) (hM : 2 * l ≤ M) (hM' : 2 * l ≤ M') (f3 f2 f1 g : ℝ)
    (ε : ι → ℂ) {h : ι → Site (M * r) → ℝ} {h' : ι → Site (M' * r) → ℝ} (hs : ∀ t x, h t x ≠ 0 → cls l (sqr x) = (0, 0))
    (hs' : ∀ t x, h' t x ≠ 0 → cls l (sqr x) = (0, 0)) (hh : ∀ t u, h t (pt M l r (0, 0) u) = h' t (pt M' l r (0, 0) u)) :
    PP (HS (amp q r M) levT sqr (fun _ => f3) (fun _ => f2) (fun _ => f1) g h ε) (gam (Fin M × Site (M * r))) (nW M l) =
      PP (HS (amp q r M') levT sqr (fun _ => f3) (fun _ => f2) (fun _ => f1) g h' ε) (gam (Fin M' × Site (M' * r))) (nW M' l) := by
  rw [PP_window hq0 hq1 hl hM f3 f2 f1 g ε hs, PP_window hq0 hq1 hl hM' f3 f2 f1 g ε hs',
    map_lin_eq (u := fun (u : (Fin (l * r) × Fin (l * r)) × Bool) t => cut (amp q r M) levT (nU l r u) (pt M l r (0, 0) u.1) t)
      (u' := fun (u : (Fin (l * r) × Fin (l * r)) × Bool) t => cut (amp q r M') levT (nU l r u) (pt M' l r (0, 0) u.1) t)
      fun u u' => by rw [gram_window hq0 hq1 hl hM, gram_window hq0 hq1 hl hM']]
  simp only [hh]

/-! ### The labels -/

lemma val_natCast_lt {n : ℕ} (h : n < M) : ((n : ℕ) : ZMod M).val = n := ZMod.val_natCast_of_lt h

/-- Near the center of the block the distance from its complement is large. -/
lemma dp_center {l₀ : ℕ} (hl : 1 ≤ l₀) (hM : 2 * (2 * l₀) ≤ M) {κ : ZMod M} (h : cd κ (l₀ : ZMod M) < l₀) :
    κ.val / (2 * l₀) = 0 ∧ l₀ ≤ dp (2 * l₀) κ + cd κ (l₀ : ZMod M) := by
  have hv := ZMod.val_lt κ
  have h1 : ((l₀ : ℕ) : ZMod M).val = l₀ := ZMod.val_natCast_of_lt (by omega)
  have h2 := cd_cases κ (l₀ : ZMod M)
  rw [h1] at h2
  have h3 : κ.val < 2 * l₀ ∧ l₀ ≤ min (κ.val + 1) (2 * l₀ - κ.val) + cd κ (l₀ : ZMod M) := by
    rcases h2 with h2 | h2 <;> rcases abs_cases ((κ.val : ℤ) - (l₀ : ℕ)) with ⟨a1, _⟩ | ⟨a1, _⟩ <;> omega
  have h4 : κ.val / (2 * l₀) = 0 := Nat.div_eq_of_lt h3.1
  refine ⟨h4, ?_⟩
  unfold dp
  rw [ite_eq_left (by rw [h4]; exact Nat.div_pos (by omega) (by omega)), Nat.mod_eq_of_lt h3.1]
  exact h3.2

/-- **The labels of the window** are at least `l₀ - 1` minus the distance from the center `(l₀, l₀)`. -/
lemma window_label {l₀ : ℕ} (hl : 1 ≤ l₀) (hM : 2 * (2 * l₀) ≤ M) (k : Site M) :
    l₀ ≤ nW (ι := ι) M (2 * l₀) (Sum.inl k) + dsq k ((l₀ : ZMod M), (l₀ : ZMod M)) + 1 := by
  by_cases h : dsq k ((l₀ : ZMod M), (l₀ : ZMod M)) < l₀
  · have h1 : cd k.1 (l₀ : ZMod M) < l₀ := lt_of_le_of_lt (le_max_left _ _) h
    have h2 : cd k.2 (l₀ : ZMod M) < l₀ := lt_of_le_of_lt (le_max_right _ _) h
    obtain ⟨a1, a2⟩ := dp_center hl hM h1
    obtain ⟨b1, b2⟩ := dp_center hl hM h2
    have h3 : cls (2 * l₀) k = (0, 0) := Prod.ext a1 b1
    simp only [nW, Sum.elim_inl]
    rw [ite_eq_left h3]
    unfold lbl
    simp only [dsq] at *
    omega
  · omega

end Window

end ClusterExpansion

end Part5
