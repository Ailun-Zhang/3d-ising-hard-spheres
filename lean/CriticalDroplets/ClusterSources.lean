import CriticalDroplets.ClusterCopies
import CriticalDroplets.WeakCouplingTheorem
import CriticalDroplets.TorusHalfPlane

/-!
# Cluster expansion, 9: statement (c) of Proposition 4

The derivatives `∂ᴺ/∂ε_1 ⋯ ∂ε_N log Z_L[ζ + ∑ ε_i f_i]` at `ε = 0`, Eq. (4.12). `mixed_log_congr` and `mixed_log_exp_eq`: `exp (ε X)` may be replaced by `1 + ε X`. `TL_bounds`: the truncated functions on the lattice are
bounded, decay exponentially, and are almost the same on two tori. `tendsto_TL`: the limit of the lattice. `sources_decay`, `sources_conv`: statement (c). `weak_coupling_abc`: Proposition 4 (a), (b), (c) without premises, with
one `g₀`.
-/

section Part1

/-!
## Mixed derivatives of logarithms

`mixed l H 0` is the derivative of `H` at zero with respect to the variables in the list `l`.

* `mixed_mul_zero`: the functions whose derivatives vanish for all sublists of `l` form an ideal;
* `mixed_log_congr`: if two functions have the same derivatives for all sublists of `l`, so have their logarithms. This allows to
  replace `exp (ε X)` by `1 + ε X`;
* `mixed_update_zero`: a function that does not depend on one of the variables in `l` has the derivative zero;
* `mixed_log_decay`: with the ratios `R ε = G ε / G (ε with ε_t = 0)` the derivative of `log G` is the one of `log R ε - log R (ε with ε_s = 0)`,
  which is small if the influence of the source `s` on the expectation of the source `t` is small;
* `mixed_log_sub_le`: the same for the difference of two functions;
* `tendsto_mixed_log`: convergence of the derivatives of logarithms.
-/

set_option linter.unusedSectionVars false

open Filter Topology Set Metric
open FalseVacuum (pd mixed srcBall isOpen_srcBall norm_mixed_le)

namespace ClusterExpansion

section Mixed

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma zero_mem_srcBall {r : ℝ} (hr : 0 < r) : (0 : ι → ℂ) ∈ srcBall r := by
  change ∑ j, ‖(0 : ι → ℂ) j‖ < r; simpa using hr

lemma analyticAt_pd {H : (ι → ℂ) → ℂ} {x : ι → ℂ} (hH : AnalyticAt ℂ H x) (j : ι) : AnalyticAt ℂ (pd j H) x := by
  have h1 := hH.fderiv
  exact (ContinuousLinearMap.analyticAt (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : ι → ℂ)) (fderiv ℂ H x)).comp h1

lemma mixed_zero (l : List ι) (x : ι → ℂ) : mixed l (fun _ => 0) x = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h1 : pd j (fun _ : ι → ℂ => (0 : ℂ)) = fun _ => 0 := by ext y; simp [pd]
    rw [mixed, h1]; exact ih

lemma mixed_add (l : List ι) : ∀ {H H' : (ι → ℂ) → ℂ} {x : ι → ℂ}, AnalyticAt ℂ H x → AnalyticAt ℂ H' x →
    mixed l (fun y => H y + H' y) x = mixed l H x + mixed l H' x := by
  induction l with
  | nil => intro H H' x _ _; rfl
  | cons j l ih =>
    intro H H' x h h'
    have h1 : pd j (fun y => H y + H' y) =ᶠ[𝓝 x] fun y => pd j H y + pd j H' y := by
      filter_upwards [h.eventually_analyticAt, h'.eventually_analyticAt] with y hy hy'
      rw [pd, fderiv_fun_add hy.differentiableAt hy'.differentiableAt]; rfl
    rw [mixed, TorusField.mixed_congr l h1, ih (analyticAt_pd h j) (analyticAt_pd h' j)]; rfl

lemma mixed_const_mul (l : List ι) (c : ℂ) : ∀ {H : (ι → ℂ) → ℂ} {x : ι → ℂ}, AnalyticAt ℂ H x →
    mixed l (fun y => c * H y) x = c * mixed l H x := by
  induction l with
  | nil => intro H x _; rfl
  | cons j l ih =>
    intro H x h
    have h1 : pd j (fun y => c * H y) =ᶠ[𝓝 x] fun y => c * pd j H y := by
      filter_upwards [h.eventually_analyticAt] with y hy
      rw [pd, fderiv_const_mul hy.differentiableAt]; rfl
    rw [mixed, TorusField.mixed_congr l h1, ih (analyticAt_pd h j)]; rfl

lemma mixed_sub (l : List ι) {H H' : (ι → ℂ) → ℂ} {x : ι → ℂ} (h : AnalyticAt ℂ H x) (h' : AnalyticAt ℂ H' x) :
    mixed l (fun y => H y - H' y) x = mixed l H x - mixed l H' x := by
  have h1 : (fun y => H y - H' y) = fun y => H y + (-1) * H' y := by ext y; ring
  have h2 : AnalyticAt ℂ (fun y => (-1) * H' y) x := analyticAt_const.mul h'
  rw [h1, mixed_add l h h2, mixed_const_mul l (-1) h']; ring

/-- **The functions whose derivatives vanish for all sublists of `l` form an ideal.** -/
theorem mixed_mul_zero (l : List ι) : ∀ {D B : (ι → ℂ) → ℂ} {x : ι → ℂ}, AnalyticAt ℂ D x → AnalyticAt ℂ B x →
    (∀ l' : List ι, l'.Sublist l → mixed l' D x = 0) → mixed l (fun y => D y * B y) x = 0 := by
  induction l with
  | nil =>
    intro D B x _ _ h
    have h1 : D x = 0 := h [] (List.Sublist.refl _)
    simp [mixed, h1]
  | cons j l ih =>
    intro D B x hD hB h
    have h1 : pd j (fun y => D y * B y) =ᶠ[𝓝 x] fun y => pd j D y * B y + D y * pd j B y := by
      filter_upwards [hD.eventually_analyticAt, hB.eventually_analyticAt] with y hy hy'
      rw [pd, fderiv_fun_mul hy.differentiableAt hy'.differentiableAt]
      simp only [pd, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    have h2 : AnalyticAt ℂ (fun y => pd j D y * B y) x := (analyticAt_pd hD j).mul hB
    have h3 : AnalyticAt ℂ (fun y => D y * pd j B y) x := hD.mul (analyticAt_pd hB j)
    rw [mixed, TorusField.mixed_congr l h1, mixed_add l h2 h3,
      ih (analyticAt_pd hD j) hB fun l' hl' => h (j :: l') (List.cons_sublist_cons.2 hl'),
      ih hD (analyticAt_pd hB j) fun l' hl' => h l' (hl'.trans (List.sublist_cons_self j l)), add_zero]

/-! ### Logarithms -/

lemma analyticAt_log_of_one {H : (ι → ℂ) → ℂ} {x : ι → ℂ} (hH : AnalyticAt ℂ H x) (h1 : H x = 1) :
    AnalyticAt ℂ (fun y => Complex.log (H y)) x := by
  refine AnalyticAt.clog hH ?_
  rw [h1]; exact Complex.one_mem_slitPlane

/-- Near one the logarithm of a product is the sum of the logarithms. -/
lemma log_mul_near {X : Type*} [TopologicalSpace X] {u v : X → ℂ} {x : X} (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (hu1 : u x = 1) (hv1 : v x = 1) : ∀ᶠ y in 𝓝 x, Complex.log (u y * v y) = Complex.log (u y) + Complex.log (v y) := by
  have harg : ∀ {w : X → ℂ}, ContinuousAt w x → w x = 1 → ∀ᶠ y in 𝓝 x, |Complex.arg (w y)| < 1 ∧ w y ≠ 0 := by
    intro w hw hw1
    have h1 : ContinuousAt (fun y => Complex.arg (w y)) x := by
      refine ContinuousAt.comp (g := Complex.arg) ?_ hw
      rw [hw1]; exact Complex.continuousAt_arg Complex.one_mem_slitPlane
    have h2 : Tendsto (fun y => |Complex.arg (w y)|) (𝓝 x) (𝓝 0) := by
      have := h1.abs
      unfold ContinuousAt at this
      simpa [hw1] using this
    have h3 : ∀ᶠ y in 𝓝 x, w y ≠ 0 := hw.eventually_ne (by rw [hw1]; exact one_ne_zero)
    exact (h2.eventually (gt_mem_nhds one_pos)).and h3
  filter_upwards [harg hu hu1, harg hv hv1] with y h1 h2
  refine Complex.log_mul h1.2 h2.2 ?_
  have a1 := abs_lt.1 h1.1
  have a2 := abs_lt.1 h2.1
  have a3 := Real.pi_gt_three
  exact ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩

/-- `log (1 + z) = z φ(z)` with an analytic function `φ`. -/
lemma exists_log_factor : ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ ∀ z, Complex.log (1 + z) = z * φ z := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => Complex.log (1 + z)) 0 := by
    refine AnalyticAt.clog (by fun_prop) ?_
    rw [add_zero]; exact Complex.one_mem_slitPlane
  obtain ⟨p, hp⟩ := h1
  refine ⟨dslope (fun z : ℂ => Complex.log (1 + z)) 0, ⟨_, hp.dslope_fslope⟩, fun z => ?_⟩
  have h2 := sub_smul_dslope (fun z : ℂ => Complex.log (1 + z)) 0 z
  simp only [sub_zero, smul_eq_mul, add_zero, Complex.log_one] at h2
  exact h2.symm

/-- **Equal derivatives for all sublists give equal derivatives of the logarithms.** -/
theorem mixed_log_congr (l : List ι) {H H' : (ι → ℂ) → ℂ} {x : ι → ℂ} (hH : AnalyticAt ℂ H x) (hH' : AnalyticAt ℂ H' x) (h1 : H x = 1)
    (h1' : H' x = 1) (h : ∀ l' : List ι, l'.Sublist l → mixed l' H x = mixed l' H' x) :
    mixed l (fun y => Complex.log (H y)) x = mixed l (fun y => Complex.log (H' y)) x := by
  obtain ⟨φ, hφ, hlog⟩ := exists_log_factor
  have hne : H' x ≠ 0 := by rw [h1']; exact one_ne_zero
  have hq : AnalyticAt ℂ (fun y => (H y - H' y) / H' y) x := (hH.sub hH').div hH' hne
  -- the factor
  set B : (ι → ℂ) → ℂ := fun y => (H' y)⁻¹ * φ ((H y - H' y) / H' y) with hB
  have hBa : AnalyticAt ℂ B x := by
    refine (hH'.inv hne).mul (AnalyticAt.comp (g := φ) ?_ hq)
    rw [h1, h1', sub_self, zero_div]; exact hφ
  have e1 : (fun y => Complex.log (H y)) =ᶠ[𝓝 x] fun y => (H y - H' y) * B y + Complex.log (H' y) := by
    have hu : ContinuousAt (fun y => H y / H' y) x := hH.continuousAt.div hH'.continuousAt hne
    filter_upwards [log_mul_near hu hH'.continuousAt (by rw [h1, h1', div_one]) h1', hH'.continuousAt.eventually_ne hne] with y hy hy0
    rw [div_mul_cancel₀ _ hy0] at hy
    rw [hy]
    congr 1
    have h2 : H y / H' y = 1 + (H y - H' y) / H' y := by field_simp; ring
    rw [h2, hlog, hB]
    ring
  have hD : AnalyticAt ℂ (fun y => H y - H' y) x := hH.sub hH'
  have hDB : AnalyticAt ℂ (fun y => (H y - H' y) * B y) x := hD.mul hBa
  rw [TorusField.mixed_congr l e1, mixed_add l hDB (analyticAt_log_of_one hH' h1'),
    mixed_mul_zero l hD hBa fun l' hl' => ?_, zero_add]
  have h2 := mixed_sub l' hH hH'
  rw [h l' hl', sub_self] at h2
  exact h2

/-! ### Functions that do not depend on one variable -/

/-- The projection that sets the variable `j` to zero. -/
noncomputable def proj0 (j : ι) : (ι → ℂ) →L[ℂ] ι → ℂ :=
  ContinuousLinearMap.pi fun i => if i = j then 0 else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i

lemma proj0_apply (j : ι) (ε : ι → ℂ) : proj0 j ε = Function.update ε j 0 := by
  ext i
  by_cases h : i = j
  · subst h; simp [proj0]
  · simp [proj0, h, Function.update_of_ne h]

/-- **A function that does not depend on the variable `j` has the derivative zero** if `j` is in the list. -/
theorem mixed_update_zero (l : List ι) {j : ι} : ∀ {V : (ι → ℂ) → ℂ}, j ∈ l → AnalyticAt ℂ V 0 →
    mixed l (fun ε => V (Function.update ε j 0)) 0 = 0 := by
  induction l with
  | nil => intro V hj; simp at hj
  | cons i l ih =>
    intro V hj hV
    have hc : Tendsto (proj0 j : (ι → ℂ) → ι → ℂ) (𝓝 0) (𝓝 0) := by
      have := (proj0 j : (ι → ℂ) →L[ℂ] ι → ℂ).continuous.tendsto 0
      rwa [map_zero] at this
    have h1 : pd i (fun ε => V (Function.update ε j 0)) =ᶠ[𝓝 0] fun ε => if i = j then 0 else pd i V (Function.update ε j 0) := by
      filter_upwards [hc.eventually hV.eventually_analyticAt] with ε hε
      have h2 : (fun ε => V (Function.update ε j 0)) = V ∘ (proj0 j : (ι → ℂ) → ι → ℂ) := by ext ε; simp [proj0_apply]
      rw [pd, h2, fderiv_comp ε hε.differentiableAt (proj0 j).differentiableAt, ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
        proj0_apply, proj0_apply]
      split_ifs with hij
      · subst hij
        have h3 : Function.update (Pi.single i (1 : ℂ) : ι → ℂ) i 0 = 0 := by
          ext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
        rw [h3, map_zero]
      · have h3 : Function.update (Pi.single i (1 : ℂ) : ι → ℂ) j 0 = Pi.single i 1 := by
          ext k
          by_cases hk : k = j
          · subst hk; simp [Pi.single_eq_of_ne (Ne.symm hij)]
          · simp [Function.update_of_ne hk]
        rw [h3]; rfl
    rw [mixed, TorusField.mixed_congr l h1]
    by_cases hij : i = j
    · simp only [hij, ite_true]; exact mixed_zero l 0
    · simp only [hij, ite_false]
      refine ih ?_ (analyticAt_pd hV i)
      rcases List.mem_cons.1 hj with h2 | h2
      · exact absurd h2.symm hij
      · exact h2

lemma update_mem_srcBall {κ : ℝ} {ε : ι → ℂ} (hε : ε ∈ srcBall κ) (j : ι) : Function.update ε j 0 ∈ srcBall κ := by
  have h1 : ∑ i, ‖ε i‖ < κ := hε
  change ∑ i, ‖Function.update ε j 0 i‖ < κ
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) h1
  by_cases h : i = j
  · subst h; simp
  · rw [Function.update_of_ne h]

/-- The logarithm near one. -/
lemma norm_log_sub_log_le {z w : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) (hw : ‖w - 1‖ ≤ 1 / 2) : ‖Complex.log z - Complex.log w‖ ≤ 2 * ‖z - w‖ := by
  have hre : ∀ u : ℂ, u ∈ closedBall (1 : ℂ) (1 / 2) → 1 / 2 ≤ u.re := fun u hu => by
    have h1 : ‖u - 1‖ ≤ 1 / 2 := by rwa [mem_closedBall_iff_norm] at hu
    have h2 := (Complex.abs_re_le_norm (u - 1)).trans h1
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith [(abs_le.1 h2).1]
  refine Convex.norm_image_sub_le_of_norm_deriv_le (f := Complex.log) (s := closedBall (1 : ℂ) (1 / 2)) (fun u hu => ?_) (fun u hu => ?_)
    (convex_closedBall _ _) (by rwa [mem_closedBall_iff_norm]) (by rwa [mem_closedBall_iff_norm])
  · exact Complex.differentiableAt_log (Or.inl (by linarith [hre u hu]))
  · have h1 := hre u hu
    have h2 : HasDerivAt Complex.log u⁻¹ u := Complex.hasDerivAt_log (Or.inl (by linarith))
    rw [h2.deriv, norm_inv]
    have h3 : 1 / 2 ≤ ‖u‖ := h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm u))
    calc ‖u‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
      _ = 2 := by norm_num

/-- The ratio of the values with and without the source `t`. -/
noncomputable def Rt (G : (ι → ℂ) → ℂ) (t : ι) (ε : ι → ℂ) : ℂ := G ε / G (Function.update ε t 0)

/-- The hypotheses on a function of the sources: analytic without zeros, and the ratios are close to one. -/
structure RatioBound (G : (ι → ℂ) → ℂ) (t : ι) (κ : ℝ) : Prop where
  pos : 0 < κ
  analytic : AnalyticOnNhd ℂ G (srcBall κ)
  ne_zero : ∀ ε ∈ srcBall κ, G ε ≠ 0
  near_one : ∀ ε ∈ srcBall κ, ‖Rt G t ε - 1‖ ≤ 1 / 2

namespace RatioBound

variable {G : (ι → ℂ) → ℂ} {t : ι} {κ : ℝ}

lemma analytic_update (h : RatioBound G t κ) (j : ι) : AnalyticOnNhd ℂ (fun ε => G (Function.update ε j 0)) (srcBall κ) := fun ε hε => by
  have h1 : (fun ε => G (Function.update ε j 0)) = G ∘ (proj0 j : (ι → ℂ) → ι → ℂ) := by ext ε; simp [proj0_apply]
  rw [h1]
  refine AnalyticAt.comp ?_ ((proj0 j).analyticAt ε)
  rw [proj0_apply]; exact h.analytic _ (update_mem_srcBall hε j)

lemma analytic_R (h : RatioBound G t κ) : AnalyticOnNhd ℂ (Rt G t) (srcBall κ) := fun ε hε =>
  (h.analytic ε hε).div (h.analytic_update t ε hε) (h.ne_zero _ (update_mem_srcBall hε t))

lemma slit (h : RatioBound G t κ) {ε : ι → ℂ} (hε : ε ∈ srcBall κ) : Rt G t ε ∈ Complex.slitPlane := by
  have h1 := (Complex.abs_re_le_norm (Rt G t ε - 1)).trans (h.near_one ε hε)
  rw [Complex.sub_re, Complex.one_re] at h1
  exact Or.inl (by linarith [(abs_le.1 h1).1])

lemma analytic_logR (h : RatioBound G t κ) : AnalyticOnNhd ℂ (fun ε => Complex.log (Rt G t ε)) (srcBall κ) := fun ε hε =>
  (h.analytic_R ε hε).clog (h.slit hε)

lemma analytic_logR_update (h : RatioBound G t κ) (s : ι) :
    AnalyticOnNhd ℂ (fun ε => Complex.log (Rt G t (Function.update ε s 0))) (srcBall κ) := fun ε hε => by
  have h1 : (fun ε => Complex.log (Rt G t (Function.update ε s 0))) = (fun ε => Complex.log (Rt G t ε)) ∘ (proj0 s : (ι → ℂ) → ι → ℂ) := by
    ext ε; simp [proj0_apply]
  rw [h1]
  refine AnalyticAt.comp ?_ ((proj0 s).analyticAt ε)
  rw [proj0_apply]; exact h.analytic_logR _ (update_mem_srcBall hε s)

/-- The logarithm of `G` and the logarithm of the ratio have the same derivative. -/
lemma mixed_log_eq (h : RatioBound G t κ) {l : List ι} (ht : t ∈ l) :
    mixed l (fun ε => Complex.log (G ε / G 0)) 0 = mixed l (fun ε => Complex.log (Rt G t ε)) 0 := by
  have h0 : (0 : ι → ℂ) ∈ srcBall κ := zero_mem_srcBall h.pos
  have hG0 : G 0 ≠ 0 := h.ne_zero 0 h0
  have hu0 : Function.update (0 : ι → ℂ) t 0 = 0 := by ext i; by_cases hi : i = t <;> simp [hi]
  have hR0 : Rt G t 0 = 1 := by rw [Rt, hu0, div_self hG0]
  have hV : AnalyticAt ℂ (fun ε => Complex.log (G ε / G 0)) 0 :=
    analyticAt_log_of_one ((h.analytic 0 h0).div analyticAt_const hG0) (div_self hG0)
  have hU : AnalyticAt ℂ (fun ε => Complex.log (G (Function.update ε t 0) / G 0)) 0 :=
    analyticAt_log_of_one ((h.analytic_update t 0 h0).div analyticAt_const hG0) (by rw [hu0, div_self hG0])
  have e1 : (fun ε => Complex.log (G ε / G 0)) =ᶠ[𝓝 0] fun ε => Complex.log (Rt G t ε) + Complex.log (G (Function.update ε t 0) / G 0) := by
    filter_upwards [log_mul_near (h.analytic_R 0 h0).continuousAt ((h.analytic_update t 0 h0).div analyticAt_const hG0).continuousAt hR0
      (by simp only [Pi.div_apply, hu0]; exact div_self hG0), (isOpen_srcBall κ).mem_nhds h0] with ε hε hε'
    simp only [Pi.div_apply] at hε
    rw [← hε, Rt]
    congr 1
    have := h.ne_zero _ (update_mem_srcBall hε' t)
    field_simp
  rw [TorusField.mixed_congr l e1, mixed_add l (h.analytic_logR 0 h0) hU,
    mixed_update_zero l (V := fun ε => Complex.log (G ε / G 0)) ht hV, add_zero]

/-- The bound of a derivative at zero. -/
lemma norm_mixed_zero_le {H : (ι → ℂ) → ℂ} {κ M : ℝ} (hκ : 0 < κ) (hH : AnalyticOnNhd ℂ H (srcBall κ)) (hM : ∀ ε ∈ srcBall κ, ‖H ε‖ ≤ M)
    (l : List ι) : ‖mixed l H 0‖ ≤ M * ((l.length + 1) / κ) ^ l.length := by
  have hd : 0 < κ / (l.length + 1) := by positivity
  have h1 := norm_mixed_le l hd hH hM 0 (by
    have h2 : κ - l.length * (κ / (l.length + 1)) = κ / (l.length + 1) := by field_simp; ring
    rw [h2]; exact zero_mem_srcBall hd)
  refine h1.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← inv_pow, inv_div]

/-- **The derivative of the logarithm is small if the source `s` has a small influence on the ratio of the source `t`.** -/
theorem mixed_log_decay (h : RatioBound G t κ) {l : List ι} (ht : t ∈ l) {s : ι} (hs : s ∈ l) {δ : ℝ}
    (hδ : ∀ ε ∈ srcBall κ, ‖Rt G t ε - Rt G t (Function.update ε s 0)‖ ≤ δ) :
    ‖mixed l (fun ε => Complex.log (G ε / G 0)) 0‖ ≤ 2 * δ * ((l.length + 1) / κ) ^ l.length := by
  have h0 : (0 : ι → ℂ) ∈ srcBall κ := zero_mem_srcBall h.pos
  have e1 : mixed l (fun ε => Complex.log (Rt G t ε)) 0 =
      mixed l (fun ε => Complex.log (Rt G t ε) - Complex.log (Rt G t (Function.update ε s 0))) 0 := by
    rw [mixed_sub l (h.analytic_logR 0 h0) (h.analytic_logR_update s 0 h0),
      mixed_update_zero l (V := fun ε => Complex.log (Rt G t ε)) hs (h.analytic_logR 0 h0), sub_zero]
  rw [h.mixed_log_eq ht, e1]
  refine norm_mixed_zero_le h.pos ((h.analytic_logR).sub (h.analytic_logR_update s)) (fun ε hε => ?_) l
  refine (norm_log_sub_log_le (h.near_one ε hε) (h.near_one _ (update_mem_srcBall hε s))).trans ?_
  have := hδ ε hε
  linarith

/-- The derivative of the logarithm is bounded. -/
theorem mixed_log_bounded (h : RatioBound G t κ) {l : List ι} (ht : t ∈ l) :
    ‖mixed l (fun ε => Complex.log (G ε / G 0)) 0‖ ≤ ((l.length + 1) / κ) ^ l.length := by
  rw [h.mixed_log_eq ht]
  have h1 := norm_mixed_zero_le (M := 1) h.pos h.analytic_logR (fun ε hε => by
    have h2 := norm_log_sub_log_le (h.near_one ε hε) (w := 1) (by norm_num)
    rw [Complex.log_one, sub_zero] at h2
    linarith [h.near_one ε hε]) l
  rwa [one_mul] at h1

/-- **The difference of the derivatives of two logarithms.** -/
theorem mixed_log_sub_le {G' : (ι → ℂ) → ℂ} (h : RatioBound G t κ) (h' : RatioBound G' t κ) {l : List ι} (ht : t ∈ l) {δ : ℝ}
    (hδ : ∀ ε ∈ srcBall κ, ‖Rt G t ε - Rt G' t ε‖ ≤ δ) :
    ‖mixed l (fun ε => Complex.log (G ε / G 0)) 0 - mixed l (fun ε => Complex.log (G' ε / G' 0)) 0‖ ≤
      2 * δ * ((l.length + 1) / κ) ^ l.length := by
  have h0 : (0 : ι → ℂ) ∈ srcBall κ := zero_mem_srcBall h.pos
  rw [h.mixed_log_eq ht, h'.mixed_log_eq ht, ← mixed_sub l (h.analytic_logR 0 h0) (h'.analytic_logR 0 h0)]
  refine norm_mixed_zero_le h.pos (h.analytic_logR.sub h'.analytic_logR) (fun ε hε => ?_) l
  refine (norm_log_sub_log_le (h.near_one ε hε) (h'.near_one ε hε)).trans ?_
  have := hδ ε hε
  linarith

end RatioBound

/-! ### Convergence -/

/-- A bounded analytic function changes little near zero (lemma of Schwarz). -/
lemma norm_sub_zero_le {H : (ι → ℂ) → ℂ} {B : ℝ} (hH : AnalyticOnNhd ℂ H (srcBall 1)) (hB : ∀ ε ∈ srcBall 1, ‖H ε‖ ≤ B) {ε : ι → ℂ}
    (hε : ε ∈ srcBall 1) : ‖H ε - H 0‖ ≤ 4 * B * ∑ j, ‖ε j‖ := by
  set S := ∑ j, ‖ε j‖ with hS
  have hS1 : S < 1 := hε
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (zero_mem_srcBall one_pos))
  rcases hS0.eq_or_lt with h0 | h0
  · have h1 : ε = 0 := by
      ext j
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg (ε j)).1 (hS ▸ h0.symm) j (Finset.mem_univ j)
      exact norm_eq_zero.1 h2
    rw [h1, sub_self, norm_zero]; positivity
  -- the function on the complex line through `ε`
  have hmem : ∀ t ∈ ball (0 : ℂ) S⁻¹, t • ε ∈ srcBall 1 := fun t ht => by
    refine FalseVacuum.smul_mem_srcBall ?_
    rw [mem_ball_zero_iff] at ht
    calc ‖t‖ * ∑ j, ‖ε j‖ < S⁻¹ * S := by rw [← hS]; exact mul_lt_mul_of_pos_right ht h0
      _ = 1 := inv_mul_cancel₀ h0.ne'
  have hd : DifferentiableOn ℂ (fun t : ℂ => H (t • ε)) (ball 0 S⁻¹) := fun t ht =>
    ((hH _ (hmem t ht)).differentiableAt.comp t (differentiableAt_id.smul_const ε)).differentiableWithinAt
  have hmaps : MapsTo (fun t : ℂ => H (t • ε)) (ball 0 S⁻¹) (closedBall ((fun t : ℂ => H (t • ε)) 0) (2 * B)) := fun t ht => by
    rw [mem_closedBall_iff_norm]
    beta_reduce
    rw [zero_smul]
    calc ‖H (t • ε) - H 0‖ ≤ ‖H (t • ε)‖ + ‖H 0‖ := norm_sub_le _ _
      _ ≤ 2 * B := by linarith [hB _ (hmem t ht), hB 0 (zero_mem_srcBall one_pos)]
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) S⁻¹ := by
    rw [mem_ball_zero_iff, norm_one]; exact (one_lt_inv₀ h0).2 hS1
  have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps h1
  rw [dist_eq_norm, dist_eq_norm, one_smul, zero_smul, sub_zero, norm_one, mul_one, div_inv_eq_mul] at h2
  refine h2.trans ?_
  have h3 : 0 ≤ B * S := by positivity
  linarith

/-- **The derivatives of the logarithms converge** if the functions converge pointwise, are uniformly bounded, and their values at zero are
bounded away from zero. -/
theorem tendsto_mixed_log {α : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot] {Hi : α → (ι → ℂ) → ℂ} {H : (ι → ℂ) → ℂ} {B b : ℝ}
    (hb : 0 < b) (hHi : ∀ᶠ i in l, AnalyticOnNhd ℂ (Hi i) (srcBall 1)) (hH : AnalyticOnNhd ℂ H (srcBall 1))
    (hB : ∀ᶠ i in l, ∀ ε ∈ srcBall 1, ‖Hi i ε‖ ≤ B) (h0 : ∀ᶠ i in l, b ≤ ‖Hi i 0‖)
    (h : ∀ ε ∈ srcBall 1, Tendsto (fun i => Hi i ε) l (𝓝 (H ε))) (L : List ι) :
    Tendsto (fun i => mixed L (fun ε => Complex.log (Hi i ε / Hi i 0)) 0) l (𝓝 (mixed L (fun ε => Complex.log (H ε / H 0)) 0)) := by
  have hz : (0 : ι → ℂ) ∈ srcBall 1 := zero_mem_srcBall one_pos
  have hB' : ∀ ε ∈ srcBall 1, ‖H ε‖ ≤ B := fun ε hε => le_of_tendsto (h ε hε).norm (hB.mono fun i hi => hi ε hε)
  have h0' : b ≤ ‖H 0‖ := ge_of_tendsto (h 0 hz).norm h0
  have hB0 : 0 < B := lt_of_lt_of_le hb (h0'.trans (hB' 0 hz))
  set ρ : ℝ := min 1 (b / (8 * B)) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  have hsub : (srcBall ρ : Set (ι → ℂ)) ⊆ srcBall 1 := fun x hx => by
    have h1 : ∑ i, ‖x i‖ < ρ := hx
    change ∑ i, ‖x i‖ < 1
    exact h1.trans_le (min_le_left _ _)
  -- near zero the ratio is close to one
  have key : ∀ {G : (ι → ℂ) → ℂ}, AnalyticOnNhd ℂ G (srcBall 1) → (∀ ε ∈ srcBall 1, ‖G ε‖ ≤ B) → b ≤ ‖G 0‖ → ∀ ε ∈ srcBall ρ,
      ‖G ε / G 0 - 1‖ ≤ 1 / 2 := by
    intro G hG hGB hG0 ε hε
    have hne : G 0 ≠ 0 := norm_pos_iff.1 (hb.trans_le hG0)
    have h1 := norm_sub_zero_le hG hGB (hsub hε)
    have h2 : ∑ j, ‖ε j‖ ≤ b / (8 * B) := (le_of_lt hε).trans (min_le_right _ _)
    have h3 : G ε / G 0 - 1 = (G ε - G 0) / G 0 := by field_simp
    rw [h3, norm_div, div_le_iff₀ (hb.trans_le hG0)]
    calc ‖G ε - G 0‖ ≤ 4 * B * ∑ j, ‖ε j‖ := h1
      _ ≤ 4 * B * (b / (8 * B)) := by gcongr
      _ = 1 / 2 * b := by field_simp; norm_num
      _ ≤ 1 / 2 * ‖G 0‖ := by gcongr
  have hslit : ∀ {z : ℂ}, ‖z - 1‖ ≤ 1 / 2 → z ∈ Complex.slitPlane := fun {z} hz => by
    have h1 := (Complex.abs_re_le_norm (z - 1)).trans hz
    rw [Complex.sub_re, Complex.one_re] at h1
    exact Or.inl (by linarith [(abs_le.1 h1).1])
  have han : ∀ {G : (ι → ℂ) → ℂ}, AnalyticOnNhd ℂ G (srcBall 1) → (∀ ε ∈ srcBall 1, ‖G ε‖ ≤ B) → b ≤ ‖G 0‖ →
      AnalyticOnNhd ℂ (fun ε => Complex.log (G ε / G 0)) (srcBall ρ) := fun {G} hG hGB hG0 ε hε =>
    ((hG ε (hsub hε)).div analyticAt_const (norm_pos_iff.1 (hb.trans_le hG0))).clog (hslit (key hG hGB hG0 ε hε))
  refine TorusField.tendsto_mixed L (r := ρ) (M := 1) hρ0 ?_ (han hH hB' h0') ?_ fun ε hε => ?_
  · filter_upwards [hHi, hB, h0] with i a1 a2 a3 using han a1 a2 a3
  · filter_upwards [hHi, hB, h0] with i a1 a2 a3 ε hε
    have h1 := key a1 a2 a3 ε hε
    have h2 := norm_log_sub_log_le h1 (w := 1) (by norm_num)
    rw [Complex.log_one, sub_zero] at h2
    linarith
  · have hne : H 0 ≠ 0 := norm_pos_iff.1 (hb.trans_le h0')
    exact ((h ε (hsub hε)).div (h 0 hz) hne).clog (hslit (key hH hB' h0' ε hε))

end Mixed

end ClusterExpansion

end Part1

section Part2

/-!
## Exponentials of the sources and their linear parts

For random variables `X j` with exponential moments the functions `E [A exp (∑ ε j X j)]` and `E [A ∏ (1 + ε j X j)]` have the same
derivatives of first order in different variables at `ε = 0`, namely `E [A ∏ X j]`. Hence the same holds for their logarithms.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set
open FalseVacuum (pd mixed srcBall)

namespace ClusterExpansion

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℂ}

/-- The variables have all exponential moments. -/
structure ExpMom (X : ι → Ω → ℂ) (P : Measure Ω) : Prop where
  meas : ∀ j, AEStronglyMeasurable (X j) P
  exp : ∀ r : ℝ, 0 ≤ r → Integrable (fun ω => Real.exp (r * ∑ j, ‖X j ω‖)) P

/-- The amplitudes: at most exponentially large in the variables. -/
structure Amp (X : ι → Ω → ℂ) (P : Measure Ω) (A : Ω → ℂ) : Prop where
  meas : AEStronglyMeasurable A P
  bound : ∃ m : ℝ, 0 ≤ m ∧ ∀ ω, ‖A ω‖ ≤ Real.exp (m * ∑ j, ‖X j ω‖)

lemma norm_le_exp_sum (X : ι → Ω → ℂ) (j : ι) (ω : Ω) : ‖X j ω‖ ≤ Real.exp (∑ j, ‖X j ω‖) := by
  have h1 : ‖X j ω‖ ≤ ∑ j, ‖X j ω‖ := Finset.single_le_sum (f := fun j => ‖X j ω‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  linarith [Real.add_one_le_exp (∑ j, ‖X j ω‖)]

lemma Amp.mul_X (hX : ExpMom X P) {A : Ω → ℂ} (hA : Amp X P A) (j : ι) : Amp X P fun ω => A ω * X j ω where
  meas := hA.meas.mul (hX.meas j)
  bound := by
    obtain ⟨m, hm, h⟩ := hA.bound
    refine ⟨m + 1, by linarith, fun ω => ?_⟩
    rw [norm_mul, add_mul, one_mul, Real.exp_add]
    exact mul_le_mul (h ω) (norm_le_exp_sum X j ω) (norm_nonneg _) (Real.exp_pos _).le

/-- The linear form `∑ ε j X j` in the strengths. -/
noncomputable def srcL (X : ι → Ω → ℂ) (ω : Ω) : (ι → ℂ) →L[ℂ] ℂ := ∑ j, X j ω • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j

lemma srcL_apply (X : ι → Ω → ℂ) (ω : Ω) (ε : ι → ℂ) : srcL X ω ε = ∑ j, ε j * X j ω := by
  rw [srcL, _root_.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

lemma norm_srcL_le (X : ι → Ω → ℂ) (ω : Ω) : ‖srcL X ω‖ ≤ ∑ j, ‖X j ω‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun ε => ?_
  rw [srcL_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ε j) (norm_nonneg _)

lemma ExpMom.meas_srcL (hX : ExpMom X P) : AEStronglyMeasurable (srcL X) P := by
  have h1 : srcL X = fun ω => ∑ j, X j ω • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j := rfl
  rw [h1]
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hX.meas j).smul_const _

lemma Amp.integrable (hX : ExpMom X P) {A : Ω → ℂ} (hA : Amp X P A) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ω => ‖A ω‖ * Real.exp (r * ∑ j, ‖X j ω‖)) P := by
  obtain ⟨m, hm, h⟩ := hA.bound
  refine (hX.exp (m + r) (by positivity)).mono' (hA.meas.norm.mul (hX.exp r hr).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (h ω) (Real.exp_pos _).le

/-- The exponential moment with the amplitude `A`. -/
noncomputable def PhiA (X : ι → Ω → ℂ) (P : Measure Ω) (A : Ω → ℂ) (ε : ι → ℂ) : ℂ := ∫ ω, A ω * Complex.exp (∑ j, ε j * X j ω) ∂P

lemma analytic_PhiA (hX : ExpMom X P) {A : Ω → ℂ} (hA : Amp X P A) : AnalyticOnNhd ℂ (PhiA X P A) univ := by
  have h1 := TorusField.analyticOnNhd_expMoment (P := P) (A := A) (B := srcL X) hA.meas hX.meas_srcL fun r hr => by
    refine (hA.integrable hX hr).mono' (hA.meas.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable (hX.meas_srcL.norm.const_mul r)))
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (norm_srcL_le X ω) hr
  simp_rw [srcL_apply] at h1
  exact h1

/-- A partial derivative from the derivative along a line. -/
lemma pd_eq_of_hasDerivAt {H : (ι → ℂ) → ℂ} {ε : ι → ℂ} (hH : AnalyticAt ℂ H ε) (j : ι) {d : ℂ}
    (h : HasDerivAt (fun t : ℂ => H (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ))) d 0) : pd j H ε = d := by
  have h2 : HasDerivAt (fun t : ℂ => ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) (Pi.single j (1 : ℂ) : ι → ℂ) 0 := by
    have h3 := ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j (1 : ℂ) : ι → ℂ)).const_add ε
    rwa [one_smul] at h3
  have h4 : HasFDerivAt H (fderiv ℂ H ε) (ε + (0 : ℂ) • (Pi.single j (1 : ℂ) : ι → ℂ)) := by
    rw [zero_smul, add_zero]; exact hH.differentiableAt.hasFDerivAt
  exact (h4.comp_hasDerivAt (0 : ℂ) h2).unique h

lemma sum_line (ε : ι → ℂ) (t : ℂ) (j : ι) (x : ι → ℂ) :
    ∑ i, (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) i * x i = ∑ i, ε i * x i + t * x j := by
  have h1 : ∀ i, (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) i * x i = ε i * x i + (if i = j then t * x j else 0) := fun i => by
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h, Pi.single_eq_of_ne h]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
  simp

/-- The derivative brings down the variable. -/
lemma pd_PhiA (hX : ExpMom X P) {A : Ω → ℂ} (hA : Amp X P A) (j : ι) : pd j (PhiA X P A) = PhiA X P fun ω => A ω * X j ω := by
  ext ε
  refine pd_eq_of_hasDerivAt (analytic_PhiA hX hA ε (mem_univ _)) j ?_
  have hm : AEStronglyMeasurable (fun ω => A ω * Complex.exp (∑ j, ε j * X j ω)) P := by
    have h1 := Complex.continuous_exp.comp_aestronglyMeasurable ((ContinuousLinearMap.apply ℂ ℂ ε).continuous.comp_aestronglyMeasurable hX.meas_srcL)
    refine hA.meas.mul (h1.congr (Eventually.of_forall fun ω => ?_))
    simp [srcL_apply]
  have h1 := TorusField.hasDerivAt_expMoment (P := P) (A := fun ω => A ω * Complex.exp (∑ j, ε j * X j ω)) (X := X j) hm (hX.meas j) fun r hr => by
    refine (hA.integrable hX (r := ‖ε‖ + r) (by positivity)).mono'
      (hm.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable ((hX.meas j).norm.const_mul r))) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, mul_assoc, add_mul, Real.exp_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.exp_pos _).le (Real.exp_pos _).le) (norm_nonneg _)
    · rw [← srcL_apply]
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      calc ‖srcL X ω ε‖ ≤ ‖srcL X ω‖ * ‖ε‖ := (srcL X ω).le_opNorm ε
        _ ≤ (∑ j, ‖X j ω‖) * ‖ε‖ := by gcongr; exact norm_srcL_le X ω
        _ = _ := mul_comm _ _
    · refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hr)
      exact Finset.single_le_sum (f := fun j => ‖X j ω‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have e1 : (fun t : ℂ => PhiA X P A (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ))) =
      fun t : ℂ => ∫ ω, A ω * Complex.exp (∑ j, ε j * X j ω) * Complex.exp (t * X j ω) ∂P := by
    ext t
    unfold PhiA
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [sum_line, Complex.exp_add]; ring
  rw [e1]
  refine h1.congr_deriv ?_
  unfold PhiA
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  beta_reduce; ring

lemma mixed_PhiA (hX : ExpMom X P) (l : List ι) : ∀ {A : Ω → ℂ}, Amp X P A →
    mixed l (PhiA X P A) 0 = ∫ ω, A ω * (l.map fun j => X j ω).prod ∂P := by
  induction l with
  | nil => intro A _; simp [mixed, PhiA]
  | cons j l ih =>
    intro A hA
    rw [mixed, pd_PhiA hX hA, ih (hA.mul_X hX j)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [List.map_cons, List.prod_cons]; ring

/-! ### The polynomial -/

/-- The expectation with the factors `1 + ε j X j`, `j ∈ U`. -/
noncomputable def PolA (X : ι → Ω → ℂ) (P : Measure Ω) (A : Ω → ℂ) (U : Finset ι) (ε : ι → ℂ) : ℂ := ∫ ω, A ω * ∏ j ∈ U, (1 + ε j * X j ω) ∂P

lemma Amp.mul_prod (hX : ExpMom X P) {A : Ω → ℂ} (hA : Amp X P A) (U : Finset ι) : Amp X P fun ω => A ω * ∏ j ∈ U, X j ω := by
  induction U using Finset.induction_on with
  | empty => simpa using hA
  | insert j U hj ih =>
    have h1 := ih.mul_X hX j
    have h2 : (fun ω => A ω * ∏ i ∈ insert j U, X i ω) = fun ω => A ω * (∏ i ∈ U, X i ω) * X j ω := by
      ext ω; rw [Finset.prod_insert hj]; ring
    rw [h2]; exact h1

lemma Amp.integrable' (hX : ExpMom X P) {A : Ω → ℂ} (hA : Amp X P A) : Integrable A P := by
  have h1 := hA.integrable hX le_rfl
  simp only [zero_mul, Real.exp_zero, mul_one] at h1
  exact (integrable_norm_iff hA.meas).1 h1

lemma PolA_eq (hX : ExpMom X P) {A : Ω → ℂ} (hA : Amp X P A) (U : Finset ι) (ε : ι → ℂ) :
    PolA X P A U ε = ∑ V ∈ U.powerset, (∏ j ∈ V, ε j) * ∫ ω, A ω * ∏ j ∈ V, X j ω ∂P := by
  unfold PolA
  have h1 : ∀ ω, A ω * ∏ j ∈ U, (1 + ε j * X j ω) = ∑ V ∈ U.powerset, (∏ j ∈ V, ε j) * (A ω * ∏ j ∈ V, X j ω) := fun ω => by
    rw [Finset.prod_one_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun V _ => by rw [Finset.prod_mul_distrib]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun V _ => ((hA.mul_prod hX V).integrable' hX).const_mul _]
  exact Finset.sum_congr rfl fun V _ => integral_const_mul _ _

lemma analytic_PolA (hX : ExpMom X P) {A : Ω → ℂ} (hA : Amp X P A) (U : Finset ι) : AnalyticOnNhd ℂ (PolA X P A U) univ := fun ε _ => by
  have h1 : PolA X P A U = fun ε => ∑ V ∈ U.powerset, (∏ j ∈ V, ε j) * ∫ ω, A ω * ∏ j ∈ V, X j ω ∂P := by ext ε; exact PolA_eq hX hA U ε
  rw [h1]
  refine Finset.analyticAt_fun_sum _ fun V _ => AnalyticAt.mul ?_ analyticAt_const
  exact Finset.analyticAt_fun_prod _ fun j _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).analyticAt ε

/-- The product along a line. -/
lemma prod_line {U : Finset ι} {j : ι} (hj : j ∈ U) (ε : ι → ℂ) (t : ℂ) (x : ι → ℂ) :
    ∏ i ∈ U, (1 + (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) i * x i) =
      ∏ i ∈ U, (1 + ε i * x i) + t * (x j * ∏ i ∈ U.erase j, (1 + ε i * x i)) := by
  rw [← Finset.mul_prod_erase U _ hj, ← Finset.mul_prod_erase U (fun i => 1 + ε i * x i) hj]
  have h1 : ∏ i ∈ U.erase j, (1 + (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ)) i * x i) = ∏ i ∈ U.erase j, (1 + ε i * x i) :=
    Finset.prod_congr rfl fun i hi => by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h1]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  ring

lemma pd_PolA (hX : ExpMom X P) {A : Ω → ℂ} (hA : Amp X P A) {U : Finset ι} {j : ι} (hj : j ∈ U) :
    pd j (PolA X P A U) = PolA X P (fun ω => A ω * X j ω) (U.erase j) := by
  ext ε
  refine pd_eq_of_hasDerivAt (analytic_PolA hX hA U ε (mem_univ _)) j ?_
  have hint : ∀ {A : Ω → ℂ}, Amp X P A → ∀ U : Finset ι, Integrable (fun ω => A ω * ∏ i ∈ U, (1 + ε i * X i ω)) P := fun {A} hA U => by
    have h1 : ∀ ω, A ω * ∏ j ∈ U, (1 + ε j * X j ω) = ∑ V ∈ U.powerset, (∏ j ∈ V, ε j) * (A ω * ∏ j ∈ V, X j ω) := fun ω => by
      rw [Finset.prod_one_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun V _ => by rw [Finset.prod_mul_distrib]; ring
    simp_rw [h1]
    exact integrable_finsetSum _ fun V _ => ((hA.mul_prod hX V).integrable' hX).const_mul _
  have e1 : (fun t : ℂ => PolA X P A U (ε + t • (Pi.single j (1 : ℂ) : ι → ℂ))) =
      fun t : ℂ => PolA X P A U ε + t * PolA X P (fun ω => A ω * X j ω) (U.erase j) ε := by
    ext t
    unfold PolA
    rw [← integral_const_mul, ← integral_add (hint hA U) ((hint (hA.mul_X hX j) _).const_mul t)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [prod_line hj]; ring
  rw [e1]
  have h2 := ((hasDerivAt_id (0 : ℂ)).mul_const (PolA X P (fun ω => A ω * X j ω) (U.erase j) ε)).const_add (PolA X P A U ε)
  simpa using h2

lemma mixed_PolA (hX : ExpMom X P) (l : List ι) : ∀ {A : Ω → ℂ} {U : Finset ι}, Amp X P A → l.Nodup → (∀ j ∈ l, j ∈ U) →
    mixed l (PolA X P A U) 0 = ∫ ω, A ω * (l.map fun j => X j ω).prod ∂P := by
  induction l with
  | nil => intro A U _ _ _; simp [mixed, PolA]
  | cons j l ih =>
    intro A U hA hl hU
    obtain ⟨hj, hl'⟩ := List.nodup_cons.1 hl
    rw [mixed, pd_PolA hX hA (hU j List.mem_cons_self), ih (hA.mul_X hX j) hl' fun i hi =>
      Finset.mem_erase.2 ⟨fun h => hj (by rw [← h]; exact hi), hU i (List.mem_cons_of_mem _ hi)⟩]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [List.map_cons, List.prod_cons]; ring

/-- **The factors `exp (ε X)` and `1 + ε X` give the same derivatives of the logarithm** for different sources. -/
theorem mixed_log_exp_eq (hX : ExpMom X P) {A : Ω → ℂ} (hA : Amp X P A) (h0 : ∫ ω, A ω ∂P ≠ 0) {l : List ι} (hl : l.Nodup) :
    mixed l (fun ε => Complex.log (PhiA X P A ε / PhiA X P A 0)) 0 =
      mixed l (fun ε => Complex.log (PolA X P A Finset.univ ε / PolA X P A Finset.univ 0)) 0 := by
  have e1 : PhiA X P A 0 = ∫ ω, A ω ∂P := by simp [PhiA]
  have e2 : PolA X P A Finset.univ 0 = ∫ ω, A ω ∂P := by simp [PolA]
  have a1 : AnalyticAt ℂ (PhiA X P A) 0 := analytic_PhiA hX hA 0 (mem_univ _)
  have a2 : AnalyticAt ℂ (PolA X P A Finset.univ) 0 := analytic_PolA hX hA _ 0 (mem_univ _)
  rw [e1, e2]
  refine mixed_log_congr l (a1.div analyticAt_const h0) (a2.div analyticAt_const h0) (by simp only [Pi.div_apply, e1]; exact div_self h0)
    (by simp only [Pi.div_apply, e2]; exact div_self h0) fun l' hl' => ?_
  have h1 : ∀ H : (ι → ℂ) → ℂ, (fun ε => H ε / ∫ ω, A ω ∂P) = fun ε => (∫ ω, A ω ∂P)⁻¹ * H ε := fun H => by
    ext ε; rw [div_eq_inv_mul]
  have h2 := mixed_const_mul l' (∫ ω, A ω ∂P)⁻¹ a1
  have h3 := mixed_const_mul l' (∫ ω, A ω ∂P)⁻¹ a2
  rw [← h1] at h2 h3
  rw [mixed_PhiA hX l' hA] at h2
  rw [mixed_PolA hX l' hA (hl.sublist hl') fun j _ => Finset.mem_univ j] at h3
  exact h2.trans h3.symm

/-! ### A linear term in the exponent -/

lemma mixed_linear_le (L : (ι → ℂ) →L[ℂ] ℂ) {C : ℝ} (hL : ∀ j, ‖L (Pi.single j 1)‖ ≤ C) (l : List ι) :
    ‖mixed l (fun ε => L ε) 0‖ ≤ if l.length = 1 then C else 0 := by
  have hpd : ∀ j, pd j (fun ε => L ε) = fun _ => L (Pi.single j 1) := fun j => by ext ε; rw [pd]; simp
  have hc : ∀ (j : ι) (c : ℂ), pd j (fun _ : ι → ℂ => c) = fun _ => 0 := fun j c => by ext ε; simp [pd]
  match l with
  | [] => simp [mixed]
  | [j] => rw [mixed, hpd]; simpa [mixed] using hL j
  | j :: i :: l => rw [mixed, hpd, mixed, hc, mixed_zero]; simp

/-- A factor `c exp (L ε)` changes only the derivatives of first order. -/
theorem mixed_log_linear {H : (ι → ℂ) → ℂ} (hH : AnalyticAt ℂ H 0) (h0 : H 0 ≠ 0) (L : (ι → ℂ) →L[ℂ] ℂ) {c : ℂ} (hc : c ≠ 0) (l : List ι) :
    mixed l (fun ε => Complex.log (c * Complex.exp (L ε) * H ε / (c * Complex.exp (L 0) * H 0))) 0 =
      mixed l (fun ε => L ε) 0 + mixed l (fun ε => Complex.log (H ε / H 0)) 0 := by
  have hH' : AnalyticAt ℂ (fun ε => H ε / H 0) 0 := hH.div analyticAt_const h0
  have hL0 : L 0 = 0 := map_zero L
  have hexp : ContinuousAt (fun ε => Complex.exp (L ε)) 0 := (Complex.continuous_exp.comp L.continuous).continuousAt
  have e1 : (fun ε => Complex.log (c * Complex.exp (L ε) * H ε / (c * Complex.exp (L 0) * H 0))) =ᶠ[𝓝 0] fun ε => L ε + Complex.log (H ε / H 0) := by
    have him : ∀ᶠ ε : ι → ℂ in 𝓝 0, |(L ε).im| < 1 := by
      have h1 : Tendsto (fun ε : ι → ℂ => |(L ε).im|) (𝓝 0) (𝓝 0) := by
        have h2 : Continuous fun ε : ι → ℂ => |(L ε).im| := (Complex.continuous_im.comp L.continuous).abs
        have h3 := h2.tendsto 0
        simpa [hL0] using h3
      exact h1.eventually (gt_mem_nhds one_pos)
    filter_upwards [log_mul_near hexp hH'.continuousAt (by rw [hL0, Complex.exp_zero]) (div_self h0), him] with ε h1 h2
    have h3 : c * Complex.exp (L ε) * H ε / (c * Complex.exp (L 0) * H 0) = Complex.exp (L ε) * (H ε / H 0) := by
      rw [hL0, Complex.exp_zero]; field_simp
    have h4 := abs_lt.1 h2
    have h5 := Real.pi_gt_three
    rw [h3, h1, Complex.log_exp (by linarith [h4.1]) (by linarith [h4.2])]
  rw [TorusField.mixed_congr l e1, mixed_add l (L.analyticAt 0) (analyticAt_log_of_one hH' (div_self h0))]

/-- The derivatives of the logarithm of a function `c exp (L ε) E [A exp (∑ ε j X j)]` in terms of the polynomial. -/
theorem mixed_log_repr {Z : (ι → ℂ) → ℂ} (hX : ExpMom X P) {A : Ω → ℂ} (hA : Amp X P A) (h0 : PolA X P A Finset.univ 0 ≠ 0) (L : (ι → ℂ) →L[ℂ] ℂ)
    {c : ℂ} (hc : c ≠ 0) (hZ : ∀ ε, Z ε = c * Complex.exp (L ε) * PhiA X P A ε) {l : List ι} (hl : l.Nodup) :
    mixed l (fun ε => Complex.log (Z ε / Z 0)) 0 =
      mixed l (fun ε => L ε) 0 + mixed l (fun ε => Complex.log (PolA X P A Finset.univ ε / PolA X P A Finset.univ 0)) 0 := by
  have h1 : ∫ ω, A ω ∂P ≠ 0 := by simpa [PolA] using h0
  have h2 : PhiA X P A 0 ≠ 0 := by simpa [PhiA] using h1
  simp only [hZ]
  rw [mixed_log_linear (analytic_PhiA hX hA 0 (mem_univ _)) h2 L hc l, mixed_log_exp_eq hX hA h1 hl]

end Moments

end ClusterExpansion

end Part2

section Part3

/-!
## The lattice partition function with sources

`latZ` with the function `c + ∑ ε t F t`, `c` a complex constant, `F t` real functions, is after the translation of the field by the
constant `g Im c` equal to `C exp (∑ ε t κ t) E [A exp (∑ ε t X t)]` with a phase `A` (`latZ_src`). By `mixed_log_exp_eq` the derivatives of its
logarithm are those of the logarithm of `GS`, the expectation of the system of squares and sources (`mixed_latZ`).
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open FalseVacuum (pd mixed srcBall)
open scoped ENNReal NNReal

namespace ClusterExpansion

section GaussExp

variable {T : Type*} [Fintype T] [DecidableEq T] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma integrable_exp_abs_gauss (c : ℝ) : Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) := by
  have h1 := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c).add (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c))
  refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [Pi.add_apply]
  have a1 := Real.exp_pos (c * x)
  have a2 := Real.exp_pos (-c * x)
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith
  · have h2 : c * |x| = -c * x := by rw [h]; ring
    rw [h2]; linarith

lemma integrable_exp_sum_abs (c : T → ℝ) : Integrable (fun ξ : T → ℝ => Real.exp (∑ τ, c τ * |ξ τ|)) (gam T) := by
  simp_rw [Real.exp_sum]
  exact Integrable.fintype_prod (μ := fun _ => gaussianReal 0 1) (f := fun τ x => Real.exp (c τ * |x|)) fun τ => integrable_exp_abs_gauss (c τ)

/-- Multiples of linear forms in normal variables have exponential moments. -/
lemma expMom_lin (l : ι → T → ℝ) (k : ℂ) : ExpMom (fun t (ξ : T → ℝ) => k * ((∑ τ, l t τ * ξ τ : ℝ) : ℂ)) (gam T) where
  meas t := Measurable.aestronglyMeasurable (by fun_prop)
  exp r hr := by
    refine (integrable_exp_sum_abs fun τ => r * (‖k‖ * ∑ t, |l t τ|)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have h1 : ∀ t, ‖k * ((∑ τ, l t τ * ξ τ : ℝ) : ℂ)‖ ≤ ∑ τ, ‖k‖ * (|l t τ| * |ξ τ|) := fun t => by
      rw [norm_mul, Complex.norm_real, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
      exact sum_congr rfl fun τ _ => by rw [Real.norm_eq_abs, abs_mul]
    calc r * ∑ t, ‖k * ((∑ τ, l t τ * ξ τ : ℝ) : ℂ)‖ ≤ r * ∑ t, ∑ τ, ‖k‖ * (|l t τ| * |ξ τ|) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => h1 t) hr
      _ = ∑ τ, r * (‖k‖ * ∑ t, |l t τ|) * |ξ τ| := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun τ _ => ?_
          rw [mul_sum, mul_sum, mul_sum, sum_mul]
          exact sum_congr rfl fun t _ => by ring

end GaussExp

section Lattice

variable {M r : ℕ} [NeZero M] [NeZero r] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The expectation of the squares and the sources with the labels `n`, as a function of the strengths. -/
noncomputable def GS (M r : ℕ) [NeZero M] [NeZero r] (q a g : ℝ) (β ζ : Site (M * r) → ℝ) (h : ι → Site (M * r) → ℝ) (n : Site M ⊕ ι → ℕ)
    (ε : ι → ℂ) : ℂ :=
  PP (HS (amp q r M) levT sqr (fun _ => a ^ 2) (fun x => a ^ 2 * β x) (fun x => a ^ 2 * ζ x) g h ε) (gam (Fin M × Site (M * r))) n

/-- The variables of the sources. -/
noncomputable def XL (M r : ℕ) [NeZero M] [NeZero r] (q g : ℝ) (h : ι → Site (M * r) → ℝ) (n : Site M ⊕ ι → ℕ) (t : ι)
    (ξ : Fin M × Site (M * r) → ℝ) : ℂ := -(Complex.I * g) * (lin1 (amp q r M) levT (h t) (n (Sum.inr t)) ξ : ℂ)

/-- The product of the factors of the squares. -/
noncomputable def AL (M r : ℕ) [NeZero M] [NeZero r] (q a g : ℝ) (β ζ : Site (M * r) → ℝ) (n : Site M ⊕ ι → ℕ) (ξ : Fin M × Site (M * r) → ℝ) : ℂ :=
  ∏ k, Fc (amp q r M) levT sqr (fun _ => a ^ 2) (fun x => a ^ 2 * β x) (fun x => a ^ 2 * ζ x) g k (n (Sum.inl k)) ξ

variable {q a g : ℝ} {β ζ : Site (M * r) → ℝ} {h : ι → Site (M * r) → ℝ}

lemma expMom_XL (n : Site M ⊕ ι → ℕ) : ExpMom (XL M r q g h n) (gam (Fin M × Site (M * r))) := by
  have h1 := expMom_lin (fun t => lco (amp q r M) levT (h t) (n (Sum.inr t))) (-(Complex.I * g))
  have h2 : XL M r q g h n = fun t (ξ : Fin M × Site (M * r) → ℝ) => -(Complex.I * g) * ((∑ τ, lco (amp q r M) levT (h t) (n (Sum.inr t)) τ * ξ τ : ℝ) : ℂ) := by
    ext t ξ; rw [XL, lin1_eq]
  rw [h2]; exact h1

lemma norm_AL (n : Site M ⊕ ι → ℕ) (ξ : Fin M × Site (M * r) → ℝ) : ‖AL M r q a g β ζ n ξ‖ = 1 := by
  rw [AL, norm_prod]; exact prod_eq_one fun k _ => norm_Fc g k _ ξ

lemma amp_AL (n : Site M ⊕ ι → ℕ) : Amp (XL M r q g h n) (gam (Fin M × Site (M * r))) (AL M r q a g β ζ n) where
  meas := by
    unfold AL
    exact Finset.aestronglyMeasurable_fun_prod _ fun k _ => ((adapted_Fc (b := amp q r M) (lev := levT) (sq := sqr) (f3 := fun _ => a ^ 2)
      (f2 := fun x => a ^ 2 * β x) (f1 := fun x => a ^ 2 * ζ x) g).memLp k (n (Sum.inl k)) 1 (by simp)).aestronglyMeasurable
  bound := ⟨0, le_rfl, fun ξ => by rw [norm_AL]; simp⟩

lemma GS_eq_PolA (n : Site M ⊕ ι → ℕ) : GS M r q a g β ζ h n = PolA (XL M r q g h n) (gam (Fin M × Site (M * r))) (AL M r q a g β ζ n) univ := by
  ext ε
  unfold GS PP PolA
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [Fintype.prod_sum_type]
  rfl

lemma analytic_GS (n : Site M ⊕ ι → ℕ) : AnalyticOnNhd ℂ (GS M r q a g β ζ h n) Set.univ := by
  rw [GS_eq_PolA]; exact analytic_PolA (expMom_XL n) (amp_AL n) _

/-- The removal of the label of a source is the same as the strength zero. -/
lemma GS_update (n : Site M ⊕ ι → ℕ) (t : ι) (ε : ι → ℂ) :
    PP (HS (amp q r M) levT sqr (fun _ => a ^ 2) (fun x => a ^ 2 * β x) (fun x => a ^ 2 * ζ x) g h ε) (gam (Fin M × Site (M * r)))
      (Function.update n (Sum.inr t) 0) = GS M r q a g β ζ h n (Function.update ε t 0) := by
  unfold GS PP
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  refine prod_congr rfl fun z _ => ?_
  cases z with
  | inl k => rw [Function.update_of_ne (by simp)]; rfl
  | inr t' =>
    by_cases h1 : t' = t
    · subst h1
      rw [Function.update_self, HS_zero]
      simp [HS]
    · rw [Function.update_of_ne (by simpa using h1)]
      simp only [HS]
      rw [Function.update_of_ne h1]

lemma Rt_GS (n : Site M ⊕ ι → ℕ) (t : ι) (ε : ι → ℂ) : Rt (GS M r q a g β ζ h n) t ε =
    RR (HS (amp q r M) levT sqr (fun _ => a ^ 2) (fun x => a ^ 2 * β x) (fun x => a ^ 2 * ζ x) g h ε) (gam (Fin M × Site (M * r))) (Sum.inr t) n := by
  rw [Rt, RR, GS_update]; rfl

/-- The ratio of the source `t` without the source `t'`. -/
lemma Rt_GS_update (n : Site M ⊕ ι → ℕ) {t t' : ι} (htt : t' ≠ t) (ε : ι → ℂ) : Rt (GS M r q a g β ζ h n) t (Function.update ε t' 0) =
    RR (HS (amp q r M) levT sqr (fun _ => a ^ 2) (fun x => a ^ 2 * β x) (fun x => a ^ 2 * ζ x) g h ε) (gam (Fin M × Site (M * r))) (Sum.inr t)
      (Function.update n (Sum.inr t') 0) := by
  have h1 := GS_update (q := q) (a := a) (g := g) (β := β) (ζ := ζ) (h := h) n t' ε
  have h2 := GS_update (q := q) (a := a) (g := g) (β := β) (ζ := ζ) (h := h) (Function.update n (Sum.inr t') 0) t ε
  have h3 := GS_update (q := q) (a := a) (g := g) (β := β) (ζ := ζ) (h := h) n t' (Function.update ε t 0)
  rw [Rt, RR, h1, h2, Function.update_comm htt]
  congr 1
  exact h3.symm

/-! ### The translation -/

/-- The constants from the translation of the sources. -/
noncomputable def kT (N : ℕ) [NeZero N] (g a : ℝ) (c : ℂ) (F : ι → Site N → ℝ) (t : ι) : ℂ := -(Complex.I * g) * ((g * c.im * ∑ x, a ^ 2 * F t x : ℝ) : ℂ)

/-- The exponent of the sources. -/
lemma src_exponent {N : ℕ} [NeZero N] (g b v : ℝ) (c : ℂ) (F : ι → Site N → ℝ) (ε : ι → ℂ) (φ : Site N → ℝ) :
    -(Complex.I * g * ((b : ℂ) ^ 2 * ∑ x, ((φ x : ℂ) ^ 3 - 3 * v * φ x + (c + ∑ t, ε t * (F t x : ℂ)) * φ x))) =
      -(Complex.I * g * ((b : ℂ) ^ 2 * ∑ x, ((φ x : ℂ) ^ 3 - 3 * v * φ x + c * φ x))) +
        ∑ t, ε t * (-(Complex.I * g) * ((∑ x, b ^ 2 * F t x * φ x : ℝ) : ℂ)) := by
  have h1 : ∑ x, ((φ x : ℂ) ^ 3 - 3 * v * φ x + (c + ∑ t, ε t * (F t x : ℂ)) * φ x) =
      ∑ x, ((φ x : ℂ) ^ 3 - 3 * v * φ x + c * φ x) + ∑ t, ε t * ∑ x, (F t x : ℂ) * φ x := by
    simp_rw [mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [add_mul, sum_mul]
    have : ∑ t, ε t * (F t x : ℂ) * (φ x : ℂ) = ∑ t, ε t * ((F t x : ℂ) * φ x) := sum_congr rfl fun t _ => by ring
    rw [this]; ring
  have h2 : ∑ t, ε t * (-(Complex.I * g) * ((∑ x, b ^ 2 * F t x * φ x : ℝ) : ℂ)) = -(Complex.I * g * ((b : ℂ) ^ 2 * ∑ t, ε t * ∑ x, (F t x : ℂ) * φ x)) := by
    rw [mul_sum, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    have : ((∑ x, b ^ 2 * F t x * φ x : ℝ) : ℂ) = (b : ℂ) ^ 2 * ∑ x, (F t x : ℂ) * φ x := by
      push_cast; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [this]; ring
  rw [h1, h2]; ring

/-- The variables of the sources as functions of the field. -/
noncomputable def YL {N : ℕ} [NeZero N] (g a : ℝ) (F : ι → Site N → ℝ) (t : ι) (φ : Site N → ℝ) : ℂ :=
  -(Complex.I * g) * ((∑ x, a ^ 2 * F t x * φ x : ℝ) : ℂ)

lemma YL_shift {N : ℕ} [NeZero N] (g a : ℝ) (c : ℂ) (F : ι → Site N → ℝ) (t : ι) (φ : Site N → ℝ) :
    YL g a F t (fun x => φ x + g * c.im) = YL g a F t φ + kT N g a c F t := by
  have e1 : ∑ x, a ^ 2 * F t x * (φ x + g * c.im) = ∑ x, a ^ 2 * F t x * φ x + g * c.im * ∑ x, a ^ 2 * F t x := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  unfold YL kT
  rw [e1, Complex.ofReal_add, mul_add]

lemma measurable_wY {N : ℕ} [NeZero N] (g a v β ζ : ℝ) (F : ι → Site N → ℝ) (ε : ι → ℂ) :
    Measurable fun φ : Site N → ℝ => wA g a v β ζ φ * Complex.exp (∑ t, ε t * YL g a F t φ) := by
  unfold wA YL; fun_prop

/-- The translation for one configuration, with sources. -/
lemma translate_src {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L) (g v : ℝ) (c : ℂ) (F : ι → Site N → ℝ) (ε : ι → ℂ) (χ : Site N → ℝ) :
    ((Real.exp (-TorusField.lapQ ((L / N) ^ 2) (fun x => χ x + g * c.im)) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * g * (((L / N : ℝ) : ℂ) ^ 2 * ∑ x, (((χ x + g * c.im : ℝ) : ℂ) ^ 3 - 3 * v * ((χ x + g * c.im : ℝ) : ℂ) +
        (c + ∑ t, ε t * (F t x : ℂ)) * ((χ x + g * c.im : ℝ) : ℂ))))) =
    tcst N g L c * Complex.exp (∑ t, ε t * kT N g (L / N) c F t) * (((Real.exp (-TorusField.lapQ ((L / N) ^ 2) χ) : ℝ) : ℂ) *
      (wA g (L / N) v (3 * (g * c.im)) (c.re + 3 * (g * c.im) ^ 2) χ * Complex.exp (∑ t, ε t * YL g (L / N) F t χ))) := by
  have h1 := translate_key (N := N) hL g v c χ
  have h2 : ∑ t, ε t * (-(Complex.I * g) * ((∑ x, (L / N) ^ 2 * F t x * (χ x + g * c.im) : ℝ) : ℂ)) =
      ∑ t, ε t * kT N g (L / N) c F t + ∑ t, ε t * YL g (L / N) F t χ := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    have h3 := YL_shift g (L / N) c F t χ
    rw [show -(Complex.I * g) * ((∑ x, (L / N) ^ 2 * F t x * (χ x + g * c.im) : ℝ) : ℂ) = YL g (L / N) F t (fun x => χ x + g * c.im) from rfl, h3]
    ring
  rw [src_exponent g (L / N) v c F ε fun x => χ x + g * c.im, Complex.exp_add, h2, Complex.exp_add, ← mul_assoc, h1]
  ring

/-- The lattice partition function with sources as an expectation in the free lattice field with real coefficients. -/
lemma latZ_src_lap {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L) (g v : ℝ) (c : ℂ) (F : ι → Site N → ℝ) (ε : ι → ℂ) :
    TorusField.latZ g L (TorusField.lapLaw N L) v (fun x => c + ∑ t, ε t * (F t x : ℂ)) =
    tcst N g L c * Complex.exp (∑ t, ε t * kT N g (L / N) c F t) *
      ∫ φ, wA g (L / N) v (3 * (g * c.im)) (c.re + 3 * (g * c.im) ^ 2) φ * Complex.exp (∑ t, ε t * YL g (L / N) F t φ) ∂TorusField.lapLaw N L := by
  have hint : ∫ χ : Site N → ℝ, ((Real.exp (-TorusField.lapQ ((L / N) ^ 2) χ) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * g * (((L / N : ℝ) : ℂ) ^ 2 * ∑ x, ((χ x : ℂ) ^ 3 - 3 * v * χ x + (c + ∑ t, ε t * (F t x : ℂ)) * χ x)))) =
      tcst N g L c * Complex.exp (∑ t, ε t * kT N g (L / N) c F t) * ∫ χ : Site N → ℝ, ((Real.exp (-TorusField.lapQ ((L / N) ^ 2) χ) : ℝ) : ℂ) *
        (wA g (L / N) v (3 * (g * c.im)) (c.re + 3 * (g * c.im) ^ 2) χ * Complex.exp (∑ t, ε t * YL g (L / N) F t χ)) := by
    rw [← integral_const_mul, ← integral_add_right_eq_self (μ := (volume : Measure (Site N → ℝ))) _ (fun _ => g * c.im)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun χ => translate_src hL g v c F ε χ)
  have e1 : TorusField.latZ g L (TorusField.lapLaw N L) v (fun x => c + ∑ t, ε t * (F t x : ℂ)) =
      ∫ φ, Complex.exp (-(Complex.I * g * (((L / N : ℝ) : ℂ) ^ 2 * ∑ x, ((φ x : ℂ) ^ 3 - 3 * v * φ x + (c + ∑ t, ε t * (F t x : ℂ)) * φ x))))
        ∂TorusField.lapLaw N L := by
    rw [TorusField.latZ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
    beta_reduce; push_cast; rfl
  rw [e1, TorusField.integral_lapLaw hL, TorusField.integral_lapLaw hL, hint, mul_div_assoc]

/-- The expectation in the free lattice field in terms of the independent variables. -/
lemma lap_eq_PhiA {s : ℝ} (hD : Data M r q s a) (g β ζ : ℝ) (F : ι → Site (M * r) → ℝ) (ε : ι → ℂ) :
    ∫ φ, wA g a ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2) β ζ φ * Complex.exp (∑ t, ε t * YL g a F t φ)
      ∂TorusField.lapLaw (M * r) (M * s) =
    PhiA (XL M r q g (fun t x => a ^ 2 * F t x) fun _ => M) (gam (Fin M × Site (M * r))) (AL (ι := ι) M r q a g (fun _ => β) (fun _ => ζ) fun _ => M) ε := by
  have hs0 : 0 < s := by linarith [hD.s1]
  have hr : (0 : ℝ) < r := hD.r0
  have hsa : s / r = a := by rw [← hD.as]; field_simp
  have hq : (q + q⁻¹) / 2 = 1 + (s / r) ^ 2 / 4 := by rw [hsa]; exact hD.hq
  rw [← fieldLaw_eq hD.q0 hD.q1 hs0 hq, fieldLaw, integral_map measurable_full.aemeasurable (measurable_wY g a _ β ζ F ε).aestronglyMeasurable, PhiA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  have h1 : wA g a ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2) β ζ (fun x => fld (amp q r M) levT M x ξ) =
      AL (ι := ι) M r q a g (fun _ => β) (fun _ => ζ) (fun _ => M) ξ := by
    unfold AL wA
    rw [prod_Fc]
    simp_rw [vr_full hD.q0 hD.q1 hs0 hq]
    refine congrArg (fun t : ℝ => Complex.exp (Complex.I * ((-(g * t) : ℝ) : ℂ))) ?_
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have h2 : ∀ t, YL g a F t (fun x => fld (amp q r M) levT M x ξ) = XL M r q g (fun t x => a ^ 2 * F t x) (fun _ : Site M ⊕ ι => M) t ξ := fun t => rfl
  rw [h1]
  simp only [h2]

/-- **The lattice partition function with sources.** -/
theorem latZ_src {s : ℝ} (hD : Data M r q s a) (g : ℝ) (c : ℂ) (F : ι → Site (M * r) → ℝ) (ε : ι → ℂ) :
    TorusField.latZ g (M * s) (TorusField.lapLaw (M * r) (M * s)) ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2)
      (fun x => c + ∑ t, ε t * (F t x : ℂ)) =
    tcst (M * r) g (M * s) c * Complex.exp (∑ t, ε t * kT (M * r) g a c F t) *
      PhiA (XL M r q g (fun t x => a ^ 2 * F t x) fun _ => M) (gam (Fin M × Site (M * r)))
        (AL (ι := ι) M r q a g (fun _ => 3 * (g * c.im)) (fun _ => c.re + 3 * (g * c.im) ^ 2) fun _ => M) ε := by
  have hs0 : 0 < s := by linarith [hD.s1]
  have hr : (0 : ℝ) < r := hD.r0
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have haN : (M : ℝ) * s / ((M * r : ℕ) : ℝ) = a := by rw [← hD.as]; push_cast; field_simp
  have h1 := latZ_src_lap (N := M * r) (L := M * s) (by positivity) g ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2) c F ε
  rw [haN, lap_eq_PhiA hD] at h1
  exact h1

/-- The lattice partition function on the torus of side `M s` with `M r` points on a side, for the function `c + ∑ ε t F t`. -/
noncomputable def ZL (M r : ℕ) [NeZero M] [NeZero r] (s g : ℝ) (c : ℂ) (F : ι → Site (M * r) → ℝ) (ε : ι → ℂ) : ℂ :=
  TorusField.latZ g (M * s) (TorusField.lapLaw (M * r) (M * s)) ((∑ k : Site (M * r), TorusField.lapSpec (M * s) k) / (M * s) ^ 2)
    (fun x => c + ∑ t, ε t * (F t x : ℂ))

/-- The expectation of the squares and the sources that belongs to `ZL`. -/
noncomputable def GF (M r : ℕ) [NeZero M] [NeZero r] (q a g : ℝ) (c : ℂ) (F : ι → Site (M * r) → ℝ) : (ι → ℂ) → ℂ :=
  GS M r q a g (fun _ => 3 * (g * c.im)) (fun _ => c.re + 3 * (g * c.im) ^ 2) (fun t x => a ^ 2 * F t x) fun _ => M

lemma ZL_eq {s : ℝ} (hD : Data M r q s a) (g : ℝ) (c : ℂ) (F : ι → Site (M * r) → ℝ) (ε : ι → ℂ) :
    ZL M r s g c F ε = tcst (M * r) g (M * s) c * Complex.exp (srcL (fun t (_ : Unit) => kT (M * r) g a c F t) () ε) *
      PhiA (XL M r q g (fun t x => a ^ 2 * F t x) fun _ => M) (gam (Fin M × Site (M * r)))
        (AL (ι := ι) M r q a g (fun _ => 3 * (g * c.im)) (fun _ => c.re + 3 * (g * c.im) ^ 2) fun _ => M) ε := by
  rw [srcL_apply]; exact latZ_src hD g c F ε

lemma analytic_ZL {s : ℝ} (hD : Data M r q s a) (g : ℝ) (c : ℂ) (F : ι → Site (M * r) → ℝ) : AnalyticOnNhd ℂ (ZL M r s g c F) Set.univ := by
  have h1 : ZL M r s g c F = fun ε => tcst (M * r) g (M * s) c * Complex.exp (srcL (fun t (_ : Unit) => kT (M * r) g a c F t) () ε) *
      PhiA (XL M r q g (fun t x => a ^ 2 * F t x) fun _ => M) (gam (Fin M × Site (M * r)))
        (AL (ι := ι) M r q a g (fun _ => 3 * (g * c.im)) (fun _ => c.re + 3 * (g * c.im) ^ 2) fun _ => M) ε := funext fun ε => ZL_eq hD g c F ε
  rw [h1]
  intro ε hε
  exact (analyticAt_const.mul ((ContinuousLinearMap.analyticAt _ ε).cexp)).mul (analytic_PhiA (expMom_XL _) (amp_AL _) ε hε)

lemma tcst_ne_zero (N : ℕ) (g L : ℝ) (c : ℂ) : tcst N g L c ≠ 0 := by rw [← norm_ne_zero_iff, norm_tcst]; exact (Real.exp_pos _).ne'

/-- **The derivatives of the logarithm of the lattice partition function with sources.** -/
theorem mixed_ZL {s : ℝ} (hD : Data M r q s a) (g : ℝ) (c : ℂ) (F : ι → Site (M * r) → ℝ) {l : List ι} (hl : l.Nodup) (h0 : GF M r q a g c F 0 ≠ 0) :
    mixed l (fun ε => Complex.log (ZL M r s g c F ε / ZL M r s g c F 0)) 0 =
      mixed l (fun ε => srcL (fun t (_ : Unit) => kT (M * r) g a c F t) () ε) 0 +
        mixed l (fun ε => Complex.log (GF M r q a g c F ε / GF M r q a g c F 0)) 0 := by
  unfold GF at h0 ⊢
  rw [GS_eq_PolA] at h0 ⊢
  exact mixed_log_repr (expMom_XL _) (amp_AL _) h0 _ (tcst_ne_zero _ _ _ _) (ZL_eq hD g c F) hl

end Lattice

end ClusterExpansion

end Part3

section Part4

/-!
## Truncated functions on the lattice

`TL` is the derivative of `log ZL[c + ∑ ε t F t]` at `ε = 0`, every source of the list `l` once. The bounds are uniform in the torus and
the lattice: `TL` is bounded; it decays exponentially with the distance of two sources; and it is almost the same on two tori that
contain the same block of squares around the sources.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open FalseVacuum (pd mixed srcBall)
open scoped ENNReal NNReal

namespace ClusterExpansion

section Truncated

variable {M r : ℕ} [NeZero M] [NeZero r] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The truncated function on the lattice. -/
noncomputable def TL (M r : ℕ) [NeZero M] [NeZero r] (s g : ℝ) (c : ℂ) (F : ι → Site (M * r) → ℝ) (l : List ι) : ℂ :=
  mixed l (fun ε => Complex.log (ZL M r s g c F ε / ZL M r s g c F 0)) 0

/-- The sources on the lattice: `|F| ≤ 1`, support at distance at most one from the square `P t`. -/
structure LatSrc (M r : ℕ) [NeZero M] [NeZero r] (P : ι → Site M) (F : ι → Site (M * r) → ℝ) : Prop where
  le_one : ∀ t x, |F t x| ≤ 1
  supp : ∀ t x, F t x ≠ 0 → dsq (P t) (sqr x) ≤ 1

lemma norm_le_of_mem_srcBall {κ : ℝ} {ε : ι → ℂ} (h : ε ∈ srcBall κ) (t : ι) : ‖ε t‖ ≤ κ := by
  have h1 : ∑ j, ‖ε j‖ < κ := h
  exact (single_le_sum (f := fun j => ‖ε j‖) (fun _ _ => norm_nonneg _) (mem_univ t)).trans h1.le

/-- The sum of the weights of a source. -/
lemma sum_abs_src_le {q s a : ℝ} (hD : Data M r q s a) {P : ι → Site M} {F : ι → Site (M * r) → ℝ} (hF : LatSrc M r P F) (t : ι) :
    ∑ x, a ^ 2 * |F t x| ≤ 36 := by
  have h1 : ∀ x, a ^ 2 * |F t x| ≤ ∑ k ∈ univ.filter (fun k : Site M => dsq (P t) k ≤ 1), if sqr x = k then a ^ 2 else 0 := fun x => by
    by_cases h : F t x = 0
    · rw [h, abs_zero, mul_zero]
      exact sum_nonneg fun k _ => by split_ifs <;> positivity
    · have hm : sqr x ∈ univ.filter fun k : Site M => dsq (P t) k ≤ 1 := mem_filter.2 ⟨mem_univ _, hF.supp t x h⟩
      rw [sum_ite_eq (univ.filter fun k : Site M => dsq (P t) k ≤ 1) (sqr x), ite_eq_left hm]
      exact mul_le_of_le_one_right (by positivity) (hF.le_one t x)
  calc ∑ x, a ^ 2 * |F t x| ≤ ∑ x, ∑ k ∈ univ.filter (fun k : Site M => dsq (P t) k ≤ 1), if sqr x = k then a ^ 2 else 0 := sum_le_sum fun x _ => h1 x
    _ = ∑ k ∈ univ.filter (fun k : Site M => dsq (P t) k ≤ 1), ((univ.filter fun x : Site (M * r) => sqr x = k).card : ℝ) * a ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ _k ∈ univ.filter (fun k : Site M => dsq (P t) k ≤ 1), (r : ℝ) ^ 2 * a ^ 2 := by
        refine sum_le_sum fun k _ => ?_
        gcongr
        exact_mod_cast card_sqr_le k
    _ = ((univ.filter fun k : Site M => dsq (P t) k ≤ 1).card : ℝ) * ((r : ℝ) ^ 2 * a ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 9 * ((r : ℝ) ^ 2 * a ^ 2) := by
        gcongr
        have := card_dsq_le (P t) 1
        norm_num at this
        exact_mod_cast this
    _ ≤ 36 := by linarith [hD.ar]

lemma norm_kT_le {q s a g : ℝ} (hD : Data M r q s a) {P : ι → Site M} {F : ι → Site (M * r) → ℝ} (hF : LatSrc M r P F) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    {c : ℂ} (hc : ‖c‖ ≤ 2) (t : ι) : ‖kT (M * r) g a c F t‖ ≤ 72 := by
  have h1 : |c.im| ≤ 2 := (Complex.abs_im_le_norm c).trans hc
  have h2 : |∑ x, a ^ 2 * F t x| ≤ 36 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (sum_abs_src_le hD hF t))
    exact sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (by positivity)]
  rw [kT, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hg, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_nonneg hg]
  calc g * (g * |c.im| * |∑ x, a ^ 2 * F t x|) ≤ 1 * (1 * 2 * 36) := by gcongr
    _ = 72 := by norm_num

/-- **Uniform bounds of the truncated functions on the lattice.** The number `g₀` does not depend on the number `N` of the sources. -/
theorem TL_bounds : ∃ g₀ : ℝ, 0 < g₀ ∧ g₀ ≤ 1 ∧ ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι = N →
    ∀ (M r : ℕ) [NeZero M] [NeZero r] (q s a : ℝ), Data M r q s a → ∀ (P : ι → Site M) (F : ι → Site (M * r) → ℝ), LatSrc M r P F →
    ∀ g : ℝ, 0 ≤ g → g ≤ g₀ → ∀ c : ℂ, ‖c‖ ≤ 2 → ∀ l : List ι, l.Nodup → l.length ≤ N → ∀ t ∈ l,
      ‖TL M r s g c F l‖ ≤ K ∧ (∀ t' ∈ l, t' ≠ t → ‖TL M r s g c F l‖ ≤ K * Real.exp (-((dsq (P t') (P t) : ℝ) / 48))) ∧
      ∀ (M' : ℕ) [NeZero M'], Data M' r q s a → ∀ (P' : ι → Site M') (F' : ι → Site (M' * r) → ℝ), LatSrc M' r P' F' →
        ∀ l₀ D : ℕ, 1 ≤ l₀ → 2 * (2 * l₀) ≤ M → 2 * (2 * l₀) ≤ M' →
        (∀ i x, F i x ≠ 0 → cls (2 * l₀) (sqr x) = (0, 0)) → (∀ i x, F' i x ≠ 0 → cls (2 * l₀) (sqr x) = (0, 0)) →
        (∀ i u, F i (pt M (2 * l₀) r (0, 0) u) = F' i (pt M' (2 * l₀) r (0, 0) u)) →
        dsq (P t) ((l₀ : ZMod M), (l₀ : ZMod M)) ≤ D → dsq (P' t) ((l₀ : ZMod M'), (l₀ : ZMod M')) ≤ D →
        ‖TL M r s g c F l - TL M' r s g c F' l‖ ≤ K * Real.exp (-(((l₀ - 1 - D : ℕ) : ℝ) / 96)) := by
  obtain ⟨g₀, hg₀, hg₀1, H⟩ := lattice_sources 14
  refine ⟨g₀, hg₀, hg₀1, fun N => ?_⟩
  obtain ⟨κ, C, hκ, hC, H⟩ := H N
  -- the constant from the inequality of Cauchy
  set A : ℝ := ((N + 1) / κ + 1) ^ N with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (by have : 0 ≤ ((N : ℝ) + 1) / κ := by positivity
                                      linarith)
  have hAl : ∀ n : ℕ, n ≤ N → (((n : ℝ) + 1) / κ) ^ n ≤ A := fun n hn => by
    have h0 : (n : ℝ) ≤ N := by exact_mod_cast hn
    have h1 : ((n : ℝ) + 1) / κ ≤ (N + 1) / κ + 1 := by
      have : ((n : ℝ) + 1) / κ ≤ (N + 1) / κ := by gcongr
      linarith
    have h2 : (1 : ℝ) ≤ (N + 1) / κ + 1 := by have : 0 ≤ ((N : ℝ) + 1) / κ := by positivity
                                              linarith
    calc (((n : ℝ) + 1) / κ) ^ n ≤ ((N + 1) / κ + 1) ^ n := by gcongr
      _ ≤ A := pow_le_pow_right₀ h2 hn
  refine ⟨72 + 2 * A + 4 * C * A, by positivity, ?_⟩
  intro ι _ _ hcard M r _ _ q s a hD P F hF g hg hg' c hc l hl hlN t ht
  have hg1 : g ≤ 1 := hg'.trans hg₀1
  have him : |g * c.im| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hg]
    calc g * |c.im| ≤ 1 * 2 := by gcongr; exact (Complex.abs_im_le_norm c).trans hc
      _ = 2 := by norm_num
  have hb : |3 * (g * c.im)| ≤ 14 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have hz : |c.re + 3 * (g * c.im) ^ 2| ≤ 14 := by
    have h1 : |c.re| ≤ 2 := (Complex.abs_re_le_norm c).trans hc
    have h2 : (g * c.im) ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (g * c.im)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * (g * c.im) ^ 2)]; linarith
  -- the estimates for one torus
  have key : ∀ (M : ℕ) [NeZero M], Data M r q s a → ∀ (P : ι → Site M) (F : ι → Site (M * r) → ℝ), LatSrc M r P F → ∀ ε : ι → ℂ, ε ∈ srcBall κ → _ :=
    fun M _ hD P F hF ε hε => H hcard M r q s a hD (fun _ => 3 * (g * c.im)) (fun _ => c.re + 3 * (g * c.im) ^ 2) (fun _ => hb) (fun _ => hz) P
      (fun t x => a ^ 2 * F t x) (fun t x => by rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right (by positivity) (hF.le_one t x))
      (fun t x hx => hF.supp t x (right_ne_zero_of_mul hx)) g hg hg' ε (norm_le_of_mem_srcBall hε) _ rfl
  have hRB : ∀ (M : ℕ) [NeZero M], Data M r q s a → ∀ (P : ι → Site M) (F : ι → Site (M * r) → ℝ), LatSrc M r P F → RatioBound (GF M r q a g c F) t κ :=
    fun M _ hD P F hF =>
    { pos := hκ
      analytic := (analytic_GS _).mono (Set.subset_univ _)
      ne_zero := fun ε hε => (key M hD P F hF ε hε).1 _
      near_one := fun ε hε => by
        rw [GF, Rt_GS]; exact (key M hD P F hF ε hε).2.1 _ t }
  have h0 : ∀ (M : ℕ) [NeZero M], Data M r q s a → ∀ (P : ι → Site M) (F : ι → Site (M * r) → ℝ), LatSrc M r P F → GF M r q a g c F 0 ≠ 0 :=
    fun M _ hD P F hF => (hRB M hD P F hF).ne_zero 0 (zero_mem_srcBall hκ)
  have hR := hRB M hD P F hF
  have hTL := mixed_ZL hD g c F hl (h0 M hD P F hF)
  have hlin := mixed_linear_le (srcL (fun t (_ : Unit) => kT (M * r) g a c F t) ()) (C := 72) (fun j => by
    rw [srcL_apply, sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul]) (fun h => absurd (mem_univ j) h), Pi.single_eq_same, one_mul]
    exact norm_kT_le hD hF hg hg1 hc j) l
  have hE : ∀ x : ℝ, 0 < Real.exp x := Real.exp_pos
  refine ⟨?_, fun t' ht' htt => ?_, ?_⟩
  · -- the bound
    rw [TL, hTL]
    refine (norm_add_le _ _).trans ?_
    have h1 := hR.mixed_log_bounded ht
    have h2 := hAl _ hlN
    have h3 : ‖mixed l (fun ε => srcL (fun t (_ : Unit) => kT (M * r) g a c F t) () ε) 0‖ ≤ 72 := hlin.trans (by split_ifs <;> norm_num)
    have h4 : 0 ≤ 4 * C * A := by positivity
    linarith
  · -- the decay
    have hlen : ¬ l.length = 1 := fun h => by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h
      rw [hx, List.mem_singleton] at ht ht'
      exact htt (by rw [ht, ht'])
    rw [ite_eq_right hlen] at hlin
    have hδ : ∀ ε ∈ srcBall κ, ‖Rt (GF M r q a g c F) t ε - Rt (GF M r q a g c F) t (Function.update ε t' 0)‖ ≤
        Real.exp (-((dsq (P t') (P t) : ℝ) / 48)) := fun ε hε => by
      have h1 := (key M hD P F hF ε hε).2.2.1 (fun _ => M) t' t htt
      rw [GF, Rt_GS, Rt_GS_update _ htt]
      exact h1
    have h1 := hR.mixed_log_decay ht ht' hδ
    have h2 := hAl _ hlN
    have hX := hE (-((dsq (P t') (P t) : ℝ) / 48))
    rw [TL, hTL]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ 0 + 2 * Real.exp (-((dsq (P t') (P t) : ℝ) / 48)) * ((l.length + 1) / κ) ^ l.length := add_le_add hlin h1
      _ ≤ 0 + 2 * Real.exp (-((dsq (P t') (P t) : ℝ) / 48)) * A := by gcongr
      _ = 2 * A * Real.exp (-((dsq (P t') (P t) : ℝ) / 48)) := by ring
      _ ≤ (72 + 2 * A + 4 * C * A) * Real.exp (-((dsq (P t') (P t) : ℝ) / 48)) := by
          gcongr
          have h4 : 0 ≤ 4 * C * A := by positivity
          linarith
  · -- two tori
    intro M' _ hD' P' F' hF' l₀ D hl₀ hM hM' hs hs' hFF hPD hPD'
    set m : ℕ := l₀ - 1 - D with hm
    have hR' := hRB M' hD' P' F' hF'
    have hTL' := mixed_ZL hD' g c F' hl (h0 M' hD' P' F' hF')
    -- the constants from the translation are the same
    have hsum : ∀ (M : ℕ) [NeZero M] (F : ι → Site (M * r) → ℝ), 2 * (2 * l₀) ≤ M → (∀ i x, F i x ≠ 0 → cls (2 * l₀) (sqr x) = (0, 0)) →
        ∀ i, ∑ x, a ^ 2 * F i x = ∑ u, a ^ 2 * F i (pt M (2 * l₀) r (0, 0) u) := fun M _ F hM hs i => by
      have hb : 0 < M / (2 * l₀) := Nat.div_pos (by omega) (by omega)
      rw [← sum_block (l := 2 * l₀) (by omega) hb hb (b := (0, 0)) fun x => a ^ 2 * F i x,
        sum_filter_of_ne fun x _ hx => hs i x (right_ne_zero_of_mul hx)]
    have hkT : ∀ i, kT (M * r) g a c F i = kT (M' * r) g a c F' i := fun i => by
      unfold kT
      rw [hsum M F hM hs, hsum M' F' hM' hs']
      simp only [hFF]
    rw [TL, TL, hTL, hTL']
    simp only [hkT]
    rw [add_sub_add_left_eq_sub]
    -- the labels of the window
    have hwin : ∀ (M : ℕ) [NeZero M], (hD : Data M r q s a) → ∀ (P : ι → Site M) (F : ι → Site (M * r) → ℝ), LatSrc M r P F → 2 * (2 * l₀) ≤ M →
        dsq (P t) ((l₀ : ZMod M), (l₀ : ZMod M)) ≤ D → ∀ ε ∈ srcBall κ,
        ‖Rt (GF M r q a g c F) t ε - Rt (GS M r q a g (fun _ => 3 * (g * c.im)) (fun _ => c.re + 3 * (g * c.im) ^ 2) (fun t x => a ^ 2 * F t x) (nW M (2 * l₀))) t ε‖ ≤
          C * Real.exp (-((m : ℝ) / 96)) := fun M _ hD P F hF hM hPD ε hε => by
      have h1 := (key M hD P F hF ε hε).2.2.2 (fun _ => M) (nW M (2 * l₀)) t m (nW_le (by omega) hM) (fun k => by
        have h2 := window_label (ι := ι) hl₀ hM k
        have h3 := dsq_triangle k (P t) ((l₀ : ZMod M), (l₀ : ZMod M))
        omega) (fun i => by simp only [nW, Sum.elim_inr]; omega)
      rw [GF, Rt_GS, Rt_GS]
      exact h1
    have heq : ∀ ε : ι → ℂ, GS M r q a g (fun _ => 3 * (g * c.im)) (fun _ => c.re + 3 * (g * c.im) ^ 2) (fun t x => a ^ 2 * F t x) (nW M (2 * l₀)) ε =
        GS M' r q a g (fun _ => 3 * (g * c.im)) (fun _ => c.re + 3 * (g * c.im) ^ 2) (fun t x => a ^ 2 * F' t x) (nW M' (2 * l₀)) ε := fun ε =>
      PP_window_eq hD.q0 hD.q1 (l := 2 * l₀) (by omega) hM hM' (a ^ 2) (a ^ 2 * (3 * (g * c.im))) (a ^ 2 * (c.re + 3 * (g * c.im) ^ 2)) g ε
        (fun i x hx => hs i x (right_ne_zero_of_mul hx)) (fun i x hx => hs' i x (right_ne_zero_of_mul hx)) fun i u => by rw [hFF]
    have hδ : ∀ ε ∈ srcBall κ, ‖Rt (GF M r q a g c F) t ε - Rt (GF M' r q a g c F') t ε‖ ≤ 2 * C * Real.exp (-((m : ℝ) / 96)) := fun ε hε => by
      have h1 := hwin M hD P F hF hM hPD ε hε
      have h2 := hwin M' hD' P' F' hF' hM' hPD' ε hε
      have h3 : Rt (GS M r q a g (fun _ => 3 * (g * c.im)) (fun _ => c.re + 3 * (g * c.im) ^ 2) (fun t x => a ^ 2 * F t x) (nW M (2 * l₀))) t ε =
          Rt (GS M' r q a g (fun _ => 3 * (g * c.im)) (fun _ => c.re + 3 * (g * c.im) ^ 2) (fun t x => a ^ 2 * F' t x) (nW M' (2 * l₀))) t ε := by
        rw [Rt, Rt, heq, heq]
      rw [h3] at h1
      rw [norm_sub_rev] at h2
      calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (Rt (GS M' r q a g (fun _ => 3 * (g * c.im)) (fun _ => c.re + 3 * (g * c.im) ^ 2)
              (fun t x => a ^ 2 * F' t x) (nW M' (2 * l₀))) t ε) _
        _ ≤ C * Real.exp (-((m : ℝ) / 96)) + C * Real.exp (-((m : ℝ) / 96)) := add_le_add h1 h2
        _ = _ := by ring
    have h1 := hR.mixed_log_sub_le hR' ht hδ
    have h2 := hAl _ hlN
    have hX := hE (-((m : ℝ) / 96))
    refine h1.trans ?_
    calc 2 * (2 * C * Real.exp (-((m : ℝ) / 96))) * ((l.length + 1) / κ) ^ l.length ≤ 2 * (2 * C * Real.exp (-((m : ℝ) / 96))) * A := by gcongr
      _ = 4 * C * A * Real.exp (-((m : ℝ) / 96)) := by ring
      _ ≤ (72 + 2 * A + 4 * C * A) * Real.exp (-((m : ℝ) / 96)) := by gcongr; linarith

end Truncated

end ClusterExpansion

end Part4

section Part5

/-!
## The sources on the lattice

A source `f` is replaced by its means over the cells of the lattice, shifted by `b` points. With `M` squares of side `s` and `r` points
on the side of a square the lattice point next to `y` has the integer coordinates `nd r s y = round (y r/s)`, which do not depend on
`M`. The square of the source is the one that contains the point next to its center.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Finset
open TorusField (box nearest cellMean)

namespace ClusterExpansion

/-! ### Distances of points and squares -/

section Circle

variable {M r : ℕ} [NeZero M] [NeZero r]

/-- The distance of two points is at most the one of their squares plus one, times `r`. -/
lemma cd_le_sqc (a a' : ZMod (M * r)) : cd a a' ≤ (cd (sqc a) (sqc a') + 1) * r := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  set δ : ℤ := (sqc a - sqc a').valMinAbs with hδ
  have h2 : ((((a.val / r : ℕ) : ℤ) - (a'.val / r : ℕ) - δ : ℤ) : ZMod M) = 0 := by
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hδ, ZMod.coe_valMinAbs, sqc, sqc]; ring
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
  have e1 := Nat.div_add_mod a.val r
  have e2 := Nat.div_add_mod a'.val r
  have m1 := Nat.mod_lt a.val hr
  have m2 := Nat.mod_lt a'.val hr
  set k := a.val / r with hk
  set k' := a'.val / r with hk'
  set ρ := a.val % r with hρ
  set ρ' := a'.val % r with hρ'
  have h3 : ((δ * r + ((ρ : ℤ) - ρ') : ℤ) : ZMod (M * r)) = a - a' := by
    have h4 : (δ * r + ((ρ : ℤ) - ρ') : ℤ) = (a.val : ℤ) - a'.val - (M * r : ℕ) * z := by
      have e1' : (r : ℤ) * k + ρ = a.val := by exact_mod_cast e1
      have e2' : (r : ℤ) * k' + ρ' = a'.val := by exact_mod_cast e2
      have hz' : (k : ℤ) - k' - δ = M * z := hz
      push_cast
      linear_combination e1' - e2' - (r : ℤ) * hz'
    rw [h4]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have : ((M : ZMod (M * r)) * (r : ZMod (M * r))) = 0 := by
      rw [← Nat.cast_mul]; exact ZMod.natCast_self _
    rw [this]; ring
  refine (cd_le_of_int h3).trans ?_
  have h5 : δ.natAbs = cd (sqc a) (sqc a') := rfl
  rw [← h5]
  calc (δ * r + ((ρ : ℤ) - ρ')).natAbs ≤ (δ * r).natAbs + ((ρ : ℤ) - ρ').natAbs := Int.natAbs_add_le _ _
    _ ≤ δ.natAbs * r + r := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have : ((ρ : ℤ) - ρ').natAbs ≤ r := by omega
        omega
    _ = _ := by ring

end Circle

/-! ### Rounding -/

/-- The integer coordinate of the lattice point next to `u`, for the spacing `s/r`. -/
noncomputable def nd (r : ℕ) (s u : ℝ) : ℤ := round (u * r / s)

section Rounding

variable {r : ℕ} {s : ℝ}

lemma abs_nd_sub_le (hs : 0 < s) (u v : ℝ) : |((nd r s u : ℤ) : ℝ) - nd r s v| ≤ |u - v| * r / s + 1 := by
  have h1 := abs_sub_round (u * r / s)
  have h2 := abs_sub_round (v * r / s)
  have h3 : u * r / s - v * r / s = (u - v) * r / s := by ring
  have h4 : |(u - v) * r / s| = |u - v| * r / s := by
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ)), abs_of_pos hs]
  unfold nd
  calc |((round (u * r / s) : ℤ) : ℝ) - round (v * r / s)|
      = |(u * r / s - v * r / s) - (u * r / s - round (u * r / s)) + (v * r / s - round (v * r / s))| := by congr 1; ring
    _ ≤ |u * r / s - v * r / s| + |u * r / s - round (u * r / s)| + |v * r / s - round (v * r / s)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by rw [h3, h4]; linarith

lemma abs_sub_le_nd (hs : 0 < s) (u v : ℝ) : |u - v| * r / s ≤ |((nd r s u : ℤ) : ℝ) - nd r s v| + 1 := by
  have h1 := abs_sub_round (u * r / s)
  have h2 := abs_sub_round (v * r / s)
  have h3 : u * r / s - v * r / s = (u - v) * r / s := by ring
  have h4 : |(u - v) * r / s| = |u - v| * r / s := by
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ)), abs_of_pos hs]
  unfold nd
  rw [← h4, ← h3]
  calc |u * r / s - v * r / s|
      = |(((round (u * r / s) : ℤ) : ℝ) - round (v * r / s)) + (u * r / s - round (u * r / s)) - (v * r / s - round (v * r / s))| := by congr 1; ring
    _ ≤ |((round (u * r / s) : ℤ) : ℝ) - round (v * r / s)| + |u * r / s - round (u * r / s)| + |v * r / s - round (v * r / s)| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by linarith

lemma nd_zero : nd r s 0 = 0 := by simp [nd]

/-- Points in `[-ρ, ρ]` have integer coordinates smaller than `(ρ + 1) r`. -/
lemma natAbs_nd_lt (hs1 : 1 ≤ s) (hr : 3 ≤ r) {u : ℝ} {ρ : ℕ} (hu : |u| ≤ ρ) : (nd r s u).natAbs + 1 < (ρ + 1) * r := by
  have h1 := abs_nd_sub_le (r := r) (by linarith : 0 < s) u 0
  rw [nd_zero, sub_zero, Int.cast_zero, sub_zero] at h1
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : |u| * r / s ≤ ρ * r := by
    rw [div_le_iff₀ (by linarith)]
    calc |u| * r ≤ ρ * r := by gcongr
      _ ≤ ρ * r * s := le_mul_of_one_le_right (by positivity) hs1
  have h3 : (((nd r s u).natAbs : ℕ) : ℝ) = |((nd r s u : ℤ) : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h4 : ((((nd r s u).natAbs + 1 : ℕ)) : ℝ) < (((ρ + 1) * r : ℕ) : ℝ) := by
    push_cast [h3]
    rw [← Int.cast_abs, Int.cast_abs]
    linarith
  exact_mod_cast h4

end Rounding

/-! ### Cell means -/

/-- The mean of a real function over the cell of the lattice point `x`. -/
noncomputable def cm (L : ℝ) (N : ℕ) (f : ℝ × ℝ → ℝ) (x : TorusField.Site N) : ℝ :=
  ((N : ℝ) / L) ^ 2 * ∫ y in box L ∩ {y | nearest L N y = x}, f y

lemma cellMean_ofReal (L : ℝ) (N : ℕ) (f : ℝ × ℝ → ℝ) (x : TorusField.Site N) : cellMean L (fun y => (f y : ℂ)) x = (cm L N f x : ℂ) := by
  have h1 : ∫ y in box L ∩ {y | nearest L N y = x}, ((f y : ℝ) : ℂ) = ((∫ y in box L ∩ {y | nearest L N y = x}, f y : ℝ) : ℂ) := integral_ofReal
  rw [cellMean, h1, cm]; push_cast; rfl

lemma abs_cm_le {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N] {f : ℝ × ℝ → ℝ} (hf : ∀ y, |f y| ≤ 1) (x : TorusField.Site N) : |cm L N f x| ≤ 1 := by
  have h1 := TorusField.norm_cellMean_le (ζ := fun y => (f y : ℂ)) hL (B := 1) (fun y => by rw [Complex.norm_real]; exact hf y) x
  rwa [cellMean_ofReal, Complex.norm_real] at h1

lemma exists_of_cm_ne_zero {L : ℝ} {N : ℕ} {f : ℝ × ℝ → ℝ} {x : TorusField.Site N} (h : cm L N f x ≠ 0) : ∃ y, f y ≠ 0 ∧ nearest L N y = x := by
  by_contra hcon
  push Not at hcon
  refine h ?_
  rw [cm, setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_, mul_zero]
  by_contra h1
  exact hcon y h1 hy.2

section Sources

variable {M r : ℕ} [NeZero M] [NeZero r] {s : ℝ} {ι : Type}

lemma nearest_eq_nd (hs : 0 < s) (y : ℝ × ℝ) :
    nearest (M * s) (M * r) y = (((nd r s y.1 : ℤ) : ZMod (M * r)), ((nd r s y.2 : ℤ) : ZMod (M * r))) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h1 : ∀ u : ℝ, u * ((M * r : ℕ) : ℝ) / (M * s) = u * r / s := fun u => by push_cast; field_simp
  unfold nearest nd
  rw [h1, h1]

/-- The means of the sources, shifted by `b` points in both directions. -/
noncomputable def Fs (M r : ℕ) (s : ℝ) (f : ι → ℝ × ℝ → ℝ) (b : ℕ) (t : ι) (x : Site (M * r)) : ℝ :=
  cm (M * s) (M * r) (f t) (x - ((b : ZMod (M * r)), (b : ZMod (M * r))))

/-- The squares of the sources with the centers `p t`. -/
noncomputable def Ps (M r : ℕ) (s : ℝ) (p : ι → ℝ × ℝ) (b : ℕ) (t : ι) : Site M :=
  sqr ((((nd r s (p t).1 + b : ℤ) : ZMod (M * r)), ((nd r s (p t).2 + b : ℤ) : ZMod (M * r))) : Site (M * r))

variable {f : ι → ℝ × ℝ → ℝ} {p : ι → ℝ × ℝ}

/-- A point with a nonzero mean is next to a point of the support. -/
lemma exists_of_Fs_ne_zero (hs : 0 < s) {b : ℕ} {t : ι} {x : Site (M * r)} (h : Fs M r s f b t x ≠ 0) :
    ∃ y, f t y ≠ 0 ∧ x.1 = ((nd r s y.1 + b : ℤ) : ZMod (M * r)) ∧ x.2 = ((nd r s y.2 + b : ℤ) : ZMod (M * r)) := by
  obtain ⟨y, hy, h1⟩ := exists_of_cm_ne_zero h
  rw [nearest_eq_nd hs] at h1
  have e1 := congrArg Prod.fst h1
  have e2 := congrArg Prod.snd h1
  simp only [Prod.fst_sub, Prod.snd_sub] at e1 e2
  refine ⟨y, hy, ?_, ?_⟩
  · push_cast; rw [e1]; ring
  · push_cast; rw [e2]; ring

/-- The sources on the lattice have support near their squares. -/
theorem latSrc_Fs (hs1 : 1 ≤ s) (hr : 3 ≤ r) (hf : ∀ t y, |f t y| ≤ 1) (hp : ∀ t y, f t y ≠ 0 → |(p t).1 - y.1| ≤ 1 / 2 ∧ |(p t).2 - y.2| ≤ 1 / 2)
    (b : ℕ) : LatSrc M r (Ps M r s p b) (Fs M r s f b) where
  le_one t x := abs_cm_le (by have : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
                              nlinarith) (hf t) _
  supp t x hx := by
    have hs0 : 0 < s := by linarith
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    obtain ⟨y, hy, h1, h2⟩ := exists_of_Fs_ne_zero hs0 hx
    obtain ⟨a1, a2⟩ := hp t y hy
    have key : ∀ {u v : ℝ} {x : ZMod (M * r)}, |u - v| ≤ 1 / 2 → x = ((nd r s v + b : ℤ) : ZMod (M * r)) →
        cd (sqc ((nd r s u + b : ℤ) : ZMod (M * r))) (sqc x) ≤ 1 := by
      intro u v x huv hx
      refine cd_sqc_le (j := 0) (lt_of_le_of_lt (cd_le_of_int (z := nd r s u - nd r s v) ?_) ?_)
      · rw [hx]; push_cast; ring
      · have h3 := abs_nd_sub_le (r := r) hs0 u v
        have h4 : |u - v| * r / s ≤ r / 2 := by
          rw [div_le_iff₀ hs0]
          calc |u - v| * r ≤ 1 / 2 * r := by gcongr
            _ = r / 2 * 1 := by ring
            _ ≤ r / 2 * s := by gcongr
        have h5 : (((nd r s u - nd r s v).natAbs : ℕ) : ℝ) = |((nd r s u : ℤ) : ℝ) - nd r s v| := by
          rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
        have h6 : (((nd r s u - nd r s v).natAbs : ℕ) : ℝ) < (((0 + 1) * r : ℕ) : ℝ) := by
          rw [h5]; push_cast; linarith
        exact_mod_cast h6
    exact max_le (key a1 h1) (key a2 h2)

/-! ### Distances of the squares of two sources -/

/-- On the circle: the distance of two points of the plane is at most twice the distance of their squares plus twelve. -/
lemma dist_le_cd (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hr : 3 ≤ r) (hM : 16 ≤ M) {u v : ℝ} (hu : |u| ≤ M * s / 4 + 1) (hv : |v| ≤ M * s / 4 + 1) :
    |u - v| ≤ 2 * (cd (sqc ((nd r s u : ℤ) : ZMod (M * r))) (sqc ((nd r s v : ℤ) : ZMod (M * r))) : ℝ) + 12 := by
  have hs0 : 0 < s := by linarith
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hM' : (16 : ℝ) ≤ M := by exact_mod_cast hM
  set a : ZMod (M * r) := ((nd r s u : ℤ) : ZMod (M * r)) with ha
  set a' : ZMod (M * r) := ((nd r s v : ℤ) : ZMod (M * r)) with ha'
  set j := cd (sqc a) (sqc a') with hj
  have h1 : cd a a' ≤ (j + 1) * r := cd_le_sqc a a'
  set δ : ℤ := (a - a').valMinAbs with hδ
  have h2 : δ.natAbs = cd a a' := rfl
  have h3 : ((nd r s u - nd r s v - δ : ℤ) : ZMod (M * r)) = 0 := by
    push_cast; rw [hδ, ZMod.coe_valMinAbs]; ring
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3
  have h4 : δ.natAbs ≤ M * r / 2 := cd_le_half a a'
  -- real versions
  set Z : ℝ := ((nd r s u : ℤ) : ℝ) - nd r s v with hZ
  have hz' : Z = δ + ((M * r : ℕ) : ℝ) * z := by
    have : ((nd r s u - nd r s v - δ : ℤ) : ℝ) = (((M * r : ℕ) * z : ℤ) : ℝ) := by exact_mod_cast hz
    push_cast at this ⊢
    linarith
  have hδr : |(δ : ℝ)| ≤ (M * r : ℝ) / 2 := by
    have e : |(δ : ℝ)| = ((δ.natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e, le_div_iff₀ (by norm_num)]
    have := Nat.div_mul_le_self (M * r) 2
    exact_mod_cast (Nat.mul_le_mul_right 2 h4).trans this
  have hδj : |(δ : ℝ)| ≤ (j + 1) * r := by
    have e : |(δ : ℝ)| = ((δ.natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e, h2]; exact_mod_cast h1
  have huv : |u - v| ≤ M * s / 2 + 2 := by
    calc |u - v| ≤ |u| + |v| := abs_sub _ _
      _ ≤ _ := by linarith
  have hZle : |Z| ≤ M * r / 2 + 2 * r + 1 := by
    have h5 := abs_nd_sub_le (r := r) hs0 u v
    have h6 : |u - v| * r / s ≤ M * r / 2 + 2 * r := by
      rw [div_le_iff₀ hs0]
      calc |u - v| * r ≤ (M * s / 2 + 2) * r := by gcongr
        _ = M * r / 2 * s + 2 * r * 1 := by ring
        _ ≤ M * r / 2 * s + 2 * r * s := by gcongr
        _ = _ := by ring
    linarith
  have hMr : (16 : ℝ) * r ≤ M * r := by gcongr
  -- the representative
  have hZδ : |Z| ≤ (j + 1) * r + 4 * r + 2 := by
    push_cast at hz'
    rcases lt_trichotomy z 0 with h0 | h0 | h0
    · have hz1 : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      have h7 : Z ≤ -(M * r / 2) := by
        rw [hz']
        have := (abs_le.1 hδr).2
        nlinarith
      have h8 : -(M * r / 2 + 2 * r + 1) ≤ Z := (abs_le.1 hZle).1
      have h9 : δ ≥ (M * r / 2 - 2 * r - 1 : ℝ) := by
        have : Z ≤ δ - M * r := by rw [hz']; nlinarith
        linarith
      have h10 : (M * r / 2 - 2 * r - 1 : ℝ) ≤ (j + 1) * r := h9.trans ((le_abs_self _).trans hδj)
      linarith
    · rw [h0] at hz'
      rw [hz', Int.cast_zero, mul_zero, add_zero]; linarith
    · have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast h0
      have h9 : δ ≤ -(M * r / 2 - 2 * r - 1 : ℝ) := by
        have h11 : δ + M * r ≤ Z := by rw [hz']; nlinarith
        have h12 := (abs_le.1 hZle).2
        linarith
      have h10 : (M * r / 2 - 2 * r - 1 : ℝ) ≤ (j + 1) * r := by
        have := (neg_le_abs (δ : ℝ)).trans hδj
        linarith
      linarith
  have h13 := abs_sub_le_nd (r := r) hs0 u v
  have h14 : |u - v| * r / s ≤ (j + 6) * r := by
    calc |u - v| * r / s ≤ |Z| + 1 := h13
      _ ≤ (j + 1) * r + 4 * r + 3 := by linarith
      _ ≤ (j + 6) * r := by nlinarith
  rw [div_le_iff₀ hs0] at h14
  have h15 : |u - v| * r ≤ ((j + 6) * s) * r := by linarith
  have h16 := le_of_mul_le_mul_right h15 (by linarith)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- **The squares of far sources are far.** -/
theorem dist_le_dsq (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hr : 3 ≤ r) (hM : 16 ≤ M) {t t' : ι} (h : ∀ i : ι, i = t ∨ i = t' → |(p i).1| ≤ M * s / 4 + 1 ∧ |(p i).2| ≤ M * s / 4 + 1) :
    dist (p t') (p t) ≤ 2 * (dsq (Ps M r s p 0 t') (Ps M r s p 0 t) : ℝ) + 12 := by
  have h1 := dist_le_cd (M := M) (r := r) hs1 hs2 hr hM (h t' (Or.inr rfl)).1 (h t (Or.inl rfl)).1
  have h2 := dist_le_cd (M := M) (r := r) hs1 hs2 hr hM (h t' (Or.inr rfl)).2 (h t (Or.inl rfl)).2
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have e : ∀ i, Ps M r s p 0 i = (sqc ((nd r s (p i).1 : ℤ) : ZMod (M * r)), sqc ((nd r s (p i).2 : ℤ) : ZMod (M * r))) := fun i => by
    simp [Ps, sqr]
  rw [e, e]
  unfold dsq
  simp only []
  push_cast
  exact max_le (h1.trans (by gcongr; exact le_max_left _ _)) (h2.trans (by gcongr; exact le_max_right _ _))

/-! ### The window -/

/-- With the shift by `l₀` squares the squares of the sources are near the square `(l₀, l₀)`. -/
theorem dsq_center (hs1 : 1 ≤ s) (hr : 3 ≤ r) {l₀ ρ : ℕ} (hl : l₀ < M) {t : ι} (h1 : |(p t).1| ≤ ρ) (h2 : |(p t).2| ≤ ρ) :
    dsq (Ps M r s p (l₀ * r) t) ((l₀ : ZMod M), (l₀ : ZMod M)) ≤ ρ + 1 := by
  have hr0 : 0 < r := by omega
  have hc : sqc ((l₀ * r : ℕ) : ZMod (M * r)) = (l₀ : ZMod M) := by
    rw [sqc, ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right hl hr0), Nat.mul_div_cancel _ hr0]
  have key : ∀ {u : ℝ}, |u| ≤ ρ → cd (sqc ((nd r s u + (l₀ * r : ℕ) : ℤ) : ZMod (M * r))) (l₀ : ZMod M) ≤ ρ + 1 := fun {u} hu => by
    rw [← hc]
    refine cd_sqc_le (lt_of_le_of_lt (cd_le_of_int (z := nd r s u) ?_) (by have := natAbs_nd_lt hs1 hr hu; omega))
    push_cast; ring
  exact max_le (key h1) (key h2)

/-- With the shift by `l₀` squares the sources lie in the block `(0, 0)` of `2 l₀ × 2 l₀` squares. -/
theorem cls_Fs (hs1 : 1 ≤ s) (hr : 3 ≤ r) {l₀ ρ : ℕ} (hl : ρ + 1 ≤ l₀) (hM : 2 * l₀ ≤ M) (hsupp : ∀ t y, f t y ≠ 0 → |y.1| ≤ ρ ∧ |y.2| ≤ ρ) (t : ι)
    (x : Site (M * r)) (hx : Fs M r s f (l₀ * r) t x ≠ 0) : cls (2 * l₀) (sqr x) = (0, 0) := by
  have hr0 : 0 < r := by omega
  obtain ⟨y, hy, h1, h2⟩ := exists_of_Fs_ne_zero (by linarith) hx
  obtain ⟨a1, a2⟩ := hsupp t y hy
  have key : ∀ {u : ℝ} {x : ZMod (M * r)}, |u| ≤ ρ → x = ((nd r s u + (l₀ * r : ℕ) : ℤ) : ZMod (M * r)) → (sqc x).val / (2 * l₀) = 0 := by
    intro u x hu hx
    have h3 := natAbs_nd_lt hs1 hr hu
    have h4 : (ρ + 1) * r ≤ l₀ * r := Nat.mul_le_mul_right r hl
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = nd r s u + (l₀ * r : ℕ) := ⟨(nd r s u + (l₀ * r : ℕ)).toNat, Int.toNat_of_nonneg (by omega)⟩
    have h5 : n < 2 * l₀ * r := by
      have : 2 * l₀ * r = l₀ * r + l₀ * r := by ring
      omega
    have h6 : 2 * l₀ * r ≤ M * r := Nat.mul_le_mul_right r hM
    rw [hx, ← hn, Int.cast_natCast, sqc_val, ZMod.val_natCast_of_lt (by omega), Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_lt (by rw [mul_comm r]; exact h5)
  exact Prod.ext (key a1 h1) (key a2 h2)

/-- The mean over the cell with the integer coordinates `z`, for a function with support in the box. -/
lemma cm_eq (hs0 : 0 < s) {f : ℝ × ℝ → ℝ} {z : ℤ × ℤ} (hbox : ∀ y, f y ≠ 0 → y ∈ box (M * s))
    (hz : ∀ y, f y ≠ 0 → (nd r s y.1 - z.1).natAbs < M * r ∧ (nd r s y.2 - z.2).natAbs < M * r) :
    cm (M * s) (M * r) f ((z.1 : ZMod (M * r)), (z.2 : ZMod (M * r))) = ((r : ℝ) / s) ^ 2 * ∫ y in {y : ℝ × ℝ | nd r s y.1 = z.1 ∧ nd r s y.2 = z.2}, f y := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h1 : (((M * r : ℕ) : ℝ) / (M * s)) = r / s := by push_cast; field_simp
  rw [cm, h1]
  congr 1
  have hround : Measurable fun u : ℝ => nd r s u := by
    unfold nd; simp_rw [round_eq]; exact Int.measurable_floor.comp (by fun_prop)
  have hmB : MeasurableSet {y : ℝ × ℝ | nd r s y.1 = z.1 ∧ nd r s y.2 = z.2} :=
    (measurableSet_eq_fun (hround.comp measurable_fst) measurable_const).inter (measurableSet_eq_fun (hround.comp measurable_snd) measurable_const)
  have hmA : MeasurableSet (box (M * s) ∩ {y | nearest (M * s) (M * r) y = ((z.1 : ZMod (M * r)), (z.2 : ZMod (M * r)))}) :=
    (measurableSet_Ioc.prod measurableSet_Ioc).inter (TorusField.measurableSet_nearest _ _ _)
  rw [← integral_indicator hmA, ← integral_indicator hmB]
  congr 1
  ext y
  by_cases hy : f y = 0
  · simp [Set.indicator, hy]
  · have h2 := hbox y hy
    obtain ⟨z1, z2⟩ := hz y hy
    have key : ∀ {m n : ℤ}, (m - n).natAbs < M * r → (((m : ℤ) : ZMod (M * r)) = ((n : ℤ) : ZMod (M * r)) ↔ m = n) := fun {m n} hmn => by
      constructor
      · intro h
        have h3 : ((m - n : ℤ) : ZMod (M * r)) = 0 := by push_cast; rw [h, sub_self]
        have h4 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3) (by rwa [Int.natAbs_natCast])
        omega
      · intro h; rw [h]
    have h5 : y ∈ box (M * s) ∩ {y | nearest (M * s) (M * r) y = ((z.1 : ZMod (M * r)), (z.2 : ZMod (M * r)))} ↔
        y ∈ {y : ℝ × ℝ | nd r s y.1 = z.1 ∧ nd r s y.2 = z.2} := by
      simp only [Set.mem_inter_iff, h2, true_and, Set.mem_ofPred_eq]
      rw [nearest_eq_nd hs0, Prod.ext_iff]
      simp only []
      rw [key z1, key z2]
    by_cases h6 : y ∈ {y : ℝ × ℝ | nd r s y.1 = z.1 ∧ nd r s y.2 = z.2}
    · rw [Set.indicator_of_mem (h5.2 h6), Set.indicator_of_mem h6]
    · rw [Set.indicator_of_notMem (mt h5.1 h6), Set.indicator_of_notMem h6]

/-- **The sources in the window are the same on two tori.** -/
theorem Fs_window {M' : ℕ} [NeZero M'] (hs1 : 1 ≤ s) (hr : 3 ≤ r) {l₀ ρ : ℕ} (hl : ρ + 1 ≤ l₀) (hM : 2 * (2 * l₀) ≤ M) (hM' : 2 * (2 * l₀) ≤ M')
    (hsupp : ∀ t y, f t y ≠ 0 → |y.1| ≤ ρ ∧ |y.2| ≤ ρ) (t : ι) (u : Fin (2 * l₀ * r) × Fin (2 * l₀ * r)) :
    Fs M r s f (l₀ * r) t (pt M (2 * l₀) r (0, 0) u) = Fs M' r s f (l₀ * r) t (pt M' (2 * l₀) r (0, 0) u) := by
  have hs0 : 0 < s := by linarith
  have key : ∀ (M : ℕ) [NeZero M], 2 * (2 * l₀) ≤ M → Fs M r s f (l₀ * r) t (pt M (2 * l₀) r (0, 0) u) =
      ((r : ℝ) / s) ^ 2 * ∫ y in {y : ℝ × ℝ | nd r s y.1 = (u.1 : ℤ) - (l₀ * r : ℕ) ∧ nd r s y.2 = (u.2 : ℤ) - (l₀ * r : ℕ)}, f t y := by
    intro M _ hM
    have hMr : 2 * (2 * l₀) * r ≤ M * r := Nat.mul_le_mul_right r hM
    have e1 : (pt M (2 * l₀) r (0, 0) u - (((l₀ * r : ℕ) : ZMod (M * r)), ((l₀ * r : ℕ) : ZMod (M * r))) : Site (M * r)) =
        ((((u.1 : ℤ) - (l₀ * r : ℕ) : ℤ) : ZMod (M * r)), (((u.2 : ℤ) - (l₀ * r : ℕ) : ℤ) : ZMod (M * r))) := by
      refine Prod.ext ?_ ?_
      · simp only [pt, Prod.fst_sub]; push_cast; ring
      · simp only [pt, Prod.snd_sub]; push_cast; ring
    rw [Fs, e1]
    have hlt : (ρ + 1) * r ≤ l₀ * r := Nat.mul_le_mul_right r hl
    have h4 : 2 * (2 * l₀) * r = 4 * (l₀ * r) := by ring
    have h5 : 2 * l₀ * r = 2 * (l₀ * r) := by ring
    refine cm_eq hs0 (z := ((u.1 : ℤ) - (l₀ * r : ℕ), (u.2 : ℤ) - (l₀ * r : ℕ))) (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨a1, a2⟩ := hsupp t y hy
      have hMs : (2 * ρ + 1 : ℝ) < M * s := by
        have h6 : 2 * ρ + 1 < M := by omega
        have h7 : ((2 * ρ + 1 : ℕ) : ℝ) < M := by exact_mod_cast h6
        push_cast at h7
        have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
        nlinarith
      have b1 := abs_le.1 a1
      have b2 := abs_le.1 a2
      exact ⟨⟨by linarith [b1.1], by linarith [b1.2]⟩, ⟨by linarith [b2.1], by linarith [b2.2]⟩⟩
    · obtain ⟨a1, a2⟩ := hsupp t y hy
      have b1 := natAbs_nd_lt hs1 hr a1
      have b2 := natAbs_nd_lt hs1 hr a2
      have c1 := u.1.2
      have c2 := u.2.2
      simp only []
      constructor <;> omega
  rw [key M hM, key M' hM']

end Sources

end ClusterExpansion

end Part5

section Part6

/-!
## The continuum limit of the truncated functions

* `norm_latZ_le`: a bound of the lattice partition function for complex sources, uniform in the lattice;
* `tendsto_latZ_src`: the lattice partition functions with sources converge, for sides `L_n → L` and constants `c_n → c`;
* `tendsto_TL`: the truncated functions on the lattice converge to the one on the torus, `TT`;
* `tendsto_TT`: `TT` is a continuous function of the side and of the constant.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open FalseVacuum (pd mixed srcBall)
open TorusField (box nearest cellMean latZ lapLaw lapSpec ZT srcFun noise lfield specCov)

namespace ClusterExpansion

/-! ### A uniform bound -/

section Bound

variable {N : ℕ} [NeZero N]

lemma lapSpec_le_one (L : ℝ) (k : TorusField.Site N) : lapSpec L k ≤ 1 := by
  unfold TorusField.lapSpec
  refine inv_le_one_of_one_le₀ ?_
  have : 0 ≤ 4 * ((N : ℝ) / L) ^ 2 * (Real.sin (Real.pi * k.1.valMinAbs / N) ^ 2 + Real.sin (Real.pi * k.2.valMinAbs / N) ^ 2) := by positivity
  linarith

/-- The law of the lattice field as the law of a sum over independent modes. -/
lemma map_lfield {L : ℝ} (hL : 0 < L) : (noise.map fun (ξ : TorusField.Noise) (x : TorusField.Site N) => lfield L (lapSpec L) ξ x) = lapLaw N L :=
  (TorusField.isGaussianCov_lfield L (fun k => TorusField.lapSpec_nonneg L k) fun k => TorusField.lapSpec_neg L k).unique
    (TorusField.isGaussianCov_lapLaw hL)

/-- **A bound of the lattice partition function for complex functions**, uniform in the lattice. -/
theorem norm_latZ_le {L : ℝ} (hL : 0 < L) (g v : ℝ) {ζ : TorusField.Site N → ℂ} {B : ℝ} (hB : ∀ x, ‖ζ x‖ ≤ B) :
    ‖latZ g L (lapLaw N L) v ζ‖ ≤ Real.exp (L ^ 2 * B ^ 2 * g ^ 2 / 2) := by
  have hc : Continuous fun φ : TorusField.Site N → ℝ =>
      Complex.exp (-(Complex.I * g * (((L : ℂ) / N) ^ 2 * ∑ x, ((φ x : ℂ) ^ 3 - 3 * v * φ x + ζ x * φ x)))) := by fun_prop
  rw [TorusField.latZ, ← map_lfield hL, integral_map (TorusField.measurable_lfield L _).aemeasurable hc.aestronglyMeasurable]
  have h1 := TorusField.exp_im_llin_le (s := lapSpec L) hL.ne' (fun k => TorusField.lapSpec_nonneg L k) (K := 1) (fun k => lapSpec_le_one L k) hB g
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) (h1.2.trans (le_of_eq (by ring_nf))))
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [Complex.norm_exp]
  congr 1
  set φ : TorusField.Site N → ℝ := fun x => lfield L (lapSpec L) ξ x with hφ
  have h2 : ((L : ℂ) / N) ^ 2 * ∑ x, ((φ x : ℂ) ^ 3 - 3 * v * φ x + ζ x * φ x) =
      (((L / N) ^ 2 * ∑ x, (φ x ^ 3 - 3 * v * φ x) : ℝ) : ℂ) + TorusField.llin L (lapSpec L) ζ ξ := by
    rw [Finset.sum_add_distrib, mul_add, TorusField.llin]
    push_cast; rfl
  rw [h2]
  simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.add_re]
  ring

end Bound

/-! ### Convergence of the partition functions -/

section Limit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → ℝ × ℝ → ℝ}

/-- The hypotheses on the sources: measurable and bounded by one. -/
structure Src1 (f : ι → ℝ × ℝ → ℝ) : Prop where
  meas : ∀ t, Measurable (f t)
  le_one : ∀ t y, |f t y| ≤ 1

lemma Src1.meas_ofReal (hf : Src1 f) (t : ι) : Measurable fun y => (f t y : ℂ) := Complex.measurable_ofReal.comp (hf.meas t)

lemma Src1.norm_le (hf : Src1 f) (t : ι) (y : ℝ × ℝ) : ‖(f t y : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact hf.le_one t y

lemma Src1.meas_srcFun (hf : Src1 f) (c : ℂ) (ε : ι → ℂ) : Measurable (srcFun f c ε) := by
  unfold TorusField.srcFun
  exact measurable_const.add (Finset.measurable_sum _ fun t _ => (hf.meas_ofReal t).const_mul _)

lemma Src1.norm_srcFun_le (hf : Src1 f) (c : ℂ) (ε : ι → ℂ) (y : ℝ × ℝ) : ‖srcFun f c ε y‖ ≤ ‖c‖ + ∑ t, ‖ε t‖ := by
  unfold TorusField.srcFun
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)))
  rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hf.norm_le t y)

lemma norm_latSrc_le {N : ℕ} {F : ι → TorusField.Site N → ℝ} (hF : ∀ t x, |F t x| ≤ 1) (c : ℂ) (ε : ι → ℂ) (x : TorusField.Site N) :
    ‖c + ∑ t, ε t * (F t x : ℂ)‖ ≤ ‖c‖ + ∑ t, ‖ε t‖ := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)))
  rw [norm_mul, Complex.norm_real]; exact mul_le_of_le_one_right (norm_nonneg _) (hF t x)

/-- **Convergence of the lattice partition functions with sources**, for sides `L_n → L` and constants `c_n → c`. -/
theorem tendsto_latZ_src (hf : Src1 f) {L : ℝ} (hL : 0 < L) {Li : ℕ → ℝ} (hLi : Tendsto Li atTop (𝓝 L)) {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) {ci : ℕ → ℂ} {c : ℂ} (hci : Tendsto ci atTop (𝓝 c)) (ε : ι → ℂ) (g : ℝ) :
    Tendsto (fun n => latZ g (Li n) (lapLaw (N n) (Li n)) ((∑ k : TorusField.Site (N n), lapSpec (Li n) k) / (Li n) ^ 2)
      (fun x => ci n + ∑ t, ε t * (cm (Li n) (N n) (f t) x : ℂ))) atTop (𝓝 (ZT g L (srcFun f c ε))) := by
  have hpos : ∀ᶠ n in atTop, 0 < Li n := hLi.eventually (lt_mem_nhds hL)
  -- where the side is not positive we may change the law
  set μ : ∀ n, Measure (TorusField.Site (N n) → ℝ) := fun n => noise.map fun (ξ : TorusField.Noise) (x : TorusField.Site (N n)) =>
    lfield (Li n) (lapSpec (Li n)) ξ x with hμ
  have h1 : ∀ k : ℤ × ℤ, Tendsto (fun n => ((Li n / N n : ℝ) : ℂ) ^ 2 * ∑ x : TorusField.Site (N n), (ci n + ∑ t, ε t * (cm (Li n) (N n) (f t) x : ℂ)) *
      (TorusField.mode (Li n) k (TorusField.pos (Li n) x) : ℂ)) atTop (𝓝 (∫ x in box L, srcFun f c ε x * (TorusField.mode L k x : ℂ))) := by
    intro k
    have a1 := hci.mul (TorusField.tendsto_coef_const hL hLi hN 1 k)
    have a2 : ∀ t, Tendsto (fun n => ε t * (((Li n / N n : ℝ) : ℂ) ^ 2 * ∑ x : TorusField.Site (N n), cellMean (Li n) (fun y => (f t y : ℂ)) x *
        (TorusField.mode (Li n) k (TorusField.pos (Li n) x) : ℂ))) atTop (𝓝 (ε t * ∫ x in box L, (f t x : ℂ) * (TorusField.mode L k x : ℂ))) := fun t =>
      (TorusField.tendsto_coef_cellMean hL hLi hN (hf.meas_ofReal t) (hf.norm_le t) k).const_mul _
    have a3 := a1.add (tendsto_finsetSum Finset.univ fun t _ => a2 t)
    have hmode : Measurable fun x => (TorusField.mode L k x : ℂ) := by
      unfold TorusField.mode TorusField.cas; fun_prop
    have hmb : ∀ x, ‖(TorusField.mode L k x : ℂ)‖ ≤ 2 / L := fun x => by
      rw [Complex.norm_real, TorusField.mode, Real.norm_eq_abs, abs_div, abs_of_pos hL]
      gcongr
      unfold TorusField.cas
      refine (abs_add_le _ _).trans ?_
      linarith [Real.abs_cos_le_one (2 * Real.pi / L * (k.1 * x.1 + k.2 * x.2)), Real.abs_sin_le_one (2 * Real.pi / L * (k.1 * x.1 + k.2 * x.2))]
    have i1 : ∀ t, IntegrableOn (fun x => ε t * ((f t x : ℂ) * (TorusField.mode L k x : ℂ))) (box L) := fun t =>
      (TorusField.integrableOn_of_bounded ((hf.meas_ofReal t).mul hmode) (B := 1 * (2 / L)) (fun y => by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul (hf.norm_le t y) (hmb y) (norm_nonneg _) zero_le_one) L).const_mul _
    have i0 : IntegrableOn (fun x => c * (1 * (TorusField.mode L k x : ℂ))) (box L) :=
      (TorusField.integrableOn_of_bounded (measurable_const.mul hmode) (B := 1 * (2 / L)) (fun y => by
        simpa only [Pi.mul_apply, one_mul] using hmb y) L).const_mul _
    have e1 : ∫ x in box L, srcFun f c ε x * (TorusField.mode L k x : ℂ) =
        (c * ∫ x in box L, 1 * (TorusField.mode L k x : ℂ)) + ∑ t, ε t * ∫ x in box L, (f t x : ℂ) * (TorusField.mode L k x : ℂ) := by
      rw [← integral_const_mul]
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun t _ => i1 t, ← integral_add i0 (integrable_finsetSum _ fun t _ => i1 t)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [TorusField.srcFun, add_mul, Finset.sum_mul, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e1]
    refine a3.congr fun n => ?_
    simp only [cellMean_ofReal, one_mul]
    simp_rw [add_mul, Finset.sum_mul]
    rw [Finset.sum_add_distrib, mul_add, Finset.sum_comm, ← Finset.mul_sum]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
  have h2 := TorusField.tendsto_latZ (α := ℕ) (l := atTop) hL (Li := Li) hLi (N := N) hN
    (s := fun n => lapSpec (Li n)) (fun n k => TorusField.lapSpec_nonneg _ k) (fun n k => TorusField.lapSpec_neg _ k)
    (K := Real.pi ^ 2) (by
      filter_upwards [hpos, hLi.eventually (gt_mem_nhds (show L < 2 * L by linarith))] with n h1 h2 k
      exact TorusField.lapSpec_le hL h1 h2.le k) (TorusField.tendsto_lapSpec hL hLi hN)
    (μ := μ) (fun n => TorusField.isGaussianCov_lfield _ (fun k => TorusField.lapSpec_nonneg _ k) fun k => TorusField.lapSpec_neg _ k)
    (v := fun n => (∑ k : TorusField.Site (N n), lapSpec (Li n) k) / (Li n) ^ 2) (d := 0)
    (by simp only [sub_self]; exact tendsto_const_nhds) (ζ := srcFun f c ε)
    (TorusField.integrableOn_of_bounded (hf.meas_srcFun c ε) (hf.norm_srcFun_le c ε) L)
    (ζi := fun n x => ci n + ∑ t, ε t * (cm (Li n) (N n) (f t) x : ℂ)) (B := ‖c‖ + 1 + ∑ t, ‖ε t‖) (by
      filter_upwards [hpos, hci.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))] with n h1 h2 x
      refine (norm_latSrc_le (fun t x => abs_cm_le h1 (hf.le_one t) x) (ci n) ε x).trans ?_
      linarith) h1 g
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hpos] with n hn
  rw [hμ]
  simp only []
  rw [map_lfield hn]

/-- The bound of the partition function on the torus. -/
lemma norm_ZT_src_le (hf : Src1 f) {L : ℝ} (hL : 0 < L) (c : ℂ) (ε : ι → ℂ) (g : ℝ) :
    ‖ZT g L (srcFun f c ε)‖ ≤ Real.exp (L ^ 2 * (‖c‖ + ∑ t, ‖ε t‖) ^ 2 * g ^ 2 / 2) := by
  have h1 := tendsto_latZ_src hf hL (Li := fun _ => L) tendsto_const_nhds (N := fun n => n + 1) (tendsto_add_atTop_nat 1) (ci := fun _ => c)
    tendsto_const_nhds ε g
  refine le_of_tendsto h1.norm (Eventually.of_forall fun n => ?_)
  exact norm_latZ_le hL g _ fun x => norm_latSrc_le (fun t x => abs_cm_le hL (hf.le_one t) x) c ε x

/-- **Joint continuity of the partition function in the side and the constant**, with sources. -/
theorem tendsto_ZT_src (hf : Src1 f) {L : ℝ} (hL : 0 < L) {Li : ℕ → ℝ} (hLi : Tendsto Li atTop (𝓝 L)) (hpos : ∀ n, 0 < Li n) {ci : ℕ → ℂ} {c : ℂ}
    (hci : Tendsto ci atTop (𝓝 c)) (ε : ι → ℂ) (g : ℝ) :
    Tendsto (fun n => ZT g (Li n) (srcFun f (ci n) ε)) atTop (𝓝 (ZT g L (srcFun f c ε))) := by
  -- fine lattices for every element of the sequence
  have h1 : ∀ n : ℕ, ∃ i : ℕ, n ≤ i ∧ dist (latZ g (Li n) (lapLaw (i + 1) (Li n)) ((∑ k : TorusField.Site (i + 1), lapSpec (Li n) k) / (Li n) ^ 2)
      (fun x => ci n + ∑ t, ε t * (cm (Li n) (i + 1) (f t) x : ℂ))) (ZT g (Li n) (srcFun f (ci n) ε)) < 1 / ((n : ℝ) + 1) := by
    intro n
    have h2 := tendsto_latZ_src hf (hpos n) (Li := fun _ => Li n) tendsto_const_nhds (N := fun i => i + 1) (tendsto_add_atTop_nat 1) (ci := fun _ => ci n)
      tendsto_const_nhds ε g
    obtain ⟨i, hi⟩ := Metric.tendsto_atTop.1 h2 (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨max n i, le_max_left _ _, hi _ (le_max_right _ _)⟩
  choose i hi hdist using h1
  have h3 := tendsto_latZ_src hf hL hLi (N := fun n => i n + 1) (tendsto_atTop_mono (fun n => (hi n).trans (Nat.le_succ _)) tendsto_id) hci ε g
  refine tendsto_of_tendsto_of_dist h3 ?_
  exact squeeze_zero (fun n => dist_nonneg) (fun n => (hdist n).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma srcFun_zero (f : ι → ℝ × ℝ → ℝ) (c : ℂ) : srcFun f c 0 = fun _ => c := by ext y; simp [TorusField.srcFun]

/-- The partition function on the torus is an entire function of the strengths. -/
theorem analytic_ZT_src (hf : Src1 f) {L : ℝ} (hL : 0 < L) (c : ℂ) (g : ℝ) : AnalyticOnNhd ℂ (fun ε => ZT g L (srcFun f c ε)) Set.univ := by
  set c' : ℂ := c - ((3 * TorusField.shift L : ℝ) : ℂ) with hc'
  set h : Option ι → ℝ × ℝ → ℝ := fun o => o.elim (fun _ => 1) f with hh
  have hbd : ∀ o, TorusField.IsBdd (h o) := fun o => by
    cases o with
    | none => exact ⟨measurable_const, 1, fun _ => by simp [hh]⟩
    | some t => exact ⟨hf.meas t, 1, hf.le_one t⟩
  have h1 := TorusField.analyticOnNhd_Z g hL hbd
  set A : (ι → ℂ) →L[ℂ] (Option ι → ℂ) := ContinuousLinearMap.pi fun o => o.elim 0 fun t => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) t with hA
  have h2 : (fun ε => ZT g L (srcFun f c ε)) = fun ε => TorusField.Z g L fun x => ∑ o, (A ε + fun o : Option ι => o.elim c' 0) o * (h o x : ℂ) := by
    ext ε
    have e1 : (fun x => ∑ o, (A ε + fun o : Option ι => o.elim c' 0) o * (h o x : ℂ)) = srcFun f c' ε := by
      ext x
      rw [Fintype.sum_option, TorusField.srcFun]
      simp [hA, hh]
    rw [e1, TorusField.Z_eq_ZT g hL (hf.meas_srcFun c' ε) (hf.norm_srcFun_le c' ε)]
    congr 1
    ext x
    simp only [TorusField.srcFun, hc']; ring
  rw [h2]
  intro ε _
  exact AnalyticAt.comp (g := fun z : Option ι → ℂ => TorusField.Z g L fun x => ∑ o, z o * (h o x : ℂ)) (h1 _ (Set.mem_univ _))
    ((A.analyticAt ε).add analyticAt_const)

/-! ### Convergence of the truncated functions -/

/-- The truncated function on the torus, with the normal ordering of the torus. -/
noncomputable def TT (g L : ℝ) (f : ι → ℝ × ℝ → ℝ) (c : ℂ) (l : List ι) : ℂ :=
  mixed l (fun ε => Complex.log (ZT g L (srcFun f c ε) / ZT g L (srcFun f c 0))) 0

lemma sum_norm_lt_one {ε : ι → ℂ} (h : ε ∈ srcBall 1) : ∑ t, ‖ε t‖ ≤ 1 := le_of_lt h

/-- **The truncated functions on the lattice converge to the ones on the torus.** The sources may be shifted by `l₀` squares. -/
theorem tendsto_TL : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → ℝ × ℝ → ℝ}, Src1 f → ∀ (M : ℕ) [NeZero M] (s : ℝ), 1 ≤ s → s ≤ 2 →
    ∀ g : ℝ, 0 ≤ g → g ≤ g₀ → ∀ c : ℂ, ‖c‖ ≤ 2 → ∀ (l₀ : ℕ) (l : List ι),
    Tendsto (fun i : ℕ => TL M (i + 1) s g c (Fs M (i + 1) s f (l₀ * (i + 1))) l) atTop (𝓝 (TT g (M * s) f c l)) := by
  obtain ⟨g₀, K, hg₀, _, H⟩ := latZ_bounds (B := 2) (by norm_num)
  refine ⟨g₀, hg₀, ?_⟩
  intro ι _ _ f hf M _ s hs1 hs2 g hg hg' c hc l₀ l
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hs0 : 0 < s := by linarith
  have hL : 0 < (M : ℝ) * s := by positivity
  have hN : Tendsto (fun i : ℕ => M * (i + 1)) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne M)))) tendsto_id
  -- the shift does not change the partition function
  have hshift : ∀ (i : ℕ) (ε : ι → ℂ), ZL M (i + 1) s g c (Fs M (i + 1) s f (l₀ * (i + 1))) ε =
      latZ g (M * s) (lapLaw (M * (i + 1)) (M * s)) ((∑ k : TorusField.Site (M * (i + 1)), lapSpec (M * s) k) / (M * s) ^ 2)
        (fun x => c + ∑ t, ε t * (cm (M * s) (M * (i + 1)) (f t) x : ℂ)) := fun i ε => by
    have h1 := TorusField.latZ_translate (TorusField.isGaussianCov_lapLaw (N := M * (i + 1)) hL) g
      ((∑ k : TorusField.Site (M * (i + 1)), lapSpec (M * s) k) / (M * s) ^ 2) (fun x => c + ∑ t, ε t * (cm (M * s) (M * (i + 1)) (f t) x : ℂ))
      (-(((l₀ * (i + 1) : ℕ) : ZMod (M * (i + 1))), ((l₀ * (i + 1) : ℕ) : ZMod (M * (i + 1)))))
    rw [← h1, ZL]
    simp only [Fs, sub_eq_add_neg]
  have hbound : ∀ (i : ℕ) (ε : ι → ℂ), ε ∈ srcBall 1 → ‖ZL M (i + 1) s g c (Fs M (i + 1) s f (l₀ * (i + 1))) ε‖ ≤ Real.exp (((M : ℝ) * s) ^ 2 * 3 ^ 2 * g ^ 2 / 2) :=
    fun i ε hε => by
      rw [hshift]
      refine norm_latZ_le hL g _ fun x => (norm_latSrc_le (fun t x => abs_cm_le hL (hf.le_one t) x) c ε x).trans ?_
      linarith [sum_norm_lt_one hε]
  refine tendsto_mixed_log (Real.exp_pos (-(K * g * M ^ 2))) (Eventually.of_forall fun i => ?_) ((analytic_ZT_src hf hL c g).mono (Set.subset_univ _))
    (Eventually.of_forall hbound) (Eventually.of_forall fun i => ?_) (fun ε _ => ?_) l
  · -- analyticity on the lattice
    have hr : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i)
    have ha : 0 < s / ((i + 1 : ℕ) : ℝ) := by positivity
    have ha2 : s / ((i + 1 : ℕ) : ℝ) ≤ 2 := (div_le_self hs0.le hr).trans hs2
    obtain ⟨q, hq4, hq1, hq, hqa⟩ := exists_q ha ha2
    have hD : Data M (i + 1) q s (s / ((i + 1 : ℕ) : ℝ)) := ⟨hq4, hq1, hq, ha, hs1, hs2, div_mul_cancel₀ s (by linarith), hqa⟩
    exact (analytic_ZL hD g c _).mono (Set.subset_univ _)
  · have h1 := (H M (i + 1) s hs1 hs2 c hc g hg hg').1
    have h2 : ZL M (i + 1) s g c (Fs M (i + 1) s f (l₀ * (i + 1))) 0 = latZ g (M * s) (lapLaw (M * (i + 1)) (M * s))
        ((∑ k : Site (M * (i + 1)), lapSpec (M * s) k) / (M * s) ^ 2) fun _ => c := by
      rw [ZL]; congr 1; ext x; simp
    rw [h2]; exact h1
  · simp_rw [hshift]
    exact tendsto_latZ_src hf hL (Li := fun _ => (M : ℝ) * s) tendsto_const_nhds (N := fun i => M * (i + 1)) hN (ci := fun _ => c) tendsto_const_nhds ε g

/-- **The truncated functions on the torus are continuous in the side and the constant.** -/
theorem tendsto_TT : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → ℝ × ℝ → ℝ}, Src1 f → ∀ {L : ℝ} {Li : ℕ → ℝ}, Tendsto Li atTop (𝓝 L) →
    (∀ n, 1 ≤ Li n) → ∀ g : ℝ, 0 ≤ g → g ≤ g₀ → ∀ {c : ℂ} {ci : ℕ → ℂ}, Tendsto ci atTop (𝓝 c) → (∀ n, ‖ci n‖ ≤ 2) → ∀ l : List ι,
    Tendsto (fun n => TT g (Li n) f (ci n) l) atTop (𝓝 (TT g L f c l)) := by
  obtain ⟨g₀, K, hg₀, hK, H⟩ := ZT_bounds (B := 2) (by norm_num)
  refine ⟨g₀, hg₀, ?_⟩
  intro ι _ _ f hf L Li hLi hLi1 g hg hg' c ci hci hci2 l
  have hL1 : 1 ≤ L := ge_of_tendsto' hLi hLi1
  have hL : 0 < L := by linarith
  have hpos : ∀ n, 0 < Li n := fun n => by linarith [hLi1 n]
  have hle : ∀ᶠ n in atTop, Li n ≤ 2 * L := (hLi.eventually (gt_mem_nhds (show L < 2 * L by linarith))).mono fun n h => h.le
  refine tendsto_mixed_log (Real.exp_pos (-(K * g * (2 * L) ^ 2))) (B := Real.exp ((2 * L) ^ 2 * 3 ^ 2 * g ^ 2 / 2))
    (Eventually.of_forall fun n => (analytic_ZT_src hf (hpos n) (ci n) g).mono (Set.subset_univ _)) ((analytic_ZT_src hf hL c g).mono (Set.subset_univ _))
    ?_ ?_ (fun ε _ => tendsto_ZT_src hf hL hLi hpos hci ε g) l
  · filter_upwards [hle] with n hn ε hε
    refine (norm_ZT_src_le hf (hpos n) (ci n) ε g).trans (Real.exp_le_exp.2 ?_)
    have h1 := hpos n
    have h2 : ‖ci n‖ + ∑ t, ‖ε t‖ ≤ 3 := by linarith [hci2 n, sum_norm_lt_one hε]
    have h3 : 0 ≤ ‖ci n‖ + ∑ t, ‖ε t‖ := by positivity
    gcongr
  · filter_upwards [hle] with n hn
    rw [srcFun_zero]
    refine le_trans (Real.exp_le_exp.2 ?_) (H (Li n) (hLi1 n) (ci n) (hci2 n) g hg hg').1
    have h1 := hpos n
    have h2 : K * g * Li n ^ 2 ≤ K * g * (2 * L) ^ 2 := by gcongr
    linarith

end Limit

end ClusterExpansion

end Part6

section Part7

/-!
## Statement (c) of Proposition 4

For sources `f_1, …, f_N` with `|f_i| ≤ 1`, each with support in a square of side one, the derivative
`∂ᴺ/∂ε_1 ⋯ ∂ε_N log Z_L[ζ + ∑ ε_i f_i]` at `ε = 0` is at most `K_N exp (-R/192)`, where `R` is the diameter of the union of the supports,
for all `|ζ| ≤ 1` and `0 < g ≤ g₀`, and it converges for `L → ∞`. The numbers `g₀` and `1/192` do not depend on `N`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open FalseVacuum (pd mixed srcBall)
open TorusField (box ZT srcFun IsSource srcDiam trunc)

namespace ClusterExpansion

lemma src1_of_isSource {ι : Type} {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i, IsSource (f i)) : Src1 f := ⟨fun i => (hf i).measurable, fun i => (hf i).abs_le⟩

/-- The truncated function with the normal ordering of the paper. -/
lemma trunc_eq_TT {n : ℕ} {f : Fin n → ℝ × ℝ → ℝ} (hf : Src1 f) {L : ℝ} (hL : 0 < L) (g : ℝ) (ζ : ℂ) :
    trunc g L f ζ = TT g L f (ζ + ((3 * TorusField.shift L : ℝ) : ℂ)) (List.finRange n) := by
  have h1 : TorusField.logZ g L f ζ = fun ε => Complex.log (ZT g L (srcFun f (ζ + ((3 * TorusField.shift L : ℝ) : ℂ)) ε) /
      ZT g L (srcFun f (ζ + ((3 * TorusField.shift L : ℝ) : ℂ)) 0)) := by
    ext ε
    have h2 : ∀ ε, TorusField.Z g L (srcFun f ζ ε) = ZT g L (srcFun f (ζ + ((3 * TorusField.shift L : ℝ) : ℂ)) ε) := fun ε => by
      rw [TorusField.Z_eq_ZT g hL (hf.meas_srcFun ζ ε) (hf.norm_srcFun_le ζ ε)]
      congr 1; ext x; simp only [TorusField.srcFun]; ring
    rw [TorusField.logZ, ← h2, ← h2, srcFun_zero]
  rw [trunc, h1, TT]

/-- The center of the square of a source; zero if the source vanishes. -/
lemma exists_center {f : ℝ × ℝ → ℝ} (hf : IsSource f) : ∃ p : ℝ × ℝ, (∀ y, f y ≠ 0 → |p.1 - y.1| ≤ 1 / 2 ∧ |p.2 - y.2| ≤ 1 / 2) ∧
    ((∀ y, f y = 0) → p = 0) := by
  obtain ⟨c, hc⟩ := hf.support
  by_cases h : ∀ y, f y = 0
  · exact ⟨0, fun y hy => absurd (h y) hy, fun _ => rfl⟩
  · refine ⟨(c.1 + 1 / 2, c.2 + 1 / 2), fun y hy => ?_, fun h' => absurd h' h⟩
    obtain ⟨h1, h2⟩ := hc (Function.mem_support.2 hy)
    simp only [abs_le]
    exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, ⟨by linarith [h2.2], by linarith [h2.1]⟩⟩

lemma trunc_zero (g L : ℝ) (f : Fin 0 → ℝ × ℝ → ℝ) (ζ : ℂ) : trunc g L f ζ = 0 := by
  have h1 : srcFun f ζ 0 = fun _ => ζ := srcFun_zero f ζ
  rw [trunc, List.finRange_zero, mixed, TorusField.logZ, h1]
  by_cases h : TorusField.Z g L (fun _ => ζ) = 0
  · rw [h, div_zero, Complex.log_zero]
  · rw [div_self h, Complex.log_one]

/-- The data of the torus of side `L`: `M = ⌊L⌋` squares of side `s = L/M`. -/
lemma floor_data {L : ℝ} (hL : 1 ≤ L) : 1 ≤ ⌊L⌋₊ ∧ 1 ≤ L / ⌊L⌋₊ ∧ L / ⌊L⌋₊ ≤ 2 ∧ (⌊L⌋₊ : ℝ) * (L / ⌊L⌋₊) = L := by
  have hL0 : 0 < L := by linarith
  have hM1 : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by exact_mod_cast hL)
  have hM1' : (1 : ℝ) ≤ ⌊L⌋₊ := by exact_mod_cast hM1
  have hML : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL0.le
  have hLM : L < ⌊L⌋₊ + 1 := Nat.lt_floor_add_one L
  exact ⟨hM1, by rw [le_div_iff₀ (by linarith)]; linarith, by rw [div_le_iff₀ (by linarith)]; linarith, by field_simp⟩

lemma exists_data {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (i : ℕ) : ∃ q : ℝ, ∀ M : ℕ, Data M (i + 1) q s (s / ((i + 1 : ℕ) : ℝ)) := by
  have hs0 : 0 < s := by linarith
  have hr : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i)
  have ha : 0 < s / ((i + 1 : ℕ) : ℝ) := by positivity
  have ha2 : s / ((i + 1 : ℕ) : ℝ) ≤ 2 := (div_le_self hs0.le hr).trans hs2
  obtain ⟨q, hq4, hq1, hq, hqa⟩ := exists_q ha ha2
  exact ⟨q, fun M => ⟨hq4, hq1, hq, ha, hs1, hs2, div_mul_cancel₀ s (by linarith), hqa⟩⟩

/-- The shift of the constant is small for large sides. -/
lemma exists_shift_le : ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ L, L₁ ≤ L → |3 * TorusField.shift L| ≤ 1 := by
  have h2 := (TorusField.tendsto_shift.const_mul 3).abs
  rw [mul_zero, abs_zero] at h2
  obtain ⟨L₁, h⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds (one_pos (α := ℝ))))
  exact ⟨max 1 L₁, le_max_left _ _, fun L hL => (h L ((le_max_right _ _).trans hL)).le⟩

lemma norm_shifted_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {x : ℝ} (hx : |x| ≤ 1) : ‖ζ + (x : ℂ)‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]; linarith

/-- **Exponential decay of the truncated functions**, uniformly in the coupling `0 < g ≤ g₀`, the torus, the sources, and the constant. -/
theorem sources_decay : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ n : ℕ, ∃ K L₀ : ℝ, 0 ≤ K ∧ ∀ g : ℝ, 0 ≤ g → g ≤ g₀ → ∀ L, L₀ ≤ L → ∀ f : Fin n → ℝ × ℝ → ℝ,
    (∀ i, IsSource (f i)) → (∀ i, Function.support (f i) ⊆ box (L / 2)) → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
    ‖trunc g L f ζ‖ ≤ K * Real.exp (-(1 / 192 * srcDiam f)) := by
  obtain ⟨g₁, hg₁, _, H⟩ := TL_bounds
  obtain ⟨g₂, hg₂, H₂⟩ := tendsto_TL
  obtain ⟨L₁, hL₁, hshift⟩ := exists_shift_le
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun n => ?_⟩
  obtain ⟨K, hK, H⟩ := H n
  refine ⟨2 * K, max 16 L₁, by positivity, fun g hg hg' L hL f hf hsupp ζ hζ => ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    rw [trunc_zero, norm_zero]; positivity
  have hL16 : 16 ≤ L := (le_max_left _ _).trans hL
  have hf1 := src1_of_isSource hf
  -- the squares of the torus
  obtain ⟨hM1, hs1, hs2, hMs⟩ := floor_data (by linarith : 1 ≤ L)
  have hM16 : 16 ≤ ⌊L⌋₊ := Nat.le_floor (by exact_mod_cast hL16)
  generalize ⌊L⌋₊ = M at hM1 hs1 hs2 hMs hM16
  generalize L / (M : ℝ) = s at hs1 hs2 hMs
  have : NeZero M := ⟨by omega⟩
  set c : ℂ := ζ + ((3 * TorusField.shift L : ℝ) : ℂ) with hc
  have hc2 : ‖c‖ ≤ 2 := norm_shifted_le hζ (hshift L ((le_max_right _ _).trans hL))
  -- the centers of the sources
  choose p hp hp0 using fun i => exists_center (hf i)
  have hpL : ∀ i, |(p i).1| ≤ M * s / 4 + 1 ∧ |(p i).2| ≤ M * s / 4 + 1 := fun i => by
    rw [hMs]
    by_cases h : ∀ y, f i y = 0
    · rw [hp0 i h]; simp only [Prod.fst_zero, Prod.snd_zero, abs_zero]; constructor <;> linarith
    · push Not at h
      obtain ⟨y, hy⟩ := h
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hsupp i (Function.mem_support.2 hy)
      obtain ⟨b1, b2⟩ := hp i y hy
      have b1' := abs_le.1 b1
      have b2' := abs_le.1 b2
      constructor
      · exact abs_le.2 ⟨by linarith [b1'.1], by linarith [b1'.2]⟩
      · exact abs_le.2 ⟨by linarith [b2'.1], by linarith [b2'.2]⟩
  -- the source that is farthest from the first one
  set t : Fin n := ⟨0, hn⟩ with ht
  obtain ⟨t', _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => dist (p i) (p t)) ⟨t, Finset.mem_univ t⟩
  have hdiam : srcDiam f ≤ 1 + 2 * dist (p t') (p t) := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
    have h1 : dist x (p i) ≤ 1 / 2 := by
      rw [dist_comm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le (hp i x hi).1 (hp i x hi).2
    have h2 : dist (p j) y ≤ 1 / 2 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le (hp j y hj).1 (hp j y hj).2
    have h3 := hmax i (Finset.mem_univ i)
    have h4 := hmax j (Finset.mem_univ j)
    rw [dist_comm (p j)] at h4
    linarith [dist_triangle4 x (p i) (p j) y, dist_triangle (p i) (p t) (p j)]
  -- the limit of the lattice
  rw [trunc_eq_TT hf1 (by linarith) g ζ, ← hc, ← hMs]
  have hlim := H₂ hf1 M s hs1 hs2 g hg (hg'.trans (min_le_right _ _)) c hc2 0 (List.finRange n)
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [eventually_ge_atTop 2] with i hi
  have hr3 : 3 ≤ i + 1 := by omega
  obtain ⟨q, hD⟩ := exists_data hs1 hs2 i
  have hlat := latSrc_Fs (M := M) hs1 hr3 hf1.le_one hp (0 * (i + 1))
  obtain ⟨h1, h2, _⟩ := H (Fintype.card_fin n) M (i + 1) q s _ (hD M) _ _ hlat g hg (hg'.trans (min_le_left _ _)) c hc2 (List.finRange n)
    (List.nodup_finRange n) (by rw [List.length_finRange]) t (List.mem_finRange t)
  by_cases htt : t' = t
  · -- all sources are near the first one
    rw [htt, dist_self, mul_zero, add_zero] at hdiam
    refine h1.trans ?_
    have h3 : 1 / 2 ≤ Real.exp (-(1 / 192 * srcDiam f)) := by
      have h4 := Real.add_one_le_exp (-(1 / 192 * srcDiam f))
      linarith
    nlinarith
  · have h3 := h2 t' (List.mem_finRange t') htt
    have h4 := dist_le_dsq (M := M) (r := i + 1) (p := p) hs1 hs2 hr3 hM16 (t := t) (t' := t') fun j _ => hpL j
    rw [Nat.zero_mul] at h3 ⊢
    refine h3.trans ?_
    set d : ℝ := (dsq (Ps M (i + 1) s p 0 t') (Ps M (i + 1) s p 0 t) : ℝ) with hd
    have h5 : Real.exp (-(d / 48)) ≤ 2 * Real.exp (-(1 / 192 * srcDiam f)) := by
      have h6 : Real.exp (-(d / 48)) ≤ Real.exp (1 / 8 + 1 / 4) * Real.exp (-(1 / 192 * srcDiam f)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      exact h6.trans (mul_le_mul_of_nonneg_right exp_three_eighths (Real.exp_pos _).le)
    calc K * Real.exp (-(d / 48)) ≤ K * (2 * Real.exp (-(1 / 192 * srcDiam f))) := by gcongr
      _ = _ := by ring

/-- A function with small oscillation near infinity converges. -/
lemma exists_tendsto_of_near {F : ℝ → ℂ} (h : ∀ ε : ℝ, 0 < ε → ∃ y, ∀ᶠ L in atTop, dist (F L) y < ε) : ∃ a, Tendsto F atTop (𝓝 a) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨y, hy⟩ := h (ε / 2) (by positivity)
  refine ⟨Metric.ball y (ε / 2), mem_map.2 hy, fun a ha b hb => ?_⟩
  have h1 := Metric.mem_ball.1 ha
  have h2 := Metric.mem_ball'.1 hb
  linarith [dist_triangle a y b]

/-- **Two tori with the same sources.** The supports lie in the square `[-ρ, ρ]²`, and both tori have at least `4 l₀` squares of side `s`
per side, `l₀ ≥ ρ + 1`. -/
theorem TT_compare : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ g : ℝ, 0 ≤ g → g ≤ g₀ → ∀ f : Fin n → ℝ × ℝ → ℝ, (∀ i, IsSource (f i)) → 0 < n →
    ∀ ρ l₀ : ℕ, (∀ i y, f i y ≠ 0 → |y.1| + 1 ≤ ρ ∧ |y.2| + 1 ≤ ρ) → ρ + 1 ≤ l₀ → ∀ s : ℝ, 1 ≤ s → s ≤ 2 → ∀ c : ℂ, ‖c‖ ≤ 2 →
    ∀ (M M' : ℕ) [NeZero M] [NeZero M'], 4 * l₀ ≤ M → 4 * l₀ ≤ M' →
    ‖TT g (M * s) f c (List.finRange n) - TT g (M' * s) f c (List.finRange n)‖ ≤ K * Real.exp (-(((l₀ - 1 - (ρ + 1) : ℕ) : ℝ) / 96)) := by
  obtain ⟨g₁, hg₁, _, H⟩ := TL_bounds
  obtain ⟨g₂, hg₂, H₂⟩ := tendsto_TL
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun n => ?_⟩
  obtain ⟨K, hK, H⟩ := H n
  refine ⟨K, hK, fun g hg hg' f hf hn ρ l₀ hsupp hl s hs1 hs2 c hc2 M M' _ _ hM hM' => ?_⟩
  have hf1 := src1_of_isSource hf
  choose p hp hp0 using fun i => exists_center (hf i)
  have hpρ : ∀ i, |(p i).1| ≤ ρ ∧ |(p i).2| ≤ ρ := fun i => by
    by_cases h : ∀ y, f i y = 0
    · rw [hp0 i h]; simp
    · push Not at h
      obtain ⟨y, hy⟩ := h
      obtain ⟨a1, a2⟩ := hsupp i y hy
      obtain ⟨b1, b2⟩ := hp i y hy
      have h1 : |(p i).1| ≤ |(p i).1 - y.1| + |y.1| := by
        calc |(p i).1| = |((p i).1 - y.1) + y.1| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      have h2 : |(p i).2| ≤ |(p i).2 - y.2| + |y.2| := by
        calc |(p i).2| = |((p i).2 - y.2) + y.2| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      constructor <;> linarith
  have hsupp' : ∀ i y, f i y ≠ 0 → |y.1| ≤ ρ ∧ |y.2| ≤ ρ := fun i y hy => by
    obtain ⟨a1, a2⟩ := hsupp i y hy
    constructor <;> linarith
  have h1 := H₂ hf1 M s hs1 hs2 g hg (hg'.trans (min_le_right _ _)) c hc2 l₀ (List.finRange n)
  have h2 := H₂ hf1 M' s hs1 hs2 g hg (hg'.trans (min_le_right _ _)) c hc2 l₀ (List.finRange n)
  refine le_of_tendsto (h1.sub h2).norm ?_
  filter_upwards [eventually_ge_atTop 2] with i hi
  have hr3 : 3 ≤ i + 1 := by omega
  obtain ⟨q, hD⟩ := exists_data hs1 hs2 i
  have hlat := latSrc_Fs (M := M) hs1 hr3 hf1.le_one hp (l₀ * (i + 1))
  have hlat' := latSrc_Fs (M := M') hs1 hr3 hf1.le_one hp (l₀ * (i + 1))
  exact (H (Fintype.card_fin n) M (i + 1) q s _ (hD M) _ _ hlat g hg (hg'.trans (min_le_left _ _)) c hc2 (List.finRange n)
    (List.nodup_finRange n) (by rw [List.length_finRange]) ⟨0, hn⟩ (List.mem_finRange _)).2.2 M' (hD M') _ _ hlat' l₀ (ρ + 1)
    (by omega) (by omega) (by omega) (cls_Fs hs1 hr3 hl (by omega) hsupp') (cls_Fs hs1 hr3 hl (by omega) hsupp')
    (Fs_window hs1 hr3 hl (by omega) (by omega) hsupp') (dsq_center hs1 hr3 (by omega) (hpρ _).1 (hpρ _).2)
    (dsq_center hs1 hr3 (by omega) (hpρ _).1 (hpρ _).2)

/-- **Convergence of the truncated functions for `L → ∞`**, for fixed sources and every complex `|ζ| ≤ 1`. -/
theorem sources_conv : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 ≤ g → g ≤ g₀ → ∀ (n : ℕ) (f : Fin n → ℝ × ℝ → ℝ), (∀ i, IsSource (f i)) → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
    ∃ a, Tendsto (fun L => trunc g L f ζ) atTop (𝓝 a) := by
  obtain ⟨g₁, hg₁, H⟩ := TT_compare
  obtain ⟨g₂, hg₂, H₂⟩ := tendsto_TT
  obtain ⟨L₁, hL₁, hshift⟩ := exists_shift_le
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun g hg hg' n f hf ζ hζ => ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    exact ⟨0, by simp only [trunc_zero]; exact tendsto_const_nhds⟩
  obtain ⟨K, hK, H⟩ := H n
  have hf1 := src1_of_isSource hf
  -- a square that contains the supports
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ∀ i y, f i y ≠ 0 → |y.1| + 1 ≤ ρ ∧ |y.2| + 1 ≤ ρ := by
    choose c hc using fun i => (hf i).support
    obtain ⟨ρ, hρ⟩ := exists_nat_ge (∑ i, (|(c i).1| + |(c i).2|) + 2)
    refine ⟨ρ, fun i y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hc i (Function.mem_support.2 hy)
    have h3 : |(c i).1| + |(c i).2| ≤ ∑ i, (|(c i).1| + |(c i).2|) :=
      Finset.single_le_sum (f := fun i => |(c i).1| + |(c i).2|) (fun _ _ => by positivity) (Finset.mem_univ i)
    have a1 := abs_nonneg (c i).1
    have a2 := abs_nonneg (c i).2
    have b1 : |y.1| ≤ |(c i).1| + 1 := abs_le.2 ⟨by linarith [h1.1, neg_abs_le (c i).1], by linarith [h1.2, le_abs_self (c i).1]⟩
    have b2 : |y.2| ≤ |(c i).2| + 1 := abs_le.2 ⟨by linarith [h2.1, neg_abs_le (c i).2], by linarith [h2.2, le_abs_self (c i).2]⟩
    constructor <;> linarith
  refine exists_tendsto_of_near fun δ hδ => ?_
  -- the size of the window
  obtain ⟨m, hm⟩ : ∃ m : ℕ, K * Real.exp (-((m : ℝ) / 96)) < δ / 2 := by
    have h1 : Tendsto (fun m : ℕ => K * Real.exp (-((m : ℝ) / 96))) atTop (𝓝 (K * 0)) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul K
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num)
    rw [mul_zero] at h1
    exact (h1.eventually (gt_mem_nhds (by positivity : 0 < δ / 2))).exists
  set l₀ : ℕ := m + ρ + 2 with hl₀
  have hml : l₀ - 1 - (ρ + 1) = m := by omega
  have : NeZero (4 * l₀) := ⟨by omega⟩
  refine ⟨TT g ((4 * l₀ : ℕ) : ℝ) f ζ (List.finRange n), ?_⟩
  -- the torus of comparison: continuity in the side and the constant
  have hcont : Tendsto (fun L : ℝ => TT g ((4 * l₀ : ℕ) * (L / ⌊L⌋₊)) f (ζ + ((3 * TorusField.shift L : ℝ) : ℂ)) (List.finRange n)) atTop
      (𝓝 (TT g ((4 * l₀ : ℕ) : ℝ) f ζ (List.finRange n))) := by
    refine tendsto_of_seq_tendsto fun u hu => ?_
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hu.eventually_ge_atTop L₁)
    rw [← tendsto_add_atTop_iff_nat N₀]
    have hu' : Tendsto (fun k => u (k + N₀)) atTop atTop := hu.comp (tendsto_add_atTop_nat N₀)
    have h1 : ∀ k, L₁ ≤ u (k + N₀) := fun k => hN₀ _ (Nat.le_add_left _ _)
    have hside : Tendsto (fun L : ℝ => L / ((⌊L⌋₊ : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun L : ℝ => ((⌊L⌋₊ : ℕ) : ℝ) / L) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
      have h3 := h2.inv₀ one_ne_zero
      rw [inv_one] at h3
      exact h3.congr fun L => inv_div _ _
    have hc1 : Tendsto (fun L : ℝ => ζ + ((3 * TorusField.shift L : ℝ) : ℂ)) atTop (𝓝 ζ) := by
      have h2 := TorusField.tendsto_shift.const_mul 3
      rw [mul_zero] at h2
      have h3 := ((Complex.continuous_ofReal.tendsto 0).comp h2).const_add ζ
      rw [Complex.ofReal_zero, add_zero] at h3
      exact h3
    refine H₂ hf1 (Li := fun k => ((4 * l₀ : ℕ) : ℝ) * (u (k + N₀) / ⌊u (k + N₀)⌋₊)) ?_ (fun k => ?_) g hg (hg'.trans (min_le_right _ _))
      (ci := fun k => ζ + ((3 * TorusField.shift (u (k + N₀)) : ℝ) : ℂ)) (hc1.comp hu') (fun k => ?_) (List.finRange n)
    · have h2 := (hside.comp hu').const_mul (((4 * l₀ : ℕ) : ℝ))
      rw [mul_one] at h2
      exact h2
    · have h2 := (floor_data (hL₁.trans (h1 k))).2.1
      have h3 : (1 : ℝ) ≤ ((4 * l₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * l₀)
      nlinarith
    · exact norm_shifted_le hζ (hshift _ (h1 k))
  filter_upwards [Metric.tendsto_nhds.1 hcont (δ / 2) (by positivity), eventually_ge_atTop L₁, eventually_ge_atTop (((4 * l₀ : ℕ) : ℝ))] with L h1 h2 h3
  have hL1 : 1 ≤ L := hL₁.trans h2
  obtain ⟨hM1, hs1, hs2, hMs⟩ := floor_data hL1
  have hMl : 4 * l₀ ≤ ⌊L⌋₊ := Nat.le_floor h3
  have : NeZero ⌊L⌋₊ := ⟨by omega⟩
  have hc : ‖ζ + ((3 * TorusField.shift L : ℝ) : ℂ)‖ ≤ 2 := norm_shifted_le hζ (hshift L h2)
  have h4 := H g hg (hg'.trans (min_le_left _ _)) f hf hn ρ l₀ hρ (by omega) (L / ⌊L⌋₊) hs1 hs2 (ζ + ((3 * TorusField.shift L : ℝ) : ℂ)) hc ⌊L⌋₊ (4 * l₀) hMl le_rfl
  rw [hMs, hml] at h4
  rw [trunc_eq_TT hf1 (by linarith) g ζ]
  refine (dist_triangle _ (TT g ((4 * l₀ : ℕ) * (L / ⌊L⌋₊)) f (ζ + ((3 * TorusField.shift L : ℝ) : ℂ)) (List.finRange n)) _).trans_lt ?_
  rw [dist_eq_norm]
  linarith

/-- **STATEMENT (c) OF PROPOSITION 4**, in the form of the structure `TorusField.WeakSources`: exponential decay and
convergence of the truncated functions for every coupling `0 < g ≤ g₀`. -/
theorem weak_coupling_c : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g ≤ g₀ → TorusField.WeakSources g := by
  obtain ⟨g₁, hg₁, h1⟩ := sources_decay
  obtain ⟨g₂, hg₂, h2⟩ := sources_conv
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun g hg hg' => ⟨⟨1 / 192, by norm_num, fun n => ?_⟩, fun n f hf x hx => ?_⟩⟩
  · obtain ⟨K, L₀, _, h⟩ := h1 n
    exact ⟨K, L₀, fun L hL f hf hs ζ hζ => h g hg.le (hg'.trans (min_le_left _ _)) L hL f hf hs ζ hζ⟩
  · exact h2 g hg.le (hg'.trans (min_le_right _ _)) n f hf x (by rw [Complex.norm_real]; exact hx)

/-- Weak coupling holds for all smaller couplings. -/
lemma weakCoupling_mono {g₀ g₁ : ℝ} (h : TorusField.WeakCoupling g₀) (h1 : 0 < g₁) (h2 : g₁ ≤ g₀) : TorusField.WeakCoupling g₁ where
  pos := h1
  nonzero g hg hg' := h.nonzero g hg (hg'.trans h2)
  bound := by
    obtain ⟨K, hK⟩ := h.bound
    exact ⟨K, fun g hg hg' => hK g hg (hg'.trans h2)⟩
  conv g hg hg' := h.conv g hg (hg'.trans h2)

/-- **PROPOSITION 4, (a), (b), (c), WITHOUT PREMISES.** One number `g₀ > 0` serves all three statements. -/
theorem weak_coupling_abc : ∃ g₀ : ℝ, TorusField.WeakCoupling g₀ ∧ ∀ g : ℝ, 0 < g → g ≤ g₀ → TorusField.WeakSources g := by
  obtain ⟨g₁, h1⟩ := weak_coupling
  obtain ⟨g₂, hg₂, h2⟩ := weak_coupling_c
  exact ⟨min g₁ g₂, weakCoupling_mono h1 (lt_min h1.pos hg₂) (min_le_left _ _), fun g hg hg' => h2 g hg (hg'.trans (min_le_right _ _))⟩

end ClusterExpansion

end Part7
