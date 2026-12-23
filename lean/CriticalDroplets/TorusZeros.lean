import CriticalDroplets.ZeroDensity
import CriticalDroplets.TorusUnits
import CriticalDroplets.WeakCouplingTheorem

/-!
# The zeros of the `φ³` theory on a large torus, and the cut of its free energy

The counterpart in two dimensions of Theorem 2 (b): the last part of Theorem 3 (b).

`partChi L λ` is the partition function of the theory with the potential `i (:χ³: + λ χ)` on the torus of side `L`. The units are those of the function `Φ` in the theorem: the coupling is one, and the unit of length is
`g^(-1/2)`. All its zeros are real (`TorusChi.lean`), and for large `L` they are smaller than `λ(b₀)`.

* `zeros_on_torus`: **the number of zeros larger than `λ`, divided by the area `L²`, converges for `L → ∞` to a function `N(λ)` for all real `λ` with at most countably many exceptions, and there
  `Im Φ(λ ± i0) = ∓ π N(λ)`.** The function `N` does not increase, it is zero for `λ > λ₀` and positive for `λ < λ₀`. So the cut of the free energy is the limit of the zeros, and it begins where they end.

The proof. A contour integral over the circle around `λ(b₀)` with a weight that vanishes where the circle crosses the cut gives the integral of the number of zeros (`ZeroDensity.lean`, `weighted_limit`). Near the crossing
point the logarithmic derivative of the partition function is at most a multiple of the inverse distance from the real axis, because its imaginary part has one sign in the half-plane. So nothing has to be known about the growth
of the partition function for large `|λ|`. The number of zeros does not decrease with the length of the interval, so that the convergence of its integral implies its convergence at the points of continuity of the limit
(`exists_density_ae`). The phase of the partition function above the cut counts the zeros (`boundary_value_ae`). In contrast to one dimension no statement excludes that a point carries a positive fraction of the zeros, so that
the continuity of `N` is not claimed.
-/

set_option linter.style.longLine false

open Metric Set Filter Topology MeasureTheory
open scoped ComplexConjugate Real

/-! ### The density of the zeros of a long system, without an assumption on atoms -/

namespace FreeEnergy

section WeakDensity

variable {α : Type*} {l : Filter α} {V : α → ℝ} {Z : α → ℂ → ℂ} {Φ : ℂ → ℂ}

/-- **The free energy exists** if it converges for `0 < λ < 2`. -/
theorem exists_family_near [l.NeBot] {V : α → ℝ} {Z : α → ℂ → ℂ} (hV : Tendsto V l atTop) (hly : ∀ᶠ n in l, LeeYang (Z n))
    (hnz : ∀ᶠ n in l, ∀ x : ℝ, 0 ≤ x → Z n x ≠ 0)
    (hbd : ∀ K : Set ℂ, IsCompact K → ∃ C, ∀ᶠ n in l, ∀ z ∈ K, ‖Z n z‖ ≤ Real.exp (C * V n))
    (hlim : ∀ x : ℝ, 0 < x → x < 2 → ∃ a, Tendsto (fun n => (V n)⁻¹ * Real.log ‖Z n x‖) l (𝓝 a)) : ∃ Φ : ℂ → ℂ, Family l V Z Φ := by
  have hV0 : ∀ᶠ n in l, 0 < V n := hV.eventually_gt_atTop 0
  have hre : ∀ x : ℝ, (x : ℂ) ∈ cutPlane 0 → 0 < x := fun x hx => by
    rcases mem_cutPlane_zero.1 hx with h | h
    · rw [Complex.ofReal_im] at h; exact absurd rfl h
    · rwa [Complex.ofReal_re] at h
  obtain ⟨Φ, h1, h2, h3, h4, L, h5, h6⟩ := limit_exists (cutMap (a := 0) (x₀ := 1) one_pos) (V := V) (Z := Z) hV0 (fun K hKU _ => by
      filter_upwards [hly, hnz] with n hn hn' z hz
      refine ⟨hn.differentiable z, ?_⟩
      rcases mem_cutPlane_zero.1 (hKU hz) with h | h
      · exact hn.ne_zero ⟨((0 : ℝ) : ℂ), hn' 0 le_rfl⟩ h
      · by_cases him : z.im = 0
        · have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
          rw [hz']; exact hn' z.re h.le
        · exact hn.ne_zero ⟨((0 : ℝ) : ℂ), hn' 0 le_rfl⟩ him) (fun K _ hK => hbd K hK)
    (by filter_upwards [hly] with n hn x _ using hn.im_real x) one_pos fun x hx1 hx => hlim x (hre x hx) (by linarith [(abs_lt.1 hx1).2])
  refine ⟨Φ, hV, hly, hnz, hbd, h1, fun x hx => h2 x (Or.inr (by rw [Complex.ofReal_re]; exact hx)), h3, h4, fun K hKU hK => ?_⟩
  exact deriv_bound_of_branches (isOpen_cutPlane 0) hV0 h1.continuousOn h5 h6 hKU hK

/-- **The density of the zeros, without an assumption on atoms.** The number of zeros in `(-a, 0)` per volume converges to a nondecreasing function `N(a)` at every point `a` at which `N` is continuous, that is, at all points with at most countably many exceptions.
Nothing is assumed about the growth of the partition functions. The integral of the number of zeros converges (`wsum_limit`), and the number of zeros lies between two of its difference quotients (`wsum_squeeze`). -/
theorem exists_density_ae [l.NeBot] [l.IsCountablyGenerated] (h : Family l V Z Φ) :
    ∃ N : ℝ → ℝ, (∀ a : ℝ, 0 < a → 0 ≤ N a) ∧ MonotoneOn N (Ioi 0) ∧
      ∀ a : ℝ, 0 < a → ContinuousAt N a → Tendsto (fun n => (V n)⁻¹ * (zeroCount (Z n) a : ℝ)) l (𝓝 (N a)) := by
  choose! S hS using fun (a : ℝ) (ha : 0 < a) => wsum_limit h ha
  have hV0 : ∀ᶠ n in l, 0 < V n := h.V_lim.eventually_gt_atTop 0
  have hsq : ∀ᶠ n in l, ∀ a a' : ℝ, a ≤ a' → (zeroCount (Z n) a : ℝ) * (a' - a) ≤ wsum (Z n) a' - wsum (Z n) a ∧
      wsum (Z n) a' - wsum (Z n) a ≤ (zeroCount (Z n) a' : ℝ) * (a' - a) := by
    filter_upwards [h.ly, h.nz] with n hly hnz a a' haa
    exact wsum_squeeze hly.differentiable (by have := hnz 0 le_rfl; rwa [Complex.ofReal_zero] at this) haa
  set D : ℝ → ℝ → ℝ := fun a a' => (S a' - S a) / (a' - a) with hD
  have hDlim : ∀ a a' : ℝ, 0 < a → a < a' → Tendsto (fun n => (V n)⁻¹ * ((wsum (Z n) a' - wsum (Z n) a) / (a' - a))) l (𝓝 (D a a')) := fun a a' ha haa => by
    have h1 := ((hS a' (ha.trans haa)).sub (hS a ha)).div_const (a' - a)
    refine h1.congr fun n => ?_
    ring
  have hup : ∀ a a' : ℝ, 0 < a → a < a' → ∀ᶠ n in l, (V n)⁻¹ * (zeroCount (Z n) a : ℝ) ≤ (V n)⁻¹ * ((wsum (Z n) a' - wsum (Z n) a) / (a' - a)) := fun a a' _ haa => by
    filter_upwards [hsq, hV0] with n h1 h2
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h2.le)
    rw [le_div_iff₀ (by linarith)]; exact (h1 a a' haa.le).1
  have hlo : ∀ a a' : ℝ, 0 < a → a < a' → ∀ᶠ n in l, (V n)⁻¹ * ((wsum (Z n) a' - wsum (Z n) a) / (a' - a)) ≤ (V n)⁻¹ * (zeroCount (Z n) a' : ℝ) := fun a a' _ haa => by
    filter_upwards [hsq, hV0] with n h1 h2
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h2.le)
    rw [div_le_iff₀ (by linarith)]; exact (h1 a a' haa.le).2
  -- the difference quotients do not decrease
  have hD0 : ∀ a a' : ℝ, 0 < a → a < a' → 0 ≤ D a a' := fun a a' ha haa => by
    refine ge_of_tendsto (hDlim a a' ha haa) ?_
    filter_upwards [hup a a' ha haa, hV0] with n h1 h2
    exact (mul_nonneg (inv_nonneg.2 h2.le) (Nat.cast_nonneg _)).trans h1
  have hDD : ∀ a b c : ℝ, 0 < a → a < b → b < c → D a b ≤ D b c := fun a b c ha hab hbc => by
    refine le_of_tendsto_of_tendsto (hDlim a b ha hab) (hDlim b c (ha.trans hab) hbc) ?_
    filter_upwards [hlo a b ha hab, hup b c (ha.trans hab) hbc] with n h1 h2 using h1.trans h2
  -- the right derivative of `S`
  set N : ℝ → ℝ := fun a => sInf (D a '' Ioi a) with hN
  have hne : ∀ a : ℝ, (D a '' Ioi a).Nonempty := fun a => ⟨D a (a + 1), a + 1, by simp, rfl⟩
  have hbb : ∀ a : ℝ, 0 < a → BddBelow (D a '' Ioi a) := fun a ha => ⟨0, by rintro _ ⟨b, hb, rfl⟩; exact hD0 a b ha hb⟩
  have hND : ∀ a b : ℝ, 0 < a → a < b → N a ≤ D a b := fun a b ha hab => csInf_le (hbb a ha) ⟨b, hab, rfl⟩
  have hDN : ∀ a b : ℝ, 0 < a → a < b → D a b ≤ N b := fun a b ha hab => le_csInf (hne b) (by rintro _ ⟨c, hc, rfl⟩; exact hDD a b c ha hab hc)
  refine ⟨N, fun a ha => le_csInf (hne a) (by rintro _ ⟨b, hb, rfl⟩; exact hD0 a b ha hb), fun a ha b hb hab => ?_, fun a ha hc => ?_⟩
  · rcases hab.eq_or_lt with h1 | h1
    · rw [h1]
    · exact (hND a b ha h1).trans (hDN a b ha h1)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    -- a point to the right
    obtain ⟨_, ⟨b, hb, rfl⟩, hb2⟩ := exists_lt_of_csInf_lt (hne a) (show sInf (D a '' Ioi a) < N a + ε by rw [hN]; linarith)
    -- a point to the left
    obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c : ℝ, 0 < c ∧ c < a ∧ N a - ε < N c := by
      have h1 : ∀ᶠ c in 𝓝[<] a, N a - ε < N c := nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds (by linarith)))
      obtain ⟨c, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT ha)).exists
      exact ⟨c, h3.1, h3.2, h2⟩
    filter_upwards [hup a b ha hb, (hDlim a b ha hb).eventually (gt_mem_nhds hb2), hlo c a hc1 hc2,
      (hDlim c a hc1 hc2).eventually (lt_mem_nhds (hc3.trans_le (hND c a hc1 hc2)))] with n h1 h2 h3 h4
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- A nondecreasing function on `(0, ∞)` is continuous at all points with at most countably many exceptions. -/
lemma countable_not_continuousAt {N : ℝ → ℝ} (hN : MonotoneOn N (Ioi 0)) : {a : ℝ | 0 < a ∧ ¬ ContinuousAt N a}.Countable := by
  have h1 : {x : ℝ | x ∈ Ioi (0 : ℝ) ∧ ¬ ContinuousWithinAt N (Ioi 0) x}.Countable := hN.countable_not_continuousWithinAt
  have h2 : {a : ℝ | 0 < a ∧ ¬ ContinuousAt N a} ⊆ {x : ℝ | x ∈ Ioi (0 : ℝ) ∧ ¬ ContinuousWithinAt N (Ioi 0) x} := fun a ha => ⟨ha.1, fun h => ha.2 (h.continuousAt (Ioi_mem_nhds ha.1))⟩
  exact h1.mono h2

/-- Points of continuity in every interval. -/
lemma exists_continuousAt {N : ℝ → ℝ} (hN : MonotoneOn N (Ioi 0)) {b c : ℝ} (hb : 0 ≤ b) (hbc : b < c) : ∃ a, b < a ∧ a < c ∧ ContinuousAt N a := by
  obtain ⟨a, h1, h2⟩ := ((countable_not_continuousAt hN).dense_compl ℝ).exists_mem_open (isOpen_Ioo (a := b) (b := c)) ⟨(b + c) / 2, by constructor <;> linarith⟩
  refine ⟨a, h2.1, h2.2, ?_⟩
  by_contra h3
  exact h1 ⟨hb.trans_lt h2.1, h3⟩

/-- **The density of the zeros is the imaginary part of the free energy on the cut**: `Im Φ(-a + iδ) → -π N(a)` for `δ → 0+`, at every point `a` at which `N` is continuous. -/
theorem boundary_value_ae [l.NeBot] [l.IsCountablyGenerated] (h : Family l V Z Φ) {N : ℝ → ℝ} (hNm : MonotoneOn N (Ioi 0))
    (hN : ∀ a : ℝ, 0 < a → ContinuousAt N a → Tendsto (fun n => (V n)⁻¹ * (zeroCount (Z n) a : ℝ)) l (𝓝 (N a))) {a : ℝ} (ha : 0 < a) (hc : ContinuousAt N a) :
    Tendsto (fun δ : ℝ => (Φ (((-a : ℝ) : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (-(π * N a))) := by
  have hpi := Real.pi_pos
  have hV0 : ∀ᶠ n in l, 0 < V n := h.V_lim.eventually_gt_atTop 0
  obtain ⟨A, hA1, -, hAc⟩ := exists_continuousAt hNm (show (0 : ℝ) ≤ a + 1 by linarith) (show a + 1 < a + 2 by linarith)
  have hA : 0 < A := by linarith
  obtain ⟨Γ, hΓd, hΓr, hΓ, -⟩ := remainder_limit h hA (hN _ hA hAc)
  -- the estimate for a finite `δ`
  have key : ∀ ε : ℝ, 0 < ε → ε < a → 2 * ε ≤ 1 → ContinuousAt N (a + 2 * ε) → ContinuousAt N (a - ε) → ∀ δ : ℝ, 0 < δ →
      |(Γ (((-a : ℝ) : ℂ) + δ * Complex.I)).im - (Φ (((-a : ℝ) : ℂ) + δ * Complex.I)).im - π * N a| ≤
        δ / ε * N A + π * (N (a + 2 * ε) - N (a - ε)) := by
    intro ε hε hεa hε1 hc1 hc2 δ hδ
    have him : 0 < (((-a : ℝ) : ℂ) + δ * Complex.I).im := by simp; exact hδ
    have h1 := im_logSum_limit h hA (hN _ hA hAc) hΓd hΓr hΓ him
    have h2 := (h1.sub ((hN a ha hc).const_mul π)).abs
    have h3 := ((hN A hA hAc).const_mul (δ / ε)).add (((hN (a + 2 * ε) (by linarith) hc1).sub (hN (a - ε) (by linarith) hc2)).const_mul π)
    refine le_of_tendsto_of_tendsto h2 h3 ?_
    filter_upwards [hV0, h.ly, h.nz] with n hVn hly hnz
    have h00 : Z n 0 ≠ 0 := by have := hnz 0 le_rfl; rwa [Complex.ofReal_zero] at this
    have h4 := sum_arg_bound (a := a) hδ hε (zo (Z n) A)
    rw [card_zo_filter hly.differentiable h00 (show a ≤ A by linarith), card_zo_filter hly.differentiable h00 (show a + 2 * ε ≤ A by linarith),
      card_zo_filter hly.differentiable h00 (show a - ε ≤ A by linarith), card_zo hly.differentiable h00] at h4
    have h5 : (logSum (zo (Z n) A) (((-a : ℝ) : ℂ) + δ * Complex.I)).im =
        ((zo (Z n) A).map fun x => (((-a - x : ℝ) : ℂ) + δ * Complex.I).arg).sum := by
      rw [logSum_im]
      congr 1
      refine Multiset.map_congr rfl fun y _ => ?_
      congr 1; push_cast; ring
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hVn.le)
    rw [← abs_of_nonneg (inv_nonneg.2 hVn.le), ← abs_mul, abs_of_nonneg (inv_nonneg.2 hVn.le)] at h6
    refine le_trans (le_of_eq ?_) (h6.trans (le_of_eq ?_))
    · congr 1; ring
    · ring
  -- `Γ` is real and continuous at `-a`
  have hΓc : Tendsto (fun δ : ℝ => (Γ (((-a : ℝ) : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 0) := by
    have hmem : ((-a : ℝ) : ℂ) ∈ cutPlane (-A) := Or.inr (by rw [Complex.ofReal_re]; linarith)
    have h1 : ContinuousAt Γ ((-a : ℝ) : ℂ) := (hΓd.differentiableAt ((isOpen_cutPlane _).mem_nhds hmem)).continuousAt
    have h2 : Tendsto (fun δ : ℝ => ((-a : ℝ) : ℂ) + δ * Complex.I) (𝓝[>] 0) (𝓝 ((-a : ℝ) : ℂ)) := by
      have h3 : Continuous fun δ : ℝ => ((-a : ℝ) : ℂ) + δ * Complex.I := by fun_prop
      have h4 := h3.tendsto 0
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have h3 := ((Complex.continuous_im.tendsto _).comp (h1.tendsto.comp h2))
    rw [hΓr (-a) (by linarith)] at h3
    exact h3
  rw [Metric.tendsto_nhds]
  intro η hη
  -- the choice of `ε`: small, and such that `N` is continuous at `a - ε` and `a + 2 ε`
  obtain ⟨ε, hε, hεa, hε1, hc1, hc2, hεN⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < a ∧ 2 * ε ≤ 1 ∧ ContinuousAt N (a + 2 * ε) ∧ ContinuousAt N (a - ε) ∧ π * (N (a + 2 * ε) - N (a - ε)) < η / 3 := by
    have h1 : Tendsto (fun ε : ℝ => π * (N (a + 2 * ε) - N (a - ε))) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun ε : ℝ => a + 2 * ε) (𝓝[>] 0) (𝓝 a) := by
        have h3 : Continuous fun ε : ℝ => a + 2 * ε := by fun_prop
        have h4 := h3.tendsto 0; rw [mul_zero, add_zero] at h4; exact h4.mono_left nhdsWithin_le_nhds
      have h5 : Tendsto (fun ε : ℝ => a - ε) (𝓝[>] 0) (𝓝 a) := by
        have h3 : Continuous fun ε : ℝ => a - ε := by fun_prop
        have h4 := h3.tendsto 0; rw [sub_zero] at h4; exact h4.mono_left nhdsWithin_le_nhds
      have h6 := ((hc.tendsto.comp h2).sub (hc.tendsto.comp h5)).const_mul π
      rwa [sub_self, mul_zero] at h6
    obtain ⟨u, hu, hu1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.eventually (gt_mem_nhds (show 0 < η / 3 by linarith)))
    have hu0 : (0 : ℝ) < u := hu
    have hbad : ((fun ε : ℝ => a + 2 * ε) ⁻¹' {a : ℝ | 0 < a ∧ ¬ ContinuousAt N a} ∪ (fun ε : ℝ => a - ε) ⁻¹' {a : ℝ | 0 < a ∧ ¬ ContinuousAt N a}).Countable :=
      ((countable_not_continuousAt hNm).preimage fun x y hxy => by simpa using hxy).union ((countable_not_continuousAt hNm).preimage fun x y hxy => by simpa using hxy)
    have hm : 0 < min u (min a (1 / 2)) := lt_min hu0 (lt_min ha (by norm_num))
    obtain ⟨ε, h2, h3⟩ := (hbad.dense_compl ℝ).exists_mem_open isOpen_Ioo ⟨min u (min a (1 / 2)) / 2, half_pos hm, half_lt_self hm⟩
    have h4 : ε < u := h3.2.trans_le (min_le_left _ _)
    have h5 : ε < a := h3.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h6 : ε < 1 / 2 := h3.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨ε, h3.1, h5, by linarith, ?_, ?_, hu1 ⟨h3.1, h4⟩⟩
    · by_contra h7; exact h2 (Or.inl ⟨by linarith [h3.1], h7⟩)
    · by_contra h7; exact h2 (Or.inr ⟨by linarith, h7⟩)
  have h1 : Tendsto (fun δ : ℝ => δ / ε * N A) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun δ : ℝ => δ / ε * N A := by fun_prop
    have h3 := h2.tendsto 0; rw [zero_div, zero_mul] at h3; exact h3.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h1.eventually (gt_mem_nhds (show 0 < η / 3 by linarith)),
    (Metric.tendsto_nhds.1 hΓc) (η / 3) (by linarith)] with δ hδ h2 h3
  have h4 := key ε hε hεa hε1 hc1 hc2 δ hδ
  rw [Real.dist_eq, sub_zero] at h3
  rw [Real.dist_eq]
  have h5 := abs_le.1 h4
  have h6 := abs_lt.1 h3
  rw [abs_lt]; constructor <;> linarith

end WeakDensity

/-! ### Counting the zeros above a point -/

section Count

/-- The number of real zeros of `f` that are larger than `x`, with their multiplicities. -/
noncomputable def zerosAbove (f : ℂ → ℂ) (x : ℝ) : ℕ := ∑ᶠ y ∈ Ioi x, analyticOrderNatAt f ((y : ℝ) : ℂ)

/-- Translation and multiplication by an exponential do not change the order of a zero. -/
lemma order_translate {f g E : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hE : Differentiable ℂ E) (hg0 : ∃ z, g z ≠ 0) {c : ℂ} (hfg : ∀ z, f (c + z) = g z * Complex.exp (E z)) (x : ℂ) :
    analyticOrderNatAt f (c + x) = analyticOrderNatAt g x := by
  have hga : AnalyticAt ℂ g x := hg.analyticAt x
  have htop : analyticOrderAt g x ≠ ⊤ := fun h => by
    rw [analyticOrderAt_eq_top] at h
    obtain ⟨z, hz⟩ := hg0
    exact hz (congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hg.analyticAt z) analyticOnNhd_const h) z)
  obtain ⟨h, hh, hh0, hgh⟩ := hga.analyticOrderAt_ne_top.1 htop
  have h1 : analyticOrderAt f (c + x) = (analyticOrderNatAt g x : ℕ) := by
    refine (hf.analyticAt _).analyticOrderAt_eq_natCast.2 ⟨fun w => h (w - c) * Complex.exp (E (w - c)), ?_, ?_, ?_⟩
    · have hs : AnalyticAt ℂ (fun w : ℂ => w - c) (c + x) := analyticAt_id.sub analyticAt_const
      have h2 : AnalyticAt ℂ (fun w => h (w - c)) (c + x) := AnalyticAt.comp (g := h) (f := fun w : ℂ => w - c) (by simpa using hh) hs
      have h3 : AnalyticAt ℂ (fun w => Complex.exp (E (w - c))) (c + x) := (hE.comp (differentiable_id.sub_const c)).cexp.analyticAt _
      exact h2.mul h3
    · simp only [add_sub_cancel_left]; exact mul_ne_zero hh0 (Complex.exp_ne_zero _)
    · have h2 : Tendsto (fun w : ℂ => w - c) (𝓝 (c + x)) (𝓝 x) := by
        have h3 : Continuous fun w : ℂ => w - c := by fun_prop
        have h4 := h3.tendsto (c + x); rwa [add_sub_cancel_left] at h4
      filter_upwards [h2.eventually hgh] with w hw
      have h3 := hfg (w - c)
      rw [add_sub_cancel] at h3
      rw [h3, hw, smul_eq_mul, smul_eq_mul]
      have h4 : w - c - x = w - (c + x) := by ring
      rw [h4]; ring
  rw [analyticOrderNatAt, h1, ENat.toNat_natCast]

/-- The zeros above `c - a` are the zeros of the translated function in `(-a, 0)`, if there is no zero at or above `c`. -/
lemma zerosAbove_eq {f g E : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hE : Differentiable ℂ E) (hg0 : ∃ z, g z ≠ 0) {c : ℝ} (hfg : ∀ z, f (c + z) = g z * Complex.exp (E z))
    (hno : ∀ y : ℝ, c ≤ y → f y ≠ 0) (a : ℝ) : zerosAbove f (c - a) = zeroCount g a := by
  have h1 : zerosAbove f (c - a) = ∑ᶠ y ∈ Ioo (c - a) c, analyticOrderNatAt f ((y : ℝ) : ℂ) := by
    refine finsum_mem_inter_support_eq _ _ _ ?_
    ext y
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo, Function.mem_support]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨⟨h2, ?_⟩, h3⟩
      by_contra h4
      exact h3 (by rw [analyticOrderNatAt, (hf.analyticAt _).analyticOrderAt_eq_zero.2 (hno y (not_lt.1 h4))]; rfl)
    · rintro ⟨⟨h2, -⟩, h3⟩; exact ⟨h2, h3⟩
  rw [h1, zeroCount]
  have hbij : BijOn (fun x : ℝ => c + x) (Ioo (-a) 0) (Ioo (c - a) c) :=
    ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun x _ y _ hxy => by simpa using hxy, fun y hy => ⟨y - c, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by simp⟩⟩
  refine (finsum_mem_eq_of_bijOn _ hbij fun x _ => ?_).symm
  have h2 := order_translate hf hg hE hg0 hfg (x : ℂ)
  rw [← h2]; congr 1; push_cast; rfl

/-- Only finitely many zeros lie above a point, if there are none at or above `c`. -/
lemma finite_zerosAbove {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ z, f z ≠ 0) {c : ℝ} (hno : ∀ y : ℝ, c ≤ y → f y ≠ 0) (x : ℝ) : {y : ℝ | x < y ∧ f y = 0}.Finite := by
  refine (finite_zeros hf h0 x c).subset fun y hy => ⟨⟨hy.1.le, ?_⟩, hy.2⟩
  by_contra h1
  exact hno y (not_le.1 h1).le hy.2

end Count

end FreeEnergy

/-! ### The torus -/

namespace TorusField

open FreeEnergy FalseVacuum

section Zeros

/-- **The partition function of the theory with the potential `i (:χ³: + λ χ)` on the torus of side `L`**, in the units in which the coupling is one. The field `χ = φ - i/6` is defined through the field `φ` of mass one, as in
`TorusChi.lean`, with `λ = λ(1) + ζ = ζ + 1/12`. -/
noncomputable def partChi (L : ℝ) (lam : ℂ) : ℂ := Z 1 L fun _ => lam - lamR (1 ^ 2)

lemma differentiable_Z_const (g : ℝ) {L : ℝ} (hL : 0 < L) : Differentiable ℂ fun ζ : ℂ => Z g L fun _ => ζ := fun ζ =>
  (analyticOnNhd_Z_const g hL ζ (mem_univ _)).differentiableAt

/-- **One theory for all couplings**: two couplings `g, g'` on tori of the same side in the unit `g^(-1/2)`. The partition functions as functions of `λ = λ(g²) + ζ` differ by an exponential, so that they have the same zeros. -/
lemma exists_units {g g' : ℝ} (hg : 0 < g) (hg' : 0 < g') {L : ℝ} (hL : 0 < L) : ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ lam : ℂ,
    (Z g (L / Real.sqrt g) fun _ => lam - lamR (g ^ 2)) = (Z g' (L / Real.sqrt g') fun _ => lam - lamR (g' ^ 2)) * Complex.exp (E lam) := by
  obtain ⟨N₀, ε, hN₀, -, h3⟩ := free_energy_limit
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  have hs' : 0 < Real.sqrt g' := Real.sqrt_pos.2 hg'
  have hlim : ∀ {g L : ℝ}, 0 < L → ∀ ζ : ℂ, Tendsto (fun m => ratio planeVarLat g L m ζ) atTop (𝓝 (Z g L fun _ => ζ)) := fun hL ζ => tendsto_latticeZ _ hL ζ
  have h4 := change_of_units (v := planeVarLat) tendsto_planeVarLat_log hN₀ (ε := ε) (fun L hL => (h3 L hL).congr fun m => by rw [latticeN_eq, cast_succ_div])
    hg hg' (div_pos hL hs) (div_pos hL hs') (by rw [div_pow, div_pow, Real.sq_sqrt hg.le, Real.sq_sqrt hg'.le]; field_simp)
    (Z := fun ζ => Z g (L / Real.sqrt g) fun _ => ζ) (Z₀ := fun ζ => Z g' (L / Real.sqrt g') fun _ => ζ) (hlim (div_pos hL hs)) (hlim (div_pos hL hs'))
  refine ⟨fun lam => (((L / Real.sqrt g) ^ 2 : ℝ) : ℂ) * (1 / (108 * (g : ℂ) ^ 2) + (lam - lamR (g ^ 2)) / 6 - (-(1 / (8 * Real.pi)) + ε (L / Real.sqrt g) : ℝ)) -
      (((L / Real.sqrt g') ^ 2 : ℝ) : ℂ) * (1 / (108 * (g' : ℂ) ^ 2) + (lam - lamR (g ^ 2) + lamR (g ^ 2) - lamR (g' ^ 2)) / 6 - (-(1 / (8 * Real.pi)) + ε (L / Real.sqrt g') : ℝ)), by fun_prop, fun lam => ?_⟩
  have h5 := h4 (lam - lamR (g ^ 2))
  beta_reduce at h5 ⊢
  rw [h5]
  congr 2
  funext _; ring

/-- The partition function in the units of the coupling `g`. -/
lemma partChi_units {g : ℝ} (hg : 0 < g) {L : ℝ} (hL : 0 < L) : ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ lam : ℂ, partChi L lam = (Z g (L / Real.sqrt g) fun _ => lam - lamR (g ^ 2)) * Complex.exp (E lam) := by
  obtain ⟨E, h1, h2⟩ := exists_units one_pos hg hL
  refine ⟨E, h1, fun lam => ?_⟩
  rw [← h2 lam, Real.sqrt_one, div_one]; rfl

lemma differentiable_partChi {L : ℝ} (hL : 0 < L) : Differentiable ℂ (partChi L) := (differentiable_Z_const 1 hL).comp (differentiable_id.sub_const _)

/-- **All zeros of the partition function are real**, on every torus. -/
lemma partChi_zeros_real {L : ℝ} (hL : 0 < L) {lam : ℂ} (h : partChi L lam = 0) : lam.im = 0 := by
  have h1 := Z_zeros_real one_pos hL h
  rwa [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1

/-- **On large tori no zero is larger than or equal to `λ(g₀²)`.** Every such `λ` is `λ(g²)` for a coupling `g ≤ g₀`, and the partition function has no zero at `ζ = 0` for these couplings. -/
lemma eventually_partChi_ne_zero {g₀ : ℝ} (hg₀ : 0 < g₀) (h : ∀ᶠ L : ℝ in atTop, ∀ g : ℝ, 0 < g → g ≤ g₀ → (Z g L fun _ => 0) ≠ 0) :
    ∀ᶠ L : ℝ in atTop, ∀ x : ℝ, lamR (g₀ ^ 2) ≤ x → partChi L x ≠ 0 := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (L₀ * Real.sqrt g₀), eventually_gt_atTop 0] with L hL hL0 x hx
  obtain ⟨g, hg, hgg, hgx⟩ : ∃ g : ℝ, 0 < g ∧ g ≤ g₀ ∧ lamR (g ^ 2) = x := by
    rcases hx.eq_or_lt with h1 | h1
    · exact ⟨g₀, hg₀, le_rfl, h1⟩
    · obtain ⟨b, hb1, hb2, hb3⟩ := exists_coupling (b₁ := g₀ ^ 2) (by positivity) h1
      exact ⟨Real.sqrt b, Real.sqrt_pos.2 hb1, by rw [Real.sqrt_le_left hg₀.le]; exact hb2.le, by rw [Real.sq_sqrt hb1.le]; exact hb3⟩
  obtain ⟨E, -, hE⟩ := partChi_units hg hL0
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  rw [hE, hgx, sub_self]
  refine mul_ne_zero (hL₀ _ ?_ g hg hgg) (Complex.exp_ne_zero _)
  rw [le_div_iff₀ hs]
  rcases le_or_gt L₀ 0 with h1 | h1
  · exact (mul_nonpos_of_nonpos_of_nonneg h1 hs.le).trans hL0.le
  · exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgg) h1.le).trans hL

end Zeros

section Main

/-- The theories at the coupling `g₀` on large tori form a `Family` in the variable `z = λ - λ(g₀²)`, and its free energy is `Φ` up to an affine function. -/
lemma exists_torus_family {g₀ : ℝ} (hW : WeakCoupling g₀) (hU : ∀ᶠ L : ℝ in atTop, ∀ g : ℝ, 0 < g → g ≤ g₀ → (Z g L fun _ => 0) ≠ 0) {lam₀ : ℝ} {Φ : ℂ → ℂ} (h0 : lam₀ < lamR (g₀ ^ 2))
    (hΦ : DifferentiableOn ℂ Φ (cutPlane lam₀)) (hreal : ∀ x : ℝ, lam₀ < x → (Φ x).im = 0)
    (hconv : ∀ ζ : ℂ, (ζ.im ≠ 0 ∨ ‖ζ‖ < 1) → Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖Z g₀ L fun _ => ζ‖)) atTop
      (𝓝 (g₀ * (Φ (lamR (g₀ ^ 2) + ζ)).re - 1 / (108 * g₀ ^ 2) - 1 / (8 * Real.pi) - ζ.re / 6))) :
    ∃ Ψ : ℂ → ℂ, Family atTop (fun L : ℝ => L ^ 2) (fun L z => Z g₀ (L / Real.sqrt g₀) fun _ => z) Ψ ∧
      ∀ z ∈ cutPlane 0, Ψ z = Φ (lamR (g₀ ^ 2) + z) - (((1 / (108 * g₀ ^ 2) + 1 / (8 * Real.pi)) / g₀ : ℝ) + ((1 / (6 * g₀) : ℝ) : ℂ) * z) := by
  have hg₀ := hW.pos
  have hs : 0 < Real.sqrt g₀ := Real.sqrt_pos.2 hg₀
  have hscale : Tendsto (fun L : ℝ => L / Real.sqrt g₀) atTop atTop := tendsto_id.atTop_div_const hs
  have hsq : ∀ L : ℝ, (L / Real.sqrt g₀) ^ 2 = L ^ 2 / g₀ := fun L => by rw [div_pow, Real.sq_sqrt hg₀.le]
  obtain ⟨Ψ, hF⟩ := exists_family_near (l := atTop) (V := fun L : ℝ => L ^ 2) (Z := fun L z => Z g₀ (L / Real.sqrt g₀) fun _ => z) (tendsto_pow_atTop two_ne_zero)
    (by filter_upwards [eventually_gt_atTop 0] with L hL using leeYang_Z hg₀ (div_pos hL hs))
    (by
      filter_upwards [eventually_partChi_ne_zero hg₀ hU, eventually_gt_atTop 0] with L hL hL0 x hx h1
      obtain ⟨E, -, hE⟩ := partChi_units hg₀ hL0
      refine hL (lamR (g₀ ^ 2) + x) (by linarith) ?_
      rw [hE]
      have h2 : (((lamR (g₀ ^ 2) + x : ℝ)) : ℂ) - lamR (g₀ ^ 2) = x := by push_cast; ring
      rw [h2, h1, zero_mul])
    (fun K hK => bound_of_im_sq (Z := fun L z => Z g₀ (L / Real.sqrt g₀) fun _ => z) (c := g₀ / 2) (by
      filter_upwards [eventually_gt_atTop 0] with L hL z
      refine ((continuum_properties hg₀ (div_pos hL hs) (Z := fun ζ => Z g₀ (L / Real.sqrt g₀) fun _ => ζ) (v := planeVarLat) fun ζ => tendsto_latticeZ g₀ (div_pos hL hs) ζ).2.1 z).trans (le_of_eq ?_)
      rw [hsq]; congr 1; field_simp) hK)
    (fun x hx1 hx2 => by
      obtain ⟨a, ha⟩ := hW.pointwise x (by rw [abs_of_pos hx1]; exact hx2.le)
      refine ⟨g₀⁻¹ * a, ((ha.comp hscale).const_mul g₀⁻¹).congr fun L => ?_⟩
      rw [Function.comp_apply, hsq]; field_simp)
  refine ⟨Ψ, hF, ?_⟩
  set G : ℂ → ℂ := fun z => Φ (lamR (g₀ ^ 2) + z) - (((1 / (108 * g₀ ^ 2) + 1 / (8 * Real.pi)) / g₀ : ℝ) + ((1 / (6 * g₀) : ℝ) : ℂ) * z) with hG
  have hmaps : ∀ z ∈ cutPlane 0, ((lamR (g₀ ^ 2) : ℝ) : ℂ) + z ∈ cutPlane lam₀ := fun z hz => by
    rcases hz with h1 | h1
    · left; rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact h1
    · right; rw [Complex.add_re, Complex.ofReal_re]; linarith
  have hGd : DifferentiableOn ℂ G (cutPlane 0) := fun z hz => by
    have h1 : DifferentiableAt ℂ Φ (lamR (g₀ ^ 2) + z) := hΦ.differentiableAt ((isOpen_cutPlane lam₀).mem_nhds (hmaps z hz))
    have h2 : DifferentiableAt ℂ (fun z => Φ (lamR (g₀ ^ 2) + z)) z := DifferentiableAt.comp z (g := Φ) (f := fun z : ℂ => ((lamR (g₀ ^ 2) : ℝ) : ℂ) + z) h1 (by fun_prop)
    exact (h2.sub (by fun_prop)).differentiableWithinAt
  refine eqOn_of_real (isOpen_cutPlane 0) (isPreconnected_cutPlane 0) hF.diff hGd (x₀ := 1 / 2) (ε := 1 / 2) (Or.inr (by rw [Complex.ofReal_re]; norm_num)) (by norm_num) fun x hx _ => ?_
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have hx0 : 0 < x := by linarith
  have hx3 : x < 1 := by linarith
  -- the real parts
  have h1 := hF.conv x (Or.inr (by rw [Complex.ofReal_re]; exact hx0))
  have h2 := ((hconv x (Or.inr (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hx3))).comp hscale).const_mul g₀⁻¹
  have h3 : (Ψ x).re = g₀⁻¹ * (g₀ * (Φ (lamR (g₀ ^ 2) + x)).re - 1 / (108 * g₀ ^ 2) - 1 / (8 * Real.pi) - x / 6) := by
    have h4 := tendsto_nhds_unique (h1.neg.congr fun L => ?_) h2
    · rwa [neg_neg, Complex.ofReal_re] at h4
    · rw [Function.comp_apply, hsq]; field_simp
  -- both functions are real
  have h4 : (Φ (lamR (g₀ ^ 2) + x)).im = 0 := by
    have h5 := hreal (lamR (g₀ ^ 2) + x) (by linarith)
    push_cast at h5; exact h5
  refine Complex.ext ?_ ?_
  · rw [h3, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    field_simp; ring
  · rw [hF.real x hx0, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.ofReal_im, h4]; ring

/-- **THEOREM 3 (b) IN FULL: THE FREE ENERGY AND THE ZEROS ON LARGE TORI, WITHOUT PREMISES.**

`Z g L (fun _ => ζ)` is the partition function (4.10) of the `φ³` theory with the coupling `i g` on the torus of side `L`, and `partChi L λ` the one of the theory with the potential `i (:χ³: + λ χ)` on the torus of side `L`, in the
units in which the coupling is one. There are `g₀ > 0` (`b₀ = g₀²`), a function `e`, a real number `lam₀`, a function `Φ`, and a function `N` such that

* `e b = -lim L⁻² log |Z|` exists for `0 < b ≤ b₀`, `Φ` is analytic in the plane without `(-∞, lam₀]`, real at real points, with `Im Φ' > 0` for `Im λ > 0`, and `e b = b^(1/2) Φ(λ(b)) - 1/(108 b) - 1/(8π)`; `Φ` has no analytic
  continuation to a neighbourhood of `lam₀`;
* on every torus all zeros of `partChi L` are real; for large `L` they are smaller than `λ(b₀)`, and finitely many of them are larger than a given `x`;
* `N` does not increase, `N(x) = 0` for `x > lam₀` and `N(x) > 0` for `x < lam₀`; it is continuous at all points with at most countably many exceptions;
* **at every point `x` at which `N` is continuous, the number of zeros larger than `x`, divided by the area `L²`, tends to `N(x)` for `L → ∞`, and `Im Φ(x ± i0) = ∓ π N(x)`.** -/
theorem zeros_on_torus : ∃ g₀ : ℝ, 0 < g₀ ∧ ∃ (e : ℝ → ℝ) (lam₀ : ℝ) (Φ : ℂ → ℂ) (N : ℝ → ℝ),
    (∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 → Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖Z (Real.sqrt b) L fun _ => 0‖)) atTop (𝓝 (e b))) ∧
    DifferentiableOn ℂ Φ (cutPlane lam₀) ∧ (∀ x : ℝ, lam₀ < x → (Φ x).im = 0) ∧ (∀ z : ℂ, 0 < z.im → 0 < (deriv Φ z).im) ∧
    (∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 → lam₀ < lamR b ∧ (e b : ℂ) = Real.sqrt b * Φ (lamR b) - 1 / (108 * b) - 1 / (8 * Real.pi)) ∧
    (¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G lam₀ ∧ ∀ᶠ x : ℝ in 𝓝[>] lam₀, G x = Φ x) ∧
    (∀ L : ℝ, 0 < L → ∀ lam : ℂ, partChi L lam = 0 → lam.im = 0) ∧
    (∀ᶠ L : ℝ in atTop, (∀ lam : ℂ, partChi L lam = 0 → lam.re < lamR (g₀ ^ 2)) ∧ ∀ x : ℝ, {y : ℝ | x < y ∧ partChi L y = 0}.Finite) ∧
    Antitone N ∧ (∀ x : ℝ, lam₀ < x → N x = 0) ∧ (∀ x : ℝ, x < lam₀ → 0 < N x) ∧ {x : ℝ | ¬ ContinuousAt N x}.Countable ∧
    ∀ x : ℝ, ContinuousAt N x → Tendsto (fun L : ℝ => (zerosAbove (partChi L) x : ℝ) / L ^ 2) atTop (𝓝 (N x)) ∧
      Tendsto (fun δ : ℝ => (Φ ((x : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (-(π * N x))) ∧ Tendsto (fun δ : ℝ => (Φ ((x : ℂ) - δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (π * N x)) := by
  -- one `g₀` for the statements of Proposition 4, uniformly in the coupling
  obtain ⟨g₀, hW, hU⟩ : ∃ g₀ : ℝ, WeakCoupling g₀ ∧ ∀ᶠ L : ℝ in atTop, ∀ g : ℝ, 0 < g → g ≤ g₀ → (Z g L fun _ => 0) ≠ 0 := by
    obtain ⟨g₁, hW⟩ := ClusterExpansion.weak_coupling
    obtain ⟨g₂, K, hg₂, -, h2⟩ := ClusterExpansion.weak_coupling_a
    refine ⟨min g₁ g₂, ⟨lt_min hW.pos hg₂, fun g hg hg' => hW.nonzero g hg (hg'.trans (min_le_left _ _)), ?_, fun g hg hg' => hW.conv g hg (hg'.trans (min_le_left _ _))⟩, ?_⟩
    · obtain ⟨K, hK⟩ := hW.bound
      exact ⟨K, fun g hg hg' => hK g hg (hg'.trans (min_le_left _ _))⟩
    · filter_upwards [h2] with L hL g hg hg'
      exact (hL 0 (by simp) g hg (hg'.trans (min_le_right _ _))).1
  have hg₀ := hW.pos
  have hs : 0 < Real.sqrt g₀ := Real.sqrt_pos.2 hg₀
  obtain ⟨e, lam₀, Φ, h1, h2, h3, h4, h5, h6, -, -, -, h10⟩ := false_vacuum hg₀ hW.nonzero hW.bound_zero hW.pointwise
  have h01 : lam₀ < lamR (g₀ ^ 2) := (h5 (g₀ ^ 2) (by positivity) le_rfl).1
  have hno := eventually_partChi_ne_zero hg₀ hU
  -- the family at the coupling `g₀`, and the density of its zeros
  obtain ⟨Ψ, hF, hΨ⟩ := exists_torus_family hW hU h01 h2 h3 (h10 g₀ hg₀ le_rfl)
  generalize hlam₁ : lamR (g₀ ^ 2) = lam₁ at h01 hno hΨ
  obtain ⟨M, hM0, hMm, hMlim⟩ := exists_density_ae hF
  -- the number of zeros above a point
  have hcount : ∀ᶠ L : ℝ in atTop, ∀ a : ℝ, zerosAbove (partChi L) (lam₁ - a) = zeroCount (fun z : ℂ => Z g₀ (L / Real.sqrt g₀) fun _ => z) a := by
    filter_upwards [hno, eventually_gt_atTop 0] with L hL hL0 a
    obtain ⟨E, hE, hEq⟩ := partChi_units hg₀ hL0
    refine zerosAbove_eq (E := fun z => E (lam₁ + z)) (differentiable_partChi hL0) (differentiable_Z_const g₀ (div_pos hL0 hs)) (hE.comp (differentiable_id.const_add _)) ⟨Complex.I, ?_⟩ (fun z => ?_) hL a
    · exact Z_ne_zero hg₀ (div_pos hL0 hs) measurable_const (B := 1) (fun _ => by simp) one_pos fun _ => by simp
    · rw [hEq, hlam₁, add_sub_cancel_left]
  -- the boundary values of `Φ`
  have hΦbv : ∀ a : ℝ, 0 < a → ContinuousAt M a → Tendsto (fun δ : ℝ => (Φ (((lam₁ - a : ℝ) : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (-(π * M a))) := by
    intro a ha hc
    have h7 : Tendsto (fun δ : ℝ => δ / (6 * g₀)) (𝓝[>] 0) (𝓝 0) := by
      have h8 : Continuous fun δ : ℝ => δ / (6 * g₀) := by fun_prop
      have h9 := h8.tendsto 0; rw [zero_div] at h9; exact h9.mono_left nhdsWithin_le_nhds
    have h8 := (boundary_value_ae hF hMm hMlim ha hc).add h7
    rw [add_zero] at h8
    refine h8.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    have him : (((-a : ℝ) : ℂ) + δ * Complex.I).im = δ := by simp
    rw [hΨ _ (Or.inl (by rw [him]; exact hδ'.ne')), Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, him]
    have h9 : (lam₁ : ℂ) + (((-a : ℝ) : ℂ) + δ * Complex.I) = ((lam₁ - a : ℝ) : ℂ) + δ * Complex.I := by push_cast; ring
    rw [h9]; field_simp; ring
  -- at real points beyond the cut `Φ` is real
  have hΦreal : ∀ x : ℝ, lam₀ < x → Tendsto (fun δ : ℝ => (Φ ((x : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 0) := by
    intro x hx
    have h7 : ContinuousAt Φ (x : ℂ) := (h2.differentiableAt ((isOpen_cutPlane lam₀).mem_nhds (Or.inr (by rw [Complex.ofReal_re]; exact hx)))).continuousAt
    have h8 : Tendsto (fun δ : ℝ => (x : ℂ) + δ * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have h9 : Continuous fun δ : ℝ => (x : ℂ) + δ * Complex.I := by fun_prop
      have h11 := h9.tendsto 0
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h11
      exact h11.mono_left nhdsWithin_le_nhds
    have h9 := (Complex.continuous_im.tendsto _).comp (h7.tendsto.comp h8)
    rw [h3 x hx] at h9; exact h9
  -- the density vanishes before the cut
  have hMzero : ∀ a : ℝ, 0 < a → a < lam₁ - lam₀ → M a = 0 := by
    intro a ha ha1
    obtain ⟨a', h7, h8, h9⟩ := exists_continuousAt hMm ha.le ha1
    have ha' : 0 < a' := ha.trans h7
    have h11 := tendsto_nhds_unique (hΦbv a' ha' h9) (hΦreal (lam₁ - a') (by linarith))
    have h12 : M a' = 0 := by
      have h13 : π * M a' = 0 := by linarith
      exact (mul_eq_zero.1 h13).resolve_left Real.pi_pos.ne'
    exact le_antisymm ((hMm ha ha' h7.le).trans h12.le) (hM0 a ha)
  -- and it is positive on the cut
  have hMpos : ∀ a : ℝ, lam₁ - lam₀ < a → 0 < M a := by
    intro a ha
    have hd : 0 < lam₁ - lam₀ := by linarith
    by_contra hcon
    obtain ⟨A, h7, h8, h9⟩ := exists_continuousAt hMm hd.le ha
    have hA : 0 < A := hd.trans h7
    have h11 : M A = 0 := le_antisymm ((hMm hA (hA.trans h8) h8.le).trans (not_lt.1 hcon)) (hM0 A hA)
    have h12 := hMlim A hA h9
    rw [h11] at h12
    obtain ⟨Γ, hΓ, hΓΨ⟩ := continuation_of_density_zero hF hA h12
    -- a continuation of `Φ` beyond `lam₀`
    set G : ℂ → ℂ := fun w => Γ (w - lam₁) + (((1 / (108 * g₀ ^ 2) + 1 / (8 * Real.pi)) / g₀ : ℝ) + ((1 / (6 * g₀) : ℝ) : ℂ) * (w - lam₁)) with hG
    have hGd : DifferentiableOn ℂ G (cutPlane (lam₁ - A)) := fun w hw => by
      have h13 : w - (lam₁ : ℂ) ∈ cutPlane (-A) := by
        rcases hw with h14 | h14
        · left; rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h14
        · right; rw [Complex.sub_re, Complex.ofReal_re]; linarith
      have h14 : DifferentiableAt ℂ (fun w : ℂ => Γ (w - lam₁)) w :=
        DifferentiableAt.comp w (g := Γ) (f := fun w : ℂ => w - lam₁) (hΓ.differentiableAt ((isOpen_cutPlane _).mem_nhds h13)) (by fun_prop)
      exact (h14.add (by fun_prop)).differentiableWithinAt
    have hGΦ : EqOn G Φ (cutPlane lam₁) := fun w hw => by
      have h13 : w - (lam₁ : ℂ) ∈ cutPlane 0 := by
        rcases hw with h14 | h14
        · left; rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h14
        · right; rw [Complex.sub_re, Complex.ofReal_re]; linarith
      rw [hG]; beta_reduce
      rw [hΓΨ h13, hΨ _ h13, add_sub_cancel]; ring
    have h13 := eqOn_cutPlane h01.le (hGd.mono (cutPlane_mono (by linarith))) h2 hGΦ
    refine h6 ⟨G, hGd.analyticAt ((isOpen_cutPlane _).mem_nhds (Or.inr (by rw [Complex.ofReal_re]; linarith))), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact h13 (Or.inr (by rw [Complex.ofReal_re]; exact hx))
  -- the density as a function of `λ`
  set N : ℝ → ℝ := fun x => if x < lam₁ then M (lam₁ - x) else 0 with hN
  have hN1 : ∀ x : ℝ, x < lam₁ → N x = M (lam₁ - x) := fun x hx => by simp only [hN, hx, ite_true]
  have hN2 : ∀ x : ℝ, lam₁ ≤ x → N x = 0 := fun x hx => by simp only [hN, not_lt.2 hx, ite_false]
  have hNzero : ∀ x : ℝ, lam₀ < x → N x = 0 := fun x hx => by
    rcases lt_or_ge x lam₁ with h7 | h7
    · rw [hN1 x h7]; exact hMzero _ (by linarith) (by linarith)
    · exact hN2 x h7
  have hNc : ∀ x : ℝ, x < lam₁ → (ContinuousAt N x ↔ ContinuousAt M (lam₁ - x)) := by
    intro x hx
    have h7 : N =ᶠ[𝓝 x] fun x => M (lam₁ - x) := by filter_upwards [gt_mem_nhds hx] with y hy using hN1 y hy
    rw [continuousAt_congr h7]
    constructor
    · intro h8
      have h9 : M = fun a => M (lam₁ - (lam₁ - a)) := by funext a; congr 1; ring
      rw [h9]
      refine ContinuousAt.comp (g := fun x => M (lam₁ - x)) (f := fun a : ℝ => lam₁ - a) ?_ (by fun_prop)
      rw [sub_sub_cancel]; exact h8
    · intro h8
      exact ContinuousAt.comp (g := M) (f := fun x : ℝ => lam₁ - x) h8 (by fun_prop)
  have hsymm : ∀ z ∈ cutPlane lam₀, Φ (conj z) = conj (Φ z) := real_of_real le_rfl h2 h3
  refine ⟨g₀, hg₀, e, lam₀, Φ, N, h1, h2, h3, h4, h5, h6, fun L hL lam h => partChi_zeros_real hL h, ?_, ?_, hNzero, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · -- the zeros on a large torus
    rw [hlam₁]
    filter_upwards [hno, eventually_gt_atTop 0] with L hL hL0
    refine ⟨fun lam h => ?_, fun x => finite_zerosAbove (differentiable_partChi hL0) ⟨_, hL lam₁ le_rfl⟩ hL x⟩
    by_contra h7
    have h8 : lam = ((lam.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact partChi_zeros_real hL0 h)
    rw [h8] at h; exact hL lam.re (not_lt.1 h7) h
  · -- monotonicity
    intro x y hxy
    rcases lt_or_ge y lam₁ with h7 | h7
    · rw [hN1 x (hxy.trans_lt h7), hN1 y h7]
      exact hMm (show (0 : ℝ) < lam₁ - y by linarith) (show (0 : ℝ) < lam₁ - x by linarith) (sub_le_sub_left hxy lam₁)
    · rw [hN2 y h7]
      rcases lt_or_ge x lam₁ with h8 | h8
      · rw [hN1 x h8]; exact hM0 _ (by linarith)
      · rw [hN2 x h8]
  · rw [hN1 x (hx.trans h01)]; exact hMpos _ (by linarith)
  · -- the exceptions
    have h7 : {x : ℝ | ¬ ContinuousAt N x} ⊆ (fun x : ℝ => lam₁ - x) ⁻¹' {a : ℝ | 0 < a ∧ ¬ ContinuousAt M a} := by
      intro x hx
      have h8 : x < lam₁ := by
        by_contra h9
        refine hx ?_
        have h11 : N =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [lt_mem_nhds (show lam₀ < x by linarith [not_lt.1 h9])] with y hy using hNzero y hy
        rw [continuousAt_congr h11]; exact continuousAt_const
      exact ⟨by linarith, fun h9 => hx ((hNc x h8).2 h9)⟩
    exact ((countable_not_continuousAt hMm).preimage fun x y hxy => by simpa using hxy).mono h7
  · -- the limits at a point of continuity
    have key : Tendsto (fun L : ℝ => (zerosAbove (partChi L) x : ℝ) / L ^ 2) atTop (𝓝 (N x)) ∧ Tendsto (fun δ : ℝ => (Φ ((x : ℂ) + δ * Complex.I)).im) (𝓝[>] 0) (𝓝 (-(π * N x))) := by
      rcases lt_or_ge x lam₁ with h7 | h7
      · have h8 := (hNc x h7).1 hx
        have h9 : 0 < lam₁ - x := by linarith
        rw [hN1 x h7]
        constructor
        · refine (hMlim _ h9 h8).congr' ?_
          filter_upwards [hcount] with L hL
          have h11 := hL (lam₁ - x)
          rw [sub_sub_cancel] at h11
          rw [h11]; exact (div_eq_inv_mul _ _).symm
        · have h11 := hΦbv _ h9 h8
          rwa [sub_sub_cancel] at h11
      · rw [hN2 x h7, mul_zero, neg_zero]
        refine ⟨?_, hΦreal x (by linarith)⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hno, eventually_gt_atTop 0] with L hL hL0
        have h8 : zerosAbove (partChi L) x = 0 := by
          refine finsum_mem_eq_zero_of_forall_eq_zero fun y hy => ?_
          rw [analyticOrderNatAt, ((differentiable_partChi hL0).analyticAt _).analyticOrderAt_eq_zero.2 (hL y (h7.trans (le_of_lt hy)))]; rfl
        rw [h8, Nat.cast_zero, zero_div]
    refine ⟨key.1, key.2, ?_⟩
    have h7 := key.2.neg
    rw [neg_neg] at h7
    refine h7.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    have h8 : (x : ℂ) - δ * Complex.I = conj ((x : ℂ) + δ * Complex.I) := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [h8, hsymm _ (Or.inl (by simp; exact hδ'.ne')), Complex.conj_im]

end Main

end TorusField
