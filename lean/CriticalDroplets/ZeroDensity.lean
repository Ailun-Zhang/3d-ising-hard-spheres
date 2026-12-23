import CriticalDroplets.FreeEnergyLimit
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Zeros on the real axis: tools, and counting by contour integrals

The partition functions `Z n` of systems with the volumes `V n` have the Lee–Yang property, no zeros at real points `z ≥ 0`, are at most `exp (C V n)` on compact
sets, and `(1/V n) log |Z n|` converges for `z > 0` (`exists_family`, structure `Family`; `Φ` is the free energy per volume).

Tools for entire functions with real zeros: `exists_factor`, `zerosOn_spec`, `remF_spec` (the zeros in an interval are split off), `norm_le_of_many_zeros` (many zeros near a point make the function
small there), `deriv_diff_le` (inequality of Borel and Carathéodory for the second derivative). They are also used in `DensityOfZeros`, the proof of Step 4 of Theorem 2.

**Counting by contour integrals.** This method needs no bound on the growth of the partition functions. It gives the density of the zeros in two dimensions (`TorusZeros`).
1. For a function `φ` that is analytic in a neighbourhood of the disc `|z| ≤ A` with `φ(-A) = 0`, the sum of `φ(x)` over the zeros in `[-A, 0]` is the integral of `φ Z'/Z` over the circle `|z| = A`
   (`circleIntegral_logDeriv`). The factor `φ` vanishes where the circle crosses the cut, and there `|Z'/Z|` is bounded by the inverse distance from the real axis (`ratio_bound`, `circle_bound`).
   So the limit is an application of dominated convergence (`weighted_limit`).
2. With `φ(z) = z + a` the sums are the integrals of the number of zeros, and this number lies between two difference quotients (`wsum_limit`, `wsum_squeeze`).
3. The free energy of the function without the zeros in `(-A, 0]` exists in the plane without `(-∞, -A]` (`remainder_limit`). `im_logSum_limit`: the sum of the phases of the zeros is the imaginary part of the free energy.
   `continuation_of_density_zero`: if the zeros in `(-A, 0)` have the density zero, `Φ` continues analytically to the plane without `(-∞, -A]`.

| symbol | meaning |
|---|---|
| `zeroCount f a` | the number of zeros of `f` in the interval `(-a, 0)`, with multiplicity |
| `zerosOn f A`, `zo f A` | the zeros of `f` in `[-A, 0]` and in `(-A, 0]`, as a multiset |
| `remF f A` | the function `f` without its zeros in `(-A, 0]` |
| `rootPoly s` | the polynomial with the zeros `s` |
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

namespace FreeEnergy

/-! ### Zeros of entire functions on a real interval -/

section Factor

/-- The polynomial with the real roots `s`, repeated according to their multiplicity. -/
noncomputable def rootPoly (s : Multiset ℝ) (z : ℂ) : ℂ := (s.map fun x : ℝ => z - (x : ℂ)).prod

@[simp] lemma rootPoly_zero (z : ℂ) : rootPoly 0 z = 1 := by simp [rootPoly]

lemma rootPoly_cons (x : ℝ) (s : Multiset ℝ) (z : ℂ) : rootPoly (x ::ₘ s) z = (z - x) * rootPoly s z := by simp [rootPoly]

lemma rootPoly_add (s t : Multiset ℝ) (z : ℂ) : rootPoly (s + t) z = rootPoly s z * rootPoly t z := by simp [rootPoly]

lemma rootPoly_replicate (n : ℕ) (x : ℝ) (z : ℂ) : rootPoly (Multiset.replicate n x) z = (z - x) ^ n := by simp [rootPoly]

lemma differentiable_rootPoly (s : Multiset ℝ) : Differentiable ℂ (rootPoly s) := by
  induction s using Multiset.induction_on with
  | empty => have : rootPoly 0 = fun _ => 1 := by ext z; simp
             rw [this]; exact differentiable_const _
  | cons x s ih => have : rootPoly (x ::ₘ s) = fun z => (z - x) * rootPoly s z := by ext z; exact rootPoly_cons x s z
                   rw [this]; exact (differentiable_id.sub_const _).mul ih

lemma rootPoly_ne_zero {s : Multiset ℝ} {z : ℂ} (h : ∀ x ∈ s, z ≠ (x : ℂ)) : rootPoly s z ≠ 0 := by
  intro h0
  rw [rootPoly, Multiset.prod_eq_zero_iff] at h0
  obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
  exact h x hx (sub_eq_zero.1 hx0)

/-- A lower bound of the modulus. -/
lemma pow_card_le_norm_rootPoly {s : Multiset ℝ} {z : ℂ} {d : ℝ} (hd : 0 ≤ d) (h : ∀ x ∈ s, d ≤ ‖z - (x : ℂ)‖) :
    d ^ s.card ≤ ‖rootPoly s z‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [rootPoly_cons, norm_mul, Multiset.card_cons, pow_succ, mul_comm]
    exact mul_le_mul (h x (Multiset.mem_cons_self x s)) (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) (by positivity) (norm_nonneg _)

/-- An upper bound of the modulus. -/
lemma norm_rootPoly_le_pow_card {s : Multiset ℝ} {z : ℂ} {d : ℝ} (h : ∀ x ∈ s, ‖z - (x : ℂ)‖ ≤ d) :
    ‖rootPoly s z‖ ≤ d ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have h1 := h x (Multiset.mem_cons_self x s)
    rw [rootPoly_cons, norm_mul, Multiset.card_cons, pow_succ, mul_comm]
    exact mul_le_mul (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) h1 (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans h1) _)

/-- One zero with its full multiplicity can be split off an entire function. -/
lemma factor_one {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ z, f z ≠ 0) (x : ℂ) :
    ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g x ≠ 0 ∧ ∀ z, f z = (z - x) ^ m * g z := by
  classical
  have hfa : AnalyticAt ℂ f x := hf.analyticAt x
  have htop : analyticOrderAt f x ≠ ⊤ := fun h => by
    rw [analyticOrderAt_eq_top] at h
    obtain ⟨z, hz⟩ := h0
    exact hz (congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z) analyticOnNhd_const h) z)
  obtain ⟨g₀, hg₀, hg₀x, hfg⟩ := hfa.analyticOrderAt_ne_top.1 htop
  set m := analyticOrderNatAt f x with hm
  set g : ℂ → ℂ := fun z => if z = x then g₀ x else f z / (z - x) ^ m with hg
  have hgx : g x = g₀ x := by rw [hg]; simp
  have hgz : ∀ z, z ≠ x → g z = f z / (z - x) ^ m := fun z hz => by rw [hg]; simp [hz]
  refine ⟨m, g, fun z => ?_, by rw [hgx]; exact hg₀x, fun z => ?_⟩
  · by_cases hz : z = x
    · have h1 : g =ᶠ[𝓝 x] g₀ := by
        filter_upwards [hfg] with w hw
        by_cases hwx : w = x
        · rw [hwx, hgx]
        · rw [hgz w hwx, hw, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero m (sub_ne_zero.2 hwx))]
      rw [hz]; exact hg₀.differentiableAt.congr_of_eventuallyEq h1
    · have h1 : g =ᶠ[𝓝 z] fun w => f w / (w - x) ^ m := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw using hgz w hw
      refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
      exact (hf z).fun_div (by fun_prop) (pow_ne_zero m (sub_ne_zero.2 hz))
  · by_cases hz : z = x
    · have h1 := hfg.self_of_nhds
      rw [hz, hgx]; exact h1
    · rw [hgz z hz, mul_div_cancel₀ _ (pow_ne_zero m (sub_ne_zero.2 hz))]

/-- The zeros on a compact interval are finite in number. -/
lemma finite_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ z, f z ≠ 0) (p q : ℝ) : {x : ℝ | x ∈ Icc p q ∧ f x = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc (fun y hy => hy.1)
  have h1 : ∃ᶠ y : ℝ in 𝓝[≠] x, f y = 0 := (accPt_iff_frequently_nhdsNE.1 hx).mono fun y hy => hy.2
  have h2 : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy h
    exact hy (Complex.ofReal_injective h)
  obtain ⟨z, hz⟩ := h0
  exact hz (congrFun (AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hf.analyticAt z) analyticOnNhd_const (h2.frequently h1)) z)

/-- **All zeros on a compact real interval can be split off**, with their multiplicities. -/
theorem exists_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ z, f z ≠ 0) (p q : ℝ) :
    ∃ (s : Multiset ℝ) (g : ℂ → ℂ), Differentiable ℂ g ∧ (∀ x ∈ s, x ∈ Icc p q) ∧ (∀ x ∈ Icc p q, g x ≠ 0) ∧
      ∀ z, f z = rootPoly s z * g z := by
  have key : ∀ F : Finset ℝ, ∀ f : ℂ → ℂ, Differentiable ℂ f → (∃ z, f z ≠ 0) → (∀ x ∈ Icc p q, f x = 0 → x ∈ F) →
      ∃ (s : Multiset ℝ) (g : ℂ → ℂ), Differentiable ℂ g ∧ (∀ x ∈ s, x ∈ Icc p q) ∧ (∀ x ∈ Icc p q, g x ≠ 0) ∧
        ∀ z, f z = rootPoly s z * g z := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro f hf _ hz
               exact ⟨0, f, hf, fun x hx => absurd hx (Multiset.notMem_zero x), fun x hx h => absurd (hz x hx h) (Finset.notMem_empty x),
                 fun z => by rw [rootPoly_zero, one_mul]⟩
    | insert y F hy ih =>
      intro f hf h0 hz
      by_cases hyI : y ∈ Icc p q
      · obtain ⟨m, g, hg, hgy, hfg⟩ := factor_one hf h0 (y : ℂ)
        obtain ⟨s, g', hg', hs, hg'0, hgg'⟩ := ih g hg ⟨y, hgy⟩ fun x hx hgx => by
          have h1 : f x = 0 := by rw [hfg, hgx, mul_zero]
          rcases Finset.mem_insert.1 (hz x hx h1) with h2 | h2
          · rw [h2] at hgx; exact absurd hgx hgy
          · exact h2
        refine ⟨Multiset.replicate m y + s, g', hg', fun x hx => ?_, hg'0, fun z => ?_⟩
        · rcases Multiset.mem_add.1 hx with h1 | h1
          · rw [Multiset.eq_of_mem_replicate h1]; exact hyI
          · exact hs x h1
        · rw [hfg, hgg', rootPoly_add, rootPoly_replicate, mul_assoc]
      · refine ih f hf h0 fun x hx hfx => ?_
        rcases Finset.mem_insert.1 (hz x hx hfx) with h2 | h2
        · rw [h2] at hx; exact absurd hx hyI
        · exact h2
  have hfin := finite_zeros hf h0 p q
  exact key hfin.toFinset f hf h0 fun x hx hfx => hfin.mem_toFinset.2 ⟨hx, hfx⟩

/-- The order of the zero at `x` is the multiplicity of `x` in the list of zeros. -/
lemma order_eq_count {f g : ℂ → ℂ} {s : Multiset ℝ} (hg : Differentiable ℂ g) (hfg : ∀ z, f z = rootPoly s z * g z) {x : ℝ}
    (hx : g x ≠ 0) : analyticOrderNatAt f (x : ℂ) = s.count x := by
  have hs : s = Multiset.replicate (s.count x) x + s.filter (· ≠ x) := by
    have h1 := Multiset.filter_add_not (· = x) s
    rw [Multiset.filter_eq'] at h1
    exact h1.symm
  have hff : f = fun z => rootPoly s z * g z := funext hfg
  have hfa : AnalyticAt ℂ f x := by rw [hff]; exact ((differentiable_rootPoly s).mul hg).analyticAt _
  have h2 : analyticOrderAt f (x : ℂ) = (s.count x : ℕ) := by
    refine hfa.analyticOrderAt_eq_natCast.2 ⟨fun z => rootPoly (s.filter (· ≠ x)) z * g z,
      ((differentiable_rootPoly _).mul hg).analyticAt _, ?_, Eventually.of_forall fun z => ?_⟩
    · refine mul_ne_zero (rootPoly_ne_zero fun y hy h => ?_) hx
      exact (Multiset.mem_filter.1 hy).2 (Complex.ofReal_injective h).symm
    · rw [hfg z, smul_eq_mul, ← mul_assoc]
      congr 1
      nth_rw 1 [hs]
      rw [rootPoly_add, rootPoly_replicate]
  rw [analyticOrderNatAt, h2, ENat.toNat_natCast]

/-- **The number of zeros in the interval `(-a, 0)`**, counted with their multiplicities. -/
noncomputable def zeroCount (f : ℂ → ℂ) (a : ℝ) : ℕ := ∑ᶠ x ∈ Ioo (-a) 0, analyticOrderNatAt f ((x : ℝ) : ℂ)

lemma zeroCount_eq {f g : ℂ → ℂ} {s : Multiset ℝ} (hg : Differentiable ℂ g) (hfg : ∀ z, f z = rootPoly s z * g z) {A : ℝ}
    (hg0 : ∀ x ∈ Icc (-A) 0, g x ≠ 0) (hs0 : ∀ x ∈ s, x < 0) {a : ℝ} (ha : a ≤ A) :
    zeroCount f a = (s.filter (-a < ·)).card := by
  classical
  have h1 : zeroCount f a = ∑ᶠ x ∈ Ioo (-a) 0, s.count x := by
    refine finsum_mem_congr rfl fun x hx => order_eq_count hg hfg (hg0 x ⟨by linarith [hx.1], hx.2.le⟩)
  have h2 : ∑ᶠ x ∈ Ioo (-a) 0, s.count x = ∑ x ∈ (s.filter (-a < ·)).toFinset, s.count x := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext x
    simp only [mem_inter_iff, mem_Ioo, Function.mem_support, ne_eq, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_filter,
      Multiset.count_eq_zero, not_not]
    constructor
    · rintro ⟨⟨h3, -⟩, h5⟩; exact ⟨⟨h5, h3⟩, h5⟩
    · rintro ⟨⟨h3, h4⟩, -⟩; exact ⟨⟨h4, hs0 x h3⟩, h3⟩
  have h3 : ∑ x ∈ (s.filter (-a < ·)).toFinset, s.count x = ∑ x ∈ (s.filter (-a < ·)).toFinset, (s.filter (-a < ·)).count x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Multiset.count_filter_of_pos (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hx)).2]
  rw [h1, h2, h3, Multiset.toFinset_sum_count_eq]

end Factor

end FreeEnergy

open Metric Set Filter Topology MeasureTheory
open scoped ComplexConjugate Real

namespace FreeEnergy

/-! ### Two consequences of the maximum principle, and sums over the zeros as contour integrals -/

section Contour

/-- The maximum principle on a disc. -/
lemma norm_le_of_circle {g : ℂ → ℂ} (hg : Differentiable ℂ g) {c : ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hM : ∀ w, ‖w - c‖ = ρ → ‖g w‖ ≤ M) {z : ℂ}
    (hz : ‖z - c‖ ≤ ρ) : ‖g z‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c ρ) isBounded_ball hg.diffContOnCl (fun w hw => ?_) ?_
  · rw [frontier_ball c hρ.ne', mem_sphere_iff_norm] at hw; exact hM w hw
  · rw [closure_ball c hρ.ne', mem_closedBall_iff_norm]; exact hz

/-- **Many zeros near a point make the function small at this point.** -/
lemma norm_le_of_many_zeros {f g : ℂ → ℂ} {s t : Multiset ℝ} (hg : Differentiable ℂ g) (hfg : ∀ z, f z = rootPoly s z * g z) (hts : t ≤ s)
    {y ρ M : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (ht : ∀ x ∈ t, |x - y| ≤ ρ) (hM : ∀ w : ℂ, ‖w - y‖ = 1 → ‖f w‖ ≤ M) :
    ‖f y‖ ≤ M * (ρ / (1 - ρ)) ^ t.card := by
  obtain ⟨t', rfl⟩ := Multiset.le_iff_exists_add.1 hts
  have h1 : 0 < 1 - ρ := by linarith
  have hG : Differentiable ℂ fun z => rootPoly t' z * g z := (differentiable_rootPoly t').mul hg
  have hfG : ∀ z, f z = rootPoly t z * (rootPoly t' z * g z) := fun z => by rw [hfg, rootPoly_add, mul_assoc]
  have h2 : ‖rootPoly t' (y : ℂ) * g y‖ ≤ M / (1 - ρ) ^ t.card := by
    refine norm_le_of_circle (g := fun z => rootPoly t' z * g z) hG (c := (y : ℂ)) one_pos (fun w hw => ?_) (z := (y : ℂ)) (by simp)
    have h3 : (1 - ρ) ^ t.card ≤ ‖rootPoly t w‖ := by
      refine pow_card_le_norm_rootPoly h1.le fun x hx => ?_
      have h4 : ‖(x : ℂ) - y‖ ≤ ρ := by rw [← Complex.ofReal_sub, Complex.norm_real]; exact ht x hx
      have h5 : ‖w - y‖ ≤ ‖w - x‖ + ‖(x : ℂ) - y‖ := by
        have := norm_add_le (w - x) ((x : ℂ) - y); rwa [sub_add_sub_cancel] at this
      linarith
    have h4 := hM w hw
    rw [hfG, norm_mul] at h4
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h4
  have h3 : ‖rootPoly t (y : ℂ)‖ ≤ ρ ^ t.card := by
    refine norm_rootPoly_le_pow_card fun x hx => ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]; exact ht x hx
  rw [hfG, norm_mul, div_pow, mul_div_assoc', mul_comm M]
  calc ‖rootPoly t (y : ℂ)‖ * ‖rootPoly t' (y : ℂ) * g y‖ ≤ ρ ^ t.card * (M / (1 - ρ) ^ t.card) :=
        mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_div_assoc']

/-- After the zeros in `[-A, 0]` have been removed, the function still has the bound of a larger circle. -/
lemma norm_remainder_le {f g : ℂ → ℂ} {s : Multiset ℝ} (hg : Differentiable ℂ g) (hfg : ∀ z, f z = rootPoly s z * g z) {A ρ M : ℝ}
    (hA : 0 ≤ A) (hs : ∀ x ∈ s, x ∈ Icc (-A) 0) (hρ : A + 1 ≤ ρ) (hM : ∀ w : ℂ, ‖w‖ = ρ → ‖f w‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ ρ) : ‖g z‖ ≤ M := by
  refine norm_le_of_circle hg (c := 0) (ρ := ρ) (by linarith) (fun w hw => ?_) (by rw [sub_zero]; exact hz)
  rw [sub_zero] at hw
  have h1 : (1 : ℝ) ^ s.card ≤ ‖rootPoly s w‖ := by
    refine pow_card_le_norm_rootPoly zero_le_one fun x hx => ?_
    have h2 : ‖(x : ℂ)‖ ≤ A := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨(hs x hx).1, (hs x hx).2.trans hA⟩
    have h3 := norm_sub_norm_le w (x : ℂ)
    linarith
  rw [one_pow] at h1
  have h2 := hM w hw
  rw [hfg, norm_mul] at h2
  exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans h2

/-- The logarithmic derivative of the polynomial. -/
lemma deriv_rootPoly_div (s : Multiset ℝ) {z : ℂ} (h : ∀ x ∈ s, z ≠ (x : ℂ)) :
    deriv (rootPoly s) z / rootPoly s z = (s.map fun x : ℝ => (z - (x : ℂ))⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    have : rootPoly 0 = fun _ => 1 := by ext z; simp
    rw [this]; simp
  | cons x s ih =>
    have h1 := h x (Multiset.mem_cons_self x s)
    have h2 := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have h3 : rootPoly s z ≠ 0 := rootPoly_ne_zero fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have h4 : HasDerivAt (rootPoly (x ::ₘ s)) (1 * rootPoly s z + (z - x) * deriv (rootPoly s) z) z := by
      have h5 : rootPoly (x ::ₘ s) = fun z => (z - x) * rootPoly s z := by ext z; exact rootPoly_cons x s z
      rw [h5]
      exact ((hasDerivAt_id z).sub_const _).mul (differentiable_rootPoly s z).hasDerivAt
    rw [h4.deriv, rootPoly_cons, Multiset.map_cons, Multiset.sum_cons, ← h2]
    have h6 : z - (x : ℂ) ≠ 0 := sub_ne_zero.2 h1
    field_simp

/-- The logarithmic derivative of a function with split-off zeros. -/
lemma deriv_div_eq {f g : ℂ → ℂ} {s : Multiset ℝ} (hg : Differentiable ℂ g) (hfg : ∀ z, f z = rootPoly s z * g z) {z : ℂ}
    (h : ∀ x ∈ s, z ≠ (x : ℂ)) (hgz : g z ≠ 0) :
    deriv f z / f z = (s.map fun x : ℝ => (z - (x : ℂ))⁻¹).sum + deriv g z / g z := by
  have h1 : HasDerivAt f (deriv (rootPoly s) z * g z + rootPoly s z * deriv g z) z := by
    have h2 : f = fun z => rootPoly s z * g z := funext hfg
    rw [h2]; exact (differentiable_rootPoly s z).hasDerivAt.mul (hg z).hasDerivAt
  have h3 := rootPoly_ne_zero h
  rw [h1.deriv, hfg, ← deriv_rootPoly_div s h]
  field_simp

/-- One term of the sum over the zeros. The function `φ` vanishes at `-A`, where the circle crosses the negative axis. -/
lemma circleIntegral_term {A R' : ℝ} (hA : 0 < A) (hR' : A < R') {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 R')) (hφA : φ ((-A : ℝ) : ℂ) = 0)
    {x : ℝ} (hx : x ∈ Icc (-A) 0) : CircleIntegrable (fun z => dslope φ (x : ℂ) z + φ x * (z - (x : ℂ))⁻¹) 0 A ∧
      (∮ z in C(0, A), (dslope φ (x : ℂ) z + φ x * (z - (x : ℂ))⁻¹)) = 2 * π * Complex.I * φ x := by
  have hxA : ‖(x : ℂ)‖ ≤ A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hx.1, hx.2.trans hA.le⟩
  have hxR : (x : ℂ) ∈ ball (0 : ℂ) R' := by rw [mem_ball_zero_iff]; linarith
  have hd : DifferentiableOn ℂ (dslope φ (x : ℂ)) (ball 0 R') := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hxR)).2 hφ
  have hsub : closedBall (0 : ℂ) A ⊆ ball 0 R' := closedBall_subset_ball hR'
  have h1 : CircleIntegrable (dslope φ (x : ℂ)) 0 A := (hd.continuousOn.mono (sphere_subset_closedBall.trans hsub)).circleIntegrable hA.le
  have h2 : (∮ z in C(0, A), dslope φ (x : ℂ) z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hA.le countable_empty (hd.continuousOn.mono hsub) fun z hz =>
      hd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR'.le hz.1))
  rcases hx.1.eq_or_lt with h3 | h3
  · -- the zero on the circle
    have h4 : φ (x : ℂ) = 0 := by rw [← h3]; exact hφA
    simp only [h4, zero_mul, add_zero, mul_zero]
    exact ⟨h1, h2⟩
  · have hxb : (x : ℂ) ∈ ball (0 : ℂ) A := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨h3, hx.2.trans_lt hA⟩
    have h4 : CircleIntegrable (fun z => φ x * (z - (x : ℂ))⁻¹) 0 A := by
      refine ContinuousOn.circleIntegrable hA.le (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun z hz h5 => ?_))
      rw [mem_sphere_zero_iff_norm] at hz
      rw [mem_ball_zero_iff, ← sub_eq_zero.1 h5, hz] at hxb
      exact lt_irrefl _ hxb
    refine ⟨h1.add h4, ?_⟩
    rw [circleIntegral.integral_add h1 h4, h2, zero_add, circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hxb]
    ring

/-- **A sum over the zeros as a contour integral.** The entire function `f` has the zeros `s` in `[-A, 0]` and no other zero in the disc `|z| ≤ A`. For
every function `φ` that is analytic in a larger disc and vanishes at `-A`, `∮ φ f'/f = 2πi ∑ φ(x)`. -/
theorem circleIntegral_logDeriv {f g : ℂ → ℂ} {s : Multiset ℝ} (hg : Differentiable ℂ g) (hfg : ∀ z, f z = rootPoly s z * g z) {A R' : ℝ}
    (hA : 0 < A) (hs : ∀ x ∈ s, x ∈ Icc (-A) 0) (hg0 : ∀ z ∈ closedBall (0 : ℂ) A, g z ≠ 0) (hR' : A < R') {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 R')) (hφA : φ ((-A : ℝ) : ℂ) = 0) :
    (∮ z in C(0, A), φ z * (deriv f z / f z)) = 2 * π * Complex.I * (s.map fun x : ℝ => φ x).sum := by
  have hsub : closedBall (0 : ℂ) A ⊆ ball 0 R' := closedBall_subset_ball hR'
  -- the sum over the zeros
  have key : ∀ s : Multiset ℝ, (∀ x ∈ s, x ∈ Icc (-A) 0) →
      CircleIntegrable (fun z => (s.map fun x : ℝ => dslope φ (x : ℂ) z + φ x * (z - (x : ℂ))⁻¹).sum) 0 A ∧
      (∮ z in C(0, A), (s.map fun x : ℝ => dslope φ (x : ℂ) z + φ x * (z - (x : ℂ))⁻¹).sum) = 2 * π * Complex.I * (s.map fun x : ℝ => φ x).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp only [Multiset.map_zero, Multiset.sum_zero, mul_zero]
               exact ⟨circleIntegrable_const 0 0 A, by simp [circleIntegral]⟩
    | cons x s ih =>
      intro hs
      obtain ⟨h1, h2⟩ := ih fun y hy => hs y (Multiset.mem_cons_of_mem hy)
      obtain ⟨h3, h4⟩ := circleIntegral_term hA hR' hφ hφA (hs x (Multiset.mem_cons_self x s))
      simp only [Multiset.map_cons, Multiset.sum_cons]
      refine ⟨h3.add h1, ?_⟩
      rw [circleIntegral.integral_add h3 h1, h2, h4]; ring
  obtain ⟨h1, h2⟩ := key s hs
  -- the rest
  have hgd : DifferentiableOn ℂ (fun z => φ z * (deriv g z / g z)) {z | z ∈ ball (0 : ℂ) R' ∧ g z ≠ 0} := fun z hz =>
    ((hφ.differentiableAt (isOpen_ball.mem_nhds hz.1)).mul
      ((hg.analyticAt z).deriv.differentiableAt.div (hg z) hz.2)).differentiableWithinAt
  have hop : IsOpen {z | z ∈ ball (0 : ℂ) R' ∧ g z ≠ 0} := isOpen_ball.inter (isOpen_ne_fun hg.continuous continuous_const)
  have hclosed : closedBall (0 : ℂ) A ⊆ {z | z ∈ ball (0 : ℂ) R' ∧ g z ≠ 0} := fun z hz => ⟨hsub hz, hg0 z hz⟩
  have h3 : CircleIntegrable (fun z => φ z * (deriv g z / g z)) 0 A :=
    (hgd.continuousOn.mono (sphere_subset_closedBall.trans hclosed)).circleIntegrable hA.le
  have h4 : (∮ z in C(0, A), φ z * (deriv g z / g z)) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hA.le countable_empty (hgd.continuousOn.mono hclosed) fun z hz =>
      hgd.differentiableAt (hop.mem_nhds (hclosed (ball_subset_closedBall hz.1)))
  -- the two integrands agree except at the point `-A`
  have h5 : (∮ z in C(0, A), φ z * (deriv f z / f z)) =
      ∮ z in C(0, A), ((s.map fun x : ℝ => dslope φ (x : ℂ) z + φ x * (z - (x : ℂ))⁻¹).sum + φ z * (deriv g z / g z)) := by
    refine circleIntegral.circleIntegral_congr_codiscreteWithin ?_ hA.ne'
    refine mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun w _ => ?_
    have h6 : {z : ℂ | z ≠ ((-A : ℝ) : ℂ)} ∈ 𝓝[≠] w := by
      by_cases hw : w = ((-A : ℝ) : ℂ)
      · rw [← hw]; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hw)
    filter_upwards [h6] with z hz
    by_cases hzs : z ∈ sphere (0 : ℂ) |A|
    · left
      rw [abs_of_pos hA, mem_sphere_zero_iff_norm] at hzs
      have hne : ∀ x ∈ s, z ≠ (x : ℂ) := fun x hx h7 => by
        have h8 := hs x hx
        rw [h7, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos h8.2] at hzs
        exact hz (by rw [h7]; congr 1; linarith)
      change φ z * (deriv f z / f z) = _
      rw [deriv_div_eq hg hfg hne (hg0 z (by rw [mem_closedBall_zero_iff]; exact hzs.le)), mul_add]
      congr 1
      rw [← Multiset.sum_map_mul_left]
      congr 1
      refine Multiset.map_congr rfl fun x hx => ?_
      have h9 : z - (x : ℂ) ≠ 0 := sub_ne_zero.2 (hne x hx)
      rw [dslope_of_ne _ (hne x hx), slope_def_field]
      field_simp; ring
    · right; exact hzs
  rw [h5, circleIntegral.integral_add h1 h3, h2, h4, add_zero]

end Contour

/-! ### Sums over the zeros of a long system -/

section Zeros

/-- The zeros of `f` in `[-A, 0]`, repeated according to their multiplicity. -/
noncomputable def zerosOn (f : ℂ → ℂ) (A : ℝ) : Multiset ℝ := by
  classical
  exact if h : Differentiable ℂ f ∧ ∃ z, f z ≠ 0 then Classical.choose (exists_factor h.1 h.2 (-A) 0) else 0

lemma zerosOn_spec {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ z, f z ≠ 0) (A : ℝ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ x ∈ zerosOn f A, x ∈ Icc (-A) 0) ∧ (∀ x ∈ Icc (-A) 0, g x ≠ 0) ∧ ∀ z, f z = rootPoly (zerosOn f A) z * g z := by
  have h : Differentiable ℂ f ∧ ∃ z, f z ≠ 0 := ⟨hf, h0⟩
  have h1 : zerosOn f A = Classical.choose (exists_factor h.1 h.2 (-A) 0) := by
    unfold zerosOn; split_ifs; rfl
  rw [h1]; exact Classical.choose_spec (exists_factor h.1 h.2 (-A) 0)

lemma count_zerosOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ z, f z ≠ 0) (A x : ℝ) :
    (zerosOn f A).count x = if x ∈ Icc (-A) 0 then analyticOrderNatAt f (x : ℂ) else 0 := by
  obtain ⟨g, hg, hs, hg0, hfg⟩ := zerosOn_spec hf h0 A
  split_ifs with h
  · exact (order_eq_count hg hfg (hg0 x h)).symm
  · exact Multiset.count_eq_zero.2 fun h1 => h (hs x h1)

/-- The zeros in a shorter interval. -/
lemma zerosOn_filter {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ z, f z ≠ 0) {a A : ℝ} (ha : a ≤ A) :
    zerosOn f a = (zerosOn f A).filter (-a ≤ ·) := by
  ext x
  rw [Multiset.count_filter, count_zerosOn hf h0, count_zerosOn hf h0]
  by_cases h1 : -a ≤ x
  · by_cases h2 : x ≤ 0
    · have h3 : x ∈ Icc (-a) 0 := ⟨h1, h2⟩
      have h4 : x ∈ Icc (-A) 0 := ⟨by linarith, h2⟩
      simp only [h1, h3, h4, ite_true]
    · have h3 : x ∉ Icc (-a) 0 := fun h => h2 h.2
      have h4 : x ∉ Icc (-A) 0 := fun h => h2 h.2
      simp only [h3, h4, ite_false, ite_self]
  · have h3 : x ∉ Icc (-a) 0 := fun h => h1 h.1
    simp only [h1, h3, ite_false]

lemma zerosOn_neg {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h00 : f 0 ≠ 0) (A : ℝ) : ∀ x ∈ zerosOn f A, -A ≤ x ∧ x < 0 := by
  obtain ⟨g, -, hs, -, hfg⟩ := zerosOn_spec hf ⟨0, h00⟩ A
  intro x hx
  refine ⟨(hs x hx).1, lt_of_le_of_ne (hs x hx).2 fun h => h00 ?_⟩
  rw [hfg 0]
  have h1 : rootPoly (zerosOn f A) 0 = 0 := by
    rw [rootPoly, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    exact ⟨x, hx, by rw [h]; simp⟩
  rw [h1, zero_mul]

lemma zeroCount_eq_card {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h00 : f 0 ≠ 0) {a A : ℝ} (ha : a ≤ A) :
    zeroCount f a = ((zerosOn f A).filter (-a < ·)).card := by
  obtain ⟨g, hg, -, hg0, hfg⟩ := zerosOn_spec hf ⟨0, h00⟩ A
  exact zeroCount_eq hg hfg hg0 (fun x hx => (zerosOn_neg hf h00 A x hx).2) ha

end Zeros

section FamilySection

variable {α : Type*} {l : Filter α}

/-- Partition functions `Z n` of systems with the volumes `V n → ∞`, with the property of Lee and Yang, without zeros at `λ ≥ 0`, and with a free energy
per volume `-(1/V) log Z n` that converges to `Φ`. -/
structure Family (l : Filter α) (V : α → ℝ) (Z : α → ℂ → ℂ) (Φ : ℂ → ℂ) : Prop where
  V_lim : Tendsto V l atTop
  ly : ∀ᶠ n in l, LeeYang (Z n)
  nz : ∀ᶠ n in l, ∀ x : ℝ, 0 ≤ x → Z n x ≠ 0
  bd : ∀ K : Set ℂ, IsCompact K → ∃ C, ∀ᶠ n in l, ∀ z ∈ K, ‖Z n z‖ ≤ Real.exp (C * V n)
  diff : DifferentiableOn ℂ Φ (cutPlane 0)
  real : ∀ x : ℝ, 0 < x → (Φ x).im = 0
  conv : ∀ z ∈ cutPlane 0, Tendsto (fun n => (V n)⁻¹ * Real.log ‖Z n z‖) l (𝓝 (-(Φ z).re))
  der : ∀ z ∈ cutPlane 0, Tendsto (fun n => -((V n : ℂ)⁻¹ * (deriv (Z n) z / Z n z))) l (𝓝 (deriv Φ z))
  derbd : ∀ K ⊆ cutPlane 0, IsCompact K → ∃ C, ∀ᶠ n in l, ∀ z ∈ K, ‖(V n : ℂ)⁻¹ * (deriv (Z n) z / Z n z)‖ ≤ C

/-- The logarithmic derivatives are bounded on compact sets if branches of the logarithm converge. -/
lemma deriv_bound_of_branches {U : Set ℂ} (hU : IsOpen U) {V : α → ℝ} {Z : α → ℂ → ℂ} {Φ : ℂ → ℂ} {L : α → ℂ → ℂ}
    (hV : ∀ᶠ n in l, 0 < V n) (hΦ : ContinuousOn Φ U) (hL : TendstoLocallyUniformlyOn L Φ l U)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ᶠ n in l, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ K,
      DifferentiableAt ℂ (L n) z ∧ Z n z = c * Complex.exp (-(V n * L n z))) {K : Set ℂ} (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ C, ∀ᶠ n in l, ∀ z ∈ K, ‖(V n : ℂ)⁻¹ * (deriv (Z n) z / Z n z)‖ ≤ C := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hK' : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨B, hB⟩ := hK'.exists_bound_of_continuousOn (hΦ.mono hδU)
  have h1 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK').1 (hL.mono hδU)
  have h2 := Metric.tendstoUniformlyOn_iff.1 h1 1 one_pos
  refine ⟨(B + 1) / δ, ?_⟩
  filter_upwards [h2, hb _ hδU hK', hV] with n h2 h3 hVn z hz
  obtain ⟨c, hc, h3⟩ := h3
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hV0 : (V n : ℂ) ≠ 0 := by exact_mod_cast hVn.ne'
  have hsub : closedBall z δ ⊆ cthickening δ K := closedBall_subset_cthickening hz δ
  have hzK : z ∈ cthickening δ K := hsub (mem_closedBall_self hδ.le)
  have h4 : ∀ w ∈ sphere z δ, ‖L n w‖ ≤ B + 1 := fun w hw => by
    have h5 := hsub (sphere_subset_closedBall hw)
    have h6 := h2 w h5
    rw [dist_eq_norm] at h6
    have h7 := norm_le_norm_add_norm_sub' (L n w) (Φ w)
    rw [norm_sub_rev] at h7
    linarith [hB w h5]
  have hd : DifferentiableOn ℂ (L n) (closure (ball z δ)) := fun w hw =>
    (h3 w (hsub (closure_ball_subset_closedBall hw))).1.differentiableWithinAt
  have h5 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd.diffContOnCl h4
  have h6 : HasDerivAt (Z n) (c * (Complex.exp (-(V n * L n z)) * -(V n * deriv (L n) z))) z := by
    have h7 : Z n =ᶠ[𝓝 z] fun w => c * Complex.exp (-(V n * L n w)) := by
      filter_upwards [closedBall_mem_nhds z hδ] with w hw using (h3 w (hsub hw)).2
    refine HasDerivAt.congr_of_eventuallyEq ?_ h7
    exact (((h3 z hzK).1.hasDerivAt.const_mul (V n : ℂ)).fun_neg.cexp).const_mul c
  have h8 : (V n : ℂ)⁻¹ * (c * (Complex.exp (-(V n * L n z)) * -(V n * deriv (L n) z)) / (c * Complex.exp (-(V n * L n z)))) = -deriv (L n) z := by
    have := Complex.exp_ne_zero (-(V n * L n z))
    field_simp
  rw [h6.deriv, (h3 z hzK).2, h8, norm_neg]
  exact h5

lemma mem_cutPlane_zero {z : ℂ} : z ∈ cutPlane 0 ↔ z.im ≠ 0 ∨ 0 < z.re := Iff.rfl

/-- **The free energy exists** if it converges for `λ > 0`. -/
theorem exists_family [l.NeBot] {V : α → ℝ} {Z : α → ℂ → ℂ} (hV : Tendsto V l atTop) (hly : ∀ᶠ n in l, LeeYang (Z n))
    (hnz : ∀ᶠ n in l, ∀ x : ℝ, 0 ≤ x → Z n x ≠ 0)
    (hbd : ∀ K : Set ℂ, IsCompact K → ∃ C, ∀ᶠ n in l, ∀ z ∈ K, ‖Z n z‖ ≤ Real.exp (C * V n))
    (hlim : ∀ x : ℝ, 0 < x → ∃ a, Tendsto (fun n => (V n)⁻¹ * Real.log ‖Z n x‖) l (𝓝 a)) : ∃ Φ : ℂ → ℂ, Family l V Z Φ := by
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
    (by filter_upwards [hly] with n hn x _ using hn.im_real x) one_pos fun x _ hx => hlim x (hre x hx)
  refine ⟨Φ, hV, hly, hnz, hbd, h1, fun x hx => h2 x (Or.inr (by rw [Complex.ofReal_re]; exact hx)), h3, h4, fun K hKU hK => ?_⟩
  exact deriv_bound_of_branches (isOpen_cutPlane 0) hV0 h1.continuousOn h5 h6 hKU hK

/-- Inequality of Borel and Carathéodory for a function with a nonpositive imaginary part. -/
lemma norm_one_le_of_im_le_zero {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hs : ∀ t ∈ ball (0 : ℂ) R, (f t).im ≤ 0) : ‖f 1‖ ≤ ‖f 0‖ * (R + 1) / (R - 1) := by
  have hR0 : 0 < R := one_pos.trans hR
  have h1s : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; exact hR
  have hn : ∀ t, ‖-Complex.I * f t‖ = ‖f t‖ := fun t => by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have h2 : ∀ M : ℝ, 0 < M → ‖f 1‖ ≤ 2 * M * 1 / (R - 1) + ‖f 0‖ * (R + 1) / (R - 1) := fun M hM => by
    have h3 := Complex.borelCaratheodory (f := fun t => -Complex.I * f t) hM (hf.const_mul _) (fun t ht => by
      have h4 := hs t ht
      change (-Complex.I * f t).re ≤ M
      rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]; exact h4.trans hM.le) hR0 h1s
    rwa [hn, hn, norm_one] at h3
  have h4 : Tendsto (fun M : ℝ => 2 * M * 1 / (R - 1) + ‖f 0‖ * (R + 1) / (R - 1)) (𝓝[>] 0)
      (𝓝 (2 * 0 * 1 / (R - 1) + ‖f 0‖ * (R + 1) / (R - 1))) := by
    have h5 : Continuous fun M : ℝ => 2 * M * 1 / (R - 1) + ‖f 0‖ * (R + 1) / (R - 1) := by fun_prop
    exact (h5.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, zero_mul, zero_div, zero_add] at h4
  exact ge_of_tendsto h4 (by filter_upwards [self_mem_nhdsWithin] with M hM; exact h2 M hM)

/-- **The logarithmic derivative near the real axis** is at most `2/y` times its value at height one. -/
lemma ratio_bound_pos {f : ℂ → ℂ} (hf : LeeYang f) (h0 : ∃ z, f z ≠ 0) (x : ℝ) {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    ‖deriv f (x + y * Complex.I) / f (x + y * Complex.I)‖ ≤ 2 / y * ‖deriv f (x + Complex.I) / f (x + Complex.I)‖ := by
  have h1y : 0 < 1 - y := by linarith
  have hR : 1 < 1 / (1 - y) := by rw [lt_div_iff₀ h1y]; linarith
  set m : ℂ → ℂ := fun t => x + Complex.I - (((1 - y : ℝ) : ℂ) * t) * Complex.I with hm
  have him : ∀ t ∈ ball (0 : ℂ) (1 / (1 - y)), 0 < (m t).im := fun t ht => by
    rw [mem_ball_zero_iff, lt_div_iff₀ h1y] at ht
    have h2 : (m t).im = 1 - (1 - y) * t.re := by
      rw [hm]; simp
    have h3 := (le_abs_self t.re).trans (Complex.abs_re_le_norm t)
    rw [h2]; nlinarith
  have h1 := norm_one_le_of_im_le_zero (f := fun t => deriv f (m t) / f (m t)) hR (fun t ht => by
      have h2 : DifferentiableAt ℂ m t := by rw [hm]; fun_prop
      have h3 : DifferentiableAt ℂ (fun z => deriv f z / f z) (m t) :=
        (hf.differentiable.analyticAt _).deriv.differentiableAt.div (hf.differentiable _) (hf.ne_zero h0 (him t ht).ne')
      exact (DifferentiableAt.comp (g := fun z => deriv f z / f z) t h3 h2).differentiableWithinAt)
    fun t ht => hf.im_logDeriv_nonpos (him t ht)
  have h2 : m 1 = x + y * Complex.I := by rw [hm]; push_cast; ring
  have h3 : m 0 = x + Complex.I := by rw [hm]; simp
  beta_reduce at h1
  rw [h2, h3] at h1
  refine h1.trans ?_
  have h4 : (1 / (1 - y) + 1) / (1 / (1 - y) - 1) = (2 - y) / y := by
    have h10 := h1y.ne'
    rw [show 1 / (1 - y) + 1 = (2 - y) / (1 - y) by field_simp; ring, show 1 / (1 - y) - 1 = y / (1 - y) by field_simp; ring]
    field_simp
  rw [mul_div_assoc, h4, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  gcongr; linarith

lemma ratio_conj {f : ℂ → ℂ} (hf : LeeYang f) (z : ℂ) : deriv f (conj z) / f (conj z) = conj (deriv f z / f z) := by
  have h1 : HasDerivAt f (conj (deriv f z)) (conj z) := by
    have h2 := (hf.differentiable z).hasDerivAt.conj_conj
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    rw [Function.comp_apply, Function.comp_apply, hf.symm, Complex.conj_conj]
  rw [h1.deriv, hf.symm, map_div₀]

lemma ratio_bound {f : ℂ → ℂ} (hf : LeeYang f) (h0 : ∃ z, f z ≠ 0) (x : ℝ) {y : ℝ} (hy : y ≠ 0) (hy1 : |y| < 1) :
    ‖deriv f (x + y * Complex.I) / f (x + y * Complex.I)‖ ≤ 2 / |y| * ‖deriv f (x + Complex.I) / f (x + Complex.I)‖ := by
  rcases lt_or_gt_of_ne hy with h | h
  · have h1 : (x : ℂ) + y * Complex.I = conj ((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [abs_of_neg h] at hy1 ⊢
    rw [h1, ratio_conj hf, Complex.norm_conj]
    exact ratio_bound_pos hf h0 x (by linarith) hy1
  · rw [abs_of_pos h] at hy1 ⊢; exact ratio_bound_pos hf h0 x h hy1

variable {V : α → ℝ} {Z : α → ℂ → ℂ} {Φ : ℂ → ℂ}

/-- **On the circle `|z| = A` the function `(z + A) (1/V) Z'/Z` is bounded**, uniformly in the volume, up to the point `-A` of the cut. -/
lemma circle_bound (h : Family l V Z Φ) {A : ℝ} (hA : 0 < A) : ∃ C, ∀ᶠ n in l, ∀ z : ℂ, ‖z‖ = A → z ≠ ((-A : ℝ) : ℂ) →
    ‖z + A‖ * ‖(V n : ℂ)⁻¹ * (deriv (Z n) z / Z n z)‖ ≤ C := by
  -- the right half of the circle
  set K₁ : Set ℂ := sphere 0 A ∩ {z : ℂ | 0 ≤ z.re} with hK₁
  have hK₁c : IsCompact K₁ := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hK₁U : K₁ ⊆ cutPlane 0 := fun z hz => by
    rw [mem_cutPlane_zero]
    by_contra h1
    push Not at h1
    have h2 : (0 : ℝ) ≤ z.re := hz.2
    have h3 : z = 0 := Complex.ext (le_antisymm h1.2 h2) h1.1
    have h4 := mem_sphere_zero_iff_norm.1 hz.1
    rw [h3, norm_zero] at h4; exact hA.ne h4
  -- the points at a distance from the real axis
  set K₂ : Set ℂ := closedBall 0 (A + 1) ∩ {z : ℂ | 1 ≤ |z.im|} with hK₂
  have hK₂c : IsCompact K₂ := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im.abs)
  have hK₂U : K₂ ⊆ cutPlane 0 := fun z hz => by
    have h1 : (1 : ℝ) ≤ |z.im| := hz.2
    left; intro h2; rw [h2, abs_zero] at h1; linarith
  obtain ⟨C₁, h₁⟩ := h.derbd K₁ hK₁U hK₁c
  obtain ⟨C₂, h₂⟩ := h.derbd K₂ hK₂U hK₂c
  refine ⟨2 * A * |C₁| + 2 * A * |C₂| + 4 * |C₂|, ?_⟩
  filter_upwards [h₁, h₂, h.ly, h.nz] with n h₁ h₂ hly hnz z hz hzA
  have hz2 : ‖z + A‖ ≤ 2 * A := by
    refine (norm_add_le _ _).trans ?_
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]; linarith
  have hC1 := abs_nonneg C₁
  have hC2 := abs_nonneg C₂
  have hp1 : 0 ≤ 2 * A * |C₁| := by positivity
  have hp2 : 0 ≤ 2 * A * |C₂| := by positivity
  rcases le_or_gt 0 z.re with h3 | h3
  · have h4 := (h₁ z ⟨mem_sphere_zero_iff_norm.2 hz, h3⟩).trans (le_abs_self C₁)
    have h5 := mul_le_mul hz2 h4 (norm_nonneg _) (by linarith)
    linarith
  · have hy : z.im ≠ 0 := fun h4 => hzA (by
      have h5 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h4)
      have h6 : ‖z‖ = -z.re := by rw [h5, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, abs_of_neg h3]
      rw [h5]; congr 1; linarith)
    rcases le_or_gt 1 |z.im| with h4 | h4
    · have h5 := (h₂ z ⟨by rw [mem_closedBall_zero_iff, hz]; linarith, h4⟩).trans (le_abs_self C₂)
      have h6 := mul_le_mul hz2 h5 (norm_nonneg _) (by linarith)
      linarith
    · -- near the crossing point
      have h5 : (z.re : ℂ) + Complex.I ∈ K₂ := by
        refine ⟨?_, ?_⟩
        · rw [mem_closedBall_zero_iff]
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
          have := Complex.abs_re_le_norm z
          linarith
        · change (1 : ℝ) ≤ |((z.re : ℂ) + Complex.I).im|
          simp
      have h6 := (h₂ _ h5).trans (le_abs_self C₂)
      have h7 := ratio_bound hly ⟨((0 : ℝ) : ℂ), hnz 0 le_rfl⟩ z.re hy h4
      rw [Complex.re_add_im] at h7
      have hy0 : 0 < |z.im| := abs_pos.2 hy
      have h8 : ‖(V n : ℂ)⁻¹ * (deriv (Z n) z / Z n z)‖ ≤ 2 / |z.im| * |C₂| := by
        rw [norm_mul] at h6 ⊢
        calc ‖(V n : ℂ)⁻¹‖ * ‖deriv (Z n) z / Z n z‖ ≤ ‖(V n : ℂ)⁻¹‖ * (2 / |z.im| * ‖deriv (Z n) (z.re + Complex.I) / Z n (z.re + Complex.I)‖) := by gcongr
          _ = 2 / |z.im| * (‖(V n : ℂ)⁻¹‖ * ‖deriv (Z n) (z.re + Complex.I) / Z n (z.re + Complex.I)‖) := by ring
          _ ≤ _ := by gcongr
      have h9 : ‖z + A‖ ≤ 2 * |z.im| := by
        have h10 : z.re ^ 2 + z.im ^ 2 = A ^ 2 := by
          rw [← hz, Complex.sq_norm, Complex.normSq_apply]; ring
        have h11 : ‖z + A‖ ^ 2 = (z.re + A) ^ 2 + z.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]; ring
        have h12 : -A < z.re := by
          have h13 := Complex.abs_re_le_norm z
          rw [hz, abs_of_neg h3] at h13
          refine lt_of_le_of_ne (by linarith) fun h14 => hy ?_
          rw [← h14] at h10
          have : z.im ^ 2 = 0 := by linarith
          exact pow_eq_zero_iff two_ne_zero |>.1 this
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [h11, mul_pow, sq_abs]
        nlinarith [mul_pos hA (show 0 < z.re + A by linarith), mul_pos (show 0 < -z.re by linarith) (show 0 < z.re + A by linarith)]
      calc ‖z + A‖ * ‖(V n : ℂ)⁻¹ * (deriv (Z n) z / Z n z)‖ ≤ 2 * |z.im| * (2 / |z.im| * |C₂|) := by gcongr
        _ = 4 * |C₂| := by field_simp; ring
        _ ≤ _ := by linarith

/-- **Sums over the zeros have a limit.** For every function `φ` that is analytic in a disc `|z| < R'` with `R' > A` and vanishes at `-A`, the sums
`(1/V) ∑ φ(x)` over the zeros in `[-A, 0]` converge. -/
theorem weighted_limit [l.IsCountablyGenerated] (h : Family l V Z Φ) {A R' : ℝ} (hA : 0 < A) (hR' : A < R') {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 R')) (hφA : φ ((-A : ℝ) : ℂ) = 0) :
    ∃ I : ℂ, Tendsto (fun n => (V n : ℂ)⁻¹ * ((zerosOn (Z n) A).map fun x : ℝ => φ x).sum) l (𝓝 I) := by
  have hsub : closedBall (0 : ℂ) A ⊆ ball 0 R' := closedBall_subset_ball hR'
  -- `φ` is at most a multiple of `z + A`
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) A).exists_bound_of_continuousOn
    ((hφ.deriv isOpen_ball).continuousOn.mono hsub)
  have hAm : ((-A : ℝ) : ℂ) ∈ closedBall (0 : ℂ) A := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hA]
  have hφB : ∀ z ∈ closedBall (0 : ℂ) A, ‖φ z‖ ≤ |B| * ‖z + A‖ := fun z hz => by
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (C := |B|) (fun w hw => hφ.differentiableAt (isOpen_ball.mem_nhds (hsub hw)))
      (fun w hw => (hB w hw).trans (le_abs_self B)) (convex_closedBall (0 : ℂ) A) hAm hz
    rw [hφA, sub_zero] at h1
    have h2 : z - ((-A : ℝ) : ℂ) = z + A := by push_cast; ring
    rwa [h2] at h1
  obtain ⟨C, hC⟩ := circle_bound h hA
  -- the contour integrals converge
  have hlim : Tendsto (fun n => ∮ z in C(0, A), φ z * ((V n : ℂ)⁻¹ * (deriv (Z n) z / Z n z))) l (𝓝 (∮ z in C(0, A), φ z * -deriv Φ z)) := by
    simp only [circleIntegral]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => A * (|B| * |C|)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [h.ly] with n hly
      have h1 : Continuous fun θ : ℝ => φ (circleMap 0 A θ) := by
        refine (hφ.continuousOn).comp_continuous (continuous_circleMap 0 A) fun θ => ?_
        exact hsub (circleMap_mem_closedBall 0 hA.le θ)
      have h2 : Continuous (deriv (Z n)) := (hly.differentiable.contDiff (n := 1)).continuous_deriv le_rfl
      have h3 : Measurable fun θ : ℝ => deriv (Z n) (circleMap 0 A θ) / Z n (circleMap 0 A θ) :=
        (h2.comp (continuous_circleMap 0 A)).measurable.div (hly.differentiable.continuous.comp (continuous_circleMap 0 A)).measurable
      have h4 : Measurable fun θ : ℝ => deriv (circleMap 0 A) θ := by
        simp only [deriv_circleMap]; exact (by fun_prop : Continuous fun θ : ℝ => circleMap 0 A θ * Complex.I).measurable
      exact (h4.smul (h1.measurable.mul (h3.const_mul _))).aestronglyMeasurable
    · filter_upwards [hC] with n hC
      refine Eventually.of_forall fun θ _ => ?_
      have h1 : ‖circleMap 0 A θ‖ = A := by rw [norm_circleMap_zero, abs_of_pos hA]
      rw [norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one, h1]
      refine mul_le_mul_of_nonneg_left ?_ hA.le
      have h2 := hφB _ (circleMap_mem_closedBall 0 hA.le θ)
      by_cases h3 : circleMap 0 A θ = ((-A : ℝ) : ℂ)
      · rw [h3, hφA, zero_mul, norm_zero]; positivity
      · rw [norm_mul]
        calc ‖φ (circleMap 0 A θ)‖ * ‖(V n : ℂ)⁻¹ * (deriv (Z n) (circleMap 0 A θ) / Z n (circleMap 0 A θ))‖
            ≤ |B| * ‖circleMap 0 A θ + A‖ * ‖(V n : ℂ)⁻¹ * (deriv (Z n) (circleMap 0 A θ) / Z n (circleMap 0 A θ))‖ := by gcongr
          _ = |B| * (‖circleMap 0 A θ + A‖ * ‖(V n : ℂ)⁻¹ * (deriv (Z n) (circleMap 0 A θ) / Z n (circleMap 0 A θ))‖) := by ring
          _ ≤ |B| * |C| := by gcongr; exact (hC _ h1 h3).trans (le_abs_self C)
    · refine Eventually.of_forall fun θ _ => ?_
      refine Tendsto.const_smul ?_ _
      by_cases h3 : circleMap 0 A θ = ((-A : ℝ) : ℂ)
      · simp only [h3, hφA, zero_mul]; exact tendsto_const_nhds
      · refine Tendsto.const_mul _ ?_
        have h4 : circleMap 0 A θ ∈ cutPlane 0 := by
          rw [mem_cutPlane_zero]
          by_contra h5
          push Not at h5
          apply h3
          have h6 : circleMap 0 A θ = (((circleMap 0 A θ).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h5.1)
          have h7 : ‖circleMap 0 A θ‖ = A := by rw [norm_circleMap_zero, abs_of_pos hA]
          rw [h6, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos h5.2] at h7
          rw [h6]; congr 1; linarith
        have h5 := (h.der _ h4).neg
        simpa only [neg_neg] using h5
  refine ⟨(2 * π * Complex.I)⁻¹ * ∮ z in C(0, A), φ z * -deriv Φ z, (hlim.const_mul _).congr' ?_⟩
  filter_upwards [h.ly, h.nz] with n hly hnz
  have h0 : ∃ z, Z n z ≠ 0 := ⟨((0 : ℝ) : ℂ), hnz 0 le_rfl⟩
  obtain ⟨g, hg, hs, hg0, hfg⟩ := zerosOn_spec hly.differentiable h0 A
  have hgb : ∀ z ∈ closedBall (0 : ℂ) A, g z ≠ 0 := fun z _ hgz => by
    have h1 : Z n z = 0 := by rw [hfg, hgz, mul_zero]
    by_cases him : z.im = 0
    · have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
      rcases le_or_gt 0 z.re with h2 | h2
      · rw [hz'] at h1; exact hnz z.re h2 h1
      · rename_i hz
        rw [mem_closedBall_zero_iff, hz', Complex.norm_real, Real.norm_eq_abs, abs_of_neg h2] at hz
        rw [hz'] at hgz; exact hg0 z.re ⟨by linarith, h2.le⟩ hgz
    · exact hly.ne_zero h0 him h1
  have h1 := circleIntegral_logDeriv hg hfg hA hs hgb hR' hφ hφA
  have h2 : (∮ z in C(0, A), φ z * ((V n : ℂ)⁻¹ * (deriv (Z n) z / Z n z))) = (V n : ℂ)⁻¹ * ∮ z in C(0, A), φ z * (deriv (Z n) z / Z n z) := by
    rw [← circleIntegral.integral_const_mul]
    congr 1; ext z; ring
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [h2, h1]; field_simp

end FamilySection

/-! ### The integral of the number of zeros -/

section Density

variable {α : Type*} {l : Filter α} {V : α → ℝ} {Z : α → ℂ → ℂ} {Φ : ℂ → ℂ}

/-- The sum of `x + a` over the zeros `x` in `[-a, 0]`. It is the integral of the number of zeros in `(-s, 0)` over `0 < s < a`. -/
noncomputable def wsum (f : ℂ → ℂ) (a : ℝ) : ℝ := ((zerosOn f a).map fun x => x + a).sum

lemma multiset_squeeze {a a' : ℝ} (haa : a ≤ a') (s : Multiset ℝ) : (∀ x ∈ s, -a' ≤ x) →
    ((s.filter (-a < ·)).card : ℝ) * (a' - a) ≤ (s.map fun x => x + a').sum - ((s.filter (-a ≤ ·)).map fun x => x + a).sum ∧
    (s.map fun x => x + a').sum - ((s.filter (-a ≤ ·)).map fun x => x + a).sum ≤ ((s.filter (-a' < ·)).card : ℝ) * (a' - a) := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons x s ih =>
    intro hs
    obtain ⟨h1, h2⟩ := ih fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    have hx := hs x (Multiset.mem_cons_self x s)
    have hd : 0 ≤ a' - a := by linarith
    rw [Multiset.map_cons, Multiset.sum_cons]
    by_cases h3 : -a < x
    · have h4 : -a ≤ x := h3.le
      have h5 : -a' < x := by linarith
      rw [Multiset.filter_cons_of_pos _ h3, Multiset.filter_cons_of_pos _ h4, Multiset.filter_cons_of_pos _ h5, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Multiset.card_cons]
      push_cast
      constructor <;> nlinarith
    · rw [Multiset.filter_cons_of_neg _ h3]
      by_cases h4 : -a ≤ x
      · have h6 : x = -a := le_antisymm (not_lt.1 h3) h4
        rw [Multiset.filter_cons_of_pos _ h4, Multiset.map_cons, Multiset.sum_cons]
        by_cases h5 : -a' < x
        · rw [Multiset.filter_cons_of_pos _ h5, Multiset.card_cons]
          push_cast
          constructor <;> nlinarith
        · rw [Multiset.filter_cons_of_neg _ h5]
          have h7 : x = -a' := le_antisymm (not_lt.1 h5) hx
          constructor <;> nlinarith
      · rw [Multiset.filter_cons_of_neg _ h4]
        push Not at h4
        by_cases h5 : -a' < x
        · rw [Multiset.filter_cons_of_pos _ h5, Multiset.card_cons]
          push_cast
          constructor <;> nlinarith
        · rw [Multiset.filter_cons_of_neg _ h5]
          have h7 : x = -a' := le_antisymm (not_lt.1 h5) hx
          constructor <;> nlinarith

/-- The number of zeros between two difference quotients. -/
lemma wsum_squeeze {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h00 : f 0 ≠ 0) {a a' : ℝ} (haa : a ≤ a') :
    (zeroCount f a : ℝ) * (a' - a) ≤ wsum f a' - wsum f a ∧ wsum f a' - wsum f a ≤ (zeroCount f a' : ℝ) * (a' - a) := by
  have h1 := multiset_squeeze haa (zerosOn f a') fun x hx => (zerosOn_neg hf h00 a' x hx).1
  rw [zeroCount_eq_card hf h00 haa, zeroCount_eq_card hf h00 (le_refl a'), wsum, wsum, zerosOn_filter hf ⟨0, h00⟩ haa]
  exact h1

/-- `(1/V) ∑ (x + a)` converges. -/
lemma wsum_limit [l.IsCountablyGenerated] (h : Family l V Z Φ) {a : ℝ} (ha : 0 < a) :
    ∃ S : ℝ, Tendsto (fun n => (V n)⁻¹ * wsum (Z n) a) l (𝓝 S) := by
  obtain ⟨I, hI⟩ := weighted_limit h ha (show a < a + 1 by linarith) (φ := fun z => z + a) (by fun_prop) (by push_cast; ring)
  refine ⟨I.re, ((Complex.continuous_re.tendsto I).comp hI).congr fun n => ?_⟩
  have key : ∀ s : Multiset ℝ, (s.map fun x : ℝ => (x : ℂ) + a).sum = (((s.map fun x => x + a).sum : ℝ) : ℂ) := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons]; push_cast; ring
  rw [Function.comp_apply, key, wsum, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

end Density

/-! ### The free energy after the removal of the zeros near the origin -/

section Remainder

/-- The zeros in `(-A, 0]`. -/
noncomputable def zo (f : ℂ → ℂ) (A : ℝ) : Multiset ℝ := (zerosOn f A).filter (-A < ·)

lemma open_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ z, f z ≠ 0) (A : ℝ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ x ∈ Ioc (-A) 0, g x ≠ 0) ∧ ∀ z, f z = rootPoly (zo f A) z * g z := by
  obtain ⟨g, hg, hs, hg0, hfg⟩ := zerosOn_spec hf h0 A
  refine ⟨fun z => rootPoly ((zerosOn f A).filter fun x => ¬ -A < x) z * g z, (differentiable_rootPoly _).mul hg, fun x hx => ?_, fun z => ?_⟩
  · refine mul_ne_zero (rootPoly_ne_zero fun y hy h => ?_) (hg0 x ⟨hx.1.le, hx.2⟩)
    have h1 := (Multiset.mem_filter.1 hy).2
    rw [← Complex.ofReal_injective h] at h1
    exact h1 hx.1
  · rw [hfg, ← mul_assoc, zo, ← rootPoly_add, Multiset.filter_add_not]

/-- The function without its zeros in `(-A, 0]`. -/
noncomputable def remF (f : ℂ → ℂ) (A : ℝ) : ℂ → ℂ := by
  classical
  exact if h : Differentiable ℂ f ∧ ∃ z, f z ≠ 0 then Classical.choose (open_factor h.1 h.2 A) else 0

lemma remF_spec {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ z, f z ≠ 0) (A : ℝ) : Differentiable ℂ (remF f A) ∧
    (∀ x ∈ Ioc (-A) 0, remF f A x ≠ 0) ∧ ∀ z, f z = rootPoly (zo f A) z * remF f A z := by
  have h : Differentiable ℂ f ∧ ∃ z, f z ≠ 0 := ⟨hf, h0⟩
  have h1 : remF f A = Classical.choose (open_factor h.1 h.2 A) := by
    unfold remF; split_ifs; rfl
  rw [h1]; exact Classical.choose_spec (open_factor h.1 h.2 A)

lemma zo_neg {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h00 : f 0 ≠ 0) (A : ℝ) : ∀ x ∈ zo f A, -A < x ∧ x < 0 := fun x hx =>
  ⟨(Multiset.mem_filter.1 hx).2, (zerosOn_neg hf h00 A x (Multiset.mem_filter.1 hx).1).2⟩

lemma card_zo_filter {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h00 : f 0 ≠ 0) {b A : ℝ} (hb : b ≤ A) :
    ((zo f A).filter (-b < ·)).card = zeroCount f b := by
  rw [zeroCount_eq_card hf h00 hb, zo, Multiset.filter_filter]
  congr 1
  exact Multiset.filter_congr fun x _ => ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩

lemma card_zo {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h00 : f 0 ≠ 0) (A : ℝ) : (zo f A).card = zeroCount f A :=
  (zeroCount_eq_card hf h00 (le_refl A)).symm

lemma rootPoly_real (s : Multiset ℝ) (x : ℝ) : rootPoly s (x : ℂ) = (((s.map fun y => x - y).prod : ℝ) : ℂ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih => rw [rootPoly_cons, ih, Multiset.map_cons, Multiset.prod_cons]; push_cast; ring

/-- The remainder is real on the real axis. -/
lemma remF_real {f : ℂ → ℂ} (hf : LeeYang f) (h0 : ∃ z, f z ≠ 0) (A x : ℝ) : (remF f A x).im = 0 := by
  obtain ⟨hg, -, hfg⟩ := remF_spec hf.differentiable h0 A
  have hclosed : IsClosed {x : ℝ | (remF f A x).im = 0} :=
    isClosed_eq (Complex.continuous_im.comp (hg.continuous.comp Complex.continuous_ofReal)) continuous_const
  have hsub : ((zo f A).toFinset : Set ℝ)ᶜ ⊆ {x : ℝ | (remF f A x).im = 0} := fun y hy => by
    have h1 : rootPoly (zo f A) (y : ℂ) ≠ 0 := rootPoly_ne_zero fun w hw h => hy (by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Complex.ofReal_injective h]; exact hw)
    have h2 : remF f A y = f y / rootPoly (zo f A) y := by rw [hfg y]; field_simp
    have h3 : f y = (((f y).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hf.im_real y)
    change (remF f A y).im = 0
    rw [h2, h3, rootPoly_real, ← Complex.ofReal_div, Complex.ofReal_im]
  have hdense : Dense ((zo f A).toFinset : Set ℝ)ᶜ := Set.Countable.dense_compl ℝ (Finset.countable_toSet _)
  have h1 := hclosed.closure_subset_iff.2 hsub
  rw [hdense.closure_eq] at h1
  exact h1 (mem_univ x)

lemma log_norm_rootPoly {s : Multiset ℝ} {x : ℝ} (h : ∀ y ∈ s, y < x) :
    Real.log ‖rootPoly s (x : ℂ)‖ = (s.map fun y => Real.log (x - y)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    have h1 := h y (Multiset.mem_cons_self y s)
    have h2 := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    have h3 : rootPoly s (x : ℂ) ≠ 0 := rootPoly_ne_zero fun w hw h4 => by
      have := h w (Multiset.mem_cons_of_mem hw); rw [Complex.ofReal_injective h4] at this; exact lt_irrefl _ this
    have h4 : ‖(x : ℂ) - y‖ = x - y := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [rootPoly_cons, norm_mul, h4, Real.log_mul (by linarith) (norm_ne_zero_iff.2 h3), h2, Multiset.map_cons, Multiset.sum_cons]

end Remainder

section Continuation

variable {α : Type*} {l : Filter α} {V : α → ℝ} {Z : α → ℂ → ℂ} {Φ : ℂ → ℂ}

/-- **The free energy without the zeros in `(-A, 0)`** exists in the plane without `(-∞, -A]`. -/
theorem remainder_limit [l.NeBot] [l.IsCountablyGenerated] (h : Family l V Z Φ) {A NA : ℝ} (hA : 0 < A)
    (hN : Tendsto (fun n => (V n)⁻¹ * (zeroCount (Z n) A : ℝ)) l (𝓝 NA)) : ∃ Γ : ℂ → ℂ, DifferentiableOn ℂ Γ (cutPlane (-A)) ∧
      (∀ x : ℝ, -A < x → (Γ x).im = 0) ∧
      (∀ z ∈ cutPlane (-A), Tendsto (fun n => -((V n : ℂ)⁻¹ * (deriv (remF (Z n) A) z / remF (Z n) A z))) l (𝓝 (deriv Γ z))) ∧
      ∀ z ∈ cutPlane (-A), Tendsto (fun n => (V n)⁻¹ * Real.log ‖remF (Z n) A z‖) l (𝓝 (-(Γ z).re)) := by
  have hV0 : ∀ᶠ n in l, 0 < V n := h.V_lim.eventually_gt_atTop 0
  have hne : ∀ᶠ n in l, ∃ z, Z n z ≠ 0 := by filter_upwards [h.nz] with n hn using ⟨((0 : ℝ) : ℂ), hn 0 le_rfl⟩
  have hmem : ∀ z : ℂ, z ∈ cutPlane (-A) ↔ z.im ≠ 0 ∨ -A < z.re := fun z => Iff.rfl
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ cutPlane (-A) → -A < x := fun x hx => by
    rcases (hmem _).1 hx with h1 | h1
    · rw [Complex.ofReal_im] at h1; exact absurd rfl h1
    · rwa [Complex.ofReal_re] at h1
  have hZ : ∀ K ⊆ cutPlane (-A), IsCompact K → ∀ᶠ n in l, ∀ z ∈ K, DifferentiableAt ℂ (remF (Z n) A) z ∧ remF (Z n) A z ≠ 0 := by
    intro K hKU _
    filter_upwards [h.ly, h.nz, hne] with n hly hnz h0 z hz
    obtain ⟨hg, hg0, hfg⟩ := remF_spec hly.differentiable h0 A
    refine ⟨hg z, fun hgz => ?_⟩
    have h5 : Z n z = 0 := by rw [hfg, hgz, mul_zero]
    by_cases him : z.im = 0
    · have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
      have h6 : -A < z.re := by
        rcases (hmem z).1 (hKU hz) with h7 | h7
        · exact absurd him h7
        · exact h7
      rcases le_or_gt 0 z.re with h7 | h7
      · rw [hz'] at h5; exact hnz z.re h7 h5
      · rw [hz'] at hgz; exact hg0 z.re ⟨h6, h7.le⟩ hgz
    · exact hly.ne_zero h0 him h5
  have hb : ∀ K ⊆ cutPlane (-A), IsCompact K → ∃ C, ∀ᶠ n in l, ∀ z ∈ K, ‖remF (Z n) A z‖ ≤ Real.exp (C * V n) := by
    intro K _ hK
    obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨C, hC⟩ := h.bd (closedBall 0 (max ρ (A + 1))) (isCompact_closedBall _ _)
    refine ⟨C, ?_⟩
    filter_upwards [hC, h.ly, h.nz, hne] with n hC hly hnz h0 z hz
    obtain ⟨hg, -, hfg⟩ := remF_spec hly.differentiable h0 A
    have h00 : Z n 0 ≠ 0 := by have := hnz 0 le_rfl; rwa [Complex.ofReal_zero] at this
    refine norm_remainder_le hg hfg hA.le (fun x hx => ?_) (le_max_right ρ (A + 1)) (fun w hw => hC w (by rw [mem_closedBall_zero_iff, hw])) ?_
    · have := zo_neg hly.differentiable h00 A x hx; exact ⟨this.1.le, this.2.le⟩
    · exact (mem_closedBall_zero_iff.1 (hρ hz)).trans (le_max_left _ _)
  have hr : ∀ᶠ n in l, ∀ x : ℝ, (x : ℂ) ∈ cutPlane (-A) → (remF (Z n) A x).im = 0 := by
    filter_upwards [h.ly, hne] with n hly h0 x _ using remF_real hly h0 A x
  -- convergence at real points beyond `A`
  have hlim : ∀ x : ℝ, |x - (A + 1)| < 1 / 2 → (x : ℂ) ∈ cutPlane (-A) →
      ∃ a, Tendsto (fun n => (V n)⁻¹ * Real.log ‖remF (Z n) A x‖) l (𝓝 a) := by
    intro x hx _
    rw [abs_lt] at hx
    have hxA : A < x := by linarith
    set φ : ℂ → ℂ := fun z => Complex.log ((x : ℂ) - z) - ((Real.log (x + A) : ℝ) : ℂ) with hφ
    have hφd : DifferentiableOn ℂ φ (ball 0 ((A + x) / 2)) := fun z hz => by
      rw [mem_ball_zero_iff] at hz
      have h5 : (x : ℂ) - z ∈ Complex.slitPlane := by
        left
        have h6 := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
        rw [Complex.sub_re, Complex.ofReal_re]; linarith
      exact (((differentiableAt_const _).sub differentiableAt_id).clog h5).sub_const _ |>.differentiableWithinAt
    have hφr : ∀ y : ℝ, y < x → φ y = ((Real.log (x - y) - Real.log (x + A) : ℝ) : ℂ) := fun y hy => by
      rw [hφ]; beta_reduce
      rw [← Complex.ofReal_sub, ← Complex.ofReal_log (by linarith), ← Complex.ofReal_sub]
    obtain ⟨I, hI⟩ := weighted_limit h hA (show A < (A + x) / 2 by linarith) hφd (by
      rw [hφr (-A) (by linarith), sub_neg_eq_add, sub_self, Complex.ofReal_zero])
    have h5 : Tendsto (fun n => (V n)⁻¹ * ((zo (Z n) A).map fun y => Real.log (x - y)).sum) l (𝓝 (I.re + NA * Real.log (x + A))) := by
      refine (((Complex.continuous_re.tendsto I).comp hI).add (hN.mul_const (Real.log (x + A)))).congr' ?_
      filter_upwards [h.ly, h.nz] with n hly hnz
      have h00 : Z n 0 ≠ 0 := by have := hnz 0 le_rfl; rwa [Complex.ofReal_zero] at this
      have key : ∀ s : Multiset ℝ, (∀ y ∈ s, -A ≤ y ∧ y < 0) → (s.map fun y : ℝ => φ y).sum =
          ((((s.filter (-A < ·)).map fun y => Real.log (x - y)).sum - (s.filter (-A < ·)).card * Real.log (x + A) : ℝ) : ℂ) := fun s => by
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons y s ih =>
          intro hs
          have h6 := hs y (Multiset.mem_cons_self y s)
          rw [Multiset.map_cons, Multiset.sum_cons, ih fun w hw => hs w (Multiset.mem_cons_of_mem hw), hφr y (by linarith)]
          by_cases h7 : -A < y
          · rw [Multiset.filter_cons_of_pos _ h7, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; push_cast; ring
          · have h8 : y = -A := le_antisymm (not_lt.1 h7) h6.1
            rw [Multiset.filter_cons_of_neg _ h7, h8, sub_neg_eq_add, sub_self, Complex.ofReal_zero, zero_add]
      rw [Function.comp_apply, key _ (zerosOn_neg hly.differentiable h00 A), ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h9 : ((zerosOn (Z n) A).filter (-A < ·)).card = zeroCount (Z n) A := card_zo hly.differentiable h00 A
      rw [h9, zo]; ring
    have h6 := h.conv x (by right; rw [Complex.ofReal_re]; linarith)
    refine ⟨_, (h6.sub h5).congr' ?_⟩
    filter_upwards [h.ly, h.nz, hne] with n hly hnz h0
    have h00 : Z n 0 ≠ 0 := by have := hnz 0 le_rfl; rwa [Complex.ofReal_zero] at this
    obtain ⟨-, -, hfg⟩ := remF_spec hly.differentiable h0 A
    have h7 := hnz x (by linarith)
    have h8 : remF (Z n) A x ≠ 0 := fun h9 => h7 (by rw [hfg, h9, mul_zero])
    have h9 : rootPoly (zo (Z n) A) (x : ℂ) ≠ 0 := fun h10 => h7 (by rw [hfg, h10, zero_mul])
    have h10 : Real.log ‖Z n x‖ = ((zo (Z n) A).map fun y => Real.log (x - y)).sum + Real.log ‖remF (Z n) A x‖ := by
      nth_rw 1 [hfg]
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 h9) (norm_ne_zero_iff.2 h8),
        log_norm_rootPoly fun y hy => by linarith [(zo_neg hly.differentiable h00 A y hy).2]]
    rw [h10]; ring
  obtain ⟨Γ, h1, h2, h3, h4, -⟩ := limit_exists (cutMap (a := -A) (x₀ := A + 1) (by linarith)) (V := V) (Z := fun n => remF (Z n) A) hV0
    hZ hb hr (ε := 1 / 2) (by norm_num) hlim
  exact ⟨Γ, h1, fun x hx => h2 x (Or.inr (by rw [Complex.ofReal_re]; exact hx)), h4, h3⟩

/-- The distance of a point of the cut plane from the negative axis. -/
lemma exists_dist_pos {z : ℂ} (hz : z ∈ cutPlane 0) : ∃ d > 0, ∀ y : ℝ, y ≤ 0 → d ≤ ‖z - (y : ℂ)‖ := by
  rcases mem_cutPlane_zero.1 hz with h | h
  · refine ⟨|z.im|, abs_pos.2 h, fun y _ => ?_⟩
    have := Complex.abs_im_le_norm (z - (y : ℂ))
    rwa [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
  · refine ⟨z.re, h, fun y hy => ?_⟩
    have := (le_abs_self _).trans (Complex.abs_re_le_norm (z - (y : ℂ)))
    rw [Complex.sub_re, Complex.ofReal_re] at this; linarith

lemma norm_resolvent_le {s : Multiset ℝ} {z : ℂ} {d : ℝ} (hd : 0 < d) (h : ∀ y ∈ s, d ≤ ‖z - (y : ℂ)‖) :
    ‖(s.map fun y : ℝ => (z - (y : ℂ))⁻¹).sum‖ ≤ s.card / d := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    have h1 := h y (Multiset.mem_cons_self y s)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    refine (norm_add_le _ _).trans ?_
    have h2 := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    have h3 : ‖(z - (y : ℂ))⁻¹‖ ≤ 1 / d := by
      rw [norm_inv, ← one_div]; exact one_div_le_one_div_of_le hd h1
    push_cast
    rw [add_div]; linarith

/-- The sums `(1/V) ∑ 1/(z - x)` over the zeros in `(-A, 0)` converge to `Γ' - Φ'`. -/
lemma resolvent_limit (h : Family l V Z Φ) {A : ℝ} (hA : 0 < A) {Γ : ℂ → ℂ}
    (hΓ : ∀ z ∈ cutPlane (-A), Tendsto (fun n => -((V n : ℂ)⁻¹ * (deriv (remF (Z n) A) z / remF (Z n) A z))) l (𝓝 (deriv Γ z)))
    {z : ℂ} (hz : z ∈ cutPlane 0) :
    Tendsto (fun n => (V n : ℂ)⁻¹ * ((zo (Z n) A).map fun y : ℝ => (z - (y : ℂ))⁻¹).sum) l (𝓝 (deriv Γ z - deriv Φ z)) := by
  have hzA : z ∈ cutPlane (-A) := by
    rcases mem_cutPlane_zero.1 hz with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  refine ((hΓ z hzA).sub (h.der z hz)).congr' ?_
  filter_upwards [h.ly, h.nz] with n hly hnz
  have h00 : Z n 0 ≠ 0 := by have := hnz 0 le_rfl; rwa [Complex.ofReal_zero] at this
  obtain ⟨hg, -, hfg⟩ := remF_spec hly.differentiable ⟨0, h00⟩ A
  obtain ⟨d, hd, hdz⟩ := exists_dist_pos hz
  have h1 : ∀ x ∈ zo (Z n) A, z ≠ (x : ℂ) := fun x hx h2 => by
    have h3 := hdz x (zo_neg hly.differentiable h00 A x hx).2.le
    rw [h2, sub_self, norm_zero] at h3; linarith
  have h2 : Z n z ≠ 0 := by
    by_cases him : z.im = 0
    · have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
      have h3 : 0 < z.re := (mem_cutPlane_zero.1 hz).resolve_left (not_not.2 him)
      rw [hz']; exact hnz z.re h3.le
    · exact hly.ne_zero ⟨0, h00⟩ him
  have h3 : remF (Z n) A z ≠ 0 := fun h4 => h2 (by rw [hfg, h4, mul_zero])
  rw [deriv_div_eq hg hfg h1 h3]; ring

/-- **If the zeros in `(-A, 0)` have the density zero, the free energy continues analytically to the plane without `(-∞, -A]`.** -/
theorem continuation_of_density_zero [l.NeBot] [l.IsCountablyGenerated] (h : Family l V Z Φ) {A : ℝ} (hA : 0 < A)
    (hN : Tendsto (fun n => (V n)⁻¹ * (zeroCount (Z n) A : ℝ)) l (𝓝 0)) :
    ∃ Γ : ℂ → ℂ, DifferentiableOn ℂ Γ (cutPlane (-A)) ∧ EqOn Γ Φ (cutPlane 0) := by
  obtain ⟨Γ, h1, -, h3, -⟩ := remainder_limit h hA hN
  have hV0 : ∀ᶠ n in l, 0 < V n := h.V_lim.eventually_gt_atTop 0
  have hsub : cutPlane 0 ⊆ cutPlane (-A) := fun z hz => by
    rcases mem_cutPlane_zero.1 hz with h4 | h4
    · exact Or.inl h4
    · exact Or.inr (by linarith)
  have hder : ∀ z ∈ cutPlane 0, deriv Γ z = deriv Φ z := fun z hz => by
    obtain ⟨d, hd, hdz⟩ := exists_dist_pos hz
    have h4 := resolvent_limit h hA h3 hz
    have h5 : Tendsto (fun n => (V n : ℂ)⁻¹ * ((zo (Z n) A).map fun y : ℝ => (z - (y : ℂ))⁻¹).sum) l (𝓝 0) := by
      have h6 := hN.div_const d
      rw [zero_div] at h6
      refine squeeze_zero_norm' ?_ h6
      filter_upwards [hV0, h.ly, h.nz] with n hVn hly hnz
      have h00 : Z n 0 ≠ 0 := by have := hnz 0 le_rfl; rwa [Complex.ofReal_zero] at this
      have h7 := norm_resolvent_le hd fun y hy => hdz y (zo_neg hly.differentiable h00 A y hy).2.le
      rw [card_zo hly.differentiable h00] at h7
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hVn, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 hVn.le)
    exact sub_eq_zero.1 (tendsto_nhds_unique h4 h5)
  -- the two functions differ by a constant
  have hconn : IsPreconnected (cutPlane 0) := isPreconnected_of_discMap (cutMap (a := 0) (x₀ := 1) one_pos)
  have h1m : (1 : ℂ) ∈ cutPlane 0 := Or.inr (by rw [Complex.one_re]; exact one_pos)
  refine ⟨fun z => Γ z + (Φ 1 - Γ 1), h1.add_const _, fun z hz => ?_⟩
  have h4 : EqOn Γ (fun z => Φ z + (Γ 1 - Φ 1)) (cutPlane 0) := by
    refine (isOpen_cutPlane 0).eqOn_of_deriv_eq hconn (h1.mono hsub) (h.diff.add_const _) (fun w hw => ?_) h1m (by ring)
    rw [deriv_add_const]; exact hder w hw
  beta_reduce
  rw [h4 hz]; ring

end Continuation

/-! ### The phases of the zeros -/

section Args

lemma arg_right {u δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hu : ε ≤ u) :
    0 ≤ ((u : ℂ) + δ * Complex.I).arg ∧ ((u : ℂ) + δ * Complex.I).arg ≤ δ / ε := by
  have hu0 : 0 < u := by linarith
  have hre : ((u : ℂ) + δ * Complex.I).re = u := by simp
  have him : ((u : ℂ) + δ * Complex.I).im = δ := by simp
  have h1 : 0 ≤ ((u : ℂ) + δ * Complex.I).arg := Complex.arg_nonneg_iff.2 (by rw [him]; exact hδ.le)
  have h2 : ((u : ℂ) + δ * Complex.I).arg < π / 2 := (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hre]; exact hu0)))).2
  refine ⟨h1, (Real.le_tan h1 h2).trans ?_⟩
  rw [Complex.tan_arg, hre, him]
  gcongr

lemma arg_left {u δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hu : u ≤ -ε) :
    π - δ / ε ≤ ((u : ℂ) + δ * Complex.I).arg ∧ ((u : ℂ) + δ * Complex.I).arg ≤ π := by
  refine ⟨?_, Complex.arg_le_pi _⟩
  obtain ⟨h1, h2⟩ := arg_right hδ hε (show ε ≤ -u by linarith)
  set w : ℂ := ((-u : ℝ) : ℂ) + δ * Complex.I with hw
  have h3 : (u : ℂ) + δ * Complex.I = -conj w := by
    rw [hw, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have h4 : w.arg ≠ π := fun h => by
    have h5 := Complex.arg_eq_pi_iff.1 h
    have h6 : w.im = δ := by rw [hw]; simp
    rw [h6] at h5; exact hδ.ne' h5.2
  have h5 : (conj w).im < 0 := by
    rw [Complex.conj_im, hw]; simp; exact hδ
  rw [h3, Complex.arg_neg_eq_arg_add_pi_of_im_neg h5, Complex.arg_conj]
  simp only [h4, ite_false]
  linarith

/-- The sum of the phases of `-a - x + iδ` counts the points `x > -a`. -/
lemma sum_arg_bound {a δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (s : Multiset ℝ) :
    |(s.map fun x => (((-a - x : ℝ) : ℂ) + δ * Complex.I).arg).sum - π * (s.filter (-a < ·)).card| ≤
      δ / ε * s.card + π * ((s.filter (-(a + 2 * ε) < ·)).card - (s.filter (-(a - ε) < ·)).card) := by
  have hpi := Real.pi_pos
  have hq : 0 ≤ δ / ε := by positivity
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    set r := (((-a - x : ℝ) : ℂ) + δ * Complex.I).arg with hr
    have hr0 : 0 ≤ r := Complex.arg_nonneg_iff.2 (by simp; exact hδ.le)
    have hr1 : r ≤ π := Complex.arg_le_pi _
    have ih' := abs_le.1 ih
    rcases lt_or_ge (-(a - ε)) x with h1 | h1
    · have h2 : -a < x := by linarith
      have h3 : -(a + 2 * ε) < x := by linarith
      rw [Multiset.filter_cons_of_pos _ h1, Multiset.filter_cons_of_pos _ h2, Multiset.filter_cons_of_pos _ h3]
      simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      have h4 := (arg_left hδ hε (show -a - x ≤ -ε by linarith)).1
      rw [abs_le]; constructor <;> nlinarith
    · rcases lt_or_ge (-(a + 2 * ε)) x with h3 | h3
      · rw [Multiset.filter_cons_of_neg _ (not_lt.2 h1), Multiset.filter_cons_of_pos _ h3]
        by_cases h2 : -a < x
        · rw [Multiset.filter_cons_of_pos _ h2]
          simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one]
          rw [abs_le]; constructor <;> nlinarith
        · rw [Multiset.filter_cons_of_neg _ h2]
          simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one]
          rw [abs_le]; constructor <;> nlinarith
      · have h2 : ¬ -a < x := by rw [not_lt]; linarith
        rw [Multiset.filter_cons_of_neg _ (not_lt.2 h1), Multiset.filter_cons_of_neg _ h2, Multiset.filter_cons_of_neg _ (not_lt.2 h3)]
        have h4 := (arg_right hδ hε (show ε ≤ -a - x by linarith)).2
        rw [abs_le]; constructor <;> nlinarith

/-- `∑ log (z - y)`. -/
noncomputable def logSum (s : Multiset ℝ) (z : ℂ) : ℂ := (s.map fun y : ℝ => Complex.log (z - (y : ℂ))).sum

lemma logSum_im (s : Multiset ℝ) (z : ℂ) : (logSum s z).im = (s.map fun y : ℝ => (z - (y : ℂ)).arg).sum := by
  rw [logSum]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih => rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im, ih, Complex.log_im, Multiset.map_cons, Multiset.sum_cons]

lemma sub_mem_slitPlane {z : ℂ} (hz : z ∈ cutPlane 0) {y : ℝ} (hy : y ≤ 0) : z - (y : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  rcases mem_cutPlane_zero.1 hz with h | h
  · exact Or.inr h
  · left; linarith

lemma hasDerivAt_logSum {s : Multiset ℝ} (hs : ∀ y ∈ s, y ≤ 0) {z : ℂ} (hz : z ∈ cutPlane 0) :
    HasDerivAt (logSum s) ((s.map fun y : ℝ => (z - (y : ℂ))⁻¹).sum) z := by
  induction s using Multiset.induction_on with
  | empty =>
    have : logSum 0 = fun _ => 0 := by ext z; simp [logSum]
    rw [this]; simpa using hasDerivAt_const z (0 : ℂ)
  | cons y s ih =>
    have h1 : logSum (y ::ₘ s) = fun z => Complex.log (z - (y : ℂ)) + logSum s z := by
      ext z; rw [logSum, logSum, Multiset.map_cons, Multiset.sum_cons]
    rw [h1, Multiset.map_cons, Multiset.sum_cons]
    refine HasDerivAt.fun_add ?_ (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw))
    have h2 := ((hasDerivAt_id z).sub_const (y : ℂ)).clog (sub_mem_slitPlane hz (hs y (Multiset.mem_cons_self y s)))
    simpa [one_div] using h2

lemma continuousOn_resolvent {s : Multiset ℝ} (hs : ∀ y ∈ s, y ≤ 0) : ContinuousOn (fun z : ℂ => (s.map fun y : ℝ => (z - (y : ℂ))⁻¹).sum) (cutPlane 0) := by
  induction s using Multiset.induction_on with
  | empty => simpa using continuousOn_const
  | cons y s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ContinuousOn.add ?_ (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw))
    exact ContinuousOn.inv₀ (by fun_prop) fun z hz => Complex.slitPlane_ne_zero (sub_mem_slitPlane hz (hs y (Multiset.mem_cons_self y s)))

end Args

section Boundary

variable {α : Type*} {l : Filter α} {V : α → ℝ} {Z : α → ℂ → ℂ} {Φ : ℂ → ℂ}

/-- The segment from `1` to a point of the upper half-plane keeps a distance from the negative axis. -/
lemma segment_dist {z : ℂ} (hz : 0 < z.im) : ∃ d > 0, ∀ t ∈ Icc (0 : ℝ) 1, (1 : ℂ) + t * (z - 1) ∈ cutPlane 0 ∧
    ∀ y : ℝ, y ≤ 0 → d ≤ ‖(1 : ℂ) + t * (z - 1) - (y : ℂ)‖ := by
  set c : ℝ := ‖z - 1‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have hre : ∀ t : ℝ, ((1 : ℂ) + t * (z - 1)).re = 1 + t * (z.re - 1) := fun t => by simp
  have him : ∀ t : ℝ, ((1 : ℂ) + t * (z - 1)).im = t * z.im := fun t => by simp
  have hrec : |z.re - 1| ≤ c := by
    have := Complex.abs_re_le_norm (z - 1); rwa [Complex.sub_re, Complex.one_re] at this
  refine ⟨min (1 / 2) (z.im / (2 * (c + 1))), by positivity, fun t ht => ?_⟩
  rcases le_or_gt t (1 / (2 * (c + 1))) with h1 | h1
  · -- the real part is at least `1/2`
    have h2 : 1 / 2 ≤ ((1 : ℂ) + t * (z - 1)).re := by
      rw [hre]
      have h3 : t * |z.re - 1| ≤ 1 / (2 * (c + 1)) * c := mul_le_mul h1 hrec (abs_nonneg _) (by positivity)
      have h4 : 1 / (2 * (c + 1)) * c ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
      have h5 := mul_le_mul_of_nonneg_left (neg_abs_le (z.re - 1)) ht.1
      linarith
    refine ⟨Or.inr (by linarith), fun y hy => (min_le_left _ _).trans ?_⟩
    have h3 := (le_abs_self _).trans (Complex.abs_re_le_norm ((1 : ℂ) + t * (z - 1) - (y : ℂ)))
    rw [Complex.sub_re, Complex.ofReal_re] at h3; linarith
  · have h0 : 0 < t := lt_trans (by positivity) h1
    have h2 : z.im / (2 * (c + 1)) ≤ ((1 : ℂ) + t * (z - 1)).im := by
      rw [him]
      have := mul_le_mul_of_nonneg_right h1.le hz.le
      rwa [div_mul_eq_mul_div, one_mul] at this
    have h3 : 0 < ((1 : ℂ) + t * (z - 1)).im := lt_of_lt_of_le (by positivity) h2
    refine ⟨Or.inl h3.ne', fun y _ => (min_le_right _ _).trans ?_⟩
    have h4 := (le_abs_self _).trans (Complex.abs_im_le_norm ((1 : ℂ) + t * (z - 1) - (y : ℂ)))
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h4; linarith

/-- The mean phases of the zeros converge to `Im Γ - Im Φ` in the upper half-plane. -/
lemma im_logSum_limit [l.NeBot] [l.IsCountablyGenerated] (h : Family l V Z Φ) {A NA : ℝ} (hA : 0 < A)
    (hN : Tendsto (fun n => (V n)⁻¹ * (zeroCount (Z n) A : ℝ)) l (𝓝 NA)) {Γ : ℂ → ℂ} (hΓd : DifferentiableOn ℂ Γ (cutPlane (-A)))
    (hΓr : ∀ x : ℝ, -A < x → (Γ x).im = 0)
    (hΓ : ∀ z ∈ cutPlane (-A), Tendsto (fun n => -((V n : ℂ)⁻¹ * (deriv (remF (Z n) A) z / remF (Z n) A z))) l (𝓝 (deriv Γ z)))
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun n => (V n)⁻¹ * (logSum (zo (Z n) A) z).im) l (𝓝 ((Γ z).im - (Φ z).im)) := by
  have hV0 : ∀ᶠ n in l, 0 < V n := h.V_lim.eventually_gt_atTop 0
  obtain ⟨d, hd, hseg⟩ := segment_dist hz
  have hsub : cutPlane 0 ⊆ cutPlane (-A) := fun z hz => by
    rcases mem_cutPlane_zero.1 hz with h4 | h4
    · exact Or.inl h4
    · exact Or.inr (by linarith)
  have hG : DifferentiableOn ℂ (fun w => Γ w - Φ w) (cutPlane 0) := (hΓd.mono hsub).sub h.diff
  have hderG : ∀ w ∈ cutPlane 0, deriv (fun w => Γ w - Φ w) w = deriv Γ w - deriv Φ w := fun w hw =>
    deriv_fun_sub ((hΓd.mono hsub).differentiableAt ((isOpen_cutPlane 0).mem_nhds hw)) (h.diff.differentiableAt ((isOpen_cutPlane 0).mem_nhds hw))
  have hpath : Continuous fun t : ℝ => (1 : ℂ) + t * (z - 1) := by fun_prop
  have hpd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 : ℂ) + t * (z - 1)) (z - 1) t := fun t => by
    have h1 := (((hasDerivAt_id (t : ℂ)).mul_const (z - 1)).const_add 1).comp_ofReal
    simpa using h1
  -- the integral of the limit
  have hI : (∫ t in (0 : ℝ)..1, deriv (fun w => Γ w - Φ w) ((1 : ℂ) + t * (z - 1)) * (z - 1)) = (Γ z - Φ z) - (Γ 1 - Φ 1) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := fun t : ℝ => Γ ((1 : ℂ) + t * (z - 1)) - Φ ((1 : ℂ) + t * (z - 1)))
      (f' := fun t : ℝ => deriv (fun w => Γ w - Φ w) ((1 : ℂ) + t * (z - 1)) * (z - 1)) (fun t ht => ?_) ?_
    · rw [h1]; simp
    · rw [uIcc_of_le zero_le_one] at ht
      have h2 : HasDerivAt (fun w => Γ w - Φ w) (deriv (fun w => Γ w - Φ w) ((1 : ℂ) + t * (z - 1))) ((1 : ℂ) + t * (z - 1)) :=
        (hG.differentiableAt ((isOpen_cutPlane 0).mem_nhds (hseg t ht).1)).hasDerivAt
      exact HasDerivAt.comp (h₂ := fun w => Γ w - Φ w) t h2 (hpd t)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact ((hG.deriv (isOpen_cutPlane 0)).continuousOn.comp hpath.continuousOn fun t ht => (hseg t ht).1).mul continuousOn_const
  -- dominated convergence
  have hlim : Tendsto (fun n => ∫ t in (0 : ℝ)..1, (V n : ℂ)⁻¹ * ((zo (Z n) A).map fun y : ℝ => ((1 : ℂ) + t * (z - 1) - (y : ℂ))⁻¹).sum * (z - 1)) l
      (𝓝 (∫ t in (0 : ℝ)..1, deriv (fun w => Γ w - Φ w) ((1 : ℂ) + t * (z - 1)) * (z - 1))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (NA + 1) / d * ‖z - 1‖) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [h.ly, h.nz] with n hly hnz
      have h00 : Z n 0 ≠ 0 := by have := hnz 0 le_rfl; rwa [Complex.ofReal_zero] at this
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      have h1 := (continuousOn_resolvent fun y hy => (zo_neg hly.differentiable h00 A y hy).2.le).comp (s := uIoc 0 1) hpath.continuousOn fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht; exact (hseg t ⟨ht.1.le, ht.2⟩).1
      exact (continuousOn_const.mul h1).mul continuousOn_const
    · filter_upwards [h.ly, h.nz, hV0, hN.eventually (gt_mem_nhds (show NA < NA + 1 by linarith))] with n hly hnz hVn h1
      have h00 : Z n 0 ≠ 0 := by have := hnz 0 le_rfl; rwa [Complex.ofReal_zero] at this
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have h2 := norm_resolvent_le hd fun y hy => (hseg t ⟨ht.1.le, ht.2⟩).2 y (zo_neg hly.differentiable h00 A y hy).2.le
      rw [card_zo hly.differentiable h00] at h2
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hVn]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc (V n)⁻¹ * ‖((zo (Z n) A).map fun y : ℝ => ((1 : ℂ) + t * (z - 1) - (y : ℂ))⁻¹).sum‖ ≤ (V n)⁻¹ * (zeroCount (Z n) A / d) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hVn.le)
        _ = (V n)⁻¹ * zeroCount (Z n) A / d := by ring
        _ ≤ (NA + 1) / d := by gcongr
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have h1 := (hseg t ⟨ht.1.le, ht.2⟩).1
      rw [hderG _ h1]
      exact (resolvent_limit h hA hΓ h1).mul_const _
  rw [hI] at hlim
  -- imaginary parts
  have h1c : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  have hΓ1 : (Γ 1).im = 0 := by have := hΓr 1 (by linarith); rwa [h1c] at this
  have hΦ1 : (Φ 1).im = 0 := by have := h.real 1 one_pos; rwa [h1c] at this
  have h2 := (Complex.continuous_im.tendsto _).comp hlim
  have h3 : ((Γ z - Φ z) - (Γ 1 - Φ 1)).im = (Γ z).im - (Φ z).im := by
    rw [Complex.sub_im, Complex.sub_im, Complex.sub_im, hΓ1, hΦ1]; ring
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [h.ly, h.nz] with n hly hnz
  have h00 : Z n 0 ≠ 0 := by have := hnz 0 le_rfl; rwa [Complex.ofReal_zero] at this
  have hneg : ∀ y ∈ zo (Z n) A, y ≤ 0 := fun y hy => (zo_neg hly.differentiable h00 A y hy).2.le
  have h4 : (∫ t in (0 : ℝ)..1, (V n : ℂ)⁻¹ * ((zo (Z n) A).map fun y : ℝ => ((1 : ℂ) + t * (z - 1) - (y : ℂ))⁻¹).sum * (z - 1)) =
      (V n : ℂ)⁻¹ * logSum (zo (Z n) A) z - (V n : ℂ)⁻¹ * logSum (zo (Z n) A) 1 := by
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun t : ℝ => (V n : ℂ)⁻¹ * logSum (zo (Z n) A) ((1 : ℂ) + t * (z - 1)))
      (f' := fun t : ℝ => (V n : ℂ)⁻¹ * ((zo (Z n) A).map fun y : ℝ => ((1 : ℂ) + t * (z - 1) - (y : ℂ))⁻¹).sum * (z - 1)) (fun t ht => ?_) ?_
    · rw [h5]; simp
    · rw [uIcc_of_le zero_le_one] at ht
      have h6 := HasDerivAt.comp (h₂ := logSum (zo (Z n) A)) t (hasDerivAt_logSum hneg (hseg t ht).1) (hpd t)
      refine (h6.const_mul (V n : ℂ)⁻¹).congr_deriv ?_
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_const.mul ((continuousOn_resolvent hneg).comp hpath.continuousOn fun t ht => (hseg t ht).1)).mul continuousOn_const
  have h5 : (logSum (zo (Z n) A) 1).im = 0 := by
    rw [logSum_im]
    refine Multiset.sum_eq_zero fun r hr => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hr
    have h6 : (1 : ℂ) - (y : ℂ) = ((1 - y : ℝ) : ℂ) := by push_cast; ring
    rw [h6]; exact Complex.arg_ofReal_of_nonneg (by linarith [hneg y hy])
  rw [Function.comp_apply, h4, Complex.sub_im, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_ofReal_mul, h5, mul_zero, sub_zero]

end Boundary

/-! ### Growth of the partition functions -/

section Growth

variable {α : Type*} {l : Filter α} {V : α → ℝ} {Z : α → ℂ → ℂ} {Φ : ℂ → ℂ}

/-- The growth of the partition functions: `|Z n(z)| ≤ exp [C₀ V (1 + |z|)^(3/2)]`. -/
def Growth (l : Filter α) (V : α → ℝ) (Z : α → ℂ → ℂ) (C₀ : ℝ) : Prop :=
  0 ≤ C₀ ∧ ∀ᶠ n in l, ∀ z : ℂ, ‖Z n z‖ ≤ Real.exp (C₀ * V n * (1 + ‖z‖) ^ (3 / 2 : ℝ))

lemma Growth.le_circle {C₀ : ℝ} (hg : Growth l V Z C₀) : ∀ᶠ n in l, ∀ z : ℂ, ∀ ρ : ℝ, ‖z‖ ≤ ρ → 0 ≤ V n →
    ‖Z n z‖ ≤ Real.exp (C₀ * V n * (1 + ρ) ^ (3 / 2 : ℝ)) := by
  filter_upwards [hg.2] with n h z ρ hz hV
  refine (h z).trans (Real.exp_le_exp.2 ?_)
  have h1 : (1 + ‖z‖) ^ (3 / 2 : ℝ) ≤ (1 + ρ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hg.1 hV)

/-- The derivative of an analytic function whose real part is bounded on one side changes little near the centre of a large disc. -/
lemma deriv_diff_le {g : ℂ → ℂ} {A M : ℝ} (hA : 0 < A) (hM : 0 < M) (hg : DifferentiableOn ℂ g (ball 1 A))
    (hre : ∀ z ∈ ball (1 : ℂ) A, (g 1).re - (g z).re ≤ M) {z w : ℂ} (hz : ‖z - 1‖ ≤ A / 8) (hw : ‖w - 1‖ ≤ A / 8) :
    ‖deriv g z - deriv g w‖ ≤ 64 * M / A ^ 2 * ‖z - w‖ := by
  -- the inequality of Borel and Carathéodory
  have h1 : ∀ u : ℂ, ‖u - 1‖ ≤ A / 2 → ‖g u - g 1‖ ≤ 2 * M := fun u hu => by
    have hmaps : ∀ t ∈ ball (0 : ℂ) A, 1 + t ∈ ball (1 : ℂ) A := fun t ht => by
      rw [mem_ball_iff_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 ht
    have h2 := Complex.borelCaratheodory (f := fun t => g 1 - g (1 + t)) (z := u - 1) hM
      ((differentiableOn_const _).sub (hg.comp (by fun_prop) hmaps)) (fun t ht => by
        change (g 1 - g (1 + t)).re ≤ M
        rw [Complex.sub_re]; exact hre _ (hmaps t ht)) hA (mem_ball_zero_iff.2 (by linarith))
    beta_reduce at h2
    rw [add_zero, sub_self, norm_zero, zero_mul, zero_div, add_zero, add_sub_cancel, norm_sub_rev] at h2
    refine h2.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (u - 1)]
  have hO : IsOpen (ball (1 : ℂ) A) := isOpen_ball
  have h3 : ∀ u : ℂ, ‖u - 1‖ ≤ A / 4 → ‖deriv g u‖ ≤ 8 * M / A := fun u hu => by
    have h4 : closedBall u (A / 4) ⊆ closedBall 1 (A / 2) := closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)
    have h5 : closedBall (1 : ℂ) (A / 2) ⊆ ball 1 A := closedBall_subset_ball (by linarith)
    have hd : DifferentiableOn ℂ (fun v => g v - g 1) (closure (ball u (A / 4))) :=
      ((hg.mono h5).mono (closure_ball_subset_closedBall.trans h4)).sub_const _
    have h6 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < A / 4) hd.diffContOnCl (C := 2 * M) fun v hv =>
      h1 v (mem_closedBall_iff_norm.1 (h4 (sphere_subset_closedBall hv)))
    rw [deriv_sub_const] at h6
    refine h6.trans (le_of_eq ?_)
    field_simp; ring
  have hdd : DifferentiableOn ℂ (deriv g) (ball 1 A) := hg.deriv hO
  have h4 : ∀ u ∈ closedBall (1 : ℂ) (A / 8), ‖deriv (deriv g) u‖ ≤ 64 * M / A ^ 2 := fun u hu => by
    rw [mem_closedBall_iff_norm] at hu
    have h5 : closedBall u (A / 8) ⊆ closedBall 1 (A / 4) := closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)
    have h6 : closedBall (1 : ℂ) (A / 4) ⊆ ball 1 A := closedBall_subset_ball (by linarith)
    have h7 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < A / 8)
      ((hdd.mono h6).mono (closure_ball_subset_closedBall.trans h5)).diffContOnCl (C := 8 * M / A) fun v hv =>
        h3 v (mem_closedBall_iff_norm.1 (h5 (sphere_subset_closedBall hv)))
    refine h7.trans (le_of_eq ?_)
    field_simp; ring
  have h5 : closedBall (1 : ℂ) (A / 8) ⊆ ball 1 A := closedBall_subset_ball (by linarith)
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun u hu => hdd.differentiableAt (hO.mem_nhds (h5 hu))) h4 (convex_closedBall _ _)
    (mem_closedBall_iff_norm.2 hw) (mem_closedBall_iff_norm.2 hz)

end Growth

/-! ### Bounds of the kernels -/

section Abel

lemma add_ne_zero_of_mem {z : ℂ} (hz : z ∈ cutPlane 0) {a : ℝ} (ha : 0 ≤ a) : z + (a : ℂ) ≠ 0 := by
  have h1 := Complex.slitPlane_ne_zero (sub_mem_slitPlane hz (show -a ≤ 0 by linarith))
  rwa [Complex.ofReal_neg, sub_neg_eq_add] at h1

variable {α : Type*} {l : Filter α} {V : α → ℝ} {Z : α → ℂ → ℂ} {Φ : ℂ → ℂ}

/-- A lower bound of `|z + a|` for `a ≥ b₀`, uniform near a point of the cut plane. -/
lemma lower_growth {b₀ : ℝ} (hb : 0 ≤ b₀) {z₀ : ℂ} (hz₀ : z₀ ∈ cutPlane (-b₀)) :
    ∃ c > 0, ∃ r > 0, ∀ z ∈ ball z₀ r, ∀ a : ℝ, b₀ ≤ a → c * (1 + a) ≤ ‖z + (a : ℂ)‖ := by
  obtain ⟨d, hd, hdz⟩ : ∃ d > 0, ∀ a : ℝ, b₀ ≤ a → d ≤ ‖z₀ + (a : ℂ)‖ := by
    rcases hz₀ with h | h
    · refine ⟨|z₀.im|, abs_pos.2 h, fun a _ => ?_⟩
      have := Complex.abs_im_le_norm (z₀ + (a : ℂ))
      rwa [Complex.add_im, Complex.ofReal_im, add_zero] at this
    · refine ⟨z₀.re + b₀, by linarith, fun a ha => ?_⟩
      have := (le_abs_self _).trans (Complex.abs_re_le_norm (z₀ + (a : ℂ)))
      rw [Complex.add_re, Complex.ofReal_re] at this; linarith
  set R : ℝ := ‖z₀‖ + d with hR
  have hR0 : 0 < R := by positivity
  refine ⟨min (1 / 2) (d / (4 * (R + 1))), by positivity, d / 2, by positivity, fun z hz a ha => ?_⟩
  rw [mem_ball_iff_norm] at hz
  have ha0 : 0 ≤ a := hb.trans ha
  have h1 : d / 2 ≤ ‖z + (a : ℂ)‖ := by
    have h2 := norm_sub_norm_le (z₀ + (a : ℂ)) (z₀ - z)
    rw [norm_sub_rev z₀ z, show z₀ + (a : ℂ) - (z₀ - z) = z + a by ring] at h2
    linarith [hdz a ha]
  have h2 : a - R ≤ ‖z + (a : ℂ)‖ := by
    have h3 := norm_sub_norm_le (a : ℂ) (-z)
    rw [norm_neg, sub_neg_eq_add, add_comm (a : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0] at h3
    have h4 := norm_le_norm_add_norm_sub' z z₀
    linarith
  rcases le_or_gt (2 * R + 1) a with h3 | h3
  · calc min (1 / 2) (d / (4 * (R + 1))) * (1 + a) ≤ 1 / 2 * (1 + a) := by gcongr; exact min_le_left _ _
      _ ≤ a - R := by linarith
      _ ≤ _ := h2
  · calc min (1 / 2) (d / (4 * (R + 1))) * (1 + a) ≤ d / (4 * (R + 1)) * (1 + a) := by gcongr; exact min_le_right _ _
      _ ≤ d / (4 * (R + 1)) * (2 * (R + 1)) := by gcongr; linarith
      _ = d / 2 := by field_simp; ring
      _ ≤ _ := h1

/-- The majorant `(1 + a)^(-3/2)`. -/
lemma integrableOn_major (K b₀ : ℝ) (hb : 0 ≤ b₀) : IntegrableOn (fun a : ℝ => K * (a + 1) ^ (-(3 / 2) : ℝ)) (Ioi b₀) :=
  (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by linarith)).const_mul K

/-- The difference of two kernels decreases like `a^(-3)`. -/
lemma kernel_bound {b₀ : ℝ} (hb : 0 ≤ b₀) {z w : ℂ} {cz cw : ℝ} (hcz : 0 < cz) (hcw : 0 < cw) (hz2 : ∀ a : ℝ, b₀ ≤ a → cz * (1 + a) ≤ ‖z + (a : ℂ)‖)
    (hw2 : ∀ a : ℝ, b₀ ≤ a → cw * (1 + a) ≤ ‖w + (a : ℂ)‖) {a : ℝ} (ha : b₀ ≤ a) :
    ‖((w + (a : ℂ)) ^ 2)⁻¹ - ((z + (a : ℂ)) ^ 2)⁻¹‖ ≤ ‖z - w‖ * (‖z‖ + ‖w‖ + 2) / (cz ^ 2 * cw ^ 2) * ((a + 1) ^ 3)⁻¹ := by
  have ha0 : 0 ≤ a := hb.trans ha
  have ha1 : 0 < 1 + a := by linarith
  have h1 : z + (a : ℂ) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hz2 a ha))
  have h2 : w + (a : ℂ) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hw2 a ha))
  have h3 : ((w + (a : ℂ)) ^ 2)⁻¹ - ((z + (a : ℂ)) ^ 2)⁻¹ = (z - w) * (z + w + 2 * a) / ((w + (a : ℂ)) ^ 2 * (z + (a : ℂ)) ^ 2) := by
    field_simp; ring
  have h4 : ‖z + w + 2 * (a : ℂ)‖ ≤ (‖z‖ + ‖w‖ + 2) * (a + 1) := by
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0, Complex.norm_ofNat]
    nlinarith [norm_nonneg z, norm_nonneg w]
  have h5 : (cw * (1 + a)) ^ 2 * (cz * (1 + a)) ^ 2 ≤ ‖(w + (a : ℂ)) ^ 2 * (z + (a : ℂ)) ^ 2‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hw2 a ha) 2) (pow_le_pow_left₀ (by positivity) (hz2 a ha) 2) (by positivity) (by positivity)
  have h6 : 0 < (cw * (1 + a)) ^ 2 * (cz * (1 + a)) ^ 2 := by positivity
  rw [h3, norm_div, norm_mul]
  calc ‖z - w‖ * ‖z + w + 2 * (a : ℂ)‖ / ‖(w + (a : ℂ)) ^ 2 * (z + (a : ℂ)) ^ 2‖
      ≤ ‖z - w‖ * ((‖z‖ + ‖w‖ + 2) * (a + 1)) / ((cw * (1 + a)) ^ 2 * (cz * (1 + a)) ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)) h6 h5
    _ = _ := by
      have : a + 1 ≠ 0 := by linarith
      rw [show 1 + a = a + 1 by ring]; field_simp

end Abel

/-! ### The kernels of Eq. (3.6) -/

section Stieltjes

variable {N : ℝ → ℝ} {b₀ C₁ : ℝ}

/-- The kernel of Eq. (3.6): `z²/(a² (a + z))`. -/
noncomputable def sker (z : ℂ) (a : ℝ) : ℂ := z ^ 2 / ((a : ℂ) ^ 2 * ((a : ℂ) + z))

/-- Its derivative with respect to `z`: `1/a² - 1/(z + a)²`. -/
noncomputable def sder (z : ℂ) (a : ℝ) : ℂ := ((0 + (a : ℂ)) ^ 2)⁻¹ - ((z + (a : ℂ)) ^ 2)⁻¹

lemma hasDerivAt_sker {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z + (a : ℂ) ≠ 0) : HasDerivAt (fun z => sker z a) (sder z a) z := by
  unfold sker sder
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  generalize (a : ℂ) = c at *
  have hz' : c + z ≠ 0 := by rwa [add_comm]
  have h1 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have h2 : HasDerivAt (fun z : ℂ => c + z) 1 z := by simpa using (hasDerivAt_id z).const_add c
  have h3 : HasDerivAt (fun z : ℂ => c ^ 2 * (c + z)) (c ^ 2 * 1) z := h2.const_mul (c ^ 2)
  have h4 : HasDerivAt (fun z : ℂ => z ^ 2 / (c ^ 2 * (c + z))) ((2 * z * (c ^ 2 * (c + z)) - z ^ 2 * (c ^ 2 * 1)) / (c ^ 2 * (c + z)) ^ 2) z :=
    h1.fun_div h3 (mul_ne_zero (pow_ne_zero 2 ha0) hz')
  refine h4.congr_deriv ?_
  rw [zero_add, add_comm z c]
  field_simp
  ring

lemma zero_mem_cutPlane (hb : 0 < b₀) : (0 : ℂ) ∈ cutPlane (-b₀) := Or.inr (by rw [Complex.zero_re]; linarith)

lemma continuousOn_sker (hb : 0 < b₀) {z : ℂ} (hz : ∀ a : ℝ, b₀ ≤ a → z + (a : ℂ) ≠ 0) : ContinuousOn (sker z) (Ioi b₀) := by
  have h1 : Continuous fun a : ℝ => (a : ℂ) ^ 2 * ((a : ℂ) + z) := by fun_prop
  have h2 : ∀ a ∈ Ioi b₀, (a : ℂ) ^ 2 * ((a : ℂ) + z) ≠ 0 := fun a ha => by
    have ha' : b₀ < a := ha
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (hb.trans ha').ne'
    have h1 := hz a ha'.le
    rw [add_comm] at h1
    exact mul_ne_zero (pow_ne_zero 2 ha0) h1
  have h3 : ContinuousOn (fun a : ℝ => z ^ 2 * ((a : ℂ) ^ 2 * ((a : ℂ) + z))⁻¹) (Ioi b₀) := continuousOn_const.mul (h1.continuousOn.inv₀ h2)
  exact h3.congr fun a _ => by rw [sker, div_eq_mul_inv]

/-- The kernel of the Stieltjes integral: `1/(a² (a + z))`. -/
noncomputable def sk (z : ℂ) (a : ℝ) : ℂ := ((a : ℂ) ^ 2 * ((a : ℂ) + z))⁻¹

lemma sker_eq (z : ℂ) (a : ℝ) : sker z a = z ^ 2 * sk z a := by rw [sker, sk, div_eq_mul_inv]

/-- The kernel decreases like `a^(-3)`. -/
lemma norm_sk_le (hb : 0 < b₀) {z : ℂ} {cz : ℝ} (hcz : 0 < cz) (hz2 : ∀ a : ℝ, b₀ ≤ a → cz * (1 + a) ≤ ‖z + (a : ℂ)‖) {a : ℝ} (ha : b₀ ≤ a) :
    ‖sk z a‖ ≤ 1 / ((b₀ / (1 + b₀)) ^ 2 * cz) * ((a + 1) ^ 3)⁻¹ := by
  have ha0 : 0 < a := hb.trans_le ha
  have ha1 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 + b₀ := by linarith
  have h1 : b₀ / (1 + b₀) * (1 + a) ≤ a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb1]; nlinarith
  have h2 : (b₀ / (1 + b₀) * (1 + a)) ^ 2 * (cz * (1 + a)) ≤ ‖(a : ℂ) ^ 2 * ((a : ℂ) + z)‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, add_comm (a : ℂ)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) (hz2 a ha) (by positivity) (by positivity)
  have h3 : 0 < (b₀ / (1 + b₀) * (1 + a)) ^ 2 * (cz * (1 + a)) := by positivity
  rw [sk, norm_inv]
  refine (inv_anti₀ h3 h2).trans (le_of_eq ?_)
  rw [show 1 + a = a + 1 by ring]; field_simp

variable {α : Type*} {l : Filter α} {V : α → ℝ} {Z : α → ℂ → ℂ} {Φ : ℂ → ℂ}

end Stieltjes

end FreeEnergy
