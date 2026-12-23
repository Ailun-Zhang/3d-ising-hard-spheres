import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import CriticalDroplets.SpectralDeterminant

/-!
# From real zeros to an analytic free energy

Partition functions `Z n` that are entire, real on the real axis, and have only real zeros are given for systems with the
volumes `V n`. Where does the free energy per volume, the limit of `-(1/V n) log Z n`, exist, and where is it analytic?

* `limit_exists`: on a domain on which the `Z n` have no zeros and are at most `exp (C V n)` it is enough that
  `(1/V n) log |Z n|` converges at the real points near one real point. (Inequality of Borel and Carathéodory, theorem of Vitali.)
* `limit_of_leeYang`: if the `Z n` have the Lee–Yang property, the free energy `Φ` exists in the cut plane, `Im Φ' ≥ 0` in the
  upper half-plane, and `Im Φ' > 0` there unless `Φ` is affine.
* `exp_eq_max_norm`: the largest of the numbers `|μ n|` from the power sums `∑ (μ n)^k`, because the poles of the generating function (3.11) cannot cancel (`powerSum_growth`).
  `unique_of_powerSum_tendsto_one`: power sums that tend to one belong to one number that is equal to one and to numbers in the open unit disc.
* `energy_two_dim`: the application in two dimensions at one coupling.
* `consistent_two_dim`: an example that satisfies the hypotheses of `energy_two_dim`.  `sign_needed`: real zeros alone are not enough, the second statement of Theorem 1 is needed.

The Lee–Yang property is used in the form `|f(z)| ≤ |f(z + i s)|` for `Im z > 0`, `s ≥ 0` (structure `LeeYang`). It is equivalent to
real zeros together with `Im (f'/f) ≤ 0` for `Im z > 0` (`LeeYang.iff_zeros`), and it is preserved under pointwise limits
(`LeeYang.of_tendsto`), so that the theorem of Hurwitz is not needed.

| symbol | meaning |
|---|---|
| `cutPlane a` | the plane without `(-∞, a]` |
| `discAndHalfPlanes ρ` | the union of the disc of radius `ρ` and the half-planes `Im z ≠ 0` |
| `DiscMap U x₀` | a conformal map of the unit disc onto `U` with explicit inverse that maps the diameter to real points |
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

namespace FreeEnergy

section Vitali

/-- Uniformly bounded analytic functions that tend to zero on a short interval `(0, δ)` tend to zero
uniformly on every smaller disc: all Taylor coefficients at `0` tend to zero. -/
lemma tendsto_zero_of_real {ι : Type*} {φ : Filter ι} {f : ι → ℂ → ℂ} {r C δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 r)) (hC : ∀ n, ∀ z ∈ ball (0 : ℂ) r, ‖f n z‖ ≤ C)
    (hlim : ∀ t : ℝ, 0 < t → t < δ → Tendsto (fun n => f n (t : ℂ)) φ (𝓝 0)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < r) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in φ, ∀ z ∈ closedBall (0 : ℂ) s, ‖f n z‖ ≤ ε := by
  obtain ⟨ρ, h1, h2⟩ := exists_between hs
  have hρ : 0 < ρ := hs0.trans_lt h1
  have hr : 0 < r := hρ.trans h2
  set a : ι → ℕ → ℂ := fun n m => iteratedDeriv m (f n) 0 / m.factorial with ha
  have hsum : ∀ n, ∀ z ∈ ball (0 : ℂ) r, HasSum (fun m => a n m * z ^ m) (f n z) := by
    intro n z hz
    refine (Complex.hasSum_taylorSeries_on_ball (hf n) hz).congr_fun fun m => ?_
    rw [ha, smul_eq_mul, smul_eq_mul, sub_zero]; ring
  -- Cauchy's estimate
  have hbd : ∀ n m, ‖a n m‖ ≤ C / ρ ^ m := by
    intro n m
    have h3 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := f n) m hρ
      ((hf n).diffContOnCl_ball (closedBall_subset_ball h2)) fun z hz =>
        hC n z (closedBall_subset_ball h2 (sphere_subset_closedBall hz))
    have h4 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [ha, norm_div, Complex.norm_natCast, div_le_iff₀ h4]
    calc ‖iteratedDeriv m (f n) 0‖ ≤ m.factorial * C / ρ ^ m := h3
      _ = C / ρ ^ m * m.factorial := by ring
  -- every coefficient tends to zero
  have hcoef : ∀ m, Tendsto (fun n => a n m) φ (𝓝 0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hι : Nonempty ι
      swap
      · have : φ = ⊥ := by
          have : IsEmpty ι := not_nonempty_iff.1 hι
          exact φ.filter_eq_bot_of_isEmpty
        rw [this]; exact tendsto_bot
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC hι.some 0 (mem_ball_self hr))
      -- the estimate at a point `t`
      have key : ∀ t : ℝ, 0 < t → t ≤ ρ / 2 → ∀ n, ‖a n m‖ ≤
          (‖f n (t : ℂ)‖ + ∑ k ∈ Finset.range m, ‖a n k‖ * t ^ k) / t ^ m + 2 * C / ρ ^ (m + 1) * t := by
        intro t ht0 ht n
        have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        have h3 := hsum n (t : ℂ) (mem_ball_zero_iff.2 (by rw [htn]; linarith))
        have h4 := h3.summable.sum_add_tsum_nat_add (m + 1)
        rw [h3.tsum_eq, Finset.sum_range_succ] at h4
        -- the tail
        have hq0 : 0 ≤ t / ρ := by positivity
        have hq : t / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ]; linarith
        have h5 : ‖∑' k, a n (k + (m + 1)) * (t : ℂ) ^ (k + (m + 1))‖ ≤ 2 * C * (t / ρ) ^ (m + 1) := by
          have h6 : HasSum (fun k : ℕ => C * (t / ρ) ^ (m + 1) * (1 / 2 : ℝ) ^ k)
              (C * (t / ρ) ^ (m + 1) * 2) := by
            have := hasSum_geometric_two.mul_left (C * (t / ρ) ^ (m + 1))
            exact this
          refine (tsum_of_norm_bounded h6 fun k => ?_).trans (le_of_eq (by ring))
          rw [norm_mul, norm_pow, htn]
          calc ‖a n (k + (m + 1))‖ * t ^ (k + (m + 1)) ≤ C / ρ ^ (k + (m + 1)) * t ^ (k + (m + 1)) := by
                gcongr; exact hbd n _
            _ = C * (t / ρ) ^ (m + 1) * (t / ρ) ^ k := by rw [div_pow, div_pow]; field_simp; ring
            _ ≤ C * (t / ρ) ^ (m + 1) * (1 / 2) ^ k := by gcongr
        have h6 : a n m * (t : ℂ) ^ m = f n (t : ℂ) - ∑ k ∈ Finset.range m, a n k * (t : ℂ) ^ k -
            ∑' k, a n (k + (m + 1)) * (t : ℂ) ^ (k + (m + 1)) := by rw [← h4]; ring
        have h7 : ‖a n m‖ * t ^ m ≤ ‖f n (t : ℂ)‖ + ∑ k ∈ Finset.range m, ‖a n k‖ * t ^ k +
            2 * C * (t / ρ) ^ (m + 1) := by
          have h8 : ‖a n m * (t : ℂ) ^ m‖ = ‖a n m‖ * t ^ m := by rw [norm_mul, norm_pow, htn]
          rw [← h8, h6]
          refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) h5)
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
          rw [norm_mul, norm_pow, htn]
        have htm : 0 < t ^ m := by positivity
        have h9 : ‖a n m‖ ≤ (‖f n (t : ℂ)‖ + ∑ k ∈ Finset.range m, ‖a n k‖ * t ^ k +
            2 * C * (t / ρ) ^ (m + 1)) / t ^ m := by rwa [le_div_iff₀ htm]
        refine h9.trans (le_of_eq ?_)
        rw [add_div]
        congr 1
        rw [div_pow, pow_succ t]; field_simp
      rw [Metric.tendsto_nhds]
      intro η hη
      -- choose `t`
      set t : ℝ := min (min (ρ / 2) (δ / 2)) (η / 4 / (2 * C / ρ ^ (m + 1) + 1)) with ht
      have hB : 0 ≤ 2 * C / ρ ^ (m + 1) := by positivity
      have ht0 : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have ht1 : 2 * C / ρ ^ (m + 1) * t ≤ η / 4 := by
        have h3 : t ≤ η / 4 / (2 * C / ρ ^ (m + 1) + 1) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at h3
        nlinarith
      have htr : t < δ := by
        have : t ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      have h3 : Tendsto (fun n => (‖f n (t : ℂ)‖ + ∑ k ∈ Finset.range m, ‖a n k‖ * t ^ k) / t ^ m) φ
          (𝓝 0) := by
        have h4 : Tendsto (fun n => ∑ k ∈ Finset.range m, ‖a n k‖ * t ^ k) φ
            (𝓝 (∑ k ∈ Finset.range m, 0 * t ^ k)) :=
          tendsto_finsetSum _ fun k hk => by
            have := (ih k (Finset.mem_range.1 hk)).norm
            rw [norm_zero] at this
            exact this.mul_const _
        have h5 := (((hlim t ht0 htr).norm).add h4).div_const (t ^ m)
        simpa using h5
      filter_upwards [h3.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity))] with n hn
      rw [dist_zero_right]
      calc ‖a n m‖ ≤ _ := key t ht0 ((min_le_left _ _).trans (min_le_left _ _)) n
        _ < η := by linarith
  -- the sum of the moduli tends to zero
  by_cases hι : Nonempty ι
  swap
  · have : φ = ⊥ := by
      have : IsEmpty ι := not_nonempty_iff.1 hι
      exact φ.filter_eq_bot_of_isEmpty
    rw [this]; exact eventually_bot
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC hι.some 0 (mem_ball_self hr))
  have hq : s / ρ < 1 := (div_lt_one hρ).2 h1
  have hq0 : 0 ≤ s / ρ := by positivity
  have hgeo : Summable fun m : ℕ => C * (s / ρ) ^ m := (summable_geometric_of_lt_one hq0 hq).mul_left C
  have hterm : ∀ n m, ‖a n m‖ * s ^ m ≤ C * (s / ρ) ^ m := fun n m => by
    calc ‖a n m‖ * s ^ m ≤ C / ρ ^ m * s ^ m := by gcongr; exact hbd n m
      _ = C * (s / ρ) ^ m := by rw [div_pow]; ring
  have htot : Tendsto (fun n => ∑' m, ‖a n m‖ * s ^ m) φ (𝓝 (∑' _m : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hgeo (fun m => ?_) (Eventually.of_forall fun n m => ?_)
    · have := (hcoef m).norm.mul_const (s ^ m)
      rwa [norm_zero, zero_mul] at this
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hterm n m
  rw [tsum_zero] at htot
  filter_upwards [htot.eventually (gt_mem_nhds hε)] with n hn z hz
  have hz' : ‖z‖ ≤ s := mem_closedBall_zero_iff.1 hz
  have h3 := hsum n z (mem_ball_zero_iff.2 (hz'.trans_lt hs))
  have h4 : Summable fun m => ‖a n m‖ * s ^ m :=
    Summable.of_nonneg_of_le (fun m => by positivity) (hterm n) hgeo
  rw [← h3.tsum_eq]
  refine (tsum_of_norm_bounded h4.hasSum fun m => ?_).trans hn.le
  rw [norm_mul, norm_pow]
  gcongr

/-- The same with hypotheses that hold eventually along the filter. -/
lemma tendsto_zero_of_real' {ι : Type*} {φ : Filter ι} {f : ι → ℂ → ℂ} {r C δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ᶠ n in φ, DifferentiableOn ℂ (f n) (ball 0 r))
    (hC : ∀ᶠ n in φ, ∀ z ∈ ball (0 : ℂ) r, ‖f n z‖ ≤ C)
    (hlim : ∀ t : ℝ, 0 < t → t < δ → Tendsto (fun n => f n (t : ℂ)) φ (𝓝 0)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < r) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in φ, ∀ z ∈ closedBall (0 : ℂ) s, ‖f n z‖ ≤ ε := by
  classical
  set P : ι → Prop := fun n => DifferentiableOn ℂ (f n) (ball 0 r) ∧ ∀ z ∈ ball (0 : ℂ) r, ‖f n z‖ ≤ C with hP
  have hPe : ∀ᶠ n in φ, P n := hf.and hC
  set g : ι → ℂ → ℂ := fun n => if P n then f n else 0 with hg
  have hgf : ∀ᶠ n in φ, g n = f n := hPe.mono fun n hn => by rw [hg]; exact ite_eq_left hn
  have h1 := tendsto_zero_of_real (φ := φ) (f := g) (r := r) (C := max C 0) hδ (fun n => by
      by_cases hn : P n
      · rw [hg]; simp only [ite_eq_left hn]; exact hn.1
      · rw [hg]; simp only [ite_eq_right hn]; exact differentiableOn_const 0) (fun n z hz => by
      by_cases hn : P n
      · rw [hg]; simp only [ite_eq_left hn]; exact (hn.2 z hz).trans (le_max_left _ _)
      · rw [hg]; simp only [ite_eq_right hn, Pi.zero_apply, norm_zero]; exact le_max_right _ _)
    (fun t ht0 ht => (hlim t ht0 ht).congr' (hgf.mono fun n hn => by simp only [hn])) hs0 hs hε
  filter_upwards [h1, hgf] with n hn h2
  rwa [h2] at hn

/-- **Vitali's theorem** in the form needed here. The functions `f n` are analytic and bounded on every smaller
disc for `n` large enough (depending on the disc), and they converge on a short real interval `(0, δ)`. Then
they converge locally uniformly in the whole disc to an analytic function. -/
theorem vitali {ι : Type*} {φ : Filter ι} [φ.NeBot] {f : ι → ℂ → ℂ} {r δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ s < r, ∀ᶠ n in φ, DifferentiableOn ℂ (f n) (ball 0 s))
    (hC : ∀ s < r, ∃ C, ∀ᶠ n in φ, ∀ z ∈ ball (0 : ℂ) s, ‖f n z‖ ≤ C)
    (hlim : ∀ t : ℝ, 0 < t → t < δ → ∃ a, Tendsto (fun n => f n (t : ℂ)) φ (𝓝 a)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 r) ∧ TendstoLocallyUniformlyOn f F φ (ball 0 r) := by
  have hcauchy : ∀ s, 0 ≤ s → s < r → UniformCauchySeqOn f φ (closedBall (0 : ℂ) s) := by
    intro s hs0 hs
    obtain ⟨s', h1, h2⟩ := exists_between hs
    obtain ⟨C, hC'⟩ := hC s' h2
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    have h3 := tendsto_zero_of_real' (φ := φ ×ˢ φ) (f := fun p z => f p.1 z - f p.2 z) (r := s')
      (C := C + C) hδ
      (((hf s' h2).prod_mk (hf s' h2)).mono fun p hp => hp.1.sub hp.2)
      ((hC'.prod_mk hC').mono fun p hp z hz => (norm_sub_le _ _).trans (add_le_add (hp.1 z hz) (hp.2 z hz)))
      (fun t ht0 ht => by
        obtain ⟨a, ha⟩ := hlim t ht0 ht
        have := (ha.comp tendsto_fst).sub (ha.comp tendsto_snd)
        rwa [sub_self] at this) hs0 h1 (half_pos hε)
    filter_upwards [h3] with p hp z hz
    refine hεu ?_
    rw [dist_eq_norm]
    exact (hp z hz).trans_lt (half_lt_self hε)
  have hpt : ∀ z ∈ ball (0 : ℂ) r, ∃ a, Tendsto (fun n => f n z) φ (𝓝 a) := by
    intro z hz
    have h1 := (hcauchy ‖z‖ (norm_nonneg z) (mem_ball_zero_iff.1 hz)).cauchy_map
      (mem_closedBall_zero_iff.2 le_rfl)
    exact cauchy_map_iff_exists_tendsto.1 h1
  have hch : ∀ z : ℂ, ∃ a, z ∈ ball (0 : ℂ) r → Tendsto (fun n => f n z) φ (𝓝 a) := fun z => by
    by_cases hz : z ∈ ball (0 : ℂ) r
    · obtain ⟨a, ha⟩ := hpt z hz; exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose F hF using hch
  have hloc : TendstoLocallyUniformlyOn f F φ (ball 0 r) := by
    intro v hv z hz
    obtain ⟨s, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hz)
    have hs0 : 0 ≤ s := (norm_nonneg z).trans h1.le
    refine ⟨closedBall 0 s, mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)) ball_subset_closedBall), ?_⟩
    exact (hcauchy s hs0 h2).tendstoUniformlyOn_of_tendsto
      (fun y hy => hF y (closedBall_subset_ball h2 hy)) v hv
  refine ⟨F, fun z hz => ?_, hloc⟩
  obtain ⟨s, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hz)
  have h3 := (hloc.mono (ball_subset_ball h2.le)).differentiableOn (hf s h2) isOpen_ball
  exact (h3.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1))).differentiableWithinAt

end Vitali


section Disc

variable {α : Type*} {l : Filter α}

/-- The branch of `-(1/V) log h` in a disc whose value at the centre is `-(1/V) log |h(0)|`. It is defined by an
integral along two sides of a rectangle, for every function `h`. -/
noncomputable def branch (V : ℝ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((V : ℂ)⁻¹ * ((Real.log ‖h 0‖ : ℂ) + Complex.wedgeIntegral 0 z fun ζ => deriv h ζ / h ζ))

lemma branch_zero (V : ℝ) (h : ℂ → ℂ) : branch V h 0 = ((-(V⁻¹ * Real.log ‖h 0‖) : ℝ) : ℂ) := by
  rw [branch, Complex.wedgeIntegral]
  simp

lemma hasDerivAt_branch {V R : ℝ} {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 R))
    (h0 : ∀ z ∈ ball (0 : ℂ) R, h z ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    HasDerivAt (branch V h) (-((V : ℂ)⁻¹ * (deriv h z / h z))) z := by
  have h1 : DifferentiableOn ℂ (fun ζ => deriv h ζ / h ζ) (ball 0 R) :=
    (hd.deriv isOpen_ball).div hd h0
  have h2 := h1.isConservativeOn.hasDerivAt_wedgeIntegral h1.continuousOn hz
  exact ((h2.const_add _).const_mul _).neg

lemma norm_eq_exp_branch {V R : ℝ} (hV : V ≠ 0) {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 R))
    (h0 : ∀ z ∈ ball (0 : ℂ) R, h z ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    h z = h 0 / ‖h 0‖ * Complex.exp (-(V * branch V h z)) := by
  have hR : 0 < R := (norm_nonneg z).trans_lt (mem_ball_zero_iff.1 hz)
  have hVc : (V : ℂ) ≠ 0 := by exact_mod_cast hV
  have h00 : h 0 ≠ 0 := h0 0 (mem_ball_self hR)
  have h1 : ∀ x ∈ ball (0 : ℂ) R, HasDerivAt (fun x => h x * Complex.exp (V * branch V h x)) 0 x := by
    intro x hx
    have h2 := (hd.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    have h3 := ((hasDerivAt_branch (V := V) hd h0 hx).const_mul (V : ℂ)).cexp
    have h4 := h2.mul h3
    refine h4.congr_deriv ?_
    have := h0 x hx
    field_simp
    ring
  have h2 := (convex_ball (0 : ℂ) R).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (f := fun x => h x * Complex.exp (V * branch V h x))
    (fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [fderivWithin_of_isOpen isOpen_ball hx]
      ext; simp [(h1 x hx).hasFDerivAt.fderiv]) hz (mem_ball_self hR)
  beta_reduce at h2
  have h5 : Complex.exp (V * branch V h 0) = ((‖h 0‖ : ℝ) : ℂ)⁻¹ := by
    rw [branch_zero, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_inv]
    congr 1
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hV, one_mul, Real.exp_neg, Real.exp_log (norm_pos_iff.2 h00)]
  rw [h5] at h2
  rw [div_eq_mul_inv, ← h2, Complex.exp_neg]
  field_simp

lemma log_norm_eq {V R : ℝ} (hV : 0 < V) {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 R))
    (h0 : ∀ z ∈ ball (0 : ℂ) R, h z ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    V⁻¹ * Real.log ‖h z‖ = -(branch V h z).re := by
  have hR : 0 < R := (norm_nonneg z).trans_lt (mem_ball_zero_iff.1 hz)
  have h00 : ‖h 0‖ ≠ 0 := norm_ne_zero_iff.2 (h0 0 (mem_ball_self hR))
  have h1 := norm_eq_exp_branch hV.ne' hd h0 hz
  have h2 : ‖h z‖ = Real.exp (-(V * (branch V h z).re)) := by
    rw [h1, norm_mul, norm_div, Complex.norm_real, norm_norm, div_self h00, one_mul, Complex.norm_exp,
      Complex.neg_re, Complex.re_ofReal_mul]
  rw [h2, Real.log_exp]
  field_simp

/-- The derivative of a function that is real on a real interval is real there. -/
lemma im_deriv_eq_zero {h : ℂ → ℂ} {R t : ℝ} (hd : DifferentiableAt ℂ h t) (ht : |t| < R)
    (hr : ∀ s : ℝ, |s| < R → (h s).im = 0) : (deriv h t).im = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => h s) (deriv h t) t := hd.hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun s : ℝ => (h s).im) (deriv h t).im t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1)
  have h3 : HasDerivAt (fun s : ℝ => (h s).im) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds ht)] with s hs
    exact hr s hs
  exact h2.unique h3

lemma im_branch_eq_zero {V R : ℝ} {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 R))
    (h0 : ∀ z ∈ ball (0 : ℂ) R, h z ≠ 0) (hr : ∀ s : ℝ, |s| < R → (h s).im = 0) {t : ℝ} (ht : |t| < R) :
    (branch V h t).im = 0 := by
  have hmem : ∀ s : ℝ, |s| < R → (s : ℂ) ∈ ball (0 : ℂ) R := fun s hs => by
    rw [mem_ball_zero_iff, Complex.norm_real]; exact hs
  have hR : 0 < R := (abs_nonneg t).trans_lt ht
  have h1 : ∀ s ∈ Ioo (-R) R, HasDerivAt (fun s : ℝ => (branch V h s).im) 0 s := by
    intro s hs
    have hs' : |s| < R := abs_lt.2 hs
    have h2 := (hasDerivAt_branch (V := V) hd h0 (hmem s hs')).comp_ofReal
    have h3 : HasDerivAt (fun s : ℝ => (branch V h s).im) (-((V : ℂ)⁻¹ * (deriv h s / h s))).im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h2
    refine h3.congr_deriv ?_
    have h4 := im_deriv_eq_zero (hd.differentiableAt (isOpen_ball.mem_nhds (hmem s hs'))) hs' hr
    have h5 := hr s hs'
    obtain ⟨a, ha⟩ : ∃ a : ℝ, deriv h s = a := ⟨_, Complex.ext rfl (by simpa using h4)⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, h s = b := ⟨_, Complex.ext rfl (by simpa using h5)⟩
    rw [ha, hb, ← Complex.ofReal_inv, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      Complex.ofReal_im]
  have h2 := (convex_Ioo (-R) R).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun s : ℝ => (branch V h s).im)
    (fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [fderivWithin_of_isOpen isOpen_Ioo hx]
      ext; simp [(h1 x hx).hasFDerivAt.fderiv]) (abs_lt.1 ht) (show (0 : ℝ) ∈ Ioo (-R) R from ⟨by linarith, hR⟩)
  beta_reduce at h2
  rw [h2, Complex.ofReal_zero, branch_zero, Complex.ofReal_im]

/-- **Free energies in the unit disc.** `h n` are partition functions and `V n` the volumes. In every smaller disc
the functions are analytic, without zeros, and at most `exp (C V)` for large `n`; they are real on the real axis;
and `(1/V) log |h|` converges on a short real interval `[0, δ)`. Then `-(1/V) log h` converges locally uniformly
in the whole disc. (Inequality of Borel and Carathéodory, theorem of Vitali.) -/
theorem disc_limit [l.NeBot] {V : α → ℝ} {h : α → ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : ∀ᶠ n in l, 0 < V n)
    (hh : ∀ R < 1, ∀ᶠ n in l, DifferentiableOn ℂ (h n) (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R, h n z ≠ 0)
    (hb : ∀ R < 1, ∃ C, ∀ᶠ n in l, ∀ z ∈ ball (0 : ℂ) R, ‖h n z‖ ≤ Real.exp (C * V n))
    (hr : ∀ᶠ n in l, ∀ t : ℝ, |t| < 1 → (h n t).im = 0)
    (hlim : ∀ t : ℝ, 0 ≤ t → t < δ → ∃ a, Tendsto (fun n => (V n)⁻¹ * Real.log ‖h n t‖) l (𝓝 a)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun n => branch (V n) (h n)) F l (ball 0 1) := by
  refine vitali hδ (fun s hs => ?_) (fun s hs => ?_) fun t ht0 ht => ?_
  · filter_upwards [hh s hs] with n hn z hz
    exact (hasDerivAt_branch hn.1 hn.2 hz).differentiableAt.differentiableWithinAt
  · -- the inequality of Borel and Carathéodory
    obtain ⟨s', h1, h2⟩ := exists_between (max_lt hs zero_lt_one)
    have hs1 : s < s' := (le_max_left _ _).trans_lt h1
    have hs0 : 0 < s' := (le_max_right _ _).trans_lt h1
    obtain ⟨C, hC⟩ := hb s' h2
    obtain ⟨a, ha⟩ := hlim 0 le_rfl hδ
    have ha' := ha.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖))
    set M : ℝ := max C 1 with hM
    have hM0 : 0 < M := lt_max_of_lt_right one_pos
    refine ⟨2 * M * s' / (s' - s) + (‖a‖ + 1) * (s' + s') / (s' - s), ?_⟩
    filter_upwards [hh s' h2, hC, hV, ha'] with n hn hCn hVn han z hz
    have hz1 : ‖z‖ < s := mem_ball_zero_iff.1 hz
    have hz' : z ∈ ball (0 : ℂ) s' := ball_subset_ball hs1.le hz
    have h3 : MapsTo (fun z => -branch (V n) (h n) z) (ball 0 s') {z | z.re ≤ M} := by
      intro x hx
      have h4 := log_norm_eq hVn hn.1 hn.2 hx
      have h5 : Real.log ‖h n x‖ ≤ C * V n := by
        rw [Real.log_le_iff_le_exp (norm_pos_iff.2 (hn.2 x hx))]; exact hCn x hx
      change (-branch (V n) (h n) x).re ≤ M
      rw [Complex.neg_re, ← h4]
      calc (V n)⁻¹ * Real.log ‖h n x‖ ≤ (V n)⁻¹ * (C * V n) := by gcongr
        _ = C := by field_simp
        _ ≤ M := le_max_left _ _
    have h4 : DifferentiableOn ℂ (fun z => -branch (V n) (h n) z) (ball 0 s') := fun x hx =>
      (hasDerivAt_branch hn.1 hn.2 hx).differentiableAt.neg.differentiableWithinAt
    have h5 := Complex.borelCaratheodory hM0 h4 h3 hs0 hz'
    rw [norm_neg, norm_neg] at h5
    have h6 : ‖branch (V n) (h n) 0‖ ≤ ‖a‖ + 1 := by
      rw [branch_zero, Complex.norm_real, norm_neg]
      simpa using han.le
    refine h5.trans ?_
    have h7 : 0 < s' - s := sub_pos.2 hs1
    have h8 : ‖z‖ ≤ s' := (hz1.trans hs1).le
    gcongr
  · obtain ⟨R, h1, h2⟩ := exists_between (ht.trans_le hδ1)
    obtain ⟨a, ha⟩ := hlim t ht0.le ht
    refine ⟨((-a : ℝ) : ℂ), ?_⟩
    have h3 := (Complex.continuous_ofReal.tendsto _).comp ha.neg
    refine h3.congr' ?_
    have htR : |t| < R := by rwa [abs_of_pos ht0]
    filter_upwards [hh R h2, hV, hr] with n hn hVn hrn
    have h4 : (t : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real]; exact htR
    have h5 := log_norm_eq hVn hn.1 hn.2 h4
    have h6 := im_branch_eq_zero (V := V n) hn.1 hn.2 (fun s hs => hrn s (hs.trans h2)) htR
    apply Complex.ext
    · simp [h5]
    · rw [h6]; simp

end Disc


section Transfer

variable {α : Type*} {l : Filter α}

/-- A conformal map of the unit disc onto an open set `U` that maps `0` to the real point `x₀` and the real
diameter of the disc onto the real points of `U`, together with its inverse. -/
structure DiscMap (U : Set ℂ) (x₀ : ℝ) where
  /-- the map -/
  ψ : ℂ → ℂ
  /-- the inverse map -/
  w : ℂ → ℂ
  isOpen : IsOpen U
  ψ_diff : DifferentiableOn ℂ ψ (ball 0 1)
  ψ_maps : MapsTo ψ (ball 0 1) U
  w_diff : DifferentiableOn ℂ w U
  w_maps : MapsTo w U (ball 0 1)
  ψ_w : ∀ z ∈ U, ψ (w z) = z
  ψ_zero : ψ 0 = x₀
  w_center : w x₀ = 0
  ψ_real : ∀ t : ℝ, |t| < 1 → (ψ t).im = 0
  w_real : ∀ x : ℝ, (x : ℂ) ∈ U → (w x).im = 0

/-- **Existence of the free energy.** Let `U` be a domain with a map `DiscMap U x₀`. Let `Z n` be partition
functions and `V n` the volumes. Suppose that on every compact subset of `U`, for `n` large enough, the functions
`Z n` are analytic, have no zeros, and are at most `exp (C V n)`. Suppose that they are real at real points and that
`(1/V n) log |Z n|` converges at the real points near `x₀`. Then there is an analytic function `Φ` on `U`, real at real
points, such that `-(1/V) log |Z n| → Re Φ` and `-(1/V) (Z n)'/(Z n) → Φ'` in the whole of `U`. There are branches `L n`
of `-(1/V) log Z n` that converge to `Φ` locally uniformly in `U`. -/
theorem limit_exists [l.NeBot] {U : Set ℂ} {x₀ : ℝ} (m : DiscMap U x₀) {V : α → ℝ} {Z : α → ℂ → ℂ}
    (hV : ∀ᶠ n in l, 0 < V n)
    (hZ : ∀ K ⊆ U, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K, DifferentiableAt ℂ (Z n) z ∧ Z n z ≠ 0)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ C, ∀ᶠ n in l, ∀ z ∈ K, ‖Z n z‖ ≤ Real.exp (C * V n))
    (hr : ∀ᶠ n in l, ∀ x : ℝ, (x : ℂ) ∈ U → (Z n x).im = 0)
    {ε : ℝ} (hε : 0 < ε) (hlim : ∀ x : ℝ, |x - x₀| < ε → (x : ℂ) ∈ U →
      ∃ a, Tendsto (fun n => (V n)⁻¹ * Real.log ‖Z n x‖) l (𝓝 a)) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ U ∧ (∀ x : ℝ, (x : ℂ) ∈ U → (Φ x).im = 0) ∧
      (∀ z ∈ U, Tendsto (fun n => (V n)⁻¹ * Real.log ‖Z n z‖) l (𝓝 (-(Φ z).re))) ∧
      (∀ z ∈ U, Tendsto (fun n => -((V n : ℂ)⁻¹ * (deriv (Z n) z / Z n z))) l (𝓝 (deriv Φ z))) ∧
      ∃ L : α → ℂ → ℂ, TendstoLocallyUniformlyOn L Φ l U ∧
        ∀ K ⊆ U, IsCompact K → ∀ᶠ n in l, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ K,
          DifferentiableAt ℂ (L n) z ∧ Z n z = c * Complex.exp (-(V n * L n z)) := by
  have hUo := m.isOpen
  -- the images of closed discs are compact
  have hcpt : ∀ R < 1, IsCompact (m.ψ '' closedBall 0 R) ∧ m.ψ '' closedBall 0 R ⊆ U := by
    intro R hR
    have h1 : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR
    exact ⟨(isCompact_closedBall 0 R).image_of_continuousOn (m.ψ_diff.continuousOn.mono h1),
      (image_mono h1).trans m.ψ_maps.image_subset⟩
  set h : α → ℂ → ℂ := fun n => Z n ∘ m.ψ with hh
  have hψat : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ m.ψ z := fun z hz =>
    m.ψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have h1 : ∀ R < 1, ∀ᶠ n in l, DifferentiableOn ℂ (h n) (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R, h n z ≠ 0 := by
    intro R hR
    filter_upwards [hZ _ (hcpt R hR).2 (hcpt R hR).1] with n hn
    refine ⟨fun z hz => ?_, fun z hz => (hn _ (mem_image_of_mem _ (ball_subset_closedBall hz))).2⟩
    exact ((hn _ (mem_image_of_mem _ (ball_subset_closedBall hz))).1.comp z
      (hψat z (ball_subset_ball hR.le hz))).differentiableWithinAt
  have h2 : ∀ R < 1, ∃ C, ∀ᶠ n in l, ∀ z ∈ ball (0 : ℂ) R, ‖h n z‖ ≤ Real.exp (C * V n) := by
    intro R hR
    obtain ⟨C, hC⟩ := hb _ (hcpt R hR).2 (hcpt R hR).1
    exact ⟨C, hC.mono fun n hn z hz => hn _ (mem_image_of_mem _ (ball_subset_closedBall hz))⟩
  have hmem : ∀ t : ℝ, |t| < 1 → (t : ℂ) ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff, Complex.norm_real]; exact ht
  have hreal : ∀ t : ℝ, |t| < 1 → m.ψ t = (((m.ψ t).re : ℝ) : ℂ) := fun t ht =>
    Complex.ext rfl (by simpa using m.ψ_real t ht)
  have h3 : ∀ᶠ n in l, ∀ t : ℝ, |t| < 1 → (h n t).im = 0 := by
    filter_upwards [hr] with n hn t ht
    have h4 := hn (m.ψ t).re (by rw [← hreal t ht]; exact m.ψ_maps (hmem t ht))
    rwa [← hreal t ht] at h4
  -- the interval on which the functions converge
  obtain ⟨δ, hδ, hδ1, h4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : ℝ, 0 ≤ t → t < δ →
      ∃ a, Tendsto (fun n => (V n)⁻¹ * Real.log ‖h n t‖) l (𝓝 a) := by
    have h5 : Tendsto (fun t : ℝ => (m.ψ t).re) (𝓝 0) (𝓝 x₀) := by
      have h6 : ContinuousAt (fun t : ℝ => (m.ψ t).re) 0 := by
        refine Complex.continuous_re.continuousAt.comp ?_
        refine ContinuousAt.comp (f := fun t : ℝ => (t : ℂ)) (g := m.ψ) ?_ Complex.continuous_ofReal.continuousAt
        rw [Complex.ofReal_zero]
        exact (hψat 0 (mem_ball_self one_pos)).continuousAt
      have h7 : (m.ψ ((0 : ℝ) : ℂ)).re = x₀ := by rw [Complex.ofReal_zero, m.ψ_zero, Complex.ofReal_re]
      have h8 := h6.tendsto
      rwa [h7] at h8
    obtain ⟨δ, hδ, h6⟩ := Metric.tendsto_nhds_nhds.1 h5 ε hε
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun t ht0 ht => ?_⟩
    have ht1 : |t| < 1 := by rw [abs_of_nonneg ht0]; exact ht.trans_le (min_le_right _ _)
    have h7 := h6 (x := t) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at h7
    obtain ⟨a, ha⟩ := hlim _ h7 (by rw [← hreal t ht1]; exact m.ψ_maps (hmem t ht1))
    refine ⟨a, ?_⟩
    rw [← hreal t ht1] at ha
    exact ha
  obtain ⟨F, hF, hloc⟩ := disc_limit hδ hδ1 hV h1 h2 h3 h4
  set L : α → ℂ → ℂ := fun n z => branch (V n) (h n) (m.w z) with hL
  have hLloc : TendstoLocallyUniformlyOn L (F ∘ m.w) l U := hloc.comp m.w m.w_maps m.w_diff.continuousOn
  have hhw : ∀ n, ∀ z ∈ U, h n (m.w z) = Z n z := fun n z hz => by
    rw [hh]; exact congrArg (Z n) (m.ψ_w z hz)
  have hwat : ∀ z ∈ U, DifferentiableAt ℂ m.w z := fun z hz => m.w_diff.differentiableAt (hUo.mem_nhds hz)
  -- a radius for every compact set
  have hrad : ∀ K ⊆ U, IsCompact K → ∃ R < 1, ∀ z ∈ K, m.w z ∈ ball (0 : ℂ) R := by
    intro K hKU hK
    have h5 : IsCompact (m.w '' K) := hK.image_of_continuousOn (m.w_diff.continuousOn.mono hKU)
    obtain ⟨R, h6, h7⟩ := exists_lt_subset_ball h5.isClosed ((image_mono hKU).trans m.w_maps.image_subset)
    exact ⟨R, h6, fun z hz => h7 (mem_image_of_mem _ hz)⟩
  have hderiv : ∀ n, ∀ R < 1, (DifferentiableOn ℂ (h n) (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R, h n z ≠ 0) →
      (∀ z ∈ m.ψ '' closedBall 0 R, DifferentiableAt ℂ (Z n) z ∧ Z n z ≠ 0) →
      ∀ z ∈ U, m.w z ∈ ball (0 : ℂ) R → HasDerivAt (L n) (-((V n : ℂ)⁻¹ * (deriv (Z n) z / Z n z))) z := by
    intro n R hR hn hn' z hz hzR
    have h5 := (hasDerivAt_branch (V := V n) hn.1 hn.2 hzR).comp z (hwat z hz).hasDerivAt
    refine h5.congr_deriv ?_
    have h6 : HasDerivAt (h n) (deriv (Z n) z * deriv m.ψ (m.w z)) (m.w z) := by
      have h7 := (hn' _ (mem_image_of_mem _ (ball_subset_closedBall hzR))).1.hasDerivAt.comp (m.w z)
        (hψat _ (m.w_maps hz)).hasDerivAt
      rwa [m.ψ_w z hz] at h7
    have h8 : deriv m.ψ (m.w z) * deriv m.w z = 1 := by
      have h9 := (hψat _ (m.w_maps hz)).hasDerivAt.comp z (hwat z hz).hasDerivAt
      have h10 : HasDerivAt (m.ψ ∘ m.w) 1 z := by
        refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
        filter_upwards [hUo.mem_nhds hz] with x hx
        exact m.ψ_w x hx
      exact h9.unique h10
    rw [h6.deriv, hhw n z hz]
    calc -((V n : ℂ)⁻¹ * (deriv (Z n) z * deriv m.ψ (m.w z) / Z n z)) * deriv m.w z
        = -((V n : ℂ)⁻¹ * (deriv (Z n) z / Z n z)) * (deriv m.ψ (m.w z) * deriv m.w z) := by ring
      _ = _ := by rw [h8, mul_one]
  have hZR : ∀ R < 1, ∀ᶠ n in l, ∀ z ∈ m.ψ '' closedBall 0 R, DifferentiableAt ℂ (Z n) z ∧ Z n z ≠ 0 :=
    fun R hR => hZ _ (hcpt R hR).2 (hcpt R hR).1
  refine ⟨F ∘ m.w, hF.comp m.w_diff m.w_maps, fun x hx => ?_, fun z hz => ?_, fun z hz => ?_, L, hLloc, ?_⟩
  · -- the limit is real at real points
    have h5 : Tendsto (fun n => (L n x).im) l (𝓝 ((F ∘ m.w) x).im) :=
      (Complex.continuous_im.tendsto _).comp (hLloc.tendsto_at hx)
    refine tendsto_nhds_unique (h5.congr' ?_) tendsto_const_nhds
    obtain ⟨R, h6, h7⟩ := exists_between (mem_ball_zero_iff.1 (m.w_maps hx))
    have h8 : m.w x = (((m.w x).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using m.w_real x hx)
    filter_upwards [h1 R h7, h3] with n hn hn3
    rw [hL]
    beta_reduce
    rw [h8]
    refine im_branch_eq_zero hn.1 hn.2 (fun s hs => hn3 s (hs.trans h7)) ?_
    rwa [h8, Complex.norm_real] at h6
  · obtain ⟨R, h6, h7⟩ := exists_between (mem_ball_zero_iff.1 (m.w_maps hz))
    have h5 : Tendsto (fun n => -(L n z).re) l (𝓝 (-((F ∘ m.w) z).re)) :=
      ((Complex.continuous_re.tendsto _).comp (hLloc.tendsto_at hz)).neg
    refine h5.congr' ?_
    filter_upwards [h1 R h7, hV] with n hn hVn
    rw [← log_norm_eq hVn hn.1 hn.2 (mem_ball_zero_iff.2 h6), hhw n z hz]
  · -- the derivatives converge
    obtain ⟨R, h6, h7⟩ := exists_between (mem_ball_zero_iff.1 (m.w_maps hz))
    set W : Set ℂ := U ∩ m.w ⁻¹' ball 0 R with hW
    have hWo : IsOpen W := m.w_diff.continuousOn.isOpen_inter_preimage hUo isOpen_ball
    have hzW : z ∈ W := ⟨hz, mem_ball_zero_iff.2 h6⟩
    have h5 : ∀ᶠ n in l, ∀ x ∈ W, HasDerivAt (L n) (-((V n : ℂ)⁻¹ * (deriv (Z n) x / Z n x))) x := by
      filter_upwards [h1 R h7, hZR R h7] with n hn hn' x hx
      exact hderiv n R h7 hn hn' x hx.1 hx.2
    have h8 := (hLloc.mono (inter_subset_left : W ⊆ U)).deriv
      (h5.mono fun n hn x hx => (hn x hx).differentiableAt.differentiableWithinAt) hWo
    refine (h8.tendsto_at hzW).congr' ?_
    filter_upwards [h5] with n hn
    exact (hn z hzW).deriv
  · intro K hKU hK
    obtain ⟨R, h6, h7⟩ := hrad K hKU hK
    filter_upwards [h1 R h6, hZR R h6, hV] with n hn hn' hVn
    by_cases hKe : K.Nonempty
    · obtain ⟨y, hy⟩ := hKe
      have hR : 0 < R := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 (h7 y hy))
      have h00 : ‖h n 0‖ ≠ 0 := norm_ne_zero_iff.2 (hn.2 0 (mem_ball_self hR))
      refine ⟨h n 0 / ‖h n 0‖, by rw [norm_div, Complex.norm_real, norm_norm, div_self h00], fun z hz => ?_⟩
      refine ⟨(hderiv n R h6 hn hn' z (hKU hz) (h7 z hz)).differentiableAt, ?_⟩
      rw [← hhw n z (hKU hz)]
      exact norm_eq_exp_branch hVn.ne' hn.1 hn.2 (h7 z hz)
    · exact ⟨1, norm_one, fun z hz => absurd ⟨z, hz⟩ hKe⟩

end Transfer


/-! ### The cut planes -/

section Maps

/-- The plane without the half-line `(-∞, a]`. -/
def cutPlane (a : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ a < z.re}

/-- The plane without the half-lines `(-∞, -1]` and `[1, ∞)`: the union of the unit disc and the two
half-planes. -/
def doubleCutPlane : Set ℂ := {z | z.im ≠ 0 ∨ |z.re| < 1}

/-- The square root with positive real part. -/
noncomputable def csqrt (q : ℂ) : ℂ := Complex.exp (Complex.log q / 2)

lemma csqrt_sq {q : ℂ} (hq : q ≠ 0) : csqrt q ^ 2 = q := by
  rw [csqrt, ← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (Complex.log q / 2) = Complex.log q by push_cast; ring, Complex.exp_log hq]

lemma csqrt_re_pos {q : ℂ} (hq : q ∈ Complex.slitPlane) : 0 < (csqrt q).re := by
  have h1 : (Complex.log q / 2).im = q.arg / 2 := by
    rw [show Complex.log q / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.log q by push_cast; ring,
      Complex.im_ofReal_mul, Complex.log_im]; ring
  rw [csqrt, Complex.exp_re, h1]
  have h2 := Complex.neg_pi_lt_arg q
  have h3 : q.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi q) (Complex.mem_slitPlane_iff_arg.1 hq).1
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

lemma csqrt_real {x : ℝ} (hx : 0 < x) : (csqrt x).im = 0 := by
  rw [csqrt, ← Complex.ofReal_log hx.le, show ((Real.log x : ℝ) : ℂ) / 2 = ((Real.log x / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_im]

lemma differentiableAt_csqrt_comp {f : ℂ → ℂ} {z : ℂ} (hq : f z ∈ Complex.slitPlane)
    (hf : DifferentiableAt ℂ f z) : DifferentiableAt ℂ (fun z => csqrt (f z)) z := by
  unfold csqrt
  exact ((hf.clog hq).div_const 2).cexp

lemma sq_mem_slitPlane {q : ℂ} (hq : 0 < q.re) : q ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : q.im = 0
  · left
    rw [pow_two, Complex.mul_re, h]; nlinarith
  · right
    rw [pow_two, Complex.mul_im]
    have : q.re * q.im ≠ 0 := mul_ne_zero hq.ne' h
    intro h1; apply this; linarith

/-- The map of the disc onto the right half-plane. -/
lemma cayley_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ((1 + z) / (1 - z)).re ∧ 1 - z ≠ 0 := by
  have h1 : 1 - z ≠ 0 := fun h => by
    have h2 : z = 1 := (sub_eq_zero.1 h).symm
    rw [h2, norm_one] at hz; exact lt_irrefl _ hz
  refine ⟨?_, h1⟩
  have h2 : Complex.normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ (Complex.normSq_pos.2 h1)
  rw [Complex.normSq_apply] at h2
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.one_im]
  nlinarith

lemma norm_cayley_inv_lt {s : ℂ} (hs : 0 < s.re) : ‖(s - 1) / (s + 1)‖ < 1 ∧ s + 1 ≠ 0 := by
  have h1 : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this; linarith
  refine ⟨?_, h1⟩
  rw [norm_div, div_lt_one (norm_pos_iff.2 h1)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.one_im]
  nlinarith

lemma mem_cutPlane_iff {a c : ℝ} (hc : 0 < c) {z : ℂ} :
    z ∈ cutPlane a ↔ (z - a) / c ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, cutPlane, mem_ofPred_eq]
  have h1 : ((z - a) / c).re = (z.re - a) / c := by rw [Complex.div_ofReal_re]; simp
  have h2 : ((z - a) / c).im = z.im / c := by rw [Complex.div_ofReal_im]; simp
  rw [h1, h2, div_pos_iff_of_pos_right hc, sub_pos, or_comm, div_ne_zero_iff]
  simp [hc.ne']

lemma isOpen_cutPlane (a : ℝ) : IsOpen (cutPlane a) := by
  have h1 : cutPlane a = {z : ℂ | z.im ≠ 0} ∪ {z : ℂ | a < z.re} := by ext z; rfl
  rw [h1]
  exact (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_re)

/-- The map of the disc onto the plane without `(-∞, a]`: `z ↦ a + (x₀ - a) ((1+z)/(1-z))²`. -/
noncomputable def cutMap {a x₀ : ℝ} (h : a < x₀) : DiscMap (cutPlane a) x₀ where
  ψ := fun z => a + (x₀ - a : ℝ) * ((1 + z) / (1 - z)) ^ 2
  w := fun z => (csqrt ((z - a) / (x₀ - a : ℝ)) - 1) / (csqrt ((z - a) / (x₀ - a : ℝ)) + 1)
  isOpen := isOpen_cutPlane a
  ψ_diff := by
    intro z hz
    have h1 := (cayley_re_pos (mem_ball_zero_iff.1 hz)).2
    refine DifferentiableAt.differentiableWithinAt ?_
    fun_prop (disch := exact h1)
  ψ_maps := by
    intro z hz
    have h1 := (cayley_re_pos (mem_ball_zero_iff.1 hz)).1
    have hc : (0 : ℝ) < x₀ - a := sub_pos.2 h
    have hc' : ((x₀ - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [mem_cutPlane_iff hc, add_sub_cancel_left, mul_div_cancel_left₀ _ hc']
    exact sq_mem_slitPlane h1
  w_diff := by
    intro z hz
    have hc : (0 : ℝ) < x₀ - a := sub_pos.2 h
    have h1 := (mem_cutPlane_iff hc).1 hz
    have h2 := (norm_cayley_inv_lt (csqrt_re_pos h1)).2
    have h3 : DifferentiableAt ℂ (fun z : ℂ => csqrt ((z - a) / (x₀ - a : ℝ))) z :=
      differentiableAt_csqrt_comp (f := fun z : ℂ => (z - a) / (x₀ - a : ℝ)) h1
        ((differentiableAt_id.sub_const _).div_const _)
    exact ((h3.sub_const 1).div (h3.add_const 1) h2).differentiableWithinAt
  w_maps := by
    intro z hz
    have hc : (0 : ℝ) < x₀ - a := sub_pos.2 h
    exact mem_ball_zero_iff.2 (norm_cayley_inv_lt (csqrt_re_pos ((mem_cutPlane_iff hc).1 hz))).1
  ψ_w := by
    intro z hz
    have hc : (0 : ℝ) < x₀ - a := sub_pos.2 h
    have hc' : ((x₀ - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have h1 := (mem_cutPlane_iff hc).1 hz
    have h2 := (norm_cayley_inv_lt (csqrt_re_pos h1)).2
    have h3 := csqrt_sq (Complex.slitPlane_ne_zero h1)
    set s := csqrt ((z - a) / (x₀ - a : ℝ)) with hs
    have h4 : (1 + (s - 1) / (s + 1)) / (1 - (s - 1) / (s + 1)) = s := by
      have h5 : 1 - (s - 1) / (s + 1) = 2 / (s + 1) := by field_simp; ring
      have h6 : 1 + (s - 1) / (s + 1) = 2 * s / (s + 1) := by field_simp; ring
      rw [h5, h6]; field_simp
    rw [h4, h3, mul_div_cancel₀ _ hc', add_sub_cancel]
  ψ_zero := by simp
  w_center := by
    have hc : ((x₀ - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 h).ne'
    rw [show ((x₀ : ℂ) - a) / (x₀ - a : ℝ) = 1 by rw [← Complex.ofReal_sub]; exact div_self hc]
    simp [csqrt]
  ψ_real := by
    intro t _
    rw [show (a : ℂ) + (x₀ - a : ℝ) * ((1 + (t : ℂ)) / (1 - t)) ^ 2 =
      ((a + (x₀ - a) * ((1 + t) / (1 - t)) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
  w_real := by
    intro x hx
    have hc : (0 : ℝ) < x₀ - a := sub_pos.2 h
    have h1 : a < x := by simpa [cutPlane] using hx
    have h2 := csqrt_real (div_pos (sub_pos.2 h1) hc)
    rw [Complex.ofReal_div, Complex.ofReal_sub] at h2
    obtain ⟨s, hs⟩ : ∃ s : ℝ, csqrt (((x : ℂ) - a) / (x₀ - a : ℝ)) = s :=
      ⟨_, Complex.ext rfl (by simpa using h2)⟩
    rw [hs, show ((s : ℂ) - 1) / (s + 1) = (((s - 1) / (s + 1) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]

lemma mem_doubleCutPlane_iff {z : ℂ} : z ∈ doubleCutPlane ↔ 1 - z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, doubleCutPlane, mem_ofPred_eq]
  have h1 : (1 - z ^ 2).re = 1 - z.re ^ 2 + z.im ^ 2 := by
    rw [pow_two, Complex.sub_re, Complex.one_re, Complex.mul_re]; ring
  have h2 : (1 - z ^ 2).im = -(2 * z.re * z.im) := by
    rw [pow_two, Complex.sub_im, Complex.one_im, Complex.mul_im]; ring
  rw [h1, h2]
  by_cases hy : z.im = 0
  · simp only [hy, ne_eq, not_true_eq_false, false_or, mul_zero, neg_zero, or_false]
    rw [← sq_lt_one_iff_abs_lt_one]
    constructor <;> intro h <;> nlinarith
  · simp only [ne_eq, hy, not_false_eq_true, true_or, true_iff]
    by_cases hx : z.re = 0
    · left; rw [hx]; positivity
    · right; simp [hx, hy]

lemma isOpen_doubleCutPlane : IsOpen doubleCutPlane := by
  have h1 : doubleCutPlane = {z : ℂ | z.im ≠ 0} ∪ {z : ℂ | |z.re| < 1} := by ext z; rfl
  rw [h1]
  exact (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt (Complex.continuous_re.abs) continuous_const)

/-- The map of the disc onto the plane without `(-∞, -1]` and `[1, ∞)`: `z ↦ 2 z/(1 + z²)`. -/
noncomputable def doubleCutMap : DiscMap doubleCutPlane 0 where
  ψ := fun z => 2 * z / (1 + z ^ 2)
  w := fun z => z / (1 + csqrt (1 - z ^ 2))
  isOpen := isOpen_doubleCutPlane
  ψ_diff := by
    intro z hz
    have h1 : ‖-z ^ 2‖ < 1 := by
      rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero
    have h2 := (cayley_re_pos h1).2
    rw [sub_neg_eq_add] at h2
    refine DifferentiableAt.differentiableWithinAt ?_
    fun_prop (disch := exact h2)
  ψ_maps := by
    intro z hz
    have h1 : ‖-z ^ 2‖ < 1 := by
      rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero
    obtain ⟨h2, h3⟩ := cayley_re_pos h1
    rw [sub_neg_eq_add] at h2 h3
    rw [mem_doubleCutPlane_iff]
    have h4 : 1 - (2 * z / (1 + z ^ 2)) ^ 2 = ((1 + -z ^ 2) / (1 + z ^ 2)) ^ 2 := by field_simp; ring
    rw [h4]
    exact sq_mem_slitPlane h2
  w_diff := by
    intro z hz
    have h1 := mem_doubleCutPlane_iff.1 hz
    have h2 := (norm_cayley_inv_lt (csqrt_re_pos h1)).2
    rw [add_comm] at h2
    have h3 : DifferentiableAt ℂ (fun z : ℂ => csqrt (1 - z ^ 2)) z :=
      differentiableAt_csqrt_comp (f := fun z : ℂ => 1 - z ^ 2) h1 ((differentiableAt_id.pow 2).const_sub 1)
    exact (differentiableAt_id.div (h3.const_add 1) h2).differentiableWithinAt
  w_maps := by
    intro z hz
    have h1 := mem_doubleCutPlane_iff.1 hz
    obtain ⟨h2, h3⟩ := norm_cayley_inv_lt (csqrt_re_pos h1)
    have h4 := csqrt_sq (Complex.slitPlane_ne_zero h1)
    set s := csqrt (1 - z ^ 2) with hs
    rw [mem_ball_zero_iff]
    have h5 : (z / (1 + s)) ^ 2 = -((s - 1) / (s + 1)) := by
      rw [add_comm] at h3
      rw [div_pow, show z ^ 2 = 1 - s ^ 2 by rw [h4]; ring, add_comm s 1]
      field_simp; ring
    have h6 : ‖z / (1 + s)‖ ^ 2 < 1 := by rw [← norm_pow, h5, norm_neg]; exact h2
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h6
  ψ_w := by
    intro z hz
    have h1 := mem_doubleCutPlane_iff.1 hz
    have h3 := (norm_cayley_inv_lt (csqrt_re_pos h1)).2
    have h4 := csqrt_sq (Complex.slitPlane_ne_zero h1)
    set s := csqrt (1 - z ^ 2) with hs
    rw [add_comm] at h3
    have h5 : 1 + (z / (1 + s)) ^ 2 = 2 / (1 + s) := by
      rw [div_pow, show z ^ 2 = 1 - s ^ 2 by rw [h4]; ring]
      field_simp; ring
    rw [h5]; field_simp
  ψ_zero := by simp
  w_center := by simp
  ψ_real := by
    intro t _
    rw [show 2 * (t : ℂ) / (1 + (t : ℂ) ^ 2) = ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
  w_real := by
    intro x hx
    have h1 : |x| < 1 := by simpa [doubleCutPlane] using hx
    have h2 : 0 < 1 - x ^ 2 := by rw [← sq_lt_one_iff_abs_lt_one] at h1; linarith
    have h3 := csqrt_real h2
    obtain ⟨s, hs⟩ : ∃ s : ℝ, csqrt (1 - (x : ℂ) ^ 2) = s :=
      ⟨_, Complex.ext rfl (by simpa using h3)⟩
    rw [hs, show (x : ℂ) / (1 + s) = ((x / (1 + s) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]

/-- The union of the disc `|z| < ρ` and the two half-planes `Im z ≠ 0`: the plane without `(-∞, -ρ]` and `[ρ, ∞)`. -/
def discAndHalfPlanes (ρ : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ |z.re| < ρ}

/-- A change of the scale. -/
noncomputable def DiscMap.scale {U : Set ℂ} {x₀ : ℝ} (m : DiscMap U x₀) {ρ : ℝ} (hρ : 0 < ρ) :
    DiscMap ((fun z : ℂ => z / ρ) ⁻¹' U) (ρ * x₀) where
  ψ := fun z => ρ * m.ψ z
  w := fun z => m.w (z / ρ)
  isOpen := m.isOpen.preimage (by fun_prop)
  ψ_diff := m.ψ_diff.const_mul _
  ψ_maps := by
    intro z hz
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    rw [mem_preimage, mul_div_cancel_left₀ _ hρ']
    exact m.ψ_maps hz
  w_diff := m.w_diff.comp (by fun_prop) fun z hz => hz
  w_maps := fun z hz => m.w_maps hz
  ψ_w := by
    intro z hz
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    rw [m.ψ_w _ hz, mul_div_cancel₀ _ hρ']
  ψ_zero := by rw [m.ψ_zero]; push_cast; rfl
  w_center := by
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ hρ', m.w_center]
  ψ_real := by
    intro t ht
    rw [Complex.im_ofReal_mul, m.ψ_real t ht, mul_zero]
  w_real := by
    intro x hx
    have h1 : (x : ℂ) / ρ = ((x / ρ : ℝ) : ℂ) := by push_cast; rfl
    rw [mem_preimage, h1] at hx
    rw [h1]
    exact m.w_real _ hx

lemma discAndHalfPlanes_eq {ρ : ℝ} (hρ : 0 < ρ) :
    discAndHalfPlanes ρ = (fun z : ℂ => z / ρ) ⁻¹' doubleCutPlane := by
  ext z
  have h1 : (z / ρ).re = z.re / ρ := Complex.div_ofReal_re z ρ
  have h2 : (z / ρ).im = z.im / ρ := Complex.div_ofReal_im z ρ
  rw [mem_preimage, discAndHalfPlanes, doubleCutPlane, mem_ofPred_eq, mem_ofPred_eq, h1, h2, abs_div, abs_of_pos hρ,
    div_lt_one hρ, div_ne_zero_iff]
  simp [hρ.ne']

/-- The map of the disc onto `discAndHalfPlanes ρ`. -/
noncomputable def discAndHalfPlanesMap {ρ : ℝ} (hρ : 0 < ρ) : DiscMap (discAndHalfPlanes ρ) 0 := by
  have m := doubleCutMap.scale hρ
  rw [← discAndHalfPlanes_eq hρ, mul_zero] at m
  exact m

end Maps


/-! ### The Lee–Yang property -/

section Class

variable {α : Type*} {l : Filter α}

/-- **The Lee–Yang property** of an entire function in the form used here: it is real on the real axis, and its
modulus does not decrease when the point moves away from the real axis, `|f(z)| ≤ |f(z + i s)|` for `Im z > 0`,
`s ≥ 0`. By `LeeYang.iff_zeros` this is equivalent to: all zeros are real and `Im (f'/f) ≤ 0` for `Im z > 0`
(for `f` not identically zero). The property is preserved under pointwise limits. -/
structure LeeYang (f : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ f
  symm : ∀ z, f (conj z) = conj (f z)
  mono : ∀ z : ℂ, 0 < z.im → ∀ s : ℝ, 0 ≤ s → ‖f z‖ ≤ ‖f (z + s * Complex.I)‖

lemma LeeYang.im_real {f : ℂ → ℂ} (hf : LeeYang f) (x : ℝ) : (f x).im = 0 := by
  have h := hf.symm x
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-- **All zeros are real.** -/
theorem LeeYang.ne_zero {f : ℂ → ℂ} (hf : LeeYang f) (h0 : ∃ z, f z ≠ 0) {z : ℂ} (hz : z.im ≠ 0) :
    f z ≠ 0 := by
  -- it is enough to consider the upper half-plane
  have key : ∀ z : ℂ, 0 < z.im → f z ≠ 0 := by
    intro z hz hfz
    have h1 : ∃ᶠ w in 𝓝[≠] z, f w = 0 := by
      have h2 : Tendsto (fun s : ℝ => z - s * Complex.I) (𝓝[>] 0) (𝓝[≠] z) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h3 : Continuous fun s : ℝ => z - s * Complex.I := by fun_prop
          have h4 := h3.tendsto 0
          rw [Complex.ofReal_zero, zero_mul, sub_zero] at h4
          exact h4.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs h4
          have hs' : (0 : ℝ) < s := hs
          have h5 : (s : ℂ) * Complex.I = 0 := by
            have : z - s * Complex.I = z := h4
            linear_combination -this
          rcases mul_eq_zero.1 h5 with h6 | h6
          · exact hs'.ne' (by exact_mod_cast h6)
          · exact Complex.I_ne_zero h6
      refine h2.frequently (Eventually.frequently ?_)
      filter_upwards [Ioo_mem_nhdsGT hz] with s hs
      have h3 : 0 < (z - s * Complex.I).im := by
        rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact sub_pos.2 hs.2
      have h4 := hf.mono _ h3 s hs.1.le
      rw [sub_add_cancel, hfz, norm_zero] at h4
      exact norm_le_zero_iff.1 h4
    have h2 : AnalyticOnNhd ℂ f univ := fun x _ => hf.differentiable.analyticAt x
    obtain ⟨w, hw⟩ := h0
    exact hw (h2.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z) h1 (mem_univ w))
  rcases lt_or_gt_of_ne hz with h | h
  · have h1 := key (conj z) (by rw [Complex.conj_im]; linarith)
    rw [hf.symm] at h1
    exact fun h2 => h1 (by rw [h2, map_zero])
  · exact key z h

lemma hasDerivAt_normSq_line {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.normSq (f (z + s * Complex.I)))
      (-2 * (deriv f (z + s * Complex.I) * conj (f (z + s * Complex.I))).im) s := by
  have h1 : HasDerivAt (fun s : ℝ => z + s * Complex.I) Complex.I s := by
    have h2 := ((hasDerivAt_id (s : ℂ)).mul_const Complex.I).const_add z
    rw [one_mul] at h2
    exact h2.comp_ofReal
  have h2 : HasDerivAt (fun s : ℝ => f (z + s * Complex.I)) (deriv f (z + s * Complex.I) * Complex.I) s :=
    (hf (z + s * Complex.I)).hasDerivAt.comp_of_eq s h1 rfl
  have h3 : HasDerivAt (fun s : ℝ => (f (z + s * Complex.I)).re) _ s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h2
  have h4 : HasDerivAt (fun s : ℝ => (f (z + s * Complex.I)).im) _ s := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h2
  have h5 := (h3.mul h3).add (h4.mul h4)
  refine (h5.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · rw [Complex.normSq_apply]; rfl
  · simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring

lemma im_div_eq (a b : ℂ) : (a / b).im = (a * conj b).im / Complex.normSq b := by
  rw [Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- `Im (f'/f) ≤ 0` in the upper half-plane. -/
theorem LeeYang.im_logDeriv_nonpos {f : ℂ → ℂ} (hf : LeeYang f) {z : ℂ} (hz : 0 < z.im) :
    (deriv f z / f z).im ≤ 0 := by
  have h1 := hasDerivAt_normSq_line hf.differentiable z 0
  rw [Complex.ofReal_zero, zero_mul, add_zero] at h1
  have h2 : 0 ≤ -2 * (deriv f z * conj (f z)).im := by
    have h3 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left (nhdsGT_le_nhdsNE 0)
    refine ge_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    rw [slope_def_field]
    refine div_nonneg (sub_nonneg.2 ?_) (by linarith)
    rw [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.sq_norm, ← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf.mono z hz s hs'.le) 2
  rw [im_div_eq]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)

/-- The Lee–Yang property is preserved under **pointwise** limits. -/
theorem LeeYang.of_tendsto [l.NeBot] {F : α → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ᶠ n in l, LeeYang (F n))
    (hf : Differentiable ℂ f) (hlim : ∀ z, Tendsto (fun n => F n z) l (𝓝 (f z))) : LeeYang f where
  differentiable := hf
  symm z := by
    have h1 := (Complex.continuous_conj.tendsto _).comp (hlim z)
    refine tendsto_nhds_unique ((hlim (conj z)).congr' ?_) h1
    filter_upwards [hF] with n hn
    exact hn.symm z
  mono z hz s hs := by
    refine le_of_tendsto_of_tendsto (hlim z).norm (hlim _).norm ?_
    filter_upwards [hF] with n hn
    exact hn.mono z hz s hs

theorem LeeYang.const_mul {f : ℂ → ℂ} (hf : LeeYang f) (c : ℝ) : LeeYang fun z => c * f z where
  differentiable := hf.differentiable.const_mul _
  symm z := by rw [hf.symm, map_mul, Complex.conj_ofReal]
  mono z hz s hs := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hf.mono z hz s hs) (norm_nonneg _)

/-- The Lee–Yang property and the statement of the theorem of Lee and Yang for an entire function that is real on
the real axis and does not vanish identically. -/
theorem LeeYang.iff_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hs : ∀ z, f (conj z) = conj (f z))
    (h0 : ∃ z, f z ≠ 0) :
    LeeYang f ↔ (∀ z, f z = 0 → z.im = 0) ∧ ∀ z : ℂ, 0 < z.im → (deriv f z / f z).im ≤ 0 := by
  constructor
  · intro h
    exact ⟨fun z hz => by_contra fun h1 => h.ne_zero h0 h1 hz, fun z hz => h.im_logDeriv_nonpos hz⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hf, hs, fun z hz s hs => ?_⟩
    have h3 : MonotoneOn (fun s : ℝ => Complex.normSq (f (z + s * Complex.I))) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hasDerivAt_normSq_line hf z s).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_normSq_line hf z s).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      have hs' : (0 : ℝ) < s := hs
      rw [(hasDerivAt_normSq_line hf z s).deriv]
      have h4 : 0 < (z + s * Complex.I).im := by
        rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith
      have h5 := h2 _ h4
      rw [im_div_eq] at h5
      have h6 : 0 < Complex.normSq (f (z + s * Complex.I)) := Complex.normSq_pos.2 fun h => h4.ne' (h1 _ h)
      have h7 : (deriv f (z + s * Complex.I) * conj (f (z + s * Complex.I))).im ≤ 0 := by
        by_contra h8
        exact absurd h5 (not_le.2 (div_pos (not_le.1 h8) h6))
      linarith
    have h4 := h3 (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    beta_reduce at h4
    rw [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.sq_norm, ← Complex.sq_norm] at h4
    exact le_of_sq_le_sq h4 (norm_nonneg _)

end Class

/-! ### The free energy -/

section Energy

variable {α : Type*} {l : Filter α}

/-- A function that is analytic on a connected domain that contains the upper half-plane, and whose derivative has
a nonnegative imaginary part there, is affine or has a derivative with a positive imaginary part. (Theorem on open
maps.) -/
theorem im_deriv_pos_or_affine {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hH : ∀ z : ℂ, 0 < z.im → z ∈ U) (hF : DifferentiableOn ℂ F U)
    (h : ∀ z : ℂ, 0 < z.im → 0 ≤ (deriv F z).im) :
    (∀ z : ℂ, 0 < z.im → 0 < (deriv F z).im) ∨ ∃ a b : ℂ, a.im = 0 ∧ ∀ z ∈ U, F z = a * z + b := by
  set H : Set ℂ := {z | 0 < z.im} with hHdef
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have h1 : AnalyticOnNhd ℂ (deriv F) H := (hF.deriv hU).analyticOnNhd hU |>.mono fun z hz => hH z hz
  rcases h1.is_constant_or_isOpen hHc with ⟨a, ha⟩ | h2
  · by_cases ha0 : a.im = 0
    · right
      have hI : Complex.I ∈ H := by rw [hHdef]; simp
      refine ⟨a, F Complex.I - a * Complex.I, ha0, ?_⟩
      have h3 : EqOn (fun z => F z - a * z) (fun _ => F Complex.I - a * Complex.I) H := by
        intro z hz
        have hd : ∀ x ∈ H, HasDerivAt (fun z => F z - a * z) 0 x := fun x hx => by
          have h4 := (hF.differentiableAt (hU.mem_nhds (hH x hx))).hasDerivAt.sub ((hasDerivAt_id x).const_mul a)
          refine h4.congr_deriv ?_
          rw [ha x hx]; simp
        exact (convex_halfSpace_im_gt 0).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
          (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => by
            rw [fderivWithin_of_isOpen hHo hx]; ext; simp [(hd x hx).hasFDerivAt.fderiv]) hz hI
      have h4 : AnalyticOnNhd ℂ (fun z => F z - a * z) U :=
        (hF.sub (differentiableOn_id.const_mul a)).analyticOnNhd hU
      have h5 := h4.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc (hH _ hI)
        (h3.eventuallyEq_of_mem (hHo.mem_nhds hI))
      intro z hz
      have h6 := h5 hz
      beta_reduce at h6
      linear_combination h6
    · left
      intro z hz
      exact lt_of_le_of_ne (h z hz) (by rw [ha z hz]; exact fun h3 => ha0 h3.symm)
  · left
    intro z hz
    refine lt_of_le_of_ne (h z hz) fun h3 => ?_
    have h4 := h2 H le_rfl hHo
    obtain ⟨ε, hε, h5⟩ := Metric.isOpen_iff.1 h4 _ (mem_image_of_mem _ hz)
    have h6 : deriv F z - (ε / 2 : ℝ) * Complex.I ∈ ball (deriv F z) ε := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    obtain ⟨w, hw, h7⟩ := h5 h6
    have h8 := h w hw
    rw [h7, Complex.sub_im, ← h3, Complex.im_ofReal_mul, Complex.I_im] at h8
    linarith

lemma isPreconnected_of_discMap {U : Set ℂ} {x₀ : ℝ} (m : DiscMap U x₀) : IsPreconnected U := by
  have h1 : m.ψ '' ball 0 1 = U := by
    refine subset_antisymm m.ψ_maps.image_subset fun z hz => ⟨m.w z, m.w_maps hz, m.ψ_w z hz⟩
  rw [← h1]
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ m.ψ_diff.continuousOn

/-- **From the Lee–Yang property to an analytic free energy.** The partition functions `Z n` have the Lee–Yang property
and do not vanish identically. `U` is a domain with a map `DiscMap U x₀` that contains the points off the real axis;
on every compact set of real points of `U` the functions have no zeros for large `n`, and on compact subsets of `U`
they are at most `exp (C V)`. If `-(1/V) log |Z n|` converges at the real points near `x₀`, then there is an analytic function
`Φ` on `U`, real at real points, with `-(1/V) log |Z n| → Re Φ` in `U` and `Im Φ' ≥ 0` in the upper half-plane. Either
`Im Φ' > 0` there, or `Φ` is affine. -/
theorem limit_of_leeYang [l.NeBot] {U : Set ℂ} {x₀ : ℝ} (m : DiscMap U x₀) (hU : ∀ z : ℂ, z.im ≠ 0 → z ∈ U)
    {V : α → ℝ} {Z : α → ℂ → ℂ} (hV : ∀ᶠ n in l, 0 < V n)
    (hZ : ∀ᶠ n in l, LeeYang (Z n) ∧ ∃ z, Z n z ≠ 0)
    (hreal : ∀ K : Set ℝ, IsCompact K → (∀ x ∈ K, (x : ℂ) ∈ U) → ∀ᶠ n in l, ∀ x ∈ K, Z n x ≠ 0)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ C, ∀ᶠ n in l, ∀ z ∈ K, ‖Z n z‖ ≤ Real.exp (C * V n))
    {ε : ℝ} (hε : 0 < ε) (hlim : ∀ x : ℝ, |x - x₀| < ε → (x : ℂ) ∈ U →
      ∃ a, Tendsto (fun n => (V n)⁻¹ * Real.log ‖Z n x‖) l (𝓝 a)) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ U ∧ (∀ x : ℝ, (x : ℂ) ∈ U → (Φ x).im = 0) ∧
      (∀ z ∈ U, Tendsto (fun n => -((V n)⁻¹ * Real.log ‖Z n z‖)) l (𝓝 (Φ z).re)) ∧
      (∃ L : α → ℂ → ℂ, TendstoLocallyUniformlyOn L Φ l U ∧
        ∀ K ⊆ U, IsCompact K → ∀ᶠ n in l, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ K,
          DifferentiableAt ℂ (L n) z ∧ Z n z = c * Complex.exp (-(V n * L n z))) ∧
      (∀ z : ℂ, 0 < z.im → 0 ≤ (deriv Φ z).im) ∧
      ((∀ z : ℂ, 0 < z.im → 0 < (deriv Φ z).im) ∨
        ∃ a b : ℝ, ∀ z ∈ U, Φ z = a * z + b) := by
  -- no zeros on compact subsets
  have hZ' : ∀ K ⊆ U, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K, DifferentiableAt ℂ (Z n) z ∧ Z n z ≠ 0 := by
    intro K hKU hK
    have hK' : IsCompact (Complex.ofReal ⁻¹' K) := Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage hK
    filter_upwards [hZ, hreal _ hK' fun x hx => hKU hx] with n hn hn' z hz
    refine ⟨hn.1.differentiable z, ?_⟩
    by_cases hz' : z.im = 0
    · have h6 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hz')
      rw [h6]
      refine hn' z.re ?_
      rw [mem_preimage, ← h6]; exact hz
    · exact hn.1.ne_zero hn.2 hz'
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := limit_exists m hV hZ' hb
    (hZ.mono fun n hn x _ => hn.1.im_real x) hε hlim
  have h6 : ∀ z : ℂ, 0 < z.im → 0 ≤ (deriv Φ z).im := by
    intro z hz
    refine ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (h4 z (hU z hz.ne'))) ?_
    filter_upwards [hZ, hV] with n hn hVn
    have h7 := hn.1.im_logDeriv_nonpos hz
    rw [Function.comp_apply, Complex.neg_im, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
    have h8 : (V n)⁻¹ * (deriv (Z n) z / Z n z).im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hVn.le) h7
    linarith
  refine ⟨Φ, h1, h2, fun z hz => ?_, h5, h6, ?_⟩
  · have := (h3 z hz).neg
    rwa [neg_neg] at this
  · rcases im_deriv_pos_or_affine m.isOpen (isPreconnected_of_discMap m) (fun z hz => hU z hz.ne') h1 h6 with
      h7 | ⟨a, b, ha, h7⟩
    · exact Or.inl h7
    · right
      have hx₀ : (x₀ : ℂ) ∈ U := by rw [← m.ψ_zero]; exact m.ψ_maps (mem_ball_self one_pos)
      have ha' : a = ((a.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using ha)
      have hb0 : b.im = 0 := by
        have h8 := h2 x₀ hx₀
        rw [h7 _ hx₀, Complex.add_im, ha', Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero, zero_add] at h8
        exact h8
      have hb' : b = ((b.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hb0)
      exact ⟨a.re, b.re, fun z hz => by rw [h7 z hz, ← ha', ← hb']⟩

end Energy


/-! ### Power sums and the lowest level -/

section PowerSums

variable {κ : Type*}

/-- A summable family of numbers has an element of maximal modulus. -/
lemma exists_max_norm {μ : κ → ℂ} (h : Summable fun n => ‖μ n‖) {n₀ : κ} (h0 : μ n₀ ≠ 0) :
    ∃ m, μ m ≠ 0 ∧ ∀ n, ‖μ n‖ ≤ ‖μ m‖ := by
  have h1 : {n | ‖μ n₀‖ ≤ ‖μ n‖}.Finite := by
    have h2 := h.tendsto_cofinite_zero.eventually (gt_mem_nhds (norm_pos_iff.2 h0))
    have h3 : {n | ¬ ‖μ n‖ < ‖μ n₀‖}.Finite := h2
    refine h3.subset fun n hn => ?_
    exact not_lt.2 hn
  obtain ⟨m, hm, hmax⟩ := h1.exists_maximalFor (fun n => ‖μ n‖) _ ⟨n₀, le_refl (‖μ n₀‖)⟩
  have hm' : ‖μ n₀‖ ≤ ‖μ m‖ := hm
  refine ⟨m, norm_pos_iff.1 ((norm_pos_iff.2 h0).trans_le hm'), fun n => ?_⟩
  by_contra h2
  rw [not_le] at h2
  exact absurd (hmax (hm'.trans h2.le) h2.le) (not_le.2 h2)

/-- **Recurrence.** Finitely many numbers of modulus one have simultaneous powers close to one, with arbitrarily
large exponents. -/
lemma exists_pow_near_one (N : Finset κ) {ν : κ → ℂ} (hν : ∀ n ∈ N, ‖ν n‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in atTop, ∀ n ∈ N, ‖ν n ^ k - 1‖ < ε := by
  set x : N → Circle := fun n => ⟨ν n, mem_sphere_zero_iff_norm.2 (hν n n.2)⟩ with hx
  have h1 := mapClusterPt_one_atTop_pow x
  have h2 : {y : N → Circle | ∀ n, ‖(y n : ℂ) - 1‖ < ε} ∈ 𝓝 (1 : N → Circle) := by
    have h3 : IsOpen {y : N → Circle | ∀ n, ‖(y n : ℂ) - 1‖ < ε} := by
      have : {y : N → Circle | ∀ n, ‖(y n : ℂ) - 1‖ < ε} = ⋂ n, {y : N → Circle | ‖(y n : ℂ) - 1‖ < ε} := by
        ext y; simp
      rw [this]
      refine isOpen_iInter_of_finite fun n => isOpen_lt ?_ continuous_const
      have h4 : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
      exact ((h4.comp (continuous_apply n)).sub continuous_const).norm
    refine h3.mem_nhds fun n => ?_
    simpa using hε
  refine (h1.frequently h2).mono fun k hk n hn => ?_
  exact hk ⟨n, hn⟩

/-- For numbers `ν n` in the closed unit disc with `∑ |ν n| < ∞` the power sums `∑ (ν n)^k` come back to the number of
the `ν n` on the unit circle. -/
lemma frequently_powerSum {ν : κ → ℂ} (h : Summable fun n => ‖ν n‖) (h1 : ∀ n, ‖ν n‖ ≤ 1) :
    ∃ N : Finset κ, (∀ n, n ∈ N ↔ ‖ν n‖ = 1) ∧
      Tendsto (fun k : ℕ => ∑' n, ν n ^ k - ∑ n ∈ N, ν n ^ k) atTop (𝓝 0) ∧
      ∀ ε > 0, ∃ᶠ k : ℕ in atTop, ‖∑' n, ν n ^ k - (N.card : ℂ)‖ < ε := by
  classical
  have hfin : {n | ‖ν n‖ = 1}.Finite := by
    have h2 := h.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)
    have h3 : {n | ¬ ‖ν n‖ < 1}.Finite := h2
    exact h3.subset fun n hn => not_lt.2 (le_of_eq (show ‖ν n‖ = 1 from hn).symm)
  set N := hfin.toFinset with hN
  have hmem : ∀ n, n ∈ N ↔ ‖ν n‖ = 1 := fun n => by rw [hN, Set.Finite.mem_toFinset]; rfl
  have hsum : ∀ k : ℕ, 1 ≤ k → Summable fun n => ν n ^ k := fun k hk => by
    refine Summable.of_norm_bounded h fun n => ?_
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) (h1 n) (by omega)
  -- the other terms tend to zero
  have hrest : Tendsto (fun k : ℕ => ∑' n, ν n ^ k - ∑ n ∈ N, ν n ^ k) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => ∑' n, if n ∈ N then (0 : ℂ) else ν n ^ k) atTop (𝓝 (∑' _n : κ, (0 : ℂ))) := by
      refine tendsto_tsum_of_dominated_convergence h (fun n => ?_) ?_
      · by_cases hn : n ∈ N
        · simp only [hn, ite_true]; exact tendsto_const_nhds
        · simp only [hn, ite_false]
          refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one (lt_of_le_of_ne (h1 n) fun h3 => hn ((hmem n).2 h3))
      · filter_upwards [eventually_ge_atTop 1] with k hk n
        by_cases hn : n ∈ N
        · simp only [hn, ite_true, norm_zero]; exact norm_nonneg _
        · simp only [hn, ite_false, norm_pow]
          exact pow_le_of_le_one (norm_nonneg _) (h1 n) (by omega)
    rw [tsum_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [eq_sub_iff_add_eq, ← (hsum k hk).sum_add_tsum_subtype_compl N, add_comm]
    congr 1
    rw [← tsum_subtype_eq_of_support_subset (s := (↑N : Set κ)ᶜ) (f := fun n => if n ∈ N then (0 : ℂ) else ν n ^ k)]
    · refine tsum_congr fun n => ?_
      have : (n : κ) ∉ N := n.2
      simp only [this, ite_false]
    · intro n hn
      rw [Function.mem_support] at hn
      intro h3
      apply hn
      have h4 : n ∈ N := h3
      simp only [h4, ite_true]
  refine ⟨N, hmem, hrest, fun ε hε => ?_⟩
  have h2 := exists_pow_near_one N (fun n hn => (hmem n).1 hn) (ε := ε / 2 / (N.card + 1)) (by positivity)
  have h3 := Metric.tendsto_nhds.1 hrest (ε / 2) (half_pos hε)
  refine (h2.and_eventually h3).mono fun k ⟨hk1, hk2⟩ => ?_
  rw [dist_zero_right] at hk2
  have h4 : ‖∑ n ∈ N, ν n ^ k - (N.card : ℂ)‖ ≤ ε / 2 := by
    have h5 : ∑ n ∈ N, ν n ^ k - (N.card : ℂ) = ∑ n ∈ N, (ν n ^ k - 1) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [h5]
    calc ‖∑ n ∈ N, (ν n ^ k - 1)‖ ≤ ∑ n ∈ N, ε / 2 / (N.card + 1) := norm_sum_le_of_le _ fun n hn => (hk1 n hn).le
      _ = N.card * (ε / 2 / (N.card + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ε / 2 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc ‖∑' n, ν n ^ k - (N.card : ℂ)‖
      = ‖(∑' n, ν n ^ k - ∑ n ∈ N, ν n ^ k) + (∑ n ∈ N, ν n ^ k - (N.card : ℂ))‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

/-- **Growth of power sums.** Let `∑ |μ n| < ∞` and let `ρ > 0` be the maximum of the moduli `|μ n|` (repetitions are
allowed). The power sums `s k = ∑ (μ n)^k` satisfy `|s k| ≤ C ρ^k`, and for every `q < ρ` they satisfy `|s k| > q^k` for arbitrarily
large `k`. No cancellation can hide the largest term, because the poles of the generating function cannot cancel, Eq. (3.11). -/
theorem powerSum_growth {μ : κ → ℂ} (h : Summable fun n => ‖μ n‖) {m : κ} (hm0 : μ m ≠ 0)
    (hm : ∀ n, ‖μ n‖ ≤ ‖μ m‖) :
    (∃ C > 0, ∀ k : ℕ, 1 ≤ k → ‖∑' n, μ n ^ k‖ ≤ C * ‖μ m‖ ^ k) ∧
      ∀ q : ℝ, 0 < q → q < ‖μ m‖ → ∃ᶠ k : ℕ in atTop, q ^ k < ‖∑' n, μ n ^ k‖ := by
  set ρ := ‖μ m‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hm0
  refine ⟨?_, fun q hq hqρ => SpectralDet.frequently_lt_powerSum h hq hqρ⟩
  have hS : 0 < ∑' n, ‖μ n‖ := h.tsum_pos (fun n => norm_nonneg _) m hρ0
  refine ⟨(∑' n, ‖μ n‖) / ρ, by positivity, fun k hk => ?_⟩
  have h2 : ∀ n, ‖μ n ^ k‖ ≤ ρ ^ (k - 1) * ‖μ n‖ := fun n => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [norm_pow, pow_succ, Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm n) j) (norm_nonneg _)
  refine (tsum_of_norm_bounded (h.mul_left _).hasSum h2).trans (le_of_eq ?_)
  rw [tsum_mul_left]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]; field_simp

/-- **The lowest level.** If `(1/k) log |∑ (μ n)^k|` converges to `a` as `k → ∞`, then `e^a` is the largest of the numbers
`|μ n|`. In the text: the radius of convergence of the series (3.11) is the smallest `1/|μ n|`. -/
theorem exp_eq_max_norm {μ : κ → ℂ} (h : Summable fun n => ‖μ n‖) (h0 : ∃ n, μ n ≠ 0) {a : ℝ}
    (hlim : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * Real.log ‖∑' n, μ n ^ k‖) atTop (𝓝 a)) :
    (∃ m, ‖μ m‖ = Real.exp a) ∧ ∀ n, ‖μ n‖ ≤ Real.exp a := by
  obtain ⟨n₀, hn₀⟩ := h0
  obtain ⟨m, hm0, hm⟩ := exists_max_norm h hn₀
  obtain ⟨⟨C, hC0, hC⟩, hfreq⟩ := powerSum_growth h hm0 hm
  set ρ := ‖μ m‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hm0
  have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * Real.log C + Real.log ρ) atTop (𝓝 (Real.log ρ)) := by
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log C) |>.add_const (Real.log ρ)
    rwa [zero_mul, zero_add] at this
  have key : a = Real.log ρ := by
    refine le_antisymm ?_ ?_
    · -- the upper bound, along the exponents for which the sum does not vanish
      refine sub_nonpos.1 (le_of_tendsto_of_frequently (hlim.sub hinv) ?_)
      refine ((hfreq (ρ / 2) (by positivity) (by linarith)).and_eventually (eventually_ge_atTop 1)).mono fun k ⟨hk1, hk2⟩ => ?_
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk2
      have h1 : 0 < ‖∑' n, μ n ^ k‖ := lt_trans (by positivity) hk1
      have h2 : Real.log ‖∑' n, μ n ^ k‖ ≤ Real.log C + k * Real.log ρ := by
        rw [← Real.log_pow, ← Real.log_mul hC0.ne' (by positivity)]
        exact Real.log_le_log h1 (hC k hk2)
      have h3 : (k : ℝ)⁻¹ * Real.log ‖∑' n, μ n ^ k‖ ≤ (k : ℝ)⁻¹ * (Real.log C + k * Real.log ρ) := by gcongr
      have h4 : (k : ℝ)⁻¹ * (Real.log C + k * Real.log ρ) = (k : ℝ)⁻¹ * Real.log C + Real.log ρ := by
        field_simp
      show (k : ℝ)⁻¹ * Real.log ‖∑' n, μ n ^ k‖ - ((k : ℝ)⁻¹ * Real.log C + Real.log ρ) ≤ 0
      linarith
    · -- the lower bound: no cancellation
      refine le_of_forall_lt fun c hc => ?_
      obtain ⟨c', hc1, hc2⟩ := exists_between hc
      refine hc1.trans_le (ge_of_tendsto_of_frequently hlim ?_)
      have hq : Real.exp c' < ρ := by rwa [← Real.lt_log_iff_exp_lt hρ0]
      refine ((hfreq _ (Real.exp_pos _) hq).and_eventually (eventually_ge_atTop 1)).mono fun k ⟨hk1, hk2⟩ => ?_
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk2
      have h2 : k * c' ≤ Real.log ‖∑' n, μ n ^ k‖ := by
        have h3 := Real.log_le_log (by positivity) hk1.le
        rwa [Real.log_pow, Real.log_exp] at h3
      rw [← div_eq_inv_mul, le_div_iff₀ hk0, mul_comm]; exact h2
  rw [key, Real.exp_log hρ0]
  exact ⟨⟨m, rfl⟩, hm⟩

/-- If the power sums of numbers in the closed unit disc converge to one, then exactly one of the numbers lies on the
unit circle, and it is equal to one. -/
theorem unique_of_powerSum_tendsto_one {ν : κ → ℂ} (h : Summable fun n => ‖ν n‖) (h1 : ∀ n, ‖ν n‖ ≤ 1)
    (hlim : Tendsto (fun k : ℕ => ∑' n, ν n ^ k) atTop (𝓝 1)) :
    ∃ n, ν n = 1 ∧ ∀ m, m ≠ n → ‖ν m‖ < 1 := by
  obtain ⟨N, hN, h2, h3⟩ := frequently_powerSum h h1
  have hcard : N.card = 1 := by
    have h4 : (N.card : ℂ) = 1 := by
      by_contra h5
      have h6 : 0 < ‖(N.card : ℂ) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h5)
      have h7 := Metric.tendsto_nhds.1 hlim _ (half_pos h6)
      obtain ⟨k, h8, h9⟩ := ((h3 _ (half_pos h6)).and_eventually h7).exists
      rw [dist_eq_norm] at h9
      have h10 : ‖(N.card : ℂ) - 1‖ ≤ ‖∑' n, ν n ^ k - (N.card : ℂ)‖ + ‖∑' n, ν n ^ k - 1‖ := by
        rw [norm_sub_rev (∑' n, ν n ^ k) (N.card : ℂ)]
        refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        congr 1; ring
      linarith
    exact_mod_cast h4
  obtain ⟨n, hn⟩ := Finset.card_eq_one.1 hcard
  refine ⟨n, ?_, fun m hm => lt_of_le_of_ne (h1 m) fun h4 => hm ?_⟩
  · have h4 : Tendsto (fun k : ℕ => ν n ^ k) atTop (𝓝 1) := by
      have h5 := hlim.sub h2
      rw [sub_zero] at h5
      refine h5.congr fun k => ?_
      rw [sub_sub_cancel, hn, Finset.sum_singleton]
    have h5 : Tendsto (fun k : ℕ => ν n ^ (k + 1)) atTop (𝓝 1) := h4.comp (tendsto_add_atTop_nat 1)
    have h6 : Tendsto (fun k : ℕ => ν n ^ (k + 1)) atTop (𝓝 (1 * ν n)) := by
      simp_rw [pow_succ]; exact h4.mul_const _
    have := tendsto_nhds_unique h5 h6
    rw [one_mul] at this; exact this.symm
  · have h5 := (hN m).2 h4
    rw [hn, Finset.mem_singleton] at h5
    exact h5

end PowerSums


/-! ### The application in two dimensions -/

section Applications

variable {α : Type*} {l : Filter α}

/-- The bound (4.15) gives a bound `exp (C L²)` on every compact set. -/
lemma bound_of_im_sq {Z : ℝ → ℂ → ℂ} {c : ℝ}
    (hbd : ∀ᶠ L : ℝ in atTop, ∀ z : ℂ, ‖Z L z‖ ≤ Real.exp (c * z.im ^ 2 * L ^ 2)) {K : Set ℂ} (hK : IsCompact K) :
    ∃ C, ∀ᶠ L : ℝ in atTop, ∀ z ∈ K, ‖Z L z‖ ≤ Real.exp (C * L ^ 2) := by
  obtain ⟨M, hM⟩ := (hK.image Complex.continuous_im).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨|c| * M ^ 2, ?_⟩
  filter_upwards [hbd] with L hL z hz
  refine (hL z).trans (Real.exp_le_exp.2 ?_)
  have h7 : |z.im| ≤ M := by
    have := hM (mem_image_of_mem _ hz)
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
  have h8 : z.im ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h7 2
  have h9 : c * z.im ^ 2 ≤ |c| * M ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left h8 (abs_nonneg _))
  exact mul_le_mul_of_nonneg_right h9 (sq_nonneg _)

/-- **Two dimensions: the infinite volume at one coupling (Section 4.2, Step 3).** `Z L` are the partition functions on
tori of the side `L`, as functions of the constant `ζ`. Hypotheses, for large `L`:
* `hZ`: the two statements of Theorem 1 in the form `LeeYang`, and `Z L` does not vanish identically;
* `hbd`: `|Z L(ζ)| ≤ exp (c (Im ζ)² L²)`, Eq. (4.15);
* `hdisc`: no zeros with `|ζ| < ρ`; `hlim`: `L⁻² log |Z L|` converges at the real points of this disc (Proposition 4).
Conclusion: there is an analytic function `F` on the union of the disc `|ζ| < ρ` and the half-planes `Im ζ ≠ 0`, real at
real points, that is the limit of `-L⁻² log Z L`: `-L⁻² log |Z L| → Re F` at every point, and branches of `-L⁻² log Z L`
converge to `F` locally uniformly. `Im F' ≥ 0` for `Im ζ > 0`, and `Re F(ζ) ≥ -c (Im ζ)²`. -/
theorem energy_two_dim {Z : ℝ → ℂ → ℂ} {c ρ : ℝ} (hρ : 0 < ρ)
    (hZ : ∀ᶠ L in atTop, LeeYang (Z L) ∧ ∃ z, Z L z ≠ 0)
    (hbd : ∀ᶠ L : ℝ in atTop, ∀ z : ℂ, ‖Z L z‖ ≤ Real.exp (c * z.im ^ 2 * L ^ 2))
    (hdisc : ∀ᶠ L : ℝ in atTop, ∀ z : ℂ, ‖z‖ < ρ → Z L z ≠ 0)
    (hlim : ∀ x : ℝ, |x| < ρ → ∃ a, Tendsto (fun L : ℝ => (L ^ 2)⁻¹ * Real.log ‖Z L x‖) atTop (𝓝 a)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (discAndHalfPlanes ρ) ∧ (∀ x : ℝ, |x| < ρ → (F x).im = 0) ∧
      (∀ z ∈ discAndHalfPlanes ρ,
        Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖Z L z‖)) atTop (𝓝 (F z).re)) ∧
      (∃ B : ℝ → ℂ → ℂ, TendstoLocallyUniformlyOn B F atTop (discAndHalfPlanes ρ) ∧
        ∀ K ⊆ discAndHalfPlanes ρ, IsCompact K → ∀ᶠ L : ℝ in atTop, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ K,
          DifferentiableAt ℂ (B L) z ∧ Z L z = c * Complex.exp (-(((L ^ 2 : ℝ) : ℂ) * B L z))) ∧
      (∀ z : ℂ, 0 < z.im → 0 ≤ (deriv F z).im) ∧
      ((∀ z : ℂ, 0 < z.im → 0 < (deriv F z).im) ∨ ∃ a b : ℝ, ∀ z ∈ discAndHalfPlanes ρ, F z = a * z + b) ∧
      ∀ z ∈ discAndHalfPlanes ρ, -(c * z.im ^ 2) ≤ (F z).re := by
  have hV : ∀ᶠ L : ℝ in atTop, (0 : ℝ) < L ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with L hL; positivity
  have hmem : ∀ x : ℝ, (x : ℂ) ∈ discAndHalfPlanes ρ ↔ |x| < ρ := fun x => by simp [discAndHalfPlanes]
  obtain ⟨F, h1, h2, h3, h4, h5, h6⟩ := limit_of_leeYang (l := atTop) (discAndHalfPlanesMap hρ)
    (fun z hz => Or.inl hz) (V := fun L : ℝ => L ^ 2) (Z := Z) hV hZ
    (fun K _ hK => hdisc.mono fun L hL x hx => hL x (by rw [Complex.norm_real]; exact (hmem x).1 (hK x hx)))
    (fun K _ hK => bound_of_im_sq hbd hK) hρ (fun x hx _ => hlim x (by simpa using hx))
  refine ⟨F, h1, fun x hx => h2 x ((hmem x).2 hx), h3, h4, h5, h6, fun z hz => ?_⟩
  refine ge_of_tendsto (h3 z hz) ?_
  have hnz : ∀ᶠ L in atTop, Z L z ≠ 0 := by
    by_cases hz' : z.im = 0
    · filter_upwards [hdisc] with L hL
      refine hL z ?_
      rw [show z = ((z.re : ℝ) : ℂ) from Complex.ext rfl (by simpa using hz'), Complex.norm_real]
      exact hz.resolve_left (not_not.2 hz')
    · filter_upwards [hZ] with L hL
      exact hL.1.ne_zero hL.2 hz'
  filter_upwards [hbd, hV, hnz] with L hL hVL hne
  have h7 : Real.log ‖Z L z‖ ≤ c * z.im ^ 2 * L ^ 2 := by
    rw [Real.log_le_iff_le_exp (norm_pos_iff.2 hne)]; exact hL z
  have h8 : (L ^ 2)⁻¹ * Real.log ‖Z L z‖ ≤ (L ^ 2)⁻¹ * (c * z.im ^ 2 * L ^ 2) := by gcongr
  have h9 : (L ^ 2)⁻¹ * (c * z.im ^ 2 * L ^ 2) = c * z.im ^ 2 := by
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ hVL.ne', mul_one]
  linarith

/-! ### Checks of the hypotheses -/

/-- The second statement of Theorem 1 is needed in `limit_of_leeYang`: the functions `exp (-n λ³)` have no zeros at all, are
positive on the real axis and at most `exp (C n)` on compact sets, and their energy is `λ³`, whose derivative has a
negative imaginary part at some points of the upper half-plane. -/
theorem sign_needed : ∃ Z : ℕ → ℂ → ℂ, (∀ n, Differentiable ℂ (Z n)) ∧ (∀ n z, Z n (conj z) = conj (Z n z)) ∧
    (∀ n z, Z n z ≠ 0) ∧ (∀ n, ∀ x : ℝ, 0 < (Z n x).re) ∧
    (∀ K : Set ℂ, IsCompact K → ∃ C, ∀ n, ∀ z ∈ K, ‖Z n z‖ ≤ Real.exp (C * n)) ∧
    (∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => -((n : ℝ)⁻¹ * Real.log (Z n x).re)) atTop (𝓝 (x ^ 3))) ∧
    ∃ z : ℂ, 0 < z.im ∧ (deriv (fun z : ℂ => z ^ 3) z).im < 0 := by
  have hre : ∀ (n : ℕ) (x : ℝ), (Complex.exp (-((n : ℂ) * (x : ℂ) ^ 3))).re = Real.exp (-(n * x ^ 3)) := fun n x => by
    rw [show -((n : ℂ) * (x : ℂ) ^ 3) = ((-(n * x ^ 3) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  refine ⟨fun n z => Complex.exp (-(n * z ^ 3)), fun n => by fun_prop, fun n z => ?_, fun n z => Complex.exp_ne_zero _,
    fun n x => ?_, fun K hK => ?_, fun x hx => ?_, ⟨-1 + Complex.I, by simp, ?_⟩⟩
  · rw [← Complex.exp_conj]; simp
  · rw [hre]; exact Real.exp_pos _
  · obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨M ^ 3, fun n z hz => ?_⟩
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    have h1 : ‖z‖ ≤ M := by simpa using hM hz
    rw [norm_neg, norm_mul, Complex.norm_natCast, norm_pow, mul_comm]
    gcongr
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hre, Real.log_exp]; field_simp
  · rw [show deriv (fun z : ℂ => z ^ 3) (-1 + Complex.I) = 3 * (-1 + Complex.I) ^ 2 by simp]
    rw [pow_two, Complex.mul_im, Complex.mul_im]
    simp
    norm_num

end Applications


/-! ### Examples that satisfy the hypotheses -/

section Examples

lemma normSq_cos (z : ℂ) : Complex.normSq (Complex.cos z) = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h1 : Complex.cos z = ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ) + ((-(Real.sin z.re * Real.sinh z.im) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_eq z]; push_cast; ring
  rw [h1, Complex.normSq_add_mul_I]
  have h2 := Real.cosh_sq z.im
  have h3 := Real.sin_sq_add_cos_sq z.re
  have h4 : Real.sin z.re ^ 2 = 1 - Real.cos z.re ^ 2 := by linarith
  calc (Real.cos z.re * Real.cosh z.im) ^ 2 + (-(Real.sin z.re * Real.sinh z.im)) ^ 2
      = Real.cos z.re ^ 2 * Real.cosh z.im ^ 2 + Real.sin z.re ^ 2 * Real.sinh z.im ^ 2 := by ring
    _ = _ := by rw [h2, h4]; ring

/-- The cosine has the Lee–Yang property. -/
lemma leeYang_cos : LeeYang Complex.cos where
  differentiable := Complex.differentiable_cos
  symm z := by rw [Complex.cos_conj]
  mono z hz s hs := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, normSq_cos, normSq_cos]
    have h1 : (z + s * Complex.I).re = z.re := by simp
    have h2 : (z + s * Complex.I).im = z.im + s := by simp
    rw [h1, h2]
    have h3 : 0 ≤ Real.sinh z.im := Real.sinh_nonneg_iff.2 hz.le
    have h4 : Real.sinh z.im ≤ Real.sinh (z.im + s) := Real.sinh_le_sinh.2 (by linarith)
    have h5 := pow_le_pow_left₀ h3 h4 2
    linarith

lemma LeeYang.pow {f : ℂ → ℂ} (hf : LeeYang f) (n : ℕ) : LeeYang fun z => f z ^ n where
  differentiable := hf.differentiable.pow n
  symm z := by rw [hf.symm, map_pow]
  mono z hz s hs := by
    rw [norm_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf.mono z hz s hs) n

/-- **The hypotheses of `energy_two_dim` are consistent**: `Z L = (cos ζ)^⌊L²⌋`, `c = 1/2`, `ρ = 1`, with all zeros at `π/2 + π k`. -/
theorem consistent_two_dim : ∃ Z : ℝ → ℂ → ℂ, (∀ᶠ L in atTop, LeeYang (Z L) ∧ ∃ z, Z L z ≠ 0) ∧
    (∀ᶠ L : ℝ in atTop, ∀ z : ℂ, ‖Z L z‖ ≤ Real.exp (1 / 2 * z.im ^ 2 * L ^ 2)) ∧
    (∀ᶠ L : ℝ in atTop, ∀ z : ℂ, ‖z‖ < 1 → Z L z ≠ 0) ∧
    ∀ x : ℝ, |x| < 1 → Tendsto (fun L : ℝ => (L ^ 2)⁻¹ * Real.log ‖Z L x‖) atTop (𝓝 (Real.log |Real.cos x|)) := by
  refine ⟨fun L z => Complex.cos z ^ ⌊L ^ 2⌋₊, Eventually.of_forall fun L => ⟨leeYang_cos.pow _, 0, by simp⟩,
    Eventually.of_forall fun L z => ?_, Eventually.of_forall fun L z hz => ?_, fun x _ => ?_⟩
  · have h1 : ‖Complex.cos z‖ ≤ Real.exp (z.im ^ 2 / 2) := by
      refine le_trans (le_of_sq_le_sq ?_ (Real.cosh_pos z.im).le) (Real.cosh_le_exp_half_sq z.im)
      rw [Complex.sq_norm, normSq_cos, Real.cosh_sq]
      have := Real.cos_sq_le_one z.re
      linarith
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h2 := Nat.floor_le (sq_nonneg L)
    have h3 : 0 ≤ z.im ^ 2 / 2 := by positivity
    calc (⌊L ^ 2⌋₊ : ℝ) * (z.im ^ 2 / 2) ≤ L ^ 2 * (z.im ^ 2 / 2) := mul_le_mul_of_nonneg_right h2 h3
      _ = _ := by ring
  · refine pow_ne_zero _ fun h => ?_
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
    have h1 : z = (((2 * k + 1) * Real.pi / 2 : ℝ) : ℂ) := by rw [hk]; push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two] at hz
    have h2 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
      have h3 : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs (by omega)
      exact_mod_cast h3
    have h4 := Real.two_le_pi
    have h5 : Real.pi ≤ |2 * (k : ℝ) + 1| * Real.pi := le_mul_of_one_le_left Real.pi_pos.le h2
    linarith
  · have h1 : Tendsto (fun L : ℝ => (⌊L ^ 2⌋₊ : ℝ) / L ^ 2) atTop (𝓝 1) :=
      (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_pow_atTop two_ne_zero)
    have h2 := h1.mul_const (Real.log |Real.cos x|)
    rw [one_mul] at h2
    refine h2.congr fun L => ?_
    rw [norm_pow, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs, Real.log_pow]
    ring

end Examples

end FreeEnergy
