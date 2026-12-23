import CriticalDroplets.LeeYangCubic
import CriticalDroplets.FreeEnergyLimit
import CriticalDroplets.FalseVacuumDirection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Convex.PathConnected

/-!
# Theorem 1 for the partition functions of `φ³` theory, and Theorem 3 (a), (b), (c)

Partition functions with a cubic potential and imaginary coupling have only real zeros in the linear coupling `λ`
(`LeeYangCubic`), and partition functions with this property have an analytic free energy off the real axis (`FreeEnergyLimit`).
In one and two dimensions the direction of real coupling lies in the half-plane `Im λ > 0` (`FalseVacuumDirection`). This file
joins the three statements.

* `leeYang_ringZ`, `ringZ_indep`: one dimension. The integrals over closed paths (3.10) have the form (2.2), so that they have only real zeros, and they do not depend on the line of integration.
  Theorem 2 is proved in `OscillatorTheorem`.
* `false_vacuum_two_dim`: two dimensions, Theorem 3 (a), (b), (c). The energy density continues analytically from weak imaginary
  coupling to real coupling at every strength. The cut ends at a finite number `λ₀`, at which the free energy is singular. It is finite because `Φ(λ) ≃ (2/(3√3)) λ^(3/2)` for `λ → +∞`
  (`free_energy_asymptotics`), whereas an entire function `Φ` would be a polynomial of degree at most two (`affine_of_im_nonneg`, `not_quadratic`).

Every input of `false_vacuum_two_dim` that is not proved here is a hypothesis of the theorem and is described in its documentation: the continuum limit of the lattice partition
functions, two constants of the free field on the lattice, and the convergent expansion at weak coupling (Proposition 4). They are proved in `TorusFieldLimit`, `TorusFieldConstants`,
and `WeakCouplingTheorem`, so that `ClusterExpansion.theorem_three` has no hypothesis.

What is proved on the way: the partition functions on the
lattice torus are of the form (2.2) (`leeYang_latticeZ`); the bound (4.15) holds on the lattice (`norm_latticeZ_le`); the shift of the field
is an identity on the lattice (`lattice_shift`); one function describes all couplings, Eq. (4.16) (`change_of_units`); and an entire
function that is real on the real axis and has a nonnegative imaginary part in the upper half-plane is affine (`affine_of_im_nonneg`).

| symbol | meaning |
|---|---|
| `ringZ n T κ λ` | integral over closed paths with `n` steps, Eq. (3.10) |
| `latticeZ m a g v ζ` | partition function on the lattice torus with `m²` sites and spacing `a` |
| `latticeN m a` | the same for the free field |
| `lamR b`, `lam ρ α`, `lamW w` | `λ(b)` for real `b`, for `b = ρ e^{iα}`, and as a function of `w = log b` |
| `physicalRegion b₀` | the region `-π ≤ arg b < 0` and the segment `0 < b ≤ b₀` in the plane of `w = log b` |
| `energyW Φ w` | the continued energy density at `b = e^w` |
-/

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate
open LeeYangCubic FreeEnergy

set_option linter.unusedSectionVars false

namespace FalseVacuum

/-! ### Joining the two parts -/

section Join

variable {ι : Type*} [Fintype ι]

/-- **Partition functions with a cubic potential have the Lee–Yang property** as functions of a common linear coupling
`z` (fields `h x = -i g x (r x + z)` with real `r x`). -/
theorem leeYang_Zc {M : ι → ι → ℝ} (hM : ∀ x y, M x y = M y x) (hoff : ∀ x y, x ≠ y → M x y ≤ 0)
    {g : ι → ℝ} (hg : ∀ x, 0 < g x) {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hs : Stable M g κ ε) (r : ι → ℝ) :
    LeeYang fun z : ℂ => Zc M g κ fun x => -(Complex.I * g x * (r x + z)) where
  differentiable := by
    have h1 := differentiable_Zc hε hs (fun x => -(Complex.I * g x * r x)) (fun x => -(Complex.I * g x))
    have h2 : (fun z : ℂ => Zc M g κ fun x => -(Complex.I * g x * (r x + z))) =
        fun z : ℂ => Zc M g κ fun x => -(Complex.I * g x * r x) + z * -(Complex.I * g x) := by
      ext z; congr 1; ext x; ring
    rw [h2]; exact h1
  symm z := by
    rw [← Zc_symm]
    congr 1; ext x
    rw [map_neg, map_mul, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    ring
  mono z hz s hs' := by
    have h1 := normSq_mono hM hoff hg hκ hε hs (h := fun x => -(Complex.I * g x * (r x + z))) (fun x => by
      rw [Complex.neg_re, mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul]
      have : 0 < g x * z.im := mul_pos (hg x) hz
      simpa using this) (v := g) (fun x => (hg x).le) hs'
    have h2 : (fun x => -(Complex.I * g x * (r x + z)) + (s : ℂ) * g x) =
        fun x => -(Complex.I * g x * (r x + (z + s * Complex.I))) := by
      ext x; linear_combination (g x : ℂ) * s * Complex.I_sq
    rw [h2, ← Complex.sq_norm, ← Complex.sq_norm] at h1
    exact le_of_sq_le_sq h1 (norm_nonneg _)

end Join

/-! ### Theorem of Vitali on the cut planes -/

section VitaliOn

variable {α : Type*} {l : Filter α}

/-- Theorem of Vitali on a domain with a map from the disc: locally bounded analytic functions that converge at the real
points near `x₀` converge locally uniformly. -/
theorem vitali_on [l.NeBot] {U : Set ℂ} {x₀ : ℝ} (m : DiscMap U x₀) {f : α → ℂ → ℂ}
    (hf : ∀ᶠ n in l, DifferentiableOn ℂ (f n) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ C, ∀ᶠ n in l, ∀ z ∈ K, ‖f n z‖ ≤ C) {ε : ℝ} (hε : 0 < ε)
    (hlim : ∀ x : ℝ, |x - x₀| < ε → (x : ℂ) ∈ U → ∃ a, Tendsto (fun n => f n x) l (𝓝 a)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ TendstoLocallyUniformlyOn f F l U := by
  have hψat : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ m.ψ z := fun z hz =>
    m.ψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hmem : ∀ t : ℝ, |t| < 1 → (t : ℂ) ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff, Complex.norm_real]; exact ht
  have hreal : ∀ t : ℝ, |t| < 1 → m.ψ t = (((m.ψ t).re : ℝ) : ℂ) := fun t ht =>
    Complex.ext rfl (by simpa using m.ψ_real t ht)
  -- the interval on which the functions converge
  obtain ⟨δ, hδ, hδ1, h4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ a, Tendsto (fun n => f n (m.ψ t)) l (𝓝 a) := by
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
    have ht1 : |t| < 1 := by rw [abs_of_pos ht0]; exact ht.trans_le (min_le_right _ _)
    have h7 := h6 (x := t) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht0]; exact ht.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at h7
    obtain ⟨a, ha⟩ := hlim _ h7 (by rw [← hreal t ht1]; exact m.ψ_maps (hmem t ht1))
    refine ⟨a, ?_⟩
    rwa [← hreal t ht1] at ha
  obtain ⟨F, hF, hloc⟩ := vitali (φ := l) (f := fun n z => f n (m.ψ z)) (r := 1) hδ (fun s hs => by
      filter_upwards [hf] with n hn
      exact hn.comp (m.ψ_diff.mono (ball_subset_ball hs.le)) fun z hz => m.ψ_maps (ball_subset_ball hs.le hz))
    (fun s hs => by
      have h1 : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs
      obtain ⟨C, hC⟩ := hb (m.ψ '' closedBall 0 s) ((image_mono h1).trans m.ψ_maps.image_subset)
        ((isCompact_closedBall 0 s).image_of_continuousOn (m.ψ_diff.continuousOn.mono h1))
      exact ⟨C, hC.mono fun n hn z hz => hn _ (mem_image_of_mem _ (ball_subset_closedBall hz))⟩) h4
  refine ⟨F ∘ m.w, hF.comp m.w_diff m.w_maps, ?_⟩
  refine (hloc.comp m.w m.w_maps m.w_diff.continuousOn).congr fun n z hz => ?_
  simp only [Function.comp_apply]
  rw [m.ψ_w z hz]

/-- Two analytic functions on a connected domain that agree at the real points near `x₀` agree. -/
lemma eqOn_of_real {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    (hG : DifferentiableOn ℂ G U) {x₀ ε : ℝ} (hx₀ : (x₀ : ℂ) ∈ U) (hε : 0 < ε)
    (h : ∀ x : ℝ, |x - x₀| < ε → (x : ℂ) ∈ U → F x = G x) : EqOn F G U := by
  refine (hF.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hG.analyticOnNhd hU) hUc hx₀ ?_
  have h2 : Tendsto (fun s : ℝ => ((x₀ + s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun s : ℝ => ((x₀ + s : ℝ) : ℂ) := by fun_prop
      have h4 := h3.tendsto 0
      rw [add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs h4
      have hs0 : (0 : ℝ) < s := hs
      have h5 : ((x₀ + s : ℝ) : ℂ) = x₀ := h4
      have h6 : x₀ + s = x₀ := by exact_mod_cast h5
      linarith
  refine h2.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT hε, h2.eventually (nhdsWithin_le_nhds (hU.mem_nhds hx₀))] with s hs hsU
  exact h _ (by rw [add_sub_cancel_left, abs_of_pos hs.1]; exact hs.2) hsU

/-- Entire functions that are locally bounded, uniformly in `n`, and converge at every point have an entire limit, and
they converge locally uniformly. -/
lemma entire_of_tendsto {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} (hd : ∀ n, Differentiable ℂ (f n)) {B : ℝ → ℝ}
    (hb : ∀ n z r, ‖z‖ < r → ‖f n z‖ ≤ B r) (hlim : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (F z))) :
    Differentiable ℂ F ∧ TendstoLocallyUniformlyOn f F atTop univ := by
  have key : ∀ r : ℝ, DifferentiableOn ℂ F (ball 0 r) ∧ TendstoLocallyUniformlyOn f F atTop (ball 0 r) := by
    intro r
    obtain ⟨F', h1, h2⟩ := vitali (φ := atTop) (f := f) (r := r) (δ := 1) one_pos
      (fun s _ => Eventually.of_forall fun n => (hd n).differentiableOn)
      (fun s _ => ⟨B s, Eventually.of_forall fun n z hz => hb n z s (mem_ball_zero_iff.1 hz)⟩)
      (fun t _ _ => ⟨_, hlim t⟩)
    have h3 : EqOn F' F (ball 0 r) := fun z hz => tendsto_nhds_unique (h2.tendsto_at hz) (hlim z)
    exact ⟨h1.congr fun z hz => (h3 hz).symm, h2.congr_right h3⟩
  have hmem : ∀ z : ℂ, z ∈ ball (0 : ℂ) (‖z‖ + 1) := fun z => mem_ball_zero_iff.2 (lt_add_one _)
  refine ⟨fun z => (key (‖z‖ + 1)).1.differentiableAt (isOpen_ball.mem_nhds (hmem z)), fun u hu z _ => ?_⟩
  obtain ⟨t, ht, h1⟩ := (key (‖z‖ + 1)).2 u hu z (hmem z)
  rw [isOpen_ball.nhdsWithin_eq (hmem z)] at ht
  exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h1⟩

end VitaliOn


/-! ### One dimension: integrals over closed paths -/

section Ring

variable (n : ℕ) [NeZero n]

/-- Eq. (3.10): the integral over closed paths of the length `T` with `n` steps of the length `τ = T/n`,
`(4πτ)^(-n/2) ∫ ∏ dφ_j exp {-∑ [(φ_{j+1} - φ_j)²/(4τ) + i τ (φ_j³ + λ φ_j)]}`, `φ_j ∈ ℝ - i κ`. The sites are the numbers
modulo `n`. -/
noncomputable def ringZ (T κ : ℝ) (lam : ℂ) : ℂ :=
  (((4 * Real.pi * (T / n)) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ∫ χ : ZMod n → ℝ, Complex.exp (-∑ j,
    ((((χ (j + 1) : ℂ) - κ * Complex.I) - ((χ j : ℂ) - κ * Complex.I)) ^ 2 / (4 * (T / n : ℝ)) +
      Complex.I * (T / n : ℝ) * (((χ j : ℂ) - κ * Complex.I) ^ 3 + lam * ((χ j : ℂ) - κ * Complex.I))))

/-- The matrix of the quadratic form of the ring. -/
noncomputable def ringM (τ : ℝ) (x y : ZMod n) : ℝ :=
  1 / (2 * τ) * ((if x = y then 2 else 0) - (if y = x + 1 then 1 else 0) - (if x = y + 1 then 1 else 0))

lemma ringM_symm (τ : ℝ) (x y : ZMod n) : ringM n τ x y = ringM n τ y x := by
  rw [ringM, ringM]
  by_cases h : x = y
  · rw [h]
  · have h' : ¬ y = x := fun h1 => h h1.symm
    simp only [h, h', ite_false]; ring

lemma ringM_nonpos {τ : ℝ} (hτ : 0 < τ) (x y : ZMod n) (h : x ≠ y) : ringM n τ x y ≤ 0 := by
  rw [ringM]
  simp only [h, ite_false]
  have h1 : (0 : ℝ) ≤ if y = x + 1 then 1 else 0 := by split_ifs <;> norm_num
  have h2 : (0 : ℝ) ≤ if x = y + 1 then 1 else 0 := by split_ifs <;> norm_num
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

lemma quad_ringM {τ : ℝ} (hτ : 0 < τ) (φ : ZMod n → ℂ) :
    quad (ringM n τ) φ = ∑ j, (φ (j + 1) - φ j) ^ 2 / (4 * (τ : ℂ)) := by
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have h1 : ∀ x y, (ringM n τ x y : ℂ) * (φ x * φ y) = 1 / (2 * (τ : ℂ)) * ((if x = y then 2 * φ x ^ 2 else 0) -
      (if y = x + 1 then φ x * φ y else 0) - (if x = y + 1 then φ x * φ y else 0)) := fun x y => by
    rw [ringM]
    by_cases h : x = y
    · subst h; simp only [ite_true]; split_ifs <;> push_cast <;> ring
    · simp only [h, ite_false]; split_ifs <;> push_cast <;> ring
  have h2 : ∑ x, ∑ y, (if x = y + 1 then φ x * φ y else 0) = ∑ x, φ x * φ (x + 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ (y + 1)]
    simp only [Finset.mem_univ, ite_true]; ring
  have h3 : ∑ x, ∑ y, (if y = x + 1 then φ x * φ y else 0) = ∑ x, φ x * φ (x + 1) :=
    Finset.sum_congr rfl fun x _ => by rw [Finset.sum_ite_eq' Finset.univ (x + 1)]; simp
  have h4 : ∑ x, ∑ y, (if x = y then 2 * φ x ^ 2 else 0) = 2 * ∑ x, φ x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp
  have h5 : ∑ x, φ (x + 1) ^ 2 = ∑ x, φ x ^ 2 := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun x => φ x ^ 2
  have h6 : ∑ j, (φ (j + 1) - φ j) ^ 2 / (4 * (τ : ℂ)) = (2 * ∑ x, φ x ^ 2 - 2 * ∑ x, φ x * φ (x + 1)) / (4 * (τ : ℂ)) := by
    rw [← Finset.sum_div]
    congr 1
    have h7 : ∀ j, (φ (j + 1) - φ j) ^ 2 = φ (j + 1) ^ 2 + φ j ^ 2 - 2 * (φ j * φ (j + 1)) := fun j => by ring
    simp_rw [h7]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h5, ← Finset.mul_sum]; ring
  rw [quad]
  simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h2, h3, h4, h6]
  field_simp; ring

lemma quadR_ringM_nonneg {τ : ℝ} (hτ : 0 < τ) (χ : ZMod n → ℝ) : 0 ≤ quadR (ringM n τ) χ := by
  have h1 := quad_ringM n hτ fun x => (χ x : ℂ)
  have h2 : quad (ringM n τ) (fun x => (χ x : ℂ)) = ((quadR (ringM n τ) χ : ℝ) : ℂ) := by
    rw [quad, quadR]; push_cast; rfl
  have h3 : ∑ j, ((χ (j + 1) : ℂ) - χ j) ^ 2 / (4 * (τ : ℂ)) = ((∑ j, (χ (j + 1) - χ j) ^ 2 / (4 * τ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h2, h3] at h1
  have h4 : quadR (ringM n τ) χ = ∑ j, (χ (j + 1) - χ j) ^ 2 / (4 * τ) := by exact_mod_cast h1
  rw [h4]
  exact Finset.sum_nonneg fun j _ => by positivity

/-- The integral over closed paths is a partition function of the form (2.2) for a ring with ferromagnetic couplings
between neighbours. -/
lemma ringZ_eq {T : ℝ} (hT : 0 < T) (κ : ℝ) (lam : ℂ) :
    ringZ n T κ lam = (((4 * Real.pi * (T / n)) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      Zc (ringM n (T / n)) (fun _ => T / n) κ fun _ => -(Complex.I * (T / n : ℝ) * ((0 : ℝ) + lam)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hτ : 0 < T / n := by positivity
  rw [ringZ, Zc]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  rw [cubic, gauss, ← Complex.exp_add, quad_ringM n hτ]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [shift]
  push_cast
  ring

/-- **Step 1 for finite `n`.** The integrals over closed paths have the Lee–Yang property. -/
theorem leeYang_ringZ {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) : LeeYang (ringZ n T κ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hτ : 0 < T / n := by positivity
  have h1 := (leeYang_Zc (ringM_symm n (T / n)) (ringM_nonpos n hτ) (g := fun _ => T / n) (fun _ => hτ) hκ.le
    (ε := 3 * κ * (T / n)) (by positivity) (fun χ => by
      have h2 := quadR_ringM_nonneg n hτ χ
      rw [LeeYangCubic.sq, ← Finset.mul_sum]; nlinarith) (fun _ => (0 : ℝ))).const_mul ((4 * Real.pi * (T / n)) ^ (-(n : ℝ) / 2))
  have h2 : ringZ n T κ = fun z => (((4 * Real.pi * (T / n)) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      Zc (ringM n (T / n)) (fun _ => T / n) κ fun _ => -(Complex.I * (T / n : ℝ) * ((0 : ℝ) + z)) := by
    ext z; exact ringZ_eq n hT κ z
  rw [h2]; exact h1

end Ring

end FalseVacuum

open scoped ComplexConjugate ENNReal

namespace FalseVacuum

/-! ### The line of integration -/

section RingLine

variable (n : ℕ) [NeZero n]

/-- The integrals over closed paths do not depend on the line of integration. -/
lemma ringZ_indep {T κ κ' : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hκ' : 0 < κ') (lam : ℂ) : ringZ n T κ lam = ringZ n T κ' lam := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hτ : 0 < T / n := by positivity
  have hst : ∀ κ : ℝ, 0 < κ → Stable (ringM n (T / n)) (fun _ => T / n) κ (3 * κ * (T / n)) := fun κ hκ χ => by
    have h2 := quadR_ringM_nonneg n hτ χ
    rw [LeeYangCubic.sq, ← Finset.mul_sum]; nlinarith
  obtain ⟨h, hh⟩ : ∃ h : ZMod n → ℂ, h = fun _ => -(Complex.I * (T / n : ℝ) * ((0 : ℝ) + lam)) := ⟨_, rfl⟩
  have key : ∀ κ κ' : ℝ, 0 < κ → κ ≤ κ' → Zc (ringM n (T / n)) (fun _ => T / n) κ h =
      Zc (ringM n (T / n)) (fun _ => T / n) κ' h := fun κ κ' hκ hle =>
    Zc_indep (ringM_symm n (T / n)) (fun _ => hτ) hκ.le hle (by positivity) (hst κ hκ) h
  have key' : Zc (ringM n (T / n)) (fun _ => T / n) κ h = Zc (ringM n (T / n)) (fun _ => T / n) κ' h := by
    rcases le_total κ κ' with hle | hle
    · exact key κ κ' hκ hle
    · exact (key κ' κ hκ' hle).symm
  rw [ringZ_eq n hT κ lam, ringZ_eq n hT κ' lam, ← hh, key']

end RingLine


/-! ### Bounded power sums, and the real part of the potential -/

section PowerSums

variable {ν : Type*}

/-- Bounded power sums belong to numbers in the closed unit disc: the radius of convergence of the series (3.11) is at least one. -/
lemma norm_le_one_of_bounded {μ : ν → ℂ} (h : Summable fun n => ‖μ n‖) {B : ℝ}
    (hB : ∀ᶠ k : ℕ in atTop, ‖∑' n, μ n ^ k‖ ≤ B) (n : ν) : ‖μ n‖ ≤ 1 := by
  refine le_of_forall_gt_imp_ge_of_dense fun q hq => SpectralDet.norm_le_of_eventually_le h (zero_lt_one.trans hq) ?_ n
  filter_upwards [hB, (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop B] with k h1 h2 using h1.trans h2

/-- The number `C_κ(λ)` of Eq. (3.8). -/
lemma potential_ge {κ : ℝ} (hκ : 0 < κ) (z : ℂ) (v : ℝ) :
    2 * κ * v ^ 2 - (z.im ^ 2 / (4 * κ) + κ * ‖z‖ + κ ^ 3) ≤ 3 * κ * v ^ 2 - v * z.im + κ * z.re - κ ^ 3 := by
  have h1 : 0 ≤ (2 * κ * v - z.im) ^ 2 / (4 * κ) := by positivity
  have h2 : (2 * κ * v - z.im) ^ 2 / (4 * κ) = κ * v ^ 2 - v * z.im + z.im ^ 2 / (4 * κ) := by field_simp; ring
  have h3 : -(κ * ‖z‖) ≤ κ * z.re := by
    have := neg_le_of_abs_le (Complex.abs_re_le_norm z)
    nlinarith
  linarith

end PowerSums


/-! ### Two dimensions: the lattice on the torus -/

section Grad

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The matrix of `½ ∑ (φ (x + e) - φ x)²`. -/
def gradM (e x y : G) : ℝ := (if x = y then 2 else 0) - (if y = x + e then 1 else 0) - (if x = y + e then 1 else 0)

lemma gradM_symm (e x y : G) : gradM e x y = gradM e y x := by
  rw [gradM, gradM]
  by_cases h : x = y
  · rw [h]
  · have h' : ¬ y = x := fun h1 => h h1.symm
    simp only [h, h', ite_false]; ring

lemma gradM_nonpos (e x y : G) (h : x ≠ y) : gradM e x y ≤ 0 := by
  rw [gradM]
  simp only [h, ite_false]
  have h1 : (0 : ℝ) ≤ if y = x + e then 1 else 0 := by split_ifs <;> norm_num
  have h2 : (0 : ℝ) ≤ if x = y + e then 1 else 0 := by split_ifs <;> norm_num
  linarith

lemma quad_gradM (e : G) (φ : G → ℂ) : quad (gradM e) φ = 1 / 2 * ∑ x, (φ (x + e) - φ x) ^ 2 := by
  have h1 : ∀ x y, (gradM e x y : ℂ) * (φ x * φ y) = (if x = y then 2 * φ x ^ 2 else 0) -
      (if y = x + e then φ x * φ y else 0) - (if x = y + e then φ x * φ y else 0) := fun x y => by
    rw [gradM]
    by_cases h : x = y
    · subst h; simp only [ite_true]; split_ifs <;> push_cast <;> ring
    · simp only [h, ite_false]; split_ifs <;> push_cast <;> ring
  have h2 : ∑ x, ∑ y, (if x = y + e then φ x * φ y else 0) = ∑ x, φ x * φ (x + e) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ (y + e)]
    simp only [Finset.mem_univ, ite_true]; ring
  have h3 : ∑ x, ∑ y, (if y = x + e then φ x * φ y else 0) = ∑ x, φ x * φ (x + e) :=
    Finset.sum_congr rfl fun x _ => by rw [Finset.sum_ite_eq' Finset.univ (x + e)]; simp
  have h4 : ∑ x, ∑ y, (if x = y then 2 * φ x ^ 2 else 0) = 2 * ∑ x, φ x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp
  have h5 : ∑ x, φ (x + e) ^ 2 = ∑ x, φ x ^ 2 := Equiv.sum_comp (Equiv.addRight e) fun x => φ x ^ 2
  have h7 : ∀ x, (φ (x + e) - φ x) ^ 2 = φ (x + e) ^ 2 + φ x ^ 2 - 2 * (φ x * φ (x + e)) := fun x => by ring
  rw [quad]
  simp_rw [h1, h7, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h2, h3, h4, h5, ← Finset.mul_sum]; ring

lemma quad_add (M M' : G → G → ℝ) (φ : G → ℂ) : quad (fun x y => M x y + M' x y) φ = quad M φ + quad M' φ := by
  rw [quad, quad, quad, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by push_cast; ring

end Grad

section Torus

variable (m : ℕ) [NeZero m]

/-- The sites of the torus. -/
abbrev Site := ZMod m × ZMod m

/-- The lattice form `½ ∑ x [(φ (x + e₁) - φ x)² + (φ (x + e₂) - φ x)² + μ (φ x)²]`. For `μ = a²` it is
`½ a² (φ, (-Δ + 1) φ)` on the lattice of spacing `a`, with mass one; for `μ = 0` it is the massless form. -/
noncomputable def latticeQ (μ : ℝ) (φ : Site m → ℂ) : ℂ :=
  1 / 2 * ∑ x, ((φ (x + (1, 0)) - φ x) ^ 2 + (φ (x + (0, 1)) - φ x) ^ 2 + μ * φ x ^ 2)

/-- The lattice form for real fields. -/
noncomputable def latticeQR (μ : ℝ) (χ : Site m → ℝ) : ℝ :=
  1 / 2 * ∑ x, ((χ (x + (1, 0)) - χ x) ^ 2 + (χ (x + (0, 1)) - χ x) ^ 2 + μ * χ x ^ 2)

lemma latticeQ_ofReal (μ : ℝ) (χ : Site m → ℝ) :
    latticeQ m μ (fun x => (χ x : ℂ)) = ((latticeQR m μ χ : ℝ) : ℂ) := by
  rw [latticeQ, latticeQR]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

/-- The partition function on the lattice with `m²` sites and spacing `a`, without its normalization (Section 4.2, Step 2):
`∫ ∏ dφ x exp {-½ a² (φ, (-Δ + 1) φ) - i g a² ∑ x [(φ x)³ - 3 v φ x + ζ φ x]}`, `φ x ∈ ℝ`. The number `v` is the variance in
the normal ordering. -/
noncomputable def latticeZ (a g v : ℝ) (ζ : ℂ) : ℂ :=
  ∫ χ : Site m → ℝ, Complex.exp (-latticeQ m (a ^ 2) (fun x => (χ x : ℂ)) -
    Complex.I * g * a ^ 2 * ∑ x, ((χ x : ℂ) ^ 3 - 3 * v * χ x + ζ * χ x))

/-- The partition function `∫ exp {-½ a² (φ, (-Δ + 1) φ)}` of the free field on the lattice. -/
noncomputable def latticeN (a : ℝ) : ℝ := ∫ χ : Site m → ℝ, Real.exp (-latticeQR m (a ^ 2) χ)

/-- The matrix of the lattice form. -/
noncomputable def torusM (μ : ℝ) : Site m → Site m → ℝ :=
  addDiag (fun x y => gradM ((1, 0) : Site m) x y + gradM ((0, 1) : Site m) x y) fun _ => μ

lemma quad_torusM (μ : ℝ) (φ : Site m → ℂ) : quad (torusM m μ) φ = latticeQ m μ φ := by
  rw [torusM, quad_addDiag, quad_add, quad_gradM, quad_gradM, latticeQ, ← mul_add, ← Finset.sum_add_distrib,
    Finset.sum_add_distrib (f := fun x => (φ (x + (1, 0)) - φ x) ^ 2 + (φ (x + (0, 1)) - φ x) ^ 2), mul_add]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma quadR_torusM (μ : ℝ) (χ : Site m → ℝ) : quadR (torusM m μ) χ = latticeQR m μ χ := by
  have h1 := quad_torusM m μ fun x => (χ x : ℂ)
  have h2 : quad (torusM m μ) (fun x => (χ x : ℂ)) = ((quadR (torusM m μ) χ : ℝ) : ℂ) := by
    rw [quad, quadR]; push_cast; rfl
  rw [h2, latticeQ_ofReal] at h1
  exact_mod_cast h1

lemma torusM_symm (μ : ℝ) (x y : Site m) : torusM m μ x y = torusM m μ y x := by
  rw [torusM, addDiag, addDiag, gradM_symm _ x y, gradM_symm _ x y]
  by_cases h : x = y
  · rw [h]
  · have h' : ¬ y = x := fun h1 => h h1.symm
    simp only [h, h', ite_false]

lemma torusM_nonpos (μ : ℝ) (x y : Site m) (h : x ≠ y) : torusM m μ x y ≤ 0 := by
  rw [torusM, addDiag]
  simp only [h, ite_false, add_zero]
  exact add_nonpos (gradM_nonpos _ x y h) (gradM_nonpos _ x y h)

lemma quadR_torusM_ge (μ : ℝ) (χ : Site m → ℝ) : μ / 2 * LeeYangCubic.sq χ ≤ quadR (torusM m μ) χ := by
  rw [quadR_torusM, latticeQR, LeeYangCubic.sq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  nlinarith [sq_nonneg (χ (x + (1, 0)) - χ x), sq_nonneg (χ (x + (0, 1)) - χ x)]

/-- The lattice partition function has the form (2.2). -/
lemma latticeZ_eq (a g v : ℝ) (ζ : ℂ) : latticeZ m a g v ζ =
    Zc (torusM m (a ^ 2)) (fun _ => g * a ^ 2) 0 fun _ => -(Complex.I * (g * a ^ 2 : ℝ) * ((-(3 * v) : ℝ) + ζ)) := by
  rw [latticeZ, Zc]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  have h0 : shift 0 χ = fun x => (χ x : ℂ) := by ext x; simp [shift]
  rw [cubic, gauss, ← Complex.exp_add, quad_torusM, h0]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast; ring

/-- **The partition function on the lattice has the Lee–Yang property in `ζ`.** -/
theorem leeYang_latticeZ {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (v : ℝ) : LeeYang (latticeZ m a g v) := by
  have h1 := leeYang_Zc (torusM_symm m (a ^ 2)) (torusM_nonpos m (a ^ 2)) (g := fun _ => g * a ^ 2)
    (fun _ => by positivity) le_rfl (ε := a ^ 2 / 2) (by positivity) (fun χ => by
      rw [mul_zero, zero_mul, add_zero]; exact quadR_torusM_ge m (a ^ 2) χ) (fun _ => -(3 * v))
  have h2 : latticeZ m a g v = fun z => Zc (torusM m (a ^ 2)) (fun _ => g * a ^ 2) 0
      fun _ => -(Complex.I * (g * a ^ 2 : ℝ) * ((-(3 * v) : ℝ) + z)) := by ext z; exact latticeZ_eq m a g v z
  rw [h2]; exact h1

lemma continuous_latticeQR (μ : ℝ) : Continuous (latticeQR m μ) := by
  have h : ∀ y : Site m, Continuous fun χ : Site m → ℝ => χ y := fun y => continuous_apply y
  unfold latticeQR
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)
  exact ((((h (x + (1, 0))).sub (h x)).pow 2).add (((h (x + (0, 1))).sub (h x)).pow 2)).add
    (continuous_const.mul ((h x).pow 2))

lemma card_site : (Fintype.card (Site m) : ℝ) = (m : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]; push_cast; ring

/-- The change of the lattice form under a translation of the field by a constant. -/
lemma latticeQR_sub_const (μ t : ℝ) (χ : Site m → ℝ) : latticeQR m μ (χ - fun _ => t) =
    latticeQR m μ χ - t * μ * ∑ x, χ x + 1 / 2 * μ * t ^ 2 * m ^ 2 := by
  rw [latticeQR, latticeQR]
  simp only [Pi.sub_apply]
  have h5 : ∀ x : Site m, (χ (x + (1, 0)) - t - (χ x - t)) ^ 2 + (χ (x + (0, 1)) - t - (χ x - t)) ^ 2 + μ * (χ x - t) ^ 2 =
      ((χ (x + (1, 0)) - χ x) ^ 2 + (χ (x + (0, 1)) - χ x) ^ 2 + μ * χ x ^ 2) - 2 * t * μ * χ x + μ * t ^ 2 := fun x => by
    ring
  rw [Finset.sum_congr rfl fun x _ => h5 x, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, card_site, ← Finset.mul_sum]
  ring

attribute [local irreducible] latticeQR latticeQ

lemma integrable_free {a : ℝ} (ha : 0 < a) :
    Integrable fun χ : Site m → ℝ => Real.exp (-latticeQR m (a ^ 2) χ) := by
  refine (integrable_dom (ι := Site m) (ε := a ^ 2 / 2) (by positivity) 0).mono' ?_ (Eventually.of_forall fun χ => ?_)
  · exact (Continuous.rexp (continuous_latticeQR m (a ^ 2)).neg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), zero_mul, add_zero, ← quadR_torusM]
    exact Real.exp_le_exp.2 (neg_le_neg (quadR_torusM_ge m (a ^ 2) χ))

lemma latticeN_pos {a : ℝ} (ha : 0 < a) : 0 < latticeN m a := integral_exp_pos (integrable_free m ha)

/-- The real part of the exponent on the lattice. -/
lemma re_exponent (a g v : ℝ) (ζ : ℂ) (χ : Site m → ℝ) :
    (Complex.I * g * a ^ 2 * ∑ x, ((χ x : ℂ) ^ 3 - 3 * v * χ x + ζ * χ x)).re = -(g * ζ.im * a ^ 2 * ∑ x, χ x) := by
  have h4 : Complex.I * g * a ^ 2 * ∑ x, ((χ x : ℂ) ^ 3 - 3 * v * χ x + ζ * χ x) =
      Complex.I * (((g * a ^ 2 : ℝ) : ℂ) * ∑ x, ((χ x : ℂ) ^ 3 - 3 * v * χ x + ζ * χ x)) := by push_cast; ring
  rw [h4, Complex.I_mul_re, Complex.im_ofReal_mul, Complex.im_sum]
  have h5 : ∀ x, ((χ x : ℂ) ^ 3 - 3 * v * χ x + ζ * χ x).im = ζ.im * χ x := fun x => by
    have h6 : (χ x : ℂ) ^ 3 - 3 * v * χ x = ((χ x ^ 3 - 3 * v * χ x : ℝ) : ℂ) := by push_cast; ring
    rw [h6, Complex.add_im, Complex.ofReal_im, zero_add, mul_comm ζ, Complex.im_ofReal_mul, mul_comm]
  rw [Finset.sum_congr rfl fun x _ => h5 x, ← Finset.mul_sum]
  ring

/-- **Eq. (4.15) on the lattice.** With `L = m a`: `|Z| ≤ exp (½ g² (Im ζ)² L²)` in units of the free field. The proof is a
translation of the field by the constant `g Im ζ`. -/
theorem norm_latticeZ_le (a g v : ℝ) (ζ : ℂ) :
    ‖latticeZ m a g v ζ‖ ≤ Real.exp (g ^ 2 / 2 * ζ.im ^ 2 * (m * a) ^ 2) * latticeN m a := by
  have h1 : ∀ χ : Site m → ℝ, ‖Complex.exp (-latticeQ m (a ^ 2) (fun x => (χ x : ℂ)) -
      Complex.I * g * a ^ 2 * ∑ x, ((χ x : ℂ) ^ 3 - 3 * v * χ x + ζ * χ x))‖ =
      Real.exp (g ^ 2 / 2 * ζ.im ^ 2 * (m * a) ^ 2) * Real.exp (-latticeQR m (a ^ 2) (χ - fun _ => g * ζ.im)) := by
    intro χ
    rw [Complex.norm_exp, ← Real.exp_add, Complex.sub_re, Complex.neg_re, latticeQ_ofReal, Complex.ofReal_re, re_exponent,
      latticeQR_sub_const]
    congr 1; ring
  have h2 : ∫ χ : Site m → ℝ, Real.exp (-latticeQR m (a ^ 2) (χ - fun _ => g * ζ.im)) = latticeN m a :=
    integral_sub_right_eq_self (μ := (volume : Measure (Site m → ℝ))) (fun χ => Real.exp (-latticeQR m (a ^ 2) χ))
      (fun _ => g * ζ.im)
  rw [latticeZ, ← h2, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  exact integral_congr_ae (Eventually.of_forall h1)

attribute [local semireducible] latticeQR latticeQ

/-- The massless theory with the coupling `γ` and the linear term `s`:
`∫ ∏ dχ x exp {-½ ∑ (∇χ)² - i γ ∑ x [(χ x)³ + s χ x]}` over a line `ℝ - i κ` with `κ > 0` (it does not matter which). -/
noncomputable def masslessZ (γ : ℝ) (s : ℂ) : ℂ :=
  Zc (torusM m 0) (fun _ => γ) 1 fun _ => -(Complex.I * γ * s)

/-- **The shift `φ = χ + i/(6 g)` on the lattice, Eqs. (4.4) and (4.16).** The theory with mass one is the massless theory
with the coupling `g a²` and the linear term `1/(12 g²) + ζ - 3 v`, up to an explicit factor. -/
theorem lattice_shift {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (v : ℝ) (ζ : ℂ) : latticeZ m a g v ζ =
    Complex.exp (((m * a) ^ 2 : ℝ) * (1 / (108 * (g : ℂ) ^ 2) + (ζ - 3 * v) / 6)) *
      masslessZ m (g * a ^ 2) (1 / (12 * (g : ℂ) ^ 2) + (ζ - 3 * v)) := by
  have hγ : 0 < g * a ^ 2 := by positivity
  have hstab : ∀ κ : ℝ, 0 < κ → Stable (torusM m 0) (fun _ => g * a ^ 2) κ (3 * κ * (g * a ^ 2)) := fun κ hκ χ => by
    have h1 := quadR_torusM_ge m 0 χ
    rw [zero_div, zero_mul] at h1
    rw [LeeYangCubic.sq, ← Finset.mul_sum]; nlinarith
  -- the line of integration
  have hind : masslessZ m (g * a ^ 2) (1 / (12 * (g : ℂ) ^ 2) + (ζ - 3 * v)) =
      Zc (torusM m 0) (fun _ => g * a ^ 2) (1 / (6 * g))
        fun _ => -(Complex.I * (g * a ^ 2 : ℝ) * (1 / (12 * (g : ℂ) ^ 2) + (ζ - 3 * v))) := by
    rw [masslessZ]
    have h6 : 0 < 1 / (6 * g) := by positivity
    rcases le_total 1 (1 / (6 * g)) with h | h
    · exact Zc_indep (torusM_symm m 0) (fun _ => hγ) zero_le_one h (by positivity) (hstab 1 one_pos) _
    · exact (Zc_indep (torusM_symm m 0) (fun _ => hγ) h6.le h (by positivity) (hstab _ h6) _).symm
  rw [hind, latticeZ, Zc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  beta_reduce
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [cubic, gauss, ← Complex.exp_add, ← Complex.exp_add, quad_torusM]
  congr 1
  -- the identity of the exponents, site by site
  have hcard : (((m * a) ^ 2 : ℝ) : ℂ) * (1 / (108 * (g : ℂ) ^ 2) + (ζ - 3 * v) / 6) =
      ∑ _x : Site m, (a : ℂ) ^ 2 * (1 / (108 * (g : ℂ) ^ 2) + (ζ - 3 * v) / 6) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card]; push_cast; ring
  rw [hcard, latticeQ, latticeQ]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shift]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  push_cast
  field_simp
  ring_nf
  simp only [hI2, hI3, hI4]
  ring

end Torus


/-! ### Two dimensions: the continuum limit and the units -/

section Continuum

/-- The value of `λ(b)` for real `b > 0`, Eq. (4.4). -/
noncomputable def lamR (b : ℝ) : ℝ := 1 / (12 * b) - 3 / (8 * Real.pi) * Real.log b

lemma lam_zero {b : ℝ} (hb : 0 < b) : lam b 0 = (lamR b : ℂ) := by
  rw [lam_eq b 0 hb, lamR, Real.cos_zero, Real.sin_zero]; simp

/-- `λ(b)` decreases on the positive axis. -/
lemma lamR_strictAnti : StrictAntiOn lamR (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have h1 : 1 / (12 * b) < 1 / (12 * a) := by gcongr
  have h2 : Real.log a < Real.log b := Real.log_lt_log ha' hab
  have h3 : 0 < 3 / (8 * Real.pi) := by have := Real.pi_pos; positivity
  rw [lamR, lamR]
  nlinarith

lemma continuousOn_lamR : ContinuousOn lamR (Ioi 0) := by
  intro b hb
  have hb0 : (0 : ℝ) < b := hb
  have h1 : (12 : ℝ) * b ≠ 0 := by positivity
  have h2 : ContinuousAt (fun b : ℝ => (12 : ℝ) * b) b := by fun_prop
  have h3 : ContinuousAt (fun b : ℝ => (1 : ℝ) / ((12 : ℝ) * b)) b :=
    ContinuousAt.div (f := fun _ : ℝ => (1 : ℝ)) (g := fun b : ℝ => (12 : ℝ) * b) continuousAt_const h2 h1
  have h4 : ContinuousAt (fun b : ℝ => 3 / (8 * Real.pi) * Real.log b) b :=
    ContinuousAt.mul (f := fun _ : ℝ => 3 / (8 * Real.pi)) (g := Real.log) continuousAt_const
      (Real.continuousAt_log hb0.ne')
  exact (h3.sub h4).continuousWithinAt

/-- `λ(b) → ∞` for `b → 0`. -/
lemma tendsto_lamR_zero : Tendsto lamR (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun b : ℝ => 1 / (12 * b)) (𝓝[>] 0) atTop := by
    have h2 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (show (0 : ℝ) < 1 / 12 by norm_num)
    exact h2.congr fun b => by rw [one_div, one_div, mul_inv]
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [Ioo_mem_nhdsGT one_pos] with b hb
  rw [lamR]
  have h3 : 0 < 3 / (8 * Real.pi) := by have := Real.pi_pos; positivity
  have h4 := Real.log_nonpos hb.1.le hb.2.le
  nlinarith

/-- The normalized partition function on the lattice with `(m+1)²` sites on the torus of the side `L`. -/
noncomputable def ratio (v : ℝ → ℝ) (g L : ℝ) (m : ℕ) (ζ : ℂ) : ℂ :=
  latticeZ (m + 1) (L / (m + 1)) g (v (L / (m + 1))) ζ / latticeN (m + 1) (L / (m + 1))

lemma side_eq (L : ℝ) (m : ℕ) : (((m + 1 : ℕ) : ℝ)) * (L / (m + 1)) = L := by
  have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  push_cast; field_simp

lemma leeYang_ratio (v : ℝ → ℝ) {g L : ℝ} (hg : 0 < g) (hL : 0 < L) (m : ℕ) : LeeYang (ratio v g L m) := by
  have h1 := (leeYang_latticeZ (m + 1) (a := L / (m + 1)) (by positivity) hg (v (L / (m + 1)))).const_mul
    (latticeN (m + 1) (L / (m + 1)))⁻¹
  have h2 : ratio v g L m = fun z => (((latticeN (m + 1) (L / (m + 1)))⁻¹ : ℝ) : ℂ) *
      latticeZ (m + 1) (L / (m + 1)) g (v (L / (m + 1))) z := by
    ext z; rw [ratio, Complex.ofReal_inv, div_eq_inv_mul]
  rw [h2]; exact h1

lemma norm_ratio_le (v : ℝ → ℝ) (g : ℝ) {L : ℝ} (hL : 0 < L) (m : ℕ) (ζ : ℂ) :
    ‖ratio v g L m ζ‖ ≤ Real.exp (g ^ 2 / 2 * ζ.im ^ 2 * L ^ 2) := by
  have h1 : 0 < latticeN (m + 1) (L / (m + 1)) := latticeN_pos (m + 1) (by positivity)
  have h2 := norm_latticeZ_le (m + 1) (L / (m + 1)) g (v (L / (m + 1))) ζ
  rw [side_eq] at h2
  rw [ratio, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1, div_le_iff₀ h1]
  exact h2

/-- **The partition function on the torus** as the limit of the lattice: it is entire in `ζ` and has the Lee–Yang property,
the bound (4.15) holds, and the convergence is locally uniform. -/
theorem continuum_properties {v : ℝ → ℝ} {g L : ℝ} (hg : 0 < g) (hL : 0 < L) {Z : ℂ → ℂ}
    (hlim : ∀ ζ, Tendsto (fun m => ratio v g L m ζ) atTop (𝓝 (Z ζ))) :
    LeeYang Z ∧ (∀ ζ : ℂ, ‖Z ζ‖ ≤ Real.exp (g ^ 2 / 2 * ζ.im ^ 2 * L ^ 2)) ∧
      TendstoLocallyUniformlyOn (ratio v g L) Z atTop univ := by
  have h1 := entire_of_tendsto (fun m => (leeYang_ratio v hg hL m).differentiable)
    (B := fun r => Real.exp (g ^ 2 / 2 * r ^ 2 * L ^ 2)) (fun m z r hz => by
      refine (norm_ratio_le v g hL m z).trans (Real.exp_le_exp.2 ?_)
      have h2 : z.im ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz.le) 2
      gcongr) hlim
  exact ⟨LeeYang.of_tendsto (Eventually.of_forall fun m => leeYang_ratio v hg hL m) h1.1 hlim,
    fun ζ => le_of_tendsto (hlim ζ).norm (Eventually.of_forall fun m => norm_ratio_le v g hL m ζ), h1.2⟩

/-- **One theory for all couplings, Eq. (4.16), derived from the lattice.** Two couplings `g` and `g₀` on tori with
`g L² = g₀ L₀²` are described by one massless theory, so that the partition functions are related by a real translation of
`ζ` and an explicit factor. Hypotheses on the free field: the variance `v a` diverges like `(1/2π) log (1/a)`, and its free energy
per area together with the normal ordering tends to `-1/(8π)`, up to a term `ε L` that vanishes for large tori. -/
theorem change_of_units {v : ℝ → ℝ} (hv : ∃ c, Tendsto (fun a : ℝ => v a + 1 / (2 * Real.pi) * Real.log a) (𝓝[>] 0) (𝓝 c))
    {N₀ : ℕ → ℝ} (hN₀ : ∀ m, 0 < N₀ m) {ε : ℝ → ℝ} (hfree : ∀ L : ℝ, 0 < L → Tendsto (fun m : ℕ => v (L / (m + 1)) / 2 +
      (L ^ 2)⁻¹ * Real.log (latticeN (m + 1) (L / (m + 1)) / N₀ m)) atTop (𝓝 (-(1 / (8 * Real.pi)) + ε L)))
    {g g₀ L L₀ : ℝ} (hg : 0 < g) (hg₀ : 0 < g₀) (hL : 0 < L) (hL₀ : 0 < L₀) (hLL : g * L ^ 2 = g₀ * L₀ ^ 2) {Z Z₀ : ℂ → ℂ}
    (hlim : ∀ ζ, Tendsto (fun m => ratio v g L m ζ) atTop (𝓝 (Z ζ)))
    (hlim₀ : ∀ ζ, Tendsto (fun m => ratio v g₀ L₀ m ζ) atTop (𝓝 (Z₀ ζ))) (ζ : ℂ) :
    Z ζ = Z₀ (ζ + lamR (g ^ 2) - lamR (g₀ ^ 2)) *
      Complex.exp ((L ^ 2 : ℝ) * (1 / (108 * (g : ℂ) ^ 2) + ζ / 6 - (-(1 / (8 * Real.pi)) + ε L : ℝ)) -
        (L₀ ^ 2 : ℝ) * (1 / (108 * (g₀ : ℂ) ^ 2) + (ζ + lamR (g ^ 2) - lamR (g₀ ^ 2)) / 6 -
          (-(1 / (8 * Real.pi)) + ε L₀ : ℝ))) := by
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hg₀c : (g₀ : ℂ) ≠ 0 := by exact_mod_cast hg₀.ne'
  -- the spacing tends to zero
  have hspace : ∀ L : ℝ, 0 < L → Tendsto (fun m : ℕ => L / ((m : ℝ) + 1)) atTop (𝓝[>] 0) := fun L hL => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
    · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact div_pos hL this
  -- the difference of the variances
  have hdiff : Tendsto (fun m : ℕ => v (L / (m + 1)) - v (L₀ / (m + 1))) atTop
      (𝓝 (1 / (4 * Real.pi) * (Real.log g - Real.log g₀))) := by
    obtain ⟨c, hc⟩ := hv
    have h1 := (hc.comp (hspace L hL)).sub (hc.comp (hspace L₀ hL₀))
    rw [sub_self] at h1
    have h2 := h1.add_const (1 / (4 * Real.pi) * (Real.log g - Real.log g₀))
    rw [zero_add] at h2
    refine h2.congr fun m => ?_
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    simp only [Function.comp_apply]
    rw [Real.log_div hL.ne' hm.ne', Real.log_div hL₀.ne' hm.ne']
    have h3 : Real.log g + 2 * Real.log L = Real.log g₀ + 2 * Real.log L₀ := by
      have h4 := congrArg Real.log hLL
      rw [Real.log_mul hg.ne' (by positivity), Real.log_mul hg₀.ne' (by positivity), Real.log_pow, Real.log_pow] at h4
      exact_mod_cast h4
    have h5 : Real.log g - Real.log g₀ = 2 * (Real.log L₀ - Real.log L) := by linarith
    rw [h5]
    have := Real.pi_pos.ne'
    field_simp; ring
  -- the shifted argument on the lattice
  set ζm : ℕ → ℂ := fun m => ζ + 1 / (12 * (g : ℂ) ^ 2) - 1 / (12 * (g₀ : ℂ) ^ 2) -
    3 * ((v (L / (m + 1)) - v (L₀ / (m + 1)) : ℝ) : ℂ) with hζm
  have hζlim : Tendsto ζm atTop (𝓝 (ζ + lamR (g ^ 2) - lamR (g₀ ^ 2))) := by
    have h1 := ((Complex.continuous_ofReal.tendsto _).comp hdiff).const_mul (3 : ℂ)
    have h2 := h1.const_sub (ζ + 1 / (12 * (g : ℂ) ^ 2) - 1 / (12 * (g₀ : ℂ) ^ 2))
    have h3 : ζ + 1 / (12 * (g : ℂ) ^ 2) - 1 / (12 * (g₀ : ℂ) ^ 2) -
        3 * ((1 / (4 * Real.pi) * (Real.log g - Real.log g₀) : ℝ) : ℂ) = ζ + lamR (g ^ 2) - lamR (g₀ ^ 2) := by
      rw [lamR, lamR, Real.log_pow, Real.log_pow]
      push_cast
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp; ring
    rw [h3] at h2
    exact h2
  -- the free energies
  set em : ℕ → ℝ := fun m => v (L / (m + 1)) / 2 + (L ^ 2)⁻¹ * Real.log (latticeN (m + 1) (L / (m + 1)) / N₀ m) with hem
  set e₀m : ℕ → ℝ := fun m => v (L₀ / (m + 1)) / 2 + (L₀ ^ 2)⁻¹ * Real.log (latticeN (m + 1) (L₀ / (m + 1)) / N₀ m) with he₀m
  have hN : ∀ (L : ℝ), 0 < L → ∀ m : ℕ, latticeN (m + 1) (L / (m + 1)) =
      N₀ m * Real.exp (L ^ 2 * ((v (L / (m + 1)) / 2 + (L ^ 2)⁻¹ * Real.log (latticeN (m + 1) (L / (m + 1)) / N₀ m)) -
        v (L / (m + 1)) / 2)) := fun L hL m => by
    have h1 : 0 < latticeN (m + 1) (L / (m + 1)) := latticeN_pos (m + 1) (by positivity)
    rw [add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, Real.exp_log (div_pos h1 (hN₀ m)),
      mul_div_cancel₀ _ (hN₀ m).ne']
  -- the identity on the lattice
  have hid : ∀ m : ℕ, ratio v g L m ζ = ratio v g₀ L₀ m (ζm m) *
      Complex.exp ((L ^ 2 : ℝ) * (1 / (108 * (g : ℂ) ^ 2) + ζ / 6 - (em m : ℝ)) -
        (L₀ ^ 2 : ℝ) * (1 / (108 * (g₀ : ℂ) ^ 2) + ζm m / 6 - (e₀m m : ℝ))) := by
    intro m
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hγ : g * (L / (m + 1)) ^ 2 = g₀ * (L₀ / (m + 1)) ^ 2 := by
      rw [div_pow, div_pow, mul_div_assoc', mul_div_assoc', hLL]
    have hs : 1 / (12 * (g₀ : ℂ) ^ 2) + (ζm m - 3 * v (L₀ / (m + 1))) =
        1 / (12 * (g : ℂ) ^ 2) + (ζ - 3 * v (L / (m + 1))) := by
      rw [hζm]; push_cast; ring
    have hN₀c : (N₀ m : ℂ) ≠ 0 := by exact_mod_cast (hN₀ m).ne'
    rw [ratio, ratio, lattice_shift (m + 1) (by positivity) hg, lattice_shift (m + 1) (by positivity) hg₀, side_eq, side_eq,
      hγ, hs, hN L hL m, hN L₀ hL₀ m]
    set W := masslessZ (m + 1) (g₀ * (L₀ / (m + 1)) ^ 2) (1 / (12 * (g : ℂ) ^ 2) + (ζ - 3 * v (L / (m + 1)))) with hW
    have h1 : ∀ (A : ℂ) (B : ℝ), Complex.exp A * W / ((N₀ m * Real.exp B : ℝ) : ℂ) = Complex.exp (A - B) * (W / N₀ m) := by
      intro A B
      rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.exp_sub]
      field_simp
    rw [h1, h1, mul_right_comm, ← Complex.exp_add]
    congr 2
    rw [hem, he₀m]
    push_cast; ring
  -- the limits
  have hloc := (continuum_properties hg₀ hL₀ hlim₀)
  have h1 : Tendsto (fun m => ratio v g₀ L₀ m (ζm m)) atTop (𝓝 (Z₀ (ζ + lamR (g ^ 2) - lamR (g₀ ^ 2)))) := by
    have h2 := hloc.2.2
    rw [tendstoLocallyUniformlyOn_univ] at h2
    exact h2.tendsto_comp hloc.1.differentiable.continuous.continuousAt hζlim
  have h2 : Tendsto (fun m => Complex.exp ((L ^ 2 : ℝ) * (1 / (108 * (g : ℂ) ^ 2) + ζ / 6 - (em m : ℝ)) -
      (L₀ ^ 2 : ℝ) * (1 / (108 * (g₀ : ℂ) ^ 2) + ζm m / 6 - (e₀m m : ℝ)))) atTop (𝓝 (Complex.exp
        ((L ^ 2 : ℝ) * (1 / (108 * (g : ℂ) ^ 2) + ζ / 6 - (-(1 / (8 * Real.pi)) + ε L : ℝ)) -
        (L₀ ^ 2 : ℝ) * (1 / (108 * (g₀ : ℂ) ^ 2) + (ζ + lamR (g ^ 2) - lamR (g₀ ^ 2)) / 6 -
          (-(1 / (8 * Real.pi)) + ε L₀ : ℝ))))) := by
    refine (Complex.continuous_exp.tendsto _).comp ?_
    refine Tendsto.sub ?_ ?_
    · exact (tendsto_const_nhds.sub ((Complex.continuous_ofReal.tendsto _).comp (hfree L hL))).const_mul _
    · exact ((tendsto_const_nhds.add (hζlim.div_const 6)).sub
        ((Complex.continuous_ofReal.tendsto _).comp (hfree L₀ hL₀))).const_mul _
  exact tendsto_nhds_unique (hlim ζ) ((h1.mul h2).congr fun m => (hid m).symm)

end Continuum


/-! ### Two dimensions: the free energy for `λ → +∞` -/

section Asymptotics

/-- Every large number is `λ(b)` for a small coupling `b`. -/
lemma exists_coupling {b₁ : ℝ} (hb₁ : 0 < b₁) {x : ℝ} (hx : lamR b₁ < x) : ∃ b : ℝ, 0 < b ∧ b < b₁ ∧ lamR b = x := by
  obtain ⟨b, h3, h4⟩ := ((tendsto_lamR_zero.eventually_gt_atTop x).and (Ioo_mem_nhdsGT hb₁)).exists
  obtain ⟨b', h5, h6⟩ := intermediate_value_Icc' h4.2.le (continuousOn_lamR.mono fun y hy => h4.1.trans_le hy.1) ⟨hx.le, h3.le⟩
  refine ⟨b', h4.1.trans_le h5.1, lt_of_le_of_ne h5.2 fun h => ?_, h6⟩
  rw [h] at h6; exact hx.ne h6

/-- **`Φ(λ) ≃ (2/(3√3)) λ^(3/2)` for `λ → +∞`.** The energy density `e(b) = b^(1/2) Φ(λ(b)) - 1/(108 b) - 1/(8π)` is bounded for `b → 0`, and `λ(b) ≃ 1/(12 b)`. -/
theorem free_energy_asymptotics {β lam₀ C : ℝ} (hβ : 0 < β) {Φ : ℂ → ℂ} {e : ℝ → ℝ}
    (heq : ∀ b : ℝ, 0 < b → b ≤ β → lam₀ < lamR b ∧ (e b : ℂ) = Real.sqrt b * Φ (lamR b) - 1 / (108 * b) - 1 / (8 * Real.pi))
    (hbd : ∀ b : ℝ, 0 < b → b ≤ β → |e b| ≤ C) : Tendsto (fun x : ℝ => (Φ x).re / x ^ (3 / 2 : ℝ)) atTop (𝓝 (2 / (3 * Real.sqrt 3))) := by
  have hpi := Real.pi_pos
  have hb0 : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  -- `b^(3/2) Φ(λ(b)) → 1/108`
  have h1 : Tendsto (fun b : ℝ => b * e b + 1 / 108 + b / (8 * Real.pi)) (𝓝[>] 0) (𝓝 (1 / 108)) := by
    have h2 : Tendsto (fun b : ℝ => b * e b) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun b : ℝ => b * C) (𝓝[>] 0) (𝓝 0) := by simpa using hb0.mul_const C
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [Ioc_mem_nhdsGT hβ] with b hb
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hb.1]
      exact mul_le_mul_of_nonneg_left (hbd b hb.1 hb.2) hb.1.le
    have h4 := (h2.add_const (1 / 108)).add (hb0.div_const (8 * Real.pi))
    rwa [zero_add, zero_div, add_zero] at h4
  -- `(b λ(b))^(3/2) → (1/12)^(3/2)`
  have h2 : Tendsto (fun b : ℝ => (b * lamR b) ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 ((1 / 12 : ℝ) ^ (3 / 2 : ℝ))) := by
    have hlog : Tendsto (fun b : ℝ => b * Real.log b) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    have h3 : Tendsto (fun b : ℝ => b * lamR b) (𝓝[>] 0) (𝓝 (1 / 12)) := by
      have h4 : Tendsto (fun b : ℝ => 1 / 12 - 3 / (8 * Real.pi) * (b * Real.log b)) (𝓝[>] 0) (𝓝 (1 / 12)) := by
        simpa using (tendsto_const_nhds (x := (1 / 12 : ℝ))).sub (hlog.const_mul (3 / (8 * Real.pi)))
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hb' : (0 : ℝ) < b := hb
      rw [lamR]; field_simp
    exact h3.rpow_const (Or.inl (by norm_num))
  have hc : (1 / 108 : ℝ) / (1 / 12 : ℝ) ^ (3 / 2 : ℝ) = 2 / (3 * Real.sqrt 3) := by
    have h3 : (1 / 12 : ℝ) ^ (3 / 2 : ℝ) = 1 / 12 * Real.sqrt (1 / 12) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have h4 : Real.sqrt (1 / 12) = 1 / (2 * Real.sqrt 3) := by
      rw [show (1 / 12 : ℝ) = (1 / (2 * Real.sqrt 3)) ^ 2 by rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity)]
    have h5 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    rw [h3, h4]; field_simp; norm_num
  have h3 : Tendsto (fun b : ℝ => (Φ (lamR b)).re / lamR b ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 (2 / (3 * Real.sqrt 3))) := by
    rw [← hc]
    refine (h1.div h2 (by positivity)).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hβ, tendsto_lamR_zero.eventually_gt_atTop 0] with b hb hl
    have hs : 0 < Real.sqrt b := Real.sqrt_pos.2 hb.1
    have h4 : (Φ (lamR b)).re = (e b + 1 / (108 * b) + 1 / (8 * Real.pi)) / Real.sqrt b := by
      have h5 := congrArg Complex.re (heq b hb.1 hb.2).2
      have h6 : (1 : ℂ) / (108 * b) = ((1 / (108 * b) : ℝ) : ℂ) := by push_cast; rfl
      have h7 : (1 : ℂ) / (8 * Real.pi) = ((1 / (8 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
      rw [h6, h7, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h5
      rw [eq_div_iff hs.ne', h5]; ring
    have h5 : b ^ (3 / 2 : ℝ) = b * Real.sqrt b := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb.1, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have h6 : 0 < lamR b ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hl _
    simp only [Pi.div_apply]
    rw [Real.mul_rpow hb.1.le hl.le, h4, h5]
    have hb1 := hb.1
    field_simp
  -- the variable `λ`
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b₁, hb₁, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (Metric.tendsto_nhds.1 h3 ε hε)
  filter_upwards [eventually_gt_atTop (lamR b₁)] with x hx
  obtain ⟨b, h5, h6, h7⟩ := exists_coupling hb₁ hx
  have h8 := h4 ⟨h5, h6⟩
  rwa [mem_ofPred_eq, h7] at h8

/-- **`Φ` is not a polynomial of degree at most two**, because it grows like `λ^(3/2)`. So `Φ'` is neither constant nor a polynomial of degree one. -/
lemma not_quadratic {Φ : ℂ → ℂ} (h : Tendsto (fun x : ℝ => (Φ x).re / x ^ (3 / 2 : ℝ)) atTop (𝓝 (2 / (3 * Real.sqrt 3)))) {a p q s : ℝ}
    (hΦ : ∀ x : ℝ, a < x → (Φ x).re = p * x ^ 2 / 2 + q * x + s) : False := by
  have hpow : ∀ r : ℝ, 0 < r → Tendsto (fun x : ℝ => x ^ (-r)) atTop (𝓝 0) := fun r hr => tendsto_rpow_neg_atTop hr
  have he : ∀ᶠ x : ℝ in atTop, (Φ x).re / x ^ (3 / 2 : ℝ) = p / 2 * x ^ (1 / 2 : ℝ) + (q * x ^ (-(1 / 2) : ℝ) + s * x ^ (-(3 / 2) : ℝ)) := by
    filter_upwards [eventually_gt_atTop a, eventually_gt_atTop 0] with x hx hx0
    have e1 : x ^ (1 / 2 : ℝ) = x ^ 2 / x ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hx0]; norm_num
    have e2 : x ^ (-(1 / 2) : ℝ) = x / x ^ (3 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_sub hx0]; norm_num
    have e3 : x ^ (-(3 / 2) : ℝ) = 1 / x ^ (3 / 2 : ℝ) := by rw [Real.rpow_neg hx0.le, one_div]
    rw [hΦ x hx, e1, e2, e3]; ring
  have hrest : Tendsto (fun x : ℝ => q * x ^ (-(1 / 2) : ℝ) + s * x ^ (-(3 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using ((hpow (1 / 2) (by norm_num)).const_mul q).add ((hpow (3 / 2) (by norm_num)).const_mul s)
  -- the quadratic term vanishes
  have h1 : Tendsto (fun x : ℝ => p / 2 * x ^ (1 / 2 : ℝ)) atTop (𝓝 (2 / (3 * Real.sqrt 3))) := by
    have h2 := (h.congr' he).sub hrest
    simpa using h2
  have hp : p = 0 := by
    have h2 := h1.mul (hpow (1 / 2) (by norm_num))
    rw [mul_zero] at h2
    have h3 : Tendsto (fun x : ℝ => p / 2 * x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2) : ℝ)) atTop (𝓝 (p / 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [mul_assoc, ← Real.rpow_add hx]; norm_num
    have h4 := tendsto_nhds_unique h3 h2
    linarith
  rw [hp, zero_div] at h1
  simp only [zero_mul] at h1
  have h2 := tendsto_nhds_unique tendsto_const_nhds h1
  have h3 : 0 < 2 / (3 * Real.sqrt 3) := by have : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num); positivity
  exact h3.ne h2

end Asymptotics

/-! ### Two dimensions: the energy density for all couplings -/

section TwoDim

/-- The Lee–Yang property is preserved under real translations. -/
lemma leeYang_translate {f : ℂ → ℂ} (hf : LeeYang f) (c : ℝ) : LeeYang fun z => f (z - c) where
  differentiable := hf.differentiable.comp (differentiable_id.sub_const _)
  symm z := by
    rw [← hf.symm, map_sub, Complex.conj_ofReal]
  mono z hz s hs := by
    have h1 := hf.mono (z - c) (by simpa using hz) s hs
    rwa [show z - (c : ℂ) + s * Complex.I = z + s * Complex.I - c by ring] at h1

lemma re_affine (a b : ℝ) (ζ : ℂ) : ((a : ℂ) + (b : ℂ) * ζ).re = a + b * ζ.re := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]

/-- The variable `λ` in the plane of `w = log b`: `λ = e^(-w)/12 - (3/(8π)) w`. -/
noncomputable def lamW (w : ℂ) : ℂ := Complex.exp (-w) / 12 - (3 / (8 * Real.pi) : ℝ) * w

lemma lamW_eq (ρ α : ℝ) (hρ : 0 < ρ) : lamW ((Real.log ρ : ℝ) + α * Complex.I) = lam ρ α := by
  have h1 : Complex.exp (((Real.log ρ : ℝ) : ℂ) + α * Complex.I) = (ρ : ℂ) * Complex.exp (α * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
  rw [lamW, lam, Complex.exp_neg, h1, one_div, mul_inv]
  ring

lemma differentiable_lamW : Differentiable ℂ lamW := by
  unfold lamW
  exact (differentiable_neg.cexp.div_const _).sub (differentiable_id.const_mul _)

/-- The region of the phases `-π ≤ arg b < 0`, together with the couplings `0 < b ≤ b₀`, in the plane of `w = log b`. -/
def physicalRegion (b₀ : ℝ) : Set ℂ := {w | (-Real.pi ≤ w.im ∧ w.im < 0) ∨ (w.im = 0 ∧ w.re ≤ Real.log b₀)}

/-- The continued energy density in the variable `w = log b`: `e = b^(1/2) Φ(λ(b)) - 1/(108 b) - 1/(8π)`. -/
noncomputable def energyW (Φ : ℂ → ℂ) (w : ℂ) : ℂ :=
  Complex.exp (w / 2) * Φ (lamW w) - Complex.exp (-w) / 108 - (1 / (8 * Real.pi) : ℝ)

/-- The free energy in two dimensions on the plane without the half-line that ends at `λ(b₀) - 1`. The hypotheses are those of
`false_vacuum_two_dim`, where they are explained; the statement about the smallest possible half-line is added there. -/
theorem two_dim_free_energy {g₀ : ℝ} (hg₀ : 0 < g₀) {v : ℝ → ℝ} {Z : ℝ → ℝ → ℂ → ℂ}
    (hvar : ∃ c, Tendsto (fun a : ℝ => v a + 1 / (2 * Real.pi) * Real.log a) (𝓝[>] 0) (𝓝 c))
    (hfree : ∃ (N₀ : ℕ → ℝ) (ε : ℝ → ℝ), (∀ m, 0 < N₀ m) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ L : ℝ, 0 < L →
      Tendsto (fun m : ℕ => v (L / (m + 1)) / 2 + (L ^ 2)⁻¹ * Real.log (latticeN (m + 1) (L / (m + 1)) / N₀ m)) atTop
        (𝓝 (-(1 / (8 * Real.pi)) + ε L)))
    (hlim : ∀ g L : ℝ, 0 < g → g ≤ g₀ → 0 < L → ∀ ζ, Tendsto (fun m : ℕ =>
      latticeZ (m + 1) (L / (m + 1)) g (v (L / (m + 1))) ζ / latticeN (m + 1) (L / (m + 1))) atTop (𝓝 (Z g L ζ)))
    (hnonzero : ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ᶠ L in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ 2 → Z g L ζ ≠ 0)
    (hbound : ∃ K : ℝ, ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ᶠ L in atTop, |Real.log ‖Z g L 0‖| ≤ K * g * L ^ 2)
    (hconv : ∀ x : ℝ, |x| ≤ 2 → ∃ l, Tendsto (fun L : ℝ => (L ^ 2)⁻¹ * Real.log ‖Z g₀ L x‖) atTop (𝓝 l)) :
    ∃ (e : ℝ → ℝ) (lam₀ : ℝ) (Φ : ℂ → ℂ), lam₀ = lamR (g₀ ^ 2) - 1 ∧
      (∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 →
        Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖Z (Real.sqrt b) L 0‖)) atTop (𝓝 (e b))) ∧
      DifferentiableOn ℂ Φ (cutPlane lam₀) ∧ (∀ x : ℝ, lam₀ < x → (Φ x).im = 0) ∧
      (∀ z : ℂ, 0 < z.im → 0 < (deriv Φ z).im) ∧
      (∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 →
        lam₀ < lamR b ∧ (e b : ℂ) = Real.sqrt b * Φ (lamR b) - 1 / (108 * b) - 1 / (8 * Real.pi)) ∧
      (∀ w ∈ physicalRegion (g₀ ^ 2), AnalyticAt ℂ (energyW Φ) w) ∧
      (∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 → energyW Φ (Real.log b : ℝ) = e b) ∧
      (∀ ρ : ℝ, 0 < ρ → energyW Φ ((Real.log ρ : ℝ) - Real.pi * Complex.I) =
        1 / (108 * ρ) - 1 / (8 * Real.pi) - Complex.I * Real.sqrt ρ * Φ (ell ρ + 3 / 8 * Complex.I)) ∧
      (∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ ζ : ℂ, lamR (g ^ 2) + ζ ∈ cutPlane lam₀ →
        Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖Z g L ζ‖)) atTop
          (𝓝 (g * (Φ (lamR (g ^ 2) + ζ)).re - 1 / (108 * g ^ 2) - 1 / (8 * Real.pi) - ζ.re / 6))) ∧
      Tendsto (fun x : ℝ => (Φ x).re / x ^ (3 / 2 : ℝ)) atTop (𝓝 (2 / (3 * Real.sqrt 3))) := by
  obtain ⟨N₀, ε, hN₀, hε, hfree'⟩ := hfree
  have hpi := Real.pi_pos
  -- properties of the partition functions on the torus
  have hprop : ∀ g L : ℝ, 0 < g → g ≤ g₀ → 0 < L → LeeYang (Z g L) ∧
      ∀ ζ : ℂ, ‖Z g L ζ‖ ≤ Real.exp (g ^ 2 / 2 * ζ.im ^ 2 * L ^ 2) := fun g L hg hgg hL => by
    have h1 := continuum_properties hg hL (Z := Z g L) (v := v) (hlim g L hg hgg hL)
    exact ⟨h1.1, h1.2.1⟩
  -- the relation between two couplings
  have hunits : ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ L : ℝ, 0 < L → ∀ ζ : ℂ,
      Z g L ζ = Z g₀ (L * Real.sqrt (g / g₀)) (ζ + lamR (g ^ 2) - lamR (g₀ ^ 2)) *
        Complex.exp ((L ^ 2 : ℝ) * (1 / (108 * (g : ℂ) ^ 2) + ζ / 6 - (-(1 / (8 * Real.pi)) + ε L : ℝ)) -
          ((L * Real.sqrt (g / g₀)) ^ 2 : ℝ) * (1 / (108 * (g₀ : ℂ) ^ 2) + (ζ + lamR (g ^ 2) - lamR (g₀ ^ 2)) / 6 -
            (-(1 / (8 * Real.pi)) + ε (L * Real.sqrt (g / g₀)) : ℝ))) := fun g hg hgg L hL ζ => by
    have h1 : 0 < Real.sqrt (g / g₀) := Real.sqrt_pos.2 (by positivity)
    refine change_of_units hvar hN₀ hfree' hg hg₀ hL (by positivity) ?_ (hlim g L hg hgg hL)
      (hlim g₀ _ hg₀ le_rfl (by positivity)) ζ
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  -- the theory in units of `g`: the torus has the side `L'`, the argument is `λ`
  set x₀ : ℝ := lamR (g₀ ^ 2) with hx₀
  set lam₀ : ℝ := x₀ - 1 with hlam₀
  have hlam : lam₀ < x₀ := by rw [hlam₀]; linarith
  have hsg₀ : 0 < Real.sqrt g₀ := Real.sqrt_pos.2 hg₀
  set Y : ℝ → ℂ → ℂ := fun L' z => Z g₀ (L' / Real.sqrt g₀) (z - x₀) with hY
  have hscale : ∀ c : ℝ, 0 < c → Tendsto (fun L' : ℝ => L' / c) atTop atTop := fun c hc =>
    tendsto_id.atTop_div_const hc
  -- at the coupling `g` the zeros stay away from `λ(g²)`
  have hYg : ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ᶠ L' : ℝ in atTop, ∀ z : ℂ, ‖z - lamR (g ^ 2)‖ ≤ 2 → Y L' z ≠ 0 := by
    intro g hg hgg
    have hsg : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
    filter_upwards [(hscale _ hsg).eventually (hnonzero g hg hgg), eventually_gt_atTop 0] with L' hL' hL0 z hz hY0
    refine hL' (z - lamR (g ^ 2)) hz ?_
    rw [hunits g hg hgg _ (div_pos hL0 hsg)]
    have h1 : L' / Real.sqrt g * Real.sqrt (g / g₀) = L' / Real.sqrt g₀ := by
      rw [Real.sqrt_div hg.le]; field_simp
    rw [h1, sub_add_cancel]
    rw [hY] at hY0
    beta_reduce at hY0
    rw [hY0, zero_mul]
  -- the free energy
  have hV : ∀ᶠ L' : ℝ in atTop, (0 : ℝ) < L' ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with L hL; positivity
  have hmem : ∀ x : ℝ, (x : ℂ) ∈ cutPlane lam₀ ↔ lam₀ < x := fun x => by simp [cutPlane]
  have hYLY : ∀ᶠ L' : ℝ in atTop, LeeYang (Y L') ∧ ∃ z, Y L' z ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0, hYg g₀ hg₀ le_rfl] with L' hL' h1
    exact ⟨leeYang_translate (hprop g₀ _ hg₀ le_rfl (div_pos hL' hsg₀)).1 x₀, x₀, h1 _ (by simp [hx₀])⟩
  have hYreal : ∀ K : Set ℝ, IsCompact K → (∀ x ∈ K, (x : ℂ) ∈ cutPlane lam₀) →
      ∀ᶠ L' : ℝ in atTop, ∀ x ∈ K, Y L' x ≠ 0 := by
    intro K hK hKU
    -- every real `x > lam₀` lies in the disc of a coupling
    have hcov : ∀ x ∈ K, ∃ t ∈ 𝓝[K] x, ∀ᶠ L' : ℝ in atTop, ∀ y ∈ t, Y L' y ≠ 0 := by
      intro x hx
      have hx1 : lam₀ < x := (hmem x).1 (hKU x hx)
      obtain ⟨g, hg, hgg, hxg⟩ : ∃ g : ℝ, 0 < g ∧ g ≤ g₀ ∧ |x - lamR (g ^ 2)| ≤ 1 := by
        rcases le_total x x₀ with h1 | h1
        · exact ⟨g₀, hg₀, le_rfl, by rw [← hx₀, abs_le]; constructor <;> linarith⟩
        · -- intermediate value theorem
          obtain ⟨b, hb1, hb2⟩ : ∃ b, b ∈ Ioo 0 (g₀ ^ 2) ∧ x < lamR b := by
            have h2 := (tendsto_lamR_zero.eventually_gt_atTop x).and (Ioo_mem_nhdsGT (show (0 : ℝ) < g₀ ^ 2 by positivity))
            obtain ⟨b, h3, h4⟩ := h2.exists
            exact ⟨b, h4, h3⟩
          obtain ⟨b', hb'1, hb'2⟩ := intermediate_value_Icc' hb1.2.le
            (continuousOn_lamR.mono fun y hy => hb1.1.trans_le hy.1) ⟨h1, hb2.le⟩
          have hb'0 : 0 < b' := hb1.1.trans_le hb'1.1
          refine ⟨Real.sqrt b', Real.sqrt_pos.2 hb'0, ?_, ?_⟩
          · rw [Real.sqrt_le_left hg₀.le]; exact hb'1.2
          · rw [Real.sq_sqrt hb'0.le, hb'2, sub_self, abs_zero]; exact zero_le_one
      refine ⟨ball x 1, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x one_pos), (hYg g hg hgg).mono fun L' hL' y hy => ?_⟩
      refine hL' y ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h2 : |y - x| < 1 := by rwa [mem_ball, Real.dist_eq] at hy
      calc |y - lamR (g ^ 2)| ≤ |y - x| + |x - lamR (g ^ 2)| := abs_sub_le _ _ _
        _ ≤ 2 := by linarith
    refine hK.induction_on (p := fun t => ∀ᶠ L' : ℝ in atTop, ∀ x ∈ t, Y L' x ≠ 0) ?_ ?_ ?_ hcov
    · exact Eventually.of_forall fun L' x hx => absurd hx (notMem_empty x)
    · intro s t hst ht
      exact ht.mono fun L' h x hx => h x (hst hx)
    · intro s t hs ht
      filter_upwards [hs, ht] with L' h1 h2 x hx
      rcases hx with hx | hx
      · exact h1 x hx
      · exact h2 x hx
  have hYb : ∀ᶠ L' : ℝ in atTop, ∀ z : ℂ, ‖Y L' z‖ ≤ Real.exp (g₀ / 2 * z.im ^ 2 * L' ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with L' hL' z
    refine ((hprop g₀ _ hg₀ le_rfl (div_pos hL' hsg₀)).2 (z - x₀)).trans (le_of_eq ?_)
    congr 1
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, div_pow, Real.sq_sqrt hg₀.le]
    field_simp
  have hYlim : ∀ x : ℝ, |x - x₀| < 1 → (x : ℂ) ∈ cutPlane lam₀ →
      ∃ a, Tendsto (fun L' : ℝ => (L' ^ 2)⁻¹ * Real.log ‖Y L' x‖) atTop (𝓝 a) := fun x hx _ => by
    obtain ⟨l, hl⟩ := hconv (x - x₀) (by linarith)
    refine ⟨g₀⁻¹ * l, ?_⟩
    have h1 := (hl.comp (hscale _ hsg₀)).const_mul g₀⁻¹
    refine h1.congr fun L' => ?_
    rw [Function.comp_apply, hY, div_pow, Real.sq_sqrt hg₀.le, Complex.ofReal_sub]
    field_simp
  obtain ⟨Ψ, hΨ, hΨreal, hΨlim, -, hΨim, hΨaff⟩ := limit_of_leeYang (l := atTop) (cutMap hlam) (fun z hz => Or.inl hz)
    (V := fun L' : ℝ => L' ^ 2) (Z := Y) hV hYLY hYreal (fun K _ hK => bound_of_im_sq hYb hK) one_pos hYlim
  -- the function `Φ`
  set A : ℂ := ((1 / (8 * Real.pi) + 1 / (108 * g₀ ^ 2) - x₀ / 6 : ℝ) : ℂ) with hA
  set Φ : ℂ → ℂ := fun z => Ψ z + (A + z / 6) / g₀ with hΦ
  have hg₀c : (g₀ : ℂ) ≠ 0 := by exact_mod_cast hg₀.ne'
  have hΦd : DifferentiableOn ℂ Φ (cutPlane lam₀) :=
    hΨ.add (((differentiable_id.div_const 6).const_add A).div_const _).differentiableOn
  have hΦreal : ∀ x : ℝ, lam₀ < x → (Φ x).im = 0 := fun x hx => by
    have h1 : (A + (x : ℂ) / 6) / g₀ = (((1 / (8 * Real.pi) + 1 / (108 * g₀ ^ 2) - x₀ / 6 + x / 6) / g₀ : ℝ) : ℂ) := by
      rw [hA]; push_cast; ring
    rw [hΦ]; beta_reduce
    rw [Complex.add_im, hΨreal x ((hmem x).2 hx), h1, Complex.ofReal_im, add_zero]
  have hΦderiv : ∀ z : ℂ, 0 < z.im → deriv Φ z = deriv Ψ z + 1 / 6 / g₀ := fun z hz => by
    have h1 := (hΨ.differentiableAt ((isOpen_cutPlane lam₀).mem_nhds (Or.inl hz.ne'))).hasDerivAt
    exact (h1.add ((((hasDerivAt_id z).div_const 6).const_add A).div_const (g₀ : ℂ))).deriv
  have hlamR_ge : ∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 → lam₀ < lamR b := fun b hb hbb => by
    have h1 : x₀ ≤ lamR b := by
      rcases hbb.eq_or_lt with h2 | h2
      · rw [h2]
      · exact (lamR_strictAnti hb (hb.trans h2) h2).le
    linarith
  -- one function for all couplings
  have hF : ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ ζ : ℂ, lamR (g ^ 2) + ζ ∈ cutPlane lam₀ →
      Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖Z g L ζ‖)) atTop
        (𝓝 (g * (Φ (lamR (g ^ 2) + ζ)).re - 1 / (108 * g ^ 2) - 1 / (8 * Real.pi) - ζ.re / 6)) := by
    intro g hg hgg ζ hzU
    have hsg : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
    set z : ℂ := lamR (g ^ 2) + ζ with hz
    have hzre : z.re = lamR (g ^ 2) + ζ.re := by rw [hz, Complex.add_re, Complex.ofReal_re]
    -- the limit of `Y` along `L' = L √g`
    have h1 := (hΨlim _ hzU).comp (tendsto_id.atTop_mul_const hsg)
    have h2 : Tendsto (fun L : ℝ => ε (L * Real.sqrt (g / g₀))) atTop (𝓝 0) :=
      hε.comp (tendsto_id.atTop_mul_const (Real.sqrt_pos.2 (by positivity)))
    have h3 : Tendsto (fun L : ℝ => g * -(((L * Real.sqrt g) ^ 2)⁻¹ * Real.log ‖Y (L * Real.sqrt g) z‖) -
        (1 / (108 * g ^ 2) + ζ.re / 6 - (-(1 / (8 * Real.pi)) + ε L)) + g / g₀ * (1 / (108 * g₀ ^ 2) + (z.re - x₀) / 6 -
          (-(1 / (8 * Real.pi)) + ε (L * Real.sqrt (g / g₀))))) atTop
        (𝓝 (g * (Ψ z).re - (1 / (108 * g ^ 2) + ζ.re / 6 - (-(1 / (8 * Real.pi)) + 0)) + g / g₀ * (1 / (108 * g₀ ^ 2) +
          (z.re - x₀) / 6 - (-(1 / (8 * Real.pi)) + 0)))) :=
      ((h1.const_mul g).sub (tendsto_const_nhds.sub (tendsto_const_nhds.add hε))).add
        ((tendsto_const_nhds.sub (tendsto_const_nhds.add h2)).const_mul _)
    have h4 : g * (Ψ z).re - (1 / (108 * g ^ 2) + ζ.re / 6 - (-(1 / (8 * Real.pi)) + 0)) + g / g₀ * (1 / (108 * g₀ ^ 2) +
        (z.re - x₀) / 6 - (-(1 / (8 * Real.pi)) + 0)) =
        g * (Φ z).re - 1 / (108 * g ^ 2) - 1 / (8 * Real.pi) - ζ.re / 6 := by
      have h5 : (Φ z).re = (Ψ z).re + (1 / (8 * Real.pi) + 1 / (108 * g₀ ^ 2) - x₀ / 6 + z.re / 6) / g₀ := by
        have h6 : (A + z / 6) / g₀ = ((1 / g₀ : ℝ) : ℂ) *
            (((1 / (8 * Real.pi) + 1 / (108 * g₀ ^ 2) - x₀ / 6 : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ) * z) := by
          rw [hA]; push_cast; ring
        rw [hΦ]; beta_reduce
        rw [Complex.add_re, h6, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]; ring
      rw [h5]
      field_simp; ring
    rw [h4] at h3
    refine h3.congr' ?_
    have hYne' : ∀ᶠ L' : ℝ in atTop, Y L' z ≠ 0 := by
      by_cases hzi : z.im = 0
      · have h5 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hzi)
        have h6 := hYreal {z.re} isCompact_singleton fun x hx => by
          rw [mem_singleton_iff.1 hx, ← h5]; exact hzU
        filter_upwards [h6] with L' h7
        have h8 := h7 z.re rfl
        rwa [← h5] at h8
      · filter_upwards [hYLY] with L' h7
        exact h7.1.ne_zero h7.2 hzi
    filter_upwards [eventually_gt_atTop 0, (tendsto_id.atTop_mul_const hsg).eventually hYne'] with L hL hYne
    have hYne : Y (L * Real.sqrt g) z ≠ 0 := hYne
    have h5 : L * Real.sqrt (g / g₀) = L * Real.sqrt g / Real.sqrt g₀ := by rw [Real.sqrt_div hg.le]; ring
    have h7 : (L * Real.sqrt (g / g₀)) ^ 2 = L ^ 2 * (g / g₀) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h6 : Z g L ζ = Y (L * Real.sqrt g) z * Complex.exp (((L ^ 2 * (1 / (108 * g ^ 2) - (-(1 / (8 * Real.pi)) + ε L)) -
        L ^ 2 * (g / g₀) * (1 / (108 * g₀ ^ 2) + (lamR (g ^ 2) - x₀) / 6 -
          (-(1 / (8 * Real.pi)) + ε (L * Real.sqrt (g / g₀)))) : ℝ) : ℂ) +
            ((L ^ 2 / 6 - L ^ 2 * (g / g₀) / 6 : ℝ) : ℂ) * ζ) := by
      rw [hunits g hg hgg L hL ζ, hY]
      beta_reduce
      rw [← h5]
      have h8 : ζ + (lamR (g ^ 2) : ℂ) - (x₀ : ℂ) = z - x₀ := by rw [hz]; ring
      rw [h8]
      congr 2
      rw [h7, hz]; push_cast; ring
    rw [h6, norm_mul, Complex.norm_exp, re_affine,
      Real.log_mul (norm_ne_zero_iff.2 hYne) (Real.exp_pos _).ne', Real.log_exp, mul_pow, Real.sq_sqrt hg.le, hzre]
    field_simp; ring
  -- (a) and Eq. (4.5)
  set e : ℝ → ℝ := fun b => Real.sqrt b * (Φ (lamR b)).re - 1 / (108 * b) - 1 / (8 * Real.pi) with he
  have hea : ∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 →
      Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖Z (Real.sqrt b) L 0‖)) atTop (𝓝 (e b)) := by
    intro b hb hbb
    have hg : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
    have hgg : Real.sqrt b ≤ g₀ := by rw [Real.sqrt_le_left hg₀.le]; exact hbb
    have hg2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    have h1 := hF _ hg hgg 0 (by rw [hg2, add_zero]; exact (hmem _).2 (hlamR_ge b hb hbb))
    rwa [hg2, add_zero, Complex.zero_re, zero_div, sub_zero] at h1
  have heq : ∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 →
      (e b : ℂ) = Real.sqrt b * Φ (lamR b) - 1 / (108 * b) - 1 / (8 * Real.pi) := fun b hb hbb => by
    have h1 : Φ (lamR b) = (((Φ (lamR b)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa using hΦreal _ (hlamR_ge b hb hbb))
    rw [h1, he]; push_cast; ring
  -- the energy density is bounded, Eq. (4.11)
  obtain ⟨K, hK⟩ := hbound
  have hbd : ∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 → |e b| ≤ |K| * g₀ := fun b hb hbb => by
    have hg : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
    have hgg : Real.sqrt b ≤ g₀ := by rw [Real.sqrt_le_left hg₀.le]; exact hbb
    refine le_of_tendsto (hea b hb hbb).abs ?_
    filter_upwards [hK _ hg hgg, eventually_gt_atTop 0] with L hL hL0
    rw [abs_neg, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hL0 2)), inv_mul_le_iff₀ (pow_pos hL0 2)]
    calc |Real.log ‖Z (Real.sqrt b) L 0‖| ≤ K * Real.sqrt b * L ^ 2 := hL
      _ ≤ |K| * g₀ * L ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self K) hgg hg.le (abs_nonneg K)) (sq_nonneg L)
      _ = _ := mul_comm _ _
  have hasym : Tendsto (fun x : ℝ => (Φ x).re / x ^ (3 / 2 : ℝ)) atTop (𝓝 (2 / (3 * Real.sqrt 3))) :=
    free_energy_asymptotics (β := g₀ ^ 2) (by positivity) (fun b hb hbb => ⟨hlamR_ge b hb hbb, heq b hb hbb⟩) hbd
  -- strict positivity: `Φ'` is not constant
  have hΦpos : ∀ z : ℂ, 0 < z.im → 0 < (deriv Φ z).im := by
    have hconst : ((1 : ℂ) / 6 / g₀).im = 0 := by
      rw [show (1 : ℂ) / 6 / g₀ = ((1 / 6 / g₀ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
    rcases hΨaff with h | ⟨p, q, h⟩
    · intro z hz
      rw [hΦderiv z hz, Complex.add_im, hconst, add_zero]; exact h z hz
    · refine (not_quadratic hasym (a := lam₀) (p := 0) (q := p + 1 / 6 / g₀) (s := q + (1 / (8 * Real.pi) + 1 / (108 * g₀ ^ 2) - x₀ / 6) / g₀) fun x hx => ?_).elim
      have h3 : Φ x = (((p + 1 / 6 / g₀) * x + (q + (1 / (8 * Real.pi) + 1 / (108 * g₀ ^ 2) - x₀ / 6) / g₀) : ℝ) : ℂ) := by
        rw [hΦ]; beta_reduce
        rw [h _ ((hmem x).2 hx), hA]; push_cast; ring
      rw [h3, Complex.ofReal_re]; ring
  -- (c)
  have hregion : ∀ w ∈ physicalRegion (g₀ ^ 2), lamW w ∈ cutPlane lam₀ := by
    intro w hw
    have h1 : w = ((Real.log (Real.exp w.re) : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
      rw [Real.log_exp, Complex.re_add_im]
    rw [h1, lamW_eq _ _ (Real.exp_pos _)]
    rcases hw with h | h
    · exact Or.inl (im_lam_pos (Real.exp_pos _) h.1 h.2).ne'
    · rw [h.1, lam_zero (Real.exp_pos _)]
      refine (hmem _).2 (hlamR_ge _ (Real.exp_pos _) ?_)
      rw [← Real.le_log_iff_exp_le (by positivity)]; exact h.2
  refine ⟨e, lam₀, Φ, hlam₀, hea, hΦd, hΦreal, hΦpos, fun b hb hbb => ⟨hlamR_ge b hb hbb, heq b hb hbb⟩, fun w hw => ?_,
    fun b hb hbb => ?_, fun ρ hρ => ?_, hF, hasym⟩
  · have h1 : AnalyticAt ℂ Φ (lamW w) := hΦd.analyticAt ((isOpen_cutPlane lam₀).mem_nhds (hregion w hw))
    have h2 : AnalyticAt ℂ lamW w := differentiable_lamW.analyticAt w
    unfold energyW
    refine ((((analyticAt_id.div_const).cexp).mul (h1.comp h2)).sub ?_).sub analyticAt_const
    exact (analyticAt_id.neg.cexp).div_const
  · rw [energyW, heq b hb hbb]
    have h1 : lamW ((Real.log b : ℝ) : ℂ) = lamR b := by
      have h2 := lamW_eq b 0 hb
      rw [Complex.ofReal_zero, zero_mul, add_zero, lam_zero hb] at h2
      exact h2
    have h2 : Complex.exp (((Real.log b : ℝ) : ℂ) / 2) = Real.sqrt b := by
      rw [show ((Real.log b : ℝ) : ℂ) / 2 = ((Real.log b / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
        ← Real.log_sqrt hb.le, Real.exp_log (Real.sqrt_pos.2 hb)]
    have h3 : Complex.exp (-((Real.log b : ℝ) : ℂ)) = (b : ℂ)⁻¹ := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hb]
    rw [h1, h2, h3]; push_cast; ring
  · have h0 : ((Real.log ρ : ℝ) : ℂ) - Real.pi * Complex.I = ((Real.log ρ : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h1 : lamW (((Real.log ρ : ℝ) : ℂ) - Real.pi * Complex.I) = ell ρ + 3 / 8 * Complex.I := by
      rw [h0, lamW_eq ρ _ hρ, lam_neg_pi ρ hρ]; push_cast; ring
    have h2 : Complex.exp ((((Real.log ρ : ℝ) : ℂ) - Real.pi * Complex.I) / 2) = -(Complex.I * Real.sqrt ρ) := by
      rw [show (((Real.log ρ : ℝ) : ℂ) - Real.pi * Complex.I) / 2 =
          ((Real.log ρ / 2 : ℝ) : ℂ) + -((Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp,
        ← Real.log_sqrt hρ.le, Real.exp_log (Real.sqrt_pos.2 hρ), Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
        Complex.inv_I]; ring
    have h3 : Complex.exp (-(((Real.log ρ : ℝ) : ℂ) - Real.pi * Complex.I)) = -(ρ : ℂ)⁻¹ := by
      rw [neg_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hρ]
      ring
    rw [energyW, h1, h2, h3]
    push_cast
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    field_simp; ring

end TwoDim


/-! ### The end of the cut -/

section Edge

/-- The point `w = (z - i)/(z + i)` of the unit disc that belongs to `z` in the upper half-plane. -/
lemma cayley_facts {z : ℂ} (hz : 0 < z.im) : ∃ w : ℂ, ‖w‖ < 1 ∧ 1 - w ≠ 0 ∧ Complex.I * ((1 + w) / (1 - w)) = z ∧
    1 - ‖w‖ ^ 2 = 4 * z.im / ‖z + Complex.I‖ ^ 2 := by
  have hzI : z + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hn : ‖z + Complex.I‖ ^ 2 ≠ 0 := by positivity
  have hw2 : 1 - ‖(z - Complex.I) / (z + Complex.I)‖ ^ 2 = 4 * z.im / ‖z + Complex.I‖ ^ 2 := by
    rw [norm_div, div_pow, eq_div_iff hn, sub_mul, div_mul_cancel₀ _ hn, one_mul, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have h1 : 1 - (z - Complex.I) / (z + Complex.I) = 2 * Complex.I / (z + Complex.I) := by field_simp; ring
  have h2 : 1 + (z - Complex.I) / (z + Complex.I) = 2 * z / (z + Complex.I) := by field_simp; ring
  have hI := Complex.I_ne_zero
  refine ⟨(z - Complex.I) / (z + Complex.I), ?_, ?_, ?_, hw2⟩
  · have h3 : 0 < 1 - ‖(z - Complex.I) / (z + Complex.I)‖ ^ 2 := by rw [hw2]; positivity
    nlinarith [norm_nonneg ((z - Complex.I) / (z + Complex.I))]
  · rw [h1]; exact div_ne_zero (mul_ne_zero two_ne_zero hI) hzI
  · rw [h1, h2]; field_simp

/-- A function in the unit disc with nonpositive real part: `|f(w)| (1 - |w|²) ≤ 4 |f(0)|`. -/
lemma norm_mul_le_of_re_nonpos {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hre : ∀ u ∈ ball (0 : ℂ) 1, (f u).re ≤ 0)
    {w : ℂ} (hw : ‖w‖ < 1) : ‖f w‖ * (1 - ‖w‖ ^ 2) ≤ 4 * ‖f 0‖ := by
  have hw0 := norm_nonneg w
  have h5 : 0 < 1 - ‖w‖ := sub_pos.2 hw
  have h2 : ∀ M : ℝ, 0 < M → ‖f w‖ ≤ 2 * M * ‖w‖ / (1 - ‖w‖) + ‖f 0‖ * (1 + ‖w‖) / (1 - ‖w‖) := fun M hM =>
    Complex.borelCaratheodory hM hf (fun u hu => (hre u hu).trans hM.le) one_pos (mem_ball_zero_iff.2 hw)
  have h3 : ‖f w‖ ≤ ‖f 0‖ * (1 + ‖w‖) / (1 - ‖w‖) := by
    have h4 : Tendsto (fun M : ℝ => 2 * M * ‖w‖ / (1 - ‖w‖) + ‖f 0‖ * (1 + ‖w‖) / (1 - ‖w‖)) (𝓝[>] 0)
        (𝓝 (2 * 0 * ‖w‖ / (1 - ‖w‖) + ‖f 0‖ * (1 + ‖w‖) / (1 - ‖w‖))) := by
      have h6 : Continuous fun M : ℝ => 2 * M * ‖w‖ / (1 - ‖w‖) + ‖f 0‖ * (1 + ‖w‖) / (1 - ‖w‖) := by fun_prop
      exact (h6.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero, zero_mul, zero_div, zero_add] at h4
    exact ge_of_tendsto h4 (by filter_upwards [self_mem_nhdsWithin] with M hM; exact h2 M hM)
  rw [le_div_iff₀ h5] at h3
  have h6 : (1 + ‖w‖) * (1 + ‖w‖) ≤ 4 := by nlinarith
  calc ‖f w‖ * (1 - ‖w‖ ^ 2) = ‖f w‖ * (1 - ‖w‖) * (1 + ‖w‖) := by ring
    _ ≤ ‖f 0‖ * (1 + ‖w‖) * (1 + ‖w‖) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = ‖f 0‖ * ((1 + ‖w‖) * (1 + ‖w‖)) := by ring
    _ ≤ ‖f 0‖ * 4 := mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
    _ = 4 * ‖f 0‖ := mul_comm _ _

/-- The growth of an entire function with `Im G ≥ 0` in the upper half-plane: `|G(z)| Im z ≤ |G(i)| (|z| + 1)²`. -/
lemma norm_mul_im_le {G : ℂ → ℂ} (hG : Differentiable ℂ G) (him : ∀ z : ℂ, 0 < z.im → 0 ≤ (G z).im) {z : ℂ}
    (hz : 0 < z.im) : ‖G z‖ * z.im ≤ ‖G Complex.I‖ * (‖z‖ + 1) ^ 2 := by
  obtain ⟨w, hw1, -, hw3, hw4⟩ := cayley_facts hz
  have hφim : ∀ u ∈ ball (0 : ℂ) 1, 0 < (Complex.I * ((1 + u) / (1 - u))).im ∧ 1 - u ≠ 0 := fun u hu => by
    have h1 := cayley_re_pos (mem_ball_zero_iff.1 hu)
    exact ⟨by rw [Complex.I_mul_im]; exact h1.1, h1.2⟩
  have h1 := norm_mul_le_of_re_nonpos (f := fun u => Complex.I * G (Complex.I * ((1 + u) / (1 - u)))) (fun u hu => by
      have h5 : DifferentiableAt ℂ (fun u : ℂ => Complex.I * ((1 + u) / (1 - u))) u :=
        ((differentiableAt_id.const_add 1).div (differentiableAt_id.const_sub 1) (hφim u hu).2).const_mul _
      exact ((DifferentiableAt.comp u (hG _) h5).const_mul _).differentiableWithinAt)
    (fun u hu => by rw [Complex.I_mul_re]; linarith [him _ (hφim u hu).1]) hw1
  have h4 : ∀ x : ℂ, ‖Complex.I * x‖ = ‖x‖ := fun x => by rw [norm_mul, Complex.norm_I, one_mul]
  rw [h4, h4, hw3, hw4, add_zero, sub_zero, div_one, mul_one] at h1
  have hn : 0 < ‖z + Complex.I‖ ^ 2 := by
    have hzI : z + Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    positivity
  have h6 : ‖z + Complex.I‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 := by
    have := norm_add_le z Complex.I
    rw [Complex.norm_I] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have h7 : ‖G z‖ * z.im ≤ ‖G Complex.I‖ * ‖z + Complex.I‖ ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hn] at h1; linarith
  exact h7.trans (mul_le_mul_of_nonneg_left h6 (norm_nonneg _))

/-- On the circle `|u| = R` one has `|u² - R²| = 2 R |Im u|`. -/
lemma norm_sq_sub_sq {u : ℂ} {R : ℝ} (hu : ‖u‖ = R) : ‖u ^ 2 - (R : ℂ) ^ 2‖ = 2 * R * |u.im| := by
  have h3 : (R : ℂ) ^ 2 = u * conj u := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hu]; push_cast; ring
  have h4 : u ^ 2 - (R : ℂ) ^ 2 = u * ((2 * u.im : ℝ) * Complex.I) := by
    rw [h3, pow_two, ← mul_sub, Complex.sub_conj]
  rw [h4, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hu, abs_mul,
    abs_of_pos (two_pos)]; ring

/-- Linear growth, from the maximum principle for `G(z) (z² - R²)`. -/
lemma norm_le_linear {G : ℂ → ℂ} (hG : Differentiable ℂ G) {c : ℝ} (hc0 : 0 ≤ c)
    (hall : ∀ z : ℂ, ‖G z‖ * |z.im| ≤ c * (‖z‖ + 1) ^ 2) (z : ℂ) : ‖G z‖ ≤ 32 * c * (‖z‖ + 1) := by
  have hz0 := norm_nonneg z
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 * (‖z‖ + 1) := ⟨_, rfl⟩
  have hR2 : 2 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have h1 : ‖G z * (z ^ 2 - (R : ℂ) ^ 2)‖ ≤ 8 * c * R ^ 3 := by
    have hd : Differentiable ℂ fun z => G z * (z ^ 2 - (R : ℂ) ^ 2) := hG.mul ((differentiable_id.pow 2).sub_const _)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => G z * (z ^ 2 - (R : ℂ) ^ 2)) (U := ball (0 : ℂ) R)
      isBounded_ball hd.diffContOnCl (fun u hu => ?_) (subset_closure (mem_ball_zero_iff.2 (by linarith)))
    rw [frontier_ball (0 : ℂ) hR0.ne', mem_sphere_zero_iff_norm] at hu
    have h5 := hall u
    rw [hu] at h5
    have h6 : (R + 1) ^ 2 ≤ 4 * R ^ 2 := by nlinarith
    calc ‖G u * (u ^ 2 - (R : ℂ) ^ 2)‖ = 2 * R * (‖G u‖ * |u.im|) := by rw [norm_mul, norm_sq_sub_sq hu]; ring
      _ ≤ 2 * R * (c * (R + 1) ^ 2) := by gcongr
      _ ≤ 2 * R * (c * (4 * R ^ 2)) := by gcongr
      _ = 8 * c * R ^ 3 := by ring
  have h2 : R ^ 2 / 2 ≤ ‖z ^ 2 - (R : ℂ) ^ 2‖ := by
    have h3 := norm_sub_norm_le ((R : ℂ) ^ 2) (z ^ 2)
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0, norm_sub_rev] at h3
    have h4 : ‖z‖ ^ 2 ≤ R ^ 2 / 2 := by rw [hR]; nlinarith
    linarith
  rw [norm_mul] at h1
  have h3 : ‖G z‖ * (R ^ 2 / 2) ≤ 8 * c * R ^ 3 := (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h1
  have h4 : ‖G z‖ ≤ 16 * c * R := by
    have h5 : 8 * c * R ^ 3 = 16 * c * R * (R ^ 2 / 2) := by ring
    rw [h5] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  rw [hR] at h4; linarith

/-- An entire function of linear growth is a polynomial of degree at most one. -/
lemma affine_of_linear_growth {G : ℂ → ℂ} (hG : Differentiable ℂ G) {c : ℝ}
    (hlin : ∀ z : ℂ, ‖G z‖ ≤ c * (‖z‖ + 1)) : ∀ z, G z = deriv G 0 * z + G 0 := by
  have hc : 0 ≤ c := by
    have := (norm_nonneg _).trans (hlin 0); rw [norm_zero] at this; linarith
  have hder : ∀ z : ℂ, ‖deriv G z‖ ≤ 2 * c := fun z => by
    have hρ : 0 < ‖z‖ + 1 := by positivity
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (C := c * (2 * (‖z‖ + 1))) hρ
      hG.diffContOnCl fun u hu => by
        refine (hlin u).trans ?_
        rw [mem_sphere, dist_eq_norm] at hu
        have h2 : ‖u‖ ≤ ‖u - z‖ + ‖z‖ := by simpa using norm_add_le (u - z) z
        refine mul_le_mul_of_nonneg_left ?_ hc
        linarith
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hdc : ∀ z, deriv G z = deriv G 0 := fun z =>
    hG.deriv.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨2 * c, by rintro _ ⟨z, rfl⟩; exact hder z⟩) z 0
  intro z
  have h1 : ∀ z, HasDerivAt (fun z => G z - deriv G 0 * z) 0 z := fun z => by
    refine ((hG z).hasDerivAt.sub ((hasDerivAt_id z).const_mul (deriv G 0))).congr_deriv ?_
    rw [hdc z]; simp
  have h2 := is_const_of_deriv_eq_zero (fun z => (h1 z).differentiableAt) (fun z => (h1 z).deriv) z 0
  simp only [mul_zero, sub_zero] at h2
  linear_combination h2

/-- **Entire functions with a nonnegative imaginary part in the upper half-plane.** An entire function that is real on the real
axis (in the form `G (conj z) = conj (G z)`) and has `Im G ≥ 0` for `Im z > 0` is a real polynomial of degree at most one. -/
theorem affine_of_im_nonneg {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hsymm : ∀ z, G (conj z) = conj (G z))
    (him : ∀ z : ℂ, 0 < z.im → 0 ≤ (G z).im) : ∃ a b : ℝ, ∀ z, G z = a * z + b := by
  -- the bound in both half-planes
  have hall : ∀ z : ℂ, ‖G z‖ * |z.im| ≤ ‖G Complex.I‖ * (‖z‖ + 1) ^ 2 := fun z => by
    rcases lt_trichotomy z.im 0 with h | h | h
    · have h1 := norm_mul_im_le hG him (z := conj z) (by rw [Complex.conj_im]; linarith)
      rwa [hsymm, Complex.norm_conj, Complex.norm_conj, Complex.conj_im, ← abs_of_neg h] at h1
    · rw [h, abs_zero, mul_zero]; positivity
    · have h1 := norm_mul_im_le hG him h
      rwa [abs_of_pos h]
  have haff := affine_of_linear_growth hG (norm_le_linear hG (norm_nonneg _) hall)
  -- the coefficients are real
  have hb : (G 0).im = 0 := by
    have h1 := hsymm 0
    rw [map_zero] at h1
    exact Complex.conj_eq_iff_im.1 h1.symm
  have ha : (deriv G 0).im = 0 := by
    have h1 := hsymm 1
    rw [map_one] at h1
    have h2 := Complex.conj_eq_iff_im.1 h1.symm
    rw [haff 1, mul_one, Complex.add_im, hb, add_zero] at h2; exact h2
  refine ⟨(deriv G 0).re, (G 0).re, fun z => ?_⟩
  rw [haff z]
  congr 1
  · congr 1; exact Complex.ext rfl (by simpa using ha)
  · exact Complex.ext rfl (by simpa using hb)

lemma isPreconnected_cutPlane (a : ℝ) : IsPreconnected (cutPlane a) :=
  isPreconnected_of_discMap (cutMap (show a < a + 1 by linarith))

lemma cutPlane_mono {a b : ℝ} (h : b ≤ a) : cutPlane a ⊆ cutPlane b := fun _ hz =>
  hz.imp id fun h1 => h.trans_lt h1

/-- Two analytic functions on `cutPlane b` that agree on a smaller cut plane agree. -/
lemma eqOn_cutPlane {a b : ℝ} (h : b ≤ a) {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F (cutPlane b))
    (hG : DifferentiableOn ℂ G (cutPlane b)) (hFG : EqOn F G (cutPlane a)) : EqOn F G (cutPlane b) := by
  have hI : Complex.I ∈ cutPlane a := Or.inl (by simp)
  exact (hF.analyticOnNhd (isOpen_cutPlane b)).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd (isOpen_cutPlane b))
    (isPreconnected_cutPlane b) (cutPlane_mono h hI) (hFG.eventuallyEq_of_mem ((isOpen_cutPlane a).mem_nhds hI))

/-- An analytic function on `cutPlane b` that is real at the real points of a smaller cut plane is real at all real points
of its domain. -/
lemma real_of_real {a b : ℝ} (h : b ≤ a) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (cutPlane b))
    (hreal : ∀ x : ℝ, a < x → (F x).im = 0) : ∀ z ∈ cutPlane b, F (conj z) = conj (F z) := by
  have hconj : ∀ z, z ∈ cutPlane b → conj z ∈ cutPlane b := fun z hz => by
    rcases hz with h1 | h1
    · left; rw [Complex.conj_im]; exact neg_ne_zero.2 h1
    · right; rw [Complex.conj_re]; exact h1
  have hG : DifferentiableOn ℂ (fun z => conj (F (conj z))) (cutPlane b) := fun z hz => by
    have h1 : DifferentiableAt ℂ F (conj z) := hF.differentiableAt ((isOpen_cutPlane b).mem_nhds (hconj z hz))
    have h2 := h1.conj_conj
    rw [Complex.conj_conj] at h2
    exact h2.differentiableWithinAt
  have hx : (((a + 1 : ℝ)) : ℂ) ∈ cutPlane b := Or.inr (by rw [Complex.ofReal_re]; linarith)
  have h1 := eqOn_of_real (isOpen_cutPlane b) (isPreconnected_cutPlane b) hG hF hx one_pos fun x hx1 _ => by
    have h2 : a < x := by have := (abs_lt.1 hx1).1; linarith
    rw [Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.2 (hreal x h2)
  intro z hz
  have h2 := h1 (hconj z hz)
  beta_reduce at h2
  rw [Complex.conj_conj] at h2
  exact h2.symm

/-- **The end of the cut.** An analytic function on the plane without `(-∞, a]` that does not extend to an entire function has
a smallest cut: it extends to the plane without `(-∞, b]` for some `b ≤ a`, and this extension has no analytic continuation to a
neighbourhood of `b`. -/
theorem exists_edge {a : ℝ} {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ (cutPlane a))
    (hno : ¬ ∃ Ψ : ℂ → ℂ, Differentiable ℂ Ψ ∧ EqOn Ψ Φ (cutPlane a)) :
    ∃ b ≤ a, ∃ Φ' : ℂ → ℂ, DifferentiableOn ℂ Φ' (cutPlane b) ∧ EqOn Φ' Φ (cutPlane a) ∧
      ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G b ∧ ∀ᶠ x : ℝ in 𝓝[>] b, G x = Φ' x := by
  classical
  set S : Set ℝ := {x | x ≤ a ∧ ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (cutPlane x) ∧ EqOn Ψ Φ (cutPlane a)} with hS
  have haS : a ∈ S := ⟨le_rfl, Φ, hΦ, fun z _ => rfl⟩
  have hchoice : ∀ x : ℝ, ∃ Ψ : ℂ → ℂ, x ∈ S → DifferentiableOn ℂ Ψ (cutPlane x) ∧ EqOn Ψ Φ (cutPlane a) := fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨Ψ, h1, h2⟩ := hx.2; exact ⟨Ψ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨Φ, fun h => absurd h hx⟩
  choose Ψ hΨ using hchoice
  -- the extensions are consistent
  have hcons : ∀ x ∈ S, ∀ y ∈ S, ∀ z, z ∈ cutPlane x → z ∈ cutPlane y → Ψ x z = Ψ y z := by
    have key : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → ∀ z, z ∈ cutPlane y → Ψ x z = Ψ y z := fun x hx y hy hxy z hz =>
      eqOn_cutPlane hy.1 ((hΨ x hx).1.mono (cutPlane_mono hxy)) (hΨ y hy).1
        (fun w hw => ((hΨ x hx).2 hw).trans ((hΨ y hy).2 hw).symm) hz
    intro x hx y hy z hzx hzy
    rcases le_total x y with h | h
    · exact key x hx y hy h z hzy
    · exact (key y hy x hx h z hzx).symm
  -- the union of the extensions, for a family of points that covers `U`
  have hglue : ∀ U : Set ℂ, IsOpen U → (∀ z ∈ U, ∃ x ∈ S, z ∈ cutPlane x) → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
      ∀ z ∈ U, ∀ x ∈ S, z ∈ cutPlane x → F z = Ψ x z := by
    intro U hU hcov
    have h1 : ∀ z : ℂ, ∃ x, z ∈ U → x ∈ S ∧ z ∈ cutPlane x := fun z => by
      by_cases hz : z ∈ U
      · obtain ⟨x, h2, h3⟩ := hcov z hz; exact ⟨x, fun _ => ⟨h2, h3⟩⟩
      · exact ⟨0, fun h => absurd h hz⟩
    choose X hX using h1
    have hF : ∀ z ∈ U, ∀ x ∈ S, z ∈ cutPlane x → Ψ (X z) z = Ψ x z := fun z hz x hx hzx =>
      hcons _ (hX z hz).1 x hx z (hX z hz).2 hzx
    refine ⟨fun z => Ψ (X z) z, fun z hz => DifferentiableAt.differentiableWithinAt ?_, hF⟩
    have h2 := ((hΨ _ (hX z hz).1).1).differentiableAt ((isOpen_cutPlane _).mem_nhds (hX z hz).2)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hz, (isOpen_cutPlane _).mem_nhds (hX z hz).2] with w hw1 hw2
    exact hF w hw1 _ (hX z hz).1 hw2
  -- the cuts are bounded below
  have hbdd : BddBelow S := by
    by_contra hnb
    rw [not_bddBelow_iff] at hnb
    obtain ⟨F, hF1, hF2⟩ := hglue univ isOpen_univ fun z _ => by
      obtain ⟨x, hx, hxz⟩ := hnb z.re
      exact ⟨x, hx, Or.inr hxz⟩
    refine hno ⟨F, fun z => (hF1.differentiableAt univ_mem), fun z hz => ?_⟩
    rw [hF2 z (mem_univ z) a haS hz]; exact (hΨ a haS).2 hz
  set b := sInf S with hb
  have hba : b ≤ a := csInf_le hbdd haS
  obtain ⟨Φ', hΦ'1, hΦ'2⟩ := hglue (cutPlane b) (isOpen_cutPlane b) fun z hz => by
    rcases hz with h | h
    · exact ⟨a, haS, Or.inl h⟩
    · obtain ⟨x, hx, hxz⟩ := exists_lt_of_csInf_lt ⟨a, haS⟩ h
      exact ⟨x, hx, Or.inr hxz⟩
  have hΦ'a : EqOn Φ' Φ (cutPlane a) := fun z hz => by
    rw [hΦ'2 z (cutPlane_mono hba hz) a haS hz]; exact (hΨ a haS).2 hz
  refine ⟨b, hba, Φ', hΦ'1, hΦ'a, ?_⟩
  -- a continuation beyond `b` contradicts the choice of `b`
  rintro ⟨G, hG, hGe⟩
  obtain ⟨r₁, hr₁, hG1⟩ := Metric.eventually_nhds_iff.1 hG.eventually_analyticAt
  obtain ⟨r₂, hr₂, hG2⟩ := Metric.mem_nhdsWithin_iff.1 hGe
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hGd : DifferentiableOn ℂ G (ball (b : ℂ) r) := fun z hz =>
    (hG1 (lt_of_lt_of_le hz (min_le_left _ _))).differentiableAt.differentiableWithinAt
  -- the slit disc is connected
  have hslit : IsPreconnected (ball (b : ℂ) r ∩ cutPlane b) := by
    have hp : (((b + r / 2 : ℝ)) : ℂ) ∈ ball (b : ℂ) r ∩ cutPlane b := by
      constructor
      · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, add_sub_cancel_left, Real.norm_eq_abs,
          abs_of_pos (half_pos hr0)]; exact half_lt_self hr0
      · right; rw [Complex.ofReal_re]; linarith
    have hstar : StarConvex ℝ (((b + r / 2 : ℝ)) : ℂ) (ball (b : ℂ) r ∩ cutPlane b) := by
      refine ((convex_ball _ _).starConvex hp.1).inter ?_
      intro z hz s t hs ht hst
      have h1 : (s • (((b + r / 2 : ℝ)) : ℂ) + t • z).im = t * z.im := by simp
      have h2 : (s • (((b + r / 2 : ℝ)) : ℂ) + t • z).re = s * (b + r / 2) + t * z.re := by simp; ring
      change (s • (((b + r / 2 : ℝ)) : ℂ) + t • z).im ≠ 0 ∨ b < (s • (((b + r / 2 : ℝ)) : ℂ) + t • z).re
      rw [h1, h2]
      rcases ht.eq_or_lt with ht0 | ht0
      · right
        have hs1 : s = 1 := by linarith
        rw [← ht0, hs1]; linarith
      · rcases hz with h | h
        · left; exact mul_ne_zero ht0.ne' h
        · right
          have h3 : t * b < t * z.re := mul_lt_mul_of_pos_left h ht0
          have h4 : s * b ≤ s * (b + r / 2) := mul_le_mul_of_nonneg_left (by linarith) hs
          have h5 : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
          linarith
    exact (hstar.isPathConnected hp).isConnected.isPreconnected
  have hslit_open : IsOpen (ball (b : ℂ) r ∩ cutPlane b) := isOpen_ball.inter (isOpen_cutPlane b)
  have hGΦ : EqOn G Φ' (ball (b : ℂ) r ∩ cutPlane b) := by
    refine eqOn_of_real hslit_open hslit (hGd.mono inter_subset_left) (hΦ'1.mono inter_subset_right)
      (x₀ := b + r / 2) (ε := r / 2) ?_ (half_pos hr0) fun x hx _ => ?_
    · constructor
      · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, add_sub_cancel_left, Real.norm_eq_abs,
          abs_of_pos (half_pos hr0)]; exact half_lt_self hr0
      · right; rw [Complex.ofReal_re]; linarith
    · obtain ⟨h1, h2⟩ := abs_lt.1 hx
      refine hG2 ⟨?_, ?_⟩
      · rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have := min_le_right r₁ r₂; linarith
      · change b < x; linarith
  -- the extension to `cutPlane (b - r)`
  have hlow : b - r ∈ S := by
    refine ⟨by linarith, fun z => if z ∈ cutPlane b then Φ' z else G z, fun z hz => ?_, fun z hz => ?_⟩
    · refine DifferentiableAt.differentiableWithinAt ?_
      by_cases hzb : z ∈ cutPlane b
      · refine (hΦ'1.differentiableAt ((isOpen_cutPlane b).mem_nhds hzb)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_cutPlane b).mem_nhds hzb] with w hw
        simp only [hw, ite_true]
      · have h1 : z.im = 0 := by by_contra h; exact hzb (Or.inl h)
        have h2 : z.re ≤ b := by by_contra h; exact hzb (Or.inr (not_le.1 h))
        have h3 : b - r < z.re := hz.resolve_left (not_not.2 h1)
        have hzball : z ∈ ball (b : ℂ) r := by
          have h4 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h1)
          rw [h4, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          constructor <;> linarith
        refine (hGd.differentiableAt (isOpen_ball.mem_nhds hzball)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hzball] with w hw
        by_cases hwb : w ∈ cutPlane b
        · simp only [hwb, ite_true]; exact (hGΦ ⟨hw, hwb⟩).symm
        · simp only [hwb, ite_false]
    · have h1 : z ∈ cutPlane b := cutPlane_mono hba hz
      simp only [h1, ite_true]; exact hΦ'a hz
  have := csInf_le hbdd hlow
  linarith

end Edge


/-! ### Two dimensions: the theorem -/

section TwoDimMain

lemma lamW_mem {g₀ lam₀ : ℝ} (hg₀ : 0 < g₀) (h : ∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 → lam₀ < lamR b) {w : ℂ}
    (hw : w ∈ physicalRegion (g₀ ^ 2)) : lamW w ∈ cutPlane lam₀ := by
  have h1 : w = ((Real.log (Real.exp w.re) : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
    rw [Real.log_exp, Complex.re_add_im]
  rw [h1, lamW_eq _ _ (Real.exp_pos _)]
  rcases hw with h2 | h2
  · exact Or.inl (im_lam_pos (Real.exp_pos _) h2.1 h2.2).ne'
  · rw [h2.1, lam_zero (Real.exp_pos _)]
    right
    rw [Complex.ofReal_re]
    refine h _ (Real.exp_pos _) ?_
    rw [← Real.le_log_iff_exp_le (by positivity)]; exact h2.2

/-- **Theorem 3 (a), (b), (c): the energy density of `φ³` theory in two dimensions.**

`latticeZ (m+1) a g v ζ` is the partition function with the potential `½ φ² + i g (φ³ - 3 v φ + ζ φ)` on a square lattice with
`(m+1)²` sites and the spacing `a = L/(m+1)` on a torus of the side `L`, and `latticeN` the one of the free field. The analytic
inputs are hypotheses:
* `hvar`: the variance `v a` in the normal ordering diverges like `(1/2π) log (1/a)`, up to a constant;
* `hfree`: the free energy per area of the free field with mass one, together with the normal ordering, tends to `-1/(8π)`, up to
  a term `ε L` that vanishes for `L → ∞`;
* `hlim`: the partition functions on the lattice converge at every `ζ` as the spacing tends to zero, for `0 < g ≤ g₀`
  (the limit is called `Z g L ζ`);
* `hnonzero`, `hbound`, `hconv` (Proposition 4): for `0 < g ≤ g₀` and large `L` the function `Z g L` has no zero with `|ζ| ≤ 2`, and `|log |Z g L 0|| ≤ K g L²`, Eq. (4.11); for `g = g₀`
  the free energy per area converges at the real points of this disc.

By `hbound` the energy density is bounded for `b → 0`, so that `Φ(λ) ≃ (2/(3√3)) λ^(3/2)` for `λ → +∞` (`free_energy_asymptotics`). This excludes that `Φ'` is constant or a polynomial of degree one (`not_quadratic`).

Conclusion, with `b₀ = g₀²`:
* (a) for `0 < b ≤ b₀` the energy density `e b = lim -(1/L²) log Z` exists (`Z` is real and not zero for large `L`);
* (b) there are a real number `lam₀` and a function `Φ`, analytic on the plane without `(-∞, lam₀]`, real at real points, with
  **`Im Φ' > 0` for `Im λ > 0`**, such that `e b = b^(1/2) Φ(λ(b)) - 1/(108 b) - 1/(8π)`; the number `lam₀` is the smallest possible one:
  `Φ` has no analytic continuation to a neighbourhood of `lam₀`;
* (c) **`e` continues analytically to all `b = ρ e^{iα}` with `ρ > 0` and `-π ≤ α < 0`**: `energyW Φ` is analytic at every point of
  `physicalRegion b₀` in the plane of `w = log b`, and it is `e b` for `w = log b`, `0 < b ≤ b₀`;
* at `α = -π`, for every strength `ρ`, the energy density of the false vacuum is
  `1/(108 ρ) - 1/(8π) - i ρ^(1/2) Φ(ℓ(ρ) + 3i/8)`, Eq. (4.9);
* one function describes all couplings and all constant `ζ`, Eq. (4.16): for `Im ζ ≠ 0` or `|ζ| < 1`
  `-(1/L²) log |Z g L ζ| → Re [g Φ(λ(g²) + ζ) - 1/(108 g²) - 1/(8π) - ζ/6]`. -/
theorem false_vacuum_two_dim {g₀ : ℝ} (hg₀ : 0 < g₀) {v : ℝ → ℝ} {Z : ℝ → ℝ → ℂ → ℂ}
    (hvar : ∃ c, Tendsto (fun a : ℝ => v a + 1 / (2 * Real.pi) * Real.log a) (𝓝[>] 0) (𝓝 c))
    (hfree : ∃ (N₀ : ℕ → ℝ) (ε : ℝ → ℝ), (∀ m, 0 < N₀ m) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ L : ℝ, 0 < L →
      Tendsto (fun m : ℕ => v (L / (m + 1)) / 2 + (L ^ 2)⁻¹ * Real.log (latticeN (m + 1) (L / (m + 1)) / N₀ m)) atTop
        (𝓝 (-(1 / (8 * Real.pi)) + ε L)))
    (hlim : ∀ g L : ℝ, 0 < g → g ≤ g₀ → 0 < L → ∀ ζ, Tendsto (fun m : ℕ =>
      latticeZ (m + 1) (L / (m + 1)) g (v (L / (m + 1))) ζ / latticeN (m + 1) (L / (m + 1))) atTop (𝓝 (Z g L ζ)))
    (hnonzero : ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ᶠ L in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ 2 → Z g L ζ ≠ 0)
    (hbound : ∃ K : ℝ, ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ᶠ L in atTop, |Real.log ‖Z g L 0‖| ≤ K * g * L ^ 2)
    (hconv : ∀ x : ℝ, |x| ≤ 2 → ∃ l, Tendsto (fun L : ℝ => (L ^ 2)⁻¹ * Real.log ‖Z g₀ L x‖) atTop (𝓝 l)) :
    ∃ (e : ℝ → ℝ) (lam₀ : ℝ) (Φ : ℂ → ℂ),
      (∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 →
        Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖Z (Real.sqrt b) L 0‖)) atTop (𝓝 (e b))) ∧
      DifferentiableOn ℂ Φ (cutPlane lam₀) ∧ (∀ x : ℝ, lam₀ < x → (Φ x).im = 0) ∧
      (∀ z : ℂ, 0 < z.im → 0 < (deriv Φ z).im) ∧
      (∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 →
        lam₀ < lamR b ∧ (e b : ℂ) = Real.sqrt b * Φ (lamR b) - 1 / (108 * b) - 1 / (8 * Real.pi)) ∧
      (¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G lam₀ ∧ ∀ᶠ x : ℝ in 𝓝[>] lam₀, G x = Φ x) ∧
      (∀ w ∈ physicalRegion (g₀ ^ 2), AnalyticAt ℂ (energyW Φ) w) ∧
      (∀ b : ℝ, 0 < b → b ≤ g₀ ^ 2 → energyW Φ (Real.log b : ℝ) = e b) ∧
      (∀ ρ : ℝ, 0 < ρ → energyW Φ ((Real.log ρ : ℝ) - Real.pi * Complex.I) =
        1 / (108 * ρ) - 1 / (8 * Real.pi) - Complex.I * Real.sqrt ρ * Φ (ell ρ + 3 / 8 * Complex.I)) ∧
      ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ ζ : ℂ, (ζ.im ≠ 0 ∨ ‖ζ‖ < 1) →
        Tendsto (fun L : ℝ => -((L ^ 2)⁻¹ * Real.log ‖Z g L ζ‖)) atTop
          (𝓝 (g * (Φ (lamR (g ^ 2) + ζ)).re - 1 / (108 * g ^ 2) - 1 / (8 * Real.pi) - ζ.re / 6)) := by
  obtain ⟨e, a, Φ, ha, h1, h2, h3, h4, h5, h6, h7, h8, h9, hasym⟩ := two_dim_free_energy hg₀ hvar hfree hlim hnonzero hbound hconv
  -- the arguments off the cut
  have hdom : ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ ζ : ℂ, (ζ.im ≠ 0 ∨ ‖ζ‖ < 1) → (lamR (g ^ 2) : ℂ) + ζ ∈ cutPlane a := by
    intro g hg hgg ζ hζ
    rcases hζ with hζ | hζ
    · left; rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hζ
    · right
      rw [Complex.add_re, Complex.ofReal_re]
      have h10 : lamR (g₀ ^ 2) ≤ lamR (g ^ 2) := by
        rcases hgg.eq_or_lt with h | h
        · rw [h]
        · exact (lamR_strictAnti (show (0 : ℝ) < g ^ 2 by positivity) (show (0 : ℝ) < g₀ ^ 2 by positivity)
            (pow_lt_pow_left₀ h hg.le two_ne_zero)).le
      have h11 := (abs_le.1 (Complex.abs_re_le_norm ζ)).1
      rw [ha]; linarith
  -- `Φ` does not extend to an entire function
  have hno : ¬ ∃ Ψ : ℂ → ℂ, Differentiable ℂ Ψ ∧ EqOn Ψ Φ (cutPlane a) := by
    rintro ⟨Ψ, hΨ, hΨΦ⟩
    have hsymm : ∀ z, Ψ (conj z) = conj (Ψ z) := fun z => by
      refine real_of_real (a := a) (b := min a (z.re - 1)) (min_le_left _ _) hΨ.differentiableOn (fun x hx => ?_) z ?_
      · rw [hΨΦ (show (x : ℂ) ∈ cutPlane a from Or.inr (by simpa using hx))]; exact h3 x hx
      · right; exact (min_le_right _ _).trans_lt (by linarith)
    have hd : ∀ z : ℂ, 0 < z.im → deriv Ψ z = deriv Φ z := fun z hz => by
      have h10 : Ψ =ᶠ[𝓝 z] Φ := hΨΦ.eventuallyEq_of_mem ((isOpen_cutPlane a).mem_nhds (Or.inl hz.ne'))
      exact h10.deriv_eq
    obtain ⟨p, q, hpq⟩ := affine_of_im_nonneg (G := deriv Ψ) hΨ.deriv (fun z => by
        have h10 : (conj ∘ Ψ ∘ conj : ℂ → ℂ) = Ψ := by
          ext w; simp only [Function.comp_apply]; rw [hsymm, Complex.conj_conj]
        have h11 : HasDerivAt (conj ∘ Ψ ∘ conj : ℂ → ℂ) (conj (deriv Ψ z)) (conj z) :=
          (hΨ z).hasDerivAt.conj_conj
        rw [h10] at h11
        exact h11.deriv) fun z hz => by rw [hd z hz]; exact (h4 z hz).le
    -- `Ψ` is a quadratic polynomial
    set s : ℝ := (Ψ 0).re with hs
    have hs' : Ψ 0 = (s : ℂ) := by
      have h10 := hsymm 0
      rw [map_zero] at h10
      exact Complex.ext rfl (by simpa using Complex.conj_eq_iff_im.1 h10.symm)
    have hquad : ∀ z, Ψ z = p * z ^ 2 / 2 + q * z + s := fun z => by
      have h10 : ∀ z, HasDerivAt (fun z => Ψ z - (p * z ^ 2 / 2 + q * z)) 0 z := fun z => by
        have h11 := (hΨ z).hasDerivAt.sub ((((hasDerivAt_pow 2 z).const_mul (p : ℂ)).div_const 2).add
          ((hasDerivAt_id z).const_mul (q : ℂ)))
        refine h11.congr_deriv ?_
        rw [hpq z]; simp; ring
      have h12 := is_const_of_deriv_eq_zero (fun z => (h10 z).differentiableAt) (fun z => (h10 z).deriv) z 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, add_zero, sub_zero] at h12
      rw [hs'] at h12; linear_combination h12
    -- but `Φ` grows like `λ^(3/2)`
    refine not_quadratic hasym (a := a) (p := p) (q := q) (s := s) fun x hx => ?_
    have h10 : Φ x = ((p * x ^ 2 / 2 + q * x + s : ℝ) : ℂ) := by
      rw [← hΨΦ (show (x : ℂ) ∈ cutPlane a from Or.inr (by simpa using hx)), hquad]; push_cast; ring
    rw [h10, Complex.ofReal_re]
  obtain ⟨b, hba, Φ', hd, hEq, hsing⟩ := exists_edge h2 hno
  have hmem : ∀ x : ℝ, a < x → (x : ℂ) ∈ cutPlane a := fun x hx => Or.inr (by simpa using hx)
  have hnear : ∀ z ∈ cutPlane a, Φ' =ᶠ[𝓝 z] Φ := fun z hz =>
    hEq.eventuallyEq_of_mem ((isOpen_cutPlane a).mem_nhds hz)
  refine ⟨e, b, Φ', h1, hd, fun x hx => ?_, fun z hz => ?_, fun β hβ hββ => ⟨hba.trans_lt (h5 β hβ hββ).1, ?_⟩, hsing,
    fun w hw => ?_, fun β hβ hββ => ?_, fun ρ hρ => ?_, fun g hg hgg ζ hζ => ?_⟩
  · have h10 := real_of_real hba hd (fun x hx => by rw [hEq (hmem x hx)]; exact h3 x hx) x
      (Or.inr (by simpa using hx))
    rw [Complex.conj_ofReal] at h10
    exact Complex.conj_eq_iff_im.1 h10.symm
  · rw [(hnear z (Or.inl hz.ne')).deriv_eq]; exact h4 z hz
  · rw [hEq (hmem _ (h5 β hβ hββ).1)]; exact (h5 β hβ hββ).2
  · have h10 := lamW_mem hg₀ (fun β hβ hββ => (h5 β hβ hββ).1) hw
    refine (h6 w hw).congr ?_
    filter_upwards [(differentiable_lamW.continuous.tendsto w).eventually (hnear _ h10)] with w' h11
    rw [energyW, energyW, h11]
  · rw [← h7 β hβ hββ, energyW, energyW, hEq (lamW_mem hg₀ (fun β hβ hββ => (h5 β hβ hββ).1) (Or.inr ⟨by simp, by
      rw [Complex.ofReal_re]; exact Real.log_le_log hβ hββ⟩))]
  · have h10 : ((ell ρ : ℝ) : ℂ) + 3 / 8 * Complex.I ∈ cutPlane a := by
      left
      rw [show (3 : ℂ) / 8 = ((3 / 8 : ℝ) : ℂ) by push_cast; rfl, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
        Complex.I_im]
      norm_num
    have h11 : lamW (((Real.log ρ : ℝ) : ℂ) - Real.pi * Complex.I) = ell ρ + 3 / 8 * Complex.I := by
      have h0 : ((Real.log ρ : ℝ) : ℂ) - Real.pi * Complex.I = ((Real.log ρ : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h0, lamW_eq ρ _ hρ, lam_neg_pi ρ hρ]; push_cast; ring
    rw [hEq h10, ← h8 ρ hρ, energyW, energyW, h11, hEq h10]
  · rw [hEq (hdom g hg hgg ζ hζ)]
    exact h9 g hg hgg ζ (hdom g hg hgg ζ hζ)

end TwoDimMain

end FalseVacuum
