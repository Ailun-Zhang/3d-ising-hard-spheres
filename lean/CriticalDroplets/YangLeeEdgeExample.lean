import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import CriticalDroplets.YangLeeEdge

/-!
# The facts (i)–(iii) do not imply the disc property

`counter`: **Theorem 6.** For every point `z₁` outside the closed wedges there is a scaling function with the facts (i)–(iii) of `YangLeeEdge` that has poles at
`z₁` and `conj z₁`, is otherwise analytic in the plane without the two radial cuts, and belongs to a magnetization that is odd in `h` for `t > 0`.

The example and the proof are those of the text, Eq. (7.7).
* The map `z = (1-θ²) θ^(-1/Δ)`, Eq. (7.5), is injective for `Re θ > 0`, because `-dz/dW = (p/θ + (2-p) θ)/(1-p)`, `W = θ^(1-p)`, `p = 1/Δ`, has a positive real
  part in a convex sector (`injOn_zmap`; no winding numbers). Its image is open and closed in the plane without the cuts (`image_zmap`).
* The positivity of `Re M` follows for all `Re h > 0` directly from the phases of `θ` and `h` (`phases_of_zmap`, `phase_bound`, `exists_eta`; no boundary values,
  no principle of Phragmén and Lindelöf). For `t > 0` the phase of `θ` lies between `0` and the phase of `h`; for `t ≤ 0` the two have opposite signs.

The analyticity for `|h| < xe` is the convergence of an iteration: `θ = h (1-θ²)^Δ` is a contraction on `|θ| < θ_c` (`Tmap_lipschitz`).

| symbol | meaning |
|---|---|
| `zmap p`, `thet p` | the map (7.5) and its inverse, `p = 1/Δ` |
| `hmap p`, `Tht p` | `h = θ (1-θ²)^(-Δ)` and its inverse for `|h| < xe` |
| `omg θ₁` | the factor `ω` of Eq. (7.7) |
| `Fex β p η z₁` | the scaling function of the example, before the choice of the unit of the field |
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

namespace YangLeeEdge

/-! ### The inverse of an injective analytic function -/

section Inverse

/-- The inverse of an injective analytic function with nonvanishing derivative is analytic. -/
lemma hasDerivAt_invFunOn {f f' : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ∀ z ∈ U, HasStrictDerivAt f (f' z) z)
    (hf' : ∀ z ∈ U, f' z ≠ 0) (hinj : InjOn f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (Function.invFunOn f U) (f' z)⁻¹ (f z) ∧ f '' U ∈ 𝓝 (f z) := by
  have hleft : ∀ y ∈ U, Function.invFunOn f U (f y) = y := fun y hy => hinj.leftInvOn_invFunOn hy
  have himg : ∀ V ∈ 𝓝 z, f '' V ∈ 𝓝 (f z) := fun V hV => by
    rw [← (hf z hz).map_nhds_eq (hf' z hz)]; exact image_mem_map hV
  have hUz : U ∈ 𝓝 z := hU.mem_nhds hz
  refine ⟨?_, himg U hUz⟩
  have hcont : ContinuousAt (Function.invFunOn f U) (f z) := by
    rw [ContinuousAt, hleft z hz]
    intro V hV
    rw [mem_map]
    refine mem_of_superset (himg (V ∩ U) (inter_mem hV hUz)) ?_
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    change Function.invFunOn f U (f y) ∈ V
    rw [hleft y hy2]; exact hy1
  refine HasDerivAt.of_local_left_inverse (f := f) hcont ?_ (hf' z hz) ?_
  · rw [hleft z hz]; exact (hf z hz).hasDerivAt
  · filter_upwards [himg U hUz] with w hw
    exact Function.invFunOn_eq hw

end Inverse

/-! ### The parametric map -/

section Map

variable {p : ℝ}

/-- The map of the parametric representation, Eq. (7.5): `z = (1 - θ²) θ^(-p)`, `p = 1/Δ`. -/
noncomputable def zmap (p : ℝ) (θ : ℂ) : ℂ := (1 - θ ^ 2) * Complex.exp (-(Complex.log θ * (p : ℝ)))

/-- The half-plane `Re θ > 0`. -/
def rhp : Set ℂ := {θ | 0 < θ.re}

lemma isOpen_rhp : IsOpen rhp := isOpen_halfPlane

lemma rhp_slit {θ : ℂ} (h : θ ∈ rhp) : θ ∈ Complex.slitPlane := Or.inl h

/-- The derivative of the map. -/
noncomputable def zder (p : ℝ) (θ : ℂ) : ℂ := -((p / θ + (2 - p) * θ) * Complex.exp (-(Complex.log θ * (p : ℝ))))

lemma hasDerivAt_zmap (p : ℝ) {θ : ℂ} (hθ : θ ∈ Complex.slitPlane) : HasDerivAt (zmap p) (zder p θ) θ := by
  have h0 := Complex.slitPlane_ne_zero hθ
  have h1 : HasDerivAt (fun θ : ℂ => 1 - θ ^ 2) (-(2 * θ)) θ := by
    have := (hasDerivAt_pow 2 θ).const_sub 1
    simpa using this
  have h2 : HasDerivAt (fun θ : ℂ => Complex.exp (-(Complex.log θ * (p : ℝ))))
      (Complex.exp (-(Complex.log θ * (p : ℝ))) * -(θ⁻¹ * (p : ℝ))) θ :=
    (((Complex.hasDerivAt_log hθ).mul_const _).neg).cexp
  refine (h1.mul h2).congr_deriv ?_
  rw [zder]; field_simp; ring

lemma differentiableOn_zmap (p : ℝ) : DifferentiableOn ℂ (zmap p) Complex.slitPlane := fun _ hθ =>
  (hasDerivAt_zmap p hθ).differentiableAt.differentiableWithinAt

lemma hasStrictDerivAt_zmap (p : ℝ) {θ : ℂ} (hθ : θ ∈ Complex.slitPlane) : HasStrictDerivAt (zmap p) (zder p θ) θ := by
  have h1 := ((differentiableOn_zmap p).analyticAt (Complex.isOpen_slitPlane.mem_nhds hθ)).hasStrictDerivAt
  rwa [(hasDerivAt_zmap p hθ).deriv] at h1

/-- `p/θ + (2-p) θ` has a positive real part for `Re θ > 0`. -/
lemma re_force_pos (hp : 0 < p) (hp1 : p < 1) {θ : ℂ} (hθ : θ ∈ rhp) : 0 < ((p : ℂ) / θ + (2 - p) * θ).re := by
  have h1 : 0 < θ.re := hθ
  have h2 : (p : ℂ) / θ = (p : ℂ) * θ⁻¹ := div_eq_mul_inv _ _
  have h3 : ((2 : ℂ) - p) = ((2 - p : ℝ) : ℂ) := by push_cast; ring
  have h0 : θ ≠ 0 := Complex.slitPlane_ne_zero (rhp_slit hθ)
  rw [h2, h3, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.inv_re]
  have h4 : 0 < Complex.normSq θ := Complex.normSq_pos.2 h0
  have h5 : 0 < 2 - p := by linarith
  positivity

lemma zder_ne_zero (hp : 0 < p) (hp1 : p < 1) {θ : ℂ} (hθ : θ ∈ rhp) : zder p θ ≠ 0 := by
  rw [zder]
  refine neg_ne_zero.2 (mul_ne_zero (fun h => ?_) (Complex.exp_ne_zero _))
  have := re_force_pos hp hp1 hθ
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- A sector with half-angle `π/2 - ψ`, as an intersection of two half-planes. -/
def sector (ψ : ℝ) : Set ℂ := {V | 0 < (V * Complex.exp (ψ * Complex.I)).re ∧ 0 < (V * Complex.exp (-(ψ * Complex.I))).re}

lemma convex_sector (ψ : ℝ) : Convex ℝ (sector ψ) := by
  have h1 : ∀ e : ℂ, Convex ℝ {V : ℂ | 0 < (V * e).re} := fun e => by
    intro V hV V' hV' a b ha hb hab
    have h2 : 0 < (V * e).re := hV
    have h3 : 0 < (V' * e).re := hV'
    change 0 < ((a • V + b • V') * e).re
    rw [add_mul, Complex.add_re, smul_mul_assoc, smul_mul_assoc, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    rcases ha.eq_or_lt with h4 | h4
    · have : b = 1 := by linarith
      rw [← h4, this]; linarith
    · have := mul_pos h4 h2
      have := mul_nonneg hb h3.le
      linarith
  exact (h1 _).inter (h1 _)

lemma re_mul_exp (V : ℂ) (ψ : ℝ) : (V * Complex.exp (ψ * Complex.I)).re = ‖V‖ * Real.cos (V.arg + ψ) := by
  have h1 : V * Complex.exp (ψ * Complex.I) = (‖V‖ : ℂ) * Complex.exp (((V.arg + ψ : ℝ) : ℂ) * Complex.I) := by
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I V]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma mem_sector_iff {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < Real.pi / 2) {V : ℂ} :
    V ∈ sector ψ ↔ V ≠ 0 ∧ |V.arg| < Real.pi / 2 - ψ := by
  have hpi := Real.pi_pos
  have h1 : (V * Complex.exp (-(ψ * Complex.I))).re = ‖V‖ * Real.cos (V.arg + -ψ) := by
    rw [← re_mul_exp]; congr 3; push_cast; ring
  change 0 < (V * Complex.exp (ψ * Complex.I)).re ∧ 0 < (V * Complex.exp (-(ψ * Complex.I))).re ↔ _
  rw [re_mul_exp, h1]
  have h2 := Complex.neg_pi_lt_arg V
  have h3 := Complex.arg_le_pi V
  constructor
  · rintro ⟨h4, h5⟩
    have hV : V ≠ 0 := fun h => by rw [h, norm_zero, zero_mul] at h4; exact lt_irrefl _ h4
    have hV' : 0 < ‖V‖ := norm_pos_iff.2 hV
    have h6 := (mul_pos_iff_of_pos_left hV').1 h4
    have h7 := (mul_pos_iff_of_pos_left hV').1 h5
    refine ⟨hV, abs_lt.2 ⟨?_, ?_⟩⟩
    · by_contra h8
      push Not at h8
      -- `arg V - ψ ≤ -π/2`, where the cosine is not positive
      have h9 : Real.cos (V.arg + -ψ) ≤ 0 := by
        rw [← Real.cos_neg]
        rcases le_or_gt (-(V.arg + -ψ)) (Real.pi + Real.pi / 2) with h10 | h10
        · exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) h10
        · linarith
      linarith
    · by_contra h8
      push Not at h8
      have h9 : Real.cos (V.arg + ψ) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      linarith
  · rintro ⟨hV, h4⟩
    have hV' : 0 < ‖V‖ := norm_pos_iff.2 hV
    have h5 := abs_lt.1 h4
    exact ⟨mul_pos hV' (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩),
      mul_pos hV' (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)⟩

/-- **The map is injective on `Re θ > 0`.** With `W = θ^(1-p)`, which runs over a convex sector, `-dz/dW = (p/θ + (2-p) θ)/(1-p)` has a positive
real part. -/
theorem injOn_zmap (hp : 0 < p) (hp1 : p < 1) : InjOn (zmap p) rhp := by
  intro θ₁ h₁ θ₂ h₂ heq
  have hpi := Real.pi_pos
  have hq : 0 < 1 - p := by linarith
  set ψ : ℝ := p * (Real.pi / 2) with hψ
  have hψ0 : 0 < ψ := by positivity
  have hψ1 : ψ < Real.pi / 2 := by rw [hψ]; nlinarith
  have hφ : Real.pi / 2 - ψ = (1 - p) * (Real.pi / 2) := by rw [hψ]; ring
  -- the variable `W`
  set W : ℂ → ℂ := fun θ => Complex.exp (Complex.log θ * ((1 - p : ℝ) : ℂ)) with hW
  have hlogW : ∀ θ ∈ rhp, Complex.log (W θ) = Complex.log θ * ((1 - p : ℝ) : ℂ) := fun θ hθ => by
    have h1 := abs_lt.1 (show |(Complex.log θ).im - 0| < Real.pi / 2 from log_mem_strip hθ)
    refine Complex.log_exp ?_ ?_
    · rw [Complex.im_mul_ofReal]; nlinarith
    · rw [Complex.im_mul_ofReal]; nlinarith
  have hWs : ∀ θ ∈ rhp, W θ ∈ sector ψ := fun θ hθ => by
    rw [mem_sector_iff hψ0 hψ1, hφ]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [← Complex.log_im, hlogW θ hθ, Complex.im_mul_ofReal, abs_mul, abs_of_pos hq, mul_comm]
    have h1 : |(Complex.log θ).im - 0| < Real.pi / 2 := log_mem_strip hθ
    rw [sub_zero] at h1
    exact mul_lt_mul_of_pos_left h1 hq
  -- the straight path between the two values of `W`
  set D : ℂ := W θ₂ - W θ₁ with hD
  set V : ℝ → ℂ := fun s => W θ₁ + s * D with hV
  have hVs : ∀ s ∈ Icc (0 : ℝ) 1, V s ∈ sector ψ := fun s hs => by
    have h1 := convex_sector ψ (hWs θ₁ h₁) (hWs θ₂ h₂) (show 0 ≤ 1 - s by linarith [hs.2]) hs.1 (by ring)
    have h2 : V s = (1 - s) • W θ₁ + s • W θ₂ := by
      rw [hV, hD]; beta_reduce; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [h2]; exact h1
  set T : ℝ → ℂ := fun s => Complex.exp (Complex.log (V s) * ((1 / (1 - p) : ℝ) : ℂ)) with hT
  have hTlog : ∀ s ∈ Icc (0 : ℝ) 1, Complex.log (T s) = Complex.log (V s) * ((1 / (1 - p) : ℝ) : ℂ) ∧ T s ∈ rhp := fun s hs => by
    have h1 := ((mem_sector_iff hψ0 hψ1).1 (hVs s hs)).2
    rw [hφ, ← Complex.log_im] at h1
    have h2 : |(Complex.log (V s)).im * (1 / (1 - p))| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (show 0 < 1 / (1 - p) by positivity)]
      have := mul_lt_mul_of_pos_right h1 (show 0 < 1 / (1 - p) by positivity)
      rwa [show (1 - p) * (Real.pi / 2) * (1 / (1 - p)) = Real.pi / 2 by field_simp] at this
    have h3 := abs_lt.1 h2
    refine ⟨Complex.log_exp ?_ ?_, ?_⟩
    · rw [Complex.im_mul_ofReal]; linarith
    · rw [Complex.im_mul_ofReal]; linarith
    · refine exp_re_pos ?_
      rw [mem_strip, sub_zero, Complex.im_mul_ofReal]; exact h2
  have hV0 : ∀ s ∈ Icc (0 : ℝ) 1, V s ∈ Complex.slitPlane := fun s hs => by
    have h1 := (mem_sector_iff hψ0 hψ1).1 (hVs s hs)
    rcases Complex.abs_arg_lt_pi_div_two_iff.1 (h1.2.trans (by linarith)) with h2 | h2
    · exact Or.inl h2
    · exact absurd h2 h1.1
  have hTe : ∀ θ ∈ rhp, Complex.exp (Complex.log (W θ) * ((1 / (1 - p) : ℝ) : ℂ)) = θ := fun θ hθ => by
    have hq' : ((1 - p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [hlogW θ hθ, mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hq.ne', Complex.ofReal_one, mul_one,
      Complex.exp_log (Complex.slitPlane_ne_zero (rhp_slit hθ))]
  -- the derivative along the path
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => zmap p (T s))
      (-(((p : ℂ) / T s + (2 - p) * T s) * D * ((1 / (1 - p) : ℝ) : ℂ))) s := fun s hs => by
    have h1 : HasDerivAt V D s := by
      have h2 := ((hasDerivAt_id (s : ℂ)).mul_const D).const_add (W θ₁)
      have h3 := h2.comp_ofReal
      refine h3.congr_deriv (by ring)
    have h4 : HasDerivAt T (Complex.exp (Complex.log (V s) * ((1 / (1 - p) : ℝ) : ℂ)) * (D / V s * ((1 / (1 - p) : ℝ) : ℂ))) s :=
      ((h1.clog_real (hV0 s hs)).mul_const _).cexp
    have h5 := (hasDerivAt_zmap p (rhp_slit (hTlog s hs).2)).comp s h4
    refine h5.congr_deriv ?_
    have hT0 : T s ≠ 0 := Complex.exp_ne_zero _
    have hV00 := Complex.slitPlane_ne_zero (hV0 s hs)
    have h6 : Complex.exp (Complex.log (V s) * ((1 / (1 - p) : ℝ) : ℂ)) = T s := rfl
    have hq' : (1 - p : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    -- `V = T exp (-p log T)`
    have h7 : T s * Complex.exp (-(Complex.log (T s) * (p : ℝ))) = V s := by
      nth_rw 1 [← Complex.exp_log hT0]
      rw [← Complex.exp_add, (hTlog s hs).1]
      have h8 : Complex.log (V s) * ((1 / (1 - p) : ℝ) : ℂ) + -(Complex.log (V s) * ((1 / (1 - p) : ℝ) : ℂ) * (p : ℝ)) = Complex.log (V s) := by
        push_cast; field_simp; ring
      rw [h8, Complex.exp_log hV00]
    rw [h6, zder]
    have h9 : Complex.exp (-(Complex.log (T s) * (p : ℝ))) = V s / T s := by rw [← h7]; field_simp
    rw [h9]; field_simp
  by_contra hne
  have hD0 : D ≠ 0 := fun h => by
    have h1 : W θ₁ = W θ₂ := (sub_eq_zero.1 h).symm
    apply hne
    rw [← hTe θ₁ h₁, ← hTe θ₂ h₂, h1]
  -- Rolle's theorem for the component of `z` along `D`
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (zmap p (T s) * conj D).re)
      (-(((p : ℂ) / T s + (2 - p) * T s).re * Complex.normSq D * (1 / (1 - p)))) s := fun s hs => by
    have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hder s hs).mul_const (conj D)))
    refine h1.congr_deriv ?_
    rw [Complex.reCLM_apply]
    have h2 : -(((p : ℂ) / T s + (2 - p) * T s) * D * ((1 / (1 - p) : ℝ) : ℂ)) * conj D =
        ((-(Complex.normSq D * (1 / (1 - p))) : ℝ) : ℂ) * ((p : ℂ) / T s + (2 - p) * T s) := by
      have h3 := Complex.mul_conj D
      push_cast; rw [← h3]; ring
    rw [h2, Complex.re_ofReal_mul]; ring
  have he0 : T 0 = θ₁ := by
    rw [hT, hV]; beta_reduce; rw [Complex.ofReal_zero, zero_mul, add_zero]; exact hTe θ₁ h₁
  have he1 : T 1 = θ₂ := by
    rw [hT, hV, hD]; beta_reduce; rw [Complex.ofReal_one, one_mul, add_sub_cancel]; exact hTe θ₂ h₂
  obtain ⟨s, hs, h0⟩ := exists_hasDerivAt_eq_zero (f := fun s : ℝ => (zmap p (T s) * conj D).re)
    (f' := fun s => -(((p : ℂ) / T s + (2 - p) * T s).re * Complex.normSq D * (1 / (1 - p)))) zero_lt_one
    (fun s hs => (hu s hs).continuousAt.continuousWithinAt) (by rw [he0, he1, heq]) fun s hs => hu s (Ioo_subset_Icc_self hs)
  have h1 := re_force_pos hp hp1 (hTlog s (Ioo_subset_Icc_self hs)).2
  have h2 := Complex.normSq_pos.2 hD0
  have h3 : 0 < ((p : ℂ) / T s + (2 - p) * T s).re * Complex.normSq D * (1 / (1 - p)) := by positivity
  linarith

end Map


section Image

variable {p : ℝ}

/-- The position of the edge in the variable `θ`: `θ_c = (2Δ-1)^(-1/2) = (p/(2-p))^(1/2)`. -/
noncomputable def thc (p : ℝ) : ℝ := Real.sqrt (p / (2 - p))

lemma thc_pos (hp : 0 < p) (hp1 : p < 1) : 0 < thc p := Real.sqrt_pos.2 (div_pos hp (by linarith))

lemma thc_sq (hp : 0 < p) (hp1 : p < 1) : thc p ^ 2 = p / (2 - p) := Real.sq_sqrt (div_pos hp (by linarith)).le

lemma thc_lt_one (hp : 0 < p) (hp1 : p < 1) : thc p < 1 := by
  have h1 : thc p ^ 2 < 1 := by rw [thc_sq hp hp1, div_lt_one (by linarith)]; linarith
  have h2 := thc_pos hp hp1
  nlinarith

/-- The distance `|ze|` of the edges from `z = 0` for the map `zmap`. -/
noncomputable def rhoe (p : ℝ) : ℝ := (1 + thc p ^ 2) * thc p ^ (-p)

/-- The two radial cuts from the edges to infinity: `|arg z| = π/(2Δ)`, `|z| ≥ |ze|`. -/
def cuts (p : ℝ) : Set ℂ := {z | |z.arg| = p * (Real.pi / 2) ∧ rhoe p ≤ ‖z‖}

/-- Inequality between the arithmetic and the geometric mean. -/
lemma rpow_le_quad (hp : 0 < p) (hp1 : p < 1) {s : ℝ} (hs : 0 ≤ s) : s ^ p ≤ (1 - p / 2) + p / 2 * s ^ 2 := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - p / 2) (w₂ := p / 2) (p₁ := 1) (p₂ := s ^ 2) (by linarith) (by linarith)
    zero_le_one (sq_nonneg s) (by ring)
  rw [Real.one_rpow, one_mul, mul_one] at h1
  have h2 : (s ^ 2) ^ (p / 2) = s ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; congr 1; push_cast; ring
  rwa [h2] at h1

/-- On the imaginary axis `|z| ≥ |ze|`. -/
lemma rhoe_le (hp : 0 < p) (hp1 : p < 1) {y : ℝ} (hy : 0 < y) : rhoe p ≤ (1 + y ^ 2) * y ^ (-p) := by
  have hc := thc_pos hp hp1
  have h1 := rpow_le_quad hp hp1 (div_pos hy hc).le
  have h2 : (y / thc p) ^ p = y ^ p * thc p ^ (-p) := by
    rw [Real.div_rpow hy.le hc.le, Real.rpow_neg hc.le]; rfl
  have h3 : 0 < y ^ p := Real.rpow_pos_of_pos hy _
  have h4 : 1 + thc p ^ 2 = 2 / (2 - p) := by
    rw [thc_sq hp hp1]; have : (2 : ℝ) - p ≠ 0 := by linarith
    field_simp; ring
  have h5 : (y / thc p) ^ 2 = y ^ 2 * ((2 - p) / p) := by
    rw [div_pow, thc_sq hp hp1]; have : (2 : ℝ) - p ≠ 0 := by linarith
    field_simp
  rw [h2, h5] at h1
  have h6 : 0 < 2 - p := by linarith
  have h7 : (1 + thc p ^ 2) * (y ^ p * thc p ^ (-p)) ≤ 1 + y ^ 2 := by
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    field_simp
  rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ h3, rhoe]
  linarith

lemma log_mul_I {y : ℝ} (hy : y ≠ 0) : Complex.log ((y : ℂ) * Complex.I) =
    Real.log |y| + ((SignType.sign y * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
  have h0 : 0 < |y| := abs_pos.2 hy
  rcases lt_or_gt_of_ne hy with h | h
  · have h1 : (y : ℂ) * Complex.I = ((|y| : ℝ) : ℂ) * -Complex.I := by rw [abs_of_neg h]; push_cast; ring
    rw [Complex.log, h1, Complex.arg_real_mul _ h0, Complex.arg_neg_I, norm_mul, Complex.norm_real, norm_neg, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_abs, sign_neg h]
    push_cast; simp
  · have h1 : (y : ℂ) * Complex.I = ((|y| : ℝ) : ℂ) * Complex.I := by rw [abs_of_pos h]
    rw [Complex.log, h1, Complex.arg_real_mul _ h0, Complex.arg_I, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_abs, sign_pos h]
    push_cast; simp

/-- The values of the map on the imaginary axis. -/
lemma zmap_mul_I {y : ℝ} (hy : y ≠ 0) (p : ℝ) : zmap p ((y : ℂ) * Complex.I) =
    (((1 + y ^ 2) * |y| ^ (-p) : ℝ) : ℂ) * Complex.exp (((-(SignType.sign y * (p * (Real.pi / 2))) : ℝ) : ℂ) * Complex.I) := by
  have h0 : 0 < |y| := abs_pos.2 hy
  have h1 : (1 : ℂ) - ((y : ℂ) * Complex.I) ^ 2 = ((1 + y ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -(y : ℂ) ^ 2 * Complex.I_sq
  have h2 : ((|y| ^ (-p) : ℝ) : ℂ) = Complex.exp (-(((Real.log |y| : ℝ) : ℂ) * (p : ℝ))) := by
    rw [Real.rpow_def_of_pos h0]; push_cast; congr 1; ring
  rw [zmap, h1, log_mul_I hy, Complex.ofReal_mul (1 + y ^ 2), h2, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma abs_sign {y : ℝ} (hy : y ≠ 0) : |(SignType.sign y : ℝ)| = 1 := by
  rcases lt_or_gt_of_ne hy with h | h
  · rw [sign_neg h]; simp
  · rw [sign_pos h]; simp

/-- The imaginary axis is mapped to the cuts. -/
lemma zmap_mul_I_mem_cuts (hp : 0 < p) (hp1 : p < 1) {y : ℝ} (hy : y ≠ 0) : zmap p ((y : ℂ) * Complex.I) ∈ cuts p := by
  have hpi := Real.pi_pos
  have h0 : 0 < |y| := abs_pos.2 hy
  have hr : 0 < (1 + y ^ 2) * |y| ^ (-p) := mul_pos (by positivity) (Real.rpow_pos_of_pos h0 _)
  have h1 : |(-((SignType.sign y : ℝ) * (p * (Real.pi / 2))))| = p * (Real.pi / 2) := by
    rw [abs_neg, abs_mul, abs_sign hy, one_mul, abs_of_pos (by positivity)]
  have h2 : p * (Real.pi / 2) < Real.pi / 2 := by nlinarith
  have h3 := abs_le.1 h1.le
  rw [zmap_mul_I hy]
  refine ⟨?_, ?_⟩
  · rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos |>.2 ⟨by linarith, by linarith⟩, h1]
  · rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hr, ← sq_abs y]
    exact rhoe_le hp hp1 h0

/-- Every point of the cuts is the image of a point of the imaginary axis. -/
lemma exists_mul_I_of_mem_cuts (hp : 0 < p) (hp1 : p < 1) {z : ℂ} (hz : z ∈ cuts p) : ∃ y : ℝ, y ≠ 0 ∧ zmap p ((y : ℂ) * Complex.I) = z := by
  have hpi := Real.pi_pos
  have hc := thc_pos hp hp1
  obtain ⟨h1, h2⟩ := hz
  -- the modulus
  set g : ℝ → ℝ := fun y => (1 + y ^ 2) * y ^ (-p) with hg
  set Y : ℝ := max ‖z‖ (max 1 (thc p)) with hY
  have hY1 : 1 ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  have hYc : thc p ≤ Y := (le_max_right _ _).trans (le_max_right _ _)
  have hYz : ‖z‖ ≤ Y := le_max_left _ _
  have hgY : ‖z‖ ≤ g Y := by
    have h3 : Y ^ (1 : ℝ) ≤ Y ^ (2 - p) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have h4 : Y ^ (2 - p) = Y ^ 2 * Y ^ (-p) := by
      rw [show (2 : ℝ) - p = (2 : ℕ) + -p by push_cast; ring, Real.rpow_add (by linarith), Real.rpow_natCast]
    have h5 : 0 < Y ^ (-p) := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.rpow_one, h4] at h3
    have h6 : g Y = Y ^ (-p) + Y ^ 2 * Y ^ (-p) := by rw [hg]; ring
    rw [h6]; linarith
  have hcont : ContinuousOn g (Icc (thc p) Y) := fun y hy => by
    have hy0 : 0 < y := hc.trans_le hy.1
    exact ((continuousAt_const.add (continuousAt_id.pow 2)).mul (Real.continuousAt_rpow_const _ _ (Or.inl hy0.ne'))).continuousWithinAt
  obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc hYc hcont ⟨h2, hgY⟩
  have hy0 : 0 < y := hc.trans_le hy.1
  -- the direction
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → z.arg = -(σ * (p * (Real.pi / 2))) → ∃ y : ℝ, y ≠ 0 ∧ zmap p ((y : ℂ) * Complex.I) = z := by
    intro σ hσ harg
    have h3 : |σ * y| = y := by rcases hσ with h | h <;> rw [h] <;> simp [abs_of_pos hy0]
    have h4 : (SignType.sign (σ * y) : ℝ) = σ := by
      rcases hσ with h | h
      · rw [h, one_mul, sign_pos hy0]; simp
      · rw [h, neg_one_mul, sign_neg (by linarith)]; simp
    have h5 : σ * y ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> simp [hy0.ne']
    have h6 : (σ * y) ^ 2 = y ^ 2 := by rcases hσ with h | h <;> rw [h] <;> ring
    refine ⟨σ * y, h5, ?_⟩
    rw [zmap_mul_I h5, h3, h4, h6, ← harg]
    have h7 : (1 + y ^ 2) * y ^ (-p) = ‖z‖ := hgy
    rw [h7]
    exact Complex.norm_mul_exp_arg_mul_I z
  rcases abs_eq (by positivity : 0 ≤ p * (Real.pi / 2)) |>.1 h1 with h3 | h3
  · exact key (-1) (Or.inr rfl) (by rw [h3]; ring)
  · exact key 1 (Or.inl rfl) (by rw [h3]; ring)

/-- No point of `Re θ > 0` is mapped to a cut: the neighbouring points would have two preimages. -/
lemma zmap_notMem_cuts (hp : 0 < p) (hp1 : p < 1) {θ : ℂ} (hθ : θ ∈ rhp) : zmap p θ ∉ cuts p := by
  intro hcut
  obtain ⟨y, hy, hyz⟩ := exists_mul_I_of_mem_cuts hp hp1 hcut
  have hθ0 : 0 < θ.re := hθ
  -- a neighbourhood of `θ` far from the imaginary axis
  set V : Set ℂ := {t | θ.re / 2 < t.re} with hV
  have hVo : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hVθ : V ∈ 𝓝 θ := hVo.mem_nhds (show θ.re / 2 < θ.re by linarith)
  have himg : zmap p '' V ∈ 𝓝 (zmap p θ) := by
    rw [← (hasStrictDerivAt_zmap p (rhp_slit hθ)).map_nhds_eq (zder_ne_zero hp hp1 hθ)]
    exact image_mem_map hVθ
  -- points next to the imaginary axis
  have hyslit : (y : ℂ) * Complex.I ∈ Complex.slitPlane := edge_mem_slitPlane hy
  have hcont : Tendsto (fun s : ℝ => zmap p ((y : ℂ) * Complex.I + s)) (𝓝[>] 0) (𝓝 (zmap p θ)) := by
    have h1 : ContinuousAt (zmap p) ((y : ℂ) * Complex.I + ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, add_zero]; exact (hasDerivAt_zmap p hyslit).continuousAt
    have h2 : ContinuousAt (fun s : ℝ => (y : ℂ) * Complex.I + s) 0 := by fun_prop
    have h3 : ContinuousAt (fun s : ℝ => zmap p ((y : ℂ) * Complex.I + s)) 0 :=
      ContinuousAt.comp (g := zmap p) (f := fun s : ℝ => (y : ℂ) * Complex.I + s) h1 h2
    have h4 := h3.tendsto
    rw [Complex.ofReal_zero, add_zero, hyz] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have h5 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < θ.re / 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < θ.re / 2 by linarith))] with s hs1 hs2
    exact ⟨hs1, hs2⟩
  obtain ⟨s, ⟨t, htV, hts⟩, hs0, hs1⟩ := ((hcont.eventually himg).and h5).exists
  have htV' : θ.re / 2 < t.re := htV
  have hre : ((y : ℂ) * Complex.I + s).re = s := by
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add, Complex.ofReal_re]
  have h6 : t = (y : ℂ) * Complex.I + s :=
    injOn_zmap hp hp1 (show 0 < t.re by linarith) (show 0 < ((y : ℂ) * Complex.I + s).re by rw [hre]; exact hs0) hts
  rw [h6, hre] at htV'
  linarith

/-- Points near zero and near infinity are mapped to infinity. -/
lemma norm_zmap_ge (hp : 0 < p) (hp1 : p < 1) (B : ℝ) : ∃ ε T : ℝ, 0 < ε ∧ ∀ θ : ℂ, θ ≠ 0 → ‖zmap p θ‖ < B → ε ≤ ‖θ‖ ∧ ‖θ‖ ≤ T := by
  have hnorm : ∀ θ : ℂ, θ ≠ 0 → ‖zmap p θ‖ = ‖1 - θ ^ 2‖ * ‖θ‖ ^ (-p) := fun θ hθ => by
    have h0 : 0 < ‖θ‖ := norm_pos_iff.2 hθ
    rw [zmap, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal, Complex.log_re, Real.rpow_def_of_pos h0]
    congr 2; ring
  set B' : ℝ := max B 1 with hB'
  have hB1 : 1 ≤ B' := le_max_right _ _
  set ε : ℝ := min (1 / 2) ((2 * B') ^ (-(1 / p))) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨ε, 2 * B', hε0, fun θ hθ hlt => ?_⟩
  have h0 : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  have hlt' : ‖1 - θ ^ 2‖ * ‖θ‖ ^ (-p) < B' := by rw [← hnorm θ hθ]; exact hlt.trans_le (le_max_left _ _)
  constructor
  · by_contra h1
    push Not at h1
    have h2 : ‖θ‖ < 1 / 2 := h1.trans_le (min_le_left _ _)
    have h3 : ‖θ‖ < (2 * B') ^ (-(1 / p)) := h1.trans_le (min_le_right _ _)
    have h4 : 1 / 2 ≤ ‖1 - θ ^ 2‖ := by
      have h5 := norm_sub_norm_le (1 : ℂ) (θ ^ 2)
      rw [norm_one, norm_pow] at h5
      nlinarith
    have h6 : 2 * B' ≤ ‖θ‖ ^ (-p) := by
      have h7 : ((2 * B') ^ (-(1 / p))) ^ (-p) ≤ ‖θ‖ ^ (-p) := Real.rpow_le_rpow_of_nonpos h0 h3.le (by linarith)
      rw [← Real.rpow_mul (by linarith), show -(1 / p) * -p = 1 by field_simp, Real.rpow_one] at h7
      exact h7
    nlinarith [norm_nonneg (1 - θ ^ 2)]
  · by_contra h1
    push Not at h1
    have h2 : 2 ≤ ‖θ‖ := by linarith
    have h3 : ‖θ‖ ^ 2 - 1 ≤ ‖1 - θ ^ 2‖ := by
      have h5 := norm_sub_norm_le (θ ^ 2) (1 : ℂ)
      rw [norm_one, norm_pow, norm_sub_rev] at h5
      exact h5
    have h4 : ‖θ‖ ≤ ‖θ‖ ^ 2 * ‖θ‖ ^ (-p) := by
      have h5 : ‖θ‖ ^ (1 : ℝ) ≤ ‖θ‖ ^ (2 - p) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rwa [Real.rpow_one, show (2 : ℝ) - p = (2 : ℕ) + -p by push_cast; ring, Real.rpow_add h0, Real.rpow_natCast] at h5
    have h5 : ‖θ‖ ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h6 : 0 < ‖θ‖ ^ (-p) := Real.rpow_pos_of_pos h0 _
    have h7 : (‖θ‖ ^ 2 - 1) * ‖θ‖ ^ (-p) ≤ ‖1 - θ ^ 2‖ * ‖θ‖ ^ (-p) := mul_le_mul_of_nonneg_right h3 h6.le
    nlinarith

lemma zero_notMem_cuts (hp : 0 < p) : (0 : ℂ) ∉ cuts p := fun h => by
  have h1 : |(0 : ℂ).arg| = p * (Real.pi / 2) := h.1
  rw [Complex.arg_zero, abs_zero] at h1
  have := Real.pi_pos
  have : 0 < p * (Real.pi / 2) := by positivity
  linarith

/-- The plane without the two cuts is star-shaped. -/
lemma isPreconnected_compl_cuts (hp : 0 < p) : IsPreconnected (cuts p)ᶜ := by
  have h1 : StarConvex ℝ (0 : ℂ) (cuts p)ᶜ := by
    intro z hz a b ha hb hab hcut
    rw [smul_zero, zero_add] at hcut
    apply hz
    rcases hb.eq_or_lt with h2 | h2
    · rw [← h2, zero_smul] at hcut; exact absurd hcut (zero_notMem_cuts hp)
    · obtain ⟨h3, h4⟩ := hcut
      rw [Complex.real_smul, Complex.arg_real_mul _ h2] at h3
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2] at h4
      refine ⟨h3, h4.trans ?_⟩
      have : b ≤ 1 := by linarith
      nlinarith [norm_nonneg z]
  exact (h1.isPathConnected (zero_notMem_cuts hp)).isConnected.isPreconnected

/-- **The map takes `Re θ > 0` onto the plane without the two radial cuts.** -/
theorem image_zmap (hp : 0 < p) (hp1 : p < 1) : zmap p '' rhp = (cuts p)ᶜ := by
  apply Subset.antisymm
  · rintro _ ⟨θ, hθ, rfl⟩; exact zmap_notMem_cuts hp hp1 hθ
  have hopen : IsOpen (zmap p '' rhp) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨θ, hθ, rfl⟩
    rw [← (hasStrictDerivAt_zmap p (rhp_slit hθ)).map_nhds_eq (zder_ne_zero hp hp1 hθ)]
    exact image_mem_map (isOpen_rhp.mem_nhds hθ)
  refine (isPreconnected_compl_cuts hp).subset_of_closure_inter_subset hopen ⟨zmap p 1, ?_, ?_⟩ ?_
  · exact zmap_notMem_cuts hp hp1 (show 0 < (1 : ℂ).re by rw [Complex.one_re]; exact one_pos)
  · exact ⟨1, show 0 < (1 : ℂ).re by rw [Complex.one_re]; exact one_pos, rfl⟩
  · rintro z ⟨hz, hzc⟩
    obtain ⟨ε, T, hε, hεT⟩ := norm_zmap_ge hp hp1 (‖z‖ + 1)
    -- the compact half-annulus
    set K : Set ℂ := closedBall 0 T ∩ ({θ : ℂ | 0 ≤ θ.re} ∩ {θ : ℂ | ε ≤ ‖θ‖}) with hK
    have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right
      ((isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le continuous_const continuous_norm))
    have hKs : ∀ θ ∈ K, θ ∈ Complex.slitPlane := fun θ hθ => by
      obtain ⟨-, h1, h2⟩ := hθ
      have h1' : 0 ≤ θ.re := h1
      have h2' : ε ≤ ‖θ‖ := h2
      rw [Complex.mem_slitPlane_iff]
      rcases h1'.eq_or_lt with h3 | h3
      · right; intro h4
        have h5 : θ = 0 := Complex.ext h3.symm h4
        rw [h5, norm_zero] at h2'; linarith
      · exact Or.inl h3
    have hKi : IsCompact (zmap p '' K) := hKc.image_of_continuousOn fun θ hθ => (hasDerivAt_zmap p (hKs θ hθ)).continuousAt.continuousWithinAt
    have hzK : z ∈ zmap p '' K := by
      rw [← hKi.isClosed.closure_eq]
      rw [mem_closure_iff_nhds] at hz ⊢
      intro V hV
      obtain ⟨w, ⟨hw1, hw2⟩, θ, hθ, rfl⟩ := hz (V ∩ ball z 1) (inter_mem hV (ball_mem_nhds z one_pos))
      refine ⟨_, hw1, θ, ?_, rfl⟩
      have hθ0 : 0 < θ.re := hθ
      have h1 : ‖zmap p θ‖ < ‖z‖ + 1 := by
        rw [mem_ball_iff_norm] at hw2
        have := norm_le_norm_add_norm_sub' (zmap p θ) z
        linarith
      obtain ⟨h2, h3⟩ := hεT θ (Complex.slitPlane_ne_zero (rhp_slit hθ)) h1
      exact ⟨mem_closedBall_zero_iff.2 h3, hθ0.le, h2⟩
    obtain ⟨θ, hθ, rfl⟩ := hzK
    have h1 : 0 ≤ θ.re := hθ.2.1
    rcases h1.eq_or_lt with h2 | h2
    · exfalso
      apply hzc
      have h3 : θ = (θ.im : ℂ) * Complex.I := Complex.ext (by rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]; exact h2.symm)
        (by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one])
      have h4 : θ.im ≠ 0 := fun h => by
        have h5 := Complex.slitPlane_ne_zero (hKs θ hθ)
        rw [h, Complex.ofReal_zero, zero_mul] at h3; exact h5 h3
      rw [h3]; exact zmap_mul_I_mem_cuts hp hp1 h4
    · exact ⟨θ, h2, rfl⟩

/-- The inverse of the map: `θ` as a function of `z`. -/
noncomputable def thet (p : ℝ) : ℂ → ℂ := Function.invFunOn (zmap p) rhp

lemma thet_mem (hp : 0 < p) (hp1 : p < 1) {z : ℂ} (hz : z ∉ cuts p) : thet p z ∈ rhp ∧ zmap p (thet p z) = z := by
  have h1 : z ∈ zmap p '' rhp := by rw [image_zmap hp hp1]; exact hz
  exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩

lemma thet_zmap (hp : 0 < p) (hp1 : p < 1) {θ : ℂ} (hθ : θ ∈ rhp) : thet p (zmap p θ) = θ :=
  (injOn_zmap hp hp1).leftInvOn_invFunOn hθ

lemma isOpen_compl_cuts (hp : 0 < p) (hp1 : p < 1) : IsOpen (cuts p)ᶜ := by
  rw [← image_zmap hp hp1, isOpen_iff_mem_nhds]
  rintro _ ⟨θ, hθ, rfl⟩
  rw [← (hasStrictDerivAt_zmap p (rhp_slit hθ)).map_nhds_eq (zder_ne_zero hp hp1 hθ)]
  exact image_mem_map (isOpen_rhp.mem_nhds hθ)

/-- `θ` is an analytic function of `z` in the plane without the two cuts. -/
theorem differentiableOn_thet (hp : 0 < p) (hp1 : p < 1) : DifferentiableOn ℂ (thet p) (cuts p)ᶜ := by
  intro z hz
  obtain ⟨h1, h2⟩ := thet_mem hp hp1 hz
  have h3 := (hasDerivAt_invFunOn isOpen_rhp (fun θ hθ => hasStrictDerivAt_zmap p (rhp_slit hθ)) (fun θ hθ => zder_ne_zero hp hp1 hθ)
    (injOn_zmap hp hp1) h1).1
  rw [h2] at h3
  exact h3.differentiableAt.differentiableWithinAt

lemma zmap_conj (p : ℝ) {θ : ℂ} (hθ : θ ∈ rhp) : zmap p (conj θ) = conj (zmap p θ) := by
  have h1 : θ.arg ≠ Real.pi := fun h => by
    have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < θ.re from hθ)))
    have := Real.pi_pos
    linarith
  rw [zmap, zmap, Complex.log_conj θ h1, map_mul, map_sub, map_one, map_pow, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal]

lemma conj_mem_rhp {θ : ℂ} (hθ : θ ∈ rhp) : conj θ ∈ rhp := by
  change 0 < (conj θ).re; rw [Complex.conj_re]; exact hθ

/-- `θ(conj z) = conj θ(z)`. -/
lemma thet_conj (hp : 0 < p) (hp1 : p < 1) {z : ℂ} (hz : z ∉ cuts p) : thet p (conj z) = conj (thet p z) := by
  obtain ⟨h1, h2⟩ := thet_mem hp hp1 hz
  nth_rw 1 [← h2]
  rw [← zmap_conj p h1, thet_zmap hp hp1 (conj_mem_rhp h1)]

end Image


/-! ### The phases of the magnetization -/

section Phases

lemma im_mul_exp_arg {r a : ℝ} : ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I)).im = r * Real.sin a := by
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

lemma eq_norm_mul_exp (z : ℂ) : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z).symm

lemma exp_eq_norm_mul (z : ℂ) : Complex.exp z = ((Real.exp z.re : ℝ) : ℂ) * Complex.exp ((z.im : ℂ) * Complex.I) := by
  nth_rw 1 [← Complex.re_add_im z]
  rw [Complex.exp_add, Complex.ofReal_exp]

lemma arg_bounds {θ : ℂ} (hθ : θ ∈ rhp) : -(Real.pi / 2) < θ.arg ∧ θ.arg < Real.pi / 2 :=
  abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < θ.re from hθ)))

lemma sq_eq_norm_mul (θ : ℂ) : θ ^ 2 = ((‖θ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ.arg : ℝ) : ℂ) * Complex.I) := by
  nth_rw 1 [eq_norm_mul_exp θ]
  rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring

variable {p : ℝ}

/-- **The phases of `θ` and `h`.** Let `t = ρ (1-θ²)` be real, `h = ρ^Δ θ`, `Re θ > 0`, `Re h > 0`. For `t > 0` the phase of `θ` lies between `0`
and the phase of `h`; for `t ≤ 0` the two phases have opposite signs. -/
lemma phases_of_zmap (hp : 0 < p) (hp1 : p < 1) {t : ℝ} {h θ : ℂ} (hh : 0 < h.re) (hθ : θ ∈ rhp)
    (heq : zmap p θ = t * Complex.exp (-(Complex.log h * (p : ℝ)))) :
    (0 < t → 0 ≤ θ.arg * h.arg ∧ |θ.arg| ≤ |h.arg|) ∧ (t ≤ 0 → θ.arg * h.arg ≤ 0) := by
  have hpi := Real.pi_pos
  have h1 := arg_bounds hθ
  have h2 := arg_bounds (show h ∈ rhp from hh)
  have hθ0 : θ ≠ 0 := Complex.slitPlane_ne_zero (rhp_slit hθ)
  set a := θ.arg with ha
  set χ := h.arg with hχ
  -- `1 - θ² = t ρ₁ exp (i p (a - χ))`
  set r₁ : ℝ := Real.exp ((Complex.log θ * (p : ℝ) - Complex.log h * (p : ℝ)).re) with hr₁
  have hr₁0 : 0 < r₁ := Real.exp_pos _
  have h3 : 1 - θ ^ 2 = ((t * r₁ : ℝ) : ℂ) * Complex.exp (((p * (a - χ) : ℝ) : ℂ) * Complex.I) := by
    have h4 : Complex.exp (Complex.log θ * (p : ℝ) - Complex.log h * (p : ℝ)) =
        (r₁ : ℂ) * Complex.exp (((p * (a - χ) : ℝ) : ℂ) * Complex.I) := by
      rw [exp_eq_norm_mul]
      have h5 : (Complex.log θ * (p : ℝ) - Complex.log h * (p : ℝ)).im = p * (a - χ) := by
        rw [Complex.sub_im, Complex.im_mul_ofReal, Complex.im_mul_ofReal, Complex.log_im, Complex.log_im]; ring
      rw [h5]
    have h6 : (1 - θ ^ 2) = zmap p θ * Complex.exp (Complex.log θ * (p : ℝ)) := by
      rw [zmap, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [h6, heq, mul_assoc, ← Complex.exp_add,
      show -(Complex.log h * (p : ℝ)) + Complex.log θ * (p : ℝ) = Complex.log θ * (p : ℝ) - Complex.log h * (p : ℝ) by ring, h4]
    push_cast; ring
  have hn : 0 < ‖θ‖ ^ 2 := by have := norm_pos_iff.2 hθ0; positivity
  -- the two relations between the phases
  have e1 : t * r₁ * Real.sin (p * (a - χ)) = -(‖θ‖ ^ 2 * Real.sin (2 * a)) := by
    have h4 := congrArg Complex.im h3
    rw [im_mul_exp_arg, Complex.sub_im, Complex.one_im, sq_eq_norm_mul, im_mul_exp_arg] at h4
    linarith
  have e2 : t * r₁ * Real.sin (p * (a - χ) - 2 * a) = -Real.sin (2 * a) := by
    have h4 : (1 - θ ^ 2) * conj (θ ^ 2) = conj (θ ^ 2) - ((‖θ‖ ^ 2 * ‖θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_mul, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]; push_cast; ring
    have h5 : conj (θ ^ 2) = ((‖θ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((-(2 * a) : ℝ) : ℂ) * Complex.I) := by
      rw [sq_eq_norm_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 2; push_cast; ring
    have h6 : (1 - θ ^ 2) * conj (θ ^ 2) =
        ((t * r₁ * ‖θ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((p * (a - χ) - 2 * a : ℝ) : ℂ) * Complex.I) := by
      rw [h3, h5]
      have h7 : Complex.exp (((p * (a - χ) - 2 * a : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((p * (a - χ) : ℝ) : ℂ) * Complex.I) * Complex.exp (((-(2 * a) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h7]; push_cast; ring
    have h8 := congrArg Complex.im (h6.symm.trans h4)
    rw [im_mul_exp_arg, Complex.sub_im, Complex.ofReal_im, h5, im_mul_exp_arg, Real.sin_neg] at h8
    have h9 : ‖θ‖ ^ 2 * (t * r₁ * Real.sin (p * (a - χ) - 2 * a) + Real.sin (2 * a)) = 0 := by linarith
    rcases mul_eq_zero.1 h9 with h10 | h10
    · exact absurd h10 hn.ne'
    · linarith
  have hpos : ∀ x : ℝ, 0 < x → x < Real.pi → 0 < Real.sin x := fun x h3 h4 => Real.sin_pos_of_pos_of_lt_pi h3 h4
  have hneg : ∀ x : ℝ, x < 0 → -Real.pi < x → Real.sin x < 0 := fun x h3 h4 => Real.sin_neg_of_neg_of_neg_pi_lt h3 h4
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have htr : 0 < t * r₁ := mul_pos ht hr₁0
    rcases lt_trichotomy a 0 with h4 | h4 | h4
    · -- `a < 0`: then `χ < a`
      have h5 := hneg (2 * a) (by linarith) (by linarith)
      have h6 : χ < a := by
        by_contra h7
        push Not at h7
        have h8 : Real.sin (p * (a - χ)) ≤ 0 := by
          refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_ <;> nlinarith
        nlinarith [mul_nonneg htr.le (neg_nonneg.2 h8), mul_pos hn (neg_pos.2 h5)]
      exact ⟨(mul_pos_of_neg_of_neg h4 (h6.trans h4)).le, by rw [abs_of_neg h4, abs_of_neg (h6.trans h4)]; linarith⟩
    · rw [h4, zero_mul, abs_zero]; exact ⟨le_rfl, abs_nonneg _⟩
    · have h5 := hpos (2 * a) (by linarith) (by linarith)
      have h6 : a < χ := by
        by_contra h7
        push Not at h7
        have h8 : 0 ≤ Real.sin (p * (a - χ)) := by
          refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;> nlinarith
        nlinarith [mul_nonneg htr.le h8, mul_pos hn h5]
      exact ⟨(mul_pos h4 (h4.trans h6)).le, by rw [abs_of_pos h4, abs_of_pos (h4.trans h6)]; exact h6.le⟩
  · have htr : t * r₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht hr₁0.le
    rcases lt_trichotomy a 0 with h4 | h4 | h4
    · have h5 := hneg (2 * a) (by linarith) (by linarith)
      have h6 : 0 ≤ χ := by
        by_contra h7
        push Not at h7
        have h8 : 0 ≤ Real.sin (p * (a - χ) - 2 * a) := by
          refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;> nlinarith
        nlinarith [mul_nonneg (neg_nonneg.2 htr) h8]
      exact mul_nonpos_of_nonpos_of_nonneg h4.le h6
    · rw [h4, zero_mul]
    · have h5 := hpos (2 * a) (by linarith) (by linarith)
      have h6 : χ ≤ 0 := by
        by_contra h7
        push Not at h7
        have h8 : Real.sin (p * (a - χ) - 2 * a) ≤ 0 := by
          refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_ <;> nlinarith
        nlinarith [mul_nonneg (neg_nonneg.2 htr) (neg_nonneg.2 h8)]
      exact mul_nonpos_of_nonneg_of_nonpos h4.le h6

/-- The phase of `1 + c θ²`, `c > 0`, lies between `0` and twice the phase of `θ`. -/
lemma phase_one_add {c : ℝ} (hc : 0 < c) {θ : ℂ} (hθ : θ ∈ rhp) :
    (0 ≤ θ.arg → 0 ≤ (1 + c * θ ^ 2).arg ∧ (1 + c * θ ^ 2).arg ≤ 2 * θ.arg) ∧
    (θ.arg ≤ 0 → 2 * θ.arg ≤ (1 + c * θ ^ 2).arg ∧ (1 + c * θ ^ 2).arg ≤ 0) := by
  have hpi := Real.pi_pos
  have h1 := arg_bounds hθ
  have hθ0 : θ ≠ 0 := Complex.slitPlane_ne_zero (rhp_slit hθ)
  have hn : 0 < ‖θ‖ ^ 2 := by have := norm_pos_iff.2 hθ0; positivity
  set u : ℂ := 1 + c * θ ^ 2 with hu
  have him : u.im = c * (‖θ‖ ^ 2 * Real.sin (2 * θ.arg)) := by
    rw [hu, Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul, sq_eq_norm_mul, im_mul_exp_arg]
  -- `Im (u conj θ²) = - Im θ²`
  have h2 : ‖u‖ * Real.sin (u.arg - 2 * θ.arg) = -Real.sin (2 * θ.arg) := by
    have h3 : u * conj (θ ^ 2) = conj (θ ^ 2) + ((c * (‖θ‖ ^ 2 * ‖θ‖ ^ 2) : ℝ) : ℂ) := by
      rw [hu, add_mul, one_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]; push_cast; ring
    have h4 : conj (θ ^ 2) = ((‖θ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((-(2 * θ.arg) : ℝ) : ℂ) * Complex.I) := by
      rw [sq_eq_norm_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 2; push_cast; ring
    have h5 : u * conj (θ ^ 2) = ((‖u‖ * ‖θ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((u.arg - 2 * θ.arg : ℝ) : ℂ) * Complex.I) := by
      nth_rw 1 [eq_norm_mul_exp u]
      have h7 : Complex.exp (((u.arg - 2 * θ.arg : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((u.arg : ℂ) * Complex.I) * Complex.exp (((-(2 * θ.arg) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h4, h7]; push_cast; ring
    have h8 := congrArg Complex.im (h5.symm.trans h3)
    rw [im_mul_exp_arg, Complex.add_im, Complex.ofReal_im, h4, im_mul_exp_arg, Real.sin_neg] at h8
    have h9 : ‖θ‖ ^ 2 * (‖u‖ * Real.sin (u.arg - 2 * θ.arg) + Real.sin (2 * θ.arg)) = 0 := by linarith
    rcases mul_eq_zero.1 h9 with h10 | h10
    · exact absurd h10 hn.ne'
    · linarith
  have hun := norm_nonneg u
  have hu1 := Complex.neg_pi_lt_arg u
  have hu2 := Complex.arg_le_pi u
  refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · rcases h3.eq_or_lt with h4 | h4
    · -- real `θ`
      have h5 : u.im = 0 := by rw [him, ← h4, mul_zero, Real.sin_zero, mul_zero, mul_zero]
      have h6 : 0 < u.re := by
        have h7 : θ ^ 2 = ((‖θ‖ ^ 2 : ℝ) : ℂ) := by rw [sq_eq_norm_mul, ← h4]; simp
        rw [hu, h7, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.ofReal_re]; positivity
      have h7 : u.arg = 0 := Complex.arg_eq_zero_iff.2 ⟨h6.le, h5⟩
      rw [h7, ← h4]; norm_num
    · have h5 : 0 < Real.sin (2 * θ.arg) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have h6 : 0 ≤ u.arg := Complex.arg_nonneg_iff.2 (by rw [him]; positivity)
      refine ⟨h6, ?_⟩
      by_contra h7
      push Not at h7
      have h8 : 0 ≤ Real.sin (u.arg - 2 * θ.arg) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      nlinarith [mul_nonneg hun h8]
  · rcases h3.eq_or_lt with h4 | h4
    · have h5 : u.im = 0 := by rw [him, h4, mul_zero, Real.sin_zero, mul_zero, mul_zero]
      have h6 : 0 < u.re := by
        have h7 : θ ^ 2 = ((‖θ‖ ^ 2 : ℝ) : ℂ) := by rw [sq_eq_norm_mul, h4]; simp
        rw [hu, h7, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.ofReal_re]; positivity
      have h7 : u.arg = 0 := Complex.arg_eq_zero_iff.2 ⟨h6.le, h5⟩
      rw [h7, h4]; norm_num
    · have h5 : Real.sin (2 * θ.arg) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      have h6 : u.arg < 0 := Complex.arg_neg_iff.2 (by rw [him]; exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hn h5))
      refine ⟨?_, h6.le⟩
      by_contra h7
      push Not at h7
      have h8 : Real.sin (u.arg - 2 * θ.arg) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      nlinarith [mul_nonneg hun (neg_nonneg.2 h8)]

/-- **The phase of the magnetization of the linear parametric model.** `χ`, `a`, `a'` are the phases of `h`, `θ`, `1 + θ²/θ_c²`. The phase of the
magnetization stays away from `± π/2`, except for `|a| → π/2`. -/
lemma phase_bound {β χ a a' : ℝ} (hp : 0 < p) (hp1 : p < 1) (hβ : 0 < β) (hβ' : β ≤ 1 / 2) (hχ : |χ| < Real.pi / 2) (ha : |a| < Real.pi / 2)
    (h1 : (0 ≤ a * χ ∧ |a| ≤ |χ|) ∨ a * χ ≤ 0) (h2 : 0 ≤ a → 0 ≤ a' ∧ a' ≤ 2 * a) (h3 : a ≤ 0 → 2 * a ≤ a' ∧ a' ≤ 0) :
    |χ * (β * p) + a * (1 - β * p) + a' * (β - 1 / 2)| ≤ Real.pi / 2 - min (β * p) (1 - β * p) * (Real.pi / 2 - |a|) := by
  have hpi := Real.pi_pos
  have hbp : 0 < β * p := by positivity
  have hbp1 : β * p < 1 := by nlinarith
  have hbp2 : 0 < 1 - β * p := by linarith
  have hm1 := min_le_left (β * p) (1 - β * p)
  have hm2 := min_le_right (β * p) (1 - β * p)
  have hm0 : 0 < min (β * p) (1 - β * p) := lt_min hbp hbp2
  have hb2 : 0 ≤ 1 / 2 - β := by linarith
  -- it is enough to treat `χ ≥ 0`
  wlog hχ0 : 0 ≤ χ generalizing χ a a' with H
  · have h4 := H (χ := -χ) (a := -a) (a' := -a') (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [neg_mul_neg, abs_neg, abs_neg])
      (fun h => by have := h3 (by linarith); constructor <;> linarith) (fun h => by have := h2 (by linarith); constructor <;> linarith) (by linarith)
    rw [abs_neg] at h4
    rwa [show -χ * (β * p) + -a * (1 - β * p) + -a' * (β - 1 / 2) = -(χ * (β * p) + a * (1 - β * p) + a' * (β - 1 / 2)) by ring,
      abs_neg] at h4
  have hχ' := (abs_lt.1 hχ).2
  have ha' := abs_lt.1 ha
  have key1 : 0 ≤ a → a ≤ χ → |χ * (β * p) + a * (1 - β * p) + a' * (β - 1 / 2)| ≤
      Real.pi / 2 - min (β * p) (1 - β * p) * (Real.pi / 2 - |a|) := fun h4 h5 => by
    obtain ⟨h6, h7⟩ := h2 h4
    have h8 : 0 ≤ a' * (1 / 2 - β) := mul_nonneg h6 hb2
    have h9 : a' * (1 / 2 - β) ≤ 2 * a * (1 / 2 - β) := mul_le_mul_of_nonneg_right h7 hb2
    have h10 : 0 ≤ χ * (β * p) := by positivity
    have h11 : χ * (β * p) ≤ Real.pi / 2 * (β * p) := mul_le_mul_of_nonneg_right hχ'.le hbp.le
    have h12 : 0 ≤ a * (β * (2 - p)) := mul_nonneg h4 (mul_nonneg hβ.le (by linarith))
    have h13 : min (β * p) (1 - β * p) * (Real.pi / 2 - a) ≤ (1 - β * p) * (Real.pi / 2 - a) :=
      mul_le_mul_of_nonneg_right hm2 (by linarith)
    rw [abs_of_nonneg h4, abs_le]
    constructor
    · have h14 : 0 ≤ min (β * p) (1 - β * p) * (Real.pi / 2 - a) := mul_nonneg hm0.le (by linarith)
      nlinarith
    · nlinarith
  have key2 : a ≤ 0 → |χ * (β * p) + a * (1 - β * p) + a' * (β - 1 / 2)| ≤
      Real.pi / 2 - min (β * p) (1 - β * p) * (Real.pi / 2 - |a|) := fun h4 => by
    obtain ⟨h6, h7⟩ := h3 h4
    have h8 : a' * (1 / 2 - β) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h7 hb2
    have h9 : 2 * a * (1 / 2 - β) ≤ a' * (1 / 2 - β) := mul_le_mul_of_nonneg_right h6 hb2
    have h10 : 0 ≤ χ * (β * p) := by positivity
    have h11 : χ * (β * p) ≤ Real.pi / 2 * (β * p) := mul_le_mul_of_nonneg_right hχ'.le hbp.le
    have h12 : a * (β * (2 - p)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h4 (mul_nonneg hβ.le (by linarith))
    have h13 : min (β * p) (1 - β * p) * (Real.pi / 2 - |a|) ≤ min (β * p) (1 - β * p) * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg a]) hm0.le
    have h14 : min (β * p) (1 - β * p) * (Real.pi / 2) ≤ β * p * (Real.pi / 2) := mul_le_mul_of_nonneg_right hm1 (by linarith)
    have h15 : min (β * p) (1 - β * p) * (Real.pi / 2) ≤ (1 - β * p) * (Real.pi / 2) := mul_le_mul_of_nonneg_right hm2 (by linarith)
    have h16 : -(Real.pi / 2) * (1 - β * p) ≤ a * (1 - β * p) := mul_le_mul_of_nonneg_right ha'.1.le hbp2.le
    rw [abs_le]
    constructor <;> nlinarith
  rcases h1 with ⟨h4, h5⟩ | h4
  · rcases le_or_gt 0 a with h6 | h6
    · rw [abs_of_nonneg h6, abs_of_nonneg hχ0] at h5; exact key1 h6 h5
    · exact key2 h6.le
  · rcases le_or_gt a 0 with h6 | h6
    · exact key2 h6
    · have h7 : χ = 0 := by
        by_contra h8
        have h9 : 0 < χ := lt_of_le_of_ne hχ0 (Ne.symm h8)
        have := mul_pos h6 h9; linarith
      -- then `a = 0` cannot be concluded, but the bound holds directly
      obtain ⟨h8, h9⟩ := h2 h6.le
      have h10 : 0 ≤ a' * (1 / 2 - β) := mul_nonneg h8 hb2
      have h11 : a' * (1 / 2 - β) ≤ 2 * a * (1 / 2 - β) := mul_le_mul_of_nonneg_right h9 hb2
      have h12 : 0 ≤ a * (β * (2 - p)) := mul_nonneg h6.le (mul_nonneg hβ.le (by linarith))
      have h13 : min (β * p) (1 - β * p) * (Real.pi / 2 - a) ≤ (1 - β * p) * (Real.pi / 2 - a) :=
        mul_le_mul_of_nonneg_right hm2 (by linarith)
      have h14 : 0 ≤ min (β * p) (1 - β * p) * (Real.pi / 2 - a) := mul_nonneg hm0.le (by linarith)
      rw [h7, abs_of_pos h6, zero_mul, zero_add, abs_le]
      constructor <;> nlinarith

end Phases


/-! ### The counterexample: definition and positivity -/

section Example

variable {p β η : ℝ} {θ₁ : ℂ}

/-- The additional factor of the example, Eq. (7.7): `ω(θ) = θ²/((θ² - θ₁²)(θ² - conj θ₁²))`. -/
noncomputable def omg (θ₁ θ : ℂ) : ℂ := θ ^ 2 / ((θ ^ 2 - θ₁ ^ 2) * (θ ^ 2 - conj θ₁ ^ 2))

/-- The scaling function of the example as a function of `θ`: `θ^(1-β/Δ) (1 + θ²/θ_c²)^(β-1/2) (1 + η ω(θ))`. -/
noncomputable def Afun (β p η : ℝ) (θ₁ θ : ℂ) : ℂ :=
  Complex.exp (Complex.log θ * ((1 - β * p : ℝ) : ℂ)) *
    Complex.exp (Complex.log (1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2) * ((β - 1 / 2 : ℝ) : ℂ)) * (1 + η * omg θ₁ θ)

lemma one_add_slit {c : ℝ} (hc : 0 < c) {θ : ℂ} (hθ : θ ∈ rhp) : 1 + (c : ℂ) * θ ^ 2 ∈ Complex.slitPlane := by
  have h1 := arg_bounds hθ
  rw [Complex.mem_slitPlane_iff_arg]
  obtain ⟨h2, h3⟩ := phase_one_add hc hθ
  have hpi := Real.pi_pos
  constructor
  · rcases le_total 0 θ.arg with h4 | h4
    · have := (h2 h4).2; intro h; linarith
    · have := (h3 h4).2; intro h; linarith
  · intro h0
    -- `1 + c θ² = 0` would make `θ²` negative
    have h4 : (1 + (c : ℂ) * θ ^ 2).im = 0 := by rw [h0, Complex.zero_im]
    have h5 : (1 + (c : ℂ) * θ ^ 2).re = 0 := by rw [h0, Complex.zero_re]
    have hθ' : 0 < θ.re := hθ
    have h6 : (θ ^ 2).im = 2 * θ.re * θ.im := by rw [sq, Complex.mul_im]; ring
    have h7 : (θ ^ 2).re = θ.re ^ 2 - θ.im ^ 2 := by rw [sq, Complex.mul_re]; ring
    rw [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, h6, zero_add] at h4
    rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, h7] at h5
    have h8 : θ.im = 0 := by
      rcases mul_eq_zero.1 h4 with h9 | h9
      · exact absurd h9 hc.ne'
      · rcases mul_eq_zero.1 h9 with h10 | h10
        · linarith
        · exact h10
    rw [h8] at h5
    nlinarith [mul_pos hc (mul_pos hθ' hθ')]

lemma sq_sub_ne {θ θ₂ : ℂ} (hθ : θ ∈ rhp) (hθ₂ : θ₂ ∈ rhp) (hne : θ ≠ θ₂) : θ ^ 2 - θ₂ ^ 2 ≠ 0 := by
  have h1 : θ ^ 2 - θ₂ ^ 2 = (θ - θ₂) * (θ + θ₂) := by ring
  rw [h1]
  refine mul_ne_zero (sub_ne_zero.2 hne) fun h => ?_
  have h2 : (θ + θ₂).re = 0 := by rw [h, Complex.zero_re]
  have h3 : 0 < θ.re := hθ
  have h4 : 0 < θ₂.re := hθ₂
  rw [Complex.add_re] at h2; linarith

lemma differentiableAt_Afun (hp : 0 < p) (hp1 : p < 1) (hθ₁ : θ₁ ∈ rhp) {θ : ℂ} (hθ : θ ∈ rhp) (h1 : θ ≠ θ₁) (h2 : θ ≠ conj θ₁) :
    DifferentiableAt ℂ (Afun β p η θ₁) θ := by
  have hc : 0 < (thc p ^ 2)⁻¹ := by have := thc_pos hp hp1; positivity
  have h3 : DifferentiableAt ℂ (omg θ₁) θ := by
    have ha : DifferentiableAt ℂ (fun θ : ℂ => θ ^ 2) θ := by fun_prop
    have hb : DifferentiableAt ℂ (fun θ : ℂ => (θ ^ 2 - θ₁ ^ 2) * (θ ^ 2 - conj θ₁ ^ 2)) θ :=
      (ha.sub_const _).mul (ha.sub_const _)
    have h0 : (θ ^ 2 - θ₁ ^ 2) * (θ ^ 2 - conj θ₁ ^ 2) ≠ 0 :=
      mul_ne_zero (sq_sub_ne hθ hθ₁ h1) (sq_sub_ne hθ (conj_mem_rhp hθ₁) h2)
    exact ha.fun_div hb h0
  have h4 : DifferentiableAt ℂ (fun θ : ℂ => Complex.exp (Complex.log θ * ((1 - β * p : ℝ) : ℂ))) θ :=
    ((Complex.differentiableAt_log (rhp_slit hθ)).mul_const _).cexp
  have h5 : DifferentiableAt ℂ (fun θ : ℂ => 1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2) θ := by fun_prop
  have h6 : DifferentiableAt ℂ (fun θ : ℂ => Complex.exp (Complex.log (1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2) * ((β - 1 / 2 : ℝ) : ℂ))) θ :=
    ((h5.clog (one_add_slit hc hθ)).mul_const _).cexp
  have h7 : DifferentiableAt ℂ (fun θ : ℂ => 1 + (η : ℂ) * omg θ₁ θ) θ := (h3.const_mul _).const_add _
  exact (h4.fun_mul h6).fun_mul h7

lemma omg_conj (θ₁ θ : ℂ) : omg θ₁ (conj θ) = conj (omg θ₁ θ) := by
  rw [omg, omg, map_div₀, map_mul, map_sub, map_sub, map_pow, map_pow, map_pow, Complex.conj_conj, mul_comm]

lemma Afun_conj (hp : 0 < p) (hp1 : p < 1) {θ : ℂ} (hθ : θ ∈ rhp) : Afun β p η θ₁ (conj θ) = conj (Afun β p η θ₁ θ) := by
  have hc : 0 < (thc p ^ 2)⁻¹ := by have := thc_pos hp hp1; positivity
  have h1 : θ.arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.1 (rhp_slit hθ)).1
  have h2 : (1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2).arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.1 (one_add_slit hc hθ)).1
  have h3 : 1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * (conj θ) ^ 2 = conj (1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2) := by
    rw [map_add, map_one, map_mul, Complex.conj_ofReal, map_pow]
  rw [Afun, Afun, h3, Complex.log_conj _ h1, Complex.log_conj _ h2, omg_conj, map_mul, map_mul, map_add, map_one, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

/-- One factor of the denominator of `ω` grows like `1 + |θ|`. -/
lemma norm_factor_ge {r : ℝ} (hr : 0 < r) {θ b : ℂ} (h : r ≤ ‖θ - b‖) : r / (1 + ‖b‖ + r) * (1 + ‖θ‖) ≤ ‖θ - b‖ := by
  have h1 : ‖θ‖ ≤ ‖b‖ + ‖θ - b‖ := by
    have := norm_add_le b (θ - b); rwa [add_sub_cancel] at this
  have h2 : 0 < 1 + ‖b‖ + r := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h2]
  nlinarith [norm_nonneg b, norm_nonneg θ]

/-- **The factor `ω` is bounded away from its poles, and its imaginary part vanishes on the imaginary axis.** -/
lemma omg_bounds (hθ₁ : θ₁ ∈ rhp) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ θ₁.re) : ∃ C : ℝ, 1 ≤ C ∧ ∀ θ ∈ rhp, r ≤ ‖θ - θ₁‖ → r ≤ ‖θ - conj θ₁‖ →
    ‖omg θ₁ θ‖ ≤ C ∧ |(omg θ₁ θ).im| ≤ C * (Real.pi / 2 - |θ.arg|) := by
  set c : ℝ := r / (1 + ‖θ₁‖ + r) with hc
  have hD : 0 < 1 + ‖θ₁‖ + r := by positivity
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one hD]; linarith [norm_nonneg θ₁]
  set K : ℝ := (c ^ 4)⁻¹ with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hc0.le hc1)
  refine ⟨2 * (1 + ‖θ₁‖ ^ 4) * K ^ 2, ?_, fun θ hθ h1 h2 => ?_⟩
  · have h3 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
    have h4 : 0 ≤ ‖θ₁‖ ^ 4 := by positivity
    nlinarith
  have hθ0 : 0 < θ.re := hθ
  have hθ10 : 0 < θ₁.re := hθ₁
  -- the four factors
  have hsum : ∀ b : ℂ, b.re = θ₁.re → r ≤ ‖θ - -b‖ := fun b hb => by
    have h3 := (le_abs_self _).trans (Complex.abs_re_le_norm (θ - -b))
    rw [Complex.sub_re, Complex.neg_re, hb] at h3; linarith
  have hnc : ‖conj θ₁‖ = ‖θ₁‖ := Complex.norm_conj θ₁
  have f1 := norm_factor_ge hr h1
  have f2 := norm_factor_ge hr h2
  have f3 := norm_factor_ge hr (hsum θ₁ rfl)
  have f4 := norm_factor_ge hr (hsum (conj θ₁) (Complex.conj_re θ₁))
  rw [hnc] at f2
  rw [norm_neg] at f3
  rw [norm_neg, hnc] at f4
  rw [← hc] at f1 f2 f3 f4
  set m : ℝ := 1 + ‖θ‖ with hm
  have hm1 : 1 ≤ m := by rw [hm]; linarith [norm_nonneg θ]
  have hcm : 0 < c * m := by positivity
  set q : ℂ := (θ ^ 2 - θ₁ ^ 2) * (θ ^ 2 - conj θ₁ ^ 2) with hq
  have hqn : c ^ 4 * m ^ 4 ≤ ‖q‖ := by
    have h3 : q = (θ - θ₁) * (θ - -θ₁) * ((θ - conj θ₁) * (θ - -conj θ₁)) := by rw [hq]; ring
    rw [h3, norm_mul, norm_mul, norm_mul]
    calc c ^ 4 * m ^ 4 = (c * m) * (c * m) * ((c * m) * (c * m)) := by ring
      _ ≤ _ := by gcongr
  have hq0 : 0 < ‖q‖ := lt_of_lt_of_le (by positivity) hqn
  have hqne : q ≠ 0 := norm_pos_iff.1 hq0
  have hθm : ‖θ‖ ≤ m := by rw [hm]; linarith
  have hω : omg θ₁ θ = θ ^ 2 / q := rfl
  constructor
  · rw [hω, norm_div, norm_pow, div_le_iff₀ hq0]
    have h3 : ‖θ‖ ^ 2 ≤ m ^ 4 := by
      calc ‖θ‖ ^ 2 ≤ m ^ 2 := by gcongr
        _ ≤ m ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
    have h4 : m ^ 4 = K * (c ^ 4 * m ^ 4) := by rw [hK]; field_simp
    have h5 : K ≤ 2 * (1 + ‖θ₁‖ ^ 4) * K ^ 2 := by
      have h6 : 0 ≤ ‖θ₁‖ ^ 4 := by positivity
      nlinarith [mul_nonneg h6 (sq_nonneg K)]
    calc ‖θ‖ ^ 2 ≤ K * (c ^ 4 * m ^ 4) := h3.trans h4.le
      _ ≤ K * ‖q‖ := by gcongr
      _ ≤ _ := by gcongr
  · -- the imaginary part
    have h3 : (omg θ₁ θ).im = (θ ^ 2).im * (‖θ₁‖ ^ 4 - ‖θ‖ ^ 4) / Complex.normSq q := by
      have h4 : omg θ₁ θ = ((Complex.normSq q)⁻¹ : ℝ) * (θ ^ 2 * conj q) := by
        rw [hω, div_eq_mul_inv, Complex.inv_def]; push_cast; ring
      have h5 : θ ^ 2 * conj q = ((‖θ‖ ^ 4 : ℝ) : ℂ) * conj (θ ^ 2) - ((‖θ‖ ^ 4 * (2 * (θ₁ ^ 2).re) : ℝ) : ℂ) + ((‖θ₁‖ ^ 4 : ℝ) : ℂ) * θ ^ 2 := by
        have h6 : θ ^ 2 * conj (θ ^ 2) = ((‖θ‖ ^ 4 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]; congr 1; ring
        have h7 : θ₁ ^ 2 * conj (θ₁ ^ 2) = ((‖θ₁‖ ^ 4 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]; congr 1; ring
        have h8 : θ₁ ^ 2 + conj (θ₁ ^ 2) = ((2 * (θ₁ ^ 2).re : ℝ) : ℂ) := by rw [Complex.add_conj]
        have h9 : conj q = (conj (θ ^ 2) - conj (θ₁ ^ 2)) * (conj (θ ^ 2) - θ₁ ^ 2) := by
          rw [hq, map_mul, map_sub, map_sub, map_pow (starRingEnd ℂ) (conj θ₁), Complex.conj_conj]
        rw [h9, Complex.ofReal_mul (‖θ‖ ^ 4), ← h6, ← h7, ← h8]; ring
      rw [h4, Complex.im_ofReal_mul, h5, Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_im,
        Complex.conj_im]
      field_simp; ring
    have h4 : (θ ^ 2).im = ‖θ‖ ^ 2 * Real.sin (2 * θ.arg) := by rw [sq_eq_norm_mul, im_mul_exp_arg]
    have harg := arg_bounds hθ
    have habs : |θ.arg| < Real.pi / 2 := abs_lt.2 harg
    have h5 : |Real.sin (2 * θ.arg)| ≤ 2 * (Real.pi / 2 - |θ.arg|) := by
      have h6 : |Real.sin (2 * θ.arg)| = 2 * |Real.sin θ.arg| * |Real.cos θ.arg| := by
        rw [Real.sin_two_mul, abs_mul, abs_mul, abs_two]
      have h7 : |Real.cos θ.arg| ≤ Real.pi / 2 - |θ.arg| := by
        rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨harg.1.le, harg.2.le⟩), ← Real.cos_abs, ← Real.sin_pi_div_two_sub]
        exact Real.sin_le (by linarith)
      rw [h6]
      have h8 := Real.abs_sin_le_one θ.arg
      nlinarith [abs_nonneg (Real.sin θ.arg), abs_nonneg (Real.cos θ.arg), abs_nonneg θ.arg]
    have h6 : 0 < Complex.normSq q := Complex.normSq_pos.2 hqne
    have h7 : (c ^ 4 * m ^ 4) ^ 2 ≤ Complex.normSq q := by
      rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (by positivity) hqn 2
    have h8 : |‖θ₁‖ ^ 4 - ‖θ‖ ^ 4| ≤ (1 + ‖θ₁‖ ^ 4) * m ^ 4 := by
      have h9 : ‖θ‖ ^ 4 ≤ m ^ 4 := by gcongr
      have h10 : 1 ≤ m ^ 4 := one_le_pow₀ hm1
      have h11 : 0 ≤ ‖θ₁‖ ^ 4 := by positivity
      have h12 : 0 ≤ ‖θ‖ ^ 4 := by positivity
      rw [abs_le]; constructor <;> nlinarith
    have hδ : 0 ≤ Real.pi / 2 - |θ.arg| := by linarith
    rw [h3, h4, abs_div, abs_mul, abs_mul, abs_of_pos h6, abs_of_nonneg (by positivity : 0 ≤ ‖θ‖ ^ 2), div_le_iff₀ h6]
    calc ‖θ‖ ^ 2 * |Real.sin (2 * θ.arg)| * |‖θ₁‖ ^ 4 - ‖θ‖ ^ 4|
        ≤ m ^ 2 * (2 * (Real.pi / 2 - |θ.arg|)) * ((1 + ‖θ₁‖ ^ 4) * m ^ 4) := by gcongr
      _ = 2 * (1 + ‖θ₁‖ ^ 4) * (Real.pi / 2 - |θ.arg|) * m ^ 6 := by ring
      _ ≤ 2 * (1 + ‖θ₁‖ ^ 4) * (Real.pi / 2 - |θ.arg|) * m ^ 8 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by norm_num)) (by positivity)
      _ = 2 * (1 + ‖θ₁‖ ^ 4) * K ^ 2 * (Real.pi / 2 - |θ.arg|) * (c ^ 4 * m ^ 4) ^ 2 := by rw [hK]; field_simp
      _ ≤ _ := by gcongr

/-- A number with the phase `φ₀` stays in the right half-plane if it is multiplied by a number close to one. -/
lemma re_pos_of_phase {φ₀ κ δ : ℝ} {u : ℂ} (hφ : |φ₀| ≤ Real.pi / 2 - κ * δ) (hκδ : 0 < κ * δ) (hu : ‖u‖ ≤ 1 / 2)
    (hu' : |u.im| < κ * δ / Real.pi) : 0 < (Complex.exp ((φ₀ : ℂ) * Complex.I) * (1 + u)).re := by
  have hpi := Real.pi_pos
  have h1 : 2 / Real.pi * (κ * δ) ≤ Real.cos φ₀ := by
    rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
    have h2 : κ * δ ≤ Real.pi / 2 - |φ₀| := by linarith
    have h3 : 0 ≤ Real.pi / 2 - |φ₀| := by linarith
    calc 2 / Real.pi * (κ * δ) ≤ 2 / Real.pi * (Real.pi / 2 - |φ₀|) := by gcongr
      _ ≤ _ := Real.mul_le_sin h3 (by linarith [abs_nonneg φ₀])
  have h2 : (Complex.exp ((φ₀ : ℂ) * Complex.I) * (1 + u)).re = Real.cos φ₀ * (1 + u.re) - Real.sin φ₀ * u.im := by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, zero_add]
  have h3 : -(1 / 2) ≤ u.re := by
    have := (abs_le.1 ((Complex.abs_re_le_norm u).trans hu)).1; exact this
  have h4 : Real.sin φ₀ * u.im ≤ |u.im| := by
    calc Real.sin φ₀ * u.im ≤ |Real.sin φ₀ * u.im| := le_abs_self _
      _ = |Real.sin φ₀| * |u.im| := abs_mul _ _
      _ ≤ 1 * |u.im| := by gcongr; exact Real.abs_sin_le_one _
      _ = _ := one_mul _
  have h5 : 0 < 2 / Real.pi * (κ * δ) := by positivity
  have h6 : κ * δ / Real.pi = 2 / Real.pi * (κ * δ) * (1 / 2) := by ring
  rw [h2]
  have h7 : 2 / Real.pi * (κ * δ) * (1 / 2) ≤ Real.cos φ₀ * (1 + u.re) := by
    have h8 : 0 ≤ Real.cos φ₀ := h5.le.trans h1
    calc 2 / Real.pi * (κ * δ) * (1 / 2) ≤ Real.cos φ₀ * (1 / 2) := by gcongr
      _ ≤ _ := by gcongr; linarith
  linarith

/-- The magnetization `h^(β/Δ) f(t h^(-1/Δ))` of the example for complex fields. -/
noncomputable def Mfun (β p η : ℝ) (θ₁ : ℂ) (t : ℝ) (h : ℂ) : ℂ :=
  Complex.exp (Complex.log h * ((β * p : ℝ) : ℂ)) * Afun β p η θ₁ (thet p (t * Complex.exp (-(Complex.log h * (p : ℝ)))))

/-- **Positivity.** For a small additional pole the real part of the magnetization is positive for `Re h > 0`, at every real `t`. -/
theorem exists_eta (hp : 0 < p) (hp1 : p < 1) (hβ : 0 < β) (hβ' : β ≤ 1 / 2) (hθ₁ : θ₁ ∈ rhp) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ θ₁.re) :
    ∃ η₀ > 0, ∀ η : ℝ, |η| ≤ η₀ → ∀ (t : ℝ) (h : ℂ), 0 < h.re → (t : ℂ) * Complex.exp (-(Complex.log h * (p : ℝ))) ∉ cuts p →
      r ≤ ‖thet p (t * Complex.exp (-(Complex.log h * (p : ℝ)))) - θ₁‖ → r ≤ ‖thet p (t * Complex.exp (-(Complex.log h * (p : ℝ)))) - conj θ₁‖ →
      0 < (Mfun β p η θ₁ t h).re := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC1, hC⟩ := omg_bounds hθ₁ hr hr1
  have hbp : 0 < β * p := by positivity
  have hbp2 : 0 < 1 - β * p := by nlinarith
  set κ : ℝ := min (β * p) (1 - β * p) with hκ
  have hκ0 : 0 < κ := lt_min hbp hbp2
  have hκ1 : κ ≤ 1 / 2 := (min_le_left _ _).trans (by nlinarith)
  have hC0 : 0 < C := by linarith
  refine ⟨κ / (2 * Real.pi * C), by positivity, fun η hη t h hh hcut h1 h2 => ?_⟩
  obtain ⟨hθ, hz⟩ := thet_mem hp hp1 hcut
  set θ := thet p (t * Complex.exp (-(Complex.log h * (p : ℝ)))) with hθdef
  obtain ⟨h3, h4⟩ := hC θ hθ h1 h2
  have hc : 0 < (thc p ^ 2)⁻¹ := by have := thc_pos hp hp1; positivity
  -- the phases
  have harg := arg_bounds hθ
  have habs : |θ.arg| < Real.pi / 2 := abs_lt.2 harg
  have hχ : |h.arg| < Real.pi / 2 := abs_lt.2 (arg_bounds (show h ∈ rhp from hh))
  have h5 := phases_of_zmap hp hp1 hh hθ hz
  have h6 := phase_one_add hc hθ
  have h7 := phase_bound hp hp1 hβ hβ' hχ habs (by
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inr (h5.2 ht)
    · exact Or.inl (h5.1 ht)) h6.1 h6.2
  -- the product as one exponential
  set S : ℂ := Complex.log h * ((β * p : ℝ) : ℂ) + (Complex.log θ * ((1 - β * p : ℝ) : ℂ) +
    Complex.log (1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2) * ((β - 1 / 2 : ℝ) : ℂ)) with hS
  have h8 : Mfun β p η θ₁ t h = ((Real.exp S.re : ℝ) : ℂ) * (Complex.exp ((S.im : ℂ) * Complex.I) * (1 + η * omg θ₁ θ)) := by
    rw [← mul_assoc, ← exp_eq_norm_mul S, Mfun, ← hθdef, Afun, hS, Complex.exp_add, Complex.exp_add]; ring
  have h9 : S.im = h.arg * (β * p) + θ.arg * (1 - β * p) + (1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2).arg * (β - 1 / 2) := by
    rw [hS, Complex.add_im, Complex.add_im, Complex.im_mul_ofReal, Complex.im_mul_ofReal, Complex.im_mul_ofReal, Complex.log_im, Complex.log_im,
      Complex.log_im]; ring
  rw [h8, Complex.re_ofReal_mul]
  refine mul_pos (Real.exp_pos _) ?_
  have hδ : 0 < Real.pi / 2 - |θ.arg| := by linarith
  have h10 : |η| * C ≤ κ / (2 * Real.pi) := by
    calc |η| * C ≤ κ / (2 * Real.pi * C) * C := by gcongr
      _ = _ := by field_simp
  refine re_pos_of_phase (κ := κ) (δ := Real.pi / 2 - |θ.arg|) (by rw [h9]; exact h7) (by positivity) ?_ ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |η| * ‖omg θ₁ θ‖ ≤ |η| * C := by gcongr
      _ ≤ κ / (2 * Real.pi) := h10
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]
          have := Real.pi_gt_three
          nlinarith
  · rw [Complex.im_ofReal_mul, abs_mul]
    calc |η| * |(omg θ₁ θ).im| ≤ |η| * (C * (Real.pi / 2 - |θ.arg|)) := by gcongr
      _ = |η| * C * (Real.pi / 2 - |θ.arg|) := by ring
      _ ≤ κ / (2 * Real.pi) * (Real.pi / 2 - |θ.arg|) := by gcongr
      _ < κ * (Real.pi / 2 - |θ.arg|) / Real.pi := by
          rw [show κ * (Real.pi / 2 - |θ.arg|) / Real.pi = 2 * (κ / (2 * Real.pi) * (Real.pi / 2 - |θ.arg|)) by field_simp]
          have : 0 < κ / (2 * Real.pi) * (Real.pi / 2 - |θ.arg|) := by positivity
          linarith

end Example

end YangLeeEdge

open scoped ComplexConjugate NNReal

namespace YangLeeEdge

/-! ### The field as a function of `θ` near `h = 0`, for `t > 0` -/

section Field

variable {p : ℝ}

/-- The field at `t = 1`: `h = θ (1 - θ²)^(-Δ)`, `Δ = 1/p`. -/
noncomputable def hmap (p : ℝ) (θ : ℂ) : ℂ := θ * Complex.exp (-(Complex.log (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ)))

/-- The position of the edge for `t = 1`: `θ_c (1 + θ_c²)^(-Δ)`. -/
noncomputable def xe0 (p : ℝ) : ℝ := thc p * (1 + thc p ^ 2) ^ (-(1 / p))

lemma xe0_pos (hp : 0 < p) (hp1 : p < 1) : 0 < xe0 p := mul_pos (thc_pos hp hp1) (Real.rpow_pos_of_pos (by positivity) _)

/-- `|ze| = xe^(-1/Δ)`. -/
lemma xe0_rpow (hp : 0 < p) (hp1 : p < 1) : xe0 p ^ (-p) = rhoe p := by
  have h1 := thc_pos hp hp1
  have h2 : 0 < 1 + thc p ^ 2 := by positivity
  rw [xe0, Real.mul_rpow h1.le (Real.rpow_nonneg h2.le _), ← Real.rpow_mul h2.le, show -(1 / p) * -p = 1 by field_simp, Real.rpow_one, rhoe,
    mul_comm]

lemma re_one_sub_pos {θ : ℂ} (h : ‖θ‖ < 1) : 0 < (1 - θ ^ 2).re := by
  have h1 : (θ ^ 2).re ≤ ‖θ‖ ^ 2 := by
    have := (le_abs_self _).trans (Complex.abs_re_le_norm (θ ^ 2)); rwa [norm_pow] at this
  have h2 : ‖θ‖ ^ 2 < 1 := by nlinarith [norm_nonneg θ]
  rw [Complex.sub_re, Complex.one_re]; linarith

lemma one_sub_slit {θ : ℂ} (h : ‖θ‖ < 1) : 1 - θ ^ 2 ∈ Complex.slitPlane := Or.inl (re_one_sub_pos h)

lemma norm_exp_log_mul {u : ℂ} (hu : u ≠ 0) (r : ℝ) : ‖Complex.exp (Complex.log u * (r : ℂ))‖ = ‖u‖ ^ r := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.2 hu)]

lemma norm_one_sub_le {θ : ℂ} {τ : ℝ} (h : ‖θ‖ ≤ τ) : ‖1 - θ ^ 2‖ ≤ 1 + τ ^ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_pow]
  have := pow_le_pow_left₀ (norm_nonneg θ) h 2
  linarith

/-- The map whose fixed points are the solutions of `hmap θ = h`. -/
noncomputable def Tmap (p : ℝ) (h θ : ℂ) : ℂ := h * Complex.exp (Complex.log (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ))

lemma hmap_eq_iff (h θ : ℂ) : hmap p θ = h ↔ Tmap p h θ = θ := by
  rw [hmap, Tmap, Complex.exp_neg]
  have h1 := Complex.exp_ne_zero (Complex.log (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ))
  constructor
  · intro h2; rw [← h2]; field_simp
  · intro h2; nth_rw 1 [← h2]; field_simp

lemma hasDerivAt_one_sub_sq (θ : ℂ) : HasDerivAt (fun θ : ℂ => 1 - θ ^ 2) (-(2 * θ)) θ := by
  have := (hasDerivAt_pow 2 θ).const_sub 1
  simpa using this

/-- For `|h| < xe` the map is a contraction on the disc `|θ| < θ_c`. -/
lemma Tmap_lipschitz (hp : 0 < p) (hp1 : p < 1) (h : ℂ) {θ θ' : ℂ} (hθ : θ ∈ ball (0 : ℂ) (thc p)) (hθ' : θ' ∈ ball (0 : ℂ) (thc p)) :
    ‖Tmap p h θ' - Tmap p h θ‖ ≤ ‖h‖ / xe0 p * ‖θ' - θ‖ := by
  have hc := thc_pos hp hp1
  have hc1 := thc_lt_one hp hp1
  have hslit : ∀ θ ∈ ball (0 : ℂ) (thc p), 1 - θ ^ 2 ∈ Complex.slitPlane := fun θ hθ =>
    one_sub_slit ((mem_ball_zero_iff.1 hθ).trans hc1)
  have hder : ∀ θ ∈ ball (0 : ℂ) (thc p), HasDerivAt (Tmap p h)
      (h * (Complex.exp (Complex.log (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ)) * (-(2 * θ) / (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ)))) θ := fun θ hθ =>
    ((((hasDerivAt_one_sub_sq θ).clog (hslit θ hθ)).mul_const _).cexp).const_mul h
  refine Convex.norm_image_sub_le_of_norm_deriv_le (fun θ hθ => (hder θ hθ).differentiableAt) (fun θ hθ => ?_) (convex_ball _ _) hθ hθ'
  rw [(hder θ hθ).deriv]
  have h0 := Complex.slitPlane_ne_zero (hslit θ hθ)
  have h0' : 0 < ‖1 - θ ^ 2‖ := norm_pos_iff.2 h0
  have hθc : ‖θ‖ ≤ thc p := (mem_ball_zero_iff.1 hθ).le
  have hq : 0 < 1 / p - 1 := by rw [sub_pos, lt_div_iff₀ hp]; linarith
  have h1 : ‖1 - θ ^ 2‖ ^ (1 / p) / ‖1 - θ ^ 2‖ = ‖1 - θ ^ 2‖ ^ (1 / p - 1) := by rw [Real.rpow_sub h0', Real.rpow_one]
  have h2 : ‖1 - θ ^ 2‖ ^ (1 / p - 1) ≤ (1 + thc p ^ 2) ^ (1 / p - 1) :=
    Real.rpow_le_rpow h0'.le (norm_one_sub_le hθc) hq.le
  have h3 : 0 < 1 + thc p ^ 2 := by positivity
  have h4 : (1 + thc p ^ 2) ^ (1 / p - 1) * (2 / p * thc p) = (xe0 p)⁻¹ := by
    rw [Real.rpow_sub h3, Real.rpow_one, xe0, mul_inv, Real.rpow_neg h3.le, inv_inv]
    have h5 : 2 / p * thc p ^ 2 = 1 + thc p ^ 2 := by
      rw [thc_sq hp hp1]; have : (2 : ℝ) - p ≠ 0 := by linarith
      field_simp; ring
    have h6 : 0 < (1 + thc p ^ 2) ^ (1 / p) := Real.rpow_pos_of_pos h3 _
    rw [div_mul_eq_mul_div, div_eq_iff h3.ne']
    have h7 : (thc p)⁻¹ * (1 + thc p ^ 2) ^ (1 / p) * (1 + thc p ^ 2) = (1 + thc p ^ 2) ^ (1 / p) * ((thc p)⁻¹ * (2 / p * thc p ^ 2)) := by
      rw [h5]; ring
    rw [h7]; field_simp
  rw [norm_mul, norm_mul, norm_exp_log_mul h0, norm_mul, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < 1 / p by positivity), Complex.norm_ofNat]
  calc ‖h‖ * (‖1 - θ ^ 2‖ ^ (1 / p) * (2 * ‖θ‖ / ‖1 - θ ^ 2‖ * (1 / p)))
      = ‖h‖ * (‖1 - θ ^ 2‖ ^ (1 / p) / ‖1 - θ ^ 2‖ * (2 / p * ‖θ‖)) := by ring
    _ = ‖h‖ * (‖1 - θ ^ 2‖ ^ (1 / p - 1) * (2 / p * ‖θ‖)) := by rw [h1]
    _ ≤ ‖h‖ * ((1 + thc p ^ 2) ^ (1 / p - 1) * (2 / p * thc p)) := by gcongr
    _ = _ := by rw [h4, div_eq_mul_inv]

/-- The solution is unique in the disc `|θ| < θ_c`. -/
lemma hmap_unique (hp : 0 < p) (hp1 : p < 1) {θ θ' : ℂ} (hθ : θ ∈ ball (0 : ℂ) (thc p)) (hθ' : θ' ∈ ball (0 : ℂ) (thc p))
    (h1 : ‖hmap p θ‖ < xe0 p) (heq : hmap p θ = hmap p θ') : θ = θ' := by
  have h2 := (hmap_eq_iff (p := p) (hmap p θ) θ).1 rfl
  have h3 := (hmap_eq_iff (p := p) (hmap p θ) θ').1 heq.symm
  have h4 := Tmap_lipschitz hp hp1 (hmap p θ) hθ hθ'
  rw [h2, h3] at h4
  have h5 : ‖hmap p θ‖ / xe0 p < 1 := (div_lt_one (xe0_pos hp hp1)).2 h1
  have h6 := norm_nonneg (θ' - θ)
  have h7 : ‖θ' - θ‖ = 0 := by
    by_contra h8
    have h9 : 0 < ‖θ' - θ‖ := lt_of_le_of_ne h6 (Ne.symm h8)
    nlinarith
  exact (sub_eq_zero.1 (norm_eq_zero.1 h7)).symm

/-- A solution exists for `|h| < xe`. -/
lemma exists_hmap (hp : 0 < p) (hp1 : p < 1) {h : ℂ} (hh : ‖h‖ < xe0 p) : ∃ θ ∈ ball (0 : ℂ) (thc p), hmap p θ = h := by
  have hc := thc_pos hp hp1
  have hc1 := thc_lt_one hp hp1
  -- a radius `τ < θ_c` with `|h| ≤ τ (1 + τ²)^(-Δ)`
  have hcont : ContinuousAt (fun τ : ℝ => τ * (1 + τ ^ 2) ^ (-(1 / p))) (thc p) :=
    continuousAt_id.mul ((continuousAt_const.add (continuousAt_id.pow 2)).rpow_const (Or.inl (ne_of_gt (show 0 < 1 + thc p ^ 2 by positivity))))
  have h1 : ∀ᶠ τ : ℝ in 𝓝[<] (thc p), ‖h‖ < τ * (1 + τ ^ 2) ^ (-(1 / p)) := nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds hh))
  have h2 : ∀ᶠ τ : ℝ in 𝓝[<] (thc p), 0 < τ ∧ τ < thc p := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hc)] with τ h3 h4 using ⟨h4, h3⟩
  obtain ⟨τ, hτ, hτ0, hτc⟩ := (h1.and h2).exists
  have hsub : closedBall (0 : ℂ) τ ⊆ ball 0 (thc p) := closedBall_subset_ball hτc
  have h3 : 0 < 1 + τ ^ 2 := by positivity
  have hmaps : MapsTo (Tmap p h) (closedBall 0 τ) (closedBall 0 τ) := fun θ hθ => by
    have hθτ := mem_closedBall_zero_iff.1 hθ
    have h0 : 1 - θ ^ 2 ≠ 0 := Complex.slitPlane_ne_zero (one_sub_slit (hθτ.trans_lt (hτc.trans hc1)))
    rw [mem_closedBall_zero_iff, Tmap, norm_mul, norm_exp_log_mul h0]
    have h4 : ‖1 - θ ^ 2‖ ^ (1 / p) ≤ (1 + τ ^ 2) ^ (1 / p) := Real.rpow_le_rpow (norm_nonneg _) (norm_one_sub_le hθτ) (by positivity)
    have h5 : 0 < (1 + τ ^ 2) ^ (1 / p) := Real.rpow_pos_of_pos h3 _
    calc ‖h‖ * ‖1 - θ ^ 2‖ ^ (1 / p) ≤ τ * (1 + τ ^ 2) ^ (-(1 / p)) * (1 + τ ^ 2) ^ (1 / p) := by gcongr
      _ = τ := by rw [mul_assoc, ← Real.rpow_add h3, neg_add_cancel, Real.rpow_zero, mul_one]
  have hK1 : ‖h‖ / xe0 p < 1 := (div_lt_one (xe0_pos hp hp1)).2 hh
  set K : ℝ≥0 := ⟨‖h‖ / xe0 p, div_nonneg (norm_nonneg _) (xe0_pos hp hp1).le⟩ with hK
  have hcw : ContractingWith K (hmaps.restrict (Tmap p h) (closedBall 0 τ) (closedBall 0 τ)) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; exact hK1, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact Tmap_lipschitz hp hp1 h (hsub b.2) (hsub a.2)
  obtain ⟨θ, hθ, hfix, -⟩ := hcw.exists_fixedPoint' isClosed_closedBall.isComplete hmaps (x := 0) (mem_closedBall_self hτ0.le) (edist_ne_top _ _)
  exact ⟨θ, hsub hθ, (hmap_eq_iff h θ).2 hfix⟩

/-- The domain of `θ` that corresponds to `|h| < xe`. -/
def D0 (p : ℝ) : Set ℂ := {θ | θ ∈ ball (0 : ℂ) (thc p) ∧ ‖hmap p θ‖ < xe0 p}

lemma hasDerivAt_hmap (hp : 0 < p) {θ : ℂ} (h1 : ‖θ‖ < 1) : HasDerivAt (hmap p)
    (Complex.exp (-(Complex.log (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ))) * (1 + ((2 / p - 1 : ℝ) : ℂ) * θ ^ 2) / (1 - θ ^ 2)) θ := by
  have h0 := Complex.slitPlane_ne_zero (one_sub_slit h1)
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h3 : HasDerivAt (fun θ : ℂ => -(Complex.log (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ))) (-(-(2 * θ) / (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ))) θ :=
    (((hasDerivAt_one_sub_sq θ).clog (one_sub_slit h1)).mul_const ((1 / p : ℝ) : ℂ)).fun_neg
  have h2 : HasDerivAt (hmap p) (1 * Complex.exp (-(Complex.log (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ))) +
      θ * (Complex.exp (-(Complex.log (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ))) * -(-(2 * θ) / (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ)))) θ :=
    (hasDerivAt_id θ).fun_mul h3.cexp
  refine h2.congr_deriv ?_
  generalize Complex.exp (-(Complex.log (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ))) = E
  push_cast; field_simp; ring

lemma isOpen_D0 (hp : 0 < p) (hp1 : p < 1) : IsOpen (D0 p) := by
  have h1 : ContinuousOn (fun θ => ‖hmap p θ‖) (ball (0 : ℂ) (thc p)) := fun θ hθ =>
    ((hasDerivAt_hmap hp ((mem_ball_zero_iff.1 hθ).trans (thc_lt_one hp hp1))).continuousAt.norm).continuousWithinAt
  exact h1.isOpen_inter_preimage isOpen_ball isOpen_Iio

lemma hmap_deriv_ne_zero (hp : 0 < p) (hp1 : p < 1) {θ : ℂ} (hθ : θ ∈ ball (0 : ℂ) (thc p)) :
    Complex.exp (-(Complex.log (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ))) * (1 + ((2 / p - 1 : ℝ) : ℂ) * θ ^ 2) / (1 - θ ^ 2) ≠ 0 := by
  have h1 := mem_ball_zero_iff.1 hθ
  have h0 := Complex.slitPlane_ne_zero (one_sub_slit (h1.trans (thc_lt_one hp hp1)))
  refine div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) fun h2 => ?_) h0
  have h3 : ((2 / p - 1 : ℝ) : ℂ) * θ ^ 2 = -1 := by linear_combination h2
  have h4 := congrArg norm h3
  have h5 : 0 < 2 / p - 1 := by rw [sub_pos, lt_div_iff₀ hp]; linarith
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h5, norm_neg, norm_one] at h4
  have h6 : ‖θ‖ ^ 2 < thc p ^ 2 := by gcongr
  rw [thc_sq hp hp1] at h6
  have h7 : (2 / p - 1) * (p / (2 - p)) = 1 := by
    have : (2 : ℝ) - p ≠ 0 := by linarith
    field_simp
  have h8 := mul_lt_mul_of_pos_left h6 h5
  linarith

/-- `θ` as a function of `h`, for `|h| < xe`. -/
noncomputable def Tht (p : ℝ) : ℂ → ℂ := Function.invFunOn (hmap p) (D0 p)

lemma injOn_hmap (hp : 0 < p) (hp1 : p < 1) : InjOn (hmap p) (D0 p) := fun _ h1 _ h2 h3 => hmap_unique hp hp1 h1.1 h2.1 h1.2 h3

lemma Tht_mem (hp : 0 < p) (hp1 : p < 1) {h : ℂ} (hh : h ∈ ball (0 : ℂ) (xe0 p)) :
    Tht p h ∈ ball (0 : ℂ) (thc p) ∧ hmap p (Tht p h) = h := by
  rw [mem_ball_zero_iff] at hh
  obtain ⟨θ, hθ, hθh⟩ := exists_hmap hp hp1 hh
  have h1 : h ∈ hmap p '' D0 p := ⟨θ, ⟨hθ, by rw [hθh]; exact hh⟩, hθh⟩
  exact ⟨(Function.invFunOn_mem h1).1, Function.invFunOn_eq h1⟩

lemma Tht_eq (hp : 0 < p) (hp1 : p < 1) {h θ : ℂ} (hh : h ∈ ball (0 : ℂ) (xe0 p)) (hθ : θ ∈ ball (0 : ℂ) (thc p)) (h1 : hmap p θ = h) :
    Tht p h = θ := by
  obtain ⟨h2, h3⟩ := Tht_mem hp hp1 hh
  rw [mem_ball_zero_iff] at hh
  exact hmap_unique hp hp1 h2 hθ (by rw [h3]; exact hh) (h3.trans h1.symm)

lemma differentiableOn_Tht (hp : 0 < p) (hp1 : p < 1) : DifferentiableOn ℂ (Tht p) (ball 0 (xe0 p)) := by
  intro h hh
  obtain ⟨h1, h2⟩ := Tht_mem hp hp1 hh
  have h3 : Tht p h ∈ D0 p := ⟨h1, by rw [h2]; exact mem_ball_zero_iff.1 hh⟩
  have hd : DifferentiableOn ℂ (hmap p) (ball 0 (thc p)) := fun θ hθ =>
    (hasDerivAt_hmap hp ((mem_ball_zero_iff.1 hθ).trans (thc_lt_one hp hp1))).differentiableAt.differentiableWithinAt
  have hs : ∀ θ ∈ D0 p, HasStrictDerivAt (hmap p)
      (Complex.exp (-(Complex.log (1 - θ ^ 2) * ((1 / p : ℝ) : ℂ))) * (1 + ((2 / p - 1 : ℝ) : ℂ) * θ ^ 2) / (1 - θ ^ 2)) θ := fun θ hθ => by
    have h4 := (hd.analyticAt (isOpen_ball.mem_nhds hθ.1)).hasStrictDerivAt
    rwa [(hasDerivAt_hmap hp ((mem_ball_zero_iff.1 hθ.1).trans (thc_lt_one hp hp1))).deriv] at h4
  have h5 := (hasDerivAt_invFunOn (isOpen_D0 hp hp1) hs (fun θ hθ => hmap_deriv_ne_zero hp hp1 hθ.1) (injOn_hmap hp hp1) h3).1
  rw [h2] at h5
  exact h5.differentiableAt.differentiableWithinAt

lemma hmap_neg (θ : ℂ) : hmap p (-θ) = -hmap p θ := by rw [hmap, hmap, neg_sq]; ring

lemma Tht_neg (hp : 0 < p) (hp1 : p < 1) {h : ℂ} (hh : h ∈ ball (0 : ℂ) (xe0 p)) : Tht p (-h) = -Tht p h := by
  obtain ⟨h1, h2⟩ := Tht_mem hp hp1 hh
  refine Tht_eq hp hp1 (by rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]) (by rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]) ?_
  rw [hmap_neg, h2]

/-- Real `θ`. -/
lemma hmap_real {x : ℝ} (hx : |x| < 1) : hmap p x = ((x * (1 - x ^ 2) ^ (-(1 / p)) : ℝ) : ℂ) := by
  have h1 : 0 < 1 - x ^ 2 := by have := abs_lt.1 hx; nlinarith
  rw [hmap, show (1 : ℂ) - (x : ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log h1.le, Real.rpow_def_of_pos h1]
  push_cast; congr 2; ring

/-- Imaginary `θ`. -/
lemma hmap_mul_I (τ : ℝ) : hmap p ((τ : ℂ) * Complex.I) = ((τ * (1 + τ ^ 2) ^ (-(1 / p)) : ℝ) : ℂ) * Complex.I := by
  have h1 : 0 < 1 + τ ^ 2 := by positivity
  have h2 : (1 : ℂ) - ((τ : ℂ) * Complex.I) ^ 2 = ((1 + τ ^ 2 : ℝ) : ℂ) := by push_cast; linear_combination -(τ : ℂ) ^ 2 * Complex.I_sq
  rw [hmap, h2, ← Complex.ofReal_log h1.le, Real.rpow_def_of_pos h1]
  have h3 : -(((Real.log (1 + τ ^ 2) : ℝ) : ℂ) * ((1 / p : ℝ) : ℂ)) = ((Real.log (1 + τ ^ 2) * -(1 / p) : ℝ) : ℂ) := by push_cast; ring
  rw [h3, ← Complex.ofReal_exp]; push_cast; ring

/-- `Re θ > 0` for `Re h > 0`. -/
lemma Tht_re_pos (hp : 0 < p) (hp1 : p < 1) {h : ℂ} (hh : h ∈ ball (0 : ℂ) (xe0 p)) (hre : 0 < h.re) : 0 < (Tht p h).re := by
  have hc := thc_pos hp hp1
  have hc1 := thc_lt_one hp hp1
  set U : Set ℂ := {h : ℂ | 0 < h.re} ∩ ball 0 (xe0 p) with hU
  have hUc : IsPreconnected U := ((convex_halfSpace_re_gt 0).inter (convex_ball _ _)).isPreconnected
  have hcont : ContinuousOn (fun h => (Tht p h).re) U := fun h hh' =>
    (Complex.continuous_re.continuousAt.comp ((differentiableOn_Tht hp hp1).differentiableAt
      (isOpen_ball.mem_nhds hh'.2)).continuousAt).continuousWithinAt
  have hne : ∀ h ∈ U, (Tht p h).re ≠ 0 := fun h hh' h0 => by
    obtain ⟨-, h2⟩ := Tht_mem hp hp1 hh'.2
    have h3 : Tht p h = ((Tht p h).im : ℂ) * Complex.I := Complex.ext (by rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]; exact h0)
      (by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one])
    rw [h3, hmap_mul_I] at h2
    have h4 : h.re = 0 := by rw [← h2, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
    have h5 : 0 < h.re := hh'.1
    linarith
  -- a real point
  obtain ⟨x, hx0, hxc, hxe⟩ : ∃ x : ℝ, 0 < x ∧ x < thc p ∧ x * (1 - x ^ 2) ^ (-(1 / p)) < xe0 p := by
    have hcont : ContinuousAt (fun x : ℝ => x * (1 - x ^ 2) ^ (-(1 / p))) 0 :=
      continuousAt_id.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const (Or.inl (show (1 : ℝ) - (0 : ℝ) ^ 2 ≠ 0 by norm_num)))
    have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, x * (1 - x ^ 2) ^ (-(1 / p)) < xe0 p := by
      refine nhdsWithin_le_nhds (hcont.eventually (gt_mem_nhds ?_))
      rw [show (fun x : ℝ => x * (1 - x ^ 2) ^ (-(1 / p))) 0 = 0 by simp]; exact xe0_pos hp hp1
    have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < thc p := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hc)] with x h3 h4 using ⟨h3, h4⟩
    obtain ⟨x, h3, h4, h5⟩ := (h1.and h2).exists
    exact ⟨x, h4, h5, h3⟩
  have hx1 : |x| < 1 := by rw [abs_of_pos hx0]; linarith
  have hxp : 0 < x * (1 - x ^ 2) ^ (-(1 / p)) := mul_pos hx0 (Real.rpow_pos_of_pos (by nlinarith) _)
  have hxb : ((x * (1 - x ^ 2) ^ (-(1 / p)) : ℝ) : ℂ) ∈ ball (0 : ℂ) (xe0 p) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxp]; exact hxe
  have hxT : Tht p ((x * (1 - x ^ 2) ^ (-(1 / p)) : ℝ) : ℂ) = x := by
    refine Tht_eq hp hp1 hxb ?_ (hmap_real hx1)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hxc
  by_contra hcon
  push Not at hcon
  have hxU : ((x * (1 - x ^ 2) ^ (-(1 / p)) : ℝ) : ℂ) ∈ U := ⟨by change 0 < (((_ : ℝ) : ℂ)).re; rw [Complex.ofReal_re]; exact hxp, hxb⟩
  have h1 := hUc.intermediate_value (show h ∈ U from ⟨hre, hh⟩) hxU hcont
  obtain ⟨h', hh', h2⟩ := h1 ⟨hcon, by rw [hxT, Complex.ofReal_re]; exact hx0.le⟩
  exact hne h' hh' h2

end Field


/-! ### The magnetization near zero field and at the edges, for `t > 0` -/

section Edge

variable {p β η : ℝ} {θ₁ : ℂ}

/-- The magnetization at `t = 1` as a function of `θ`: `θ (1-θ²)^(-β) (1+θ²/θ_c²)^(β-1/2) (1 + η ω(θ))`. -/
noncomputable def mfun (β p η : ℝ) (θ₁ θ : ℂ) : ℂ :=
  θ * Complex.exp (-(Complex.log (1 - θ ^ 2) * (β : ℂ))) *
    Complex.exp (Complex.log (1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2) * ((β - 1 / 2 : ℝ) : ℂ)) * (1 + η * omg θ₁ θ)

lemma omg_neg (θ₁ θ : ℂ) : omg θ₁ (-θ) = omg θ₁ θ := by rw [omg, omg, neg_sq]

lemma mfun_neg (θ : ℂ) : mfun β p η θ₁ (-θ) = -mfun β p η θ₁ θ := by
  rw [mfun, mfun, omg_neg, neg_sq]; ring

lemma one_add_slit' (hp : 0 < p) (hp1 : p < 1) {θ : ℂ} (hθ : θ ∈ ball (0 : ℂ) (thc p)) :
    1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2 ∈ Complex.slitPlane := by
  have hc := thc_pos hp hp1
  have h1 := mem_ball_zero_iff.1 hθ
  have h2 : ‖(((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_lt_iff₀ (by positivity), mul_one]
    gcongr
  left
  have h3 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h2)).1
  rw [Complex.add_re, Complex.one_re]; linarith

/-- The zeros of the denominators of `ω`. -/
lemma differentiableAt_omg {θ : ℂ} (h1 : θ ^ 2 - θ₁ ^ 2 ≠ 0) (h2 : θ ^ 2 - conj θ₁ ^ 2 ≠ 0) : DifferentiableAt ℂ (omg θ₁) θ := by
  have ha : DifferentiableAt ℂ (fun θ : ℂ => θ ^ 2) θ := by fun_prop
  have hb : DifferentiableAt ℂ (fun θ : ℂ => (θ ^ 2 - θ₁ ^ 2) * (θ ^ 2 - conj θ₁ ^ 2)) θ := (ha.sub_const _).mul (ha.sub_const _)
  exact ha.fun_div hb (mul_ne_zero h1 h2)

lemma differentiableAt_mfun (hp : 0 < p) (hp1 : p < 1) {θ : ℂ} (hθ : θ ∈ ball (0 : ℂ) (thc p)) (h1 : θ ^ 2 - θ₁ ^ 2 ≠ 0)
    (h2 : θ ^ 2 - conj θ₁ ^ 2 ≠ 0) : DifferentiableAt ℂ (mfun β p η θ₁) θ := by
  have h3 := (mem_ball_zero_iff.1 hθ).trans (thc_lt_one hp hp1)
  have h4 : DifferentiableAt ℂ (fun θ : ℂ => Complex.exp (-(Complex.log (1 - θ ^ 2) * (β : ℂ)))) θ :=
    ((((hasDerivAt_one_sub_sq θ).differentiableAt.clog (one_sub_slit h3)).mul_const _).fun_neg).cexp
  have h5 : DifferentiableAt ℂ (fun θ : ℂ => 1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2) θ := by fun_prop
  have h6 : DifferentiableAt ℂ (fun θ : ℂ => Complex.exp (Complex.log (1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2) * ((β - 1 / 2 : ℝ) : ℂ))) θ :=
    ((h5.clog (one_add_slit' hp hp1 hθ)).mul_const _).cexp
  have h7 : DifferentiableAt ℂ (fun θ : ℂ => 1 + (η : ℂ) * omg θ₁ θ) θ := ((differentiableAt_omg h1 h2).const_mul _).const_add _
  exact ((differentiableAt_id.fun_mul h4).fun_mul h6).fun_mul h7

/-- The variable `z = t h^(-1/Δ)`. -/
noncomputable def zvar (p t : ℝ) (h : ℂ) : ℂ := (t : ℂ) * Complex.exp (-(Complex.log h * (p : ℝ)))

lemma differentiableAt_zvar (t : ℝ) {h : ℂ} (hh : h ∈ Complex.slitPlane) : DifferentiableAt ℂ (zvar p t) h :=
  ((((Complex.differentiableAt_log hh).mul_const _).fun_neg).cexp).const_mul _

/-- The magnetization is analytic for `Re h > 0`. -/
lemma differentiableOn_Mfun (hp : 0 < p) (hp1 : p < 1) (hθ₁ : θ₁ ∈ rhp) (t : ℝ)
    (hz : ∀ h : ℂ, 0 < h.re → zvar p t h ∉ cuts p ∧ thet p (zvar p t h) ≠ θ₁ ∧ thet p (zvar p t h) ≠ conj θ₁) :
    DifferentiableOn ℂ (Mfun β p η θ₁ t) {h : ℂ | 0 < h.re} := by
  intro h hh
  obtain ⟨h1, h2, h3⟩ := hz h hh
  have hs : h ∈ Complex.slitPlane := Or.inl hh
  have h4 : DifferentiableAt ℂ (thet p) (zvar p t h) :=
    (differentiableOn_thet hp hp1).differentiableAt ((isOpen_compl_cuts hp hp1).mem_nhds h1)
  have h5 : DifferentiableAt ℂ (Afun β p η θ₁) (thet p (zvar p t h)) :=
    differentiableAt_Afun hp hp1 hθ₁ (thet_mem hp hp1 h1).1 h2 h3
  have h6 : DifferentiableAt ℂ (fun h => Afun β p η θ₁ (thet p (zvar p t h))) h :=
    DifferentiableAt.comp (g := Afun β p η θ₁) h h5 (DifferentiableAt.comp (g := thet p) h h4 (differentiableAt_zvar t hs))
  have h7 : DifferentiableAt ℂ (fun h : ℂ => Complex.exp (Complex.log h * ((β * p : ℝ) : ℂ))) h :=
    ((Complex.differentiableAt_log hs).mul_const _).cexp
  exact (h7.fun_mul h6).differentiableWithinAt

/-- For real `h` with `0 < h < xe` the solution `θ` is real. -/
lemma Tht_real (hp : 0 < p) (hp1 : p < 1) {x : ℝ} (hx : 0 < x) (hxe : x < xe0 p) :
    ∃ s : ℝ, 0 < s ∧ s < thc p ∧ Tht p x = s ∧ x = s * (1 - s ^ 2) ^ (-(1 / p)) := by
  have hb : (x : ℂ) ∈ ball (0 : ℂ) (xe0 p) := by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; exact hxe
  obtain ⟨h1, h2⟩ := Tht_mem hp hp1 hb
  have h3 : hmap p (conj (Tht p x)) = conj (hmap p (Tht p x)) := by
    have h4 : (1 - Tht p x ^ 2).arg ≠ Real.pi :=
      (Complex.mem_slitPlane_iff_arg.1 (one_sub_slit ((mem_ball_zero_iff.1 h1).trans (thc_lt_one hp hp1)))).1
    have h5 : 1 - (conj (Tht p x)) ^ 2 = conj (1 - Tht p x ^ 2) := by rw [map_sub, map_one, map_pow]
    rw [hmap, hmap, h5, Complex.log_conj _ h4, map_mul, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal]
  have h4 : Tht p x = conj (Tht p x) := by
    refine Tht_eq hp hp1 hb ?_ ?_
    · rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.1 h1
    · rw [h3, h2, Complex.conj_ofReal]
  obtain ⟨s, hs⟩ := Complex.conj_eq_iff_real.1 h4.symm
  have hre := Tht_re_pos hp hp1 hb (by rw [Complex.ofReal_re]; exact hx)
  rw [hs, Complex.ofReal_re] at hre
  have hsc : s < thc p := by
    have := mem_ball_zero_iff.1 h1
    rwa [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre] at this
  refine ⟨s, hre, hsc, hs, ?_⟩
  rw [hs, hmap_real (by rw [abs_of_pos hre]; exact hsc.trans (thc_lt_one hp hp1))] at h2
  exact (Complex.ofReal_injective h2).symm

lemma log_field {s x : ℝ} (hs : 0 < s) (hs1 : s < 1) (hx : x = s * (1 - s ^ 2) ^ (-(1 / p))) :
    0 < x ∧ Real.log x = Real.log s - 1 / p * Real.log (1 - s ^ 2) := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have h2 : 0 < (1 - s ^ 2) ^ (-(1 / p)) := Real.rpow_pos_of_pos h1 _
  refine ⟨by rw [hx]; positivity, ?_⟩
  rw [hx, Real.log_mul hs.ne' h2.ne', Real.log_rpow h1]; ring

/-- For real `h` the two descriptions by `θ` agree. -/
lemma thet_zvar_real (hp : 0 < p) (hp1 : p < 1) {s x : ℝ} (hs : 0 < s) (hs1 : s < 1) (hx : x = s * (1 - s ^ 2) ^ (-(1 / p))) :
    thet p (zvar p 1 x) = s := by
  obtain ⟨hx0, hlog⟩ := log_field hs hs1 hx
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have h2 : zvar p 1 x = zmap p s := by
    rw [zvar, zmap, Complex.ofReal_one, one_mul, ← Complex.ofReal_log hx0.le, ← Complex.ofReal_log hs.le, hlog,
      show (1 : ℂ) - (s : ℂ) ^ 2 = ((1 - s ^ 2 : ℝ) : ℂ) by push_cast; ring]
    nth_rw 2 [← Real.exp_log h1]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  rw [h2]
  exact thet_zmap hp hp1 (show 0 < ((s : ℝ) : ℂ).re by rw [Complex.ofReal_re]; exact hs)

/-- The function of `h` in the disc `|h| < xe`. -/
noncomputable def Gball (β p η : ℝ) (θ₁ h : ℂ) : ℂ := mfun β p η θ₁ (Tht p h)

variable (hz : ∀ h : ℂ, 0 < h.re → zvar p 1 h ∉ cuts p ∧ thet p (zvar p 1 h) ≠ θ₁ ∧ thet p (zvar p 1 h) ≠ conj θ₁)
include hz

/-- The two descriptions by `θ` agree for `Re h > 0`, `|h| < xe`. -/
lemma Tht_eq_thet (hp : 0 < p) (hp1 : p < 1) {h : ℂ} (hh : 0 < h.re) (hh' : h ∈ ball (0 : ℂ) (xe0 p)) : Tht p h = thet p (zvar p 1 h) := by
  have hx := xe0_pos hp hp1
  set U : Set ℂ := {h : ℂ | 0 < h.re} ∩ ball 0 (xe0 p) with hU
  have hUo : IsOpen U := isOpen_halfPlane.inter isOpen_ball
  have hUc : IsPreconnected U := ((convex_halfSpace_re_gt 0).inter (convex_ball _ _)).isPreconnected
  have h1 : DifferentiableOn ℂ (Tht p) U := (differentiableOn_Tht hp hp1).mono inter_subset_right
  have h2 : DifferentiableOn ℂ (fun h => thet p (zvar p 1 h)) U := fun h hh => by
    have h3 : DifferentiableAt ℂ (thet p) (zvar p 1 h) :=
      (differentiableOn_thet hp hp1).differentiableAt ((isOpen_compl_cuts hp hp1).mem_nhds (hz h hh.1).1)
    exact (DifferentiableAt.comp (g := thet p) h h3 (differentiableAt_zvar 1 (Or.inl hh.1))).differentiableWithinAt
  have h0 : ((xe0 p / 2 : ℝ) : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩
    · change 0 < (((xe0 p / 2 : ℝ) : ℂ)).re; rw [Complex.ofReal_re]; positivity
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  refine eqOn_of_real hUo hUc h1 h2 h0 ?_ ⟨hh, hh'⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show xe0 p / 2 < xe0 p by linarith))] with x hx1 hx2
  have hx1' : xe0 p / 2 < x := hx1
  obtain ⟨s, hs0, hsc, hs, hsx⟩ := Tht_real hp hp1 (show 0 < x by linarith) hx2
  rw [hs, thet_zvar_real hp hp1 hs0 (hsc.trans (thc_lt_one hp hp1)) hsx]

/-- `θ(h)` never meets the poles of `ω`. -/
lemma Tht_sq_ne (hp : 0 < p) (hp1 : p < 1) (hθ₁ : θ₁ ∈ rhp) {h : ℂ} (hh : h ∈ ball (0 : ℂ) (xe0 p)) :
    Tht p h ^ 2 - θ₁ ^ 2 ≠ 0 ∧ Tht p h ^ 2 - conj θ₁ ^ 2 ≠ 0 := by
  have hθ₁' : 0 < θ₁.re := hθ₁
  have key : ∀ h : ℂ, 0 < h.re → h ∈ ball (0 : ℂ) (xe0 p) → Tht p h ^ 2 - θ₁ ^ 2 ≠ 0 ∧ Tht p h ^ 2 - conj θ₁ ^ 2 ≠ 0 := fun h h1 h2 => by
    have h3 := Tht_eq_thet hz hp hp1 h1 h2
    obtain ⟨h4, h5, h6⟩ := hz h h1
    rw [h3]
    exact ⟨sq_sub_ne (thet_mem hp hp1 h4).1 hθ₁ h5, sq_sub_ne (thet_mem hp hp1 h4).1 (conj_mem_rhp hθ₁) h6⟩
  rcases lt_trichotomy h.re 0 with h1 | h1 | h1
  · have h2 : -h ∈ ball (0 : ℂ) (xe0 p) := by rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
    have h3 := key (-h) (by rw [Complex.neg_re]; linarith) h2
    rwa [Tht_neg hp hp1 hh, neg_sq] at h3
  · -- imaginary field: `θ` is imaginary
    obtain ⟨h2, h3⟩ := Tht_mem hp hp1 hh
    have h4 : h = -conj h := by
      apply Complex.ext
      · rw [Complex.neg_re, Complex.conj_re, h1, neg_zero]
      · rw [Complex.neg_im, Complex.conj_im, neg_neg]
    have h5 : hmap p (-conj (Tht p h)) = -conj (hmap p (Tht p h)) := by
      have h6 : (1 - Tht p h ^ 2).arg ≠ Real.pi :=
        (Complex.mem_slitPlane_iff_arg.1 (one_sub_slit ((mem_ball_zero_iff.1 h2).trans (thc_lt_one hp hp1)))).1
      have h7 : 1 - (conj (Tht p h)) ^ 2 = conj (1 - Tht p h ^ 2) := by rw [map_sub, map_one, map_pow]
      rw [hmap_neg, hmap, hmap, h7, Complex.log_conj _ h6, map_mul, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal]
    have h6 : Tht p h = -conj (Tht p h) := by
      refine Tht_eq hp hp1 hh ?_ ?_
      · rw [mem_ball_zero_iff, norm_neg, Complex.norm_conj]; exact mem_ball_zero_iff.1 h2
      · rw [h5, h3, ← h4]
    have h7 : (Tht p h).re = 0 := by
      have h8 := congrArg Complex.re h6
      rw [Complex.neg_re, Complex.conj_re] at h8; linarith
    have h8 : ∀ b : ℂ, 0 < b.re → Tht p h ^ 2 - b ^ 2 ≠ 0 := fun b hb h9 => by
      have h10 : (Tht p h - b) * (Tht p h + b) = 0 := by linear_combination h9
      rcases mul_eq_zero.1 h10 with h11 | h11
      · have h12 := congrArg Complex.re h11
        rw [Complex.sub_re, h7, Complex.zero_re] at h12; linarith
      · have h12 := congrArg Complex.re h11
        rw [Complex.add_re, h7, Complex.zero_re] at h12; linarith
    exact ⟨h8 θ₁ hθ₁', h8 _ (by rw [Complex.conj_re]; exact hθ₁')⟩
  · exact key h h1 hh

lemma differentiableOn_Gball (hp : 0 < p) (hp1 : p < 1) (hθ₁ : θ₁ ∈ rhp) : DifferentiableOn ℂ (Gball β p η θ₁) (ball 0 (xe0 p)) := by
  intro h hh
  obtain ⟨h1, h2⟩ := Tht_sq_ne hz hp hp1 hθ₁ hh
  have h3 := differentiableAt_mfun (β := β) (η := η) hp hp1 (Tht_mem hp hp1 hh).1 h1 h2
  have h4 := (differentiableOn_Tht hp hp1).differentiableAt (isOpen_ball.mem_nhds hh)
  exact (DifferentiableAt.comp (g := mfun β p η θ₁) h h3 h4).differentiableWithinAt

omit hz in
lemma Gball_neg (hp : 0 < p) (hp1 : p < 1) {h : ℂ} (hh : h ∈ ball (0 : ℂ) (xe0 p)) : Gball β p η θ₁ (-h) = -Gball β p η θ₁ h := by
  rw [Gball, Gball, Tht_neg hp hp1 hh, mfun_neg]

/-- In the common part of their domains the two functions agree. -/
lemma Gball_eq_Mfun (hp : 0 < p) (hp1 : p < 1) (hθ₁ : θ₁ ∈ rhp) {h : ℂ} (hh : 0 < h.re) (hh' : h ∈ ball (0 : ℂ) (xe0 p)) :
    Gball β p η θ₁ h = Mfun β p η θ₁ 1 h := by
  have hx := xe0_pos hp hp1
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set U : Set ℂ := {h : ℂ | 0 < h.re} ∩ ball 0 (xe0 p) with hU
  have hUo : IsOpen U := isOpen_halfPlane.inter isOpen_ball
  have hUc : IsPreconnected U := ((convex_halfSpace_re_gt 0).inter (convex_ball _ _)).isPreconnected
  have h1 : DifferentiableOn ℂ (Gball β p η θ₁) U := (differentiableOn_Gball hz hp hp1 hθ₁).mono inter_subset_right
  have h2 : DifferentiableOn ℂ (Mfun β p η θ₁ 1) U := (differentiableOn_Mfun hp hp1 hθ₁ 1 hz).mono inter_subset_left
  have h0 : ((xe0 p / 2 : ℝ) : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩
    · change 0 < (((xe0 p / 2 : ℝ) : ℂ)).re; rw [Complex.ofReal_re]; positivity
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  refine eqOn_of_real hUo hUc h1 h2 h0 ?_ ⟨hh, hh'⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show xe0 p / 2 < xe0 p by linarith))] with x hx1 hx2
  have hx1' : xe0 p / 2 < x := hx1
  have hx0 : 0 < x := by linarith
  obtain ⟨s, hs0, hsc, hs, hsx⟩ := Tht_real hp hp1 hx0 hx2
  have hs1 := hsc.trans (thc_lt_one hp hp1)
  obtain ⟨-, hlog⟩ := log_field hs0 hs1 hsx
  have h3 : 0 < 1 - s ^ 2 := by nlinarith
  have h4 := thet_zvar_real hp hp1 hs0 hs1 hsx
  have h5 : Mfun β p η θ₁ 1 x = Complex.exp (Complex.log (x : ℂ) * ((β * p : ℝ) : ℂ)) * Afun β p η θ₁ (thet p (zvar p 1 x)) := rfl
  rw [Gball, hs, h5, h4, mfun, Afun, ← Complex.ofReal_log hx0.le, ← Complex.ofReal_log hs0.le, hlog]
  have h6 : Complex.exp (((Real.log s - 1 / p * Real.log (1 - s ^ 2) : ℝ) : ℂ) * ((β * p : ℝ) : ℂ)) *
      Complex.exp (((Real.log s : ℝ) : ℂ) * ((1 - β * p : ℝ) : ℂ)) = (s : ℂ) * Complex.exp (-(Complex.log (1 - (s : ℂ) ^ 2) * (β : ℂ))) := by
    have hs' : Complex.exp ((Real.log s : ℝ) : ℂ) = s := by rw [← Complex.ofReal_exp, Real.exp_log hs0]
    have h7 : ((Real.log s - 1 / p * Real.log (1 - s ^ 2) : ℝ) : ℂ) * ((β * p : ℝ) : ℂ) + ((Real.log s : ℝ) : ℂ) * ((1 - β * p : ℝ) : ℂ) =
        ((Real.log s : ℝ) : ℂ) + -(((Real.log (1 - s ^ 2) : ℝ) : ℂ) * (β : ℂ)) := by push_cast; field_simp; ring
    rw [show (1 : ℂ) - (s : ℂ) ^ 2 = ((1 - s ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log h3.le, ← Complex.exp_add, h7,
      Complex.exp_add, hs']
  rw [← h6]; ring

end Edge


/-! ### The edges are singular points -/

section Singular

variable {p β : ℝ} {θ₁ : ℂ}

/-- The imaginary field as a function of the imaginary `θ`: `h = i Y(τ)`, `Y(τ) = τ (1 + τ²)^(-Δ)`. -/
noncomputable def Yf (p τ : ℝ) : ℝ := τ * (1 + τ ^ 2) ^ (-(1 / p))

lemma hasDerivAt_Yf (p τ : ℝ) : HasDerivAt (Yf p) ((1 + τ ^ 2) ^ (-(1 / p) - 1) * (1 - (2 / p - 1) * τ ^ 2)) τ := by
  have h1 : 0 < 1 + τ ^ 2 := by positivity
  have h2 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) (2 * τ) τ := by
    have := (hasDerivAt_pow 2 τ).const_add 1; simpa using this
  have h3 := (hasDerivAt_id τ).mul (h2.rpow_const (p := -(1 / p)) (Or.inl h1.ne'))
  refine h3.congr_deriv ?_
  have h4 : (1 + τ ^ 2) ^ (-(1 / p)) = (1 + τ ^ 2) ^ (-(1 / p) - 1) * (1 + τ ^ 2) := by
    rw [Real.rpow_sub h1, Real.rpow_one]; field_simp
  simp only [id_eq]
  rw [h4]; ring

lemma quad_thc (hp : 0 < p) (hp1 : p < 1) : (2 / p - 1) * thc p ^ 2 = 1 := by
  rw [thc_sq hp hp1]; have : (2 : ℝ) - p ≠ 0 := by linarith
  field_simp

lemma Yf_lt (hp : 0 < p) (hp1 : p < 1) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < thc p) : 0 < Yf p τ ∧ Yf p τ < xe0 p := by
  have h2 : StrictMonoOn (Yf p) (Icc 0 (thc p)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun τ _ => (hasDerivAt_Yf p τ).continuousAt.continuousWithinAt) fun τ hτ => ?_
    rw [interior_Icc] at hτ
    rw [(hasDerivAt_Yf p τ).deriv]
    have h3 : 0 < 1 + τ ^ 2 := by positivity
    have h4 : 0 < 2 / p - 1 := by rw [sub_pos, lt_div_iff₀ hp]; linarith
    have h5 : τ ^ 2 < thc p ^ 2 := pow_lt_pow_left₀ hτ.2 hτ.1.le two_ne_zero
    have h6 := mul_lt_mul_of_pos_left h5 h4
    rw [quad_thc hp hp1] at h6
    exact mul_pos (Real.rpow_pos_of_pos h3 _) (by linarith)
  have hc := thc_pos hp hp1
  exact ⟨mul_pos h0 (Real.rpow_pos_of_pos (by positivity) _), h2 ⟨h0.le, h1.le⟩ ⟨hc.le, le_rfl⟩ h1⟩

/-- For imaginary fields below the edge `θ` is imaginary. -/
lemma Tht_mul_I (hp : 0 < p) (hp1 : p < 1) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < thc p) :
    ((Yf p τ : ℝ) : ℂ) * Complex.I ∈ ball (0 : ℂ) (xe0 p) ∧ Tht p (((Yf p τ : ℝ) : ℂ) * Complex.I) = (τ : ℂ) * Complex.I := by
  obtain ⟨h2, h3⟩ := Yf_lt hp hp1 h0 h1
  have h4 : ((Yf p τ : ℝ) : ℂ) * Complex.I ∈ ball (0 : ℂ) (xe0 p) := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]; exact h3
  refine ⟨h4, Tht_eq hp hp1 h4 ?_ (hmap_mul_I τ)⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1

/-- The regular part of the magnetization on the imaginary axis. -/
noncomputable def Kf (β η : ℝ) (θ₁ : ℂ) (τ : ℝ) : ℂ :=
  ((τ * (1 + τ ^ 2) ^ (-β) : ℝ) : ℂ) * Complex.I * (1 + η * omg θ₁ ((τ : ℂ) * Complex.I))

lemma mfun_mul_I (hp : 0 < p) (hp1 : p < 1) (η : ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < thc p) : mfun β p η θ₁ ((τ : ℂ) * Complex.I) =
    Kf β η θ₁ τ * (((1 - (thc p ^ 2)⁻¹ * τ ^ 2) ^ (β - 1 / 2) : ℝ) : ℂ) := by
  have hc := thc_pos hp hp1
  have h2 : 0 < 1 + τ ^ 2 := by positivity
  have h3 : 0 < 1 - (thc p ^ 2)⁻¹ * τ ^ 2 := by
    rw [sub_pos, inv_mul_lt_iff₀ (by positivity), mul_one]; gcongr
  have h4 : (1 : ℂ) - ((τ : ℂ) * Complex.I) ^ 2 = ((1 + τ ^ 2 : ℝ) : ℂ) := by push_cast; linear_combination -(τ : ℂ) ^ 2 * Complex.I_sq
  have h5 : (1 : ℂ) + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * ((τ : ℂ) * Complex.I) ^ 2 = ((1 - (thc p ^ 2)⁻¹ * τ ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination ((thc p : ℂ) ^ 2)⁻¹ * (τ : ℂ) ^ 2 * Complex.I_sq
  rw [mfun, Kf, h4, h5, ← Complex.ofReal_log h2.le, ← Complex.ofReal_log h3.le, Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h3]
  have h6 : Complex.exp (-(((Real.log (1 + τ ^ 2) : ℝ) : ℂ) * (β : ℂ))) = ((Real.exp (Real.log (1 + τ ^ 2) * -β) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have h7 : Complex.exp (((Real.log (1 - (thc p ^ 2)⁻¹ * τ ^ 2) : ℝ) : ℂ) * ((β - 1 / 2 : ℝ) : ℂ)) =
      ((Real.exp (Real.log (1 - (thc p ^ 2)⁻¹ * τ ^ 2) * (β - 1 / 2)) : ℝ) : ℂ) := by rw [Complex.ofReal_exp, Complex.ofReal_mul]
  rw [h6, h7]; push_cast; ring

lemma hasDerivAt_along_zero {G : ℂ → ℂ} {y : ℝ → ℂ} {c : ℝ} (hy : HasDerivAt y 0 c) (hG : AnalyticAt ℂ G (y c)) :
    HasDerivAt (fun τ => G (y τ)) 0 c := by
  have h1 : HasDerivAt (G ∘ y) (deriv G (y c) * 0) c := hG.differentiableAt.hasDerivAt.comp c hy
  rwa [mul_zero] at h1

lemma hasDerivAt_pow_factor (β τ : ℝ) :
    HasDerivAt (fun τ : ℝ => τ * (1 + τ ^ 2) ^ (-β)) ((1 + τ ^ 2) ^ (-β - 1) * (1 + (1 - 2 * β) * τ ^ 2)) τ := by
  have h1 : 0 < 1 + τ ^ 2 := by positivity
  have h2 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) (2 * τ) τ := by
    have := (hasDerivAt_pow 2 τ).const_add 1; simpa using this
  have h3 := (hasDerivAt_id τ).mul (h2.rpow_const (p := -β) (Or.inl h1.ne'))
  refine h3.congr_deriv ?_
  have h4 : (1 + τ ^ 2) ^ (-β) = (1 + τ ^ 2) ^ (-β - 1) * (1 + τ ^ 2) := by
    rw [Real.rpow_sub h1, Real.rpow_one]; field_simp
  simp only [id_eq]
  rw [h4]; ring

lemma continuousAt_zero_factor (hβ : β < 1 / 2) (c : ℝ) :
    ContinuousAt (fun τ : ℝ => (((1 - (c ^ 2)⁻¹ * τ ^ 2) ^ (1 / 2 - β) : ℝ) : ℂ)) c := by
  have h1 : Continuous fun τ : ℝ => 1 - (c ^ 2)⁻¹ * τ ^ 2 := by fun_prop
  have h2 : Continuous fun τ : ℝ => (1 - (c ^ 2)⁻¹ * τ ^ 2) ^ (1 / 2 - β) := h1.rpow_const fun _ => Or.inr (by linarith)
  exact (Complex.continuous_ofReal.comp h2).continuousAt

/-- **The edge is singular** if the additional pole is weak: no function that is analytic at `i xe` has the values of the magnetization at the
imaginary fields below the edge. -/
theorem edge_singular (hp : 0 < p) (hp1 : p < 1) (hβ' : β ≤ 1 / 2) (hθ₁ : θ₁ ∈ rhp) : ∃ η₁ > 0, ∀ η : ℝ, |η| ≤ η₁ →
    ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G ((xe0 p : ℂ) * Complex.I) ∧
      ∀ᶠ τ : ℝ in 𝓝[<] (thc p), G (((Yf p τ : ℝ) : ℂ) * Complex.I) = mfun β p η θ₁ ((τ : ℂ) * Complex.I) := by
  have hc := thc_pos hp hp1
  have hθ₁' : 0 < θ₁.re := hθ₁
  set c := thc p with hcdef
  -- the factor `ω` on the imaginary axis is smooth
  have hW0 : ∀ b : ℂ, 0 < b.re → ((c : ℂ) * Complex.I) ^ 2 - b ^ 2 ≠ 0 := fun b hb h9 => by
    have h10 : ((c : ℂ) * Complex.I - b) * ((c : ℂ) * Complex.I + b) = 0 := by linear_combination h9
    have h11 : ((c : ℂ) * Complex.I).re = 0 := by rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
    rcases mul_eq_zero.1 h10 with h12 | h12
    · have h13 := congrArg Complex.re h12
      rw [Complex.sub_re, h11, Complex.zero_re] at h13; linarith
    · have h13 := congrArg Complex.re h12
      rw [Complex.add_re, h11, Complex.zero_re] at h13; linarith
  have hWd : DifferentiableAt ℂ (omg θ₁) ((c : ℂ) * Complex.I) :=
    differentiableAt_omg (hW0 θ₁ hθ₁') (hW0 _ (by rw [Complex.conj_re]; exact hθ₁'))
  set W' : ℂ := deriv (omg θ₁) ((c : ℂ) * Complex.I) * Complex.I with hW'
  have hWr : HasDerivAt (fun τ : ℝ => omg θ₁ ((τ : ℂ) * Complex.I)) W' c := by
    have h1 : HasDerivAt (fun z : ℂ => z * Complex.I) Complex.I (c : ℂ) := by simpa using (hasDerivAt_id (c : ℂ)).mul_const Complex.I
    exact (HasDerivAt.comp (h₂ := omg θ₁) (c : ℂ) hWd.hasDerivAt h1).comp_ofReal
  set W : ℂ := omg θ₁ ((c : ℂ) * Complex.I) with hW
  have h1c : 0 < 1 + c ^ 2 := by positivity
  -- the smallness condition
  set a : ℝ := (1 + c ^ 2) ^ (-(1 / 2 : ℝ) - 1) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos h1c _
  set b : ℝ := c * (1 + c ^ 2) ^ (-(1 / 2 : ℝ)) with hb
  have hb0 : 0 < b := mul_pos hc (Real.rpow_pos_of_pos h1c _)
  have hB : 0 ≤ a * ‖W‖ + b * ‖W'‖ := by positivity
  refine ⟨min (1 / (2 * (‖W‖ + 1))) (a / (2 * (a * ‖W‖ + b * ‖W'‖ + 1))), by positivity, fun η hη => ?_⟩
  have hη1 : |η| * ‖W‖ < 1 := by
    have h2 := hη.trans (min_le_left _ _)
    calc |η| * ‖W‖ ≤ 1 / (2 * (‖W‖ + 1)) * ‖W‖ := by gcongr
      _ < 1 := by rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith [norm_nonneg W]
  have hη2 : |η| * (a * ‖W‖ + b * ‖W'‖) < a := by
    have h2 := hη.trans (min_le_right _ _)
    calc |η| * (a * ‖W‖ + b * ‖W'‖) ≤ a / (2 * (a * ‖W‖ + b * ‖W'‖ + 1)) * (a * ‖W‖ + b * ‖W'‖) := by gcongr
      _ < a := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  rintro ⟨G, hG, hGe⟩
  -- the values of `G` along the segment
  have hYc : Yf p c = xe0 p := rfl
  have hL : HasDerivAt (fun τ : ℝ => G (((Yf p τ : ℝ) : ℂ) * Complex.I)) 0 c := by
    have h2 : HasDerivAt (Yf p) 0 c := by
      have h3 := hasDerivAt_Yf p c
      rwa [hcdef, quad_thc hp hp1, sub_self, mul_zero] at h3
    have h3 : HasDerivAt (fun τ : ℝ => ((Yf p τ : ℝ) : ℂ) * Complex.I) (((0 : ℝ) : ℂ) * Complex.I) c := (h2.ofReal_comp).mul_const _
    rw [Complex.ofReal_zero, zero_mul] at h3
    exact hasDerivAt_along_zero h3 (by rw [hYc]; exact hG)
  have hlt : ∀ᶠ τ : ℝ in 𝓝[<] c, 0 < τ ∧ τ < c := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hc)] with τ h3 h4 using ⟨h4, h3⟩
  have hKc : ContinuousAt (Kf β η θ₁) c := by
    have h2 : ContinuousAt (fun τ : ℝ => (((τ * (1 + τ ^ 2) ^ (-β) : ℝ)) : ℂ)) c := (hasDerivAt_pow_factor β c).ofReal_comp.continuousAt
    exact (h2.mul continuousAt_const).mul (continuousAt_const.add (continuousAt_const.mul hWr.continuousAt))
  rcases hβ'.lt_or_eq with hβlt | hβeq
  · -- `β < 1/2`: the magnetization is infinite at the edge
    have hK0 : Kf β η θ₁ c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) fun h2 => ?_
      · exact_mod_cast (mul_pos hc (Real.rpow_pos_of_pos h1c _)).ne'
      · have h3 : (η : ℂ) * W = -1 := by rw [hW]; linear_combination h2
        have h4 := congrArg norm h3
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, norm_one] at h4
        linarith
    have hr : ContinuousAt (fun τ : ℝ => (((1 - (c ^ 2)⁻¹ * τ ^ 2) ^ (1 / 2 - β) : ℝ) : ℂ)) c := continuousAt_zero_factor hβlt c
    have hr0 : (((1 - (c ^ 2)⁻¹ * c ^ 2) ^ (1 / 2 - β) : ℝ) : ℂ) = 0 := by
      rw [inv_mul_cancel₀ (by positivity), sub_self, Real.zero_rpow (by linarith), Complex.ofReal_zero]
    have h2 : Tendsto (fun τ : ℝ => (((1 - (c ^ 2)⁻¹ * τ ^ 2) ^ (1 / 2 - β) : ℝ) : ℂ) * G (((Yf p τ : ℝ) : ℂ) * Complex.I)) (𝓝[<] c) (𝓝 0) := by
      have h3 := hr.tendsto.mul hL.continuousAt.tendsto
      beta_reduce at h3
      rw [hr0, zero_mul] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (Kf β η θ₁) (𝓝[<] c) (𝓝 (Kf β η θ₁ c)) := hKc.tendsto.mono_left nhdsWithin_le_nhds
    refine hK0 (tendsto_nhds_unique h3 (h2.congr' ?_))
    filter_upwards [hGe, hlt] with τ h4 h5
    have h6 : 0 < 1 - (c ^ 2)⁻¹ * τ ^ 2 := by
      rw [sub_pos, inv_mul_lt_iff₀ (by positivity), mul_one]; have := h5.1; have := h5.2; gcongr
    rw [h4, mfun_mul_I hp hp1 η h5.1 h5.2, mul_left_comm, ← Complex.ofReal_mul, ← Real.rpow_add h6,
      show 1 / 2 - β + (β - 1 / 2) = 0 by ring, Real.rpow_zero, Complex.ofReal_one, mul_one]
  · -- `β = 1/2`: the derivatives do not match
    have hKd : HasDerivAt (Kf β η θ₁) ((a : ℂ) * Complex.I * (1 + η * W) + (b : ℂ) * Complex.I * (η * W')) c := by
      have h2 : HasDerivAt (fun τ : ℝ => τ * (1 + τ ^ 2) ^ (-β)) a c := by
        refine (hasDerivAt_pow_factor β c).congr_deriv ?_
        rw [ha, hβeq]; norm_num
      have h5 : HasDerivAt (fun τ : ℝ => 1 + (η : ℂ) * omg θ₁ ((τ : ℂ) * Complex.I)) (η * W') c := (hWr.const_mul _).const_add _
      have h6 := (h2.ofReal_comp.mul_const Complex.I).mul h5
      refine h6.congr_deriv ?_
      rw [hb, hβeq]
    have hK' : (a : ℂ) * Complex.I * (1 + η * W) + (b : ℂ) * Complex.I * (η * W') ≠ 0 := fun h2 => by
      have h3 : (a : ℂ) = -(η * (a * W + b * W')) := by
        have h4 : Complex.I * ((a : ℂ) * (1 + η * W) + (b : ℂ) * (η * W')) = 0 := by rw [← h2]; ring
        rcases mul_eq_zero.1 h4 with h5 | h5
        · exact absurd h5 Complex.I_ne_zero
        · linear_combination h5
      have h4 := congrArg norm h3
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h4
      have h5 : ‖(a : ℂ) * W + b * W'‖ ≤ a * ‖W‖ + b * ‖W'‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha0, abs_of_pos hb0]
      have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg η)
      linarith
    have heq : (fun τ : ℝ => G (((Yf p τ : ℝ) : ℂ) * Complex.I)) =ᶠ[𝓝[<] c] Kf β η θ₁ := by
      filter_upwards [hGe, hlt] with τ h4 h5
      rw [h4, mfun_mul_I hp hp1 η h5.1 h5.2, hβeq, sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one]
    have heqc : G (((Yf p c : ℝ) : ℂ) * Complex.I) = Kf β η θ₁ c :=
      tendsto_nhds_unique (hL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hKc.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
    have h7 : HasDerivWithinAt (Kf β η θ₁) 0 (Iio c) c := hL.hasDerivWithinAt.congr_of_eventuallyEq heq.symm heqc.symm
    exact hK' ((uniqueDiffWithinAt_Iio c).eq_deriv _ hKd.hasDerivWithinAt h7)

end Singular


/-! ### The counterexample -/

section Counter

variable {β Δ : ℝ}

/-- The facts together with the oddness of `M(t,·)` for `t > 0` and with a function `F` of a complex variable that extends `f`. -/
structure OddFacts (β Δ xe : ℝ) (f : ℝ → ℝ) : Prop extends Facts β Δ xe f where
  /-- For `t > 0` the magnetization is odd in `h`. -/
  odd : ∀ t : ℝ, 0 < t → ∃ M : ℂ → ℂ, DifferentiableOn ℂ M ({h : ℂ | 0 < h.re} ∪ ball 0 (xe * t ^ Δ)) ∧
    (∀ h : ℝ, 0 < h → M h = ((h ^ (β / Δ) * f (t * h ^ (-1 / Δ)) : ℝ) : ℂ)) ∧ ∀ h ∈ ball (0 : ℂ) (xe * t ^ Δ), M (-h) = -M h

/-- A change of the unit of the field. -/
lemma OddFacts.scale {xe : ℝ} {f : ℝ → ℝ} (h : OddFacts β Δ xe f) {c : ℝ} (hc : 0 < c) :
    OddFacts β Δ (xe / c) fun x => c ^ (β / Δ) * f (c ^ (-1 / Δ) * x) := by
  have hval : ∀ (t : ℝ) (h : ℝ), 0 < h → (c * h) ^ (β / Δ) * f (t * (c * h) ^ (-1 / Δ)) =
      h ^ (β / Δ) * (c ^ (β / Δ) * f (c ^ (-1 / Δ) * (t * h ^ (-1 / Δ)))) := fun t h hh => by
    rw [Real.mul_rpow hc.le hh.le, Real.mul_rpow hc.le hh.le, show t * (c ^ (-1 / Δ) * h ^ (-1 / Δ)) = c ^ (-1 / Δ) * (t * h ^ (-1 / Δ)) by ring]
    ring
  have hre : ∀ h : ℂ, ((c : ℂ) * h).re = c * h.re := fun h => Complex.re_ofReal_mul _ _
  have hball : ∀ (t : ℝ) (h : ℂ), h ∈ ball (0 : ℂ) (xe / c * t ^ Δ) ↔ (c : ℂ) * h ∈ ball (0 : ℂ) (xe * t ^ Δ) := fun t h => by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, div_mul_eq_mul_div, lt_div_iff₀ hc,
      mul_comm]
  have hdom : ∀ (t : ℝ) (M : ℂ → ℂ), DifferentiableOn ℂ M ({h : ℂ | 0 < h.re} ∪ ball 0 (xe * t ^ Δ)) →
      DifferentiableOn ℂ (fun h => M (c * h)) ({h : ℂ | 0 < h.re} ∪ ball 0 (xe / c * t ^ Δ)) := fun t M hM => by
    refine hM.comp (differentiable_id.const_mul (c : ℂ)).differentiableOn ?_
    rintro h (hh | hh)
    · left; change 0 < ((c : ℂ) * h).re; rw [hre]; exact mul_pos hc hh
    · right; exact (hball t h).1 hh
  refine { lee_yang := fun t => ?_, isotherm := ?_, edges := fun t ht => ?_, odd := fun t ht => ?_ }
  · obtain ⟨M, h1, h2, h3⟩ := h.lee_yang t
    refine ⟨fun h => M (c * h), ?_, fun h hh => h2 _ (by rw [hre]; exact mul_pos hc hh), fun h hh => ?_⟩
    · refine h1.comp (differentiable_id.const_mul (c : ℂ)).differentiableOn fun h hh => ?_
      change 0 < ((c : ℂ) * h).re; rw [hre]; exact mul_pos hc hh
    · beta_reduce
      rw [← Complex.ofReal_mul, h3 _ (mul_pos hc hh), hval t h hh]
  · obtain ⟨F, h1, h2⟩ := h.isotherm
    refine ⟨fun z => ((c ^ (β / Δ) : ℝ) : ℂ) * F (((c ^ (-1 / Δ) : ℝ) : ℂ) * z), ?_, ?_⟩
    · refine analyticAt_const.mul (AnalyticAt.comp (g := F) (f := fun z => ((c ^ (-1 / Δ) : ℝ) : ℂ) * z) ?_ (analyticAt_const.mul analyticAt_id))
      rw [mul_zero]; exact h1
    · have h3 : Tendsto (fun x : ℝ => c ^ (-1 / Δ) * x) (𝓝 0) (𝓝 0) := by
        have h4 : Continuous fun x : ℝ => c ^ (-1 / Δ) * x := by fun_prop
        have h5 := h4.tendsto 0; rwa [mul_zero] at h5
      filter_upwards [h3.eventually h2] with x hx
      rw [← Complex.ofReal_mul, hx]; push_cast; rfl
  · obtain ⟨M, h1, h2, h3⟩ := h.edges t ht
    refine ⟨fun h => M (c * h), hdom t M h1, fun h hh => ?_, fun s hs => ?_⟩
    · beta_reduce
      rw [← Complex.ofReal_mul, h2 _ (mul_pos hc hh), hval t h hh]
    · rintro ⟨G, hG, hGe⟩
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have hp : ((c⁻¹ : ℝ) : ℂ) * (((c * s : ℝ) : ℂ) * Complex.I) = (s : ℂ) * Complex.I := by push_cast; field_simp
      refine h3 (c * s) (by rw [abs_mul, abs_of_pos hc, hs]; field_simp) ⟨fun h => G (((c⁻¹ : ℝ) : ℂ) * h), ?_, ?_⟩
      · refine AnalyticAt.comp (g := G) (f := fun h => ((c⁻¹ : ℝ) : ℂ) * h) ?_ (analyticAt_const.mul analyticAt_id)
        rw [hp]; exact hG
      · have h4 : Tendsto (fun h : ℂ => ((c⁻¹ : ℝ) : ℂ) * h) (𝓝[{h : ℂ | 0 < h.re}] (((c * s : ℝ) : ℂ) * Complex.I))
            (𝓝[{h : ℂ | 0 < h.re}] ((s : ℂ) * Complex.I)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h5 : Continuous fun h : ℂ => ((c⁻¹ : ℝ) : ℂ) * h := by fun_prop
            have h6 := h5.tendsto (((c * s : ℝ) : ℂ) * Complex.I)
            rw [hp] at h6
            exact h6.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with h hh
            have hh' : 0 < h.re := hh
            rw [Complex.re_ofReal_mul]; exact mul_pos (inv_pos.2 hc) hh'
        filter_upwards [h4.eventually hGe] with h hh
        rw [hh]; congr 1; push_cast; field_simp
  · obtain ⟨M, h1, h2, h3⟩ := h.odd t ht
    refine ⟨fun h => M (c * h), hdom t M h1, fun h hh => ?_, fun h hh => ?_⟩
    · beta_reduce
      rw [← Complex.ofReal_mul, h2 _ (mul_pos hc hh), hval t h hh]
    · beta_reduce
      rw [mul_neg]; exact h3 _ ((hball t h).1 hh)

/-- The angle of the wedges. -/
lemma wedge_angle (hΔ : 0 < Δ) : Real.pi / (2 * Δ) = 1 / Δ * (Real.pi / 2) := by field_simp

/-- The variable `z = t h^(-1/Δ)` lies in the closed wedges for `Re h > 0` and real `t`. -/
lemma zvar_mem (hΔ : 1 < Δ) (t : ℝ) {h : ℂ} (hh : 0 < h.re) :
    (zvar (1 / Δ) t h ∈ closure (wedgeP Δ) ∨ zvar (1 / Δ) t h ∈ closure (wedgeM Δ)) ∧ zvar (1 / Δ) t h ∉ cuts (1 / Δ) := by
  have hpi := Real.pi_pos
  have hΔ0 : 0 < Δ := by linarith
  have hp : 0 < 1 / Δ := by positivity
  have hp1 : 1 / Δ < 1 := (div_lt_one hΔ0).2 hΔ
  set e : ℂ := Complex.exp (-(Complex.log h * ((1 / Δ : ℝ) : ℂ))) with he
  have hχ := arg_bounds (show h ∈ rhp from hh)
  have him : (-(Complex.log h * ((1 / Δ : ℝ) : ℂ))).im = -(h.arg * (1 / Δ)) := by
    rw [Complex.neg_im, Complex.im_mul_ofReal, Complex.log_im]
  have hearg : e.arg = -(h.arg * (1 / Δ)) := by
    rw [← Complex.log_im, he, Complex.log_exp, him]
    · rw [him]; nlinarith
    · rw [him]; nlinarith
  have heabs : |e.arg| < 1 / Δ * (Real.pi / 2) := by
    rw [hearg, abs_neg, abs_mul, abs_of_pos hp, mul_comm]
    exact mul_lt_mul_of_pos_left (abs_lt.2 hχ) hp
  have hew : ∀ s : ℝ, 0 < s → (s : ℂ) * e ∈ wedgeP Δ := fun s hs => by
    refine ⟨mul_ne_zero (by exact_mod_cast hs.ne') (Complex.exp_ne_zero _), ?_⟩
    rw [Complex.arg_real_mul _ hs, wedge_angle hΔ0]; exact heabs
  have hz : zvar (1 / Δ) t h = (t : ℂ) * e := rfl
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h1 : -((t : ℂ) * e) = ((-t : ℝ) : ℂ) * e := by push_cast; ring
    have h2 : (t : ℂ) * e ∈ wedgeM Δ := by change -((t : ℂ) * e) ∈ wedgeP Δ; rw [h1]; exact hew _ (by linarith)
    refine ⟨Or.inr (subset_closure (by rw [hz]; exact h2)), fun hcut => ?_⟩
    rw [hz] at hcut
    have h3 : 0 < (-((t : ℂ) * e)).re := wedgeP_subset hΔ.le h2
    rw [Complex.neg_re] at h3
    have h4 : |((t : ℂ) * e).arg| < Real.pi / 2 := by rw [hcut.1]; nlinarith
    rcases Complex.abs_arg_lt_pi_div_two_iff.1 h4 with h5 | h5
    · linarith
    · rw [h5, Complex.zero_re] at h3; linarith
  · have h1 : zvar (1 / Δ) t h = 0 := by rw [hz, ht, Complex.ofReal_zero, zero_mul]
    rw [h1]
    refine ⟨Or.inl ?_, zero_notMem_cuts hp⟩
    have h2 : Tendsto (fun s : ℝ => (s : ℂ) * e) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun s : ℝ => (s : ℂ) * e := by fun_prop
      have h4 := h3.tendsto 0
      rw [Complex.ofReal_zero, zero_mul] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with s hs using hew s hs)
  · refine ⟨Or.inl (subset_closure (by rw [hz]; exact hew t ht)), fun hcut => ?_⟩
    rw [hz] at hcut
    have h1 := hcut.1
    rw [Complex.arg_real_mul _ ht] at h1; linarith

lemma conj_mem_wedgeP (hΔ : 1 ≤ Δ) {z : ℂ} (hz : z ∈ wedgeP Δ) : conj z ∈ wedgeP Δ := by
  have h1 : z.arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.1 (Or.inl (wedgeP_subset hΔ hz))).1
  refine ⟨(map_ne_zero _).2 hz.1, ?_⟩
  rw [Complex.arg_conj]; simp only [h1, ite_false, abs_neg]; exact hz.2

lemma conj_mem_closure (hΔ : 1 ≤ Δ) {z : ℂ} (hz : z ∈ closure (wedgeP Δ) ∨ z ∈ closure (wedgeM Δ)) :
    conj z ∈ closure (wedgeP Δ) ∨ conj z ∈ closure (wedgeM Δ) := by
  rcases hz with h | h
  · exact Or.inl (map_mem_closure Complex.continuous_conj h fun w hw => conj_mem_wedgeP hΔ hw)
  · refine Or.inr (map_mem_closure Complex.continuous_conj h fun w hw => ?_)
    change -conj w ∈ wedgeP Δ
    rw [← map_neg]; exact conj_mem_wedgeP hΔ hw

/-- The points of the closed wedges keep a distance from the pole, in the variable `θ`. -/
lemma exists_dist (hΔ : 1 < Δ) {z₁ : ℂ} (hz₁ : z₁ ∉ closure (wedgeP Δ)) (hz₁' : z₁ ∉ closure (wedgeM Δ)) (hcut : z₁ ∉ cuts (1 / Δ)) :
    ∃ r > 0, r ≤ (thet (1 / Δ) z₁).re ∧ ∀ z ∉ cuts (1 / Δ), (z ∈ closure (wedgeP Δ) ∨ z ∈ closure (wedgeM Δ)) →
      r ≤ ‖thet (1 / Δ) z - thet (1 / Δ) z₁‖ ∧ r ≤ ‖thet (1 / Δ) z - conj (thet (1 / Δ) z₁)‖ := by
  have hΔ0 : 0 < Δ := by linarith
  have hp : 0 < 1 / Δ := by positivity
  have hp1 : 1 / Δ < 1 := (div_lt_one hΔ0).2 hΔ
  obtain ⟨h1, h2⟩ := thet_mem hp hp1 hcut
  set θ₁ := thet (1 / Δ) z₁ with hθ₁
  have hre : 0 < θ₁.re := h1
  have hopen : IsOpen ((closure (wedgeP Δ) ∪ closure (wedgeM Δ))ᶜ) := (isClosed_closure.union isClosed_closure).isOpen_compl
  have hcont : ∀ᶠ θ in 𝓝 θ₁, zmap (1 / Δ) θ ∈ (closure (wedgeP Δ) ∪ closure (wedgeM Δ))ᶜ := by
    refine (hasDerivAt_zmap (1 / Δ) (rhp_slit h1)).continuousAt.eventually (hopen.mem_nhds ?_)
    rw [h2]; exact fun h => h.elim hz₁ hz₁'
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hcont
  refine ⟨min r θ₁.re, lt_min hr hre, min_le_right _ _, fun z hz hzw => ?_⟩
  obtain ⟨h3, h4⟩ := thet_mem hp hp1 hz
  constructor
  · by_contra h5
    push Not at h5
    have h6 := hrb (by rw [dist_eq_norm]; exact h5.trans_le (min_le_left _ _))
    rw [h4] at h6; exact h6 hzw
  · by_contra h5
    push Not at h5
    have h6 : ‖conj (thet (1 / Δ) z) - θ₁‖ < r := by
      have h7 : conj (thet (1 / Δ) z) - θ₁ = conj (thet (1 / Δ) z - conj θ₁) := by rw [map_sub, Complex.conj_conj]
      rw [h7, Complex.norm_conj]; exact h5.trans_le (min_le_left _ _)
    have h8 := hrb (by rw [dist_eq_norm]; exact h6)
    rw [zmap_conj _ h3, h4] at h8
    exact h8 (conj_mem_closure hΔ.le hzw)

/-- The cuts are part of the boundary of `W₊`. -/
lemma cuts_subset (hΔ : 1 < Δ) : cuts (1 / Δ) ⊆ closure (wedgeP Δ) := by
  have hpi := Real.pi_pos
  have hΔ0 : 0 < Δ := by linarith
  have hp : 0 < 1 / Δ := by positivity
  have hp1 : 1 / Δ < 1 := (div_lt_one hΔ0).2 hΔ
  intro z hz
  have hz0 : z ≠ 0 := fun h => zero_notMem_cuts hp (h ▸ hz)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h1 : Tendsto (fun s : ℝ => (‖z‖ : ℂ) * Complex.exp (((s * z.arg : ℝ) : ℂ) * Complex.I)) (𝓝[<] 1) (𝓝 z) := by
    have h2 : Continuous fun s : ℝ => (‖z‖ : ℂ) * Complex.exp (((s * z.arg : ℝ) : ℂ) * Complex.I) := by fun_prop
    have h3 := h2.tendsto 1
    rw [one_mul, Complex.norm_mul_exp_arg_mul_I] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs1 hs0
  have hs1' : s < 1 := hs1
  have h2 : |s * z.arg| < 1 / Δ * (Real.pi / 2) := by
    rw [abs_mul, abs_of_pos hs0, hz.1]
    have : 0 < 1 / Δ * (Real.pi / 2) := by positivity
    nlinarith
  have h3 := abs_lt.1 h2
  have h4 : 1 / Δ * (Real.pi / 2) < Real.pi / 2 := by nlinarith
  refine ⟨mul_ne_zero (by exact_mod_cast hn.ne') (Complex.exp_ne_zero _), ?_⟩
  rw [Complex.arg_real_mul _ hn, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩, wedge_angle hΔ0]
  exact h2

end Counter


section CounterMain

variable {β Δ : ℝ}

/-- The scaling function of the example in the plane without the two cuts. -/
noncomputable def Fex (β p η : ℝ) (z₁ z : ℂ) : ℂ := Afun β p η (thet p z₁) (thet p z)

lemma Fex_conj {p η : ℝ} (hp : 0 < p) (hp1 : p < 1) (z₁ : ℂ) {z : ℂ} (hz : z ∉ cuts p) : Fex β p η z₁ (conj z) = conj (Fex β p η z₁ z) := by
  rw [Fex, Fex, thet_conj hp hp1 hz, Afun_conj hp hp1 (thet_mem hp hp1 hz).1]

lemma ofReal_notMem_cuts {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (x : ℝ) : (x : ℂ) ∉ cuts p := fun h => by
  have hpi := Real.pi_pos
  have h1 : 0 < p * (Real.pi / 2) := by positivity
  have h2 : p * (Real.pi / 2) < Real.pi / 2 := by nlinarith
  rcases le_or_gt 0 x with hx | hx
  · have h3 := h.1
    rw [Complex.arg_ofReal_of_nonneg hx, abs_zero] at h3; linarith
  · have h3 := h.1
    rw [Complex.arg_ofReal_of_neg hx, abs_of_pos hpi] at h3; linarith

/-- `f` is real on the real axis. -/
lemma Fex_real {p η : ℝ} (hp : 0 < p) (hp1 : p < 1) (z₁ : ℂ) (x : ℝ) : Fex β p η z₁ x = (((Fex β p η z₁ x).re : ℝ) : ℂ) := by
  have h1 := Fex_conj (β := β) (η := η) hp hp1 z₁ (ofReal_notMem_cuts hp hp1 x)
  rw [Complex.conj_ofReal] at h1
  exact (Complex.conj_eq_iff_re.1 h1.symm).symm

lemma thet_ne {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {z w : ℂ} (hz : z ∉ cuts p) (hw : w ∉ cuts p) (h : z ≠ w) : thet p z ≠ thet p w := fun h1 => by
  apply h
  rw [← (thet_mem hp hp1 hz).2, ← (thet_mem hp hp1 hw).2, h1]

lemma conj_notMem_cuts {p : ℝ} {z : ℂ} (hz : z ∉ cuts p) : conj z ∉ cuts p := fun h => by
  apply hz
  obtain ⟨h1, h2⟩ := h
  rw [Complex.norm_conj] at h2
  refine ⟨?_, h2⟩
  by_cases h3 : z.arg = Real.pi
  · rw [Complex.arg_conj] at h1; simp only [h3, ite_true] at h1
    rw [h3]; exact h1
  · rw [Complex.arg_conj] at h1; simp only [h3, ite_false, abs_neg] at h1; exact h1

/-- The function is analytic in the plane without the cuts and the two poles. -/
lemma differentiableOn_Fex {p η : ℝ} (hp : 0 < p) (hp1 : p < 1) {z₁ : ℂ} (hz₁ : z₁ ∉ cuts p) :
    DifferentiableOn ℂ (Fex β p η z₁) ((cuts p)ᶜ \ {z₁, conj z₁}) := by
  rintro z ⟨hz, hz2⟩
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hz2
  have h1 := thet_ne hp hp1 hz hz₁ hz2.1
  have h2 := thet_ne hp hp1 hz (conj_notMem_cuts hz₁) hz2.2
  rw [thet_conj hp hp1 hz₁] at h2
  have h3 := differentiableAt_Afun (β := β) (η := η) hp hp1 (thet_mem hp hp1 hz₁).1 (thet_mem hp hp1 hz).1 h1 h2
  have h4 := (differentiableOn_thet hp hp1).differentiableAt ((isOpen_compl_cuts hp hp1).mem_nhds hz)
  exact (DifferentiableAt.comp (g := Afun β p η (thet p z₁)) z h3 h4).differentiableWithinAt

/-- The function has a pole at `z₁`. -/
lemma tendsto_Fex {p η : ℝ} (hp : 0 < p) (hp1 : p < 1) (hη : η ≠ 0) {z₁ : ℂ} (hz₁ : z₁ ∉ cuts p) (him : (thet p z₁).im ≠ 0) :
    Tendsto (fun z => ‖Fex β p η z₁ z‖) (𝓝[≠] z₁) atTop := by
  obtain ⟨hθ, -⟩ := thet_mem hp hp1 hz₁
  set θ₁ := thet p z₁ with hθ₁
  have hθ0 : θ₁ ≠ 0 := Complex.slitPlane_ne_zero (rhp_slit hθ)
  have hc : 0 < (thc p ^ 2)⁻¹ := by have := thc_pos hp hp1; positivity
  have hcut : ∀ᶠ z in 𝓝[≠] z₁, z ∉ cuts p := nhdsWithin_le_nhds ((isOpen_compl_cuts hp hp1).mem_nhds hz₁)
  have ht : Tendsto (thet p) (𝓝[≠] z₁) (𝓝 θ₁) :=
    ((differentiableOn_thet hp hp1).differentiableAt ((isOpen_compl_cuts hp hp1).mem_nhds hz₁)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  -- the regular factors
  have hA : ContinuousAt (fun θ : ℂ => Complex.exp (Complex.log θ * ((1 - β * p : ℝ) : ℂ)) *
      Complex.exp (Complex.log (1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2) * ((β - 1 / 2 : ℝ) : ℂ))) θ₁ := by
    have h4 : DifferentiableAt ℂ (fun θ : ℂ => Complex.exp (Complex.log θ * ((1 - β * p : ℝ) : ℂ))) θ₁ :=
      ((Complex.differentiableAt_log (rhp_slit hθ)).mul_const _).cexp
    have h5 : DifferentiableAt ℂ (fun θ : ℂ => 1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2) θ₁ := by fun_prop
    have h6 : DifferentiableAt ℂ (fun θ : ℂ => Complex.exp (Complex.log (1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ ^ 2) * ((β - 1 / 2 : ℝ) : ℂ))) θ₁ :=
      ((h5.clog (one_add_slit hc hθ)).mul_const _).cexp
    exact (h4.fun_mul h6).continuousAt
  have hA0 : 0 < ‖Complex.exp (Complex.log θ₁ * ((1 - β * p : ℝ) : ℂ)) *
      Complex.exp (Complex.log (1 + (((thc p ^ 2)⁻¹ : ℝ) : ℂ) * θ₁ ^ 2) * ((β - 1 / 2 : ℝ) : ℂ))‖ :=
    norm_pos_iff.2 (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  -- the denominator of `ω`
  have hne : θ₁ ≠ conj θ₁ := fun h => him (by
    have h1 := congrArg Complex.im h
    rw [Complex.conj_im] at h1; linarith)
  have hq : Tendsto (fun z => ‖(thet p z ^ 2 - θ₁ ^ 2) * (thet p z ^ 2 - conj θ₁ ^ 2)‖) (𝓝[≠] z₁) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun θ : ℂ => ‖(θ ^ 2 - θ₁ ^ 2) * (θ ^ 2 - conj θ₁ ^ 2)‖ := by fun_prop
      have h2 := (h1.tendsto θ₁).comp ht
      rw [sub_self, zero_mul, norm_zero] at h2
      exact h2
    · filter_upwards [hcut, self_mem_nhdsWithin, ht.eventually (isOpen_ne.mem_nhds hne)] with z h1 h2 h3
      exact norm_pos_iff.2 (mul_ne_zero (sq_sub_ne (thet_mem hp hp1 h1).1 hθ (thet_ne hp hp1 h1 hz₁ h2))
        (sq_sub_ne (thet_mem hp hp1 h1).1 (conj_mem_rhp hθ) h3))
  have hω : Tendsto (fun z => ‖omg θ₁ (thet p z)‖) (𝓝[≠] z₁) atTop := by
    have h1 : Tendsto (fun z => ‖thet p z ^ 2‖) (𝓝[≠] z₁) (𝓝 ‖θ₁ ^ 2‖) := ((ht.pow 2).norm)
    have h2 := h1.pos_mul_atTop (norm_pos_iff.2 (pow_ne_zero 2 hθ0)) (tendsto_inv_nhdsGT_zero.comp hq)
    refine h2.congr fun z => ?_
    rw [Function.comp_apply, omg, norm_div, div_eq_mul_inv]
  have h1ω : Tendsto (fun z => ‖1 + (η : ℂ) * omg θ₁ (thet p z)‖) (𝓝[≠] z₁) atTop := by
    have h1 : Tendsto (fun z => |η| * ‖omg θ₁ (thet p z)‖ + -1) (𝓝[≠] z₁) atTop :=
      tendsto_atTop_add_const_right _ _ (hω.const_mul_atTop (abs_pos.2 hη))
    refine tendsto_atTop_mono (fun z => ?_) h1
    have h2 := norm_sub_norm_le ((η : ℂ) * omg θ₁ (thet p z)) (-1)
    rw [norm_neg, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add] at h2
    rw [add_comm (1 : ℂ)]; linarith
  have h2 := (hA.norm.tendsto.comp ht).pos_mul_atTop hA0 h1ω
  refine h2.congr fun z => ?_
  rw [Function.comp_apply, Fex, Afun, norm_mul (_ * _)]

/-- The magnetization at `t = 1` on the half-plane and the disc. -/
noncomputable def Mgl (β p η : ℝ) (θ₁ h : ℂ) : ℂ := if 0 < h.re then Mfun β p η θ₁ 1 h else Gball β p η θ₁ h

section Glue

variable {p η : ℝ} {θ₁ : ℂ} (hp : 0 < p) (hp1 : p < 1) (hθ₁ : θ₁ ∈ rhp)
  (hz : ∀ h : ℂ, 0 < h.re → zvar p 1 h ∉ cuts p ∧ thet p (zvar p 1 h) ≠ θ₁ ∧ thet p (zvar p 1 h) ≠ conj θ₁)
include hp hp1 hθ₁ hz

lemma Mgl_ball {h : ℂ} (hh : h ∈ ball (0 : ℂ) (xe0 p)) : Mgl β p η θ₁ h = Gball β p η θ₁ h := by
  by_cases h1 : 0 < h.re
  · rw [Mgl]; simp only [h1, ite_true]; exact (Gball_eq_Mfun hz hp hp1 hθ₁ h1 hh).symm
  · rw [Mgl]; simp only [h1, ite_false]

lemma differentiableOn_Mgl : DifferentiableOn ℂ (Mgl β p η θ₁) ({h : ℂ | 0 < h.re} ∪ ball 0 (xe0 p)) := by
  rintro h (hh | hh)
  · have h1 := (differentiableOn_Mfun (β := β) (η := η) hp hp1 hθ₁ 1 hz).differentiableAt (isOpen_halfPlane.mem_nhds hh)
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_halfPlane.mem_nhds hh] with w hw
    have hw' : 0 < w.re := hw
    rw [Mgl]; simp only [hw', ite_true]
  · have h1 := (differentiableOn_Gball (β := β) (η := η) hz hp hp1 hθ₁).differentiableAt (isOpen_ball.mem_nhds hh)
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hh] with w hw using Mgl_ball hp hp1 hθ₁ hz hw

/-- Both edges are singular points of the magnetization at `t = 1`. -/
lemma singularEdge_Mgl (hsing : ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G ((xe0 p : ℂ) * Complex.I) ∧
      ∀ᶠ τ : ℝ in 𝓝[<] (thc p), G (((Yf p τ : ℝ) : ℂ) * Complex.I) = mfun β p η θ₁ ((τ : ℂ) * Complex.I)) {s : ℝ} (hs : |s| = xe0 p) :
    SingularEdge (Mgl β p η θ₁) s := by
  rintro ⟨G, hG, hGe⟩
  have hx := xe0_pos hp hp1
  have hc := thc_pos hp hp1
  obtain ⟨σ, hσ, hsσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ s = σ * xe0 p := by
    rcases abs_eq hx.le |>.1 hs with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_mul]⟩
  -- a disc on which `G` is analytic and has the values of the magnetization for `Re h > 0`
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 hG.eventually_analyticAt
  obtain ⟨r₂, hr₂, h2⟩ := Metric.mem_nhdsWithin_iff.1 hGe
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hnorm : ‖(s : ℂ) * Complex.I‖ = xe0 p := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hs]
  -- the lens
  have hlens : EqOn G (Gball β p η θ₁) (ball ((s : ℂ) * Complex.I) r ∩ ball 0 (xe0 p)) := by
    have hO : IsOpen (ball ((s : ℂ) * Complex.I) r ∩ ball 0 (xe0 p)) := isOpen_ball.inter isOpen_ball
    have hC : IsPreconnected (ball ((s : ℂ) * Complex.I) r ∩ ball 0 (xe0 p)) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hd1 : DifferentiableOn ℂ G (ball ((s : ℂ) * Complex.I) r ∩ ball 0 (xe0 p)) := fun w hw =>
      (h1 w (ball_subset_ball (min_le_left _ _) hw.1)).differentiableAt.differentiableWithinAt
    have hd2 := (differentiableOn_Gball (β := β) (η := η) hz hp hp1 hθ₁).mono (inter_subset_right (s := ball ((s : ℂ) * Complex.I) r))
    refine eqOn_of_open hO hC isOpen_halfPlane hd1 hd2 ?_ fun w hw => ?_
    · -- a point of the lens with positive real part
      have h3 : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1 / 2 ∧ e * xe0 p < r / 4 := by
        have h4 : ∀ᶠ e : ℝ in 𝓝 0, e * xe0 p < r / 4 := by
          have h5 : Continuous fun e : ℝ => e * xe0 p := by fun_prop
          have h6 := h5.tendsto 0
          rw [zero_mul] at h6
          exact h6.eventually (gt_mem_nhds (by linarith))
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), nhdsWithin_le_nhds h4]
          with e h5 h6 h7 using ⟨h5, h6, h7⟩
      obtain ⟨e, he0, he1, he2⟩ := h3.exists
      -- `(1 - 2e) s i + e xe`
      set w : ℂ := (((1 - 2 * e) * s : ℝ) : ℂ) * Complex.I + ((e * xe0 p : ℝ) : ℂ) with hw
      have hex : 0 < e * xe0 p := by positivity
      have hwr : w.re = e * xe0 p := by
        rw [hw, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add, Complex.ofReal_re]
      refine ⟨w, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_iff_norm]
        have h7 : w - (s : ℂ) * Complex.I = ((-(2 * e) * s : ℝ) : ℂ) * Complex.I + ((e * xe0 p : ℝ) : ℂ) := by rw [hw]; push_cast; ring
        rw [h7]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hs, abs_neg,
          abs_of_pos (show 0 < 2 * e by linarith), abs_of_pos hex]
        linarith
      · rw [mem_ball_zero_iff]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hs,
          abs_of_pos (show 0 < 1 - 2 * e by linarith), abs_of_pos hex]
        linarith
      · change 0 < w.re; rw [hwr]; exact hex
    · obtain ⟨⟨h3, h4⟩, h5⟩ := hw
      have h6 : G w = Mgl β p η θ₁ w := h2 ⟨ball_subset_ball (min_le_right _ _) h3, h5⟩
      rw [h6, Mgl_ball hp hp1 hθ₁ hz h4]
  -- the values on the imaginary axis below the edge
  have hσ2 : (σ : ℂ) * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> push_cast <;> ring
  refine hsing ⟨fun h => (σ : ℂ) * G (σ * h), ?_, ?_⟩
  · refine analyticAt_const.mul (AnalyticAt.comp (g := G) (f := fun h => (σ : ℂ) * h) ?_ (analyticAt_const.mul analyticAt_id))
    have h3 : (σ : ℂ) * ((xe0 p : ℂ) * Complex.I) = (s : ℂ) * Complex.I := by rw [hsσ]; push_cast; ring
    rw [h3]; exact hG
  · have h3 : Tendsto (fun τ : ℝ => (σ : ℂ) * (((Yf p τ : ℝ) : ℂ) * Complex.I)) (𝓝[<] (thc p)) (𝓝 ((s : ℂ) * Complex.I)) := by
      have h4 : ContinuousAt (Yf p) (thc p) := (hasDerivAt_Yf p (thc p)).continuousAt
      have h5 : ContinuousAt (fun τ : ℝ => (σ : ℂ) * (((Yf p τ : ℝ) : ℂ) * Complex.I)) (thc p) :=
        continuousAt_const.mul ((Complex.continuous_ofReal.continuousAt.comp h4).mul continuousAt_const)
      have h6 := h5.tendsto
      have h7 : (σ : ℂ) * (((Yf p (thc p) : ℝ) : ℂ) * Complex.I) = (s : ℂ) * Complex.I := by
        rw [hsσ, show Yf p (thc p) = xe0 p from rfl]; push_cast; ring
      rw [h7] at h6
      exact h6.mono_left nhdsWithin_le_nhds
    have h8 : ∀ᶠ τ : ℝ in 𝓝[<] (thc p), 0 < τ ∧ τ < thc p := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hc)] with τ h3 h4 using ⟨h4, h3⟩
    filter_upwards [h3.eventually (isOpen_ball.mem_nhds (mem_ball_self hr0)), h8] with τ h9 h10
    obtain ⟨h11, h12⟩ := Tht_mul_I hp hp1 h10.1 h10.2
    have h13 : Gball β p η θ₁ (((Yf p τ : ℝ) : ℂ) * Complex.I) = mfun β p η θ₁ ((τ : ℂ) * Complex.I) := by rw [Gball, h12]
    rcases hσ with h | h
    · rw [h] at h9 ⊢
      rw [Complex.ofReal_one, one_mul] at h9
      rw [Complex.ofReal_one, one_mul, one_mul, hlens ⟨h9, h11⟩, h13]
    · rw [h] at h9 ⊢
      have h14 : ((-1 : ℝ) : ℂ) * (((Yf p τ : ℝ) : ℂ) * Complex.I) = -(((Yf p τ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [h14] at h9 ⊢
      have h15 : -(((Yf p τ : ℝ) : ℂ) * Complex.I) ∈ ball (0 : ℂ) (xe0 p) := by rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
      rw [hlens ⟨h9, h15⟩, Gball_neg hp hp1 h11, h13]; push_cast; ring

end Glue

/-- **The facts hold for the example**, with a nonzero coefficient of the additional pole. -/
theorem example_facts (hβ : 0 < β) (hβ' : β ≤ 1 / 2) (hΔ : 1 < Δ) {z₁ : ℂ} (hz₁ : z₁ ∉ closure (wedgeP Δ)) (hz₁' : z₁ ∉ closure (wedgeM Δ)) :
    ∃ η : ℝ, η ≠ 0 ∧ OddFacts β Δ (xe0 (1 / Δ)) fun x => (Fex β (1 / Δ) η z₁ x).re := by
  have hΔ0 : 0 < Δ := by linarith
  have hp : 0 < 1 / Δ := by positivity
  have hp1 : 1 / Δ < 1 := (div_lt_one hΔ0).2 hΔ
  have hcut : z₁ ∉ cuts (1 / Δ) := fun h => hz₁ (cuts_subset hΔ h)
  obtain ⟨r, hr, hr1, hdist⟩ := exists_dist hΔ hz₁ hz₁' hcut
  obtain ⟨hθ₁, hθ₁z⟩ := thet_mem hp hp1 hcut
  obtain ⟨η₀, hη₀, hpos⟩ := exists_eta hp hp1 hβ hβ' hθ₁ hr hr1
  obtain ⟨η₁, hη₁, hsing⟩ := edge_singular (β := β) hp hp1 hβ' hθ₁
  set η : ℝ := min η₀ η₁ with hη
  have hη0 : 0 < η := lt_min hη₀ hη₁
  have habs : |η| = η := abs_of_pos hη0
  set θ₁ := thet (1 / Δ) z₁ with hθdef
  have hzall : ∀ (t : ℝ) (h : ℂ), 0 < h.re → zvar (1 / Δ) t h ∉ cuts (1 / Δ) ∧ r ≤ ‖thet (1 / Δ) (zvar (1 / Δ) t h) - θ₁‖ ∧
      r ≤ ‖thet (1 / Δ) (zvar (1 / Δ) t h) - conj θ₁‖ := fun t h hh => by
    obtain ⟨h1, h2⟩ := zvar_mem hΔ t hh
    exact ⟨h2, hdist _ h2 h1⟩
  have hz : ∀ (t : ℝ) (h : ℂ), 0 < h.re → zvar (1 / Δ) t h ∉ cuts (1 / Δ) ∧ thet (1 / Δ) (zvar (1 / Δ) t h) ≠ θ₁ ∧
      thet (1 / Δ) (zvar (1 / Δ) t h) ≠ conj θ₁ := fun t h hh => by
    obtain ⟨h1, h2, h3⟩ := hzall t h hh
    refine ⟨h1, fun h4 => ?_, fun h4 => ?_⟩
    · rw [h4, sub_self, norm_zero] at h2; linarith
    · rw [h4, sub_self, norm_zero] at h3; linarith
  -- the values at real fields
  have hval : ∀ (t h : ℝ), 0 < h → Mfun β (1 / Δ) η θ₁ t h =
      ((h ^ (β / Δ) * (Fex β (1 / Δ) η z₁ ((t * h ^ (-1 / Δ) : ℝ) : ℂ)).re : ℝ) : ℂ) := fun t h hh => by
    have h1 : zvar (1 / Δ) t h = ((t * h ^ (-1 / Δ) : ℝ) : ℂ) := by
      rw [zvar, ← Complex.ofReal_log hh.le, Real.rpow_def_of_pos hh]
      push_cast; congr 2; ring
    have h2 : Complex.exp (Complex.log (h : ℂ) * ((β * (1 / Δ) : ℝ) : ℂ)) = ((h ^ (β / Δ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log hh.le, Real.rpow_def_of_pos hh]
      push_cast; congr 1; ring
    have h3 : Mfun β (1 / Δ) η θ₁ t h = Complex.exp (Complex.log (h : ℂ) * ((β * (1 / Δ) : ℝ) : ℂ)) * Fex β (1 / Δ) η z₁ (zvar (1 / Δ) t h) := rfl
    rw [h3, h1, h2, Complex.ofReal_mul (h ^ (β / Δ)), ← Fex_real hp hp1]
  -- the origin
  have h0 : (0 : ℂ) ∈ (cuts (1 / Δ))ᶜ \ {z₁, conj z₁} := by
    have h1 := (zvar_mem hΔ 0 (h := 1) (by rw [Complex.one_re]; exact one_pos)).1
    have h2 : zvar (1 / Δ) 0 1 = 0 := by rw [zvar, Complex.ofReal_zero, zero_mul]
    rw [h2] at h1
    have h3 : z₁ ≠ 0 := fun h => by rw [h] at hz₁ hz₁'; exact h1.elim hz₁ hz₁'
    refine ⟨zero_notMem_cuts hp, ?_⟩
    rw [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => h3 h.symm, fun h => h3 (by rw [← Complex.conj_conj z₁, ← h, map_zero])⟩
  have hopen : IsOpen ((cuts (1 / Δ))ᶜ \ {z₁, conj z₁}) := (isOpen_compl_cuts hp hp1).sdiff (Set.toFinite _).isClosed
  -- the magnetization for `t > 0`
  have hedge : ∀ t : ℝ, 0 < t → ∃ M : ℂ → ℂ, DifferentiableOn ℂ M ({h : ℂ | 0 < h.re} ∪ ball 0 (xe0 (1 / Δ) * t ^ Δ)) ∧
      (∀ h : ℝ, 0 < h → M h = ((h ^ (β / Δ) * (Fex β (1 / Δ) η z₁ ((t * h ^ (-1 / Δ) : ℝ) : ℂ)).re : ℝ) : ℂ)) ∧
      (∀ s : ℝ, |s| = xe0 (1 / Δ) * t ^ Δ → SingularEdge M s) ∧ ∀ h ∈ ball (0 : ℂ) (xe0 (1 / Δ) * t ^ Δ), M (-h) = -M h := by
    intro t ht
    have hT : 0 < t ^ Δ := Real.rpow_pos_of_pos ht _
    have hTβ : 0 < t ^ β := Real.rpow_pos_of_pos ht _
    set κ : ℝ := (t ^ Δ)⁻¹ with hκ
    have hκ0 : 0 < κ := inv_pos.2 hT
    have hκT : κ * t ^ Δ = 1 := inv_mul_cancel₀ hT.ne'
    have hre : ∀ h : ℂ, ((κ : ℂ) * h).re = κ * h.re := fun h => Complex.re_ofReal_mul _ _
    have hball : ∀ h : ℂ, h ∈ ball (0 : ℂ) (xe0 (1 / Δ) * t ^ Δ) → (κ : ℂ) * h ∈ ball (0 : ℂ) (xe0 (1 / Δ)) := fun h hh => by
      rw [mem_ball_zero_iff] at hh ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ0]
      have h1 := mul_lt_mul_of_pos_left hh hκ0
      rwa [show κ * (xe0 (1 / Δ) * t ^ Δ) = xe0 (1 / Δ) * (κ * t ^ Δ) by ring, hκT, mul_one] at h1
    refine ⟨fun h => ((t ^ β : ℝ) : ℂ) * Mgl β (1 / Δ) η θ₁ (κ * h), ?_, fun h hh => ?_, fun s hs => ?_, fun h hh => ?_⟩
    · refine DifferentiableOn.const_mul ((differentiableOn_Mgl hp hp1 hθ₁ (hz 1)).comp (differentiable_id.const_mul (κ : ℂ)).differentiableOn ?_) _
      rintro h (hh | hh)
      · left; change 0 < ((κ : ℂ) * h).re; rw [hre]; exact mul_pos hκ0 hh
      · right; exact hball h hh
    · have h1 : 0 < κ * h := mul_pos hκ0 hh
      have h2 : ((κ : ℂ) * (h : ℂ)) = ((κ * h : ℝ) : ℂ) := by push_cast; rfl
      have h3 : 0 < ((κ * h : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact h1
      beta_reduce
      rw [h2, Mgl]; simp only [h3, ite_true]
      rw [hval 1 (κ * h) h1, ← Complex.ofReal_mul]
      have h4 : (κ * h) ^ (-1 / Δ) = t * h ^ (-1 / Δ) := by
        rw [Real.mul_rpow hκ0.le hh.le, hκ, Real.inv_rpow hT.le, ← Real.rpow_mul ht.le, show Δ * (-1 / Δ) = -1 by field_simp,
          Real.rpow_neg_one, inv_inv]
      have h5 : t ^ β * (κ * h) ^ (β / Δ) = h ^ (β / Δ) := by
        rw [Real.mul_rpow hκ0.le hh.le, hκ, Real.inv_rpow hT.le, ← Real.rpow_mul ht.le, show Δ * (β / Δ) = β by field_simp,
          mul_inv_cancel_left₀ hTβ.ne']
      rw [h4, one_mul, ← mul_assoc, h5]
    · -- the edges
      rintro ⟨G, hG, hGe⟩
      have h1 : |κ * s| = xe0 (1 / Δ) := by
        rw [abs_mul, abs_of_pos hκ0, hs, show κ * (xe0 (1 / Δ) * t ^ Δ) = xe0 (1 / Δ) * (κ * t ^ Δ) by ring, hκT, mul_one]
      have h2 := singularEdge_Mgl (β := β) (η := η) hp hp1 hθ₁ (hz 1) (hsing η (by rw [habs]; exact min_le_right _ _)) h1
      have hT' : ((t ^ Δ : ℝ) : ℂ) * (κ : ℂ) = 1 := by rw [← Complex.ofReal_mul, mul_comm, hκT, Complex.ofReal_one]
      have h3 : ((t ^ Δ : ℝ) : ℂ) * (((κ * s : ℝ) : ℂ) * Complex.I) = (s : ℂ) * Complex.I := by
        rw [Complex.ofReal_mul κ s]; linear_combination ((s : ℂ) * Complex.I) * hT'
      have hTβ' : ((t ^ β : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hTβ.ne'
      refine h2 ⟨fun h => ((t ^ β : ℝ) : ℂ)⁻¹ * G (((t ^ Δ : ℝ) : ℂ) * h), ?_, ?_⟩
      · refine analyticAt_const.mul (AnalyticAt.comp (g := G) (f := fun h => ((t ^ Δ : ℝ) : ℂ) * h) ?_ (analyticAt_const.mul analyticAt_id))
        rw [h3]; exact hG
      · have h4 : Tendsto (fun h : ℂ => ((t ^ Δ : ℝ) : ℂ) * h) (𝓝[{h : ℂ | 0 < h.re}] (((κ * s : ℝ) : ℂ) * Complex.I))
            (𝓝[{h : ℂ | 0 < h.re}] ((s : ℂ) * Complex.I)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h5 : Continuous fun h : ℂ => ((t ^ Δ : ℝ) : ℂ) * h := by fun_prop
            have h6 := h5.tendsto (((κ * s : ℝ) : ℂ) * Complex.I)
            rw [h3] at h6
            exact h6.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with h hh
            have hh' : 0 < h.re := hh
            change 0 < (((t ^ Δ : ℝ) : ℂ) * h).re
            rw [Complex.re_ofReal_mul]; exact mul_pos hT hh'
        filter_upwards [h4.eventually hGe] with h hh
        have h5 : (κ : ℂ) * (((t ^ Δ : ℝ) : ℂ) * h) = h := by linear_combination h * hT'
        rw [hh, h5, inv_mul_cancel_left₀ hTβ']
    · beta_reduce
      have h1 := hball h hh
      have h2 : -((κ : ℂ) * h) ∈ ball (0 : ℂ) (xe0 (1 / Δ)) := by rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
      rw [mul_neg, Mgl_ball hp hp1 hθ₁ (hz 1) h2, Mgl_ball hp hp1 hθ₁ (hz 1) h1, Gball_neg hp hp1 h1, mul_neg]
  refine ⟨η, hη0.ne', { lee_yang := fun t => ?_, isotherm := ?_, edges := fun t ht => ?_, odd := fun t ht => ?_ }⟩
  · refine ⟨Mfun β (1 / Δ) η θ₁ t, differentiableOn_Mfun hp hp1 hθ₁ t (hz t), fun h hh => ?_, hval t⟩
    obtain ⟨h1, h2, h3⟩ := hzall t h hh
    exact hpos η (by rw [habs]; exact min_le_left _ _) t h hh h1 h2 h3
  · exact ⟨Fex β (1 / Δ) η z₁, (differentiableOn_Fex hp hp1 hcut).analyticAt (hopen.mem_nhds h0),
      Eventually.of_forall fun x => Fex_real hp hp1 z₁ x⟩
  · obtain ⟨M, h1, h2, h3, -⟩ := hedge t ht; exact ⟨M, h1, h2, h3⟩
  · obtain ⟨M, h1, h2, -, h3⟩ := hedge t ht; exact ⟨M, h1, h2, h3⟩

end CounterMain


section CounterFinal

variable {β Δ : ℝ}

/-- The closed wedges are invariant under a positive factor. -/
lemma smul_mem_closure_wedge {a : ℝ} (ha : 0 < a) {z : ℂ} :
    (z ∈ closure (wedgeP Δ) → (a : ℂ) * z ∈ closure (wedgeP Δ)) ∧ (z ∈ closure (wedgeM Δ) → (a : ℂ) * z ∈ closure (wedgeM Δ)) := by
  have hcont : Continuous fun z : ℂ => (a : ℂ) * z := by fun_prop
  have h1 : ∀ w ∈ wedgeP Δ, (a : ℂ) * w ∈ wedgeP Δ := fun w hw => by
    refine ⟨mul_ne_zero (by exact_mod_cast ha.ne') hw.1, ?_⟩
    rw [Complex.arg_real_mul _ ha]; exact hw.2
  refine ⟨fun h => map_mem_closure hcont h h1, fun h => map_mem_closure hcont h fun w hw => ?_⟩
  change -((a : ℂ) * w) ∈ wedgeP Δ
  rw [← mul_neg]; exact h1 _ hw

/-- The two radial cuts of the text: `|arg z| = π/(2Δ)`, `|z| ≥ |ze| = xe^(-1/Δ)`. -/
def radialCuts (Δ xe : ℝ) : Set ℂ := {z | |z.arg| = Real.pi / (2 * Δ) ∧ xe ^ (-1 / Δ) ≤ ‖z‖}

/-- **Theorem 6: the facts (i)–(iii) do not imply the disc property.** Let `0 < β ≤ 1/2`, `Δ > 1`, `xe > 0`, and let `z₁` be a point outside the closed
wedges. There is a scaling function `f` with the facts (i)–(iii), with `M` odd in `h` for `t > 0`, that extends to a function `F` with the following
properties: `F` is analytic in the plane without the two radial cuts and the points `z₁`, `conj z₁`; it has poles at these two points; and if `|z₁| < |ze|`, then
`f` does not continue analytically to the disc `|z| < |ze|`, so that the property (D) fails. No hypothesis beyond the parameters is used. -/
theorem counter (hβ : 0 < β) (hβ' : β ≤ 1 / 2) (hΔ : 1 < Δ) {xe : ℝ} (hxe : 0 < xe) {z₁ : ℂ} (hz₁ : z₁ ∉ closure (wedgeP Δ))
    (hz₁' : z₁ ∉ closure (wedgeM Δ)) : ∃ (f : ℝ → ℝ) (F : ℂ → ℂ), OddFacts β Δ xe f ∧ (∀ x : ℝ, F x = (f x : ℂ)) ∧
      DifferentiableOn ℂ F ((radialCuts Δ xe)ᶜ \ {z₁, conj z₁}) ∧
      Tendsto (fun z => ‖F z‖) (𝓝[≠] z₁) atTop ∧ Tendsto (fun z => ‖F z‖) (𝓝[≠] (conj z₁)) atTop ∧
      (‖z₁‖ < xe ^ (-1 / Δ) → ¬ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 (xe ^ (-1 / Δ))) ∧ ∀ᶠ x : ℝ in 𝓝 0, G x = (f x : ℂ)) := by
  have hpi := Real.pi_pos
  have hΔ0 : 0 < Δ := by linarith
  have hp : 0 < 1 / Δ := by positivity
  have hp1 : 1 / Δ < 1 := (div_lt_one hΔ0).2 hΔ
  have hx0 := xe0_pos hp hp1
  -- the change of the unit of the field
  set c : ℝ := xe0 (1 / Δ) / xe with hc
  have hc0 : 0 < c := div_pos hx0 hxe
  have hcx : xe0 (1 / Δ) / c = xe := by rw [hc]; field_simp
  set a : ℝ := c ^ (-1 / Δ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc0 _
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hb0 : 0 < c ^ (β / Δ) := Real.rpow_pos_of_pos hc0 _
  have hback : ∀ z : ℂ, ((a⁻¹ : ℝ) : ℂ) * ((a : ℂ) * z) = z := fun z => by push_cast; field_simp
  -- the pole in the unscaled variable
  set w₁ : ℂ := (a : ℂ) * z₁ with hw₁
  have hw₁P : w₁ ∉ closure (wedgeP Δ) := fun h => hz₁ (by
    have h1 := (smul_mem_closure_wedge (inv_pos.2 ha0)).1 h
    rwa [hback] at h1)
  have hw₁M : w₁ ∉ closure (wedgeM Δ) := fun h => hz₁' (by
    have h1 := (smul_mem_closure_wedge (inv_pos.2 ha0)).2 h
    rwa [hback] at h1)
  obtain ⟨η, hη, hfacts⟩ := example_facts hβ hβ' hΔ hw₁P hw₁M
  have hcut₁ : w₁ ∉ cuts (1 / Δ) := fun h => hw₁P (cuts_subset hΔ h)
  have hscale := hfacts.scale hc0
  rw [hcx] at hscale
  -- the cuts
  have hrho : rhoe (1 / Δ) = a * xe ^ (-1 / Δ) := by
    rw [← xe0_rpow hp hp1, ha, show xe0 (1 / Δ) = c * xe by rw [hc]; field_simp, Real.mul_rpow hc0.le hxe.le]
    congr 2 <;> ring
  have hcuts : ∀ z : ℂ, (a : ℂ) * z ∈ cuts (1 / Δ) ↔ z ∈ radialCuts Δ xe := fun z => by
    have h1 : (a : ℂ) * z ∈ cuts (1 / Δ) ↔ |((a : ℂ) * z).arg| = 1 / Δ * (Real.pi / 2) ∧ rhoe (1 / Δ) ≤ ‖(a : ℂ) * z‖ := Iff.rfl
    have h2 : z ∈ radialCuts Δ xe ↔ |z.arg| = Real.pi / (2 * Δ) ∧ xe ^ (-1 / Δ) ≤ ‖z‖ := Iff.rfl
    rw [h1, h2, Complex.arg_real_mul _ ha0, wedge_angle hΔ0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, hrho,
      mul_le_mul_iff_right₀ ha0]
  set F : ℂ → ℂ := fun z => ((c ^ (β / Δ) : ℝ) : ℂ) * Fex β (1 / Δ) η w₁ ((a : ℂ) * z) with hF
  have hFd : DifferentiableOn ℂ F ((radialCuts Δ xe)ᶜ \ {z₁, conj z₁}) := by
    refine DifferentiableOn.const_mul ((differentiableOn_Fex hp hp1 hcut₁).comp (differentiable_id.const_mul (a : ℂ)).differentiableOn ?_) _
    rintro z ⟨hz, hz2⟩
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hz2
    refine ⟨fun h => hz ((hcuts z).1 h), ?_⟩
    rw [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h => hz2.1 (mul_left_cancel₀ ha' h), fun h => hz2.2 ?_⟩
    have h1 : conj w₁ = (a : ℂ) * conj z₁ := by rw [hw₁, map_mul, Complex.conj_ofReal]
    exact mul_left_cancel₀ ha' (h.trans h1)
  have hFx : ∀ x : ℝ, F x = ((c ^ (β / Δ) * (Fex β (1 / Δ) η w₁ ((a * x : ℝ) : ℂ)).re : ℝ) : ℂ) := fun x => by
    rw [hF]; beta_reduce
    rw [← Complex.ofReal_mul, Complex.ofReal_mul (c ^ (β / Δ)), ← Fex_real hp hp1]
  -- the pole at `z₁`
  have him : (thet (1 / Δ) w₁).im ≠ 0 := fun h => by
    obtain ⟨h1, h2⟩ := thet_mem hp hp1 hcut₁
    have h3 : thet (1 / Δ) w₁ = (((thet (1 / Δ) w₁).re : ℝ) : ℂ) := Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact h)
    have h4 : conj w₁ = w₁ := by
      rw [← h2, ← zmap_conj _ h1, h3, Complex.conj_ofReal]
    obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 h4
    -- a real point lies in the closed wedges
    rcases lt_trichotomy x 0 with h5 | h5 | h5
    · refine hw₁M (subset_closure ?_)
      change -w₁ ∈ wedgeP Δ
      rw [hx, ← Complex.ofReal_neg]
      refine ⟨by exact_mod_cast (neg_ne_zero.2 h5.ne), ?_⟩
      rw [Complex.arg_ofReal_of_nonneg (by linarith), abs_zero]; positivity
    · have h6 := (zvar_mem hΔ 0 (h := 1) (by rw [Complex.one_re]; exact one_pos)).1
      have h7 : zvar (1 / Δ) 0 1 = w₁ := by rw [zvar, hx, h5, Complex.ofReal_zero, zero_mul]
      rw [h7] at h6; exact h6.elim hw₁P hw₁M
    · refine hw₁P (subset_closure ?_)
      rw [hx]
      refine ⟨by exact_mod_cast h5.ne', ?_⟩
      rw [Complex.arg_ofReal_of_nonneg h5.le, abs_zero]; positivity
  have hpole : Tendsto (fun z => ‖F z‖) (𝓝[≠] z₁) atTop := by
    have h1 := tendsto_Fex (β := β) hp hp1 hη hcut₁ him
    have h2 : Tendsto (fun z : ℂ => (a : ℂ) * z) (𝓝[≠] z₁) (𝓝[≠] w₁) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : Continuous fun z : ℂ => (a : ℂ) * z := by fun_prop
        exact (h3.tendsto z₁).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz h3
        exact hz (mul_left_cancel₀ ha' h3)
    have h3 := (h1.comp h2).const_mul_atTop hb0
    refine h3.congr fun z => ?_
    rw [Function.comp_apply, hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
  have hnotcut : ∀ᶠ z in 𝓝 z₁, z ∉ radialCuts Δ xe := by
    have h1 : Continuous fun z : ℂ => (a : ℂ) * z := by fun_prop
    filter_upwards [(h1.tendsto z₁).eventually ((isOpen_compl_cuts hp hp1).mem_nhds hcut₁)] with z hz h2
    exact hz ((hcuts z).2 h2)
  have hFconj : ∀ z ∉ radialCuts Δ xe, F (conj z) = conj (F z) := fun z hz => by
    rw [hF]; beta_reduce
    have h1 : (a : ℂ) * conj z = conj ((a : ℂ) * z) := by rw [map_mul, Complex.conj_ofReal]
    rw [h1, Fex_conj hp hp1 w₁ (fun h => hz ((hcuts z).1 h)), map_mul, Complex.conj_ofReal]
  refine ⟨fun x => c ^ (β / Δ) * (Fex β (1 / Δ) η w₁ ((a * x : ℝ) : ℂ)).re, F, hscale, hFx, hFd, hpole, ?_, ?_⟩
  · -- the pole at `conj z₁`
    have h2 : Tendsto (fun z : ℂ => conj z) (𝓝[≠] (conj z₁)) (𝓝[≠] z₁) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 := (Complex.continuous_conj.tendsto (conj z₁))
        rw [Complex.conj_conj] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz h3
        have h4 : conj z = z₁ := h3
        exact hz (by change z = conj z₁; rw [← h4, Complex.conj_conj])
    refine (hpole.comp h2).congr' ?_
    filter_upwards [h2.eventually (nhdsWithin_le_nhds hnotcut)] with z hz
    rw [Function.comp_apply]
    have h3 := hFconj (conj z) hz
    rw [Complex.conj_conj] at h3
    rw [h3, Complex.norm_conj]
  · -- the disc property fails
    rintro hlt ⟨G, hG, hGf⟩
    have hz0 : z₁ ≠ 0 := fun h => by
      have h1 : w₁ = 0 := by rw [hw₁, h, mul_zero]
      have h6 := (zvar_mem hΔ 0 (h := 1) (by rw [Complex.one_re]; exact one_pos)).1
      have h7 : zvar (1 / Δ) 0 1 = w₁ := by rw [zvar, h1, Complex.ofReal_zero, zero_mul]
      rw [h7] at h6; exact h6.elim hw₁P hw₁M
    have hn : 0 < ‖z₁‖ := norm_pos_iff.2 hz0
    have hsub : ball (0 : ℂ) ‖z₁‖ ⊆ (radialCuts Δ xe)ᶜ \ {z₁, conj z₁} := fun z hz => by
      rw [mem_ball_zero_iff] at hz
      refine ⟨fun h => by have := h.2; linarith, ?_⟩
      rw [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h => by rw [h] at hz; exact lt_irrefl _ hz, fun h => by rw [h, Complex.norm_conj] at hz; exact lt_irrefl _ hz⟩
    have heq : EqOn G F (ball 0 ‖z₁‖) := by
      refine eqOn_of_real isOpen_ball (convex_ball _ _).isPreconnected (hG.mono (ball_subset_ball hlt.le)) (hFd.mono hsub) (x₀ := 0)
        (by rw [Complex.ofReal_zero]; exact mem_ball_self hn) ?_
      filter_upwards [nhdsWithin_le_nhds hGf] with x hx
      rw [hx, hFx x]
    have hray : Tendsto (fun s : ℝ => (s : ℂ) * z₁) (𝓝[<] 1) (𝓝[≠] z₁) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : Continuous fun s : ℝ => (s : ℂ) * z₁ := by fun_prop
        have h4 := h3.tendsto 1
        rw [Complex.ofReal_one, one_mul] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs h3
        have h4 : (s : ℂ) * z₁ = 1 * z₁ := by rw [one_mul]; exact h3
        have h5 : (s : ℂ) = 1 := mul_right_cancel₀ hz0 h4
        have h6 : s = 1 := by exact_mod_cast h5
        exact (ne_of_lt (show s < 1 from hs)) h6
    have h1 : Tendsto (fun s : ℝ => ‖F ((s : ℂ) * z₁)‖) (𝓝[<] 1) atTop := hpole.comp hray
    have h2 : Tendsto (fun s : ℝ => ‖G ((s : ℂ) * z₁)‖) (𝓝[<] 1) (𝓝 ‖G z₁‖) :=
      ((hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt))).continuousAt.tendsto.comp
        (hray.mono_right nhdsWithin_le_nhds)).norm
    refine not_tendsto_atTop_of_tendsto_nhds h2 (h1.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs hs0
    have hs' : s < 1 := hs
    rw [heq (by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; nlinarith)]

end CounterFinal

end YangLeeEdge
