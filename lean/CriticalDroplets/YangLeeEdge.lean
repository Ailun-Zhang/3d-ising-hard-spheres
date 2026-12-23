import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The Yang–Lee edge of the Ising class below the critical temperature

Near the critical point the magnetization has the form `M(t,h) = h^(β/Δ) f(t h^(-1/Δ))`, Eq. (7.1). Three facts are known (structure `Facts`):
(i) for every real `t` it continues analytically to `Re h > 0` with a positive real part (theorem of Lee and Yang); (ii) `f` is analytic at `0`;
(iii) for `t > 0` it is analytic for `|h| < xe t^Δ` and singular at `h = ± i xe t^Δ`.

`position`: **Theorem 5.** The facts imply `Δ ≥ 1` and fix the direction of the edge for `t < 0`: the scaling function of the lower phase continues through
large `|x|` to the sector `|arg x - πΔ| < π/2`, and the point `x = xe exp (iπ(Δ - 1/2))` on its boundary is singular. No other premise is used: neither the
positivity in (i) nor the analyticity for `|h| < xe t^Δ` in (iii) enters. The file `YangLeeEdgeExample` contains Theorem 6.

The variable `w = log x` takes the place of the many-valued variable `x`. A sector in the plane of `x` is a strip in the plane of `w`.

| symbol | meaning |
|---|---|
| `wedgeP Δ`, `wedgeM Δ` | the wedges `W₊`, `W₋`, Eq. (7.3) |
| `strip a` | the strip `|Im w - a| < π/2` in the plane of `w = log x` |
| `fminus β Δ f` | the scaling function `f₋` below the critical temperature |
| `far β Δ F₀ σ` | the magnetization `M(σ,h)`, `σ = ± 1`, near `h = ∞`, as a function of `w = log h` |
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

namespace YangLeeEdge

/-! ### Two facts on analytic functions -/

section Identity

/-- The points `x > x₀` near a real number `x₀` accumulate at `x₀` in the complex plane. -/
lemma tendsto_ofReal_right (x₀ : ℝ) : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] x₀) (𝓝[≠] (x₀ : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto x₀).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx h
  have h1 : (x : ℂ) = (x₀ : ℂ) := h
  exact (ne_of_gt (show x₀ < x from hx)) (Complex.ofReal_injective h1)

/-- **Identity theorem from real points.** Two analytic functions on a connected open set agree if they agree at the real points on the right
of one real point of the set. -/
lemma eqOn_of_real {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    (hG : DifferentiableOn ℂ G U) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ U) (h : ∀ᶠ x : ℝ in 𝓝[>] x₀, F x = G x) : EqOn F G U :=
  (hF.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hG.analyticOnNhd hU) hUc hx₀
    ((tendsto_ofReal_right x₀).frequently h.frequently)

/-- Identity theorem from an open set. -/
lemma eqOn_of_open {U V : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) (hV : IsOpen V) {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    (hG : DifferentiableOn ℂ G U) (hUV : (U ∩ V).Nonempty) (h : EqOn F G (U ∩ V)) : EqOn F G U := by
  obtain ⟨z, hz⟩ := hUV
  exact (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hU) hUc hz.1
    (h.eventuallyEq_of_mem ((hU.inter hV).mem_nhds hz))

/-- The point of the circle of radius `R` in the direction of `p`. -/
noncomputable def toCircle (R : ℝ) (p : ℂ) : ℂ := ((R / ‖p‖ : ℝ) : ℂ) * p

lemma norm_toCircle {R : ℝ} (hR : 0 < R) {p : ℂ} (hp : p ≠ 0) : ‖toCircle R p‖ = R := by
  have h1 : 0 < ‖p‖ := norm_pos_iff.2 hp
  rw [toCircle, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

lemma norm_sub_toCircle {R : ℝ} {p : ℂ} (hp : p ≠ 0) (h : R ≤ ‖p‖) : ‖p - toCircle R p‖ = ‖p‖ - R := by
  have h1 : 0 < ‖p‖ := norm_pos_iff.2 hp
  have h2 : p - toCircle R p = (((‖p‖ - R) / ‖p‖ : ℝ) : ℂ) * p := by
    have h3 : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    rw [toCircle]; push_cast; field_simp
  rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) h1.le)]
  field_simp

lemma continuousAt_toCircle (R : ℝ) {p : ℂ} (hp : p ≠ 0) : ContinuousAt (toCircle R) p := by
  unfold toCircle
  refine ContinuousAt.mul ?_ continuousAt_id
  exact Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hp))

/-- **A power series has a singular point on its circle of convergence**, in the form: if a function that is analytic in a disc continues
analytically to a neighborhood of every point of the circle, then it continues to a larger disc. -/
theorem exists_larger_disc {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hF : DifferentiableOn ℂ F (ball 0 R))
    (h : ∀ z : ℂ, ‖z‖ = R → ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ ∀ᶠ y in 𝓝[ball 0 R] z, G y = F y) :
    ∃ R' > R, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R') ∧ EqOn G F (ball 0 R) := by
  choose! G hGa hGe using h
  have h1 : ∀ z : ℂ, ‖z‖ = R → ∃ r > 0, DifferentiableOn ℂ (G z) (ball z r) ∧ ∀ y ∈ ball z r ∩ ball 0 R, G z y = F y := by
    intro z hz
    obtain ⟨r₁, hr₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 (hGa z hz).eventually_analyticAt
    obtain ⟨r₂, hr₂, h3⟩ := Metric.mem_nhdsWithin_iff.1 (hGe z hz)
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂,
      fun y hy => (h2 y (ball_subset_ball (min_le_left _ _) hy)).differentiableAt.differentiableWithinAt,
      fun y hy => h3 ⟨ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩⟩
  choose! r hr0 hrd hre using h1
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere (0 : ℂ) R)
    (c := fun z : sphere (0 : ℂ) R => ball (z : ℂ) (r z)) (fun z => isOpen_ball) fun z hz =>
      mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr0 z (by simpa using hz))⟩
  -- around every point of the circle one function on a disc of the radius `δ`
  have h4 : ∀ x : ℂ, ‖x‖ = R → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball x δ) ∧ ∀ y ∈ ball x δ ∩ ball 0 R, g y = F y := by
    intro x hx
    obtain ⟨z, hz⟩ := hleb x (by simpa using hx)
    have hzR : ‖(z : ℂ)‖ = R := mem_sphere_zero_iff_norm.1 z.2
    exact ⟨G z, (hrd z hzR).mono hz, fun y hy => hre z hzR y ⟨hz hy.1, hy.2⟩⟩
  choose! g hgd hge using h4
  set E : ℂ → ℂ := fun p => if ‖p‖ < R then F p else g (toCircle R p) p with hE
  have hE1 : ∀ p, ‖p‖ < R → E p = F p := fun p hp => by rw [hE]; simp only [hp, ite_true]
  have hE2 : ∀ p, ¬ ‖p‖ < R → E p = g (toCircle R p) p := fun p hp => by rw [hE]; simp only [hp, ite_false]
  refine ⟨R + δ, by linarith, E, fun p hp => ?_, fun p hp => hE1 p (mem_ball_zero_iff.1 hp)⟩
  rw [mem_ball_zero_iff] at hp
  rcases lt_or_ge ‖p‖ R with h5 | h5
  · have h6 : E =ᶠ[𝓝 p] F := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h5)] with q hq
      exact hE1 q (mem_ball_zero_iff.1 hq)
    exact (((hF p (mem_ball_zero_iff.2 h5)).differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 h5))).congr_of_eventuallyEq h6).differentiableWithinAt
  · have hp0 : p ≠ 0 := norm_pos_iff.1 (hR.trans_le h5)
    have hx := norm_toCircle hR hp0
    have hpx : p ∈ ball (toCircle R p) δ := by
      rw [mem_ball_iff_norm, norm_sub_toCircle hp0 h5]; linarith
    have key : E =ᶠ[𝓝 p] g (toCircle R p) := by
      have h6 : ∀ᶠ q in 𝓝 p, toCircle R q ∈ ball (toCircle R p) δ :=
        (continuousAt_toCircle R hp0).eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))
      have h7 : ∀ᶠ q in 𝓝 p, q ∈ ball (toCircle R p) δ := isOpen_ball.mem_nhds hpx
      have h8 : ∀ᶠ q in 𝓝 p, q ∈ ball (0 : ℂ) (R + δ) := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)
      filter_upwards [h6, h7, h8, isOpen_ne.mem_nhds hp0] with q h6 h7 h8 hq0
      by_cases h9 : ‖q‖ < R
      · rw [hE1 q h9]; exact (hge _ hx q ⟨h7, mem_ball_zero_iff.2 h9⟩).symm
      · rw [hE2 q h9]
        have hy := norm_toCircle hR hq0
        rw [not_lt] at h9
        rw [mem_ball_zero_iff] at h8
        have hqy : q ∈ ball (toCircle R q) δ := by
          rw [mem_ball_iff_norm, norm_sub_toCircle hq0 h9]; linarith
        have hO : IsOpen (ball (toCircle R q) δ ∩ ball (toCircle R p) δ) := isOpen_ball.inter isOpen_ball
        have hC : IsPreconnected (ball (toCircle R q) δ ∩ ball (toCircle R p) δ) :=
          ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
        -- a point of the smaller disc in both balls
        have hne : ((ball (toCircle R q) δ ∩ ball (toCircle R p) δ) ∩ ball 0 R).Nonempty := by
          have h10 : ContinuousAt (fun s : ℝ => (s : ℂ) * toCircle R q) 1 := by fun_prop
          have h11 : ∀ᶠ s : ℝ in 𝓝 1, (s : ℂ) * toCircle R q ∈ ball (toCircle R q) δ ∩ ball (toCircle R p) δ := by
            refine h10.eventually (hO.mem_nhds ?_)
            beta_reduce
            rw [Complex.ofReal_one, one_mul]
            exact ⟨mem_ball_self hδ, h6⟩
          have h12 : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < s ∧ s < 1 := by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs1 hs2
            exact ⟨hs2, hs1⟩
          obtain ⟨s, hs1, hs2, hs3⟩ := ((h11.filter_mono nhdsWithin_le_nhds).and h12).exists
          refine ⟨_, hs1, ?_⟩
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs2, hy]
          nlinarith
        exact eqOn_of_open hO hC isOpen_ball ((hgd _ hy).mono inter_subset_left) ((hgd _ hx).mono inter_subset_right) hne
          (fun y hy' => (hge _ hy y ⟨hy'.1.1, hy'.2⟩).trans (hge _ hx y ⟨hy'.1.2, hy'.2⟩).symm) ⟨hqy, h7⟩
    exact ((((hgd _ hx) p hpx).differentiableAt (isOpen_ball.mem_nhds hpx)).congr_of_eventuallyEq key).differentiableWithinAt

end Identity


/-! ### The facts (i)–(iii) -/

section Facts

/-- The wedge `W₊`: `|arg z| < π/(2Δ)`, `z ≠ 0`, Eq. (7.3). -/
def wedgeP (Δ : ℝ) : Set ℂ := {z | z ≠ 0 ∧ |z.arg| < Real.pi / (2 * Δ)}

/-- The wedge `W₋`: `|arg (-z)| < π/(2Δ)`, `z ≠ 0`, Eq. (7.3). -/
def wedgeM (Δ : ℝ) : Set ℂ := {z | -z ∈ wedgeP Δ}

/-- The point `s i` is a singular point of the function `M`, which is given for `Re h > 0`: no function that is analytic at this point agrees with
`M` at the points with `Re h > 0` near it. -/
def SingularEdge (M : ℂ → ℂ) (s : ℝ) : Prop :=
  ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G (s * Complex.I) ∧ ∀ᶠ h in 𝓝[{h : ℂ | 0 < h.re}] (s * Complex.I), G h = M h

/-- The facts (i)–(iii) on a magnet near its critical point. `f` is the scaling function, and `M(t,h) = h^(β/Δ) f(t h^(-1/Δ))` is the magnetization at
the reduced temperature `t` and the field `h > 0`, Eq. (7.1). -/
structure Facts (β Δ xe : ℝ) (f : ℝ → ℝ) : Prop where
  /-- (i) For every real `t` the function `M(t,·)` continues analytically to `Re h > 0` and has a positive real part there. -/
  lee_yang : ∀ t : ℝ, ∃ M : ℂ → ℂ, DifferentiableOn ℂ M {h : ℂ | 0 < h.re} ∧ (∀ h : ℂ, 0 < h.re → 0 < (M h).re) ∧
    ∀ h : ℝ, 0 < h → M h = ((h ^ (β / Δ) * f (t * h ^ (-1 / Δ)) : ℝ) : ℂ)
  /-- (ii) At fixed `h > 0` nothing happens at the critical temperature: `f` is analytic at `z = 0`. -/
  isotherm : ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ x : ℝ in 𝓝 0, F x = (f x : ℂ)
  /-- (iii) For `t > 0` the function `M(t,·)` is analytic for `|h| < xe t^Δ` and singular at the edges `h = ± i xe t^Δ`. -/
  edges : ∀ t : ℝ, 0 < t → ∃ M : ℂ → ℂ, DifferentiableOn ℂ M ({h : ℂ | 0 < h.re} ∪ ball 0 (xe * t ^ Δ)) ∧
    (∀ h : ℝ, 0 < h → M h = ((h ^ (β / Δ) * f (t * h ^ (-1 / Δ)) : ℝ) : ℂ)) ∧
    ∀ s : ℝ, |s| = xe * t ^ Δ → SingularEdge M s

end Facts

/-! ### The logarithm of the field as a variable -/

section LogField

lemma isOpen_halfPlane : IsOpen {h : ℂ | 0 < h.re} := isOpen_lt continuous_const Complex.continuous_re

/-- The strip `|Im w - a| < π/2`. -/
def strip (a : ℝ) : Set ℂ := {w | |w.im - a| < Real.pi / 2}

lemma isOpen_strip (a : ℝ) : IsOpen (strip a) :=
  isOpen_lt ((Complex.continuous_im.sub continuous_const).abs) continuous_const

lemma convex_strip (a : ℝ) : Convex ℝ (strip a) := by
  have h1 : strip a = {w : ℂ | a - Real.pi / 2 < w.im} ∩ {w : ℂ | w.im < a + Real.pi / 2} := by
    ext w
    constructor
    · intro h
      have h2 := abs_lt.1 (show |w.im - a| < Real.pi / 2 from h)
      exact ⟨show a - Real.pi / 2 < w.im by linarith, show w.im < a + Real.pi / 2 by linarith⟩
    · rintro ⟨h2, h3⟩
      have h2' : a - Real.pi / 2 < w.im := h2
      have h3' : w.im < a + Real.pi / 2 := h3
      change |w.im - a| < Real.pi / 2
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  rw [h1]
  exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)

lemma exp_re_pos {w : ℂ} (hw : w ∈ strip 0) : 0 < (Complex.exp w).re := by
  have h1 := abs_lt.1 (show |w.im - 0| < Real.pi / 2 from hw)
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

lemma log_mem_strip {h : ℂ} (hh : 0 < h.re) : Complex.log h ∈ strip 0 := by
  have h1 : |h.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hh)
  change |(Complex.log h).im - 0| < Real.pi / 2
  rwa [sub_zero, Complex.log_im]

/-- The two branches of the magnetization as functions of `w = log h`, near `h = ∞`: `e^(w β/Δ) F₀(± e^(-w/Δ))`. -/
noncomputable def far (β Δ : ℝ) (F₀ : ℂ → ℂ) (σ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (w * (β / Δ : ℝ)) * F₀ (σ * Complex.exp (-(w * (1 / Δ : ℝ))))

lemma norm_exp_far (Δ : ℝ) (w : ℂ) : ‖Complex.exp (-(w * (1 / Δ : ℝ)))‖ = Real.exp (-(w.re * (1 / Δ))) := by
  rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]

/-- The half-plane of `w` that corresponds to the disc `|z| < r`. -/
def farSet (Δ r : ℝ) : Set ℂ := {w | Real.exp (-(w.re * (1 / Δ))) < r}

lemma isOpen_farSet (Δ r : ℝ) : IsOpen (farSet Δ r) :=
  isOpen_lt (Real.continuous_exp.comp ((Complex.continuous_re.mul continuous_const).neg)) continuous_const

lemma convex_farSet (Δ : ℝ) {r : ℝ} (hr : 0 < r) : Convex ℝ (farSet Δ r) := by
  have h1 : farSet Δ r = {w : ℂ | -(w.re * (1 / Δ)) < Real.log r} := by
    ext w
    exact (Real.lt_log_iff_exp_lt hr).symm
  rw [h1]
  intro w hw w' hw' a b ha hb hab
  have hw1 : -(w.re * (1 / Δ)) < Real.log r := hw
  have hw2 : -(w'.re * (1 / Δ)) < Real.log r := hw'
  change -((a • w + b • w').re * (1 / Δ)) < Real.log r
  rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  have h2 : -((a * w.re + b * w'.re) * (1 / Δ)) = a * -(w.re * (1 / Δ)) + b * -(w'.re * (1 / Δ)) := by ring
  rw [h2]
  rcases ha.eq_or_lt with ha0 | ha0
  · have hb1 : b = 1 := by linarith
    rw [← ha0, hb1]; linarith
  · have h3 := mul_lt_mul_of_pos_left hw1 ha0
    have h4 := mul_le_mul_of_nonneg_left hw2.le hb
    have h5 : a * Real.log r + b * Real.log r = Real.log r := by rw [← add_mul, hab, one_mul]
    linarith

lemma differentiableOn_far {β Δ r : ℝ} {F₀ : ℂ → ℂ} (hF₀ : DifferentiableOn ℂ F₀ (ball 0 r)) {σ : ℝ} (hσ : |σ| = 1) :
    DifferentiableOn ℂ (far β Δ F₀ σ) (farSet Δ r) := by
  have h1 : Differentiable ℂ fun w : ℂ => (σ : ℂ) * Complex.exp (-(w * (1 / Δ : ℝ))) := by fun_prop
  have h2 : Differentiable ℂ fun w : ℂ => Complex.exp (w * (β / Δ : ℝ)) := by fun_prop
  refine h2.differentiableOn.mul (hF₀.comp h1.differentiableOn fun w hw => ?_)
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ, one_mul, norm_exp_far]
  exact hw

/-- For real `w = log h` the branch is `M(± 1, h)`. -/
lemma far_real {β Δ : ℝ} {f : ℝ → ℝ} {F₀ : ℂ → ℂ} (σ u : ℝ)
    (hu : F₀ ((σ * Real.exp (-(u * (1 / Δ))) : ℝ) : ℂ) = (f (σ * Real.exp (-(u * (1 / Δ)))) : ℂ)) :
    far β Δ F₀ σ u = (((Real.exp u) ^ (β / Δ) * f (σ * (Real.exp u) ^ (-1 / Δ)) : ℝ) : ℂ) := by
  have h1 : (Real.exp u) ^ (-1 / Δ) = Real.exp (-(u * (1 / Δ))) := by
    rw [← Real.exp_mul]; congr 1; ring
  have h2 : (Real.exp u) ^ (β / Δ) = Real.exp (u * (β / Δ)) := by rw [← Real.exp_mul]
  have h3 : (σ : ℂ) * Complex.exp (-((u : ℂ) * (1 / Δ : ℝ))) = ((σ * Real.exp (-(u * (1 / Δ))) : ℝ) : ℂ) := by push_cast; rfl
  rw [far, h3, hu, h1, h2]; push_cast; rfl

/-- Near `h = ∞` the magnetization is given by the function `F₀` of the isotherm. -/
lemma eq_far {β Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) {f : ℝ → ℝ} {F₀ : ℂ → ℂ} (hF₀ : DifferentiableOn ℂ F₀ (ball 0 r))
    (hf : ∀ᶠ x : ℝ in 𝓝 0, F₀ x = (f x : ℂ)) {σ : ℝ} (hσ : |σ| = 1) {M : ℂ → ℂ} (hM : DifferentiableOn ℂ M {h : ℂ | 0 < h.re})
    (hMf : ∀ h : ℝ, 0 < h → M h = ((h ^ (β / Δ) * f (σ * h ^ (-1 / Δ)) : ℝ) : ℂ)) {w : ℂ} (hw : w ∈ strip 0) (hw' : w ∈ farSet Δ r) :
    M (Complex.exp w) = far β Δ F₀ σ w := by
  have hU : IsOpen (strip 0 ∩ farSet Δ r) := (isOpen_strip 0).inter (isOpen_farSet Δ r)
  have hUc : IsPreconnected (strip 0 ∩ farSet Δ r) := ((convex_strip 0).inter (convex_farSet Δ hr)).isPreconnected
  have h1 : DifferentiableOn ℂ (fun w => M (Complex.exp w)) (strip 0 ∩ farSet Δ r) :=
    hM.comp Complex.differentiable_exp.differentiableOn fun w hw => exp_re_pos hw.1
  have h2 := (differentiableOn_far (β := β) (Δ := Δ) hF₀ hσ).mono (inter_subset_right (s := strip 0))
  -- real points with large `w`
  have h3 : Tendsto (fun u : ℝ => Real.exp (-(u * (1 / Δ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (by positivity)))
  have h4 : ∀ᶠ u : ℝ in atTop, Real.exp (-(u * (1 / Δ))) < r := h3.eventually (gt_mem_nhds hr)
  have h5 : ∀ᶠ u : ℝ in atTop, F₀ ((σ * Real.exp (-(u * (1 / Δ))) : ℝ) : ℂ) = (f (σ * Real.exp (-(u * (1 / Δ)))) : ℂ) := by
    have h6 := h3.const_mul σ
    rw [mul_zero] at h6
    exact h6.eventually hf
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1 (h4.and h5)
  have h0 : ((u₀ : ℝ) : ℂ) ∈ strip 0 ∩ farSet Δ r := by
    refine ⟨?_, ?_⟩
    · change |((u₀ : ℝ) : ℂ).im - 0| < Real.pi / 2
      rw [Complex.ofReal_im, sub_zero, abs_zero]; positivity
    · exact (hu₀ u₀ le_rfl).1
  refine eqOn_of_real hU hUc h1 h2 h0 ?_ ⟨hw, hw'⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u₀ < u := hu
  rw [far_real σ u (hu₀ u hu'.le).2, ← Complex.ofReal_exp, hMf _ (Real.exp_pos u)]

/-- One turn from `z` to `-z`: `log h` changes by `i π Δ`. -/
lemma far_turn {β Δ : ℝ} (hΔ : Δ ≠ 0) (F₀ : ℂ → ℂ) (w : ℂ) :
    far β Δ F₀ (-1) (w + ((Real.pi * Δ : ℝ) : ℂ) * Complex.I) = Complex.exp (((Real.pi * β : ℝ) : ℂ) * Complex.I) * far β Δ F₀ 1 w := by
  have hΔ' : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ
  have h1 : (w + ((Real.pi * Δ : ℝ) : ℂ) * Complex.I) * (β / Δ : ℝ) = ((Real.pi * β : ℝ) : ℂ) * Complex.I + w * (β / Δ : ℝ) := by
    push_cast; field_simp; ring
  have h2 : -((w + ((Real.pi * Δ : ℝ) : ℂ) * Complex.I) * (1 / Δ : ℝ)) = -(w * (1 / Δ : ℝ)) - Real.pi * Complex.I := by
    push_cast; field_simp; ring
  rw [far, far, h1, h2, Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I]
  push_cast
  rw [show (-1 : ℂ) * (Complex.exp (-(w * (1 / (Δ : ℂ)))) / -1) = 1 * Complex.exp (-(w * (1 / (Δ : ℂ)))) by ring]
  ring

end LogField

end YangLeeEdge

open scoped ComplexConjugate ENNReal

namespace YangLeeEdge

/-! ### The direction of the edge -/

section Position

variable {β Δ xe : ℝ} {f : ℝ → ℝ}

lemma mem_strip {a : ℝ} {w : ℂ} : w ∈ strip a ↔ |w.im - a| < Real.pi / 2 := Iff.rfl

lemma mem_farSet {Δ r : ℝ} {w : ℂ} : w ∈ farSet Δ r ↔ Real.exp (-(w.re * (1 / Δ))) < r := Iff.rfl

lemma edge_mem_slitPlane {s : ℝ} (hs : s ≠ 0) : (s : ℂ) * Complex.I ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact hs

lemma log_neg_edge (hxe : 0 < xe) : Complex.log (((-xe : ℝ) : ℂ) * Complex.I) = Real.log xe + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
  have h1 : ((-xe : ℝ) : ℂ) * Complex.I = (xe : ℂ) * -Complex.I := by push_cast; ring
  rw [h1, Complex.log, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxe, norm_neg, Complex.norm_I, mul_one,
    Complex.arg_real_mul _ hxe, Complex.arg_neg_I]

/-- The shift of `w = log h` for one turn from `z` to `-z`. -/
noncomputable def turn (Δ : ℝ) : ℂ := ((Real.pi * Δ : ℝ) : ℂ) * Complex.I

lemma turn_im (Δ : ℝ) (w : ℂ) : (w + turn Δ).im = w.im + Real.pi * Δ := by
  rw [turn, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]

lemma turn_re (Δ : ℝ) (w : ℂ) : (w + turn Δ).re = w.re := by
  rw [turn, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

lemma turn_mem_strip {Δ : ℝ} {w : ℂ} (a : ℝ) : w + turn Δ ∈ strip a ↔ w ∈ strip (a - Real.pi * Δ) := by
  rw [mem_strip, mem_strip, turn_im, show w.im + Real.pi * Δ - a = w.im - (a - Real.pi * Δ) by ring]

/-- An analytic function of `log h + c` is analytic in `h`. -/
lemma analyticAt_log_comp {T : Set ℂ} (hT : IsOpen T) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G T) {c h₀ : ℂ} (h₀s : h₀ ∈ Complex.slitPlane)
    (h₀T : Complex.log h₀ + c ∈ T) : AnalyticAt ℂ (fun h => G (Complex.log h + c)) h₀ := by
  have h1 : AnalyticAt ℂ G (Complex.log h₀ + c) := hG.analyticAt (hT.mem_nhds h₀T)
  exact AnalyticAt.comp (g := G) (f := fun h => Complex.log h + c) h1 ((analyticAt_clog h₀s).add analyticAt_const)

lemma eventually_log_mem {T : Set ℂ} (hT : IsOpen T) {c h₀ : ℂ} (h₀s : h₀ ∈ Complex.slitPlane) (h₀T : Complex.log h₀ + c ∈ T) :
    ∀ᶠ h in 𝓝 h₀, Complex.log h + c ∈ T := by
  have h1 : ContinuousAt (fun h => Complex.log h + c) h₀ := ((differentiableAt_id.clog h₀s).continuousAt).add continuousAt_const
  exact h1.eventually (hT.mem_nhds h₀T)

lemma differentiableOn_exp_comp {M : ℂ → ℂ} (hM : DifferentiableOn ℂ M {h : ℂ | 0 < h.re}) (c : ℂ) {T : Set ℂ}
    (hT : ∀ w ∈ T, w + c ∈ strip 0) : DifferentiableOn ℂ (fun w => M (Complex.exp (w + c))) T := by
  have h1 : Differentiable ℂ fun w : ℂ => Complex.exp (w + c) := by fun_prop
  have h2 : MapsTo (fun w : ℂ => Complex.exp (w + c)) T {h : ℂ | 0 < h.re} := fun w hw => exp_re_pos (hT w hw)
  exact hM.comp h1.differentiableOn h2

/-- **One turn.** If the functions `M(1,·)` and `M(-1,·)` are both given by one function `F₀` of `z` near `z = 0`, then the first one is the
continuation of the second one by one turn, wherever both are analytic. -/
lemma turn_eq {r : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ < 1) (hr : 0 < r) {F₀ Mp Mm : ℂ → ℂ} (hF₀ : DifferentiableOn ℂ F₀ (ball 0 r))
    (hf : ∀ᶠ x : ℝ in 𝓝 0, F₀ x = (f x : ℂ)) (hMp : DifferentiableOn ℂ Mp {h : ℂ | 0 < h.re})
    (hMpf : ∀ h : ℝ, 0 < h → Mp h = ((h ^ (β / Δ) * f (1 * h ^ (-1 / Δ)) : ℝ) : ℂ)) (hMm : DifferentiableOn ℂ Mm {h : ℂ | 0 < h.re})
    (hMmf : ∀ h : ℝ, 0 < h → Mm h = ((h ^ (β / Δ) * f (-1 * h ^ (-1 / Δ)) : ℝ) : ℂ)) :
    EqOn (fun w => Mp (Complex.exp (w + 0))) (fun w => Complex.exp (-(((Real.pi * β : ℝ) : ℂ) * Complex.I)) * Mm (Complex.exp (w + turn Δ)))
      (strip 0 ∩ strip (0 - Real.pi * Δ)) := by
  have hpi := Real.pi_pos
  have hpd : 0 < Real.pi * Δ := by positivity
  have hpd1 : Real.pi * Δ < Real.pi := by nlinarith
  have hU : IsOpen (strip 0 ∩ strip (0 - Real.pi * Δ)) := (isOpen_strip _).inter (isOpen_strip _)
  have hUc : IsPreconnected (strip 0 ∩ strip (0 - Real.pi * Δ)) := ((convex_strip _).inter (convex_strip _)).isPreconnected
  have h1 : DifferentiableOn ℂ (fun w => Mp (Complex.exp (w + 0))) (strip 0 ∩ strip (0 - Real.pi * Δ)) :=
    differentiableOn_exp_comp hMp 0 fun w hw => by rw [add_zero]; exact hw.1
  have h2 : DifferentiableOn ℂ (fun w => Complex.exp (-(((Real.pi * β : ℝ) : ℂ) * Complex.I)) * Mm (Complex.exp (w + turn Δ)))
      (strip 0 ∩ strip (0 - Real.pi * Δ)) :=
    (differentiableOn_exp_comp hMm (turn Δ) (T := strip 0 ∩ strip (0 - Real.pi * Δ)) fun w hw => (turn_mem_strip 0).2 hw.2).const_mul _
  refine eqOn_of_open hU hUc (isOpen_farSet Δ r) h1 h2 ?_ fun w hw => ?_
  · have hre : (((-(Δ * Real.log (r / 2)) : ℝ) : ℂ) + ((-(Real.pi * Δ / 2) : ℝ) : ℂ) * Complex.I).re = -(Δ * Real.log (r / 2)) := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    have him : (((-(Δ * Real.log (r / 2)) : ℝ) : ℂ) + ((-(Real.pi * Δ / 2) : ℝ) : ℂ) * Complex.I).im = -(Real.pi * Δ / 2) := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    refine ⟨((-(Δ * Real.log (r / 2)) : ℝ) : ℂ) + ((-(Real.pi * Δ / 2) : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_strip, him, abs_lt]; constructor <;> linarith
    · rw [mem_strip, him, abs_lt]; constructor <;> linarith
    · rw [mem_farSet, hre, show -(-(Δ * Real.log (r / 2)) * (1 / Δ)) = Real.log (r / 2) by field_simp, Real.exp_log (by positivity)]
      linarith
  · obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw
    have hw4 : w + turn Δ ∈ farSet Δ r := by rw [mem_farSet, turn_re]; exact hw3
    have e1 := eq_far (β := β) hΔ hr hF₀ hf abs_one hMp hMpf hw1 hw3
    have e2 := eq_far (β := β) hΔ hr hF₀ hf (by rw [abs_neg, abs_one]) hMm hMmf ((turn_mem_strip 0).2 hw2) hw4
    have e3 := far_turn (β := β) hΔ.ne' F₀ w
    rw [add_zero, e1, e2, turn, e3, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- **The facts require `Δ ≥ 1`**: otherwise the edge would lie in the region that is analytic by the theorem of Lee and Yang for `t < 0`. -/
theorem one_le_Delta (hΔ : 0 < Δ) (hxe : 0 < xe) (h : Facts β Δ xe f) : 1 ≤ Δ := by
  by_contra hlt
  push Not at hlt
  have hpi := Real.pi_pos
  have hpd : 0 < Real.pi * Δ := by positivity
  have hpd1 : Real.pi * Δ < Real.pi := by nlinarith
  obtain ⟨Mp, hMp0, hMpf, hsing⟩ := h.edges 1 one_pos
  have hMp : DifferentiableOn ℂ Mp {h : ℂ | 0 < h.re} := hMp0.mono subset_union_left
  obtain ⟨Mm, hMm, -, hMmf⟩ := h.lee_yang (-1)
  obtain ⟨F₀, hF₀, hf⟩ := h.isotherm
  obtain ⟨r, hr, hF₀r⟩ := Metric.eventually_nhds_iff_ball.1 hF₀.eventually_analyticAt
  have hF₀d : DifferentiableOn ℂ F₀ (ball 0 r) := fun z hz => (hF₀r z hz).differentiableAt.differentiableWithinAt
  have hturn := turn_eq hΔ hlt hr hF₀d hf hMp hMpf hMm hMmf
  refine hsing (-xe) (by rw [abs_neg, abs_of_pos hxe, Real.one_rpow, mul_one])
    ⟨fun h => Complex.exp (-(((Real.pi * β : ℝ) : ℂ) * Complex.I)) * Mm (Complex.exp (Complex.log h + turn Δ)), ?_, ?_⟩
  all_goals
    have hs := edge_mem_slitPlane (neg_ne_zero.2 hxe.ne')
    have hT : Complex.log (((-xe : ℝ) : ℂ) * Complex.I) + turn Δ ∈ strip 0 := by
      rw [turn_mem_strip, mem_strip, log_neg_edge hxe, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, abs_lt]
      constructor <;> linarith
  · refine analyticAt_const.mul ?_
    have h1 := differentiableOn_exp_comp hMm 0 (T := strip 0) fun w hw => by rw [add_zero]; exact hw
    have h2 := analyticAt_log_comp (isOpen_strip 0) h1 hs hT
    simpa only [add_zero] using h2
  · filter_upwards [nhdsWithin_le_nhds (eventually_log_mem (isOpen_strip 0) hs hT), self_mem_nhdsWithin] with h h1 h2
    have h3 : 0 < h.re := h2
    have h4 := hturn ⟨log_mem_strip h3, (turn_mem_strip 0).1 h1⟩
    beta_reduce at h4
    have h5 : h ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at h3; exact lt_irrefl _ h3
    rw [← h4, add_zero, Complex.exp_log h5]

/-- **Part (a).** The function `f` does not continue analytically to a disc that is larger than `|ze| = xe^(-1/Δ)`. -/
theorem radius_le (hΔ : 0 < Δ) (hxe : 0 < xe) (h : Facts β Δ xe f) {r : ℝ} (hr : 0 < r) {F₀ : ℂ → ℂ}
    (hF₀ : DifferentiableOn ℂ F₀ (ball 0 r)) (hf : ∀ᶠ x : ℝ in 𝓝 0, F₀ x = (f x : ℂ)) : r ≤ xe ^ (-1 / Δ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨Mp, hMp0, hMpf, hsing⟩ := h.edges 1 one_pos
  have hMp : DifferentiableOn ℂ Mp {h : ℂ | 0 < h.re} := hMp0.mono subset_union_left
  have hs := edge_mem_slitPlane (neg_ne_zero.2 hxe.ne')
  have hT : Complex.log (((-xe : ℝ) : ℂ) * Complex.I) + 0 ∈ farSet Δ r := by
    rw [add_zero, mem_farSet, log_neg_edge hxe, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    refine lt_of_eq_of_lt ?_ hlt
    rw [Real.rpow_def_of_pos hxe]; congr 1; ring
  refine hsing (-xe) (by rw [abs_neg, abs_of_pos hxe, Real.one_rpow, mul_one]) ⟨fun h => far β Δ F₀ 1 (Complex.log h + 0),
    analyticAt_log_comp (isOpen_farSet Δ r) (differentiableOn_far hF₀ abs_one) hs hT, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (eventually_log_mem (isOpen_farSet Δ r) hs hT), self_mem_nhdsWithin] with h h1 h2
  have h3 : 0 < h.re := h2
  rw [add_zero] at h1 ⊢
  have h5 : h ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at h3; exact lt_irrefl _ h3
  rw [← eq_far (β := β) hΔ hr hF₀ hf abs_one hMp hMpf (log_mem_strip h3) h1, Complex.exp_log h5]

end Position


section PositionMain

variable {β Δ xe : ℝ} {f : ℝ → ℝ}

/-- The scaling function `f₋` of the phase below the critical temperature: `M(t,h) = |t|^β f₋(h/|t|^Δ)` for `t < 0`. -/
noncomputable def fminus (β Δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := x ^ (β / Δ) * f (-x ^ (-1 / Δ))

lemma wedgeP_subset (hΔ : 1 ≤ Δ) : wedgeP Δ ⊆ {z : ℂ | 0 < z.re} := by
  intro z hz
  have h1 : Real.pi / (2 * Δ) ≤ Real.pi / 2 := by
    have := Real.pi_pos
    exact div_le_div_of_nonneg_left this.le two_pos (by linarith)
  rcases Complex.abs_arg_lt_pi_div_two_iff.1 (hz.2.trans_le h1) with h2 | h2
  · exact h2
  · exact absurd h2 hz.1

lemma isOpen_wedgeP (hΔ : 1 ≤ Δ) : IsOpen (wedgeP Δ) := by
  have h1 : wedgeP Δ = Complex.slitPlane ∩ (fun z : ℂ => |z.arg|) ⁻¹' Iio (Real.pi / (2 * Δ)) := by
    ext z
    constructor
    · intro hz; exact ⟨Or.inl (wedgeP_subset hΔ hz), hz.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Complex.slitPlane_ne_zero h1, h2⟩
  rw [h1]
  refine ContinuousOn.isOpen_inter_preimage (fun z hz => ?_) Complex.isOpen_slitPlane isOpen_Iio
  exact (Complex.continuousAt_arg hz).abs.continuousWithinAt

lemma isOpen_wedgeM (hΔ : 1 ≤ Δ) : IsOpen (wedgeM Δ) := (isOpen_wedgeP hΔ).preimage continuous_neg

/-- The function of `z` in a wedge that belongs to a function `M` of the field: `z^β M(z^(-Δ))`. -/
noncomputable def ofField (β Δ : ℝ) (M : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.log z * (β : ℝ)) * M (Complex.exp (Complex.log z * ((-Δ : ℝ) : ℂ)))

lemma log_mul_mem_strip (hΔ : 0 < Δ) {z : ℂ} (hz : z ∈ wedgeP Δ) : Complex.log z * ((-Δ : ℝ) : ℂ) ∈ strip 0 := by
  rw [mem_strip, Complex.im_mul_ofReal, Complex.log_im, sub_zero, abs_mul, abs_neg, abs_of_pos hΔ]
  have h1 := mul_lt_mul_of_pos_right hz.2 hΔ
  have h2 : Real.pi / (2 * Δ) * Δ = Real.pi / 2 := by field_simp
  rwa [h2] at h1

lemma differentiableOn_ofField (hΔ : 1 ≤ Δ) (β : ℝ) {M : ℂ → ℂ} (hM : DifferentiableOn ℂ M {h : ℂ | 0 < h.re}) :
    DifferentiableOn ℂ (ofField β Δ M) (wedgeP Δ) := by
  have h1 : DifferentiableOn ℂ Complex.log (wedgeP Δ) := fun z hz =>
    (differentiableAt_id.clog (Or.inl (wedgeP_subset hΔ hz))).differentiableWithinAt
  refine ((h1.mul_const _).cexp).mul (hM.comp (h1.mul_const _).cexp fun z hz => ?_)
  exact exp_re_pos (log_mul_mem_strip (by linarith) hz)

/-- In the wedge the function is `f`, for real `z > 0`. -/
lemma ofField_real (hΔ : 0 < Δ) {σ : ℝ} {M : ℂ → ℂ} (hMf : ∀ h : ℝ, 0 < h → M h = ((h ^ (β / Δ) * f (σ * h ^ (-1 / Δ)) : ℝ) : ℂ))
    {x : ℝ} (hx : 0 < x) : ofField β Δ M x = (f (σ * x) : ℂ) := by
  have h1 : Complex.exp (Complex.log (x : ℂ) * ((-Δ : ℝ) : ℂ)) = ((x ^ (-Δ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hx.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hx]
  have h2 : Complex.exp (Complex.log (x : ℂ) * (β : ℝ)) = ((x ^ β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hx.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hx]
  have h3 : (x ^ (-Δ)) ^ (-1 / Δ) = x := by
    rw [← Real.rpow_mul hx.le, show -Δ * (-1 / Δ) = 1 by field_simp, Real.rpow_one]
  have h4 : (x ^ (-Δ)) ^ (β / Δ) = x ^ (-β) := by
    rw [← Real.rpow_mul hx.le]; congr 1; field_simp
  rw [ofField, h1, h2, hMf _ (Real.rpow_pos_of_pos hx _), h3, h4, ← Complex.ofReal_mul, ← mul_assoc, ← Real.rpow_add hx, add_neg_cancel,
    Real.rpow_zero, one_mul]

/-- In the disc of convergence the functions of the wedges agree with the sum of the power series. -/
lemma ofField_eq (hΔ : 1 ≤ Δ) {r : ℝ} (hr : 0 < r) {F₀ : ℂ → ℂ} (hF₀ : DifferentiableOn ℂ F₀ (ball 0 r))
    (hf : ∀ᶠ x : ℝ in 𝓝 0, F₀ x = (f x : ℂ)) {σ : ℝ} (hσ : |σ| = 1) {M : ℂ → ℂ} (hM : DifferentiableOn ℂ M {h : ℂ | 0 < h.re})
    (hMf : ∀ h : ℝ, 0 < h → M h = ((h ^ (β / Δ) * f (σ * h ^ (-1 / Δ)) : ℝ) : ℂ)) {z : ℂ} (hz : z ∈ wedgeP Δ) (hz' : ‖z‖ < r) :
    ofField β Δ M z = F₀ (σ * z) := by
  have hΔ0 : 0 < Δ := by linarith
  have hΔ' : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ0.ne'
  have h1 : -((Complex.log z * ((-Δ : ℝ) : ℂ)) * (1 / Δ : ℝ)) = Complex.log z := by push_cast; field_simp
  have h2 : Complex.log z * ((-Δ : ℝ) : ℂ) ∈ farSet Δ r := by
    rw [mem_farSet, ← norm_exp_far, h1, Complex.exp_log hz.1]; exact hz'
  have h3 : Complex.log z * (β : ℝ) + Complex.log z * ((-Δ : ℝ) : ℂ) * (β / Δ : ℝ) = 0 := by push_cast; field_simp; ring
  rw [ofField, eq_far (β := β) hΔ0 hr hF₀ hf hσ hM hMf (log_mul_mem_strip hΔ0 hz) h2, far, h1, Complex.exp_log hz.1, ← mul_assoc,
    ← Complex.exp_add, h3, Complex.exp_zero, one_mul]

/-- **Theorem 5: the direction of the Yang–Lee edge below the critical temperature.** The hypotheses are the facts (i)–(iii). Conclusion: `Δ ≥ 1`, and
the scaling function `f` continues to an analytic function `F` on `W₊ ∪ W₋ ∪ {|z| < R}`, where `R` is the radius of convergence of its Taylor series at
`z = 0`, with the following properties.
* (a) `0 < R ≤ |ze| = xe^(-1/Δ)`.
* (b) `f₋` continues analytically from `x > 0` through large `|x|` to the sector `|arg x - πΔ| < π/2`. In the variable `w = log x` the domain consists
  of the strip `|Im w| < π/2`, the half-plane `Re w > -Δ log R` and the strip `|Im w - πΔ| < π/2`. The point `x = xe exp (iπ(Δ - 1/2))`
  on the boundary of this sector is singular.
* (c) There is a singular point `z₁` with `|z₁| = R` outside the wedges. (For `R < |ze|` it is not an edge.) -/
theorem position (hΔ : 0 < Δ) (hxe : 0 < xe) (h : Facts β Δ xe f) : 1 ≤ Δ ∧ ∃ (F : ℂ → ℂ) (R : ℝ),
    DifferentiableOn ℂ F (wedgeP Δ ∪ wedgeM Δ ∪ ball 0 R) ∧ (∀ x : ℝ, F x = (f x : ℂ)) ∧
    (∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt F p 0 ∧ p.radius = ENNReal.ofReal R) ∧
    (0 < R ∧ R ≤ xe ^ (-1 / Δ)) ∧
    (∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (strip 0 ∪ {w | -Δ * Real.log R < w.re} ∪ strip (Real.pi * Δ)) ∧
      (∀ x : ℝ, 0 < x → Φ (Real.log x) = (fminus β Δ f x : ℂ)) ∧
      ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G (Real.log xe + ((Real.pi * (Δ - 1 / 2) : ℝ) : ℂ) * Complex.I) ∧
        ∀ᶠ w in 𝓝[strip (Real.pi * Δ)] (Real.log xe + ((Real.pi * (Δ - 1 / 2) : ℝ) : ℂ) * Complex.I), G w = Φ w) ∧
    ∃ z₁ : ℂ, ‖z₁‖ = R ∧ z₁ ∉ wedgeP Δ ∧ z₁ ∉ wedgeM Δ ∧
      ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G z₁ ∧ ∀ᶠ z in 𝓝[ball 0 R] z₁, G z = F z := by
  classical
  have hΔ1 := one_le_Delta hΔ hxe h
  refine ⟨hΔ1, ?_⟩
  have hpi := Real.pi_pos
  obtain ⟨Mp, hMp0, hMpf, hsing⟩ := h.edges 1 one_pos
  have hMp : DifferentiableOn ℂ Mp {h : ℂ | 0 < h.re} := hMp0.mono subset_union_left
  obtain ⟨Mm, hMm, -, hMmf⟩ := h.lee_yang (-1)
  obtain ⟨F₀, hF₀, hf⟩ := h.isotherm
  obtain ⟨p, hp⟩ := hF₀
  have hB : 0 < xe ^ (-1 / Δ) := Real.rpow_pos_of_pos hxe _
  have hp0 : 0 < p.radius := hp.radius_pos
  have hsum := p.hasFPowerSeriesOnBall hp0
  -- the sum of the series is `f` near zero
  have hf₁ : ∀ᶠ x : ℝ in 𝓝 0, p.sum x = (f x : ℂ) := by
    obtain ⟨r', hr'⟩ := hp
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.eball (0 : ℂ) r' := Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr'.r_pos)
    have h2 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) := by
      have := Complex.continuous_ofReal.tendsto 0; rwa [Complex.ofReal_zero] at this
    filter_upwards [h2.eventually h1, hf] with x hx1 hx2
    have h3 := hr'.sum hx1
    rw [zero_add] at h3
    rw [← h3, hx2]
  have hpd : ∀ r : ℝ, ENNReal.ofReal r ≤ p.radius → DifferentiableOn ℂ p.sum (ball 0 r) := fun r hr => by
    rw [← Metric.eball_ofReal]
    exact (hsum.differentiableOn).mono (Metric.eball_subset_eball hr)
  -- (a)
  have hrad : p.radius ≤ ENNReal.ofReal (xe ^ (-1 / Δ)) := by
    by_contra h1
    push Not at h1
    obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h1
    have hq3 : xe ^ (-1 / Δ) < q := by
      rw [← ENNReal.ofReal_coe_nnreal] at hq1
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hB.le).1 hq1
    have h2 := radius_le hΔ hxe h (hB.trans hq3) (hpd q (by rw [ENNReal.ofReal_coe_nnreal]; exact hq2.le)) hf₁
    linarith
  have htop : p.radius ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrad
  set R : ℝ := p.radius.toReal with hR
  have hRp : p.radius = ENNReal.ofReal R := (ENNReal.ofReal_toReal htop).symm
  have hR0 : 0 < R := ENNReal.toReal_pos hp0.ne' htop
  have hRB : R ≤ xe ^ (-1 / Δ) := ENNReal.toReal_le_of_le_ofReal hB.le hrad
  have hF₁ : DifferentiableOn ℂ p.sum (ball 0 R) := hpd R hRp.ge
  -- the global function
  set F : ℂ → ℂ := fun z => if ‖z‖ < R then p.sum z else if z ∈ wedgeP Δ then ofField β Δ Mp z else ofField β Δ Mm (-z) with hF
  have hFb : ∀ z, ‖z‖ < R → F z = p.sum z := fun z hz => by rw [hF]; simp only [hz, ite_true]
  have hFp : ∀ z ∈ wedgeP Δ, F z = ofField β Δ Mp z := fun z hz => by
    by_cases h1 : ‖z‖ < R
    · rw [hFb z h1, ofField_eq hΔ1 hR0 hF₁ hf₁ abs_one hMp hMpf hz h1, Complex.ofReal_one, one_mul]
    · rw [hF]; simp only [h1, hz, ite_true, ite_false]
  have hFm : ∀ z ∈ wedgeM Δ, F z = ofField β Δ Mm (-z) := fun z hz => by
    have hz2 : z ∉ wedgeP Δ := fun h1 => by
      have h2 : 0 < z.re := wedgeP_subset hΔ1 h1
      have h3 : 0 < (-z).re := wedgeP_subset hΔ1 hz
      rw [Complex.neg_re] at h3; linarith
    by_cases h1 : ‖z‖ < R
    · rw [hFb z h1, ofField_eq hΔ1 hR0 hF₁ hf₁ (by rw [abs_neg, abs_one]) hMm hMmf hz (by rwa [norm_neg])]
      congr 1; push_cast; ring
    · rw [hF]; simp only [h1, hz2, ite_false]
  have hdP : DifferentiableOn ℂ (ofField β Δ Mp) (wedgeP Δ) := differentiableOn_ofField hΔ1 β hMp
  have hdM : DifferentiableOn ℂ (fun z => ofField β Δ Mm (-z)) (wedgeM Δ) :=
    (differentiableOn_ofField hΔ1 β hMm).comp differentiable_neg.differentiableOn fun z hz => hz
  have hcP : ∀ z ∈ wedgeP Δ, F =ᶠ[𝓝 z] ofField β Δ Mp := fun z hz => by
    filter_upwards [(isOpen_wedgeP hΔ1).mem_nhds hz] with y hy using hFp y hy
  have hcM : ∀ z ∈ wedgeM Δ, F =ᶠ[𝓝 z] fun z => ofField β Δ Mm (-z) := fun z hz => by
    filter_upwards [(isOpen_wedgeM hΔ1).mem_nhds hz] with y hy using hFm y hy
  have hcB : ∀ z ∈ ball (0 : ℂ) R, F =ᶠ[𝓝 z] p.sum := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hFb y (mem_ball_zero_iff.1 hy)
  have hFd : DifferentiableOn ℂ F (wedgeP Δ ∪ wedgeM Δ ∪ ball 0 R) := by
    rintro z ((hz | hz) | hz)
    · exact ((hdP.differentiableAt ((isOpen_wedgeP hΔ1).mem_nhds hz)).congr_of_eventuallyEq (hcP z hz)).differentiableWithinAt
    · exact ((hdM.differentiableAt ((isOpen_wedgeM hΔ1).mem_nhds hz)).congr_of_eventuallyEq (hcM z hz)).differentiableWithinAt
    · exact ((hF₁.differentiableAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq (hcB z hz)).differentiableWithinAt
  have hposW : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ wedgeP Δ := fun x hx => by
    refine ⟨by exact_mod_cast hx.ne', ?_⟩
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; positivity
  have hFx : ∀ x : ℝ, F x = (f x : ℂ) := fun x => by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have h1 : (x : ℂ) ∈ wedgeM Δ := by
        change -(x : ℂ) ∈ wedgeP Δ
        rw [← Complex.ofReal_neg]; exact hposW (-x) (by linarith)
      rw [hFm _ h1, ← Complex.ofReal_neg, ofField_real hΔ hMmf (by linarith : 0 < -x)]
      congr 2; ring
    · rw [hx, Complex.ofReal_zero, hFb 0 (by rw [norm_zero]; exact hR0)]
      have h1 := hf₁.self_of_nhds
      rwa [Complex.ofReal_zero] at h1
    · rw [hFp _ (hposW x hx), ofField_real hΔ hMpf hx, one_mul]
  have hFp0 : HasFPowerSeriesAt F p 0 := by
    have h1 : HasFPowerSeriesAt p.sum p 0 := hsum.hasFPowerSeriesAt
    exact h1.congr (hcB 0 (mem_ball_self hR0)).symm
  refine ⟨F, R, hFd, hFx, ⟨p, hFp0, hRp⟩, ⟨hR0, hRB⟩, ?_, ?_⟩
  · -- (b)
    have hΔ' : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
    have hexpP : ∀ w ∈ strip 0, Complex.exp (-(w * (1 / Δ : ℝ))) ∈ wedgeP Δ := fun w hw => by
      rw [mem_strip, sub_zero] at hw
      have h1 : (-(w * (1 / Δ : ℝ))).im = -(w.im * (1 / Δ)) := by rw [Complex.neg_im, Complex.im_mul_ofReal]
      have h2 : |-(w.im * (1 / Δ))| < Real.pi / (2 * Δ) := by
        rw [abs_neg, abs_mul, abs_of_pos (show 0 < 1 / Δ by positivity)]
        have := mul_lt_mul_of_pos_right hw (show 0 < 1 / Δ by positivity)
        rwa [show Real.pi / 2 * (1 / Δ) = Real.pi / (2 * Δ) by field_simp] at this
      have h3 : Real.pi / (2 * Δ) ≤ Real.pi / 2 := div_le_div_of_nonneg_left hpi.le two_pos (by linarith)
      have h4 := abs_lt.1 h2
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [← Complex.log_im, Complex.log_exp (by rw [h1]; linarith) (by rw [h1]; linarith), h1]
      exact h2
    have hturn : ∀ w : ℂ, -Complex.exp (-((w + turn Δ) * (1 / Δ : ℝ))) = Complex.exp (-(w * (1 / Δ : ℝ))) := fun w => by
      have h1 : -((w + turn Δ) * (1 / Δ : ℝ)) = -(w * (1 / Δ : ℝ)) - Real.pi * Complex.I := by
        rw [turn]; push_cast; field_simp; ring
      rw [h1, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, neg_neg]
    set Φ : ℂ → ℂ := fun w => Complex.exp (w * (β / Δ : ℝ)) * F (-Complex.exp (-(w * (1 / Δ : ℝ)))) with hΦ
    refine ⟨Φ, ?_, fun x hx => ?_, ?_⟩
    · have h1 : Differentiable ℂ fun w : ℂ => -Complex.exp (-(w * (1 / Δ : ℝ))) := by fun_prop
      have h2 : Differentiable ℂ fun w : ℂ => Complex.exp (w * (β / Δ : ℝ)) := by fun_prop
      refine h2.differentiableOn.mul (hFd.comp h1.differentiableOn ?_)
      rintro w ((hw | hw) | hw)
      · refine Or.inl (Or.inr ?_)
        change - -Complex.exp (-(w * (1 / Δ : ℝ))) ∈ wedgeP Δ
        rw [neg_neg]; exact hexpP w hw
      · refine Or.inr ?_
        have hw' : -Δ * Real.log R < w.re := hw
        rw [mem_ball_zero_iff, norm_neg, norm_exp_far, ← Real.lt_log_iff_exp_lt hR0]
        have h3 := mul_lt_mul_of_pos_right hw' (show 0 < 1 / Δ by positivity)
        have h4 : -Δ * Real.log R * (1 / Δ) = -Real.log R := by field_simp
        rw [h4] at h3; linarith
      · refine Or.inl (Or.inl ?_)
        have h3 : w - turn Δ ∈ strip 0 := by
          have h4 := (turn_mem_strip (Δ := Δ) (w := w - turn Δ) (Real.pi * Δ)).1 (by rwa [sub_add_cancel])
          rwa [sub_self] at h4
        have h5 := hturn (w - turn Δ)
        rw [sub_add_cancel] at h5
        change -Complex.exp (-(w * (1 / Δ : ℝ))) ∈ wedgeP Δ
        rw [h5]; exact hexpP _ h3
    · have h1 : -Complex.exp (-(((Real.log x : ℝ) : ℂ) * (1 / Δ : ℝ))) = ((-x ^ (-1 / Δ) : ℝ) : ℂ) := by
        rw [Real.rpow_def_of_pos hx]; push_cast; congr 2; ring
      have h2 : Complex.exp (((Real.log x : ℝ) : ℂ) * (β / Δ : ℝ)) = ((x ^ (β / Δ) : ℝ) : ℂ) := by
        rw [Real.rpow_def_of_pos hx]; push_cast; rfl
      rw [hΦ]; beta_reduce
      rw [h1, h2, hFx, fminus]; push_cast; rfl
    · rintro ⟨G, hG, hGe⟩
      have hs := edge_mem_slitPlane (neg_ne_zero.2 hxe.ne')
      have hwe : Complex.log (((-xe : ℝ) : ℂ) * Complex.I) + turn Δ = Real.log xe + ((Real.pi * (Δ - 1 / 2) : ℝ) : ℂ) * Complex.I := by
        rw [log_neg_edge hxe, turn]; push_cast; ring
      rw [← hwe] at hG hGe
      have hcont : ContinuousAt (fun h => Complex.log h + turn Δ) (((-xe : ℝ) : ℂ) * Complex.I) :=
        ((differentiableAt_id.clog hs).continuousAt).add continuousAt_const
      refine hsing (-xe) (by rw [abs_neg, abs_of_pos hxe, Real.one_rpow, mul_one])
        ⟨fun h => Complex.exp (-(((Real.pi * β : ℝ) : ℂ) * Complex.I)) * G (Complex.log h + turn Δ), ?_, ?_⟩
      · exact analyticAt_const.mul (AnalyticAt.comp (g := G) (f := fun h => Complex.log h + turn Δ) hG
          ((analyticAt_clog hs).add analyticAt_const))
      · have h1 := hcont.eventually (eventually_nhdsWithin_iff.1 hGe)
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with h h1 h2
        have h3 : 0 < h.re := h2
        have h5 : h ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at h3; exact lt_irrefl _ h3
        have h6 : Complex.log h + turn Δ ∈ strip (Real.pi * Δ) := by
          rw [turn_mem_strip, sub_self]; exact log_mem_strip h3
        have h7 := hexpP _ (log_mem_strip h3)
        have h8 : Complex.log (Complex.exp (-(Complex.log h * (1 / Δ : ℝ)))) = -(Complex.log h * (1 / Δ : ℝ)) := by
          have h9 := abs_lt.1 (show |(Complex.log h).im - 0| < Real.pi / 2 from log_mem_strip h3)
          have h10 : (-(Complex.log h * (1 / Δ : ℝ))).im = -((Complex.log h).im * (1 / Δ)) := by rw [Complex.neg_im, Complex.im_mul_ofReal]
          have h11 : 0 < 1 / Δ := by positivity
          have h12 : 1 / Δ ≤ 1 := by rw [div_le_one hΔ]; exact hΔ1
          refine Complex.log_exp ?_ ?_
          · rw [h10]; nlinarith
          · rw [h10]; nlinarith
        rw [h1 h6, hΦ]; beta_reduce
        rw [hturn, hFp _ h7, ofField, h8]
        have h13 : -(Complex.log h * (1 / Δ : ℝ)) * ((-Δ : ℝ) : ℂ) = Complex.log h := by push_cast; field_simp
        have h14 : (Complex.log h + turn Δ) * (β / Δ : ℝ) = ((Real.pi * β : ℝ) : ℂ) * Complex.I + Complex.log h * (β / Δ : ℝ) := by
          rw [turn]; push_cast; field_simp; ring
        have h15 : -(Complex.log h * (1 / Δ : ℝ)) * (β : ℝ) = -(Complex.log h * (β / Δ : ℝ)) := by push_cast; field_simp
        rw [h13, h14, h15, Complex.exp_log h5, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
        rw [show -(((Real.pi * β : ℝ) : ℂ) * Complex.I) + (((Real.pi * β : ℝ) : ℂ) * Complex.I + Complex.log h * (β / Δ : ℝ)) +
          -(Complex.log h * (β / Δ : ℝ)) = 0 by ring, Complex.exp_zero, one_mul]
  · -- (c)
    by_contra hcon
    push Not at hcon
    have hreg : ∀ z : ℂ, ‖z‖ = R → ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ ∀ᶠ y in 𝓝[ball 0 R] z, G y = F y := by
      intro z hz
      by_cases h1 : z ∈ wedgeP Δ
      · exact ⟨_, hdP.analyticAt ((isOpen_wedgeP hΔ1).mem_nhds h1), nhdsWithin_le_nhds ((hcP z h1).symm)⟩
      · by_cases h2 : z ∈ wedgeM Δ
        · exact ⟨_, hdM.analyticAt ((isOpen_wedgeM hΔ1).mem_nhds h2), nhdsWithin_le_nhds ((hcM z h2).symm)⟩
        · exact hcon z hz h1 h2
    obtain ⟨R', hR', G, hG, hGF⟩ := exists_larger_disc hR0 (hFd.mono subset_union_right) hreg
    -- the series would converge in the larger disc
    set q : NNReal := ⟨(R + R') / 2, by linarith⟩ with hq
    have hq0 : (0 : NNReal) < q := by
      rw [← NNReal.coe_pos]; change 0 < (R + R') / 2; linarith
    have hGq : DifferentiableOn ℂ G (closedBall 0 q) := hG.mono (closedBall_subset_ball (by change (R + R') / 2 < R'; linarith))
    have h1 := hGq.hasFPowerSeriesOnBall hq0
    have h2 : cauchyPowerSeries G 0 q = p := by
      refine h1.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hFp0 ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) hR0)] with z hz using hGF hz
    have h3 := h1.r_le
    rw [h2, hRp, ← ENNReal.ofReal_coe_nnreal] at h3
    have h4 := (ENNReal.ofReal_le_ofReal_iff hR0.le).1 h3
    have h5 : (R + R') / 2 ≤ R := h4
    linarith

end PositionMain

end YangLeeEdge
