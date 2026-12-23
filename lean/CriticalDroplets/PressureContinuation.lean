import CriticalDroplets.DropletTheorem
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The pressure of the droplets: from negative fields to the critical droplets

At a negative field `h` droplets of all sizes have the weight `ζ r^(-α) exp(-σ r^(n+1) + h r^(n+2))`, which decreases
with the size, and their gas has a pressure `P(h)`. At fixed `|h|` the argument of `h` is increased from `-π` through
the positive fields, where the large droplets grow, to `arg h > 0`. The file proves that the pressure continues
analytically along this path to the region in which the critical droplets dominate, and that there it is the
pressure of equal bodies with the activity `Y(w)` of the critical droplets. This is the equation of state of the
metastable phase: `R_c^d P = p(Y(w)) + O(1 / ln |w|)`, where `R_c` is the critical size, `w` the energy of the critical
droplet and `p` the pressure of bodies of unit diameter.

The sizes are integrated along rays in the complex plane, which are rotated together with the field. At fixed
region a rotation of the unit of length is not possible, but the pressure is invariant under real changes of the
unit and analytic in it, and is therefore invariant under complex ones.

There are no physical premises beyond the weights: all statements are proved. The norm is arbitrary. The surface
term is `r^(n+1)` and the volume term `r^(n+2)`, with `n = d - 2` for `d ≥ 2` and `n = 0` for rods.

| theorem | content |
|---|---|
| `pressure_continuation` | continuation of the pressure from negative fields and its value |
| `path_ends` | the two ends of the path |
| `exists_all_sizes_solution` | the conditions on `w`, and `Y(w) = -yc`, can be satisfied with arbitrarily large `|w|` |
| `small_pressure` | existence of the pressure at small absolute activity, for all complex densities |
| `boundary_decay` | the influence of the boundary decays exponentially at small absolute activity |
| `pressure_family` | existence and analyticity of the pressure of an analytic family of densities |
| `HasPressure.unique`, `HasPressure.dilate` | uniqueness of the pressure, and other units of length |
| `tau_const` | the unit of length may be complex |

| symbol | meaning |
|---|---|
| `HasPressure E g P` | the pressure of bodies `x + l K` with the density `g(l)` of the sizes is `P` |
| `gD n α c a b` | the density `c l^(-α) exp(-a l^(n+1) + b l^(n+2))` of the sizes `l > 0` |
| `hpath n σ w` | the path in the plane of `ln h` |
| `lnh`, `argh` | modulus (logarithm) and argument of the field at the end of the path |
| `SmallAct` | small absolute activity |
-/

set_option linter.unusedSectionVars false

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Droplets

/-! ## 1. The influence of the boundary at small absolute activity -/

section Boundary

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [MeasurableSpace P]

/-- The partition function in the presence of bodies `S` with fixed labels, divided by the one without them. -/
noncomputable def uR (M : Model E P) (ν : Measure P) (Λ : Set E) (z : ℂ) (S : List ((E × P) × ℝ)) : ℂ :=
  Z (volume.prod ν) M.o (gasA M.o (act₀ M Λ z) S) / ZZ M ν Λ z

/-- The factor for the influence of the complement of the region `A` on a body. -/
noncomputable def bf (M : Model E P) (A : Set E) (X : E × P) : ℝ := Real.exp (M.rad X.2 - infDist X.1 Aᶜ)

/-- The influence of the complement on a list of bodies. -/
noncomputable def bS (M : Model E P) (A : Set E) (S : List ((E × P) × ℝ)) : ℝ := (S.map fun c => bf M A c.1).sum

lemma bS_cons (M : Model E P) (A : Set E) (c : (E × P) × ℝ) (S : List ((E × P) × ℝ)) :
    bS M A (c :: S) = bf M A c.1 + bS M A S := by simp [bS]

lemma bf_pos (M : Model E P) (A : Set E) (X : E × P) : 0 < bf M A X := Real.exp_pos _

lemma bS_nonneg (M : Model E P) (A : Set E) (S : List ((E × P) × ℝ)) : 0 ≤ bS M A S :=
  List.sum_nonneg fun x hx => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    exact (bf_pos M A c.1).le

variable {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ} {Λ Λ' : Set E} {z : ℂ}

/-- The influence decays with the distance: a body that overlaps with `Y` feels at most the influence on `Y`. -/
lemma bf_le (hM : M.Hyp ν ρ κ₀ ε G) (A : Set E) {X Y : E × P} (h : M.o Y X) :
    bf M A X ≤ Real.exp (2 * M.rad X.2) * bf M A Y := by
  rw [bf, bf, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := hM.range Y.1 Y.2 X.1 X.2 h
  have h2 := infDist_le_infDist_add_dist (s := Aᶜ) (x := Y.1) (y := X.1)
  linarith

/-- The equation for the ratio: the first body with a fixed label is removed. -/
lemma uR_cons (hM : M.Hyp ν ρ κ₀ ε G) (h0 : ∀ p, M.f₁ p = 0) (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ)
    {S : List ((E × P) × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (Y : E × P) :
    Integrable (fun q : ℝ × (E × P) => ind Λ q.2.1 * M.f₂ q.2.2 *
      (sov M S Y q.2 * uR M ν Λ z ((q.2, 1) :: (Y, s * q.1) :: S))) (unitInt.prod (volume.prod ν)) ∧
    uR M ν Λ z ((Y, s) :: S) = uR M ν Λ z S - s * (z * ∫ q : ℝ × (E × P), ind Λ q.2.1 * M.f₂ q.2.2 *
      (sov M S Y q.2 * uR M ν Λ z ((q.2, 1) :: (Y, s * q.1) :: S)) ∂(unitInt.prod (volume.prod ν))) := by
  obtain ⟨_, i2, h1⟩ := fixed_split (z := z) hM hΛ hΛb hS hs0 hs1 Y (L := []) (by simp)
  have h2 : ∀ r, newA M ν Λ (act₀ M Λ z) S s Y [] r = 0 := fun r => by
    rw [← newA_eq]; simp [h0]
  have h3 : ∀ q : ℝ × (E × P), chA M ν (act₀ M Λ z) S s Y [] q = sov M S Y q.2 *
      Z (volume.prod ν) M.o (gasA M.o (act₀ M Λ z) ((q.2, 1) :: (Y, s * q.1) :: S)) := fun q => by
    rw [chA_eq]; rfl
  have h4 : ∀ q : ℝ × (E × P), ind Λ q.2.1 * M.f₂ q.2.2 *
      (sov M S Y q.2 * uR M ν Λ z ((q.2, 1) :: (Y, s * q.1) :: S)) =
        ind Λ q.2.1 * M.f₂ q.2.2 * chA M ν (act₀ M Λ z) S s Y [] q / ZZ M ν Λ z := fun q => by
    rw [h3, uR]; ring
  simp only [h4]
  refine ⟨i2.div_const _, ?_⟩
  simp only [h2, integral_zero, mul_zero, zero_add, Phi] at h1
  rw [uR, h1, integral_div, uR]; ring

/-- The bound for the ratio. -/
lemma uR_le (h : Small M ν ρ κ₀ ε G t a Λ z) (hm : ∀ p, p ∉ M.main) {S : List ((E × P) × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1) :
    ‖uR M ν Λ z S‖ ≤ wS M (t / ρ) a S := by
  have hs := h.set
  have hZ := ZZ_ne_zero h
  have hR := R_pos hs.below hs.t0.le hs.hΛ hs.hΛb (sk := []) (by simp)
  have h1 := bnd_all hs h.hz h.hT h.ha h.hη S [] (fun c hc => ⟨hS c hc, hm _⟩) (by simp) adm_nil
  rw [uR, norm_div, div_le_iff₀ (norm_pos_iff.2 hZ)]
  refine h1.trans (le_of_eq ?_)
  rw [V, price_nil]
  simp only [List.map_nil, one_mul]
  rw [ZZ]; field_simp

lemma uR_nil (h : Small M ν ρ κ₀ ε G t a Λ z) : uR M ν Λ z [] = 1 := by
  rw [uR]; exact div_self (ZZ_ne_zero h)

/-- The difference of the ratios in two regions is bounded by `K` times the weight and the influence of the
boundary. -/
def BndD (M : Model E P) (ν : Measure P) (q a : ℝ) (Λ Λ' : Set E) (z : ℂ) (K : ℝ) : Prop :=
  ∀ S : List ((E × P) × ℝ), (∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1) →
    ‖uR M ν Λ z S - uR M ν Λ' z S‖ ≤ K * wS M q a S * bS M (Λ ∩ Λ') S

/-- The integrand of the difference. -/
lemma diff_bound (h : Small M ν ρ κ₀ ε G t a Λ z) (h' : Small M ν ρ κ₀ ε G t a Λ' z) (hm : ∀ p, p ∉ M.main)
    (hκ : Real.exp 1 ≤ κ₀) {K : ℝ} (hK0 : 0 ≤ K) (hK : BndD M ν (t / ρ) a Λ Λ' z K) {S : List ((E × P) × ℝ)}
    (hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (Y : E × P) {q : ℝ × (E × P)}
    (hq : q.1 ∈ Ioc (0 : ℝ) 1) :
    ‖ind Λ q.2.1 * M.f₂ q.2.2 * (sov M S Y q.2 * uR M ν Λ z ((q.2, 1) :: (Y, s * q.1) :: S)) -
      ind Λ' q.2.1 * M.f₂ q.2.2 * (sov M S Y q.2 * uR M ν Λ' z ((q.2, 1) :: (Y, s * q.1) :: S))‖ ≤
        (wS M (t / ρ) a S * (K * bS M (Λ ∩ Λ') S + (2 * K + 2) * bf M (Λ ∩ Λ') Y) *
          wgt M (t / ρ) a (s * q.1) Y.2) * restB M κ₀ (t / ρ) a Y.1 (M.rad Y.2) q.2 := by
  classical
  have hs := h.set
  have hM := hs.hM
  have hq0 := hs.q0
  set A := Λ ∩ Λ' with hA
  set X := q.2 with hX
  set S' := (X, (1 : ℝ)) :: (Y, s * q.1) :: S with hS'def
  have hS' : ∀ c ∈ S', 0 ≤ c.2 ∧ c.2 ≤ 1 := by
    intro c hc
    rcases List.mem_cons.1 hc with h1 | h1
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
    · rcases List.mem_cons.1 h1 with h2 | h2
      · rw [h2]; exact ⟨mul_nonneg hs0 hq.1.le, mul_le_one_aux hs1 hq.1.le hq.2⟩
      · exact hS c h2
  have hw0 := (wgt_pos (M := M) hq0 a (s * q.1) Y.2).le
  have hw1 := (wgt_pos (M := M) hq0 a 1 X.2).le
  have hwS := zero_le_one.trans (one_le_wS hM hs.q1.le hs.a0 hS)
  have hwS' : wS M (t / ρ) a S' = wgt M (t / ρ) a 1 X.2 * (wgt M (t / ρ) a (s * q.1) Y.2 * wS M (t / ρ) a S) := by
    rw [hS'def, wS_cons, wS_cons]
  have hbS := bS_nonneg M A S
  have hbY := (bf_pos M A Y).le
  have hbX := (bf_pos M A X).le
  by_cases ho : M.o Y X
  swap
  · -- no overlap
    have h1 : sov M S Y X = 0 := by rw [sov, ov_of_not ho]; simp
    rw [h1]
    simp only [zero_mul, mul_zero, sub_zero, norm_zero]
    have := restB_nonneg (M := M) (κ₀ := κ₀) (a := a) hq0 Y.1 (M.rad Y.2) X
    positivity
  -- the bracket
  have h1 : ‖ind Λ X.1 * uR M ν Λ z S' - ind Λ' X.1 * uR M ν Λ' z S'‖ ≤
      wS M (t / ρ) a S' * (K * (bS M A S + bf M A Y) + (K + 2) * bf M A X) := by
    have hw := zero_le_one.trans (one_le_wS hM hs.q1.le hs.a0 hS')
    by_cases hxA : X.1 ∈ A
    · have e1 : ind Λ X.1 = 1 := by rw [ind, indicator_of_mem hxA.1]; simp
      have e2 : ind Λ' X.1 = 1 := by rw [ind, indicator_of_mem hxA.2]; simp
      rw [e1, e2, one_mul, one_mul]
      refine (hK S' hS').trans ?_
      have e3 : bS M A S' = bf M A X + (bf M A Y + bS M A S) := by rw [hS'def, bS_cons, bS_cons]
      rw [← hA, e3]
      calc _ = wS M (t / ρ) a S' * (K * (bS M A S + bf M A Y) + K * bf M A X) := by ring
        _ ≤ _ := by gcongr; linarith
    · have e1 : (1 : ℝ) ≤ bf M A X := by
        rw [bf, infDist_zero_of_mem (show X.1 ∈ Aᶜ from hxA), sub_zero]
        exact Real.one_le_exp (hM.rad_nonneg _)
      have e2 : ‖ind Λ X.1 * uR M ν Λ z S' - ind Λ' X.1 * uR M ν Λ' z S'‖ ≤ 2 * wS M (t / ρ) a S' := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, two_mul]
        exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (norm_ind_le _)).trans (uR_le h hm hS'))
          ((mul_le_of_le_one_left (norm_nonneg _) (norm_ind_le _)).trans (uR_le h' hm hS'))
      refine e2.trans ?_
      calc 2 * wS M (t / ρ) a S' = wS M (t / ρ) a S' * (2 * 1) := by ring
        _ ≤ wS M (t / ρ) a S' * (K * (bS M A S + bf M A Y) + (K + 2) * bf M A X) := by
            refine mul_le_mul_of_nonneg_left ?_ hw
            have e3 : 0 ≤ K * (bS M A S + bf M A Y) := by positivity
            nlinarith
  -- the factors of the new body
  have h2 : ‖sov M S Y X‖ ≤ 1 := norm_sov_le hS Y X
  have h3 : bf M A X ≤ Real.exp (2 * M.rad X.2) * bf M A Y := bf_le hM A ho
  have he1 : 1 ≤ Real.exp (2 * M.rad X.2) := Real.one_le_exp (by linarith [hM.rad_nonneg X.2])
  have h4 : wgt M (t / ρ) a 1 X.2 * Real.exp (2 * M.rad X.2) ≤ Tw M κ₀ (t / ρ) a X.2 := by
    rw [Tw]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hw1
    have e1 : 1 ≤ Real.log κ₀ := by
      rw [Real.le_log_iff_exp_le (zero_lt_one.trans_le hM.κ1)]; exact hκ
    have hr := hM.rad_nonneg X.2
    have hD : 1 ≤ dm E := Nat.one_le_iff_ne_zero.2 (Module.finrank_pos (R := ℝ) (M := E)).ne'
    have e2 : 1 + M.rad X.2 ≤ gr M X.2 := by
      rw [gr]; exact le_self_pow₀ (by linarith) (by omega)
    have e3 : (5 : ℝ) ≤ 5 ^ dm E := le_self_pow₀ (by norm_num) (by omega)
    have e4 : 2 * M.rad X.2 ≤ 5 ^ dm E * gr M X.2 + 1 := by nlinarith
    have e5 : 0 ≤ 5 ^ dm E * gr M X.2 + 1 := by linarith
    exact e4.trans (le_mul_of_one_le_right e5 e1)
  have h5 : (closedBall Y.1 (M.rad Y.2 + M.rad X.2)).indicator (fun _ => (1 : ℝ)) X.1 = 1 := by
    refine indicator_of_mem ?_ _
    rw [mem_closedBall, dist_comm]; exact hM.range Y.1 Y.2 X.1 X.2 ho
  have h6 : ind Λ X.1 * M.f₂ X.2 * (sov M S Y X * uR M ν Λ z S') -
      ind Λ' X.1 * M.f₂ X.2 * (sov M S Y X * uR M ν Λ' z S') =
        M.f₂ X.2 * (sov M S Y X * (ind Λ X.1 * uR M ν Λ z S' - ind Λ' X.1 * uR M ν Λ' z S')) := by ring
  rw [h6, norm_mul, norm_mul, restB, h5, mul_one]
  have hKn : 0 ≤ K * bS M A S + (2 * K + 2) * bf M A Y := by positivity
  calc _ ≤ ‖M.f₂ X.2‖ * (1 * (wS M (t / ρ) a S' * (K * (bS M A S + bf M A Y) + (K + 2) * bf M A X))) := by gcongr
    _ ≤ ‖M.f₂ X.2‖ * (1 * (wS M (t / ρ) a S' *
          (Real.exp (2 * M.rad X.2) * (K * bS M A S + (2 * K + 2) * bf M A Y)))) := by
        have hw := zero_le_one.trans (one_le_wS hM hs.q1.le hs.a0 hS')
        gcongr
        have e1 : K * (bS M A S + bf M A Y) ≤ Real.exp (2 * M.rad X.2) * (K * (bS M A S + bf M A Y)) :=
          le_mul_of_one_le_left (by positivity) he1
        have e2 : (K + 2) * bf M A X ≤ (K + 2) * (Real.exp (2 * M.rad X.2) * bf M A Y) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
        calc _ ≤ Real.exp (2 * M.rad X.2) * (K * (bS M A S + bf M A Y)) +
              (K + 2) * (Real.exp (2 * M.rad X.2) * bf M A Y) := add_le_add e1 e2
          _ = _ := by ring
    _ = ‖M.f₂ X.2‖ * (wgt M (t / ρ) a 1 X.2 * Real.exp (2 * M.rad X.2)) *
          (wS M (t / ρ) a S * (K * bS M A S + (2 * K + 2) * bf M A Y) * wgt M (t / ρ) a (s * q.1) Y.2) := by
        rw [hwS']; ring
    _ ≤ ‖M.f₂ X.2‖ * Tw M κ₀ (t / ρ) a X.2 *
          (wS M (t / ρ) a S * (K * bS M A S + (2 * K + 2) * bf M A Y) * wgt M (t / ρ) a (s * q.1) Y.2) := by gcongr
    _ = _ := by ring

/-- **One step of the contraction for the difference of two regions.** -/
lemma diff_step (h : Small M ν ρ κ₀ ε G t a Λ z) (h' : Small M ν ρ κ₀ ε G t a Λ' z) (hm : ∀ p, p ∉ M.main)
    (hκ : Real.exp 1 ≤ κ₀) {K : ℝ} (hK0 : 0 ≤ K) (hK : BndD M ν (t / ρ) a Λ Λ' z K) :
    BndD M ν (t / ρ) a Λ Λ' z ((2 * K + 2) / (t / ρ)) := by
  intro S₀ hS₀
  have hs := h.set
  have hs' := h'.set
  have hM := hs.hM
  have h0 : ∀ p, M.f₁ p = 0 := fun p => hM.supp₁ p (hm p)
  have hq := hs.q0
  cases S₀ with
  | nil =>
    rw [uR_nil h, uR_nil h', sub_self, norm_zero]
    have := bS_nonneg M (Λ ∩ Λ') []
    rw [wS_nil]; positivity
  | cons c S =>
    obtain ⟨Y, s⟩ := c
    have hS : ∀ c ∈ S, 0 ≤ c.2 ∧ c.2 ≤ 1 := fun c hc => hS₀ c (List.mem_cons_of_mem _ hc)
    have hs0 : 0 ≤ s := (hS₀ (Y, s) List.mem_cons_self).1
    have hs1 : s ≤ 1 := (hS₀ (Y, s) List.mem_cons_self).2
    set A := Λ ∩ Λ' with hA
    obtain ⟨i1, e1⟩ := uR_cons (z := z) hM h0 hs.hΛ hs.hΛb hS hs0 hs1 Y
    obtain ⟨i2, e2⟩ := uR_cons (z := z) hM h0 hs'.hΛ hs'.hΛb hS hs0 hs1 Y
    set c := t / ρ * a * gr M Y.2 * s with hc
    obtain ⟨iE, hE⟩ := integral_unit_exp c
    set I := ∫ s', Real.exp (c * s') ∂unitInt with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
    have hw : ∀ s', wgt M (t / ρ) a (s * s') Y.2 = t / ρ * Real.exp (c * s') := fun s' => by
      rw [wgt, hc]; congr 2; ring
    have hwS := zero_le_one.trans (one_le_wS hM hs.q1.le hs.a0 hS)
    have hbS := bS_nonneg M A S
    have hbY := (bf_pos M A Y).le
    set W := wS M (t / ρ) a S with hW
    set B := K * bS M A S + (2 * K + 2) * bf M A Y with hB
    have hB0 : 0 ≤ B := by positivity
    obtain ⟨i3, b3⟩ := restB_integral hM hq h.hT Y.1 (hM.rad_nonneg Y.2)
    have n1 : ‖∫ q : ℝ × (E × P), (ind Λ q.2.1 * M.f₂ q.2.2 *
        (sov M S Y q.2 * uR M ν Λ z ((q.2, 1) :: (Y, s * q.1) :: S)) - ind Λ' q.2.1 * M.f₂ q.2.2 *
          (sov M S Y q.2 * uR M ν Λ' z ((q.2, 1) :: (Y, s * q.1) :: S))) ∂(unitInt.prod (volume.prod ν))‖ ≤
            W * B * (t / ρ) * I * (gr M Y.2 * Tail M ν κ₀ (t / ρ) a) := by
      refine (norm_integral_le_of_norm_le (g := fun q : ℝ × (E × P) => (W * B * (t / ρ) * Real.exp (c * q.1)) *
        restB M κ₀ (t / ρ) a Y.1 (M.rad Y.2) q.2) ((iE.const_mul (W * B * (t / ρ))).mul_prod i3) ?_).trans ?_
      · filter_upwards [ae_unit_prod] with q hq'
        refine (diff_bound h h' hm hκ hK0 hK hS hs0 hs1 Y hq').trans (le_of_eq ?_)
        rw [hw]; ring
      · rw [integral_prod_mul (fun s' : ℝ => W * B * (t / ρ) * Real.exp (c * s'))
          (fun X => restB M κ₀ (t / ρ) a Y.1 (M.rad Y.2) X), integral_const_mul]
        exact mul_le_mul_of_nonneg_left b3 (by positivity)
    have hTail : Tail M ν κ₀ (t / ρ) a ≤ a := by
      have h1 := h.ha
      have h2 : 0 ≤ rate E κ₀ ε G t := by
        have hκ0 := zero_le_one.trans hM.κ1
        have hB := zero_le_one.trans (one_le_Bt (E := E) hM)
        have hcs := mul_nonneg (cs_nonneg (E := E)) hM.ε0
        have hv := (vb_pos (E := E)).le
        have ht := hs.t0
        have hC := refC_nonneg (E := E) ht.le
        rw [rate]; positivity
      linarith
    have hg := gr_nonneg hM Y.2
    have hcI : c * I = Real.exp c - 1 := hE
    have hwY : wS M (t / ρ) a ((Y, s) :: S) = t / ρ * Real.exp c * W := by
      rw [wS_cons, wgt, hc]
    have heq : uR M ν Λ z ((Y, s) :: S) - uR M ν Λ' z ((Y, s) :: S) = (uR M ν Λ z S - uR M ν Λ' z S) -
        s * (z * ∫ q : ℝ × (E × P), (ind Λ q.2.1 * M.f₂ q.2.2 *
          (sov M S Y q.2 * uR M ν Λ z ((q.2, 1) :: (Y, s * q.1) :: S)) - ind Λ' q.2.1 * M.f₂ q.2.2 *
            (sov M S Y q.2 * uR M ν Λ' z ((q.2, 1) :: (Y, s * q.1) :: S))) ∂(unitInt.prod (volume.prod ν))) := by
      rw [e1, e2, integral_sub i1 i2]; ring
    have hKB : K * bS M A S ≤ B := le_add_of_nonneg_right (by positivity)
    rw [heq]
    calc _ ≤ K * W * bS M A S + s * (W * B * (t / ρ) * I * (gr M Y.2 * Tail M ν κ₀ (t / ρ) a)) := by
          refine (norm_sub_le _ _).trans (add_le_add (hK S hS) ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
          refine mul_le_mul_of_nonneg_left ?_ hs0
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h.hz).trans n1
      _ ≤ W * B + s * (W * B * (t / ρ) * I * (gr M Y.2 * a)) := by
          refine add_le_add ?_ (by gcongr)
          calc K * W * bS M A S = W * (K * bS M A S) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hKB hwS
      _ = W * B + W * B * (c * I) := by rw [hc]; ring
      _ = W * B * Real.exp c := by rw [hcI]; ring
      _ ≤ W * ((2 * K + 2) * (bf M A Y + bS M A S)) * Real.exp c := by
          gcongr
          rw [hB]
          nlinarith
      _ = _ := by
          rw [hwY, bS_cons]
          show W * ((2 * K + 2) * (bf M A Y + bS M A S)) * Real.exp c =
            (2 * K + 2) / (t / ρ) * (t / ρ * Real.exp c * W) * (bf M A Y + bS M A S)
          have h9 : (2 * K + 2) / (t / ρ) * (t / ρ) = 2 * K + 2 := div_mul_cancel₀ _ hq.ne'
          linear_combination (-(Real.exp c * W * (bf M A Y + bS M A S))) * h9

/-- **The influence of the boundary.** At small absolute activity the ratio for a body at `x` in two regions differs
at most by a factor that is exponentially small in the distance of `x` from the complement of the common part. -/
theorem boundary_decay (h : Small M ν ρ κ₀ ε G t a Λ z) (h' : Small M ν ρ κ₀ ε G t a Λ' z) (hm : ∀ p, p ∉ M.main)
    (hκ : Real.exp 1 ≤ κ₀) (hq : 4 ≤ t / ρ) (x : E) (p : P) :
    ‖uR M ν Λ z [((x, p), 1)] - uR M ν Λ' z [((x, p), 1)]‖ ≤
      wgt M (t / ρ) a 1 p * Real.exp (M.rad p - infDist x (Λ ∩ Λ')ᶜ) := by
  have hs := h.set
  have hM := hs.hM
  have hq0 := hs.q0
  -- the distance from the complement is bounded
  obtain ⟨r, hr⟩ := hs.hΛb.subset_ball (0 : E)
  obtain ⟨y, hy⟩ : ∃ y : E, y ∉ Λ := by
    by_contra hcon
    push Not at hcon
    exact NormedSpace.unbounded_univ ℝ E (by
      have : Λ = univ := eq_univ_of_forall hcon
      rw [← this]; exact hs.hΛb)
  have hyA : y ∈ (Λ ∩ Λ')ᶜ := fun h1 => hy h1.1
  set D := |r| + ‖y‖ with hD
  have hdist : ∀ x : E, infDist x (Λ ∩ Λ')ᶜ ≤ D := fun x => by
    by_cases hx : x ∈ (Λ ∩ Λ')ᶜ
    · rw [infDist_zero_of_mem hx]; positivity
    · have hx' : x ∈ Λ := by
        by_contra h1; exact hx fun h2 => h1 h2.1
      refine (infDist_le_dist_of_mem hyA).trans ?_
      rw [dist_eq_norm]
      have h1 := mem_ball_zero_iff.1 (hr hx')
      exact (norm_sub_le _ _).trans (by rw [hD]; linarith [le_abs_self r])
  set K₀ := 2 * Real.exp D with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  -- the first bound
  have hstart : BndD M ν (t / ρ) a Λ Λ' z (1 + K₀) := by
    intro S hS
    have hw := zero_le_one.trans (one_le_wS hM hs.q1.le hs.a0 hS)
    cases S with
    | nil =>
      rw [uR_nil h, uR_nil h', sub_self, norm_zero]
      have := bS_nonneg M (Λ ∩ Λ') []
      positivity
    | cons c S =>
      have h1 : ‖uR M ν Λ z (c :: S) - uR M ν Λ' z (c :: S)‖ ≤ 2 * wS M (t / ρ) a (c :: S) := by
        refine (norm_sub_le _ _).trans ?_
        rw [two_mul]; exact add_le_add (uR_le h hm hS) (uR_le h' hm hS)
      have h2 : Real.exp (-D) ≤ bS M (Λ ∩ Λ') (c :: S) := by
        rw [bS_cons]
        refine le_trans ?_ (le_add_of_nonneg_right (bS_nonneg M _ S))
        rw [bf]
        exact Real.exp_le_exp.2 (by linarith [hdist c.1.1, hM.rad_nonneg c.1.2])
      refine h1.trans ?_
      have h3 : 2 = K₀ * Real.exp (-D) := by rw [hK₀, mul_assoc, ← Real.exp_add]; simp
      calc 2 * wS M (t / ρ) a (c :: S) = K₀ * wS M (t / ρ) a (c :: S) * Real.exp (-D) := by
            rw [mul_right_comm, ← h3]
        _ ≤ (1 + K₀) * wS M (t / ρ) a (c :: S) * bS M (Λ ∩ Λ') (c :: S) := by
            gcongr; linarith
  have key : ∀ n : ℕ, BndD M ν (t / ρ) a Λ Λ' z (1 + K₀ / 2 ^ n) := by
    intro n
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      have h1 := diff_step h h' hm hκ (by positivity) ih
      intro S hS
      refine (h1 S hS).trans ?_
      have hw := zero_le_one.trans (one_le_wS hM hs.q1.le hs.a0 hS)
      have hb := bS_nonneg M (Λ ∩ Λ') S
      have h2 : (2 * (1 + K₀ / 2 ^ n) + 2) / (t / ρ) ≤ 1 + K₀ / 2 ^ (n + 1) := by
        rw [div_le_iff₀ hq0]
        have h3 : 0 ≤ K₀ / 2 ^ (n + 1) := by positivity
        have h4 : K₀ / 2 ^ n = 2 * (K₀ / 2 ^ (n + 1)) := by rw [pow_succ]; field_simp
        rw [h4]; nlinarith
      gcongr
  have hS1 : ∀ c ∈ ([((x, p), 1)] : List ((E × P) × ℝ)), 0 ≤ c.2 ∧ c.2 ≤ 1 := by simp
  have h1 : ∀ n : ℕ, ‖uR M ν Λ z [((x, p), 1)] - uR M ν Λ' z [((x, p), 1)]‖ ≤
      (1 + K₀ / 2 ^ n) * (wS M (t / ρ) a [((x, p), 1)] * bS M (Λ ∩ Λ') [((x, p), 1)]) := fun n => by
    rw [← mul_assoc]; exact key n _ hS1
  have h2 : Tendsto (fun n : ℕ => (1 + K₀ / 2 ^ n) * (wS M (t / ρ) a [((x, p), 1)] *
      bS M (Λ ∩ Λ') [((x, p), 1)])) atTop (𝓝 ((1 + K₀ * 0) * (wS M (t / ρ) a [((x, p), 1)] *
        bS M (Λ ∩ Λ') [((x, p), 1)]))) := by
    have h3 : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine ((tendsto_const_nhds.add ((h3.const_mul K₀).congr fun n => ?_)).mul_const _)
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [mul_zero, add_zero, one_mul] at h2
  refine (ge_of_tendsto h2 (Eventually.of_forall h1)).trans (le_of_eq ?_)
  rw [wS_cons, wS_nil, mul_one, bS_cons, bf]
  simp [bS]

end Boundary

/-! ## 2. The pressure at small absolute activity -/

section Change

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- The product measure of a multiple. -/
lemma pi_smul_measure (μ : Measure 𝒴) [SigmaFinite μ] (c : ℝ≥0) (k : ℕ) :
    (Measure.pi fun _ : Fin k => c • μ) = (c ^ k) • Measure.pi fun _ : Fin k => μ := by
  refine Measure.pi_eq fun s _ => ?_
  rw [smul_apply, Measure.pi_pi]
  have h1 : ∀ i, (c • μ) (s i) = (c : ℝ≥0∞) * μ (s i) := fun i => by rw [smul_apply]; rfl
  simp only [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  show ((c ^ k : ℝ≥0) : ℝ≥0∞) * _ = _
  rw [ENNReal.coe_pow]

/-- **Change of variables in the partition function.** -/
lemma Z_comp {μ : Measure 𝒳} {μ' : Measure 𝒴} [SigmaFinite μ] [SigmaFinite μ'] (φ : 𝒳 ≃ᵐ 𝒴) {c : ℝ≥0}
    (h : μ.map φ = c • μ') (o : 𝒴 → 𝒴 → Prop) (H : 𝒴 → ℂ) :
    Z μ (fun x y => o (φ x) (φ y)) (fun x => H (φ x)) = Z μ' o fun y => (c : ℂ) * H y := by
  have key : ∀ k, cfg μ (fun x y => o (φ x) (φ y)) (fun x => H (φ x)) k = cfg μ' o (fun y => (c : ℂ) * H y) k := by
    intro k
    have h1 : MeasurePreserving φ μ (c • μ') := ⟨φ.measurable, h⟩
    have h2 := measurePreserving_pi (fun _ : Fin k => μ) (fun _ : Fin k => c • μ') fun _ => h1
    have h3 : ∀ x : Fin k → 𝒳, wt (fun x y => o (φ x) (φ y)) (fun x => H (φ x)) x = wt o H fun i => φ (x i) :=
      fun x => rfl
    have h4 : MeasurableEmbedding fun (a : Fin k → 𝒳) i => φ (a i) :=
      (MeasurableEquiv.piCongrRight fun _ : Fin k => φ).measurableEmbedding
    rw [cfg, cfg]
    simp only [h3]
    rw [h2.integral_comp h4 (wt o H), pi_smul_measure]
    have h5 : ∀ y : Fin k → 𝒴, wt o (fun y => (c : ℂ) * H y) y = (c : ℂ) ^ k * wt o H y := by
      classical
      intro y
      rw [wt, wt]
      split_ifs
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · rw [mul_zero]
    simp only [h5]
    rw [integral_const_mul, integral_smul_nnreal_measure]
    rw [NNReal.smul_def, Complex.real_smul]; push_cast; rfl
  rw [Z, Z]
  exact tsum_congr fun k => by rw [key k]

end Change

section Pressure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- All sizes as bodies with fixed labels. -/
noncomputable def restM (E : Type) [NormedAddCommGroup E] (g : ℝ → ℂ) : Model E ℝ where
  o X X' := dist X.1 X'.1 ≤ (X.2 + X'.2) / 2
  rad l := |l| / 2
  main := ∅
  f₁ := fun _ => 0
  f₂ := g
  test := {φ | Measurable φ ∧ ∀ l, ‖φ l‖ ≤ 1}

lemma measurableSet_overlap : MeasurableSet {p : (E × ℝ) × (E × ℝ) | dist p.1.1 p.2.1 ≤ (p.1.2 + p.2.2) / 2} := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  exact measurableSet_le (measurable_fst.fst.dist measurable_snd.fst)
    ((measurable_fst.snd.add measurable_snd.snd).div_const 2)

lemma restM_hyp {g : ℝ → ℂ} (hg : Act volume g) {ρ κ₀ : ℝ} (hρ : 0 ≤ ρ) (hκ : 1 ≤ κ₀) :
    (restM E g).Hyp volume ρ κ₀ 0 1 where
  ρ0 := hρ
  κ1 := hκ
  ε0 := le_rfl
  ε1 := by norm_num
  G0 := zero_le_one
  symm := fun X Y h => by
    have h1 : dist X.1 Y.1 ≤ (X.2 + Y.2) / 2 := h
    show dist Y.1 X.1 ≤ (Y.2 + X.2) / 2
    rw [dist_comm]; linarith
  meas_o := measurableSet_overlap
  rad_nonneg := fun l => by show 0 ≤ |l| / 2; positivity
  rad_meas := (measurable_id.abs).div_const 2
  rad_main := fun l hl => absurd hl (notMem_empty l)
  range := fun x l x' l' h => by
    have h1 : dist x x' ≤ (l + l') / 2 := h
    show dist x x' ≤ |l| / 2 + |l'| / 2
    linarith [le_abs_self l, le_abs_self l']
  core := fun l hl => absurd hl (notMem_empty l)
  shell := fun l hl => absurd hl (notMem_empty l)
  act₁ := ⟨measurable_const, integrable_zero _ _ _⟩
  supp₁ := fun _ _ => rfl
  main_meas := MeasurableSet.empty
  act₂ := hg
  supp₂ := fun l hl => absurd hl (notMem_empty l)
  test_meas := fun φ hφ => hφ.1
  test_norm := fun φ hφ => hφ.2
  test_one := ⟨measurable_const, fun _ => by simp⟩
  test_mul := fun φ hφ φ' hφ' => ⟨hφ.1.mul hφ'.1, fun l => by
    rw [norm_mul]; exact mul_le_one_aux (hφ.2 l) (norm_nonneg _) (hφ'.2 l)⟩
  test_ov := fun x X _ => ⟨Complex.measurable_ofReal.comp (measurable_ov measurableSet_overlap
    (measurable_const.prodMk measurable_id) measurable_const), fun l => norm_ov_le _ _⟩
  test_no := fun x X _ => ⟨measurable_const.sub (Complex.measurable_ofReal.comp (measurable_ov measurableSet_overlap
    (measurable_const.prodMk measurable_id) measurable_const)), fun l => by
      have h1 := ov_nonneg (o := (restM E g).o) (x, l) X
      have h2 := ov_le_one (o := (restM E g).o) (x, l) X
      have h3 : (1 : ℂ) - ((ov (restM E g).o (x, l) X : ℝ) : ℂ) = ((1 - ov (restM E g).o (x, l) X : ℝ) : ℂ) := by
        push_cast; ring
      show ‖(1 : ℂ) - ((ov (restM E g).o (x, l) X : ℝ) : ℂ)‖ ≤ 1
      rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith⟩
  int_le := by
    show ‖∫ _ : ℝ, (0 : ℂ)‖ ≤ ρ
    rw [integral_zero, norm_zero]; exact hρ
  test_int := fun φ _ => by
    show ‖∫ l : ℝ, φ l * (0 : ℂ)‖ ≤ κ₀ * ρ
    simp only [mul_zero, integral_zero, norm_zero]
    exact mul_nonneg (zero_le_one.trans hκ) hρ
  split := fun x x' _ => ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    fun i => i.elim, by simp, fun l hl => absurd hl (notMem_empty l), fun l hl => absurd hl (notMem_empty l), by
      show ∫ r : ℝ × ℝ, _ * (‖(0 : ℂ)‖ * ‖(0 : ℂ)‖) ∂_ ≤ ρ ^ 2
      simp only [norm_zero, mul_zero, integral_zero]; exact sq_nonneg _⟩

lemma ZZ_restM (g : ℝ → ℂ) (Λ : Set E) (z : ℂ) : ZZ (restM E g) volume Λ z = XiS E g Λ z := by
  have h1 : act₀ (restM E g) Λ z = fun X => z * (ind Λ X.1 * g X.2) := by
    funext X
    have h2 : (restM E g).f₁ X.2 + (restM E g).f₂ X.2 = g X.2 := zero_add _
    rw [act₀, h2]
  rw [ZZ, h1]; rfl

/-- **Small absolute activity**: the integral of the modulus of the density with a factor that is exponential in the
volume is at most `δ`. -/
structure SmallAct (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (C₂ δ : ℝ) (g : ℝ → ℂ) : Prop where
  meas : Measurable g
  int : Integrable fun l => ‖g l‖ * Real.exp (C₂ * (1 + |l| / 2) ^ dm E)
  small : ∫ l, ‖g l‖ * Real.exp (C₂ * (1 + |l| / 2) ^ dm E) ≤ δ

lemma SmallAct.act {C₂ δ : ℝ} (hC₂ : 0 ≤ C₂) {g : ℝ → ℂ} (h : SmallAct E C₂ δ g) : Act volume g := by
  refine ⟨h.meas, Integrable.mono' h.int h.meas.aestronglyMeasurable (Eventually.of_forall fun l => ?_)⟩
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))

/-- The parameters of the contraction for all small densities together. -/
lemma small_consts (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] :
    ∃ t ρ a C₂ δ₀ : ℝ, 0 < C₂ ∧ 0 < δ₀ ∧ 0 < ρ ∧ t / ρ = 4 ∧ 0 ≤ a ∧
      ∀ g : ℝ → ℂ, SmallAct E C₂ δ₀ g → ∀ Λ : Set E, MeasurableSet Λ → Bornology.IsBounded Λ → ∀ z : ℂ, ‖z‖ ≤ 1 →
        Small (restM E g) volume ρ (Real.exp 1) 0 1 t a Λ z := by
  have hy := yc_pos (E := E)
  set t := yc E / 2 with ht
  have ht0 : 0 < t := by positivity
  have hb : Below E t := below_of_lt ht0.le (by rw [ht]; linarith)
  obtain ⟨C₂', C, δ, af, h1', h2, h3, h4⟩ := exists_small (E := E) (ρ := t / 4) (t := t)
    (by positivity) (by linarith) hb
  set a := af (Real.exp 1) with ha'
  set C₂ := C₂' * Real.exp 1 with hC₂
  have h1 : 0 < C₂ := by positivity
  have hsm : ∀ g : ℝ → ℂ, SmallAct E C₂ δ g → ∀ Λ : Set E, MeasurableSet Λ → Bornology.IsBounded Λ → ∀ z : ℂ,
      ‖z‖ ≤ 1 → Small (restM E g) volume (t / 4) (Real.exp 1) 0 1 t a Λ z := by
    intro g hg Λ hΛ hΛb z hz
    have hgr : gr (restM E g) = fun l => (1 + |l| / 2) ^ dm E := rfl
    refine (h4 (restM E g) volume (restM_hyp (hg.act h1.le) (by positivity) (Real.one_le_exp zero_le_one)) le_rfl
      (by rw [hgr]; exact hg.int) ?_).1 hΛ hΛb hz
    rw [err, mul_zero, zero_add, tail, hgr]; exact hg.small
  have ha : 0 ≤ a := by
    have h5 : SmallAct E C₂ δ fun _ => 0 := ⟨measurable_const, by simp, by simp [h3.le]⟩
    exact (hsm _ h5 ∅ MeasurableSet.empty Bornology.isBounded_empty 0 (by simp)).set.a0
  exact ⟨t, t / 4, a, C₂, δ, h1, h3, by positivity, by field_simp, ha, hsm⟩

variable {g : ℝ → ℂ} {t ρ a : ℝ} {Λ Λ' : Set E} {z : ℂ}

/-- The total weight of the bodies with fixed labels is small. -/
lemma tail_le_of_small {P : Type} [MeasurableSpace P] {M : Model E P} {ν : Measure P} [SigmaFinite ν] {ρ κ₀ ε G t a : ℝ}
    {Λ : Set E} {z : ℂ} (h : Small M ν ρ κ₀ ε G t a Λ z) : Tail M ν κ₀ (t / ρ) a ≤ a := by
  have hM := h.set.hM
  have h1 := h.ha
  have h2 : 0 ≤ rate E κ₀ ε G t := by
    have hκ0 := zero_le_one.trans hM.κ1
    have hB := zero_le_one.trans (one_le_Bt (E := E) hM)
    have hcs := mul_nonneg (cs_nonneg (E := E)) hM.ε0
    have hv := (vb_pos (E := E)).le
    have ht := h.set.t0
    have hC := refC_nonneg (E := E) ht.le
    rw [rate]; positivity
  linarith

/-- The weight of a new body with the factor for the influence of the boundary. -/
lemma wgt_exp_le {ρ' κ₀ ε G q : ℝ} (hM : (restM E g).Hyp volume ρ' κ₀ ε G) (hq : 0 < q) (a l : ℝ) :
    wgt (restM E g) q a 1 l * Real.exp (|l| / 2) ≤ Tw (restM E g) (Real.exp 1) q a l * gr (restM E g) l := by
  have h1 := one_le_gr hM l
  have h2 := (wgt_pos (M := restM E g) hq a 1 l).le
  have h4 := (Tw_pos (M := restM E g) (κ₀ := Real.exp 1) (a := a) hq l).le
  refine le_trans ?_ (le_mul_of_one_le_right h4 h1)
  rw [Tw, Real.log_exp, mul_one]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h2
  have hD : 1 ≤ dm E := Nat.one_le_iff_ne_zero.2 (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have e2 : 1 + |l| / 2 ≤ gr (restM E g) l := by
    show 1 + |l| / 2 ≤ (1 + |l| / 2) ^ dm E
    exact le_self_pow₀ (by linarith [abs_nonneg l]) (by omega)
  have e3 : (1 : ℝ) ≤ 5 ^ dm E := one_le_pow₀ (by norm_num)
  nlinarith

/-- The weight of a new body as a function of its size. -/
noncomputable def wB (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → ℂ) (q a l : ℝ) : ℝ :=
  ‖g l‖ * (wgt (restM E g) q a 1 l * Real.exp (|l| / 2))

lemma measurable_wB {ρ' κ₀ ε G : ℝ} (hM : (restM E g).Hyp volume ρ' κ₀ ε G) (q a : ℝ) : Measurable (wB E g q a) := by
  have h1 : Measurable g := hM.act₂.meas
  have h2 : Measurable fun l => wgt (restM E g) q a 1 l := ((((measurable_gr hM).const_mul _).mul_const _).exp).const_mul _
  have h3 : Measurable fun l : ℝ => Real.exp (|l| / 2) := by fun_prop
  exact h1.norm.mul (h2.mul h3)

lemma wB_nonneg {q : ℝ} (hq : 0 < q) (a l : ℝ) : 0 ≤ wB E g q a l :=
  mul_nonneg (norm_nonneg _) (mul_nonneg (wgt_pos hq a 1 l).le (Real.exp_pos _).le)

/-- The total weight of a new body. -/
lemma small_integral (h : Small (restM E g) volume ρ (Real.exp 1) 0 1 t a Λ z) :
    Integrable (wB E g (t / ρ) a) ∧ ∫ l, wB E g (t / ρ) a l ≤ a / vb E := by
  have hM := h.set.hM
  have hq := h.set.q0
  have hv := vb_pos (E := E)
  have hT := h.hT
  have hTail := tail_le_of_small h
  rw [Tail] at hTail
  generalize t / ρ = q at hq hT hTail ⊢
  have hb : ∀ l, wB E g q a l ≤ (vb E)⁻¹ *
      (‖(restM E g).f₂ l‖ * (Tw (restM E g) (Real.exp 1) q a l * gr (restM E g) l * vb E)) := by
    intro l
    have h1 := mul_le_mul_of_nonneg_left (wgt_exp_le hM hq a l) (norm_nonneg (g l))
    refine h1.trans (le_of_eq ?_)
    have h2 : ‖(restM E g).f₂ l‖ = ‖g l‖ := rfl
    rw [h2]; field_simp
  have hi : Integrable (wB E g q a) := by
    refine Integrable.mono' (hT.const_mul (vb E)⁻¹) (measurable_wB hM q a).aestronglyMeasurable
      (Eventually.of_forall fun l => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (wB_nonneg hq a l)]; exact hb l
  refine ⟨hi, (integral_mono hi (hT.const_mul (vb E)⁻¹) hb).trans ?_⟩
  rw [integral_const_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hTail (inv_nonneg.2 hv.le)

/-- The density of bodies at `x`, divided by the overall activity. -/
noncomputable def mR (g : ℝ → ℂ) (Λ : Set E) (z : ℂ) (x : E) : ℂ :=
  ∫ l, g l * uR (restM E g) volume Λ z [((x, l), 1)]

lemma measurable_uR (h : Small (restM E g) volume ρ (Real.exp 1) 0 1 t a Λ z) :
    Measurable fun X : E × ℝ => uR (restM E g) volume Λ z [(X, 1)] := by
  have hs := h.set
  have h1 := measurable_one2 (M := restM E g) (ν := volume) hs.hM hs.act
  exact h1.div_const (ZZ (restM E g) volume Λ z)

lemma uR_single_le (h : Small (restM E g) volume ρ (Real.exp 1) 0 1 t a Λ z) (x : E) (l : ℝ) :
    ‖uR (restM E g) volume Λ z [((x, l), 1)]‖ ≤ wgt (restM E g) (t / ρ) a 1 l := by
  have h1 := uR_le h (fun l => notMem_empty l) (S := [((x, l), 1)]) (by simp)
  rwa [wS_cons, wS_nil, mul_one] at h1

lemma integrable_mR (h : Small (restM E g) volume ρ (Real.exp 1) 0 1 t a Λ z) (x : E) :
    Integrable fun l => g l * uR (restM E g) volume Λ z [((x, l), 1)] := by
  refine Integrable.mono' (small_integral h).1 (h.set.hM.act₂.meas.mul
    ((measurable_uR h).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun l => ?_)
  have h2 := (wgt_pos (M := restM E g) h.set.q0 a 1 l).le
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((uR_single_le h x l).trans (le_mul_of_one_le_right h2
    (Real.one_le_exp (by positivity)))) (norm_nonneg _)

lemma norm_mR_le (h : Small (restM E g) volume ρ (Real.exp 1) 0 1 t a Λ z) (x : E) : ‖mR g Λ z x‖ ≤ a / vb E := by
  refine (norm_integral_le_of_norm_le (small_integral h).1 (Eventually.of_forall fun l => ?_)).trans (small_integral h).2
  have h2 := (wgt_pos (M := restM E g) h.set.q0 a 1 l).le
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((uR_single_le h x l).trans (le_mul_of_one_le_right h2
    (Real.one_le_exp (by positivity)))) (norm_nonneg _)

/-- **The influence of the boundary on the density.** -/
lemma mR_diff (h : Small (restM E g) volume ρ (Real.exp 1) 0 1 t a Λ z)
    (h' : Small (restM E g) volume ρ (Real.exp 1) 0 1 t a Λ' z) (hq : t / ρ = 4) (x : E) :
    ‖mR g Λ z x - mR g Λ' z x‖ ≤ a / vb E * Real.exp (-infDist x (Λ ∩ Λ')ᶜ) := by
  obtain ⟨i1, h1⟩ := small_integral h
  rw [mR, mR, ← integral_sub (integrable_mR h x) (integrable_mR h' x)]
  refine (norm_integral_le_of_norm_le (i1.mul_const (Real.exp (-infDist x (Λ ∩ Λ')ᶜ))) (Eventually.of_forall
    fun l => ?_)).trans ?_
  · rw [← mul_sub, norm_mul, wB, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h2 := boundary_decay h h' (fun l => notMem_empty l) le_rfl hq.ge x l
    refine h2.trans (le_of_eq ?_)
    have h3 : (restM E g).rad l = |l| / 2 := rfl
    rw [h3, sub_eq_add_neg, Real.exp_add]; ring
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- **Translations.** -/
lemma mR_translate (g : ℝ → ℂ) (Λ : Set E) (z : ℂ) (x : E) : mR g Λ z x = mR g {y | y + x ∈ Λ} z 0 := by
  set φ : E × ℝ ≃ᵐ E × ℝ := (MeasurableEquiv.addRight x).prodCongr (MeasurableEquiv.refl ℝ) with hφ
  have hφe : ∀ X : E × ℝ, φ X = (X.1 + x, X.2) := fun X => rfl
  have hmap : ((volume : Measure E).prod (volume : Measure ℝ)).map φ =
      (1 : ℝ≥0) • (volume : Measure E).prod (volume : Measure ℝ) := by
    rw [one_smul]
    exact ((measurePreserving_add_right (volume : Measure E) x).prod (MeasurePreserving.id volume)).map_eq
  have key : ∀ H : E × ℝ → ℂ, Z ((volume : Measure E).prod volume) (restM E g).o H =
      Z ((volume : Measure E).prod volume) (restM E g).o fun X => H (φ X) := by
    intro H
    have h1 := Z_comp (μ := (volume : Measure E).prod (volume : Measure ℝ)) (μ' := (volume : Measure E).prod volume) φ
      hmap (restM E g).o H
    have h2 : (fun X Y => (restM E g).o (φ X) (φ Y)) = (restM E g).o := by
      funext X Y
      show (dist (X.1 + x) (Y.1 + x) ≤ (X.2 + Y.2) / 2) = (dist X.1 Y.1 ≤ (X.2 + Y.2) / 2)
      rw [dist_add_right]
    rw [h2] at h1
    rw [h1]; congr 1; funext X; simp
  have hact : ∀ X : E × ℝ, act₀ (restM E g) Λ z (φ X) = act₀ (restM E g) {y | y + x ∈ Λ} z X := fun X => by
    have h1 : ind Λ (X.1 + x) = ind {y | y + x ∈ Λ} X.1 := by
      rw [ind, ind]
      by_cases h2 : X.1 + x ∈ Λ
      · rw [indicator_of_mem h2, indicator_of_mem (show X.1 ∈ {y | y + x ∈ Λ} from h2)]
      · rw [indicator_of_notMem h2, indicator_of_notMem (show X.1 ∉ {y | y + x ∈ Λ} from h2)]
    rw [hφe, act₀, act₀, h1]
  have hB : ZZ (restM E g) volume Λ z = ZZ (restM E g) volume {y | y + x ∈ Λ} z := by
    rw [ZZ, ZZ, key (act₀ (restM E g) Λ z)]
    exact congrArg (Z _ _) (funext hact)
  have hA : ∀ l : ℝ, Z ((volume : Measure E).prod volume) (restM E g).o
      (gasA (restM E g).o (act₀ (restM E g) Λ z) [((x, l), 1)]) = Z ((volume : Measure E).prod volume) (restM E g).o
        (gasA (restM E g).o (act₀ (restM E g) {y | y + x ∈ Λ} z) [((0, l), 1)]) := by
    intro l
    rw [key]
    refine congrArg (Z _ _) (funext fun X => ?_)
    have h1 : ex (restM E g).o 1 (x, l) (φ X) = ex (restM E g).o 1 (0, l) X := by
      classical
      have h2 : (restM E g).o (x, l) (φ X) ↔ (restM E g).o (0, l) X := by
        show dist x (X.1 + x) ≤ (l + X.2) / 2 ↔ dist 0 X.1 ≤ (l + X.2) / 2
        have h3 : dist x (X.1 + x) = dist 0 X.1 := by
          rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
        rw [h3]
      by_cases h4 : (restM E g).o (0, l) X
      · rw [ex, ex, ov_of h4, ov_of (h2.2 h4)]
      · rw [ex, ex, ov_of_not h4, ov_of_not fun h5 => h4 (h2.1 h5)]
    show act₀ (restM E g) Λ z (φ X) * ((ex (restM E g).o 1 (x, l) (φ X) : ℝ) : ℂ) =
      act₀ (restM E g) {y | y + x ∈ Λ} z X * ((ex (restM E g).o 1 (0, l) X : ℝ) : ℂ)
    rw [hact, h1]
  rw [mR, mR]
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  show g l * uR (restM E g) volume Λ z [((x, l), 1)] = g l * uR (restM E g) volume {y | y + x ∈ Λ} z [((0, l), 1)]
  rw [uR, uR, hA l, hB]

end Pressure

section Logs

/-- The logarithm and its derivative. -/
lemma exists_isLog_deriv {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 = 1)
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, F z ≠ 0) :
    ∃ ℓ : ℂ → ℂ, IsLog F ℓ ∧ ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt ℓ (deriv F z / F z) z := by
  have hopen : IsOpen {z : ℂ | F z ≠ 0} := isOpen_ne_fun hF.continuous continuous_const
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hopen hne
  rw [thickening_closedBall hδ zero_le_one] at hsub
  have hr : 0 < δ + 1 := by positivity
  obtain ⟨g, hg, hge⟩ := LatticeTheorem.exists_log_on_ball hr hF.differentiableOn fun z hz => hsub hz
  have hin : closedBall (0 : ℂ) 1 ⊆ ball 0 (δ + 1) := closedBall_subset_ball (by linarith)
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) (δ + 1) := mem_ball_self hr
  have hder : ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt (fun z => g z - g 0) (deriv F z / F z) z := by
    intro z hz
    have h1 := (hg.differentiableAt (isOpen_ball.mem_nhds (hin hz))).hasDerivAt
    have h2 : HasDerivAt F (Complex.exp (g z) * deriv g z) z := by
      refine h1.cexp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (hin hz)] with y hy using (hge y hy).symm
    have h3 : deriv F z / F z = deriv g z := by
      rw [h2.deriv, hge z (hin hz)]; exact mul_div_cancel_left₀ _ (hne z hz)
    rw [h3]; exact h1.sub_const _
  refine ⟨fun z => g z - g 0, ⟨fun z hz => (hder z hz).continuousAt.continuousWithinAt, sub_self _, fun z hz => ?_⟩,
    hder⟩
  rw [Complex.exp_sub, hge z (hin hz), hge 0 h0m, h0, div_one]

/-- A linear combination of logarithms is controlled by the one of the logarithmic derivatives. -/
lemma log_combination {F₁ F₂ ℓ₁ ℓ₂ : ℂ → ℂ} (hF₁ : Differentiable ℂ F₁) (hF₂ : Differentiable ℂ F₂) (h₁ : IsLog F₁ ℓ₁)
    (h₂ : IsLog F₂ ℓ₂) {c₁ c₂ : ℂ} {B : ℝ}
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖c₁ * (deriv F₁ z / F₁ z) - c₂ * (deriv F₂ z / F₂ z)‖ ≤ B) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ‖c₁ * ℓ₁ z - c₂ * ℓ₂ z‖ ≤ B := by
  have h0m : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hne : ∀ {F ℓ : ℂ → ℂ}, IsLog F ℓ → F 0 = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, F z ≠ 0 := fun {F ℓ} h =>
    ⟨by rw [← h.exp 0 h0m, h.zero, Complex.exp_zero], fun z hz => by rw [← h.exp z hz]; exact Complex.exp_ne_zero _⟩
  obtain ⟨g₁, k₁, d₁⟩ := exists_isLog_deriv hF₁ (hne h₁).1 (hne h₁).2
  obtain ⟨g₂, k₂, d₂⟩ := exists_isLog_deriv hF₂ (hne h₂).1 (hne h₂).2
  intro z hz
  rw [h₁.unique k₁ z hz, h₂.unique k₂ z hz]
  have h1 := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => c₁ * g₁ z - c₂ * g₂ z) (f' := fun z => c₁ * (deriv F₁ z / F₁ z) - c₂ * (deriv F₂ z / F₂ z)) (C := B)
    (fun x hx => (((d₁ x hx).const_mul c₁).sub ((d₂ x hx).const_mul c₂)).hasDerivWithinAt) hB h0m hz
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0m)
  simp only [k₁.zero, k₂.zero, mul_zero, sub_zero] at h1
  exact h1.trans (mul_le_of_le_one_right hB0 (mem_closedBall_zero_iff.1 hz))

end Logs

section Pressure2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]
  {g : ℝ → ℂ} {t ρ a : ℝ} {Λ Λ' : Set E} {z : ℂ}

/-- **The logarithmic derivative** is the integral of the density over the region. -/
lemma logderiv_eq (h : Small (restM E g) volume ρ (Real.exp 1) 0 1 t a Λ z) :
    Integrable (fun x => ind Λ x * mR g Λ z x) ∧ DifferentiableAt ℂ (XiS E g Λ) z ∧
      deriv (XiS E g Λ) z / XiS E g Λ z = ∫ x, ind Λ x * mR g Λ z x := by
  have hs := h.set
  have hM := hs.hM
  have hZfun : ZZ (restM E g) volume Λ = XiS E g Λ := funext fun z => ZZ_restM g Λ z
  obtain ⟨_, h1⟩ := hasDerivAt_ZZ hM hs.hΛ hs.hΛb z
  have h2 : ∀ x, one1 (restM E g) volume (act₀ (restM E g) Λ z) x = 0 := fun x => by
    rw [one1_eq]
    have h3 : ∀ p : ℝ, (restM E g).f₁ p * one2 (restM E g) volume (act₀ (restM E g) Λ z) (x, p) = 0 := fun p => zero_mul _
    simp only [h3, integral_zero]
  simp only [h2, mul_zero, integral_zero, zero_add] at h1
  have i1 := integrable_one (M := restM E g) hM.act₂ hs.hΛ hs.hΛb hM hs.act
  have i2 := i1.div_const (ZZ (restM E g) volume Λ z)
  have h4 : ∀ x : E, ∫ l : ℝ, ind Λ (x, l).1 * ((restM E g).f₂ (x, l).2 * one2 (restM E g) volume (act₀ (restM E g) Λ z) (x, l)) /
      ZZ (restM E g) volume Λ z = ind Λ x * mR g Λ z x := fun x => by
    rw [mR, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    show ind Λ x * (g l * one2 (restM E g) volume (act₀ (restM E g) Λ z) (x, l)) / ZZ (restM E g) volume Λ z =
      ind Λ x * (g l * (one2 (restM E g) volume (act₀ (restM E g) Λ z) (x, l) / ZZ (restM E g) volume Λ z))
    ring
  refine ⟨i2.integral_prod_left.congr (Eventually.of_forall h4), by rw [← hZfun]; exact h1.differentiableAt, ?_⟩
  rw [← hZfun, h1.deriv, ← integral_div, integral_prod _ i2]
  exact integral_congr_ae (Eventually.of_forall h4)

/-- **The logarithmic derivative per volume** is close to a number that does not depend on the region. -/
lemma main_est (hq : t / ρ = 4)
    (hall : ∀ Λ : Set E, MeasurableSet Λ → Bornology.IsBounded Λ → Small (restM E g) volume ρ (Real.exp 1) 0 1 t a Λ z)
    (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) {n : ℝ} (hn : 0 < n) :
    ‖(∫ x, ind Λ x * mR g Λ z x) - volume.real Λ * mR g (ball (0 : E) n) z 0‖ ≤
      a / vb E * (volume.real Λ * Real.exp (-n) + 2 * volume.real (layer Λ n)) := by
  have h := hall Λ hΛ hΛb
  have hB := hall (ball (0 : E) n) measurableSet_ball isBounded_ball
  set T := a / vb E with hT
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (norm_mR_le h 0)
  set m₀ := mR g (ball (0 : E) n) z 0 with hm₀
  have i1 := (logderiv_eq h).1
  have i0 : Integrable (ind Λ : E → ℂ) := integrable_ind hΛ hΛb
  have hvol : ∫ x, ind Λ x = (volume.real Λ : ℂ) := by
    have h1 : ∫ x, ind Λ x = ((∫ x, Λ.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; rfl
    rw [h1, integral_indicator hΛ, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
  have h1 : (∫ x, ind Λ x * mR g Λ z x) - volume.real Λ * m₀ = ∫ x, (ind Λ x * mR g Λ z x - ind Λ x * m₀) := by
    rw [integral_sub i1 (i0.mul_const _), integral_mul_const, hvol]
  have hlay : MeasurableSet (layer Λ n) := (isOpen_thickening.inter isOpen_thickening).measurableSet
  have hlv := volume_layer_ne_top hΛb n
  have j1 : Integrable (Λ.indicator fun _ : E => T * Real.exp (-n)) :=
    (integrable_indicator_iff hΛ).2 (integrableOn_const hΛb.measure_lt_top.ne)
  have j2 : Integrable ((layer Λ n).indicator fun _ : E => 2 * T) :=
    (integrable_indicator_iff hlay).2 (integrableOn_const hlv)
  rw [h1]
  refine (norm_integral_le_of_norm_le (j1.add j2) (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
  · have hnn : 0 ≤ (layer Λ n).indicator (fun _ : E => 2 * T) x := indicator_nonneg (fun _ _ => by positivity) _
    have hnn' : 0 ≤ Λ.indicator (fun _ : E => T * Real.exp (-n)) x := indicator_nonneg (fun _ _ => by positivity) _
    show _ ≤ Λ.indicator (fun _ : E => T * Real.exp (-n)) x + (layer Λ n).indicator (fun _ : E => 2 * T) x
    by_cases hx : x ∈ Λ
    swap
    · rw [ind_of_notMem hx]; simp only [zero_mul, sub_self, norm_zero]; exact add_nonneg hnn' hnn
    have e1 : ind Λ x = 1 := by rw [ind, indicator_of_mem hx]; simp
    rw [e1, one_mul, one_mul]
    by_cases hl : x ∈ layer Λ n
    · rw [indicator_of_mem hl]
      have h2 : ‖mR g Λ z x - m₀‖ ≤ 2 * T := by
        refine (norm_sub_le _ _).trans ?_
        rw [two_mul]; exact add_le_add (norm_mR_le h x) (norm_mR_le hB 0)
      linarith
    · rw [indicator_of_mem hx]
      -- the ball around `x` lies in the region
      have h2 : ∀ y, dist x y < n → y ∈ Λ := fun y hy => by
        by_contra h3
        exact hl ⟨self_subset_thickening hn _ hx, mem_thickening_iff.2 ⟨y, h3, hy⟩⟩
      have hΛ' : MeasurableSet {y : E | y + x ∈ Λ} := (measurable_id.add_const x) hΛ
      have hΛb' : Bornology.IsBounded {y : E | y + x ∈ Λ} := by
        obtain ⟨r, hr⟩ := hΛb.subset_ball x
        refine (isBounded_ball (x := (0 : E)) (r := r)).subset fun y hy => ?_
        have h3 := mem_ball.1 (hr hy)
        rwa [dist_eq_norm, add_sub_cancel_right, ← mem_ball_zero_iff] at h3
      have h3 := mR_diff (hall _ hΛ' hΛb') hB hq 0
      have h4 : {y : E | y + x ∈ Λ} ∩ ball (0 : E) n = ball 0 n := by
        refine inter_eq_right.2 fun y hy => h2 _ ?_
        rw [mem_ball_zero_iff] at hy
        rw [dist_eq_norm]
        have h5 : x - (y + x) = -y := by abel
        rw [h5, norm_neg]; exact hy
      rw [h4] at h3
      have h5 : n ≤ infDist (0 : E) (ball (0 : E) n)ᶜ := by
        have hne : ((ball (0 : E) n)ᶜ).Nonempty := by
          by_contra h6
          rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h6
          exact NormedSpace.unbounded_univ ℝ E (h6 ▸ isBounded_ball)
        refine (le_infDist hne).2 fun y hy => ?_
        rw [mem_compl_iff, mem_ball, not_lt] at hy
        rwa [dist_comm]
      rw [mR_translate]
      have h6 : ‖mR g {y | y + x ∈ Λ} z 0 - m₀‖ ≤ T * Real.exp (-n) :=
        h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hT0)
      linarith
  · show ∫ x, (Λ.indicator (fun _ : E => T * Real.exp (-n)) x + (layer Λ n).indicator (fun _ : E => 2 * T) x) = _
    rw [integral_add j1 j2, integral_indicator hΛ, integral_indicator hlay, integral_const, integral_const,
      measureReal_restrict_apply_univ, measureReal_restrict_apply_univ, smul_eq_mul, smul_eq_mul]
    ring

/-- **The pressure at small absolute activity.** The numbers `C₂`, `δ₀`, `C₀` have the following property. For all
densities `g` with a small absolute activity the partition function has no zeros for `|z| ≤ 1`, its logarithm is
at most of the order of the volume, and the logarithm per volume satisfies the Cauchy criterion for large regions,
uniformly in `z` and in `g`. -/
structure SmallPressure (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] (C₂ δ₀ C₀ : ℝ) : Prop where
  C2 : 0 < C₂
  δ0 : 0 < δ₀
  C0 : 0 ≤ C₀
  log : ∀ g : ℝ → ℂ, SmallAct E C₂ δ₀ g → ∀ Λ : Set E, MeasurableSet Λ → Bornology.IsBounded Λ →
    ∃ ℓ : ℂ → ℂ, IsLog (XiS E g Λ) ℓ ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ‖ℓ z‖ ≤ C₀ * volume.real Λ
  cauchy : ∀ ε > 0, ∀ᶠ p in vanHove E ×ˢ vanHove E, ∀ g : ℝ → ℂ, SmallAct E C₂ δ₀ g → ∀ ℓ₁ ℓ₂ : ℂ → ℂ,
    IsLog (XiS E g p.1) ℓ₁ → IsLog (XiS E g p.2) ℓ₂ → ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖ℓ₁ z / volume.real p.1 - ℓ₂ z / volume.real p.2‖ ≤ ε

/-- **The pressure at small absolute activity exists.** -/
theorem small_pressure (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] :
    ∃ C₂ δ₀ C₀ : ℝ, SmallPressure E C₂ δ₀ C₀ := by
  obtain ⟨t, ρ, a, C₂, δ₀, hC₂, hδ₀, hρ, hq, ha, hsm⟩ := small_consts E
  have hv := vb_pos (E := E)
  set T := a / vb E with hT
  have hT0 : 0 ≤ T := by positivity
  have hent : ∀ g : ℝ → ℂ, SmallAct E C₂ δ₀ g → ∀ Λ : Set E, MeasurableSet Λ → Bornology.IsBounded Λ →
      Differentiable ℂ (XiS E g Λ) := by
    intro g hg Λ hΛ hΛb z
    have hZfun : ZZ (restM E g) volume Λ = XiS E g Λ := funext fun z => ZZ_restM g Λ z
    rw [← hZfun]
    exact (hasDerivAt_ZZ (restM_hyp (E := E) (hg.act hC₂.le) le_rfl le_rfl) hΛ hΛb z).2.differentiableAt
  refine ⟨C₂, δ₀, T, ⟨hC₂, hδ₀, hT0, fun g hg Λ hΛ hΛb => ?_, fun ε hε => ?_⟩⟩
  · have hF := hent g hg Λ hΛ hΛb
    have h0 : XiS E g Λ 0 = 1 := by rw [← ZZ_restM]; exact ZZ_zero
    have hne : ∀ z ∈ closedBall (0 : ℂ) 1, XiS E g Λ z ≠ 0 := fun z hz => by
      rw [← ZZ_restM]; exact ZZ_ne_zero (hsm g hg Λ hΛ hΛb z (mem_closedBall_zero_iff.1 hz))
    obtain ⟨ℓ, h1, h2⟩ := exists_isLog_deriv hF h0 hne
    refine ⟨ℓ, h1, fun z hz => ?_⟩
    have h3 := log_combination hF hF h1 h1 (c₁ := 1) (c₂ := 0) (B := T * volume.real Λ) (fun z hz => by
      have h4 := hsm g hg Λ hΛ hΛb z (mem_closedBall_zero_iff.1 hz)
      rw [one_mul, zero_mul, sub_zero, (logderiv_eq h4).2.2]
      have i3 : Integrable (Λ.indicator fun _ : E => T) :=
        (integrable_indicator_iff hΛ).2 (integrableOn_const hΛb.measure_lt_top.ne)
      refine (norm_integral_le_of_norm_le i3 (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
      · by_cases hx : x ∈ Λ
        · rw [norm_mul, indicator_of_mem hx]
          exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ind_le x)).trans (norm_mR_le h4 x)
        · rw [ind_of_notMem hx, zero_mul, norm_zero, indicator_of_notMem hx]
      · rw [integral_indicator hΛ, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]; ring) z hz
    rwa [one_mul, zero_mul, sub_zero] at h3
  · -- a width and a relative volume of the boundary layer
    obtain ⟨n, hn, hn1⟩ : ∃ n : ℝ, 0 < n ∧ T * Real.exp (-n) ≤ ε / 4 := by
      have h1 : Tendsto (fun n : ℝ => T * Real.exp (-n)) atTop (𝓝 (T * 0)) :=
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul T
      rw [mul_zero] at h1
      obtain ⟨n, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and
        (eventually_gt_atTop 0)).exists
      exact ⟨n, h3, h2.le⟩
    set η := ε / (8 * (T + 1)) with hη
    have hη0 : 0 < η := by positivity
    have hη1 : 2 * T * η ≤ ε / 4 := by
      rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hev := (vanHove_region (E := E)).and (vanHove_layer (E := E) n hη0)
    filter_upwards [(hev.prod_inl (vanHove E)), (hev.prod_inr (vanHove E))] with p h1 h2 g hg ℓ₁ ℓ₂ hl₁ hl₂ z hz
    obtain ⟨⟨m1, b1, v1⟩, y1⟩ := h1
    obtain ⟨⟨m2, b2, v2⟩, y2⟩ := h2
    -- one region
    have key : ∀ Λ : Set E, MeasurableSet Λ → Bornology.IsBounded Λ → 0 < volume.real Λ →
        volume.real (layer Λ n) ≤ η * volume.real Λ → ∀ w ∈ closedBall (0 : ℂ) 1,
          ‖(volume.real Λ : ℂ)⁻¹ * (deriv (XiS E g Λ) w / XiS E g Λ w) - mR g (ball (0 : E) n) w 0‖ ≤ ε / 2 := by
      intro Λ hΛ hΛb hV hlay w hw
      have hall := fun Λ' : Set E => fun h1 h2 => hsm g hg Λ' h1 h2 w (mem_closedBall_zero_iff.1 hw)
      rw [(logderiv_eq (hall Λ hΛ hΛb)).2.2]
      have h3 := main_est hq hall hΛ hΛb hn
      have hVc : (volume.real Λ : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
      have h4 : (volume.real Λ : ℂ)⁻¹ * (∫ x, ind Λ x * mR g Λ w x) - mR g (ball (0 : E) n) w 0 =
          (volume.real Λ : ℂ)⁻¹ * ((∫ x, ind Λ x * mR g Λ w x) - volume.real Λ * mR g (ball (0 : E) n) w 0) := by
        field_simp
      rw [h4, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV]
      calc _ ≤ (volume.real Λ)⁻¹ * (T * (volume.real Λ * Real.exp (-n) + 2 * (η * volume.real Λ))) := by
            refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ hT0
            linarith
        _ = T * Real.exp (-n) + 2 * T * η := by field_simp
        _ ≤ ε / 2 := by linarith
    have h3 := log_combination (hent g hg p.1 m1 b1) (hent g hg p.2 m2 b2) hl₁ hl₂ (c₁ := (volume.real p.1 : ℂ)⁻¹)
      (c₂ := (volume.real p.2 : ℂ)⁻¹) (B := ε) (fun w hw => by
        have k1 := key p.1 m1 b1 v1 y1 w hw
        have k2 := key p.2 m2 b2 v2 y2 w hw
        rw [norm_sub_rev] at k2
        refine (norm_sub_le_norm_sub_add_norm_sub _ (mR g (ball (0 : E) n) w 0) _).trans ?_
        linarith) z hz
    rw [div_eq_inv_mul, div_eq_inv_mul]; exact h3

end Pressure2

/-! ## 3. The pressure of an analytic family -/

section Abstract

/-- **Two discs.** A function that is bounded in the unit disc and very small in a smaller disc is small in every
disc `|z| ≤ r < 1`. -/
lemma two_discs {s₀ r C ε : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₀ < 1) (hr0 : 0 ≤ r) (hr : r < 1) (hε : 0 < ε) :
    ∃ η > 0, ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ C) →
      (∀ z ∈ closedBall (0 : ℂ) s₀, ‖ψ z‖ ≤ η) → ∀ z ∈ closedBall (0 : ℂ) r, ‖ψ z‖ ≤ ε := by
  set R := (1 + r) / 2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  have hR1 : R < 1 := by rw [hR]; linarith
  have hrR : r < R := by rw [hR]; linarith
  set q := r / R with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hR0).2 hrR
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C * q ^ N * (1 - q)⁻¹ ≤ ε / 2 := by
    have h1 : Tendsto (fun N : ℕ => C * q ^ N * (1 - q)⁻¹) atTop (𝓝 (C * 0 * (1 - q)⁻¹)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C).mul_const _
    rw [mul_zero, zero_mul] at h1
    obtain ⟨N, h2⟩ := (h1.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))).exists
    exact ⟨N, h2.le⟩
  set S := ∑ n ∈ Finset.range N, (r / s₀) ^ n with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨ε / (2 * (S + 1)), by positivity, fun ψ hψ hψC hψη z hz => ?_⟩
  set η := ε / (2 * (S + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.1 hz
  -- the Taylor coefficients
  have hT := Complex.hasSum_taylorSeries_on_ball hψ (mem_ball_zero_iff.2 (hzr.trans_lt hr))
  simp only [sub_zero] at hT
  set T : ℕ → ℂ := fun n => ((n.factorial : ℂ))⁻¹ • z ^ n • iteratedDeriv n ψ 0 with hTdef
  have hcoef : ∀ {ρ B : ℝ}, 0 < ρ → ρ < 1 → (∀ w ∈ sphere (0 : ℂ) ρ, ‖ψ w‖ ≤ B) → ∀ n, ‖T n‖ ≤ B * (r / ρ) ^ n := by
    intro ρ B hρ0 hρ1 hB n
    have h1 : DiffContOnCl ℂ ψ (ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hρ0.ne']
      exact hψ.mono (closedBall_subset_ball hρ1)
    have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ0 h1 hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (ρ : ℂ) (by simp [abs_of_pos hρ0]))
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    simp only [hTdef, smul_eq_mul]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    calc _ ≤ ((n.factorial : ℝ))⁻¹ * (r ^ n * (n.factorial * B / ρ ^ n)) := by gcongr
      _ = _ := by rw [div_pow]; field_simp
  have hC1 := hcoef hR0 hR1 (fun w hw => hψC w (by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw]; exact hR1))
  have hC2 := hcoef hs₀ hs₁ (fun w hw => hψη w (sphere_subset_closedBall hw))
  rw [← hT.tsum_eq, ← hT.summable.sum_add_tsum_nat_add N]
  have h1 : ‖∑ n ∈ Finset.range N, T n‖ ≤ ε / 2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hC2 n).trans ?_)
    rw [← Finset.mul_sum, ← hS, hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : ‖∑' n, T (n + N)‖ ≤ ε / 2 := by
    have h3 : HasSum (fun n : ℕ => C * q ^ N * q ^ n) (C * q ^ N * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
    refine (tsum_of_norm_bounded h3 fun n => ?_).trans hN
    refine (hC1 (n + N)).trans (le_of_eq ?_)
    rw [← hq, pow_add]; ring
  exact (norm_add_le _ _).trans (by linarith)

/-- The logarithm, chosen for every function that has one. -/
noncomputable def Lg (F : ℂ → ℂ) : ℂ → ℂ := by
  classical exact if h : ∃ ℓ, IsLog F ℓ then h.choose else fun _ => 0

lemma Lg_spec {F ℓ : ℂ → ℂ} (h : IsLog F ℓ) : IsLog F (Lg F) := by
  classical
  have h1 : ∃ ℓ, IsLog F ℓ := ⟨ℓ, h⟩
  rw [Lg, dite_eq_left h1]; exact h1.choose_spec

/-- The logarithm of the rescaled function. -/
lemma IsLog.scale {F ℓ : ℂ → ℂ} (h : IsLog F ℓ) {s : ℂ} (hs : ‖s‖ ≤ 1) : IsLog (fun z => F (s * z)) fun z => ℓ (s * z) := by
  have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, s * z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_mul]
    exact mul_le_one_aux hs (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)
  refine ⟨h.cont.comp (by fun_prop) h1, by simp [h.zero], fun z hz => h.exp _ (h1 z hz)⟩

lemma IsLog.differentiableOn {F ℓ : ℂ → ℂ} (h : IsLog F ℓ) (hF : Differentiable ℂ F) :
    DifferentiableOn ℂ ℓ (ball 0 1) := by
  have h0m : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨g, k, d⟩ := exists_isLog_deriv hF (by rw [← h.exp 0 h0m, h.zero, Complex.exp_zero])
    fun z hz => by rw [← h.exp z hz]; exact Complex.exp_ne_zero _
  intro z hz
  have h1 : ℓ =ᶠ[𝓝 z] g := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy using h.unique k y (ball_subset_closedBall hy)
  exact ((d z (ball_subset_closedBall hz)).differentiableAt.congr_of_eventuallyEq h1).differentiableWithinAt

/-- **The logarithm depends analytically on a parameter.** -/
lemma analytic_log {V : Set ℂ} (hV : IsOpen V) {G : ℂ → ℂ → ℂ} {ℓ : ℂ → ℂ → ℂ} (hℓ : ∀ v ∈ V, IsLog (G v) (ℓ v))
    (hcont : ∀ v₀ ∈ V, ∀ ε > 0, ∀ᶠ v in 𝓝 v₀, ∀ z ∈ closedBall (0 : ℂ) 1, ‖G v z - G v₀ z‖ ≤ ε)
    (hGz : ∀ v ∈ V, Continuous (G v)) {z₂ : ℂ} (hz₂ : z₂ ∈ closedBall (0 : ℂ) 1)
    (han : DifferentiableOn ℂ (fun v => G v z₂) V) : DifferentiableOn ℂ (fun v => ℓ v z₂) V := by
  intro v₀ hv₀
  have h0 := hℓ v₀ hv₀
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, G v₀ z ≠ 0 := fun z hz => by
    rw [← h0.exp z hz]; exact Complex.exp_ne_zero _
  -- a lower bound for the modulus
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn ⟨0, mem_closedBall_self zero_le_one⟩
    (hGz v₀ hv₀).norm.continuousOn
  set m := ‖G v₀ z₀‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 (hne z₀ hz₀)
  have hnear : ∀ᶠ v in 𝓝 v₀, ℓ v z₂ = ℓ v₀ z₂ + Complex.log (G v z₂ / G v₀ z₂) := by
    filter_upwards [hcont v₀ hv₀ (m / 2) (by positivity), hV.mem_nhds hv₀] with v h1 h2
    have hquot : ∀ z ∈ closedBall (0 : ℂ) 1, G v z / G v₀ z ∈ Complex.slitPlane := by
      intro z hz
      have h3 : m ≤ ‖G v₀ z‖ := hmin hz
      have h4 : ‖G v z / G v₀ z - 1‖ < 1 := by
        rw [div_sub_one (hne z hz), norm_div, div_lt_one (hm0.trans_le h3)]
        linarith [h1 z hz]
      have h5 := Complex.mem_slitPlane_of_norm_lt_one h4
      rwa [add_sub_cancel] at h5
    have h3 : IsLog (G v) fun z => ℓ v₀ z + Complex.log (G v z / G v₀ z) := by
      refine ⟨h0.cont.add ?_, ?_, fun z hz => ?_⟩
      · exact ContinuousOn.clog ((hGz v h2).continuousOn.div (hGz v₀ hv₀).continuousOn hne) hquot
      · have h4 : G v 0 = 1 := by
          rw [← (hℓ v h2).exp 0 (mem_closedBall_self zero_le_one), (hℓ v h2).zero, Complex.exp_zero]
        have h5 : G v₀ 0 = 1 := by
          rw [← h0.exp 0 (mem_closedBall_self zero_le_one), h0.zero, Complex.exp_zero]
        rw [h0.zero, h4, h5]; simp
      · rw [Complex.exp_add, h0.exp z hz, Complex.exp_log (Complex.slitPlane_ne_zero (hquot z hz)),
          mul_div_cancel₀ _ (hne z hz)]
    exact (hℓ v h2).unique h3 z₂ hz₂
  have h1 : DifferentiableAt ℂ (fun v => ℓ v₀ z₂ + Complex.log (G v z₂ / G v₀ z₂)) v₀ := by
    refine DifferentiableAt.const_add _ (DifferentiableAt.clog ((han.differentiableAt (hV.mem_nhds hv₀)).div_const _) ?_)
    rw [div_self (hne z₂ hz₂)]; exact Complex.one_mem_slitPlane
  exact (h1.congr_of_eventuallyEq hnear).differentiableWithinAt

end Abstract

section Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- **The pressure** of bodies `x + l K` with the density `g` of the sizes: for all large regions the partition function
has a logarithm (in particular it has no zeros for `|z| ≤ 1`), and the logarithm per volume at `z = 1` converges
to `P`. -/
def HasPressure (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] (g : ℝ → ℂ) (P : ℂ) : Prop :=
  ∃ ℓ : Set E → ℂ → ℂ, (∀ᶠ Λ in vanHove E, IsLog (XiS E g Λ) (ℓ Λ)) ∧
    Tendsto (fun Λ => ℓ Λ 1 / volume.real Λ) (vanHove E) (𝓝 P)

/-- The pressure is unique. -/
lemma HasPressure.unique {g : ℝ → ℂ} {P P' : ℂ} (h : HasPressure E g P) (h' : HasPressure E g P') : P = P' := by
  obtain ⟨ℓ, h1, h2⟩ := h
  obtain ⟨ℓ', h3, h4⟩ := h'
  refine tendsto_nhds_unique (h2.congr' ?_) h4
  filter_upwards [h1, h3] with Λ k1 k2
  rw [k1.unique k2 1 (mem_closedBall_zero_iff.2 (by simp))]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] in
lemma XiS_mul (c : ℂ) (g : ℝ → ℂ) (Λ : Set E) (z : ℂ) : XiS E (fun l => c * g l) Λ z = XiS E g Λ (c * z) := by
  have h1 : (fun X : E × ℝ => z * (ind Λ X.1 * (c * g X.2))) = fun X => c * z * (ind Λ X.1 * g X.2) := by
    funext X; ring
  rw [XiS, XiS, h1]

lemma XiS_differentiable {g : ℝ → ℂ} (hg : Act volume g) {Λ : Set E} (hΛ : MeasurableSet Λ)
    (hΛb : Bornology.IsBounded Λ) : Differentiable ℂ (XiS E g Λ) := by
  have h1 : ZZ (restM E g) volume Λ = XiS E g Λ := funext fun z => ZZ_restM g Λ z
  rw [← h1]
  exact fun z => (hasDerivAt_ZZ (restM_hyp (E := E) hg le_rfl le_rfl) hΛ hΛb z).2.differentiableAt

/-- The activity of the gas, and its integral. -/
lemma act_XiS {f : ℝ → ℂ} (hf : Act volume f) {Λ : Set E} (hΛ : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) (z : ℂ) :
    Act ((volume : Measure E).prod (volume : Measure ℝ)) (fun X : E × ℝ => z * (ind Λ X.1 * f X.2)) ∧
      ∫ X : E × ℝ, ‖z * (ind Λ X.1 * f X.2)‖ ∂((volume : Measure E).prod (volume : Measure ℝ)) =
        ‖z‖ * (volume.real Λ * ∫ l, ‖f l‖) := by
  have hi : Integrable (ind Λ : E → ℂ) := integrable_ind hΛ hΛb
  refine ⟨⟨(((measurable_ind hΛ).comp measurable_fst).mul (hf.meas.comp measurable_snd)).const_mul z,
    (hi.mul_prod hf.int).const_mul z⟩, ?_⟩
  have h3 : ∀ X : E × ℝ, ‖z * (ind Λ X.1 * f X.2)‖ = ‖z‖ * (‖ind Λ X.1‖ * ‖f X.2‖) := fun X => by
    rw [norm_mul, norm_mul]
  have h1 : ∀ x, ‖ind Λ x‖ = Λ.indicator (fun _ => (1 : ℝ)) x := fun x => by
    rw [ind, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
  simp only [h3]
  rw [integral_const_mul, integral_prod_mul (fun x : E => ‖ind Λ x‖) (fun l => ‖f l‖)]
  simp only [h1]
  rw [integral_indicator hΛ, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] in
/-- The dependence of a partition function on the activity. -/
lemma Z_sub_le {𝒳 : Type} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ] {o : 𝒳 → 𝒳 → Prop}
    (ho : MeasurableSet {p : 𝒳 × 𝒳 | o p.1 p.2}) (hs : ∀ x y, o x y → o y x) {H H' : 𝒳 → ℂ} (hH : Act μ H)
    (hH' : Act μ H') {a b : ℝ} (ha : ∫ x, ‖H x‖ ∂μ ≤ a) (hb : ∫ x, ‖H' x - H x‖ ∂μ ≤ b) :
    ‖Z μ o H' - Z μ o H‖ ≤ b * Real.exp (a + b) := by
  have hd : Act μ fun x => H' x - H x := ⟨hH'.meas.sub hH.meas, hH'.int.sub hH.int⟩
  have h1 := norm_Z_add_sub_le ho hs hH hd
  have h2 : (fun x => H x + (H' x - H x)) = H' := by funext x; ring
  rw [h2] at h1
  have h0 : 0 ≤ ∫ x, ‖H' x - H x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have h3 : ∫ x, (‖H x‖ + ‖H' x - H x‖) ∂μ ≤ a + b := by
    rw [integral_add hH.int.norm hd.int.norm]; exact add_le_add ha hb
  exact h1.trans (mul_le_mul hb (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (h0.trans hb))

/-- The dependence of the partition function on the density. -/
lemma XiS_sub_le {g g' : ℝ → ℂ} (hg : Act volume g) (hg' : Act volume g') {Λ : Set E} (hΛ : MeasurableSet Λ)
    (hΛb : Bornology.IsBounded Λ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖XiS E g' Λ z - XiS E g Λ z‖ ≤
      volume.real Λ * (∫ l, ‖g' l - g l‖) * Real.exp (volume.real Λ * ((∫ l, ‖g l‖) + ∫ l, ‖g' l - g l‖)) := by
  have hd : Act volume fun l => g' l - g l := ⟨hg'.meas.sub hg.meas, hg'.int.sub hg.int⟩
  obtain ⟨a1, b1⟩ := act_XiS (E := E) hg hΛ hΛb z
  obtain ⟨a2, _⟩ := act_XiS (E := E) hg' hΛ hΛb z
  obtain ⟨_, b3⟩ := act_XiS (E := E) hd hΛ hΛb z
  have hV : 0 ≤ volume.real Λ := measureReal_nonneg
  have h1 : ∫ X : E × ℝ, ‖z * (ind Λ X.1 * g X.2)‖ ∂((volume : Measure E).prod (volume : Measure ℝ)) ≤
      volume.real Λ * ∫ l, ‖g l‖ := by
    rw [b1]; exact mul_le_of_le_one_left (mul_nonneg hV (integral_nonneg fun _ => norm_nonneg _)) hz
  have h2 : ∫ X : E × ℝ, ‖z * (ind Λ X.1 * g' X.2) - z * (ind Λ X.1 * g X.2)‖
      ∂((volume : Measure E).prod (volume : Measure ℝ)) ≤ volume.real Λ * ∫ l, ‖g' l - g l‖ := by
    have h3 : ∀ X : E × ℝ, z * (ind Λ X.1 * g' X.2) - z * (ind Λ X.1 * g X.2) =
        z * (ind Λ X.1 * (g' X.2 - g X.2)) := fun X => by ring
    simp only [h3]
    rw [b3]; exact mul_le_of_le_one_left (mul_nonneg hV (integral_nonneg fun _ => norm_nonneg _)) hz
  have h4 := Z_sub_le (o := fun X X' : E × ℝ => dist X.1 X'.1 ≤ (X.2 + X'.2) / 2) measurableSet_overlap
    (fun X Y h => by rw [dist_comm]; linarith) a1 a2 h1 h2
  rw [mul_add]; exact h4

/-- **The pressure of an analytic family.** Let the densities `f_v` depend analytically on `v` in the open set `V`, with a
common bound `H` that decays faster than a certain exponential of the volume. If for some `z₁ > 1` the logarithms of the
partition functions with the densities `z₁ f_v` exist for all large regions and are at most of the order of the
volume, uniformly in `v`, then the pressure of `f_v` exists and is analytic in `V`. -/
theorem pressure_family {C₂ δ₀ C₀ : ℝ} (hSP : SmallPressure E C₂ δ₀ C₀) {V : Set ℂ} (hV : IsOpen V) {f : ℂ → ℝ → ℂ} {z₁ C : ℝ} (hz₁ : 1 < z₁)
    (hf : ∀ l, DifferentiableOn ℂ (fun v => f v l) V) (hm : ∀ v ∈ V, Measurable (f v)) {H : ℝ → ℝ}
    (hH : Integrable fun l => H l * Real.exp (C₂ * (1 + |l| / 2) ^ dm E))
    (hb : ∀ v ∈ V, ∀ l, ‖f v l‖ ≤ H l)
    (hlog : ∀ᶠ Λ in vanHove E, ∀ v ∈ V, ∃ ℓ : ℂ → ℂ, IsLog (XiS E (fun l => (z₁ : ℂ) * f v l) Λ) ℓ ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖ℓ z‖ ≤ C * volume.real Λ) :
    ∃ P : ℂ → ℂ, DifferentiableOn ℂ P V ∧ ∀ v ∈ V, HasPressure E (f v) (P v) := by
  rcases V.eq_empty_or_nonempty with hVe | ⟨v₁, hv₁⟩
  · exact ⟨fun _ => 0, by rw [hVe]; exact differentiableOn_empty, fun v hv => by rw [hVe] at hv; exact absurd hv (notMem_empty v)⟩
  have hC₂ := hSP.C2
  have hδ₀ := hSP.δ0
  have hcauchy := hSP.cauchy
  have hH0 : ∀ l, 0 ≤ H l := fun l => (norm_nonneg _).trans (hb v₁ hv₁ l)
  have hz₁0 : 0 < z₁ := by linarith
  have hact : ∀ v ∈ V, Act volume (f v) := fun v hv => by
    refine ⟨hm v hv, Integrable.mono' hH (hm v hv).aestronglyMeasurable (Eventually.of_forall fun l => ?_)⟩
    exact (hb v hv l).trans (le_mul_of_one_le_right (hH0 l) (Real.one_le_exp (by positivity)))
  have hact₁ : ∀ v ∈ V, Act volume fun l => (z₁ : ℂ) * f v l := fun v hv =>
    ⟨(hact v hv).meas.const_mul _, (hact v hv).int.const_mul _⟩
  -- a small disc
  set J := ∫ l, H l * Real.exp (C₂ * (1 + |l| / 2) ^ dm E) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun l => mul_nonneg (hH0 l) (Real.exp_pos _).le
  set s₀ := min (1 / 2) (δ₀ / (z₁ * (J + 1))) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hs₀1 : s₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : ∀ v ∈ V, SmallAct E C₂ δ₀ fun l => (s₀ : ℂ) * ((z₁ : ℂ) * f v l) := by
    intro v hv
    have h1 : ∀ l, ‖(s₀ : ℂ) * ((z₁ : ℂ) * f v l)‖ = s₀ * z₁ * ‖f v l‖ := fun l => by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hs₀0, abs_of_pos hz₁0, mul_assoc]
    have h2 : ∀ l, ‖(s₀ : ℂ) * ((z₁ : ℂ) * f v l)‖ * Real.exp (C₂ * (1 + |l| / 2) ^ dm E) ≤
        s₀ * z₁ * (H l * Real.exp (C₂ * (1 + |l| / 2) ^ dm E)) := fun l => by
      rw [h1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb v hv l) (Real.exp_pos _).le) (by positivity)
    have hmeas : Measurable fun l => (s₀ : ℂ) * ((z₁ : ℂ) * f v l) := (hact₁ v hv).meas.const_mul _
    have hi : Integrable fun l => ‖(s₀ : ℂ) * ((z₁ : ℂ) * f v l)‖ * Real.exp (C₂ * (1 + |l| / 2) ^ dm E) := by
      refine Integrable.mono' (hH.const_mul (s₀ * z₁)) ?_ (Eventually.of_forall fun l => ?_)
      · have h3 : Measurable fun l : ℝ => Real.exp (C₂ * (1 + |l| / 2) ^ dm E) := by fun_prop
        exact (hmeas.norm.mul h3).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h2 l
    refine ⟨hmeas, hi, (integral_mono hi (hH.const_mul (s₀ * z₁)) h2).trans ?_⟩
    rw [integral_const_mul, ← hJ]
    calc s₀ * z₁ * J ≤ δ₀ / (z₁ * (J + 1)) * z₁ * (J + 1) := by
          have := min_le_right (1 / 2) (δ₀ / (z₁ * (J + 1)))
          gcongr; linarith
      _ = δ₀ := by field_simp
  -- the logarithm at `z = 1`
  set w₀ : ℂ := ((z₁⁻¹ : ℝ) : ℂ) with hw₀
  have hw₀n : ‖w₀‖ = z₁⁻¹ := by rw [hw₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hw₀1 : z₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz₁
  have hw₀m : w₀ ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, hw₀n]; exact hw₀1.le
  set L : Set E → ℂ → ℂ := fun Λ v => Lg (XiS E (fun l => (z₁ : ℂ) * f v l) Λ) w₀ / volume.real Λ with hL
  -- the Cauchy criterion, uniformly in `v`
  have hUC : UniformCauchySeqOn L (vanHove E) V := by
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨η, hη, htwo⟩ := two_discs (s₀ := s₀) (r := z₁⁻¹) (C := 2 * C) (ε := ε / 2) hs₀0 hs₀1 (by positivity) hw₀1
      (by positivity)
    have hev := hlog.and (vanHove_region (E := E))
    filter_upwards [hcauchy η hη, hev.prod_inl (vanHove E), hev.prod_inr (vanHove E)] with p h1 h2 h3 v hv
    obtain ⟨k1, m1, b1, v1⟩ := h2
    obtain ⟨k2, m2, b2, v2⟩ := h3
    obtain ⟨ℓ₁, i1, j1⟩ := k1 v hv
    obtain ⟨ℓ₂, i2, j2⟩ := k2 v hv
    have i1' := Lg_spec i1
    have i2' := Lg_spec i2
    set F := fun Λ : Set E => XiS E (fun l => (z₁ : ℂ) * f v l) Λ with hF
    refine hεu ?_
    have hsc : ∀ Λ : Set E, (fun z => F Λ ((s₀ : ℂ) * z)) = XiS E (fun l => (s₀ : ℂ) * ((z₁ : ℂ) * f v l)) Λ := fun Λ => by
      funext z; rw [XiS_mul (s₀ : ℂ) (fun l => (z₁ : ℂ) * f v l)]
    have hs₀n : ‖(s₀ : ℂ)‖ = s₀ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀0]
    have h4 := htwo (fun z => Lg (F p.1) z / volume.real p.1 - Lg (F p.2) z / volume.real p.2)
      (((i1'.differentiableOn (XiS_differentiable (hact₁ v hv) m1 b1)).div_const _).sub
        ((i2'.differentiableOn (XiS_differentiable (hact₁ v hv) m2 b2)).div_const _)) (fun z hz => ?_) (fun z hz => ?_)
      w₀ (by rw [mem_closedBall_zero_iff, hw₀n])
    · rw [dist_eq_norm]
      exact h4.trans_lt (by linarith)
    · -- the bound in the unit disc
      have hz' := ball_subset_closedBall hz
      have e1 : ∀ {Λ : Set E} {ℓ : ℂ → ℂ}, 0 < volume.real Λ → IsLog (F Λ) ℓ → IsLog (F Λ) (Lg (F Λ)) →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖ℓ z‖ ≤ C * volume.real Λ) → ‖Lg (F Λ) z / volume.real Λ‖ ≤ C := by
        intro Λ ℓ hVol a1 a2 a3
        rw [a2.unique a1 z hz', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hVol, div_le_iff₀ hVol]
        exact a3 z hz'
      refine (norm_sub_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add (e1 v1 i1 i1' j1) (e1 v2 i2 i2' j2)
    · -- the small disc
      set y : ℂ := z / s₀ with hy
      have hs₀c : (s₀ : ℂ) ≠ 0 := by exact_mod_cast hs₀0.ne'
      have hsy : (s₀ : ℂ) * y = z := by rw [hy, mul_div_cancel₀ _ hs₀c]
      have hy1 : y ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, hy, norm_div, hs₀n, div_le_one hs₀0]
        exact mem_closedBall_zero_iff.1 hz
      have k1' := i1'.scale (s := (s₀ : ℂ)) (by rw [hs₀n]; exact hs₀1.le)
      have k2' := i2'.scale (s := (s₀ : ℂ)) (by rw [hs₀n]; exact hs₀1.le)
      have k1'' : IsLog (XiS E (fun l => (s₀ : ℂ) * ((z₁ : ℂ) * f v l)) p.1) fun z => Lg (F p.1) ((s₀ : ℂ) * z) := by
        rw [← hsc]; exact k1'
      have k2'' : IsLog (XiS E (fun l => (s₀ : ℂ) * ((z₁ : ℂ) * f v l)) p.2) fun z => Lg (F p.2) ((s₀ : ℂ) * z) := by
        rw [← hsc]; exact k2'
      have h5 := h1 _ (hsmall v hv) _ _ k1'' k2'' y hy1
      beta_reduce at h5
      rwa [hsy] at h5
  -- the limit
  have hlim : ∀ v, ∃ P : ℂ, v ∈ V → Tendsto (fun Λ => L Λ v) (vanHove E) (𝓝 P) := by
    intro v
    by_cases hv : v ∈ V
    · have h1 : Cauchy (map (fun Λ => L Λ v) (vanHove E)) := by
        refine cauchy_map_iff.2 ⟨inferInstance, fun u hu => ?_⟩
        exact (hUC u hu).mono fun p hp => hp v hv
      obtain ⟨P, hP⟩ := CompleteSpace.complete h1
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose P hP using hlim
  have hunif : TendstoUniformlyOn L P (vanHove E) V := hUC.tendstoUniformlyOn_of_tendsto hP
  refine ⟨P, hunif.tendstoLocallyUniformlyOn.differentiableOn ?_ hV, fun v hv => ?_⟩
  · -- analyticity in a finite region
    filter_upwards [hlog, vanHove_region (E := E)] with Λ hlogΛ hreg
    obtain ⟨hΛ, hΛb, hVol⟩ := hreg
    refine DifferentiableOn.div_const ?_ _
    refine analytic_log hV (G := fun v => XiS E (fun l => (z₁ : ℂ) * f v l) Λ)
      (ℓ := fun v => Lg (XiS E (fun l => (z₁ : ℂ) * f v l) Λ)) (fun v hv => ?_) (fun v₀ hv₀ ε hε => ?_) (fun v hv =>
        (XiS_differentiable (hact₁ v hv) hΛ hΛb).continuous) hw₀m ?_
    · obtain ⟨ℓ, h1, _⟩ := hlogΛ v hv
      exact Lg_spec h1
    · -- continuity in the parameter
      have h1 : Tendsto (fun v => ∫ l, ‖(z₁ : ℂ) * f v l - (z₁ : ℂ) * f v₀ l‖) (𝓝 v₀) (𝓝 (∫ _l : ℝ, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun l => 2 * z₁ * (H l * Real.exp (C₂ * (1 + |l| / 2) ^ dm E)))
          ?_ ?_ (hH.const_mul _) (Eventually.of_forall fun l => ?_)
        · filter_upwards [hV.mem_nhds hv₀] with v hv
          exact ((hact₁ v hv).meas.sub (hact₁ v₀ hv₀).meas).norm.aestronglyMeasurable
        · filter_upwards [hV.mem_nhds hv₀] with v hv
          refine Eventually.of_forall fun l => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hz₁0]
          have h2 : ‖f v l - f v₀ l‖ ≤ 2 * H l := (norm_sub_le _ _).trans (by linarith [hb v hv l, hb v₀ hv₀ l])
          have h3 : H l ≤ H l * Real.exp (C₂ * (1 + |l| / 2) ^ dm E) :=
            le_mul_of_one_le_right (hH0 l) (Real.one_le_exp (by positivity))
          calc z₁ * ‖f v l - f v₀ l‖ ≤ z₁ * (2 * (H l * Real.exp (C₂ * (1 + |l| / 2) ^ dm E))) := by
                gcongr; linarith
            _ = _ := by ring
        · have h2 : ContinuousAt (fun v => ‖(z₁ : ℂ) * f v l - (z₁ : ℂ) * f v₀ l‖) v₀ :=
            (((hf l).differentiableAt (hV.mem_nhds hv₀)).continuousAt.const_mul _ |>.sub continuousAt_const).norm
          have h3 := h2.tendsto
          simpa using h3
      rw [integral_zero] at h1
      set N₀ := ∫ l, ‖(z₁ : ℂ) * f v₀ l‖ with hN₀
      have h2 : Tendsto (fun x : ℝ => volume.real Λ * x * Real.exp (volume.real Λ * (N₀ + x))) (𝓝 0)
          (𝓝 (volume.real Λ * 0 * Real.exp (volume.real Λ * (N₀ + 0)))) := by
        have : Continuous fun x : ℝ => volume.real Λ * x * Real.exp (volume.real Λ * (N₀ + x)) := by fun_prop
        exact this.tendsto 0
      rw [mul_zero, zero_mul] at h2
      filter_upwards [(h2.comp h1).eventually (gt_mem_nhds hε), hV.mem_nhds hv₀] with v h3 hv z hz
      exact (XiS_sub_le (hact₁ v₀ hv₀) (hact₁ v hv) hΛ hΛb (mem_closedBall_zero_iff.1 hz)).trans h3.le
    · -- analyticity for fixed `z`
      have h1 : ∀ v, XiS E (fun l => (z₁ : ℂ) * f v l) Λ w₀ = ZZ (restM E (f v)) volume Λ 1 := fun v => by
        rw [ZZ_restM, XiS_mul]
        congr 1
        rw [hw₀, ← Complex.ofReal_mul, mul_inv_cancel₀ hz₁0.ne', Complex.ofReal_one]
      simp only [h1]
      refine ZZ_analytic (ν := (volume : Measure ℝ)) hV (M := fun v => restM E (f v))
        (o := fun X X' : E × ℝ => dist X.1 X'.1 ≤ (X.2 + X'.2) / 2) (fun _ => rfl) measurableSet_overlap
        (fun X Y h => by rw [dist_comm]; linarith) hΛ hΛb (fun l => ?_) (fun v hv => ?_)
        (H := fun l => H l * Real.exp (C₂ * (1 + |l| / 2) ^ dm E)) hH fun v hv l => ?_
      · have h2 : (fun v => (restM E (f v)).f₁ l + (restM E (f v)).f₂ l) = fun v => f v l := by
          funext v; exact zero_add _
        rw [h2]; exact hf l
      · have h2 : (fun l => (restM E (f v)).f₁ l + (restM E (f v)).f₂ l) = f v := by
          funext l; exact zero_add _
        rw [h2]; exact hm v hv
      · have h2 : (restM E (f v)).f₁ l + (restM E (f v)).f₂ l = f v l := zero_add _
        rw [h2]
        exact (hb v hv l).trans (le_mul_of_one_le_right (hH0 l) (Real.one_le_exp (by positivity)))
  · -- the pressure
    refine ⟨fun Λ z => Lg (XiS E (fun l => (z₁ : ℂ) * f v l) Λ) (w₀ * z), ?_, ?_⟩
    · filter_upwards [hlog] with Λ hlogΛ
      obtain ⟨ℓ, h1, _⟩ := hlogΛ v hv
      have h2 := (Lg_spec h1).scale (s := w₀) (by rw [hw₀n]; exact hw₀1.le)
      have h3 : (fun z => XiS E (fun l => (z₁ : ℂ) * f v l) Λ (w₀ * z)) = XiS E (f v) Λ := by
        funext z
        rw [XiS_mul, ← mul_assoc, hw₀, ← Complex.ofReal_mul, mul_inv_cancel₀ hz₁0.ne', Complex.ofReal_one, one_mul]
      rwa [h3] at h2
    · simp only [mul_one]; exact hP v hv

end Family

/-! ## 4. The unit of length -/

section Dilation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- The region in other units of length. -/
def dil (s : ℝ) (Λ : Set E) : Set E := {y | s • y ∈ Λ}

/-- Dilations of positions and sizes. -/
lemma map_dilation {s : ℝ} (hs : 0 < s) : ((volume : Measure E).prod (volume : Measure ℝ)).map
    ((MeasurableEquiv.smul₀ s hs.ne' : E ≃ᵐ E).prodCongr (MeasurableEquiv.smul₀ s hs.ne' : ℝ ≃ᵐ ℝ)) =
      ((s ^ (dm E + 1))⁻¹).toNNReal • (volume : Measure E).prod (volume : Measure ℝ) := by
  have h1 := Measure.map_addHaar_smul (volume : Measure E) hs.ne'
  have h2 := Measure.map_addHaar_smul (volume : Measure ℝ) hs.ne'
  have h3 : ((volume : Measure E).prod (volume : Measure ℝ)).map
      ((MeasurableEquiv.smul₀ s hs.ne' : E ≃ᵐ E).prodCongr (MeasurableEquiv.smul₀ s hs.ne' : ℝ ≃ᵐ ℝ)) =
        ((volume : Measure E).map (s • ·)).prod ((volume : Measure ℝ).map (s • ·)) :=
    (Measure.map_prod_map _ _ (measurable_const_smul s) (measurable_const_smul s)).symm
  rw [h3, h1, h2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have h4 : ENNReal.ofReal |(s ^ Module.finrank ℝ E)⁻¹| * ENNReal.ofReal |(s ^ Module.finrank ℝ ℝ)⁻¹| =
      ((((s ^ (dm E + 1))⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), Module.finrank_self, abs_of_pos (by positivity), abs_of_pos (by positivity),
      pow_one, ← mul_inv, ← pow_succ]
    rfl
  rw [h4]; rfl

/-- **The partition function in other units of length.** -/
lemma XiS_dilate (g : ℝ → ℂ) {s : ℝ} (hs : 0 < s) (Λ : Set E) (z : ℂ) :
    XiS E (fun l => ((s ^ (dm E + 1) : ℝ) : ℂ) * g (s * l)) (dil s Λ) z = XiS E g Λ z := by
  set φ := (MeasurableEquiv.smul₀ s hs.ne' : E ≃ᵐ E).prodCongr (MeasurableEquiv.smul₀ s hs.ne' : ℝ ≃ᵐ ℝ) with hφ
  have hφe : ∀ X : E × ℝ, φ X = (s • X.1, s * X.2) := fun X => rfl
  set k := s ^ (dm E + 1) with hk
  have hk0 : 0 < k := by positivity
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  have h1 := Z_comp (μ := (volume : Measure E).prod (volume : Measure ℝ)) (μ' := (volume : Measure E).prod volume) φ
    (map_dilation hs) (fun X X' : E × ℝ => dist X.1 X'.1 ≤ (X.2 + X'.2) / 2) fun X => (k : ℂ) * (z * (ind Λ X.1 * g X.2))
  have h2 : (fun X X' : E × ℝ => dist (φ X).1 (φ X').1 ≤ ((φ X).2 + (φ X').2) / 2) =
      fun X X' => dist X.1 X'.1 ≤ (X.2 + X'.2) / 2 := by
    funext X X'
    simp only [hφe]
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hs]
    have h3 : (s * X.2 + s * X'.2) / 2 = s * ((X.2 + X'.2) / 2) := by ring
    rw [h3, mul_le_mul_iff_right₀ hs]
  rw [h2] at h1
  have h4 : (fun X : E × ℝ => (k : ℂ) * (z * (ind Λ (φ X).1 * g (φ X).2))) =
      fun X => z * (ind (dil s Λ) X.1 * ((k : ℂ) * g (s * X.2))) := by
    funext X
    have h5 : ind Λ (φ X).1 = ind (dil s Λ) X.1 := by
      rw [hφe, ind, ind]
      by_cases h6 : s • X.1 ∈ Λ
      · rw [indicator_of_mem h6, indicator_of_mem (show X.1 ∈ dil s Λ from h6)]
      · rw [indicator_of_notMem h6, indicator_of_notMem (show X.1 ∉ dil s Λ from h6)]
    rw [h5, hφe]; ring
  have h7 : (fun X : E × ℝ => (((k⁻¹).toNNReal : ℝ≥0) : ℂ) * ((k : ℂ) * (z * (ind Λ X.1 * g X.2)))) =
      fun X => z * (ind Λ X.1 * g X.2) := by
    funext X
    have h8 : (((k⁻¹).toNNReal : ℝ≥0) : ℂ) = (k : ℂ)⁻¹ := by
      have h9 : (((k⁻¹).toNNReal : ℝ≥0) : ℝ) = k⁻¹ := Real.coe_toNNReal _ (by positivity)
      calc (((k⁻¹).toNNReal : ℝ≥0) : ℂ) = ((((k⁻¹).toNNReal : ℝ≥0) : ℝ) : ℂ) := rfl
        _ = ((k⁻¹ : ℝ) : ℂ) := by rw [h9]
        _ = (k : ℂ)⁻¹ := Complex.ofReal_inv k
    rw [h8, ← mul_assoc, inv_mul_cancel₀ hkc, one_mul]
  rw [h4, h7] at h1
  exact h1

lemma volume_dil {s : ℝ} (hs : 0 < s) (Λ : Set E) : volume.real (dil s Λ) = (s ^ dm E)⁻¹ * volume.real Λ := by
  have h1 := Measure.addHaar_preimage_smul (volume : Measure E) hs.ne' Λ
  have h2 : dil s Λ = (s • ·) ⁻¹' Λ := rfl
  rw [measureReal_def, h2, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]
  rfl

lemma thickening_dil {s : ℝ} (hs : 0 < s) (Λ : Set E) (n : ℝ) :
    thickening n (dil s Λ) = dil s (thickening (s * n) Λ) := by
  ext y
  constructor
  · intro h
    obtain ⟨y', h1, h2⟩ := mem_thickening_iff.1 h
    refine mem_thickening_iff.2 ⟨s • y', h1, ?_⟩
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_mul_of_pos_left h2 hs
  · intro h
    obtain ⟨x, h1, h2⟩ := mem_thickening_iff.1 (show s • y ∈ thickening (s * n) Λ from h)
    have h3 : s • (s⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    refine mem_thickening_iff.2 ⟨s⁻¹ • x, by show s • (s⁻¹ • x) ∈ Λ; rw [h3]; exact h1, ?_⟩
    rw [← h3, dist_smul₀, Real.norm_eq_abs, abs_of_pos hs] at h2
    exact lt_of_mul_lt_mul_left h2 hs.le

/-- Large regions are large in all units of length. -/
lemma vanHove_dil {s : ℝ} (hs : 0 < s) : Tendsto (dil s) (vanHove E) (vanHove E) := by
  intro S hS
  obtain ⟨n, η, hη, h⟩ := hS
  refine ⟨s * n, η, hη, fun Λ h1 h2 h3 h4 => h (dil s Λ) ?_ ?_ ?_ ?_⟩
  · exact (measurable_const_smul s) h1
  · obtain ⟨r, hr⟩ := h2.subset_ball (0 : E)
    refine (isBounded_ball (x := (0 : E)) (r := r / s)).subset fun y hy => ?_
    have h5 := mem_ball_zero_iff.1 (hr hy)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h5
    rw [mem_ball_zero_iff, lt_div_iff₀ hs, mul_comm]; exact h5
  · rw [volume_dil hs]; positivity
  · have h5 : layer (dil s Λ) n = dil s (layer Λ (s * n)) := by
      have h6 : (dil s Λ)ᶜ = dil s Λᶜ := rfl
      rw [layer, h6, thickening_dil hs, thickening_dil hs]; rfl
    rw [h5, volume_dil hs, volume_dil hs]
    calc _ ≤ (s ^ dm E)⁻¹ * (η * volume.real Λ) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring

lemma dil_inv {s : ℝ} (hs : 0 < s) (Λ : Set E) : dil s (dil s⁻¹ Λ) = Λ := by
  ext y
  show s⁻¹ • (s • y) ∈ Λ ↔ y ∈ Λ
  rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- **The pressure in other units of length.** -/
theorem HasPressure.dilate {g : ℝ → ℂ} {P : ℂ} (h : HasPressure E g P) {s : ℝ} (hs : 0 < s) :
    HasPressure E (fun l => ((s ^ (dm E + 1) : ℝ) : ℂ) * g (s * l)) (((s ^ dm E : ℝ) : ℂ) * P) := by
  obtain ⟨ℓ, h1, h2⟩ := h
  have hs' : 0 < s⁻¹ := by positivity
  have ht := vanHove_dil (E := E) hs'
  have hX : ∀ Λ : Set E, XiS E (fun l => ((s ^ (dm E + 1) : ℝ) : ℂ) * g (s * l)) Λ = XiS E g (dil s⁻¹ Λ) := fun Λ => by
    funext z
    conv_lhs => rw [← dil_inv hs Λ]
    exact XiS_dilate g hs _ z
  refine ⟨fun Λ => ℓ (dil s⁻¹ Λ), ?_, ?_⟩
  · filter_upwards [ht.eventually h1] with Λ h3
    rw [hX]; exact h3
  · have h3 := (h2.comp ht).const_mul (((s ^ dm E : ℝ) : ℂ))
    refine h3.congr fun Λ => ?_
    show ((s ^ dm E : ℝ) : ℂ) * (ℓ (dil s⁻¹ Λ) 1 / (volume.real (dil s⁻¹ Λ) : ℂ)) = ℓ (dil s⁻¹ Λ) 1 / (volume.real Λ : ℂ)
    rw [volume_dil hs', inv_pow, inv_inv]
    have h4 : ((s ^ dm E : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hs _).ne'
    rw [Complex.ofReal_mul]
    by_cases h5 : (volume.real Λ : ℂ) = 0
    · rw [h5]; simp
    · field_simp

/-! ### The weights of droplets with a complex unit of length -/

/-- The density `c l^(-α) exp(-a l^(n+1) + b l^(n+2))` of the sizes `l > 0`. -/
noncomputable def gD (n : ℕ) (α : ℝ) (c a b : ℂ) : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun l =>
  c * (((l ^ (-α) : ℝ) : ℂ) * Complex.exp (-a * (l : ℂ) ^ (n + 1) + b * (l : ℂ) ^ (n + 2)))

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] [FiniteDimensional ℝ E] in
lemma gD_dilate (D n : ℕ) (α : ℝ) (c a b : ℂ) {s : ℝ} (hs : 0 < s) :
    (fun l => ((s ^ (D + 1) : ℝ) : ℂ) * gD n α c a b (s * l)) =
      gD n α (c * ((s ^ ((D : ℝ) + 1 - α) : ℝ) : ℂ)) (a * (s : ℂ) ^ (n + 1)) (b * (s : ℂ) ^ (n + 2)) := by
  funext l
  rcases le_or_gt l 0 with hl | hl
  · have h1 : s * l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hl
    rw [gD, gD, indicator_of_notMem fun h : s * l ∈ Ioi (0 : ℝ) => absurd (mem_Ioi.1 h) (not_lt.2 h1),
      indicator_of_notMem fun h : l ∈ Ioi (0 : ℝ) => absurd (mem_Ioi.1 h) (not_lt.2 hl), mul_zero]
  · rw [gD, gD, indicator_of_mem (mem_Ioi.2 (mul_pos hs hl)), indicator_of_mem (mem_Ioi.2 hl)]
    have h1 : (s * l) ^ (-α) = s ^ (-α) * l ^ (-α) := Real.mul_rpow hs.le hl.le
    have h2 : s ^ ((D : ℝ) + 1 - α) = s ^ (D + 1) * s ^ (-α) := by
      have h3 : (D : ℝ) + 1 - α = ((D + 1 : ℕ) : ℝ) + -α := by push_cast; ring
      rw [h3, Real.rpow_add hs, Real.rpow_natCast]
    have h4 : -a * ((s * l : ℝ) : ℂ) ^ (n + 1) + b * ((s * l : ℝ) : ℂ) ^ (n + 2) =
        -(a * (s : ℂ) ^ (n + 1)) * (l : ℂ) ^ (n + 1) + b * (s : ℂ) ^ (n + 2) * (l : ℂ) ^ (n + 2) := by
      push_cast; ring
    rw [h1, h2, h4]; push_cast; ring

/-- **The weights at the field `e^λ` in the unit of length `e^τ`.** -/
noncomputable def gT (D n : ℕ) (ζ σ α : ℝ) (lam τ : ℂ) : ℝ → ℂ :=
  gD n α (ζ * Complex.exp ((((D : ℝ) + 1 - α : ℝ) : ℂ) * τ)) (σ * Complex.exp (((n + 1 : ℕ) : ℂ) * τ))
    (Complex.exp (lam + ((n + 2 : ℕ) : ℂ) * τ))

/-- A real change of the unit of length. -/
lemma gT_shift (n : ℕ) (ζ σ α : ℝ) (lam τ : ℂ) (u : ℝ) {P : ℂ} (h : HasPressure E (gT (dm E) n ζ σ α lam τ) P) :
    HasPressure E (gT (dm E) n ζ σ α lam (τ + u)) (Complex.exp ((dm E : ℂ) * u) * P) := by
  have hs : 0 < Real.exp u := Real.exp_pos u
  have h1 := h.dilate hs
  have h2 : (((Real.exp u) ^ dm E : ℝ) : ℂ) = Complex.exp ((dm E : ℂ) * u) := by
    rw [← Real.exp_nat_mul, Complex.ofReal_exp]; push_cast; rfl
  rw [h2] at h1
  have h3 : (fun l => (((Real.exp u) ^ (dm E + 1) : ℝ) : ℂ) * gT (dm E) n ζ σ α lam τ (Real.exp u * l)) =
      gT (dm E) n ζ σ α lam (τ + u) := by
    rw [gT, gD_dilate (dm E) n α _ _ _ hs, gT]
    have e1 : (((Real.exp u) ^ (((dm E : ℕ) : ℝ) + 1 - α) : ℝ) : ℂ) =
        Complex.exp (((((dm E : ℕ) : ℝ) + 1 - α : ℝ) : ℂ) * u) := by
      rw [← Real.exp_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
    have e2 : ∀ k : ℕ, ((Real.exp u : ℝ) : ℂ) ^ k = Complex.exp ((k : ℂ) * u) := fun k => by
      rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]
    rw [e1, e2, e2]
    congr 1
    · rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    · rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    · rw [← Complex.exp_add]; congr 1; ring
  rw [h3] at h1; exact h1

end Dilation

/-! ## 5. The two regimes on the path -/

section Regimes

lemma en_eq (n : ℕ) (l : ℝ) : en n l = 1 - qn n l := by rw [en, qn]; ring

lemma qn_nonneg (n : ℕ) {l : ℝ} (hl : 0 ≤ l) : 0 ≤ qn n l := by
  rw [qn_eq]; exact mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_sn n hl))

/-- For large sizes the exponent grows like the volume. -/
lemma qn_large (n : ℕ) {l : ℝ} (hl : 3 ≤ l) : (1 + l) ^ (n + 2) ≤ 2 ^ (n + 2) * qn n l := by
  have h1 := sn_lower n (show 0 ≤ l by linarith)
  have h2 : (1 + l) ^ 2 ≤ 4 * (l - 1) ^ 2 := by nlinarith
  have h3 : 0 ≤ (1 + l) ^ n := by positivity
  rw [qn_eq]
  calc (1 + l) ^ (n + 2) = (1 + l) ^ 2 * (1 + l) ^ n := by ring
    _ ≤ 4 * (l - 1) ^ 2 * (2 ^ n * sn n l) := mul_le_mul h2 h1 h3 (by positivity)
    _ = _ := by ring

/-- A common bound for the densities in a neighbourhood of a point of the path. -/
noncomputable def Hd (n : ℕ) (α c₀ S : ℝ) : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun l =>
  c₀ * (l ^ (-α) * Real.exp (S * en n l + (1 + l) ^ (n + 2)))

lemma Hd_of_pos (n : ℕ) (α c₀ S : ℝ) {l : ℝ} (hl : 0 < l) :
    Hd n α c₀ S l = c₀ * (l ^ (-α) * Real.exp (S * en n l + (1 + l) ^ (n + 2))) := indicator_of_mem (mem_Ioi.2 hl) _

lemma Hd_of_nonpos (n : ℕ) (α c₀ S : ℝ) {l : ℝ} (hl : l ≤ 0) : Hd n α c₀ S l = 0 :=
  indicator_of_notMem (fun h : l ∈ Ioi (0 : ℝ) => absurd (mem_Ioi.1 h) (not_lt.2 hl)) _

lemma measurable_Hd (n : ℕ) (α c₀ S : ℝ) : Measurable (Hd n α c₀ S) := by
  have h1 : Measurable fun l : ℝ => l ^ (-α) := measurable_id.pow_const _
  have h2 : Measurable fun l : ℝ => Real.exp (S * en n l + (1 + l) ^ (n + 2)) := by
    have : Continuous fun l : ℝ => Real.exp (S * en n l + (1 + l) ^ (n + 2)) := by unfold en; fun_prop
    exact this.measurable
  exact ((h1.mul h2).const_mul c₀).indicator measurableSet_Ioi

/-- The constant in the integral of the bound. -/
noncomputable def Kd (n : ℕ) (C₂ : ℝ) : ℝ := (C₂ + 1) * 4 ^ (n + 2) + 3

lemma Hd_exponent (n D : ℕ) (hn : D ≤ n + 2) {C₂ : ℝ} (hC₂ : 0 ≤ C₂) {S : ℝ} (hS : 2 ^ (n + 2) * (C₂ + 2) ≤ S) {l : ℝ}
    (hl : 0 < l) : S * en n l + (1 + l) ^ (n + 2) + C₂ * (1 + |l| / 2) ^ D ≤ S + Kd n C₂ + -l := by
  set W := (1 + l) ^ (n + 2) with hW
  have hS0 : 0 ≤ S := le_trans (by positivity) hS
  have h1 : (1 + |l| / 2) ^ D ≤ W := by
    rw [abs_of_pos hl]
    calc (1 + l / 2) ^ D ≤ (1 + l) ^ D := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ W := pow_le_pow_right₀ (by linarith) hn
  have h2 : C₂ * (1 + |l| / 2) ^ D ≤ C₂ * W := mul_le_mul_of_nonneg_left h1 hC₂
  have hq := qn_nonneg n hl.le
  have hW1 : 1 + l ≤ W := by
    rw [hW, pow_succ]; exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
  rw [en_eq, Kd]
  rcases le_or_gt l 3 with h3 | h3
  · have h4 : W ≤ 4 ^ (n + 2) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h5 : 0 ≤ S * qn n l := mul_nonneg hS0 hq
    have h6 : (C₂ + 1) * W ≤ (C₂ + 1) * 4 ^ (n + 2) := mul_le_mul_of_nonneg_left h4 (by linarith)
    nlinarith
  · have h4 := qn_large n h3.le
    have h5 : (C₂ + 2) * W ≤ S * qn n l := by
      calc (C₂ + 2) * W ≤ (C₂ + 2) * (2 ^ (n + 2) * qn n l) := mul_le_mul_of_nonneg_left h4 (by linarith)
        _ = 2 ^ (n + 2) * (C₂ + 2) * qn n l := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hS hq
    have h6 : 0 ≤ (C₂ + 1) * 4 ^ (n + 2) := by positivity
    nlinarith

/-- **The integral of the bound.** -/
lemma Hd_integral (n D : ℕ) (hn : D ≤ n + 2) {α : ℝ} (hα : α < 1) {C₂ : ℝ} (hC₂ : 0 ≤ C₂) {c₀ S : ℝ} (hc₀ : 0 ≤ c₀)
    (hS : 2 ^ (n + 2) * (C₂ + 2) ≤ S) : Integrable (fun l => Hd n α c₀ S l * Real.exp (C₂ * (1 + |l| / 2) ^ D)) ∧
      ∫ l, Hd n α c₀ S l * Real.exp (C₂ * (1 + |l| / 2) ^ D) ≤ c₀ * Real.exp (S + Kd n C₂) * Real.Gamma (1 - α) := by
  have hb : ∀ l, Hd n α c₀ S l * Real.exp (C₂ * (1 + |l| / 2) ^ D) ≤
      c₀ * Real.exp (S + Kd n C₂) * (Ioi (0 : ℝ)).indicator (fun l => Real.exp (-l) * l ^ (-α)) l := by
    intro l
    rcases le_or_gt l 0 with hl | hl
    · rw [Hd_of_nonpos n α c₀ S hl, indicator_of_notMem fun h : l ∈ Ioi (0 : ℝ) => absurd (mem_Ioi.1 h) (not_lt.2 hl)]
      simp
    · rw [Hd_of_pos n α c₀ S hl, indicator_of_mem (mem_Ioi.2 hl)]
      have h1 := Real.exp_le_exp.2 (Hd_exponent n D hn hC₂ hS hl)
      rw [Real.exp_add _ (C₂ * (1 + |l| / 2) ^ D), Real.exp_add _ (-l)] at h1
      have h2 : 0 ≤ l ^ (-α) := Real.rpow_nonneg hl.le _
      calc _ = c₀ * l ^ (-α) * (Real.exp (S * en n l + (1 + l) ^ (n + 2)) * Real.exp (C₂ * (1 + |l| / 2) ^ D)) := by ring
        _ ≤ c₀ * l ^ (-α) * (Real.exp (S + Kd n C₂) * Real.exp (-l)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
  have h0 : ∀ l, 0 ≤ Hd n α c₀ S l := fun l => by
    rcases le_or_gt l 0 with hl | hl
    · rw [Hd_of_nonpos n α c₀ S hl]
    · rw [Hd_of_pos n α c₀ S hl]
      have h2 : 0 ≤ l ^ (-α) := Real.rpow_nonneg hl.le _
      positivity
  have hg := (gamma_integrable hα).const_mul (c₀ * Real.exp (S + Kd n C₂))
  have hm : Measurable fun l : ℝ => Real.exp (C₂ * (1 + |l| / 2) ^ D) := by fun_prop
  have hi : Integrable fun l => Hd n α c₀ S l * Real.exp (C₂ * (1 + |l| / 2) ^ D) := by
    refine Integrable.mono' hg ((measurable_Hd n α c₀ S).mul hm).aestronglyMeasurable (Eventually.of_forall fun l => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 l) (Real.exp_pos _).le)]; exact hb l
  refine ⟨hi, (integral_mono hi hg hb).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, gamma_integral hα]

lemma measurable_gD (n : ℕ) (α : ℝ) (c a b : ℂ) : Measurable (gD n α c a b) := by
  have h1 : Measurable fun l : ℝ => ((l ^ (-α) : ℝ) : ℂ) := Complex.measurable_ofReal.comp (measurable_id.pow_const _)
  have h3 : Measurable fun l : ℝ => Complex.exp (-a * (l : ℂ) ^ (n + 1) + b * (l : ℂ) ^ (n + 2)) := by
    have : Continuous fun l : ℝ => Complex.exp (-a * (l : ℂ) ^ (n + 1) + b * (l : ℂ) ^ (n + 2)) := by fun_prop
    exact this.measurable
  exact ((h1.mul h3).const_mul c).indicator measurableSet_Ioi

/-- The real part of the exponent near a point where it is at most `S e(l)`. -/
lemma re_exponent (n : ℕ) {a b a₀ b₀ : ℂ} {S : ℝ} (ha : -a₀.re ≤ (n + 2) * S) (hb : b₀.re ≤ -((n + 1) * S))
    (h1 : ‖a - a₀‖ ≤ 1 / 2) (h2 : ‖b - b₀‖ ≤ 1 / 2) {l : ℝ} (hl : 0 < l) :
    (-a * (l : ℂ) ^ (n + 1) + b * (l : ℂ) ^ (n + 2)).re ≤ S * en n l + (1 + l) ^ (n + 2) := by
  have h3 : (-a * (l : ℂ) ^ (n + 1) + b * (l : ℂ) ^ (n + 2)).re = -a.re * l ^ (n + 1) + b.re * l ^ (n + 2) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal,
      Complex.neg_re]
  have h4 := (abs_le.1 ((Complex.abs_re_le_norm (a - a₀)).trans h1)).1
  have h5 := (abs_le.1 ((Complex.abs_re_le_norm (b - b₀)).trans h2)).2
  rw [Complex.sub_re] at h4 h5
  have p1 : 0 < l ^ (n + 1) := by positivity
  have p2 : 0 < l ^ (n + 2) := by positivity
  have p3 : l ^ (n + 1) ≤ (1 + l) ^ (n + 2) := by
    calc l ^ (n + 1) ≤ (1 + l) ^ (n + 1) := pow_le_pow_left₀ hl.le (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have p4 : l ^ (n + 2) ≤ (1 + l) ^ (n + 2) := pow_le_pow_left₀ hl.le (by linarith) _
  rw [h3, en]
  have h6 : -a.re * l ^ (n + 1) ≤ ((n + 2) * S + 1 / 2) * l ^ (n + 1) := mul_le_mul_of_nonneg_right (by linarith) p1.le
  have h7 : b.re * l ^ (n + 2) ≤ (-((n + 1) * S) + 1 / 2) * l ^ (n + 2) := mul_le_mul_of_nonneg_right (by linarith) p2.le
  nlinarith

lemma norm_gD_le (n : ℕ) (α : ℝ) {c a b : ℂ} {c₀ S : ℝ} (hc : ‖c‖ ≤ c₀)
    (hre : ∀ l : ℝ, 0 < l → (-a * (l : ℂ) ^ (n + 1) + b * (l : ℂ) ^ (n + 2)).re ≤ S * en n l + (1 + l) ^ (n + 2)) (l : ℝ) :
    ‖gD n α c a b l‖ ≤ Hd n α c₀ S l := by
  rcases le_or_gt l 0 with hl | hl
  · rw [Hd_of_nonpos n α c₀ S hl, gD,
      indicator_of_notMem fun h : l ∈ Ioi (0 : ℝ) => absurd (mem_Ioi.1 h) (not_lt.2 hl), norm_zero]
  · rw [Hd_of_pos n α c₀ S hl, gD, indicator_of_mem (mem_Ioi.2 hl), norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl.le _), Complex.norm_exp]
    have h2 : 0 ≤ l ^ (-α) := Real.rpow_nonneg hl.le _
    have h3 := Real.exp_le_exp.2 (hre l hl)
    have h4 : 0 ≤ c₀ := (norm_nonneg _).trans hc
    gcongr

lemma gD_analytic (n : ℕ) (α : ℝ) {V : Set ℂ} {c a b : ℂ → ℂ} (hc : DifferentiableOn ℂ c V) (ha : DifferentiableOn ℂ a V)
    (hb : DifferentiableOn ℂ b V) (l : ℝ) : DifferentiableOn ℂ (fun v => gD n α (c v) (a v) (b v) l) V := by
  rcases le_or_gt l 0 with hl | hl
  · have h1 : (fun v => gD n α (c v) (a v) (b v) l) = fun _ => 0 := by
      funext v
      rw [gD, indicator_of_notMem fun h : l ∈ Ioi (0 : ℝ) => absurd (mem_Ioi.1 h) (not_lt.2 hl)]
    rw [h1]; exact differentiableOn_const _
  · have h1 : (fun v => gD n α (c v) (a v) (b v) l) = fun v => c v * (((l ^ (-α) : ℝ) : ℂ) *
        Complex.exp (-a v * (l : ℂ) ^ (n + 1) + b v * (l : ℂ) ^ (n + 2))) := by
      funext v; rw [gD, indicator_of_mem (mem_Ioi.2 hl)]
    rw [h1]
    exact hc.mul ((((ha.neg.mul_const _).add (hb.mul_const _)).cexp).const_mul _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] in
/-- Twice a density with a small bound. -/
lemma smallAct_two {C₂ δ₀ : ℝ} {g : ℝ → ℂ} (hg : Measurable g) {H : ℝ → ℝ} (hb : ∀ l, ‖g l‖ ≤ H l)
    (hi : Integrable fun l => H l * Real.exp (C₂ * (1 + |l| / 2) ^ dm E))
    (hI : 2 * ∫ l, H l * Real.exp (C₂ * (1 + |l| / 2) ^ dm E) ≤ δ₀) :
    SmallAct E C₂ δ₀ fun l => ((2 : ℝ) : ℂ) * g l := by
  have h2 : ∀ l, ‖((2 : ℝ) : ℂ) * g l‖ * Real.exp (C₂ * (1 + |l| / 2) ^ dm E) ≤
      2 * (H l * Real.exp (C₂ * (1 + |l| / 2) ^ dm E)) := fun l => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    have := hb l
    gcongr
  have h3 : Measurable fun l : ℝ => Real.exp (C₂ * (1 + |l| / 2) ^ dm E) := by fun_prop
  have hm : Measurable fun l => ((2 : ℝ) : ℂ) * g l := hg.const_mul _
  have h4 : Integrable fun l => ‖((2 : ℝ) : ℂ) * g l‖ * Real.exp (C₂ * (1 + |l| / 2) ^ dm E) := by
    refine Integrable.mono' (hi.const_mul 2) (hm.norm.mul h3).aestronglyMeasurable (Eventually.of_forall fun l => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h2 l
  refine ⟨hm, h4, (integral_mono h4 (hi.const_mul 2) h2).trans ?_⟩
  rw [integral_const_mul]; exact hI

/-- **The regime of small absolute activity.** -/
lemma small_family {C₂ δ₀ C₀ : ℝ} (hSP : SmallPressure E C₂ δ₀ C₀) (n : ℕ) (hn : dm E ≤ n + 2) {α : ℝ} (hα : α < 1)
    {V : Set ℂ} (hV : IsOpen V) {c a b : ℂ → ℂ} (hc : DifferentiableOn ℂ c V) (ha : DifferentiableOn ℂ a V)
    (hb : DifferentiableOn ℂ b V) {c₀ S : ℝ} (hc₀ : 0 ≤ c₀) (hS : 2 ^ (n + 2) * (C₂ + 2) ≤ S)
    (hsmall : 2 * (c₀ * Real.exp (S + Kd n C₂) * Real.Gamma (1 - α)) ≤ δ₀) (hcb : ∀ v ∈ V, ‖c v‖ ≤ c₀)
    (hab : ∀ v ∈ V, ∀ l : ℝ, 0 < l →
      (-a v * (l : ℂ) ^ (n + 1) + b v * (l : ℂ) ^ (n + 2)).re ≤ S * en n l + (1 + l) ^ (n + 2)) :
    ∃ P : ℂ → ℂ, DifferentiableOn ℂ P V ∧ ∀ v ∈ V, HasPressure E (gD n α (c v) (a v) (b v)) (P v) := by
  obtain ⟨i1, h1⟩ := Hd_integral n (dm E) hn hα hSP.C2.le hc₀ hS
  have hbd : ∀ v ∈ V, ∀ l, ‖gD n α (c v) (a v) (b v) l‖ ≤ Hd n α c₀ S l := fun v hv l =>
    norm_gD_le n α (hcb v hv) (hab v hv) l
  have hI : 2 * ∫ l, Hd n α c₀ S l * Real.exp (C₂ * (1 + |l| / 2) ^ dm E) ≤ δ₀ :=
    (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans hsmall
  have hlog : ∀ᶠ Λ in vanHove E, ∀ v ∈ V, ∃ ℓ : ℂ → ℂ,
      IsLog (XiS E (fun l => ((2 : ℝ) : ℂ) * gD n α (c v) (a v) (b v) l) Λ) ℓ ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖ℓ z‖ ≤ C₀ * volume.real Λ := by
    filter_upwards [vanHove_region (E := E)] with Λ hreg v hv
    have h2 : SmallAct E C₂ δ₀ fun l => ((2 : ℝ) : ℂ) * gD n α (c v) (a v) (b v) l :=
      smallAct_two (measurable_gD n α _ _ _) (hbd v hv) i1 hI
    exact hSP.log _ h2 Λ hreg.1 hreg.2.1
  have h12 : (1 : ℝ) < 2 := by norm_num
  exact pressure_family hSP hV (f := fun v => gD n α (c v) (a v) (b v)) (z₁ := 2) (C := C₀) h12
    (fun l => gD_analytic n α hc ha hb l) (fun v _ => measurable_gD n α _ _ _) (H := Hd n α c₀ S) i1 hbd hlog

/-- In units of the critical size the weight has the form of a saddle point. -/
lemma gD_eq_fA (n : ℕ) (α : ℝ) (c w : ℂ) :
    gD n α c (((n : ℂ) + 2) * w) (((n : ℂ) + 1) * w) = fA n α (c * Complex.exp (-w)) w := by
  funext l
  rcases le_or_gt l 0 with hl | hl
  · rw [fA_of_nonpos n α _ _ hl, gD,
      indicator_of_notMem fun h : l ∈ Ioi (0 : ℝ) => absurd (mem_Ioi.1 h) (not_lt.2 hl)]
  · have h1 : -(((n : ℂ) + 2) * w) * (l : ℂ) ^ (n + 1) + ((n : ℂ) + 1) * w * (l : ℂ) ^ (n + 2) =
        -w + w * (qn n l : ℂ) := by rw [qn]; push_cast; ring
    rw [gD, fA, indicator_of_mem (mem_Ioi.2 hl), indicator_of_mem (mem_Ioi.2 hl), h1, Complex.exp_add]
    ring

/-- **The logarithm in the regime of the gas law** is at most of the order of the volume for all `|z| ≤ 1`. -/
lemma gaslaw_log (n : ℕ) (hn : dm E ≤ n + 2) {α : ℝ} (hα : α < 1) {ρ : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc E) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ w : ℂ, N₀ ≤ ‖w‖ → Real.log ‖w‖ ^ (2 * (4 ^ dm E + 1) + 3) ≤ 4 * -w.re →
      ∀ c : ℂ, ‖YS (deriv (deriv (qn n))) c w‖ ≤ ρ → ∀ {Λ : Set E}, MeasurableSet Λ → Bornology.IsBounded Λ →
        ∃ ℓ : ℂ → ℂ, IsLog (XiS E (fA n α c w) Λ) ℓ ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ‖ℓ z‖ ≤ C * volume.real Λ := by
  obtain ⟨C, N₀, hC, hlaw⟩ := all_gas_law (E := E) n hn hα hρ hρy
  set CL := refC E ρ with hCL
  have hCL0 : 0 ≤ CL := zero_le_one.trans (one_le_refC (below_of_lt hρ.le hρy) hρ.le)
  refine ⟨C + CL * ρ, max N₀ 3, by positivity, fun w hw hX c hcY {Λ} hΛ hΛb => ?_⟩
  have hw0 := (le_max_left _ _).trans hw
  have hw3 : 3 ≤ ‖w‖ := (le_max_right _ _).trans hw
  have hl : 1 ≤ Real.log ‖w‖ := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hV : 0 ≤ volume.real Λ := measureReal_nonneg
  obtain ⟨ℓ, h1, _⟩ := hlaw w hw0 hX c hcY hΛ hΛb
  refine ⟨ℓ, h1, fun z hz => ?_⟩
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  -- the gas with the prefactor `z c`
  have hY : YS (deriv (deriv (qn n))) (z * c) w = z * YS (deriv (deriv (qn n))) c w := by rw [YS, YS]; ring
  have hYn : ‖YS (deriv (deriv (qn n))) (z * c) w‖ ≤ ρ := by
    rw [hY, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans hcY
  obtain ⟨ℓ', h2, h3⟩ := hlaw w hw0 hX (z * c) hYn hΛ hΛb
  have h4 : fA n α (z * c) w = fun l => z * fA n α c w l := by
    funext l
    rcases le_or_gt l 0 with hl | hl
    · rw [fA_of_nonpos n α _ _ hl, fA_of_nonpos n α _ _ hl, mul_zero]
    · rw [fA, fA, indicator_of_mem (mem_Ioi.2 hl), indicator_of_mem (mem_Ioi.2 hl)]; ring
  have h5 : IsLog (XiS E (fA n α (z * c) w) Λ) fun y => ℓ (z * y) := by
    have h6 := h1.scale hz1
    have h7 : (fun y => XiS E (fA n α c w) Λ (z * y)) = XiS E (fA n α (z * c) w) Λ := by
      funext y; rw [h4, XiS_mul]
    rwa [h7] at h6
  have h6 := h5.unique h2 1 (mem_closedBall_zero_iff.2 (by simp))
  rw [mul_one] at h6
  rw [h6]
  have h7 := logXi_lipschitz (E := E) hΛ hΛb hρ.le hρy (Y := 0) (by simpa using hρ.le) hYn
  rw [HardSpheres.logXi_zero, sub_zero, sub_zero] at h7
  have h8 := norm_le_norm_add_norm_sub' (ℓ' 1) (HardSpheres.logXi 1 Λ (YS (deriv (deriv (qn n))) (z * c) w))
  have h9 : C * volume.real Λ / Real.log ‖w‖ ≤ C * volume.real Λ := div_le_self (by positivity) hl
  have h10 : volume.real Λ * CL * ‖YS (deriv (deriv (qn n))) (z * c) w‖ ≤ volume.real Λ * CL * ρ :=
    mul_le_mul_of_nonneg_left hYn (by positivity)
  calc ‖ℓ' 1‖ ≤ volume.real Λ * CL * ρ + C * volume.real Λ := by linarith
    _ = _ := by ring

/-- **The regime of the gas law.** -/
lemma gaslaw_family {C₂ δ₀ C₀ : ℝ} (hSP : SmallPressure E C₂ δ₀ C₀) (n : ℕ) (hn : dm E ≤ n + 2) {α : ℝ} (hα : α < 1)
    {ρ z₁ : ℝ} (hρ : 0 < ρ) (hz₁ : 1 < z₁) (hρy : z₁ * ρ < yc E) :
    ∃ N₀ : ℝ, ∀ {V : Set ℂ}, IsOpen V → ∀ {c w : ℂ → ℂ}, DifferentiableOn ℂ c V → DifferentiableOn ℂ w V →
      ∀ {c₀ S S' : ℝ}, 0 ≤ c₀ → 2 ^ (n + 2) * (C₂ + 2) ≤ S → (∀ v ∈ V, ‖c v‖ ≤ c₀) →
        (∀ v ∈ V, S ≤ -(w v).re ∧ -(w v).re ≤ S') → (∀ v ∈ V, N₀ ≤ ‖w v‖) →
          (∀ v ∈ V, Real.log ‖w v‖ ^ (2 * (4 ^ dm E + 1) + 3) ≤ 4 * -(w v).re) →
            (∀ v ∈ V, ‖YS (deriv (deriv (qn n))) (c v * Complex.exp (-w v)) (w v)‖ ≤ ρ) →
              ∃ P : ℂ → ℂ, DifferentiableOn ℂ P V ∧ ∀ v ∈ V,
                HasPressure E (gD n α (c v) (((n : ℂ) + 2) * w v) (((n : ℂ) + 1) * w v)) (P v) := by
  have hz₁0 : 0 < z₁ := by linarith
  obtain ⟨C, N₀, hC, hlog⟩ := gaslaw_log (E := E) n hn hα (ρ := z₁ * ρ) (by positivity) hρy
  refine ⟨N₀, fun {V} hV {c w} hc hw {c₀ S S'} hc₀ hS hcb hwb hwN hwl hY => ?_⟩
  set c₁ := c₀ * Real.exp (S' - S) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  obtain ⟨i1, _⟩ := Hd_integral n (dm E) hn hα hSP.C2.le hc₁0 hS
  refine pressure_family hSP hV (z₁ := z₁) (C := C) hz₁
    (fun l => gD_analytic n α hc (hw.const_mul _) (hw.const_mul _) l) (fun v _ => measurable_gD n α _ _ _) i1
    (fun v hv l => ?_) ?_
  · -- the common bound
    obtain ⟨h1, h2⟩ := hwb v hv
    rcases le_or_gt l 0 with hl | hl
    · rw [Hd_of_nonpos n α c₁ S hl, gD,
        indicator_of_notMem fun h : l ∈ Ioi (0 : ℝ) => absurd (mem_Ioi.1 h) (not_lt.2 hl), norm_zero]
    · rw [Hd_of_pos n α c₁ S hl, gD, indicator_of_mem (mem_Ioi.2 hl), norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl.le _), Complex.norm_exp]
      have h3 : (-(((n : ℂ) + 2) * w v) * (l : ℂ) ^ (n + 1) + ((n : ℂ) + 1) * w v * (l : ℂ) ^ (n + 2)).re =
          -(w v).re * en n l := by
        have h4 : -(((n : ℂ) + 2) * w v) * (l : ℂ) ^ (n + 1) + ((n : ℂ) + 1) * w v * (l : ℂ) ^ (n + 2) =
            -w v * ((en n l : ℝ) : ℂ) := by rw [en]; push_cast; ring
        rw [h4, Complex.re_mul_ofReal, Complex.neg_re]
      rw [h3]
      have hq := qn_nonneg n hl.le
      have h5 : -(w v).re * en n l ≤ (S' - S) + (S * en n l + (1 + l) ^ (n + 2)) := by
        have h6 : 0 ≤ (1 + l) ^ (n + 2) := by positivity
        rw [en_eq]
        nlinarith [mul_le_mul_of_nonneg_right h1 hq]
      have h6 := Real.exp_le_exp.2 h5
      rw [Real.exp_add] at h6
      have h7 : 0 ≤ l ^ (-α) := Real.rpow_nonneg hl.le _
      calc _ ≤ c₀ * (l ^ (-α) * (Real.exp (S' - S) * Real.exp (S * en n l + (1 + l) ^ (n + 2)))) := by
            have := hcb v hv
            gcongr
        _ = _ := by rw [hc₁]; ring
  · -- the logarithms
    filter_upwards [vanHove_region (E := E)] with Λ hreg v hv
    have h1 : ‖YS (deriv (deriv (qn n))) ((z₁ : ℂ) * (c v * Complex.exp (-w v))) (w v)‖ ≤ z₁ * ρ := by
      have h2 : YS (deriv (deriv (qn n))) ((z₁ : ℂ) * (c v * Complex.exp (-w v))) (w v) =
          (z₁ : ℂ) * YS (deriv (deriv (qn n))) (c v * Complex.exp (-w v)) (w v) := by rw [YS, YS]; ring
      rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz₁0]
      exact mul_le_mul_of_nonneg_left (hY v hv) hz₁0.le
    obtain ⟨ℓ, h2, h3⟩ := hlog (w v) (hwN v hv) (hwl v hv) _ h1 hreg.1 hreg.2.1
    have h4 : (fun l => (z₁ : ℂ) * gD n α (c v) (((n : ℂ) + 2) * w v) (((n : ℂ) + 1) * w v) l) =
        fA n α ((z₁ : ℂ) * (c v * Complex.exp (-w v))) (w v) := by
      rw [gD_eq_fA]
      funext l
      rcases le_or_gt l 0 with hl | hl
      · rw [fA_of_nonpos n α _ _ hl, fA_of_nonpos n α _ _ hl, mul_zero]
      · rw [fA, fA, indicator_of_mem (mem_Ioi.2 hl), indicator_of_mem (mem_Ioi.2 hl)]; ring
    rw [h4]
    exact ⟨ℓ, h2, h3⟩

end Regimes

/-! ## 6. The pressure near a point of the path -/

section Local

/-- The prefactor in the unit of length `e^τ`. -/
noncomputable def cT (D : ℕ) (ζ α : ℝ) (τ : ℂ) : ℂ := ζ * Complex.exp ((((D : ℝ) + 1 - α : ℝ) : ℂ) * τ)

/-- The surface cost in the unit of length `e^τ`. -/
noncomputable def aT (n : ℕ) (σ : ℝ) (τ : ℂ) : ℂ := σ * Complex.exp (((n + 1 : ℕ) : ℂ) * τ)

/-- The field `e^λ` in the unit of length `e^τ`. -/
noncomputable def bT (n : ℕ) (lam τ : ℂ) : ℂ := Complex.exp (lam + ((n + 2 : ℕ) : ℂ) * τ)

lemma gT_eq (D n : ℕ) (ζ σ α : ℝ) (lam τ : ℂ) :
    gT D n ζ σ α lam τ = gD n α (cT D ζ α τ) (aT n σ τ) (bT n lam τ) := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- The pressure, chosen for every density that has one. -/
noncomputable def Pr (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] (g : ℝ → ℂ) : ℂ := by
  classical exact if h : ∃ P, HasPressure E g P then h.choose else 0

lemma Pr_spec {g : ℝ → ℂ} {P : ℂ} (h : HasPressure E g P) : HasPressure E g (Pr E g) ∧ Pr E g = P := by
  classical
  have h1 : ∃ P, HasPressure E g P := ⟨P, h⟩
  have h2 : HasPressure E g (Pr E g) := by rw [Pr, dite_eq_left h1]; exact h1.choose_spec
  exact ⟨h2, h2.unique h⟩

/-- **The pressure in the original unit of length**, computed with the unit `e^τ`. -/
noncomputable def FT (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] (n : ℕ) (ζ σ α : ℝ) (lam τ : ℂ) : ℂ :=
  Complex.exp (-((dm E : ℂ) * τ)) * Pr E (gT (dm E) n ζ σ α lam τ)

/-- **The unit of length may be complex.** If the pressure exists and is analytic for all units `e^τ` with `τ` in a
disc, then its value in the original unit does not depend on `τ`. -/
lemma tau_const (n : ℕ) (ζ σ α : ℝ) (lam τ₀ : ℂ) {r : ℝ} {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P (ball τ₀ r))
    (h : ∀ τ ∈ ball τ₀ r, HasPressure E (gT (dm E) n ζ σ α lam τ) (P τ)) :
    ∀ τ ∈ ball τ₀ r, ∀ τ' ∈ ball τ₀ r, FT E n ζ σ α lam τ = FT E n ζ σ α lam τ' := by
  set G : ℂ → ℂ := fun τ => Complex.exp (-((dm E : ℂ) * τ)) * P τ with hG
  have hGd : DifferentiableOn ℂ G (ball τ₀ r) := by
    have h1 : DifferentiableOn ℂ (fun τ : ℂ => Complex.exp (-((dm E : ℂ) * τ))) (ball τ₀ r) := by fun_prop
    exact h1.mul hP
  have hGF : ∀ τ ∈ ball τ₀ r, FT E n ζ σ α lam τ = G τ := fun τ hτ => by
    rw [FT, (Pr_spec (h τ hτ)).2]
  -- a small real shift does not change the value
  have hshift : ∀ τ ∈ ball τ₀ r, ∀ u : ℝ, τ + u ∈ ball τ₀ r → G (τ + u) = G τ := by
    intro τ hτ u hu
    have h1 := gT_shift n ζ σ α lam τ u (h τ hτ)
    have h2 := (h _ hu).unique h1
    simp only [hG]
    rw [h2, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hder : ∀ τ ∈ ball τ₀ r, deriv G τ = 0 := by
    intro τ hτ
    have h1 := (hGd.differentiableAt (isOpen_ball.mem_nhds hτ)).hasDerivAt
    -- the derivative along the real direction
    have h2 : HasDerivAt (fun u : ℝ => G (τ + u)) (deriv G τ) 0 := by
      have h3 : HasDerivAt (fun y : ℂ => τ + y) 1 ((0 : ℝ) : ℂ) := (hasDerivAt_id _).const_add τ
      have h4 : HasDerivAt G (deriv G τ) (τ + ((0 : ℝ) : ℂ)) := by simpa using h1
      have h5 := h4.comp ((0 : ℝ) : ℂ) h3
      rw [mul_one] at h5
      exact h5.comp_ofReal
    have h3 : (fun u : ℝ => G (τ + u)) =ᶠ[𝓝 0] fun _ => G τ := by
      have h4 : ∀ᶠ u : ℝ in 𝓝 0, τ + (u : ℂ) ∈ ball τ₀ r := by
        have h5 : ContinuousAt (fun u : ℝ => τ + (u : ℂ)) 0 := by fun_prop
        exact h5.eventually (isOpen_ball.mem_nhds (by simpa using hτ))
      filter_upwards [h4] with u hu using hshift τ hτ u hu
    exact h2.unique ((hasDerivAt_const (0 : ℝ) (G τ)).congr_of_eventuallyEq h3)
  intro τ hτ τ' hτ'
  rw [hGF τ hτ, hGF τ' hτ']
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected hGd hder hτ hτ'

/-- **A point with small absolute activity**: the real parts of the cost and of the field are those of a droplet with
the energy `-S e(l)`, and the prefactor is small. -/
structure SmallPoint (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (C₂ δ₀ : ℝ) (n : ℕ) (ζ σ α : ℝ) (lam τ : ℂ) :
    Prop where
  ex : ∃ S : ℝ, 2 ^ (n + 2) * (C₂ + 2) ≤ S ∧ -(aT n σ τ).re ≤ (n + 2) * S ∧ (bT n lam τ).re ≤ -((n + 1) * S) ∧
    2 * (2 * ‖cT (dm E) ζ α τ‖ * Real.exp (S + Kd n C₂) * Real.Gamma (1 - α)) ≤ δ₀

/-- Near a point with small absolute activity the pressure is analytic along analytic families. -/
lemma small_near {C₂ δ₀ C₀ : ℝ} (hSP : SmallPressure E C₂ δ₀ C₀) (n : ℕ) (hn : dm E ≤ n + 2) {ζ α : ℝ} (hζ : 0 < ζ)
    (hα : α < 1) (σ : ℝ) {lam₀ τ₀ : ℂ} (h : SmallPoint E C₂ δ₀ n ζ σ α lam₀ τ₀) : ∃ r > 0, ∀ {V : Set ℂ}, IsOpen V →
      ∀ {lam τ : ℂ → ℂ}, DifferentiableOn ℂ lam V → DifferentiableOn ℂ τ V →
        (∀ v ∈ V, dist (lam v) lam₀ < r ∧ dist (τ v) τ₀ < r) → ∃ P : ℂ → ℂ, DifferentiableOn ℂ P V ∧
          ∀ v ∈ V, HasPressure E (gT (dm E) n ζ σ α (lam v) (τ v)) (P v) := by
  obtain ⟨S, hS, ha, hb, hsm⟩ := h.ex
  have hc0 : 0 < ‖cT (dm E) ζ α τ₀‖ := by
    rw [cT, norm_mul]
    exact mul_pos (norm_pos_iff.2 (by exact_mod_cast hζ.ne')) (norm_pos_iff.2 (Complex.exp_ne_zero _))
  have k1 : ContinuousAt (fun q : ℂ × ℂ => ‖cT (dm E) ζ α q.2‖) (lam₀, τ₀) := by unfold cT; fun_prop
  have k2 : ContinuousAt (fun q : ℂ × ℂ => ‖aT n σ q.2 - aT n σ τ₀‖) (lam₀, τ₀) := by unfold aT; fun_prop
  have k3 : ContinuousAt (fun q : ℂ × ℂ => ‖bT n q.1 q.2 - bT n lam₀ τ₀‖) (lam₀, τ₀) := by unfold bT; fun_prop
  have e1 := k1.eventually (gt_mem_nhds (show ‖cT (dm E) ζ α τ₀‖ < 2 * ‖cT (dm E) ζ α τ₀‖ by linarith))
  have e2 := k2.eventually (gt_mem_nhds (show ‖aT n σ τ₀ - aT n σ τ₀‖ < 1 / 2 by rw [sub_self, norm_zero]; norm_num))
  have e3 := k3.eventually (gt_mem_nhds (show ‖bT n lam₀ τ₀ - bT n lam₀ τ₀‖ < 1 / 2 by
    rw [sub_self, norm_zero]; norm_num))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  refine ⟨r, hr, fun {V} hV {lam τ} hlam hτ hin => ?_⟩
  have hin' : ∀ v ∈ V, ‖cT (dm E) ζ α (τ v)‖ < 2 * ‖cT (dm E) ζ α τ₀‖ ∧ ‖aT n σ (τ v) - aT n σ τ₀‖ < 1 / 2 ∧
      ‖bT n (lam v) (τ v) - bT n lam₀ τ₀‖ < 1 / 2 := fun v hv =>
    hball (y := (lam v, τ v)) (by rw [Prod.dist_eq]; exact max_lt (hin v hv).1 (hin v hv).2)
  have d1 : DifferentiableOn ℂ (fun v => cT (dm E) ζ α (τ v)) V := by
    unfold cT; exact ((hτ.const_mul _).cexp).const_mul _
  have d2 : DifferentiableOn ℂ (fun v => aT n σ (τ v)) V := by
    unfold aT; exact ((hτ.const_mul _).cexp).const_mul _
  have d3 : DifferentiableOn ℂ (fun v => bT n (lam v) (τ v)) V := by
    unfold bT; exact (hlam.add (hτ.const_mul _)).cexp
  exact small_family hSP n hn hα hV d1 d2 d3 (by positivity) hS hsm (fun v hv => (hin' v hv).1.le)
    fun v hv l hl => re_exponent n ha hb (hin' v hv).2.1.le (hin' v hv).2.2.le hl

/-- Near a point with small absolute activity the value in the original unit does not depend on the unit. -/
lemma small_consistent {C₂ δ₀ C₀ : ℝ} (hSP : SmallPressure E C₂ δ₀ C₀) (n : ℕ) (hn : dm E ≤ n + 2) {ζ α : ℝ} (hζ : 0 < ζ)
    (hα : α < 1) (σ : ℝ) {lam₀ τ₀ : ℂ} (h : SmallPoint E C₂ δ₀ n ζ σ α lam₀ τ₀) : ∃ r > 0, ∀ lam : ℂ, dist lam lam₀ < r →
      ∀ τ : ℂ, dist τ τ₀ < r → HasPressure E (gT (dm E) n ζ σ α lam τ) (Pr E (gT (dm E) n ζ σ α lam τ)) ∧
        ∀ τ' : ℂ, dist τ' τ₀ < r → FT E n ζ σ α lam τ = FT E n ζ σ α lam τ' := by
  obtain ⟨r, hr, hnear⟩ := small_near hSP n hn hζ hα σ h
  refine ⟨r, hr, fun lam hlam τ hτ => ?_⟩
  obtain ⟨P, hP, hPv⟩ := hnear (V := ball τ₀ r) isOpen_ball (lam := fun _ => lam) (τ := fun τ => τ)
    (differentiableOn_const _) differentiableOn_id fun v hv => ⟨hlam, hv⟩
  exact ⟨(Pr_spec (hPv τ hτ)).1, fun τ' hτ' => tau_const n ζ σ α lam τ₀ hP hPv τ hτ τ' hτ'⟩

/-- Near a point with small absolute activity the value in the original unit is analytic along analytic families. -/
lemma small_analytic {C₂ δ₀ C₀ : ℝ} (hSP : SmallPressure E C₂ δ₀ C₀) (n : ℕ) (hn : dm E ≤ n + 2) {ζ α : ℝ} (hζ : 0 < ζ)
    (hα : α < 1) (σ : ℝ) {lam τ : ℂ → ℂ} (hlam : Differentiable ℂ lam) (hτ : Differentiable ℂ τ) {v₀ : ℂ}
    (h : SmallPoint E C₂ δ₀ n ζ σ α (lam v₀) (τ v₀)) :
    ∀ᶠ v in 𝓝 v₀, DifferentiableAt ℂ (fun v => FT E n ζ σ α (lam v) (τ v)) v := by
  obtain ⟨r, hr, hnear⟩ := small_near hSP n hn hζ hα σ h
  have e1 : ∀ᶠ v in 𝓝 v₀, dist (lam v) (lam v₀) < r ∧ dist (τ v) (τ v₀) < r :=
    ((hlam v₀).continuousAt.eventually (ball_mem_nhds _ hr)).and ((hτ v₀).continuousAt.eventually (ball_mem_nhds _ hr))
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff.1 e1
  obtain ⟨P, hP, hPv⟩ := hnear (V := ball v₀ s) isOpen_ball hlam.differentiableOn hτ.differentiableOn
    fun v hv => hball hv
  filter_upwards [ball_mem_nhds v₀ hs] with v hv
  have h1 : (fun v => FT E n ζ σ α (lam v) (τ v)) =ᶠ[𝓝 v] fun v => Complex.exp (-((dm E : ℂ) * τ v)) * P v := by
    filter_upwards [isOpen_ball.mem_nhds hv] with y hy
    rw [FT, (Pr_spec (hPv y hy)).2]
  have h2 : DifferentiableAt ℂ (fun v => Complex.exp (-((dm E : ℂ) * τ v)) * P v) v :=
    ((((hτ v).const_mul _).neg).cexp).mul (hP.differentiableAt (isOpen_ball.mem_nhds hv))
  exact h2.congr_of_eventuallyEq h1

/-- The unit of length is the critical size for the field `e^λ`. -/
noncomputable def tC (n : ℕ) (σ : ℝ) (lam : ℂ) : ℂ := ((Real.log ((n + 1) * σ / (n + 2)) : ℝ) : ℂ) - lam

/-- The energy of the critical droplet for the field `e^λ`. -/
noncomputable def wC (n : ℕ) (σ : ℝ) (lam : ℂ) : ℂ := ((σ / (n + 2) : ℝ) : ℂ) * Complex.exp (((n + 1 : ℕ) : ℂ) * tC n σ lam)

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]
  [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- In units of the critical size the weight depends on the energy only. -/
lemma gT_critical (D n : ℕ) (ζ α : ℝ) {σ : ℝ} (hσ : 0 < σ) (lam : ℂ) : gT D n ζ σ α lam (tC n σ lam) =
    gD n α (cT D ζ α (tC n σ lam)) (((n : ℂ) + 2) * wC n σ lam) (((n : ℂ) + 1) * wC n σ lam) := by
  have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (n + 2 : ℕ) ≠ 0 by omega)
  have h1 : aT n σ (tC n σ lam) = ((n : ℂ) + 2) * wC n σ lam := by
    rw [aT, wC]; push_cast; field_simp
  have h2 : bT n lam (tC n σ lam) = ((n : ℂ) + 1) * wC n σ lam := by
    have hK : (0 : ℝ) < (n + 1) * σ / (n + 2) := by positivity
    have h3 : lam + ((n + 2 : ℕ) : ℂ) * tC n σ lam =
        ((Real.log ((n + 1) * σ / (n + 2)) : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ) * tC n σ lam := by
      have h4 : ((n + 2 : ℕ) : ℂ) * tC n σ lam = ((n + 1 : ℕ) : ℂ) * tC n σ lam + tC n σ lam := by push_cast; ring
      rw [h4]; nth_rewrite 2 [tC]; ring
    rw [bT, h3, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hK, wC]; push_cast; ring
  rw [gT_eq, h1, h2]

/-- **Near a point where the gas law holds** the pressure exists and is analytic. -/
lemma gaslaw_analytic {C₂ δ₀ C₀ : ℝ} (hSP : SmallPressure E C₂ δ₀ C₀) (n : ℕ) (hn : dm E ≤ n + 2) {α : ℝ} (hα : α < 1)
    {ρ z₁ : ℝ} (hρ : 0 < ρ) (hz₁ : 1 < z₁) (hρy : z₁ * ρ < yc E) : ∃ N₀ : ℝ, ∀ {ζ σ : ℝ}, 0 < σ → ∀ lam₀ : ℂ,
      N₀ < ‖wC n σ lam₀‖ → 0 < ‖wC n σ lam₀‖ →
        Real.log ‖wC n σ lam₀‖ ^ (2 * (4 ^ dm E + 1) + 3) < 4 * -(wC n σ lam₀).re →
          2 ^ (n + 2) * (C₂ + 2) < -(wC n σ lam₀).re →
            ‖cT (dm E) ζ α (tC n σ lam₀)‖ * Real.exp (-(wC n σ lam₀).re) * D₀ (deriv (deriv (qn n))) /
              Real.sqrt ‖wC n σ lam₀‖ < ρ →
              ∀ᶠ lam in 𝓝 lam₀, DifferentiableAt ℂ (fun lam => FT E n ζ σ α lam (tC n σ lam)) lam ∧
                HasPressure E (gT (dm E) n ζ σ α lam (tC n σ lam)) (Pr E (gT (dm E) n ζ σ α lam (tC n σ lam))) := by
  obtain ⟨N₀, hfam⟩ := gaslaw_family hSP n hn hα hρ hz₁ hρy
  obtain ⟨_, ε₁, c₀', C₀', hSd⟩ := droplet_saddle n α
  have hD := hSd.D₀_pos
  refine ⟨N₀, fun {ζ σ} hσ lam₀ hN hN0 hlog hS hY => ?_⟩
  have dt : Differentiable ℂ (tC n σ) := by unfold tC; fun_prop
  have dw : Differentiable ℂ (wC n σ) := by
    unfold wC; exact ((dt.const_mul _).cexp).const_mul _
  have dc : Differentiable ℂ (fun lam => cT (dm E) ζ α (tC n σ lam)) := by
    unfold cT; exact ((dt.const_mul _).cexp).const_mul _
  have cw : ContinuousAt (wC n σ) lam₀ := (dw lam₀).continuousAt
  have cc : ContinuousAt (fun lam => ‖cT (dm E) ζ α (tC n σ lam)‖) lam₀ := (dc lam₀).continuousAt.norm
  have cn : ContinuousAt (fun lam => ‖wC n σ lam‖) lam₀ := cw.norm
  have cr : ContinuousAt (fun lam => -(wC n σ lam).re) lam₀ := (Complex.continuous_re.continuousAt.comp cw).neg
  set X := -(wC n σ lam₀).re with hX
  set c₀ := ‖cT (dm E) ζ α (tC n σ lam₀)‖ with hc₀
  have e1 := cc.eventually (gt_mem_nhds (show c₀ < c₀ + 1 by linarith))
  have e2 := cn.eventually (lt_mem_nhds hN)
  have e3 := cr.eventually (lt_mem_nhds hS)
  have e4 := cr.eventually (gt_mem_nhds (show X < X + 1 by linarith))
  have e5 : ∀ᶠ lam in 𝓝 lam₀, Real.log ‖wC n σ lam‖ ^ (2 * (4 ^ dm E + 1) + 3) - 4 * -(wC n σ lam).re < 0 := by
    have h1 : ContinuousAt (fun lam => Real.log ‖wC n σ lam‖ ^ (2 * (4 ^ dm E + 1) + 3) - 4 * -(wC n σ lam).re) lam₀ :=
      ((cn.log hN0.ne').pow _).sub (cr.const_mul 4)
    exact h1.eventually (gt_mem_nhds (by linarith))
  have e6 : ∀ᶠ lam in 𝓝 lam₀, ‖cT (dm E) ζ α (tC n σ lam)‖ * Real.exp (-(wC n σ lam).re) * D₀ (deriv (deriv (qn n))) /
      Real.sqrt ‖wC n σ lam‖ < ρ := by
    have h1 : ContinuousAt (fun lam => ‖cT (dm E) ζ α (tC n σ lam)‖ * Real.exp (-(wC n σ lam).re) *
        D₀ (deriv (deriv (qn n))) / Real.sqrt ‖wC n σ lam‖) lam₀ :=
      ((cc.mul (Real.continuous_exp.continuousAt.comp cr)).mul_const _).div
        (Real.continuous_sqrt.continuousAt.comp cn) (Real.sqrt_pos.2 hN0).ne'
    exact h1.eventually (gt_mem_nhds hY)
  have e7 := cn.eventually (lt_mem_nhds hN0)
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and e7))))))
  obtain ⟨P, hP, hPv⟩ := hfam (V := ball lam₀ s) isOpen_ball (c := fun lam => cT (dm E) ζ α (tC n σ lam)) (w := wC n σ)
    dc.differentiableOn dw.differentiableOn (c₀ := c₀ + 1) (S := 2 ^ (n + 2) * (C₂ + 2)) (S' := X + 1)
    (by have := norm_nonneg (cT (dm E) ζ α (tC n σ lam₀)); linarith) le_rfl (fun v hv => (hball hv).1.le)
    (fun v hv => ⟨(hball hv).2.2.1.le, (hball hv).2.2.2.1.le⟩) (fun v hv => (hball hv).2.1.le)
    (fun v hv => by linarith [(hball hv).2.2.2.2.1]) (fun v hv => by
      have h1 := (hball hv).2.2.2.2.2.1
      have h2 := (hball hv).2.2.2.2.2.2
      refine le_trans (le_of_eq ?_) h1.le
      have h3 := norm_prefactor (q'' := deriv (deriv (qn n))) rfl hD
        (c := cT (dm E) ζ α (tC n σ v) * Complex.exp (-wC n σ v)) h2
      have h4 : ‖cT (dm E) ζ α (tC n σ v) * Complex.exp (-wC n σ v)‖ =
          ‖cT (dm E) ζ α (tC n σ v)‖ * Real.exp (-(wC n σ v).re) := by
        rw [norm_mul, Complex.norm_exp, Complex.neg_re]
      rw [← h4, h3]
      have h5 : Real.sqrt ‖wC n σ v‖ ≠ 0 := (Real.sqrt_pos.2 h2).ne'
      field_simp)
  have hPv' : ∀ v ∈ ball lam₀ s, HasPressure E (gT (dm E) n ζ σ α v (tC n σ v)) (P v) := fun v hv => by
    rw [gT_critical (dm E) n ζ α hσ]; exact hPv v hv
  filter_upwards [ball_mem_nhds lam₀ hs] with v hv
  have h1 : (fun v => FT E n ζ σ α v (tC n σ v)) =ᶠ[𝓝 v] fun v => Complex.exp (-((dm E : ℂ) * tC n σ v)) * P v := by
    filter_upwards [isOpen_ball.mem_nhds hv] with y hy
    rw [FT, (Pr_spec (hPv' y hy)).2]
  have h2 : DifferentiableAt ℂ (fun v => Complex.exp (-((dm E : ℂ) * tC n σ v)) * P v) v :=
    ((((dt v).const_mul _).neg).cexp).mul (hP.differentiableAt (isOpen_ball.mem_nhds hv))
  exact ⟨h2.congr_of_eventuallyEq h1, (Pr_spec (hPv' v hv)).1⟩

end Local

/-! ## 7. The path in the plane of the field -/

section Path

/-- The logarithm of the modulus of the critical size. -/
noncomputable def lnR (n : ℕ) (σ : ℝ) (w : ℂ) : ℝ := (Real.log ((n + 2) / σ) + Real.log ‖w‖) / (n + 1)

/-- **The logarithm of the modulus of the field** `h = (n+1) σ / ((n+2) R_c(w))`. -/
noncomputable def lnh (n : ℕ) (σ : ℝ) (w : ℂ) : ℝ := Real.log ((n + 1) * σ / (n + 2)) - lnR n σ w

/-- **The argument of the field**: `arg h = -arg w / (n+1)`, with `-3π/2 < arg w < -π/2`. -/
noncomputable def argh (n : ℕ) (w : ℂ) : ℝ := -(logX w).im / (n + 1)

/-- **The path**: `ln h` with fixed `|h|`, where `arg h` goes from `-π` (negative field) to its final value. -/
noncomputable def hpath (n : ℕ) (σ : ℝ) (w : ℂ) : Set ℂ :=
  (fun φ : ℝ => ((lnh n σ w : ℝ) : ℂ) + φ * Complex.I) '' Icc (-Real.pi) (argh n w)

lemma logX_eq {w : ℂ} : logX w = ((Real.log ‖w‖ : ℝ) : ℂ) + ((logX w).im : ℂ) * Complex.I := by
  have h1 : (logX w).re = Real.log ‖w‖ := by simp [logX, Complex.log_re]
  rw [← h1]; exact (Complex.re_add_im _).symm

variable {n : ℕ} {σ : ℝ} {w : ℂ}

lemma exp_lnR (hσ : 0 < σ) (hw : 0 < ‖w‖) : σ * Real.exp ((n + 1) * lnR n σ w) = (n + 2) * ‖w‖ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ((n : ℝ) + 1) * lnR n σ w = Real.log ((n + 2) / σ) + Real.log ‖w‖ := by rw [lnR]; field_simp
  rw [h1, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hw]; field_simp

lemma exp_lnh (hσ : 0 < σ) (hw : 0 < ‖w‖) :
    Real.exp (lnh n σ w + (n + 2) * lnR n σ w) = (n + 1) * ‖w‖ := by
  have h1 : lnh n σ w + ((n : ℝ) + 2) * lnR n σ w = Real.log ((n + 1) * σ / (n + 2)) + (n + 1) * lnR n σ w := by
    rw [lnh]; ring
  have h2 := exp_lnR (n := n) hσ hw
  rw [h1, Real.exp_add, Real.exp_log (by positivity)]
  have h3 : Real.exp ((n + 1) * lnR n σ w) = (n + 2) * ‖w‖ / σ := by rw [← h2]; field_simp
  rw [h3]; field_simp

/-- The surface cost on the path. -/
lemma aT_re (hσ : 0 < σ) (hw : 0 < ‖w‖) (φ : ℝ) :
    (aT n σ (((lnR n σ w : ℝ) : ℂ) + φ * Complex.I)).re = (n + 2) * ‖w‖ * Real.cos ((n + 1) * φ) := by
  have h1 : ((n + 1 : ℕ) : ℂ) * (((lnR n σ w : ℝ) : ℂ) + φ * Complex.I) =
      ((((n : ℝ) + 1) * lnR n σ w : ℝ) : ℂ) + (((((n : ℝ) + 1) * φ : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  rw [aT, h1, Complex.re_ofReal_mul, Complex.exp_re]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [← mul_assoc, exp_lnR hσ hw]

/-- The field on the path. -/
lemma bT_re (hσ : 0 < σ) (hw : 0 < ‖w‖) (θ φ : ℝ) :
    (bT n (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I) (((lnR n σ w : ℝ) : ℂ) + φ * Complex.I)).re =
      (n + 1) * ‖w‖ * Real.cos (θ + (n + 2) * φ) := by
  have h1 : ((lnh n σ w : ℝ) : ℂ) + θ * Complex.I + ((n + 2 : ℕ) : ℂ) * (((lnR n σ w : ℝ) : ℂ) + φ * Complex.I) =
      ((lnh n σ w + ((n : ℝ) + 2) * lnR n σ w : ℝ) : ℂ) + ((θ + ((n : ℝ) + 2) * φ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [bT, h1, Complex.exp_re]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [exp_lnh hσ hw]

/-- The modulus of the prefactor on the path. -/
lemma norm_cT (D : ℕ) {ζ : ℝ} (hζ : 0 < ζ) (α r φ : ℝ) :
    ‖cT D ζ α ((r : ℂ) + φ * Complex.I)‖ = ζ * Real.exp (((D : ℝ) + 1 - α) * r) := by
  have h1 : ((((D : ℝ) + 1 - α : ℝ) : ℂ) * ((r : ℂ) + φ * Complex.I)).re = ((D : ℝ) + 1 - α) * r := by
    simp
  rw [cT, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hζ, Complex.norm_exp, h1]

/-- The unit of length on the second part of the path. -/
lemma tC_path (θ : ℝ) : tC n σ (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I) =
    ((lnR n σ w : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I := by
  rw [tC, lnh]; push_cast; ring

/-- The energy on the second part of the path. -/
lemma wC_path (hσ : 0 < σ) (hw : 0 < ‖w‖) (θ : ℝ) : wC n σ (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I) =
    (‖w‖ : ℂ) * Complex.exp (((-((n + 1) * θ) : ℝ) : ℂ) * Complex.I) := by
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have h1 : ((n + 1 : ℕ) : ℂ) * (((lnR n σ w : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) =
      ((((n : ℝ) + 1) * lnR n σ w : ℝ) : ℂ) + ((-((n + 1) * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : Real.exp ((n + 1) * lnR n σ w) = (n + 2) * ‖w‖ / σ := by
    rw [← exp_lnR (n := n) hσ hw]; field_simp
  rw [wC, tC_path, h1, Complex.exp_add, ← Complex.ofReal_exp, h2, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp

lemma norm_wC_path (hσ : 0 < σ) (hw : 0 < ‖w‖) (θ : ℝ) :
    ‖wC n σ (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I)‖ = ‖w‖ := by
  rw [wC_path hσ hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]

lemma wC_path_re (hσ : 0 < σ) (hw : 0 < ‖w‖) (θ : ℝ) :
    (wC n σ (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I)).re = ‖w‖ * Real.cos ((n + 1) * θ) := by
  rw [wC_path hσ hw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- The end of the path. -/
lemma tC_end (w : ℂ) : tC n σ (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I) =
    ((Real.log ((n + 2) / σ) : ℝ) + logX w) * (((n : ℝ) + 1)⁻¹ : ℝ) := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [tC_path, argh, lnR]
  conv_rhs => rw [logX_eq]
  push_cast; field_simp; ring

/-- **The end of the path is the field** that belongs to the energy `w`: `h R_c(w) = (n+1) σ / (n+2)`. -/
lemma field_end (hσ : 0 < σ) (w : ℂ) :
    Complex.exp (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I) * RX n σ w = (((n + 1) * σ / (n + 2) : ℝ) : ℂ) := by
  have h1 := tC_end (n := n) (σ := σ) w
  rw [RX, ← h1, tC, ← Complex.exp_add]
  have h2 : ((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I + (((Real.log ((n + 1) * σ / (n + 2)) : ℝ) : ℂ) -
      (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I)) = ((Real.log ((n + 1) * σ / (n + 2)) : ℝ) : ℂ) := by ring
  rw [h2, ← Complex.ofReal_exp, Real.exp_log (by positivity)]

/-- The energy at the end of the path. -/
lemma wC_end (hσ : 0 < σ) (hw : w.re < 0) : wC n σ (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I) = w := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h1 : ((n + 1 : ℕ) : ℂ) * (((Real.log ((n + 2) / σ) : ℝ) + logX w) * (((n : ℝ) + 1)⁻¹ : ℝ)) =
      (Real.log ((n + 2) / σ) : ℝ) + logX w := by push_cast; field_simp
  rw [wC, tC_end, h1, Complex.exp_add, (logX_spec hw).1, ← Complex.ofReal_exp, Real.exp_log (by positivity), ← mul_assoc,
    ← Complex.ofReal_mul]
  have h2 : σ / ((n : ℝ) + 2) * ((n + 2) / σ) = 1 := by field_simp
  rw [h2, Complex.ofReal_one, one_mul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- The weights at the end of the path. -/
lemma gT_end (D : ℕ) (ζ α : ℝ) (hσ : 0 < σ) (hw : w.re < 0) :
    gT D n ζ σ α (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I)
      (tC n σ (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I)) = fX D n ζ σ α w := by
  have h1 : (((D : ℝ) + 1 - α : ℝ) : ℂ) * tC n σ (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I) =
      ((Real.log ((n + 2) / σ) : ℝ) + logX w) * ((((D : ℝ) + 1 - α) / (n + 1) : ℝ) : ℂ) := by
    rw [tC_end]; push_cast; ring
  have h2 : cT D ζ α (tC n σ (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I)) * Complex.exp (-w) =
      cX D n ζ σ α w := by rw [cX, cT, h1, RXpow]
  rw [gT_critical D n ζ α hσ, wC_end hσ hw, gD_eq_fA, h2, ← fX_eq]

/-- A point of the path with small absolute activity. -/
lemma smallPoint_of {C₂ δ₀ ζ α : ℝ} (hζ : 0 < ζ) (hσ : 0 < σ) (hw : 0 < ‖w‖) {S : ℝ} (hS : 2 ^ (n + 2) * (C₂ + 2) ≤ S)
    (hsm : 2 * (2 * (ζ * Real.exp (((dm E : ℝ) + 1 - α) * lnR n σ w)) * Real.exp (S + Kd n C₂) * Real.Gamma (1 - α)) ≤ δ₀)
    {θ φ : ℝ} (h1 : -(‖w‖ * Real.cos ((n + 1) * φ)) ≤ S) (h2 : ‖w‖ * Real.cos (θ + (n + 2) * φ) ≤ -S) :
    SmallPoint E C₂ δ₀ n ζ σ α (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I) (((lnR n σ w : ℝ) : ℂ) + φ * Complex.I) := by
  have hn2 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  refine ⟨S, hS, ?_, ?_, ?_⟩
  · rw [aT_re hσ hw]
    calc _ = (n + 2) * -(‖w‖ * Real.cos ((n + 1) * φ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hn2
  · rw [bT_re hσ hw]
    calc _ = (n + 1) * (‖w‖ * Real.cos (θ + (n + 2) * φ)) := by ring
      _ ≤ (n + 1) * -S := mul_le_mul_of_nonneg_left h2 hn1
      _ = _ := by ring
  · rw [norm_cT (dm E) hζ]; exact hsm

end Path

/-! ## 8. Continuation of the pressure from negative fields -/

section Continuation

/-- The unit of length on the first part of the path: its argument is linear in the argument of the field. -/
noncomputable def t1 (n : ℕ) (σ : ℝ) (w : ℂ) (θj : ℝ) (lam : ℂ) : ℂ :=
  ((lnR n σ w : ℝ) : ℂ) - ((θj / (θj + Real.pi) : ℝ) : ℂ) * (lam - ((lnh n σ w : ℝ) : ℂ) + Real.pi * Complex.I)

lemma t1_path (n : ℕ) (σ : ℝ) (w : ℂ) (θj θ : ℝ) : t1 n σ w θj (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I) =
    ((lnR n σ w : ℝ) : ℂ) + ((-(θj / (θj + Real.pi) * (θ + Real.pi)) : ℝ) : ℂ) * Complex.I := by
  rw [t1]; push_cast; ring

/-- The phases of the surface cost and of the field on the first part of the path. -/
lemma first_phases (n : ℕ) {N S β θj θ : ℝ} (hN : 0 ≤ N) (hβ0 : 0 ≤ β) (hβ1 : β ≤ Real.pi / 2) (hβ : N * Real.sin β = S)
    (hj : (n + 1) * θj = Real.pi / 2 + β) (h1 : -Real.pi ≤ θ) (h2 : θ ≤ θj) :
    -(N * Real.cos ((n + 1) * -(θj / (θj + Real.pi) * (θ + Real.pi)))) ≤ S ∧
      N * Real.cos (θ + (n + 2) * -(θj / (θj + Real.pi) * (θ + Real.pi))) ≤ -S := by
  have hπ := Real.pi_pos
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hθj : 0 < θj := by
    by_contra h
    have h3 : (n + 1) * θj ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn.le (not_lt.1 h)
    linarith
  have hd : 0 < θj + Real.pi := by positivity
  set s := (θ + Real.pi) / (θj + Real.pi) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hd.le
  have hs1 : s ≤ 1 := (div_le_one hd).2 (by linarith)
  have e1 : (n + 1) * -(θj / (θj + Real.pi) * (θ + Real.pi)) = -(s * (Real.pi / 2 + β)) := by
    rw [← hj, hs]; field_simp
  have e0 : θ = -Real.pi + s * (θj + Real.pi) := by rw [hs]; field_simp; ring
  have e2 : θ + (n + 2) * -(θj / (θj + Real.pi) * (θ + Real.pi)) = s * (Real.pi / 2 - β) - Real.pi := by
    have e3 : θj / (θj + Real.pi) * (θ + Real.pi) = s * θj := by rw [hs]; field_simp
    rw [e3]
    have e4 : θ + (n + 2) * -(s * θj) = -Real.pi + s * (θj + Real.pi) + (n + 2) * -(s * θj) := by rw [← e0]
    rw [e4]; linear_combination (-s) * hj
  constructor
  · rw [e1, Real.cos_neg]
    have h3 : Real.cos (Real.pi / 2 + β) ≤ Real.cos (s * (Real.pi / 2 + β)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (mul_le_of_le_one_left (by linarith) hs1)
    have h4 : Real.cos (Real.pi / 2 + β) = -Real.sin β := by rw [add_comm, Real.cos_add_pi_div_two]
    rw [h4] at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 hN]
  · rw [e2, Real.cos_sub_pi]
    have h3 : Real.cos (Real.pi / 2 - β) ≤ Real.cos (s * (Real.pi / 2 - β)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hs0 (by linarith)) (by linarith)
        (mul_le_of_le_one_left (by linarith) hs1)
    rw [Real.cos_pi_div_two_sub] at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 hN]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- The data of the path: `(n+1) θj = π/2 + β` is the point at which the unit of length becomes the critical size. -/
structure PathData (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] (C₂ δ₀ C₀ : ℝ) (n : ℕ) (ζ σ α : ℝ) (w : ℂ) (β θj : ℝ) :
    Prop where
  hSP : SmallPressure E C₂ δ₀ C₀
  hn : dm E ≤ n + 2
  hα : α < 1
  hζ : 0 < ζ
  hσ : 0 < σ
  hw : 0 < ‖w‖
  β0 : 0 ≤ β
  β1 : β ≤ Real.pi / 2
  hβ : ‖w‖ * Real.sin β = 2 ^ (n + 2) * (C₂ + 2)
  hj : (n + 1) * θj = Real.pi / 2 + β
  hj' : θj ≤ argh n w
  hpi : (n + 1) * argh n w ≤ Real.pi
  hX : 2 ^ (n + 2) * (C₂ + 2) ≤ -w.re / 2
  hsm : 2 * (2 * (ζ * Real.exp (((dm E : ℝ) + 1 - α) * lnR n σ w)) * Real.exp (-w.re / 2 + Kd n C₂) *
    Real.Gamma (1 - α)) ≤ δ₀
  hgas : ∀ θ : ℝ, θj ≤ θ → θ ≤ argh n w → -w.re / 2 < -(‖w‖ * Real.cos ((n + 1) * θ)) →
    ∀ᶠ lam in 𝓝 (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I),
      DifferentiableAt ℂ (fun lam => FT E n ζ σ α lam (tC n σ lam)) lam ∧
        HasPressure E (gT (dm E) n ζ σ α lam (tC n σ lam)) (Pr E (gT (dm E) n ζ σ α lam (tC n σ lam)))

variable {C₂ δ₀ C₀ : ℝ} {n : ℕ} {ζ σ α : ℝ} {w : ℂ} {β θj : ℝ}

lemma PathData.small_mono (H : PathData E C₂ δ₀ C₀ n ζ σ α w β θj) {S : ℝ} (hS : S ≤ -w.re / 2) :
    2 * (2 * (ζ * Real.exp (((dm E : ℝ) + 1 - α) * lnR n σ w)) * Real.exp (S + Kd n C₂) * Real.Gamma (1 - α)) ≤ δ₀ := by
  refine le_trans ?_ H.hsm
  have h1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith [H.hα])
  have h2 := H.hζ
  gcongr

/-- **The first part of the path**: small absolute activity. -/
lemma PathData.first (H : PathData E C₂ δ₀ C₀ n ζ σ α w β θj) {θ : ℝ} (h1 : -Real.pi ≤ θ) (h2 : θ ≤ θj) :
    SmallPoint E C₂ δ₀ n ζ σ α (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I)
      (t1 n σ w θj (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I)) := by
  obtain ⟨e1, e2⟩ := first_phases n H.hw.le H.β0 H.β1 H.hβ H.hj h1 h2
  rw [t1_path]
  exact smallPoint_of H.hζ H.hσ H.hw le_rfl (H.small_mono H.hX) e1 e2

/-- **The second part of the path** up to half of the final energy: small absolute activity. -/
lemma PathData.second (H : PathData E C₂ δ₀ C₀ n ζ σ α w β θj) {θ : ℝ} (h1 : θj ≤ θ) (h2 : θ ≤ argh n w)
    (h3 : -(‖w‖ * Real.cos ((n + 1) * θ)) ≤ -w.re / 2) :
    SmallPoint E C₂ δ₀ n ζ σ α (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I)
      (tC n σ (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I)) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hπ := Real.pi_pos
  have e0 : Real.pi / 2 + β ≤ (n + 1) * θ := by rw [← H.hj]; exact mul_le_mul_of_nonneg_left h1 hn
  have e1 : (n + 1) * θ ≤ Real.pi := (mul_le_mul_of_nonneg_left h2 hn).trans H.hpi
  -- the energy is at least the one at the first point
  have e2 : 2 ^ (n + 2) * (C₂ + 2) ≤ -(‖w‖ * Real.cos ((n + 1) * θ)) := by
    have h4 : Real.cos ((n + 1) * θ) ≤ Real.cos (Real.pi / 2 + β) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [H.β0]) e1 e0
    rw [add_comm (Real.pi / 2), Real.cos_add_pi_div_two] at h4
    rw [← H.hβ]
    nlinarith [mul_le_mul_of_nonneg_left h4 H.hw.le]
  rw [tC_path]
  refine smallPoint_of H.hζ H.hσ H.hw e2 (H.small_mono h3) (le_of_eq ?_) (le_of_eq ?_)
  · rw [mul_neg, Real.cos_neg]
  · have e3 : θ + (n + 2) * -θ = -((n + 1) * θ) := by ring
    rw [e3, Real.cos_neg, neg_neg]

/-- The value in units of the critical size is analytic near the second part of the path. -/
lemma PathData.second_analytic (H : PathData E C₂ δ₀ C₀ n ζ σ α w β θj) {θ : ℝ} (h1 : θj ≤ θ) (h2 : θ ≤ argh n w) :
    ∀ᶠ lam in 𝓝 (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I),
      DifferentiableAt ℂ (fun lam => FT E n ζ σ α lam (tC n σ lam)) lam := by
  rcases le_or_gt (-(‖w‖ * Real.cos ((n + 1) * θ))) (-w.re / 2) with h3 | h3
  · have dt : Differentiable ℂ (tC n σ) := by unfold tC; fun_prop
    exact small_analytic H.hSP n H.hn H.hζ H.hα σ (lam := fun lam => lam) (τ := tC n σ) differentiable_id dt
      (H.second h1 h2 h3)
  · exact (H.hgas θ h1 h2 h3).mono fun _ h => h.1

/-- **The continued pressure.** -/
noncomputable def Pext (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] (n : ℕ) (ζ σ α : ℝ) (w : ℂ) (θj : ℝ) (lam : ℂ) : ℂ :=
  if lam.im ≤ θj then FT E n ζ σ α lam (t1 n σ w θj lam) else FT E n ζ σ α lam (tC n σ lam)

lemma im_path (μ θ : ℝ) : ((μ : ℂ) + θ * Complex.I).im = θ := by simp

lemma differentiable_t1 (n : ℕ) (σ : ℝ) (w : ℂ) (θj : ℝ) : Differentiable ℂ (t1 n σ w θj) := by unfold t1; fun_prop

lemma differentiable_tC (n : ℕ) (σ : ℝ) : Differentiable ℂ (tC n σ) := by unfold tC; fun_prop

/-- At the point where the unit of length changes, both values agree in a neighbourhood. -/
lemma PathData.joint (H : PathData E C₂ δ₀ C₀ n ζ σ α w β θj) : ∀ᶠ lam in 𝓝 (((lnh n σ w : ℝ) : ℂ) + θj * Complex.I),
    Pext E n ζ σ α w θj lam = FT E n ζ σ α lam (t1 n σ w θj lam) := by
  have hπ := Real.pi_pos
  have hθj : 0 < θj := by
    by_contra h
    have h3 : ((n : ℝ) + 1) * θj ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith [H.hj, H.β0]
  set lj := ((lnh n σ w : ℝ) : ℂ) + θj * Complex.I with hlj
  have heq : t1 n σ w θj lj = tC n σ lj := by
    rw [hlj, t1_path, tC_path]
    have h1 : θj / (θj + Real.pi) * (θj + Real.pi) = θj := div_mul_cancel₀ _ (by positivity)
    rw [h1]
  obtain ⟨r, hr, hcons⟩ := small_consistent H.hSP n H.hn H.hζ H.hα σ (H.first (θ := θj) (by linarith) le_rfl)
  rw [← hlj] at hcons
  have e1 := (differentiable_t1 n σ w θj lj).continuousAt.eventually (ball_mem_nhds _ hr)
  have e2 := (differentiable_tC n σ lj).continuousAt.eventually (ball_mem_nhds (tC n σ lj) hr)
  rw [← heq] at e2
  filter_upwards [ball_mem_nhds lj hr, e1, e2] with lam h1 h2 h3
  rw [Pext]
  split_ifs
  · rfl
  · exact (hcons lam h1 _ h3).2 _ h2

/-- **The continued pressure is analytic near every point of the path.** -/
lemma PathData.analytic (H : PathData E C₂ δ₀ C₀ n ζ σ α w β θj) {θ : ℝ} (h1 : -Real.pi ≤ θ) (h2 : θ ≤ argh n w) :
    ∀ᶠ lam in 𝓝 (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I), DifferentiableAt ℂ (Pext E n ζ σ α w θj) lam := by
  set l₀ := ((lnh n σ w : ℝ) : ℂ) + θ * Complex.I with hl₀
  have him : ContinuousAt Complex.im l₀ := Complex.continuous_im.continuousAt
  have him0 : l₀.im = θ := im_path _ _
  -- the value agrees near `l₀` with one of the two analytic functions
  have key : ∀ {F : ℂ → ℂ}, (∀ᶠ lam in 𝓝 l₀, Pext E n ζ σ α w θj lam = F lam) → (∀ᶠ lam in 𝓝 l₀, DifferentiableAt ℂ F lam) →
      ∀ᶠ lam in 𝓝 l₀, DifferentiableAt ℂ (Pext E n ζ σ α w θj) lam := fun {F} k1 k2 => by
    filter_upwards [k1.eventually_nhds, k2] with lam k3 k4
    exact k4.congr_of_eventuallyEq k3
  rcases le_or_gt θ θj with h3 | h3
  · have k2 : ∀ᶠ lam in 𝓝 l₀, DifferentiableAt ℂ (fun lam => FT E n ζ σ α lam (t1 n σ w θj lam)) lam :=
      small_analytic H.hSP n H.hn H.hζ H.hα σ (lam := fun lam => lam) (τ := t1 n σ w θj) differentiable_id
        (differentiable_t1 n σ w θj) (H.first h1 h3)
    refine key ?_ k2
    rcases h3.eq_or_lt with h4 | h4
    · rw [hl₀, h4]; exact H.joint
    · filter_upwards [him.eventually (gt_mem_nhds (show l₀.im < θj by rw [him0]; exact h4))] with lam h5
      rw [Pext, ite_eq_left h5.le]
  · refine key ?_ (H.second_analytic h3.le h2)
    filter_upwards [him.eventually (lt_mem_nhds (show θj < l₀.im by rw [him0]; exact h3))] with lam h5
    rw [Pext, ite_eq_right (not_le.2 h5)]

/-- **Near the negative axis the continued pressure is the pressure.** -/
lemma PathData.start (H : PathData E C₂ δ₀ C₀ n ζ σ α w β θj) :
    ∀ᶠ lam in 𝓝 (((lnh n σ w : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I),
      HasPressure E (gD n α ζ σ (Complex.exp lam)) (Pext E n ζ σ α w θj lam) := by
  have hπ := Real.pi_pos
  have hθj : 0 < θj := by
    by_contra h
    have h3 : ((n : ℝ) + 1) * θj ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith [H.hj, H.β0]
  set l₀ := ((lnh n σ w : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I with hl₀
  have ht0 : t1 n σ w θj l₀ = ((lnR n σ w : ℝ) : ℂ) := by
    rw [hl₀, t1_path]; simp
  obtain ⟨r, hr, hcons⟩ := small_consistent H.hSP n H.hn H.hζ H.hα σ (H.first (θ := -Real.pi) le_rfl (by linarith))
  rw [← hl₀] at hcons
  have e1 := (differentiable_t1 n σ w θj l₀).continuousAt.eventually (ball_mem_nhds _ hr)
  have him : ContinuousAt Complex.im l₀ := Complex.continuous_im.continuousAt
  have him0 : l₀.im = -Real.pi := im_path _ _
  filter_upwards [ball_mem_nhds l₀ hr, e1, him.eventually (gt_mem_nhds (show l₀.im < θj by rw [him0]; linarith))]
    with lam h1 h2 h3
  obtain ⟨h4, h5⟩ := hcons lam h1 (t1 n σ w θj l₀) (by rw [dist_self]; exact hr)
  have h6 := h5 _ h2
  rw [ht0] at h4 h6
  rw [Pext, ite_eq_left h3.le, ← h6]
  -- a real change of the unit of length
  have h7 := gT_shift n ζ σ α lam ((lnR n σ w : ℝ) : ℂ) (-lnR n σ w) h4
  have h8 : ((lnR n σ w : ℝ) : ℂ) + ((-lnR n σ w : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [h8] at h7
  have h9 : gT (dm E) n ζ σ α lam 0 = gD n α ζ σ (Complex.exp lam) := by
    rw [gT_eq, cT, aT, bT]; simp
  rw [h9] at h7
  have h10 : Complex.exp ((dm E : ℂ) * ((-lnR n σ w : ℝ) : ℂ)) * Pr E (gT (dm E) n ζ σ α lam ((lnR n σ w : ℝ) : ℂ)) =
      FT E n ζ σ α lam ((lnR n σ w : ℝ) : ℂ) := by
    rw [FT]; congr 2; push_cast; ring
  rwa [h10] at h7

/-- The value at the end of the path is computed in units of the critical size. -/
lemma PathData.end_value (H : PathData E C₂ δ₀ C₀ n ζ σ α w β θj) :
    Pext E n ζ σ α w θj (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I) =
      FT E n ζ σ α (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I)
        (tC n σ (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I)) := by
  have hπ := Real.pi_pos
  rw [Pext, im_path]
  split_ifs with h
  · have h1 : argh n w = θj := le_antisymm h H.hj'
    have hθj : 0 < θj := by
      by_contra h
      have h3 : ((n : ℝ) + 1) * θj ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
      linarith [H.hj, H.β0]
    rw [h1, t1_path, tC_path]
    have h2 : θj / (θj + Real.pi) * (θj + Real.pi) = θj := div_mul_cancel₀ _ (by positivity)
    rw [h2]
  · rfl

end Continuation

section Main

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]

/-- The modulus of the activity in terms of the prefactor at the start of the path. -/
lemma prefactor_le (n : ℕ) {ζ : ℝ} (hζ : 0 < ζ) (σ α : ℝ) {w : ℂ} (hw : w.re < 0) :
    ζ * Real.exp (((dm E : ℝ) + 1 - α) * lnR n σ w) * Real.exp (-w.re) =
      ‖YX (dm E) n ζ σ α w‖ * Real.sqrt ‖w‖ / D₀ (deriv (deriv (qn n))) := by
  obtain ⟨_, ε₁, c₀, C₀, hS⟩ := droplet_saddle n α
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by rw [h, Complex.zero_re] at hw; exact lt_irrefl _ hw
  obtain ⟨e1, _, _⟩ := YX_eq (dm E) n ζ σ α (neg_mem_slitPlane hw)
  have h1 := norm_prefactor (q'' := deriv (deriv (qn n))) rfl hS.D₀_pos (c := cX (dm E) n ζ σ α w) hw0
  rw [e1, ← h1, cX, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hζ, Complex.norm_exp,
    Complex.neg_re]
  congr 2
  have h2 : (((Real.log ((n + 2) / σ) : ℝ) + logX w) * ((((dm E : ℝ) + 1 - α) / (n + 1) : ℝ) : ℂ)).re =
      ((dm E : ℝ) + 1 - α) * lnR n σ w := by
    have h3 : (logX w).re = Real.log ‖w‖ := by simp [logX, Complex.log_re]
    rw [Complex.re_mul_ofReal, Complex.add_re, Complex.ofReal_re, h3, lnR]; ring
  rw [RXpow, Complex.norm_exp, h2]

/-- The real part of `w` in terms of its argument. -/
lemma re_eq_cos {w : ℂ} (hw : w.re < 0) (n : ℕ) : w.re = ‖w‖ * Real.cos ((n + 1) * argh n w) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h1 : ((n : ℝ) + 1) * argh n w = -(logX w).im := by rw [argh]; field_simp
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by rw [h, Complex.zero_re] at hw; exact lt_irrefl _ hw
  have h2 := (logX_spec hw).1
  have h3 : (logX w).re = Real.log ‖w‖ := by simp [logX, Complex.log_re]
  rw [h1, Real.cos_neg]
  conv_lhs => rw [← h2, Complex.exp_re, h3, Real.exp_log hw0]

/-- **The path satisfies all conditions** if `|w|` is large. -/
lemma exists_pathData (n : ℕ) (hn : dm E ≤ n + 2) {α : ℝ} (hα : α < 1) {ρ : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc E) :
    ∃ C₂ δ₀ C₀ w₀ : ℝ, ∀ ζ σ : ℝ, 0 < ζ → 0 < σ → ∀ w : ℂ, w₀ ≤ ‖w‖ →
      Real.log ‖w‖ ^ (2 * (4 ^ dm E + 1) + 3) ≤ -w.re → -Real.pi ≤ (logX w).im → ‖YX (dm E) n ζ σ α w‖ ≤ ρ →
        ∃ β θj : ℝ, PathData E C₂ δ₀ C₀ n ζ σ α w β θj := by
  obtain ⟨C₂, δ₀, C₀, hSP⟩ := small_pressure E
  have hC₂ := hSP.C2
  have hδ₀ := hSP.δ0
  obtain ⟨_, ε₁, c₀', C₀', hSd⟩ := droplet_saddle n α
  have hD := hSd.D₀_pos
  set D := D₀ (deriv (deriv (qn n))) with hDdef
  set y := yc E with hy
  set ρ₁ := (ρ + y) / 2 with hρ₁
  have hρρ₁ : ρ < ρ₁ := by rw [hρ₁]; linarith
  have hρ₁y : ρ₁ < y := by rw [hρ₁]; linarith
  have hρ₁0 : 0 < ρ₁ := hρ.trans hρρ₁
  set z₁ := 1 + (y - ρ₁) / (2 * ρ₁) with hz₁
  have hz₁1 : 1 < z₁ := by
    have : 0 < (y - ρ₁) / (2 * ρ₁) := div_pos (by linarith) (by positivity)
    rw [hz₁]; linarith
  have hz₁y : z₁ * ρ₁ < y := by
    have h1 : z₁ * ρ₁ = ρ₁ + (y - ρ₁) / 2 := by rw [hz₁]; field_simp
    rw [h1]; linarith
  obtain ⟨N₁, hgas⟩ := gaslaw_analytic (E := E) hSP n hn hα hρ₁0 hz₁1 hz₁y
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  set S₁ := 2 ^ (n + 2) * (C₂ + 2) with hS₁
  have hS₁0 : 0 < S₁ := by positivity
  set K := 4 * (ρ / D) * Real.exp (Kd n C₂) * Real.Gamma (1 - α) with hK
  have hK0 : 0 < K := by positivity
  have hlim : Tendsto (fun N : ℝ => K * N ^ (-(1 / 2) : ℝ)) atTop (𝓝 (K * 0)) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K
  rw [mul_zero] at hlim
  obtain ⟨w₀, hw₀⟩ := eventually_atTop.1 ((hlim.eventually (gt_mem_nhds hδ₀)).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop (2 * S₁ + 2)).and ((eventually_gt_atTop N₁).and
      (eventually_ge_atTop (3 : ℝ)))))
  refine ⟨C₂, δ₀, C₀, w₀, fun ζ σ hζ hσ w hw hX harg hY => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hw₀ ‖w‖ hw
  set N := ‖w‖ with hN
  set L := Real.log N with hL
  have hN0 : 0 < N := by linarith
  have hL2 : 2 ≤ L := by linarith
  have hπ := Real.pi_pos
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- the energy at the end
  have hXL : 2 * L ≤ -w.re := by
    refine le_trans ?_ hX
    calc 2 * L ≤ L ^ 2 := by nlinarith
      _ ≤ L ^ (2 * (4 ^ dm E + 1) + 3) := pow_le_pow_right₀ (by linarith) (by omega)
  have hre : w.re < 0 := by linarith
  have hXN : -w.re ≤ N := by
    have h1 := Complex.abs_re_le_norm w
    rw [abs_of_neg hre] at h1; exact h1
  set ω := ((n : ℝ) + 1) * argh n w with hω
  have hω1 : ω = -(logX w).im := by rw [hω, argh]; field_simp
  have hωπ : ω ≤ Real.pi := by rw [hω1]; linarith
  have hω2 : Real.pi / 2 < ω := by rw [hω1]; linarith [(logX_spec hre).2.2]
  have hcos : w.re = N * Real.cos ω := re_eq_cos hre n
  -- the point at which the unit of length changes
  have hq0 : 0 ≤ S₁ / N := by positivity
  have hq1 : S₁ / N ≤ 1 := by rw [div_le_one hN0]; linarith
  set β := Real.arcsin (S₁ / N) with hβ
  have hβ0 : 0 ≤ β := Real.arcsin_nonneg.2 hq0
  have hβ1 : β ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin : N * Real.sin β = S₁ := by
    rw [hβ, Real.sin_arcsin (by linarith) hq1]; field_simp
  set θj := (Real.pi / 2 + β) / (n + 1) with hθj
  have hj : ((n : ℝ) + 1) * θj = Real.pi / 2 + β := by rw [hθj]; field_simp
  have hjω : Real.pi / 2 + β ≤ ω := by
    by_contra hcon
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ ω) (by linarith : Real.pi / 2 + β ≤ Real.pi)
      (not_le.1 hcon)
    have h2 : Real.cos (Real.pi / 2 + β) = -Real.sin β := by rw [add_comm, Real.cos_add_pi_div_two]
    rw [h2] at h1
    have h3 := mul_lt_mul_of_pos_left h1 hN0
    rw [← hcos, mul_neg, hsin] at h3
    linarith
  have hj' : θj ≤ argh n w := by
    have h1 : ((n : ℝ) + 1) * θj ≤ (n + 1) * argh n w := by rw [hj]; exact hjω
    exact le_of_mul_le_mul_left h1 hn1
  -- the prefactor
  have hpre := prefactor_le (E := E) n hζ σ α hre
  set cs := ζ * Real.exp (((dm E : ℝ) + 1 - α) * lnR n σ w) with hcs
  have hcs0 : 0 < cs := by positivity
  have hpre2 : cs * Real.exp (-w.re) ≤ ρ * Real.sqrt N / D := by
    rw [hpre]; gcongr
  have hhalf : cs * Real.exp (-w.re / 2) ≤ ρ / D * N ^ (-(1 / 2) : ℝ) := by
    have h1 : cs * Real.exp (-w.re / 2) = cs * Real.exp (-w.re) * Real.exp (w.re / 2) := by
      have h0 : Real.exp (-w.re / 2) = Real.exp (-w.re) * Real.exp (w.re / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h0]; ring
    have h2 : Real.exp (w.re / 2) ≤ Real.exp (-L) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.sqrt N * Real.exp (-L) = N ^ (-(1 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hN0, ← Real.exp_add, ← hL]
      congr 1; ring
    rw [h1, ← h3]
    calc _ ≤ ρ * Real.sqrt N / D * Real.exp (-L) := mul_le_mul hpre2 h2 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  refine ⟨β, θj, hSP, hn, hα, hζ, hσ, hN0, hβ0, hβ1, hsin, hj, hj', hωπ, by linarith, ?_, fun θ h1 h2 h3 => ?_⟩
  · -- small absolute activity up to half of the final energy
    rw [Real.exp_add]
    calc _ = 4 * (cs * Real.exp (-w.re / 2)) * Real.exp (Kd n C₂) * Real.Gamma (1 - α) := by ring
      _ ≤ 4 * (ρ / D * N ^ (-(1 / 2) : ℝ)) * Real.exp (Kd n C₂) * Real.Gamma (1 - α) := by gcongr
      _ = K * N ^ (-(1 / 2) : ℝ) := by rw [hK]; ring
      _ ≤ δ₀ := g1.le
  · -- the regime of the gas law
    have e1 := norm_wC_path (n := n) hσ hN0 θ
    have e2 := wC_path_re (n := n) hσ hN0 θ
    have e3 : ‖cT (dm E) ζ α (tC n σ (((lnh n σ w : ℝ) : ℂ) + θ * Complex.I))‖ = cs := by
      rw [tC_path, norm_cT (dm E) hζ]
    have e4 : -w.re ≥ -(N * Real.cos ((n + 1) * θ)) := by
      have h4 : (n + 1) * θ ≤ ω := mul_le_mul_of_nonneg_left h2 hn1.le
      have h5 : 0 ≤ (n + 1) * θ := by
        have h6 : (n + 1) * θj ≤ (n + 1) * θ := mul_le_mul_of_nonneg_left h1 hn1.le
        rw [hj] at h6; linarith
      have h7 := Real.cos_le_cos_of_nonneg_of_le_pi h5 hωπ h4
      have h8 := mul_le_mul_of_nonneg_left h7 hN0.le
      rw [← hcos] at h8; linarith
    refine hgas hσ _ (by rw [e1]; exact g3) (by rw [e1]; exact hN0) ?_ ?_ ?_
    · rw [e1, e2]
      have h4 : L ^ (2 * (4 ^ dm E + 1) + 3) ≤ -w.re := hX
      show L ^ (2 * (4 ^ dm E + 1) + 3) < 4 * -(N * Real.cos ((n + 1) * θ))
      linarith
    · rw [e2]; show S₁ < -(N * Real.cos ((n + 1) * θ)); linarith
    · rw [e1, e2, e3]
      have h4 : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
      rw [div_lt_iff₀ h4]
      calc _ ≤ cs * Real.exp (-w.re) * D := by
            have h5 := Real.exp_le_exp.2 e4
            gcongr
        _ ≤ ρ * Real.sqrt N / D * D := mul_le_mul_of_nonneg_right hpre2 hD.le
        _ = ρ * Real.sqrt N := by field_simp
        _ < ρ₁ * Real.sqrt N := mul_lt_mul_of_pos_right hρρ₁ h4

/-- **Continuation of the pressure.** Droplets of all sizes with the weight `ζ r^(-α) exp(-σ r^(n+1) + h r^(n+2))`, `α < 1`.
For every `ρ` below the critical activity there are `C` and `w₀` with the following property. Let `|w| ≥ w₀`,
`-Re w ≥ (ln |w|)^(2M+3)` with `M = 4^d + 1`, `-π ≤ arg w < -π/2` and `|Y(w)| ≤ ρ`, and let `h` be the field that
belongs to `w`. At fixed `|h|` let `arg h` go from `-π` to its final value `-arg w / (n+1) > 0`. There is a function
`P` of `ln h` that is analytic in a neighbourhood of this path and that is the pressure of the droplets for all
fields near the starting point `h = -|h|`. At the end of the path `R_c^d P` is the pressure of the droplets in units
of the critical size, with the weights `f_w`, and it differs from the pressure of bodies of unit diameter at the
activity `Y(w)` by at most `C / ln |w|`. -/
theorem pressure_continuation (n : ℕ) (hn : dm E ≤ n + 2) {α : ℝ} (hα : α < 1) {ρ : ℝ} (hρ : 0 < ρ) (hρy : ρ < yc E) :
    ∃ C w₀ : ℝ, 0 < C ∧ ∀ ζ σ : ℝ, 0 < ζ → 0 < σ → ∀ w : ℂ, w₀ ≤ ‖w‖ →
      Real.log ‖w‖ ^ (2 * (4 ^ dm E + 1) + 3) ≤ -w.re → -Real.pi ≤ (logX w).im → ‖YX (dm E) n ζ σ α w‖ ≤ ρ →
        ∃ (ε : ℝ) (P : ℂ → ℂ), 0 < ε ∧ DifferentiableOn ℂ P (thickening ε (hpath n σ w)) ∧
          (∀ᶠ lam in 𝓝 (((lnh n σ w : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I),
            HasPressure E (gD n α ζ σ (Complex.exp lam)) (P lam)) ∧
          HasPressure E (fX (dm E) n ζ σ α w)
            (RX n σ w ^ dm E * P (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I)) ∧
          ‖RX n σ w ^ dm E * P (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I) -
            pE E (YX (dm E) n ζ σ α w)‖ ≤ C / Real.log ‖w‖ := by
  obtain ⟨C₂, δ₀, C₀, w₁, hpath'⟩ := exists_pathData (E := E) n hn hα hρ hρy
  obtain ⟨C, w₂, hC, hlaw⟩ := all_sizes_gas_law (E := E) n hn hα hρ hρy
  refine ⟨C, max (max w₁ w₂) 3, hC, fun ζ σ hζ hσ w hw hX harg hY => ?_⟩
  have hw₁ : w₁ ≤ ‖w‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
  have hw₂ : w₂ ≤ ‖w‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
  have hw3 : 3 ≤ ‖w‖ := (le_max_right _ _).trans hw
  obtain ⟨β, θj, H⟩ := hpath' ζ σ hζ hσ w hw₁ hX harg hY
  have hπ := Real.pi_pos
  have hlog : 0 < Real.log ‖w‖ := Real.log_pos (by linarith)
  have hre : w.re < 0 := by
    have : 0 < Real.log ‖w‖ ^ (2 * (4 ^ dm E + 1) + 3) := by positivity
    linarith
  set P := Pext E n ζ σ α w θj with hP
  set l₁ := ((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I with hl₁
  -- a neighbourhood of the path
  have hK : IsCompact (hpath n σ w) := isCompact_Icc.image (by fun_prop)
  have hsub : hpath n σ w ⊆ interior {v | DifferentiableAt ℂ P v} := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [mem_interior_iff_mem_nhds]
    exact H.analytic hθ.1 hθ.2
  obtain ⟨ε, hε, hεs⟩ := hK.exists_thickening_subset_open isOpen_interior hsub
  -- the end of the path
  have hend : HasPressure E (fX (dm E) n ζ σ α w) (RX n σ w ^ dm E * P l₁) := by
    have h1 : -w.re / 2 < -(‖w‖ * Real.cos ((n + 1) * argh n w)) := by
      rw [← re_eq_cos hre n]; linarith
    have h2 := (H.hgas (argh n w) H.hj' le_rfl h1).self_of_nhds.2
    rw [← hl₁] at h2
    have h3 : RX n σ w ^ dm E * P l₁ = Pr E (gT (dm E) n ζ σ α l₁ (tC n σ l₁)) := by
      have h4 : RX n σ w = Complex.exp (tC n σ l₁) := by rw [hl₁, tC_end, RX]
      rw [hP, hl₁, H.end_value, ← hl₁, FT, h4, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
      have h5 : ((dm E : ℕ) : ℂ) * tC n σ l₁ + -(((dm E : ℕ) : ℂ) * tC n σ l₁) = 0 := by ring
      rw [h5, Complex.exp_zero, one_mul]
    rw [h3]
    have h6 : gT (dm E) n ζ σ α l₁ (tC n σ l₁) = fX (dm E) n ζ σ α w := gT_end (dm E) ζ α hσ hre
    rw [h6] at h2 ⊢
    exact h2
  refine ⟨ε, P, hε, fun v hv => (interior_subset (hεs hv) : DifferentiableAt ℂ P v).differentiableWithinAt, H.start,
    hend, ?_⟩
  -- comparison with the bodies of unit diameter
  obtain ⟨ℓ, k1, k2⟩ := hend
  set Y := YX (dm E) n ζ σ α w with hYdef
  have h7 : Tendsto (fun Λ : Set E => HardSpheres.logXi 1 Λ Y / (volume.real Λ : ℂ)) (vanHove E) (𝓝 (pE E Y)) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [logXi_uniform (E := E) hρ.le hρy (show 0 < δ / 2 by positivity)] with Λ h8
    rw [dist_eq_norm]; exact (h8 Y hY).trans_lt (by linarith)
  refine le_of_tendsto (k2.sub h7).norm ?_
  filter_upwards [k1, vanHove_region (E := E)] with Λ h9 hreg
  obtain ⟨hΛ, hΛb, hV⟩ := hreg
  obtain ⟨ℓ', h10, h11⟩ := hlaw ζ σ w hw₂ hX hY hΛ hΛb
  rw [h9.unique h10 1 (mem_closedBall_zero_iff.2 (by simp)), ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hV, div_le_iff₀ hV]
  refine h11.trans (le_of_eq ?_)
  ring

/-- The path ends at the field that belongs to `w`, and it starts at a negative field. -/
theorem path_ends (n : ℕ) {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : w.re < 0) :
    Complex.exp (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I) = (((n + 1) * σ / (n + 2) : ℝ) : ℂ) / RX n σ w ∧
      0 < argh n w ∧ Complex.exp (((lnh n σ w : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) =
        -((‖(((n + 1) * σ / (n + 2) : ℝ) : ℂ) / RX n σ w‖ : ℝ) : ℂ) := by
  have hR : RX n σ w ≠ 0 := by rw [RX]; exact Complex.exp_ne_zero _
  have h1 : Complex.exp (((lnh n σ w : ℝ) : ℂ) + (argh n w : ℂ) * Complex.I) =
      (((n + 1) * σ / (n + 2) : ℝ) : ℂ) / RX n σ w := by
    rw [eq_div_iff hR]; exact field_end hσ w
  refine ⟨h1, ?_, ?_⟩
  · have h2 := (logX_spec hw).2.2
    have hπ := Real.pi_pos
    rw [argh]; exact div_pos (by linarith) (by positivity)
  · rw [← h1, Complex.exp_add, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
      have h3 : ((-Real.pi : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by push_cast; ring
      rw [h3, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [h2]; ring

end Main

/-! ## 9. The conditions can be satisfied -/

section Existence

lemma YX_linear (D n : ℕ) (ζ σ α : ℝ) (w : ℂ) : YX D n ζ σ α w = (ζ : ℂ) * YX D n 1 σ α w := by
  rw [YX, YX]; push_cast; ring

/-- **Solutions of `Y(w) = -y` for all sizes.** For every `y > 0`, every `σ`, every exponent `k` and every `R` there are a
fugacity `ζ > 0` and a solution `w` with `|w| ≥ R`, `-Re w ≥ (ln |w|)^k` and `-π ≤ arg w < -π/2`. -/
theorem exists_all_sizes_solution (D n k : ℕ) (α σ : ℝ) {y : ℝ} (hy : 0 < y) (R : ℝ) :
    ∃ (ζ : ℝ) (w : ℂ), 0 < ζ ∧ R ≤ ‖w‖ ∧ Real.log ‖w‖ ^ k ≤ -w.re ∧ -Real.pi ≤ (logX w).im ∧
      YX D n ζ σ α w = -(y : ℂ) := by
  have hπ := Real.pi_pos
  set b := bY D n α with hb
  set CY := CYw D n 1 σ α (-1) with hCY
  have hC : CY ≠ 0 := CYw_ne_zero D n one_pos σ α _
  set T := 2 * Real.pi + |b| * Real.pi with hT
  have hT0 : 0 ≤ T := by positivity
  -- a large negative real part
  have hlim : ∀ᶠ X : ℝ in atTop, Real.log (X + T) ^ k ≤ X := by
    have h1 : Tendsto (fun N : ℝ => Real.log N ^ k * N ^ (-1 : ℝ)) atTop (𝓝 0) := tendsto_log_pow k one_pos
    have h2 : Tendsto (fun X : ℝ => X + T) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    filter_upwards [(h1.comp h2).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), eventually_ge_atTop T,
      eventually_gt_atTop 0] with X h3 h4 h5
    have h6 : 0 < X + T := by linarith
    have h7 : Real.log (X + T) ^ k * (X + T) ^ (-1 : ℝ) < 1 / 2 := h3
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ h6] at h7
    linarith
  obtain ⟨X, h1, h2, h3⟩ := (hlim.and ((eventually_ge_atTop R).and (eventually_ge_atTop (1 : ℝ)))).exists
  have hX0 : 0 < X := by linarith
  -- the phase
  set ψ : ℝ → ℝ := fun t => CY.arg + b * Complex.arg ((X : ℂ) + t * Complex.I) + t with hψ
  have hsl : ∀ t : ℝ, (X : ℂ) + t * Complex.I ∈ Complex.slitPlane := fun t =>
    Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hX0))
  have hψc : Continuous ψ := by
    have h4 : Continuous fun t : ℝ => Complex.arg ((X : ℂ) + t * Complex.I) :=
      continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := fun t : ℝ => (X : ℂ) + t * Complex.I)
        (g := Complex.arg) (x := t) (Complex.continuousAt_arg (hsl t)) (by fun_prop)
    exact (continuous_const.add (h4.const_mul b)).add continuous_id
  have hψ0 : ψ 0 ≤ Real.pi := by
    have h4 : Complex.arg ((X : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
      have h5 : (X : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (X : ℂ) := by simp
      rw [h5]; exact Complex.arg_ofReal_of_nonneg hX0.le
    simp only [hψ]; rw [h4]; linarith [Complex.arg_le_pi CY]
  have hψT : Real.pi ≤ ψ T := by
    have h4 : -(|b| * Real.pi) ≤ b * Complex.arg ((X : ℂ) + T * Complex.I) := by
      refine le_trans (neg_le_neg ?_) (neg_abs_le _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
    simp only [hψ]; rw [hT] at h4 ⊢; linarith [Complex.neg_pi_lt_arg CY]
  obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc hT0 hψc.continuousOn ⟨hψ0, hψT⟩
  -- the solution
  set w : ℂ := -(X : ℂ) - t * Complex.I with hw
  have hnw : -w = (X : ℂ) + t * Complex.I := by rw [hw]; ring
  have hre : w.re = -X := by simp [hw]
  have hren : w.re < 0 := by rw [hre]; linarith
  have hnorm1 : X ≤ ‖w‖ := by
    have h4 := Complex.abs_re_le_norm w
    rw [hre, abs_neg, abs_of_pos hX0] at h4; exact h4
  have hnorm2 : ‖w‖ ≤ X + T := by
    rw [hw]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hX0, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hnw0 : -w ≠ 0 := by rw [hnw]; exact Complex.slitPlane_ne_zero (hsl t)
  obtain ⟨_, e2, _⟩ := YX_eq D n 1 σ α (neg_mem_slitPlane hren)
  -- its activity is negative
  set A := ‖YX D n 1 σ α w‖ with hA
  have hform : YX D n 1 σ α w = ((A : ℝ) : ℂ) * Complex.exp ((ψ t : ℝ) * Complex.I) := by
    have h4 : YX D n 1 σ α w = Complex.exp (Complex.log CY + Complex.log (-w) * b + -w) := by
      rw [e2, Yl, Complex.cpow_def_of_ne_zero hnw0, Complex.exp_add, Complex.exp_add, Complex.exp_log hC]
    have h5 : (Complex.log CY + Complex.log (-w) * b + -w).im = ψ t := by
      rw [Complex.add_im, Complex.add_im, Complex.im_mul_ofReal, Complex.log_im, Complex.log_im, hnw]
      simp only [hψ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
        mul_one, mul_zero, add_zero, zero_add]
      ring
    have h6 : A = Real.exp (Complex.log CY + Complex.log (-w) * b + -w).re := by rw [hA, h4, Complex.norm_exp]
    rw [h4, h6, ← h5]
    conv_lhs => rw [← Complex.re_add_im (Complex.log CY + Complex.log (-w) * b + -w), Complex.exp_add]
    rw [Complex.ofReal_exp]
  have hA0 : 0 < A := by
    rw [hA, e2]; exact norm_pos_iff.2 (Yl_ne_zero hC (neg_ne_zero.1 hnw0))
  have hneg : YX D n 1 σ α w = -((A : ℝ) : ℂ) := by
    rw [hform, hψt]
    rw [Complex.exp_pi_mul_I]; ring
  refine ⟨y / A, w, by positivity, h2.trans hnorm1, ?_, ?_, ?_⟩
  · rw [hre, neg_neg]
    refine le_trans (pow_le_pow_left₀ (Real.log_nonneg (h3.trans hnorm1)) (Real.log_le_log (by linarith) hnorm2) k) h1
  · have h4 : (logX w).im = Complex.arg (-w) - Real.pi := by simp [logX, Complex.log_im]
    have h5 : 0 ≤ Complex.arg (-w) := by
      rw [Complex.arg_nonneg_iff, hnw]; simpa using ht.1
    rw [h4]; linarith
  · rw [YX_linear, hneg]
    have h4 : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
    push_cast; field_simp

end Existence

end Droplets
