import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cluster expansion of the two-dimensional `φ³` theory with imaginary coupling, 1: the induction over the labels

Proposition 4 of the paper (weak coupling) is proved in Appendix B by a cluster expansion in the range of the fields. The formal proof follows this appendix:

* `ClusterInduction`: the induction over the labels, Eqs. (B.11), (B.12);
* `FiniteRange`: the decomposition of the covariance into parts of finite range, Eqs. (B.2) to (B.4);
* `WickMoments`: moments of normal-ordered polynomials, Eqs. (B.8), (B.9);
* `ClusterField`: colors, Hölder's inequality, and Lemma 7 for a Gaussian field with levels;
* `ClusterLattice`: the field on the lattice, Eq. (B.10), and the sum of the weights;
* `ClusterLimit`: the translation (B.1), statement (a), the blocks (B.14), the limit of the lattice, statement (b);
* `WeakCouplingTheorem`: Proposition 4 (a), (b), and Theorem 3 (a) to (c) without premises;
* `ClusterCopies`: sources as additional sites and two independent copies of the field, Eq. (B.16);
* `ClusterSources`: the truncated functions, statement (c);
* `FalseVacuumDecay`: Theorem 3 (d), and Theorem 3 (a) to (d) with one `g₀`, without premises.

This file is combinatorial. The notation of the paper is translated as follows. `J` is the set of the squares and `d j k` their distance; `n : J → ℕ` are the labels; `Z Y n` is `Z(Y, n)` of
Eq. (B.5); `lower n k` is `n - δ_k`, and `zeroOn Y n` is `n^Y`; `Linked d Y n k i` says that `k ∉ Y` with the label `i` is linked to `Y`; `pot` is the number `S` of Eq. (B.12).
The weights `w k i` may depend on the square `k`; this is needed for the sources. The theorems are `ratio_of_small`, Eq. (B.11), and `cluster_bound_of_small`, Eq. (B.12).
-/

section Part1

/-!
## The combinatorial induction

`J` is a finite set of squares, `d` a distance with values in `ℕ`. A state `(Y, n)` consists of a set `Y` of squares and a label
`n k` for every square. In the application `Z Y n` is the expectation of the product of the differences
`F k (n k) - F k (n k - 1)` over `k ∈ Y` and of the factors `F k (n k)` over `k ∉ Y`, where `F k i` contains the fields of range at
most `i`. The two properties that are used are the recursion `F i = F (i - 1) + (F i - F (i - 1))` and the factorization of the
expectation if no square outside of `Y` is linked to `Y`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace ClusterExpansion

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The labels `n`, the label of `k` lowered by one. -/
def lower (n : J → ℕ) (k : J) : J → ℕ := Function.update n k (n k - 1)

/-- The labels `n`, set to zero on `Y`. -/
def zeroOn (Y : Finset J) (n : J → ℕ) : J → ℕ := fun k => if k ∈ Y then 0 else n k

/-- The square `k` with the label `i` is linked to the set `Y`, whose squares have the labels `n`: for some `y ∈ Y` both labels
are at least the distance of the two squares. -/
def Linked (d : J → J → ℕ) (Y : Finset J) (n : J → ℕ) (k : J) (i : ℕ) : Prop := ∃ y ∈ Y, d y k ≤ min (n y) i

instance (d : J → J → ℕ) (Y : Finset J) (n : J → ℕ) (k : J) (i : ℕ) : Decidable (Linked d Y n k i) := by
  unfold Linked; infer_instance

/-- The sum of `β k i` over all pairs `(k, i)`, `k ∉ Y`, `1 ≤ i ≤ n k`, that are linked to `Y`. -/
noncomputable def pot (β : J → ℕ → ℝ) (d : J → J → ℕ) (Y : Finset J) (n : J → ℕ) : ℝ :=
  ∑ k ∈ Yᶜ, ∑ i ∈ Icc 1 (n k), if Linked d Y n k i then β k i else 0

lemma lower_self (n : J → ℕ) (k : J) : lower n k k = n k - 1 := by simp [lower]

lemma lower_of_ne (n : J → ℕ) {k l : J} (h : l ≠ k) : lower n k l = n l := by simp [lower, Function.update_of_ne h]

lemma lower_le (n : J → ℕ) (k : J) : lower n k ≤ n := by
  intro l
  by_cases h : l = k
  · subst h; rw [lower_self]; exact Nat.sub_le _ _
  · rw [lower_of_ne n h]

lemma zeroOn_le (Y : Finset J) (n : J → ℕ) : zeroOn Y n ≤ n := by
  intro k; unfold zeroOn; split_ifs; exacts [Nat.zero_le _, le_rfl]

lemma zeroOn_empty (n : J → ℕ) : zeroOn ∅ n = n := by ext k; simp [zeroOn]

lemma zeroOn_lower {Y : Finset J} (n : J → ℕ) {k : J} (hk : k ∉ Y) : zeroOn Y (lower n k) = lower (zeroOn Y n) k := by
  ext l
  by_cases h : l = k
  · subst h; simp [zeroOn, lower_self, hk]
  · simp [zeroOn, lower_of_ne _ h]

lemma zeroOn_insert {Y : Finset J} (n : J → ℕ) (k : J) :
    zeroOn (insert k Y) n = Function.update (zeroOn Y n) k 0 := by
  ext l
  by_cases h : l = k
  · subst h; simp [zeroOn]
  · simp [zeroOn, h]

lemma pot_nonneg {β : J → ℕ → ℝ} (hβ : ∀ k i, 0 ≤ β k i) (d : J → J → ℕ) (Y : Finset J) (n : J → ℕ) : 0 ≤ pot β d Y n :=
  sum_nonneg fun k _ => sum_nonneg fun i _ => by split_ifs; exacts [hβ k i, le_rfl]

lemma sum_lower_lt {Y : Finset J} {n : J → ℕ} {k : J} (hk : k ∉ Y) (hn : 1 ≤ n k) :
    ∑ l ∈ Yᶜ, lower n k l < ∑ l ∈ Yᶜ, n l :=
  sum_lt_sum (fun l _ => lower_le n k l) ⟨k, mem_compl.2 hk, by rw [lower_self]; omega⟩

lemma sum_insert_lt {Y : Finset J} {n : J → ℕ} {k : J} (hk : k ∉ Y) (hn : 1 ≤ n k) :
    ∑ l ∈ (insert k Y)ᶜ, n l < ∑ l ∈ Yᶜ, n l := by
  rw [compl_insert, ← add_sum_erase _ n (mem_compl.2 hk)]
  omega

/-- Lowering the label of a linked square removes one term of `pot`. -/
lemma pot_lower {β : J → ℕ → ℝ} {d : J → J → ℕ} {Y : Finset J} {n : J → ℕ} {k : J} (hk : k ∉ Y) (hn : 1 ≤ n k)
    (hl : Linked d Y n k (n k)) : pot β d Y (lower n k) + β k (n k) = pot β d Y n := by
  have hL : ∀ l i, Linked d Y (lower n k) l i ↔ Linked d Y n l i := by
    intro l i
    refine exists_congr fun y => and_congr_right fun hy => ?_
    rw [lower_of_ne n (ne_of_mem_of_not_mem hy hk)]
  have hk' : k ∈ Yᶜ := mem_compl.2 hk
  unfold pot
  rw [← add_sum_erase _ _ hk', ← add_sum_erase _ (fun l => ∑ i ∈ Icc 1 (n l), if Linked d Y n l i then β l i else 0) hk']
  have h1 : ∑ l ∈ (Yᶜ).erase k, ∑ i ∈ Icc 1 (lower n k l), (if Linked d Y (lower n k) l i then β l i else 0) =
      ∑ l ∈ (Yᶜ).erase k, ∑ i ∈ Icc 1 (n l), if Linked d Y n l i then β l i else 0 := by
    refine sum_congr rfl fun l hl' => ?_
    rw [lower_of_ne n (ne_of_mem_erase hl')]
    exact sum_congr rfl fun i _ => by simp only [hL]
  have h2 : ∑ i ∈ Icc 1 (n k), (if Linked d Y n k i then β k i else 0) =
      ∑ i ∈ Icc 1 (lower n k k), (if Linked d Y (lower n k) k i then β k i else 0) + β k (n k) := by
    obtain ⟨t, ht⟩ : ∃ t, n k = t + 1 := ⟨n k - 1, by omega⟩
    rw [lower_self, ht, Nat.add_sub_cancel, sum_Icc_succ_top (by omega)]
    rw [ht] at hl
    simp only [hL, hl, ite_true]
  rw [h1, h2]; ring

/-- A square that joins `Y` adds at most `B` to `pot`. -/
lemma pot_insert {β : J → ℕ → ℝ} (hβ : ∀ k i, 0 ≤ β k i) {d : J → J → ℕ} {B : ℝ}
    (hB : ∀ (y : J) (n : J → ℕ), ∑ k ∈ univ.erase y, ∑ i ∈ Icc 1 (n k), (if d y k ≤ i then β k i else 0) ≤ B)
    (Y : Finset J) (n : J → ℕ) (k : J) : pot β d (insert k Y) n ≤ pot β d Y n + B := by
  have h1 : pot β d (insert k Y) n ≤ ∑ l ∈ (insert k Y)ᶜ, ((∑ i ∈ Icc 1 (n l), if Linked d Y n l i then β l i else 0) +
      ∑ i ∈ Icc 1 (n l), if d k l ≤ i then β l i else 0) := by
    refine sum_le_sum fun l _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases h : Linked d (insert k Y) n l i
    · rw [ite_eq_left h]
      obtain ⟨y, hy, hyl⟩ := h
      rcases mem_insert.1 hy with rfl | hy'
      · rw [ite_eq_left (hyl.trans (min_le_right _ _))]
        have := hβ l i
        split_ifs <;> linarith
      · rw [ite_eq_left ⟨y, hy', hyl⟩]
        have := hβ l i
        split_ifs <;> linarith
    · rw [ite_eq_right h]
      have := hβ l i
      split_ifs <;> linarith
  have h2 : ∑ l ∈ (insert k Y)ᶜ, (∑ i ∈ Icc 1 (n l), if Linked d Y n l i then β l i else 0) ≤ pot β d Y n :=
    sum_le_sum_of_subset_of_nonneg (compl_subset_compl.2 (subset_insert _ _))
      fun l _ _ => sum_nonneg fun i _ => by split_ifs; exacts [hβ l i, le_rfl]
  have h3 : ∑ l ∈ (insert k Y)ᶜ, (∑ i ∈ Icc 1 (n l), if d k l ≤ i then β l i else 0) ≤ B := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => sum_nonneg fun i _ => by
      split_ifs; exacts [hβ l i, le_rfl]) (hB k n)
    intro l hl
    refine mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
    exact mem_compl.1 hl (h ▸ mem_insert_self _ _)
  rw [sum_add_distrib] at h1
  linarith

/-- If one step costs at most `exp (α i)`, then the removal of a square costs at most `exp A`. -/
lemma removal {Q : (J → ℕ) → ℝ} {α : ℕ → ℝ} {A : ℝ} (hQ0 : ∀ m, 0 ≤ Q m) (hA : ∀ n, ∑ i ∈ Icc 1 n, α i ≤ A) (k : J)
    (m : J → ℕ) (hQ : ∀ m' ≤ m, 1 ≤ m' k → Q (lower m' k) ≤ Real.exp (α (m' k)) * Q m') :
    Q (Function.update m k 0) ≤ Real.exp A * Q m := by
  have key : ∀ t, ∀ m : J → ℕ, m k = t → (∀ m' ≤ m, 1 ≤ m' k → Q (lower m' k) ≤ Real.exp (α (m' k)) * Q m') →
      Q (Function.update m k 0) ≤ Real.exp (∑ i ∈ Icc 1 t, α i) * Q m := by
    intro t
    induction t with
    | zero =>
      intro m hm _
      rw [← hm, Function.update_eq_self]; simp [hm]
    | succ t ih =>
      intro m hm hQ
      have h1 := ih (lower m k) (by rw [lower_self, hm]; rfl) fun m' hm' => hQ m' (hm'.trans (lower_le m k))
      have h2 := hQ m le_rfl (by omega)
      have h3 : Function.update (lower m k) k 0 = Function.update m k 0 := by rw [lower, Function.update_idem]
      rw [h3] at h1
      rw [hm] at h2
      calc Q (Function.update m k 0) ≤ Real.exp (∑ i ∈ Icc 1 t, α i) * Q (lower m k) := h1
        _ ≤ Real.exp (∑ i ∈ Icc 1 t, α i) * (Real.exp (α (t + 1)) * Q m) := by gcongr
        _ = Real.exp (∑ i ∈ Icc 1 (t + 1), α i) * Q m := by
          rw [sum_Icc_succ_top (by omega), Real.exp_add]; ring
  refine (key _ m rfl hQ).trans ?_
  have := hQ0 m
  gcongr
  exact hA _

/-- **The expansion around a set `Y`, with a weight `θ`.** `W` satisfies the recursion of the expectations, and in the terminal
states, where no square is linked to `Y`, it is bounded by the product of the `w y (n y)` times `θ Y` times the partition function `Q`
without `Y`. If one step of a label costs at most a factor `exp (α k i)` in `Q`, then in every state the same bound holds with the
additional factor `exp (pot β d Y n)`. -/
theorem cluster_bound {d : J → J → ℕ} {W : Finset J → (J → ℕ) → ℂ} {Q : (J → ℕ) → ℝ} {w κ α β : J → ℕ → ℝ} {θ : Finset J → ℝ}
    {A B : ℝ} {Y₀ : Finset J} (hQ0 : ∀ m, 0 ≤ Q m) (hw : ∀ k i, 0 ≤ w k i) (hβ : ∀ k i, 0 ≤ β k i) (hθ0 : ∀ Y, 0 ≤ θ Y)
    (hrec : ∀ Y n k, Y₀ ⊆ Y → k ∉ Y → 1 ≤ n k → ‖W Y n‖ ≤ ‖W Y (lower n k)‖ + ‖W (insert k Y) n‖)
    (hterm : ∀ Y n, Y₀ ⊆ Y → (∀ k, k ∉ Y → 1 ≤ n k → ¬ Linked d Y n k (n k)) →
      ‖W Y n‖ ≤ (∏ y ∈ Y, w y (n y)) * θ Y * Q (zeroOn Y n))
    (hθ : ∀ Y (n : J → ℕ) k, Y₀ ⊆ Y → k ∉ Y → Linked d Y n k (n k) → θ (insert k Y) ≤ κ k (n k) * θ Y)
    (hA : ∀ k n, ∑ i ∈ Icc 1 n, α k i ≤ A)
    (hB : ∀ (y : J) (n : J → ℕ), ∑ k ∈ univ.erase y, ∑ i ∈ Icc 1 (n k), (if d y k ≤ i then β k i else 0) ≤ B)
    (hc : ∀ k i, 1 ≤ i → Real.exp (α k i - β k i) + w k i * κ k i * Real.exp (A + B) ≤ 1) :
    ∀ (Y : Finset J) (n : J → ℕ), Y₀ ⊆ Y →
      (∀ m ≤ zeroOn Y n, ∀ k, 1 ≤ m k → Q (lower m k) ≤ Real.exp (α k (m k)) * Q m) →
      ‖W Y n‖ ≤ (∏ y ∈ Y, w y (n y)) * θ Y * Real.exp (pot β d Y n) * Q (zeroOn Y n) := by
  intro Y n
  induction h : (∑ l ∈ Yᶜ, n l) using Nat.strong_induction_on generalizing Y n with
  | _ N ih =>
    intro hY hQ
    have hP : 0 ≤ (∏ y ∈ Y, w y (n y)) * θ Y := mul_nonneg (prod_nonneg fun _ _ => hw _ _) (hθ0 Y)
    have hQY := hQ0 (zeroOn Y n)
    by_cases ht : ∀ k, k ∉ Y → 1 ≤ n k → ¬ Linked d Y n k (n k)
    · refine (hterm Y n hY ht).trans ?_
      have h2 : 1 ≤ Real.exp (pot β d Y n) := Real.one_le_exp (pot_nonneg hβ d Y n)
      calc (∏ y ∈ Y, w y (n y)) * θ Y * Q (zeroOn Y n) = (∏ y ∈ Y, w y (n y)) * θ Y * 1 * Q (zeroOn Y n) := by ring
        _ ≤ (∏ y ∈ Y, w y (n y)) * θ Y * Real.exp (pot β d Y n) * Q (zeroOn Y n) := by gcongr
    · push Not at ht
      obtain ⟨k, hk, hnk, hlink⟩ := ht
      set P := (∏ y ∈ Y, w y (n y)) * θ Y with hPdef
      -- the label of `k` is lowered
      have IH1 := ih _ (h ▸ sum_lower_lt hk hnk) Y (lower n k) rfl hY fun m hm => hQ m (by
        rw [zeroOn_lower n hk] at hm; exact hm.trans (lower_le _ _))
      have e1 : ∏ y ∈ Y, w y (lower n k y) = ∏ y ∈ Y, w y (n y) :=
        prod_congr rfl fun y hy => by rw [lower_of_ne n (ne_of_mem_of_not_mem hy hk)]
      have e2 : pot β d Y (lower n k) = pot β d Y n - β k (n k) := by rw [← pot_lower (β := β) hk hnk hlink]; ring
      have e3 : Q (zeroOn Y (lower n k)) ≤ Real.exp (α k (n k)) * Q (zeroOn Y n) := by
        have h1 : zeroOn Y n k = n k := by simp [zeroOn, hk]
        have h2 := hQ (zeroOn Y n) le_rfl k (by rw [h1]; exact hnk)
        rwa [zeroOn_lower n hk, ← h1]
      rw [e1, e2, ← hPdef] at IH1
      -- `k` joins `Y`
      have IH2 := ih _ (h ▸ sum_insert_lt hk hnk) (insert k Y) n rfl (hY.trans (subset_insert _ _)) fun m hm => hQ m (by
        refine hm.trans fun l => ?_
        rw [zeroOn_insert]
        by_cases hl : l = k
        · subst hl; simp
        · rw [Function.update_of_ne hl])
      have e4 : Q (zeroOn (insert k Y) n) ≤ Real.exp A * Q (zeroOn Y n) := by
        rw [zeroOn_insert]
        exact removal (α := α k) hQ0 (hA k) k _ fun m' hm' => hQ m' hm' k
      have e5 := pot_insert hβ hB Y n k
      have e6 := hθ Y n k hY hk hlink
      rw [prod_insert hk] at IH2
      have hw' : 0 ≤ ∏ y ∈ Y, w y (n y) := prod_nonneg fun _ _ => hw _ _
      have s1 : ‖W Y (lower n k)‖ ≤ P * Real.exp (pot β d Y n) * Q (zeroOn Y n) * Real.exp (α k (n k) - β k (n k)) := by
        refine IH1.trans ?_
        calc P * Real.exp (pot β d Y n - β k (n k)) * Q (zeroOn Y (lower n k))
            ≤ P * Real.exp (pot β d Y n - β k (n k)) * (Real.exp (α k (n k)) * Q (zeroOn Y n)) := by gcongr
          _ = P * Real.exp (pot β d Y n) * Q (zeroOn Y n) * Real.exp (α k (n k) - β k (n k)) := by
            rw [Real.exp_sub, Real.exp_sub]; ring
      have s2 : ‖W (insert k Y) n‖ ≤
          P * Real.exp (pot β d Y n) * Q (zeroOn Y n) * (w k (n k) * κ k (n k) * Real.exp (A + B)) := by
        refine IH2.trans ?_
        have hwk := hw k (n k)
        obtain ⟨t, ht⟩ : ∃ t, t = κ k (n k) * θ Y := ⟨_, rfl⟩
        have ht0 : 0 ≤ t := ht ▸ (hθ0 _).trans e6
        calc w k (n k) * (∏ y ∈ Y, w y (n y)) * θ (insert k Y) * Real.exp (pot β d (insert k Y) n) * Q (zeroOn (insert k Y) n)
            ≤ w k (n k) * (∏ y ∈ Y, w y (n y)) * t * Real.exp (pot β d Y n + B) * (Real.exp A * Q (zeroOn Y n)) := by
              have := hθ0 (insert k Y)
              have := hQ0 (zeroOn (insert k Y) n)
              rw [← ht] at e6
              gcongr
          _ = P * Real.exp (pot β d Y n) * Q (zeroOn Y n) * (w k (n k) * κ k (n k) * Real.exp (A + B)) := by
            rw [hPdef, ht, Real.exp_add, Real.exp_add]; ring
      have hR : 0 ≤ P * Real.exp (pot β d Y n) * Q (zeroOn Y n) := by positivity
      calc ‖W Y n‖ ≤ ‖W Y (lower n k)‖ + ‖W (insert k Y) n‖ := hrec Y n k hY hk hnk
        _ ≤ P * Real.exp (pot β d Y n) * Q (zeroOn Y n) *
            (Real.exp (α k (n k) - β k (n k)) + w k (n k) * κ k (n k) * Real.exp (A + B)) := by rw [mul_add]; exact add_le_add s1 s2
        _ ≤ P * Real.exp (pot β d Y n) * Q (zeroOn Y n) * 1 := by gcongr; exact hc k _ hnk
        _ = P * Real.exp (pot β d Y n) * Q (zeroOn Y n) := mul_one _

/-- **The ratios of the partition functions.** For the expectations themselves, `Q n = ‖Z ∅ n‖`: one step of one label changes the
modulus at most by the factor `exp (± α k i)`. The proof is an induction on the sum of the labels. -/
theorem ratio_step {d : J → J → ℕ} {Z : Finset J → (J → ℕ) → ℂ} {w α β : J → ℕ → ℝ} {A B : ℝ}
    (hw : ∀ k i, 0 ≤ w k i) (hβ : ∀ k i, 0 ≤ β k i)
    (hrec : ∀ Y n k, k ∉ Y → 1 ≤ n k → Z Y n = Z Y (lower n k) + Z (insert k Y) n)
    (hterm : ∀ Y n, (∀ k, k ∉ Y → 1 ≤ n k → ¬ Linked d Y n k (n k)) →
      ‖Z Y n‖ ≤ (∏ y ∈ Y, w y (n y)) * ‖Z ∅ (zeroOn Y n)‖)
    (hA : ∀ k n, ∑ i ∈ Icc 1 n, α k i ≤ A)
    (hB : ∀ (y : J) (n : J → ℕ), ∑ k ∈ univ.erase y, ∑ i ∈ Icc 1 (n k), (if d y k ≤ i then β k i else 0) ≤ B)
    (hc : ∀ k i, 1 ≤ i → Real.exp (α k i - β k i) + w k i * Real.exp (A + B) ≤ 1)
    (hc' : ∀ k i, 1 ≤ i → w k i * Real.exp (A + B) ≤ 1 - Real.exp (-α k i)) :
    ∀ (n : J → ℕ) (k : J), 1 ≤ n k →
      ‖Z ∅ (lower n k)‖ ≤ Real.exp (α k (n k)) * ‖Z ∅ n‖ ∧ ‖Z ∅ n‖ ≤ Real.exp (α k (n k)) * ‖Z ∅ (lower n k)‖ := by
  intro n
  induction h : (∑ l, n l) using Nat.strong_induction_on generalizing n with
  | _ N ih =>
    intro k hk
    have hlt : ∀ m : J → ℕ, m ≤ lower n k → ∑ l, m l < N := fun m hm => by
      have h1 : ∑ l, m l ≤ ∑ l, lower n k l := sum_le_sum fun l _ => hm l
      have h2 := sum_lower_lt (Y := (∅ : Finset J)) (n := n) (k := k) (by simp) hk
      rw [compl_empty] at h2
      omega
    have hz : zeroOn {k} n = Function.update (lower n k) k 0 := by
      ext l
      by_cases hl : l = k
      · subst hl; simp [zeroOn]
      · simp [zeroOn, hl, lower_of_ne n hl]
    have hz' : zeroOn {k} n ≤ lower n k := by
      rw [hz]; intro l
      by_cases hl : l = k
      · subst hl; simp
      · rw [Function.update_of_ne hl]
    have step : ∀ m ≤ lower n k, ∀ l, 1 ≤ m l → ‖Z ∅ (lower m l)‖ ≤ Real.exp (α l (m l)) * ‖Z ∅ m‖ :=
      fun m hm l hl => (ih _ (hlt m hm) m rfl l hl).1
    have h1 := cluster_bound (d := d) (W := Z) (Q := fun m => ‖Z ∅ m‖) (w := w) (κ := fun _ _ => 1) (α := α) (β := β)
      (θ := fun _ => 1) (A := A) (B := B) (Y₀ := {k}) (fun _ => norm_nonneg _) hw hβ (fun _ => zero_le_one)
      (fun Y n k _ hk hn => by rw [hrec Y n k hk hn]; exact norm_add_le _ _)
      (fun Y n _ ht => by simpa using hterm Y n ht) (fun _ _ _ _ _ _ => by simp) hA hB
      (fun k i hi => by simpa using hc k i hi) {k} n (Subset.refl _) fun m hm => step m (hm.trans hz')
    simp only [prod_singleton, mul_one] at h1
    have h2 : pot β d {k} n ≤ B := by
      refine le_trans ?_ (hB k n)
      unfold pot
      have h3 : ({k} : Finset J)ᶜ = univ.erase k := by ext l; simp
      rw [h3]
      refine sum_le_sum fun l _ => sum_le_sum fun i _ => ?_
      by_cases h4 : Linked d {k} n l i
      · obtain ⟨y, hy, hyl⟩ := h4
        rw [mem_singleton] at hy; subst hy
        rw [ite_eq_left ⟨y, mem_singleton_self _, hyl⟩, ite_eq_left (hyl.trans (min_le_right _ _))]
      · rw [ite_eq_right h4]; split_ifs; exacts [hβ l i, le_rfl]
    have h3 : ‖Z ∅ (zeroOn {k} n)‖ ≤ Real.exp A * ‖Z ∅ (lower n k)‖ := by
      rw [hz]
      exact removal (Q := fun m => ‖Z ∅ m‖) (α := α k) (fun _ => norm_nonneg _) (hA k) k _ fun m' hm' => step m' hm' k
    set δ := w k (n k) * Real.exp (A + B) with hδ
    have h4 : ‖Z {k} n‖ ≤ δ * ‖Z ∅ (lower n k)‖ := by
      have hwk := hw k (n k)
      calc ‖Z {k} n‖ ≤ w k (n k) * Real.exp (pot β d {k} n) * ‖Z ∅ (zeroOn {k} n)‖ := h1
        _ ≤ w k (n k) * Real.exp B * (Real.exp A * ‖Z ∅ (lower n k)‖) := by gcongr
        _ = δ * ‖Z ∅ (lower n k)‖ := by rw [hδ, Real.exp_add]; ring
    have h5 : Z ∅ n = Z ∅ (lower n k) + Z {k} n := by
      have := hrec ∅ n k (by simp) hk
      simpa using this
    have h6 : δ ≤ 1 - Real.exp (-α k (n k)) := hc' k _ hk
    have h7 : (0 : ℝ) < Real.exp (α k (n k)) := Real.exp_pos _
    have h8 : Real.exp (α k (n k)) * Real.exp (-α k (n k)) = 1 := by rw [← Real.exp_add]; simp
    have hn0 := norm_nonneg (Z ∅ (lower n k))
    constructor
    · have h9 : ‖Z ∅ (lower n k)‖ ≤ ‖Z ∅ n‖ + δ * ‖Z ∅ (lower n k)‖ := by
        have : Z ∅ (lower n k) = Z ∅ n - Z {k} n := by rw [h5]; ring
        calc ‖Z ∅ (lower n k)‖ = ‖Z ∅ n - Z {k} n‖ := by rw [← this]
          _ ≤ ‖Z ∅ n‖ + ‖Z {k} n‖ := norm_sub_le _ _
          _ ≤ _ := by gcongr
      have h10 : Real.exp (-α k (n k)) * ‖Z ∅ (lower n k)‖ ≤ ‖Z ∅ n‖ := by nlinarith
      calc ‖Z ∅ (lower n k)‖ = Real.exp (α k (n k)) * (Real.exp (-α k (n k)) * ‖Z ∅ (lower n k)‖) := by
            rw [← mul_assoc, h8, one_mul]
        _ ≤ Real.exp (α k (n k)) * ‖Z ∅ n‖ := by gcongr
    · have h9 : ‖Z ∅ n‖ ≤ (1 + δ) * ‖Z ∅ (lower n k)‖ := by
        rw [h5]
        calc ‖Z ∅ (lower n k) + Z {k} n‖ ≤ ‖Z ∅ (lower n k)‖ + ‖Z {k} n‖ := norm_add_le _ _
          _ ≤ ‖Z ∅ (lower n k)‖ + δ * ‖Z ∅ (lower n k)‖ := by gcongr
          _ = _ := by ring
      have h10 : 1 + δ ≤ Real.exp (α k (n k)) := by
        have h11 : 0 < Real.exp (-α k (n k)) := Real.exp_pos _
        nlinarith [sq_nonneg (Real.exp (α k (n k)) - 1)]
      exact h9.trans (by gcongr)

/-- The cost of the labels between `n'` and `n`. -/
noncomputable def cost (α : J → ℕ → ℝ) (n' n : J → ℕ) : ℝ := ∑ k, ∑ i ∈ Ioc (n' k) (n k), α k i

/-- One step costs at most `exp (α k i)` in both directions, hence the steps from `n'` to `n` cost at most `exp (cost α n' n)`. -/
theorem ratio_of_step {Q : (J → ℕ) → ℝ} {α : J → ℕ → ℝ}
    (hQ : ∀ (n : J → ℕ) (k : J), 1 ≤ n k → Q (lower n k) ≤ Real.exp (α k (n k)) * Q n ∧ Q n ≤ Real.exp (α k (n k)) * Q (lower n k))
    {n' n : J → ℕ} (h : n' ≤ n) :
    Q n' ≤ Real.exp (cost α n' n) * Q n ∧ Q n ≤ Real.exp (cost α n' n) * Q n' := by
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
      obtain ⟨i1, i2⟩ := ih _ hlt hle rfl
      obtain ⟨j1, j2⟩ := hQ n k (by omega)
      have hcost : cost α n' n = cost α n' (lower n k) + α k (n k) := by
        unfold cost
        rw [← add_sum_erase _ _ (mem_univ k),
          ← add_sum_erase _ (fun l => ∑ i ∈ Ioc (n' l) (lower n k l), α l i) (mem_univ k)]
        have h1 : ∑ l ∈ univ.erase k, ∑ i ∈ Ioc (n' l) (lower n k l), α l i = ∑ l ∈ univ.erase k, ∑ i ∈ Ioc (n' l) (n l), α l i :=
          sum_congr rfl fun l hl => by rw [lower_of_ne n (ne_of_mem_erase hl)]
        obtain ⟨t, ht⟩ : ∃ t, n k = t + 1 := ⟨n k - 1, by omega⟩
        have h2 : ∑ i ∈ Ioc (n' k) (n k), α k i = ∑ i ∈ Ioc (n' k) (lower n k k), α k i + α k (n k) := by
          rw [lower_self, ht, Nat.add_sub_cancel, sum_Ioc_succ_top (by omega)]
        rw [h1, h2]; ring
      have p1 := Real.exp_pos (cost α n' (lower n k))
      have p2 := Real.exp_pos (α k (n k))
      rw [hcost, Real.exp_add]
      constructor
      · calc Q n' ≤ Real.exp (cost α n' (lower n k)) * Q (lower n k) := i1
          _ ≤ Real.exp (cost α n' (lower n k)) * (Real.exp (α k (n k)) * Q n) := by gcongr
          _ = _ := by ring
      · calc Q n ≤ Real.exp (α k (n k)) * Q (lower n k) := j2
          _ ≤ Real.exp (α k (n k)) * (Real.exp (cost α n' (lower n k)) * Q n') := by gcongr
          _ = _ := by ring

end ClusterExpansion

end Part1

section Part2

/-!
## The induction with explicit constants

If the numbers `w k i` are small in the sense that for every square `y` the sum of `w k i` over all `k` and `i ≥ d y k` is at most
`1/32`, then the conditions of the induction hold with `α k i = 4 w k i` and `β k i = 8 w k i`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace ClusterExpansion

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The condition of smallness: for every `y` the sum of `v k i` over all pairs `(k, i)` with `d y k ≤ i ≤ N` is at most `1/32`. -/
def Small (d : J → J → ℕ) (v : J → ℕ → ℝ) : Prop :=
  ∀ (y : J) (N : ℕ), ∑ k, ∑ i ∈ Icc 1 N, (if d y k ≤ i then v k i else 0) ≤ 1 / 32

/-- For weights that do not depend on the square the condition follows from `∑ i, b i * w i ≤ 1/32`, where `b i` bounds the number of
squares at distance at most `i`. -/
lemma small_of_uniform {d : J → J → ℕ} {w b : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hball : ∀ (y : J) (i : ℕ), ((univ.filter fun k => d y k ≤ i).card : ℝ) ≤ b i)
    (hs : ∀ N, ∑ i ∈ Icc 1 N, b i * w i ≤ 1 / 32) : Small d fun _ i => w i := by
  intro y N
  rw [sum_comm]
  calc ∑ i ∈ Icc 1 N, ∑ k, (if d y k ≤ i then w i else 0) = ∑ i ∈ Icc 1 N, ((univ.filter fun k => d y k ≤ i).card : ℝ) * w i := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Icc 1 N, b i * w i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hball y i) (hw i)
    _ ≤ 1 / 32 := hs N

lemma exp_three_eighths : Real.exp (1 / 8 + 1 / 4) ≤ 2 := by
  have h1 := Real.add_one_le_exp (-(1 / 8 + 1 / 4 : ℝ))
  have h2 : Real.exp (1 / 8 + 1 / 4) * Real.exp (-(1 / 8 + 1 / 4)) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (1 / 8 + 1 / 4 : ℝ)
  nlinarith

lemma exp_neg_four_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 32) : Real.exp (-(4 * x)) + x * 2 ≤ 1 := by
  have h2 := Real.add_one_le_exp (4 * x)
  have h3 : Real.exp (4 * x) * Real.exp (-(4 * x)) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-(4 * x))
  -- `exp (-4x) ≤ 1/(1 + 4x) ≤ 1 - 2x`
  by_contra hcon
  push Not at hcon
  have h5 : (1 - 2 * x) * (4 * x + 1) < 1 := by
    have h6 : 1 - 2 * x < Real.exp (-(4 * x)) := by linarith
    calc (1 - 2 * x) * (4 * x + 1) < Real.exp (-(4 * x)) * (4 * x + 1) := by
          apply mul_lt_mul_of_pos_right h6; linarith
      _ ≤ Real.exp (-(4 * x)) * Real.exp (4 * x) := by gcongr
      _ = 1 := by rw [mul_comm]; exact h3
  nlinarith

section SmallWeights

variable {d : J → J → ℕ} {v : J → ℕ → ℝ}

/-- The weights of one square. -/
lemma Small.sum_le (hs : Small d v) (hd0 : ∀ y, d y y = 0) (hv : ∀ k i, 0 ≤ v k i) (y : J) (N : ℕ) : ∑ i ∈ Icc 1 N, v y i ≤ 1 / 32 := by
  refine le_trans ?_ (hs y N)
  have h1 : ∑ i ∈ Icc 1 N, v y i = ∑ i ∈ Icc 1 N, (if d y y ≤ i then v y i else 0) :=
    sum_congr rfl fun i _ => by rw [hd0, ite_eq_left (Nat.zero_le i)]
  rw [h1]
  exact single_le_sum (f := fun k => ∑ i ∈ Icc 1 N, (if d y k ≤ i then v k i else 0))
    (fun k _ => sum_nonneg fun i _ => by split_ifs; exacts [hv k i, le_rfl]) (mem_univ y)

lemma Small.single_le (hs : Small d v) (hd0 : ∀ y, d y y = 0) (hv : ∀ k i, 0 ≤ v k i) (y : J) {i : ℕ} (hi : 1 ≤ i) : v y i ≤ 1 / 32 :=
  (single_le_sum (f := v y) (fun i _ => hv y i) (mem_Icc.2 ⟨hi, le_rfl⟩)).trans (hs.sum_le hd0 hv y i)

/-- The sum over all pairs `(k, i)` that can be linked to one square. -/
lemma Small.pair_sum_le (hs : Small d v) (hv : ∀ k i, 0 ≤ v k i) (y : J) (n : J → ℕ) :
    ∑ k ∈ univ.erase y, ∑ i ∈ Icc 1 (n k), (if d y k ≤ i then 8 * v k i else 0) ≤ 1 / 4 := by
  have h0 : ∀ k i, (0 : ℝ) ≤ if d y k ≤ i then v k i else 0 := fun k i => by split_ifs; exacts [hv k i, le_rfl]
  have hN : ∀ k, n k ≤ ∑ l, n l := fun k => single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ k)
  calc ∑ k ∈ univ.erase y, ∑ i ∈ Icc 1 (n k), (if d y k ≤ i then 8 * v k i else 0)
      = 8 * ∑ k ∈ univ.erase y, ∑ i ∈ Icc 1 (n k), (if d y k ≤ i then v k i else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by split_ifs <;> simp
    _ ≤ 8 * ∑ k, ∑ i ∈ Icc 1 (∑ l, n l), (if d y k ≤ i then v k i else 0) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (hN k)) fun i _ _ => h0 k i).trans
          (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun k _ _ => sum_nonneg fun i _ => h0 k i)
    _ ≤ 8 * (1 / 32) := by gcongr; exact hs y _
    _ = 1 / 4 := by norm_num

/-- **The ratios of the partition functions, with constants**, Eq. (B.11). Let `Z` satisfy the recursion, and let the terminal states be bounded by the products of the
`w y (n y)`. If the weights are small, then the partition functions `Z ∅ n'` and `Z ∅ n`, `n' ≤ n`, differ at most by the factor
`exp (4 ∑ k, ∑ i ∈ (n' k, n k], w k i)`, in both directions. -/
theorem ratio_of_small {Z : Finset J → (J → ℕ) → ℂ} {w : J → ℕ → ℝ} (hd0 : ∀ y, d y y = 0) (hw : ∀ k i, 0 ≤ w k i) (hs : Small d w)
    (hrec : ∀ Y n k, k ∉ Y → 1 ≤ n k → Z Y n = Z Y (lower n k) + Z (insert k Y) n)
    (hterm : ∀ Y n, (∀ k, k ∉ Y → 1 ≤ n k → ¬ Linked d Y n k (n k)) →
      ‖Z Y n‖ ≤ (∏ y ∈ Y, w y (n y)) * ‖Z ∅ (zeroOn Y n)‖) :
    (∀ (n : J → ℕ) (k : J), 1 ≤ n k → ‖Z ∅ (lower n k)‖ ≤ Real.exp (4 * w k (n k)) * ‖Z ∅ n‖ ∧
      ‖Z ∅ n‖ ≤ Real.exp (4 * w k (n k)) * ‖Z ∅ (lower n k)‖) ∧
    ∀ n' n : J → ℕ, n' ≤ n → ‖Z ∅ n'‖ ≤ Real.exp (cost (fun k i => 4 * w k i) n' n) * ‖Z ∅ n‖ ∧
      ‖Z ∅ n‖ ≤ Real.exp (cost (fun k i => 4 * w k i) n' n) * ‖Z ∅ n'‖ := by
  have h8 : ∀ k i, 0 ≤ 8 * w k i := fun k i => by have := hw k i; positivity
  have h2 : ∀ k i, 1 ≤ i → w k i * Real.exp (1 / 8 + 1 / 4) ≤ w k i * 2 ∧ Real.exp (-(4 * w k i)) + w k i * 2 ≤ 1 := fun k i hi =>
    ⟨mul_le_mul_of_nonneg_left exp_three_eighths (hw k i), exp_neg_four_mul (hw k i) (hs.single_le hd0 hw k hi)⟩
  have hstep : ∀ (n : J → ℕ) (k : J), 1 ≤ n k → ‖Z ∅ (lower n k)‖ ≤ Real.exp (4 * w k (n k)) * ‖Z ∅ n‖ ∧
      ‖Z ∅ n‖ ≤ Real.exp (4 * w k (n k)) * ‖Z ∅ (lower n k)‖ :=
    ratio_step (d := d) (Z := Z) (w := w) (α := fun k i => 4 * w k i) (β := fun k i => 8 * w k i) (A := 1 / 8) (B := 1 / 4)
      hw h8 hrec hterm
      (fun k N => by rw [← mul_sum]; linarith [hs.sum_le hd0 hw k N])
      (hs.pair_sum_le hw)
      (fun k i hi => by
        obtain ⟨a1, a2⟩ := h2 k i hi
        have h4 : 4 * w k i - 8 * w k i = -(4 * w k i) := by ring
        rw [h4]; linarith)
      (fun k i hi => by
        obtain ⟨a1, a2⟩ := h2 k i hi
        linarith)
  exact ⟨hstep, fun n' n h => ratio_of_step (Q := fun m => ‖Z ∅ m‖) (α := fun k i => 4 * w k i) hstep h⟩

/-- **The bound of a state, with constants**, Eq. (B.12). `W` satisfies the recursion for the states whose set contains `Y₀`; its terminal states carry the
weight `θ Y`, and a linked square `k` with the label `i` changes `θ` at most by the factor `κ k i`. If the numbers `w k i * κ k i`
are small and the steps of `Q` cost at most `exp (4 w k i κ k i)`, then `W` is bounded in every state. -/
theorem cluster_bound_of_small {W : Finset J → (J → ℕ) → ℂ} {Q : (J → ℕ) → ℝ} {w κ : J → ℕ → ℝ} {θ : Finset J → ℝ} {Y₀ : Finset J}
    (hd0 : ∀ y, d y y = 0) (hQ0 : ∀ m, 0 ≤ Q m) (hw : ∀ k i, 0 ≤ w k i) (hκ : ∀ k i, 0 ≤ κ k i) (hθ0 : ∀ Y, 0 ≤ θ Y)
    (hs : Small d fun k i => w k i * κ k i)
    (hrec : ∀ Y n k, Y₀ ⊆ Y → k ∉ Y → 1 ≤ n k → ‖W Y n‖ ≤ ‖W Y (lower n k)‖ + ‖W (insert k Y) n‖)
    (hterm : ∀ Y n, Y₀ ⊆ Y → (∀ k, k ∉ Y → 1 ≤ n k → ¬ Linked d Y n k (n k)) →
      ‖W Y n‖ ≤ (∏ y ∈ Y, w y (n y)) * θ Y * Q (zeroOn Y n))
    (hθ : ∀ Y (n : J → ℕ) k, Y₀ ⊆ Y → k ∉ Y → Linked d Y n k (n k) → θ (insert k Y) ≤ κ k (n k) * θ Y)
    (hQ : ∀ (m : J → ℕ) (k : J), 1 ≤ m k → Q (lower m k) ≤ Real.exp (4 * (w k (m k) * κ k (m k))) * Q m)
    (Y : Finset J) (n : J → ℕ) (hY : Y₀ ⊆ Y) :
    ‖W Y n‖ ≤ (∏ y ∈ Y, w y (n y)) * θ Y * Real.exp (Y.card / 4) * Q (zeroOn Y n) := by
  have hwκ : ∀ k i, 0 ≤ w k i * κ k i := fun k i => mul_nonneg (hw k i) (hκ k i)
  have h8 : ∀ k i, 0 ≤ 8 * (w k i * κ k i) := fun k i => by have := hwκ k i; positivity
  have hB : ∀ (y : J) (n : J → ℕ), ∑ k ∈ univ.erase y, ∑ i ∈ Icc 1 (n k),
      (if d y k ≤ i then 8 * (w k i * κ k i) else 0) ≤ 1 / 4 := hs.pair_sum_le hwκ
  have h1 := cluster_bound (d := d) (W := W) (Q := Q) (w := w) (κ := κ) (α := fun k i => 4 * (w k i * κ k i))
    (β := fun k i => 8 * (w k i * κ k i)) (θ := θ) (A := 1 / 8) (B := 1 / 4) (Y₀ := Y₀) hQ0 hw h8 hθ0 hrec hterm hθ
    (fun k N => by rw [← mul_sum]; linarith [hs.sum_le hd0 hwκ k N]) hB
    (fun k i hi => by
      have h1 := hs.single_le hd0 hwκ k hi
      have h2 := exp_neg_four_mul (hwκ k i) h1
      have h3 : w k i * κ k i * Real.exp (1 / 8 + 1 / 4) ≤ w k i * κ k i * 2 := mul_le_mul_of_nonneg_left exp_three_eighths (hwκ k i)
      have h4 : 4 * (w k i * κ k i) - 8 * (w k i * κ k i) = -(4 * (w k i * κ k i)) := by ring
      rw [h4]; linarith)
    Y n hY fun m _ k hk => hQ m k hk
  -- the sum over the linked pairs is at most `1/4` for every square of `Y`
  have hpot : ∀ Y : Finset J, pot (fun k i => 8 * (w k i * κ k i)) d Y n ≤ Y.card / 4 := by
    intro Y
    induction Y using Finset.induction_on with
    | empty =>
      have h0 : ∀ k i, ¬ Linked d (∅ : Finset J) n k i := fun k i h => by obtain ⟨y, hy, _⟩ := h; simp at hy
      simp [pot, h0]
    | insert k Y hk ih =>
      have h2 := pot_insert h8 hB Y n k
      rw [card_insert_of_notMem hk]
      push_cast
      linarith
  refine h1.trans ?_
  have hP : 0 ≤ (∏ y ∈ Y, w y (n y)) * θ Y := mul_nonneg (prod_nonneg fun _ _ => hw _ _) (hθ0 Y)
  have hQY := hQ0 (zeroOn Y n)
  have := hpot Y
  gcongr

end SmallWeights

end ClusterExpansion

end Part2
