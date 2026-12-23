import CriticalDroplets.OscillatorOperator
import CriticalDroplets.CompactSpectrum

/-!
# The trace formula: `Z_T` is the sum of `exp (-T E)` over the eigenvalues of the cubic oscillator

`H = -d²/du² + i (u³ + l u)` on a line `u = x + p` with `Im p < 0`, as a differential operator; `Z_T(l)` is the limit of the integrals over closed paths, Eq. (3.10).

* `RootFn`, `rootSpace`, `algMult`: root functions are square integrable solutions of `(H - E)^m ψ = 0`; the algebraic multiplicity of `E` is the dimension of the space that they form. `algMult_pos`, `algMult_one`, `multiplicities`: it is finite, positive exactly for the
  eigenvalues, and one exactly for the simple eigenvalues.
* `heatOp_root`, `RootFn.mem_gen`: root functions of `H` for `E` are generalized eigenvectors of `exp (-t H)` for `exp (-t E)`.
* `exists_generator`: on a generalized eigenspace of `exp (-τ H)`, which has finite dimension, the difference quotients `(f - exp (-t H) f)/t` converge to a linear map. `exists_root_version`, `finrank_root`: its generalized eigenvectors are the root functions of `H`.
* `exists_levels_equiv`: the eigenvalues of `exp (-τ H)` are the numbers `exp (-τ E)`, with the multiplicities that the `E` have for `H`.
* `trace_formula`: **Eq. (3.9)**, `Z_T = ∑ exp (-T E)` over all eigenvalues with their algebraic multiplicities, and the printed bound of the sum of the moduli. `trace_bound_line`: this bound for every oscillator that bounds the potential.
-/

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate ContDiff

namespace KernelOp

open CompactSpec

/-! ### Root functions of the differential operator -/

section Root

variable {V : ℝ → ℂ} {w C₀ L : ℝ} {E : ℂ}

/-- **Root functions** of the order at most `m`: square integrable functions with `(H - E)^m ψ = 0`, where also `(H - E) ψ`, `(H - E)² ψ`, … are square integrable. -/
def RootFn (V : ℝ → ℂ) (E : ℂ) : ℕ → (ℝ → ℂ) → Prop
  | 0, ψ => ψ = 0
  | m + 1, ψ => ∃ r, RootFn V E m r ∧ Solves V E r ψ

lemma solves_zero (V : ℝ → ℂ) (E : ℂ) : Solves V E 0 0 :=
  ⟨by simp, fun _ => 0, fun x => hasDerivAt_const x (0 : ℂ), fun x => (hasDerivAt_const x (0 : ℂ)).congr_deriv (by simp)⟩

lemma Solves.add {r r' ψ φ : ℝ → ℂ} (h1 : Solves V E r ψ) (h2 : Solves V E r' φ) : Solves V E (r + r') (ψ + φ) := by
  have m1 : MemLp ψ 2 volume := (memLp_two_iff_integrable_sq_norm h1.continuous.aestronglyMeasurable).2 h1.sq
  have m2 : MemLp φ 2 volume := (memLp_two_iff_integrable_sq_norm h2.continuous.aestronglyMeasurable).2 h2.sq
  obtain ⟨ψ1, a1, a2⟩ := h1.ode
  obtain ⟨φ1, b1, b2⟩ := h2.ode
  refine ⟨(memLp_two_iff_integrable_sq_norm (h1.continuous.add h2.continuous).aestronglyMeasurable).1 (m1.add m2), ψ1 + φ1, fun x => (a1 x).add (b1 x), fun x => ((a2 x).add (b2 x)).congr_deriv ?_⟩
  simp only [Pi.add_apply]; ring

lemma Solves.smul {r ψ : ℝ → ℂ} (h1 : Solves V E r ψ) (c : ℂ) : Solves V E (c • r) (c • ψ) := by
  obtain ⟨ψ1, a1, a2⟩ := h1.ode
  refine ⟨(h1.sq.const_mul (‖c‖ ^ 2)).congr (Eventually.of_forall fun x => ?_), c • ψ1, fun x => (a1 x).const_smul c, fun x => ((a2 x).const_smul c).congr_deriv ?_⟩
  · beta_reduce; rw [Pi.smul_apply, norm_smul, mul_pow]
  · simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma RootFn.succ : ∀ {m : ℕ} {ψ : ℝ → ℂ}, RootFn V E m ψ → RootFn V E (m + 1) ψ := by
  intro m
  induction m with
  | zero => intro ψ h; obtain rfl : ψ = 0 := h; exact ⟨0, rfl, solves_zero V E⟩
  | succ m ih => intro ψ h; obtain ⟨r, h1, h2⟩ := h; exact ⟨r, ih h1, h2⟩

lemma RootFn.mono {m n : ℕ} (hmn : m ≤ n) {ψ : ℝ → ℂ} (h : RootFn V E m ψ) : RootFn V E n ψ := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ

lemma RootFn.add : ∀ {m : ℕ} {ψ φ : ℝ → ℂ}, RootFn V E m ψ → RootFn V E m φ → RootFn V E m (ψ + φ) := by
  intro m
  induction m with
  | zero => intro ψ φ h h'; obtain rfl : ψ = 0 := h; obtain rfl : φ = 0 := h'; exact add_zero 0
  | succ m ih => intro ψ φ h h'; obtain ⟨r, h1, h2⟩ := h; obtain ⟨r', h3, h4⟩ := h'; exact ⟨r + r', ih h1 h3, h2.add h4⟩

lemma RootFn.smul (c : ℂ) : ∀ {m : ℕ} {ψ : ℝ → ℂ}, RootFn V E m ψ → RootFn V E m (c • ψ) := by
  intro m
  induction m with
  | zero => intro ψ h; obtain rfl : ψ = 0 := h; exact smul_zero c
  | succ m ih => intro ψ h; obtain ⟨r, h1, h2⟩ := h; exact ⟨c • r, ih h1, h2.smul c⟩

/-- **The root space** of `E`: all root functions. -/
def rootSpace (V : ℝ → ℂ) (E : ℂ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {ψ | ∃ m, RootFn V E m ψ}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro ψ φ ⟨m, h1⟩ ⟨n, h2⟩
    exact ⟨max m n, (h1.mono (le_max_left _ _)).add (h2.mono (le_max_right _ _))⟩
  smul_mem' := by
    rintro c ψ ⟨m, h1⟩
    exact ⟨m, h1.smul c⟩

/-- **The algebraic multiplicity** of the eigenvalue `E` of `H`: the dimension of the root space. It is zero if `E` is not an eigenvalue. -/
noncomputable def algMult (V : ℝ → ℂ) (E : ℂ) : ℕ := Module.finrank ℂ (rootSpace V E)

/-- Root functions are smooth and decay exponentially. -/
lemma RootFn.nice (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) : ∀ {m : ℕ} {ψ : ℝ → ℂ}, RootFn V E m ψ → Small ψ ∧ ∀ n, Nic n ψ := by
  intro m
  induction m with
  | zero => intro ψ h0; obtain rfl : ψ = 0 := h0; exact ⟨small_zero, fun n => Nic.zero n⟩
  | succ m ih =>
    intro ψ h0
    obtain ⟨r, h1, h2⟩ := h0
    obtain ⟨k1, k2⟩ := ih h1
    exact ⟨(h2.nice h hV k1 k2).1, (h2.nice h hV k1 k2).2.1⟩

/-- The chain that belongs to a root function. -/
lemma RootFn.chain : ∀ {m : ℕ} {ψ : ℝ → ℂ}, RootFn V E m ψ → ∃ r : ℕ → ℝ → ℂ, r 0 = ψ ∧ (∀ j, Solves V E (r (j + 1)) (r j)) ∧ (∀ j, m ≤ j → r j = 0) ∧ ∀ j, RootFn V E m (r j) := by
  intro m
  induction m with
  | zero => intro ψ h; obtain rfl : ψ = 0 := h; exact ⟨fun _ => 0, rfl, fun j => solves_zero V E, fun j _ => rfl, fun j => rfl⟩
  | succ m ih =>
    intro ψ h
    have h' := h
    obtain ⟨r₀, h1, h2⟩ := h
    obtain ⟨r, a1, a2, a3, a4⟩ := ih h1
    refine ⟨fun j => Nat.casesOn j ψ r, rfl, fun j => ?_, fun j hj => ?_, fun j => ?_⟩
    · cases j with
      | zero => change Solves V E (r 0) ψ; rw [a1]; exact h2
      | succ j => exact a2 j
    · cases j with
      | zero => omega
      | succ j => exact a3 j (by omega)
    · cases j with
      | zero => exact h'
      | succ j => exact (a4 j).succ

end Root

section Steps

/-- The vectors that belong to `n` steps `1 - ε H` on a chain `H u_j = E u_j + u_(j+1)`; `a = 1 - ε E`, `b = ε`. -/
noncomputable def stp (u : ℕ → L2R) (a b : ℂ) : ℕ → ℕ → L2R
  | 0, j => u j
  | n + 1, j => a • stp u a b n j - b • stp u a b n (j + 1)

variable {u : ℕ → L2R} {a b : ℂ}

lemma stp_error {X : L2R →L[ℂ] L2R} {δ : ℝ} (hX : ∀ j, ‖X (u j) - (a • u j - b • u (j + 1))‖ ≤ δ) (n : ℕ) : ∀ j, ‖X (stp u a b n j) - stp u a b (n + 1) j‖ ≤ (‖a‖ + ‖b‖) ^ n * δ := by
  induction n with
  | zero => intro j; rw [pow_zero, one_mul]; exact hX j
  | succ n ih =>
    intro j
    have e1 : X (stp u a b (n + 1) j) - stp u a b (n + 1 + 1) j = a • (X (stp u a b n j) - stp u a b (n + 1) j) - b • (X (stp u a b n (j + 1)) - stp u a b (n + 1) (j + 1)) := by
      have e2 : stp u a b (n + 1 + 1) j = a • stp u a b (n + 1) j - b • stp u a b (n + 1) (j + 1) := rfl
      have e3 : X (stp u a b (n + 1) j) = a • X (stp u a b n j) - b • X (stp u a b n (j + 1)) := by
        change X (a • stp u a b n j - b • stp u a b n (j + 1)) = _
        rw [map_sub, map_smul, map_smul]
      rw [e2, e3]; module
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    calc ‖a‖ * ‖X (stp u a b n j) - stp u a b (n + 1) j‖ + ‖b‖ * ‖X (stp u a b n (j + 1)) - stp u a b (n + 1) (j + 1)‖ ≤ ‖a‖ * ((‖a‖ + ‖b‖) ^ n * δ) + ‖b‖ * ((‖a‖ + ‖b‖) ^ n * δ) := by
          gcongr
          · exact ih j
          · exact ih (j + 1)
      _ = _ := by rw [pow_succ]; ring

lemma stp_mem {S : Submodule ℂ L2R} {j₀ : ℕ} (hS : ∀ j, j₀ ≤ j → u j ∈ S) (n : ℕ) : ∀ j, j₀ ≤ j → stp u a b n j ∈ S := by
  induction n with
  | zero => exact hS
  | succ n ih => intro j hj; exact S.sub_mem (S.smul_mem _ (ih j hj)) (S.smul_mem _ (ih (j + 1) (by omega)))

lemma stp_sub_mem {S : Submodule ℂ L2R} {j : ℕ} (hS : ∀ i, j + 1 ≤ i → u i ∈ S) (n : ℕ) : stp u a b n j - a ^ n • u j ∈ S := by
  induction n with
  | zero => rw [pow_zero, one_smul]; change u j - u j ∈ S; rw [sub_self]; exact S.zero_mem
  | succ n ih =>
    have e1 : stp u a b (n + 1) j - a ^ (n + 1) • u j = a • (stp u a b n j - a ^ n • u j) - b • stp u a b n (j + 1) := by
      change a • stp u a b n j - b • stp u a b n (j + 1) - _ = _
      rw [pow_succ']; module
    rw [e1]
    exact S.sub_mem (S.smul_mem _ ih) (S.smul_mem _ (stp_mem hS n (j + 1) le_rfl))

end Steps

section RootSpace

variable {V : ℝ → ℂ} {w C₀ L : ℝ} {E : ℂ}

/-- One step on a chain, with one constant for all members. -/
lemma chain_step (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {r : ℕ → ℝ → ℂ} (hn : ∀ j n, Nic n (r j)) (hH : ∀ j x, Hop V (r j) x = E * r j x + r (j + 1) x) {m : ℕ} (hm : ∀ j, m ≤ j → r j = 0) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j (ε : ℝ), 0 < ε → ε ≤ T → ‖B h ε (vec (hn j 4)) - ((1 - ε * E) • vec (hn j 4) - (ε : ℂ) • vec (hn (j + 1) 4))‖ ≤ C * ε ^ 2 := by
  choose C hC h1 using fun j => norm_one_step h hV hT (hn j)
  have hz : ∀ j, m ≤ j → vec (hn j 4) = 0 := fun j hj => by
    refine Lp.ext ?_
    filter_upwards [vec_ae (hn j 4), Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x e1 e2
    rw [e1, e2, hm j hj]
  have hHv : ∀ j, vec (nic_Hop hV (hn j 2)) = E • vec (hn j 4) + vec (hn (j + 1) 4) := fun j => by
    refine Lp.ext ?_
    filter_upwards [vec_ae (nic_Hop hV (hn j 2)), vec_ae (hn j 4), vec_ae (hn (j + 1) 4), Lp.coeFn_add (E • vec (hn j 4)) (vec (hn (j + 1) 4)), Lp.coeFn_smul E (vec (hn j 4))] with x g1 g2 g3 g4 g5
    rw [g1, g4, Pi.add_apply, g5, Pi.smul_apply, g2, g3, hH j x, smul_eq_mul]
  refine ⟨∑ i ∈ Finset.range m, C i, Finset.sum_nonneg fun i _ => hC i, fun j ε hε hεT => ?_⟩
  rcases Nat.lt_or_ge j m with hj | hj
  · have h2 := h1 j ε hε hεT
    rw [hHv] at h2
    have h3 : (1 - (ε : ℂ) * E) • vec (hn j 4) - (ε : ℂ) • vec (hn (j + 1) 4) = vec (hn j 4) - (ε : ℂ) • (E • vec (hn j 4) + vec (hn (j + 1) 4)) := by module
    rw [h3]
    exact h2.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_range.2 hj)) (sq_nonneg ε))
  · rw [hz j hj, hz (j + 1) (by omega), map_zero, smul_zero, smul_zero, sub_zero, sub_zero, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => hC i) (sq_nonneg ε)

/-- **The operator on a chain.** `exp (-t H) u_j - e^(-tE) u_j` is a combination of `u_(j+1), u_(j+2), …`. -/
theorem heatOp_root (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {r : ℕ → ℝ → ℂ} (hn : ∀ j n, Nic n (r j)) (hH : ∀ j x, Hop V (r j) x = E * r j x + r (j + 1) x) {m : ℕ} (hm : ∀ j, m ≤ j → r j = 0) {t : ℝ} (ht : 0 < t)
    (S : Submodule ℂ L2R) [FiniteDimensional ℂ S] {j : ℕ} (hS : ∀ i, j + 1 ≤ i → vec (hn i 4) ∈ S) : heatOp h t (vec (hn j 4)) - Complex.exp (-(t * E)) • vec (hn j 4) ∈ S := by
  obtain ⟨C, hC, h1⟩ := chain_step h hV hn hH hm ht
  set u : ℕ → L2R := fun j => vec (hn j 4) with hu
  have hC₀ := h.hC₀
  set c : ℝ := Real.exp (t * (‖E‖ + 1)) with hc
  -- many steps
  have h2 : ∀ k : ℕ, ‖dya h t k (u j) - stp u (1 - (t / 2 ^ k : ℝ) * E) (t / 2 ^ k : ℝ) (2 ^ k) j‖ ≤ (Real.exp (t * C₀) * (c * C) * t) * (t / 2 ^ k) := fun k => by
    set ε : ℝ := t / 2 ^ k with hε
    have hε0 : 0 < ε := by positivity
    have hεt : ε ≤ t := div_le_self ht.le (one_le_pow₀ (by norm_num))
    have hNε : (2 : ℝ) ^ k * ε = t := by rw [hε]; field_simp
    have hab : ‖(1 : ℂ) - (ε : ℂ) * E‖ + ‖(ε : ℂ)‖ ≤ Real.exp (ε * (‖E‖ + 1)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      have e1 : ‖(1 : ℂ) - (ε : ℂ) * E‖ ≤ 1 + ε * ‖E‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      have e2 := Real.add_one_le_exp (ε * (‖E‖ + 1))
      linarith
    have h3 := iterated_steps (X := B h ε) (v := fun n => stp u (1 - (ε : ℂ) * E) ε n j) (N := 2 ^ k) (b := Real.exp (t * C₀)) (δ := c * (C * ε ^ 2)) (fun i hi => dya_pow_bound h ht k i hi) fun n hn' => by
      refine (stp_error (fun i => h1 i ε hε0 hεt) n j).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (‖(1 : ℂ) - (ε : ℂ) * E‖ + ‖(ε : ℂ)‖) ^ n ≤ Real.exp (ε * (‖E‖ + 1)) ^ n := pow_le_pow_left₀ (by positivity) hab n
        _ = Real.exp (n * ε * (‖E‖ + 1)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ c := by
            refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by positivity))
            have e3 : (n : ℝ) ≤ 2 ^ k := by exact_mod_cast hn'.le
            calc (n : ℝ) * ε ≤ 2 ^ k * ε := by gcongr
              _ = t := hNε
    refine h3.trans (le_of_eq ?_)
    calc ((2 ^ k : ℕ) : ℝ) * (Real.exp (t * C₀) * (c * (C * ε ^ 2))) = Real.exp (t * C₀) * (c * C) * (2 ^ k * ε) * ε := by push_cast; ring
      _ = _ := by rw [hNε]
  have h3 : Tendsto (fun k => dya h t k (u j)) atTop (𝓝 (heatOp h t (u j))) := by
    have h4 : Continuous fun K : L2R →L[ℂ] L2R => K (u j) := (ContinuousLinearMap.apply ℂ L2R (u j)).continuous
    exact (h4.tendsto _).comp (tendsto_dya h ht)
  have h4 : Tendsto (fun k : ℕ => stp u (1 - (t / 2 ^ k : ℝ) * E) (t / 2 ^ k : ℝ) (2 ^ k) j) atTop (𝓝 (heatOp h t (u j))) := by
    have h5 : Tendsto (fun k : ℕ => dya h t k (u j) - stp u (1 - (t / 2 ^ k : ℝ) * E) (t / 2 ^ k : ℝ) (2 ^ k) j) atTop (𝓝 0) := by
      have h6 := (tendsto_step_zero t).const_mul (Real.exp (t * C₀) * (c * C) * t)
      rw [mul_zero] at h6
      exact squeeze_zero_norm h2 h6
    have h6 := h3.sub h5
    rw [sub_zero] at h6
    exact h6.congr fun k => sub_sub_cancel _ _
  have h5 : Tendsto (fun k : ℕ => (1 - ((t / 2 ^ k : ℝ) : ℂ) * E) ^ 2 ^ k) atTop (𝓝 (Complex.exp (-(t * E)))) := by
    have h6 := (Complex.tendsto_one_add_div_pow_exp (-(t * E))).comp (tendsto_pow_atTop_atTop_of_one_lt (r := 2) (by norm_num))
    refine h6.congr fun k => ?_
    rw [Function.comp_apply]
    congr 1; push_cast; ring
  have h6 := h4.sub (h5.smul_const (u j))
  exact (Submodule.isClosed_of_finiteDimensional S).mem_of_tendsto h6 (Eventually.of_forall fun k => stp_sub_mem hS (2 ^ k))

/-- **Root functions belong to the generalized eigenspace of `exp (-t H)`.** -/
theorem RootFn.mem_gen (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {m : ℕ} {ψ : ℝ → ℂ} (hψ : RootFn V E m ψ) {t : ℝ} (ht : 0 < t) (hnψ : Nic 4 ψ) : vec hnψ ∈ gen (heatOp h t) (Complex.exp (-(t * E))) := by
  obtain ⟨r, a1, a2, a3, a4⟩ := hψ.chain
  have hn : ∀ j n, Nic n (r j) := fun j n => ((a4 j).nice h hV).2 n
  have hH : ∀ j x, Hop V (r j) x = E * r j x + r (j + 1) x := fun j => ((a2 j).nice h hV ((a4 (j + 1)).nice h hV).1 (hn (j + 1))).2.2
  set u : ℕ → L2R := fun j => vec (hn j 4) with hu
  have hz : ∀ j, m ≤ j → u j = 0 := fun j hj => by
    refine Lp.ext ?_
    filter_upwards [vec_ae (hn j 4), Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x e1 e2
    rw [e1, e2, a3 j hj]
  -- the spaces spanned by the end of the chain
  set S : ℕ → Submodule ℂ L2R := fun j => Submodule.span ℂ (u '' {i | j ≤ i ∧ i < m}) with hS
  have hSf : ∀ j, FiniteDimensional ℂ (S j) := fun j => by
    have h1 : {i | j ≤ i ∧ i < m}.Finite := (Set.finite_lt_nat m).subset fun i (hi : j ≤ i ∧ i < m) => hi.2
    exact FiniteDimensional.span_of_finite ℂ (h1.image u)
  have hSu : ∀ j i, j ≤ i → u i ∈ S j := fun j i hij => by
    rcases Nat.lt_or_ge i m with h1 | h1
    · exact Submodule.subset_span ⟨i, ⟨hij, h1⟩, rfl⟩
    · rw [hz i h1]; exact (S j).zero_mem
  have hstep : ∀ j, ∀ f ∈ S j, shf (heatOp h t) (Complex.exp (-(t * E))) f ∈ S (j + 1) := fun j f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have := hSf (j + 1)
      exact heatOp_root h hV hn hH a3 ht (S (j + 1)) fun i' hi' => hSu _ _ (by have := hi.1; omega)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have hpow : ∀ k j, ∀ f ∈ S j, (shf (heatOp h t) (Complex.exp (-(t * E))) ^ k) f ∈ S (j + k) := fun k => by
    induction k with
    | zero => intro j f hf; exact hf
    | succ k ih =>
      intro j f hf
      rw [pow_succ, mul_apply_eq_comp]
      have h1 := ih (j + 1) _ (hstep j f hf)
      rwa [show j + 1 + k = j + (k + 1) by ring] at h1
  have h0 : vec hnψ = u 0 := by
    refine Lp.ext ?_
    filter_upwards [vec_ae hnψ, vec_ae (hn 0 4)] with x e1 e2
    rw [e1, hu]; beta_reduce; rw [e2, a1]
  have h1 := hpow m 0 (u 0) (hSu 0 0 le_rfl)
  have h2 : S (0 + m) = ⊥ := by
    rw [hS]; beta_reduce
    have h3 : {i | 0 + m ≤ i ∧ i < m} = ∅ := by ext i; constructor <;> intro h <;> [exact absurd h.1 (by have := h.2; omega); exact h.elim]
    rw [h3, Set.image_empty, Submodule.span_empty]
  rw [h2, Submodule.mem_bot] at h1
  rw [h0]
  exact CompactSpec.mem_gen.2 ⟨m, h1⟩

end RootSpace

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate ContDiff

namespace CompactSpec

section Surj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : H →L[ℂ] H}

lemma gen_mapsTo {K' : H →L[ℂ] H} (hc : Commute K K') {z : ℂ} {f : H} (hf : f ∈ gen K z) : K' f ∈ gen K z := by
  have h1 : Commute (K : Module.End ℂ H) (K' : Module.End ℂ H) := by
    refine LinearMap.ext fun x => ?_
    exact congrArg (fun T : H →L[ℂ] H => T x) hc.eq
  exact Module.End.mapsTo_maxGenEigenspace_of_comm h1 z hf

/-- On a generalized eigenspace with `z ≠ 0` the operator is invertible. -/
lemma gen_surj {z : ℂ} (hz : z ≠ 0) [FiniteDimensional ℂ (gen K z)] {f : H} (hf : f ∈ gen K z) : ∃ f' : H, K f' = f := by
  have hm : ∀ f ∈ gen K z, (K : H →ₗ[ℂ] H) f ∈ gen K z := fun f hf => gen_mapsTo (Commute.refl K) hf
  have hinj : Function.Injective ((K : H →ₗ[ℂ] H).restrict hm) := (injective_iff_map_eq_zero _).2 fun f hf => by
    have h0 : K (f : H) = 0 := congrArg Subtype.val hf
    obtain ⟨k, hk⟩ := mem_gen.1 f.2
    have h1 : ∀ k : ℕ, (shf K z ^ k) (f : H) = (-z) ^ k • (f : H) := fun k => by
      induction k with
      | zero => rw [pow_zero, pow_zero, one_smul]; rfl
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, shf_apply, h0, zero_sub, pow_succ, mul_smul, neg_smul]
    rw [h1] at hk
    exact Subtype.ext ((smul_eq_zero.1 hk).resolve_left (pow_ne_zero _ (neg_ne_zero.2 hz)))
  obtain ⟨f', hf'⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨f, hf⟩
  exact ⟨f', congrArg Subtype.val hf'⟩

end Surj

end CompactSpec

namespace KernelOp

open CompactSpec

/-! ### The differential operator on a generalized eigenspace of `exp (-τ H)` -/

section Weak

lemma inner_tst {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (g : L2R) : inner ℂ (tst hφ hφc) g = ∫ x, φ x • g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [vec_ae (nic_of_compact 4 hφ hφc)] with x hx
  rw [tst, hx, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]

lemma eq_zero_of_tst {g : L2R} (h : ∀ (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ), inner ℂ (tst hφ hφc) g = 0) : g = 0 := by
  by_contra hg
  obtain ⟨φ, hφ, hφc, h1⟩ := exists_test hg
  exact h1 (by rw [← inner_tst hφ hφc]; exact h φ hφ hφc)

/-- In a space of finite dimension a sequence converges if sufficiently many of its scalar products converge. -/
lemma exists_limit {N : Submodule ℂ L2R} [FiniteDimensional ℂ N] {ι : Type*} (ℓ : ι → L2R) (hsep : ∀ g : N, (∀ i, inner ℂ (ℓ i) (g : L2R) = 0) → g = 0) {g : ℕ → N}
    (hg : ∀ i, ∃ c : ℂ, Tendsto (fun j => inner ℂ (ℓ i) (g j : L2R)) atTop (𝓝 c)) : ∃ g₀ : N, Tendsto g atTop (𝓝 g₀) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ι → Module.Dual ℂ N, ∀ i (g : N), Λ i g = inner ℂ (ℓ i) (g : L2R) := ⟨fun i => ((innerSL ℂ (ℓ i) : L2R →L[ℂ] ℂ) : L2R →ₗ[ℂ] ℂ).comp N.subtype, fun i g => rfl⟩
  have h1 : Submodule.span ℂ (range Λ) = ⊤ := by
    have h2 : (Submodule.span ℂ (range Λ)).dualCoannihilator = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro g hg
      rw [Submodule.mem_dualCoannihilator] at hg
      exact hsep g fun i => by rw [← hΛ]; exact hg (Λ i) (Submodule.subset_span ⟨i, rfl⟩)
    have h3 := Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (range Λ))
    rw [h2, Submodule.dualAnnihilator_bot] at h3
    exact h3.symm
  have h2 : ∀ v : Module.Dual ℂ N, ∃ c : ℂ, Tendsto (fun j => v (g j)) atTop (𝓝 c) := fun v => by
    have h3 : v ∈ Submodule.span ℂ (range Λ) := by rw [h1]; exact Submodule.mem_top
    induction h3 using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; obtain ⟨c, hc⟩ := hg i; exact ⟨c, hc.congr fun j => (hΛ i (g j)).symm⟩
    | zero => exact ⟨0, tendsto_const_nhds⟩
    | add x y _ _ hx hy => obtain ⟨c, hc⟩ := hx; obtain ⟨d, hd⟩ := hy; exact ⟨c + d, hc.add hd⟩
    | smul a x _ hx => obtain ⟨c, hc⟩ := hx; exact ⟨a * c, hc.const_mul a⟩
  set b := Module.finBasis ℂ N
  choose c hc using fun i => h2 (b.coord i)
  refine ⟨∑ i, c i • b i, ?_⟩
  have h3 : ∀ j, ∑ i, b.coord i (g j) • b i = g j := fun j => b.sum_repr (g j)
  have h4 : Tendsto (fun j => ∑ i, b.coord i (g j) • b i) atTop (𝓝 (∑ i, c i • b i)) := tendsto_finsetSum _ fun i _ => (hc i).smul_const _
  exact h4.congr h3

end Weak

section Generator

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

/-- The difference quotients of the operators, for the times `τ/2^j`. -/
noncomputable def quot (h : Pot V w C₀ L) (τ : ℝ) (j : ℕ) (f : L2R) : L2R := ((τ / 2 ^ j : ℝ) : ℂ)⁻¹ • (f - heatOp h (τ / 2 ^ j) f)

lemma quot_add (h : Pot V w C₀ L) (τ : ℝ) (j : ℕ) (f g : L2R) : quot h τ j (f + g) = quot h τ j f + quot h τ j g := by
  rw [quot, quot, quot, map_add]; module

lemma quot_smul (h : Pot V w C₀ L) (τ : ℝ) (j : ℕ) (c : ℂ) (f : L2R) : quot h τ j (c • f) = c • quot h τ j f := by
  rw [quot, quot, map_smul]; module

lemma quot_num {a b d : ℂ} {t C : ℝ} (ht : 0 < t) (h : ‖b - (a - t * d)‖ ≤ C * t ^ 2) : ‖(t : ℂ)⁻¹ * (a - b) - d‖ ≤ C * t := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h4 : (t : ℂ)⁻¹ * (a - b) - d = -((t : ℂ)⁻¹ * (b - (a - t * d))) := by field_simp; ring
  rw [h4, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  calc t⁻¹ * ‖b - (a - t * d)‖ ≤ t⁻¹ * (C * t ^ 2) := by gcongr
    _ = _ := by field_simp

/-- The difference quotients converge weakly. -/
lemma tendsto_quot_weak (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (f : L2R) :
    Tendsto (fun j => inner ℂ (tst hφ hφc) (quot h τ j f)) atTop (𝓝 (inner ℂ (Htst hV hφ hφc) f)) := by
  obtain ⟨C, hC, h1⟩ := tst_heat h hV hτ hφ hφc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 := (tendsto_step_zero τ).const_mul (C * ‖f‖)
  rw [mul_zero] at h2
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h2
  have h3 := quot_num (show 0 < τ / 2 ^ j by positivity) (h1 (τ / 2 ^ j) (by positivity) (div_le_self hτ.le (one_le_pow₀ (by norm_num))) f)
  rw [quot, inner_smul_right, inner_sub_right]
  exact h3

/-- On smooth functions that decay the difference quotients converge to `H ψ`. -/
lemma tendsto_quot_vec (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {τ : ℝ} (hτ : 0 < τ) {ψ : ℝ → ℂ} (hψ : ∀ n, Nic n ψ) :
    Tendsto (fun j => quot h τ j (vec (hψ 4))) atTop (𝓝 (vec (nic_Hop hV (hψ 2)))) := by
  obtain ⟨C, hC, h1⟩ := heatOp_generator h hV hτ hψ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 := (tendsto_step_zero τ).const_mul C
  rw [mul_zero] at h2
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h2
  have ht : 0 < τ / 2 ^ j := by positivity
  have ht0 : ((τ / 2 ^ j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h3 := h1 (τ / 2 ^ j) ht (div_le_self hτ.le (one_le_pow₀ (by norm_num)))
  rw [quot]
  generalize τ / 2 ^ j = t at ht ht0 h3 ⊢
  generalize vec (nic_Hop hV (hψ 2)) = G at h3 ⊢
  generalize vec (hψ 4) = f at h3 ⊢
  have h4 : (t : ℂ)⁻¹ • (f - heatOp h t f) - G = -((t : ℂ)⁻¹ • (heatOp h t f - (f - (t : ℂ) • G))) := by
    have h5 : G = (t : ℂ)⁻¹ • ((t : ℂ) • G) := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
    nth_rw 1 [h5]; module
  calc ‖(t : ℂ)⁻¹ • (f - heatOp h t f) - G‖ = t⁻¹ * ‖heatOp h t f - (f - (t : ℂ) • G)‖ := by rw [h4, norm_neg, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    _ ≤ t⁻¹ * (C * t ^ 2) := by gcongr
    _ = _ := by field_simp

lemma quot_mem (h : Pot V w C₀ L) {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (j : ℕ) {f : L2R} (hf : f ∈ gen (heatOp h τ) z) : quot h τ j f ∈ gen (heatOp h τ) z := by
  have hc := heatOp_comm h hτ 0 j
  rw [pow_zero, div_one] at hc
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hf (gen_mapsTo hc hf))

/-- **The generator.** On a generalized eigenspace of `exp (-τ H)` the difference quotients converge, and the limit is a linear map. -/
theorem exists_generator (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {τ : ℝ} (hτ : 0 < τ) (z : ℂ) [FiniteDimensional ℂ (gen (heatOp h τ) z)] :
    ∃ A : Module.End ℂ (gen (heatOp h τ) z), ∀ f : gen (heatOp h τ) z, Tendsto (fun j => quot h τ j f) atTop (𝓝 (A f : L2R)) := by
  have key : ∀ f : gen (heatOp h τ) z, ∃ g₀ : gen (heatOp h τ) z, Tendsto (fun j => quot h τ j f) atTop (𝓝 (g₀ : L2R)) := fun f => by
    obtain ⟨g₀, hg₀⟩ := exists_limit (N := gen (heatOp h τ) z) (ι := {φ : ℝ → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}) (fun φ => tst φ.2.1 φ.2.2)
      (fun g hg => Subtype.ext (eq_zero_of_tst fun φ hφ hφc => hg ⟨φ, hφ, hφc⟩)) (g := fun j => ⟨quot h τ j f, quot_mem h hτ j f.2⟩) (fun φ => ⟨_, tendsto_quot_weak h hV hτ φ.2.1 φ.2.2 f⟩)
    exact ⟨g₀, (continuous_subtype_val.tendsto g₀).comp hg₀⟩
  choose a ha using key
  refine ⟨{ toFun := a, map_add' := fun f g => Subtype.ext ?_, map_smul' := fun c f => Subtype.ext ?_ }, ha⟩
  · refine tendsto_nhds_unique (ha (f + g)) (((ha f).add (ha g)).congr fun j => ?_)
    exact (quot_add h τ j f g).symm
  · refine tendsto_nhds_unique (ha (c • f)) (((ha f).const_smul c).congr fun j => ?_)
    exact (quot_smul h τ j c f).symm

end Generator

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate ContDiff

namespace KernelOp

open CompactSpec

/-! ### The multiplicities of `exp (-τ H)` and of `H` -/

section Versions

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

/-- Vectors of a generalized eigenspace decay. -/
lemma gen_decay (h : Pot V w C₀ L) {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : z ≠ 0) [FiniteDimensional ℂ (gen (heatOp h τ) z)] {f : L2R} (hf : f ∈ gen (heatOp h τ) z) : ∃ A : ℝ, ∀ᵐ x, ‖f x‖ ≤ A * (om x)⁻¹ ^ 2 := by
  obtain ⟨f', hf'⟩ := gen_surj hz hf
  obtain ⟨A, hA, h1⟩ := heatOp_decay h hτ
  refine ⟨A * ‖f'‖, ?_⟩
  rw [← hf']
  filter_upwards [h1 f'] with x hx
  have ho := inv_pos.2 (om_pos x)
  have ho1 : (om x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_om x)
  exact hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ho.le ho1 (by norm_num)) (by positivity))

/-- **Generalized eigenvectors of the generator are root functions of `H`.** -/
theorem exists_root_version (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : z ≠ 0) [FiniteDimensional ℂ (gen (heatOp h τ) z)] {A : Module.End ℂ (gen (heatOp h τ) z)}
    (hA : ∀ f : gen (heatOp h τ) z, Tendsto (fun j => quot h τ j f) atTop (𝓝 (A f : L2R))) (E : ℂ) (m : ℕ) :
    ∀ f : gen (heatOp h τ) z, ((A - E • 1) ^ m) f = 0 → ∃ ψ, RootFn V E m ψ ∧ (f : L2R) =ᵐ[volume] ψ := by
  induction m with
  | zero =>
    intro f hf
    have h1 : f = 0 := hf
    exact ⟨0, rfl, by rw [h1]; exact Lp.coeFn_zero ℂ 2 volume⟩
  | succ m ih =>
    intro f hf
    rw [pow_succ, mul_apply_eq_comp] at hf
    obtain ⟨ρ, h1, h2⟩ := ih _ hf
    have hρ := (h1.nice h hV).2
    have h3 : (((A - E • 1) f : gen (heatOp h τ) z) : L2R) = vec (hρ 4) := by
      refine Lp.ext ?_
      filter_upwards [h2, vec_ae (hρ 4)] with x e1 e2
      rw [e1, e2]
    have h4 : (A f : L2R) = E • (f : L2R) + vec (hρ 4) := by
      rw [← h3]
      change (A f : L2R) = E • (f : L2R) + ((A f : L2R) - E • (f : L2R))
      abel
    obtain ⟨D, hD⟩ := gen_decay h hτ hz f.2
    obtain ⟨ψ, ψ1, e1, e2, e3⟩ := classical_of_weak h hV hD hρ (E := E) fun φ hφ hφc => by
      have h5 := tendsto_nhds_unique (tendsto_quot_weak h hV hτ hφ hφc f) ((tendsto_const_nhds (x := tst hφ hφc)).inner (hA f))
      rw [h5, h4, inner_add_right, inner_smul_right]
    refine ⟨ψ, ⟨ρ, h1, ?_, ψ1, e2, e3⟩, e1⟩
    have h6 : Integrable fun x => ‖(f : L2R) x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
    exact h6.congr (by filter_upwards [e1] with x hx; rw [hx])

/-- **Root functions of `H` are generalized eigenvectors of the generator.** -/
theorem root_in_gen (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {τ : ℝ} (hτ : 0 < τ) {z : ℂ} {A : Module.End ℂ (gen (heatOp h τ) z)}
    (hA : ∀ f : gen (heatOp h τ) z, Tendsto (fun j => quot h τ j f) atTop (𝓝 (A f : L2R))) (E : ℂ) (m : ℕ) :
    ∀ {ψ : ℝ → ℂ}, RootFn V E m ψ → ∀ (hψ : Nic 4 ψ) (hmem : vec hψ ∈ gen (heatOp h τ) z), ((A - E • 1) ^ m) ⟨vec hψ, hmem⟩ = 0 := by
  induction m with
  | zero =>
    intro ψ h0 hψ hmem
    obtain rfl : ψ = 0 := h0
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [vec_ae hψ, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x e1 e2
    exact e1.trans e2.symm
  | succ m ih =>
    intro ψ h0 hψ hmem
    have hn := (h0.nice h hV).2
    obtain ⟨r, h1, h2⟩ := h0
    have hr := h1.nice h hV
    have hop := (h2.nice h hV hr.1 hr.2).2.2
    have hH : vec (nic_Hop hV (hn 2)) = E • vec hψ + vec (hr.2 4) := by
      refine Lp.ext ?_
      filter_upwards [vec_ae (nic_Hop hV (hn 2)), vec_ae hψ, vec_ae (hr.2 4), Lp.coeFn_add (E • vec hψ) (vec (hr.2 4)), Lp.coeFn_smul E (vec hψ)] with x g1 g2 g3 g4 g5
      rw [g1, g4, Pi.add_apply, g5, Pi.smul_apply, g2, g3, hop x, smul_eq_mul]
    have h3 : (A ⟨vec hψ, hmem⟩ : L2R) = E • vec hψ + vec (hr.2 4) := by
      rw [← hH]; exact tendsto_nhds_unique (hA ⟨vec hψ, hmem⟩) (tendsto_quot_vec h hV hτ hn)
    have h4 : vec (hr.2 4) = (A ⟨vec hψ, hmem⟩ : L2R) - E • vec hψ := by rw [h3]; abel
    have hmem' : vec (hr.2 4) ∈ gen (heatOp h τ) z := by
      rw [h4]; exact Submodule.sub_mem _ (A _).2 (Submodule.smul_mem _ _ hmem)
    have h5 : (A - E • 1) ⟨vec hψ, hmem⟩ = ⟨vec (hr.2 4), hmem'⟩ := Subtype.ext h4.symm
    rw [pow_succ, mul_apply_eq_comp, h5]
    exact ih h1 (hr.2 4) hmem'

/-- The root functions as vectors. -/
noncomputable def rootVec (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) (E : ℂ) : rootSpace V E →ₗ[ℂ] L2R where
  toFun ψ := vec (((show ∃ m, RootFn V E m ψ from ψ.2).choose_spec.nice h hV).2 4)
  map_add' ψ φ := by
    refine Lp.ext ?_
    filter_upwards [vec_ae (((show ∃ m, RootFn V E m (ψ + φ : rootSpace V E) from (ψ + φ).2).choose_spec.nice h hV).2 4), vec_ae (((show ∃ m, RootFn V E m ψ from ψ.2).choose_spec.nice h hV).2 4),
      vec_ae (((show ∃ m, RootFn V E m φ from φ.2).choose_spec.nice h hV).2 4), Lp.coeFn_add (vec (((show ∃ m, RootFn V E m ψ from ψ.2).choose_spec.nice h hV).2 4)) (vec (((show ∃ m, RootFn V E m φ from φ.2).choose_spec.nice h hV).2 4))] with x e1 e2 e3 e4
    rw [e1, e4, Pi.add_apply, e2, e3]; rfl
  map_smul' c ψ := by
    refine Lp.ext ?_
    filter_upwards [vec_ae (((show ∃ m, RootFn V E m (c • ψ : rootSpace V E) from (c • ψ).2).choose_spec.nice h hV).2 4), vec_ae (((show ∃ m, RootFn V E m ψ from ψ.2).choose_spec.nice h hV).2 4),
      Lp.coeFn_smul c (vec (((show ∃ m, RootFn V E m ψ from ψ.2).choose_spec.nice h hV).2 4))] with x e1 e2 e3
    rw [e1, RingHom.id_apply, e3, Pi.smul_apply, e2]; rfl

lemma rootVec_apply (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) (E : ℂ) (ψ : rootSpace V E) (hψ : Nic 4 (ψ : ℝ → ℂ)) : rootVec h hV E ψ = vec hψ := rfl

lemma rootVec_injective (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) (E : ℂ) : Function.Injective (rootVec h hV E) := fun ψ φ hh => by
  have n1 : Nic 4 (ψ : ℝ → ℂ) := ((show ∃ m, RootFn V E m ψ from ψ.2).choose_spec.nice h hV).2 4
  have n2 : Nic 4 (φ : ℝ → ℂ) := ((show ∃ m, RootFn V E m φ from φ.2).choose_spec.nice h hV).2 4
  rw [rootVec_apply h hV E ψ n1, rootVec_apply h hV E φ n2] at hh
  refine Subtype.ext (eq_of_ae n1.continuous n2.continuous ?_)
  filter_upwards [vec_ae n1, vec_ae n2] with x e1 e2
  rw [← e1, ← e2, hh]

/-- **The multiplicities agree.** On the generalized eigenspace of `exp (-τ H)` for `z` the generator has the eigenvalues `E` of `H` with `exp (-τ E) = z`, with the algebraic multiplicities that they have for `H`. -/
theorem finrank_root (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : z ≠ 0) [FiniteDimensional ℂ (gen (heatOp h τ) z)] {A : Module.End ℂ (gen (heatOp h τ) z)}
    (hA : ∀ f : gen (heatOp h τ) z, Tendsto (fun j => quot h τ j f) atTop (𝓝 (A f : L2R))) (E : ℂ) :
    (Complex.exp (-(τ * E)) = z → FiniteDimensional ℂ (rootSpace V E) ∧ algMult V E = Module.finrank ℂ (A.maxGenEigenspace E)) ∧
      (Complex.exp (-(τ * E)) ≠ z → Module.finrank ℂ (A.maxGenEigenspace E) = 0) := by
  refine ⟨fun he => ?_, fun he => ?_⟩
  · have h1 : LinearMap.range (rootVec h hV E) = (A.maxGenEigenspace E).map (gen (heatOp h τ) z).subtype := by
      ext f
      constructor
      · rintro ⟨ψ, rfl⟩
        obtain ⟨m, hm⟩ := (show ∃ m, RootFn V E m ψ from ψ.2)
        have h2 := (hm.nice h hV).2 4
        have h3 : vec h2 ∈ gen (heatOp h τ) z := by rw [← he]; exact hm.mem_gen h hV hτ h2
        exact ⟨⟨vec h2, h3⟩, (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨m, root_in_gen h hV hτ hA E m hm h2 h3⟩, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hf
        obtain ⟨ψ, h2, h3⟩ := exists_root_version h hV hτ hz hA E m f hm
        refine ⟨⟨ψ, m, h2⟩, ?_⟩
        rw [rootVec_apply h hV E ⟨ψ, m, h2⟩ ((h2.nice h hV).2 4)]
        refine Lp.ext ?_
        filter_upwards [vec_ae ((h2.nice h hV).2 4), h3] with x e1 e2
        exact e1.trans e2.symm
    have h2 := LinearMap.finrank_range_of_inj (rootVec_injective h hV E)
    have hfin : FiniteDimensional ℂ (LinearMap.range (rootVec h hV E)) := by rw [h1]; infer_instance
    refine ⟨Module.Finite.equiv (LinearEquiv.ofInjective (rootVec h hV E) (rootVec_injective h hV E)).symm, ?_⟩
    rw [algMult, ← h2, h1, Submodule.finrank_map_subtype_eq]
  · have h1 : A.maxGenEigenspace E = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf => by
      obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hf
      obtain ⟨ψ, h2, h3⟩ := exists_root_version h hV hτ hz hA E m f hm
      have h4 : (f : L2R) ∈ gen (heatOp h τ) (Complex.exp (-(τ * E))) := by
        have h5 : (f : L2R) = vec ((h2.nice h hV).2 4) := by
          refine Lp.ext ?_
          filter_upwards [vec_ae ((h2.nice h hV).2 4), h3] with x e1 e2
          exact e2.trans e1.symm
        rw [h5]; exact h2.mem_gen h hV hτ _
      have h5 : Disjoint (gen (heatOp h τ) (Complex.exp (-(τ * E)))) (gen (heatOp h τ) z) := (Module.End.independent_maxGenEigenspace (heatOp h τ : Module.End ℂ L2R)).pairwiseDisjoint he
      exact Subtype.ext (Submodule.disjoint_def.1 h5 _ h4 f.2)
    rw [h1, finrank_bot]

end Versions

section Count

lemma sig_prop {d : ℂ → ℕ} {P : ℂ → Prop} (h2 : ∀ E, ¬ P E → d E = 0) (p : Σ E, Fin (d E)) : P p.1 := by
  by_contra h
  have h3 := p.2.isLt
  have h4 := h2 p.1 h
  omega

/-- Pairs of a number `E` and an index, if `d` vanishes where `P` does not hold. -/
def sigEquiv {d d' : ℂ → ℕ} {P : ℂ → Prop} (h1 : ∀ E, P E → d' E = d E) (h2 : ∀ E, ¬ P E → d E = 0) : (Σ E, Fin (d E)) ≃ {p : Σ E, Fin (d' E) // P p.1} where
  toFun p := ⟨⟨p.1, Fin.cast (h1 p.1 (sig_prop h2 p)).symm p.2⟩, sig_prop h2 p⟩
  invFun p := ⟨p.1.1, Fin.cast (h1 p.1.1 p.2) p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {V : ℝ → ℂ} {w C₀ L : ℝ}

/-- The indices of one eigenvalue `z` of `exp (-τ H)` correspond to the eigenvalues `E` of `H` with `exp (-τ E) = z`, counted with their algebraic multiplicities. -/
theorem exists_fiber_equiv (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {τ : ℝ} (hτ : 0 < τ) {μ : ℕ → ℂ} (M : MatApprox (heatOp h τ) μ) {z : ℂ} (hz : z ≠ 0) :
    Nonempty ({i // μ i = z} ≃ {p : Σ E : ℂ, Fin (algMult V E) // Complex.exp (-(τ * p.1)) = z}) := by
  classical
  obtain ⟨hf, hr⟩ := MatApprox.finrank_gen hz _ (heatOp h τ) μ ⟨M⟩ rfl
  obtain ⟨A, hA⟩ := exists_generator h hV hτ z
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (Module.End.independent_maxGenEigenspace A) (Module.End.iSup_maxGenEigenspace_eq_top A)
  have e1 : (Σ E : ℂ, Fin (Module.finrank ℂ (A.maxGenEigenspace E))) ≃ Fin (Module.finrank ℂ (gen (heatOp h τ) z)) :=
    (hint.collectedBasis fun E => Module.finBasis ℂ (A.maxGenEigenspace E)).indexEquiv (Module.finBasis ℂ _)
  have hfi : Finite {i // μ i = z} := (M.finite_index hz).to_subtype
  have e2 : {i // μ i = z} ≃ Fin (Module.finrank ℂ (gen (heatOp h τ) z)) := Finite.equivFinOfCardEq (by rw [hr]; rfl)
  have e3 := sigEquiv (d := fun E => Module.finrank ℂ (A.maxGenEigenspace E)) (d' := algMult V) (P := fun E => Complex.exp (-(τ * E)) = z) (fun E hE => ((finrank_root h hV hτ hz hA E).1 hE).2)
    fun E hE => (finrank_root h hV hτ hz hA E).2 hE
  exact ⟨e2.trans (e1.symm.trans e3)⟩

/-- **The numbers `μ i ≠ 0` are the numbers `exp (-τ E)`**, where `E` runs through the eigenvalues of `H`, each repeated according to its algebraic multiplicity. -/
theorem exists_levels_equiv (h : Pot V w C₀ L) (hV : ∀ n, Pc n V) {τ : ℝ} (hτ : 0 < τ) {μ : ℕ → ℂ} (M : MatApprox (heatOp h τ) μ) :
    ∃ e : {i // μ i ≠ 0} ≃ Σ E : ℂ, Fin (algMult V E), ∀ i, Complex.exp (-(τ * (e i).1)) = μ i := by
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : {i // μ i ≠ 0} → {z : ℂ // z ≠ 0}, ∀ i, (f₁ i : ℂ) = μ i := ⟨fun i => ⟨μ i, i.2⟩, fun _ => rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f₂ : (Σ E : ℂ, Fin (algMult V E)) → {z : ℂ // z ≠ 0}, ∀ p, (f₂ p : ℂ) = Complex.exp (-(τ * p.1)) := ⟨fun p => ⟨Complex.exp (-(τ * p.1)), Complex.exp_ne_zero _⟩, fun _ => rfl⟩
  have e : ∀ z : {z : ℂ // z ≠ 0}, Nonempty ({i // f₁ i = z} ≃ {p // f₂ p = z}) := fun z => by
    obtain ⟨e'⟩ := exists_fiber_equiv h hV hτ M z.2
    have a1 : {i // f₁ i = z} ≃ {i // μ i = z.1} :=
      { toFun := fun i => ⟨i.1.1, by rw [← hf₁, i.2]⟩
        invFun := fun i => ⟨⟨i.1, by rw [i.2]; exact z.2⟩, Subtype.ext (by rw [hf₁]; exact i.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have a2 : {p : Σ E : ℂ, Fin (algMult V E) // Complex.exp (-(τ * p.1)) = z.1} ≃ {p // f₂ p = z} :=
      { toFun := fun p => ⟨p.1, Subtype.ext (by rw [hf₂]; exact p.2)⟩
        invFun := fun p => ⟨p.1, by rw [← hf₂, p.2]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨a1.trans (e'.trans a2)⟩
  refine ⟨(Equiv.sigmaFiberEquiv f₁).symm.trans ((Equiv.sigmaCongrRight fun z => (e z).some).trans (Equiv.sigmaFiberEquiv f₂)), fun i => ?_⟩
  have h1 := ((e (f₁ i)).some ⟨i, rfl⟩).2
  rw [← hf₁ i, ← h1, hf₂]; rfl

end Count

end KernelOp

end

section

set_option linter.style.longLine false

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate ContDiff Real

namespace KernelOp

open RingLaw FalseVacuum LeeYangCubic CompactSpec FreeEnergy TraceSeq

/-! ### The algebraic multiplicity -/

section Multiplicity

variable {V : ℝ → ℂ} {E : ℂ}

/-- A root function that is not zero leads to an eigenfunction. -/
lemma RootFn.level : ∀ {m : ℕ} {ψ : ℝ → ℂ}, RootFn V E m ψ → ψ ≠ 0 → LevelOf V E := by
  intro m
  induction m with
  | zero => intro ψ h h0; exact absurd h h0
  | succ m ih =>
    intro ψ h h0
    obtain ⟨r, h1, h2⟩ := h
    by_cases hr : r = 0
    · rw [hr] at h2; exact ⟨ψ, h0, h2⟩
    · exact ih h1 hr

lemma Solves.rootFn {ψ : ℝ → ℂ} (h : Solves V E 0 ψ) : RootFn V E 1 ψ := ⟨0, rfl, h⟩

/-- The multiplicity is positive exactly for the eigenvalues. -/
theorem algMult_pos (hf : FiniteDimensional ℂ (rootSpace V E)) : 0 < algMult V E ↔ LevelOf V E := by
  rw [algMult, Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨m, hm⟩ := (show ∃ m, RootFn V E m ψ from ψ.2)
    exact hm.level fun h0 => hψ (Subtype.ext h0)
  · rintro ⟨ψ, h0, h1⟩
    exact ⟨⟨ψ, 1, h1.rootFn⟩, fun h2 => h0 (congrArg Subtype.val h2)⟩

/-- **The multiplicity is one exactly for the simple eigenvalues** (`SimpleLevel`). -/
theorem algMult_one : algMult V E = 1 ↔ SimpleLevel V E := by
  constructor
  · intro h1
    have hf : FiniteDimensional ℂ (rootSpace V E) := Module.finite_of_finrank_pos (by rw [show Module.finrank ℂ (rootSpace V E) = 1 from h1]; exact one_pos)
    obtain ⟨ψ, h0, h2⟩ := (algMult_pos hf).1 (by rw [h1]; exact one_pos)
    have h3 := (finrank_eq_one_iff_of_ne_zero' (⟨ψ, 1, h2.rootFn⟩ : rootSpace V E) (fun h4 => h0 (congrArg Subtype.val h4))).1 h1
    have h4 : ∀ φ ∈ rootSpace V E, ∃ c : ℂ, φ = fun x => c * ψ x := fun φ hφ => by
      obtain ⟨c, hc⟩ := h3 ⟨φ, hφ⟩
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    refine ⟨ψ, h0, h2, fun φ hφ => h4 φ ⟨1, hφ.rootFn⟩, ?_⟩
    rintro ⟨χ, hχ⟩
    obtain ⟨c, hc⟩ := h4 χ ⟨2, ψ, h2.rootFn, hχ⟩
    -- both equations hold for `χ = c ψ`
    obtain ⟨χ1, a1, a2⟩ := hχ.ode
    obtain ⟨ψ1, b1, b2⟩ := h2.ode
    refine h0 (funext fun x => ?_)
    have h5 : χ1 = fun x => c * ψ1 x := funext fun x => by
      have h6 := a1 x
      rw [hc] at h6
      exact h6.unique ((b1 x).const_mul c)
    have h6 := a2 x
    rw [h5] at h6
    have h7 := h6.unique ((b2 x).const_mul c)
    rw [hc] at h7
    have h8 : ψ x = 0 := by
      simp only [Pi.zero_apply, sub_zero] at h7
      linear_combination -h7
    exact h8
  · rintro ⟨ψ, h0, h2, huni, hch⟩
    have h3 : ∀ m : ℕ, ∀ φ, RootFn V E m φ → ∃ c : ℂ, φ = fun x => c * ψ x := fun m => by
      induction m with
      | zero => intro φ h; exact ⟨0, by rw [show φ = 0 from h]; funext x; simp⟩
      | succ m ih =>
        intro φ h
        obtain ⟨r, h4, h5⟩ := h
        obtain ⟨c, hc⟩ := ih r h4
        by_cases hc0 : c = 0
        · refine huni φ ?_
          have h6 : r = 0 := by rw [hc, hc0]; funext x; simp
          rwa [h6] at h5
        · refine absurd ⟨c⁻¹ • φ, ?_⟩ hch
          have h6 := h5.smul c⁻¹
          have h7 : c⁻¹ • r = ψ := by rw [hc]; funext x; change c⁻¹ * (c * ψ x) = ψ x; rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
          rwa [h7] at h6
    refine (finrank_eq_one_iff_of_ne_zero' (⟨ψ, 1, h2.rootFn⟩ : rootSpace V E) (fun h4 => h0 (congrArg Subtype.val h4))).2 fun φ => ?_
    obtain ⟨m, hm⟩ := (show ∃ m, RootFn V E m φ from φ.2)
    obtain ⟨c, hc⟩ := h3 m φ hm
    exact ⟨c, Subtype.ext hc.symm⟩

lemma RootFn.shift {V' : ℝ → ℂ} (a : ℝ) (hV : ∀ x, V' x = V (x + a)) : ∀ {m : ℕ} {ψ : ℝ → ℂ}, RootFn V E m ψ → RootFn V' E m fun x => ψ (x + a) := by
  intro m
  induction m with
  | zero => intro ψ h; rw [show ψ = 0 from h]; rfl
  | succ m ih => intro ψ h; obtain ⟨r, h1, h2⟩ := h; exact ⟨_, ih h1, h2.shift a hV⟩

/-- A translation of the line does not change the multiplicity. -/
lemma algMult_shift {V' : ℝ → ℂ} (a : ℝ) (hV : ∀ x, V' x = V (x + a)) (E : ℂ) : algMult V' E = algMult V E := by
  have hV' : ∀ x, V x = V' (x + -a) := fun x => by rw [hV]; congr 1; ring
  refine (LinearEquiv.finrank_eq (?_ : rootSpace V E ≃ₗ[ℂ] rootSpace V' E)).symm
  exact
    { toFun := fun ψ => ⟨fun x => (ψ : ℝ → ℂ) (x + a), by obtain ⟨m, hm⟩ := (show ∃ m, RootFn V E m ψ from ψ.2); exact ⟨m, hm.shift a hV⟩⟩
      map_add' := fun ψ φ => rfl
      map_smul' := fun c ψ => rfl
      invFun := fun ψ => ⟨fun x => (ψ : ℝ → ℂ) (x + -a), by obtain ⟨m, hm⟩ := (show ∃ m, RootFn V' E m ψ from ψ.2); exact ⟨m, hm.shift (-a) hV'⟩⟩
      left_inv := fun ψ => Subtype.ext (funext fun x => by change (ψ : ℝ → ℂ) (x + -a + a) = _; rw [neg_add_cancel_right])
      right_inv := fun ψ => Subtype.ext (funext fun x => by change (ψ : ℝ → ℂ) (x + a + -a) = _; rw [add_neg_cancel_right]) }

end Multiplicity

section Trace

/-- The root spaces of the cubic oscillator have finite dimension. -/
theorem finite_rootSpace {κ : ℝ} (hκ : 0 < κ) (l E : ℂ) : FiniteDimensional ℂ (rootSpace (Vk κ l) E) := by
  obtain ⟨μ, hM, -⟩ := exists_levels hκ l one_pos
  have hz : Complex.exp (-(((1 : ℝ) : ℂ) * E)) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hf, -⟩ := MatApprox.finrank_gen hz _ (heatOp (pot_Vk hκ l) 1) μ hM rfl
  obtain ⟨A, hA⟩ := exists_generator (pot_Vk hκ l) (fun n => pc_Vk κ l n) one_pos (Complex.exp (-(((1 : ℝ) : ℂ) * E)))
  exact ((finrank_root (pot_Vk hκ l) (fun n => pc_Vk κ l n) one_pos hz hA E).1 rfl).1

/-- **The trace formula** on the line `u = x - i κ`. -/
theorem trace_formula_line {κ : ℝ} (hκ : 0 < κ) (l : ℂ) {T : ℝ} (hT : 0 < T) : HasSum (fun p : Σ E : ℂ, Fin (algMult (Vk κ l) E) => Complex.exp (-(T * p.1))) (partZ T l) := by
  have hτ : 0 < T / 3 := by positivity
  obtain ⟨μ, ⟨M⟩, -, -, h3, -⟩ := exists_levels hκ l hτ
  obtain ⟨e, he⟩ := exists_levels_equiv (pot_Vk hκ l) (fun n => pc_Vk κ l n) hτ M
  have h4 := h3 3 le_rfl
  rw [show ((3 : ℕ) : ℝ) * (T / 3) = T by push_cast; ring] at h4
  have h5 : HasSum (fun i : {i // μ i ≠ 0} => μ i ^ 3) (partZ T l) := by
    refine (hasSum_subtype_iff_of_support_subset (f := fun i => μ i ^ 3) (s := {i | μ i ≠ 0}) fun i hi h0 => hi ?_).2 h4
    change μ i ^ 3 = 0
    rw [h0]; norm_num
  have h6 : ((fun p : Σ E : ℂ, Fin (algMult (Vk κ l) E) => Complex.exp (-(T * p.1))) ∘ e) = fun i : {i // μ i ≠ 0} => μ i ^ 3 := funext fun i => by
    rw [Function.comp_apply, ← he i, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  exact e.hasSum_iff.1 (by rw [h6]; exact h5)

/-- **The sum of the moduli**: `∑ |exp (-T E)| = ∑ |exp (-T E/2)|²` is at most the square of the Hilbert-Schmidt norm of `exp (-T H/2)` (inequality of Schur, `schur_operator`), which is bounded by that of an
oscillator (`hs_heatOp_le`). Every lower bound `Re V ≥ w² x² - C` of the potential can be used. -/
theorem trace_bound_line {κ : ℝ} (hκ : 0 < κ) (l : ℂ) {w C : ℝ} (hl : Low (Vk κ l) w C) {T : ℝ} (hT : 0 < T) : Summable (fun p : Σ E : ℂ, Fin (algMult (Vk κ l) E) => ‖Complex.exp (-(T * p.1))‖) ∧
    ∑' p : Σ E : ℂ, Fin (algMult (Vk κ l) E), ‖Complex.exp (-(T * p.1))‖ ≤ Real.exp (T * C) / (2 * Real.sinh (T * w)) := by
  have hτ : 0 < T / 2 := by positivity
  obtain ⟨μ, ⟨M⟩, -, -, -, -⟩ := exists_levels hκ l hτ
  -- the inequality of Schur for `exp (-T H/2)`, and its Hilbert-Schmidt norm
  obtain ⟨h1, h2⟩ := levels_le (pot_Vk hκ l) hl hτ M
  obtain ⟨e, he⟩ := exists_levels_equiv (pot_Vk hκ l) (fun n => pc_Vk κ l n) hτ M
  have h6 : ((fun p : Σ E : ℂ, Fin (algMult (Vk κ l) E) => ‖Complex.exp (-(T * p.1))‖) ∘ e) = fun i : {i // μ i ≠ 0} => ‖μ i‖ ^ 2 := funext fun i => by
    rw [Function.comp_apply, ← he i, ← norm_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have h7 : Summable fun i : {i // μ i ≠ 0} => ‖μ i‖ ^ 2 := h1.subtype fun i => μ i ≠ 0
  refine ⟨e.summable_iff.1 (by rw [h6]; exact h7), ?_⟩
  have h8 : ∑' p : Σ E : ℂ, Fin (algMult (Vk κ l) E), ‖Complex.exp (-(T * p.1))‖ = ∑' i : {i // μ i ≠ 0}, ‖μ i‖ ^ 2 := by
    rw [← e.tsum_eq]; exact tsum_congr fun i => congrFun h6 i
  have h9 : ∑' i : {i // μ i ≠ 0}, ‖μ i‖ ^ 2 = ∑' i, ‖μ i‖ ^ 2 := by
    refine tsum_subtype_eq_of_support_subset (f := fun i => ‖μ i‖ ^ 2) (s := {i | μ i ≠ 0}) fun i hi h0 => hi ?_
    change ‖μ i‖ ^ 2 = 0
    rw [h0, norm_zero]; norm_num
  rw [h8, h9]
  refine h2.trans (le_of_eq ?_)
  rw [lvlBound, show 2 * (T / 2) = T by ring]

/-- **THE TRACE FORMULA, Eq. (3.9).** `H = -d²/du² + i (u³ + l u)` on a line `u = x + p` with `Im p < 0`. For every `T > 0` the limit `Z_T(l)` of the integrals (3.10) over closed paths is the sum of `exp (-T E)` over all eigenvalues `E` of `H`, where every eigenvalue is
counted with its algebraic multiplicity `algMult`, the dimension of the space of root functions (square integrable solutions of `(H - E)^m ψ = 0`). So `Z_T = tr exp (-T H)`. The sum of the moduli is at most `exp (T C_κ)/(2 sinh (T (2κ)^(1/2)))`, where
`κ = -Im p` and `C_κ = (Im l)²/(4κ) + κ |l| + κ³`. -/
theorem trace_formula {p : ℂ} (hp : p.im < 0) (l : ℂ) {T : ℝ} (hT : 0 < T) :
    HasSum (fun q : Σ E : ℂ, Fin (algMult (Vp p l) E) => Complex.exp (-(T * q.1))) (partZ T l) ∧ Summable (fun q : Σ E : ℂ, Fin (algMult (Vp p l) E) => ‖Complex.exp (-(T * q.1))‖) ∧
      ∑' q : Σ E : ℂ, Fin (algMult (Vp p l) E), ‖Complex.exp (-(T * q.1))‖ ≤ Real.exp (T * (l.im ^ 2 / (4 * -p.im) + -p.im * ‖l‖ + (-p.im) ^ 3)) / (2 * Real.sinh (T * Real.sqrt (2 * -p.im))) := by
  have h1 : algMult (Vp p l) = algMult (Vk (-p.im) l) := funext fun E => algMult_shift p.re (Vp_eq p l) E
  rw [h1]
  exact ⟨trace_formula_line (by linarith) l hT, trace_bound_line (by linarith) l (pot_Vk (by linarith) l).low hT⟩

/-- The eigenvalues of `H` and their multiplicities: all multiplicities are finite; `algMult` is positive exactly for the eigenvalues, and it is one exactly for the simple ones. -/
theorem multiplicities {p : ℂ} (hp : p.im < 0) (l E : ℂ) : FiniteDimensional ℂ (rootSpace (Vp p l) E) ∧ (0 < algMult (Vp p l) E ↔ LevelOf (Vp p l) E) ∧ (algMult (Vp p l) E = 1 ↔ SimpleLevel (Vp p l) E) := by
  have h1 : FiniteDimensional ℂ (rootSpace (Vp p l) E) := by
    have h2 := finite_rootSpace (κ := -p.im) (by linarith) l E
    by_cases h3 : algMult (Vk (-p.im) l) E = 0
    · -- there is no root function
      have h4 : rootSpace (Vk (-p.im) l) E = ⊥ := Submodule.finrank_eq_zero.1 h3
      have h5 : rootSpace (Vp p l) E = ⊥ := (Submodule.eq_bot_iff _).2 fun ψ hψ => by
        obtain ⟨m, hm⟩ := (show ∃ m, RootFn (Vp p l) E m ψ from hψ)
        have h6 : (fun x => ψ (x + -p.re)) ∈ rootSpace (Vk (-p.im) l) E := ⟨m, hm.shift (-p.re) (Vk_eq p l)⟩
        rw [h4, Submodule.mem_bot] at h6
        funext x
        have h7 := congrFun h6 (x + p.re)
        simpa using h7
      rw [h5]; infer_instance
    · refine Module.finite_of_finrank_pos ?_
      have h4 := algMult_shift p.re (Vp_eq p l) E
      rw [show Module.finrank ℂ (rootSpace (Vp p l) E) = algMult (Vp p l) E from rfl, h4]
      exact Nat.pos_of_ne_zero h3
  exact ⟨h1, algMult_pos h1, algMult_one⟩

end Trace

end KernelOp

end
