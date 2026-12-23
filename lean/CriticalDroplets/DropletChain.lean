import Mathlib

/-!
# The Ising chain: the Yang-Lee edge is the critical point of the droplet gas

Transfer matrix `T K H = [[e^(K+H), e^(-K)], [e^(-K), e^(K-H)]]`, with
`l = L / e^(K+H)`, `z = e^(-4K)` (weight of the two walls of a droplet) and
`q = e^(-2H)` (weight per reversed spin).
-/

open Complex

namespace DropletChain

/-- Transfer matrix of the Ising chain (coupling `K`, field `H`, both complex). -/
noncomputable def T (K H : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (K + H), exp (-K); exp (-K), exp (K - H)]

/-! ## 1. The characteristic equation -/

/-- The characteristic determinant of the transfer matrix. -/
theorem det_char (K H L : ℂ) :
    (L • (1 : Matrix (Fin 2) (Fin 2) ℂ) - T K H).det
      = (L - exp (K + H)) * (L - exp (K - H)) - exp (-2 * K) := by
  have h : exp (-2 * K) = exp (-K) * exp (-K) := by
    rw [← Complex.exp_add]; ring_nf
  rw [Matrix.det_fin_two, h]
  simp [T]

/-- `L` solves the characteristic equation iff `(L - e^(K+H)) (L - e^(K-H)) = e^(-2K)`. -/
theorem char_eq_iff (K H L : ℂ) :
    (L • (1 : Matrix (Fin 2) (Fin 2) ℂ) - T K H).det = 0 ↔
      (L - exp (K + H)) * (L - exp (K - H)) = exp (-2 * K) := by
  rw [det_char, sub_eq_zero]

/-! ## 2. The equation of the gas of non-touching droplets -/

/-- In the variables `l`, `z`, `q` the characteristic equation is `(l - 1) (l - q) = z q`. -/
theorem reduced_eq_iff (K H L : ℂ) :
    (L - exp (K + H)) * (L - exp (K - H)) = exp (-2 * K) ↔
      (L / exp (K + H) - 1) * (L / exp (K + H) - exp (-2 * H))
        = exp (-4 * K) * exp (-2 * H) := by
  have hA : exp (K + H) ≠ 0 := exp_ne_zero _
  have h1 : exp (K - H) = exp (K + H) * exp (-2 * H) := by
    rw [← Complex.exp_add]; ring_nf
  have h2 : exp (-2 * K) = exp (K + H) ^ 2 * (exp (-4 * K) * exp (-2 * H)) := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; ring_nf
  rw [h1, h2]
  generalize exp (K + H) = A at hA ⊢
  have key : (L - A) * (L - A * exp (-2 * H))
      = A ^ 2 * ((L / A - 1) * (L / A - exp (-2 * H))) := by
    field_simp
  rw [key]
  exact mul_right_inj' (pow_ne_zero 2 hA)

/-- The sum over the droplet sizes `n = 1, 2, ...` (here `n + 1`, `n = 0, 1, ...`). -/
theorem droplet_sum {q l : ℂ} (h : ‖q‖ < ‖l‖) :
    HasSum (fun n : ℕ => q ^ (n + 1) / l ^ (n + 1)) (q / (l - q)) := by
  have hlpos : 0 < ‖l‖ := lt_of_le_of_lt (norm_nonneg q) h
  have hl : l ≠ 0 := norm_pos_iff.mp hlpos
  have hlq : l - q ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0] at h
    exact lt_irrefl _ h
  have hr : ‖q / l‖ < 1 := by
    rw [norm_div]; exact (div_lt_one hlpos).mpr h
  have hs := (hasSum_geometric_of_norm_lt_one hr).mul_left (q / l)
  have e1 : q / l * (1 - q / l)⁻¹ = q / (l - q) := by
    have : 1 - q / l = (l - q) / l := by field_simp
    rw [this]; field_simp
  rw [e1] at hs
  refine hs.congr_fun ?_
  intro n
  rw [← div_pow, pow_succ]; ring

/-- For `|q| < |l|` the equation of the gas of non-touching droplets,
`l = 1 + z ∑_{n ≥ 1} q^n l^(-n)`, is `(l - 1) (l - q) = z q`. -/
theorem droplet_gas_iff {z q l : ℂ} (h : ‖q‖ < ‖l‖) :
    l = 1 + z * ∑' n : ℕ, q ^ (n + 1) / l ^ (n + 1) ↔ (l - 1) * (l - q) = z * q := by
  have hlq : l - q ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0] at h
    exact lt_irrefl _ h
  rw [(droplet_sum h).tsum_eq]
  constructor
  · intro e
    have e' : l - 1 = z * (q / (l - q)) := by linear_combination e
    rw [e']; field_simp
  · intro e
    have e' : l - 1 = z * (q / (l - q)) := by
      rw [← mul_div_assoc, eq_div_iff hlq]; exact e
    linear_combination e'

/-- Hard-core exclusion as a renewal condition. A configuration is a sequence of segments: one
spin of the ground state (length `1`, weight `1`), or a droplet of `n` reversed spins closed by
one spin of the ground state (length `n + 1`, weight `z q^n`), so droplets never touch. The
condition that the weights of one segment at pressure `log l` add up to `1` is the droplet
equation. -/
theorem renewal_iff {z q l : ℂ} (hl : l ≠ 0) :
    1 / l + ∑' n : ℕ, z * q ^ (n + 1) / l ^ (n + 2) = 1 ↔
      l = 1 + z * ∑' n : ℕ, q ^ (n + 1) / l ^ (n + 1) := by
  have e : (fun n : ℕ => z * q ^ (n + 1) / l ^ (n + 2))
      = fun n : ℕ => (z / l) * (q ^ (n + 1) / l ^ (n + 1)) := by
    funext n
    rw [pow_succ l (n + 1)]; field_simp
  rw [e, tsum_mul_left]
  generalize (∑' n : ℕ, q ^ (n + 1) / l ^ (n + 1)) = S
  have e2 : 1 / l + z / l * S = (1 + z * S) / l := by ring
  rw [e2, div_eq_one_iff_eq hl]
  exact eq_comm

/-- The eigenvalues of the transfer matrix are the solutions of the droplet equation, as long as
the sum over the droplet sizes converges. -/
theorem eigenvalue_iff_droplet_gas {K H L : ℂ} (h : ‖exp (-2 * H)‖ < ‖L / exp (K + H)‖) :
    (L • (1 : Matrix (Fin 2) (Fin 2) ℂ) - T K H).det = 0 ↔
      L / exp (K + H) = 1 + exp (-4 * K) *
        ∑' n : ℕ, exp (-2 * H) ^ (n + 1) / (L / exp (K + H)) ^ (n + 1) := by
  rw [char_eq_iff, reduced_eq_iff, droplet_gas_iff h]

/-- Real coupling and field: for a root `l > 1` (the leading eigenvalue) the sum converges. -/
theorem leading_root_in_range {z q l : ℝ} (hz : 0 < z) (hq : 0 < q) (hl : 1 < l)
    (h : (l - 1) * (l - q) = z * q) : q < l := by
  have h1 : 0 < (l - 1) * (l - q) := by rw [h]; exact mul_pos hz hq
  have h2 : 0 < l - q := (mul_pos_iff_of_pos_left (sub_pos.mpr hl)).mp h1
  linarith

/-! ## 3. Coincidence of the two roots -/

/-- The equation `(x - 1) (x - q) = z q` has two complex roots `l₁`, `l₂`. -/
theorem exists_roots (z q : ℂ) :
    ∃ l₁ l₂ : ℂ, ∀ x : ℂ, (x - 1) * (x - q) - z * q = (x - l₁) * (x - l₂) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((1 - q) ^ 2 + 4 * z * q) (n := 2) (by norm_num)
  refine ⟨(1 + q + s) / 2, (1 + q - s) / 2, fun x => ?_⟩
  linear_combination (1 / 4) * hs

/-- The two roots coincide iff `(1 - q)^2 + 4 z q = 0`. -/
theorem roots_coincide_iff {z q l₁ l₂ : ℂ}
    (h : ∀ x : ℂ, (x - 1) * (x - q) - z * q = (x - l₁) * (x - l₂)) :
    l₁ = l₂ ↔ (1 - q) ^ 2 + 4 * z * q = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hsum : l₁ + l₂ = 1 + q := by linear_combination h1 - h0
  have hdisc : (l₁ - l₂) ^ 2 = (1 - q) ^ 2 + 4 * z * q := by
    linear_combination (l₁ + l₂ + 1 + q) * hsum + 4 * h0
  rw [← hdisc]
  constructor
  · intro e
    rw [e]; ring
  · intro e
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp e)

/-- The same condition in terms of the activity `Y = z q / (1 - q)^2`: `Y = -1/4`. -/
theorem critical_activity_iff {z q : ℂ} (hq : q ≠ 1) :
    z * q / (1 - q) ^ 2 = -1 / 4 ↔ (1 - q) ^ 2 + 4 * z * q = 0 := by
  have h : (1 - q) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hq.symm)
  rw [div_eq_iff h]
  constructor
  · intro e; linear_combination 4 * e
  · intro e; linear_combination (1 / 4) * e

/-- The discriminant in an imaginary field `H = i y`. -/
theorem disc_imag (z : ℂ) (y : ℝ) :
    (1 - exp (-2 * (I * (y : ℂ)))) ^ 2 + 4 * z * exp (-2 * (I * (y : ℂ)))
      = 4 * exp (-2 * (I * (y : ℂ))) * (z - Complex.sin (y : ℂ) ^ 2) := by
  have hq : exp (-2 * (I * (y : ℂ))) = exp (-(y : ℂ) * I) ^ 2 := by
    rw [sq, ← Complex.exp_add]; ring_nf
  have hab : exp (-(y : ℂ) * I) * exp ((y : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; simp
  have hs : Complex.sin (y : ℂ) = (exp (-(y : ℂ) * I) - exp ((y : ℂ) * I)) * I / 2 := rfl
  have hI : I ^ 2 = -1 := Complex.I_sq
  rw [hq, hs]
  generalize exp (-(y : ℂ) * I) = b at hab ⊢
  generalize exp ((y : ℂ) * I) = a at hab ⊢
  linear_combination (b ^ 2 * (b - a) ^ 2) * hI + (2 * b ^ 2 - 1 - b * a) * hab

/-- For real `K` and `H = i y` the roots coincide iff `sin² y = e^(-4K)`. -/
theorem disc_imag_eq_zero_iff (K y : ℝ) :
    (1 - exp (-2 * (I * (y : ℂ)))) ^ 2 + 4 * exp (-4 * (K : ℂ)) * exp (-2 * (I * (y : ℂ))) = 0 ↔
      Real.sin y ^ 2 = Real.exp (-4 * K) := by
  have hq : (4 : ℂ) * exp (-2 * (I * (y : ℂ))) ≠ 0 :=
    mul_ne_zero (by norm_num) (exp_ne_zero _)
  rw [disc_imag, mul_eq_zero, or_iff_right hq, sub_eq_zero]
  have e1 : exp (-4 * (K : ℂ)) = ((Real.exp (-4 * K) : ℝ) : ℂ) := by push_cast; rfl
  have e2 : Complex.sin (y : ℂ) ^ 2 = ((Real.sin y ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, e2, Complex.ofReal_inj]
  exact eq_comm

/-! ## 4. Critical point of the droplet gas = Yang-Lee edge -/

/-- The Yang-Lee edge: the two eigenvalues of the transfer matrix coincide. -/
def YangLeeEdge (K H : ℂ) : Prop :=
  ∃ L₀ : ℂ, ∀ L : ℂ, (L • (1 : Matrix (Fin 2) (Fin 2) ℂ) - T K H).det = (L - L₀) ^ 2

/-- The pressure `p = log l` of the droplet gas is singular at the activity `z₀` (at fixed `q`):
no solution `p(z)` of the droplet equation near `z₀` is analytic at `z₀`. -/
def PressureSingular (q z₀ : ℂ) : Prop :=
  ¬ ∃ p : ℂ → ℂ, AnalyticAt ℂ p z₀ ∧
    ∀ᶠ z in nhds z₀, (exp (p z) - 1) * (exp (p z) - q) = z * q
/-- The eigenvalues coincide iff the roots of the droplet equation coincide. -/
theorem yangLeeEdge_iff (K H : ℂ) :
    YangLeeEdge K H ↔ (1 - exp (-2 * H)) ^ 2 + 4 * exp (-4 * K) * exp (-2 * H) = 0 := by
  have hA : exp (K + H) ≠ 0 := exp_ne_zero _
  have h1 : exp (K - H) = exp (K + H) * exp (-2 * H) := by
    rw [← Complex.exp_add]; ring_nf
  have h2 : exp (-2 * K) = exp (K + H) ^ 2 * (exp (-4 * K) * exp (-2 * H)) := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; ring_nf
  unfold YangLeeEdge
  simp only [det_char]
  rw [h1, h2]
  generalize exp (K + H) = A at hA ⊢
  generalize exp (-2 * H) = q
  generalize exp (-4 * K) = z
  constructor
  · rintro ⟨L₀, h⟩
    have h0 := h 0
    have hA1 := h A
    have hs : A * (2 * L₀ - A * (1 + q)) = 0 := by linear_combination hA1 - h0
    have hL : 2 * L₀ - A * (1 + q) = 0 := (mul_eq_zero.mp hs).resolve_left hA
    have h3 : A ^ 2 * ((1 - q) ^ 2 + 4 * z * q) = 0 := by
      linear_combination (-4) * h0 - (2 * L₀ + A * (1 + q)) * hL
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hA)
  · intro h
    refine ⟨A * (1 + q) / 2, fun L => ?_⟩
    linear_combination (-(A ^ 2) / 4) * h

/-- Where the roots are distinct, an analytic pressure passes through every solution `p₀`. -/
theorem exists_analytic_pressure {q z₀ p₀ : ℂ} (hD : (1 - q) ^ 2 + 4 * z₀ * q ≠ 0)
    (h0 : (exp p₀ - 1) * (exp p₀ - q) = z₀ * q) :
    ∃ p : ℂ → ℂ, AnalyticAt ℂ p z₀ ∧ p z₀ = p₀ ∧
      ∀ᶠ z in nhds z₀, (exp (p z) - 1) * (exp (p z) - q) = z * q := by
  have hl0 : exp p₀ ≠ 0 := exp_ne_zero _
  have hs : (2 * exp p₀ - 1 - q) ^ 2 = (1 - q) ^ 2 + 4 * z₀ * q := by
    linear_combination 4 * h0
  obtain ⟨r, hra, hr1, hr2⟩ : ∃ r : ℂ → ℂ, AnalyticAt ℂ r z₀ ∧ r z₀ = 1 ∧
      ∀ z, r z ^ 2 = ((1 - q) ^ 2 + 4 * z * q) / ((1 - q) ^ 2 + 4 * z₀ * q) := by
    refine ⟨fun z => (((1 - q) ^ 2 + 4 * z * q) / ((1 - q) ^ 2 + 4 * z₀ * q))
      ^ (((2 : ℕ) : ℂ)⁻¹), ?_, ?_, fun z => Complex.cpow_nat_inv_pow _ two_ne_zero⟩
    · have hd : AnalyticAt ℂ
          (fun z : ℂ => ((1 - q) ^ 2 + 4 * z * q) / ((1 - q) ^ 2 + 4 * z₀ * q)) z₀ :=
        Differentiable.analyticAt (by fun_prop) z₀
      refine hd.cpow analyticAt_const ?_
      rw [div_self hD]
      exact Complex.one_mem_slitPlane
    · simp only [div_self hD, Complex.one_cpow]
  have hsr : ∀ z, (2 * exp p₀ - 1 - q) ^ 2 * r z ^ 2 = (1 - q) ^ 2 + 4 * z * q := by
    intro z
    rw [hr2, hs, ← mul_div_assoc, mul_div_cancel_left₀ _ hD]
  have hu0 : (1 + q + (2 * exp p₀ - 1 - q) * r z₀) * (2 * exp p₀)⁻¹ = 1 := by
    rw [hr1, ← div_eq_mul_inv, div_eq_one_iff_eq (mul_ne_zero two_ne_zero hl0)]; ring
  have hua : AnalyticAt ℂ
      (fun z => (1 + q + (2 * exp p₀ - 1 - q) * r z) * (2 * exp p₀)⁻¹) z₀ :=
    (analyticAt_const.add (analyticAt_const.mul hra)).mul analyticAt_const
  refine ⟨fun z => p₀ + log ((1 + q + (2 * exp p₀ - 1 - q) * r z) * (2 * exp p₀)⁻¹),
    analyticAt_const.add (hua.clog ?_), ?_, ?_⟩
  · rw [hu0]; exact Complex.one_mem_slitPlane
  · simp only [hu0, Complex.log_one, add_zero]
  · have hne : ∀ᶠ z in nhds z₀,
        (1 + q + (2 * exp p₀ - 1 - q) * r z) * (2 * exp p₀)⁻¹ ≠ 0 :=
      hua.continuousAt.eventually_ne (by rw [hu0]; exact one_ne_zero)
    filter_upwards [hne] with z hz
    rw [Complex.exp_add, Complex.exp_log hz]
    have e : exp p₀ * ((1 + q + (2 * exp p₀ - 1 - q) * r z) * (2 * exp p₀)⁻¹)
        = (1 + q + (2 * exp p₀ - 1 - q) * r z) / 2 := by field_simp
    rw [e]
    linear_combination (1 / 4) * hsr z

/-- Where the roots coincide, no solution for the pressure is even differentiable. -/
theorem no_differentiable_pressure {q z₀ : ℂ} (hq : q ≠ 0)
    (hD : (1 - q) ^ 2 + 4 * z₀ * q = 0) {p : ℂ → ℂ} (hp : DifferentiableAt ℂ p z₀) :
    ¬ ∀ᶠ z in nhds z₀, (exp (p z) - 1) * (exp (p z) - q) = z * q := by
  intro hev
  have h0 := hev.self_of_nhds
  have hl : HasDerivAt (fun z => exp (p z)) (exp (p z₀) * deriv p z₀) z₀ := hp.hasDerivAt.cexp
  have hder : HasDerivAt (fun z => (exp (p z) - 1) * (exp (p z) - q))
      ((exp (p z₀) * deriv p z₀) * (exp (p z₀) - q)
        + (exp (p z₀) - 1) * (exp (p z₀) * deriv p z₀)) z₀ :=
    (hl.sub_const 1).mul (hl.sub_const q)
  have hder2 : HasDerivAt (fun z : ℂ => z * q) (1 * q) z₀ := (hasDerivAt_id z₀).mul_const q
  have huniq := hder.unique (hder2.congr_of_eventuallyEq hev)
  have hsq : (2 * exp (p z₀) - 1 - q) ^ 2 = 0 := by linear_combination 4 * h0 + hD
  have hz : 2 * exp (p z₀) - 1 - q = 0 := pow_eq_zero_iff two_ne_zero |>.mp hsq
  apply hq
  linear_combination (exp (p z₀) * deriv p z₀) * hz - huniq

/-- The pressure of the droplet gas is singular iff the two roots coincide. -/
theorem pressureSingular_iff {q : ℂ} (hq : q ≠ 0) (z₀ : ℂ) :
    PressureSingular q z₀ ↔ (1 - q) ^ 2 + 4 * z₀ * q = 0 := by
  constructor
  · intro hsing
    by_contra hD
    obtain ⟨s, hs⟩ :=
      IsAlgClosed.exists_pow_nat_eq ((1 - q) ^ 2 + 4 * z₀ * q) (n := 2) (by norm_num)
    have hs0 : s ≠ 0 := by
      intro h
      apply hD
      rw [← hs, h]; norm_num
    obtain ⟨l₀, hl0, h0⟩ : ∃ l₀ : ℂ, l₀ ≠ 0 ∧ (l₀ - 1) * (l₀ - q) = z₀ * q := by
      by_cases h : (1 + q + s) / 2 = 0
      · refine ⟨(1 + q - s) / 2, fun h' => hs0 ?_, by linear_combination (1 / 4) * hs⟩
        linear_combination h - h'
      · exact ⟨(1 + q + s) / 2, h, by linear_combination (1 / 4) * hs⟩
    rw [← Complex.exp_log hl0] at h0
    obtain ⟨p, hp, -, hev⟩ := exists_analytic_pressure hD h0
    exact hsing ⟨p, hp, hev⟩
  · rintro hD ⟨p, hp, hev⟩
    exact no_differentiable_pressure hq hD hp.differentiableAt hev

/-- **Main statement.** For complex `K`, `H` the pressure of the gas of non-touching droplets
(activity `z = e^(-4K)`, weight per site `q = e^(-2H)`) is singular exactly at the Yang-Lee edge
of the chain. -/
theorem pressureSingular_iff_yangLeeEdge (K H : ℂ) :
    PressureSingular (exp (-2 * H)) (exp (-4 * K)) ↔ YangLeeEdge K H := by
  rw [pressureSingular_iff (exp_ne_zero _), yangLeeEdge_iff]

/-- Real coupling, imaginary field `H = i y`: the pressure of the droplet gas is singular iff
`sin² y = e^(-4K)`. -/
theorem pressureSingular_imag_iff (K y : ℝ) :
    PressureSingular (exp (-2 * (I * (y : ℂ)))) (exp (-4 * (K : ℂ))) ↔
      Real.sin y ^ 2 = Real.exp (-4 * K) := by
  rw [pressureSingular_iff (exp_ne_zero _), disc_imag_eq_zero_iff]

/-- The edge is also a singularity in the field at fixed coupling: for `e^(-4K) ≠ 1` no solution
`p(H)` of the droplet equation is differentiable at the edge. -/
theorem no_differentiable_in_field {K H₀ : ℂ} (hK : exp (-4 * K) ≠ 1) (hE : YangLeeEdge K H₀)
    {p : ℂ → ℂ} (hp : DifferentiableAt ℂ p H₀) :
    ¬ ∀ᶠ H in nhds H₀,
      (exp (p H) - 1) * (exp (p H) - exp (-2 * H)) = exp (-4 * K) * exp (-2 * H) := by
  intro hev
  rw [yangLeeEdge_iff] at hE
  have h0 := hev.self_of_nhds
  have hl : HasDerivAt (fun H => exp (p H)) (exp (p H₀) * deriv p H₀) H₀ := hp.hasDerivAt.cexp
  have hq : HasDerivAt (fun H : ℂ => exp (-2 * H)) (exp (-2 * H₀) * (-2 * 1)) H₀ :=
    ((hasDerivAt_id H₀).const_mul (-2)).cexp
  have hder : HasDerivAt (fun H => (exp (p H) - 1) * (exp (p H) - exp (-2 * H)))
      ((exp (p H₀) * deriv p H₀) * (exp (p H₀) - exp (-2 * H₀))
        + (exp (p H₀) - 1) * (exp (p H₀) * deriv p H₀ - exp (-2 * H₀) * (-2 * 1))) H₀ :=
    (hl.sub_const 1).mul (hl.sub hq)
  have hder2 : HasDerivAt (fun H : ℂ => exp (-4 * K) * exp (-2 * H))
      (exp (-4 * K) * (exp (-2 * H₀) * (-2 * 1))) H₀ := hq.const_mul _
  have huniq := hder.unique (hder2.congr_of_eventuallyEq hev)
  have hsq : (2 * exp (p H₀) - 1 - exp (-2 * H₀)) ^ 2 = 0 := by linear_combination 4 * h0 + hE
  have hz : 2 * exp (p H₀) - 1 - exp (-2 * H₀) = 0 := pow_eq_zero_iff two_ne_zero |>.mp hsq
  have h1 : exp (-2 * H₀) * (2 * exp (-4 * K) - (1 - exp (-2 * H₀))) = 0 := by
    linear_combination huniq - (exp (p H₀) * deriv p H₀ + exp (-2 * H₀)) * hz
  have h2 := (mul_eq_zero.mp h1).resolve_left (exp_ne_zero _)
  have h3 : exp (-4 * K) * (1 - exp (-4 * K)) = 0 := by
    linear_combination (1 / 4) * hE
      - (1 / 4) * (2 * exp (-4 * K) - (1 - exp (-2 * H₀))) * h2
  rcases mul_eq_zero.mp h3 with h | h
  · exact exp_ne_zero _ h
  · exact hK (sub_eq_zero.mp h).symm

/-- Range of validity. At the edge in an imaginary field the double root `l = (1 + q) / 2` has
`|l| < |q| = 1`: the sum over droplet sizes diverges there, and the droplet equation is used in
its summed form `(l - 1) (l - q) = z q`, i.e. by analytic continuation. -/
theorem edge_outside_convergence {K y : ℝ} (h : Real.sin y ^ 2 = Real.exp (-4 * K)) :
    ‖(1 + exp (-2 * (I * (y : ℂ)))) / 2‖ < ‖exp (-2 * (I * (y : ℂ)))‖ := by
  have hq1 : ‖exp (-2 * (I * (y : ℂ)))‖ = 1 := by
    have e : -2 * (I * (y : ℂ)) = ((-2 * y : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have hl : (1 + exp (-2 * (I * (y : ℂ)))) / 2
      = ((Real.cos y : ℝ) : ℂ) * exp (((-y : ℝ) : ℂ) * I) := by
    have hq : exp (-2 * (I * (y : ℂ))) = exp (((-y : ℝ) : ℂ) * I) ^ 2 := by
      rw [sq, ← Complex.exp_add]; push_cast; ring_nf
    have hab : exp (((-y : ℝ) : ℂ) * I) * exp ((y : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; push_cast; simp
    have hc : ((Real.cos y : ℝ) : ℂ)
        = (exp ((y : ℂ) * I) + exp (((-y : ℝ) : ℂ) * I)) / 2 := by
      push_cast; rfl
    rw [hq, hc]
    linear_combination (-(1 : ℂ) / 2) * hab
  have hs := Real.sin_sq_add_cos_sq y
  have hp := Real.exp_pos (-4 * K)
  rw [hq1, hl, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  exact (sq_lt_one_iff_abs_lt_one _).mp (by linarith)

/-- The edge lies on the imaginary axis of the field for some `y` iff `K ≥ 0`. -/
theorem exists_edge_iff (K : ℝ) :
    (∃ y : ℝ, Real.sin y ^ 2 = Real.exp (-4 * K)) ↔ 0 ≤ K := by
  constructor
  · rintro ⟨y, hy⟩
    have h1 : Real.sin y ^ 2 ≤ 1 := Real.sin_sq_le_one y
    rw [hy, Real.exp_le_one_iff] at h1
    linarith
  · intro hK
    refine ⟨Real.arcsin (Real.exp (-2 * K)), ?_⟩
    have h1 : Real.exp (-2 * K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h0 : 0 < Real.exp (-2 * K) := Real.exp_pos _
    rw [Real.sin_arcsin (by linarith) h1, sq, ← Real.exp_add]; ring_nf

end DropletChain
