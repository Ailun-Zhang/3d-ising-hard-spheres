import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProductMeasure
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The `φ³` theory with imaginary coupling on a two-dimensional torus: definitions

The torus of side `L` is represented by the square `box L = (-L/2, L/2]²`; functions on the torus are functions on the plane, of which
only the values in this square count. The momenta are `p_k = 2π k/L`, `k ∈ ℤ²`. The functions `e_k(x) = cas (p_k·x)/L`,
`cas t = cos t + sin t`, are a real orthonormal basis, and for independent standard normal variables `ξ_k`

  `φ(x) = ∑_k (|p_k|² + 1)^(-1/2) ξ_k e_k(x)`

has the covariance `(-Δ + 1)⁻¹`, because `∑_k s_k e_k(x) e_k(y) = L⁻² ∑_k s_k cos (p_k·(x - y))` for even `s`.

* `noise`: the law of the variables `ξ_k`, `k ∈ ℤ²` (infinite product of standard normal laws);
* `field L M`: the field with the momenta `|k₁|, |k₂| ≤ M`;
* `cubicM L M`, `cubic L`: the integral of `:φ³:` over the torus, with cutoff, and its limit in `L²`. The normal ordering is the one of
  the paper, `:φ³: = φ³ - 3 φ E_∞ φ²`, where `E_∞ φ² = planeVar Λ` is the variance in the infinite plane with the same cutoff;
* `smeared L ζ`: the integral of `ζ φ` over the torus (limit in `L²`), for a bounded complex function `ζ`;
* `Z g L ζ = E exp {-i g ∫ (:φ³: + ζ φ)}`: **the partition function (4.10) of the paper**;
* `cubicT`, `ZT`: the same with the variance of the torus in the normal ordering, which is the natural one for lattice theories
  (`ZT g L ζ` is `Z g L` at a function that differs from `ζ` by a real constant, which vanishes for `L → ∞`);
* `latZ`: the partition function of a lattice theory for any law of the lattice field; `IsGaussianCov μ C`: `μ` is the centred Gaussian
  law with the covariance matrix `C`; `heatCov`: the covariance with the heat-kernel cutoff `δ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace TorusField

/-! ### Torus, momenta, basis -/

/-- `cas t = cos t + sin t`. -/
noncomputable def cas (t : ℝ) : ℝ := Real.cos t + Real.sin t

/-- The torus of side `L`, represented by the square `(-L/2, L/2]²`. -/
noncomputable def box (L : ℝ) : Set (ℝ × ℝ) := Ioc (-(L / 2)) (L / 2) ×ˢ Ioc (-(L / 2)) (L / 2)

/-- The square `|p_k|²` of the momentum `p_k = 2π k/L`. -/
noncomputable def psq (L : ℝ) (k : ℤ × ℤ) : ℝ := (2 * Real.pi / L) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)

/-- The spectrum `1/(|p_k|² + 1)` of the covariance `(-Δ + 1)⁻¹`. -/
noncomputable def spec (L : ℝ) (k : ℤ × ℤ) : ℝ := (psq L k + 1)⁻¹

/-- The real orthonormal functions `e_k(x) = cas (p_k·x)/L`. -/
noncomputable def mode (L : ℝ) (k : ℤ × ℤ) (x : ℝ × ℝ) : ℝ := cas (2 * Real.pi / L * (k.1 * x.1 + k.2 * x.2)) / L

/-- The momenta with `|k₁|, |k₂| ≤ M`. -/
def cube (M : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M

/-! ### The free field -/

/-- The sample space: one real number `ξ_k` for every `k ∈ ℤ²`. -/
abbrev Noise : Type := ℤ × ℤ → ℝ

/-- The variables `ξ_k` are independent and standard normal. -/
noncomputable def noise : Measure Noise := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure noise := by unfold noise; infer_instance

/-- The free field with the momenta `|k₁|, |k₂| ≤ M`: `φ_M(x) = ∑_k (|p_k|² + 1)^(-1/2) ξ_k e_k(x)`. -/
noncomputable def field (L : ℝ) (M : ℕ) (ξ : Noise) (x : ℝ × ℝ) : ℝ :=
  ∑ k ∈ cube M, Real.sqrt (spec L k) * ξ k * mode L k x

/-- The variance of the field with the momenta `|k₁|, |k₂| ≤ M` on the torus: `L⁻² ∑_k 1/(|p_k|² + 1)`. -/
noncomputable def torusVar (L : ℝ) (M : ℕ) : ℝ := (∑ k ∈ cube M, spec L k) / L ^ 2

/-- The variance of the free field in the infinite plane with the momenta `|p₁|, |p₂| ≤ Λ`: `∫ d²p/(2π)² 1/(|p|² + 1)`. -/
noncomputable def planeVar (Λ : ℝ) : ℝ :=
  ∫ p in Icc (-Λ) Λ ×ˢ Icc (-Λ) Λ, (p.1 ^ 2 + p.2 ^ 2 + 1)⁻¹ / (2 * Real.pi) ^ 2

/-- The cutoff in the plane that belongs to the momenta `|k₁|, |k₂| ≤ M` on the torus: `Λ = 2π (M + 1/2)/L`. The square
`|p₁|, |p₂| ≤ Λ` consists of the cells of the mesh `2π/L` around the points `p_k`. -/
noncomputable def cutoff (L : ℝ) (M : ℕ) : ℝ := 2 * Real.pi * (M + 1 / 2) / L

/-! ### The interaction -/

/-- The limit in `L²` of a sequence of random variables (`0` if there is none). -/
noncomputable def L2lim {E : Type*} [NormedAddCommGroup E] (f : ℕ → Noise → E) : Noise → E := by
  classical
  exact if h : ∃ F : Noise → E, MemLp F 2 noise ∧ Tendsto (fun n => eLpNorm (f n - F) 2 noise) atTop (𝓝 0) then h.choose else 0

/-- The integral of `:φ³: = φ³ - 3 φ E_∞ φ²` over the torus with cutoff, normal ordering with the variance `E_∞ φ²` of the plane. -/
noncomputable def cubicM (L : ℝ) (M : ℕ) (ξ : Noise) : ℝ :=
  ∫ x in box L, (field L M ξ x ^ 3 - 3 * planeVar (cutoff L M) * field L M ξ x)

/-- **The integral of `:φ³:` over the torus**, the limit in `L²` for `M → ∞` (normal ordering of the paper). -/
noncomputable def cubic (L : ℝ) : Noise → ℝ := L2lim (cubicM L)

/-- The integral of `:φ³:` with cutoff, normal ordering with the variance of the torus. -/
noncomputable def cubicTM (L : ℝ) (M : ℕ) (ξ : Noise) : ℝ :=
  ∫ x in box L, (field L M ξ x ^ 3 - 3 * torusVar L M * field L M ξ x)

/-- The integral of `:φ³:` over the torus, normal ordering with the variance of the torus. -/
noncomputable def cubicT (L : ℝ) : Noise → ℝ := L2lim (cubicTM L)

/-- The integral of `ζ φ` over the torus with cutoff. -/
noncomputable def smearedM (L : ℝ) (ζ : ℝ × ℝ → ℂ) (M : ℕ) (ξ : Noise) : ℂ := ∫ x in box L, ζ x * field L M ξ x

/-- **The integral of `ζ φ` over the torus**, the limit in `L²` for `M → ∞`. -/
noncomputable def smeared (L : ℝ) (ζ : ℝ × ℝ → ℂ) : Noise → ℂ := L2lim (smearedM L ζ)

/-- **The partition function of the `φ³` theory with imaginary coupling on the torus**,
`Z_{g,L}[ζ] = E exp {-i g ∫ (:φ³: + ζ φ) d²x}`, Eq. (4.10), with the normal ordering of the paper. -/
noncomputable def Z (g L : ℝ) (ζ : ℝ × ℝ → ℂ) : ℂ :=
  ∫ ξ, Complex.exp (-(Complex.I * g * (cubic L ξ + smeared L ζ ξ))) ∂noise

/-- The partition function with the variance of the torus in the normal ordering. -/
noncomputable def ZT (g L : ℝ) (ζ : ℝ × ℝ → ℂ) : ℂ :=
  ∫ ξ, Complex.exp (-(Complex.I * g * (cubicT L ξ + smeared L ζ ξ))) ∂noise

/-! ### Lattice theories -/

/-- The points of the lattice with `N²` points on the torus. -/
abbrev Site (N : ℕ) : Type := ZMod N × ZMod N

/-- The position of a lattice point in the square `(-L/2, L/2]²`; the spacing is `L/N`. -/
noncomputable def pos (L : ℝ) {N : ℕ} (x : Site N) : ℝ × ℝ := (L / N * x.1.valMinAbs, L / N * x.2.valMinAbs)

/-- The lattice point next to a point of the plane (on the torus). Its fibres are the cells of the lattice, squares of side `L/N`
with a lattice point in the centre. -/
noncomputable def nearest (L : ℝ) (N : ℕ) (y : ℝ × ℝ) : Site N :=
  ((round (y.1 * N / L) : ℤ), (round (y.2 * N / L) : ℤ))

/-- The mean of a function over the cell of the lattice point `x`. -/
noncomputable def cellMean (L : ℝ) {N : ℕ} (ζ : ℝ × ℝ → ℂ) (x : Site N) : ℂ :=
  ((N : ℂ) / L) ^ 2 * ∫ y in box L ∩ {y | nearest L N y = x}, ζ y

/-- The covariance matrix with the spectrum `s` on the lattice: `C(x, y) = L⁻² ∑_k s_k cos (2π k·(x - y)/N)`. -/
noncomputable def specCov (L : ℝ) {N : ℕ} [NeZero N] (s : Site N → ℝ) (x y : Site N) : ℝ :=
  (∑ k, s k * Real.cos (2 * Real.pi / N * (k.1.valMinAbs * (x - y).1.valMinAbs + k.2.valMinAbs * (x - y).2.valMinAbs))) / L ^ 2

/-- `μ` is the centred Gaussian law with the covariance matrix `C`, characterized by
`E exp (i ∑ t_x φ_x) = exp (-½ ∑ t_x C_{xy} t_y)`. -/
structure IsGaussianCov {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ)) (C : ι → ι → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  charFun_eq : ∀ t : ι → ℝ, ∫ φ, Complex.exp (Complex.I * ((∑ x, t x * φ x : ℝ) : ℂ)) ∂μ =
    Complex.exp (((-(1 / 2) * ∑ x, ∑ y, t x * C x y * t y : ℝ)) : ℂ)

/-- The partition function `E exp {-i g a² ∑ x [φ_x³ - 3 v φ_x + ζ_x φ_x]}`, `a = L/N`, of a lattice field with the law `μ`. -/
noncomputable def latZ (g L : ℝ) {N : ℕ} [NeZero N] (μ : Measure (Site N → ℝ)) (v : ℝ) (ζ : Site N → ℂ) : ℂ :=
  ∫ φ, Complex.exp (-(Complex.I * g * ((L / N) ^ 2 * ∑ x, ((φ x : ℂ) ^ 3 - 3 * v * φ x + ζ x * φ x)))) ∂μ

/-- The covariance with the heat-kernel cutoff `δ` on the torus, `C_δ(x) = ∫_δ^∞ e^{-t} ∑_n p_t(x + n L) dt`,
`p_t(x) = exp (-|x|²/(4t))/(4π t)`. -/
noncomputable def heatCov (L δ : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ t in Ioi δ, Real.exp (-t) * ∑' n : ℤ × ℤ,
    Real.exp (-(((x.1 + n.1 * L) ^ 2 + (x.2 + n.2 * L) ^ 2) / (4 * t))) / (4 * Real.pi * t)

end TorusField
