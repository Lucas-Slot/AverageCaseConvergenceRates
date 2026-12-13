import OptimalConvergenceRates.StretchedExponentialConvergence.ConditionedFactors
import OptimalConvergenceRates.StretchedExponentialConvergence.ConditionedNormPositivity
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.MainResults
import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

/-!
# Stretched-exponential convergence on the cube and sphere

## Quantities appearing in the statements

* `p : MvPolynomial (Fin n) ℝ` has `n` variables and total degree at most `D`.
  `polyMin p` is its minimum on `[-1,1]^n`, and `polySupNorm p` is
  `sup { |p(x)| : x ∈ [-1,1]^n }`.
* The cosine lift is `f(y) = p(cos(2πy₁), …, cos(2πyₙ))` on `(ℝ/ℤ)^n`.
  `cubeFourierNorm p = ∑ω |f̂(ω)|`, where `ω ∈ ℤ^n` and the Fourier coefficients
  use probability Haar measure. `centeredCubeFourierNorm p` is the same norm of
  `f - polyMin p`. It is at most `2 * cubeFourierNorm p` and at most
  `2 * sqrt((2D+1)^n) * polySupNorm p`.
* `CubeLiftConditioned p α β lam` means `0 < α < 1/2`, `β > 0`, `lam > 0`, and:
  the complete set `Z` of minima of `f` is finite and nonempty; the open torus
  sup-metric balls `B∞(z,α)` are pairwise disjoint; throughout these balls the
  real periodic lift satisfies `D²f(y)[v,v] ≥ lam * ∑i (vᵢ)^2`; and
  `f(y) - polyMin p ≥ β` outside the union of the open balls `B∞(z,α/2)`.
  Torus distances include wraparound. The Hessian condition covers every real
  representative. It is a condition on the cosine lift, not on the cube polynomial
  at a boundary point.
* `q ∈ BoxPreordering n R` means a Schmüdgen certificate
  `q = ∑J σJ * ∏j∈J (1-Xⱼ²)`, with each `σJ` a sum of polynomial squares and
  each complete weighted term of total degree at most `R`. Thus `R` is the full
  certificate degree. `lasserre_bound_box_preo p R` is the supremum of feasible
  lower bounds; the explicit equality to `(b : WithBot ℝ)` proves it has a real value.

## Explicit constants and visible rate

The definitions below give the amplitude `A`, scale `L`, starting bandwidth `s₀`,
error, and supremum-to-Fourier budget in this file. The conditioned-cube conclusions display
`A * exp(-((R / (2*n)) / L)^(1-ξ))` itself. The division `R / (2*n)` is performed
in the natural numbers before casting to `ℝ`; it is the integer Fourier bandwidth.
The direct-in-order corollaries instead display `A * exp(-(R/(4*n*L))^(1-ξ))`.

`U` bounds the centered Fourier norm. The uncentered Fourier versions substitute
`U = 2*W`, and the supremum-norm versions substitute `U = 2*sqrt((2D+1)^n)*M`.
The exact-norm versions need no separate positivity assumption on the norm.

In the constant formulas, `η = ξ/(1-ξ)` and `γ = 1/(1+η) = 1-ξ`.
`K = n/(2α)^n + 1` bounds the number of smooth square factors by packing.
`Cg = conditionedFactorAmplitude n D U α β lam η` and
`B = conditionedFactorBase n D U α β lam η` are the explicit common factor budgets:
`|∂ⱼ^k g| ≤ Cg * B^k * (k!)^(1+η)`. They are maxima with `1` of the local triangular
factor and exterior square-root budgets. Their finite recurrences depend only on
`n,D,U,α,β,lam,η`; they contain no polynomial, minimizer location, derivative norm,
or unspecified existence constant. The formulas for `A`, `L`, and `s₀` below
retain all losses from these budgets, Fourier summation, and integer rounding.

The theorem families are ordered as centered budgets, uncentered Fourier norms,
cube supremum norms, and direct-in-order rates. Their assumptions and conclusions
are unchanged by displaying the formerly abbreviated expressions.
-/
noncomputable section

open MvPolynomial

namespace OptimalConvergenceRates.StretchedExponentialConvergence

/-! ## Explicit amplitude, scale, error, and starting threshold -/

/-- Explicit amplitude in the public stretched-exponential error estimate. -/
def stretchedExponentialAmplitude (n D : ℕ) (U α β lam ξ : ℝ) : ℝ :=
  let η := ξ / (1 - ξ)
  let K := (n : ℝ) / (2 * α) ^ n + 1
  let Cg := conditionedFactorAmplitude n D U α β lam η
  let B := conditionedFactorBase n D U α β lam η
  let S := 2 * (n : ℝ) * 3 ^ (n - 1)
  let Wg := Cg * (1 + 2 * S * B ^ (n + 1) *
    ((Nat.factorial (n + 1) : ℝ) * (Nat.factorial (n + 1) : ℝ) ^ η))
  let γ := 1 / (1 + η)
  let d := (Real.log 2 / 2) / (2 * B) ^ γ
  let a := 3 * (n : ℝ) / 2
  2 * K * Wg * Cg * S * (5 : ℝ) ^ ((n : ℝ) / 2) *
    (2 * a / (d * γ)) ^ (a / γ)

/-- Explicit decay scale in the public stretched-exponential error estimate. -/
def stretchedExponentialScale (n D : ℕ) (U α β lam ξ : ℝ) : ℝ :=
  let η := ξ / (1 - ξ)
  let B := conditionedFactorBase n D U α β lam η
  let d := (Real.log 2 / 2) / (2 * B) ^ (1 / (1 + η))
  (2 / d) ^ (1 + η)

/-- Explicit starting bandwidth, including degree and integer-optimization conditions. -/
def stretchedExponentialStartingBandwidth (n D : ℕ) (U α β lam ξ : ℝ) : ℕ :=
  let η := ξ / (1 - ξ)
  let B := conditionedFactorBase n D U α β lam η
  max 2 (max D (Nat.ceil (2 * B * (2 * ((n : ℝ) + 1)) ^ (1 + η))))

/-- The error at the repository's full weighted certificate degree `R`. -/
def stretchedExponentialError (n D R : ℕ) (U α β lam ξ : ℝ) : ℝ :=
  let A := stretchedExponentialAmplitude n D U α β lam ξ
  let L := stretchedExponentialScale n D U α β lam ξ
  A * Real.exp (-(((R / (2 * n) : ℕ) : ℝ) / L) ^ (1 - ξ))

private theorem stretchedExponentialAmplitude_eq_gevrey (n D : ℕ) (U α β lam ξ : ℝ) :
    stretchedExponentialAmplitude n D U α β lam ξ =
      gevreyRateAmplitude n (conditionedFactorCount n α)
        (conditionedFactorAmplitude n D U α β lam (gevreyExcess ξ))
        (conditionedFactorBase n D U α β lam (gevreyExcess ξ)) (gevreyExcess ξ) := rfl

private theorem stretchedExponentialScale_eq_gevrey (n D : ℕ) (U α β lam ξ : ℝ) :
    stretchedExponentialScale n D U α β lam ξ =
      gevreyRateScale (conditionedFactorBase n D U α β lam (gevreyExcess ξ))
        (gevreyExcess ξ) := rfl

theorem stretchedExponentialAmplitude_pos {n : ℕ} (D : ℕ) (U β lam : ℝ)
    {α ξ : ℝ} (hn : 1 ≤ n) (hα : 0 < α) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2) :
    0 < stretchedExponentialAmplitude n D U α β lam ξ :=
  gevreyRateAmplitude_pos hn (conditionedFactorCount_pos n hα)
    (conditionedFactorAmplitude_pos ..) (conditionedFactorBase_pos ..)
    (gevreyExcess_pos hξ₀ hξ₁).le

theorem stretchedExponentialScale_pos (n D : ℕ) (U α β lam ξ : ℝ) :
    0 < stretchedExponentialScale n D U α β lam ξ :=
  gevreyRateScale_pos (conditionedFactorBase_pos ..)

theorem two_le_stretchedExponentialStartingBandwidth (n D : ℕ) (U α β lam ξ : ℝ) :
    2 ≤ stretchedExponentialStartingBandwidth n D U α β lam ξ :=
  two_le_gevreyStartingBandwidth ..

theorem degree_le_stretchedExponentialStartingBandwidth (n D : ℕ) (U α β lam ξ : ℝ) :
    D ≤ stretchedExponentialStartingBandwidth n D U α β lam ξ :=
  degree_le_gevreyStartingBandwidth ..

/-- The centered Fourier budget supplied by a cube supremum-norm bound. -/
def supNormFourierBudget (n D : ℕ) (M : ℝ) : ℝ :=
  2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * M

theorem supNormFourierBudget_pos (n D : ℕ) {M : ℝ} (hM : 0 < M) :
    0 < supNormFourierBudget n D M := by unfold supNormFourierBudget; positivity

variable {n D R : ℕ} {U α β lam ξ : ℝ}

/-! ## Common theorem: a positive budget for the centered Fourier norm -/

/-- The common certificate theorem with a positive centered Fourier-norm budget. -/
theorem stretchedExponential_certificate_budget (p : MvPolynomial (Fin n) ℝ)
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hcond : CubeLiftConditioned p α β lam)
    (hU : 0 < U) (hbudget : centeredCubeFourierNorm p ≤ U)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * stretchedExponentialStartingBandwidth n D U α β lam ξ ≤ R) :
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    p - C (polyMin p -
      A * Real.exp (-(((R / (2 * n) : ℕ) : ℝ) / L) ^ (1 - ξ))) ∈ BoxPreordering n R := by
  obtain ⟨N, g, hN, hg, hfactor⟩ :=
    hcond.exists_gevrey_factors hn (gevreyExcess_pos hξ₀ hξ₁) hU hD hbudget
  have h := gevreyFactors_centered_certificate_order p g hn hN
    (conditionedFactorAmplitude_pos ..) (conditionedFactorBase_pos ..)
    (gevreyExcess_pos hξ₀ hξ₁).le hg hD hfactor hR
  change p - C (polyMin p - orderError n R
    (stretchedExponentialAmplitude n D U α β lam ξ)
    (stretchedExponentialScale n D U α β lam ξ) ξ) ∈ BoxPreordering n R
  simpa only [gevreyRateError, orderError, inv_one_add_gevreyExcess hξ₁,
    stretchedExponentialAmplitude_eq_gevrey, stretchedExponentialScale_eq_gevrey] using h

/-- Feasibility and the nonnegative hierarchy gap under the common norm budget. -/
theorem stretchedExponential_hierarchy_budget (p : MvPolynomial (Fin n) ℝ)
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hcond : CubeLiftConditioned p α β lam)
    (hU : 0 < U) (hbudget : centeredCubeFourierNorm p ≤ U)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * stretchedExponentialStartingBandwidth n D U α β lam ξ ≤ R) :
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A * Real.exp (-(((R / (2 * n) : ℕ) : ℝ) / L) ^ (1 - ξ)) :=
  hierarchy_gap_of_certificate p
    (stretchedExponential_certificate_budget p hn hD hcond hU hbudget hξ₀ hξ₁ hR)

/-! ## Uncentered Fourier norm: uniform budgets and the exact norm -/

/-- Uniform uncentered Fourier-norm certificate, using the centered budget `U = 2*W`. -/
theorem stretchedExponential_certificate_fourier_budget (p : MvPolynomial (Fin n) ℝ)
    {W : ℝ} (hn : 1 ≤ n) (hD : p.totalDegree ≤ D)
    (hcond : CubeLiftConditioned p α β lam) (hW : 0 < W) (hbudget : cubeFourierNorm p ≤ W)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * stretchedExponentialStartingBandwidth n D (2 * W) α β lam ξ ≤ R) :
    let U := 2 * W
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    p - C (polyMin p -
      A * Real.exp (-(((R / (2 * n) : ℕ) : ℝ) / L) ^ (1 - ξ))) ∈ BoxPreordering n R :=
  stretchedExponential_certificate_budget p hn hD hcond (by positivity)
    ((centeredCubeFourierNorm_le_two_mul p).trans
      (mul_le_mul_of_nonneg_left hbudget (by norm_num))) hξ₀ hξ₁ hR

/-- Uniform uncentered Fourier-norm hierarchy rate. -/
theorem stretchedExponential_hierarchy_fourier_budget (p : MvPolynomial (Fin n) ℝ)
    {W : ℝ} (hn : 1 ≤ n) (hD : p.totalDegree ≤ D)
    (hcond : CubeLiftConditioned p α β lam) (hW : 0 < W) (hbudget : cubeFourierNorm p ≤ W)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * stretchedExponentialStartingBandwidth n D (2 * W) α β lam ξ ≤ R) :
    let U := 2 * W
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A * Real.exp (-(((R / (2 * n) : ℕ) : ℝ) / L) ^ (1 - ξ)) :=
  hierarchy_gap_of_certificate p
    (stretchedExponential_certificate_fourier_budget p hn hD hcond hW hbudget hξ₀ hξ₁ hR)

/-- Certificate with the exact uncentered Fourier norm and no extra positivity assumption. -/
theorem stretchedExponential_certificate_fourier (p : MvPolynomial (Fin n) ℝ)
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hcond : CubeLiftConditioned p α β lam)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * stretchedExponentialStartingBandwidth n D (2 * cubeFourierNorm p)
      α β lam ξ ≤ R) :
    let U := 2 * cubeFourierNorm p
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    p - C (polyMin p -
      A * Real.exp (-(((R / (2 * n) : ℕ) : ℝ) / L) ^ (1 - ξ))) ∈ BoxPreordering n R :=
  stretchedExponential_certificate_fourier_budget p hn hD hcond
    (hcond.cubeFourierNorm_pos hn) le_rfl hξ₀ hξ₁ hR

/-- The requested uncentered Fourier-norm stretched-exponential hierarchy rate. -/
theorem stretchedExponential_hierarchy_fourier (p : MvPolynomial (Fin n) ℝ)
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hcond : CubeLiftConditioned p α β lam)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * stretchedExponentialStartingBandwidth n D (2 * cubeFourierNorm p)
      α β lam ξ ≤ R) :
    let U := 2 * cubeFourierNorm p
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A * Real.exp (-(((R / (2 * n) : ℕ) : ℝ) / L) ^ (1 - ξ)) :=
  hierarchy_gap_of_certificate p
    (stretchedExponential_certificate_fourier p hn hD hcond hξ₀ hξ₁ hR)

/-! ## Cube supremum norm: uniform budgets and the exact norm -/

/-- Uniform infinity-norm certificate, obtained by the finite-support Parseval conversion. -/
theorem stretchedExponential_certificate_supNorm_budget (p : MvPolynomial (Fin n) ℝ)
    {M : ℝ} (hn : 1 ≤ n) (hD : p.totalDegree ≤ D)
    (hcond : CubeLiftConditioned p α β lam) (hM : 0 < M) (hbudget : polySupNorm p ≤ M)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * stretchedExponentialStartingBandwidth n D
      (2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * M) α β lam ξ ≤ R) :
    let U := 2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * M
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    p - C (polyMin p -
      A * Real.exp (-(((R / (2 * n) : ℕ) : ℝ) / L) ^ (1 - ξ))) ∈ BoxPreordering n R :=
  stretchedExponential_certificate_budget p hn hD hcond (supNormFourierBudget_pos n D hM)
    ((centeredCubeFourierNorm_le_two_sqrt_mul_polySupNorm p D hD).trans
      (mul_le_mul_of_nonneg_left hbudget (by positivity))) hξ₀ hξ₁ hR

/-- Uniform infinity-norm hierarchy rate. -/
theorem stretchedExponential_hierarchy_supNorm_budget (p : MvPolynomial (Fin n) ℝ)
    {M : ℝ} (hn : 1 ≤ n) (hD : p.totalDegree ≤ D)
    (hcond : CubeLiftConditioned p α β lam) (hM : 0 < M) (hbudget : polySupNorm p ≤ M)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * stretchedExponentialStartingBandwidth n D
      (2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * M) α β lam ξ ≤ R) :
    let U := 2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * M
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A * Real.exp (-(((R / (2 * n) : ℕ) : ℝ) / L) ^ (1 - ξ)) :=
  hierarchy_gap_of_certificate p
    (stretchedExponential_certificate_supNorm_budget p hn hD hcond hM hbudget hξ₀ hξ₁ hR)

/-- Certificate with the exact cube supremum norm and no extra positivity assumption. -/
theorem stretchedExponential_certificate_supNorm (p : MvPolynomial (Fin n) ℝ)
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hcond : CubeLiftConditioned p α β lam)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * stretchedExponentialStartingBandwidth n D
      (2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * polySupNorm p) α β lam ξ ≤ R) :
    let U := 2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * polySupNorm p
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    p - C (polyMin p -
      A * Real.exp (-(((R / (2 * n) : ℕ) : ℝ) / L) ^ (1 - ξ))) ∈ BoxPreordering n R :=
  stretchedExponential_certificate_supNorm_budget p hn hD hcond
    (hcond.polySupNorm_pos hn) le_rfl hξ₀ hξ₁ hR

/-- The requested infinity-norm stretched-exponential hierarchy rate. -/
theorem stretchedExponential_hierarchy_supNorm (p : MvPolynomial (Fin n) ℝ)
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hcond : CubeLiftConditioned p α β lam)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * stretchedExponentialStartingBandwidth n D
      (2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * polySupNorm p) α β lam ξ ≤ R) :
    let U := 2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * polySupNorm p
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A * Real.exp (-(((R / (2 * n) : ℕ) : ℝ) / L) ^ (1 - ξ)) :=
  hierarchy_gap_of_certificate p
    (stretchedExponential_certificate_supNorm p hn hD hcond hξ₀ hξ₁ hR)

/-! ## Rates directly in `R`, with the floor absorbed into the scale `4*n*L` -/

/-- The same explicit rate written directly in the full certificate degree `R`. -/
theorem stretchedExponential_hierarchy_budget_direct (p : MvPolynomial (Fin n) ℝ)
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hcond : CubeLiftConditioned p α β lam)
    (hU : 0 < U) (hbudget : centeredCubeFourierNorm p ≤ U)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : max (4 * n)
      (2 * n * stretchedExponentialStartingBandwidth n D U α β lam ξ) ≤ R) :
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A * Real.exp (-((R : ℝ) / (4 * (n : ℝ) * L)) ^ (1 - ξ)) := by
  obtain ⟨b, hb, hnonneg, herr⟩ := stretchedExponential_hierarchy_budget p hn hD hcond
    hU hbudget hξ₀ hξ₁ ((le_max_right _ _).trans hR)
  refine ⟨b, hb, hnonneg, herr.trans ?_⟩
  exact orderError_le_direct hn ((le_max_left _ _).trans hR)
    (stretchedExponentialAmplitude_pos D U β lam hn hcond.radius_pos hξ₀ hξ₁).le
    (stretchedExponentialScale_pos ..) (by linarith)

/-- The exact uncentered Fourier-norm rate stated directly in total certificate degree. -/
theorem stretchedExponential_hierarchy_fourier_direct (p : MvPolynomial (Fin n) ℝ)
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hcond : CubeLiftConditioned p α β lam)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : max (4 * n) (2 * n * stretchedExponentialStartingBandwidth n D
      (2 * cubeFourierNorm p) α β lam ξ) ≤ R) :
    let U := 2 * cubeFourierNorm p
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A * Real.exp (-((R : ℝ) / (4 * (n : ℝ) * L)) ^ (1 - ξ)) :=
  stretchedExponential_hierarchy_budget_direct p hn hD hcond
    (mul_pos (by norm_num) (hcond.cubeFourierNorm_pos hn))
    (centeredCubeFourierNorm_le_two_mul p) hξ₀ hξ₁ hR

/-- The exact cube supremum-norm rate stated directly in total certificate degree. -/
theorem stretchedExponential_hierarchy_supNorm_direct (p : MvPolynomial (Fin n) ℝ)
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hcond : CubeLiftConditioned p α β lam)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : max (4 * n) (2 * n * stretchedExponentialStartingBandwidth n D
      (2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * polySupNorm p) α β lam ξ) ≤ R) :
    let U := 2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * polySupNorm p
    let A := stretchedExponentialAmplitude n D U α β lam ξ
    let L := stretchedExponentialScale n D U α β lam ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A * Real.exp (-((R : ℝ) / (4 * (n : ℝ) * L)) ^ (1 - ξ)) :=
  stretchedExponential_hierarchy_budget_direct p hn hD hcond
    (supNormFourierBudget_pos n D (hcond.polySupNorm_pos hn))
    (centeredCubeFourierNorm_le_two_sqrt_mul_polySupNorm p D hD) hξ₀ hξ₁ hR

/-! ## Cube rates from Hessians at all local minima

`HessianInvariant.CubeLiftLocalMinHessian p t` requires
`D²f(y)[v,v] ≥ t*∑i vᵢ²` at every local minimum of the periodic cosine lift
`f(y)=p(cos(2πyᵢ))`, for every real representative and direction. This includes
positive local minima. Finiteness, separation, a neighborhood radius, and an exterior
value gap are proved internally; they are not hypotheses of these statements.

For `η=ξ/(1-ξ)`, the fixed factor count/amplitude/base are `K,Cg,B` below. Put
`L=gevreyRateScale B η`, `c=(1/(4*n*L))^(1-ξ)`, and
`H=2*n*(3+D+2*B*(2*(n+1))^(1+η))`. The amplitude is
`A=max (gevreyRateAmplitude n K Cg B η) (U*exp(c*H^(1-ξ)))`.
The second term covers all degrees from the fixed starting degree `2*n*max 1 D`.
Thus `A,c` depend only on `n,D,U,ξ`, and the displayed powers isolate all dependence
on `t`. The Hessian parameter remains unnormalized in both norm formulations.
-/

/-- The explicit fixed amplitude for the Hessian-only cube rate. -/
def hessianInvariantAmplitude (n D : ℕ) (U ξ : ℝ) : ℝ :=
  let η := ξ / (1 - ξ)
  let K := HessianInvariant.hessianFactorCount n D U
  let Cg := HessianInvariant.hessianInvariantFactorAmplitude n D U η
  let B := HessianInvariant.hessianInvariantFactorBase n D U η
  HessianInvariant.uniformRateAmplitude n D U ξ K Cg B

/-- The coefficient multiplying `(R*t^3)^(1-ξ)` in the Hessian-only cube rate. -/
def hessianInvariantDecay (n D : ℕ) (U ξ : ℝ) : ℝ :=
  let η := ξ / (1 - ξ)
  let B := HessianInvariant.hessianInvariantFactorBase n D U η
  HessianInvariant.uniformDecayConstant n ξ B

theorem hessianInvariantAmplitude_pos {n : ℕ} (D : ℕ) {U ξ : ℝ}
    (hn : 1 ≤ n) (hU : 0 < U) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2) :
    0 < hessianInvariantAmplitude n D U ξ :=
  HessianInvariant.hessianInvariantAmplitude_pos D hn hU hξ₀ hξ₁

theorem hessianInvariantDecay_pos {n : ℕ} (D : ℕ) (U ξ : ℝ) (hn : 1 ≤ n) :
    0 < hessianInvariantDecay n D U ξ :=
  HessianInvariant.hessianInvariantDecay_pos D U ξ hn

/-- Fourier-norm hierarchy convergence from the Hessian at all local minima. -/
theorem hessianInvariant_hierarchy_fourier (p : MvPolynomial (Fin n) ℝ) {t : ℝ}
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D)
    (hcond : HessianInvariant.CubeLiftLocalMinHessian p t)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * max 1 D ≤ R) :
    let U := 2 * cubeFourierNorm p
    let A := hessianInvariantAmplitude n D U ξ
    let c := hessianInvariantDecay n D U ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A / t ^ (11 * n + 3) *
        Real.exp (-c * ((R : ℝ) * t ^ 3) ^ (1 - ξ)) :=
  HessianInvariant.hessianInvariant_hierarchy_fourier p hn hD hcond ht ht₁ hξ₀ hξ₁ hR

/-- Supremum-norm hierarchy convergence from the Hessian at all local minima. -/
theorem hessianInvariant_hierarchy_supNorm (p : MvPolynomial (Fin n) ℝ) {t : ℝ}
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D)
    (hcond : HessianInvariant.CubeLiftLocalMinHessian p t)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * max 1 D ≤ R) :
    let U := 2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * polySupNorm p
    let A := hessianInvariantAmplitude n D U ξ
    let c := hessianInvariantDecay n D U ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A / t ^ (11 * n + 3) *
        Real.exp (-c * ((R : ℝ) * t ^ 3) ^ (1 - ξ)) :=
  HessianInvariant.hessianInvariant_hierarchy_supNorm p hn hD hcond ht ht₁ hξ₀ hξ₁ hR

/-! ## Sphere SOS from Hessians at all spherical local minima

Here `G : AverageCase.Kostlan.Form n (2*d)` is an even homogeneous form in `n`
variables, and `f=G.toMvPolynomial`. The domain is the unit sphere `∑i xᵢ²=1`.
`SphereTransfer.SphereLocalMinHessian G t` means that at every constrained local
minimum `u` on this sphere and for every tangent vector `v` with `∑i uᵢvᵢ=0`,
`⟨Hess_S G(u)v,v⟩ ≥ t*∑i vᵢ²`. In ambient coordinates this quadratic form is
`vᵀ(∇²G(u)−2*d*G(u)*I)v`. No finiteness, separation, or exterior-gap assumption
is imposed on the local minima.

`sphereSOSBound f r` is the supremum of `b` admitting
`f-b=∑j qⱼ²+(∑i Xᵢ²-1)*h`, with `degree(qⱼ)≤r` and unrestricted ideal multiplier
`h`. Thus the sphere index `r` is root degree; the transfer uses cube full degree
`2*r`. `spherePolyMin f` is the actual sphere minimum. The conclusion supplies
its real hierarchy value explicitly.

The first theorem assumes `sphereSupNorm f≤1`; the second uses Bombieri–Weyl norm
one, which implies that bound. If `G=∑|a|=2d GₐXᵃ`, its squared Bombieri–Weyl norm
is `∑a Gₐ² / multinomial(2d,a)`. The parameter `t` is the Hessian bound of this
normalized form. Both conclusions have constants depending only on `n,d,ξ`.

The auxiliary extension has degree `E=max(2*d,4)` and cube norm budget
`M=2*(4*n)^d+2*d*(4*n+1)^2+1`. The constants below display its centered Fourier
budget `U`, curvature loss `κ`, and the conversion from the cube constants `A₀,c₀`.
-/

/-- Sphere amplitude, with the fixed radial curvature loss extracted from the Hessian parameter. -/
def sphereStretchedExponentialAmplitude (n d : ℕ) (ξ : ℝ) : ℝ :=
  let E := max (2 * d) 4
  let M := 2 * (4 * (n : ℝ)) ^ d + 2 * (d : ℝ) * (4 * (n : ℝ) + 1) ^ 2 + 1
  let U := 2 * Real.sqrt (((2 * E + 1) ^ n : ℕ) : ℝ) * M
  let κ := (1 / 2 : ℝ) ^ (d - 1)
  hessianInvariantAmplitude n E U ξ / κ ^ (11 * n + 3)

/-- Sphere decay coefficient, including the conversion from cube degree `2*r`. -/
def sphereStretchedExponentialDecay (n d : ℕ) (ξ : ℝ) : ℝ :=
  let E := max (2 * d) 4
  let M := 2 * (4 * (n : ℝ)) ^ d + 2 * (d : ℝ) * (4 * (n : ℝ) + 1) ^ 2 + 1
  let U := 2 * Real.sqrt (((2 * E + 1) ^ n : ℕ) : ℝ) * M
  let κ := (1 / 2 : ℝ) ^ (d - 1)
  hessianInvariantDecay n E U ξ * (2 * κ ^ 3) ^ (1 - ξ)

theorem sphereStretchedExponentialAmplitude_pos {n : ℕ} (d : ℕ) {ξ : ℝ}
    (hn : 1 ≤ n) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2) :
    0 < sphereStretchedExponentialAmplitude n d ξ :=
  SphereTransfer.sphereTransferAmplitude_pos d hn hξ₀ hξ₁

theorem sphereStretchedExponentialDecay_pos {n : ℕ} (d : ℕ) (ξ : ℝ) (hn : 1 ≤ n) :
    0 < sphereStretchedExponentialDecay n d ξ :=
  SphereTransfer.sphereTransferDecay_pos d ξ hn

/-- Sphere hierarchy convergence for even forms with sphere supremum norm at most one. -/
theorem stretchedExponential_hierarchy_sphere_supNorm {n d r : ℕ} {t ξ : ℝ}
    (G : AverageCase.Kostlan.Form n (2 * d)) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hSup : QuarticConvergence.sphereSupNorm G.toMvPolynomial ≤ 1)
    (hcond : SphereTransfer.SphereLocalMinHessian G t)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hr : n * max (2 * d) 4 ≤ r) :
    let A := sphereStretchedExponentialAmplitude n d ξ
    let c := sphereStretchedExponentialDecay n d ξ
    ∃ b : ℝ, QuarticConvergence.sphereSOSBound G.toMvPolynomial r = (b : WithBot ℝ) ∧
      0 ≤ QuarticConvergence.spherePolyMin G.toMvPolynomial - b ∧
      QuarticConvergence.spherePolyMin G.toMvPolynomial - b ≤ A / t ^ (11 * n + 3) *
        Real.exp (-c * ((r : ℝ) * t ^ 3) ^ (1 - ξ)) := by
  have hunit : ∀ u ∈ SphereBallTransfers.sphereSet n, |G.eval u| ≤ 1 :=
    fun u hu ↦ (QuarticConvergence.sphereSupNorm_eval_le G.toMvPolynomial u hu).trans hSup
  exact SphereTransfer.sphereTransfer_hierarchy_of_cubeHessian G hn hd hunit
    (SphereTransfer.sphereCubePolynomial_hessian G hn hd hunit hcond ht ht₁)
    ht ht₁ hξ₀ hξ₁ hr

/-- Sphere hierarchy convergence for Bombieri–Weyl unit forms,
with the same dimension/degree constants. -/
theorem stretchedExponential_hierarchy_sphere_bwNorm {n d r : ℕ} {t ξ : ℝ}
    (G : AverageCase.Kostlan.Form n (2 * d)) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hBW : G.bwNorm = 1) (hcond : SphereTransfer.SphereLocalMinHessian G t)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hr : n * max (2 * d) 4 ≤ r) :
    let A := sphereStretchedExponentialAmplitude n d ξ
    let c := sphereStretchedExponentialDecay n d ξ
    ∃ b : ℝ, QuarticConvergence.sphereSOSBound G.toMvPolynomial r = (b : WithBot ℝ) ∧
      0 ≤ QuarticConvergence.spherePolyMin G.toMvPolynomial - b ∧
      QuarticConvergence.spherePolyMin G.toMvPolynomial - b ≤ A / t ^ (11 * n + 3) *
        Real.exp (-c * ((r : ℝ) * t ^ 3) ^ (1 - ξ)) := by
  apply stretchedExponential_hierarchy_sphere_supNorm G hn hd _ hcond ht ht₁ hξ₀ hξ₁ hr
  apply QuarticConvergence.sphereSupNorm_le_of_bound hn
  intro u hu
  exact (SphereTransfer.abs_form_eval_le_bwNorm_on_sphere G hu).trans_eq hBW

end OptimalConvergenceRates.StretchedExponentialConvergence
