import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.Factorization
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.RateScaling
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.NormPositivity

/-!
# Cube convergence from the Hessian at every local minimum

Let `f(y) = p(cos(2πy₁), …, cos(2πyₙ))` on the probability torus `(ℝ/ℤ)^n`.
`CubeLiftLocalMinHessian p t` says that at every local minimum of `f`, the real
periodic lift satisfies `D²f(y)[v,v] ≥ t * ∑i vᵢ²` at every representative `y`.
The hypothesis covers positive local minima as well as global minima. It imposes
no separate radius, gap, finiteness, or separation assumption.

The theorems use the full weighted certificate degree `R`: each term
`σJ * ∏j∈J (1-Xⱼ²)` in the cube Schmüdgen preordering has total degree at most `R`.
Their common starting degree is `2*n*max 1 D`, independent of `t`. The explicit
equality `lasserre_bound_box_preo p R = (b : WithBot ℝ)` establishes a real hierarchy
value. The gap from `polyMin p`, the actual minimum on `[-1,1]^n`, is bounded by
`A / t^(11*n+3) * exp(-c*(R*t^3)^(1-ξ))` for `0<t≤1` and `0<ξ≤1/2`.

`cubeFourierNorm p` is the sum of absolute Fourier coefficients of `f`, computed
with probability Haar measure. `polySupNorm p` is `sup {|p(x)| : x ∈ [-1,1]^n}`.
The centered Fourier budget is `U=2*cubeFourierNorm p`, or
`U=2*sqrt((2D+1)^n)*polySupNorm p`. Uniform budget versions replace these norms by
an upper bound `W` or `M`. The Hessian parameter `t` is never rescaled.

The definitions below depend only on `n,D,U,ξ`, not on the polynomial or `t`.
Writing `η=ξ/(1-ξ)`, they substitute fixed factor budgets `K,Cg,B` into the checked
generic rate. In those formulas, `L=gevreyRateScale B η`,
`c=(1/(4*n*L))^(1-ξ)`, and
`H=2*n*(3+D+2*B*(2*(n+1))^(1+η))`. The final amplitude is
`A=max (gevreyRateAmplitude n K Cg B η) (U*exp(c*H^(1-ξ)))`.
The second term covers the initial degrees using a certificate with gap at most `U`.
The fixed budgets come from whitening near all local minima, packing, and the
exterior factor; their finite formulas contain no unspecified existence constants.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

/-- Fixed amplitude, including the uniform cost of the initial certificate degrees. -/
def hessianInvariantAmplitude (n D : ℕ) (U ξ : ℝ) : ℝ :=
  let η := ξ / (1 - ξ)
  let K := hessianFactorCount n D U
  let Cg := hessianInvariantFactorAmplitude n D U η
  let B := hessianInvariantFactorBase n D U η
  uniformRateAmplitude n D U ξ K Cg B

/-- Fixed positive coefficient multiplying `(R*t^3)^(1-ξ)` in the exponential. -/
def hessianInvariantDecay (n D : ℕ) (U ξ : ℝ) : ℝ :=
  let η := ξ / (1 - ξ)
  let B := hessianInvariantFactorBase n D U η
  uniformDecayConstant n ξ B

theorem hessianInvariantAmplitude_pos {n : ℕ} (D : ℕ) {U ξ : ℝ}
    (hn : 1 ≤ n) (hU : 0 < U) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2) :
    0 < hessianInvariantAmplitude n D U ξ :=
  uniformRateAmplitude_pos hn (hessianFactorCount_pos n D hU.le)
    (hessianInvariantFactorAmplitude_pos n D U (gevreyExcess ξ))
    (hessianInvariantFactorBase_pos n D U (gevreyExcess ξ)) hξ₀ hξ₁

theorem hessianInvariantDecay_pos {n : ℕ} (D : ℕ) (U ξ : ℝ) (hn : 1 ≤ n) :
    0 < hessianInvariantDecay n D U ξ :=
  uniformDecayConstant_pos ξ hn (hessianInvariantFactorBase_pos n D U (gevreyExcess ξ))

variable {n D R : ℕ} {U t ξ : ℝ}

/-- Common hierarchy theorem with a positive budget for the centered Fourier norm. -/
theorem hessianInvariant_hierarchy_budget (p : MvPolynomial (Fin n) ℝ)
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hcond : CubeLiftLocalMinHessian p t)
    (hU : 0 < U) (hbudget : centeredCubeFourierNorm p ≤ U)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * max 1 D ≤ R) :
    let A := hessianInvariantAmplitude n D U ξ
    let c := hessianInvariantDecay n D U ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A / t ^ (11 * n + 3) *
        Real.exp (-c * ((R : ℝ) * t ^ 3) ^ (1 - ξ)) := by
  obtain ⟨N, g, hNK, hG, hfactor⟩ := hcond.exists_gevrey_factors hD hU ht ht₁
    (gevreyExcess_pos hξ₀ hξ₁) hbudget
  exact uniformFactors_hierarchy_rate p g hn hD hU hbudget
    (hessianFactorCount_pos n D hU.le)
    (hessianInvariantFactorAmplitude_pos n D U (gevreyExcess ξ))
    (hessianInvariantFactorBase_pos n D U (gevreyExcess ξ))
    ht ht₁ hξ₀ hξ₁ hNK hG hfactor hR

/-! ## Fourier norm: a uniform budget and the exact norm -/

/-- One pair of constants for all polynomials with Fourier norm at most `W`. -/
theorem hessianInvariant_hierarchy_fourier_budget (p : MvPolynomial (Fin n) ℝ)
    {W : ℝ} (hn : 1 ≤ n) (hD : p.totalDegree ≤ D)
    (hcond : CubeLiftLocalMinHessian p t) (hW : 0 < W) (hbudget : cubeFourierNorm p ≤ W)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * max 1 D ≤ R) :
    let U := 2 * W
    let A := hessianInvariantAmplitude n D U ξ
    let c := hessianInvariantDecay n D U ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A / t ^ (11 * n + 3) *
        Real.exp (-c * ((R : ℝ) * t ^ 3) ^ (1 - ξ)) :=
  hessianInvariant_hierarchy_budget p hn hD hcond (by positivity)
    ((centeredCubeFourierNorm_le_two_mul p).trans
      (mul_le_mul_of_nonneg_left hbudget (by norm_num))) ht ht₁ hξ₀ hξ₁ hR

/-- Fourier-norm hierarchy rate with no separate positivity assumption on the norm. -/
theorem hessianInvariant_hierarchy_fourier (p : MvPolynomial (Fin n) ℝ)
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hcond : CubeLiftLocalMinHessian p t)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * max 1 D ≤ R) :
    let U := 2 * cubeFourierNorm p
    let A := hessianInvariantAmplitude n D U ξ
    let c := hessianInvariantDecay n D U ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A / t ^ (11 * n + 3) *
        Real.exp (-c * ((R : ℝ) * t ^ 3) ^ (1 - ξ)) :=
  hessianInvariant_hierarchy_fourier_budget p hn hD hcond
    (hcond.cubeFourierNorm_pos hn ht) le_rfl ht ht₁ hξ₀ hξ₁ hR

/-! ## Supremum norm on the cube: a uniform budget and the exact norm -/

/-- One pair of constants for all polynomials with cube supremum norm at most `M`. -/
theorem hessianInvariant_hierarchy_supNorm_budget (p : MvPolynomial (Fin n) ℝ)
    {M : ℝ} (hn : 1 ≤ n) (hD : p.totalDegree ≤ D)
    (hcond : CubeLiftLocalMinHessian p t) (hM : 0 < M) (hbudget : polySupNorm p ≤ M)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * max 1 D ≤ R) :
    let U := 2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * M
    let A := hessianInvariantAmplitude n D U ξ
    let c := hessianInvariantDecay n D U ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A / t ^ (11 * n + 3) *
        Real.exp (-c * ((R : ℝ) * t ^ 3) ^ (1 - ξ)) :=
  hessianInvariant_hierarchy_budget p hn hD hcond (by positivity)
    ((centeredCubeFourierNorm_le_two_sqrt_mul_polySupNorm p D hD).trans
      (mul_le_mul_of_nonneg_left hbudget (by positivity))) ht ht₁ hξ₀ hξ₁ hR

/-- Supremum-norm hierarchy rate with no separate positivity assumption on the norm. -/
theorem hessianInvariant_hierarchy_supNorm (p : MvPolynomial (Fin n) ℝ)
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hcond : CubeLiftLocalMinHessian p t)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hR : 2 * n * max 1 D ≤ R) :
    let U := 2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * polySupNorm p
    let A := hessianInvariantAmplitude n D U ξ
    let c := hessianInvariantDecay n D U ξ
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ A / t ^ (11 * n + 3) *
        Real.exp (-c * ((R : ℝ) * t ^ 3) ^ (1 - ξ)) :=
  hessianInvariant_hierarchy_supNorm_budget p hn hD hcond
    (hcond.polySupNorm_pos hn ht) le_rfl ht ht₁ hξ₀ hξ₁ hR

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
