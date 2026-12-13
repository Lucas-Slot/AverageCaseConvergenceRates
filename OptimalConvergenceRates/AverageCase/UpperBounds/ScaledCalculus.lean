import OptimalConvergenceRates.AverageCase.UpperBounds.NormalizedTail

/-!
# Scale-aware derivative bookkeeping

Finite-order derivative bounds with either order-dependent or uniform inverse-scale budgets.
-/

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- A compact contract for order-dependent derivative bounds of the form `C * t⁻ʲ` through
order `q`.  This is useful for the local quadratic factors before they are combined with the
exterior square-root factor. -/
def HasScaledDerivativeBounds (q : ℕ) (t C : ℝ) (derivNorm : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ q → derivNorm j * t ^ j ≤ C

theorem HasScaledDerivativeBounds.mono {q q' : ℕ} {t C : ℝ} {ν : ℕ → ℝ}
    (h : HasScaledDerivativeBounds q t C ν) (hqq' : q' ≤ q) :
    HasScaledDerivativeBounds q' t C ν := by
  intro j hj
  exact h j (hj.trans hqq')

theorem HasScaledDerivativeBounds.bound {q j : ℕ} {t C : ℝ} {ν : ℕ → ℝ}
    (h : HasScaledDerivativeBounds q t C ν) (ht : 0 < t) (hj : j ≤ q) :
    ν j ≤ C / t ^ j := by
  rw [le_div_iff₀ (pow_pos ht j)]
  exact h j hj

/-- A single inverse-scale budget valid simultaneously through order `q`.  The exponent is
independent of the derivative order.  This is the right final interface for the patched factor
vector, whose exterior square-root coordinate costs `t⁻³ᵐ` uniformly through order `2m`. -/
def HasUniformScaleDerivativeBounds (q exponent : ℕ) (t C : ℝ)
    (derivNorm : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ q → derivNorm j * t ^ exponent ≤ C

theorem HasUniformScaleDerivativeBounds.mono {q q' exponent : ℕ}
    {t C : ℝ} {ν : ℕ → ℝ}
    (h : HasUniformScaleDerivativeBounds q exponent t C ν) (hqq' : q' ≤ q) :
    HasUniformScaleDerivativeBounds q' exponent t C ν := by
  intro j hj
  exact h j (hj.trans hqq')

theorem HasUniformScaleDerivativeBounds.bound {q exponent j : ℕ}
    {t C : ℝ} {ν : ℕ → ℝ}
    (h : HasUniformScaleDerivativeBounds q exponent t C ν)
    (ht : 0 < t) (hj : j ≤ q) :
    ν j ≤ C / t ^ exponent := by
  rw [le_div_iff₀ (pow_pos ht exponent)]
  exact h j hj

/-- At Boolean depth twelve, a uniform `3m` patch budget gives exactly the curvature power
`36` required by the exponent-five assembly. -/
theorem HasUniformScaleDerivativeBounds.order_twentyFour_le
    {t C : ℝ} {ν : ℕ → ℝ}
    (h : HasUniformScaleDerivativeBounds (2 * 12) (3 * 12) t C ν)
    (ht : 0 < t) : ν 24 ≤ C / t ^ 36 := by
  simpa using h.bound ht (j := 24) (by norm_num)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
