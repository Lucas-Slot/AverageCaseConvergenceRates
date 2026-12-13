import OptimalConvergenceRates.AverageCase.UpperBounds.IteratedKernelError

/-!
# The twelve-step Boolean filter used for exponent five

Specializing the general two-derivative induction to twelve iterations makes the two numbers
used downstream explicit: derivative order `24` and kernel decay `k⁻²⁴`. Combining this with
the quadratic-patch derivative scale `t⁻³⁶` gives the conditioned exponent-five error.
-/

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- Twelve Boolean steps turn a `k⁻²` one-step estimate into `k⁻²⁴`, using exactly
twenty-four derivatives. -/
theorem seminorm_booleanResidual_twelve_le {A : Type} [AddCommGroup A]
    (K : A → A) (seminorm : ℕ → A → ℝ) {C k : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k)
    (hstep : ∀ (j : ℕ) (f : A),
      seminorm j (kernelResidual K f) ≤ (C / k ^ 2) * seminorm (j + 2) f)
    (f : A) :
    seminorm 0 (f - booleanIterate K 12 f) ≤
      C ^ 12 / k ^ 24 * seminorm 24 f := by
  simpa using seminorm_booleanResidual_invPow_le K seminorm hC hk hstep 12 f

/-- Adding the scale-preserving quadratic-patch estimate produces exactly the
`t⁻³⁶ k⁻²⁴` residual required by the conditioned certificate. -/
theorem seminorm_booleanResidual_twelve_scaled_le {A : Type} [AddCommGroup A]
    (K : A → A) (seminorm : ℕ → A → ℝ) {A₀ C k t : ℝ}
    (_hA₀ : 0 ≤ A₀) (hC : 0 ≤ C) (hk : 0 < k) (ht : 0 < t)
    (hstep : ∀ (j : ℕ) (f : A),
      seminorm j (kernelResidual K f) ≤ (C / k ^ 2) * seminorm (j + 2) f)
    (f : A) (hscaled : seminorm 24 f ≤ A₀ / t ^ 36) :
    seminorm 0 (f - booleanIterate K 12 f) ≤
      (C ^ 12 * A₀) / (t ^ 36 * k ^ 24) := by
  calc
    seminorm 0 (f - booleanIterate K 12 f) ≤
        C ^ 12 / k ^ 24 * seminorm 24 f :=
      seminorm_booleanResidual_twelve_le K seminorm hC hk hstep f
    _ ≤ C ^ 12 / k ^ 24 * (A₀ / t ^ 36) := by
      exact mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = (C ^ 12 * A₀) / (t ^ 36 * k ^ 24) := by
      field_simp

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
