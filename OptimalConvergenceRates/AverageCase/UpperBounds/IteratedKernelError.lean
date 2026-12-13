import OptimalConvergenceRates.AverageCase.UpperBounds.IteratedKernelFilter

/-!
# Iterating a two-derivative kernel error bound

This module contains the abstract induction behind the order-`m` Boolean filter. If one
application of `I - K` costs two derivatives and gains a factor `rho`, then its `m`-fold
iterate gains `rho^m` and costs exactly `2m` derivatives.
-/

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- Iteration of a two-step seminorm estimate. -/
theorem seminorm_iterate_twoStep_le {A : Type} (R : A → A) (seminorm : ℕ → A → ℝ)
    {rho : ℝ} (hrho : 0 ≤ rho)
    (hstep : ∀ (j : ℕ) (f : A), seminorm j (R f) ≤ rho * seminorm (j + 2) f)
    (m j : ℕ) (f : A) :
    seminorm j ((R^[m]) f) ≤ rho ^ m * seminorm (j + 2 * m) f := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      calc
        seminorm j (R ((R^[m]) f)) ≤
            rho * seminorm (j + 2) ((R^[m]) f) := hstep j _
        _ ≤ rho * (rho ^ m * seminorm ((j + 2) + 2 * m) f) :=
          mul_le_mul_of_nonneg_left (ih (j + 2)) hrho
        _ = rho ^ (m + 1) * seminorm (j + 2 * (m + 1)) f := by
          have hidx : (j + 2) + 2 * m = j + 2 * (m + 1) := by omega
          rw [hidx, pow_succ]
          ring

/-- The Boolean-filter residual inherits the iterated two-step estimate. -/
theorem seminorm_booleanResidual_le {A : Type} [AddCommGroup A]
    (K : A → A) (seminorm : ℕ → A → ℝ) {rho : ℝ} (hrho : 0 ≤ rho)
    (hstep : ∀ (j : ℕ) (f : A),
      seminorm j (kernelResidual K f) ≤ rho * seminorm (j + 2) f)
    (m : ℕ) (f : A) :
    seminorm 0 (f - booleanIterate K m f) ≤ rho ^ m * seminorm (2 * m) f := by
  rw [booleanResidual_eq_iterate]
  simpa using seminorm_iterate_twoStep_le (kernelResidual K) seminorm hrho hstep m 0 f

/-- Arithmetic form used for a kernel step of size `C / k²`. -/
theorem seminorm_booleanResidual_invPow_le {A : Type} [AddCommGroup A]
    (K : A → A) (seminorm : ℕ → A → ℝ) {C k : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k)
    (hstep : ∀ (j : ℕ) (f : A),
      seminorm j (kernelResidual K f) ≤ (C / k ^ 2) * seminorm (j + 2) f)
    (m : ℕ) (f : A) :
    seminorm 0 (f - booleanIterate K m f) ≤
      C ^ m / k ^ (2 * m) * seminorm (2 * m) f := by
  have h := seminorm_booleanResidual_le K seminorm (div_nonneg hC (le_of_lt (pow_pos hk 2)))
    hstep m f
  calc
    seminorm 0 (f - booleanIterate K m f) ≤
        (C / k ^ 2) ^ m * seminorm (2 * m) f := h
    _ = C ^ m / k ^ (2 * m) * seminorm (2 * m) f := by
      rw [div_pow]
      congr 2
      rw [← pow_mul]

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
