/-
  The deterministic conditioned sphere-SOS certificate contract.
-/
import OptimalConvergenceRates.AverageCase.UpperBounds.IteratedKernelPolynomial
import OptimalConvergenceRates.AverageCase.SphereGap
import OptimalConvergenceRates.QuarticConvergence.Sphere.FixedDegree

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan
open QuarticConvergence

/-- The finite-order conditioned certificate at the parameters used for exponent five:
12 Boolean-filter steps, 24 derivatives, curvature power 36, and order power 24. -/
def HasConditionedCertificateExponentFive (n D : ℕ) : Prop :=
  ∃ C t₀ : ℝ, ∃ s₀ : ℕ,
    0 < C ∧ 0 < t₀ ∧ 0 < s₀ ∧
    ∀ (G : Form n D) (t : ℝ) (s : ℕ),
      G.bwNorm = 1 → ¬ SmallCriticalHessian G t →
      0 < t → t < t₀ → s₀ ≤ s →
      sphereSOSError G.toMvPolynomial s ≤ C / (t ^ 36 * (s : ℝ) ^ 24)

/-- Quartic-rate fallback used only on the normalized bad event. -/
def HasQuarticFallback (n D : ℕ) : Prop :=
  ∃ C : ℝ, ∃ s₀ : ℕ, 0 < C ∧ 0 < s₀ ∧
    ∀ (G : Form n D) (s : ℕ), s₀ ≤ s →
      sphereSOSError G.toMvPolynomial s ≤ C * G.bwNorm / (s : ℝ) ^ 4

/-- The repository's existing fixed-degree quartic-rate theorem supplies the fallback required
by the average-case argument.  The shared coefficient estimate converts sphere oscillation to
the Bombieri--Weyl radius. -/
theorem hasQuarticFallback {n D : ℕ} (hn : 3 ≤ n) : HasQuarticFallback n D := by
  obtain ⟨C, s₀, hC, hs₀, hcert⟩ := quarticSphereFixedDegreeCertificate (d := D) hn
  let B := Form.coefficientRadiusBound n D
  have hB : 0 < B := Form.coefficientRadiusBound_pos n D
  refine ⟨C * (2 * B), s₀, mul_pos hC (mul_pos (by norm_num) hB), hs₀, ?_⟩
  intro G s hs
  have hspos : 0 < s := hs₀.trans_le hs
  have hcertificate := hcert G.toMvPolynomial s G.toMvPolynomial_totalDegree_le hs
  have herr := sphereSOSError_le_of_certificate G.toMvPolynomial
    (C * (spherePolyMax G.toMvPolynomial - spherePolyMin G.toMvPolynomial) /
      (s : ℝ) ^ 4)
    (sphereSet_nonempty (by omega)) hcertificate
  have hosc : spherePolyOscillation G.toMvPolynomial ≤ (2 * B) * G.bwNorm := by
    exact G.spherePolyOscillation_toMvPolynomial_le_bwNorm (by omega)
  calc
    sphereSOSError G.toMvPolynomial s ≤
        C * spherePolyOscillation G.toMvPolynomial / (s : ℝ) ^ 4 := by
      simpa [spherePolyOscillation] using herr
    _ ≤ C * ((2 * B) * G.bwNorm) / (s : ℝ) ^ 4 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hosc hC.le) (by positivity)
    _ = (C * (2 * B)) * G.bwNorm / (s : ℝ) ^ 4 := by ring

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
