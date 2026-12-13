import OptimalConvergenceRates.AverageCase.Kostlan.PowerMoments
import OptimalConvergenceRates.AverageCase.UpperBounds.SmallHessianTail

/-!
# Globalizing local weighted small-Hessian tails

The chart detector only has to establish the quadratic estimate on one fixed small interval.
Finite Kostlan radius moments extend that estimate to every positive threshold, which is the
form consumed by normalization.
-/

open MeasureTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- Small-threshold version of the nonnegative weighted raw tail. -/
def HasLocalLIntegralWeightedSmallHessianTail (n D q : ℕ) : Prop :=
  ∃ C eps₀ : ℝ, 0 < C ∧ 0 < eps₀ ∧
    ∀ eps : ℝ, 0 < eps → eps ≤ eps₀ →
      ∫⁻ G : Form n D,
          ENNReal.ofReal (weightedSmallHessianIntegrand n D q eps G) ∂(law n D) ≤
        ENNReal.ofReal (C * eps ^ 2)

/-- The weighted event integrand is pointwise bounded by the corresponding radius moment. -/
theorem ofReal_weightedSmallHessianIntegrand_le_bwNorm_pow
    (n D q : ℕ) (eps : ℝ) (G : Form n D) :
    ENNReal.ofReal (weightedSmallHessianIntegrand n D q eps G) ≤
      ENNReal.ofReal (G.bwNorm ^ q) := by
  classical
  by_cases h : SmallCriticalHessian G eps <;>
    simp [weightedSmallHessianIntegrand, h]

/-- A local quadratic weighted-tail estimate extends to all positive thresholds using the
finite `q`-th Kostlan radius moment. -/
theorem hasLIntegralWeightedSmallHessianTail_of_local {n D q : ℕ}
    (hlocal : HasLocalLIntegralWeightedSmallHessianTail n D q) :
    HasLIntegralWeightedSmallHessianTail n D q := by
  obtain ⟨C, eps₀, hC, heps₀, hlocal⟩ := hlocal
  let L : ENNReal := ∫⁻ G : Form n D, ENNReal.ofReal (G.bwNorm ^ q) ∂(law n D)
  have hLtop : L ≠ ⊤ := ne_of_lt (lintegral_bwNorm_pow_lt_top n D q)
  let B : ℝ := L.toReal / eps₀ ^ 2
  let C' : ℝ := max C B
  have hB : 0 ≤ B := div_nonneg ENNReal.toReal_nonneg (sq_nonneg eps₀)
  have hC' : 0 < C' := hC.trans_le (le_max_left C B)
  refine ⟨C', hC', ?_⟩
  intro eps heps
  by_cases hsmall : eps ≤ eps₀
  · exact (hlocal eps heps hsmall).trans <| ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_right (le_max_left C B) (sq_nonneg eps)
  · have heps₀eps : eps₀ < eps := lt_of_not_ge hsmall
    have hsquares : eps₀ ^ 2 ≤ eps ^ 2 := by nlinarith
    have hB_le : B ≤ C' := le_max_right C B
    have hLreal : L.toReal ≤ C' * eps ^ 2 := by
      calc
        L.toReal = B * eps₀ ^ 2 := by
          dsimp [B]
          field_simp
        _ ≤ B * eps ^ 2 := mul_le_mul_of_nonneg_left hsquares hB
        _ ≤ C' * eps ^ 2 := mul_le_mul_of_nonneg_right hB_le (sq_nonneg eps)
    calc
      ∫⁻ G : Form n D,
          ENNReal.ofReal (weightedSmallHessianIntegrand n D q eps G) ∂(law n D) ≤ L :=
        lintegral_mono fun G ↦
          ofReal_weightedSmallHessianIntegrand_le_bwNorm_pow n D q eps G
      _ = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hLtop).symm
      _ ≤ ENNReal.ofReal (C' * eps ^ 2) := ENNReal.ofReal_le_ofReal hLreal

/-- Exactly the two local weighted tails needed for the exponent-five normalization step. -/
def HasRequiredLocalLIntegralSmallHessianTails (n D : ℕ) : Prop :=
  HasLocalLIntegralWeightedSmallHessianTail n D 0 ∧
    HasLocalLIntegralWeightedSmallHessianTail n D 4

theorem hasRequiredLIntegralSmallHessianTails_of_local {n D : ℕ}
    (h : HasRequiredLocalLIntegralSmallHessianTails n D) :
    HasRequiredLIntegralSmallHessianTails n D :=
  ⟨hasLIntegralWeightedSmallHessianTail_of_local h.1,
    hasLIntegralWeightedSmallHessianTail_of_local h.2⟩

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
