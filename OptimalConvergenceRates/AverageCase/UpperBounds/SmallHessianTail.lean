import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarShiftWeighted
import OptimalConvergenceRates.AverageCase.UpperBounds.CriticalHessianTopology

/-!
# Weighted raw small-Hessian tails

Nonnegative and real-integral interfaces for the raw Kostlan small-Hessian estimate.
-/

open MeasureTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The raw tail contract supplied by the chart detector and Gaussian jet computation.
The final proof uses the instances `q = 0` and `q = 4`. -/
def HasWeightedSmallHessianTail (n D q : ℕ) : Prop := by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ eps : ℝ, 0 < eps →
    Integrable
      (fun G : Form n D ↦
        G.bwNorm ^ q * if SmallCriticalHessian G eps then 1 else 0)
      (law n D) ∧
    ∫ G : Form n D,
        (G.bwNorm ^ q * if SmallCriticalHessian G eps then 1 else 0) ∂(law n D) ≤
      C * eps ^ 2

/-- Exactly the two weighted raw tails consumed by normalization. -/
def HasRequiredRawSmallHessianTails (n D : ℕ) : Prop :=
  HasWeightedSmallHessianTail n D 0 ∧ HasWeightedSmallHessianTail n D 4


/-- The nonnegative weighted event integrand used by the detector and Fatou argument. -/
def weightedSmallHessianIntegrand (n D q : ℕ) (eps : ℝ) (G : Form n D) : ℝ := by
  classical
  exact G.bwNorm ^ q * if SmallCriticalHessian G eps then 1 else 0

theorem measurable_weightedSmallHessianIntegrand (n D q : ℕ) (eps : ℝ) :
    Measurable (weightedSmallHessianIntegrand n D q eps) := by
  classical
  unfold weightedSmallHessianIntegrand
  exact (Form.measurable_bwNorm.pow_const q).mul
    (Measurable.ite (measurableSet_rawSmallHessianEvent n D eps)
      measurable_const measurable_const)

theorem weightedSmallHessianIntegrand_nonneg (n D q : ℕ) (eps : ℝ)
    (G : Form n D) : 0 ≤ weightedSmallHessianIntegrand n D q eps G := by
  classical
  by_cases h : SmallCriticalHessian G eps <;>
    simp [weightedSmallHessianIntegrand, h, pow_nonneg (Form.bwNorm_nonneg G)]

/-- Detector-friendly formulation of a weighted raw tail, entirely in `ENNReal`. -/
def HasLIntegralWeightedSmallHessianTail (n D q : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ eps : ℝ, 0 < eps →
    ∫⁻ G : Form n D,
        ENNReal.ofReal (weightedSmallHessianIntegrand n D q eps G) ∂(law n D) ≤
      ENNReal.ofReal (C * eps ^ 2)

/-- A finite nonnegative lintegral tail supplies both real integrability and the real
integral estimate consumed by normalization. -/
theorem hasWeightedSmallHessianTail_of_lintegral {n D q : ℕ}
    (h : HasLIntegralWeightedSmallHessianTail n D q) :
    HasWeightedSmallHessianTail n D q := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, ?_⟩
  intro eps heps
  let f := weightedSmallHessianIntegrand n D q eps
  have hfmeas : Measurable f := measurable_weightedSmallHessianIntegrand n D q eps
  have hfnn (G : Form n D) : 0 ≤ f G :=
    weightedSmallHessianIntegrand_nonneg n D q eps G
  have hlin := hbound eps heps
  have hfinite : ∫⁻ G : Form n D, ENNReal.ofReal ‖f G‖ ∂(law n D) < ⊤ := by
    have heq : (fun G : Form n D ↦ ENNReal.ofReal ‖f G‖) =
        (fun G ↦ ENNReal.ofReal (f G)) := by
      funext G
      rw [Real.norm_eq_abs, abs_of_nonneg (hfnn G)]
    rw [heq]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hfint : Integrable f (law n D) :=
    ⟨hfmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).2 hfinite⟩
  have hreal : ∫ G : Form n D, f G ∂(law n D) ≤ C * eps ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfnn)
      hfmeas.aestronglyMeasurable]
    have htop : (∫⁻ G : Form n D, ENNReal.ofReal (f G) ∂(law n D)) ≠ ⊤ :=
      ne_of_lt (hlin.trans_lt ENNReal.ofReal_lt_top)
    have htoReal := (ENNReal.toReal_le_toReal htop ENNReal.ofReal_ne_top).2 hlin
    simpa [ENNReal.toReal_ofReal (mul_nonneg hC.le (sq_nonneg eps))] using htoReal
  change Integrable (weightedSmallHessianIntegrand n D q eps) (law n D) ∧
    ∫ G : Form n D, weightedSmallHessianIntegrand n D q eps G ∂(law n D) ≤
      C * eps ^ 2
  exact ⟨hfint, hreal⟩

/-- The two nonnegative tails needed by normalization and no others. -/
def HasRequiredLIntegralSmallHessianTails (n D : ℕ) : Prop :=
  HasLIntegralWeightedSmallHessianTail n D 0 ∧
    HasLIntegralWeightedSmallHessianTail n D 4

theorem hasRequiredRawSmallHessianTails_of_lintegral {n D : ℕ}
    (h : HasRequiredLIntegralSmallHessianTails n D) :
    HasRequiredRawSmallHessianTails n D :=
  ⟨hasWeightedSmallHessianTail_of_lintegral h.1,
    hasWeightedSmallHessianTail_of_lintegral h.2⟩


end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
