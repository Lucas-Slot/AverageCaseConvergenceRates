import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveStationarySection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPlanarResidual

/-! The finite-dimensional data defining a normalized physical observation. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev ObservationHardFrame (h : ℕ) :=
  (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)

abbrev ObservationBlock (h : ℕ) := (Fin 2 → ℂ) × (Fin (1 + h) → ℂ)

def physicalObservationFrame {h : ℕ} (U : ChartFrame (3 + h)) {a δ : ℝ}
    (ha : a ≠ 0) (hδ : δ ≠ 0) (N : ObservationHardFrame h) :=
  (coordinateFlagFrame (sampledBlockFrame a δ ha hδ N)).trans U

def physicalObservationPoint {h : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0) (N : ObservationHardFrame h) (z : ObservationBlock h) :=
  realSlice p + complexFrame (physicalObservationFrame U ha hδ N) (packFlagProduct h z)

/-- The original homogeneous form evaluated in the normalized physical block. -/
def physicalObservationObjective {h d : ℕ} (F : Form ((3 + h) + 1) (2 * d))
    (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h)) {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : ObservationHardFrame h) (z : ObservationBlock h) :=
  ((2 / (δ ^ 2 * a ^ 4) : ℝ) : ℂ) * centeredChart F (physicalObservationPoint p U ha hδ N z)

/-- Geometric tests at one shell radius and hard-frame witness. -/
structure PhysicalObservationTests {h d : ℕ} (F : Form ((3 + h) + 1) (2 * d))
    (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h)) {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : ObservationHardFrame h) (r K Z S M V : ℝ) : Prop where
  hard_bound : ∀ w, ‖N w‖ ≤ K * a * ‖w‖
  frame_bound : ∀ i j, |physicalObservationFrame U ha hδ N (Pi.single j 1) i| ≤ Z
  denominator : ∀ z ∈ ball 0 S, 1 / 2 ≤ ‖chartDenominator (physicalObservationPoint p U ha hδ N z)‖
  amplitude : ∀ z ∈ ball 0 S, ‖physicalObservationObjective F p U ha hδ N z‖ ≤ M
  gradient : ‖fiberGradient (physicalObservationObjective F p U ha hδ N) 0‖ ≤ M * (r / a) ^ 2
  hessian : ‖fiberHessian (physicalObservationObjective F p U ha hδ N) 0 - diagonalHessian (1 + h) 2‖ ≤
    min (M * (r / a)) (1 / 8)
  mixed : ∀ u : Fin 2 → ℂ, ‖hardGradientEval _ (1 + h)
    ((fderiv ℂ (fderiv ℂ (physicalObservationObjective F p U ha hδ N)) 0) (u, 0))‖ ≤ M * (r / a) * ‖u‖
  real_soft : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 8 * (r / a) →
    (physicalObservationObjective F p U ha hδ N (realSlice x, 0)).re ≤ V * (r / a) ^ 4

def physicalObservationDomain {h d : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    {δ : ℝ} (hδ : δ ≠ 0) (r l K Z S M V : ℝ) : Set (Form ((3 + h) + 1) (2 * d)) :=
  {F | ∃ (a : ℝ) (ha : 0 < a) (N : ObservationHardFrame h), l ≤ a ∧ a ≤ 2 * l ∧
    PhysicalObservationTests F p U ha.ne' hδ N r K Z S M V}

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
