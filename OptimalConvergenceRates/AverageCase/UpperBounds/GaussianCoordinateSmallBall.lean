import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarShiftSpectral

/-!
# Finite-dimensional Gaussian small-ball bounds

The chart detector needs the `r ^ d` contribution from the `d` independent gradient
coordinates.  This file proves that contribution directly from Mathlib's finite Gaussian
product measure and transports it to `stdGaussian` on Euclidean space.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Real

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The closed coordinate box of radius `r`. -/
def gaussianCoordinateBox (ι : Type*) [Fintype ι] (r : ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, |x i| ≤ r}

theorem standardGaussian_Icc_neg_self_real_le {r : ℝ} (hr : 0 ≤ r) :
    (ProbabilityTheory.gaussianReal 0 1).real (Icc (-r) r) ≤ 2 * r := by
  calc
    (ProbabilityTheory.gaussianReal 0 1).real (Icc (-r) r)
        ≤ max (r - (-r)) 0 := standardGaussian_Icc_le (-r) r
    _ = 2 * r := by rw [max_eq_left] <;> linarith

/-- A standard independent Gaussian vector lies in a coordinate box of radius `r` with
probability at most `(2r) ^ card ι`. -/
theorem gaussianProduct_coordinateBox_real_le (ι : Type*) [Fintype ι]
    {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1).real
        (gaussianCoordinateBox ι r) ≤ (2 * r) ^ Fintype.card ι := by
  classical
  rw [show gaussianCoordinateBox ι r =
      Set.univ.pi (fun _ : ι ↦ Icc (-r) r) by
    ext x
    simp only [gaussianCoordinateBox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_const, Set.mem_Icc, abs_le]]
  rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  calc
    ∏ i : ι, (ProbabilityTheory.gaussianReal 0 1).real (Icc (-r) r)
        ≤ ∏ _i : ι, (2 * r) := by
      exact Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg)
        (fun _ _ ↦ standardGaussian_Icc_neg_self_real_le hr)
    _ = (2 * r) ^ Fintype.card ι := by simp

theorem gaussianProduct_coordinateBox_le (ι : Type*) [Fintype ι]
    {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1)
        (gaussianCoordinateBox ι r) ≤
      ENNReal.ofReal ((2 * r) ^ Fintype.card ι) := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by simp)]
  rw [ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg (by norm_num) hr) _)]
  simpa [Measure.real] using gaussianProduct_coordinateBox_real_le ι hr

/-- A Euclidean ball is contained in the coordinate box with the same radius. -/
theorem abs_apply_le_of_euclideanNorm_le {d : ℕ} {x : Fin d → ℝ} {r : ℝ}
    (hx : euclideanNorm x ≤ r) : ∀ i, |x i| ≤ r := by
  intro i
  calc
    |x i| = √(x i ^ 2) := by rw [Real.sqrt_sq_eq_abs]
    _ ≤ √(∑ j, x j ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    _ ≤ r := hx

/-- The Euclidean small-ball probability for Mathlib's standard Gaussian is at most
`(2r)^d`.  The deliberately nonoptimal constant is sufficient for the chart detector. -/
theorem stdGaussian_euclideanNorm_le_real_le (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {z | euclideanNorm z ≤ r} ≤ (2 * r) ^ d := by
  have hmeas : MeasurableSet
      {z : EuclideanSpace ℝ (Fin d) | euclideanNorm z ≤ r} := by
    rw [show {z : EuclideanSpace ℝ (Fin d) | euclideanNorm z ≤ r} =
        Metric.closedBall 0 r by
      ext z
      rw [Metric.mem_closedBall, dist_zero_right]
      change euclideanNorm z.ofLp ≤ r ↔ ‖z‖ ≤ r
      rw [← norm_toLp_eq_euclideanNorm z.ofLp]]
    exact measurableSet_closedBall
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
  rw [Measure.real, Measure.map_apply (by fun_prop) hmeas]
  calc
    ((Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)
        (WithLp.toLp 2 ⁻¹' {z | euclideanNorm z ≤ r})).toReal
        ≤ ((Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)
          (gaussianCoordinateBox (Fin d) r)).toReal := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro x hx
      exact abs_apply_le_of_euclideanNorm_le hx
    _ ≤ (2 * r) ^ d := by
      simpa [Measure.real] using gaussianProduct_coordinateBox_real_le (Fin d) hr

theorem stdGaussian_euclideanNorm_le (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
        {z | euclideanNorm z ≤ r} ≤ ENNReal.ofReal ((2 * r) ^ d) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (pow_nonneg (mul_nonneg (by norm_num) hr) d)]
  exact stdGaussian_euclideanNorm_le_real_le d hr

/-- Scaling every standard Gaussian coordinate by `sigma > 0` divides the small-ball radius
by `sigma`. -/
theorem stdGaussian_scaled_euclideanNorm_le_real_le (d : ℕ) {sigma r : ℝ}
    (hsigma : 0 < sigma) (hr : 0 ≤ r) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {z | euclideanNorm (fun i ↦ sigma * z i) ≤ r} ≤
      (2 * (r / sigma)) ^ d := by
  rw [show {z : EuclideanSpace ℝ (Fin d) |
      euclideanNorm (fun i ↦ sigma * z i) ≤ r} =
      {z : EuclideanSpace ℝ (Fin d) | euclideanNorm z ≤ r / sigma} by
    ext z
    change euclideanNorm (fun i ↦ sigma * z i) ≤ r ↔ euclideanNorm z ≤ r / sigma
    rw [euclideanNorm_const_mul, abs_of_pos hsigma, le_div_iff₀ hsigma]
    simp [mul_comm]]
  exact stdGaussian_euclideanNorm_le_real_le d (div_nonneg hr hsigma.le)

theorem stdGaussian_scaled_euclideanNorm_le (d : ℕ) {sigma r : ℝ}
    (hsigma : 0 < sigma) (hr : 0 ≤ r) :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
        {z | euclideanNorm (fun i ↦ sigma * z i) ≤ r} ≤
      ENNReal.ofReal ((2 * (r / sigma)) ^ d) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (pow_nonneg (mul_nonneg (by norm_num) (div_nonneg hr hsigma.le)) d)]
  exact stdGaussian_scaled_euclideanNorm_le_real_le d hsigma hr

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
