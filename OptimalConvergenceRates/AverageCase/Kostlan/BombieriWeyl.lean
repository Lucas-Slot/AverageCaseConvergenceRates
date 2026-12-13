/-
  OptimalConvergenceRates/AverageCase/Kostlan/BombieriWeyl.lean

  Bombieri--Weyl norm and normalization in ordinary Kostlan coordinates.
-/
import OptimalConvergenceRates.AverageCase.Kostlan.Law

open Finset MeasureTheory
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan
namespace Form

/-- The Bombieri--Weyl norm in ordinary monomial coordinates. -/
def bwNorm {n D : ℕ} (G : Form n D) : ℝ :=
  Real.sqrt (∑ a, G a ^ 2 / (variance a : ℝ))

theorem continuous_bwNorm {n D : ℕ} : Continuous (@bwNorm n D) := by
  unfold bwNorm
  fun_prop

theorem measurable_bwNorm {n D : ℕ} : Measurable (@bwNorm n D) :=
  continuous_bwNorm.measurable

theorem bwNorm_nonneg {n D : ℕ} (G : Form n D) : 0 ≤ G.bwNorm :=
  Real.sqrt_nonneg _

theorem bwNorm_sq {n D : ℕ} (G : Form n D) :
    G.bwNorm ^ 2 = ∑ a, G a ^ 2 / (variance a : ℝ) := by
  unfold bwNorm
  apply Real.sq_sqrt
  exact Finset.sum_nonneg fun a _ ↦
    div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)

/-- Each ordinary coefficient is controlled by the Bombieri--Weyl norm with its Kostlan
variance as weight. -/
theorem abs_apply_le_bwNorm_mul_sqrt_variance {n D : ℕ}
    (G : Form n D) (a : MonomialIndex n D) :
    |G a| ≤ G.bwNorm * Real.sqrt (variance a : ℝ) := by
  have hv : 0 < (variance a : ℝ) := NNReal.coe_pos.mpr (variance_pos a)
  have hterm : G a ^ 2 / (variance a : ℝ) ≤ G.bwNorm ^ 2 := by
    rw [bwNorm_sq]
    exact Finset.single_le_sum
      (fun b _ ↦ div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)) (Finset.mem_univ a)
  have hsq : G a ^ 2 ≤ G.bwNorm ^ 2 * (variance a : ℝ) :=
    (div_le_iff₀ hv).mp hterm
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg G.bwNorm),
    Real.sqrt_sq (bwNorm_nonneg G)] at hsqrt
  simpa [mul_comm] using hsqrt

/-- A positive dimension- and degree-dependent coefficient constant. -/
def coefficientRadiusBound (n D : ℕ) : ℝ :=
  1 + ∑ a : MonomialIndex n D, Real.sqrt (variance a : ℝ)

theorem coefficientRadiusBound_pos (n D : ℕ) : 0 < coefficientRadiusBound n D := by
  unfold coefficientRadiusBound
  have : 0 ≤ ∑ a : MonomialIndex n D, Real.sqrt (variance a : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  linarith

/-- The ordinary coefficient `ℓ¹` norm is controlled linearly by the Bombieri--Weyl norm. -/
theorem coeffL1_le_bwNorm_mul_coefficientRadiusBound {n D : ℕ} (G : Form n D) :
    G.coeffL1 ≤ G.bwNorm * coefficientRadiusBound n D := by
  have hsum : G.coeffL1 ≤
      G.bwNorm * ∑ a : MonomialIndex n D, Real.sqrt (variance a : ℝ) := by
    rw [coeffL1, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ abs_apply_le_bwNorm_mul_sqrt_variance G a
  calc
    G.coeffL1 ≤ G.bwNorm * ∑ a : MonomialIndex n D, Real.sqrt (variance a : ℝ) := hsum
    _ ≤ G.bwNorm * coefficientRadiusBound n D := by
      apply mul_le_mul_of_nonneg_left _ (bwNorm_nonneg G)
      simp [coefficientRadiusBound]

/-- Bombieri--Weyl normalization, totalized to zero at the zero form. -/
def bwNormalize {n D : ℕ} (G : Form n D) : Form n D :=
  fun a ↦ G a / G.bwNorm

theorem measurable_bwNormalize {n D : ℕ} : Measurable (@bwNormalize n D) := by
  apply Measurable.of_eval
  intro a
  exact (measurable_pi_apply a).div measurable_bwNorm

@[simp]
theorem bwNormalize_apply {n D : ℕ} (G : Form n D) (a : MonomialIndex n D) :
    G.bwNormalize a = G a / G.bwNorm := rfl

@[simp]
theorem bwNormalize_zero {n D : ℕ} :
    bwNormalize (0 : Form n D) = 0 := by
  ext a
  simp [bwNormalize]

theorem bwNormalize_eq_inv_smul {n D : ℕ} (G : Form n D) :
    G.bwNormalize = G.bwNorm⁻¹ • G := by
  ext a
  simp [bwNormalize, Pi.smul_apply, div_eq_inv_mul]

/-- Normalizing a form of positive Bombieri--Weyl norm produces a unit form. -/
theorem bwNorm_bwNormalize_of_pos {n D : ℕ} (G : Form n D) (hG : 0 < G.bwNorm) :
    G.bwNormalize.bwNorm = 1 := by
  unfold bwNorm
  have hsum :
      (∑ a : MonomialIndex n D,
          (G a / G.bwNorm) ^ 2 / (variance a : ℝ)) = 1 := by
    calc
      (∑ a : MonomialIndex n D,
          (G a / G.bwNorm) ^ 2 / (variance a : ℝ)) =
          (∑ a : MonomialIndex n D, G a ^ 2 / (variance a : ℝ)) / G.bwNorm ^ 2 := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro a _
            field_simp [hG.ne', variance_ne_zero a]
      _ = 1 := by
        rw [← bwNorm_sq]
        field_simp [hG.ne']
  simpa [bwNormalize, hsum]

/-- Scaling the normalized form by its positive Bombieri--Weyl radius recovers the form. -/
theorem bwNorm_smul_bwNormalize {n D : ℕ} (G : Form n D) (hG : 0 < G.bwNorm) :
    G.bwNorm • G.bwNormalize = G := by
  ext a
  change G.bwNorm * (G a / G.bwNorm) = G a
  field_simp [ne_of_gt hG]

/-- The totalized normalization always has Bombieri--Weyl norm at most one. -/
theorem bwNorm_bwNormalize_le_one {n D : ℕ} (G : Form n D) :
    G.bwNormalize.bwNorm ≤ 1 := by
  by_cases hG : G.bwNorm = 0
  · have hzero : G.bwNormalize = 0 := by
      ext a
      simp [bwNormalize, hG]
    rw [hzero]
    simp [bwNorm]
  · rw [bwNorm_bwNormalize_of_pos G
      (lt_of_le_of_ne (bwNorm_nonneg G) (Ne.symm hG))]

end Form

/-- The law of a Bombieri--Weyl-normalized Kostlan form. -/
def normalizedLaw (n D : ℕ) : Measure (Form n D) :=
  (law n D).map Form.bwNormalize

instance instIsProbabilityMeasureNormalizedLaw (n D : ℕ) :
    IsProbabilityMeasure (normalizedLaw n D) := by
  unfold normalizedLaw
  infer_instance

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
