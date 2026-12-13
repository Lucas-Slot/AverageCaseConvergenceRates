import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WeightedFlagFrames
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Uniform invertibility of the ambient frames sampled around an adapted witness basis. -/

noncomputable section

open Finset Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampleMatrix_norm {I : Type*} [Fintype I] [DecidableEq I] (K : Matrix I I ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hK : ∀ i j, |K i j| ≤ c) (v : I → ℝ) :
    ‖K.mulVec v‖ ≤ (Fintype.card I : ℝ) * c * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |∑ j, K i j * v j| ≤ _
  rw [mul_assoc]
  apply abs_finite_sum_bound
  intro j
  rw [abs_mul]
  exact mul_le_mul (hK i j) (norm_le_pi_norm v j) (abs_nonneg _) hc

/-- The diagonal of the displaced matrix is centered at one half. Uniform lower
and upper Lipschitz bounds give inverse frame control without a choice of QR coordinates. -/
theorem perturbed_frame {I : Type*} [Fintype I] [DecidableEq I] (D : Matrix I I ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hdim : (Fintype.card I : ℝ)*c ≤ 1/4)
    (hD : ∀ i j, |D i j| ≤ c) :
    ∃ K : (I → ℝ) ≃ₗ[ℝ] (I → ℝ),
      (∀ v, K v = (1/2 : ℝ) • v + D.mulVec v) ∧
      (∀ v, ‖K v‖ ≤ ‖v‖) ∧ (∀ v, ‖K.symm v‖ ≤ 4 * ‖v‖) := by
  let L : (I → ℝ) →ₗ[ℝ] (I → ℝ) := (1/2 : ℝ) • LinearMap.id + Matrix.toLin' D
  have he (v) : L v = (1/2 : ℝ) • v + D.mulVec v := rfl
  have hd (v) : ‖D.mulVec v‖ ≤ (1/4 : ℝ)*‖v‖ :=
    (sampleMatrix_norm D hc hD v).trans (mul_le_mul_of_nonneg_right hdim (norm_nonneg _))
  have hs (v : I → ℝ) : ‖(1/2 : ℝ) • v‖ = (1/2 : ℝ)*‖v‖ := by rw [norm_smul]; norm_num
  have hl (v) : ‖v‖ ≤ 4 * ‖L v‖ := by
    have H := norm_sub_le (L v) (D.mulVec v)
    rw [he, add_sub_cancel_right, hs] at H
    rw [he]
    linarith [hd v]
  have hi : Function.Injective L := by
    intro v w h
    have H := hl (v-w)
    rw [map_sub, h, sub_self, norm_zero, mul_zero] at H
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)
  let K := LinearEquiv.ofInjectiveEndo L hi
  refine ⟨K, he, ?_, ?_⟩
  · intro v
    change ‖L v‖ ≤ ‖v‖
    rw [he]
    apply (norm_add_le ..).trans
    rw [hs]
    linarith [hd v, norm_nonneg v]
  · intro v
    have H := hl (K.symm v)
    change ‖K.symm v‖ ≤ 4 * ‖K (K.symm v)‖ at H
    simpa using H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
