import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.JacobianColumns
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.ProjectedJacobian

/-! Nonsingularity of the moving-family derivative in all ordinary coefficient dimensions. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan

theorem movingCoefficientDerivative_det_ne_zero {h d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    (movingCoefficientDerivative (h := h) hd c).det ≠ 0 := by
  let A := movingCoefficientDerivative (h := h) hd c
  have hd' : 4 ≤ 2*d := by omega
  let I := MonomialIndex (4+h) (2*d)
  have he (z : Form (4+h) (2*d)) : z = ∑ a : I, z a • Pi.single a (1:ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  have hAz (z : Form (4+h) (2*d)) (j : I) :
      A z j = ∑ a : I, z a * (A (Pi.single a 1) j) := by
    conv_lhs => rw [he z]
    simp [map_sum, map_smul, Finset.sum_apply]
  have hcol (m b : Motion h) :
      A (Pi.single (m.index hd') 1) (b.index hd') = if m=b then m.diagonal c else 0 := by
    dsimp only [A]
    rw [derivative_motion_axis]
    exact column_projected hd c m b
  have hk (z : Form (4+h) (2*d)) (hz : A z = 0) : z = 0 := by
    have hzM (b : Motion h) : z (b.index hd') = 0 := by
      have hh := hAz z (b.index hd')
      rw [hz, Pi.zero_apply, sum_eq_single (b.index hd'), hcol, if_pos rfl] at hh
      · exact (mul_eq_zero.mp hh.symm).resolve_right (b.diagonal_pos hc).ne'
      · intro a _ hab
        by_cases ha : retained a
        · rw [show A (Pi.single a 1) = Pi.single a 1 from derivative_retained_axis hd c a ha]
          simp [Pi.single_apply, hab, Ne.symm hab]
        · obtain ⟨m,rfl⟩ := exists_motion_of_not_retained hd' a ha
          have hmb : m ≠ b := fun he ↦ hab (congrArg (Motion.index hd') he)
          rw [hcol, if_neg hmb, mul_zero]
      · simp
    funext a
    by_cases ha : retained a
    · have hh := hAz z a
      rw [hz, Pi.zero_apply, sum_eq_single a] at hh
      · simpa [A, derivative_retained_axis hd c a ha] using hh.symm
      · intro b _ hba
        by_cases hb : retained b
        · rw [show A (Pi.single b 1) = Pi.single b 1 from derivative_retained_axis hd c b hb]
          simp [Pi.single_apply, hba, Ne.symm hba]
        · obtain ⟨m,rfl⟩ := exists_motion_of_not_retained hd' b hb
          rw [hzM, zero_mul]
      · simp
    · obtain ⟨m,rfl⟩ := exists_motion_of_not_retained hd' a ha
      exact hzM m
  have hi : Function.Injective A.toLinearMap := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hk)
  exact (LinearEquiv.ofBijective A.toLinearMap ⟨hi, LinearMap.surjective_of_injective hi⟩).isUnit_det'.ne_zero

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
