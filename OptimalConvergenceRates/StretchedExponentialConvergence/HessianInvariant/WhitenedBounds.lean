import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.WhitenedTaylor
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.HessianStability

/-!
# Fixed spectral bounds on the derived neighborhoods

The Fourier-derived Hessian Lipschitz bound makes the integrated Taylor matrix
close to half the center Hessian. Constant whitening therefore produces a fixed
spectral interval on the prescribed radius.
-/

noncomputable section

open Matrix Finset Set MeasureTheory
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

open AverageCase.UpperBounds

variable {n : ℕ}

theorem periodicHessianLowerBound_dot {p : MvPolynomial (Fin n) ℝ} {t : ℝ}
    {z : Fin n → ℝ} (h : PeriodicHessianLowerBound p t z) (v : Fin n → ℝ) :
    t * dotProduct v v ≤ dotProduct v ((hessianMatrix (periodicCosineLift p) z).mulVec v) := by
  rw [dotProduct_hessianMatrix_mulVec]
  simpa only [dotProduct, pow_two, iteratedFDeriv_two_apply] using h v

theorem hessianMatrix_posDef_of_lower {p : MvPolynomial (Fin n) ℝ} {t : ℝ}
    {z : Fin n → ℝ} (ht : 0 < t) (h : PeriodicHessianLowerBound p t z) :
    (hessianMatrix (periodicCosineLift p) z).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨hessianMatrix_isHermitian (contDiff_periodicCosineLift p 2) z, ?_⟩
  intro v hv
  have hvv : 0 < dotProduct v v := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff.mpr hv)
  simpa only [star_trivial] using
    (mul_pos ht hvv).trans_le (periodicHessianLowerBound_dot h v)

/-- Quadratic Taylor coefficients inherit the explicit Lipschitz perturbation budget. -/
theorem integratedHessianMatrix_sub_half_center_le
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {U : ℝ} (hU : 0 ≤ U) (hbudget : centeredCubeFourierNorm p ≤ U)
    (z v w : Fin n → ℝ) :
    |dotProduct w ((integratedHessianMatrix (periodicCosineLift p) z v).mulVec w) -
      (1 / 2 : ℝ) * dotProduct w ((hessianMatrix (periodicCosineLift p) z).mulVec w)| ≤
      (hessianLipschitzBudget n D U * ‖v‖) * dotProduct w w := by
  let H := hessianMatrix (periodicCosineLift p)
  let c := dotProduct w ((H z).mulVec w)
  let f : ℝ → ℝ := fun s ↦ (1 - s) * dotProduct w ((H (z + s • v)).mulVec w)
  let g : ℝ → ℝ := fun s ↦ (1 - s) * c
  have hcont : Continuous f := by
    dsimp [f, H]
    rw [show (fun s : ℝ ↦ (1 - s) *
        dotProduct w ((hessianMatrix (periodicCosineLift p) (z + s • v)).mulVec w)) =
        fun s ↦ (1 - s) * fderiv ℝ (fderiv ℝ (periodicCosineLift p))
          (z + s • v) w w by funext s; rw [dotProduct_hessianMatrix_mulVec]]
    exact (continuous_const.sub continuous_id).mul
      ((((continuous_second_fderiv (contDiff_periodicCosineLift p 2)).comp
        (by fun_prop)).clm_apply continuous_const).clm_apply continuous_const)
  have hf : IntegrableOn f (Icc (0 : ℝ) 1) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hg : IntegrableOn g (Icc (0 : ℝ) 1) :=
    ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
      |>.integrableOn_compact isCompact_Icc
  have hgi : (∫ s in Icc (0 : ℝ) 1, g s) = (1 / 2 : ℝ) * c := by
    dsimp [g]
    rw [integral_mul_const, integral_one_sub_Icc]
  rw [dotProduct_integratedHessianMatrix_mulVec (contDiff_periodicCosineLift p 2)]
  change |(∫ s in Icc (0 : ℝ) 1, f s) - (1 / 2 : ℝ) * c| ≤ _
  rw [← hgi, ← integral_sub hf hg, ← Real.norm_eq_abs]
  calc
    ‖∫ s in Icc (0 : ℝ) 1, f s - g s‖ ≤
        (hessianLipschitzBudget n D U * ‖v‖ * dotProduct w w) *
          volume.real (Icc (0 : ℝ) 1) := by
      apply norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
      intro s hs
      have hsabs : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
      have hone : |1 - s| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
        linarith [hs.1]
      have hsegment : ‖(z + s • v) - z‖ ≤ ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hsabs
      have hupper := hessianMatrix_quadratic_sub_le p hD hU hbudget z (z + s • v) w
      have hlower := hessianMatrix_quadratic_sub_le p hD hU hbudget (z + s • v) z w
      rw [norm_sub_rev z] at hlower
      have hquad : |dotProduct w ((H (z + s • v)).mulVec w) - c| ≤
          hessianLipschitzBudget n D U * ‖(z + s • v) - z‖ * dotProduct w w := by
        exact abs_le.mpr ⟨by dsimp [H, c]; linarith, hupper⟩
      have hww : 0 ≤ dotProduct w w := by
        simpa only [star_trivial] using dotProduct_self_star_nonneg w
      have hbound := hquad.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsegment (hessianLipschitzBudget_nonneg n D hU)) hww)
      change |(1 - s) * dotProduct w ((H (z + s • v)).mulVec w) - (1 - s) * c| ≤ _
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_right hone (abs_nonneg _)).trans (by simpa using hbound)
    _ = _ := by simp

/-- The whole patch has a fixed spectral interval after constant-center whitening. -/
theorem whitenedTaylorMatrix_hasQuadraticBounds
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {U t : ℝ} (hU : 0 ≤ U) (ht : 0 < t)
    (hbudget : centeredCubeFourierNorm p ≤ U) (z v : Fin n → ℝ)
    (hz : PeriodicHessianLowerBound p t z)
    (hv : ‖v‖ ≤ hessianRadius n D U t) :
    Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ) (whitenedTaylorMatrix p z v) := by
  have hM := hessianLipschitzBudget_nonneg n D hU
  have hscale : 2 * (hessianLipschitzBudget n D U * ‖v‖) ≤ (1 / 4 : ℝ) * t := by
    have h := mul_le_mul_of_nonneg_left hv hM
    have hrad : hessianLipschitzBudget n D U * hessianRadius n D U t ≤ t / 16 := by
      unfold hessianRadius
      have hden : 0 < 16 * (1 + hessianLipschitzBudget n D U) := by positivity
      rw [← mul_div_assoc, div_le_div_iff₀ hden (by norm_num)]
      nlinarith
    linarith
  have h := spectrallyWhitenedMatrix_hasQuadraticBounds
    (hessianMatrix_posDef_of_lower ht hz) (periodicHessianLowerBound_dot hz)
    (integratedHessianMatrix_isHermitian (contDiff_periodicCosineLift p 2) z v)
    (integratedHessianMatrix_sub_half_center_le p hD hU hbudget z v)
    (mul_nonneg hM (norm_nonneg _)) (by norm_num : (0 : ℝ) ≤ 1 / 4) hscale
  norm_num only at h
  exact h

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
