import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryJetTranslation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PerturbedJetVolume

/-! Uniform change of variables from the twelve pure input coefficients
to the quadratic, cubic and quartic rows at a bounded displaced center.
The estimate applies at the original widths of the tested output slots. -/

noncomputable section
open Set Metric MeasureTheory Matrix Finset
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def binaryJetOperator : Matrix (Fin 12) (Fin 12) ℝ ≃L[ℝ] ((Fin 12 → ℝ) →L[ℝ] (Fin 12 → ℝ)) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

def binaryJetFrame (p : Fin 2 → ℝ) : (Fin 12 → ℝ) ≃L[ℝ] (Fin 12 → ℝ) :=
  ((binaryJetTranslation p).toLin'.equivOfDetNeZero
    (by rw [LinearMap.det_toLin',binaryJetTranslation_det]; exact one_ne_zero)).toContinuousLinearEquiv

theorem binaryJetFrame_inverse (p : Fin 2 → ℝ) :
    (binaryJetFrame p).symm.toContinuousLinearMap = binaryJetOperator (binaryJetTranslation p).adjugate := by
  ext1 w
  apply (binaryJetFrame p).injective
  rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]
  change w = (binaryJetTranslation p).mulVec ((binaryJetTranslation p).adjugate.mulVec w)
  rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,binaryJetTranslation_det,one_smul,Matrix.one_mulVec]

theorem true_jet_target_volume {P : ℝ} (hP : 0 ≤ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin 2 → ℝ, ‖p‖ ≤ P →
      ∀ (s E : Set (Fin 12 → ℝ)) (F : (Fin 12 → ℝ) → (Fin 12 → ℝ)), Convex ℝ s → E ⊆ s →
      (∀ x ∈ s, DifferentiableAt ℝ F x ∧ ‖fderiv ℝ F x - binaryJetOperator (binaryJetTranslation p)‖ ≤ ε) →
      ∀ W : Set (Fin 12 → ℝ), MapsTo F E W → volume E ≤ 2*volume W := by
  let f (p : Fin 2 → ℝ) := ‖binaryJetOperator (binaryJetTranslation p).adjugate‖
  have hf : Continuous f := (binaryJetOperator.continuous.comp continuous_binaryJetTranslation.matrix_adjugate).norm
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) P).exists_isMaxOn
    ⟨0,mem_closedBall_self hP⟩ hf.continuousOn
  obtain ⟨ε,hε,H⟩ := perturbed_jet_volume 12 (norm_nonneg (binaryJetOperator (binaryJetTranslation z).adjugate))
  refine ⟨ε,hε,?_⟩
  intro p hp s E F hs he hd W hQ
  have hdet : |LinearMap.det ((binaryJetFrame p) : (Fin 12 → ℝ) →ₗ[ℝ] (Fin 12 → ℝ))| = 1 := by
    change |LinearMap.det (binaryJetTranslation p).toLin'| = 1
    rw [LinearMap.det_toLin',binaryJetTranslation_det,abs_one]
  have hinv := hmax (mem_closedBall_zero_iff.mpr hp)
  exact H (binaryJetFrame p) hdet (by rw [binaryJetFrame_inverse]; exact hinv) s E W F hs he hd hQ

theorem twice_rectangularBox_volume {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    2*volume (rectangularBox w) = ENNReal.ofReal (2*∏ i, 2*w i) := by
  have hbox : volume (rectangularBox w) = ENNReal.ofReal (∏ i, 2*w i) := by
    rw [←rectangularBox_volume w hw]
    exact (ofReal_measureReal (by exact measure_Icc_lt_top.ne)).symm
  rw [hbox,ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_ofNat]

theorem true_jet_box_volume {P : ℝ} (hP : 0 ≤ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin 2 → ℝ, ‖p‖ ≤ P →
      ∀ (s E : Set (Fin 12 → ℝ)) (F : (Fin 12 → ℝ) → (Fin 12 → ℝ)), Convex ℝ s → E ⊆ s →
      (∀ x ∈ s, DifferentiableAt ℝ F x ∧ ‖fderiv ℝ F x - binaryJetOperator (binaryJetTranslation p)‖ ≤ ε) →
      ∀ (w : Fin 12 → ℝ), (∀ i, 0 ≤ w i) → MapsTo F E (rectangularBox w) →
      volume E ≤ ENNReal.ofReal (2*∏ i, 2*w i) := by
  obtain ⟨ε,hε,H⟩ := true_jet_target_volume hP
  refine ⟨ε,hε,?_⟩
  intro x hx s E F hs he hd w hw hbox
  exact (H x hx s E F hs he hd _ hbox).trans_eq (twice_rectangularBox_volume w hw)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
