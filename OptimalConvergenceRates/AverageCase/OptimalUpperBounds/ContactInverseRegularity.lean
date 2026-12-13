import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexWeightedInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Regularity of the two Neumann operators in the vertex division. The
geometric series agrees locally with smooth inversion in the Banach algebra
of bounded endomorphisms. -/

noncomputable section
open Filter Set
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def resolventUnit (L : BidiskWiener →L[ℝ] BidiskWiener) (hL : ‖L‖ < 1) :
    (BidiskWiener →L[ℝ] BidiskWiener)ˣ where
  val := 1+L
  inv := neumannResolvent L
  val_inv := by
    simpa only [neumannResolvent,sub_neg_eq_add] using
      mul_neg_geom_series (-L) (by rwa [norm_neg])
  inv_val := by
    simpa only [neumannResolvent,sub_neg_eq_add] using
      geom_series_mul_neg (-L) (by rwa [norm_neg])

theorem neumannResolvent_contDiffAt (L : BidiskWiener →L[ℝ] BidiskWiener) (hL : ‖L‖ < 1) :
    ContDiffAt ℝ 1 neumannResolvent L := by
  have H := (contDiffAt_ringInverse (n := 1) ℝ (resolventUnit L hL)).comp L
    (show ContDiffAt ℝ 1 (fun J : BidiskWiener →L[ℝ] BidiskWiener ↦ 1+J) L by fun_prop)
  apply H.congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const hL] with J hJ
  exact (Ring.inverse_unit (resolventUnit J hJ)).symm

theorem conicDivisionOperator_contDiffAt (v w : ℕ × ℕ) {c : ℝ} (hc : |c| < 1) :
    ContDiffAt ℝ 1 (conicDivisionOperator v w) c := by
  let L := (wienerBackward v).comp (wienerShift w)
  have hn : ‖L‖ ≤ 1 := ((wienerBackward v).opNorm_comp_le _).trans
    ((mul_le_mul (wienerBackward_norm _) (wienerShift_norm _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have hs : ‖c • L‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hn).trans_lt hc
  have hh := (neumannResolvent_contDiffAt _ hs).comp c
    (show ContDiffAt ℝ 1 (fun s : ℝ ↦ s • L) c by fun_prop)
  exact hh.clm_comp contDiffAt_const

theorem vertexNeumann_contDiffAt {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (E : BidiskWiener →L[ℝ] BidiskWiener)
    (he : ∀ f, vertexWeight t (E f) ≤ vertexWeight t f/8) :
    ContDiffAt ℝ 1 (vertexNeumann t) E := by
  let J (L : BidiskWiener →L[ℝ] BidiskWiener) := (vertexAxisScale t⁻¹).comp (L.comp (vertexAxisScale t))
  have hJ : ‖J E‖ ≤ 1/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    have h₁ := (vertexAxisScale_weight ht ht' (E (vertexAxisScale t z))).2
    have h₂ := he (vertexAxisScale t z)
    have h₃ := (vertexAxisScale_weight ht ht' z).1
    change ‖vertexAxisScale t⁻¹ (E (vertexAxisScale t z))‖ ≤ _
    linarith only [h₁,h₂,h₃,norm_nonneg z]
  have h := (neumannResolvent_contDiffAt _ (hJ.trans_lt (by norm_num))).comp E
    (show ContDiffAt ℝ 1 J E by dsimp [J]; fun_prop)
  exact contDiffAt_const.clm_comp (h.clm_comp contDiffAt_const)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
