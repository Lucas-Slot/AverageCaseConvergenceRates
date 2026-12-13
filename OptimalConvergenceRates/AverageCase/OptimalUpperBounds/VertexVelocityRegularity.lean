import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ContactInverseRegularity
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPencilBudget

/-! Regularity of the canonical contact fields in the current polynomial
and mixed parameter. This permits the finite polynomial parameters to
move during the contact deformation. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

structure VertexDivision.RegularAt (D : H → VertexDivision) (z : H) : Prop where
  multiplier : ContDiffAt ℝ 1 (fun s ↦ (D s).multiplier) z
  slide : ContDiffAt ℝ 1 (fun s ↦ (D s).slide) z
  transverse : ContDiffAt ℝ 1 (fun s ↦ (D s).transverse) z
  pure : ContDiffAt ℝ 1 (fun s ↦ (D s).pure) z
  mixed : ContDiffAt ℝ 1 (fun s ↦ (D s).mixed) z

theorem vertexBaseDivision_regularAt (t : ℝ) {l c : H → ℝ} {S T : H → BidiskWiener} {z : H}
    (hl : ContDiffAt ℝ 1 l z) (hc : ContDiffAt ℝ 1 c z) (hc₁ : |c z| < 1)
    (hS : ContDiffAt ℝ 1 S z) (hT : ContDiffAt ℝ 1 T z) :
    VertexDivision.RegularAt (fun s ↦ vertexBaseDivision t (l s) (c s) (S s) (T s)) z := by
  have hq : ContDiffAt ℝ 1 (fun s ↦ vertexRowQuotient (c s)) z :=
    ((conicDivisionOperator_contDiffAt _ _ hc₁).comp z hc).clm_comp contDiffAt_const
  have hv : ContDiffAt ℝ 1 (fun s ↦ vertexRowSlide (c s)) z :=
    contDiffAt_const.clm_comp hq
  have ha : ContDiffAt ℝ 1 (fun s ↦ vertexRowMultiplier t (l s) (c s)) z :=
    (contDiffAt_const (c := (t^2)⁻¹)).smul (contDiffAt_const.sub (hl.smul hv))
  have hs (j : ℕ) : ContDiffAt ℝ 1 (fun s ↦ vertexRowScalar (c s) j) z :=
    contDiffAt_const.clm_comp (contDiffAt_const.sub (hc.smul hq))
  have hr : ContDiffAt ℝ 1 (fun s ↦ vertexResidual t (l s) (c s) (S s) (T s)) z := by
    exact (((contDiffAt_const.sub ((wienerMul.contDiff.contDiffAt.comp z hS).clm_comp ha)).sub
      ((wienerMul.contDiff.contDiffAt.comp z hT).clm_comp hv)).sub
      ((hs 0).smulRight contDiffAt_const)).sub ((hs 1).smulRight contDiffAt_const)
  exact ⟨ha,hv,contDiffAt_const.clm_comp hr,
    (contDiffAt_const.clm_comp hr).add ((hs 0).smulRight contDiffAt_const),hs 1⟩

theorem vertexColumnChange_contDiffAt {D : H → VertexDivision} {S T U : H → BidiskWiener} {z : H}
    (hD : VertexDivision.RegularAt D z) (hS : ContDiffAt ℝ 1 S z) (hT : ContDiffAt ℝ 1 T z)
    (hU : ContDiffAt ℝ 1 U z) :
    ContDiffAt ℝ 1 (fun s ↦ vertexColumnChange (D s) (S s) (T s) (U s)) z :=
  (((wienerMul.contDiff.contDiffAt.comp z hS).clm_comp hD.multiplier).add
    ((wienerMul.contDiff.contDiffAt.comp z hT).clm_comp hD.slide)).add
    ((wienerMul.contDiff.contDiffAt.comp z hU).clm_comp hD.transverse)

structure VertexVelocity.RegularAt (V : H → VertexVelocity) (z : H) : Prop where
  factor : ContDiffAt ℝ 1 (fun s ↦ (V s).factor) z
  x : ContDiffAt ℝ 1 (fun s ↦ (V s).x) z
  y : ContDiffAt ℝ 1 (fun s ↦ (V s).y) z
  pure : ContDiffAt ℝ 1 (fun s ↦ (V s).pure) z
  mixed : ContDiffAt ℝ 1 (fun s ↦ (V s).mixed) z

theorem vertexPencilVelocity_regularAt {t K : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hK : 1 ≤ K)
    {l c b : H → ℝ} {C Cx E Ex Ey f : H → BidiskWiener} {z : H}
    (hl : ContDiffAt ℝ 1 l z) (hc : ContDiffAt ℝ 1 c z) (hb : ContDiffAt ℝ 1 b z)
    (hC : ContDiffAt ℝ 1 C z) (hCx : ContDiffAt ℝ 1 Cx z) (hE : ContDiffAt ℝ 1 E z)
    (hEx : ContDiffAt ℝ 1 Ex z) (hEy : ContDiffAt ℝ 1 Ey z) (hf : ContDiffAt ℝ 1 f z)
    (hc' : |c z| ≤ 1/2) (hl' : |l z| ≤ K*t) (hN : 1+‖C z‖+‖Cx z‖ ≤ K)
    (hsmall : 3*K*vertexWeight t (E z-wienerShift (1,0) (Ex z)) +
      2*t*vertexWeight t (b z • seriesMonomial (0,1)+(1/2 : ℝ) • Ex z) +
      12*K^2*vertexWeight t (b z • seriesMonomial (1,0)+(1/2 : ℝ) • Ey z) ≤ t/8) :
    VertexVelocity.RegularAt
      (fun s ↦ vertexPencilVelocity t (l s) (c s) (b s) (C s) (Cx s) (E s) (Ex s) (Ey s) (f s)) z := by
  let X := wienerShift (1,0)
  let S s := C s-X (Cx s)-seriesMonomial (2,2)
  let T s := seriesMonomial (1,2)+(1/2 : ℝ) • Cx s
  let eS s := E s-X (Ex s)
  let eT s := b s • seriesMonomial (0,1)+(1/2 : ℝ) • Ex s
  let eU s := b s • seriesMonomial (1,0)+(1/2 : ℝ) • Ey s
  let D s := vertexBaseDivision t (l s) (c s) (S s) (T s)
  let J s := vertexColumnChange (D s) (eS s) (eT s) (eU s)
  have hS : ‖S z‖ ≤ K := by
    have hh := (X.le_opNorm (Cx z)).trans (mul_le_of_le_one_left (norm_nonneg _) (wienerShift_norm _))
    dsimp [S]
    grw [norm_sub_le,norm_sub_le,hh]
    simpa [add_comm,add_assoc,add_left_comm] using hN
  have hT : ‖T z‖ ≤ K := by
    apply (norm_add_le ..).trans
    norm_num [norm_smul]
    linarith only [hN,norm_nonneg (C z),norm_nonneg (Cx z)]
  have hD : VertexDivision.RegularAt D z := vertexBaseDivision_regularAt t hl hc
    (hc'.trans_lt (by norm_num)) ((hC.sub (X.contDiff.contDiffAt.comp z hCx)).sub contDiffAt_const)
    (contDiffAt_const.add ((contDiffAt_const (c := (1/2 : ℝ))).smul hCx))
  have hJ : ContDiffAt ℝ 1 J z := vertexColumnChange_contDiffAt hD
    (hE.sub (X.contDiff.contDiffAt.comp z hEx))
    ((hb.smul contDiffAt_const).add ((contDiffAt_const (c := (1/2 : ℝ))).smul hEx))
    ((hb.smul contDiffAt_const).add ((contDiffAt_const (c := (1/2 : ℝ))).smul hEy))
  let g s := vertexNeumann t (J s) (f s)
  have hsmall' := vertexColumnChange_small ht ht' hK hc' hl' (S z) (T z) hS hT (eS z) (eT z) (eU z) hsmall
  have hg : ContDiffAt ℝ 1 g z := ((vertexNeumann_contDiffAt ht ht' (J z) hsmall').comp z hJ).clm_apply hf
  have hA := hD.multiplier.clm_apply hg
  exact ⟨hA,((contDiffAt_const (c := (1/2 : ℝ))).smul (hD.slide.clm_apply hg)).sub (X.contDiff.contDiffAt.comp z hA),
    (contDiffAt_const (c := (1/2 : ℝ))).smul (hD.transverse.clm_apply hg),hD.pure.clm_apply hg,hD.mixed.clm_apply hg⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
