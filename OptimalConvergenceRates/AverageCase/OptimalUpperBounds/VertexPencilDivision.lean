import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PerturbedVertexDivision

/-! Contact division for the pencil X²Y²+2bXY+C(X) and its true perturbation.
The multiplier and spatial vector fields reconstruct the input in the
original coordinates. The horizontal displacement has a uniform axis bound. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexPencil (b : ℝ) (C E : BidiskWiener) : BidiskWiener :=
  seriesMonomial (2,2) + (2*b) • seriesMonomial (1,1) + C + E

def vertexPencilX (b : ℝ) (Cx Ex : BidiskWiener) : BidiskWiener :=
  (2 : ℝ) • seriesMonomial (1,2) + (2*b) • seriesMonomial (0,1) + Cx + Ex

def vertexPencilY (b : ℝ) (Ey : BidiskWiener) : BidiskWiener :=
  (2 : ℝ) • seriesMonomial (2,1) + (2*b) • seriesMonomial (1,0) + Ey

/-- The factor, two spatial components, univariate polynomial and mixed
parameter in the contact equation. -/
structure VertexVelocity where
  factor : BidiskWiener
  x : BidiskWiener
  y : BidiskWiener
  pure : BidiskWiener
  mixed : ℝ

def vertexPencilVelocity (t l c b : ℝ) (C Cx E Ex Ey f : BidiskWiener) : VertexVelocity :=
  let S := C - wienerShift (1,0) Cx - seriesMonomial (2,2)
  let T := seriesMonomial (1,2) + (1/2 : ℝ) • Cx
  let D := vertexBaseDivision t l c S T
  let eS := E - wienerShift (1,0) Ex
  let eT := b • seriesMonomial (0,1) + (1/2 : ℝ) • Ex
  let eU := b • seriesMonomial (1,0) + (1/2 : ℝ) • Ey
  let g := vertexNeumann t (vertexColumnChange D eS eT eU) f
  ⟨D.multiplier g, (1/2 : ℝ) • D.slide g - wienerShift (1,0) (D.multiplier g),
    (1/2 : ℝ) • D.transverse g, D.pure g, D.mixed g⟩

private theorem wienerRow_one_shift (v : BidiskWiener) :
    wienerRow 1 (wienerShift (1,0) v) = wienerVertical v := by
  have H : (wienerRow 1).comp (wienerShift (1,0)) = wienerVertical := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩; rcases i with _|i <;> simp
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L v) H

theorem vertex_pencil_division {t l c b K : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hK : 1 ≤ K)
    (hc : |c| ≤ 1/2) (hl : |l| ≤ K*t) (C Cx E Ex Ey f : BidiskWiener)
    (hC : wienerVertical C = t^2 • seriesMonomial (0,0))
    (hC₁ : wienerRow 1 C = (2*l) • seriesMonomial (0,0))
    (hCx : wienerVertical Cx = (2*l) • seriesMonomial (0,0))
    (hCx₁ : wienerRow 1 Cx = (2*c) • seriesMonomial (0,0)) (hN : 1+‖C‖+‖Cx‖ ≤ K)
    (hsmall : 3*K*vertexWeight t (E-wienerShift (1,0) Ex) +
      2*t*vertexWeight t (b • seriesMonomial (0,1)+(1/2 : ℝ) • Ex) +
      12*K^2*vertexWeight t (b • seriesMonomial (1,0)+(1/2 : ℝ) • Ey) ≤ t/8) :
    let V := vertexPencilVelocity t l c b C Cx E Ex Ey f
    let B := vertexWeight t f
    wienerMul (vertexPencil b C E) V.factor + wienerMul (vertexPencilX b Cx Ex) V.x +
      wienerMul (vertexPencilY b Ey) V.y + V.pure + V.mixed • seriesMonomial (1,1) = f ∧
    wienerLine V.pure = V.pure ∧ wienerVertical V.pure = 0 ∧
    ‖wienerRow 1 V.pure‖ ≤ 12*B ∧ |V.mixed| ≤ 12*B ∧ ‖wienerVertical V.x‖ ≤ 6*B ∧
    ‖V.factor‖ ≤ 18*K*B/t ∧ ‖V.x‖ ≤ 24*K*B/t ∧ ‖V.y‖ ≤ 36*K^2*B/t ∧
    ‖V.pure‖ ≤ 72*K^2*B/t := by
  intro V B
  let X := wienerShift (1,0)
  let S := C-X Cx-seriesMonomial (2,2)
  let T := seriesMonomial (1,2)+(1/2 : ℝ) • Cx
  let eS := E-X Ex
  let eT := b • seriesMonomial (0,1)+(1/2 : ℝ) • Ex
  let eU := b • seriesMonomial (1,0)+(1/2 : ℝ) • Ey
  have hsh (v : BidiskWiener) : ‖X v‖ ≤ ‖v‖ :=
    (X.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (wienerShift_norm _))
  have hs : ‖S‖ ≤ K := by
    calc
      _ ≤ ‖C‖+‖X Cx‖+1 := by
        dsimp [S]; grw [norm_sub_le,norm_sub_le]; simp
      _ ≤ _ := by linarith only [hsh Cx,hN]
  have hT : ‖T‖ ≤ K := by
    apply (norm_add_le ..).trans
    norm_num [norm_smul]
    linarith only [hN,norm_nonneg C,norm_nonneg Cx]
  have h₀ : wienerVertical S = t^2 • seriesMonomial (0,0) := by
    simp [S,X,wienerVertical_shift,hC]
  have h₁ : wienerRow 1 S = 0 := by simp [S,X,wienerRow_one_shift,hC₁,hCx]
  have h₂ : wienerVertical T = l • seriesMonomial (0,0) := by
    simp [T,hCx,smul_smul]
  have h₃ : wienerRow 1 T = seriesMonomial (0,2)+c • seriesMonomial (0,0) := by
    simp [T,hCx₁,smul_smul]
  let D := vertexBaseDivision t l c S T
  let g := vertexNeumann t (vertexColumnChange D eS eT eU) f
  let A := D.multiplier g
  let U := D.slide g
  let W := D.transverse g
  obtain ⟨he,hp,hp₀,hp₁,hd,hu,ha,hw,hn,hv,_⟩ :=
    perturbed_vertex_division ht ht' hK hc hl S T h₀ h₁ h₂ h₃ hs hT eS eT eU hsmall f
  change ‖A‖ ≤ 18*K*B/t at ha
  change ‖U‖ ≤ 12*B at hu
  change ‖W‖ ≤ 72*K^2*B/t at hw
  change wienerVertical U = U at hv
  have hB := vertexWeight_nonneg ht.le f
  have hbk : B ≤ K*B/t := (le_div_iff₀ ht).mpr
    ((mul_le_of_le_one_right hB ht').trans (le_mul_of_one_le_left hB hK))
  have hX' : V.x = (1/2 : ℝ) • U - X A := rfl
  have hy : V.y = (1/2 : ℝ) • W := rfl
  refine ⟨?_,hp,hp₀,hp₁,hd,?_,ha,?_,?_,hn⟩
  · have hs' : S+eS = vertexPencil b C E-X (vertexPencilX b Cx Ex) := by
      simp [S,eS,X,vertexPencil,vertexPencilX,Prod.mk_add_mk,two_smul]
      abel
    have ht'' : T+eT = (1/2 : ℝ) • vertexPencilX b Cx Ex := by
      simp [T,eT,vertexPencilX,smul_add,smul_smul]
      abel
    have hu' : seriesMonomial (2,1)+eU = (1/2 : ℝ) • vertexPencilY b Ey := by
      simp [eU,vertexPencilY,smul_add,smul_smul]
      abel
    change wienerMul (S+eS) A + wienerMul (T+eT) U +
      wienerMul (seriesMonomial (2,1)+eU) W + V.pure + V.mixed • seriesMonomial (1,1) = f at he
    rw [hs',ht'',hu'] at he
    rw [hX',hy]
    have hxv (z : BidiskWiener) : wienerMul (X z) A = wienerMul z (X A) := by
      rw [wienerMul_comm,wienerMul_shift,wienerMul_comm A z,← wienerMul_shift]
    simpa only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,hxv]
      using (by
        simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,hxv] at he
        change wienerMul (vertexPencil b C E) A + _ + _ + _ + _ = f
        linear_combination (norm := abel) he)
  · rw [hX']; simp [X,wienerVertical_shift,hv,norm_smul]
    linarith only [hu]
  · rw [hX']
    apply (norm_sub_le ..).trans
    norm_num [norm_smul]
    have hh := (hsh A).trans ha
    linear_combination hu/2 + hh + 6*hbk
  · rw [hy,norm_smul]
    norm_num
    linear_combination hw/2

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
