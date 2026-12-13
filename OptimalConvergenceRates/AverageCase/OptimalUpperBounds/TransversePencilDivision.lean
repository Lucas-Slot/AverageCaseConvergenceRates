import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePencilRemainder

/-! A right division for the transverse pencil before its small affine
remainder is inverted. Polynomial multiples of the hard quadratic move
entirely into the vertical velocity. This retains the horizontal quartic
without paying its full derivative norm in the weighted error. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure TransverseDivision where
  x : BidiskWiener →L[ℝ] BidiskWiener
  y : BidiskWiener →L[ℝ] BidiskWiener
  low : BidiskWiener →L[ℝ] BidiskWiener
  defect : BidiskWiener →L[ℝ] BidiskWiener

/-- The derivative of the retained pure polynomial, divided by two,
written using its quotient and affine remainder modulo `X²+t²`. -/
def transverseHorizontalColumn (t c₀ c₁ : ℝ) (D : BidiskWiener) : BidiskWiener :=
  seriesMonomial (1,2) + wienerShift (2,0) D + t^2 • D +
    c₀ • seriesMonomial (0,0) + c₁ • seriesMonomial (1,0)

def transverseVerticalColumn (t : ℝ) : BidiskWiener :=
  seriesMonomial (2,1) + t^2 • seriesMonomial (0,1)

def transverseDivision (t c₀ c₁ : ℝ) (D : BidiskWiener) : TransverseDivision :=
  let g := transverseResidual t
  let W := (transverseHighRow 0).comp g
  let U := (transverseHighRow 1).comp g
  let A := (t^2)⁻¹ • W
  let J := U - (wienerShift (1,0)).comp A
  ⟨(wienerShift (0,1)).comp J,
    transverseQuotient t + (wienerShift (0,2)).comp A - (wienerMul D).comp J + c₁ • A,
    transverseLow.comp g,
    (wienerShift (0,1)).comp (c₀ • U + c₁ • W) +
      (wienerShift (1,1)).comp (c₁ • U - c₀ • A)⟩

private theorem transverse_column_identity (t c₀ c₁ : ℝ) (D q U A : BidiskWiener) :
    let J := U - wienerShift (1,0) A
    let V := q + wienerShift (0,2) A - wienerMul D J + c₁ • A
    wienerMul (transverseHorizontalColumn t c₀ c₁ D) (wienerShift (0,1) J) +
        wienerMul (transverseVerticalColumn t) V =
      wienerShift (2,1) q + t^2 • wienerShift (0,1) q +
      wienerShift (0,3) (t^2 • A) + wienerShift (1,3) U +
      (wienerShift (0,1) (c₀ • U+c₁ • (t^2 • A)) + wienerShift (1,1) (c₁ • U-c₀ • A)) := by
  intro J V
  have hm (i : ℕ × ℕ) (f g : BidiskWiener) :
      wienerMul (wienerShift i f) g = wienerShift i (wienerMul f g) := by
    rw [wienerMul_comm,wienerMul_shift,wienerMul_comm]
  have hid : wienerShift (0,0) = 1 := by apply coefficientSeries_ext; rintro ⟨i,j⟩; simp
  simp only [V,J,transverseHorizontalColumn,transverseVerticalColumn,map_add,map_smul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,wienerMul_monomial,hid,
    ContinuousLinearMap.one_apply,hm,wienerMul_shift,map_sub,wienerShift_apply_shift,
    Prod.mk_add_mk,Nat.reduceAdd,smul_smul]
  module

theorem transverse_division_identity {t : ℝ} (ht : 0 < t) (ht₂ : t^2 ≤ 1/2)
    (c₀ c₁ : ℝ) (D f : BidiskWiener) :
    let V := transverseDivision t c₀ c₁ D
    wienerMul (transverseHorizontalColumn t c₀ c₁ D) (V.x f) +
      wienerMul (transverseVerticalColumn t) (V.y f) + V.low f = f+V.defect f := by
  intro V
  let g := transverseResidual t f
  let W := transverseHighRow 0 g
  let U := transverseHighRow 1 g
  let A := (t^2)⁻¹ • W
  have hA : t^2 • A = W := by simp [A,smul_smul,ht.ne']
  have hh := transverse_column_identity t c₀ c₁ D (transverseQuotient t f) U A
  dsimp only at hh
  rw [hA] at hh
  change wienerMul _ (wienerShift (0,1) (U-wienerShift (1,0) A)) +
    wienerMul _ (transverseQuotient t f + wienerShift (0,2) A -
      wienerMul D (U-wienerShift (1,0) A) + c₁ • A) + transverseLow g = _
  rw [hh]
  have he := (transverse_pencil_remainder ht ht₂ f).1
  change _ + t^2 • _ + (transverseLow g + wienerShift (0,3) W + wienerShift (1,3) U) = f at he
  change _ = f+(wienerShift (0,1) (c₀ • U+c₁ • W)+wienerShift (1,1) (c₁ • U-c₀ • A))
  linear_combination (norm := abel) he

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
