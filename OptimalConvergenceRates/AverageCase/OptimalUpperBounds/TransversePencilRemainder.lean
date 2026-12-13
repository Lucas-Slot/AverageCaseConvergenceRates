import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PerturbedVertexDivision

/-! Division by `(X²+t²)Y` in the transverse pencil. The low part is
pure in X with four additional slots of positive Y degree. The high
constant row has an extra factor of t in the weighted norm. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseLow : BidiskWiener →L[ℝ] BidiskWiener :=
  (wienerRemainder (0,3)).comp (wienerRemainder (2,1))

def transverseHighRow (i : ℕ) : BidiskWiener →L[ℝ] BidiskWiener :=
  (wienerBackward (0,3)).comp (wienerRow i)

/-- The quotient of the positive-Y terms by the hard quadratic. -/
def transverseQuotient (t : ℝ) := conicDivisionOperator (2,1) (0,1) (t^2)

def transverseResidual (t : ℝ) : BidiskWiener →L[ℝ] BidiskWiener :=
  1 - t^2 • (wienerShift (0,1)).comp (transverseQuotient t)

theorem wienerShift_apply_shift (i j : ℕ × ℕ) (f : BidiskWiener) :
    wienerShift i (wienerShift j f) = wienerShift (i+j) f :=
  congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) (wienerShift_comp i j)

theorem transverseLow_norm (f : BidiskWiener) : ‖transverseLow f‖ ≤ ‖f‖ := by
  let h (v : ℕ × ℕ) (F : BidiskWiener) := ((wienerRemainder v).le_opNorm F).trans
    (mul_le_of_le_one_left (norm_nonneg _) (wienerRemainder_norm v))
  exact (h (0,3) _).trans (h (2,1) _)

theorem transverseLow_vertical (f : BidiskWiener) :
    wienerVertical (transverseLow f) = transverseLow (wienerVertical f) := by
  have H : wienerVertical.comp transverseLow = transverseLow.comp wienerVertical := by
    apply coefficientSeries_ext
    intro i
    by_cases h : (0,3) ≤ i <;> by_cases h' : (2,1) ≤ i <;> by_cases h₀ : i.1 = 0 <;>
      simp [transverseLow,h,h',h₀]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) H

theorem transverseLow_retract (f : BidiskWiener) : transverseLow (transverseLow f) = transverseLow f := by
  have H : transverseLow.comp transverseLow = transverseLow := by
    apply coefficientSeries_ext
    intro i
    by_cases h : (0,3) ≤ i <;> by_cases h' : (2,1) ≤ i <;> simp [transverseLow,h,h']
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) H

theorem transverseHighRow_vertical (k : ℕ) (f : BidiskWiener) :
    wienerVertical (transverseHighRow k f) = transverseHighRow k f := by
  have H : wienerVertical.comp (transverseHighRow k) = transverseHighRow k := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    by_cases hi : i = k <;> by_cases hj : 3 ≤ j <;> simp [transverseHighRow,hi,hj,Prod.le_def]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) H

private theorem transverse_remainder_rows (g : BidiskWiener) :
    wienerRemainder (2,1) g = transverseLow g + wienerShift (0,3) (transverseHighRow 0 g) +
      wienerShift (1,3) (transverseHighRow 1 g) := by
  have H : wienerRemainder (2,1) = transverseLow + (wienerShift (0,3)).comp (transverseHighRow 0) +
      (wienerShift (1,3)).comp (transverseHighRow 1) := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    by_cases hj : 3 ≤ j
    · have h₁ : 1 ≤ j := by omega
      have he : 3+(j-3) = j := by omega
      rcases i with _|_|i <;> simp [transverseLow,transverseHighRow,hj,h₁,he,Prod.le_def,Prod.mk_add_mk]
    · rcases i with _|_|i <;> by_cases h₁ : 1 ≤ j <;>
        simp [transverseLow,transverseHighRow,hj,h₁,Prod.le_def]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L g) H

theorem transverse_pencil_remainder {t : ℝ} (ht : 0 < t) (ht₂ : t^2 ≤ 1/2) (f : BidiskWiener) :
    let q := transverseQuotient t f
    let g := transverseResidual t f
    let B := vertexWeight t f
    wienerShift (2,1) q + t^2 • wienerShift (0,1) q +
      (transverseLow g + wienerShift (0,3) (transverseHighRow 0 g) +
        wienerShift (1,3) (transverseHighRow 1 g)) = f ∧
    ‖q‖ ≤ 2*B ∧ ‖transverseHighRow 0 g‖ ≤ 3*t*B ∧
    ‖transverseHighRow 1 g‖ ≤ 2*B ∧ vertexWeight t (transverseLow g) ≤ 5*B := by
  intro q g B
  have hδ : |t^2| ≤ 1/2 := by rwa [abs_of_nonneg (sq_nonneg _)]
  obtain ⟨he,_,hq,_⟩ := conic_division (2,1) (0,1) hδ f
  change wienerShift (2,1) q+t^2 • wienerShift (0,1) q+wienerRemainder (2,1) g = f at he
  rw [transverse_remainder_rows] at he
  have hf : ‖f‖ ≤ B := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) ht.le)
  have hB := (norm_nonneg _).trans hf
  have ht' : t ≤ 1 := by nlinarith only [ht₂,sq_nonneg (t-1)]
  have hav : ‖wienerVertical f‖ ≤ t*B := by
    change ‖wienerVertical f‖ ≤ t*(‖f‖+‖wienerVertical f‖/t)
    field_simp
    linarith only [mul_nonneg ht.le (norm_nonneg f)]
  have hq' : ‖q‖ ≤ 2*B := hq.trans (mul_le_mul_of_nonneg_left hf (by norm_num))
  have hs : ‖wienerShift (0,1) q‖ ≤ 2*B := ((wienerShift (0,1)).le_opNorm q).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (wienerShift_norm _)).trans hq')
  have hv : ‖wienerVertical (wienerShift (0,1) q)‖ ≤ 2*B :=
    (wienerVertical.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) wienerVertical_norm).trans hs)
  have hg : g = f - t^2 • wienerShift (0,1) q := rfl
  have hgn : ‖g‖ ≤ 2*B := by
    rw [hg]
    apply (norm_sub_le ..).trans
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg t)]
    linarith only [hf,mul_le_mul ht₂ hs (norm_nonneg _) (by norm_num)]
  have hgv : ‖wienerVertical g‖ ≤ 3*t*B := by
    rw [hg,map_sub,map_smul]
    apply (norm_sub_le ..).trans
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg t)]
    have ht₂' : t^2 ≤ t := by rw [sq]; exact mul_le_of_le_one_right ht.le ht'
    linarith only [hav,mul_le_mul ht₂' hv (norm_nonneg _) ht.le]
  have hback (v : BidiskWiener) : ‖wienerBackward (0,3) v‖ ≤ ‖v‖ :=
    ((wienerBackward (0,3)).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (wienerBackward_norm _))
  refine ⟨he,hq',?_,(hback _).trans ((wienerRow_le 1 g).trans hgn),?_⟩
  · change ‖wienerBackward (0,3) (wienerRow 0 g)‖ ≤ _
    rw [wienerRow_zero]
    exact (hback _).trans hgv
  · rw [vertexWeight,transverseLow_vertical]
    have hn := (transverseLow_norm g).trans hgn
    have ha := (transverseLow_norm (wienerVertical g)).trans hgv
    have hh : ‖transverseLow (wienerVertical g)‖/t ≤ 3*B :=
      (div_le_iff₀ ht).mpr (ha.trans_eq (by ring))
    linarith only [hn,hh]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
