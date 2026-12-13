import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePencilDivision

/-! Uniform bounds for the transverse division. Only the two affine
remainder coefficients occur in its weighted error. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_division_bounds {t K ε c₀ c₁ : ℝ} (ht : 0 < t) (ht₂ : t^2 ≤ 1/2)
    (hK : 1 ≤ K) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hc₀ : |c₀| ≤ ε*t) (hc₁ : |c₁| ≤ ε)
    (D f : BidiskWiener) (hD : ‖D‖ ≤ K) :
    let V := transverseDivision t c₀ c₁ D
    let B := vertexWeight t f
    ‖V.x f‖ ≤ 5*B/t ∧ ‖wienerVertical (V.x f)‖ ≤ 2*B ∧ ‖V.y f‖ ≤ 13*K*B/t ∧
      vertexWeight t (V.low f) ≤ 5*B ∧ vertexWeight t (V.defect f) ≤ 15*ε*B := by
  intro V B
  let g := transverseResidual t f
  let W := transverseHighRow 0 g
  let U := transverseHighRow 1 g
  let A := (t^2)⁻¹ • W
  let J := U-wienerShift (1,0) A
  obtain ⟨_,hq,hW,hU,hL⟩ := transverse_pencil_remainder ht ht₂ f
  change ‖W‖ ≤ 3*t*B at hW
  change ‖U‖ ≤ 2*B at hU
  change ‖transverseQuotient t f‖ ≤ 2*B at hq
  have ht' : t ≤ 1 := by nlinarith only [ht₂,sq_nonneg (t-1)]
  have hB := vertexWeight_nonneg ht.le f
  have hBt : B ≤ B/t := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hB ht')
  have hBK : B/t ≤ K*B/t :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left hB hK) ht.le
  have hA : ‖A‖ ≤ 3*B/t := by
    change ‖(t^2)⁻¹ • W‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (sq_nonneg t),← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right hW (sq_nonneg t)).trans_eq (by field_simp)
  have sh (i : ℕ × ℕ) (u : BidiskWiener) : ‖wienerShift i u‖ ≤ ‖u‖ :=
    ((wienerShift i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (wienerShift_norm i))
  have hJ : ‖J‖ ≤ 5*B/t := by
    apply (norm_sub_le ..).trans
    linear_combination hU + (sh (1,0) A).trans hA + 2*hBt
  have hU₀ := transverseHighRow_vertical 1 g
  change wienerVertical U = U at hU₀
  refine ⟨(sh (0,1) J).trans hJ,?_,?_,hL,?_⟩
  · change ‖wienerVertical (wienerShift (0,1) (U-wienerShift (1,0) A))‖ ≤ _
    simpa [wienerVertical_shift,hU₀] using! (sh (0,1) U).trans hU
  · change ‖transverseQuotient t f + wienerShift (0,2) A - wienerMul D J + c₁ • A‖ ≤ _
    calc
      _ ≤ ‖transverseQuotient t f‖ + ‖wienerShift (0,2) A‖ + ‖wienerMul D J‖ + ‖c₁ • A‖ := by
        grw [norm_add_le,norm_sub_le,norm_add_le]
      _ ≤ _ := by
        rw [norm_smul,Real.norm_eq_abs]
        have hprod := (wienerMul_bound D J).trans (mul_le_mul hD hJ (norm_nonneg _) (by linarith))
        have hsc := (mul_le_of_le_one_left (norm_nonneg A) (hc₁.trans hε')).trans hA
        linear_combination hq + (sh (0,2) A).trans hA + hprod + hsc + 2*hBt + 8*hBK
  · let E₀ := c₀ • U+c₁ • W
    let E₁ := c₁ • U-c₀ • A
    have H₀ : ‖E₀‖ ≤ 5*ε*t*B := by
      apply (norm_add_le ..).trans
      simp only [norm_smul,Real.norm_eq_abs]
      linarith only [mul_le_mul hc₀ hU (norm_nonneg _) (mul_nonneg hε ht.le),
        mul_le_mul hc₁ hW (norm_nonneg _) hε]
    have H₁ : ‖E₁‖ ≤ 5*ε*B := by
      apply (norm_sub_le ..).trans
      simp only [norm_smul,Real.norm_eq_abs]
      have h := mul_le_mul hc₀ hA (norm_nonneg _) (mul_nonneg hε ht.le)
      rw [show ε*t*(3*B/t) = 3*ε*B by field_simp] at h
      linarith only [mul_le_mul hc₁ hU (norm_nonneg _) hε,h]
    let E := wienerShift (0,1) E₀+wienerShift (1,1) E₁
    have hn : ‖E‖ ≤ 10*ε*B := by
      apply (norm_add_le ..).trans
      have hh := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (a := 5*ε) (by positivity) ht') hB
      linarith only [(sh (0,1) E₀).trans H₀,(sh (1,1) E₁).trans H₁,hh]
    have ha : ‖wienerVertical E‖/t ≤ 5*ε*B := by
      apply (div_le_iff₀ ht).mpr
      simp only [E,map_add,wienerVertical_shift,ite_true,ite_false,add_zero,one_ne_zero]
      have h := (wienerVertical.le_opNorm E₀).trans
        (mul_le_of_le_one_left (norm_nonneg _) wienerVertical_norm)
      exact ((sh (0,1) _).trans (h.trans H₀)).trans_eq (by ring)
    change ‖E‖+‖wienerVertical E‖/t ≤ _
    linarith only [hn,ha]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
