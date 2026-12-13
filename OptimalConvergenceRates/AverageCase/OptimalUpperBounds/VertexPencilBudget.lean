import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPencilDivision

/-! A bulk budget of order t and a vertical budget of order t² suffice for
the perturbed contact division, where t is the square root of the height. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_pencil_budget {t b K η : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hK : 1 ≤ K)
    (hη : 0 ≤ η) (hsmall : 512*K^2*η ≤ 1) (hb : |b| ≤ η*t)
    (E Ex Ey : BidiskWiener) (hE : ‖E‖ ≤ η*t) (hx : ‖Ex‖ ≤ η*t) (hy : ‖Ey‖ ≤ η*t)
    (hv : ‖wienerVertical E‖ ≤ η*t^2) (hvy : ‖wienerVertical Ey‖ ≤ η*t^2) :
    3*K*vertexWeight t (E-wienerShift (1,0) Ex) +
      2*t*vertexWeight t (b • seriesMonomial (0,1)+(1/2 : ℝ) • Ex) +
      12*K^2*vertexWeight t (b • seriesMonomial (1,0)+(1/2 : ℝ) • Ey) ≤ t/8 ∧
    vertexWeight t E ≤ 2*η*t := by
  have axis (f : BidiskWiener) : ‖wienerVertical f‖ ≤ ‖f‖ := (wienerVertical.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) wienerVertical_norm)
  have he : ‖wienerVertical E‖/t ≤ η*t := (div_le_iff₀ ht).mpr (hv.trans_eq (by ring))
  have hey : ‖wienerVertical Ey‖/t ≤ η*t := (div_le_iff₀ ht).mpr (hvy.trans_eq (by ring))
  have h₀ : vertexWeight t (E-wienerShift (1,0) Ex) ≤ 3*η*t := by
    have hh := ((wienerShift (1,0)).le_opNorm Ex).trans
      (mul_le_of_le_one_left (norm_nonneg _) (wienerShift_norm _))
    simp [vertexWeight,wienerVertical_shift]
    linarith only [norm_sub_le E (wienerShift (1,0) Ex),hE,hh,hx,he]
  have hsm (a : ℝ) (i : ℕ × ℕ) (f : BidiskWiener) :
      ‖a • seriesMonomial i+(1/2 : ℝ) • f‖ ≤ |a|+‖f‖/2 := by
    apply (norm_add_le ..).trans_eq
    simp [norm_smul,Real.norm_eq_abs,div_eq_mul_inv,mul_comm]
  have h₁ : vertexWeight t (b • seriesMonomial (0,1)+(1/2 : ℝ) • Ex) ≤ 3*η := by
    have hax := (axis Ex).trans hx
    have hn := hsm b (0,1) Ex
    have ha := hsm b (0,1) (wienerVertical Ex)
    have h₁' : ‖b • seriesMonomial (0,1)+(1/2 : ℝ) • wienerVertical Ex‖/t ≤ 3*η/2 :=
      (div_le_iff₀ ht).mpr (by linarith only [ha,hax,hb])
    simp [vertexWeight]
    nlinarith only [hn,hb,hx,h₁',mul_le_of_le_one_right hη ht']
  have h₂ : vertexWeight t (b • seriesMonomial (1,0)+(1/2 : ℝ) • Ey) ≤ 2*η*t := by
    have hn := hsm b (1,0) Ey
    simp [vertexWeight,norm_smul]
    simp only [one_div] at hn
    linear_combination hn + hb + hy/2 + hey/2
  have h₃ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 3*K by linarith)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*t by linarith)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 12*K^2 by positivity)
  have hk : K ≤ K^2 := by nlinarith only [hK,sq_nonneg (K-1)]
  have hs : η*t ≤ K^2*η*t := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    exact le_mul_of_one_le_left hη (hK.trans hk)
  have hs' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hη) ht.le
  refine ⟨?_,by change ‖E‖+‖wienerVertical E‖/t ≤ _; linarith only [hE,he]⟩
  nlinarith only [h₃,h₄,h₅,hs,hs',mul_le_mul_of_nonneg_right hsmall ht.le,
    mul_nonneg (mul_nonneg (sq_nonneg K) hη) ht.le]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
