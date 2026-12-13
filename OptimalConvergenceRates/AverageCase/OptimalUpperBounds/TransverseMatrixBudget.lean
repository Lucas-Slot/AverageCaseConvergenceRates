import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseMatrixRepair

/-! The scalar shift and the amplitudes in the positive transverse Hessian regime. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseShiftCost (D T H r : ℝ) :=
  1+32768*D^3*T^7+H*(1+r^2)^8+D^3*T^10

theorem transverse_matrix_budget {D T H r J τ v : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T) (hH : 0 ≤ H)
    (hJ : 1 ≤ J) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hτv : τ ≤ v) (hvD : v ≤ D) (hmD : J*τ ≤ D) :
    let margin := J*τ
    let L := D*T^5*τ^2
    let ε := 32768*D^2*T^7*τ^3+(H*τ^3/v)*(1+r^2)^8
    let C := transverseShiftCost D T H r
    let δ := C*τ^3/v
    0 < δ ∧ ε+L^2/(2*margin) ≤ δ ∧ δ ≤ C ∧
      Real.sqrt (margin/2) ≤ D+1 ∧ L/(2*Real.sqrt (margin/2)) ≤ 1+C := by
  intro margin L ε C δ
  have hv := hτ.trans_le hτv
  have hmargin : 0 < margin := mul_pos (zero_lt_one.trans_le hJ) hτ
  have hJτ : τ ≤ margin := le_mul_of_one_le_left hτ.le hJ
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hC : 0 < C := by dsimp only [C,transverseShiftCost]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have H₁ : L^2/(2*margin) ≤ D^2*T^10*τ^3 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*margin)).mpr
    have H' := mul_le_mul_of_nonneg_left hJτ (by positivity : 0 ≤ D^2*T^10*τ^3)
    dsimp only [L]
    nlinarith only [H',show 0 ≤ D^2*T^10*τ^3*margin by positivity]
  have H₂ : ε+D^2*T^10*τ^3 ≤ δ := by
    change 32768*D^2*T^7*τ^3+(H*τ^3/v)*(1+r^2)^8+D^2*T^10*τ^3 ≤ C*τ^3/v
    apply (le_div_iff₀ hv).mpr
    have heq : H*τ^3/v*(1+r^2)^8*v=H*τ^3*(1+r^2)^8 := by field_simp
    dsimp only [C,transverseShiftCost]
    nlinarith only [heq,mul_le_mul_of_nonneg_left hvD (by positivity : 0 ≤ 32768*D^2*T^7*τ^3),
      mul_le_mul_of_nonneg_left hvD (by positivity : 0 ≤ D^2*T^10*τ^3),show 0 ≤ τ^3 by positivity]
  have hbudget := (add_le_add (le_refl ε) H₁).trans H₂
  have hδC : δ ≤ C := by
    apply (div_le_iff₀ hv).mpr
    apply mul_le_mul_of_nonneg_left _ hC.le
    have ht₂ : τ^2 ≤ 1 := pow_le_one₀ hτ.le hτ₁
    have ht₃ : τ^3 ≤ τ := by nlinarith only [mul_le_mul_of_nonneg_left ht₂ hτ.le]
    exact ht₃.trans hτv
  let q := Real.sqrt (margin/2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq₂ : q^2=margin/2 := Real.sq_sqrt (by positivity)
  have hsq : (L/(2*q))^2=L^2/(2*margin) := by rw [div_pow,show (2*q)^2=2*margin by nlinarith only [hq₂]]
  have hres : (L/(2*q))^2 ≤ C := hsq.le.trans (by linarith only [hε,hbudget,hδC])
  refine ⟨hδ,hbudget,hδC,?_,?_⟩
  · change q ≤ D+1
    nlinarith only [sq_nonneg (q-1),hq₂,hmD,hD]
  · change L/(2*q) ≤ 1+C
    nlinarith only [sq_nonneg (L/(2*q)-1),hres,hC.le]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
