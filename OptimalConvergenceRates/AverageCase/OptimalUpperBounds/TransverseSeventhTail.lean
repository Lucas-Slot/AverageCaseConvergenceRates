import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePhysicalExpansion

/-! Separating the true sextic in physical coordinates leaves a Wiener
remainder cubic in the analytic ratio. This retains the sixth coefficient
of the weak-axis polynomial in the transverse matrix test. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexSeventhRemainder (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) : BidiskWiener :=
  T^4 • (tailTaylorPart p T-scaledTaylorTerm p T 5-scaledTaylorTerm p T 6).1

theorem vertex_seventh_bound (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L : ℝ) ≤ 1/8) :
    ‖vertexSeventhRemainder p T‖ ≤ 32768*(P.K/(P.L : ℝ)^3)*T^7 := by
  let X := scaledTaylorTerm p T
  have H := (tailTaylorPart_estimate P hp hT hTL).1.of_norm.sum_add_tsum_nat_add 2
  change (∑ i ∈ range 2, X (i+5))+(∑' j, X (j+7))=tailTaylorPart p T at H
  simp only [sum_range_succ,sum_range_zero,zero_add] at H
  have h : tailTaylorPart p T-X 5-X 6=∑' j, X (j+7) := by rw [←H]; abel
  have hsum : ‖∑' j, X (j+7)‖ ≤ 32768*P.K*(T/P.L)^3 := by
    convert physical_shifted_tail P hp hT hTL 3 using 1 <;> norm_num
  have hf := (le_max_left .. : ‖(tailTaylorPart p T-X 5-X 6).1‖ ≤ ‖tailTaylorPart p T-X 5-X 6‖).trans
    ((congrArg norm h).le.trans hsum)
  rw [vertexSeventhRemainder,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ T^4)]
  exact (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ T^4)).trans_eq (by ring)

theorem vertex_physical_row_value (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) {T : ℝ} (hT : 0 < T)
    (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ T) (k : ℕ) :
    wienerEval (T^4 • (scaledTaylorTerm p T k).1) ((x 0 : ℂ)/T,(x 1 : ℂ)/T) =
      (directionalCoeff p (realSlice x) k : ℝ) := by
  let u := T⁻¹ • x
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hT.le),←div_eq_inv_mul]
    exact (div_le_one hT).mpr hx
  have hz : ‖((u 0 : ℂ),(u 1 : ℂ))‖ ≤ 1 := max_le
    (by simpa using (norm_le_pi_norm u 0).trans hu) (by simpa using (norm_le_pi_norm u 1).trans hu)
  have he : ((x 0 : ℂ)/T,(x 1 : ℂ)/T)=((u 0 : ℂ),(u 1 : ℂ)) := by ext1 <;> simp [u,div_eq_inv_mul]
  have hs : (T : ℂ) • realSlice u=realSlice x := by ext i; simp [realSlice,u,hT.ne']
  rw [he,←wienerCharacter_eval _ hz,map_smul,wienerCharacter_eval,scaledTaylorTerm_real _ _ _ _ hz,hs]
  simp [Complex.real_smul,hT.ne']

theorem vertex_sextic_expansion (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L : ℝ) ≤ 1/8)
    (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ T) :
    P.f (realSlice x) = ∑ k ∈ range 7, ((directionalCoeff p (realSlice x) k : ℝ) : ℂ) +
      wienerEval (vertexSeventhRemainder p T) ((x 0 : ℂ)/T,(x 1 : ℂ)/T) := by
  let z : ℂ × ℂ := ((x 0 : ℂ)/T,(x 1 : ℂ)/T)
  have hn (i : Fin 2) : ‖(x i : ℂ)/T‖ ≤ 1 := by
    rw [norm_div,norm_real,norm_real,Real.norm_of_nonneg hT.le,div_le_one hT]
    exact (norm_le_pi_norm x i).trans hx
  have hz : ‖z‖ ≤ 1 := max_le (hn 0) (hn 1)
  have he : vertexSixthRemainder p T=T^4 • (scaledTaylorTerm p T 6).1+vertexSeventhRemainder p T := by
    simp only [vertexSixthRemainder,vertexSeventhRemainder,Prod.fst_sub,smul_sub]
    abel
  have H := vertex_physical_expansion P hp hT hTL x hx
  change P.f (realSlice x)=(∑ k ∈ range 6, ((directionalCoeff p (realSlice x) k : ℝ) : ℂ))+
    wienerEval (vertexSixthRemainder p T) z at H
  rw [he,←wienerCharacter_eval _ hz,map_add,wienerCharacter_eval,wienerCharacter_eval] at H
  change P.f (realSlice x) = (∑ k ∈ range 7, ((directionalCoeff p (realSlice x) k : ℝ) : ℂ))+
    wienerEval (vertexSeventhRemainder p T) z
  rw [H,sum_range_succ (n := 6)]
  rw [show wienerEval (T^4 • (scaledTaylorTerm p T 6).1) z = (directionalCoeff p (realSlice x) 6 : ℝ) from
    vertex_physical_row_value p hT x hx 6]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
