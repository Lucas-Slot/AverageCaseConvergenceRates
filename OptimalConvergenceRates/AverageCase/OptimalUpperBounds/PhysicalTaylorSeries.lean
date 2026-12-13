import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ScaledTaylorSeries

/-! Reconstruction of the actual scaled residual on the real slice from
its low polynomial, homogeneous quartic and normally convergent tail. -/

noncomputable section
open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem scaledTaylorTerm_real (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) (k : ℕ)
    (x : Fin 2 → ℝ) (hx : ‖((x 0:ℂ),(x 1:ℂ))‖ ≤ 1) :
    wienerEval (scaledTaylorTerm p T k).1 (x 0,x 1) =
      ((T^4)⁻¹ : ℝ) • ((directionalCoeff p ((T:ℂ) • realSlice x) k:ℝ):ℂ) := by
  change wienerEval ((T^k/T^4) • homogeneousWiener k (realBinaryRow p k)) _ = _
  rw [← wienerCharacter_eval _ hx,map_smul,wienerCharacter_eval]
  rw [realBinaryRow,realRow_wiener_value _ _ hx,directionalCoeff_smul]
  simp only [directionalCoeff,realSlice,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_div,div_eq_mul_inv]
  ring_nf
  rfl

theorem real_taylor_reconstruction (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L:ℝ) ≤ 1/8)
    (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 1) :
    let z : ℂ × ℂ := (x 0,x 1)
    wienerEval (smallTaylorPart p T).1 z + wienerEval (scaledTaylorTerm p T 4).1 z +
      wienerEval (tailTaylorPart p T).1 z =
      ((T^4)⁻¹:ℝ) • ((P.f ((T:ℂ) • realSlice x)).re:ℂ) := by
  intro z
  have hL : 0 < (P.L:ℝ) := P.radius_pos
  have hsmall : T < P.L := by have := (div_le_iff₀ hL).mp hTL; linarith
  have hz : ‖z‖ ≤ 1 := max_le (by simpa [z] using (norm_le_pi_norm x 0).trans hx)
    (by simpa [z] using (norm_le_pi_norm x 1).trans hx)
  let v := (T:ℂ) • realSlice x
  have hv : ‖v‖ < P.L := by
    change ‖(T:ℂ) • realSlice x‖ < _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hT.le,norm_realSlice_eq]
    exact (mul_le_of_le_one_right hT.le hx).trans_lt hsmall
  have hf := (directional_taylor_control hp P.radius_pos (fun w hw ↦
    (P.family.analytic w hw).differentiableAt.differentiableWithinAt) P.family.bound v).2 hv
  let L : ℂ →L[ℝ] ℂ := (T^4)⁻¹ • (Complex.ofRealCLM.comp Complex.reCLM)
  let X := scaledTaylorTerm p T
  have hs : HasSum (fun k ↦ wienerEval (X k).1 z) (L (P.f v)) := by
    convert hf.mapL L using 1
    funext k
    exact scaledTaylorTerm_real p T k x hz
  let e := (wienerCharacter z hz).comp (ContinuousLinearMap.fst ℝ BidiskWiener WienerPair)
  have he (D : WienerFlowState) : e D = wienerEval D.1 z := rfl
  have ht := (tailTaylorPart_estimate P hp hT hTL).1.of_norm
  have ht' : wienerEval (tailTaylorPart p T).1 z = ∑' j, wienerEval (X (j+5)).1 z := e.map_tsum ht
  have hlow : wienerEval (smallTaylorPart p T).1 z = ∑ j ∈ range 4, wienerEval (X j).1 z := by
    change e (∑ i : Fin 4, X i)=_
    rw [map_sum]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ e (X j)) 4
  rw [ht',hlow,← sum_range_succ]
  exact (hs.summable.sum_add_tsum_nat_add 5).trans hs.tsum_eq

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
