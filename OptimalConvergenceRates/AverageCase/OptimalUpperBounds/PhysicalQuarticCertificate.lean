import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalWienerModel
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRescaling
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerSquareCertificate

/-! Exact analytic squares for an actual stopped planar residual at an
elliptic quartic with quantitative quintic division. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_quartic_certificate (P : StoppingInput 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {B T h C : ℝ} (hB : 0 ≤ B)
    (hj : ∀ (i : Fin 4) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) i| ≤ B^(4-i.val))
    (hT : 0 < T) (hTL : T/(P.L:ℝ) ≤ 1/8) (hBT : B/T ≤ 1) (hh : h ≤ 1)
    (hQ : ∀ x : Fin 2 → ℝ, h*‖x‖^4 ≤ directionalCoeff p (realSlice x) 4)
    (U V : BidiskWiener →L[ℝ] BidiskWiener) (hC : 0 < C) (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C)
    (hdiv : ∀ F, wienerMul (homogeneousGradient 4 (realBinaryRow p 4)).1 (U F)+
      wienerMul (homogeneousGradient 4 (realBinaryRow p 4)).2 (V F)+wienerLow F=F)
    (h₁ : 8*C*(1728*(B/T)+2048*P.K*(T/P.L)) ≤ 1)
    (h₂ : 2*C*(2048*P.K*(T/P.L)) ≤ 1/256)
    (h₃ : 256*(1728*(B/T)+2*(2048*P.K*(T/P.L))) ≤ h) :
    ∃ m ≤ 6, LocalSquareFactors P.f (T/4) 0 (T^4*(1296*(P.K+1))) m := by
  let A := smallTaylorPart p T
  let H := tailTaylorPart p T
  let q := realBinaryRow p 4
  let W := principalWienerRow p
  let Q := wienerQuartic W
  have ha : ‖A‖ ≤ 1728*(B/T) := smallTaylorPart_estimate hB hT hBT hj
  obtain ⟨hS,hH⟩ := tailTaylorPart_estimate P hp hT hTL
  dsimp only [StoppingInput.taylorParent] at hH
  have ha₁ := (le_max_left .. : ‖A.1‖ ≤ ‖A‖).trans ha
  have ha₂ := (le_max_right .. : ‖A.2‖ ≤ ‖A‖).trans ha
  have hh₁ := (le_max_left .. : ‖H.1‖ ≤ ‖H‖).trans hH
  have hh₂ := (le_max_right .. : ‖H.2‖ ≤ ‖H‖).trans hH
  have hL : 0 < (P.L:ℝ) := P.radius_pos
  have hQ' (x : Fin 2 → ℝ) : h*‖x‖^4 ≤ MvPolynomial.eval x Q ∧ MvPolynomial.eval x Q ≤ P.K*‖x‖^4 := by
    rw [show MvPolynomial.eval x Q=directionalCoeff p (realSlice x) 4 from fourthTaylorRow_eval p x]
    refine ⟨hQ x,?_⟩
    have H := (directional_taylor_control hp P.radius_pos (fun z hz ↦
      (P.family.analytic z hz).differentiableAt.differentiableWithinAt) P.family.bound (realSlice x)).1 4
    rw [norm_realSlice_eq,div_pow] at H
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (H.trans_eq (by field_simp)))
  have gW := homogeneousWiener_gradient 4 q
  have gA := smallTaylorPart_gradient p T
  have gH := tailTaylorPart_gradient p T hS
  have g := perturbedQuarticValue_gradient (homogeneousWiener_low le_rfl q (binaryRow_degree _))
    (smallTaylorPart_low p T) gW gA
  have hsmall : 256*(‖A.1‖+2*‖H.1‖) ≤ h := by linarith
  obtain ⟨m,hm,hs⟩ := wiener_square_certificate hC hU hV hdiv
    ((mul_le_mul_of_nonneg_left (add_le_add ha₂ hh₂) (by positivity)).trans h₁)
    ((mul_le_mul_of_nonneg_left hh₁ (by positivity)).trans h₂) Q A.1 (wienerQuartic_degree W)
    P.bound_nonneg hQ' hsmall g gH (physicalWienerModel_nonnegative P hp hT hTL)
  have hc : LocalSquareFactors (fun z : Fin 2 → ℂ ↦ physicalWienerModel p T (z 0,z 1)) (1/4) 0
      (1296*(P.K+1)) m := hs.mono le_rfl (by linarith)
  have H' := hc.rescale_quartic (f := P.f) hT (fun x hx ↦
    physicalWienerModel_value P hp hT hTL x (hx.trans (by norm_num)))
  exact ⟨m,hm,by simpa only [div_eq_mul_inv,one_mul] using H'⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
