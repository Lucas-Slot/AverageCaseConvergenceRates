import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowConeBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinNormalForm
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalQuarticCertificate

/-! Exact squares for a genuine planar residual when the lower Taylor
polynomial and the analytic tail obey the two directional depth tests. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_thin_certificate (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T C ε η κ : ℝ} (hT : 0 < T) (hTL : T/(P.L:ℝ) ≤ 1/8)
    (r t : DiskCompression) (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ)) (hC : 0 < C) (hη : 0 ≤ η) (hκ : κ ≤ 1)
    (hQ : ∀ (e : Bool) (x : Fin 2 → ℝ), ‖x‖ ≤ |x (tangentIndex e)| →
      let a : ℝ := if e then (r:ℝ) else (t:ℝ)
      κ*(a^2*(x (tangentIndex e))^4+(x 0)^2*(x 1)^2) ≤ directionalCoeff p (realSlice x) 4)
    {U V} (hinv : ThinInverseBounds r t C U V)
    (hdiv : ∀ F, wienerMul (homogeneousGradient 4 (realBinaryRow p 4)).1 (U F)+
      wienerMul (homogeneousGradient 4 (realBinaryRow p 4)).2 (V F)+wienerLow F=F)
    (hP : ThinGradientBound r t (smallTaylorPart p T).2 ε) (hH : ThinGradientBound r t (tailTaylorPart p T).2 η)
    (hs : 16*C*(ε+η) ≤ 1) (hb : 2*C*thinSize r t (tailTaylorPart p T).1 ≤ 1/256)
    (hsmall : 256*(thinSize r t (smallTaylorPart p T).1+2*thinSize r t (tailTaylorPart p T).1) ≤ κ) :
    ∃ m ≤ 6, LocalSquareFactors P.f (T/4) 0 (T^4*(1296*(P.K+1))) m := by
  let A := smallTaylorPart p T
  let H := tailTaylorPart p T
  let q := realBinaryRow p 4
  let Q := wienerQuartic (principalWienerRow p)
  have he (x : Fin 2 → ℝ) : MvPolynomial.eval x Q=directionalCoeff p (realSlice x) 4 := fourthTaylorRow_eval p x
  have hL : 0 < (P.L:ℝ) := P.radius_pos
  have hmax (x : Fin 2 → ℝ) : MvPolynomial.eval x Q ≤ P.K*‖x‖^4 := by
    rw [he]
    have H' := (directional_taylor_control hp P.radius_pos (fun z hz ↦
      (P.family.analytic z hz).differentiableAt.differentiableWithinAt) P.family.bound (realSlice x)).1 4
    rw [norm_realSlice_eq,div_pow] at H'
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (H'.trans_eq (by field_simp)))
  have gW := homogeneousWiener_gradient 4 q
  have gA := smallTaylorPart_gradient p T
  have gH := tailTaylorPart_gradient p T (tailTaylorPart_estimate P hp hT hTL).1
  have g := perturbedQuarticValue_gradient (homogeneousWiener_low le_rfl q (binaryRow_degree _))
    (smallTaylorPart_low p T) gW gA
  obtain ⟨D,Y,hD,hY,hval⟩ := thin_normal_form hr ht hC hη hinv hP hH hs hb hdiv g gH
  have hY' := hY.trans hb
  have hinner := quartic_nonnegative_on_image Q A.1 D H.1 Y hY' hval (physicalWienerModel_nonnegative P hp hT hTL)
  have had := (thinSize_add r t A.1 D).trans (add_le_add le_rfl hD)
  have had' : 256*thinSize r t (A.1+D) ≤ κ := (mul_le_mul_of_nonneg_left had (by norm_num : (0:ℝ) ≤ 256)).trans hsmall
  have hpos := nonnegative_of_thin_cones r t hr ht (A.1+D) had' (fun e x hx ↦ (hQ e x hx).trans_eq (he x).symm) hinner
  obtain ⟨m,hm,hsq⟩ := deformed_quartic_factors_of_nonnegative (wienerQuartic_degree _) P.bound_nonneg (A.1+D) hmax hpos
  have hAD : ‖A.1+D‖ ≤ 1 := by linarith only [(thinSize_controls r t hr ht (A.1+D)).1,had',hκ,norm_nonneg (A.1+D)]
  have hs' := quartic_certificate_pullback Q A.1 D H.1 Y hY' hval hsq
  have hc : LocalSquareFactors (fun z : Fin 2 → ℂ ↦ physicalWienerModel p T (z 0,z 1)) (1/4) 0
      (1296*(P.K+1)) m := hs'.mono le_rfl (by rw [mul_pow,Real.sq_sqrt (by positivity [P.bound_nonneg])]; linarith)
  have h' := hc.rescale_quartic (f := P.f) hT (fun x hx ↦ physicalWienerModel_value P hp hT hTL x (hx.trans (by norm_num)))
  exact ⟨m,hm,by simpa only [div_eq_mul_inv,one_mul] using h'⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
