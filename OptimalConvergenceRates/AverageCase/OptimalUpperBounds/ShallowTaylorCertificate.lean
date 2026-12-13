import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinTaylorRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalThinCertificate

/-! A finite shallow-direction test for a true analytic residual.
Only coefficients through order five and the holomorphic outer bound enter. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem shallow_taylor_certificate (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T C b κ : ℝ} (hT : 0 < T) (hTL : T/(P.L:ℝ) ≤ 1/8)
    (r t : DiskCompression) (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ)) (hC : 0 < C) (hb : 0 ≤ b) (hκ : κ ≤ 1)
    (hQ : ∀ (e : Bool) (x : Fin 2 → ℝ), ‖x‖ ≤ |x (tangentIndex e)| →
      let a : ℝ := if e then (r:ℝ) else (t:ℝ)
      κ*(a^2*(x (tangentIndex e))^4+(x 0)^2*(x 1)^2) ≤ directionalCoeff p (realSlice x) 4)
    {U V} (hinv : ThinInverseBounds r t C U V)
    (hdiv : ∀ F, wienerMul (homogeneousGradient 4 (realBinaryRow p 4)).1 (U F)+
      wienerMul (homogeneousGradient 4 (realBinaryRow p 4)).2 (V F)+wienerLow F=F)
    (hcoeff : ∀ k, k ≤ 3 ∨ k=5 → ∀ i ≤ k,
      thinWeight r t (i,k-i)*|T^k/T^4*(realBinaryRow p k).coeff i| ≤ b)
    (hhigh : 8192*P.K*(T/P.L)^2 ≤ b*min ((r:ℝ)^2) ((t:ℝ)^2))
    (hsmall : 65536*b ≤ κ) (hpert : 65536*C*b ≤ 1) :
    ∃ m ≤ 6, LocalSquareFactors P.f (T/4) 0 (T^4*(1296*(P.K+1))) m := by
  obtain ⟨hl,hq⟩ := low_and_fifth_thin hr ht p T hb hcoeff
  let G := tailTaylorPart p T-scaledTaylorTerm p T 5
  obtain ⟨hv,hg⟩ := thin_bound_of_uniform hr ht hb G ((physical_high_tail P hp hT hTL).trans hhigh)
  have he : ThinTaylorBound r t G (3*b) := ⟨hv,hg.mono (by linarith)⟩
  have H := hq.add he
  rw [show scaledTaylorTerm p T 5+G=tailTaylorPart p T from add_sub_cancel ..] at H
  have H' := H.mono (show 66*b+3*b ≤ 69*b by ring_nf; rfl)
  have hCb : 0 ≤ C*b := mul_nonneg hC.le hb
  apply physical_thin_certificate P hp hT hTL r t hr ht hC (by positivity : 0 ≤ 69*b) hκ hQ hinv hdiv hl.2 H'.2
  · nlinarith only [hpert,hCb]
  · nlinarith only [mul_le_mul_of_nonneg_left H'.1 hC.le,hpert,hCb]
  · linarith only [hl.1,H'.1,hsmall,hb]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
