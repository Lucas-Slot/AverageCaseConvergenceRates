import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedAlmostNonnegative

/-! The measured quartic in the signed dyadic bin determines the horizontal
Taylor coefficient and bounds the fourth coefficient in every real direction. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem SampledPlanarResidual.signed_bin_fourth_bounds_of_ne_zero {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V) {r j A : ℝ}
    (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ) (hM : 0 ≤ M) (ht : 0 < t) :
    let q := (movingRealRows (realChartValue (S.signedProfile hr hj A e)) 0).2.2
    q 0 ≠ 0 → ‖q‖ ≤ 24 → ∃ v : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) v 0 ∧ directionalCoeff v (Pi.single 0 1) 4=q 0 ∧
      ∀ z : Fin 2 → ℝ, ‖z‖ ≤ 1 → |directionalCoeff v (realSlice z) 4| ≤ 120 := by
  intro q hq hnorm
  obtain ⟨parent,hp⟩ := S.exists_signed_parent hr hj hA e hM ht
  obtain ⟨v,hv⟩ := parent.family.analytic 0 (mem_closedBall_zero_iff.mpr (by simp))
  have he := parent.measured_quartic_directional hv (by simpa only [hp] using hq)
  rw [hp] at he
  refine ⟨v,hp ▸ hv,?_,?_⟩
  · have H := he (Pi.single (0:Fin 2) (1:ℝ))
    have hax : realSlice (Pi.single (0:Fin 2) (1:ℝ))=Pi.single 0 (1:ℂ) := by
      ext i
      by_cases hi : i=0 <;> simp [realSlice,hi]
    simpa [binaryQuarticValue,hax,Pi.single_apply,q] using H.symm
  · intro z hz
    rw [← he]
    exact (binaryQuartic_bound_of_norm hq hnorm z hz).trans (by norm_num)

theorem SampledPlanarResidual.signed_bin_fourth_bounds {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V) {r j A : ℝ}
    (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ) (hM : 0 ≤ M) (ht : 0 < t) :
    let q := (movingRealRows (realChartValue (S.signedProfile hr hj A e)) 0).2.2
    1 ≤ q 0 → ‖q‖ ≤ 24 → ∃ v : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) v 0 ∧ directionalCoeff v (Pi.single 0 1) 4=q 0 ∧
      ∀ z : Fin 2 → ℝ, ‖z‖ ≤ 1 → |directionalCoeff v (realSlice z) 4| ≤ 120 := by
  intro q hq hnorm
  exact S.signed_bin_fourth_bounds_of_ne_zero hr hj hA e hM ht (zero_lt_one.trans_le hq).ne' hnorm

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
