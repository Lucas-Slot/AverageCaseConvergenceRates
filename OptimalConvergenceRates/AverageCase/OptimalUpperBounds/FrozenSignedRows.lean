import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedChartProfile

/-! All twelve signed Taylor coordinates are constant when the original
two soft affine slopes vary on a fixed nonlinear fiber. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem frozen_signed_rows (h : ℕ) {J R t H : ℝ} (hJ : 0 ≤ J) (hR : 0 < R)
    (ht : 0 < t) (hH : 0 < H) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
      (F G : Form ((3+h)+1) (2*d)) {P P' : StoppingInput (3+h)} {l a b δ : ℝ}
      (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) {c B M Q V : ℝ}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
      l ≤ a → a ≤ 2*l → l ≤ b → b ≤ 2*l → P.r/a ≤ η → P'.r/b ≤ η →
      slopeFiberCoordinates hd p U G = slopeFiberCoordinates hd p U F →
      ∀ {P₀ r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), 0 ≤ P₀ →
      r/(l*j)*(1+j+|e|)*(P₀+5) ≤ η → ∀ x : Fin 2 → ℝ, ‖x‖ ≤ P₀ →
      (fun i ↦ (binaryComplexRow i (S'.signedProfile hr hj A e) (realSlice x)).re) =
        (fun i ↦ (binaryComplexRow i (S.signedProfile hr hj A e) (realSlice x)).re) := by
  obtain ⟨ε,hε,Hf⟩ := frozen_stationary_jets h hJ hR ht hH
  refine ⟨ε/2, by positivity, ?_⟩
  intro d hd p U F G P P' l a b δ hl ha hb hδ c B M Q V S S' hla hal hlb hbl hσ hσ' hZ
    P₀ r j A hr hj hA e hP hscale x hx
  let T := signedChartFrame (show r/(a*j) ≠ 0 by positivity) hj.ne' e
  have H := Hf hd p U F G ha hb hδ S S' (by linarith) (by linarith)
    (hσ.trans (by linarith)) (hσ'.trans (by linarith)) hZ T a (2/(δ^2*A*r^4))
  have hz : realSlice x ∈ ball 0 (P₀+5) := mem_ball_zero_iff.mpr ((norm_realSlice_le x).trans_lt
    (hx.trans_lt (by linarith)))
  have hbnd := signed_frame_protected hr hl hla hj hP hscale (realSlice x) hz
  have he := H (realSlice x) (by
    rw [div_self ha.ne',Complex.ofReal_one,one_smul]
    exact hbnd.trans_lt (by linarith))
  dsimp only [T] at he
  rw [S.targetSection_signed ha hr hj hA e,S'.targetSection_signed ha hr hj hA e] at he
  exact funext fun i ↦ congrArg Complex.re (he i)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
