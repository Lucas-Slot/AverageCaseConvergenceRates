import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShell
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMidpoint
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellRows

/-! # The angular shell test at a true normalized elliptic center -/

noncomputable section

open Set Metric Complex Polynomial Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- At the normalized root midpoint the only lower nonlinear coordinate needed for
the angular test is the trace-free condition on the true cubic. -/
theorem sampled_midpoint_shell {M t Q G Z : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) :
    ∃ η B₀ C ε L : ℝ, 0 < η ∧ 0 < B₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < L ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {x : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
      {P : StoppingInput (3 + h)}
      (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      P.r = r → 1 + j + |e| ≤ G → Real.sqrt A * j ^ 2 ≤ Z →
      let τ := C * (r / a) / (Real.sqrt A * j ^ 3)
      τ ≤ ε → ∀ p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) p 0 →
      ∀ α β : ℝ, |α| + |β| ≤ η → realBinaryRow p 4 = midpointQuarticRow α β →
      (∃ u v : ℝ, ellipticAngularDerivative 3 (realBinaryRow p 3) =
        ellipticAngularDerivative 3 (circleHarmonic 3 u v)) →
      let s (i : Fin 4) := ‖circleEval (ellipticTaylorRows p i)‖
      (∀ i, s i ≤ L * τ) ∨ chartCertificate P.f (pathRadiusFraction c (3 + h) * r)
        0 (max (2 * B) ((2 / (δ ^ 2 * a ^ 4))⁻¹ * max B₀ (2 * H ^ 2)))
        (6 + 2 * (1 + h) ^ 2 + ((3 + h) - 2)) := by
  obtain ⟨B, hB, hcomp⟩ := harmonic_angular_comparable
  let B₁ := max B 8
  let K := 6 * (1 + 2 * B₁)
  have hB₁ : 0 ≤ B₁ := zero_le_one.trans (hB.trans (le_max_left ..))
  have hK : 0 < K := by dsimp [K]; positivity
  let η := min (1/40) ((1/32) / (40*K))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨B₀, C, ε, L, hB₀, hC, hε, hL, hshell⟩ := sampled_elliptic_shell hM ht hQ hG hZ
    (by norm_num : (0 : ℝ) ≤ 2) hB₁ (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  refine ⟨η, B₀, C, ε, L, hη, hB₀, hC, hε, hL, ?_⟩
  intro h d a δ c B' R H J V ha hδ x U F P S r j A hr hj hA e hPr hG' hZ' τ hτε
    p hp α β hgap hrow hcubic s
  let w := |α| + |β|
  have hw : w ≤ 1/40 := hgap.trans (min_le_left ..)
  have hw₀ : 0 ≤ w := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hqp := midpoint_quartic_control (hw.trans (by norm_num : (1:ℝ)/40 ≤ 1))
  have Hq := round_taylor_fourth (p := p) hw₀ hw (fun i ↦ by
    rw [hrow]; exact hqp.1 i)
  apply hshell S hr hj hA e hPr hG' hZ' hτε p hp
  · intro v hv
    have H := Hq.1 v
    rw [abs_of_nonneg ((by positivity : 0 ≤ ‖v‖^4 / 8).trans H.1)]
    simpa using H.2.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) hv (n := 4)) (by norm_num : (0:ℝ) ≤ 2))
  · intro v
    linarith only [(Hq.1 v).1]
  · have hh := (le_div_iff₀ (mul_pos (by norm_num) hK)).mp (hgap.trans (min_le_right ..))
    apply (mul_le_mul_of_nonneg_right Hq.2 hK.le).trans
    linarith only [hh]
  · intro i k
    have hH (l : Fin 4) (he : ∃ a b : ℝ, ellipticTaylorRows p l =
        ellipticAngularDerivative (l.val+1) (circleHarmonic (l.val+1) a b)) :
        |(ellipticTaylorRows p l).coeff k| ≤ B₁ * ‖circleEval (ellipticTaylorRows p l)‖ := by
      obtain ⟨a,b,he⟩ := he
      rw [he]
      exact (hcomp l a b k).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    fin_cases i
    · exact hH 0 (low_angular_harmonic 0 (realBinaryRow p 1) (binaryRow_degree _))
    · exact hH 1 (low_angular_harmonic 1 (realBinaryRow p 2) (binaryRow_degree _))
    · exact hH 2 hcubic
    · change |(ellipticAngularDerivative 4 (realBinaryRow p 4)).coeff k| ≤
        B₁ * ‖circleEval (ellipticAngularDerivative 4 (realBinaryRow p 4))‖
      rw [hrow]
      exact (hqp.2 k).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
