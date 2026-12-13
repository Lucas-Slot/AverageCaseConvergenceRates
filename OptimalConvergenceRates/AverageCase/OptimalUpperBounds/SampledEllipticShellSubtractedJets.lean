import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLinePairJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryCoefficientControl

/-! # Exact fourth and fifth Taylor rows of the physical line-pair residual -/

noncomputable section
open Set Metric Complex Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_linepair_subtracted_jet {f : (Fin 2 → ℂ) → ℂ} {n m v : ℂ} {t : ℝ}
    {p q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0)
    (hq : HasFPowerSeriesAt (fun z ↦ f z-ellipticLinePairSquare t n m v z) q 0)
    (x : Fin 2 → ℝ) (j : ℕ) :
    directionalCoeff q (realSlice x) j =
      directionalCoeff p (realSlice x) j-ellipticLinePairCoefficients t n m v x j := by
  have H : HasFPowerSeriesAt (ellipticLinePairSquare t n m v) (p-q) 0 := by
    convert hp.sub hq using 1
    ext z
    change _ = f z-(f z-ellipticLinePairSquare t n m v z)
    abel
  have h := elliptic_linepair_directional H x j
  change (p j (fun _ ↦ realSlice x)-q j (fun _ ↦ realSlice x)).re=_ at h
  rw [Complex.sub_re] at h
  unfold directionalCoeff
  linarith only [h]

theorem elliptic_linepair_subtracted_rows {f : (Fin 2 → ℂ) → ℂ} {n m v : ℂ} {t : ℝ}
    {p q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0)
    (hq : HasFPowerSeriesAt (fun z ↦ f z-ellipticLinePairSquare t n m v z) q 0) :
    realBinaryRow q 4 = realBinaryRow p 4-C t*(ellipticNormalLine n*ellipticNormalLine m)^2 ∧
      realBinaryRow q 5=realBinaryRow p 5 := by
  constructor
  · apply Polynomial.funext
    intro x
    simp only [eval_sub,eval_mul,eval_C,eval_pow,realBinaryRow_eval,ellipticNormalLine,eval_add,eval_X]
    rw [elliptic_linepair_subtracted_jet hp hq]
    simp [ellipticLinePairCoefficients,ellipticProjection]
  · apply Polynomial.funext
    intro x
    rw [realBinaryRow_eval,realBinaryRow_eval,elliptic_linepair_subtracted_jet hp hq]
    simp [ellipticLinePairCoefficients]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
