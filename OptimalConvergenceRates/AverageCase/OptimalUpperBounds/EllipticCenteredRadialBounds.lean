import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRadialBinVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticPositiveBinTwoLineBounds

/-! The radial windows in harmonic coordinates before insertion in the
Gaussian Taylor chart. The slope at the center is the linear coefficient. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def EllipticRadialBin.centeredBounds (bin : EllipticRadialBin) (C τ ρ a : ℝ)
    (l H c k : ℂ) : Prop :=
  match bin with
  | .positive =>
    let β := EllipticRadialBin.factor τ ρ
    |a| ≤ C*ρ^2 ∧ ‖l‖ ≤ C*τ*ρ^3*β ∧ ‖H‖ ≤ C*τ*ρ^2*β ∧
      ‖c‖ ≤ C*τ*ρ*β ∧ ‖k‖ ≤ C*τ*β
  | .small => |a| ≤ C*ρ^2 ∧ ‖l‖ ≤ C*τ*ρ^3 ∧ ‖H‖ ≤ C*τ*ρ^2 ∧ ‖c‖ ≤ C*τ ∧ ‖k‖ ≤ C*τ

theorem elliptic_centered_value_zero (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (d a : ℝ) (l H c T k : ℂ)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z) : (P.f 0).re=d+a^2 := by
  have he : realSlice (ellipticPlanePoint 0) = 0 := by ext1 i; fin_cases i <;> rfl
  have hz (i : ℕ) : p (i+1) (fun _ ↦ (0 : Fin 2 → ℂ)) = 0 :=
    (p (i+1)).toMultilinearMap.map_coord_zero (0 : Fin (i+1)) rfl
  have h := hjet 0
  rw [he] at h
  simpa [sum_range_succ,hz,hp.coeff_zero,ellipticCenteredPolynomial] using h

theorem elliptic_positive_centered_bounds {C B τ R : ℝ} (hC : 1 ≤ C) (hB : 2*B ≤ C)
    (hτ : 0 ≤ τ) (hR : 0 < R) (l H c k : ℂ)
    (hh : ∀ j : Fin 4, ‖ellipticTaylorHarmonics l H c k j‖ ≤
      B*τ*R^(3-j.val)*min 1 (τ/R^4)) :
    EllipticRadialBin.positive.centeredBounds C τ R (R^2) l H c k := by
  let β := EllipticRadialBin.factor τ R
  have hβ : 0 ≤ β := le_min zero_le_one (by positivity)
  have h (i : ℕ) : 2*(B*τ*R^i*β) ≤ C*τ*R^i*β := by
    nlinarith only [mul_le_mul_of_nonneg_right hB (mul_nonneg (mul_nonneg hτ (pow_nonneg hR.le i)) hβ)]
  change |R^2| ≤ C*R^2 ∧ ‖l‖ ≤ C*τ*R^3*β ∧ ‖H‖ ≤ C*τ*R^2*β ∧
    ‖c‖ ≤ C*τ*R*β ∧ ‖k‖ ≤ C*τ*β
  refine ⟨(abs_of_nonneg (sq_nonneg R)).le.trans (le_mul_of_one_le_left (sq_nonneg R) hC),?_,?_,?_,?_⟩
  · have e := hh 0
    change ‖l/2‖ ≤ B*τ*R^3*β at e
    norm_num [norm_div] at e
    linarith only [e,h 3]
  · have e := hh 1
    change ‖H/2‖ ≤ B*τ*R^2*β at e
    norm_num [norm_div] at e
    linarith only [e,h 2]
  · have e := hh 2
    change ‖c/2‖ ≤ B*τ*R^1*β at e
    norm_num [norm_div] at e
    nlinarith only [e,h 1]
  · have e := hh 3
    change ‖k/2‖ ≤ B*τ*R^0*β at e
    norm_num [norm_div] at e
    nlinarith only [e,h 0]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
