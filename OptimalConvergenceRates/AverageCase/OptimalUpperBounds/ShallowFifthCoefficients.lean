import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveShallowAxis
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryCoefficientControl

/-! The two axial fifth coefficients in the shallow division test are
controlled by positivity and the even jets. All other fifth coefficients
are bounded at the outer analytic radius. -/

noncomputable section
open Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem realBinaryRow_axis (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (k : ℕ) :
    (realBinaryRow p k).coeff k=directionalCoeff p (realSlice ![1,0]) k ∧
    (realBinaryRow p k).coeff 0=directionalCoeff p (realSlice ![0,1]) k := by
  constructor
  · rw [realBinaryRow,binaryRow,finsetSum_coeff,directionalCoeff,binaryTensor_expansion,Complex.re_sum]
    apply sum_congr rfl
    intro s _
    have hs := firstMultiplicity_le s
    by_cases h : firstMultiplicity s=k
    · simp [coeff_monomial,h,realSlice]
    · have h' : k-firstMultiplicity s ≠ 0 := by omega
      simp [coeff_monomial,h,h',realSlice]
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    exact realBinaryRow_eval p k 0

theorem shallow_fifth_coefficients_of_axis_or_full (P : StoppingInput 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {h r t A : ℝ} (hh : 0 < h) (hr : 0 < r) (ht : 0 < t)
    (hr' : r ≤ 1) (ht' : t ≤ 1) (hA : 0 ≤ A)
    (hdr : h ≤ r*(P.L : ℝ)/4) (hdt : h ≤ t*(P.L : ℝ)/4)
    (h₀r : |(realBinaryRow p 0).coeff 0| ≤ A*r^2*h^4)
    (h₀t : |(realBinaryRow p 0).coeff 0| ≤ A*t^2*h^4)
    (h₂r : |(realBinaryRow p 2).coeff 2| ≤ A*r^2*h^2)
    (h₂t : |(realBinaryRow p 2).coeff 0| ≤ A*t^2*h^2)
    (h₄r : |(realBinaryRow p 4).coeff 4| ≤ r^2 ∨ r = 1) (h₄t : |(realBinaryRow p 4).coeff 0| ≤ t^2 ∨ t = 1) :
    let B := 2048*(2*A+1+P.K)
    let τ := h/(P.L : ℝ)
    let c (i : ℕ) := h^5/h^4*(realBinaryRow p 5).coeff i
    (∀ i, |c i| ≤ B*τ) ∧ |c 5| ≤ B*τ*r ∧ |c 0| ≤ B*τ*t := by
  intro B τ c
  have hv (v : Fin 2 → ℝ) (h₁ : |v 0| ≤ 1) (h₂ : |v 1| ≤ 1) : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  have he (i : ℕ) : c i=h*(realBinaryRow p 5).coeff i := by
    dsimp [c]; field_simp
  have hK := P.bound_nonneg
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hbulk (i : ℕ) : |c i| ≤ B*τ := by
    rw [he,abs_mul,abs_of_pos hh]
    have H := mul_le_mul_of_nonneg_left (realBinaryRow_outer P hp 5 i) hh.le
    dsimp only [StoppingInput.taylorParent] at H
    rw [Real.norm_eq_abs] at H
    apply H.trans
    have H' : h*(P.K*(P.L : ℝ)^4*(1/(P.L : ℝ))^5)=P.K*τ := by dsimp [τ]; field_simp
    rw [H']
    exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith only [hA,hK]) (div_nonneg hh.le hL.le)
  refine ⟨hbulk,?_,?_⟩
  · rcases h₄r with h₄r|rfl
    case inr => simpa using hbulk 5
    rw [he,(realBinaryRow_axis p 5).1]
    exact positive_shallow_axis P hp ![1,0] (hv _ (by norm_num) (by norm_num)) hh hr hr' hA hdr
      ((realBinaryRow_axis p 0).1 ▸ h₀r) ((realBinaryRow_axis p 2).1 ▸ h₂r) ((realBinaryRow_axis p 4).1 ▸ h₄r)
  · rcases h₄t with h₄t|rfl
    case inr => simpa using hbulk 0
    rw [he,(realBinaryRow_axis p 5).2]
    exact positive_shallow_axis P hp ![0,1] (hv _ (by norm_num) (by norm_num)) hh ht ht' hA hdt
      ((realBinaryRow_axis p 0).2 ▸ h₀t) ((realBinaryRow_axis p 2).2 ▸ h₂t) ((realBinaryRow_axis p 4).2 ▸ h₄t)

theorem shallow_fifth_coefficients (P : StoppingInput 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {h r t A : ℝ} (hh : 0 < h) (hr : 0 < r) (ht : 0 < t)
    (hr' : r ≤ 1) (ht' : t ≤ 1) (hA : 0 ≤ A)
    (hdr : h ≤ r*(P.L : ℝ)/4) (hdt : h ≤ t*(P.L : ℝ)/4)
    (h₀r : |(realBinaryRow p 0).coeff 0| ≤ A*r^2*h^4)
    (h₀t : |(realBinaryRow p 0).coeff 0| ≤ A*t^2*h^4)
    (h₂r : |(realBinaryRow p 2).coeff 2| ≤ A*r^2*h^2)
    (h₂t : |(realBinaryRow p 2).coeff 0| ≤ A*t^2*h^2)
    (h₄r : |(realBinaryRow p 4).coeff 4| ≤ r^2) (h₄t : |(realBinaryRow p 4).coeff 0| ≤ t^2) :
    let B := 2048*(2*A+1+P.K)
    let τ := h/(P.L : ℝ)
    let c (i : ℕ) := h^5/h^4*(realBinaryRow p 5).coeff i
    (∀ i, |c i| ≤ B*τ) ∧ |c 5| ≤ B*τ*r ∧ |c 0| ≤ B*τ*t :=
  shallow_fifth_coefficients_of_axis_or_full P hp hh hr ht hr' ht' hA hdr hdt h₀r h₀t h₂r h₂t (Or.inl h₄r) (Or.inl h₄t)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
