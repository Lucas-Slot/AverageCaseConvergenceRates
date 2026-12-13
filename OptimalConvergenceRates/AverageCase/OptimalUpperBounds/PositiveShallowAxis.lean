import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveFifthTest

/-! Testing at the radius given by the square root of the quartic depth
gains an additional square root in the physical fifth coefficient. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem positive_shallow_axis {n : ℕ} (P : StoppingInput n) {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) (v : Fin n → ℝ) (hv : ‖v‖ ≤ 1) {h r A : ℝ} (hh : 0 < h)
    (hr : 0 < r) (hr' : r ≤ 1) (hA : 0 ≤ A) (hdepth : h ≤ r*(P.L : ℝ)/4) :
    let b := directionalCoeff p (realSlice v)
    |b 0| ≤ A*r^2*h^4 → |b 2| ≤ A*r^2*h^2 → |b 4| ≤ r^2 →
    |h*b 5| ≤ 2048*(2*A+1+P.K)*(h/P.L)*r := by
  intro b h₀ h₂ h₄
  let L : ℝ := P.L
  let s := r*L/4
  have hL : 0 < L := P.radius_pos
  have hs : 0 < s := by dsimp [s]; positivity
  have hK := P.bound_nonneg
  have hsL : s ≤ L/2 := by
    have H := mul_le_of_le_one_left hL.le hr'
    dsimp [s]; linarith
  have h := (positive_fifth_line_test P hp v hv hs.le hsL).2.2
  have hm₀ : |b 0| ≤ A*r^2*s^4 := h₀.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hdepth 4) (by positivity))
  have hm₂ := mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hh.le hdepth 2) (by positivity))) (sq_nonneg s)
  change |b 2| *s^2 ≤ A*r^2*s^2*s^2 at hm₂
  have hm₄ := mul_le_mul_of_nonneg_right h₄ (pow_nonneg hs.le 4)
  have hm₆ : (2*P.K/L^2)*s^6 ≤ P.K*r^2*s^4 := by
    have h' : (2*P.K/L^2)*s^6 = P.K*r^2*s^4/8 := by dsimp [s]; field_simp; ring
    rw [h']; linarith only [mul_nonneg (mul_nonneg hK (sq_nonneg r)) (pow_nonneg hs.le 4)]
  have he : |b 5| *s^5 ≤ 512*((2*A+1+P.K)*r^2*s^4) := by
    change |b 5*s^5| ≤ 512*(|b 0| + |b 2| *s^2 + |b 4| *s^4 + (2*P.K/L^2)*s^6) at h
    rw [abs_mul,abs_of_pos (pow_pos hs 5)] at h
    nlinarith only [h,hm₀,hm₂,hm₄,hm₆]
  have h₅ : |b 5| *s ≤ 512*(2*A+1+P.K)*r^2 := by
    apply le_of_mul_le_mul_right (a := s^4) _ (pow_pos hs 4)
    linarith only [he]
  have hres : |b 5| ≤ 2048*(2*A+1+P.K)*r/L := by
    apply (le_div_iff₀ hL).mpr
    apply le_of_mul_le_mul_right (a := r) _ hr
    change |b 5| *(r*L/4) ≤ _ at h₅
    linarith only [h₅]
  rw [abs_mul,abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left hres hh.le).trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
