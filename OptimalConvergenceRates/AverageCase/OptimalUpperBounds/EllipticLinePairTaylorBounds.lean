import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellSubtractedJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticLinePairReferenceRows

/-! Lower Taylor rows after subtracting the square of two lines through the
minimizer. The cubic error contains an extra factor of its displacement. -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_linepair_coefficient_bounds {n m v : ℂ} (hn : ‖n‖=1) (hm : ‖m‖=1) (hv : ‖v‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin 2 → ℝ} (hx : ‖x‖ ≤ 1) :
    (∀ i : Fin 5, |ellipticLinePairCoefficients t n m v x i| ≤ 96*t) ∧
      |ellipticLinePairCoefficients t n m v x 3| ≤ 64*t*‖v‖ := by
  let a := ellipticProjection n x*ellipticProjection m x
  let bn := n.re*v.re+n.im*v.im
  let bm := m.re*v.re+m.im*v.im
  let b := -(ellipticProjection n x*bm+ellipticProjection m x*bn)
  let c := bn*bm
  have hp (u : ℂ) (hu : ‖u‖=1) (y z : ℝ) {r : ℝ} (hy : |y| ≤ r) (hz : |z| ≤ r) :
      |u.re*y+u.im*z| ≤ 2*r := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul ((Complex.abs_re_le_norm u).trans_eq hu) hy (abs_nonneg _) zero_le_one,
      mul_le_mul ((Complex.abs_im_le_norm u).trans_eq hu) hz (abs_nonneg _) zero_le_one]
  have hpx (u : ℂ) (hu : ‖u‖=1) : |ellipticProjection u x| ≤ 2 := by
    simpa only [ellipticProjection,mul_one] using hp u hu (x 0) (x 1) ((norm_le_pi_norm x 0).trans hx) ((norm_le_pi_norm x 1).trans hx)
  have hn' : |bn| ≤ 2*‖v‖ := hp n hn _ _ (Complex.abs_re_le_norm v) (Complex.abs_im_le_norm v)
  have hm' : |bm| ≤ 2*‖v‖ := hp m hm _ _ (Complex.abs_re_le_norm v) (Complex.abs_im_le_norm v)
  have ha : |a| ≤ 4 := by
    dsimp only [a]; rw [abs_mul]
    exact (mul_le_mul (hpx n hn) (hpx m hm) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hb : |b| ≤ 8*‖v‖ := by
    dsimp only [b]; rw [abs_neg]
    apply (abs_add_le ..).trans
    simp only [abs_mul]
    linarith only [mul_le_mul (hpx n hn) hm' (abs_nonneg _) (by norm_num),
      mul_le_mul (hpx m hm) hn' (abs_nonneg _) (by norm_num)]
  have hb' : |b| ≤ 8 := by linarith only [hb,hv]
  have hc : |c| ≤ 4 := by
    dsimp only [c]; rw [abs_mul]
    exact (mul_le_mul (by linarith only [hn',hv] : |bn| ≤ 2) (by linarith only [hm',hv] : |bm| ≤ 2)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hcubic : |2*t*a*b| ≤ 64*t*‖v‖ := by
    simp only [abs_mul,abs_of_nonneg ht,abs_of_pos (two_pos: (0:ℝ)<2)]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul ha hb (abs_nonneg _) (by norm_num)) ht]
  refine ⟨?_,hcubic⟩
  intro i
  fin_cases i
  · change |t*c^2| ≤ _
    rw [abs_mul,abs_of_nonneg ht,abs_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hc 2) ht,ht]
  · change |2*t*b*c| ≤ _
    simp only [abs_mul,abs_of_nonneg ht,abs_of_pos (two_pos: (0:ℝ)<2)]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul hb' hc (abs_nonneg _) (by norm_num)) ht,ht]
  · change |t*(b^2+2*a*c)| ≤ _
    rw [abs_mul,abs_of_nonneg ht]
    have H := abs_add_le (b^2) (2*a*c)
    simp only [abs_pow,abs_mul,abs_of_pos (two_pos: (0:ℝ)<2)] at H
    have hbc : |b^2+2*a*c| ≤ 96 := by
      nlinarith only [H,pow_le_pow_left₀ (abs_nonneg _) hb' 2,mul_le_mul ha hc (abs_nonneg _) (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hbc ht).trans_eq (mul_comm ..)
  · change |2*t*a*b| ≤ _
    exact hcubic.trans (by nlinarith only [mul_le_mul_of_nonneg_left hv ht,ht])
  · change |t*a^2| ≤ _
    rw [abs_mul,abs_of_nonneg ht,abs_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha 2) ht,ht]

theorem elliptic_linepair_subtracted_bounds {f : (Fin 2 → ℂ) → ℂ} {n m v : ℂ} {t τ D : ℝ}
    (hn : ‖n‖=1) (hm : ‖m‖=1) (hv : ‖v‖ ≤ 1) (ht : 0 ≤ t) (ht₁ : t ≤ 1) (htv : t*‖v‖ ≤ τ)
    (hτ : 0 ≤ τ) (hD : 0 ≤ D) {p q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt (fun z ↦ f z-ellipticLinePairSquare t n m v z) q 0)
    (hlow : ∀ i : Fin 5, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) i| ≤ D)
    (hc : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 3| ≤ D*τ)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ)
    (h₄ : ∀ i : Fin 5, |(realBinaryRow p 4).coeff i-roundQuarticRow.coeff i| ≤ D*τ) :
    (∀ i : Fin 4, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff q (realSlice x) i| ≤ D+96) ∧
    (∀ j, ‖(realBinaryRow q 3).coeff j‖ ≤ 27*(D+64)*τ) ∧ (∀ j, ‖(realBinaryRow q 5).coeff j‖ ≤ 243*D*τ) ∧
    ∀ i : Fin 5, |(realBinaryRow q 4).coeff i-(ellipticLinePairReference t n m).coeff i| ≤ D*τ := by
  obtain ⟨hq₄,hq₅⟩ := elliptic_linepair_subtracted_rows hp hq
  have h₃ (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 1) : |directionalCoeff q (realSlice x) 3| ≤ (D+64)*τ := by
    rw [elliptic_linepair_subtracted_jet hp hq]
    apply (abs_sub ..).trans
    linarith only [hc x hx,(elliptic_linepair_coefficient_bounds hn hm hv ht hx).2,htv]
  refine ⟨?_,fun j ↦ (realBinaryRow_inner (by positivity) h₃ j).trans_eq (by ring),?_,?_⟩
  · intro i x hx
    rw [elliptic_linepair_subtracted_jet hp hq]
    apply (abs_sub ..).trans
    linarith only [hlow ⟨i.val,by omega⟩ x hx,(elliptic_linepair_coefficient_bounds hn hm hv ht hx).1 ⟨i.val,by omega⟩,ht₁]
  · intro j
    rw [hq₅]
    exact (realBinaryRow_inner (mul_nonneg hD hτ) h₅ j).trans_eq (by ring)
  · intro i
    rw [hq₄,ellipticLinePairReference,coeff_sub,coeff_sub,sub_sub_sub_cancel_right]
    exact h₄ i

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
