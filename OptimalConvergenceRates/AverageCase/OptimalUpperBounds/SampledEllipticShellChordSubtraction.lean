import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChartLines

/-! # Lifting a lower bound for the signed angular minimum to a quartic subtraction -/

noncomputable section
open Set Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- On the minimizing disk, multiplication of the signed quotient by the
squared chord length gives a quartic line-pair lower bound. Exterior quartic
growth extends the same subtraction to the whole comparison set. -/
theorem elliptic_chord_pair_subtract {f F : ℂ → ℝ} {S : Set ℂ} {v n m : ℂ}
    {K R t : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) (hn : ‖n‖=1) (hm : ‖m‖=1)
    (hK : t*R^2 ≤ K)
    (hpair : ∀ w : ℂ, K*(conj n*w).re^2*(conj m*w).re^2 ≤ F w)
    (hin : ∀ z ∈ S, ‖z-v‖ ≤ R → F (z-v) ≤ ‖z-v‖^2*(f z-f v))
    (hout : ∀ z ∈ S, R ≤ ‖z-v‖ → t*‖z-v‖^4 ≤ f z-f v) :
    ∀ z ∈ S, t*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2 ≤ f z-f v := by
  intro z hz
  let w := z-v
  by_cases he : w=0
  · have H : z=v := sub_eq_zero.mp he
    simp [H]
  rcases le_total ‖w‖ R with hi | ho
  · have hK' : t*‖w‖^2 ≤ K := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi 2) ht).trans hK
    have H := (hpair w).trans (hin z hz hi)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' (sq_nonneg (conj n*w).re))
      (sq_nonneg (conj m*w).re)
    apply le_of_mul_le_mul_left (a:=‖w‖^2) _ (sq_pos_of_pos (norm_pos_iff.mpr he))
    exact (by nlinarith only [h,H] : ‖w‖^2*(t*(conj n*w).re^2*(conj m*w).re^2) ≤ ‖w‖^2*(f z-f v))
  · have hn' : |(conj n*w).re| ≤ ‖w‖ := (Complex.abs_re_le_norm _).trans_eq (by simp [norm_mul,hn])
    have hm' : |(conj m*w).re| ≤ ‖w‖ := (Complex.abs_re_le_norm _).trans_eq (by simp [norm_mul,hm])
    calc t*(conj n*w).re^2*(conj m*w).re^2 ≤ t*‖w‖^2*‖w‖^2 := by
           rw [←sq_abs (conj n*w).re,←sq_abs (conj m*w).re]; gcongr
         _ = t*‖w‖^4 := by ring
         _ ≤ _ := hout z hz ho

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
