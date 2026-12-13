import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PlanarShellScale
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFlagParameters

/-! A common lower bound for the flag volume swept by any terminal radius in a shell. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stopped_shell_flag_volume (h : ℕ) {c g : ℝ} (hc : 0 < c) (hg : 0 < g) :
    ∃ v : ℝ, 0 < v ∧ ∀ {P : StoppingInput (3+h)} {T : StoppingInput 2} {B l : ℝ},
      ReachesStoppedResidual c B P T → 0 < l → l ≤ (T.L:ℝ) → (T.L:ℝ) ≤ 2*l →
      ENNReal.ofReal (v * (P.r^(6+4*h)*l^h/l^3)) ≤
        volume (flagSamplingBox h g P.r (planarShellScale P T c)) := by
  let b := min 1 (2/c)
  let D := max (((min 1 (c/4))^(3+h))⁻¹) (2/c)
  let m := (2*g)^((h+4)*(h+3))
  have hb : 0 < b := lt_min zero_lt_one (by positivity)
  have hD : 0 < D := (show 0 < 2/c by positivity).trans_le (le_max_right ..)
  have hm : 0 < m := by dsimp [m]; positivity
  refine ⟨m*(b^h/(2*D)^3),by positivity,?_⟩
  intro P T B l path hl hla hal
  let s := planarShellScale P T c
  obtain ⟨hrs,_,hsD,hmin,_⟩ := planarShellScale_bounds path hc
  have hs : 0 < s := P.threshold_pos.trans_le hrs
  have hlo : b*l ≤ s := (mul_le_mul_of_nonneg_left hla hb.le).trans ((le_min
    ((mul_le_mul_of_nonneg_right (min_le_left 1 (2/c)) T.radius_pos.le).trans
      (by simpa only [one_mul] using T.radius_le : 1*(T.L:ℝ) ≤ 1))
    (mul_le_mul_of_nonneg_right (min_le_right 1 (2/c)) T.radius_pos.le)).trans hmin)
  have hup : s ≤ (2*D)*l := hsD.trans ((mul_le_mul_of_nonneg_left hal hD.le).trans_eq (by ring))
  have hv := flag_sampling_volume h P.threshold_pos.le hs hg.le
  change (volume (flagSamplingBox h g P.r s)).toReal = m*(P.r^(6+4*h)*s^h/s^3) at hv
  apply le_trans _ ENNReal.ofReal_toReal_le
  rw [hv]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm.le
  calc b^h/(2*D)^3*(P.r^(6+4*h)*l^h/l^3) =
           P.r^(6+4*h)*(b*l)^h/((2*D)*l)^3 := by simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]; ring
       _ ≤ _ := div_le_div₀ (mul_nonneg (pow_nonneg P.threshold_pos.le _) (pow_nonneg hs.le _))
         (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hb.le hl.le) hlo _)
           (pow_nonneg P.threshold_pos.le _)) (pow_pos hs _) (pow_le_pow_left₀ hs.le hup _)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
