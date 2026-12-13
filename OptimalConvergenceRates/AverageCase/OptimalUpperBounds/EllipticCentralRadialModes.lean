import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticConicModes
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRadialStraightening

/-! On the central conic annulus all four true harmonics contribute at
their scaled amplitude. Their variation under radial displacement is
linear in the displacement, while the error starts at fifth order. -/

noncomputable section

open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ellipticConicPoint_norm {R : ℝ} (hR : 0 ≤ R) {z : ℂ} {L : ℝ} (hz : ‖z‖ ≤ L) (hi : ‖z⁻¹‖ ≤ L) :
    ‖ellipticConicPoint R z‖ ≤ R*L := by
  change max ‖(R : ℂ)*z‖ ‖(R : ℂ)*z⁻¹‖ ≤ R*L
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hR] using max_le
    (mul_le_mul_of_nonneg_left hz hR) (mul_le_mul_of_nonneg_left hi hR)

theorem ellipticConicPoint_product (R : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (ellipticConicPoint R z).1*(ellipticConicPoint R z).2 = ((R^2 : ℝ) : ℂ) := by
  dsimp [ellipticConicPoint]
  push_cast
  field_simp [hz] <;> ring

theorem elliptic_central_radial_mode_bounds {R m η : ℝ} (hR : 0 < R) {h : Fin 4 → ℂ}
    (hm : ‖ellipticScaledModes R h‖ ≤ m) {P : ℂ × ℂ → ℂ}
    (herr : ∀ w : ℂ × ℂ, ‖w‖ ≤ 8*R → ‖P w-ellipticConicModes h w‖ ≤ η)
    {z : ℂ} (hz : z ∈ closedAnnulus (1/4) 4) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    let x := ellipticConicPoint R z
    ‖ellipticRadialEval P (x,t)‖ ≤ η+32768*m ∧
    ‖ellipticRadialEval P (x,t)-ellipticConicModes h x‖ ≤ η+30720*m*‖t‖ := by
  intro x
  let w : ℂ × ℂ := (z,z⁻¹)
  have hz₀ : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) hz.1
  have hi : ‖z⁻¹‖ ≤ 4 := by simpa [norm_inv] using (inv_le_inv₀ hz₀ (by norm_num : (0 : ℝ) < 1/4)).mpr hz.1
  have hw : ‖w‖ ≤ 4 := max_le hz.2 hi
  have hscale : ‖1+t‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hx : ‖x‖ ≤ 4*R := (ellipticConicPoint_norm hR.le hz.2 hi).trans_eq (mul_comm ..)
  have hx' : ‖(1+t) • x‖ ≤ 8*R := by
    rw [norm_smul]
    exact (mul_le_mul hscale hx (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hw' : ‖(1+t) • w‖ ≤ 8 := by
    rw [norm_smul]
    exact (mul_le_mul hscale hw (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have he (v : ℂ) : ellipticConicModes h (v • x) = ellipticConicModes (ellipticScaledModes R h) (v • w) :=
    ellipticConicModes_central R h z v
  have he₀ := he 1
  simp only [one_smul] at he₀
  have hq : ‖ellipticConicModes h ((1+t) • x)‖ ≤ 32768*m := by
    rw [he]
    have H := (ellipticConicModes_norm (h := ellipticScaledModes R h) (by norm_num : (1 : ℝ) ≤ 8) hw').trans
      (mul_le_mul_of_nonneg_left hm (by norm_num))
    norm_num at H
    exact H
  have hd : ‖ellipticConicModes h ((1+t) • x)-ellipticConicModes h x‖ ≤ 30720*m*‖t‖ := by
    rw [he,he₀]
    have H := ellipticConicModes_radial_change (h := ellipticScaledModes R h) (by norm_num : (1 : ℝ) ≤ 4) hw ht
    norm_num at H
    exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (norm_nonneg t))
  have htail := herr _ hx'
  constructor
  · change ‖P ((1+t) • x)‖ ≤ _
    linarith only [norm_sub_norm_le (P ((1+t) • x)) (ellipticConicModes h ((1+t) • x)),htail,hq]
  · have H := norm_sub_le_norm_sub_add_norm_sub (P ((1+t) • x)) (ellipticConicModes h ((1+t) • x)) (ellipticConicModes h x)
    exact H.trans (add_le_add htail hd)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
