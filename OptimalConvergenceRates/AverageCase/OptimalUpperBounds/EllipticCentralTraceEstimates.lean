import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticUniformCentralCircles
import Mathlib.Analysis.Complex.Liouville

/-! The finite Laurent approximation to the normalized central trace
controls its modulus on two reciprocal circles and bounds its derivative
there by Cauchy's estimate. -/

noncomputable section

open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_central_derivative_bound {f : ℂ → ℂ} {M : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedAnnulus (1/4) 4))
    (hM : ∀ z ∈ closedAnnulus (1/4) 4, ‖f z‖ ≤ M) {z : ℂ} (hl : 1/2 ≤ ‖z‖) (hu : ‖z‖ ≤ 2) :
    ‖deriv f z‖ ≤ 8*M := by
  have hinc : closedBall z (1/8) ⊆ closedAnnulus (1/4) 4 := by
    intro w hw
    have hd : ‖w-z‖ ≤ 1/8 := by simpa only [mem_closedBall,dist_eq_norm] using hw
    have hlo := norm_sub_norm_le z w
    rw [norm_sub_rev] at hlo
    exact ⟨by linarith, by linarith only [norm_sub_norm_le w z,hd,hu]⟩
  have hdiff : DiffContOnCl ℂ f (ball z (1/8)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z (by norm_num : (1/8 : ℝ) ≠ 0)]
    exact (hf.mono hinc).differentiableOn
  have H := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1/8) hdiff
    (fun w hw ↦ hM w (hinc (sphere_subset_closedBall hw)))
  linarith only [H]

theorem elliptic_central_trace_estimates {m A : ℝ} (hm : 0 < m) (hA : 0 ≤ A) :
    ∃ ε d C : ℝ, 0 < ε ∧ 0 < d ∧ 0 < C ∧ ∀ {v : ℝ}, 0 < v → ∀ (a : Fin 9 → ℂ), m ≤ ‖a‖ → ‖a‖ ≤ A →
      ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedAnnulus (1/4) 4) →
      (∀ z ∈ closedAnnulus (1/4) 4, ‖z^4*f z - (v : ℂ)*(ellipticCentralPolynomial a).eval z‖ ≤ v*ε) →
      (∀ z ∈ closedAnnulus (1/4) 4, ‖f z‖ ≤ C*v) ∧ ∃ s ∈ Ioo (1/2 : ℝ) (3/4),
        ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = s⁻¹ → d*v ≤ ‖f z‖ ∧ ‖deriv f z‖ ≤ 8*C*v := by
  obtain ⟨δ,hδ,H⟩ := elliptic_uniform_central_circles (M := A) hm
  let C := 256*(1 + 9*4^8*A)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min 1 (δ/2),δ/32,C,lt_min zero_lt_one (by positivity),by positivity,hC,?_⟩
  intro v hv a hma ha f hf herr
  let P := ellipticCentralPolynomial a
  have hnorm (z : ℂ) : ‖(v : ℂ)*P.eval z‖ = v*‖P.eval z‖ := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.le]
  have hsup (z : ℂ) (hz : z ∈ closedAnnulus (1/4) 4) : ‖f z‖ ≤ C*v := by
    have hP := (ellipticCentralPolynomial_norm (a := a) (by norm_num : (1 : ℝ) ≤ 4) hz.2).trans
      (mul_le_mul_of_nonneg_left ha (by norm_num))
    have hdiff := norm_sub_norm_le (z^4*f z) ((v : ℂ)*P.eval z)
    rw [norm_mul,norm_pow,hnorm] at hdiff
    have hp := mul_le_mul_of_nonneg_left hP hv.le
    have he := (herr z hz).trans (mul_le_mul_of_nonneg_left (min_le_left ..) hv.le)
    have hlow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4) hz.1 4) (norm_nonneg (f z))
    dsimp only [P] at hdiff
    dsimp only [C]
    linarith only [hdiff,hp,he,hlow]
  refine ⟨hsup,?_⟩
  obtain ⟨s,hs,hb⟩ := H a hma ha
  have hsi : s⁻¹ ≤ 2 := by simpa using (inv_le_inv₀ (lt_trans (by norm_num) hs.1) (by norm_num : (0 : ℝ) < 1/2)).mpr hs.1.le
  have hsi' : 1 ≤ s⁻¹ := (one_le_inv₀ (lt_trans (by norm_num) hs.1)).mpr (by linarith only [hs.2])
  refine ⟨s,hs,?_⟩
  intro z hz
  have hsides : 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by rcases hz with h|h <;> rw [h] <;> constructor <;> linarith only [hs.1,hs.2,hsi,hsi']
  have hzC : z ∈ closedAnnulus (1/4) 4 := ⟨by linarith only [hsides.1],by linarith only [hsides.2]⟩
  have hdiff := norm_sub_norm_le ((v : ℂ)*P.eval z) (z^4*f z)
  rw [norm_sub_rev,hnorm,norm_mul,norm_pow] at hdiff
  have hp := mul_le_mul_of_nonneg_left (hb z hz) hv.le
  have he := (herr z hzC).trans (mul_le_mul_of_nonneg_left (min_le_right ..) hv.le)
  have hhigh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hsides.2 4) (norm_nonneg (f z))
  dsimp only [P] at hdiff
  refine ⟨by linarith only [hdiff,hp,he,hhigh],?_⟩
  simpa only [mul_assoc] using elliptic_central_derivative_bound hf hsup hsides.1 hsides.2

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
