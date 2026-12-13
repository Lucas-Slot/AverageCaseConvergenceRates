import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskReflection
import Mathlib.Analysis.Complex.BorelCaratheodory

/-! On the smaller disk, a disk function almost attaining its sup norm at
zero varies by at most twice the norm deficit. For a Laurent factor this
deficit follows from its reflected product on the boundary. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem disk_oscillation_of_norm_deficit {G : ℂ → ℂ} {M d : ℝ} (hd : 0 < d)
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ M)
    (h₀ : M - ‖G 0‖ ≤ d) {z : ℂ} (hz : ‖z‖ ≤ 1/2) : ‖G z-G 0‖ ≤ 2*d := by
  let u := exp (((G 0).arg : ℂ)*I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
  have hn : u ≠ 0 := exp_ne_zero _
  have he : u⁻¹*G 0 = (‖G 0‖ : ℂ) := by
    calc
      _ = u⁻¹*((‖G 0‖ : ℂ)*u) := congrArg (u⁻¹*·) (norm_mul_exp_arg_mul_I _).symm
      _ = _ := by field_simp
  let F (z : ℂ) := u⁻¹*(G z-G 0)
  have hF : DifferentiableOn ℂ F (ball 0 1) := (differentiableOn_const (u⁻¹)).mul (hG.sub (differentiableOn_const (G 0)))
  have hFb (w : ℂ) (hw : w ∈ ball 0 1) : (F w).re ≤ d := by
    simp only [F,mul_sub,he,sub_re,ofReal_re]
    have h := re_le_norm (u⁻¹*G w)
    rw [norm_mul,norm_inv,hu,inv_one,one_mul] at h
    linarith only [h,hM w hw,h₀]
  have hb := Complex.borelCaratheodory_zero hd hF hFb zero_lt_one
    (mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num))) (by simp [F])
  simp only [F,norm_mul,norm_inv,hu,inv_one,one_mul] at hb
  apply hb.trans
  rw [div_le_iff₀ (by linarith : 0 < 1-‖z‖)]
  nlinarith only [mul_le_mul_of_nonneg_left hz hd.le]

/-- Let a boundary trace `H` have amplitude at most `b+e` and reflected
product within `b*e+e²` of `b²`. A disk function agreeing with `H` to
precision `e` on the circle has oscillation at most `14*e` on the half disk. -/
theorem disk_factor_oscillation {H G : ℂ → ℂ} {b e : ℝ} (hb : 0 ≤ b) (he : 0 < e)
    (hG : AnalyticOnNhd ℂ G (closedBall 0 1))
    (hH : ∀ z : ℂ, ‖z‖ = 1 → ‖H z‖ ≤ b+e)
    (hprod : ∀ z : ℂ, ‖z‖ = 1 → ‖H z*conj (H (conj z))-(b : ℂ)^2‖ ≤ b*e+e^2)
    (hclose : ∀ z : ℂ, ‖z‖ = 1 → ‖G z-H z‖ ≤ e) :
    ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖G z-G 0‖ ≤ 14*e := by
  let M := b+2*e
  have hM : 0 < M := by dsimp [M]; linarith
  have hGb := disk_max_bound zero_lt_one hG (M := M) (by
    intro z hz
    obtain (hz' : ‖z‖ = 1) := by simpa [mem_sphere] using hz
    linarith only [norm_le_norm_sub_add (G z) (H z), hclose z hz',hH z hz',show M=b+2*e from rfl])
  let D (z : ℂ) := G z*diskReflect G z-(b : ℂ)^2
  have hD : AnalyticOnNhd ℂ D (closedBall 0 1) := fun z hz ↦
    ((hG z hz).mul (diskReflect_analyticAt (hG _ (by simpa [mem_closedBall_zero_iff] using hz)))).sub
      analyticAt_const
  have hDb := disk_max_bound zero_lt_one hD (M := 3*b*e+4*e^2) (by
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    have hzc : ‖conj z‖ = 1 := by simpa using hz'
    have hGC := hGb (conj z) (mem_closedBall_zero_iff.mpr hzc.le)
    have hGC' : ‖conj (G (conj z))‖ ≤ M := by simpa using hGC
    have herr : ‖conj (G (conj z))-conj (H (conj z))‖ ≤ e := by
      rw [← map_sub, norm_conj]; exact hclose _ hzc
    have heq : D z = (G z-H z)*conj (G (conj z)) +
        H z*(conj (G (conj z))-conj (H (conj z))) +
        (H z*conj (H (conj z))-(b : ℂ)^2) := by unfold D diskReflect; ring
    rw [heq]
    apply (norm_add_le ..).trans
    apply add_le_add (norm_add_le ..) le_rfl |>.trans
    simp only [norm_mul]
    have h₁ := mul_le_mul (hclose z hz') hGC' (norm_nonneg _) he.le
    have h₂ := mul_le_mul (hH z hz') herr (norm_nonneg _) (add_nonneg hb he.le)
    dsimp [M] at h₁
    linarith only [h₁,h₂,hprod z hz'])
  have h0 := hDb 0 (mem_closedBall_self zero_le_one)
  change ‖G 0 * conj (G (conj 0))-(b : ℂ)^2‖ ≤ _ at h0
  rw [map_zero, Complex.mul_conj', ← ofReal_pow, ← ofReal_pow, ← ofReal_sub] at h0
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h0
  have hl := (le_abs_self (b^2 - ‖G 0‖^2)).trans h0
  have hmax := hGb 0 (mem_closedBall_self zero_le_one)
  have hsmall : M - ‖G 0‖ ≤ 7*e := by
    apply le_of_mul_le_mul_left _ hM
    have h := mul_nonneg (norm_nonneg (G 0)) (sub_nonneg.mpr hmax)
    dsimp [M] at *
    nlinarith only [hl,h,sq_nonneg e]
  intro z hz
  have H := disk_oscillation_of_norm_deficit (show 0 < 7*e by positivity)
    (hG.mono ball_subset_closedBall).differentiableOn (fun w hw ↦ hGb w (ball_subset_closedBall hw))
    hsmall hz
  linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
