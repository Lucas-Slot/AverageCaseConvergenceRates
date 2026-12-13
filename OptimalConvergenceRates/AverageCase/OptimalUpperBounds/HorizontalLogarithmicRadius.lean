import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A holomorphic function bounded on a real diameter stays uniformly bounded
on a complex disk with radius inverse in its logarithmic complex bound. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def halfDiskBarrier (s : ℝ) (z : ℂ) : ℂ := z*z-((2*s : ℝ) : ℂ)*I*z

private theorem halfDiskBarrier_re (s : ℝ) (z : ℂ) :
    (halfDiskBarrier s z).re = z.re^2-z.im^2+2*s*z.im := by
  simp only [halfDiskBarrier,sub_re,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im]
  ring

/-- An exponential bound on the unit disk costs only an inverse linear loss in its
logarithm. The codomain and the number of components are arbitrary. -/
theorem analytic_real_diameter_log_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hf : ∀ z, ‖z‖ ≤ 1 → AnalyticAt ℂ f z)
    (hreal : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ A)
    (hcomplex : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ A*Real.exp M)
    {z : ℂ} (hz : ‖z‖ ≤ 1/(4*(1+M))) : ‖f z‖ ≤ A*Real.exp 1 := by
  let s : ℝ := if 0 ≤ z.im then 1 else -1
  have hs : |s| = 1 := by dsimp only [s]; split <;> norm_num
  have hsz : 0 ≤ s*z.im := by
    dsimp only [s]
    split <;> rename_i hh
    · simpa only [one_mul] using hh
    · simpa only [neg_one_mul,neg_nonneg] using (le_of_not_ge hh)
  let D := closedBall (0 : ℂ) 1 ∩ {w : ℂ | 0 ≤ s*w.im}
  have hclosed : IsClosed D := isClosed_closedBall.inter (isClosed_le continuous_const (continuous_const.mul continuous_im))
  let p (w : ℂ) := Complex.exp (-((M : ℂ)*halfDiskBarrier s w))
  have hap (w : ℂ) : AnalyticAt ℂ p w := by dsimp only [p,halfDiskBarrier]; fun_prop
  have hp (w : ℂ) : ‖p w‖ = Real.exp (-(M*(halfDiskBarrier s w).re)) := by
    simp [p,Complex.norm_exp,Complex.mul_re]
  have ha : DiffContOnCl ℂ (fun w : ℂ ↦ p w • f w) D := by
    apply DifferentiableOn.diffContOnCl
    rw [hclosed.closure_eq]
    exact fun w hw ↦ ((hap w).smul (hf w (mem_closedBall_zero_iff.mp hw.1))).differentiableAt.differentiableWithinAt
  have hb (w : ℂ) (hw : w ∈ frontier D) : ‖p w • f w‖ ≤ A := by
    obtain ⟨hwD,hwside⟩ := hclosed.frontier_subset hw
    have hn := mem_closedBall_zero_iff.mp hwD
    change 0 ≤ s*w.im at hwside
    rw [norm_smul,hp]
    rcases frontier_inter_subset (closedBall (0 : ℂ) 1) {w : ℂ | 0 ≤ s*w.im} hw with ha | hb
    · have hnorm : ‖w‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using frontier_closedBall_subset_sphere ha.1
      have hy : |s*w.im| ≤ 1 := by rw [abs_mul,hs,one_mul]; exact (abs_im_le_norm w).trans hn
      have hsq : (s*w.im)^2 = w.im^2 := by rw [← sq_abs (s*w.im),abs_mul,hs,one_mul,sq_abs]
      have hsum := Complex.sq_norm_sub_sq_re w
      rw [hnorm] at hsum
      have hbar : 1 ≤ (halfDiskBarrier s w).re := by
        rw [halfDiskBarrier_re]
        nlinarith only [hsum,hsq,mul_nonneg hwside (sub_nonneg.mpr (le_abs_self (s*w.im) |>.trans hy))]
      calc
        _ ≤ Real.exp (-(M*(halfDiskBarrier s w).re))*(A*Real.exp M) :=
          mul_le_mul_of_nonneg_left (hcomplex w hn) (Real.exp_pos _).le
        _ = A*Real.exp (M-M*(halfDiskBarrier s w).re) := by rw [Real.exp_sub]; rw [Real.exp_neg]; ring
        _ ≤ A*Real.exp 0 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith only [mul_le_mul_of_nonneg_left hbar hM])) hA
        _ = A := by simp
    · have hzero : (0 : ℝ) = s*w.im := frontier_le_subset_eq continuous_const (continuous_const.mul continuous_im) hb.2
      have hsn : s ≠ 0 := by intro hh; simp [hh] at hs
      have hi := (mul_eq_zero.mp hzero.symm).resolve_left hsn
      have he : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [hi])
      have hh := hreal w.re ((abs_re_le_norm w).trans hn)
      rw [he] at hh
      have hbar : 0 ≤ (halfDiskBarrier s w).re := by rw [halfDiskBarrier_re,hi]; nlinarith only [sq_nonneg w.re]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((Real.exp_le_one_iff).mpr (neg_nonpos.mpr (mul_nonneg hM hbar)))).trans hh
  have hd : 0 < 4*(1+M) := by positivity
  have hzn : ‖z‖ ≤ 1 := hz.trans ((div_le_iff₀ hd).mpr (by linarith))
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset (inter_subset_left : D ⊆ closedBall (0 : ℂ) 1)) ha hb (z := z)
    (subset_closure ⟨mem_closedBall_zero_iff.mpr hzn,hsz⟩)
  have hbar : (halfDiskBarrier s z).re ≤ 3*‖z‖ := by
    rw [halfDiskBarrier_re]
    have hre := pow_le_pow_left₀ (abs_nonneg z.re) (abs_re_le_norm z) 2
    rw [sq_abs] at hre
    have him : s*z.im ≤ ‖z‖ := (le_abs_self _).trans (by rw [abs_mul,hs,one_mul]; exact abs_im_le_norm z)
    nlinarith only [hre,him,sq_nonneg z.im,mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hzn)]
  have hex : M*(halfDiskBarrier s z).re ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hbar hM,(le_div_iff₀ hd).mp hz,norm_nonneg z,
      mul_nonneg hM (norm_nonneg z)]
  rw [norm_smul,hp,Real.exp_neg,inv_mul_eq_div] at hmax
  exact ((div_le_iff₀ (Real.exp_pos _)).mp hmax).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) hA)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
