import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularTraceTaylor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskWienerFactors

/-! Two horizontal and two vertical real Wiener lifts of a real annular trace.
The positive Laurent coefficients are bounded by the outer amplitude, and
the negative coefficients by the neck scale and the square root of the error. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem annular_wiener_squares {a : ℝ} (ha : a ≠ 0) (hs : |a| < 1/2)
    {f : ℂ → ℂ} (hfac : HasAnnularSpectralFactor f |a|) {m L γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 ≤ η) (hL : |L| ≤ γ^2)
    (hout : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ γ^2)
    (hn : ∀ t : ℝ, |a| ≤ |t| → |t| ≤ 1/2 → 0 ≤ (f t).re)
    (ht : ∀ z : ℂ, |a| ≤ ‖z‖ → ‖z‖ ≤ 1/2 →
      ‖f z-((m : ℂ)+(L : ℂ)*z)‖ ≤ (γ*‖z‖)^2+η^2) :
    ∃ A B N M : BidiskWiener, ‖A‖ ≤ 4*γ ∧ ‖B‖ ≤ 4*γ ∧
      ‖N‖ ≤ 28*(8*γ*|a|+4*η) ∧ ‖M‖ ≤ 28*(8*γ*|a|+4*η) ∧
      ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → x*y = 16*(a : ℂ) →
        f (x/4) = (wienerEval A (x,0)+wienerEval N (0,y))^2 +
          (wienerEval B (x,0)+wienerEval M (0,y))^2 := by
  let b := Real.sqrt (max m 0)
  let e := 8*γ*|a|+4*η
  have he : 0 < e := by dsimp [e]; positivity
  have hs₀ := abs_pos.mpr ha
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsmall : 4*(γ*|a|+η) ≤ e := by dsimp [e]; nlinarith only [mul_nonneg hγ.le hs₀.le]
  have hbound := annular_inner_taylor hγ hη hs₀ hs.le hL hn ht
  obtain ⟨P,Q,hP,hQ,_,hPQ,heq⟩ := annular_factor_bound ha hs hfac hγ.le hb he
    (by dsimp [e]; linarith) hout (by
      intro z hz
      apply (hbound z hz).trans
      change b*(4*(γ*|a|+η))+(4*(γ*|a|+η))^2 ≤ b*e+e^2
      gcongr)
  have hhalf : closedBall (0 : ℂ) (1/2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  obtain ⟨A,B,hA,hB,hu⟩ := complex_disk_wiener_factors true (hP.mono hhalf)
    (fun z hz ↦ (hPQ z (mem_closedBall_zero_iff.mp hz)).1)
  obtain ⟨N,M,hN,hM,hv⟩ := complex_disk_wiener_factors false (hQ.mono (hhalf.trans ball_subset_closedBall))
    (fun z hz ↦ (hPQ z (mem_closedBall_zero_iff.mp hz)).2)
  refine ⟨A,B,N,M,by linarith only [hA],by linarith only [hB],
    by change ‖N‖ ≤ 28*e; linarith only [hN],by change ‖M‖ ≤ 28*e; linarith only [hM],?_⟩
  intro x y hx hy hxy
  have han : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hne : x ≠ 0 := by intro h; rw [h,zero_mul] at hxy; exact (mul_ne_zero (by norm_num) han) hxy.symm
  have hxy' : (x/4)*(y/4) = (a : ℂ) := by linear_combination hxy/16
  have hv' : (a : ℂ)/(x/4) = y/4 := (div_eq_iff (div_ne_zero hne (by norm_num))).mpr (by rw [mul_comm]; exact hxy'.symm)
  have hv'' : (a : ℂ)/conj (x/4) = conj y/4 := by
    simpa only [map_div₀,conj_ofReal,map_ofNat] using congrArg (conj : ℂ → ℂ) hv'
  have h₁ : |a| ≤ ‖x/4‖ := by
    have H := congrArg norm hxy'
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at H
    have h : ‖y/4‖ ≤ 1 := by rw [norm_div]; norm_num; linarith
    exact H ▸ mul_le_of_le_one_right (norm_nonneg _) h
  have h₂ : ‖x/4‖ < 1 := by rw [norm_div]; norm_num; linarith
  have hconj (F : BidiskWiener) (x y : ℂ) :
      conj (wienerEval F (conj x,conj y)) = wienerEval F (x,y) := by rw [wienerEval_conj,conj_conj]
  have hx' (F : BidiskWiener) : conj (wienerEval F (conj x,0)) = wienerEval F (x,0) := by simpa using hconj F x 0
  have hy' (F : BidiskWiener) : conj (wienerEval F (0,conj y)) = wienerEval F (0,y) := by simpa using hconj F 0 y
  have hxT := hu x 0 hx (by simp)
  have hyT := hv 0 y (by simp) hy
  have hxC := hu (conj x) 0 (by simpa using hx) (by simp)
  have hyC := hv 0 (conj y) (by simp) (by simpa using hy)
  simp only [ite_true,ite_false,Bool.false_eq_true] at hxT hyT hxC hyC
  rw [heq _ h₁ h₂,hv',hv'',map_div₀,map_ofNat,hxT,hyT,hxC,hyC]
  simp only [map_add,map_mul,conj_I,hx',hy']
  linear_combination (norm := ring_nf) -(wienerEval B (x,0)+wienerEval M (0,y))^2 * Complex.I_sq

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
