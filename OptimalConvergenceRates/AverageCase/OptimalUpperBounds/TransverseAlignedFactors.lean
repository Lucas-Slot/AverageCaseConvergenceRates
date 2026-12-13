import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskTwoSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryAnalyticDivision

/-! Spectral factors of the restriction in X, rotated at zero to match
the constant part of the affine matrix column. Their divided differences
have bounds independent of the positive value at zero. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure TransverseDiskFunction (f : ℂ → ℂ) (R M : ℝ) : Prop where
  analytic : ∀ z, ‖z‖ < R → AnalyticAt ℂ f z
  bound : ∀ z, ‖z‖ < R → ‖f z‖ ≤ M
  real : ∀ x : ℝ, |x| < R → (f x).im=0

theorem TransverseDiskFunction.slope {f : ℂ → ℂ} {R M : ℝ} (h : TransverseDiskFunction f R M) (hR : 0 < R) :
    TransverseDiskFunction (dslope f 0) R (2*M/R) := by
  let F (z : ℂ × ℂ) := f z.2
  have H : BinaryDiskFamily F R M := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      have hy := (le_max_right ‖z.1‖ ‖z.2‖).trans_lt (mem_ball_zero_iff.mp hz)
      exact (h.analytic z.2 hy).comp (f := Prod.snd) analyticAt_snd
    · intro z hz
      exact h.bound _ ((le_max_right ‖z.1‖ ‖z.2‖).trans_lt (mem_ball_zero_iff.mp hz))
    · intro x y hz
      exact h.real y (by simpa using (le_max_right ‖(x : ℂ)‖ ‖(y : ℂ)‖).trans_lt (mem_ball_zero_iff.mp hz))
  have hs := H.slope hR
  have hm (z : ℂ) (hz : ‖z‖ < R) : ((0 : ℂ),z) ∈ ball (0 : ℂ × ℂ) R :=
    mem_ball_zero_iff.mpr (max_lt (by simpa using hR) hz)
  refine ⟨?_,fun z hz ↦ hs.bound _ (hm z hz),?_⟩
  · intro z hz
    exact (hs.analytic _ (hm z hz)).comp (f := fun z : ℂ ↦ ((0 : ℂ),z)) (analyticAt_const.prod analyticAt_id)
  · intro x hx
    simpa only [F,axisSlope,ofReal_zero] using hs.real 0 x (by simpa using hm (x : ℂ) (by simpa using hx))

structure TransverseAlignedFactors (f : ℂ → ℂ) (R b M : ℝ) where
  first : ℂ → ℂ
  second : ℂ → ℂ
  first_data : TransverseDiskFunction first R M
  second_data : TransverseDiskFunction second R M
  first_zero : first 0=(b : ℂ)
  second_zero : second 0=0
  squares : ∀ x : ℝ, |x| < R → (first x)^2+(second x)^2=f x

theorem transverse_aligned_factors {f : ℂ → ℂ} {R b M : ℝ} (hR : 0 < R) (hb : 0 < b)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hn : NonnegativeDiameter f R)
    (hM : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) (hf₀ : f 0=((b^2 : ℝ) : ℂ)) :
    Nonempty (TransverseAlignedFactors f R b (2*(M+1))) := by
  obtain ⟨p,q,hp,hq,hpq,hreal⟩ := analytic_disk_two_squares hR hf hn hM
  have hz : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  obtain ⟨hp₀,hq₀,he₀⟩ := hreal 0 (by simpa)
  simp only [ofReal_zero,hf₀] at hp₀ hq₀ he₀
  let p₀ := (p 0).re
  let q₀ := (q 0).re
  have hpr : p 0=(p₀ : ℂ) := Complex.ext rfl (by simpa only [ofReal_im] using hp₀)
  have hqr : q 0=(q₀ : ℂ) := Complex.ext rfl (by simpa only [ofReal_im] using hq₀)
  rw [hpr,hqr,←ofReal_pow,←ofReal_pow,←ofReal_add] at he₀
  have he : p₀^2+q₀^2=b^2 := ofReal_injective he₀
  let a := p₀/b
  let c := q₀/b
  have hac : a^2+c^2=1 := by dsimp only [a,c]; rw [div_pow,div_pow,←add_div,he,div_self (by positivity)]
  have ha : |a| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,one_pow]; linarith only [hac,sq_nonneg c])
  have hc : |c| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,one_pow]; linarith only [hac,sq_nonneg a])
  let g (z : ℂ) := (a : ℂ)*p z+(c : ℂ)*q z
  let j (z : ℂ) := (a : ℂ)*q z-(c : ℂ)*p z
  have hMp : 0 ≤ M := (norm_nonneg _).trans (hM _ (ball_subset_closedBall hz))
  have hbound {z : ℂ} (hz' : z ∈ ball 0 R) : ‖p z‖ ≤ M+1 ∧ ‖q z‖ ≤ M+1 := by
    obtain ⟨HP,HQ⟩ := hpq z hz'
    exact ⟨by nlinarith only [HP,sq_nonneg (‖p z‖-1),hMp],by nlinarith only [HQ,sq_nonneg (‖q z‖-1),hMp]⟩
  have hmul {d : ℝ} (hd : |d| ≤ 1) {u : ℂ} (hu : ‖u‖ ≤ M+1) : ‖(d : ℂ)*u‖ ≤ M+1 := by
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans hu
  have hball {x : ℝ} (hx : |x| < R) : (x : ℂ) ∈ ball 0 R := by simpa [mem_ball_zero_iff] using hx
  have hr {x : ℝ} (hx : |x| < R) := hreal x (hball hx)
  have h₁ : TransverseDiskFunction g R (2*(M+1)) := by
    refine ⟨fun z hz' ↦ (analyticAt_const.mul (hp z (mem_ball_zero_iff.mpr hz'))).add
      (analyticAt_const.mul (hq z (mem_ball_zero_iff.mpr hz'))),?_,?_⟩
    · intro z hz'
      obtain ⟨HP,HQ⟩ := hbound (mem_ball_zero_iff.mpr hz')
      exact (norm_add_le ..).trans (by linarith only [hmul ha HP,hmul hc HQ])
    · intro x hx
      simp only [g,add_im,mul_im,ofReal_im,(hr hx).1,(hr hx).2.1,mul_zero,zero_mul,add_zero]
  have h₂ : TransverseDiskFunction j R (2*(M+1)) := by
    refine ⟨fun z hz' ↦ (analyticAt_const.mul (hq z (mem_ball_zero_iff.mpr hz'))).sub
      (analyticAt_const.mul (hp z (mem_ball_zero_iff.mpr hz'))),?_,?_⟩
    · intro z hz'
      obtain ⟨HP,HQ⟩ := hbound (mem_ball_zero_iff.mpr hz')
      exact (norm_sub_le ..).trans (by linarith only [hmul ha HQ,hmul hc HP])
    · intro x hx
      simp only [j,sub_im,mul_im,ofReal_im,(hr hx).1,(hr hx).2.1,mul_zero,zero_mul,add_zero,sub_zero]
  have hc' : (a : ℂ)^2+(c : ℂ)^2=1 := by exact_mod_cast hac
  refine ⟨⟨g,j,h₁,h₂,?_,?_,?_⟩⟩
  · have H : a*p₀+c*q₀=b := by dsimp only [a,c]; field_simp; nlinarith only [he]
    simpa only [g,hpr,hqr,←ofReal_mul,←ofReal_add] using congrArg ((↑) : ℝ → ℂ) H
  · dsimp only [j]; rw [hpr,hqr]
    have H : a*q₀-c*p₀=0 := by dsimp only [a,c]; ring
    exact_mod_cast H
  · intro x hx
    dsimp only [g,j]
    linear_combination ((p x)^2+(q x)^2)*hc'+(hr hx).2.2

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
