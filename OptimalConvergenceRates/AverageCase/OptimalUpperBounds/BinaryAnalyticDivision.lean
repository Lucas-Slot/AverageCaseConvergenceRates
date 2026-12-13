import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnalyticAxisDivision
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RealDeriv

/-! Division of a planar holomorphic function with zero first jet by the
three quadratic monomials, in the norm on a fixed bidisk. -/

noncomputable section

open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure BinaryDiskFamily (f : ℂ × ℂ → ℂ) (R M : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ f (ball 0 R)
  bound : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M
  real : ∀ x y : ℝ, ((x:ℂ),(y:ℂ)) ∈ ball 0 R → (f (x,y)).im = 0

private theorem pair_in_disk {R : ℝ} {a t : ℂ} (ha : ‖a‖ < R) (ht : ‖t‖ < R) :
    (a,t) ∈ ball 0 R := mem_ball_zero_iff.mpr (max_lt ha ht)

theorem BinaryDiskFamily.slope {f : ℂ × ℂ → ℂ} {R M : ℝ} (H : BinaryDiskFamily f R M) (hR : 0 < R) :
    BinaryDiskFamily (axisSlope f) R (2*M/R) := by
  have ha₀ (a t : ℂ) (h : (a,t) ∈ ball 0 R) : (a,(0:ℂ)) ∈ ball 0 R :=
    pair_in_disk ((le_max_left ..).trans_lt (mem_ball_zero_iff.mp h)) (by simpa using hR)
  have haf (a : ℂ) (ha : ‖a‖ < R) (t) (ht : t ∈ ball 0 R) : AnalyticAt ℂ (fun z ↦ f (a,z)) t :=
    (H.analytic _ (pair_in_disk ha (mem_ball_zero_iff.mp ht))).comp (analyticAt_const.prod analyticAt_id)
  constructor
  · intro p hp
    exact analytic_axisSlope (H.analytic p hp) (H.analytic _ (ha₀ p.1 p.2 hp))
  · rintro ⟨a,t⟩ h
    have ha := (le_max_left ‖a‖ ‖t‖).trans_lt (mem_ball_zero_iff.mp h)
    apply Complex.norm_dslope_le_div_of_mapsTo_ball (fun z hz ↦ (haf a ha z hz).differentiableAt.differentiableWithinAt) _
      (mem_ball_zero_iff.mpr ((le_max_right ..).trans_lt (mem_ball_zero_iff.mp h)))
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le ..).trans
    linarith [H.bound _ (ha₀ a t h),H.bound _ (pair_in_disk ha (mem_ball_zero_iff.mp hz))]
  · intro a t h
    have ha := (le_max_left ‖(a:ℂ)‖ ‖(t:ℂ)‖).trans_lt (mem_ball_zero_iff.mp h)
    by_cases ht : t=0
    · subst t
      let g (z : ℂ) := f ((a:ℂ),z)
      have hd : HasDerivAt g (deriv g 0) ((0:ℝ):ℂ) := (haf _ ha 0 (mem_ball_self hR)).differentiableAt.hasDerivAt
      have hh := imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd.comp_ofReal
      have he : (fun y : ℝ ↦ (g (y:ℂ)).im) =ᶠ[𝓝 0] fun _ ↦ 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0:ℝ)) hR)] with y hy
        exact H.real a y (pair_in_disk ha (by simpa using (mem_ball_zero_iff.mp hy)))
      have hv : (deriv g 0).im = 0 := hh.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he)
      simpa only [axisSlope,Complex.ofReal_zero,dslope_same] using hv
    · have h₀ : (f ((a:ℂ),0)).im = 0 := by simpa using H.real a 0 (by simpa using ha₀ _ _ h)
      have hh := congrArg Complex.im (axisSlope_mul f ((a:ℂ),(t:ℂ)))
      simp only [mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,sub_im,H.real a t h,h₀,sub_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left ht

theorem BinaryDiskFamily.horizontal {f : ℂ × ℂ → ℂ} {R M : ℝ} (H : BinaryDiskFamily f R M) (hR : 0 < R) :
    BinaryDiskFamily (fun p : ℂ × ℂ ↦ f (p.2,0)) R M := by
  have h (z : ℂ × ℂ) (hz : z ∈ ball 0 R) : (z.2,(0:ℂ)) ∈ ball 0 R :=
    pair_in_disk ((le_max_right ..).trans_lt (mem_ball_zero_iff.mp hz)) (by simpa using hR)
  exact ⟨fun z hz ↦ (H.analytic _ (h z hz)).comp (f := fun p : ℂ × ℂ ↦ (p.2,0)) (analyticAt_snd.prod analyticAt_const),
    fun z hz ↦ H.bound _ (h z hz),fun x y hy ↦ by
      simpa only [Complex.ofReal_zero] using H.real y 0 (by simpa only [Complex.ofReal_zero] using h _ hy)⟩

theorem binary_quadratic_division {f : ℂ × ℂ → ℂ} {R M : ℝ} (H : BinaryDiskFamily f R M)
    (hR : 0 < R) (h₀ : f (0,0)=0) (hx : deriv (fun z : ℂ ↦ f (z,0)) 0 = 0)
    (hy : deriv (fun z : ℂ ↦ f (0,z)) 0 = 0) :
    ∃ a b c : ℂ × ℂ → ℂ, BinaryDiskFamily a R (4*M/R^2) ∧ BinaryDiskFamily b R (4*M/R^2) ∧
      BinaryDiskFamily c R (4*M/R^2) ∧ ∀ z, f z = z.1^2*a z+z.1*z.2*b z+z.2^2*c z := by
  let F (z : ℂ × ℂ) := f (z.2,0)
  let G := axisSlope f
  let B (z : ℂ × ℂ) := G (z.2,0)
  let A (z : ℂ × ℂ) := axisSlope (axisSlope F) (0,z.1)
  let B' (z : ℂ × ℂ) := axisSlope B (0,z.1)
  let C := axisSlope G
  have hswap {g : ℂ × ℂ → ℂ} {N : ℝ} (hg : BinaryDiskFamily g R N) :
      BinaryDiskFamily (fun p : ℂ × ℂ ↦ g (0,p.1)) R N := by
    have h (p : ℂ × ℂ) (hp : p ∈ ball 0 R) : ((0:ℂ),p.1) ∈ ball 0 R :=
      pair_in_disk (by simpa using hR) ((le_max_left ..).trans_lt (mem_ball_zero_iff.mp hp))
    exact ⟨fun p hp ↦ (hg.analytic _ (h p hp)).comp (f := fun z : ℂ × ℂ ↦ (0,z.1)) (analyticAt_const.prod analyticAt_fst),
      fun p hp ↦ hg.bound _ (h p hp),fun x y hp ↦ by
        simpa only [Complex.ofReal_zero] using hg.real 0 x (by simpa only [Complex.ofReal_zero] using h _ hp)⟩
  have hA := hswap (((H.horizontal hR).slope hR).slope hR)
  have hB := hswap (((H.slope hR).horizontal hR).slope hR)
  have hC := (H.slope hR).slope hR
  rw [show 2*(2*M/R)/R=4*M/R^2 by ring] at hA hB hC
  refine ⟨A,B',C,hA,hB,hC,?_⟩
  rintro ⟨x,y⟩
  have h₁ := axisSlope_mul f (x,y)
  have h₂ := axisSlope_mul G (x,y)
  have h₃ := axisSlope_mul B (0,x)
  have h₄ := axisSlope_mul F (0,x)
  have h₅ := axisSlope_mul (axisSlope F) (0,x)
  have hg₀ : G (0,0)=0 := by simpa [G,axisSlope] using hy
  have hf₀ : axisSlope F (0,0)=0 := by simpa [F,axisSlope] using hx
  change y*G (x,y)=f (x,y)-f (x,0) at h₁
  change y*C (x,y)=G (x,y)-G (x,0) at h₂
  change x*B' (x,y)=G (x,0)-G (0,0) at h₃
  change x*axisSlope F (0,x)=f (x,0)-f (0,0) at h₄
  change x*A (x,y)=axisSlope F (0,x)-axisSlope F (0,0) at h₅
  rw [hg₀,sub_zero] at h₃
  rw [h₀,sub_zero] at h₄
  rw [hf₀,sub_zero] at h₅
  change f (x,y)=x^2*A (x,y)+x*y*B' (x,y)+y^2*C (x,y)
  linear_combination -h₁-y*h₂-y*h₃-h₄-x*h₅

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
