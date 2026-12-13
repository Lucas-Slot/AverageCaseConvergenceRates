import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordTaylor
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Uniform quadratic convexity after division by the first squared distance -/

noncomputable section
open Set MeasureTheory intervalIntegral
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_chord_quotient_continuous {g : ℝ → ℝ} {a l u : ℝ}
    (hg : ContinuousOn g (Icc l u)) (ha : a ∈ Icc l u) :
    ContinuousOn (ellipticChordQuotient g a) (Icc l u) := by
  let G (z : ℝ) := g (max l (min z u))
  have hG : Continuous G := hg.comp_continuous (by fun_prop) fun z ↦
    ⟨le_max_left ..,max_le (ha.1.trans ha.2) (min_le_right ..)⟩
  let F (x t : ℝ) := (1-t)*G (a+t*(x-a))
  have hF : Continuous F.uncurry := by
    change Continuous (fun z : ℝ × ℝ ↦ (1-z.2)*G (a+z.2*(z.1-a)))
    fun_prop
  have H := continuous_parametric_integral_of_continuous (μ:=volume) hF (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  apply H.continuousOn.congr
  intro x hx
  change ellipticChordQuotient g a x = ∫ t in Icc (0:ℝ) 1, F x t
  rw [ellipticChordQuotient,intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have Hz := elliptic_segment_mem ha hx (Ioc_subset_Icc_self ht)
  simp [F,G,min_eq_left Hz.2,max_eq_right Hz.1]

private theorem elliptic_chord_moment :
    (∫ t in (0:ℝ)..1, (1-t)*t^2) = 1/12 := by
  have h (t : ℝ) : HasDerivAt (fun z : ℝ ↦ z^3/3-z^4/4) ((1-t)*t^2) t := by
    have H := ((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_pow 4 t).div_const 4)
    change HasDerivAt (fun z : ℝ ↦ z^3/3-z^4/4) (3*t^2/3-4*t^3/4) t at H
    convert H using 1 <;> ring
  have H := integral_eq_sub_of_hasDerivAt (fun t _ ↦ h t)
    (show IntervalIntegrable (fun t : ℝ ↦ (1-t)*t^2) volume 0 1 from
      (by fun_prop : Continuous (fun t : ℝ ↦ (1-t)*t^2)).intervalIntegrable ..)
  norm_num at H ⊢
  exact H

theorem elliptic_chord_quotient_midpoint {l u m a x y : ℝ} {g g₁ g₂ : ℝ → ℝ}
    (h₁ : ∀ z ∈ Icc l u, HasDerivAt g (g₁ z) z)
    (h₂ : ∀ z ∈ Icc l u, HasDerivAt g₁ (g₂ z) z) (hm : ∀ z ∈ Icc l u, m ≤ g₂ z)
    (ha : a ∈ Icc l u) (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    m/48*(x-y)^2 + 2*ellipticChordQuotient g a ((x+y)/2) ≤
      ellipticChordQuotient g a x+ellipticChordQuotient g a y := by
  let M := (x+y)/2
  let K (v t : ℝ) := (1-t)*g (a+t*(v-a))
  have hM : M ∈ Icc l u := ⟨by dsimp [M]; linarith only [hx.1,hy.1],
    by dsimp [M]; linarith only [hx.2,hy.2]⟩
  have hI {v} (hv : v ∈ Icc l u) : IntervalIntegrable (K v) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuous_const.sub continuous_id).continuousOn.mul
      ((show ContinuousOn g (Icc l u) from fun z hz ↦ (h₁ z hz).continuousAt.continuousWithinAt).comp
        (by fun_prop) (fun _ ht ↦ elliptic_segment_mem ha hv ht))
  have hJ : IntervalIntegrable (fun t : ℝ ↦ (1-t)*t^2) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ ↦ (1-t)*t^2)).intervalIntegrable ..
  have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      m/4*(x-y)^2*((1-t)*t^2) + 2*K M t ≤ K x t+K y t := by
    have H₀ := elliptic_curvature_midpoint h₁ h₂ hm (elliptic_segment_mem ha hx ht) (elliptic_segment_mem ha hy ht)
    rw [show (a+t*(x-a)+(a+t*(y-a)))/2 = a+t*(M-a) by dsimp [M]; ring] at H₀
    convert mul_le_mul_of_nonneg_left H₀ (sub_nonneg.mpr ht.2) using 1 <;> dsimp only [K] <;> ring
  have H₀ := intervalIntegral.integral_mono_on zero_le_one
    ((hJ.const_mul _).add ((hI hM).const_mul 2)) ((hI hx).add (hI hy)) H
  rw [integral_add (hJ.const_mul _) ((hI hM).const_mul 2),integral_add (hI hx) (hI hy),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,elliptic_chord_moment] at H₀
  change _ + 2*(∫ t in (0:ℝ)..1, K M t) ≤ (∫ t in (0:ℝ)..1, K x t) + ∫ t in (0:ℝ)..1, K y t
  linarith only [H₀]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
