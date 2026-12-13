import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Second-order Taylor division on a real chord interval -/

noncomputable section
open Set MeasureTheory intervalIntegral
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_segment_mem {l u a x t : ℝ} (ha : a ∈ Icc l u) (hx : x ∈ Icc l u)
    (ht : t ∈ Icc (0:ℝ) 1) : a+t*(x-a) ∈ Icc l u := by
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hx.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hx.2)]

def ellipticChordQuotient (g : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, (1-t)*g (a+t*(x-a))

theorem elliptic_chord_taylor_division {l u a x : ℝ} {f f₁ f₂ : ℝ → ℝ}
    (h₁ : ∀ z ∈ Icc l u, HasDerivAt f (f₁ z) z)
    (h₂ : ∀ z ∈ Icc l u, HasDerivAt f₁ (f₂ z) z) (hc : ContinuousOn f₂ (Icc l u))
    (ha : a ∈ Icc l u) (hx : x ∈ Icc l u) :
    f x = f a+(x-a)*f₁ a+(x-a)^2*ellipticChordQuotient f₂ a x := by
  let z (t : ℝ) := a+t*(x-a)
  let F (t : ℝ) := f (z t)+(1-t)*(x-a)*f₁ (z t)
  have hz (t : ℝ) : HasDerivAt z (x-a) t := by
    have H := (hasDerivAt_const t a).add ((hasDerivAt_id t).mul_const (x-a))
    change HasDerivAt z (0+1*(x-a)) t at H
    simpa only [one_mul,zero_add] using H
  have hm : MapsTo z (uIcc 0 1) (Icc l u) := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ ht ↦ elliptic_segment_mem ha hx ht
  have hd (t) (ht : t ∈ uIcc 0 1) :
      HasDerivAt F ((x-a)^2*((1-t)*f₂ (z t))) t := by
    have H := ((h₁ _ (hm ht)).comp t (hz t)).add
      ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const (x-a)).mul
        ((h₂ _ (hm ht)).comp t (hz t)))
    change HasDerivAt F (f₁ (z t)*(x-a)+((0-1)*(x-a)*f₁ (z t)+(1-t)*(x-a)*(f₂ (z t)*(x-a)))) t at H
    convert H using 1 <;> ring
  have hi : IntervalIntegrable (fun t ↦ (x-a)^2*((1-t)*f₂ (z t))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.mul
      (hc.comp (fun t _ ↦ (hz t).continuousAt.continuousWithinAt) hm))
  have H := integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul] at H
  simp [F,z] at H
  dsimp [ellipticChordQuotient]
  linarith

/-- A fourth derivative floor makes the second derivative strongly midpoint-convex.
The derivative hypotheses are needed only on the real interval. -/
theorem elliptic_curvature_midpoint {l u m : ℝ} {g g₁ g₂ : ℝ → ℝ}
    (h₁ : ∀ z ∈ Icc l u, HasDerivAt g (g₁ z) z)
    (h₂ : ∀ z ∈ Icc l u, HasDerivAt g₁ (g₂ z) z)
    (hm : ∀ z ∈ Icc l u, m ≤ g₂ z) {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    m/4*(x-y)^2 + 2*g ((x+y)/2) ≤ g x+g y := by
  let G (z : ℝ) := g z-m/2*z^2
  have d₁ (z) (hz : z ∈ Icc l u) : HasDerivAt G (g₁ z-m*z) z := by
    have H := (h₁ z hz).sub (((hasDerivAt_id z).pow 2).const_mul (m/2))
    change HasDerivAt G (g₁ z-(m/2)*(2*z^(2-1)*1)) z at H
    convert H using 1 <;> ring
  have d₂ (z) (hz : z ∈ Icc l u) : HasDerivAt (fun z ↦ g₁ z-m*z) (g₂ z-m) z := by
    have H := (h₂ z hz).sub ((hasDerivAt_id z).const_mul m)
    change HasDerivAt (fun z ↦ g₁ z-m*z) (g₂ z-m*1) z at H
    simpa only [mul_one] using H
  have H : ConvexOn ℝ (Icc l u) G := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc l u)
    (fun z hz ↦ (d₁ z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (d₁ z (interior_subset hz)).hasDerivWithinAt)
    (fun z hz ↦ (d₂ z (interior_subset hz)).hasDerivWithinAt)
    (fun z hz ↦ sub_nonneg.mpr (hm z (interior_subset hz)))
  have hh := H.2 hx hy (show 0 ≤ (1:ℝ)/2 by norm_num) (show 0 ≤ (1:ℝ)/2 by norm_num)
    (show (1:ℝ)/2+1/2 = 1 by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (1:ℝ)/2*x+1/2*y = (x+y)/2 by ring] at hh
  dsimp [G] at hh
  linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
