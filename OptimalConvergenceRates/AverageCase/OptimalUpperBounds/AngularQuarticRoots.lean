import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticCharts
import Mathlib.Algebra.QuadraticDiscriminant

/-! Classification of a nonnegative binary quartic once one real root
direction is horizontal. Away from a fourth power its transverse curvature
is positive. The discriminant of the remaining quadratic distinguishes a
single real root direction from two distinct double directions. -/

noncomputable section
open Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem binaryQuarticValue_homogeneous (q : Fin 5 → ℝ) (s x y : ℝ) :
    binaryQuarticValue q (s*x) (s*y) = s^4*binaryQuarticValue q x y := by
  unfold binaryQuarticValue
  ring

theorem binaryQuartic_nonnegative_of_circle {q : Fin 5 → ℝ}
    (hn : ∀ x y : ℝ, x^2+y^2=1 → 0 ≤ binaryQuarticValue q x y) (x y : ℝ) :
    0 ≤ binaryQuarticValue q x y := by
  by_cases h : x^2+y^2=0
  · have hx : x=0 := by nlinarith [sq_nonneg y,sq_nonneg x]
    have hy : y=0 := by nlinarith [sq_nonneg y,sq_nonneg x]
    simp [hx,hy,binaryQuarticValue]
  let r := Real.sqrt (x^2+y^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h))
  have hr₂ : r^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  have hunit : (x/r)^2+(y/r)^2=1 := by field_simp; linarith
  have H := mul_nonneg (pow_nonneg hr.le 4) (hn _ _ hunit)
  rw [←binaryQuarticValue_homogeneous] at H
  simpa only [show r*(x/r)=x by field_simp,show r*(y/r)=y by field_simp] using H

theorem nonnegative_quartic_root {q : Fin 5 → ℝ} (hroot : q 0=0)
    (hn : ∀ x y : ℝ, 0 ≤ binaryQuarticValue q x y) :
    q 1=0 ∧ 0 ≤ q 2 ∧ 0 ≤ q 4 ∧ (q 3)^2 ≤ 4*q 2*q 4 ∧
      ∀ x y : ℝ, binaryQuarticValue q x y = y^2*(q 2*x^2+q 3*x*y+q 4*y^2) := by
  let f (z : ℝ) := binaryQuarticValue q 1 z
  have hd : HasDerivAt f (q 1) 0 := by
    have H (k : ℕ) (u : ℝ) := ((hasDerivAt_id (0:ℝ)).pow k).const_mul u
    have H' := (((H 1 (q 1)).add (H 2 (q 2))).add (H 3 (q 3))).add (H 4 (q 4))
    simpa [f,binaryQuarticValue,hroot,Pi.add_def,Pi.pow_def] using H'
  have hm : IsLocalMin f 0 := (show IsMinOn f univ 0 from fun z _ ↦ by
    simpa [f,binaryQuarticValue,hroot] using hn 1 z).isLocalMin (by simp)
  have h₁ : q 1=0 := hd.deriv.symm.trans hm.deriv_eq_zero
  have h₄ : 0 ≤ q 4 := by simpa [binaryQuarticValue] using hn 0 1
  have hpoly (x y : ℝ) : binaryQuarticValue q x y = y^2*(q 2*x^2+q 3*x*y+q 4*y^2) := by
    simp [binaryQuarticValue,hroot,h₁]
    ring
  have hquad (x : ℝ) : 0 ≤ q 2*(x*x)+q 3*x+q 4 := by
    simpa [hpoly,pow_two] using hn x 1
  have hdisc := discrim_le_zero hquad
  have hd' : (q 3)^2 ≤ 4*q 2*q 4 := by simpa [discrim] using hdisc
  have h₂ : 0 ≤ q 2 := by
    by_cases hz : q 4=0
    · have h₃ : q 3=0 := by rw [hz,mul_zero] at hd'; nlinarith only [hd',sq_nonneg (q 3)]
      simpa [hz,h₃] using hquad 1
    · exact nonneg_of_mul_nonneg_left (by nlinarith only [hd',sq_nonneg (q 3)] : 0 ≤ q 2*q 4)
        (lt_of_le_of_ne h₄ (Ne.symm hz))
  exact ⟨h₁,h₂,h₄,hd',hpoly⟩

theorem nonnegative_quartic_root_classification {q : Fin 5 → ℝ} (hroot : q 0=0)
    (hn : ∀ x y : ℝ, 0 ≤ binaryQuarticValue q x y) :
    (∀ x y, binaryQuarticValue q x y = q 4*y^4) ∨
    (0 < q 2 ∧ ((∀ x y, binaryQuarticValue q x y = 0 ↔ y=0) ∨
      ∃ v : ℝ, ∀ x y, binaryQuarticValue q x y = q 2*y^2*(x-v*y)^2)) := by
  obtain ⟨_,h₂,_,hdisc,hpoly⟩ := nonnegative_quartic_root hroot hn
  rcases h₂.eq_or_lt with hzero | hpos
  · have h₃ : q 3=0 := by rw [←hzero,mul_zero,zero_mul] at hdisc; nlinarith [sq_nonneg (q 3)]
    left
    intro x y
    rw [hpoly,←hzero,h₃]
    ring
  right
  refine ⟨hpos,?_⟩
  let Δ := 4*q 2*q 4-(q 3)^2
  have hh (x y : ℝ) : 4*q 2*binaryQuarticValue q x y =
      y^2*((2*q 2*x+q 3*y)^2+Δ*y^2) := by
    rw [hpoly]
    dsimp [Δ]
    ring
  rcases hdisc.eq_or_lt with hzero | hpos'
  · right
    refine ⟨-q 3/(2*q 2),fun x y ↦ ?_⟩
    rw [hpoly]
    field_simp
    nlinarith only [congrArg (fun u : ℝ ↦ u*y^4) hzero]
  · left
    have hΔ : 0 < Δ := sub_pos.mpr hpos'
    intro x y
    constructor
    · intro hz
      by_contra hy
      have hy₂ := sq_pos_of_ne_zero hy
      have h := hh x y
      rw [hz,mul_zero] at h
      exact (mul_pos hy₂ (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hΔ hy₂))).ne' h.symm
    · rintro rfl
      simp [hpoly]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
