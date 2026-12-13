import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AngularQuarticRoots
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A chart of a nondegenerate real angular minimum of a signed quartic.
The minimum is the unique zero of its angular derivative on an interval and
its displacement is bounded by the perturbation divided by the curvature. -/

noncomputable section
open Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def angularQuarticValue (q : Fin 5 → ℝ) (s : ℝ) :=
  binaryQuarticValue q 1 s/(1+s^2)^2

def angularQuarticSlope (q : Fin 5 → ℝ) (s : ℝ) :=
  q 1+(2*q 2-4*q 0)*s+3*(q 3-q 1)*s^2+(4*q 4-2*q 2)*s^3-q 3*s^4

def angularQuarticCurvature (q : Fin 5 → ℝ) (s : ℝ) :=
  2*q 2-4*q 0+6*(q 3-q 1)*s+3*(4*q 4-2*q 2)*s^2-4*q 3*s^3

theorem angularQuarticValue_deriv (q : Fin 5 → ℝ) (s : ℝ) :
    HasDerivAt (angularQuarticValue q) (angularQuarticSlope q s/(1+s^2)^3) s := by
  have H (k : ℕ) (u : ℝ) := ((hasDerivAt_id s).pow k).const_mul u
  have hnum := (((((H 1 (q 1)).const_add (q 0)).add (H 2 (q 2))).add (H 3 (q 3))).add (H 4 (q 4)))
  have hden := ((((hasDerivAt_id s).pow 2).const_add 1).pow 2)
  have he := hnum.div hden (by change (1+s^2)^2 ≠ 0; positivity)
  convert he using 1
  · funext x
    simp [angularQuarticValue,binaryQuarticValue]
  · simp [angularQuarticSlope]
    field_simp
    ring

theorem angularQuarticSlope_deriv (q : Fin 5 → ℝ) (s : ℝ) :
    HasDerivAt (angularQuarticSlope q) (angularQuarticCurvature q s) s := by
  have H (k : ℕ) (u : ℝ) := ((hasDerivAt_id s).pow k).const_mul u
  have he := (((((H 1 (2*q 2-4*q 0)).const_add (q 1)).add (H 2 (3*(q 3-q 1)))).add
    (H 3 (4*q 4-2*q 2))).sub (H 4 (q 3)))
  convert he using 1
  · funext x
    simp [angularQuarticSlope]
  · simp [angularQuarticCurvature]
    ring

theorem angular_quartic_root_in_chart (q : Fin 5 → ℝ) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hcurv : ∀ s ∈ Icc (-r) r, c ≤ angularQuarticCurvature q s) (hsmall : |q 1| ≤ c*r) :
    ∃ s ∈ Icc (-r) r, angularQuarticSlope q s = 0 ∧ c*|s| ≤ |q 1| ∧
      (∀ u ∈ Icc (-r) r, c*|u-s| ≤ |angularQuarticSlope q u|) ∧
      IsMinOn (angularQuarticValue q) (Icc (-r) r) s := by
  let f := angularQuarticSlope q
  have hd (x) := angularQuarticSlope_deriv q x
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hD : Differentiable ℝ f := fun x ↦ (hd x).differentiableAt
  have hmono := (convex_Icc (-r) r).mul_sub_le_image_sub_of_le_deriv hcont.continuousOn hD.differentiableOn
    (fun s hs ↦ by rw [(hd s).deriv]; exact hcurv s (interior_subset hs))
  have hz : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  have hl : -r ∈ Icc (-r) r := ⟨le_rfl,by linarith⟩
  have hu : r ∈ Icc (-r) r := ⟨by linarith,le_rfl⟩
  have hzero : f 0=q 1 := by simp [f,angularQuarticSlope]
  have hm := hmono (-r) hl 0 hz hz.1
  have hp := hmono 0 hz r hu hz.2
  rw [hzero] at hm hp
  obtain ⟨s,hs,hs₀⟩ := intermediate_value_Icc hl.2 hcont.continuousOn
    (show (0:ℝ) ∈ Icc (f (-r)) (f r) by
      obtain ⟨h₁,h₂⟩ := abs_le.mp hsmall
      constructor <;> linarith)
  have hdist (u : ℝ) (hu : u ∈ Icc (-r) r) : c*|u-s| ≤ |f u| := by
    rcases le_total u s with H | H
    · have h := hmono u hu s hs H
      rw [abs_of_nonpos (sub_nonpos.mpr H)]
      rw [hs₀] at h
      linarith [neg_abs_le (f u)]
    · have h := hmono s hs u hu H
      rw [abs_of_nonneg (sub_nonneg.mpr H)]
      rw [hs₀] at h
      linarith [le_abs_self (f u)]
  refine ⟨s,hs,hs₀,by simpa [hzero] using hdist 0 hz,hdist,?_⟩
  let g := angularQuarticValue q
  have hg (x) := angularQuarticValue_deriv q x
  have hdiff : Differentiable ℝ g := fun x ↦ (hg x).differentiableAt
  intro u hu
  rcases le_total u s with hus | hsu
  · apply (antitoneOn_of_deriv_nonpos (convex_Icc (-r) s) hdiff.continuous.continuousOn hdiff.differentiableOn ?_)
      ⟨hu.1,hus⟩ ⟨hs.1,le_rfl⟩ hus
    intro x hx
    have H := interior_subset hx
    rw [(hg x).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have h := hmono x ⟨H.1,H.2.trans hs.2⟩ s hs H.2
    change f x ≤ 0
    rw [hs₀] at h
    linarith only [h,mul_nonneg hc.le (sub_nonneg.mpr H.2)]
  · apply (monotoneOn_of_deriv_nonneg (convex_Icc s r) hdiff.continuous.continuousOn hdiff.differentiableOn ?_)
      ⟨le_rfl,hs.2⟩ ⟨hsu,hu.2⟩ hsu
    intro x hx
    have H := interior_subset hx
    rw [(hg x).deriv]
    apply div_nonneg _ (by positivity)
    have h := hmono s hs x ⟨hs.1.trans H.1,H.2⟩ H.1
    change 0 ≤ f x
    rw [hs₀] at h
    linarith only [h,mul_nonneg hc.le (sub_nonneg.mpr H.1)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
