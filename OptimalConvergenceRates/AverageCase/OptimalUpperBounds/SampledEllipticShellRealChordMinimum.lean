import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordMinimum
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskReflection

/-! # The real global chord minimum selected by the holomorphic critical graph -/

noncomputable section
open Set Metric Complex Filter Topology
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_real_chord_minimum {R M : ℝ} (hR : 0 < R) (hsmall : 4*M ≤ R^2)
    (E : ℂ → ℂ) (hE : AnalyticOnNhd ℂ E (closedBall 0 R))
    (hbound : ∀ x : ℝ, |x| ≤ R → ‖E x‖ ≤ M)
    (hreal : ∀ x : ℝ, |x| ≤ R → (E x).im=0) :
    ∃ x : ℝ, |x|<R ∧ 2*(x:ℂ)+deriv E (x:ℂ)=0 ∧
      ∀ y : ℝ, |y|≤R → x^2+(E x).re ≤ y^2+(E y).re := by
  let f (z : ℂ) := z^2+E z
  let g (x : ℝ) := x^2+(E x).re
  have hA {x : ℝ} (h : x ∈ Icc (-R) R) : AnalyticAt ℂ E (x:ℂ) :=
    hE _ (mem_closedBall_zero_iff.mpr (by simpa [Real.norm_eq_abs] using abs_le.mpr h))
  have hg (x : ℝ) : (f (x:ℂ)).re = g x := by simp [f,g,←Complex.ofReal_pow]
  have hi {x : ℝ} (hx : x ∈ Icc (-R) R) : (f (x:ℂ)).im=0 := by
    simp [f,←Complex.ofReal_pow,hreal x (abs_le.mpr hx)]
  have hc : ContinuousOn g (Icc (-R) R) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_id.pow 2).add (Complex.continuous_re.continuousAt.comp
      ((hA hx).continuousAt.comp Complex.continuous_ofReal.continuousAt))
  have h₀ : (0:ℝ) ∈ Icc (-R) R := by exact ⟨by linarith,hR.le⟩
  obtain ⟨x,hx,hmin⟩ : ∃ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, g x ≤ g y :=
    isCompact_Icc.exists_isMinOn ⟨0,h₀⟩ hc
  have hM := (norm_nonneg _).trans (hbound 0 (by simpa using hR.le))
  have hends (y : ℝ) (hy : |y|=R) : g 0<g y := by
    have H := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hbound y hy.le))).1
    have Hz := (Complex.re_le_norm _).trans (hbound 0 (by simpa using hR.le))
    have hsq : y^2=R^2 := by rw [←hy,sq_abs]
    simp only [g,zero_pow (by decide : 2≠0),zero_add,hsq]
    nlinarith only [H,Hz,hsmall,sq_pos_of_pos hR]
  have hx' : |x|<R := lt_of_le_of_ne (abs_le.mpr hx) (fun he ↦ (hends x he).not_ge (hmin 0 h₀))
  have hn : ∀ᶠ y : ℝ in 𝓝 x, 0 ≤ f y-f x := by
    filter_upwards [Icc_mem_nhds (abs_lt.mp hx').1 (abs_lt.mp hx').2] with y hy
    rw [Complex.nonneg_iff]
    simp only [Complex.sub_re,Complex.sub_im,hg,hi hx,hi hy,sub_self]
    exact ⟨sub_nonneg.mpr (hmin y hy),trivial⟩
  have HF : AnalyticAt ℂ f (x:ℂ) := (analyticAt_id.pow 2).add (hA hx)
  have H := deriv_zero_of_nonneg_real_neighborhood (HF.sub analyticAt_const) hn (sub_self (f x))
  have HH := (((hasDerivAt_id (x:ℂ)).pow 2).add (hA hx).differentiableAt.hasDerivAt).sub_const (f x)
  refine ⟨x,hx',?_,fun y hy ↦ hmin y (abs_le.mp hy)⟩
  convert HH.deriv.symm.trans H using 1 <;> norm_num

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
