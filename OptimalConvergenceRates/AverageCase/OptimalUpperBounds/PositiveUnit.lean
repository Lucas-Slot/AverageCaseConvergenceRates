import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! Bounded real-on-real holomorphic square factors for positive units and shifted errors. -/

noncomputable section

open Set Metric
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem principal_sqrt_sq (z : ℂ) : z.sqrt ^ 2 = z := by
  change (z ^ (2⁻¹:ℂ)) ^ 2 = z
  rw [← Complex.cpow_mul_nat]
  norm_num

/-- A positive-real-part unit has an analytic square root on exactly the given
domain. Its squared amplitude equals the amplitude of the original unit. -/
theorem analytic_sqrt_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {f : E → ℂ} (ha : ∀ z ∈ U, AnalyticAt ℂ f z)
    (hpos : ∀ z ∈ U, 0 < (f z).re) :
    ∃ h : E → ℂ, (∀ z ∈ U, AnalyticAt ℂ h z) ∧ (∀ z ∈ U, (h z)^2 = f z) ∧
      (∀ z ∈ U, ‖h z‖^2 = ‖f z‖) ∧ (∀ z ∈ U, (f z).im = 0 → (h z).im = 0) := by
  refine ⟨fun z ↦ (f z).sqrt,?_,fun z _ ↦ principal_sqrt_sq _,?_,?_⟩
  · intro z hz
    have H := Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hpos z hz))))
    exact H.comp (ha z hz)
  · intro z _
    rw [← norm_pow, principal_sqrt_sq]
  · intro z hz him
    have hr : 0 ≤ f z := by rw [Complex.nonneg_iff]; exact ⟨(hpos _ hz).le,him.symm⟩
    change (f z).sqrt.im = 0
    rw [Complex.sqrt_of_nonneg hr]
    exact Complex.ofReal_im _

/-- Shifting an analytic error of size at most `δ` by `2δ` gives one holomorphic
square with squared amplitude at most `3δ`. -/
theorem shifted_error_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {e : E → ℂ} {δ : ℝ} (hδ : 0 < δ) (ha : ∀ z ∈ U, AnalyticAt ℂ e z)
    (hb : ∀ z ∈ U, ‖e z‖ ≤ δ) :
    ∃ h : E → ℂ, (∀ z ∈ U, AnalyticAt ℂ h z) ∧
      (∀ z ∈ U, (h z)^2 = e z + (2*δ:ℝ)) ∧ (∀ z ∈ U, ‖h z‖^2 ≤ 3*δ) ∧
      (∀ z ∈ U, (e z).im = 0 → (h z).im = 0) := by
  let f (z : E) := e z + ((2*δ:ℝ):ℂ)
  have hf (z) (hz : z ∈ U) : 0 < (f z).re := by
    have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hb z hz))).1
    change 0 < (e z + ((2*δ:ℝ):ℂ)).re
    rw [Complex.add_re,Complex.ofReal_re]; linarith
  obtain ⟨h,hh,hs,hn,hr⟩ := analytic_sqrt_unit (f := f) (fun z hz ↦ (ha z hz).add analyticAt_const) hf
  refine ⟨h,hh,hs,?_,?_⟩
  · intro z hz
    rw [hn _ hz]
    have h := norm_add_le (e z) ((2*δ:ℝ):ℂ)
    simpa [f,Real.norm_of_nonneg (by positivity : 0 ≤ 2*δ)] using
      h.trans (show ‖e z‖+‖((2*δ:ℝ):ℂ)‖ ≤ 3*δ by
        rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]; linarith [hb z hz])
  · intro z hz he
    exact hr z hz (by simp [f,he])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
