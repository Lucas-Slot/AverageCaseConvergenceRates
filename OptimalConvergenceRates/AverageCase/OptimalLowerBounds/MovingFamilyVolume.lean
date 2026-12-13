import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! A nonsingular coefficient derivative gives a common lower bound for the
Lebesgue volumes of all small fixed-radius slices. -/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped NNReal ENNReal Topology
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

theorem uniform_slice_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : ℝ × E → E} {L : ℝ × E →L[ℝ] E}
    (hF : HasStrictFDerivAt F L 0)
    (hdet : (L.comp (ContinuousLinearMap.inr ℝ ℝ E)).det ≠ 0) :
    ∃ (ρ : ℝ) (m : ℝ≥0), 0 < ρ ∧ 0 < m ∧ ∀ {r : ℝ}, |r| < ρ →
      ∀ S ⊆ ball (0 : E) ρ, (m : ℝ≥0∞) * μ S ≤ μ ((fun u ↦ F (r,u)) '' S) := by
  let A := L.comp (ContinuousLinearMap.inr ℝ ℝ E)
  let m := (|A.det| / 2).toNNReal
  have hm : 0 < m := Real.toNNReal_pos.mpr (half_pos (abs_pos.mpr hdet))
  have hmd : (m : ℝ≥0∞) < ENNReal.ofReal |A.det| := by
    change ENNReal.ofReal (|A.det|/2) < _
    exact (ENNReal.ofReal_lt_ofReal_iff (abs_pos.mpr hdet)).mpr (half_lt_self (abs_pos.mpr hdet))
  obtain ⟨δ, hvol, hδ⟩ := ((mul_le_addHaar_image_of_lt_det μ A hmd).and self_mem_nhdsWithin).exists
  obtain ⟨T, hT, happrox⟩ := hF.approximates_deriv_on_nhds (Or.inr hδ)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨ρ, m, hρ, hm, ?_⟩
  intro r hr S hS
  apply hvol
  have hpair {u : E} (hu : u ∈ S) : (r,u) ∈ T := by
    apply hball
    have := hS hu
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      max_lt_iff] using And.intro hr (show ‖u‖ < ρ by simpa using this)
  intro x hx y hy
  have hh := happrox (r,x) (hpair hx) (r,y) (hpair hy)
  simpa [A, Prod.mk_sub_mk, Prod.norm_def] using hh

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
