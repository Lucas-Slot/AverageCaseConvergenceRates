import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCircleZeroDivision

/-! Reflection in the unit circle, the symmetry of a real analytic trace
on a reciprocal annulus, and minimum modulus estimates on the annulus. -/

noncomputable section

open Set Metric Complex Filter
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticCircleReflect (f : ℂ → ℂ) (z : ℂ) : ℂ := diskReflect f z⁻¹

theorem ellipticCircleReflect_analyticAt {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hf : AnalyticAt ℂ f (conj z)⁻¹) : AnalyticAt ℂ (ellipticCircleReflect f) z := by
  apply (diskReflect_analyticAt (by simpa only [map_inv₀] using hf)).comp
    (f := fun z : ℂ ↦ z⁻¹) (analyticAt_id.inv hz)

theorem ellipticCircleReflect_boundary (f : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ellipticCircleReflect f z = conj (f z) := by
  simp only [ellipticCircleReflect, diskReflect, Complex.inv_eq_conj hz, conj_conj]

theorem elliptic_circle_symmetry {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (openAnnulus r r⁻¹))
    (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) : EqOn (ellipticCircleReflect f) f (openAnnulus r r⁻¹) := by
  have hR : 1 < r⁻¹ := (one_lt_inv₀ hr).mpr hr₁
  refine elliptic_circle_unique (isConnected_openAnnulus hr.le (hr₁.trans hR)).isPreconnected
    (show (1 : ℂ) ∈ openAnnulus r r⁻¹ from ⟨by simpa using hr₁, by simpa using hR⟩) ?_ hf ?_
  · intro z hz
    have hz₀ : 0 < ‖z‖ := hr.trans hz.1
    apply ellipticCircleReflect_analyticAt (norm_pos_iff.mp hz₀) (hf _ ?_)
    change r < ‖(conj z)⁻¹‖ ∧ ‖(conj z)⁻¹‖ < r⁻¹
    rw [norm_inv, Complex.norm_conj]
    exact ⟨by simpa using (inv_lt_inv₀ (inv_pos.mpr hr) hz₀).mpr hz.2,
      (inv_lt_inv₀ hz₀ hr).mpr hz.1⟩
  · intro z hz
    rw [ellipticCircleReflect_boundary _ hz]
    exact Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (hn z hz)).2.symm

/-- A zero-free trace is bounded below throughout the closed annulus by
the lower modulus on its two boundary circles. -/
theorem elliptic_annulus_minimum {r R δ : ℝ} (hδ : 0 < δ)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedAnnulus r R))
    (hne : ∀ z ∈ closedAnnulus r R, f z ≠ 0)
    (hb : ∀ z : ℂ, ‖z‖ = r ∨ ‖z‖ = R → δ ≤ ‖f z‖) :
    ∀ z ∈ closedAnnulus r R, δ ≤ ‖f z‖ := by
  let C := closedAnnulus r R
  let g (z : ℂ) := (f z)⁻¹
  have hc : IsClosed C := (isCompact_closedAnnulus r R).isClosed
  have hg : AnalyticOnNhd ℂ g C := fun z hz ↦ (hf z hz).inv (hne z hz)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := C) (f := g) (C := δ⁻¹) (isCompact_closedAnnulus r R).isBounded
  have hdiff : DiffContOnCl ℂ g C := DifferentiableOn.diffContOnCl
    (by simpa only [hc.closure_eq] using hg.differentiableOn)
  intro z hz
  have H := hmax hdiff (fun w hw ↦ ?_) (show z ∈ closure C by rwa [hc.closure_eq])
  · exact (inv_le_inv₀ (norm_pos_iff.mpr (hne z hz)) hδ).mp (by simpa only [g, norm_inv] using H)
  · have hwC : w ∈ C := by simpa [hc.closure_eq] using (frontier_subset_closure hw)
    have hbr : ‖w‖ = r ∨ ‖w‖ = R := by
      by_contra! h
      have hwO : w ∈ openAnnulus r R := ⟨lt_of_le_of_ne hwC.1 h.1.symm, lt_of_le_of_ne hwC.2 h.2⟩
      exact hw.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset
        ((isOpen_openAnnulus r R).mem_nhds hwO) (fun z hz ↦ (show z ∈ C from ⟨hz.1.le, hz.2.le⟩))))
    simpa only [g, norm_inv] using (inv_le_inv₀ (norm_pos_iff.mpr (hne w hwC)) hδ).mpr (hb w hbr)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
