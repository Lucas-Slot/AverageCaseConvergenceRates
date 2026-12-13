import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularSquareRoot
import Mathlib.Analysis.Analytic.Order

/-! Compactness, connectedness and finite zero sets for the annuli used in
spectral factorization. Polar coordinates give connectedness of both annuli. -/

noncomputable section

open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def openAnnulus (r R : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < R}

def closedAnnulus (r R : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}

theorem isOpen_openAnnulus (r R : ℝ) : IsOpen (openAnnulus r R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isCompact_closedAnnulus (r R : ℝ) : IsCompact (closedAnnulus r R) :=
  (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun _ hz ↦ mem_closedBall_zero_iff.mpr hz.2)

private theorem annulus_polar_image {J : Set ℝ} (hJ : ∀ t ∈ J, 0 ≤ t) :
    (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp ((p.2 : ℂ)*I)) '' (J ×ˢ univ) =
      {z : ℂ | ‖z‖ ∈ J} := by
  ext z
  constructor
  · rintro ⟨⟨t,θ⟩,hp,rfl⟩
    change ‖(t : ℂ) * exp ((θ : ℂ)*I)‖ ∈ J
    simpa [norm_mul, norm_exp_ofReal_mul_I, abs_of_nonneg (hJ t hp.1)] using hp.1
  · intro hz
    exact ⟨(‖z‖, arg z), ⟨hz,mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩

theorem isConnected_openAnnulus {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    IsConnected (openAnnulus r R) := by
  change IsConnected {z : ℂ | ‖z‖ ∈ Ioo r R}
  rw [← annulus_polar_image (fun t (ht : t ∈ Ioo r R) ↦ hr.trans ht.1.le)]
  exact ((isConnected_Ioo hR).prod isConnected_univ).image _ (by fun_prop)

theorem isConnected_closedAnnulus {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    IsConnected (closedAnnulus r R) := by
  change IsConnected {z : ℂ | ‖z‖ ∈ Icc r R}
  rw [← annulus_polar_image (fun t (ht : t ∈ Icc r R) ↦ hr.trans ht.1)]
  exact ((isConnected_Icc hR).prod isConnected_univ).image _ (by fun_prop)

theorem finite_zeros_closedAnnulus {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedAnnulus r R))
    {w : ℂ} (hw : w ∈ closedAnnulus r R) (hn : f w ≠ 0) :
    Set.Finite {z ∈ closedAnnulus r R | f z = 0} := by
  have hd := hf.preimage_zero_mem_codiscreteWithin hn hw (isConnected_closedAnnulus hr hR)
  have h := (isCompact_closedAnnulus r R).finite_sdiff_of_mem_codiscreteWithin hd
  exact h.subset (fun z hz ↦ ⟨hz.1, by simpa using hz.2⟩)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
