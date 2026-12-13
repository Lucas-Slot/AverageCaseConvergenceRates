import OptimalConvergenceRates.AverageCase.Kostlan.Law
import Mathlib.MeasureTheory.Integral.Pi

/-! Lebesgue density of the Kostlan law in ordinary monomial coordinates. -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
namespace OptimalConvergenceRates.AverageCase.Kostlan

def coefficientDensity {n D : ℕ} (G : Form n D) : ℝ :=
  ∏ a, gaussianPDFReal 0 (variance a) (G a)

theorem coefficientDensity_pos {n D : ℕ} (G : Form n D) : 0 < coefficientDensity G :=
  prod_pos fun i _ ↦ gaussianPDFReal_pos _ _ _ (variance_ne_zero i)

theorem continuous_coefficientDensity {n D : ℕ} : Continuous (@coefficientDensity n D) := by
  unfold coefficientDensity gaussianPDFReal
  fun_prop

theorem integrable_coefficientDensity {n D : ℕ} : Integrable (@coefficientDensity n D) :=
  Integrable.fintype_prod (fun a ↦ integrable_gaussianPDFReal 0 (variance a))

/-- Ordinary coordinate density of independent centered Gaussians with positive variances. -/
theorem pi_gaussianReal_eq_withDensity {ι : Type*} [Fintype ι] (v : ι → NNReal)
    (hv : ∀ i, v i ≠ 0) : Measure.pi (fun i ↦ gaussianReal 0 (v i)) =
      volume.withDensity (fun z : ι → ℝ ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 (v i) (z i))) := by
  classical
  have hint : Integrable (fun z : ι → ℝ ↦ ∏ i, gaussianPDFReal 0 (v i) (z i)) :=
    Integrable.fintype_prod (fun i ↦ integrable_gaussianPDFReal 0 (v i))
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hint.restrict
      (ae_of_all _ fun z ↦ prod_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ (z i)))]
  simp_rw [gaussianReal_apply_eq_integral 0 (hv _)]
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg (gaussianPDFReal_nonneg _ _)

/-- The generic Gaussian product law has a strictly positive continuous Lebesgue density. -/
theorem law_eq_withDensity (n D : ℕ) :
    law n D = volume.withDensity (fun G : Form n D ↦ ENNReal.ofReal (coefficientDensity G)) :=
  pi_gaussianReal_eq_withDensity variance variance_ne_zero

/-- A single positive constant works for every measurable subset of a compact
coefficient family, regardless of its shape. -/
theorem compact_volume_le_law {n D : ℕ} {K : Set (Form n D)} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ S ⊆ K, MeasurableSet S → c * volume.real S ≤ (law n D).real S := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun S hS _ ↦ by simp [subset_empty_iff.mp hS]⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne continuous_coefficientDensity.continuousOn
  refine ⟨coefficientDensity x, coefficientDensity_pos x, ?_⟩
  intro S hS hSm
  have he : ENNReal.ofReal (coefficientDensity x) * volume S ≤ law n D S := by
    rw [law_eq_withDensity, withDensity_apply _ hSm, ← setLIntegral_const]
    apply setLIntegral_mono' hSm
    intro y hy
    exact ENNReal.ofReal_le_ofReal (hmin (hS hy))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (coefficientDensity_pos x).le,
    measureReal_def] using ENNReal.toReal_mono (measure_ne_top (law n D) _) he

end OptimalConvergenceRates.AverageCase.Kostlan
