import OptimalConvergenceRates.AverageCase.Kostlan.CoefficientDensity
import OptimalConvergenceRates.AverageCase.Kostlan.LawEquivalence
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Radial-angular integral factorization in the shared standard Kostlan coordinates. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Finset
open scoped ENNReal NNReal
namespace OptimalConvergenceRates.AverageCase.Kostlan

def standardRadialDensity (D : ℕ) (r : ℝ) : ℝ :=
  (Real.sqrt (2*Real.pi))⁻¹ ^ D * Real.exp (-(r^2)/2)

private theorem standardDensity_eq {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    ∏ i, gaussianPDFReal 0 1 (z i) =
      standardRadialDensity (Fintype.card ι) ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ := by
  classical
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, prod_mul_distrib,
    prod_const, card_univ, ← Real.exp_sum, standardRadialDensity, EuclideanSpace.real_norm_sq_eq,
    PiLp.toLp_apply, ← sum_div, ← sum_neg_distrib]

/-- The density of the standard Gaussian is a function of the Euclidean radius. -/
theorem integral_stdGaussian_density {ι : Type*} [Fintype ι] (f : EuclideanSpace ℝ ι → ℝ) :
    ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ x, standardRadialDensity (Fintype.card ι) ‖x‖ * f x := by
  let e := MeasurableEquiv.toLp 2 (ι → ℝ)
  rw [← map_pi_eq_stdGaussian]
  change (∫ x, f x ∂(Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map e) = _
  rw [e.measurableEmbedding.integral_map,
    ← (PiLp.volume_preserving_toLp ι).integral_comp e.measurableEmbedding,
    pi_gaussianReal_eq_withDensity (fun _ : ι ↦ 1) (fun _ ↦ one_ne_zero)]
  let d (x : ι → ℝ) := ∏ i, gaussianPDFReal 0 1 (x i)
  have hd : Measurable d := by dsimp [d]; fun_prop
  have hn (z : ι → ℝ) : 0 ≤ d z := prod_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg ..)
  change ∫ x, f (e x) ∂volume.withDensity (fun x ↦ ((d x).toNNReal : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul hd.real_toNNReal]
  apply integral_congr_ae
  filter_upwards with x
  change ((d x).toNNReal : ℝ) * f (e x) = _
  rw [Real.coe_toNNReal _ (hn _)]
  exact congrArg (fun t ↦ t * f (e x)) (standardDensity_eq x)

private theorem angular_radial_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (g : E → ℝ) (h : ℝ → ℝ) :
    ∫ x, g (‖x‖⁻¹ • x) * h ‖x‖ ∂μ =
      (∫ x : sphere (0:E) 1, g x.val ∂μ.toSphere) *
      ∫ t : Set.Ioi (0:ℝ), h t.val ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) := by
  calc _ = ∫ x : ({(0:E)}ᶜ : Set E), g (‖x.val‖⁻¹ • x.val) * h ‖x.val‖ ∂(μ.comap (↑)) := by
         rw [integral_subtype_comap (measurableSet_singleton _).compl
           (fun x ↦ g (‖x‖⁻¹ • x) * h ‖x‖), restrict_compl_singleton]
       _ = ∫ p : sphere (0:E) 1 × Set.Ioi (0:ℝ), g p.1.val * h p.2.val
             ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
         simpa using μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
           (Homeomorph.measurableEmbedding _) (fun p ↦ g p.1.val * h p.2.val)
       _ = _ := integral_prod_mul (fun x : sphere (0:E) 1 ↦ g x.val) (fun t : Set.Ioi (0:ℝ) ↦ h t.val)

/-- Independence in integral form, including radius cutoffs for the annular estimate. -/
theorem integral_stdGaussian_angular_mul_radial {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : EuclideanSpace ℝ ι → ℝ) (h : ℝ → ℝ) :
    ∫ x, g (‖x‖⁻¹ • x) * h ‖x‖ ∂stdGaussian (EuclideanSpace ℝ ι) =
      (∫ x, g (‖x‖⁻¹ • x) ∂stdGaussian (EuclideanSpace ℝ ι)) *
      ∫ x, h ‖x‖ ∂stdGaussian (EuclideanSpace ℝ ι) := by
  let E := EuclideanSpace ℝ ι
  let μ : Measure E := volume
  let γ := stdGaussian E
  let A (g : E → ℝ) := ∫ x : sphere (0:E) 1, g x.val ∂μ.toSphere
  let R (h : ℝ → ℝ) := ∫ t : Set.Ioi (0:ℝ), standardRadialDensity (Fintype.card ι) t.val * h t.val
    ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)
  have H (g : E → ℝ) (h : ℝ → ℝ) :
      ∫ x, g (‖x‖⁻¹ • x) * h ‖x‖ ∂γ = A g * R h := by
    rw [integral_stdGaussian_density]
    convert angular_radial_volume μ g (fun t ↦ standardRadialDensity (Fintype.card ι) t * h t) using 1
    congr 1
    funext x
    ring
  have h1 := H (fun _ ↦ 1) (fun _ ↦ 1)
  have hg := H g (fun _ ↦ 1)
  have hr := H (fun _ ↦ 1) h
  simp only [one_mul, mul_one, integral_const, probReal_univ, one_smul] at h1 hg hr
  rw [H, hg, hr]
  calc A g * R h = A g * R h * (A (fun _ ↦ 1) * R (fun _ ↦ 1)) := by rw [← h1, mul_one]
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.Kostlan
