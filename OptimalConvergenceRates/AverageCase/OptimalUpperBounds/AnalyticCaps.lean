import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

/-! Dimension-independent directional Taylor bounds for bounded holomorphic square vectors. -/

noncomputable section

open Metric Set Finset Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem cauchy_coeff_bound {g : ℂ → F} {R : NNReal} (hR : 0 < R)
    (hg : ContinuousOn g (closedBall 0 R)) {M : ℝ} (hM : ∀ z ∈ sphere (0:ℂ) R, ‖g z‖ ≤ M)
    (k : ℕ) : ‖(cauchyPowerSeries g 0 R).coeff k‖ ≤ M*(R:ℝ)⁻¹^k := by
  have hc : Continuous (fun t : ℝ ↦ g (circleMap 0 R t)) :=
    hg.comp_continuous (continuous_circleMap ..) (fun t ↦ sphere_subset_closedBall (circleMap_mem_sphere _ R.coe_nonneg _))
  have hi : (∫ t in (0:ℝ)..(2*Real.pi), ‖g (circleMap 0 R t)‖) ≤ 2*Real.pi*M := by
    calc _ ≤ ∫ _t in (0:ℝ)..(2*Real.pi), M := intervalIntegral.integral_mono_on Real.two_pi_pos.le
           (hc.norm.intervalIntegrable ..) intervalIntegrable_const
           (fun t _ ↦ hM _ (circleMap_mem_sphere _ R.coe_nonneg _))
         _ = _ := by simp
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  apply (norm_cauchyPowerSeries_le _ _ _ _).trans
  rw [abs_of_nonneg R.coe_nonneg]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc _ ≤ (2*Real.pi)⁻¹*(2*Real.pi*M) := mul_le_mul_of_nonneg_left hi (by positivity)
       _ = M := by field_simp

/-- All diagonal Taylor coefficients obey Cauchy's bound on the same physical
radius. The diagonal Taylor series represents the function throughout the ball. -/
theorem directional_taylor_control {f : E → F} {p : FormalMultilinearSeries ℂ E F}
    (hp : HasFPowerSeriesAt f p 0) {R : NNReal} (hR : 0 < R) (hd : DifferentiableOn ℂ f (closedBall 0 R))
    {M : ℝ} (hM : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) (v : E) :
    (∀ k, ‖p k (fun _ ↦ v)‖ ≤ M*(‖v‖/(R:ℝ))^k) ∧
    (‖v‖ < R → HasSum (fun k ↦ p k (fun _ ↦ v)) (f v)) := by
  let t : ℂ := (‖v‖:ℝ)
  let u := t⁻¹ • v
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight u
  have hL (s : ℂ) : L s = s • u := rfl
  have ht : ‖t‖=‖v‖ := by simp [t]
  have hu : ‖u‖ ≤ 1 := by
    by_cases hz : v = 0
    · simp [u,hz]
    · simp [u,norm_smul,norm_inv,ht,hz]
  have hv : L t = v := by
    by_cases hz : v = 0
    · simp [hL,u,hz]
    · have hne : t ≠ 0 := by simp [t,hz]
      simp [hL,u,smul_smul,hne]
  have hmaps : MapsTo L (closedBall 0 R) (closedBall 0 R) := by
    intro w hw
    simp only [mem_closedBall, dist_zero_right, hL, norm_smul] at hw ⊢
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans hw
  have hdiff := hd.comp L.differentiable.differentiableOn hmaps
  have hseries := hdiff.hasFPowerSeriesOnBall hR
  have hzero : HasFPowerSeriesAt f p (L 0) := by simpa using hp
  have he := (hzero.compContinuousLinearMap (u := L)).eq_formalMultilinearSeries hseries.hasFPowerSeriesAt
  have hterm (k : ℕ) : p k (fun _ ↦ v) = ((cauchyPowerSeries (f ∘ L) 0 R) k fun _ ↦ t) := by
    rw [← he]
    change p k _ = p k (fun _ ↦ L t)
    rw [hv]
  constructor
  · intro k
    rw [hterm, FormalMultilinearSeries.apply_eq_pow_smul_coeff, norm_smul, norm_pow, ht]
    have hb := cauchy_coeff_bound hR hdiff.continuousOn (fun z hz ↦ hM _ (hmaps (sphere_subset_closedBall hz))) k
    calc _ ≤ ‖v‖^k*(M*(R:ℝ)⁻¹^k) := mul_le_mul_of_nonneg_left hb (by positivity)
         _ = _ := by rw [div_eq_mul_inv,mul_pow]; ring
  · intro hvr
    have hh := hseries.hasSum (y := t) (by rwa [eball_coe, mem_ball, dist_zero_right, ht])
    simpa only [zero_add, Function.comp_apply, hv, ← hterm] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
