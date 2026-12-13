import OptimalConvergenceRates.AverageCase.LowerBounds.GaussianBox

/-! The average lower bound for the unnormalized Kostlan quartic law. -/

open Finset MeasureTheory Set
open scoped BigOperators ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase

open ProbabilityTheory QuarticConvergence

/-- Every coordinate of the Kostlan vector is integrable. -/
theorem integrable_kostlan_coordinate (a : QuarticMonomialIndex) :
    Integrable (fun G : QuarticForm5 ↦ G a) kostlanQuarticLaw := by
  have hid : Integrable id (gaussianReal 0 (kostlanQuarticVariance a)) :=
    (memLp_id_gaussianReal (μ := 0) (v := kostlanQuarticVariance a) 1).integrable (by norm_num)
  have hp := measurePreserving_eval
    (fun b : QuarticMonomialIndex ↦ gaussianReal 0 (kostlanQuarticVariance b)) a
  have hcomp := (hp.integrable_comp measurable_id.aestronglyMeasurable).mpr hid
  change Integrable (fun G : QuarticMonomialIndex → ℝ ↦ G a)
    (Measure.pi fun b ↦ gaussianReal 0 (kostlanQuarticVariance b))
  simpa [Function.comp_def] using hcomp

/-- The ordinary coefficient ℓ¹ norm is integrable under the Kostlan law. -/
theorem integrable_kostlan_coeffL1 :
    Integrable (fun G : QuarticForm5 ↦ G.coeffL1) kostlanQuarticLaw := by
  unfold QuarticForm5.coeffL1
  exact integrable_finsetSum Finset.univ fun a _ ↦ (integrable_kostlan_coordinate a).abs

/-- Above the repair order, the real SOS error is integrable under the Kostlan law. -/
theorem integrable_sphereSOSError_kostlan {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) :
    Integrable (fun G : QuarticForm5 ↦ sphereSOSError G.toMvPolynomial s)
      kostlanQuarticLaw := by
  have hdom : Integrable (fun G : QuarticForm5 ↦ (K + 1) * G.coeffL1)
      kostlanQuarticLaw := integrable_kostlan_coeffL1.const_mul (K + 1)
  apply hdom.mono (continuous_sphereSOSError hrepair hs).aestronglyMeasurable
  filter_upwards [] with G
  rw [Real.norm_eq_abs, abs_of_nonneg (sphereSOSError_nonneg_of_repair hrepair hs G)]
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact sphereSOSError_le_coeffL1 hrepair hs G
  · exact mul_nonneg (by linarith [hrepair.2.1]) G.coeffL1_nonneg

/-- The product of the 70 fixed density lower bounds at the Choi--Lam center. -/
def kostlanHardDensity : ℝ :=
  ∏ a, gaussianUnitDensityLower (choiLamCenter a) (kostlanQuarticVariance a)

theorem kostlanHardDensity_pos : 0 < kostlanHardDensity := by
  unfold kostlanHardDensity
  exact Finset.prod_pos fun a _ ↦
    gaussianUnitDensityLower_pos (choiLamCenter a) (kostlanQuarticVariance_ne_zero a)

/-- Radius of the coefficient box on which stability preserves half of the hard-center gap. -/
def hardBoxRadius (K : ℝ) (s : ℕ) : ℝ :=
  choiLamSeed s / (2 * (K + 1) * 70)

theorem hardBoxRadius_pos {k₀ : ℕ} {K : ℝ} (hrepair : IsFixedOrderRepair k₀ K) (s : ℕ) :
    0 < hardBoxRadius K s := by
  unfold hardBoxRadius
  have hK : 0 < K + 1 := by linarith [hrepair.2.1]
  exact div_pos (choiLamSeed_pos s)
    (mul_pos (mul_pos (by norm_num) hK) (by norm_num))

theorem hardBoxRadius_le_one {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) (s : ℕ) : hardBoxRadius K s ≤ 1 := by
  have hden : (1 : ℝ) ≤ 2 * (K + 1) * 70 := by nlinarith [hrepair.2.1]
  calc
    hardBoxRadius K s ≤ choiLamSeed s := by
      exact div_le_self (choiLamSeed_pos s).le hden
    _ ≤ choiLamSeedConstant := by
      unfold choiLamSeed
      have hstep : (1 : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le s)
      exact div_le_self choiLamSeedConstant_pos.le
        (one_le_pow₀ hstep)
    _ ≤ 1 := choiLamSeedConstant_le_one

theorem coeffDist_choiLamCenter_le_of_mem_box {K : ℝ} {s : ℕ} {G : QuarticForm5}
    (hG : G ∈ coeffBox choiLamCenter (hardBoxRadius K s)) :
    G.coeffDist choiLamCenter ≤ 70 * hardBoxRadius K s := by
  have hcoord := (mem_coeffBox_iff G choiLamCenter (hardBoxRadius K s)).mp hG
  calc
    G.coeffDist choiLamCenter = ∑ a, |G a - choiLamCenter a| := rfl
    _ ≤ ∑ _a : QuarticMonomialIndex, hardBoxRadius K s := by
      exact Finset.sum_le_sum fun a _ ↦ hcoord a
    _ = Fintype.card QuarticMonomialIndex * hardBoxRadius K s := by
      simp [nsmul_eq_mul]
    _ = 70 * hardBoxRadius K s := by norm_num [card_quarticMonomialIndex]

/-- On the shrinking box around the Choi--Lam center, at least half of the seed gap remains. -/
theorem half_seed_le_error_of_mem_hardBox {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) {G : QuarticForm5}
    (hG : G ∈ coeffBox choiLamCenter (hardBoxRadius K s)) :
    choiLamSeed s / 2 ≤ sphereSOSError G.toMvPolynomial s := by
  have hstable := abs_sphereSOSError_sub_le hrepair hs G choiLamCenter
  have hdist := coeffDist_choiLamCenter_le_of_mem_box hG
  have hKpos : 0 < K + 1 := by linarith [hrepair.2.1]
  have hperturb : (K + 1) * G.coeffDist choiLamCenter ≤ choiLamSeed s / 2 := by
    calc
      (K + 1) * G.coeffDist choiLamCenter ≤
          (K + 1) * (70 * hardBoxRadius K s) :=
        mul_le_mul_of_nonneg_left hdist hKpos.le
      _ = choiLamSeed s / 2 := by
        rw [hardBoxRadius]
        field_simp
  have hcenter := choiLamCenter_error_lower hrepair hs
  have hlower := neg_le_of_abs_le hstable
  linarith

/-- A positive constant appearing in the final unnormalized expectation bound. -/
def kostlanExpectationLowerConstant (K : ℝ) : ℝ :=
  (choiLamSeedConstant / 2) *
    (choiLamSeedConstant / ((K + 1) * 70)) ^ 70 * kostlanHardDensity

theorem kostlanExpectationLowerConstant_pos {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) : 0 < kostlanExpectationLowerConstant K := by
  unfold kostlanExpectationLowerConstant
  have hK1 : 0 < K + 1 := by linarith [hrepair.2.1]
  have hK : 0 < (K + 1) * 70 := mul_pos hK1 (by norm_num)
  exact mul_pos (mul_pos (div_pos choiLamSeedConstant_pos (by norm_num))
    (pow_pos (div_pos choiLamSeedConstant_pos hK) _)) kostlanHardDensity_pos

theorem expectation_scale_algebra (C d D t : ℝ) (hd : d ≠ 0) (ht : t ≠ 0) :
    ((C / 2) * (C / d) ^ 70 * D) / (t ^ 4) ^ 71 =
      (C / t ^ 4 / 2) * (C / t ^ 4 / d) ^ 70 * D := by
  field_simp

theorem hardBox_algebra {k₀ : ℕ} {K : ℝ} (hrepair : IsFixedOrderRepair k₀ K) (s : ℕ) :
    kostlanExpectationLowerConstant K / ((s : ℝ) + 1) ^ 284 =
      (choiLamSeed s / 2) * (2 * hardBoxRadius K s) ^ 70 * kostlanHardDensity := by
  have hspos : 0 < (s : ℝ) + 1 := by positivity
  have hKpos : 0 < K + 1 := by linarith [hrepair.2.1]
  have hdpos : 0 < (K + 1) * 70 := mul_pos hKpos (by norm_num)
  have hradius :
      2 * hardBoxRadius K s = choiLamSeed s / ((K + 1) * 70) := by
    rw [hardBoxRadius]
    field_simp
  have hpow : ((s : ℝ) + 1) ^ 284 = (((s : ℝ) + 1) ^ 4) ^ 71 := by
    rw [← pow_mul]
  rw [hradius, kostlanExpectationLowerConstant, choiLamSeed, hpow]
  exact expectation_scale_algebra choiLamSeedConstant ((K + 1) * 70)
    kostlanHardDensity ((s : ℝ) + 1) hdpos.ne' hspos.ne'

/-- Quantitative average lower bound for the concrete, unnormalized Kostlan distribution. -/
theorem kostlan_expectation_lower_of_repair {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) :
    kostlanExpectationLowerConstant K / ((s : ℝ) + 1) ^ 284 ≤
      ∫ G : QuarticForm5, sphereSOSError G.toMvPolynomial s ∂kostlanQuarticLaw := by
  let eta := choiLamSeed s / 2
  let event := {G : QuarticForm5 | eta ≤ sphereSOSError G.toMvPolynomial s}
  have hint := integrable_sphereSOSError_kostlan hrepair hs
  have hnonneg : 0 ≤ᵐ[kostlanQuarticLaw]
      (fun G : QuarticForm5 ↦ sphereSOSError G.toMvPolynomial s) :=
    ae_of_all _ fun G ↦ sphereSOSError_nonneg_of_repair hrepair hs G
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg hint eta
  have hsubset : coeffBox choiLamCenter (hardBoxRadius K s) ⊆ event := by
    intro G hG
    exact half_seed_le_error_of_mem_hardBox hrepair hs hG
  have hmeasure : kostlanQuarticLaw.real (coeffBox choiLamCenter (hardBoxRadius K s)) ≤
      kostlanQuarticLaw.real event := by
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubset)
  have hbox := kostlanQuarticLaw_real_coeffBox_lower choiLamCenter
    (hardBoxRadius_pos hrepair s).le (hardBoxRadius_le_one hrepair s)
  have heta : 0 ≤ eta := by exact (div_pos (choiLamSeed_pos s) (by norm_num)).le
  rw [hardBox_algebra hrepair s]
  calc
    (choiLamSeed s / 2) * (2 * hardBoxRadius K s) ^ 70 * kostlanHardDensity =
        eta * ((2 * hardBoxRadius K s) ^ Fintype.card QuarticMonomialIndex *
          kostlanHardDensity) := by
      dsimp [eta]
      rw [card_quarticMonomialIndex]
      ring
    _ ≤ eta * kostlanQuarticLaw.real
          (coeffBox choiLamCenter (hardBoxRadius K s)) :=
      mul_le_mul_of_nonneg_left hbox heta
    _ ≤ eta * kostlanQuarticLaw.real event :=
      mul_le_mul_of_nonneg_left hmeasure heta
    _ ≤ ∫ G : QuarticForm5, sphereSOSError G.toMvPolynomial s ∂kostlanQuarticLaw := by
      simpa [event, eta] using hmarkov

end AverageCase
end OptimalConvergenceRates

end
