import OptimalConvergenceRates.AverageCase.LowerBounds.Homogeneity

/-! The average lower bound for Bombieri--Weyl-normalized Kostlan quartics. -/

open Finset MeasureTheory Set
open scoped BigOperators ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase

open ProbabilityTheory QuarticConvergence

theorem measurable_bwNorm : Measurable QuarticForm5.bwNorm :=
  Kostlan.Form.measurable_bwNorm

theorem measurable_bwNormalize : Measurable QuarticForm5.bwNormalize :=
  Kostlan.Form.measurable_bwNormalize

instance : IsProbabilityMeasure normalizedKostlanQuarticLaw := by
  infer_instance

theorem bwNorm_nonneg (G : QuarticForm5) : 0 ≤ G.bwNorm :=
  Kostlan.Form.bwNorm_nonneg G

theorem bwNorm_sq (G : QuarticForm5) :
    G.bwNorm ^ 2 = ∑ a, G a ^ 2 / (kostlanQuarticVariance a : ℝ) :=
  Kostlan.Form.bwNorm_sq G

theorem bwNorm_pos_of_coord_ne_zero (G : QuarticForm5) (a : QuarticMonomialIndex)
    (ha : G a ≠ 0) : 0 < G.bwNorm := by
  have hv : 0 < (kostlanQuarticVariance a : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (kostlanQuarticVariance_ne_zero a))
  have hterm : 0 < G a ^ 2 / (kostlanQuarticVariance a : ℝ) :=
    div_pos (sq_pos_of_ne_zero ha) hv
  have hsum : G a ^ 2 / (kostlanQuarticVariance a : ℝ) ≤
      ∑ b, G b ^ 2 / (kostlanQuarticVariance b : ℝ) := by
    exact Finset.single_le_sum
      (fun b _ ↦ div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)) (Finset.mem_univ a)
  exact Real.sqrt_pos.2 (hterm.trans_le hsum)

theorem hardBoxRadius_lt_one {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) (s : ℕ) : hardBoxRadius K s < 1 := by
  have hK : 1 ≤ K := hrepair.2.1
  have hdenpos : 0 < 2 * (K + 1) * 70 := by nlinarith
  have hstep : (1 : ℝ) ≤ (s : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le s)
  have hseed : choiLamSeed s ≤ 1 := by
    unfold choiLamSeed
    exact (div_le_self choiLamSeedConstant_pos.le (one_le_pow₀ hstep)).trans
      choiLamSeedConstant_le_one
  unfold hardBoxRadius
  apply (div_lt_one hdenpos).mpr
  nlinarith

theorem bwNorm_pos_of_mem_hardBox {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) (s : ℕ) {G : QuarticForm5}
    (hG : G ∈ coeffBox choiLamCenter (hardBoxRadius K s)) : 0 < G.bwNorm := by
  have hcoord := (mem_coeffBox_iff G choiLamCenter (hardBoxRadius K s)).mp hG idx40000
  rw [choiLamCenter_idx40000] at hcoord
  have hGpos : 0 < G idx40000 := by
    have := neg_le_of_abs_le hcoord
    linarith [hardBoxRadius_lt_one hrepair s]
  exact bwNorm_pos_of_coord_ne_zero G idx40000 hGpos.ne'

/-- A uniform upper bound for the BW norm on every hard box. -/
def hardBwUpper : ℝ :=
  1 + Real.sqrt (∑ a, (|choiLamCenter a| + 1) ^ 2 /
    (kostlanQuarticVariance a : ℝ))

theorem hardBwUpper_pos : 0 < hardBwUpper := by
  unfold hardBwUpper
  linarith [Real.sqrt_nonneg (∑ a, (|choiLamCenter a| + 1) ^ 2 /
    (kostlanQuarticVariance a : ℝ))]

theorem bwNorm_le_hardBwUpper_of_mem_hardBox {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) (s : ℕ) {G : QuarticForm5}
    (hG : G ∈ coeffBox choiLamCenter (hardBoxRadius K s)) :
    G.bwNorm ≤ hardBwUpper := by
  have hcoord := (mem_coeffBox_iff G choiLamCenter (hardBoxRadius K s)).mp hG
  have habs (a : QuarticMonomialIndex) : |G a| ≤ |choiLamCenter a| + 1 := by
    calc
      |G a| = |(G a - choiLamCenter a) + choiLamCenter a| := by ring_nf
      _ ≤ |G a - choiLamCenter a| + |choiLamCenter a| := abs_add_le _ _
      _ ≤ |choiLamCenter a| + 1 := by
        linarith [hcoord a, hardBoxRadius_le_one hrepair s]
  have hsum : (∑ a, G a ^ 2 / (kostlanQuarticVariance a : ℝ)) ≤
      ∑ a, (|choiLamCenter a| + 1) ^ 2 / (kostlanQuarticVariance a : ℝ) := by
    apply Finset.sum_le_sum
    intro a _
    have hv : 0 ≤ (kostlanQuarticVariance a : ℝ) := NNReal.coe_nonneg _
    apply div_le_div_of_nonneg_right _ hv
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs a) 2
  change Real.sqrt (∑ a, G a ^ 2 / (kostlanQuarticVariance a : ℝ)) ≤ hardBwUpper
  unfold hardBwUpper
  have hsqrt := Real.sqrt_le_sqrt hsum
  linarith

theorem bwNormalize_eq_inv_smul (G : QuarticForm5) :
    G.bwNormalize = G.bwNorm⁻¹ • G :=
  Kostlan.Form.bwNormalize_eq_inv_smul G

theorem sphereSOSError_bwNormalize {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s)
    (G : QuarticForm5) (hG : 0 < G.bwNorm) :
    sphereSOSError G.bwNormalize.toMvPolynomial s =
      sphereSOSError G.toMvPolynomial s / G.bwNorm := by
  rw [bwNormalize_eq_inv_smul,
    sphereSOSError_smul hrepair hs G (inv_pos.mpr hG)]
  rw [div_eq_inv_mul]

theorem normalized_half_seed_le_error_of_mem_hardBox {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) {G : QuarticForm5}
    (hG : G ∈ coeffBox choiLamCenter (hardBoxRadius K s)) :
    choiLamSeed s / (2 * hardBwUpper) ≤
      sphereSOSError G.bwNormalize.toMvPolynomial s := by
  have hRpos := bwNorm_pos_of_mem_hardBox hrepair s hG
  have hRupper := bwNorm_le_hardBwUpper_of_mem_hardBox hrepair s hG
  have herr := half_seed_le_error_of_mem_hardBox hrepair hs hG
  have heta : 0 ≤ choiLamSeed s / 2 := (div_pos (choiLamSeed_pos s) (by norm_num)).le
  rw [sphereSOSError_bwNormalize hrepair hs G hRpos]
  rw [show choiLamSeed s / (2 * hardBwUpper) = (choiLamSeed s / 2) / hardBwUpper by ring]
  apply (div_le_div_iff₀ hardBwUpper_pos hRpos).mpr
  calc
    (choiLamSeed s / 2) * G.bwNorm ≤ (choiLamSeed s / 2) * hardBwUpper :=
      mul_le_mul_of_nonneg_left hRupper heta
    _ ≤ sphereSOSError G.toMvPolynomial s * hardBwUpper :=
      mul_le_mul_of_nonneg_right herr hardBwUpper_pos.le

/-- Every normalized coordinate is bounded by the square root of its Kostlan variance. -/
theorem abs_bwNormalize_apply_le (G : QuarticForm5) (a : QuarticMonomialIndex) :
    |G.bwNormalize a| ≤ Real.sqrt (kostlanQuarticVariance a : ℝ) := by
  by_cases hR : G.bwNorm = 0
  · simp [hR]
  have hRpos : 0 < G.bwNorm := lt_of_le_of_ne (bwNorm_nonneg G) (Ne.symm hR)
  have hv : 0 < (kostlanQuarticVariance a : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (kostlanQuarticVariance_ne_zero a))
  have hterm : G a ^ 2 / (kostlanQuarticVariance a : ℝ) ≤ G.bwNorm ^ 2 := by
    rw [bwNorm_sq]
    exact Finset.single_le_sum
      (fun b _ ↦ div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)) (Finset.mem_univ a)
  have hsq : G a ^ 2 ≤ G.bwNorm ^ 2 * (kostlanQuarticVariance a : ℝ) :=
    (div_le_iff₀ hv).mp hterm
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg G.bwNorm),
    Real.sqrt_sq (bwNorm_nonneg G)] at hsqrt
  change |G a / G.bwNorm| ≤ Real.sqrt (kostlanQuarticVariance a : ℝ)
  rw [abs_div, abs_of_pos hRpos]
  exact (div_le_iff₀ hRpos).mpr (by simpa [mul_comm] using hsqrt)

/-- A deterministic coefficient ℓ¹ bound for every normalized form. -/
def normalizedCoeffL1Bound : ℝ :=
  ∑ a, Real.sqrt (kostlanQuarticVariance a : ℝ)

theorem normalizedCoeffL1Bound_nonneg : 0 ≤ normalizedCoeffL1Bound := by
  unfold normalizedCoeffL1Bound
  exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

theorem bwNormalize_coeffL1_le (G : QuarticForm5) :
    G.bwNormalize.coeffL1 ≤ normalizedCoeffL1Bound := by
  unfold QuarticForm5.coeffL1 normalizedCoeffL1Bound
  exact Finset.sum_le_sum fun a _ ↦ abs_bwNormalize_apply_le G a

theorem integrable_normalized_error_under_kostlan {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) :
    Integrable (fun G : QuarticForm5 ↦ sphereSOSError G.bwNormalize.toMvPolynomial s)
      kostlanQuarticLaw := by
  have hmeas : AEStronglyMeasurable
      (fun G : QuarticForm5 ↦ sphereSOSError G.bwNormalize.toMvPolynomial s)
      kostlanQuarticLaw :=
    ((continuous_sphereSOSError hrepair hs).measurable.comp
      measurable_bwNormalize).aestronglyMeasurable
  have hconst : Integrable
      (fun _G : QuarticForm5 ↦ (K + 1) * normalizedCoeffL1Bound) kostlanQuarticLaw :=
    integrable_const _
  apply hconst.mono hmeas
  filter_upwards [] with G
  rw [Real.norm_eq_abs, abs_of_nonneg
    (sphereSOSError_nonneg_of_repair hrepair hs G.bwNormalize)]
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact (sphereSOSError_le_coeffL1 hrepair hs G.bwNormalize).trans
      (mul_le_mul_of_nonneg_left (bwNormalize_coeffL1_le G) (by linarith [hrepair.2.1]))
  · exact mul_nonneg (by linarith [hrepair.2.1]) normalizedCoeffL1Bound_nonneg

theorem integrable_sphereSOSError_normalizedKostlan {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) :
    Integrable (fun U : QuarticForm5 ↦ sphereSOSError U.toMvPolynomial s)
      normalizedKostlanQuarticLaw := by
  unfold normalizedKostlanQuarticLaw
  apply (integrable_map_measure
    (continuous_sphereSOSError hrepair hs).aestronglyMeasurable
    measurable_bwNormalize.aemeasurable).mpr
  simpa [Function.comp_def] using integrable_normalized_error_under_kostlan hrepair hs

/-- The positive constant in the normalized expectation bound. -/
def normalizedKostlanExpectationLowerConstant (K : ℝ) : ℝ :=
  kostlanExpectationLowerConstant K / hardBwUpper

theorem normalizedKostlanExpectationLowerConstant_pos {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) :
    0 < normalizedKostlanExpectationLowerConstant K :=
  div_pos (kostlanExpectationLowerConstant_pos hrepair) hardBwUpper_pos

theorem normalized_hardBox_algebra {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) (s : ℕ) :
    normalizedKostlanExpectationLowerConstant K / ((s : ℝ) + 1) ^ 284 =
      (choiLamSeed s / (2 * hardBwUpper)) *
        (2 * hardBoxRadius K s) ^ 70 * kostlanHardDensity := by
  rw [normalizedKostlanExpectationLowerConstant]
  calc
    (kostlanExpectationLowerConstant K / hardBwUpper) / ((s : ℝ) + 1) ^ 284 =
        (kostlanExpectationLowerConstant K / ((s : ℝ) + 1) ^ 284) / hardBwUpper := by ring
    _ = ((choiLamSeed s / 2) * (2 * hardBoxRadius K s) ^ 70 * kostlanHardDensity) /
        hardBwUpper := by rw [hardBox_algebra hrepair s]
    _ = (choiLamSeed s / (2 * hardBwUpper)) *
        (2 * hardBoxRadius K s) ^ 70 * kostlanHardDensity := by ring

theorem normalized_expectation_lower_under_kostlan {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) :
    normalizedKostlanExpectationLowerConstant K / ((s : ℝ) + 1) ^ 284 ≤
      ∫ G : QuarticForm5, sphereSOSError G.bwNormalize.toMvPolynomial s ∂kostlanQuarticLaw := by
  let eta := choiLamSeed s / (2 * hardBwUpper)
  let event := {G : QuarticForm5 | eta ≤ sphereSOSError G.bwNormalize.toMvPolynomial s}
  have hint := integrable_normalized_error_under_kostlan hrepair hs
  have hnonneg : 0 ≤ᵐ[kostlanQuarticLaw]
      (fun G : QuarticForm5 ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) :=
    ae_of_all _ fun G ↦ sphereSOSError_nonneg_of_repair hrepair hs G.bwNormalize
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg hint eta
  have hsubset : coeffBox choiLamCenter (hardBoxRadius K s) ⊆ event := by
    intro G hG
    exact normalized_half_seed_le_error_of_mem_hardBox hrepair hs hG
  have hmeasure : kostlanQuarticLaw.real (coeffBox choiLamCenter (hardBoxRadius K s)) ≤
      kostlanQuarticLaw.real event :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubset)
  have hbox := kostlanQuarticLaw_real_coeffBox_lower choiLamCenter
    (hardBoxRadius_pos hrepair s).le (hardBoxRadius_le_one hrepair s)
  have heta : 0 ≤ eta := by
    exact (div_pos (choiLamSeed_pos s) (mul_pos (by norm_num) hardBwUpper_pos)).le
  rw [normalized_hardBox_algebra hrepair s]
  calc
    (choiLamSeed s / (2 * hardBwUpper)) * (2 * hardBoxRadius K s) ^ 70 *
        kostlanHardDensity =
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
    _ ≤ ∫ G : QuarticForm5, sphereSOSError G.bwNormalize.toMvPolynomial s ∂kostlanQuarticLaw := by
      simpa [event, eta] using hmarkov

/-- Quantitative average lower bound stated directly under the normalized Kostlan law. -/
theorem normalizedKostlan_expectation_lower_of_repair {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) :
    normalizedKostlanExpectationLowerConstant K / ((s : ℝ) + 1) ^ 284 ≤
      ∫ U : QuarticForm5, sphereSOSError U.toMvPolynomial s ∂normalizedKostlanQuarticLaw := by
  change _ ≤ ∫ U : QuarticForm5, sphereSOSError U.toMvPolynomial s ∂Kostlan.normalizedLaw 5 4
  unfold Kostlan.normalizedLaw
  rw [integral_map measurable_bwNormalize.aemeasurable
    (continuous_sphereSOSError hrepair hs).aestronglyMeasurable]
  exact normalized_expectation_lower_under_kostlan hrepair hs

end AverageCase
end OptimalConvergenceRates

end
