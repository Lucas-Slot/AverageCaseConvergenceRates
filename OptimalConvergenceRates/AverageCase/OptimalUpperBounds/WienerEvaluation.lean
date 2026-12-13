import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerGradientDivision
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Evaluation of a real Wiener series on the complex unit bidisk and
its convergent Fréchet power series. -/

noncomputable section

open Set Metric Finset Complex
open scoped ENNReal NNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def bidiskMonomial (v : ℕ × ℕ) (z : ℂ × ℂ) : ℂ := z.1^v.1*z.2^v.2

theorem bidiskMonomial_bound (v : ℕ × ℕ) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) : ‖bidiskMonomial v z‖ ≤ 1 := by
  rw [bidiskMonomial,norm_mul,norm_pow,norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ((le_max_left ..).trans hz)) (by positivity)
    (pow_le_one₀ (norm_nonneg _) ((le_max_right ..).trans hz))

def wienerEval (F : BidiskWiener) (z : ℂ × ℂ) : ℂ := ∑' i, F i • bidiskMonomial i z

def wienerCharacter (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) : BidiskWiener →L[ℝ] ℂ :=
  coefficientSeriesLift (fun i ↦ bidiskMonomial i z) 1 (fun i ↦ bidiskMonomial_bound i hz)

theorem wienerCharacter_eval (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) (F : BidiskWiener) :
    wienerCharacter z hz F = wienerEval F z := rfl

theorem wienerEval_norm (F : BidiskWiener) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    ‖wienerEval F z‖ ≤ ‖F‖ := by
  exact ((wienerCharacter z hz).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (coefficientSeriesLift_norm _ zero_le_one _))

theorem wienerEval_mul (F G : BidiskWiener) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    wienerEval (wienerMul F G) z = wienerEval F z*wienerEval G z := by
  let e := wienerCharacter z hz
  have he (i) : e (seriesMonomial i) = bidiskMonomial i z := coefficientSeriesLift_monomial ..
  have H (i : ℕ × ℕ) : e.comp (wienerShift i) = ((ContinuousLinearMap.mul ℝ ℂ) (bidiskMonomial i z)).comp e := by
    apply coefficientSeries_ext
    intro j
    simp [he,bidiskMonomial,pow_add,mul_mul_mul_comm]
  have HH : e.comp (wienerMul.flip G) = ((ContinuousLinearMap.mul ℝ ℂ) (e G)).comp e := by
    apply coefficientSeries_ext
    intro i
    simpa [he,ContinuousLinearMap.flip_apply,mul_comm] using congrArg (fun L : BidiskWiener →L[ℝ] ℂ ↦ L G) (H i)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.mul_apply',
    e,wienerCharacter_eval,mul_comm] using congrArg (fun L : BidiskWiener →L[ℝ] ℂ ↦ L F) HH

def bidiskMonomialML (p q : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin (p+q) ↦ ℂ × ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin (p+q)) ℂ).compContinuousLinearMap
    (Fin.addCases (fun _ ↦ ContinuousLinearMap.fst ℂ ℂ ℂ) (fun _ ↦ ContinuousLinearMap.snd ℂ ℂ ℂ))

theorem bidiskMonomialML_norm (p q : ℕ) : ‖bidiskMonomialML p q‖ ≤ 1 := by
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
  rw [ContinuousMultilinearMap.norm_mkPiAlgebra,one_mul]
  apply Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
  intro i _
  exact Fin.addCases (fun j ↦ by simpa using (ContinuousLinearMap.norm_fst_le (𝕜 := ℂ) (E := ℂ) (F := ℂ)))
    (fun j ↦ by simpa using (ContinuousLinearMap.norm_snd_le (𝕜 := ℂ) (E := ℂ) (F := ℂ))) i

theorem bidiskMonomialML_diag (p q : ℕ) (z : ℂ × ℂ) :
    bidiskMonomialML p q (fun _ ↦ z) = bidiskMonomial (p,q) z := by
  simp [bidiskMonomialML,ContinuousMultilinearMap.mkPiAlgebra_apply,Fin.prod_univ_add,bidiskMonomial]

def wienerTermML {k : ℕ} (i : (Finset.antidiagonal k : Finset (ℕ × ℕ))) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ ℂ × ℂ) ℂ :=
  (Finset.mem_antidiagonal.mp i.property) ▸ bidiskMonomialML i.val.1 i.val.2

theorem wienerTermML_spec {k : ℕ} (i : (Finset.antidiagonal k : Finset (ℕ × ℕ))) (z : ℂ × ℂ) :
    ‖wienerTermML i‖ ≤ 1 ∧ wienerTermML i (fun _ ↦ z)=bidiskMonomial i.val z := by
  obtain ⟨⟨p,q⟩,hi⟩ := i
  obtain rfl : p+q=k := Finset.mem_antidiagonal.mp hi
  exact ⟨bidiskMonomialML_norm p q,bidiskMonomialML_diag p q z⟩

def wienerPowerSeries (F : BidiskWiener) : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ :=
  fun k ↦ ∑ i : (Finset.antidiagonal k : Finset (ℕ × ℕ)), (F i.val:ℂ) • wienerTermML i

theorem wienerPowerSeries_norm (F : BidiskWiener) (k : ℕ) : ‖wienerPowerSeries F k‖ ≤ ‖F‖ := by
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ i : (Finset.antidiagonal k : Finset (ℕ × ℕ)), ‖F i.val‖ := by
        apply sum_le_sum
        intro i _
        rw [norm_smul,Complex.norm_real]
        exact mul_le_of_le_one_right (norm_nonneg _) (wienerTermML_spec i 0).1
       _ = ∑ i ∈ Finset.antidiagonal k, ‖F i‖ := Finset.sum_coe_sort (Finset.antidiagonal k) (fun i : ℕ × ℕ ↦ ‖F i‖)
       _ ≤ ‖F‖ := by
        rw [← (coefficient_norm_sum F).tsum_eq]
        exact (coefficient_norm_sum F).summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)

theorem wienerEval_powerSeries (F : BidiskWiener) :
    HasFPowerSeriesOnBall (wienerEval F) (wienerPowerSeries F) 0 1 := by
  have hrad : (1:ENNReal) ≤ (wienerPowerSeries F).radius := by
    apply (wienerPowerSeries F).le_radius_of_bound (r := (1:NNReal)) ‖F‖
    simpa using wienerPowerSeries_norm F
  refine ⟨hrad,zero_lt_one,?_⟩
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by
    change z ∈ eball 0 ((1:NNReal):ENNReal) at hz
    rw [eball_coe] at hz
    exact (mem_ball_zero_iff.mp hz).le
  let t (i : ℕ × ℕ) := F i • bidiskMonomial i z
  have hsum : Summable t := by
    apply Summable.of_norm
    apply (coefficient_norm_sum F).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro i
    exact (norm_smul _ _).le.trans (mul_le_of_le_one_right (norm_nonneg _) (bidiskMonomial_bound i hz'))
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have he : Summable (fun i ↦ t (e i)) := e.summable_iff.mpr hsum
  have h := he.hasSum.sigma (fun k ↦ (hasSum_fintype (fun i ↦ t (e ⟨k,i⟩))))
  rw [e.tsum_eq] at h
  simp only [zero_add]
  convert h using 1 <;> try rfl
  funext k
  simp [wienerPowerSeries,ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,
    (wienerTermML_spec _ z).2,e,t,Complex.real_smul]

theorem wienerEval_analytic (F : BidiskWiener) : AnalyticOnNhd ℂ (wienerEval F) (ball 0 1) := by
  intro z hz
  apply (wienerEval_powerSeries F).analyticAt_of_mem
  change z ∈ eball 0 ((1:NNReal):ENNReal)
  rwa [eball_coe]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
