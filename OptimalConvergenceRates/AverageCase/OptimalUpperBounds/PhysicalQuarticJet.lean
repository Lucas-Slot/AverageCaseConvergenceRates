import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalTaylorSeries
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerQuarticImage

/-! Identification of the terminal homogeneous quartic and the low
polynomial, including the quartic's values in every real direction. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def quarticAtPoint (x : Fin 2 → ℝ) : BidiskWiener →ₗ[ℝ] ℝ :=
  ∑ i ∈ lowPowers, (x 0^i.1*x 1^i.2) • (lp.evalCLM ℝ (fun _ : ℕ × ℕ ↦ ℝ) 1 i).toLinearMap

theorem quarticAtPoint_eval (x : Fin 2 → ℝ) (F : BidiskWiener) :
    quarticAtPoint x F = MvPolynomial.eval x (wienerQuartic F) := by
  have hc (i : ℕ × ℕ) : (lp.evalCLM ℝ (fun _ : ℕ × ℕ ↦ ℝ) 1 i) F=F i := rfl
  simp [quarticAtPoint,wienerQuartic,hc,mul_comm,mul_left_comm,mul_assoc]

theorem quarticAtPoint_monomial (x : Fin 2 → ℝ) (i : ℕ × ℕ) (hi : i.1+i.2 ≤ 4) :
    quarticAtPoint x (seriesMonomial i) = x 0^i.1*x 1^i.2 := by
  have hc (j : ℕ × ℕ) (f : BidiskWiener) : (lp.evalCLM ℝ (fun _ : ℕ × ℕ ↦ ℝ) 1 j) f=f j := rfl
  simp only [quarticAtPoint,LinearMap.sum_apply,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,
    hc,smul_eq_mul,seriesMonomial,lp.coeFn_single,Pi.single_apply]
  simp [mul_ite,eq_comm,hi]

theorem fourthTaylorRow_eval (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (wienerQuartic (homogeneousWiener 4 (realBinaryRow p 4))) =
      directionalCoeff p (realSlice x) 4 := by
  rw [← quarticAtPoint_eval,realBinaryRow,binaryRow,map_sum,map_sum]
  simp only [homogeneousWiener_monomial,map_smul,smul_eq_mul,directionalCoeff,binaryTensor_expansion,Complex.re_sum]
  apply sum_congr rfl
  intro s _
  have hs := firstMultiplicity_le s
  rw [quarticAtPoint_monomial _ _ (by dsimp; omega)]
  simp only [realSlice,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem smallTaylorPart_low (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) :
    wienerLow (smallTaylorPart p T).1 = (smallTaylorPart p T).1 := by
  simp only [smallTaylorPart,Prod.fst_sum,map_sum]
  apply sum_congr rfl
  intro i _
  change wienerLow ((T^i.val/T^4) • homogeneousWiener i.val (realBinaryRow p i.val)) = _
  have hh : wienerLow (homogeneousWiener i.val (realBinaryRow p i.val)) = _ :=
    homogeneousWiener_low (k := i.val) (by omega) (realBinaryRow p i.val) (binaryRow_degree _)
  rw [map_smul,hh]
  rfl

theorem HasWienerGradient.add' {f j : ℂ × ℂ → ℂ} {g J : WienerPair}
    (hf : HasWienerGradient f g) (hj : HasWienerGradient j J) :
    HasWienerGradient (fun z ↦ f z+j z) (g+J) := by
  intro z hz
  have hh := (hf z hz).add (hj z hz)
  convert hh using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [← wienerCharacter_eval z hz.le,map_add]
  ring

theorem perturbedQuarticValue_gradient {U A : BidiskWiener} {g P : WienerPair}
    (hu : wienerLow U=U) (ha : wienerLow A=A)
    (hg : HasWienerGradient (wienerEval U) g) (hP : HasWienerGradient (wienerEval A) P) :
    HasWienerGradient (perturbedQuarticValue (wienerQuartic U) A) (g+P) := by
  intro z hz
  apply (hg.add' hP z hz).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with x hx
  have hn := (mem_ball_zero_iff.mp hx).le
  simp only [perturbedQuarticValue,wienerQuarticValue_eval,← wienerLow_eval _ hn,hu,ha]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
