import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerQuartic

/-! The two partial derivatives of the finite quartic drift in the Wiener
norm. Both maps have operator norm at most four. -/

noncomputable section

open Finset Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def lowDerivativeColumn (x : Bool) (i : ℕ × ℕ) : BidiskWiener :=
  if i ∈ lowPowers then
    if x then (i.1:ℝ) • seriesMonomial (i.1-1,i.2) else (i.2:ℝ) • seriesMonomial (i.1,i.2-1)
  else 0

theorem lowDerivativeColumn_bound (x : Bool) (i : ℕ × ℕ) : ‖lowDerivativeColumn x i‖ ≤ 4 := by
  by_cases h : i ∈ lowPowers
  · have hh := (mem_lowPowers i).mp h
    cases x <;> simp [lowDerivativeColumn,h,norm_smul] <;> omega
  · simp [lowDerivativeColumn,h]

def wienerLowDerivative (x : Bool) : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (lowDerivativeColumn x) 4 (lowDerivativeColumn_bound x)

theorem wienerLowDerivative_norm (x : Bool) : ‖wienerLowDerivative x‖ ≤ 4 :=
  coefficientSeriesLift_norm _ (by norm_num) _

theorem wienerLowDerivative_finite (x : Bool) (F : BidiskWiener) :
    wienerLowDerivative x F = ∑ i ∈ lowPowers, F i • lowDerivativeColumn x i := by
  let c (i : ℕ × ℕ) := lp.evalCLM ℝ (fun _ : ℕ × ℕ ↦ ℝ) 1 i
  have H : wienerLowDerivative x = ∑ i ∈ lowPowers, (c i).smulRight (lowDerivativeColumn x i) := by
    apply coefficientSeries_ext
    intro j
    rw [wienerLowDerivative,coefficientSeriesLift_monomial]
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
    have he (i) : c i (seriesMonomial j) = if j=i then 1 else 0 := by
      change lp.single (E := fun _ : ℕ × ℕ ↦ ℝ) 1 j (1:ℝ) i=_
      by_cases h : j=i <;> simp [h,lp.coeFn_single,Pi.single_apply,eq_comm]
    simp only [he,ite_smul,one_smul,zero_smul]
    by_cases hj : j ∈ lowPowers
    · have hdeg := (mem_lowPowers j).mp hj
      simp [eq_comm,hj,lowDerivativeColumn,hdeg]
    · have hdeg := mt (mem_lowPowers j).mpr hj
      simp [eq_comm,hj,lowDerivativeColumn,hdeg]
  have hc (i) : c i F=F i := rfl
  simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,hc] using
    congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L F) H

theorem wienerLowDerivative_eval (x : Bool) (F : BidiskWiener) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    wienerEval (wienerLowDerivative x F) z = ∑ i ∈ lowPowers, (F i:ℂ)*
      (if x then (i.1:ℂ)*z.1^(i.1-1)*z.2^i.2 else (i.2:ℂ)*z.1^i.1*z.2^(i.2-1)) := by
  rw [← wienerCharacter_eval _ hz,wienerLowDerivative_finite,map_sum]
  apply sum_congr rfl
  intro i hi
  cases x <;> simp [lowDerivativeColumn,hi,wienerCharacter,bidiskMonomial,Complex.real_smul,mul_assoc]

def wienerQuarticValue (F : BidiskWiener) (z : ℂ × ℂ) : ℂ :=
  ∑ i ∈ lowPowers, (F i:ℂ)*(z.1^i.1*z.2^i.2)

theorem wienerQuarticValue_eval (F : BidiskWiener) (z : ℂ × ℂ) :
    wienerQuarticValue F z = complexPolynomialValue (wienerQuartic F) ![z.1,z.2] := by
  simp [wienerQuarticValue,complexPolynomialValue,wienerQuartic,mul_assoc]

theorem wienerQuarticValue_deriv (F : BidiskWiener) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) (v : ℂ × ℂ) :
    fderiv ℂ (wienerQuarticValue F) z v =
      wienerEval (wienerLowDerivative true F) z*v.1+wienerEval (wienerLowDerivative false F) z*v.2 := by
  let m (i : ℕ × ℕ) (u : ℂ × ℂ) := (F i:ℂ)*(u.1^i.1*u.2^i.2)
  have hd (i : ℕ × ℕ) : DifferentiableAt ℂ (m i) z := by dsimp [m]; fun_prop
  rw [wienerLowDerivative_eval _ _ hz,wienerLowDerivative_eval _ _ hz]
  simp only [Bool.true_eq,ite_true,Bool.false_eq_true,ite_false,sum_mul,← sum_add_distrib]
  change fderiv ℂ (fun u ↦ ∑ i ∈ lowPowers, m i u) z v=_
  rw [fderiv_fun_sum (fun i _ ↦ hd i),ContinuousLinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  have h := ((((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := z)).pow i.1).mul
    (((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := z)).pow i.2)).const_mul (F i:ℂ)
  change fderiv ℂ (fun u : ℂ × ℂ ↦ (F i:ℂ)*(u.1^i.1*u.2^i.2)) z v=_
  change HasFDerivAt (fun u : ℂ × ℂ ↦ (F i:ℂ)*(u.1^i.1*u.2^i.2)) _ z at h
  rw [h.fderiv]
  simp
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
