import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerQuarticGradient

/-! Time differentiation of a varying quartic along a moving bidisk point. -/

noncomputable section
open Set Finset Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wienerQuartic_path {s : Set ℝ} {t : ℝ} {D : ℝ → BidiskWiener} {A : BidiskWiener}
    {y : ℝ → ℂ × ℂ} {v : ℂ × ℂ} (hD : HasDerivWithinAt D A s t)
    (hy : HasDerivWithinAt y v s t) (hn : ‖y t‖ ≤ 1) :
    HasDerivWithinAt (fun u ↦ wienerQuarticValue (D u) (y u))
      (wienerQuarticValue A (y t)+
        (wienerEval (wienerLowDerivative true (D t)) (y t)*v.1+
         wienerEval (wienerLowDerivative false (D t)) (y t)*v.2)) s t := by
  have hx : HasDerivWithinAt (fun u ↦ (y u).1) v.1 s t :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hy
  have hy' : HasDerivWithinAt (fun u ↦ (y u).2) v.2 s t :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hy
  have hc (i : ℕ × ℕ) : HasDerivWithinAt (fun u ↦ ((D u i:ℝ):ℂ)) (A i:ℂ) s t :=
    (Complex.ofRealCLM.comp (lp.evalCLM ℝ (fun _ : ℕ × ℕ ↦ ℝ) 1 i)).hasFDerivAt.comp_hasDerivWithinAt t hD
  rw [wienerLowDerivative_eval _ _ hn,wienerLowDerivative_eval _ _ hn]
  simp only [wienerQuarticValue,Bool.true_eq,ite_true,Bool.false_eq_true,ite_false,sum_mul,← sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro i _
  convert (hc i).mul ((hx.fun_pow i.1).mul (hy'.fun_pow i.2)) using 1 <;> try rfl
  simp only [Pi.mul_apply]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
