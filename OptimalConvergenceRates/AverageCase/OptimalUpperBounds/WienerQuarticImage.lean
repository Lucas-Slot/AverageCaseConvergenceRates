import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerNormalForm
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DeformedQuarticSquares

/-! The terminal polynomial of the reverse deformation is nonnegative on
the real quarter disk. -/

noncomputable section
open Set Metric Complex MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def perturbedQuarticValue (Q : MvPolynomial (Fin 2) ℝ) (D : BidiskWiener) (z : ℂ × ℂ) : ℂ :=
  complexPolynomialValue Q ![z.1,z.2]+wienerQuarticValue D z

theorem perturbedQuarticValue_add (Q : MvPolynomial (Fin 2) ℝ) (A D : BidiskWiener) (z : ℂ × ℂ) :
    perturbedQuarticValue Q A z + wienerQuarticValue D z =
      complexPolynomialValue (Q + wienerQuartic (A+D)) ![z.1,z.2] := by
  have hh : wienerQuarticValue (A+D) z=wienerQuarticValue A z+wienerQuarticValue D z := by
    simp [wienerQuarticValue,add_mul,Finset.sum_add_distrib]
  rw [show complexPolynomialValue (Q+wienerQuartic (A+D)) ![z.1,z.2] =
      complexPolynomialValue Q ![z.1,z.2]+complexPolynomialValue (wienerQuartic (A+D)) ![z.1,z.2] from map_add _ _ _]
  rw [← wienerQuarticValue_eval,hh,perturbedQuarticValue,add_assoc]

theorem quartic_nonnegative_on_image (Q : MvPolynomial (Fin 2) ℝ) (A D tail : BidiskWiener)
    (Y : WienerPair) (hY : ‖Y-(1/2:ℝ) • bidiskVariables‖ ≤ 1/256)
    (hval : ∀ z : ℂ × ℂ, ∀ hz : ‖z‖ ≤ 1,
      perturbedQuarticValue Q A (pairCharacter z hz Y)+wienerQuarticValue D (pairCharacter z hz Y) =
      perturbedQuarticValue Q A ((1/2:ℝ) • z) + wienerEval tail ((1/2:ℝ) • z))
    (hpos : ∀ a b : ℝ, ‖((a:ℂ),(b:ℂ))‖ ≤ 1 →
      0 ≤ (perturbedQuarticValue Q A ((1/2:ℝ) • ((a:ℂ),(b:ℂ))) +
        wienerEval tail ((1/2:ℝ) • ((a:ℂ),(b:ℂ)))).re) :
    ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1/4 → 0 ≤ eval x (Q+wienerQuartic (A+D)) := by
  intro x hx
  let p : ℂ × ℂ := (x 0,x 1)
  have hp : ‖p‖ ≤ 1/4 := max_le (by simpa [p] using (norm_le_pi_norm x 0).trans hx)
    (by simpa [p] using (norm_le_pi_norm x 1).trans hx)
  obtain ⟨a,b,hz,he⟩ := half_bidisk_real_image Y hY (x 0) (x 1) hp
  have hh := hval ((a:ℂ),(b:ℂ)) hz
  rw [he,perturbedQuarticValue_add] at hh
  have hv : (![↑(x 0),↑(x 1)] : Fin 2 → ℂ)=realSlice x := by funext i; fin_cases i <;> rfl
  change complexPolynomialValue _ ![↑(x 0),↑(x 1)] = _ at hh
  rw [hv,complexPolynomialValue_real] at hh
  have hn := hpos a b hz
  rw [← hh] at hn
  exact hn

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
