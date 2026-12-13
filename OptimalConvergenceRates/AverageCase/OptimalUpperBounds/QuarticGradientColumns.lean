import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HomogeneousWienerGradient

/-! The two physical components of the quartic gradient agree with the
homogenized derivatives used by binary quintic division. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem homogeneousGradient_quartic (q : ℝ[X]) (hq : q.natDegree ≤ 4) :
    homogeneousGradient 4 q =
    (homogeneousWiener 3 q.derivative,homogeneousWiener 3 (transverseQuarticDerivative q)) := by
  let tr := transverseQuarticDerivative
  have he (i : ℕ) (hi : i ≤ 4) (a : ℝ) :
      monomialGradient (i,4-i) a =
        (homogeneousWiener 3 (monomial i a).derivative,
         homogeneousWiener 3 (tr (monomial i a))) := by
    apply Prod.ext
    · simp only [monomialGradient,derivative_monomial,homogeneousWiener_monomial]
      interval_cases i <;> norm_num
    · simp only [tr,transverseQuarticDerivative,monomialGradient,derivative_monomial,
        C_mul_monomial,X_mul_monomial,map_sub,homogeneousWiener_monomial]
      interval_cases i <;> norm_num <;> module
  have h₁ : ∑ i ∈ q.support, (monomial i (q.coeff i)).derivative = q.derivative := by
    rw [← map_sum,← q.as_sum_support]
  have h₂ : ∑ i ∈ q.support, tr (monomial i (q.coeff i)) = tr q := by
    dsimp [tr,transverseQuarticDerivative]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,h₁,← q.as_sum_support]
  rw [homogeneousGradient]
  calc _ = ∑ i ∈ q.support, (homogeneousWiener 3 (monomial i (q.coeff i)).derivative,
           homogeneousWiener 3 (tr (monomial i (q.coeff i)))) :=
        sum_congr rfl fun i hi ↦ he i ((le_natDegree_of_mem_supp _ hi).trans hq) _
       _ = _ := by
        apply Prod.ext <;> simp only [Prod.fst_sum,Prod.snd_sum,← map_sum,h₁,h₂]; rfl

theorem squarefree_physical_division (q : ℝ[X]) (hq : q.natDegree=4) (hs : Squarefree q) :
    ∃ (C : ℝ) (U V : BidiskWiener →L[ℝ] BidiskWiener), 0 < C ∧ ‖U‖ ≤ C ∧ ‖V‖ ≤ C ∧
      ∀ F, wienerMul (homogeneousGradient 4 q).1 (U F)+wienerMul (homogeneousGradient 4 q).2 (V F)+wienerLow F=F := by
  simpa only [homogeneousGradient_quartic q hq.le] using squarefree_wiener_division q hq hs

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
