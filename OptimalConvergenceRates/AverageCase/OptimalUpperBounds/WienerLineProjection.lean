import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HomogeneousWienerGradient

/-! Restriction of an absolutely convergent bidisk series to the distinguished
real line. The restriction is an algebra projection of norm at most one. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def wienerLine : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i ↦ if i.2=0 then seriesMonomial i else 0) 1
    (fun i ↦ by split_ifs <;> simp)

theorem wienerLine_norm : ‖wienerLine‖ ≤ 1 := coefficientSeriesLift_norm _ zero_le_one _

@[simp] theorem wienerLine_monomial (i : ℕ × ℕ) :
    wienerLine (seriesMonomial i)=if i.2=0 then seriesMonomial i else 0 := coefficientSeriesLift_monomial ..

theorem wienerLine_shift (i : ℕ × ℕ) (g : BidiskWiener) :
    wienerLine (wienerShift i g)=if i.2=0 then wienerShift i (wienerLine g) else 0 := by
  by_cases hi : i.2=0
  · have H : wienerLine.comp (wienerShift i)=(wienerShift i).comp wienerLine := by
      apply coefficientSeries_ext
      intro j
      by_cases hj : j.2=0 <;> simp [hi,hj]
    simpa [hi] using congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L g) H
  · have H : wienerLine.comp (wienerShift i)=0 := by
      apply coefficientSeries_ext
      intro j; simp [hi]
    simpa [hi] using congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L g) H

theorem wienerLine_mul (f g : BidiskWiener) :
    wienerLine (wienerMul f g)=wienerMul (wienerLine f) (wienerLine g) := by
  have H : wienerLine.comp (wienerMul f)=(wienerMul (wienerLine f)).comp wienerLine := by
    apply coefficientSeries_ext
    intro i
    simp only [ContinuousLinearMap.comp_apply,wienerLine_monomial]
    rw [wienerMul_comm f,wienerMul_monomial,wienerLine_shift]
    split_ifs
    · rw [wienerMul_comm,wienerMul_monomial]
    · simp
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L g) H

theorem wienerLine_retract (f : BidiskWiener) : wienerLine (wienerLine f)=wienerLine f := by
  have H : wienerLine.comp wienerLine=wienerLine := by
    apply coefficientSeries_ext
    intro i
    by_cases h : i.2=0 <;> simp [h]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) H

theorem wienerLine_homogeneous {k : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ k) :
    wienerLine (homogeneousWiener k p) = p.coeff k • seriesMonomial (k,0) := by
  rw [homogeneousWiener_sum,map_sum]
  by_cases hk : k ∈ p.support
  · rw [sum_eq_single k]
    · simp
    · intro i hi hik
      have hh := (le_natDegree_of_mem_supp _ hi).trans hp
      simp [show k-i≠0 by omega]
    · exact fun h ↦ (h hk).elim
  · rw [notMem_support_iff.mp hk,zero_smul]
    apply sum_eq_zero
    intro i hi
    have hh := (le_natDegree_of_mem_supp _ hi).trans hp
    have hn : i ≠ k := fun he ↦ hk (he ▸ hi)
    simp [show k-i≠0 by omega]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
