import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerLineProjection

/-! The two real axis restrictions in the coefficient norm. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def wienerVertical : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i ↦ if i.1=0 then seriesMonomial i else 0) 1
    (fun i ↦ by split_ifs <;> simp)

theorem wienerVertical_norm : ‖wienerVertical‖ ≤ 1 := coefficientSeriesLift_norm _ zero_le_one _

@[simp] theorem wienerVertical_monomial (i : ℕ × ℕ) :
    wienerVertical (seriesMonomial i)=if i.1=0 then seriesMonomial i else 0 := coefficientSeriesLift_monomial ..

theorem wienerVertical_shift (i : ℕ × ℕ) (g : BidiskWiener) :
    wienerVertical (wienerShift i g)=if i.1=0 then wienerShift i (wienerVertical g) else 0 := by
  by_cases hi : i.1=0
  · have H : wienerVertical.comp (wienerShift i)=(wienerShift i).comp wienerVertical := by
      apply coefficientSeries_ext
      intro j
      by_cases hj : j.1=0 <;> simp [hi,hj]
    simpa [hi] using congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L g) H
  · have H : wienerVertical.comp (wienerShift i)=0 := by
      apply coefficientSeries_ext
      intro j; simp [hi]
    simpa [hi] using congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L g) H

theorem wienerVertical_mul (f g : BidiskWiener) :
    wienerVertical (wienerMul f g)=wienerMul (wienerVertical f) (wienerVertical g) := by
  have H : wienerVertical.comp (wienerMul f)=(wienerMul (wienerVertical f)).comp wienerVertical := by
    apply coefficientSeries_ext
    intro i
    simp only [ContinuousLinearMap.comp_apply,wienerVertical_monomial]
    rw [wienerMul_comm f,wienerMul_monomial,wienerVertical_shift]
    split_ifs
    · rw [wienerMul_comm,wienerMul_monomial]
    · simp
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L g) H

theorem wienerVertical_retract (f : BidiskWiener) : wienerVertical (wienerVertical f)=wienerVertical f := by
  have H : wienerVertical.comp wienerVertical=wienerVertical := by
    apply coefficientSeries_ext
    intro i
    by_cases h : i.1=0 <;> simp [h]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) H


theorem wienerVertical_homogeneous (k : ℕ) (p : ℝ[X]) :
    wienerVertical (homogeneousWiener k p) = p.coeff 0 • seriesMonomial (0,k) := by
  rw [homogeneousWiener_sum,map_sum]
  by_cases hk : 0 ∈ p.support
  · rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · exact fun h ↦ (h hk).elim
  · rw [notMem_support_iff.mp hk,zero_smul]
    apply sum_eq_zero
    intro i hi
    have hn : i ≠ 0 := fun he ↦ hk (he ▸ hi)
    simp [hn]

def wienerAxis (e : Bool) := if e then wienerLine else wienerVertical
def onWienerAxis (e : Bool) (i : ℕ × ℕ) : Prop := if e then i.2=0 else i.1=0
instance (e : Bool) (i : ℕ × ℕ) : Decidable (onWienerAxis e i) := by unfold onWienerAxis; split <;> infer_instance

theorem wienerAxis_norm (e : Bool) : ‖wienerAxis e‖ ≤ 1 := by cases e <;> first | exact wienerLine_norm | exact wienerVertical_norm

theorem wienerAxis_monomial (e : Bool) (i : ℕ × ℕ) :
    wienerAxis e (seriesMonomial i) = if onWienerAxis e i then seriesMonomial i else 0 := by
  cases e <;> simp [onWienerAxis,wienerAxis]

theorem wienerAxis_shift (e : Bool) (i : ℕ × ℕ) (g : BidiskWiener) :
    wienerAxis e (wienerShift i g) = if onWienerAxis e i then wienerShift i (wienerAxis e g) else 0 := by
  cases e <;> simp [onWienerAxis,wienerAxis,wienerLine_shift,wienerVertical_shift]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
