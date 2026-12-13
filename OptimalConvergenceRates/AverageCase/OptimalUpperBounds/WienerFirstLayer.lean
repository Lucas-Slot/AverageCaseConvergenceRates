import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerThinDisks
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DirectionalWienerDivision

/-! The first transverse coefficient of a product, including the transverse
monomial. This projection has norm one and commutes with the low-degree cutoff. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def firstLayer (e : Bool) : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i ↦ if normalDegree e i=1 then seriesMonomial i else 0) 1
    (fun i ↦ by split_ifs <;> simp)

theorem firstLayer_norm (e : Bool) : ‖firstLayer e‖ ≤ 1 := coefficientSeriesLift_norm _ zero_le_one _

@[simp] theorem firstLayer_monomial (e : Bool) (i : ℕ × ℕ) :
    firstLayer e (seriesMonomial i)=if normalDegree e i=1 then seriesMonomial i else 0 :=
  coefficientSeriesLift_monomial ..

theorem firstLayer_thin (e : Bool) (r : DiskCompression) (F : BidiskWiener) :
    firstLayer e (wienerThin e r F)=(r:ℝ) • firstLayer e F := by
  have H : (firstLayer e).comp (wienerThin e r)=(r:ℝ) • firstLayer e := by
    apply coefficientSeries_ext
    intro i
    by_cases h : normalDegree e i=1 <;> simp [h]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L F) H

theorem firstLayer_bound (e : Bool) (r : DiskCompression) (F : BidiskWiener) :
    (r:ℝ)*‖firstLayer e F‖ ≤ ‖wienerThin e r F‖ := by
  rw [← Real.norm_of_nonneg r.property.1,← norm_smul,← firstLayer_thin]
  exact ((firstLayer e).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (firstLayer_norm e))

theorem firstLayer_shift (e : Bool) (i : ℕ × ℕ) (F : BidiskWiener) :
    firstLayer e (wienerShift i F)=
      (if normalDegree e i=1 then wienerShift i (wienerAxis e F) else 0)+
      (if normalDegree e i=0 then wienerShift i (firstLayer e F) else 0) := by
  have H : (firstLayer e).comp (wienerShift i)=
      (if normalDegree e i=1 then (wienerShift i).comp (wienerAxis e) else 0)+
      (if normalDegree e i=0 then (wienerShift i).comp (firstLayer e) else 0) := by
    apply coefficientSeries_ext
    intro j
    have hh : normalDegree e (i+j)=1 ↔
        (normalDegree e i=1 ∧ normalDegree e j=0) ∨ (normalDegree e i=0 ∧ normalDegree e j=1) := by
      rw [normalDegree_add]; omega
    by_cases hi₁ : normalDegree e i=1 <;> by_cases hi₀ : normalDegree e i=0 <;>
      by_cases hj₁ : normalDegree e j=1 <;> by_cases hj₀ : normalDegree e j=0 <;>
      simp [hh,hi₁,hi₀,hj₁,hj₀,wienerAxis_monomial,← normalDegree_eq_zero] <;> omega
  have h := congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L F) H
  split_ifs at h ⊢ <;> exact h

theorem firstLayer_mul (e : Bool) (F G : BidiskWiener) :
    firstLayer e (wienerMul F G)=wienerMul (wienerAxis e F) (firstLayer e G)+
      wienerMul (firstLayer e F) (wienerAxis e G) := by
  have H : (firstLayer e).comp (wienerMul F)=
      (wienerMul (wienerAxis e F)).comp (firstLayer e)+(wienerMul (firstLayer e F)).comp (wienerAxis e) := by
    apply coefficientSeries_ext
    intro i
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,firstLayer_monomial,wienerAxis_monomial,
      ← normalDegree_eq_zero]
    rw [wienerMul_comm F,wienerMul_monomial,firstLayer_shift]
    split_ifs <;> simp [wienerMul_comm _ (seriesMonomial i),wienerMul_monomial]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L G) H

theorem wienerShift_isometry (i : ℕ × ℕ) (F : BidiskWiener) : ‖wienerShift i F‖=‖F‖ := by
  let L := coefficientSeriesLift (fun j : ℕ × ℕ ↦ seriesMonomial (j.1-i.1,j.2-i.2)) 1 (fun _ ↦ by simp)
  have he : L.comp (wienerShift i)=ContinuousLinearMap.id ℝ _ := by
    apply coefficientSeries_ext
    intro j
    simp [L]
  apply le_antisymm (wienerShift_le ..)
  have H := congrArg (fun T : BidiskWiener →L[ℝ] BidiskWiener ↦ T F) he
  change L (wienerShift i F)=F at H
  rw [← H] at ⊢
  calc _ ≤ 1*‖wienerShift i F‖ := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right
         (coefficientSeriesLift_norm _ zero_le_one _) (norm_nonneg _))
       _ = _ := by rw [one_mul,H]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
