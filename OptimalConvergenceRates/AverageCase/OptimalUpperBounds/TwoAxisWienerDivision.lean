import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AxisQuinticLift

/-! Division of the full bidisk series by a gradient with two distinguished
pure columns. The transverse bounds keep the true line coefficients. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def twoAxisColumn (w : Fin 6 → BidiskWiener) (s : Bool → BidiskWiener) (a b : ℝ) (i : Fin 6) :=
  w i+(if i.val=5 then a • s true else if i.val=0 then b • s false else 0)

theorem twoAxisLift_monomial (w : Fin 6 → BidiskWiener) (s : Bool → BidiskWiener) (a b : ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hw : ∀ i, ‖w i‖ ≤ D) (i : ℕ × ℕ) :
    twoAxisLift w s a b hD hw (seriesMonomial i) = if i.1+i.2 ≤ 4 then 0 else
      wienerShift (lineQuinticShift i) (twoAxisColumn w s a b (lineQuinticIndex i)) := by
  simp only [twoAxisLift,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    lineMixedLift,coefficientSeriesLift_monomial,lineMixedColumn,wienerAxis_monomial]
  by_cases h : i.1+i.2 ≤ 4
  · have hh : ¬5 ≤ i.1+i.2 := by omega
    have hz (e : Bool) : axisQuinticLift e (s e) (if onWienerAxis e i then seriesMonomial i else 0)=0 := by
      split_ifs
      · simp only [axisQuinticLift,coefficientSeriesLift_monomial,axisQuinticColumn,hh,and_false,ite_false]
      · exact map_zero _
    simp only [if_pos h,hz,smul_zero,add_zero]
  · have hh : 5 ≤ i.1+i.2 := by omega
    have H (e : Bool) : axisQuinticLift e (s e)
        (if onWienerAxis e i then seriesMonomial i else 0)=
        if onWienerAxis e i then wienerShift (lineQuinticShift i) (s e) else 0 := by
      by_cases he : onWienerAxis e i <;> simp [he,axisQuinticLift,axisQuinticColumn,hh]
    simp only [if_neg h,H,twoAxisColumn,map_add]
    by_cases hy : i.2=0
    · have hx : i.1 ≠ 0 := by omega
      have hj : (lineQuinticIndex i).val = 5 := by simp [lineQuinticIndex,hy,min_eq_right (by omega : 5 ≤ i.1)]
      simp [onWienerAxis,hy,hx,hj]
    · have hj : (lineQuinticIndex i).val ≠ 5 := by simp [lineQuinticIndex,hy]; omega
      by_cases hx : i.1=0
      · have hk : (lineQuinticIndex i).val=0 := by simp [lineQuinticIndex,hx]
        simp [onWienerAxis,hy,hx,hk]
      · have hk : (lineQuinticIndex i).val ≠ 0 := by simp [lineQuinticIndex,hy]; omega
        simp [onWienerAxis,hy,hx,hk,hj]

theorem twoAxisLift_divides (g₁ g₂ : BidiskWiener) (u v : Fin 6 → BidiskWiener)
    (s t : Bool → BidiskWiener) (a b : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hu : ∀ i, ‖u i‖ ≤ D) (hv : ∀ i, ‖v i‖ ≤ D)
    (hc : ∀ i, wienerMul g₁ (twoAxisColumn u s a b i)+wienerMul g₂ (twoAxisColumn v t a b i)=
      seriesMonomial (i.val,5-i.val)) (F : BidiskWiener) :
    wienerMul g₁ (twoAxisLift u s a b hD hu F)+wienerMul g₂ (twoAxisLift v t a b hD hv F)+wienerLow F=F := by
  have H : (wienerMul g₁).comp (twoAxisLift u s a b hD hu)+
      (wienerMul g₂).comp (twoAxisLift v t a b hD hv)+wienerLow=ContinuousLinearMap.id ℝ _ := by
    apply coefficientSeries_ext
    intro i
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      twoAxisLift_monomial,wienerLow,coefficientSeriesLift_monomial,wienerLowColumn]
    by_cases h : i.1+i.2 ≤ 4
    · simp [h]
    · simp only [if_neg h,add_zero,wienerMul_shift,← map_add,hc,wienerShift_monomial,
        lineQuintic_split i (by omega : 5 ≤ i.1+i.2)]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L F) H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
