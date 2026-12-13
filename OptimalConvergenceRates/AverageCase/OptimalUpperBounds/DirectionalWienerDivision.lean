import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerLineProjection

/-! Termwise extension of constrained quintic division. Only pure powers
pay the expensive part of the pure-quintic column. Its transverse
component vanishes identically upon restriction to the distinguished line. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def lineQuinticIndex (v : ℕ × ℕ) : Fin 6 :=
  ⟨min v.1 (if v.2=0 then 5 else 4),by split_ifs <;> omega⟩

def lineQuinticShift (v : ℕ × ℕ) : ℕ × ℕ :=
  (v.1-(lineQuinticIndex v).val,v.2-(5-(lineQuinticIndex v).val))

theorem lineQuintic_split (v : ℕ × ℕ) (hv : 5 ≤ v.1+v.2) :
    lineQuinticShift v + ((lineQuinticIndex v).val,5-(lineQuinticIndex v).val) = v := by
  apply Prod.ext <;> dsimp [lineQuinticShift,lineQuinticIndex] <;> split_ifs <;> omega

def lineMixedColumn (u : Fin 6 → BidiskWiener) (v : ℕ × ℕ) :=
  if v.1+v.2 ≤ 4 then 0 else wienerShift (lineQuinticShift v) (u (lineQuinticIndex v))

theorem wienerShift_le (j : ℕ × ℕ) (f : BidiskWiener) : ‖wienerShift j f‖ ≤ ‖f‖ :=
  ((wienerShift j).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (wienerShift_norm _))

def lineMixedLift (u : Fin 6 → BidiskWiener) {D : ℝ} (hD : 0 ≤ D) (hu : ∀ i, ‖u i‖ ≤ D) :=
  coefficientSeriesLift (lineMixedColumn u) D (fun v ↦ by
    unfold lineMixedColumn
    split_ifs
    · simpa using hD
    · exact (wienerShift_le ..).trans (hu _))

private def expensiveColumn (p : BidiskWiener) (v : ℕ × ℕ) :=
  if v.2=0 ∧ 5 ≤ v.1 then wienerShift (lineQuinticShift v) p else 0

private def expensiveLift (p : BidiskWiener) {D : ℝ} (hD : 0 ≤ D) (hp : ‖p‖ ≤ D) :=
  coefficientSeriesLift (expensiveColumn p) D (fun v ↦ by
    unfold expensiveColumn
    split_ifs
    · exact (wienerShift_le ..).trans hp
    · simpa using hD)

theorem directional_wiener_division (g₁ g₂ : BidiskWiener) (u v : Fin 6 → BidiskWiener) (p q : BidiskWiener)
    {t D : ℝ} (ht : 0 ≤ t) (hD : 0 ≤ D) (hu : ∀ i, ‖u i‖ ≤ D) (hv : ∀ i, ‖v i‖ ≤ D)
    (hp : ‖p‖ ≤ D) (hq : ‖q‖ ≤ D) (hq₀ : wienerLine q=0)
    (hcol : ∀ i, wienerMul g₁ (u i+(if i.val=5 then t • p else 0)) +
      wienerMul g₂ (v i+(if i.val=5 then t • q else 0)) = seriesMonomial (i.val,5-i.val)) :
    ∃ U V : BidiskWiener →L[ℝ] BidiskWiener, ∀ F,
      wienerMul g₁ (U F)+wienerMul g₂ (V F)+wienerLow F=F ∧
      ‖U F‖ ≤ D*(‖F‖+t*‖wienerLine F‖) ∧ ‖V F‖ ≤ D*(‖F‖+t*‖wienerLine F‖) ∧
      ‖wienerLine (V F)‖ ≤ D*‖F‖ := by
  let L (w : Fin 6 → BidiskWiener) (s : BidiskWiener) (hw : ∀ i, ‖w i‖ ≤ D) (hs : ‖s‖ ≤ D) :=
    lineMixedLift w hD hw + t • ((expensiveLift s hD hs).comp wienerLine)
  have hL (w s hw hs) (F : BidiskWiener) : ‖L w s hw hs F‖ ≤ D*(‖F‖+t*‖wienerLine F‖) := by
    let A := lineMixedLift w hD hw
    let B := expensiveLift s hD hs
    have hA : ‖A‖ ≤ D := coefficientSeriesLift_norm _ hD _
    have hB : ‖B‖ ≤ D := coefficientSeriesLift_norm _ hD _
    change ‖A F+t • B (wienerLine F)‖ ≤ _
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_of_nonneg ht]
    have h₁ := (A.le_opNorm F).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have h₂ := (B.le_opNorm (wienerLine F)).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ ht]
  have hline : wienerLine.comp (expensiveLift q hD hq)=0 := by
    apply coefficientSeries_ext
    intro i
    simp only [ContinuousLinearMap.comp_apply,expensiveLift,coefficientSeriesLift_monomial,expensiveColumn]
    split_ifs
    · simp [wienerLine_shift,hq₀]
    · simp
  have H : (wienerMul g₁).comp (L u p hu hp)+(wienerMul g₂).comp (L v q hv hq)+wienerLow =
      ContinuousLinearMap.id ℝ BidiskWiener := by
    apply coefficientSeries_ext
    intro i
    simp only [L,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,lineMixedLift,coefficientSeriesLift_monomial,wienerLine_monomial,
      wienerLow,lineMixedColumn,wienerLowColumn]
    by_cases h : i.1+i.2 ≤ 4
    · have hsmall : i.1 ≤ 4 := by omega
      by_cases hy : i.2=0 <;> simp [h,hsmall,hy,expensiveLift,expensiveColumn,show ¬ (5 ≤ i.1) by omega]
    · have hsum : 5 ≤ i.1+i.2 := by omega
      simp only [if_neg h,add_zero]
      by_cases hy : i.2=0
      · have hx : 5 ≤ i.1 := by omega
        have hj : (lineQuinticIndex i).val = 5 := by simp [lineQuinticIndex,hy,min_eq_right hx]
        simp only [if_pos hy,expensiveLift,coefficientSeriesLift_monomial,expensiveColumn,hy,hx,and_self,if_true]
        rw [← map_smul,← map_add,← map_smul,← map_add,wienerMul_shift,wienerMul_shift,← map_add]
        have hh := hcol (lineQuinticIndex i)
        simp only [if_pos hj] at hh
        rw [hh,wienerShift_monomial,lineQuintic_split i hsum]
      · have hj : (lineQuinticIndex i).val ≠ 5 := by simp [lineQuinticIndex,hy]; omega
        simp only [if_neg hy,map_zero,smul_zero,add_zero,wienerMul_shift,← map_add]
        have hh := hcol (lineQuinticIndex i)
        simp only [if_neg hj,add_zero] at hh
        rw [hh,wienerShift_monomial,lineQuintic_split i hsum]
  refine ⟨L u p hu hp,L v q hv hq,fun F ↦ ⟨congrArg (fun T : BidiskWiener →L[ℝ] BidiskWiener ↦ T F) H,
    hL ..,hL ..,?_⟩⟩
  have he := congrArg (fun T : BidiskWiener →L[ℝ] BidiskWiener ↦ T (wienerLine F)) hline
  change wienerLine (expensiveLift q hD hq (wienerLine F))=0 at he
  simp only [L,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    map_add,map_smul,he,smul_zero,add_zero]
  apply (wienerLine.le_opNorm _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) wienerLine_norm).trans
  exact ((lineMixedLift v hD hv).le_opNorm F).trans (mul_le_mul_of_nonneg_right
    (coefficientSeriesLift_norm _ hD _) (norm_nonneg _))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
