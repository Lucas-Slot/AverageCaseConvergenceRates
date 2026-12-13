import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HomogeneousWiener

/-! Termwise extension of homogeneous quintic division to all absolutely
summable bidisk series. The low component is the degree-four projection. -/

noncomputable section

open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wienerMul_shift (f : BidiskWiener) (i : ℕ × ℕ) (g : BidiskWiener) :
    wienerMul f (wienerShift i g) = wienerShift i (wienerMul f g) := by
  have H : (wienerMul f).comp (wienerShift i) = (wienerShift i).comp (wienerMul f) := by
    apply coefficientSeries_ext
    intro k
    simp only [ContinuousLinearMap.comp_apply,wienerShift_monomial]
    rw [wienerMul_comm f (seriesMonomial (i+k)),wienerMul_comm f (seriesMonomial k)]
    simp only [wienerMul_monomial]
    exact (congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) (wienerShift_comp i k)).symm
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L g) H

def wienerLowColumn (v : ℕ × ℕ) : BidiskWiener :=
  if v.1+v.2 ≤ 4 then seriesMonomial v else 0

def wienerLow : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift wienerLowColumn 1 (fun i ↦ by
    unfold wienerLowColumn
    split_ifs <;> simp)

theorem wienerLow_norm : ‖wienerLow‖ ≤ 1 := coefficientSeriesLift_norm _ zero_le_one _

private def quinticIndex (v : ℕ × ℕ) : Fin 6 := ⟨min v.1 5,by omega⟩
private def quinticRemainder (v : ℕ × ℕ) : ℕ × ℕ := (v.1-(quinticIndex v).val,v.2-(5-(quinticIndex v).val))

private theorem quintic_degree_split (v : ℕ × ℕ) (hv : 5 ≤ v.1+v.2) :
    quinticRemainder v + ((quinticIndex v).val,5-(quinticIndex v).val) = v := by
  apply Prod.ext <;> simp [quinticRemainder,quinticIndex] <;> omega

private def gradientColumn (u : Fin 6 → BidiskWiener) (v : ℕ × ℕ) : BidiskWiener :=
  if v.1+v.2 ≤ 4 then 0 else wienerShift (quinticRemainder v) (u (quinticIndex v))

private theorem gradientColumn_bound (u : Fin 6 → BidiskWiener) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ i, ‖u i‖ ≤ C) (v : ℕ × ℕ) : ‖gradientColumn u v‖ ≤ C := by
  unfold gradientColumn
  split_ifs
  · simpa using hC
  · exact ((wienerShift _).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (wienerShift_norm _)).trans (hu _))

theorem wiener_gradient_division {g₁ g₂ : BidiskWiener} (u v : Fin 6 → BidiskWiener) {C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ i, ‖u i‖ ≤ C) (hv : ∀ i, ‖v i‖ ≤ C)
    (hcol : ∀ i, wienerMul g₁ (u i)+wienerMul g₂ (v i)=seriesMonomial (i.val,5-i.val)) :
    ∃ U V : BidiskWiener →L[ℝ] BidiskWiener, ‖U‖ ≤ C ∧ ‖V‖ ≤ C ∧
      ∀ F, wienerMul g₁ (U F)+wienerMul g₂ (V F)+wienerLow F=F := by
  let U := coefficientSeriesLift (gradientColumn u) C (gradientColumn_bound u hC hu)
  let V := coefficientSeriesLift (gradientColumn v) C (gradientColumn_bound v hC hv)
  have he : (wienerMul g₁).comp U + (wienerMul g₂).comp V + wienerLow =
      ContinuousLinearMap.id ℝ BidiskWiener := by
    apply coefficientSeries_ext
    intro i
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,U,V,wienerLow,coefficientSeriesLift_monomial]
    by_cases h : i.1+i.2 ≤ 4
    · simp [wienerLowColumn,gradientColumn,h]
    · simp only [wienerLowColumn,gradientColumn,if_neg h,add_zero,wienerMul_shift]
      rw [← map_add,hcol,wienerShift_monomial,quintic_degree_split i (by omega)]
  exact ⟨U,V,coefficientSeriesLift_norm _ hC _,coefficientSeriesLift_norm _ hC _,
    fun F ↦ congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L F) he⟩

/-- Termwise division with an additional angular generator. The column
bounds of the gradient and angular preimages are retained separately. -/
theorem wiener_three_generator_division (a b g : BidiskWiener) (u v w : Fin 6 → BidiskWiener)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hu : ∀ i, ‖u i‖ ≤ C) (hv : ∀ i, ‖v i‖ ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ D) (hcol : ∀ i, wienerMul a (u i)+wienerMul b (v i)+wienerMul g (w i)=
      seriesMonomial (i.val,5-i.val)) :
    ∃ U V W : BidiskWiener →L[ℝ] BidiskWiener, ‖U‖ ≤ C ∧ ‖V‖ ≤ C ∧ ‖W‖ ≤ D ∧
      ∀ F, wienerMul a (U F)+wienerMul b (V F)+wienerMul g (W F)+wienerLow F=F := by
  let U := coefficientSeriesLift (gradientColumn u) C (gradientColumn_bound u hC hu)
  let V := coefficientSeriesLift (gradientColumn v) C (gradientColumn_bound v hC hv)
  let W := coefficientSeriesLift (gradientColumn w) D (gradientColumn_bound w hD hw)
  have he : (wienerMul a).comp U+(wienerMul b).comp V+(wienerMul g).comp W+wienerLow =
      ContinuousLinearMap.id ℝ BidiskWiener := by
    apply coefficientSeries_ext
    intro i
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      U,V,W,wienerLow,coefficientSeriesLift_monomial]
    by_cases h : i.1+i.2 ≤ 4
    · simp [wienerLowColumn,gradientColumn,h]
    · simp only [wienerLowColumn,gradientColumn,if_neg h,add_zero,wienerMul_shift]
      rw [←map_add,←map_add,hcol,wienerShift_monomial,quintic_degree_split i (by omega)]
  exact ⟨U,V,W,coefficientSeriesLift_norm _ hC _,coefficientSeriesLift_norm _ hC _,coefficientSeriesLift_norm _ hD _,
    fun F ↦ congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L F) he⟩

theorem squarefree_wiener_division (q : ℝ[X]) (hq : q.natDegree = 4) (hs : Squarefree q) :
    ∃ (C : ℝ) (U V : BidiskWiener →L[ℝ] BidiskWiener), 0 < C ∧ ‖U‖ ≤ C ∧ ‖V‖ ≤ C ∧
      ∀ F, wienerMul (homogeneousWiener 3 q.derivative) (U F) +
        wienerMul (homogeneousWiener 3 (transverseQuarticDerivative q)) (V F) + wienerLow F = F := by
  obtain ⟨u,v,h⟩ := squarefree_wiener_columns q hq hs
  let C := 1+∑ i, (‖u i‖+‖v i‖)
  have hC : 0 < C := by dsimp [C]; positivity
  have hb (i : Fin 6) : ‖u i‖+‖v i‖ ≤ C := by
    apply (single_le_sum (s := univ) (f := fun i ↦ ‖u i‖+‖v i‖) (by intros; positivity) (mem_univ i)).trans
    dsimp [C]; linarith
  obtain ⟨U,V,hU,hV,H⟩ := wiener_gradient_division u v hC.le (fun i ↦ (le_add_of_nonneg_right
    (norm_nonneg _)).trans (hb i)) (fun i ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hb i)) h
  exact ⟨C,U,V,hC,hU,hV,H⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
