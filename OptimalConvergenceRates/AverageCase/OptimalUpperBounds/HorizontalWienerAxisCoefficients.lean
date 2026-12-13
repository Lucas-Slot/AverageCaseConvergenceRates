import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCubicFactorData
import Mathlib.Analysis.Analytic.Uniqueness

/-! The horizontal Taylor coefficients of a Wiener factor and their finite
convolutions. Values on the real axis determine its entire axis projection. -/

noncomputable section

open Set Metric Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

def wienerCoefficient (i : ℕ × ℕ) : BidiskWiener →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun F ↦ F i
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl } 1 (fun F ↦ by
      change ‖F i‖ ≤ 1*‖F‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (1:ENNReal) ≠ 0) F i)

@[simp] theorem wienerCoefficient_apply (i : ℕ × ℕ) (F : BidiskWiener) : wienerCoefficient i F = F i := rfl

private theorem coefficient_single (i j : ℕ × ℕ) : wienerCoefficient i (seriesMonomial j) =
    if i=j then 1 else 0 := by
  classical
  simp [seriesMonomial,lp.coeFn_single,Pi.single_apply,eq_comm]

private theorem monomial_value (i j : ℕ × ℕ) : (seriesMonomial j : BidiskWiener) i =
    if i=j then 1 else 0 := coefficient_single i j

theorem rowValue_zero (W : BidiskWiener) (k : ℕ) : rowValue W k 0 = (W (k,0):ℂ) := by
  let e := wienerCharacter ((0:ℂ),(0:ℂ)) (by simp)
  have he (m : ℕ × ℕ) : e (seriesMonomial m) = bidiskMonomial m (0,0) := coefficientSeriesLift_monomial ..
  have H : e.comp (wienerRow k) = Complex.ofRealCLM.comp (wienerCoefficient (k,0)) := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    by_cases hk : i=k
    · subst k
      by_cases hj : j=0
      · subst j
        simp [he,bidiskMonomial,coefficient_single,monomial_value]
      · simp [he,bidiskMonomial,hj,Ne.symm hj,coefficient_single,monomial_value]
    · simp [hk,Ne.symm hk,coefficient_single,monomial_value]
  exact congrArg (fun L : BidiskWiener →L[ℝ] ℂ ↦ L W) H

private def axisLine : ℂ →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.id ℂ ℂ).prod 0

private theorem axisSeries_coeff (W : BidiskWiener) (k : ℕ) :
    ((wienerPowerSeries W).compContinuousLinearMap axisLine).coeff k = (W (k,0):ℂ) := by
  classical
  change wienerPowerSeries W k (fun _ ↦ ((1:ℂ),(0:ℂ))) = _
  rw [wienerPowerSeries,ContinuousMultilinearMap.sum_apply]
  let a : (Finset.antidiagonal k : Finset (ℕ × ℕ)) := ⟨(k,0),Finset.mem_antidiagonal.mpr (by simp)⟩
  rw [Finset.sum_eq_single a]
  · simp [ContinuousMultilinearMap.smul_apply,(wienerTermML_spec a (1,0)).2,bidiskMonomial,a]
  · rintro ⟨⟨i,j⟩,hij⟩ _ hn
    have hj : j ≠ 0 := by
      rintro rfl
      have hi : i=k := by simpa using Finset.mem_antidiagonal.mp hij
      subst i
      exact hn rfl
    simp [ContinuousMultilinearMap.smul_apply,(wienerTermML_spec _ (1,0)).2,bidiskMonomial,hj]
  · simp

private theorem axisSeries_at (W : BidiskWiener) :
    HasFPowerSeriesAt (fun x : ℂ ↦ wienerEval W (x,0))
      ((wienerPowerSeries W).compContinuousLinearMap axisLine) 0 :=
  (show HasFPowerSeriesAt (wienerEval W) _ (axisLine 0) by
    simpa only [map_zero] using (wienerEval_powerSeries W).hasFPowerSeriesAt).compContinuousLinearMap

theorem axis_coefficient_eq_of_real {F G : BidiskWiener}
    (h : ∀ x : ℝ, ‖x‖ < 1 → wienerEval F (x,0)=wienerEval G (x,0)) (k : ℕ) :
    F (k,0) = G (k,0) := by
  have ha (V : BidiskWiener) : AnalyticOnNhd ℂ (fun x : ℂ ↦ wienerEval V (x,0)) (ball 0 1) :=
    fun x hx ↦ (wienerEval_analytic V (x,0) (mem_ball_zero_iff.mpr (max_lt
      (mem_ball_zero_iff.mp hx) (by simp)))).comp (f:=fun t : ℂ ↦ (t,0)) (by fun_prop)
  have he := eqOn_disk_of_real zero_lt_one (ha F) (ha G) h
  have H := (axisSeries_at F).eq_formalMultilinearSeries_of_eventually (axisSeries_at G)
    (Filter.eventually_of_mem (ball_mem_nhds 0 zero_lt_one) fun _ hx ↦ he hx)
  exact Complex.ofReal_injective (by rw [← axisSeries_coeff F k,← axisSeries_coeff G k,H])

theorem axis_projection_coefficient (W : BidiskWiener) (i : ℕ × ℕ) :
    (wienerAxis true W) i = if i.2=0 then W i else 0 := by
  classical
  have H : (wienerCoefficient i).comp (wienerAxis true) =
      if i.2=0 then wienerCoefficient i else 0 := by
    apply coefficientSeries_ext
    intro j
    by_cases hi : i.2=0 <;> by_cases hj : j.2=0 <;> by_cases hij : i=j <;>
      simp_all [ContinuousLinearMap.comp_apply,wienerAxis_monomial,onWienerAxis,coefficient_single,monomial_value]
  have h := congrArg (fun L : BidiskWiener →L[ℝ] ℝ ↦ L W) H
  split_ifs at h ⊢ <;> exact h

theorem axis_projection_eq_of_real {F G : BidiskWiener}
    (h : ∀ x : ℝ, ‖x‖ < 1 → wienerEval F (x,0)=wienerEval G (x,0)) :
    wienerAxis true F=wienerAxis true G := by
  ext ⟨i,j⟩
  simp only [axis_projection_coefficient]
  by_cases hj : j=0
  · subst j
    simpa using axis_coefficient_eq_of_real h i
  · simp [hj]

theorem shift_coefficient (v w : ℕ × ℕ) (F : BidiskWiener) :
    (wienerShift v F) w = if v ≤ w then F (w-v) else 0 := by
  classical
  have H : (wienerCoefficient w).comp (wienerShift v) =
      if v ≤ w then wienerCoefficient (w-v) else 0 := by
    apply coefficientSeries_ext
    intro j
    by_cases hv : v ≤ w
    · have he : w=v+j ↔ w-v=j := by
        obtain ⟨v₁,v₂⟩ := v
        obtain ⟨w₁,w₂⟩ := w
        obtain ⟨j₁,j₂⟩ := j
        simp only [Prod.le_def,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.mk.injEq] at hv ⊢
        omega
      simp only [ContinuousLinearMap.comp_apply,wienerShift_monomial,if_pos hv,coefficient_single,he]
    · have hne : w ≠ v+j := fun h ↦ hv (h ▸ ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩)
      simp [hv,ContinuousLinearMap.comp_apply,wienerShift_monomial,coefficient_single,hne,monomial_value]
  have h := congrArg (fun L : BidiskWiener →L[ℝ] ℝ ↦ L F) H
  split_ifs at h ⊢ <;> exact h

/-- Only the horizontal coefficients of the two factors enter the horizontal
coefficients of their product. -/
theorem axis_product_coefficient (F G : BidiskWiener) (k : ℕ) :
    (wienerMul F G) (k,0) = ∑ n ∈ Finset.range (k+1), F (n,0)*G (k-n,0) := by
  classical
  have H : (wienerCoefficient (k,0)).comp (wienerMul.flip G) =
      ∑ n ∈ Finset.range (k+1), G (k-n,0) • wienerCoefficient (n,0) := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,wienerMul_monomial,
      wienerCoefficient_apply,shift_coefficient,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,coefficient_single,monomial_value,smul_eq_mul,Prod.mk.injEq]
    by_cases hj : j=0
    · subst j
      by_cases hi : i ≤ k
      · rw [Finset.sum_eq_single i]
        · simp [Prod.le_def,hi,Prod.mk_sub_mk]
        · intro n _ hn
          simp [hn]
        · simp [Finset.mem_range,hi]
      · simp only [Prod.le_def,Nat.zero_le,and_true,hi,if_false]
        symm
        apply Finset.sum_eq_zero
        intro n hn
        have hni : n≠i := by have := Finset.mem_range.mp hn; omega
        simp [hni]
    · simp [Prod.le_def,hj,Ne.symm hj]
  have h := congrArg (fun L : BidiskWiener →L[ℝ] ℝ ↦ L F) H
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,wienerCoefficient_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_comm] using h

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
