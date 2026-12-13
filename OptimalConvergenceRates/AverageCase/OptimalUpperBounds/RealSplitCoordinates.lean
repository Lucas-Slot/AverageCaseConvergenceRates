import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSliceDerivatives
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReductionPath

/-! Real physical split coordinates, ordered with the eliminated axis first
for use with the stationary graph derivative identities. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def packHardFirst (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun p := Fin.lastCases p.1 p.2
  invFun z := (z (Fin.last n),fun i ↦ z i.castSucc)
  left_inv p := by apply Prod.ext <;> simp
  right_inv z := by funext i; exact Fin.lastCases (by simp) (fun k ↦ by simp) i
  map_add' p q := by funext i; exact Fin.lastCases (by simp) (fun k ↦ by simp) i
  map_smul' c p := by funext i; exact Fin.lastCases (by simp) (fun k ↦ by simp) i

def realSplitChart {n : ℕ} (Q : RealRotation (n+1)) :
    (ℝ × (Fin n → ℝ)) →L[ℝ] (Fin (n+1) → ℝ) :=
  splitFrameScale n • ((packHardFirst n).trans (realRotationFrame Q)).toContinuousLinearEquiv.toContinuousLinearMap

theorem realSplitChart_complex {n : ℕ} (Q : RealRotation (n+1)) (t : ℝ) (x : Fin n → ℝ) :
    rotatedSplitChart Q (realSlice x,(t:ℂ)) = realSlice (realSplitChart Q (t,x)) := by
  have he : packLast n (realSlice x,(t:ℂ)) = realSlice (packHardFirst n (t,x)) := by
    funext j
    exact Fin.lastCases (by simp [packLast,realSlice,packHardFirst])
      (fun i ↦ by simp [packLast,realSlice,packHardFirst]) j
  change (splitFrameScale n:ℂ) • complexRotation Q (packLast n (realSlice x,(t:ℂ))) = _
  rw [he,show complexRotation Q (realSlice (packHardFirst n (t,x))) =
    realSlice (realRotationFrame Q (packHardFirst n (t,x))) from complexRotation_real ..]
  funext i
  change (splitFrameScale n:ℂ)*_ = ((splitFrameScale n * realRotationFrame Q (packHardFirst n (t,x)) i:ℝ):ℂ)
  push_cast
  rfl

theorem realSplitChart_norm {n : ℕ} (Q : RealRotation (n+1)) (p : ℝ × (Fin n → ℝ)) :
    ‖realSplitChart Q p‖ ≤ ‖p‖/8 := by
  obtain ⟨t,x⟩ := p
  rw [← norm_realSlice_eq,← realSplitChart_complex]
  have H := rotatedSplitChart_bound Q (realSlice x,(t:ℂ))
  simpa only [Prod.norm_def,norm_realSlice_eq,Complex.norm_real,max_comm] using H

def realChartValue {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℝ) := (f (realSlice z)).re

theorem analytic_realChartValue {n : ℕ} {f : (Fin n → ℂ) → ℂ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℂ f (realSlice x)) : AnalyticAt ℝ (realChartValue f) x := by
  have h : AnalyticAt ℝ f (realSliceMap n x) := hf.restrictScalars
  exact reCLM.analyticAt _ |>.comp (h.comp ((realSliceMap n).analyticAt x))

def linkGraph {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n} (l : ReductionLink P T) (y : Fin n → ℝ) :=
  l.S*(l.reduction.graph (realSlice (l.S⁻¹ • y))).re

theorem linkGraph_control {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x : Fin n → ℝ} (hx : ‖x‖ < l.S*l.ρ) :
    AnalyticAt ℝ (linkGraph l) x ∧ ‖linkGraph l x‖ ≤ l.S*(3*l.R/16) ∧
    ((linkGraph l x/l.S : ℝ):ℂ) = l.reduction.graph (realSlice (l.S⁻¹ • x)) := by
  have hS := P.threshold_pos.trans_le l.threshold_le
  have hz : realSlice (l.S⁻¹ • x) ∈ ball 0 l.ρ := by
    rw [mem_ball_zero_iff,norm_realSlice_eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
    calc _ < l.S⁻¹*(l.S*l.ρ) := mul_lt_mul_of_pos_left hx (inv_pos.mpr hS)
         _ = _ := by field_simp
  have H := l.reduction.spec _ hz
  have hreal := H.2.2.2.1 ⟨l.S⁻¹ • x,rfl⟩
  have hga := analytic_realChartValue H.2.2.1
  refine ⟨analyticAt_const.mul (hga.comp (f := fun x : Fin n → ℝ ↦ l.S⁻¹ • x) (by fun_prop)),?_,?_⟩
  · rw [linkGraph,norm_mul,Real.norm_of_nonneg hS.le]
    exact mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans H.1) hS.le
  · rw [linkGraph,mul_div_cancel_left₀ _ hS.ne']
    exact (Complex.ext (by simp) (by simp [hreal]))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
