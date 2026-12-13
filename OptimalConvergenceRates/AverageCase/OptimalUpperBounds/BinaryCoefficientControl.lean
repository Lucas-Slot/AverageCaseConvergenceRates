import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryTaylorRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReductionPath
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticLineBounds

/-! Uniform coefficient bounds for the actual planar stopping jets, on
both the protected radius and the finer stopping scale. -/

noncomputable section
open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Analytic Taylor data on a positive parent radius, including the enlarged
radius in the units of a vertex frame. -/
structure TaylorParent (n : ℕ) where
  f : (Fin n → ℂ) → ℂ
  L : NNReal
  K : ℝ
  radius_pos : 0 < L
  bound_nonneg : 0 ≤ K
  family : StoppingFamily n f L K

def StoppingInput.taylorParent {n : ℕ} (P : StoppingInput n) : TaylorParent n :=
  ⟨P.f,P.L,P.K,P.radius_pos,P.bound_nonneg,P.family⟩

instance {n : ℕ} : Coe (StoppingInput n) (TaylorParent n) := ⟨StoppingInput.taylorParent⟩

def realBinaryRow (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (k : ℕ) : ℝ[X] :=
  binaryRow fun s ↦ (binaryTensorColumn (p k) s).re

theorem realBinaryRow_eval (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (k : ℕ) (u : ℝ) :
    (realBinaryRow p k).eval u = directionalCoeff p (realSlice ![u,1]) k := by
  have hh := congrArg Complex.re (binaryRow_chart (p k) (u:ℂ))
  have hz : (![u,1] : Fin 2 → ℂ)=realSlice ![u,1] := by funext j; fin_cases j <;> simp [realSlice]
  rw [hz] at hh
  change _ = (p k (fun _ ↦ realSlice ![u,1])).re
  rw [← hh]
  simp only [realBinaryRow,binaryRow,Polynomial.eval_finsetSum,Polynomial.eval_monomial,Complex.re_sum,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem realBinaryRow_outer (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) (k i : ℕ) :
    ‖(realBinaryRow p k).coeff i‖ ≤ P.K*(P.L:ℝ)^4*(1/(P.L:ℝ))^k := by
  have hL : 0 < (P.L:ℝ) := P.radius_pos
  have H := circle_coefficient_bound (binaryRow (binaryTensorColumn (p k)))
    (M := P.K*(P.L:ℝ)^4*(1/(P.L:ℝ))^k) (by have := P.bound_nonneg; positivity) (fun z hz ↦ by
      rw [binaryRow_chart]
      have hn : ‖(![z,1] : Fin 2 → ℂ)‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro j
        fin_cases j <;> simp [hz]
      have hb := (directional_taylor_control hp P.radius_pos
        (fun v hv ↦ (P.family.analytic v hv).differentiableAt.differentiableWithinAt)
        P.family.bound ![z,1]).1 k
      exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hn hL.le) k) (mul_nonneg P.bound_nonneg (by positivity)))) i
  rw [realBinaryRow,realRow_coeff,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans H

theorem realBinaryRow_inner {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} {k : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) k| ≤ B)
    (i : ℕ) : ‖(realBinaryRow p k).coeff i‖ ≤ B*3^k := by
  let q := realBinaryRow p k
  let Q := q.map ofRealHom
  have hd : Q.natDegree ≤ k := natDegree_map_le.trans (binaryRow_degree _)
  have he (t : ℝ) : Q.eval (t:ℂ) = ((q.eval t:ℝ):ℂ) := by
    exact Polynomial.eval_map_apply ofRealHom t
  have hb (t : ℝ) (ht : |t| ≤ 1) : ‖Q.eval (t:ℂ)‖ ≤ B := by
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    change |(realBinaryRow p k).eval t| ≤ B
    rw [realBinaryRow_eval]
    apply h
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    fin_cases j <;> simp [Real.norm_eq_abs,ht]
  have hh := circle_coefficient_bound Q (M := B*3^k) (by positivity) (fun z hz ↦ by
    have h' := scalar_interval_growth hd hb z
    norm_num [hz] at h'
    exact h') i
  simpa [Q,q] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
