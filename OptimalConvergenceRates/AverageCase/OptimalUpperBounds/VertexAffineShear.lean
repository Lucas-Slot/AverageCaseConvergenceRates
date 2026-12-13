import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTaylorFrame
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexRemainderTests

/-! Completing the mixed terms of the physical quartic in the orthogonal vertex
frame. The affine translation preserves the constant of the horizontal quartic
and gives its exact first coefficient as well. -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_axis_coeff (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (k : ℕ) :
    directionalCoeff p (realSlice ![0,1]) k = vertexJetCoeff p 0 k := by
  simpa [vertexJetCoeff,coeff_zero_eq_eval_zero] using (realBinaryRow_eval p k 0).symm

def vertexNeck (a : ℝ) (c : ℕ → ℕ → ℝ) := a*c 1 1/2
def vertexShearOffset (a : ℝ) (c : ℕ → ℕ → ℝ) := a*c 2 1/2
def vertexShearSlope (a : ℝ) (c : ℕ → ℕ → ℝ) := a*c 3 1/2

def vertexShearValue (a : ℝ) (c : ℕ → ℕ → ℝ) (x : ℝ) :=
  vertexShearOffset a c+vertexShearSlope a c*x

def shearedHorizontalCoeff (a : ℝ) (c : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => a*c 0 0
  | 1 => a*c 1 0-2*vertexNeck a c*vertexShearOffset a c
  | 2 => a*c 2 0-2*vertexNeck a c*vertexShearSlope a c-(vertexShearOffset a c)^2
  | 3 => a*c 3 0-2*vertexShearOffset a c*vertexShearSlope a c
  | 4 => a*c 4 0-(vertexShearSlope a c)^2
  | _ => 0

def shearedHorizontalSeries (a γ : ℝ) (c : ℕ → ℕ → ℝ) : BidiskWiener :=
  ∑ j ∈ range 5, (γ^2*shearedHorizontalCoeff a c j) • seriesMonomial (j,0)

theorem shearedHorizontalSeries_coeff (a γ : ℝ) (c : ℕ → ℕ → ℝ) (j : ℕ) (hj : j < 5) :
    shearedHorizontalSeries a γ c (j,0) = γ^2*shearedHorizontalCoeff a c j := by
  let e := lp.evalCLM ℝ (fun _ : ℕ × ℕ ↦ ℝ) 1 (j,0)
  change e (shearedHorizontalSeries a γ c) = _
  rw [shearedHorizontalSeries,map_sum]
  have h (i : ℕ) : e (seriesMonomial (i,0)) = if i=j then 1 else 0 := by
    change seriesMonomial (i,0) (j,0) = _
    simp [seriesMonomial,lp.coeFn_single,Pi.single_apply,eq_comm]
  simp [map_smul,h,mem_range.mpr hj]

theorem shearedHorizontalSeries_bound (a γ : ℝ) (c : ℕ → ℕ → ℝ) :
    ‖shearedHorizontalSeries a γ c‖ ≤ γ^2 * ∑ j ∈ range 5, |shearedHorizontalCoeff a c j| := by
  unfold shearedHorizontalSeries
  apply (norm_sum_le ..).trans_eq
  simp [norm_smul,Real.norm_eq_abs,abs_mul,Finset.mul_sum]

theorem shearedHorizontalSeries_eval (a γ : ℝ) (c : ℕ → ℕ → ℝ) (x : ℝ) :
    (horizontalQuartic (shearedHorizontalSeries a γ c)).eval x =
      γ^2*(a*vertexPureValue c x-2*vertexNeck a c*x*vertexShearValue a c x-x^2*(vertexShearValue a c x)^2) := by
  simp only [horizontalQuartic,eval_finsetSum,sum_range_succ,sum_range_zero,zero_add,eval_monomial]
  norm_num [shearedHorizontalSeries_coeff,shearedHorizontalCoeff,vertexShearValue,vertexPureValue]
  ring

theorem vertex_raw_shear (a : ℝ) (c : ℕ → ℕ → ℝ) (ha : a*c 2 2=1)
    {γ : ℝ} (hγ : 0 < γ) (x y : ℝ) :
    γ^2*a*vertexRawCore c x (y/γ-vertexShearValue a c x) =
      x^2*y^2+2*(γ*vertexNeck a c)*x*y+(horizontalQuartic (shearedHorizontalSeries a γ c)).eval x := by
  rw [shearedHorizontalSeries_eval]
  unfold vertexRawCore
  have he : a*(c 1 1+c 2 1*x+c 3 1*x^2) = 2*vertexNeck a c+2*x*vertexShearValue a c x := by
    unfold vertexNeck vertexShearValue vertexShearOffset vertexShearSlope
    ring
  linear_combination (norm := (field_simp [hγ.ne'] <;> ring))
    γ^2*x*(y/γ-vertexShearValue a c x)*he +
      γ^2*x^2*(y/γ-vertexShearValue a c x)^2*ha

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
