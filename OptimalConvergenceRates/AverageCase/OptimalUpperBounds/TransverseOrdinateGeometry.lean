import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseSexticProfile
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseAffineBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseMatrixSlope

/-! The positive transverse quadratic on the ordinate axis. Bounds at its
single minimizing ordinate extend to every real ordinate by the exact
quadratic identity and the divided difference of the weak polynomial. -/

noncomputable section

open Finset Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_ordinate_square {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (w y : α)
    (hw : 2*c 2 2*w= -(c 2 1)) :
    transverseAxisQuadratic c y=c 2 2*(y-w)^2+transverseAxisQuadratic c w := by
  unfold transverseAxisQuadratic
  linear_combination (y-w)*hw

theorem transverse_ordinate_divided {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (w y : α) :
    vertexTransverseLinear c y=vertexTransverseLinear c w+(y-w)*transverseDividedSlope c 0 y w := by
  simp only [vertexTransverseLinear,transverseDividedSlope,sum_range_succ,sum_range_zero]
  norm_num; ring

theorem transverse_ordinate_growth {c : ℕ → ℕ → ℝ} {w σ k : ℝ} (hw : 2*c 2 2*w= -(c 2 1))
    (hσ : c 2 2=σ^2) (hk : 2*σ*k=1) (hP : 0 ≤ transverseAxisQuadratic c w) (y : ℝ) :
    transverseAxisQuadratic c w ≤ transverseAxisQuadratic c y ∧
      |y-w| ≤ 2*|k| *Real.sqrt (transverseAxisQuadratic c y) := by
  have he := transverse_ordinate_square c w y hw
  rw [hσ] at he
  have hnon := mul_nonneg (sq_nonneg σ) (sq_nonneg (y-w))
  have hQ : 0 ≤ transverseAxisQuadratic c y := by linarith only [he,hnon,hP]
  have H : |σ| *|y-w| ≤ Real.sqrt (transverseAxisQuadratic c y) := by
    apply (Real.le_sqrt (by positivity) hQ).mpr
    rw [mul_pow,sq_abs,sq_abs]
    linarith only [he,hP]
  have hsk := congrArg abs hk
  rw [abs_mul,abs_mul,abs_one,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsk
  refine ⟨by linarith only [he,hnon],?_⟩
  calc |y-w| = 2*|k| *(|σ| *|y-w|) := by linear_combination -(abs (y-w))*hsk
       _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)

theorem transverse_global_slopes {c : ℕ → ℕ → ℝ} {w σ k D G K A τ : ℝ}
    (hw : 2*c 2 2*w= -(c 2 1)) (hσ : c 2 2=σ^2) (hk : 2*σ*k=1) (hP : 0 ≤ transverseAxisQuadratic c w)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hK : 0 ≤ K) (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hc : |c 3 1| ≤ D)
    (hb : |transverseAxisDerivative c w| ≤ G*Real.sqrt (transverseAxisQuadratic c w))
    (hl : |vertexTransverseLinear c w| ≤ K*τ*Real.sqrt (transverseAxisQuadratic c w))
    (h₅ : ∀ i j, i+j=5 → |c i j| ≤ A*τ) (h₁ : ∀ j ≤ 4, |c 1 j| ≤ A*τ) (y : ℝ) :
    let s := Real.sqrt (transverseAxisQuadratic c y)
    |transverseAxisDerivative c y| ≤ (G+2*|k| *D)*s ∧
      |vertexTransverseLinear c y| ≤ ((K+32*|k| *A*(1+|w|)^3)*(1+|y|)^4)*τ*s := by
  intro s
  obtain ⟨hp,hy⟩ := transverse_ordinate_growth hw hσ hk hP y
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₀ : Real.sqrt (transverseAxisQuadratic c w) ≤ s := Real.sqrt_le_sqrt hp
  let S := 1+|w|
  let Y := 1+|y|
  have hS : 1 ≤ S := le_add_of_nonneg_right (abs_nonneg _)
  have hY : 1 ≤ Y := le_add_of_nonneg_right (abs_nonneg _)
  have hS' := zero_le_one.trans hS
  have hY' := zero_le_one.trans hY
  have hy' : |y| ≤ S*Y := (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left hY' hS)
  have hw' : |w| ≤ S*Y := (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right hS' hY)
  have hdiff : |transverseDividedSlope c 0 y w| ≤ 16*(A*τ)*(S*Y)^3 := by
    let a := vertexComplexJet c
    have H := transverse_divided_bound (c := a) (x := (0 : ℂ)) (y := (y : ℂ)) (w := (w : ℂ))
      (one_le_mul_of_one_le_of_one_le hS hY)
      (by simp [mul_nonneg hS' hY'] : ‖(0 : ℂ)‖ ≤ S*Y) (by simpa using hy') (by simpa using hw')
      (mul_nonneg hA hτ) (fun i j h ↦ by simpa [a,vertexComplexJet] using h₅ i j h)
      (fun j h ↦ by simpa [a,vertexComplexJet] using h₁ j h)
    simpa only [a,←ofReal_zero,transverse_divided_real,norm_real,Real.norm_eq_abs] using H
  constructor
  · have he : transverseAxisDerivative c y=transverseAxisDerivative c w+c 3 1*(y-w) := by
      unfold transverseAxisDerivative; ring
    rw [he]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    nlinarith only [hb.trans (mul_le_mul_of_nonneg_left hs₀ hG),
      mul_le_mul hc hy (abs_nonneg _) hD]
  · rw [transverse_ordinate_divided c w y]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have hprod := mul_le_mul hy hdiff (abs_nonneg _) (by positivity)
    have hlin := hl.trans (mul_le_mul_of_nonneg_left hs₀ (mul_nonneg hK hτ))
    have hpad := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 4) hY) (by positivity : 0 ≤ K*τ*s)
    have hpad' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by decide : 3 ≤ 4))
      (by positivity : 0 ≤ 32*|k| *A*S^3*τ*s)
    change _ ≤ ((K+32*|k| *A*S^3)*Y^4)*τ*s
    change |y-w| *|transverseDividedSlope c 0 y w| ≤ (2*|k| *s)*(16*(A*τ)*(S*Y)^3) at hprod
    nlinarith only [hprod,hlin,hpad,hpad']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
