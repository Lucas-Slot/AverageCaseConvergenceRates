import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AngularQuarticRoots
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalQuarticJet

/-! The dehomogenized polynomial and strict ellipticity of a root-free binary quartic. -/

noncomputable section

open Set Metric Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def binaryQuarticPolynomial (q : Fin 5 → ℝ) : ℝ[X] :=
  monomial 4 (q 0) + monomial 3 (q 1) + monomial 2 (q 2) + monomial 1 (q 3) + monomial 0 (q 4)

theorem binaryQuarticPolynomial_degree {q : Fin 5 → ℝ} (h : q 0 ≠ 0) :
    (binaryQuarticPolynomial q).natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [binaryQuarticPolynomial,coeff_monomial,show 4 ≠ i by omega,show 3 ≠ i by omega,
      show 2 ≠ i by omega,show 1 ≠ i by omega,show 0 ≠ i by omega,coeff_C,show i ≠ 0 by omega]
  · simpa [binaryQuarticPolynomial,coeff_monomial] using h

theorem binaryQuarticPolynomial_eval (q : Fin 5 → ℝ) (x : ℝ) :
    (binaryQuarticPolynomial q).eval x = binaryQuarticValue q x 1 := by
  simp [binaryQuarticPolynomial,binaryQuarticValue,eval_monomial]

theorem binaryQuarticPolynomial_value (q : Fin 5 → ℝ) (x : Fin 2 → ℝ) :
    quarticAtPoint x (homogeneousWiener 4 (binaryQuarticPolynomial q)) =
      binaryQuarticValue q (x 0) (x 1) := by
  simp only [binaryQuarticPolynomial,map_add,homogeneousWiener_monomial,map_smul,smul_eq_mul]
  norm_num [quarticAtPoint_monomial,binaryQuarticValue] <;> ring

set_option maxHeartbeats 850000 in
theorem binaryQuartic_elliptic_bounds {q : Fin 5 → ℝ}
    (hn : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < binaryQuarticValue q (x 0) (x 1)) :
    ∃ h W : ℝ, 0 < h ∧ h ≤ 1 ∧ 0 < W ∧ ∀ x : Fin 2 → ℝ,
      2*h*‖x‖^4 ≤ binaryQuarticValue q (x 0) (x 1) ∧ binaryQuarticValue q (x 0) (x 1) ≤ W*‖x‖^4 := by
  let f (z : Fin 2 → ℝ) := binaryQuarticValue q (z 0) (z 1)
  have hc : Continuous f := by unfold f binaryQuarticValue; fun_prop
  let S := sphere (0 : Fin 2 → ℝ) 1
  have hS : S.Nonempty := by
    let v : Fin 2 → ℝ := fun _ ↦ 1
    have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    exact ⟨(‖v‖⁻¹ : ℝ) • v,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)⟩
  obtain ⟨u,hu,hlo⟩ := (isCompact_sphere (0 : Fin 2 → ℝ) 1).exists_isMinOn hS hc.continuousOn
  obtain ⟨v,hv,hhi⟩ := (isCompact_sphere (0 : Fin 2 → ℝ) 1).exists_isMaxOn hS hc.continuousOn
  have hpos (z : Fin 2 → ℝ) (hz : z ∈ S) : 0 < f z := by
    apply hn
    rintro rfl
    simpa [S] using hz
  let h := min 1 (f u / 2)
  have hh : 0 < h := lt_min zero_lt_one (half_pos (hpos u hu))
  refine ⟨h,f v,hh,min_le_left ..,hpos v hv,?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx,binaryQuarticValue]
  let z := (‖x‖⁻¹ : ℝ) • x
  have hz : z ∈ S := mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hx)
  have hxz : ‖x‖ • z = x := by simp [z,smul_smul,norm_ne_zero_iff.mpr hx]
  have he : ‖x‖^4 * f z = binaryQuarticValue q (x 0) (x 1) := by
    rw [← binaryQuarticValue_homogeneous]
    change binaryQuarticValue q ((‖x‖ • z) 0) ((‖x‖ • z) 1) = _
    rw [hxz]
  rw [← he,mul_comm (‖x‖^4) (f z)]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have H : f u ≤ f z := hlo hz
    have H' : h ≤ f u/2 := min_le_right _ _
    linarith only [H,H']
  · exact mul_le_mul_of_nonneg_right (hhi hz) (by positivity)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
