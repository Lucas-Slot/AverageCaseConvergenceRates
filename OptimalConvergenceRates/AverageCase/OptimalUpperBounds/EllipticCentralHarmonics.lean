import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCentralPolynomial

/-! The four actual harmonics on the real circle and their coefficient
array after clearing the four negative Laurent powers. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticCentralHarmonics (h : Fin 4 → ℂ) (z : ℂ) :=
  ∑ j : Fin 4, (h j*z^((j : ℕ)+1)+conj (h j)*(z⁻¹)^((j : ℕ)+1))

def ellipticCentralCoefficients (d : ℂ) (h : Fin 4 → ℂ) : Fin 9 → ℂ :=
  ![conj (h 3),conj (h 2),conj (h 1),conj (h 0),d,h 0,h 1,h 2,h 3]

theorem ellipticCentralCoefficients_eval (d : ℂ) (h : Fin 4 → ℂ) {z : ℂ} (hz : z ≠ 0) :
    (ellipticCentralPolynomial (ellipticCentralCoefficients d h)).eval z = z^4*(d+ellipticCentralHarmonics h z) := by
  rw [ellipticCentralPolynomial_eval]
  simp [ellipticCentralHarmonics,ellipticCentralCoefficients,Fin.sum_univ_succ]
  field_simp [hz]
  ring

theorem ellipticCentralCoefficients_norm (d : ℂ) (h : Fin 4 → ℂ) :
    ‖ellipticCentralCoefficients d h‖ = max ‖d‖ ‖h‖ := by
  let a := ellipticCentralCoefficients d h
  have hd : ‖d‖ ≤ ‖a‖ := norm_le_pi_norm a (4 : Fin 9)
  have hh : ‖h‖ ≤ ‖a‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
    intro i
    fin_cases i
    · exact norm_le_pi_norm a (5 : Fin 9)
    · exact norm_le_pi_norm a (6 : Fin 9)
    · exact norm_le_pi_norm a (7 : Fin 9)
    · exact norm_le_pi_norm a (8 : Fin 9)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ((norm_nonneg d).trans (le_max_left ..))).mpr ?_) (max_le hd hh)
  intro j
  have H (i : Fin 4) := (norm_le_pi_norm h i).trans (le_max_right ‖d‖ ‖h‖)
  fin_cases j <;> simp [ellipticCentralCoefficients,Complex.norm_conj,H,le_max_left]

theorem ellipticCentralHarmonics_circle_norm (h : Fin 4 → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖ellipticCentralHarmonics h z‖ ≤ 8*‖h‖ := by
  let term (j : Fin 4) := h j*z^((j : ℕ)+1)+conj (h j)*(z⁻¹)^((j : ℕ)+1)
  have ht (j : Fin 4) : ‖term j‖ ≤ 2*‖h‖ := by
    have H := norm_add_le (h j*z^((j : ℕ)+1)) (conj (h j)*(z⁻¹)^((j : ℕ)+1))
    simp only [norm_mul,norm_pow,norm_inv,hz,inv_one,one_pow,mul_one,Complex.norm_conj] at H
    linarith only [H,norm_le_pi_norm h j]
  calc _ ≤ ∑ j : Fin 4, ‖term j‖ := norm_sum_le _ _
       _ ≤ ∑ _j : Fin 4, 2*‖h‖ := Finset.sum_le_sum (fun j _ ↦ ht j)
       _ = _ := by simp; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
