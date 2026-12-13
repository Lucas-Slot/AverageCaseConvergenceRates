import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BoundedCramer

/-! Division of the five quintics divisible by the transverse coordinate
at a single shallow direction, including the perturbation by its depth. -/

noncomputable section
open Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def shallowDivisionMatrix (m a b c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![2*a,0,4*m,0,0; 3*b,2*a,0,4*m,0; 4*c,3*b,2*a,0,2*a;
     0,4*c,b,2*a,3*b; 0,0,0,b,4*c]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shallowDivisionMatrix_det (m a b c : ℝ) :
    (shallowDivisionMatrix m a b c).det =
      16*a^3*(4*a*c-b^2)+m*(-512*a^2*c^2+576*a*b^2*c-108*b^4)+1024*c^3*m^2 := by
  norm_num [shallowDivisionMatrix,Matrix.det_succ_row_zero,Fin.sum_univ_succ,
    Matrix.submatrix_apply,Fin.succAbove,Matrix.det_unique]
  ring

theorem shallowDivisionMatrix_lower {m a b c η K : ℝ} (hK : 1 ≤ K) (hη : 0 < η)
    (ha : η ≤ a) (hell : 4*η^2 ≤ 4*a*c-b^2) (ha' : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hsmall : 2220*K^4*m ≤ η^5) :
    η^5 ≤ (shallowDivisionMatrix m a b c).det := by
  have hK' := zero_le_one.trans hK
  have h₁ : |a^2*c^2| ≤ K^4 := by
    rw [abs_mul,abs_pow,abs_pow,show K^4=K^2*K^2 by ring]
    gcongr
  have h₂ : |a*b^2*c| ≤ K^4 := by
    rw [abs_mul,abs_mul,abs_pow,show K^4=K*K^2*K by ring]
    gcongr
  have h₃ : |b^4| ≤ K^4 := by rw [abs_pow]; gcongr
  have h₄ : |c^3| ≤ K^4 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hc 3).trans (pow_le_pow_right₀ hK (by decide))
  have hbase := mul_le_mul (pow_le_pow_left₀ hη.le ha 3) hell (by positivity) (pow_nonneg (hη.le.trans ha) _)
  have he : -(1196*K^4) ≤ -(512*(a^2*c^2))+576*(a*b^2*c)-108*b^4 := by
    linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₃).2]
  have hlow := mul_le_mul_of_nonneg_left he hm
  have hlow' := mul_le_mul_of_nonneg_right (abs_le.mp h₄).1 (sq_nonneg m)
  have hsq := mul_le_of_le_one_left hm hm'
  have hlast := mul_le_mul_of_nonneg_left hsq (pow_nonneg hK' 4)
  rw [shallowDivisionMatrix_det]
  nlinarith only [hbase,hlow,hlow',hlast,hsmall,pow_nonneg hη.le 5]

theorem shallowDivisionMatrix_solve {m a b c η K : ℝ} (hK : 1 ≤ K) (hη : 0 < η)
    (ha : η ≤ a) (hell : 4*η^2 ≤ 4*a*c-b^2) (ha' : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hsmall : 2220*K^4*m ≤ η^5)
    (v : Fin 5 → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    ∃ w : Fin 5 → ℝ, shallowDivisionMatrix m a b c *ᵥ w = v ∧
      ∀ i, |w i| ≤ ((Fintype.card (Equiv.Perm (Fin 5)):ℝ)*(4*K)^5)/η^5 := by
  have h := shallowDivisionMatrix_lower hK hη ha hell ha' hb hc hm hm' hsmall
  apply bounded_cramer_solution _ (show 1 ≤ 4*K by linarith) _ (pow_pos hη _) (h.trans (le_abs_self _)) v hv
  intro i j
  fin_cases i <;> fin_cases j <;> simp [shallowDivisionMatrix,abs_mul,abs_of_nonneg hm] <;> linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
