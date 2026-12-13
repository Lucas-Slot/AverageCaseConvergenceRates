import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowQuarticMatrix
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticGradientColumns

/-! Quadratic preimages of the quintics divisible by the shallow line
coordinate. The first component vanishes on that line for every such target. -/

noncomputable section
open Finset Matrix Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def shallowQuartic (m a b c : ℝ) : ℝ[X] := C m*X^4+C a*X^2+C b*X+C c

def shallowFieldX (w : Fin 5 → ℝ) : ℝ[X] := C (w 2)*X+C (w 3)
def shallowFieldY (w : Fin 5 → ℝ) : ℝ[X] := C (w 0)*X^2+C (w 1)*X+C (w 4)

def shallowTarget (v : Fin 5 → ℝ) : ℝ[X] :=
  C (v 0)*X^4+C (v 1)*X^3+C (v 2)*X^2+C (v 3)*X+C (v 4)

theorem shallowField_division (m a b c : ℝ) (w : Fin 5 → ℝ) :
    (shallowQuartic m a b c).derivative*shallowFieldX w+
      transverseQuarticDerivative (shallowQuartic m a b c)*shallowFieldY w =
      shallowTarget (shallowDivisionMatrix m a b c *ᵥ w) := by
  simp [shallowQuartic,shallowFieldX,shallowFieldY,transverseQuarticDerivative,shallowTarget,
    shallowDivisionMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,derivative_mul,derivative_pow]
  simp only [Polynomial.C_ofNat]
  ring

theorem shallowField_coefficient_control (w : Fin 5 → ℝ) {J : ℝ} (hJ : 0 ≤ J) (hw : ∀ i, |w i| ≤ J) :
    (shallowFieldX w).natDegree ≤ 1 ∧ (shallowFieldY w).natDegree ≤ 2 ∧
    ∀ j, |(shallowFieldX w).coeff j| ≤ J ∧ |(shallowFieldY w).coeff j| ≤ J := by
  have hx : (shallowFieldX w).natDegree ≤ 1 := by
    apply (natDegree_add_le ..).trans (max_le _ (by simp))
    exact (natDegree_mul_le ..).trans (by simp)
  have hy : (shallowFieldY w).natDegree ≤ 2 := by
    apply (natDegree_add_le ..).trans (max_le _ (by simp))
    apply (natDegree_add_le ..).trans (max_le _ _)
    · apply (natDegree_mul_le ..).trans; simp
    · apply (natDegree_mul_le ..).trans; simp
  refine ⟨hx,hy,?_⟩
  intro j
  by_cases hj : j ≤ 2
  · interval_cases j <;> simp [shallowFieldX,shallowFieldY,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
      hJ,hw]
  · simp [coeff_eq_zero_of_natDegree_lt (show (shallowFieldX w).natDegree < j by omega),
      coeff_eq_zero_of_natDegree_lt (show (shallowFieldY w).natDegree < j by omega),hJ]

theorem shallow_line_division {m a b c η K : ℝ} (hK : 1 ≤ K) (hη : 0 < η) (ha : η ≤ a)
    (hell : 4*η^2 ≤ 4*a*c-b^2) (ha' : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hsmall : 2220*K^4*m ≤ η^5) :
    let M := ((Fintype.card (Equiv.Perm (Fin 5)):ℝ)*(4*K)^5)/η^5
    let q := shallowQuartic m a b c
    ∀ i : Fin 5, ∃ U V : ℝ[X], U.natDegree ≤ 1 ∧ V.natDegree ≤ 2 ∧
      (∀ j, |U.coeff j| ≤ M ∧ |V.coeff j| ≤ M) ∧ q.derivative*U+transverseQuarticDerivative q*V=X^i.val := by
  intro M q i
  let v : Fin 5 → ℝ := Pi.single ⟨4-i.val,by omega⟩ 1
  have hv (j) : |v j| ≤ 1 := by unfold v; simp [Pi.single_apply]; split_ifs <;> norm_num
  obtain ⟨w,hw,hb'⟩ := shallowDivisionMatrix_solve hK hη ha hell ha' hb hc hm hm' hsmall v hv
  obtain ⟨h₁,h₂,h₃⟩ := shallowField_coefficient_control w (by dsimp [M]; positivity : 0 ≤ M) hb'
  refine ⟨shallowFieldX w,shallowFieldY w,h₁,h₂,h₃,?_⟩
  rw [shallowField_division,hw]
  fin_cases i <;> norm_num [v,shallowTarget,Pi.single_apply]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
