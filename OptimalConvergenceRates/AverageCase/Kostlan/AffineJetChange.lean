import OptimalConvergenceRates.AverageCase.Kostlan.AffineJetCoordinates
import OptimalConvergenceRates.ScaledRobinson.HomogenizationCore
import Mathlib.Algebra.MvPolynomial.Funext

/-! Affine changes of center and frame on fixed-order polynomial jets. -/

noncomputable section

open Finset MvPolynomial
namespace OptimalConvergenceRates.AverageCase.Kostlan

abbrev ChartFrame (n : ℕ) := (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)

def affineCoordinates {n : ℕ} (x : Fin n → ℝ) (U : ChartFrame n) (i : Fin n) :
    MvPolynomial (Fin n) ℝ := C (x i) + ∑ j, C (U (Pi.single j 1) i)*X j

def affinePullback {n : ℕ} (x : Fin n → ℝ) (U : ChartFrame n) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ := aeval (affineCoordinates x U)

theorem eval_affinePullback {n : ℕ} (x : Fin n → ℝ) (U : ChartFrame n) (p : MvPolynomial (Fin n) ℝ)
    (w : Fin n → ℝ) : eval w (affinePullback x U p) = eval (x+U w) p := by
  change eval w (eval₂ C (affineCoordinates x U) p) = _
  rw [← eval_assoc]
  apply congrArg (fun z ↦ eval z p)
  funext i
  have hw : w = ∑ j, w j • Pi.single j (1:ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hU := congrArg (fun v ↦ U v i) hw
  change U w i = (U (∑ j, w j • Pi.single j (1:ℝ))) i at hU
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hU
  simp [affineCoordinates,hU,mul_comm]

theorem affinePullback_degree {n : ℕ} (x : Fin n → ℝ) (U : ChartFrame n)
    (p : MvPolynomial (Fin n) ℝ) : (affinePullback x U p).totalDegree ≤ p.totalDegree := by
  apply ScaledRobinson.totalDegree_aeval_le_of_linear
  intro i
  apply (totalDegree_add ..).trans
  apply max_le (by simp)
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul ..).trans (by simp)

/-- The inverse of substitution `w ↦ x+Uw` is substitution `w ↦ U⁻¹(w−x)`;
both preserve the entire space of jets of degree at most `q`. -/
def affineJetEquiv {n q : ℕ} (x : Fin n → ℝ) (U : ChartFrame n) : JetSpace n q ≃ₗ[ℝ] JetSpace n q where
  toFun p := ⟨affinePullback x U p.val, (mem_restrictTotalDegree _ _ _).mpr
    ((affinePullback_degree ..).trans ((mem_restrictTotalDegree _ _ _).mp p.property))⟩
  invFun p := ⟨affinePullback (-(U.symm x)) U.symm p.val, (mem_restrictTotalDegree _ _ _).mpr
    ((affinePullback_degree ..).trans ((mem_restrictTotalDegree _ _ _).mp p.property))⟩
  left_inv p := by
    apply Subtype.ext
    apply MvPolynomial.funext
    intro w
    change eval w (affinePullback _ _ (affinePullback _ _ _)) = _
    rw [eval_affinePullback,eval_affinePullback,map_add,map_neg,U.apply_symm_apply,U.apply_symm_apply]
    simp
  right_inv p := by
    apply Subtype.ext
    apply MvPolynomial.funext
    intro w
    change eval w (affinePullback _ _ (affinePullback _ _ _)) = _
    rw [eval_affinePullback,eval_affinePullback,map_add,U.symm_apply_apply]
    simp
  map_add' p q := by apply Subtype.ext; exact map_add _ _ _
  map_smul' t p := by apply Subtype.ext; exact map_smul _ _ _

end OptimalConvergenceRates.AverageCase.Kostlan
