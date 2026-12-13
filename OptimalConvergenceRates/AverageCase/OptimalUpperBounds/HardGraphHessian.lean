import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentHessianVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHardPlane

/-! Pullback of the sampled Hessian to any bounded hard graph in the
parent metric. The comparison uses the whole hard block at once. -/

noncomputable section
open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def hardGraphEmbedding {k : ℕ} (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ)) :
    (Fin k → ℂ) →L[ℂ] (Fin (2+k) → ℂ) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun i : Fin 2 ↦ (ContinuousLinearMap.proj i).comp B) (fun j : Fin k ↦ ContinuousLinearMap.proj j))

theorem hardGraphEmbedding_values {k : ℕ} (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ)) (v : Fin k → ℂ) :
    (∀ i : Fin 2, hardGraphEmbedding B v (Fin.castAdd k i)=B v i) ∧
    ∀ j : Fin k, hardGraphEmbedding B v (Fin.natAdd 2 j)=v j := by
  constructor <;> intro i <;> simp [hardGraphEmbedding]

theorem hardGraphEmbedding_norm {k : ℕ} (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ)) :
    ‖hardGraphEmbedding B‖ ≤ max 1 ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_left ..))
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans (le_max_left ..)) (norm_nonneg _))).mpr
  apply Fin.addCases
  · intro i
    rw [(hardGraphEmbedding_values B v).1]
    exact ((norm_le_pi_norm _ i).trans (B.le_opNorm _)).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  · intro j
    rw [(hardGraphEmbedding_values B v).2]
    exact (norm_le_pi_norm v j).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))

def diagonalHessian (k : ℕ) (d : ℂ) : ComplexHessian k :=
  ∑ i : Fin k, d • ((ContinuousLinearMap.proj i : (Fin k → ℂ) →L[ℂ] ℂ).smulRight (ContinuousLinearMap.proj i))

theorem hardIdentity_on_graph {k : ℕ} (d : ℂ) (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ)) :
    (hardIdentity (2+k) d).bilinearComp (hardGraphEmbedding B) (hardGraphEmbedding B)=diagonalHessian k d := by
  ext v w
  change hardIdentity (2+k) d (hardGraphEmbedding B v) (hardGraphEmbedding B w)=diagonalHessian k d v w
  rw [hardIdentity_apply,Fin.sum_univ_add]
  have hsoft (i : Fin 2) : ¬2 ≤ (Fin.castAdd k i).val := by simpa using i.isLt
  have hhard (j : Fin k) : 2 ≤ (Fin.natAdd 2 j).val := by simp
  simp [hsoft,hhard,(hardGraphEmbedding_values B v).2,(hardGraphEmbedding_values B w).2,diagonalHessian,
    ContinuousLinearMap.sum_apply,smul_eq_mul,mul_assoc]

theorem hessian_graph_distance {k : ℕ} (T : ComplexHessian (2+k)) (d : ℂ)
    (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ)) {M : ℝ} (hM : 0 ≤ M) (hT : ‖T-hardIdentity (2+k) d‖ ≤ M) :
    let L := hardGraphEmbedding B
    ‖T.bilinearComp L L-diagonalHessian k d‖ ≤ M*(max 1 ‖B‖)^2 := by
  intro L
  let J := max 1 ‖B‖
  have hJ : 0 ≤ J := zero_le_one.trans (le_max_left ..)
  have hL (v : Fin k → ℂ) : ‖L v‖ ≤ J*‖v‖ :=
    (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hardGraphEmbedding_norm B) (norm_nonneg _))
  let D := T-hardIdentity (2+k) d
  rw [← hardIdentity_on_graph d B]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (sq_nonneg J))
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖D (L v) (L w)‖ ≤ _
  calc _ ≤ (M*(J*‖v‖))*(J*‖w‖) := by
         apply ((D (L v)).le_opNorm _).trans
         exact mul_le_mul ((D.le_opNorm _).trans (mul_le_mul hT (hL v) (norm_nonneg _) hM)) (hL w)
           (norm_nonneg _) (by positivity)
       _ = _ := by dsimp only [J]; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
