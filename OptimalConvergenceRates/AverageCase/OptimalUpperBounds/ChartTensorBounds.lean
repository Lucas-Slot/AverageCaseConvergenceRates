import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartTaylorCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Uniform bounds for every actual derivative on a bounded coefficient and center box. -/

noncomputable section

open Set Metric Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem contDiff_joint_projective (n d : ℕ) :
    ContDiff ℝ ⊤ (fun u : Form (n+1) (2*d) × (Fin n → ℝ) ↦ affineProjectiveValue u.1 u.2) := by
  simp_rw [affineProjectiveValue_sum]
  apply ContDiff.div
  · fun_prop
  · fun_prop
  · intro x
    positivity

theorem chart_tensor_bound (n d k : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Form (n+1) (2*d)) (x : Fin n → ℝ),
      ‖G‖ ≤ B → ‖x‖ ≤ B → ∀ v : Fin k → Fin n → ℝ, (∀ j, ‖v j‖ ≤ 1) →
      |iteratedFDeriv ℝ k (affineProjectiveValue G) x v| ≤ C := by
  let f (u : Form (n+1) (2*d) × (Fin n → ℝ)) := affineProjectiveValue u.1 u.2
  have hf : ContDiff ℝ ⊤ f := contDiff_joint_projective n d
  let A (u : Form (n+1) (2*d) × (Fin n → ℝ)) := iteratedFDeriv ℝ k f u
  have hA : Continuous A := hf.continuous_iteratedFDeriv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Form (n+1) (2*d) × (Fin n → ℝ)) B).bddAbove_image
    hA.norm.continuousOn
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  intro G x hG hx v hv
  let L := ContinuousLinearMap.inr ℝ (Form (n+1) (2*d)) (Fin n → ℝ)
  let c : Form (n+1) (2*d) × (Fin n → ℝ) := (G,0)
  let g (u : Form (n+1) (2*d) × (Fin n → ℝ)) := f (c+u)
  have hg : ContDiff ℝ ⊤ g := hf.comp (contDiff_const.add contDiff_id)
  have he : affineProjectiveValue G = g ∘ L := by
    funext y
    change affineProjectiveValue G y = affineProjectiveValue (G+0) (0+y)
    simp
  have hmem : (G,x) ∈ closedBall 0 B := mem_closedBall_zero_iff.mpr (max_le hG hx)
  have hh : ‖A (G,x)‖ ≤ C := hC (mem_image_of_mem _ hmem)
  rw [he,L.iteratedFDeriv_comp_right hg x (by simp),ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change ‖iteratedFDeriv ℝ k (fun u ↦ f (c+u)) (L x) (fun j ↦ L (v j))‖ ≤ _
  rw [iteratedFDeriv_comp_add_left]
  have hloc : c + L x = (G,x) := by change (G+0,0+x) = _; simp
  rw [hloc]
  apply ((A (G,x)).unit_le_opNorm _).trans (hh.trans (le_max_left ..))
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  change max ‖(0 : Form (n+1) (2*d))‖ ‖v j‖ ≤ 1
  simp [hv]

theorem chart_tensor_bound_scaled (n d k : ℕ) (B : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Form (n+1) (2*d)) (x : Fin n → ℝ),
      ‖G‖ ≤ B → ‖x‖ ≤ B → ∀ v : Fin k → Fin n → ℝ, (∀ j, ‖v j‖ ≤ L) →
      |iteratedFDeriv ℝ k (affineProjectiveValue G) x v| ≤ C := by
  obtain ⟨C,hC,H⟩ := chart_tensor_bound n d k B
  refine ⟨L^k*C,by positivity,?_⟩
  intro G x hG hx v hv
  let T := iteratedFDeriv ℝ k (affineProjectiveValue G) x
  let u (j : Fin k) := L⁻¹ • v j
  have hu (j : Fin k) : ‖u j‖ ≤ 1 := by
    rw [show ‖u j‖ = L⁻¹*‖v j‖ by simp [u,norm_smul,Real.norm_of_nonneg hL.le]]
    exact (inv_mul_le_iff₀ hL).mpr (by simpa using hv j)
  have he := T.map_smul_univ (fun _ ↦ L) u
  simp only [u,smul_smul,mul_inv_cancel₀ hL.ne',one_smul,prod_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at he
  change |T v| ≤ _
  rw [he,abs_mul,abs_of_nonneg (pow_nonneg hL.le k)]
  exact mul_le_mul_of_nonneg_left (H G x hG hx u hu) (pow_nonneg hL.le k)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
