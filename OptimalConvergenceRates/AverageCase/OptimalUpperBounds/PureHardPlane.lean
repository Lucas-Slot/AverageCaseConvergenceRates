import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PureSoftVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPlanarResidual

/-! Freezing the complement of the pure binary blocks fixes the original
projective objective on the entire sampled hard plane. This includes
the hard curvature used to compare norms of different stopping witnesses. -/

noncomputable section
open Set Metric Complex MvPolynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def hardPlaneKernel {h d : ℕ} (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)) :
    Submodule ℝ (Form ((3+h)+1) (2*d)) where
  carrier := {F | ∀ w : Fin (3+h) → ℝ, (∀ i, w (softFlagEmbedding h i) = 0) →
    affineProjectiveValue F (p+U w) = 0}
  zero_mem' := by simp [affineProjectiveValue]
  add_mem' := by
    intro F G hF hG w hw
    simp only [affineProjectiveValue,map_add,add_div]
    change affineProjectiveValue F _ + affineProjectiveValue G _ = 0
    rw [hF w hw,hG w hw,add_zero]
  smul_mem' := by
    intro t F hF w hw
    simp only [affineProjectiveValue,map_smul,MvPolynomial.smul_eq_C_mul,map_mul,eval_C,mul_div_assoc]
    change t*affineProjectiveValue F _ = 0
    rw [hF w hw,mul_zero]

theorem pureSoftJet_mem_hardPlaneKernel {h d j : ℕ} (hj : j ≤ 2*d) (hj₀ : 0 < j)
    (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)) (A : MvPolynomial (Fin 2) ℝ) (hA : A.IsHomogeneous j) :
    (fullProjectiveJet p U).symm (pureSoftJet hj A hA) ∈ hardPlaneKernel p U := by
  intro w hw
  rw [pure_projective_block_value hj p U _ hA.rename_isHomogeneous]
  change eval w (rename (softFlagEmbedding h) A)*_ = 0
  rw [eval_rename]
  have hev : eval (fun _ : Fin 2 ↦ (0:ℝ)) A = 0 := by
    simpa [zero_pow (Nat.ne_of_gt hj₀)] using eval_scaled_argument hA (fun _ ↦ 0) 0
  have heq : w ∘ softFlagEmbedding h = fun _ ↦ 0 := funext hw
  rw [heq,hev,zero_mul]

theorem physical_value_eq_on_hard_plane {h d : ℕ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F G : Form ((3+h)+1) (2*d)} (hFG : F-G ∈ hardPlaneKernel p U)
    (w : Fin (3+h) → ℝ) (hw : ∀ i, w (softFlagEmbedding h i) = 0) :
    affineProjectiveValue F (p+U w) = affineProjectiveValue G (p+U w) := by
  apply sub_eq_zero.mp
  simpa only [affineProjectiveValue,map_sub,sub_div] using hFG w hw

theorem SampledPlanarResidual.hard_change_of_pure {h d : ℕ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F G : Form ((3+h)+1) (2*d)} {P P' : StoppingInput (3+h)}
    {a b δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hb : 0 < b} {hδ : 0 < δ}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V)
    (hab : a ≤ 2*b) (hGF : G-F ∈ hardPlaneKernel p U) (w : Fin (1+h) → ℝ) :
    ‖hardBlockChange S.N S'.N w‖ ≤ Real.sqrt (16*(2*((1+h : ℕ) : ℝ)+1))*‖w‖ :=
  hard_block_bound_of_values p U F G ha hb hδ hab S.N S'.N S.f S'.f S.analytic_objective
    S'.analytic_objective S.hessian_bound S'.hessian_bound S.physical_value S'.physical_value
    (physical_value_eq_on_hard_plane hGF) w

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
