import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPhysicalChartGerm
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSliceDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Ordinary real projective tensors in the physical block frame, with the
exact normalization of the sampled objective in every positive order. -/

noncomputable section

open Set Metric Complex
open scoped Topology ContDiff
open OptimalConvergenceRates.AverageCase.Kostlan
open OptimalConvergenceRates.QuarticConvergence
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem real_restriction_tensor {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (L : E →L[ℝ] X) {f : X → ℂ} {g : E → ℝ}
    (hf : AnalyticAt ℂ f 0) (hg : ContDiff ℝ ⊤ g) (he : f ∘ L=ofRealCLM ∘ g)
    {k : ℕ} (v : Fin k → E) :
    iteratedFDeriv ℂ k f 0 (fun j ↦ L (v j))=(iteratedFDeriv ℝ k g 0 v : ℂ) := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_ball.mem_iff.mp hf.eventually_analyticAt
  let U := ball (0:X) r
  let W := L ⁻¹' U
  have hU : IsOpen U := isOpen_ball
  have hW : IsOpen W := hU.preimage L.continuous
  have h₀ : L 0 ∈ U := by rw [map_zero]; exact mem_ball_self hr
  have hfr : ContDiffOn ℝ k f U := fun w hw ↦
    (((h hw).restrictScalars (𝕜 := ℝ)).contDiffAt).contDiffWithinAt
  have hc := L.iteratedFDerivWithin_comp_right hfr hU.uniqueDiffOn hW.uniqueDiffOn h₀ (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hW (show (0:E) ∈ W from h₀),
    iteratedFDerivWithin_of_isOpen k hU h₀,map_zero,he,
    ofRealCLM.iteratedFDeriv_comp_left (hg.of_le (by simp : (k : WithTop ℕ∞) ≤ ⊤)).contDiffAt (i := k) le_rfl] at hc
  have hh : ContDiffAt ℂ k f 0 := hf.contDiffAt
  rw [←hh.restrictScalars_iteratedFDeriv (𝕜 := ℝ)] at hc
  exact (congrArg (fun A : E [×k]→L[ℝ] ℂ ↦ A v) hc).symm

def physicalRealBlockEquiv {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) :
    ((Fin 2 → ℝ) × (Fin (1+h) → ℝ)) ≃ₗ[ℝ] (Fin (3+h) → ℝ) :=
  (((((LinearEquiv.refl ℝ (Fin 2 → ℝ)).prodCongr (hardBlockCoordinates h)).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin 2) (HardFlagAxis h) ℝ ℝ).symm).trans
    (reindexFlag h)).trans (coordinateFlagFrame (sampledBlockFrame a δ ha hδ N)))

theorem physicalRealBlockEquiv_apply {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (x : (Fin 2 → ℝ) × (Fin (1+h) → ℝ)) :
    physicalRealBlockEquiv ha hδ N x=physicalBlockPoint ha hδ N x.1 x.2 := rfl

theorem sampled_real_tensor {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {k : ℕ} (hk : k ≠ 0) (v : Fin k → (Fin 2 → ℝ) × (Fin (1+h) → ℝ)) :
    iteratedFDeriv ℂ k S.f 0 (fun j ↦ (realSlice (v j).1,realSlice (v j).2))=
      ((2/(δ^2*a^4)*iteratedFDeriv ℝ k (fun y ↦ affineProjectiveValue F (p+U y)) 0
        (fun j ↦ physicalRealBlockEquiv ha.ne' hδ.ne' S.N (v j)) : ℝ) : ℂ) := by
  let L := (realSliceMap 2).prodMap (realSliceMap (1+h))
  let T := (physicalRealBlockEquiv ha.ne' hδ.ne' S.N).toContinuousLinearEquiv.toContinuousLinearMap
  let g (y : Fin (3+h) → ℝ) := affineProjectiveValue F (p+U y)
  let m := 2/(δ^2*a^4)
  let μ := spherePolyMin F.toMvPolynomial
  have hg : ContDiff ℝ ⊤ g := (contDiff_affineProjectiveValue F).comp
    (contDiff_const.add U.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
  have hgT : ContDiff ℝ ⊤ (g ∘ T) := hg.comp T.contDiff
  have hc : ContDiff ℝ ⊤ (g ∘ T-fun _ ↦ μ) := hgT.sub contDiff_const
  have he : S.f ∘ L=ofRealCLM ∘ (m • (g ∘ T-fun _ ↦ μ)) := by
    funext x
    exact S.physical_value x.1 x.2
  have hh := real_restriction_tensor L S.analytic_objective (hc.const_smul m) he v
  rw [iteratedFDeriv_const_smul_apply' (hc.of_le (by simp : (k : WithTop ℕ∞) ≤ ⊤)).contDiffAt,
    iteratedFDeriv_sub_apply (hgT.of_le (by simp : (k : WithTop ℕ∞) ≤ ⊤)).contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne hk,Pi.zero_apply,sub_zero,T.iteratedFDeriv_comp_right hg 0 (by simp),map_zero] at hh
  exact hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
