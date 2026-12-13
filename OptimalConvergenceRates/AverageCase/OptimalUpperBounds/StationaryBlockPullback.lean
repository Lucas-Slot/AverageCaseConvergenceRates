import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFrameTransition
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryParameterVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NormalizedPhysicalSlots

/-! A stationary hard graph and its positive-order Taylor rows under an
affine change of objective and a linear change of soft and hard variables. -/

noncomputable section
open Set Metric Complex Filter Finset
open scoped Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem fiberGradient_zero_of_block_germ {k : ℕ}
    (T : ((Fin 2 → ℂ) × (Fin k → ℂ)) →L[ℂ] ((Fin 2 → ℂ) × (Fin k → ℂ)))
    (hT : ∀ w : Fin k → ℂ, (T (0,w)).1 = 0)
    {f g : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ} {v : (Fin 2 → ℂ) × (Fin k → ℂ)} {α β : ℂ}
    (hg : DifferentiableAt ℂ g (T v)) (hs : fiberGradient g (T v) = 0)
    (he : f =ᶠ[𝓝 v] fun u ↦ α*g (T u)+β) : fiberGradient f v = 0 := by
  have H := ((hg.hasFDerivAt.comp v T.hasFDerivAt).const_mul α).add_const β
  ext1 i
  change (fderiv ℂ f v) (0,Pi.single i 1) = 0
  rw [he.fderiv_eq]
  rw [show fderiv ℂ (fun u ↦ α*g (T u)+β) v = _ from H.fderiv]
  let w := T (0,Pi.single i 1)
  have hw : w = (0,w.2) := Prod.ext (hT _) rfl
  change α*((fderiv ℂ g (T v)) w) = 0
  rw [hw,fderiv_hard_eq_zero hs,mul_zero]

def softFrameMap (k : ℕ) (T : ChartFrame 2) :
    ((Fin 2 → ℂ) × (Fin k → ℂ)) →L[ℂ] ((Fin 2 → ℂ) × (Fin k → ℂ)) :=
  ((complexFrame T).comp (ContinuousLinearMap.fst ℂ _ _)).prod (ContinuousLinearMap.snd ℂ _ _)

theorem complexFrame_norm_of_real_bound {k : ℕ} (T : ChartFrame k) {D : ℝ} (hD : 0 ≤ D)
    (hT : ∀ w, ‖T w‖ ≤ D*‖w‖) (w : Fin k → ℂ) : ‖complexFrame T w‖ ≤ (k:ℝ)*D*‖w‖ := by
  apply complexFrame_bound T _ hD
  intro i j
  have H := hT (Pi.single j (1:ℝ))
  rw [Pi.norm_single,norm_one,mul_one] at H
  exact (norm_le_pi_norm _ i).trans H

theorem binaryComplexRow_add_const_of_germ {f g : (Fin 2 → ℂ) → ℂ} {z : Fin 2 → ℂ} (κ : ℂ)
    (he : f =ᶠ[𝓝 z] fun u ↦ g u+κ) (hg : AnalyticAt ℂ g z) (i : Fin 12) :
    binaryComplexRow i f z = binaryComplexRow i g z := by
  let l := binaryJetAxes i
  have hk : l.length ≠ 0 := by
    have H := (binaryJetDegree_le i).1
    simpa only [l,binaryJetAxes,binaryRowAxes,List.length_append,List.length_replicate,binaryJetDegree]
      using (show binaryJetDegree i ≠ 0 by omega)
  have H := (he.iteratedFDeriv (𝕜 := ℂ) l.length).eq_of_nhds
  change iteratedFDeriv ℂ l.length f z = iteratedFDeriv ℂ l.length (g+fun _ ↦ κ) z at H
  rw [iteratedFDeriv_add_apply hg.contDiffAt contDiffAt_const,iteratedFDeriv_const_of_ne hk,Pi.zero_apply,add_zero] at H
  unfold binaryComplexRow
  dsimp only
  rw [show iteratedFDeriv ℂ (binaryJetAxes i).length f z = _ from H]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
