import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryBinaryJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TrueJetBoxVolume

/-! On a convex coefficient fiber the actual stationary rows obey the
volume estimate at a fixed displaced center. The input bound is the
holomorphic error of each normalized physical slot on a larger disk. -/

noncomputable section
open Set Metric Complex Filter Finset MeasureTheory
open scoped Topology ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem finite_input_norm {m n : ℕ} (L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) (hL : ∀ i j, |L (Pi.single j 1) i| ≤ ε) :
    ‖L‖ ≤ (m : ℝ)*ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have he : w = ∑ j : Fin m, w j • Pi.single j (1 : ℝ) := by
    ext1 j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  calc ‖L w i‖ = ‖∑ j : Fin m, w j*L (Pi.single j 1) i‖ := by
         conv_lhs => rw [he,map_sum]
         simp [Finset.sum_apply]
       _ ≤ ∑ j : Fin m, ε*‖w‖ := (norm_sum_le ..).trans (sum_le_sum fun j _ ↦ by
         rw [norm_mul,mul_comm]
         exact mul_le_mul (hL i j) (norm_le_pi_norm w j) (norm_nonneg _) hε)
       _ = _ := by simp [mul_assoc]

theorem stationary_jet_volume {P : ℝ} (hP : 0 ≤ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 2 → ℝ, ‖x‖ ≤ P →
      ∀ {k : ℕ} (f : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ)
        (q : Fin 12 → (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ)
        (G : (Fin 12 → ℂ) × (Fin 2 → ℂ) → (Fin k → ℂ))
        (s E : Set (Fin 12 → ℝ)), Convex ℝ s → E ⊆ s →
        (∀ p ∈ s, AnalyticAt ℂ (coefficientObjective f q) ((realSlice p,realSlice x),G (realSlice p,realSlice x)) ∧
          AnalyticAt ℂ G (realSlice p,realSlice x) ∧
          (∀ᶠ z in 𝓝 (realSlice x), fiberGradient (coefficientObjective f q) ((realSlice p,z),G (realSlice p,z)) = 0) ∧
          ∀ j, let g (z) := q j (z,G (realSlice p,z))
            AnalyticOnNhd ℂ g (ball 0 (P+5)) ∧ ∀ z ∈ ball 0 (P+5), ‖g z-binaryComplexMonomial j z‖ ≤ ε) →
        ∀ W : Set (Fin 12 → ℝ), MapsTo (stationaryBinaryJets f q G x) E W → volume E ≤ 2*volume W := by
  obtain ⟨δ,hδ,hh⟩ := true_jet_target_volume hP
  let ε := δ/192
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro x hx k f q G s E hs hEs H W hbox
  let F := stationaryBinaryJets f q G x
  apply hh x hx s E F hs hEs _ W hbox
  intro p hp
  obtain ⟨hf,hG,hstat,hg⟩ := H p hp
  have hD (i) := stationary_binary_row f q G x p i hf hG hstat
  have hF : DifferentiableAt ℝ F p := differentiableAt_pi.mpr fun i ↦ (hD i).1
  refine ⟨hF,?_⟩
  apply (finite_input_norm _ (show 0 ≤ 16*ε by positivity) _).trans (by dsimp only [ε]; norm_num; linarith)
  intro i j
  have hi := (ContinuousLinearMap.proj i : (Fin 12 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp p hF.hasFDerivAt
  have hit := DFunLike.congr_fun hi.fderiv (Pi.single j 1)
  change fderiv ℝ (fun a ↦ F a i) p (Pi.single j 1) = fderiv ℝ F p (Pi.single j 1) i at hit
  change |fderiv ℝ F p (Pi.single j 1) i - (binaryJetTranslation x).mulVec (Pi.single j 1) i| ≤ _
  rw [←hit,(hD i).2 j]
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite] using
    binary_response_close hε.le x hx (fun z ↦ q j (z,G (realSlice p,z))) i j (hg j).1 (hg j).2

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
