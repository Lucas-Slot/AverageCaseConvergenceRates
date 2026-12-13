import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AdaptedFlagSample
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagSlotWeights

/-! Uniform conditioning and coordinate identities for the actual sampled frame. -/

noncomputable section

open Set Metric Finset Matrix
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem flagAxis_weight_reindex {h : ℕ} (r a : ℝ) (i : FlagAxis h) :
    chartAxisWeight r a (flagAxisEquiv h i) = axisWeight r a i := by
  rcases i with t | (_ | t)
  · fin_cases t <;> rfl
  · rfl
  · change chartAxisWeight r a (Fin.natAdd 3 t) = 1
    simp [chartAxisWeight]

theorem reindex_single {h : ℕ} (j : FlagAxis h) :
    reindexFlag h (Pi.single j (1:ℝ)) = Pi.single (flagAxisEquiv h j) 1 := by
  funext i
  obtain ⟨k,rfl⟩ := (flagAxisEquiv h).surjective i
  by_cases hk : j = k <;> simp [reindexFlag,Pi.single_apply,hk]

@[simp] theorem coordinateFlagFrame_reindex {h : ℕ}
    (W : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ)) (v : FlagAxis h → ℝ) :
    coordinateFlagFrame W (reindexFlag h v) = reindexFlag h (W v) := by
  simp [coordinateFlagFrame]

private theorem column_norm {I : Type*} [Fintype I] [DecidableEq I] (j : I) :
    ‖(Pi.single j (1:ℝ) : I → ℝ)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases h : j=i <;> simp [Pi.single_apply,h]

theorem sample_frame_parameters {h : ℕ} (x δ : FlagAxis h → ℝ)
    (W K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ)) (s : PhysicalFlagSample h)
    (hx : s none = x + W δ)
    (hcol : ∀ j, s (some j) = W (K (Pi.single j 1))) :
    physicalFlagParameters s = (frameParameters (reindexFlag h (x+W δ))
      ((coordinateFlagFrame K).trans (coordinateFlagFrame W))).1 := by
  apply Prod.ext
  · exact congrArg (reindexFlag h) hx
  · funext i j
    obtain ⟨k,rfl⟩ := (flagAxisEquiv h).surjective j
    change s (some ((flagAxisEquiv h).symm (flagAxisEquiv h k))) ((flagAxisEquiv h).symm i) =
      coordinateFlagFrame W (coordinateFlagFrame K (Pi.single (flagAxisEquiv h k) 1)) i
    rw [Equiv.symm_apply_apply,hcol,← reindex_single,coordinateFlagFrame_reindex,coordinateFlagFrame_reindex]
    rfl

theorem sampled_frame_domain {h : ℕ} {X L : ℝ} (hX : 0 ≤ X) (hL : 0 ≤ L)
    (x δ : FlagAxis h → ℝ) (hx : ‖x‖ ≤ X) (hδ : ‖δ‖ ≤ 1)
    (W K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
    (hW : ∀ v, ‖W v‖ ≤ L*‖v‖) (hWi : ∀ v, ‖W.symm v‖ ≤ L*‖v‖)
    (hK : ∀ v, ‖K v‖ ≤ ‖v‖) (hKi : ∀ v, ‖K.symm v‖ ≤ 4*‖v‖)
    (s : PhysicalFlagSample h) (hs : s none = x+W δ)
    (hcols : ∀ j, s (some j) = W (K (Pi.single j 1))) :
    s ∈ physicalFlagDomain h (X+4*L+1) := by
  let B := X+4*L+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsn : ∀ j, ‖s j‖ ≤ B := by
    intro j
    cases j with
    | none =>
      rw [hs]
      apply (norm_add_le ..).trans
      linarith [(hW δ).trans (mul_le_of_le_one_right hL hδ)]
    | some j =>
      rw [hcols]
      apply (hW _).trans
      exact (mul_le_of_le_one_right hL ((hK _).trans (column_norm j))).trans (by dsimp [B]; linarith)
  refine ⟨mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hB).mpr hsn),?_⟩
  let U := (coordinateFlagFrame K).trans (coordinateFlagFrame W)
  let p := physicalFlagParameters s
  change p ∈ conditionedCharts _ B
  constructor
  · apply max_le
    · change ‖reindexFlag h (s none)‖ ≤ _
      rw [norm_reindexFlag]
      exact hsn none
    · apply (pi_norm_le_iff_of_nonneg hB).mpr
      intro i
      apply (pi_norm_le_iff_of_nonneg hB).mpr
      intro j
      exact (norm_le_pi_norm (s (some ((flagAxisEquiv h).symm j))) ((flagAxisEquiv h).symm i)).trans
        (hsn (some ((flagAxisEquiv h).symm j)))
  · intro v
    have H := sample_frame_parameters x δ W K s hs hcols
    have he : Matrix.mulVec p.2 v = U v := by
      have hh : v = ∑ j : Fin (3+h), v j • Pi.single j (1:ℝ) := by
        ext i
        simp [Finset.sum_apply,Pi.single_apply]
      funext i
      conv_rhs => rw [hh,map_sum]
      simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change (∑ j, p.2 i j * v j) = _
      apply sum_congr rfl
      intro j _
      rw [show p.2 i j = U (Pi.single j 1) i from congrArg (fun q : AffineParameters _ ↦ q.2 i j) H,mul_comm]
    rw [he]
    obtain ⟨z,rfl⟩ := (reindexFlag h).surjective v
    have hinv := (hKi (K z)).trans (mul_le_mul_of_nonneg_left (by simpa only [W.symm_apply_apply] using hWi (W (K z)) : ‖K z‖ ≤ L*‖W (K z)‖) (by norm_num : (0:ℝ) ≤ 4))
    simp only [LinearEquiv.symm_apply_apply] at hinv
    simp only [U,LinearEquiv.trans_apply,coordinateFlagFrame_reindex,norm_reindexFlag]
    apply hinv.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
