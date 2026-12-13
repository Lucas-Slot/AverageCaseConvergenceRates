import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledBlockFrame
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledSoftColumns
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TerminalParentGraph

/-! The exact change from the sampled projective frame to the original
parent metric. The soft disk and hard graph describe the same physical
objective at every real point of the sampled product chart. -/

noncomputable section
open Set Metric Complex Matrix Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_parent_displacement {h : ℕ} {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (u : PhysicalFlagSample h) (K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
    (hK : ∀ j, K (Pi.single j 1) = (1/2 : ℝ) • Pi.single j 1 + u (some j))
    (J : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
    (B : (HardFlagAxis h → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (d : Fin (3+h) → ℝ) (hd : ∀ i, 0 < d i) (hs : ∀ j, d (flagAxisEquiv h (.inl j)) = a)
    (hH : ∀ w i, (sampledHardMatrix u).mulVec (J w) (.inr i) = d (flagAxisEquiv h (.inr i)) * w i)
    (hS : ∀ w i, (sampledHardMatrix u).mulVec (J w) (.inl i) = a * B w i)
    (v : FlagAxis h → ℝ) :
    let E := sampledBlockFrame a δ ha.ne' hδ.ne' J
    let w (i : HardFlagAxis h) := v (.inr i)
    let o := realSlice (fun i ↦ reindexFlag h (u none) i / d i / δ)
    let S := rectangularFrame (fun i j ↦ a * reindexFlag h (K (Pi.single (.inl j) 1)) i / d i)
    let b := reindexFlag h (Sum.elim (B w) w)
    o + S (realSlice (fun j ↦ v (.inl j))) + realSlice b =
      fun i ↦ (realSlice (reindexFlag h (u none + K (E v))) i) / ((d i * δ : ℝ) : ℂ) := by
  intro E w o S b
  have href (z : FlagAxis h → ℝ) (j : FlagAxis h) : reindexFlag h z (flagAxisEquiv h j) = z j :=
    congrArg z ((flagAxisEquiv h).symm_apply_apply j)
  ext1 i
  obtain ⟨j,rfl⟩ := (flagAxisEquiv h).surjective i
  let i := flagAxisEquiv h j
  let C (l : Fin 2) := K (Pi.single (.inl l) 1) j
  have hsoft : S (realSlice (fun l ↦ v (.inl l))) i =
      ((a / d i * (∑ l : Fin 2, C l * v (.inl l)) : ℝ) : ℂ) := by
    rw [show S (realSlice (fun l ↦ v (.inl l))) i = _ from rectangularFrame_apply ..,Finset.mul_sum]
    push_cast
    apply sum_congr rfl
    intro l _
    rw [show reindexFlag h (K (Pi.single (.inl l) 1)) i = C l from href _ _]
    change _ = _ * (_ * (v (.inl l) : ℂ))
    push_cast
    simp only [realSlice]
    ring
  have he := sampled_block_expansion ha.ne' hδ.ne' u K hK J v j
  change o i + S _ i + (b i : ℂ) = (reindexFlag h (u none + K (E v)) i : ℂ) / _
  rw [hsoft,show b i = _ from href (Sum.elim (B w) w) j,show reindexFlag h (u none + K (E v)) i = _ from href _ j]
  change ((reindexFlag h (u none) i / d i / δ : ℝ) : ℂ) + _ + _ =
    ((u none j + K (E v) j : ℝ) : ℂ) / ((d i * δ : ℝ) : ℂ)
  rw [show reindexFlag h (u none) i = u none j from href _ _,he]
  norm_cast
  change u none j / d i / δ + a / d i * (∑ l, C l * v (.inl l)) + Sum.elim (B w) w j =
    (u none j + (δ * a * (∑ l, C l * v (.inl l)) + δ * (sampledHardMatrix u).mulVec (J w) j)) / (d i * δ)
  cases j with
  | inl t =>
    rw [hS,show d (flagAxisEquiv h (.inl t)) = a from hs t]
    simp only [Sum.elim_inl]
    field_simp <;> ring
  | inr t =>
    rw [hH]
    simp only [Sum.elim_inr, i]
    field_simp [(hd _).ne'] <;> ring

theorem sampled_parent_value {h : ℕ} (P : StoppingInput (3+h)) (x : Fin (3+h) → ℝ)
    (W V : RealFrame (3+h)) {a δ : ℝ} (hδ : 0 < δ) (d : Fin (3+h) → ℝ) (hd : ∀ i, 0 < d i)
    (hcol : ∀ i, frameColumn V i = d i • frameColumn W i)
    (u : PhysicalFlagSample h) (K E : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
    (v : FlagAxis h → ℝ) (z : Fin (3+h) → ℂ)
    (hz : z = fun i ↦ realSlice (reindexFlag h (u none + K (E v))) i / ((d i * δ : ℝ) : ℂ)) :
    let p := x + W (reindexFlag h (u none))
    let U := (coordinateFlagFrame K).trans W
    let T := coordinateFlagFrame E
    parentChart P a δ x V z = ((a ^ 4)⁻¹ : ℝ) • P.f (realSlice (p + U (T (reindexFlag h v)))) := by
  intro p U T
  rw [hz,parentChart,parentChartMap_undo_widths hδ hd hcol,complexFrame_real]
  have hw : x + W (reindexFlag h (u none + K (E v))) = p + U (T (reindexFlag h v)) := by
    simp [p,U,T,map_add,add_assoc]
  have hsum (y : Fin (3+h) → ℝ) : realSlice x + realSlice y = realSlice (x+y) := by ext i; simp [realSlice]
  rw [hsum,hw]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
