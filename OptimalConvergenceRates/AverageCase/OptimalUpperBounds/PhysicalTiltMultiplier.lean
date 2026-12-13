import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenBlockCoordinates

/-! On real soft-hard coordinates the exact tilt map multiplies both soft
coordinates by a single factor depending only on the physical displacement. -/

noncomputable section
open Set Metric Complex Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def packFlagReal {h : ℕ} (x : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :=
  reindexFlag h (Sum.elim x (w ∘ hardFlagIndex h))

def physicalTiltMultiplier {n : ℕ} (d : ℕ) (p z : Fin n → ℝ) : ℝ :=
  1 - ((∑ j, (z j)^2)/(1+∑ j, (p j+z j)^2))^d

theorem packFlagReal_injective {h : ℕ} {x x' : Fin 2 → ℝ} {w w' : Fin (1+h) → ℝ}
    (H : realSlice (packFlagReal x w) = realSlice (packFlagReal x' w')) : x = x' ∧ w = w' := by
  unfold packFlagReal at H
  rw [← packFlagProduct_real,← packFlagProduct_real] at H
  have he := (packFlagProduct h).injective H
  exact ⟨funext fun i ↦ congrArg Complex.re (congrFun (congrArg Prod.fst he) i),
    funext fun i ↦ congrArg Complex.re (congrFun (congrArg Prod.snd he) i)⟩

theorem physical_tilt_multiplier {h d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :
    let slots := univ.map (softFlagEmbedding h)
    let z := packFlagReal v w
    realSlice z + tiltError d slots p (complexFrame U) (realSlice z) =
      realSlice (packFlagReal (physicalTiltMultiplier d p (U z) • v) w) := by
  intro slots z
  ext1 i
  rw [tiltError_real_coordinates hd]
  obtain ⟨j,rfl⟩ := (flagAxisEquiv h).surjective i
  cases j with
  | inl j =>
    have hj : flagAxisEquiv h (.inl j) ∈ slots := mem_map.mpr ⟨j,mem_univ _,rfl⟩
    rw [if_pos hj,exactTiltCoordinate_physical]
    change _ = ((packFlagReal _ _ _ : ℝ) : ℂ)
    congr 1
    simp [z,packFlagReal,reindexFlag,physicalTiltMultiplier,smul_eq_mul,mul_comm]
  | inr j =>
    have hj : flagAxisEquiv h (.inr j) ∉ slots := by
      intro hh
      obtain ⟨i,_,hi⟩ := mem_map.mp hh
      have he : (Sum.inl i : FlagAxis h) = Sum.inr j := (flagAxisEquiv h).injective hi
      cases he
    rw [if_neg hj]
    change ((packFlagReal v w _ : ℝ) : ℂ) = ((packFlagReal _ w _ : ℝ) : ℂ)
    simp [packFlagReal,reindexFlag]

theorem packFlagReal_norm {h : ℕ} (v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :
    ‖realSlice (packFlagReal v w)‖ = max ‖v‖ ‖w‖ := by
  change ‖realSlice (reindexFlag h _)‖ = _
  rw [←packFlagProduct_real,norm_packFlagProduct,Prod.norm_def,norm_realSlice_eq,norm_realSlice_eq]

theorem exact_block_change {h d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    {a b δ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hδ : δ ≠ 0)
    (N N' : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (x v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :
    let E := coordinateFlagFrame (sampledBlockFrame a δ ha hδ N)
    let E' := coordinateFlagFrame (sampledBlockFrame b δ hb hδ N')
    let T := hardBlockChange N N'
    let z := realSlice (packFlagReal v w)
    let z' := realSlice (packFlagReal ((a/b) • v) (T w))
    let slots := univ.map (softFlagEmbedding h)
    z + tiltError d slots p (complexFrame (E.trans U)) z = realSlice (packFlagReal x w) →
    z' + tiltError d slots p (complexFrame (E'.trans U)) z' = realSlice (packFlagReal ((a/b) • x) (T w)) := by
  intro E E' T z z' slots he
  have h₁ := physical_tilt_multiplier hd p (E.trans U) v w
  have h₂ := physical_tilt_multiplier hd p (E'.trans U) ((a/b) • v) (T w)
  have he' := (packFlagReal_injective (h₁.symm.trans he)).1
  have hd' := congrArg U (physicalBlockPoint_change ha hb hδ N N' v w)
  change (E.trans U) (packFlagReal v w) = (E'.trans U) (packFlagReal ((a/b) • v) (T w)) at hd'
  refine h₂.trans ?_
  rw [←hd',←he', smul_comm (physicalTiltMultiplier _ _ _) (a/b)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
