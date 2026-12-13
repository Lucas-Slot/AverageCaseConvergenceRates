import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPhysicalMap
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledGraphInverse

/-! Product coordinates identify the original flag order with two soft
slots followed by the middle axis and the remaining hard axes. -/

noncomputable section
open Set Metric Complex Finset
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def hardFlagIndex (h : ℕ) : HardFlagAxis h ≃ Fin (1+h) :=
  (Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin h))).trans finSumFinEquiv

theorem flagProductSize (h : ℕ) : 3 + h = 2 + (1 + h) := by omega

def castCoordinates {n m : ℕ} (e : n = m) : (Fin n → ℂ) ≃L[ℂ] (Fin m → ℂ) := by
  subst m
  exact ContinuousLinearEquiv.refl ℂ _

theorem castCoordinates_apply {n m : ℕ} (e : n = m) (z : Fin n → ℂ) (i : Fin m) :
    castCoordinates e z i = z (Fin.cast e.symm i) := by subst m; rfl

theorem norm_castCoordinates {n m : ℕ} (e : n = m) (z : Fin n → ℂ) :
    ‖castCoordinates e z‖ = ‖z‖ := by subst m; rfl

theorem flagProduct_soft (h : ℕ) (i : Fin 2) :
    Fin.cast (flagProductSize h).symm (Fin.castAdd (1+h) i) = flagAxisEquiv h (.inl i) := Fin.ext rfl

theorem flagProduct_hard (h : ℕ) (i : HardFlagAxis h) :
    Fin.cast (flagProductSize h).symm (Fin.natAdd 2 (hardFlagIndex h i)) = flagAxisEquiv h (.inr i) := by
  cases i with
  | inl i => cases i; rfl
  | inr i =>
    apply Fin.ext
    change 2 + (1 + i.val) = 3 + i.val
    omega

def sampledHardGraph {h : ℕ} (B : (HardFlagAxis h → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    (Fin (1+h) → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  rectangularFrame fun i j ↦ B (Pi.single ((hardFlagIndex h).symm j) 1) i

theorem sampledHardGraph_norm {h : ℕ} (B : (HardFlagAxis h → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    {D : ℝ} (hD : 0 ≤ D) (hB : ∀ v, ‖B v‖ ≤ D * ‖v‖) :
    ‖sampledHardGraph B‖ ≤ ((1+h : ℕ) : ℝ) * D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ((1+h : ℕ) : ℝ) * D * ‖v‖)).mpr
  intro i
  apply rectangularFrame_bound _ _ _ hD
  intro j
  exact (norm_le_pi_norm _ i).trans (by simpa [Pi.norm_single] using hB (Pi.single ((hardFlagIndex h).symm j) (1 : ℝ)))

theorem sampledHardGraph_real {h : ℕ} (B : (HardFlagAxis h → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (v : HardFlagAxis h → ℝ) :
    sampledHardGraph B (realSlice (fun j ↦ v ((hardFlagIndex h).symm j))) = realSlice (B v) := by
  have he : v = ∑ j : HardFlagAxis h, v j • Pi.single j (1 : ℝ) := by
    ext1 j
    simp [Finset.sum_apply,Pi.single_apply]
  ext1 i
  rw [sampledHardGraph,rectangularFrame_apply]
  change _ = (B v i : ℂ)
  conv_rhs => rw [he,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,realSlice]
  rw [← (hardFlagIndex h).sum_comp]
  simp [mul_comm]

theorem sampled_product_real {h : ℕ} (B : (HardFlagAxis h → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (v : HardFlagAxis h → ℝ) :
    castCoordinates (flagProductSize h) (realSlice (reindexFlag h (Sum.elim (B v) v))) =
      hardGraphEmbedding (sampledHardGraph B) (realSlice (fun j ↦ v ((hardFlagIndex h).symm j))) := by
  ext1 i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [castCoordinates_apply,flagProduct_soft,(hardGraphEmbedding_values ..).1,sampledHardGraph_real]
    simp [realSlice,reindexFlag]
  · obtain ⟨j,rfl⟩ := (hardFlagIndex h).surjective j
    rw [castCoordinates_apply,flagProduct_hard,(hardGraphEmbedding_values ..).2]
    simp [realSlice,reindexFlag]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
