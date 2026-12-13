import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFlagParameters

/-! Geometry of a sampled center and frame in a fixed adapted basis. -/

noncomputable section

open Set Metric Finset Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def reindexFlag (h : ℕ) : (FlagAxis h → ℝ) ≃ₗ[ℝ] (Fin (3+h) → ℝ) where
  toFun v i := v ((flagAxisEquiv h).symm i)
  invFun v i := v (flagAxisEquiv h i)
  left_inv v := funext (fun i ↦ congrArg v ((flagAxisEquiv h).symm_apply_apply i))
  right_inv v := funext (fun i ↦ congrArg v ((flagAxisEquiv h).apply_symm_apply i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_reindexFlag {h : ℕ} (v : FlagAxis h → ℝ) : ‖reindexFlag h v‖ = ‖v‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ norm_le_pi_norm v _
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa [reindexFlag] using norm_le_pi_norm (reindexFlag h v) (flagAxisEquiv h i)

def coordinateFlagFrame {h : ℕ} (W : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ)) :=
  ((reindexFlag h).symm.trans W).trans (reindexFlag h)

def adaptedSampleBase {h : ℕ} (x : FlagAxis h → ℝ) (W : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ)) :
    PhysicalFlagSample h
  | none => x
  | some j => W ((1/2:ℝ) • Pi.single j 1)

theorem sample_box_properties {h : ℕ} (x : FlagAxis h → ℝ)
    (W : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ)) {c r a : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (hdim : (Fintype.card (FlagAxis h):ℝ)*c ≤ 1/4) (hr : 0 ≤ r) (hra : r ≤ a)
    (ha : 0 < a) (ha' : a ≤ 1) {u : PhysicalFlagSample h} (hu : u ∈ flagSamplingBox h c r a) :
    let δ := u none
    let s (j : Option (FlagAxis h)) := adaptedSampleBase x W j + W (u j)
    (∀ i, |δ i| ≤ r ∧ axisWeight r a i * |δ i| ≤ r^2) ∧
    ∃ K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ),
      (∀ j, s (some j) = W (K (Pi.single j 1))) ∧ (∀ v, ‖K v‖ ≤ ‖v‖) ∧
      (∀ v, ‖K.symm v‖ ≤ 4*‖v‖) ∧ (∀ i j, |K (Pi.single j 1) i| ≤ 1) ∧
      (∀ i j, axisWeight r a i * |K (Pi.single j 1) i| ≤ axisWeight r a j) := by
  intro δ s
  have H (j) (i) : |u j i| ≤ c*samplingWidth r a j i := by
    have hh := hu j (mem_univ j)
    exact abs_le.mpr ⟨hh.1 i,hh.2 i⟩
  let D : Matrix (FlagAxis h) (FlagAxis h) ℝ := fun i j ↦ u (some j) i
  have hD (i j) : |D i j| ≤ c*columnWidth r a j i := H (some j) i
  obtain ⟨K,hK,hn,hi⟩ := perturbed_frame D hc hdim (fun i j ↦
    (hD i j).trans (mul_le_of_le_one_right hc (flag_column_widths hr hra ha ha' j i).2.1))
  have he (j) : K (Pi.single j 1) = (1/2:ℝ) • Pi.single j 1 + u (some j) := by
    rw [hK]
    congr 1
    ext i
    simp [Matrix.mulVec,dotProduct,D,Pi.single_apply]
  have hev (i j) : K (Pi.single j 1) i = (if i=j then 1/2 else 0) + D i j := by
    rw [he]
    by_cases h : i = j <;> simp [h,Pi.single_apply,D,eq_comm]
  obtain ⟨hw,hw'⟩ := shifted_matrix_weights hr hra ha ha' hc hc' D hD
  constructor
  · intro i
    have h := flag_translation_widths hr hra ha ha' i
    have hδ : |δ i| ≤ translationWidth r a i :=
      (H none i).trans (mul_le_of_le_one_left h.2.1 (by linarith : c ≤ 1))
    exact ⟨hδ.trans h.2.2.1, (mul_le_mul_of_nonneg_left hδ (hr.trans h.1)).trans h.2.2.2⟩
  · exact ⟨K,fun j ↦ by simp [s,adaptedSampleBase,he],hn,hi,
      fun i j ↦ (hev i j).symm ▸ hw i j,fun i j ↦ (hev i j).symm ▸ hw' i j⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
