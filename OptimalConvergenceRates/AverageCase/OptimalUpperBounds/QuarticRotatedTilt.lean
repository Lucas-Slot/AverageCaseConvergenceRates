import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PackedQuarticRotation

/-! The exact soft inverse equation commutes with the contracted planar
rotation, including the projective denominator. -/

noncomputable section

open Set Metric Complex Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def contractedFlagMap (h : ℕ) (T : ChartFrame 2) :=
  (1/2 : ℂ) • complexFrame (softFlagRotation h T)

def expandedFlagMap (h : ℕ) (T : ChartFrame 2) :=
  (2 : ℂ) • complexFrame (softFlagRotation h T).symm

theorem expanded_contractedFlagMap {h : ℕ} (T : ChartFrame 2) (z : Fin (3+h) → ℂ) :
    expandedFlagMap h T (contractedFlagMap h T z) = z := by
  simp [expandedFlagMap, contractedFlagMap, complexFrame_symm_apply, smul_smul]

theorem contracted_expandedFlagMap {h : ℕ} (T : ChartFrame 2) (z : Fin (3+h) → ℂ) :
    contractedFlagMap h T (expandedFlagMap h T z) = z := by
  have H := complexFrame_symm_apply (softFlagRotation h T).symm z
  simpa [contractedFlagMap, expandedFlagMap, smul_smul] using H

theorem contractedFlagMap_pack {h : ℕ} (T : ChartFrame 2) (v : Fin 2 → ℂ) (w : Fin (1+h) → ℂ) :
    contractedFlagMap h T (packFlagProduct h (v,w)) =
      packFlagProduct h ((1/2 : ℂ) • complexFrame T v, (1/2 : ℂ) • w) := by
  change (1/2 : ℂ) • complexFrame _ (packFlagProduct h (v,w)) = _
  rw [complex_softFlagRotation_pack, ← map_smul]
  rfl

theorem expandedFlagMap_pack {h : ℕ} (T : ChartFrame 2) (v : Fin 2 → ℂ) (w : Fin (1+h) → ℂ) :
    expandedFlagMap h T (packFlagProduct h (v,w)) =
      packFlagProduct h ((2 : ℂ) • complexFrame T.symm v, (2 : ℂ) • w) := by
  have H := expanded_contractedFlagMap T (packFlagProduct h ((2 : ℂ) • complexFrame T.symm v, (2 : ℂ) • w))
  rw [contractedFlagMap_pack] at H
  simpa [smul_smul, show complexFrame T (complexFrame T.symm v) = v by
    simpa using complexFrame_symm_apply T.symm v] using H

theorem contractedFlagMap_bounds {h : ℕ} (i : Fin 5) (z : Fin (3+h) → ℂ) :
    ‖contractedFlagMap h (quarticTestRotation i) z‖ ≤ ‖z‖ ∧
      ‖expandedFlagMap h (quarticTestRotation i) z‖ ≤ 4*‖z‖ := by
  obtain ⟨⟨v,w⟩, rfl⟩ := (packFlagProduct h).surjective z
  rw [contractedFlagMap_pack, expandedFlagMap_pack, norm_packFlagProduct, norm_packFlagProduct, norm_packFlagProduct]
  simp only [Prod.norm_def, norm_smul, norm_div, norm_one, Complex.norm_ofNat]
  obtain ⟨hf, hi⟩ := quarticTestRotation_complex_bound i v
  constructor
  · exact max_le ((by linarith only [hf] : (1/(2:ℝ))*‖complexFrame (quarticTestRotation i) v‖ ≤ ‖v‖).trans
      (le_max_left ..)) ((by linarith [norm_nonneg w] : (1/(2:ℝ))*‖w‖ ≤ ‖w‖).trans (le_max_right ..))
  · apply max_le
    · nlinarith only [hi, (le_max_left ‖v‖ ‖w‖)]
    · nlinarith only [norm_nonneg w, (le_max_right ‖v‖ ‖w‖)]

private theorem tiltError_pack {h : ℕ} (d : ℕ) (p : Fin (3+h) → ℝ)
    (V : (Fin (3+h) → ℂ) →L[ℂ] (Fin (3+h) → ℂ)) (v : Fin 2 → ℂ) (w : Fin (1+h) → ℂ) :
    let z := packFlagProduct h (v,w)
    let c := -((∑ j, (V z j)^2)/chartDenominator (realSlice p + V z))^d
    tiltError d (univ.map (softFlagEmbedding h)) p V z =
      packFlagProduct h (c • v,0) := by
  intro z c
  ext1 k
  obtain ⟨j,rfl⟩ := (flagAxisEquiv h).surjective k
  cases j with
  | inl j =>
    have hj : flagAxisEquiv h (.inl j) ∈ univ.map (softFlagEmbedding h) := mem_map.mpr ⟨j,mem_univ _,rfl⟩
    rw [tiltError, if_pos hj, (packFlagProduct_axes _).1 j, show z _ = _ from (packFlagProduct_axes _).1 j]
    change -(v j * _) = -_ * v j
    ring
  | inr j =>
    have hj : flagAxisEquiv h (.inr j) ∉ univ.map (softFlagEmbedding h) := by
      rintro H
      obtain ⟨i,_,hi⟩ := mem_map.mp H
      have he : (Sum.inl i : FlagAxis h) = Sum.inr j := (flagAxisEquiv h).injective hi
      contradiction
    rw [tiltError, if_neg hj, (packFlagProduct_axes _).2 j]
    rfl

theorem contractedFlagMap_tilt {h : ℕ} (T : ChartFrame 2) (d : ℕ) (p : Fin (3+h) → ℝ)
    (V : (Fin (3+h) → ℂ) →L[ℂ] (Fin (3+h) → ℂ)) (z : Fin (3+h) → ℂ) :
    let L := contractedFlagMap h T
    let s := univ.map (softFlagEmbedding h)
    L (tiltError d s p (V.comp L) z) = tiltError d s p V (L z) := by
  intro L s
  obtain ⟨⟨v,w⟩, rfl⟩ := (packFlagProduct h).surjective z
  rw [show L (packFlagProduct h (v,w)) = _ from contractedFlagMap_pack .., tiltError_pack, tiltError_pack,
    contractedFlagMap_pack]
  simp only [ContinuousLinearMap.comp_apply, L, contractedFlagMap_pack, map_smul, smul_zero]
  exact congrArg (packFlagProduct h) (Prod.ext (smul_comm (1 / 2 : ℂ) _ _) rfl)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
