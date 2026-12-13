import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledFlagGeometry
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledTerminalGraph

/-! Inside each actual sampled chart the original planar terminal surface
has linear soft displacement and quadratic hard displacement. Restriction
of the parent objective to this surface recovers the true terminal residual. -/

noncomputable section
open Set Metric Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_terminal_surface {h : ℕ} {P : StoppingInput (3+h)} {T : StoppingInput 2}
    (x : Fin (3+h) → ℝ) (W V : RealFrame (3+h)) {q J c A δ D H σ : ℝ}
    (hq : q ≤ 1) (hJ : 0 ≤ J) (hc : 0 < c) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hσ : 0 ≤ σ)
    (Hg : TerminalGraphAt P T x W q J) (Hb : HardBlockAt P T x W c)
    (u : PhysicalFlagSample h) (K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
    (B : (HardFlagAxis h → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    let a : ℝ := T.L
    let d := parentWidth a (fun i ↦ frameJet P x W (secondAxes i i))
    let S := rectangularFrame (fun i j ↦ a * reindexFlag h (K (Pi.single (.inl j) 1)) i / d i)
    let o := realSlice (fun i ↦ reindexFlag h (u none) i / d i / δ)
    let b := sampledHardGraph B
    let f (z : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) := ((2/δ^2 : ℝ) : ℂ) * parentChart P a δ x V
      (o + S z.1 + castCoordinates (flagProductSize h).symm (hardGraphEmbedding b z.2))
    let D' := max D (max (2*Real.sqrt A) (((1+h : ℕ) : ℝ)*H))
    let X := 8*(J/δ+D')*(1+D')
    let Y := J/δ+D'+D'*X
    (∀ i, frameColumn V i = d i • frameColumn W i) →
    SampledFlagGeometry u a σ A D H d o K N B →
    (((1+h : ℕ) : ℝ)*H) * (2*Real.sqrt A*σ) ≤ 1/8 →
    ∃ (v : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (w : (Fin 2 → ℂ) → (Fin (1+h) → ℂ)),
      (∀ z, ‖z‖ ≤ q → σ+‖z‖ ≤ 1 → AnalyticAt ℂ v z ∧ AnalyticAt ℂ w z ∧
        ‖v z‖ ≤ X*(σ+‖z‖) ∧ ‖w z‖ ≤ Y*(σ+‖z‖)^2) ∧
      ∀ z : Fin 2 → ℝ, ‖z‖ ≤ q → (∀ i, (v (realSlice z) i).im = 0) ∧
        (∀ i, (w (realSlice z) i).im = 0) ∧
        f (v (realSlice z),w (realSlice z)) = ((2/δ^2 : ℝ) : ℂ) *
          (((a^4)⁻¹ : ℝ) • T.f (realSlice (a • z))) := by
  intro a d S o b f D' X Y hcol hdata hsmall
  obtain ⟨_,_,_,_,hb,_,_,ho,hoh,hsoft,hhard⟩ := hdata
  let e := castCoordinates (flagProductSize h)
  let S' := e.toContinuousLinearMap.comp S
  let o' := e o
  have hD' : D ≤ D' := le_max_left ..
  have hD₁ : 2*Real.sqrt A ≤ D' := (le_max_left ..).trans (le_max_right ..)
  have hD₂ : ((1+h : ℕ) : ℝ)*H ≤ D' := (le_max_right ..).trans (le_max_right ..)
  have hroot : 0 ≤ 2*Real.sqrt A := by positivity
  have hs : ∀ z, S' (fun i ↦ conj (z i)) = fun i ↦ conj (S' z i) := by
    intro z
    ext1 i
    change e (S _) i = conj (e (S z) i)
    simp only [e,castCoordinates_apply,S,rectangularFrame_conj]
  have hb' (z) : b (fun i ↦ conj (z i)) = fun i ↦ conj (b z i) := rectangularFrame_conj _ z
  have h₀ : ‖o'‖ ≤ D'*σ := by
    change ‖castCoordinates _ o‖ ≤ _
    rw [norm_castCoordinates]
    apply le_trans _ (mul_le_mul_of_nonneg_right hD' hσ)
    simpa only [map_zero,add_zero,norm_zero] using ho (0 : Fin 2 → ℂ)
  have h₁ (i : Fin (2+(1+h))) (hi : 2 ≤ i.val) : ‖o' i‖ ≤ D'*σ^2 := by
    change ‖castCoordinates _ o i‖ ≤ _
    rw [castCoordinates_apply]
    apply le_trans _ (mul_le_mul_of_nonneg_right hD' (sq_nonneg _))
    simpa only [map_zero,add_zero,norm_zero] using hoh (0 : Fin 2 → ℂ) (Fin.cast (flagProductSize h).symm i) hi
  obtain ⟨Z,hZ,hR⟩ := terminal_parent_graph hc hδ hq hJ Hg Hb hcol
  let Z' (z : Fin 2 → ℂ) := e (Z z)
  have hZ' (z) (hz : ‖z‖ ≤ q) : AnalyticAt ℂ Z' z ∧ ‖Z' z‖ ≤ J/δ*‖z‖ ∧
      ∀ i : Fin (2+(1+h)), 2 ≤ i.val → ‖Z' z i‖ ≤ J/δ*‖z‖^2 := by
    have hh := hZ z hz
    exact ⟨(e.analyticAt _).comp hh.1,(norm_castCoordinates _ _).le.trans hh.2.1,
      fun i hi ↦ by change ‖castCoordinates _ _ i‖ ≤ _; rw [castCoordinates_apply]; exact hh.2.2 _ hi⟩
  have hZr (z : Fin 2 → ℝ) (hz : ‖z‖ ≤ q) (i) : (Z' (realSlice z) i).im = 0 := by
    obtain ⟨w,hw⟩ := (hR z hz).1
    change (castCoordinates _ (Z (realSlice z)) i).im = 0
    rw [hw,castCoordinates_apply]
    rfl
  obtain ⟨v,w,he,ha,hr⟩ := sampled_terminal_graph hσ (mul_nonneg hroot hσ) (hD.trans hD') (div_nonneg hJ hδ.le)
    S' b (hb.trans hD₂) ((mul_le_mul_of_nonneg_right hb (mul_nonneg hroot hσ)).trans hsmall)
    (mul_le_mul_of_nonneg_right hD₁ hσ) hsoft hhard hs hb' o' h₀ h₁ (fun i ↦ by
      change (castCoordinates _ o i).im = 0; rw [castCoordinates_apply]; rfl) Z' hZ' hZr
  refine ⟨v,w,ha,?_⟩
  intro z hz
  obtain ⟨hv,hw⟩ := hr z hz
  refine ⟨hv,hw,?_⟩
  let y := realSlice z
  have hh : o + S (v y) + castCoordinates (flagProductSize h).symm (hardGraphEmbedding b (w y)) = Z y := by
    apply e.injective
    simp only [map_add]
    have hcast : e (castCoordinates (flagProductSize h).symm (hardGraphEmbedding b (w y))) =
        hardGraphEmbedding b (w y) := by
      ext1 i
      simp [e,castCoordinates_apply]
    rw [hcast]
    exact he y
  change ((2/δ^2 : ℝ) : ℂ) * parentChart P a δ x V _ = _
  rw [hh,(hR z hz).2]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
