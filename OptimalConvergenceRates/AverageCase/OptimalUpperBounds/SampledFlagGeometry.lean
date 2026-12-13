import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFiberJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledSoftColumns

/-! Simultaneous geometry of the sampled physical flags. The same soft
and hard column maps give the normalized jets, the physical change of
variables, and the Schur inverse on the terminal surface. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def SampledFlagGeometry {h : ℕ} (u : PhysicalFlagSample h) (a σ A D H₀ : ℝ)
    (d : Fin (3+h) → ℝ) (o : Fin (3+h) → ℂ) (K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
    (J : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
    (B : (HardFlagAxis h → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) : Prop :=
  (∀ j, K (Pi.single j 1) = (1/2 : ℝ) • Pi.single j 1 + u (some j)) ∧
  (∀ v, ‖K v‖ ≤ ‖v‖) ∧ (∀ v, ‖K.symm v‖ ≤ 4*‖v‖) ∧
  (∀ v, ‖J v‖ ≤ 4*H₀*a*‖v‖) ∧ ‖sampledHardGraph B‖ ≤ ((1+h : ℕ) : ℝ)*H₀ ∧
  (∀ v i, (sampledHardMatrix u).mulVec (J v) (.inr i) = d (flagAxisEquiv h (.inr i))*v i) ∧
  (∀ v i, (sampledHardMatrix u).mulVec (J v) (.inl i) = a*B v i) ∧
  let S := rectangularFrame (fun i j ↦ a * reindexFlag h (K (Pi.single (.inl j) 1)) i / d i)
  let S' := (castCoordinates (flagProductSize h)).toContinuousLinearMap.comp S
  (∀ v, ‖o+S v‖ ≤ D*(σ+‖v‖)) ∧
  (∀ v (i : Fin (3+h)), 2 ≤ i.val → ‖(o+S v) i‖ ≤ D*(σ+‖v‖)^2) ∧
  (∀ v, ‖softProjection (1+h) (S' v) - (1/2 : ℂ) • v‖ ≤ (1/4 : ℝ)*‖v‖) ∧
  ∀ v, ‖hardProjection (1+h) (S' v)‖ ≤ (2 * Real.sqrt A * σ) * ‖v‖

theorem sampled_flag_geometry {h : ℕ} {P : StoppingInput (3+h)} {T : StoppingInput 2}
    {x : Fin (3+h) → ℝ} {W : RealFrame (3+h)} {c L A r s δ η : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ)
    (H : StoppedFlagAt P x W L A r s) (Hb : HardBlockAt P T x W c)
    (hη : 0 ≤ η) (hη' : 2*η ≤ 1/4) (hdim : (Fintype.card (FlagAxis h) : ℝ)*η ≤ 1/4)
    {u : PhysicalFlagSample h} (hu : u ∈ flagSamplingBox h η r s) :
    let a : ℝ := T.L
    let d := parentWidth a (fun i ↦ frameJet P x W (secondAxes i i))
    let σ := r/a
    let D := 2+δ⁻¹+2*Real.sqrt A*(1+δ⁻¹)
    let H₀ := max 1 (Real.sqrt ((3/4 : ℝ)*c))⁻¹
    let o := realSlice (fun i ↦ reindexFlag h (u none) i / d i / δ)
    σ ≤ 1 →
      ∃ (K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
        (J : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
        (B : (HardFlagAxis h → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
        SampledFlagGeometry u a σ A D H₀ d o K J B := by
  intro a d σ D H₀ o hσ
  have ha : 0 < a := T.radius_pos
  have hσ₀ : 0 ≤ σ := div_nonneg hr ha.le
  have hH₀ : 0 ≤ H₀ := zero_le_one.trans (le_max_left ..)
  obtain ⟨K,hK,hn,hi,hdisks⟩ := sampled_parent_flag hc hA hr hrs hs hs' hδ H Hb hη
    (by linarith) hdim hu hσ
  have hd := parentWidth_estimates ha (show 0 < (3/4 : ℝ)*c by positivity)
    (fun j ↦ frameJet P x W (secondAxes j j)) Hb.diagonal
  obtain ⟨J,B,hJB⟩ := sampled_hard_plane hu hr hrs hs hs' hη hdim ha hH₀
    (fun i ↦ d (flagAxisEquiv h (.inr i))) (fun i ↦ ⟨(hd _).1,(hd _).2.1⟩)
  have hc' := sampled_soft_columns hc hA hr hrs hs hs' H Hb hη hη' hu K hK
  refine ⟨K,J,B,hK,hn,hi,fun v ↦ (hJB v).1,sampledHardGraph_norm B hH₀ (fun v ↦ (hJB v).2.1),
    fun v ↦ (hJB v).2.2.1,fun v ↦ (hJB v).2.2.2,hdisks.1,hdisks.2.1,?_,?_⟩
  · intro v
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1/4 : ℝ)*‖v‖)).mpr
    intro i
    change ‖castCoordinates (flagProductSize h) _ (Fin.castAdd (1+h) i) - (1/2 : ℂ)*v i‖ ≤ _
    rw [castCoordinates_apply,flagProduct_soft]
    exact hc'.1 v i
  · intro v
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (2 * Real.sqrt A * σ) * ‖v‖)).mpr
    intro i
    change ‖castCoordinates (flagProductSize h) _ (Fin.natAdd 2 i)‖ ≤ _
    rw [castCoordinates_apply]
    apply hc'.2 v _
    simp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
