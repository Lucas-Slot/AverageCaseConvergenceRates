import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedShellProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SelectedVertexProbability

/-! Joint slope and Taylor probability at a moving vertex of a signed
chart. The mixed variables may determine the measurable window of
centered Taylor coefficients. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signed_selected_vertex_probability (h d : ℕ) (hd : 4 ≤ 2*d) {c B R t H J M Q V δ P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hP : 0 ≤ P₀) (L : ℝ) :
    ∃ γ s₀ η C D : ℝ, 0 < γ ∧ 0 < s₀ ∧ 0 < η ∧ 0 < D ∧
      ∀ {l r b j A shear : ℝ}, 0 < l → l ≤ 1 → (hr : 0 < r) → r/(γ*l) ≤ s₀ → 0 ≤ b →
        (hj : 0 < j) → 0 < A → r/l ≤ η → r/(l*j)*(1+j+|shear|)*(P₀+5) ≤ η →
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ L →
      let f := softFlagEmbedding h
      let e := slopeIndexEquiv (by omega : 1 ≤ 2*d) f
      let Z (F : Form ((3+h)+1) (2*d)) := splitTiltJet e (projectiveTaylorBlock le_rfl p U F)
      let ρ := δ*r^3/(2*γ^4)
      ∀ (S : Set (Form ((3+h)+1) (2*d)))
        (E : Set ((TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) f → ℝ)) × (Fin 2 → ℝ))),
        MeasurableSet E → ∀ {ε : ℝ}, 0 < ε →
        (∀ F ∈ S, ∃ z : Fin 2 → ℝ, closedBall z ε ⊆ Prod.mk (Z F) ⁻¹' E) →
        ∀ (W : Set (((Fin 2 → ℝ) × (slopeJetRemainder hd f → ℝ)) × (Fin 12 → ℝ))), MeasurableSet W →
        (∀ z x, (z,x) ∈ E → ‖x‖ ≤ P₀ ∧ ‖z.1‖ ≤ ρ*b ∧
          SignedShellSection hd p U l hr hδ hj c B R t H J M Q V C A shear x
            (fun y ↦ Prod.mk (x,y) ⁻¹' W) z) →
        ∀ K : ℝ≥0∞, (∫⁻ y, ∫⁻ x, volume (Prod.mk (x,y) ⁻¹' W)) ≤ ENNReal.ofReal ((2*ε)^2)*K →
          law ((3+h)+1) (2*d) S ≤ ENNReal.ofReal
            (D*ρ^2*(r/(γ*l))*b * ((2^12*δ^14)⁻¹*r^10*A^12*j^19) * 2)*K := by
  obtain ⟨γ,s₀,η,C,D,hγ,hs₀,hη,hD,Hs⟩ :=
    signed_shell_probability (c := c) (B := B) h d hd hδ hR ht hH hJ hM hQ hV hP L
  refine ⟨γ,s₀,η,C,D,hγ,hs₀,hη,hD,?_⟩
  intro l r b j A shear hl hl₁ hr hrs hb hj hA hsmall hframe p U hp f e Z ρ S E hE ε hε hthick W hW hw K hbudget
  let μ := law ((3+h)+1) (2*d)
  have hZ : Measurable Z := by
    change Measurable (fun F ↦ splitTiltJet e (projectiveTaylorBlock le_rfl p U F))
    simp_rw [←fullTaylorCoordinates_apply]
    exact (splitTiltJet e).measurable.comp
      (fullTaylorCoordinates p U).toLinearMap.continuous_of_finiteDimensional.measurable
  let E' := (fun z : Form ((3+h)+1) (2*d) × (Fin 2 → ℝ) ↦ (Z z.1,z.2)) ⁻¹' E
  have hE' : MeasurableSet E' := hE.preimage ((hZ.comp measurable_fst).prodMk measurable_snd)
  apply selected_vertex_mass μ S E' hE' hε hthick
  rw [Measure.prod_apply_symm hE']
  let c₀ := D*ρ^2*(r/(γ*l))*b
  let c₁ := (2^12*δ^14)⁻¹*r^10*A^12*j^19
  let w (x : Fin 2 → ℝ) (y : slopeJetRemainder hd f → ℝ) := volume (Prod.mk (x,y) ⁻¹' W)
  have hfixed (x : Fin 2 → ℝ) : μ ((fun F ↦ (Z F,x)) ⁻¹' E) ≤ ENNReal.ofReal (c₀*c₁*2)*(∫⁻ y, w x y) := by
    let Ex := (fun z ↦ (z,x)) ⁻¹' E
    by_cases hne : Ex.Nonempty
    · obtain ⟨z,hz⟩ := hne
      have hh := Hs hl hl₁ hr hrs hb hj hA hsmall hframe p U hp x (hw z x hz).1
        (fun y ↦ Prod.mk (x,y) ⁻¹' W) Ex (measurable_prodMk_right hE)
        (fun z hz ↦ (hw z x hz).2.1) (fun z hz ↦ (hw z x hz).2.2)
      apply hh.trans_eq
      change ENNReal.ofReal c₀ * (ENNReal.ofReal c₁ * (2 * ∫⁻ y, w x y)) =
        ENNReal.ofReal (c₀*c₁*2) * (∫⁻ y, w x y)
      have hc₀ : 0 ≤ c₀ := by dsimp [c₀,ρ]; positivity
      have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
      rw [ENNReal.ofReal_mul (mul_nonneg hc₀ hc₁),ENNReal.ofReal_mul hc₀]
      norm_num [mul_assoc]
    · have hEmpty : Ex = ∅ := not_nonempty_iff_eq_empty.mp hne
      change μ (Z ⁻¹' Ex) ≤ _
      simp [hEmpty]
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (c₀*c₁*2)*(∫⁻ y, w x y) := lintegral_mono hfixed
       _ = ENNReal.ofReal (c₀*c₁*2)*(∫⁻ y, ∫⁻ x, w x y) := by
             rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
             exact congrArg _ (lintegral_lintegral_swap (measurable_measure_prodMk_left hW).aemeasurable)
       _ ≤ ENNReal.ofReal (c₀*c₁*2)*(ENNReal.ofReal ((2*ε)^2)*K) := mul_le_mul_of_nonneg_left hbudget bot_le
       _ = _ := mul_left_comm ..

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
