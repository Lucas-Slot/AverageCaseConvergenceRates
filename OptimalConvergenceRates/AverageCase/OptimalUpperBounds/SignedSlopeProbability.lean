import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSlopeFiber
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedShellProbability

/-! Simultaneous fixed-flag estimate for the actual slope window and all
twelve true higher Taylor coefficients. The center and the gradient window
may depend on every nonlinear coefficient. -/

noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signed_slope_probability (h d : ℕ) (hd : 4 ≤ 2*d) {c B R t H J M Q V δ P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hP : 0 ≤ P₀) (L₀ : ℝ) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ {l r j A L : ℝ}, 0 < l → (hr : 0 < r) → (hj : 0 < j) → 0 < A → 0 < L →
      ∀ (C e : ℝ), r/l ≤ η → r/(l*j)*(1+j+|e|)*(P₀+5) ≤ η →
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ L₀ →
      let f := softFlagEmbedding h
      let i := slopeIndexEquiv (by omega : 1 ≤ 2*d) f
      ∀ (x : Fin 2 → ℝ), ‖x‖ ≤ P₀ →
      ∀ (W : (slopeJetRemainder hd f → ℝ) → Set (Fin 12 → ℝ))
        (E : Set (TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) f → ℝ))) (G : ℝ≥0∞),
      MeasurableSet E →
      (∀ z ∈ E, SignedShellSection hd p U l hr hδ hj c B R t H J M Q V C A e x W z) →
      (∀ z ∈ positiveSlopeSupport E, ∃ (q y : Fin 2 → ℝ) (W₀ : Set (Fin 2 → ℝ)),
        ‖q+L • y‖ ≤ P₀ ∧ volume W₀ ≤ G ∧ ∀ v, (v,z) ∈ E →
          SignedSlopeSection (by omega) p U l hδ hr hj c B R t H J M Q V A e L q y W₀ (v,z)) →
      law ((3+h)+1) (2*d) ((fun F ↦ splitTiltJet i (projectiveTaylorBlock le_rfl p U F)) ⁻¹' E)
        ≤ ENNReal.ofReal D * (ENNReal.ofReal (δ^2*A^2*r^6*j*L^6/4) * G *
          (ENNReal.ofReal ((2^12*δ^14)⁻¹*r^10*A^12*j^19) * (2 * ∫⁻ y, volume (W y)))) := by
  obtain ⟨ηs,hs,Hs⟩ := signed_slope_fiber_volume h hJ hR ht hH
  obtain ⟨ηj,hj,Hj⟩ := projected_jet_window_volume (c := c) (L := L₀) h d hd hδ hR ht hJ hM hP
  obtain ⟨D,hD,Hd⟩ := uniform_projectiveTaylorBlock_volume (n := 3+h) (d := d) (le_rfl : 2*d ≤ 2*d) L₀
  refine ⟨min ηs ηj,D,lt_min hs hj,hD,?_⟩
  intro l r j A L hl hr hj hA hL C e hσ hscale p U hp f i x hx W E G hE hstop hgrad
  let Y := positiveSlopeSupport E
  have hY : MeasurableSet Y := measurableSet_positiveSlopeSupport hE
  let k := ENNReal.ofReal (δ^2*A^2*r^6*j*L^6/4)
  let m := ENNReal.ofReal ((2^12*δ^14)⁻¹*r^10*A^12*j^19)
  have hvol : volume E ≤ (k*G)*volume Y := by
    change (volume.prod volume) E ≤ _
    rw [Measure.prod_apply_symm hE]
    calc _ ≤ ∫⁻ z, Y.indicator (fun _ ↦ k*G) z := by
           apply lintegral_mono
           intro z
           by_cases hz : z ∈ Y
           · rw [indicator_of_mem hz]
             obtain ⟨q,y,W₀,hxy,hW,H⟩ := hgrad z hz
             exact (Hs (by omega) p U hl hδ hr hj hA hL c B M Q V e q y hP hxy
               (hσ.trans (min_le_left ..)) (hscale.trans (min_le_left ..)) z _ W₀ H).trans
                 (mul_le_mul_of_nonneg_left hW bot_le)
           · rw [indicator_of_notMem hz]
             exact le_of_not_gt hz
         _ = _ := by rw [lintegral_indicator hY,setLIntegral_const]
  have hnl : volume Y ≤ m * (2*∫⁻ y, volume (W y)) := by
    apply (Hj hp Y hY (fun y ↦ m*(2*volume (W y)))
      (signed_projected_jet_window hd p U hl hr hj hA hδ hP c B R t H J M Q V C e
        (hσ.trans (min_le_right ..)) (hscale.trans (min_le_right ..)) x hx W E hstop)).trans_eq
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ (by norm_num)]
  apply (Hd p U hp _ ((splitTiltJet i).measurable hE)).trans
  rw [(splitTiltJet_preserving i).measure_preimage hE.nullMeasurableSet]
  exact mul_le_mul_of_nonneg_left (hvol.trans (mul_le_mul_of_nonneg_left hnl bot_le)) bot_le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
