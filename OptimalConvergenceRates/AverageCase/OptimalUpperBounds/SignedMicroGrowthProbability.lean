import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedMicroGrowthFiber
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedJointHeightMean

/-! The area lost by failed quadratic growth and the Jacobian of the twelve
nonlinear rows enter the same Gaussian probability. The observable window
may couple these rows to all remaining projective Taylor coordinates. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signed_micro_growth_probability (h d : ℕ) (hd : 4 ≤ 2*d) {c B R t H J M Q V δ P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hP : 0 ≤ P₀) (L₀ : ℝ) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ {l r j A L Y b κ : ℝ}, 0 < l → (hr : 0 < r) → (hj : 0 < j) → 0 < A → 0 < L →
      0 ≤ Y → 0 ≤ b → 0 < κ → κ ≤ 1 → ∀ e : ℝ, r/l ≤ η → r/(l*j)*(1+j+|e|)*(P₀+5) ≤ η →
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ L₀ →
      let f := softFlagEmbedding h
      let i := slopeIndexEquiv (by omega : 1 ≤ 2*d) f
      ∀ x q : Fin 2 → ℝ, ‖x‖ ≤ P₀ → ‖q‖+L*Y ≤ P₀ →
      ∀ (E : Set (TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) f → ℝ)))
        (W : Set ((slopeJetRemainder hd f → ℝ) × (Fin 12 → ℝ))),
      MeasurableSet E → MeasurableSet W →
      (∀ z ∈ E, SignedNonlinearSection hd p U l hr hδ hj c B R t H J M Q V A e x
        (fun rem ↦ (fun u ↦ (rem,u)) ⁻¹' W) z) →
      (∀ z ∈ E, SignedMicroGrowthSection (by omega) p U l hδ hr hj c B R t H J M Q V A e L q Y b κ z) →
      law ((3+h)+1) (2*d) ((fun F ↦ splitTiltJet i (projectiveTaylorBlock le_rfl p U F)) ⁻¹' E)
        ≤ signedJointDensity D δ r j A L * ENNReal.ofReal (8*Real.pi*Y*κ*b) * volume W := by
  obtain ⟨ηs,hs,Hs⟩ := signed_micro_growth_fiber_volume h hJ hR ht hH
  obtain ⟨ηj,hj,Hj⟩ := projected_jet_window_volume (c := c) (L := L₀) h d hd hδ hR ht hJ hM hP
  obtain ⟨D,hD,Hd⟩ := uniform_projectiveTaylorBlock_volume (n := 3+h) (d := d) (le_rfl : 2*d ≤ 2*d) L₀
  refine ⟨min ηs ηj,D,lt_min hs hj,hD,?_⟩
  intro l r j A L Y b κ hl hr hj hA hL hY hb hκ hκ₁ e hσ hscale p U hp f i x q hx hq E W hE hW hrow hgrowth
  let T := positiveSlopeSupport E
  let m := ENNReal.ofReal ((2^12*δ^14)⁻¹*r^10*A^12*j^19)
  let k := ENNReal.ofReal (δ^2*A^2*r^6*j*L^6/4)
  let v := ENNReal.ofReal (8*Real.pi*Y*κ*b)
  have hT : MeasurableSet T := measurableSet_positiveSlopeSupport hE
  have hvol : volume E ≤ (k*v)*volume T := by
    change (volume.prod volume) E ≤ _
    rw [Measure.prod_apply_symm hE]
    calc _ ≤ ∫⁻ z, T.indicator (fun _ ↦ k*v) z := by
             apply lintegral_mono
             intro z
             by_cases hz : z ∈ T
             · rw [indicator_of_mem hz]
               exact Hs (by omega) p U hl hδ hr hj hA hL c B M Q V e q hY hb hκ hκ₁ hq
                 (hσ.trans (min_le_left ..)) (hscale.trans (min_le_left ..)) z _ (fun u hu ↦ hgrowth (u,z) hu)
             · rw [indicator_of_notMem hz]
               exact le_of_not_gt hz
         _ = _ := lintegral_indicator_const hT _
  let W₀ (rem : slopeJetRemainder hd f → ℝ) := (fun u : Fin 12 → ℝ ↦ (rem,u)) ⁻¹' W
  have hnl := signed_projected_nonlinear_window hd p U hl hr hj hA hδ hP c B R t H J M Q V e
    (hσ.trans (min_le_right ..)) (hscale.trans (min_le_right ..)) x hx W₀ E hrow
  have hvolT : volume T ≤ (m*2)*volume W := by
    apply (Hj hp T hT (fun rem ↦ m*(2*volume (W₀ rem))) hnl).trans_eq
    change _ = (m*2)*(volume.prod volume) W
    rw [Measure.prod_apply hW,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ (by norm_num)]
    exact (mul_assoc ..).symm
  apply (Hd p U hp _ ((splitTiltJet i).measurable hE)).trans
  rw [(splitTiltJet_preserving i).measure_preimage hE.nullMeasurableSet]
  apply (mul_le_mul_of_nonneg_left (hvol.trans (mul_le_mul_of_nonneg_left hvolT bot_le)) bot_le).trans_eq
  dsimp only [signedJointDensity,m,k,v]
  ac_rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
