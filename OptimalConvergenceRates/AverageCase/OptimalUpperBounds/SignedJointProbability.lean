import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedJointSection

/-! The two slopes, twelve nonlinear Taylor rows, and remaining mixed
coefficients of the actual signed profile admit a common volume bound.
The output window may couple all coordinates. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signed_joint_probability (h d : ℕ) (hd : 4 ≤ 2*d) {c B R t H J M Q V δ P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hP : 0 ≤ P₀) (L₀ : ℝ) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ {l r j A L : ℝ}, 0 < l → (hr : 0 < r) → (hj : 0 < j) → 0 < A → 0 < L →
      ∀ e : ℝ, r/l ≤ η → r/(l*j)*(1+j+|e|)*(P₀+5) ≤ η →
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ L₀ →
      let f := softFlagEmbedding h
      let i := slopeIndexEquiv (by omega : 1 ≤ 2*d) f
      ∀ (x q y : Fin 2 → ℝ), ‖x‖ ≤ P₀ → ‖q+L • y‖ ≤ P₀ →
      ∀ (E : Set (TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) f → ℝ))) (W : Set (SignedJointOutput h hd)),
      MeasurableSet E → MeasurableSet W →
      (∀ z ∈ E, SignedJointSection hd p U l hr hδ hj c B R t H J M Q V A e L x q y W z) →
      law ((3+h)+1) (2*d) ((fun F ↦ splitTiltJet i (projectiveTaylorBlock le_rfl p U F)) ⁻¹' E)
        ≤ (ENNReal.ofReal D * (ENNReal.ofReal ((2^12*δ^14)⁻¹*r^10*A^12*j^19)*2) *
          ENNReal.ofReal (δ^2*A^2*r^6*j*L^6/4)) * volume W := by
  obtain ⟨ηs,hs,Hs⟩ := signed_joint_fiber_tail h hJ hR ht hH
  obtain ⟨ηj,hj,Hj⟩ := projected_jet_window_volume (c := c) (L := L₀) h d hd hδ hR ht hJ hM hP
  obtain ⟨D,hD,Hd⟩ := uniform_projectiveTaylorBlock_volume (n := 3+h) (d := d) (le_rfl : 2*d ≤ 2*d) L₀
  refine ⟨min ηs ηj,D,lt_min hs hj,hD,?_⟩
  intro l r j A L hl hr hj hA hL e hσ hscale p U hp f i x q y hx hxy E W hE hW hstop
  let k := ENNReal.ofReal (δ^2*A^2*r^6*j*L^6/4)
  let m := ENNReal.ofReal ((2^12*δ^14)⁻¹*r^10*A^12*j^19)
  have tail := Hs hd p U hl hδ hr hj hA hL c B M Q V e x q y hP hx hxy
    (hσ.trans (min_le_left ..)) (hscale.trans (min_le_left ..)) E W hstop
  have hvol : volume E ≤ (m*2)*(k*volume W) := by
    apply joint_window_of_fiber_tails hE hW k (m*2) ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
    intro b hb
    let T := {z | ENNReal.ofReal b < volume ((fun v : TiltPlane ↦ (v,z)) ⁻¹' E)}
    let E' := E ∩ (Prod.snd ⁻¹' T)
    let W' := {j | ENNReal.ofReal b < k*volume ((fun g : Fin 2 → ℝ ↦ (j,g)) ⁻¹' W)}
    have hT : MeasurableSet T := measurableSet_lt measurable_const (measurable_measure_prodMk_right hE)
    have hW' : MeasurableSet W' := measurableSet_lt measurable_const ((measurable_measure_prodMk_left hW).const_mul k)
    have hpos : positiveSlopeSupport E'=T :=
      positiveSlopeSupport_cut E T (fun _ hz ↦ (ENNReal.ofReal_pos.mpr hb).trans hz)
    let W₀ (rem : slopeJetRemainder hd f → ℝ) := (fun j : Fin 12 → ℝ ↦ (rem,j)) ⁻¹' W'
    have hnl := signed_projected_nonlinear_window hd p U hl hr hj hA hδ hP c B R t H J M Q V e
      (hσ.trans (min_le_right ..)) (hscale.trans (min_le_right ..)) x hx W₀ E'
      (fun z hz ↦ tail z hz.1 (ENNReal.ofReal b) hz.2)
    dsimp only at hnl
    rw [hpos] at hnl
    have H := Hj hp T hT (fun rem ↦ m*(2*volume (W₀ rem))) hnl
    change volume T ≤ (m*2)*((volume.prod volume) W')
    rw [Measure.prod_apply hW']
    apply H.trans_eq
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ (by norm_num)]
    exact (mul_assoc ..).symm
  apply (Hd p U hp _ ((splitTiltJet i).measurable hE)).trans
  rw [(splitTiltJet_preserving i).measure_preimage hE.nullMeasurableSet]
  exact (mul_le_mul_of_nonneg_left hvol bot_le).trans_eq (by dsimp only [m,k]; simp only [mul_assoc])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
