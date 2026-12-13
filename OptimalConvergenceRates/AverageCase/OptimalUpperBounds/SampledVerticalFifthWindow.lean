import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedVerticalFifth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VerticalFifthRemainder

/-! A failed signed bin constrains the sampled flag coordinates via the physical
fifth derivative in its vertical direction. The tolerance is uniform across
the moving frames, amplitudes, widths and shears. -/

noncomputable section

open Set Metric MeasureTheory
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_vertical_fifth_window (h d : ℕ) (hd : 2 ≤ d) {δ c B R t H J M Q V G Z C₀ A₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z) (hC₀ : 0 ≤ C₀) (hA₀ : 0 < A₀)
    (leading : {u : ℝ // 0 < u} := ⟨1,zero_lt_one⟩) :
    ∃ η V₀ D Bf Kf : ℝ, 0 < η ∧ 0 < D ∧ 0 < Bf ∧ 0 < Kf ∧
    ∀ {l a : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {j A : ℝ} (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      ‖F‖ ≤ Z → ‖frameParameters p U‖ ≤ Z → 0 < l → l ≤ a → a ≤ 2*l → a ≤ 1 →
      P.r/a ≤ η → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ A₀ →
      (P.r/a)/(Real.sqrt A*j^3) ≤ η →
      (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) p U F
        (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth P.r a (slotKind k)) →
      let q := (movingRealRows (realChartValue (S.signedProfile P.threshold_pos hj A e)) 0).2.2
      leading.val ≤ q 0 → ‖q‖ ≤ 24 → ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*P.r →
      V₀ ≤ V' → 3+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N →
      let hd' : 4 ≤ 2*d := by omega
      (slopeNonlinearBlocks hd' p U F).2 ∈ verticalFifthRemainder hd' (rationalDenominator d p U) e
        (1+8*C₀) l Bf (D*(Real.sqrt A*j^2)) (retainedFlagWindow h hd' P.r l (4*C₀) Kf) := by
  obtain ⟨η₀,V₀,D₀,hη₀,hD₀,Hfifth⟩ := signed_vertical_fifth (δ := δ) (B := B) (H := H) ht hM hQ hG hA₀ leading
  obtain ⟨Bf,C,hBf,hC,Hraw⟩ := sampled_mixed_fifth_window h d hd (c := c) hR ht hJ hM hV
    (zero_le_one.trans hG) hZ hC₀ hδ
  obtain ⟨Kf,hKf,Hflag⟩ := sampled_retained_flag_window h d (by omega) Z
  let bound := min R (t/8)
  have hbound : 0 < bound := lt_min hR (by positivity)
  let η := min η₀ (min 1 (min (t/4) (bound/(4*(J+1)))))
  have hη : 0 < η := lt_min hη₀ (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  refine ⟨η,V₀,C*D₀,Bf,Kf,hη,mul_pos hC hD₀,hBf,hKf,?_⟩
  intro l a ha p U F P S j A hj hA e hF hp hl hla hal ha₁ hσ he hZ' hratio hbox q hlead hq
    R' V' y N hR' hV' hN hy hfail hd'
  let σ := P.r/a
  have hs : 0 < σ := div_pos P.threshold_pos ha
  have hsm := hσ.trans (min_le_right ..)
  have hs₁ : σ ≤ 1 := hsm.trans (min_le_left ..)
  have hst := (hsm.trans (min_le_right ..)).trans (min_le_left ..)
  have hsb := (hsm.trans (min_le_right ..)).trans (min_le_right ..)
  have hsep : J*σ^2 ≤ bound/4 := by
    have H₁ := (le_div_iff₀ (by positivity : 0 < 4*(J+1))).mp hsb
    have H₂ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs.le hs₁) hJ
    change σ*(4*(J+1)) ≤ bound at H₁
    nlinarith only [H₁,H₂,hs.le]
  let v : Fin 2 → ℝ := ![e,1]
  have hv : ‖v‖ ≤ G := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hG)).mpr
    intro i
    fin_cases i
    · change |e| ≤ G
      linarith only [he,hj]
    · simpa [v] using hG
  have hfifth := Hfifth S hj hA e ha₁ hs₁ he hZ' (hratio.trans (min_le_left ..)) hlead hq hR' hV' hN hy hfail
  obtain ⟨hh,hw⟩ := Hraw S v 1 hF hp hv hl hla hal ha₁ hs₁ hst hsep hbox
  have hf := Hflag p U F hF hp P.threshold_pos.le hl.le ha.le hal hC₀ hbox
  refine ⟨hf,hh,hw.1,hw.2.1,hw.2.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hfifth hC.le).trans_eq (mul_assoc ..).symm

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
