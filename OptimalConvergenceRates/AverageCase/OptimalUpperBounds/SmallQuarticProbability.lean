import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedShellProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SmallQuarticStop

/-! The small-amplitude quartic branch gains twelve powers of the relative
resolution in the nonlinear coefficients and one more in the slope area.
All coefficients belong to the same Gaussian objective. -/

noncomputable section
open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def SmallQuarticShell {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (l r δ : ℝ) (hδ : 0 < δ) (c B R t H J M Q V C W : ℝ)
    (z : TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) (softFlagEmbedding h) → ℝ)) : Prop :=
  ∃ (F : Form ((3+h)+1) (2*d)) (P : StoppingInput (3+h)) (a : ℝ) (ha : 0 < a)
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
    splitTiltJet (slopeIndexEquiv (by omega) (softFlagEmbedding h)) (projectiveTaylorBlock le_rfl p U F) = z ∧
    P.r = r ∧ l ≤ a ∧ a ≤ 2*l ∧ a ≤ 1 ∧
    (¬ ∃ k ≤ 8, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0 C (k+2*(1+h)^2+((3+h)-2))) ∧
    ∃ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt S.b q 0 ∧
      ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 4| ≤ W*(r/l)

theorem small_quartic_probability (h d : ℕ) (hd : 4 ≤ 2*d) {c B R t H J M Q V δ W : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hW : 0 ≤ W) (L : ℝ) :
    ∃ γ ε C D : ℝ, 0 < γ ∧ 0 < ε ∧ 0 < D ∧
      ∀ {l r b : ℝ}, 0 < l → l ≤ 1 → 0 < r → r/l ≤ ε → 0 ≤ b →
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ L →
      let f := softFlagEmbedding h
      let e := slopeIndexEquiv (by omega : 1 ≤ 2*d) f
      let ρ := δ*r^3/(2*γ^4)
      ∀ (Y : Set (slopeJetRemainder hd f → ℝ)), MeasurableSet Y →
      ∀ (E : Set (TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) f → ℝ))), MeasurableSet E →
        (∀ z ∈ E, (splitAfterSlopes hd f z.2).2 ∈ Y) → (∀ z ∈ E, ‖z.1‖ ≤ ρ*b) →
        (∀ z ∈ E, SmallQuarticShell hd p U l r δ hδ c B R t H J M Q V C W z) →
          law ((3+h)+1) (2*d) ((fun F ↦ splitTiltJet e (projectiveTaylorBlock le_rfl p U F)) ⁻¹' E)
            ≤ ENNReal.ofReal (D*ρ^2*b*r^10*(r/l)^13) * volume Y := by
  classical
  obtain ⟨B₀,ε₀,K,hB₀,hε₀,hK,Hstop⟩ := small_quartic_stop hM ht hQ hW
  obtain ⟨γ,s₀,η,C₀,D₀,hγ,hs₀,hη,hD₀,Hprob⟩ :=
    signed_shell_probability (c := c) (B := B) h d hd hδ hR ht hH hJ hM hQ hV (P₀ := 0) le_rfl L
  let C := max C₀ (max (2*B) ((δ^2/2)*max (M*B₀) (2*H^2)))
  let ε := min ε₀ (min (γ*s₀) (η/10))
  let D := D₀/γ*(2^12*δ^14)⁻¹*(2*(2*K)^12)
  have hε : 0 < ε := lt_min hε₀ (lt_min (mul_pos hγ hs₀) (by positivity))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨γ,ε,C,D,hγ,hε,hD,?_⟩
  intro l r b hl hl₁ hr hsmall hb p U hp f e ρ Y hY E hE hy hs hw
  let A := r/l
  have hA : 0 < A := div_pos hr hl
  have hsmall' := hsmall.trans (min_le_right .. : ε ≤ min (γ*s₀) (η/10))
  have hγs := hsmall'.trans (min_le_left ..)
  have hAη : A ≤ η/10 := hsmall'.trans (min_le_right ..)
  have hrs : r/(γ*l) ≤ s₀ := by
    apply (div_le_iff₀ (mul_pos hγ hl)).mpr
    linarith only [(div_le_iff₀ hl).mp hγs]
  let box := rectangularBox (fun _ : Fin 12 ↦ K)
  let window (y : slopeJetRemainder hd f → ℝ) := if y ∈ Y then box else ∅
  have he (z) (hz : z ∈ E) : SignedShellSection hd p U l hr hδ zero_lt_one c B R t H J M Q V C₀ A 0 0 window z := by
    obtain ⟨F,P,a,ha,S,hz',hPr,hla,hal,ha₁,hbad,q,hq,hfour⟩ := hw z hz
    refine ⟨F,P,a,ha,S,hz',hPr,hla,hal,ha₁,?_,?_⟩
    · rintro ⟨k,hk,hcert⟩
      exact hbad ⟨k,hk,hcert.mono le_rfl (le_max_left ..)⟩
    obtain hlow | ⟨k,hk,hcert⟩ := Hstop S hl hr hPr hla (hsmall.trans (min_le_left ..)) q hq hfour
    · have hzy : (slopeNonlinearBlocks hd p U F).2 ∈ Y := by
        change (splitAfterSlopes hd f (slopeFiberCoordinates _ p U F)).2 ∈ Y
        rw [show slopeFiberCoordinates _ p U F = z.2 from congrArg Prod.snd hz']
        exact hy z hz
      rw [show window (slopeNonlinearBlocks hd p U F).2 = box from if_pos hzy]
      change _ ∈ Set.Icc _ _
      have hzero : realSlice (0 : Fin 2 → ℝ) = 0 := by ext i; simp [realSlice]
      simp only [hzero]
      exact ⟨fun i ↦ (abs_le.mp (hlow i)).1,fun i ↦ (abs_le.mp (hlow i)).2⟩
    · exfalso
      apply hbad
      refine ⟨k,by omega,hcert.mono le_rfl ((max_le_max_left _ ?_).trans (le_max_right ..))⟩
      apply mul_le_mul_of_nonneg_right _ (le_max_of_le_right (by positivity))
      rw [inv_div]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg δ)
        (pow_le_one₀ ha.le ha₁)) (by norm_num)
  have hh := Hprob hl hl₁ hr hrs hb zero_lt_one hA (by linarith : A ≤ η)
    (shear := 0) (by simp only [mul_one,abs_zero,add_zero,zero_add]; change A*(1+1)*5 ≤ η; linarith)
    p U hp 0 (by simp) window E hE hs he
  have hv : volume box = ENNReal.ofReal ((2*K)^12) := by
    simpa [box] using volume_rectangularBox (fun _ : Fin 12 ↦ K) (fun _ ↦ hK.le)
  have hi : (∫⁻ y, volume (window y)) = ENNReal.ofReal ((2*K)^12)*volume Y := by
    have H' : (fun y ↦ volume (window y)) = Y.indicator (fun _ ↦ volume box) := by
      funext y
      by_cases h : y ∈ Y <;> simp [window,h]
    rw [H',lintegral_indicator_const hY,hv]
  apply hh.trans_eq
  rw [hi]
  simp only [one_pow,mul_one]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  simp only [←mul_assoc]
  congr 1
  repeat' rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [D,A]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
