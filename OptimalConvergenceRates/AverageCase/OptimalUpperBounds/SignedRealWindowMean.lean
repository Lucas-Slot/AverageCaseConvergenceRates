import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MixedCriticalOutputMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedMixedOutputVolume

/-! The mean over the measured real-well windows on one signed chart,
including the center, both affine slopes, all nonlinear outputs and the
original physical fifth test at the same weak direction. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def realVertexWindow (two : Bool) (q : Fin 5 → ℝ) (z : RealWellSlice) (u : Fin 2 → ℝ)
    (D B P τ δ s : ℝ) : Prop :=
  if two then ∃ v : Fin 2 → ℝ, v 0^2+v 1^2=1 ∧ v ∈ quarticCriticalAxes q ∧ s ≤ |vertexDet u v| ∧ ‖z.1‖ ≤ P ∧
      z.2.1 ∈ realCubicWindow u v (B*τ^2) δ D δ
  else z.1 ∈ vertexStrip P δ (u 0) (u 1) ∧ z.2.1 ∈ realCubicWindow u (vertexNormal u) (B*τ^2) δ D D

def realWindowMoment (two : Bool) (D B P K τ δ s : ℝ) : ℝ :=
  if two then 512000*(2*P)^2*D*(6*D)^4*(B+1)^2*B^4*K*δ^2*τ^13*(2*D+2*Real.log τ⁻¹)/s^4
  else 409600*P*D^2*(6*D)^4*(B+1)^2*B^4*K*δ^2*τ^13*(2*D+2*Real.log τ⁻¹)

theorem real_vertex_window_mean (two : Bool) {D B P R K τ δ s : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hP : 0 ≤ P) (hK : 0 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hδ : 0 ≤ δ) (hs : 0 < s)
    (f : (Fin 5 → ℝ) → RealWellSlice → ℝ≥0∞)
    (hf : ∀ q z, f q z ≠ 0 → ∃ u, ShallowOutputWindows (z.2.2.1,z.2.1,q) z.2.2.2 u D B τ ∧
      realVertexWindow two q z u D B P τ δ s ∧
      f q z ≤ ENNReal.ofReal (K*τ^3/max τ |measuredTransverseMinimum u (z.2.2.1,z.2.1,q) R|)) :
    (∫⁻ q, ∫⁻ z, f q z) ≤ ENNReal.ofReal (realWindowMoment two D B P K τ δ s) := by
  cases two with
  | false =>
    apply one_well_output_mean hD hB hP hK hτ hτ₁ hδ f (R := R)
    intro q z hz
    obtain ⟨u,hu,hv,hh⟩ := hf q z hz
    exact ⟨u,hu,hv.1,hv.2,hh⟩
  | true =>
    apply two_well_output_mean hD hB hP hK hτ hτ₁ hδ hs f (R := R)
    intro q z hz
    obtain ⟨u,hu,hv,hh⟩ := hf q z hz
    obtain ⟨v,hv,hq,hs',hp,hc⟩ := hv
    exact ⟨u,v,hu,hv,hq,hs',hp,hc,hh⟩

theorem signed_real_window_mean (h d : ℕ) (hd : 4 ≤ 2*d) (two : Bool)
    (denom : MvPolynomial (Fin (3+h)) ℝ) (j e : ℝ)
    {D B P R K τ δ s H l ε θ η B₀ L : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hP : 0 ≤ P) (hK : 0 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hδ : 0 ≤ δ) (hs : 0 < s) (hL : 0 < L)
    (hl : 0 < l) (hB₀ : 0 ≤ B₀) (hH : 0 < H) (hη : 0 < η) (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hshallow : B*τ^2 ≤ η/4) (Y : Set (VerticalFlagComplement h hd → ℝ)) (hY : MeasurableSet Y)
    (w : MixedWellOutput h hd → ℝ≥0∞) (hw : Measurable w) :
    let i := middleHardIndex h
    let J := mixedComplementPolynomial hd (softFlagEmbedding h) 1 (packedHardAxis h i) (packedHardAxis_outside i)
    let η' := min (1/2) (η/(16*(D+1)))
    let V := ENNReal.ofReal (l*(4*(max 1 B₀)^2)*(H/η'^5*ε)*(1+Real.log θ⁻¹))
    θ ≤ H/η'^5*ε →
    (∀ b q z m, w (b,q,z,m) ≠ 0 → b ∈ Y ∧ mixedHardAdmissible (J b) i H l ∧ η ≤ |q 0| ∧
      ∃ u, ShallowOutputWindows (z.2.2.1,z.2.1,q) z.2.2.2 u D B τ ∧ realVertexWindow two q z u D B P τ δ s ∧
        m ∈ rawFifthWindow d denom (J b) 1 i (signedFifthDirection j e u) l B₀ ε ∧
        w (b,q,z,m) ≤ ENNReal.ofReal (K*τ^3/max τ |measuredTransverseMinimum u (z.2.2.1,z.2.1,q) R|)) →
    (∫⁻ v, w (signedMixedOutput h hd L v)) ≤
      ENNReal.ofReal (L^10)*(volume Y*(10*V*ENNReal.ofReal (realWindowMoment two D B P K τ δ s))) := by
  intro i J η' V hθ' hwindow
  let A := ENNReal.ofReal (realWindowMoment two D B P K τ δ s)
  rw [signed_mixed_output_lintegral h d hd hL w hw]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have H' (b : VerticalFlagComplement h hd → ℝ) : (∫⁻ q, ∫⁻ z, ∫⁻ m, w (b,q,z,m)) ≤
      Y.indicator (fun _ ↦ 10*V*A) b := by
    by_cases hb : b ∈ Y
    · rw [indicator_of_mem hb]
      let G (q : Fin 5 → ℝ) (z : RealWellSlice) (u : Fin 2 → ℝ) : Prop :=
        mixedHardAdmissible (J b) i H l ∧ η ≤ |q 0| ∧
        ShallowOutputWindows (z.2.2.1,z.2.1,q) z.2.2.2 u D B τ ∧ realVertexWindow two q z u D B P τ δ s
      apply mixed_critical_output_mean volume (fun q z m ↦ w (b,q,z,m)) G
        (fun _ u ↦ rawFifthWindow d denom (J b) 1 i (signedFifthDirection j e u) l B₀ ε)
        (fun q z u ↦ ENNReal.ofReal (K*τ^3/max τ |measuredTransverseMinimum u (z.2.2.1,z.2.1,q) R|)) ENNReal.ofReal_ne_top
      · intro q z u hu
        obtain ⟨hh,h₀,hw',_⟩ := hu
        exact weak_mixed_fifth_volume d denom (J b) i q u j e hl hB₀ hH hη hD hε hθ hθ₁ hh hw'.unit
          hw'.quartic_bound h₀ (hw'.depth.trans hshallow) hθ'
      · intro q z m hm
        obtain ⟨_,hh,h₀,u,hu,hc,hm,hw'⟩ := hwindow b q z m hm
        exact ⟨u,hu.critical.1,⟨hh,h₀,hu,hc⟩,hm,hw'⟩
      · intro f hf
        apply real_vertex_window_mean two hD hB hP hK hτ hτ₁ hδ hs f (R := R)
        intro q z hz
        obtain ⟨u,⟨_,_,hu,hc⟩,hf'⟩ := hf q z hz
        exact ⟨u,hu,hc,hf'⟩
    · rw [indicator_of_notMem hb]
      have hzero (q z m) : w (b,q,z,m)=0 := by by_contra hn; exact hb (hwindow b q z m hn).1
      simp only [hzero,lintegral_zero,le_refl]
  apply (lintegral_mono H').trans_eq
  rw [lintegral_indicator_const hY,mul_comm]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
