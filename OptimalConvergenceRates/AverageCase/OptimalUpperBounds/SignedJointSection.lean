import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenSignedRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSlopeProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.JointWindowVolume

/-! A joint section records both the signed higher rows and the actual
micro-profile gradient on the same sampled residual. On a slope fiber,
the higher rows and the remaining coefficients are fixed. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev SignedJointOutput (h : ℕ) {d : ℕ} (hd : 4 ≤ 2*d) :=
  ((slopeJetRemainder hd (softFlagEmbedding h) → ℝ) × (Fin 12 → ℝ)) × (Fin 2 → ℝ)

def SignedJointSection {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (l : ℝ) {r δ j : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hj : 0 < j) (c B R t H J M Q V A e L : ℝ)
    (x q y : Fin 2 → ℝ) (W : Set (SignedJointOutput h hd))
    (z : TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) (softFlagEmbedding h) → ℝ)) : Prop :=
  ∃ (F : Form ((3+h)+1) (2*d)) (P : StoppingInput (3+h)) (a : ℝ) (ha : 0 < a)
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
    splitTiltJet (slopeIndexEquiv (by omega) (softFlagEmbedding h)) (projectiveTaylorBlock le_rfl p U F) = z ∧
    P.r = r ∧ l ≤ a ∧ a ≤ 2*l ∧ a ≤ 1 ∧
    (((slopeNonlinearBlocks hd p U F).2,fun i ↦ (binaryComplexRow i (S.signedProfile hr hj A e) (realSlice x)).re),
      slopeCoefficients (microProfile (realChartValue (S.signedProfile hr hj A e)) q L) y) ∈ W

theorem signed_joint_fiber_tail (h : ℕ) {J R t H : ℝ} (hJ : 0 ≤ J) (hR : 0 < R)
    (ht : 0 < t) (hH : 0 < H) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
      {l δ r j A L P₀ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (hr : 0 < r) (hj : 0 < j)
      (hA : 0 < A) (hL : 0 < L) (c B M Q V e : ℝ) (x q y : Fin 2 → ℝ), 0 ≤ P₀ →
      ‖x‖ ≤ P₀ → ‖q+L • y‖ ≤ P₀ → r/l ≤ η → r/(l*j)*(1+j+|e|)*(P₀+5) ≤ η →
      let f := softFlagEmbedding h
      ∀ (E : Set (TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) f → ℝ))) (W : Set (SignedJointOutput h hd)),
      (∀ z ∈ E, SignedJointSection hd p U l hr hδ hj c B R t H J M Q V A e L x q y W z) →
      let k := ENNReal.ofReal (δ^2*A^2*r^6*j*L^6/4)
      ∀ z ∈ E, ∀ b : ℝ≥0∞, b < volume ((fun v : TiltPlane ↦ (v,z.2)) ⁻¹' E) →
        SignedNonlinearSection hd p U l hr hδ hj c B R t H J M Q V A e x
          (fun rem ↦ {u | b < k*volume ((fun g : Fin 2 → ℝ ↦ ((rem,u),g)) ⁻¹' W)}) z := by
  obtain ⟨ηs,hηs,Hs⟩ := signed_slope_fiber_volume h hJ hR ht hH
  obtain ⟨ηj,hηj,Hj⟩ := frozen_signed_rows h hJ hR ht hH
  refine ⟨min ηs ηj,lt_min hηs hηj,?_⟩
  intro d hd p U l δ r j A L P₀ hl hδ hr hj hA hL c B M Q V e x q y hP hx hxy hσ hscale f E W hstop k z hz b hb
  obtain ⟨F,P,a,ha,S,hraw,hPr,hla,hal,ha₁,_⟩ := hstop z hz
  let rem := (slopeNonlinearBlocks hd p U F).2
  let u := fun i ↦ (binaryComplexRow i (S.signedProfile hr hj A e) (realSlice x)).re
  let W₀ := (fun g : Fin 2 → ℝ ↦ ((rem,u),g)) ⁻¹' W
  let σ := (by omega : 1 ≤ 2*d)
  have he (v : TiltPlane) (hv : (v,z.2) ∈ E) :
      SignedSlopeSection σ p U l hδ hr hj c B R t H J M Q V A e L q y W₀ (v,z.2) := by
    obtain ⟨G,P',a',ha',S',hraw',hPr',hla',hal',_,hW⟩ := hstop _ hv
    have hZ : slopeFiberCoordinates σ p U G = slopeFiberCoordinates σ p U F :=
      (congrArg Prod.snd hraw').trans (congrArg Prod.snd hraw).symm
    have hrem : (slopeNonlinearBlocks hd p U G).2=rem := congrArg (fun z' ↦ (splitAfterSlopes hd f z').2) hZ
    have hsmall {a : ℝ} (hz : l ≤ a) : r/a ≤ ηj :=
      (div_le_div_of_nonneg_left hr.le hl hz).trans (hσ.trans (min_le_right ..))
    have hu := Hj σ p U F G hl ha ha' hδ S S' hla hal hla' hal'
      (hPr ▸ hsmall hla) (hPr' ▸ hsmall hla') hZ hr hj hA e hP (hscale.trans (min_le_right ..)) x hx
    refine ⟨G,P',a',ha',S',hraw',hPr',hla',hal',?_⟩
    change (((slopeNonlinearBlocks hd p U F).2,u),_) ∈ W
    simpa only [hrem,hu] using hW
  refine ⟨F,P,a,ha,S,hraw,hPr,hla,hal,ha₁,?_⟩
  exact hb.trans_le (Hs σ p U hl hδ hr hj hA hL c B M Q V e q y hP hxy
    (hσ.trans (min_le_left ..)) (hscale.trans (min_le_left ..)) z.2 _ W₀ he)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
