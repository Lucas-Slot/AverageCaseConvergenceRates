import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.JointShellProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedChartProfile

/-! Probability of a signed quartic chart at one fixed flag, amplitude,
shear bin, and target center. The true Taylor window may depend on the
unintegrated mixed coefficients. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def SignedShellSection {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (l : ℝ) {r δ j : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hj : 0 < j) (c B R t H J M Q V C A shear : ℝ)
    (x : Fin 2 → ℝ) (W : (slopeJetRemainder hd (softFlagEmbedding h) → ℝ) → Set (Fin 12 → ℝ))
    (z : TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) (softFlagEmbedding h) → ℝ)) : Prop :=
  ∃ (F : Form ((3+h)+1) (2*d)) (P : StoppingInput (3+h)) (a : ℝ) (ha : 0 < a)
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
    splitTiltJet (slopeIndexEquiv (by omega) (softFlagEmbedding h)) (projectiveTaylorBlock le_rfl p U F) = z ∧
    P.r = r ∧ l ≤ a ∧ a ≤ 2*l ∧ a ≤ 1 ∧
    (¬ ∃ k ≤ 8, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0 C (k+2*(1+h)^2+((3+h)-2))) ∧
    (fun i ↦ (binaryComplexRow i (S.signedProfile hr hj A shear) (realSlice x)).re) ∈
      W (slopeNonlinearBlocks hd p U F).2

def SignedNonlinearSection {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (l : ℝ) {r δ j : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hj : 0 < j) (c B R t H J M Q V A shear : ℝ)
    (x : Fin 2 → ℝ) (W : (slopeJetRemainder hd (softFlagEmbedding h) → ℝ) → Set (Fin 12 → ℝ))
    (z : TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) (softFlagEmbedding h) → ℝ)) : Prop :=
  ∃ (F : Form ((3+h)+1) (2*d)) (P : StoppingInput (3+h)) (a : ℝ) (ha : 0 < a)
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
    splitTiltJet (slopeIndexEquiv (by omega) (softFlagEmbedding h)) (projectiveTaylorBlock le_rfl p U F) = z ∧
    P.r = r ∧ l ≤ a ∧ a ≤ 2*l ∧ a ≤ 1 ∧
    (fun i ↦ (binaryComplexRow i (S.signedProfile hr hj A shear) (realSlice x)).re) ∈
      W (slopeNonlinearBlocks hd p U F).2

theorem signed_projected_nonlinear_window {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) {l r j A δ P₀ η : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hj : 0 < j) (hA : 0 < A) (hδ : 0 < δ) (hP : 0 ≤ P₀) (c B R t H J M Q V shear : ℝ)
    (hsmall : r/l ≤ η) (hframe : r/(l*j)*(1+j+|shear|)*(P₀+5) ≤ η)
    (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ P₀)
    (W : (slopeJetRemainder hd (softFlagEmbedding h) → ℝ) → Set (Fin 12 → ℝ))
    (E : Set (TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) (softFlagEmbedding h) → ℝ)))
    (hw : ∀ z ∈ E, SignedNonlinearSection hd p U l hr hδ hj c B R t H J M Q V A shear x W z) :
    let f := softFlagEmbedding h
    let k := ENNReal.ofReal ((2^12*δ^14)⁻¹*r^10*A^12*j^19)
    ∀ y, HasProjectedJetWindow hd p U y hδ c B R t H J M Q V P₀ η
      ((fun u ↦ (splitAfterSlopes hd f).symm (u,y)) ⁻¹' positiveSlopeSupport E) (k*(2*volume (W y))) := by
  intro f k
  intro y hne
  let split := splitAfterSlopes hd f
  have lift (u : Fin 12 → ℝ) (hu : split.symm (u,y) ∈ positiveSlopeSupport E) :
      ∃ (G : Form ((3+h)+1) (2*d)) (P' : StoppingInput (3+h)) (a' : ℝ) (ha' : 0 < a')
        (S' : SampledPlanarResidual G p U P' a' δ ha' hδ c B R t H J M Q V),
        slopeNonlinearBlocks hd p U G = (u,y) ∧ P'.r = r ∧ l ≤ a' ∧ a' ≤ 2*l ∧ a' ≤ 1 ∧
        (fun i ↦ (binaryComplexRow i (S'.signedProfile hr hj A shear) (realSlice x)).re) ∈ W y := by
    have hu' : 0 < volume ((fun v : TiltPlane ↦ (v,split.symm (u,y))) ⁻¹' E) := hu
    obtain ⟨v,hv⟩ := nonempty_of_measure_ne_zero hu'.ne'
    obtain ⟨G,P',a',ha',S',hz,hPr,hla',ha'l,ha'₁,hW⟩ := hw _ hv
    have hsplit : slopeNonlinearBlocks hd p U G = (u,y) := by
      change split (slopeFiberCoordinates _ p U G) = _
      rw [show slopeFiberCoordinates _ p U G = split.symm (u,y) from congrArg Prod.snd hz]
      exact split.apply_symm_apply _
    exact ⟨G,P',a',ha',S',hsplit,hPr,hla',ha'l,ha'₁,by simpa only [hsplit] using hW⟩
  obtain ⟨u₀,hu₀⟩ := hne
  obtain ⟨F,P,a,ha,S,hF,hPr,hla,hal,ha₁,_⟩ := lift u₀ hu₀
  have hscale {g : ℝ} (hg : l ≤ g) : r/g ≤ η :=
    (div_le_div_of_nonneg_left hr.le hl hg).trans hsmall
  let T := signedChartFrame (show r/(a*j) ≠ 0 by positivity) hj.ne' shear
  refine ⟨F,P,a,ha,congrArg Prod.snd hF,ha₁,hPr ▸ hscale hla,⟨S⟩,T,2/(δ^2*A*r^4),x,W y,
    by positivity,hx,signed_frame_protected hr hl hla hj hP hframe,?_,?_⟩
  · dsimp only [T,k]
    rw [signed_chart_physical_det ha hr hj hA hδ]
  · intro u hu
    obtain ⟨G,P',a',ha',S',hG,hPr',hla',ha'l,_,hW⟩ := lift u hu
    refine ⟨G,P',a',ha',hG,by linarith,by linarith,hPr' ▸ hscale hla',S',?_⟩
    simpa only [T,S'.targetSection_signed ha hr hj hA shear] using hW

theorem signed_projected_jet_window {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) {l r j A δ P₀ η : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hj : 0 < j) (hA : 0 < A) (hδ : 0 < δ) (hP : 0 ≤ P₀) (c B R t H J M Q V C shear : ℝ)
    (hsmall : r/l ≤ η) (hframe : r/(l*j)*(1+j+|shear|)*(P₀+5) ≤ η)
    (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ P₀)
    (W : (slopeJetRemainder hd (softFlagEmbedding h) → ℝ) → Set (Fin 12 → ℝ))
    (E : Set (TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) (softFlagEmbedding h) → ℝ)))
    (hw : ∀ z ∈ E, SignedShellSection hd p U l hr hδ hj c B R t H J M Q V C A shear x W z) :
    let f := softFlagEmbedding h
    let k := ENNReal.ofReal ((2^12*δ^14)⁻¹*r^10*A^12*j^19)
    ∀ y, HasProjectedJetWindow hd p U y hδ c B R t H J M Q V P₀ η
      ((fun u ↦ (splitAfterSlopes hd f).symm (u,y)) ⁻¹' positiveSlopeSupport E) (k*(2*volume (W y))) := by
  apply signed_projected_nonlinear_window hd p U hl hr hj hA hδ hP c B R t H J M Q V shear
    hsmall hframe x hx W E
  intro z hz
  obtain ⟨F,P,a,ha,S,hraw,hPr,hla,hal,ha₁,_,hwin⟩ := hw z hz
  exact ⟨F,P,a,ha,S,hraw,hPr,hla,hal,ha₁,hwin⟩

theorem signed_shell_probability (h d : ℕ) (hd : 4 ≤ 2*d) {c B R t H J M Q V δ P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hP : 0 ≤ P₀) (L : ℝ) :
    ∃ γ s₀ η C D : ℝ, 0 < γ ∧ 0 < s₀ ∧ 0 < η ∧ 0 < D ∧
      ∀ {l r b j A shear : ℝ}, 0 < l → l ≤ 1 → (hr : 0 < r) → r/(γ*l) ≤ s₀ → 0 ≤ b →
        (hj : 0 < j) → 0 < A → r/l ≤ η → r/(l*j)*(1+j+|shear|)*(P₀+5) ≤ η →
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ L →
      let f := softFlagEmbedding h
      let e := slopeIndexEquiv (by omega : 1 ≤ 2*d) f
      let ρ := δ*r^3/(2*γ^4)
      ∀ (x : Fin 2 → ℝ), ‖x‖ ≤ P₀ →
      ∀ (W : (slopeJetRemainder hd f → ℝ) → Set (Fin 12 → ℝ))
        (E : Set (TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) f → ℝ))), MeasurableSet E →
        (∀ z ∈ E, ‖z.1‖ ≤ ρ*b) →
        (∀ z ∈ E, SignedShellSection hd p U l hr hδ hj c B R t H J M Q V C A shear x W z) →
          law ((3+h)+1) (2*d) ((fun F ↦ splitTiltJet e (projectiveTaylorBlock le_rfl p U F)) ⁻¹' E)
            ≤ ENNReal.ofReal (D*ρ^2*(r/(γ*l))*b) *
              (ENNReal.ofReal ((2^12*δ^14)⁻¹*r^10*A^12*j^19) * (2 * ∫⁻ y, volume (W y))) := by
  obtain ⟨γ,s₀,η,C,D,hγ,hs₀,hη,hD,Hjoint⟩ :=
    joint_shell_probability (c := c) (B := B) h d hd hδ hR ht hH hJ hM hQ hV hP L
  refine ⟨γ,s₀,η,C,D,hγ,hs₀,hη,hD,?_⟩
  intro l r b j A shear hl hl₁ hr hrs hb hj hA hsmall hframe p U hp f e ρ x hx W E hE hs hw
  let k := ENNReal.ofReal ((2^12*δ^14)⁻¹*r^10*A^12*j^19)
  have he (z) (hz : z ∈ E) : FailedShellSection (by omega) p U l r δ hδ c B R t H J M Q V C z := by
    obtain ⟨F,P,a,ha,S,hz,hr,hl,ha₂,_,hbad,_⟩ := hw z hz
    exact ⟨F,P,a,ha,⟨S⟩,hz,hr,hl,ha₂,hbad⟩
  apply (Hjoint hl hl₁ hr hrs hb p U hp E hE hs he (fun y ↦ k*(2*volume (W y))) ?_).trans_eq
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ (by norm_num)]
  exact signed_projected_jet_window hd p U hl hr hj hA hδ hP c B R t H J M Q V C shear
    hsmall hframe x hx W E hw

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
