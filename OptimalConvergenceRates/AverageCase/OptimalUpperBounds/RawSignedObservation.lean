import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawSignedProfile
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ObservedSectionJet
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRealWindowHeight

/-! # Observing all fourteen signed Taylor rows directly from a form

Both slope entries and the twelve nonlinear rows are defined on the whole
coefficient space. On the protected open patch of a sampled section they
coincide with the entries used by the signed Gaussian density estimate. -/

noncomputable section

open Set Metric MeasureTheory
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def observedBinaryRow (i : Fin 12) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  let v := binaryJetAxes i
  observedJet f v.length (fun j ↦ Pi.single (v.get j) 1) x / binaryJetFactorial i

def signedTaylorObservation {h d : ℕ} (hd : 4 ≤ 2 * d)
    (b : slopeJetRemainder hd (softFlagEmbedding h) → ℝ) (f : (Fin 2 → ℝ) → ℝ)
    (L : ℝ) (z : Fin 2 → ℝ) : SignedJointOutput h hd :=
  ((b, fun i ↦ observedBinaryRow i f z), fun i ↦ (L ^ 3)⁻¹ * observedJet f 1 (fun _ ↦ Pi.single i 1) z)

theorem measurable_signedTaylorObservation {Ω : Type*} [MeasurableSpace Ω] {h d : ℕ} (hd : 4 ≤ 2 * d)
    {b : Ω → slopeJetRemainder hd (softFlagEmbedding h) → ℝ} (hb : Measurable b)
    {f : Ω → (Fin 2 → ℝ) → ℝ} (hf : Measurable (Function.uncurry f)) (L : ℝ) :
    Measurable (fun z : Ω × (Fin 2 → ℝ) ↦ signedTaylorObservation hd (b z.1) (f z.1) L z.2) := by
  apply Measurable.prodMk
  · apply Measurable.prodMk (hb.comp measurable_fst)
    apply measurable_pi_lambda
    intro i
    exact (measurable_observedJet hf (binaryJetAxes i).length
      (fun k ↦ Pi.single ((binaryJetAxes i).get k) 1)).div_const _
  · apply measurable_pi_lambda
    intro i
    exact measurable_const.mul (measurable_observedJet hf 1 (fun _ ↦ Pi.single i 1))

def rawSignedObservation {h d : ℕ} (hd : 4 ≤ 2 * d) (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    (F : Form ((3 + h) + 1) (2 * d)) (r δ j A e sc hc L : ℝ) (z : Fin 2 → ℝ) :
    SignedJointOutput h hd :=
  signedTaylorObservation hd (slopeNonlinearBlocks hd p U F).2 (rawSignedProfile p U F r δ j A e sc hc) L z

theorem measurable_rawSignedObservation {h d : ℕ} (hd : 4 ≤ 2 * d) (p : Fin (3 + h) → ℝ)
    (U : ChartFrame (3 + h)) (r δ j A e sc hc L : ℝ) :
    Measurable fun z : Form ((3 + h) + 1) (2 * d) × (Fin 2 → ℝ) ↦
      rawSignedObservation hd p U z.1 r δ j A e sc hc L z.2 := by
  let f (F : Form ((3 + h) + 1) (2 * d)) := rawSignedProfile p U F r δ j A e sc hc
  have hf : Measurable (Function.uncurry f) := measurable_rawSignedProfile p U r δ j A e sc hc
  apply measurable_signedTaylorObservation hd (b := fun F ↦ (slopeNonlinearBlocks hd p U F).2)
    (f := f) _ hf L
  have hZ := (fullTaylorCoordinates (d := d) p U).toLinearMap.continuous_of_finiteDimensional.measurable
  unfold slopeNonlinearBlocks slopeFiberCoordinates
  simp_rw [← fullTaylorCoordinates_apply]
  exact measurable_snd.comp ((splitAfterSlopes hd (softFlagEmbedding h)).measurable.comp
    (measurable_snd.comp ((splitTiltJet _).measurable.comp hZ)))

theorem SampledPlanarResidual.rawSignedObservation_eq {h d : ℕ} (hd : 4 ≤ 2 * d)
    {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
    {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {l k j A L : ℝ} (hj : 0 < j) (hA : 0 < A) (hL : 0 < L)
    (hl : 0 < l) (hla : l ≤ a) (hal : a ≤ 2 * l) (hk : 0 ≤ k) (hkR : 16 * k ≤ R)
    (hR : 0 < R) (hkH : k < H / 2) (e : ℝ) (x y : Fin 2 → ℝ)
    {s : Set (Fin 2 → ℝ)} (hs : IsOpen s) (hxy : x + L • y ∈ s)
    (hpatch : ∀ z ∈ s, let w := (P.r / (a * j)) • signedFifthDirection j e z
      ‖w‖ ≤ k ∧ ‖w‖ < t ∧ J * (P.r / a + ‖w‖) ^ 2 ≤ k ∧
        16 * ((2 * ((1 + h : ℕ) : ℝ) + 1) * (J * (P.r / a + ‖w‖) ^ 2) ^ 2) ≤ k ^ 2) :
    rawSignedObservation hd p U F P.r δ j A e (δ * l * R) (δ ^ 2 * l ^ 4 * k ^ 2 / 2) L
      (x + L • y) = S.signedWellObservation hd hj A e L x y := by
  let ρ := P.r / (a * j)
  have hρ : 0 < ρ := div_pos P.threshold_pos (mul_pos ha hj)
  let T := signedChartFrame hρ.ne' hj.ne' e
  let W := (complexFrame T) ⁻¹' ball 0 t
  let f := S.signedProfile P.threshold_pos hj A e
  let g := rawSignedProfile p U F P.r δ j A e (δ * l * R) (δ ^ 2 * l ^ 4 * k ^ 2 / 2)
  have hW : IsOpen W := isOpen_ball.preimage (complexFrame T).continuous
  have hf : AnalyticOnNhd ℂ f W := fun z hz ↦
    analyticAt_const.mul ((S.analytic_section _ hz).comp ((complexFrame T).analyticAt z))
  have hmem {z} (hz : z ∈ s) : realSlice z ∈ W := by
    change complexFrame T (realSlice z) ∈ ball 0 t
    rw [complexFrame_real, mem_ball_zero_iff, norm_realSlice_eq]
    have he : T z = ρ • signedFifthDirection j e z := by ext i; fin_cases i <;> rfl
    rw [he]
    exact (hpatch z hz).2.1
  have hg : EqOn g (realChartValue f) s := by
    intro z hz
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hpatch z hz
    exact S.rawSignedProfile_eq (by omega) hj hA hl hla hal hk hkR hR hkH e z h₁ h₂ h₃ h₄
  have hreg : ContDiffOn ℝ ⊤ (realChartValue f) s := fun z hz ↦
    (analytic_realChartValue (hf _ (hmem hz))).contDiffAt.contDiffWithinAt
  have hz := x + L • y
  have hrow (n : ℕ) (u : Fin n → Fin 2 → ℝ) := observedJet_eq hs hg hreg n u _ hxy
  apply Prod.ext
  · refine Prod.ext (by rfl) ?_
    funext i
    change observedBinaryRow i g (x + L • y) = (binaryComplexRow i f (realSlice (x + L • y))).re
    rw [binaryComplexRow_real hW hf _ (hmem hxy)]
    exact congrArg (fun z : ℝ ↦ z / binaryJetFactorial i) (hrow _ _)
  · change (fun i ↦ _ * observedJet g 1 _ _) = slopeCoefficients (microProfile (realChartValue f) x L) y
    rw [slopeCoefficients_microProfile x y hL (analytic_realChartValue (hf _ (hmem hxy))).differentiableAt]
    funext i
    rw [hrow, iteratedFDeriv_one_apply]
    rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
