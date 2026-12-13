import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalShellProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveSlopeSupport
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectedJetWindow

/-! The exact slope area and the true nonlinear Taylor volume for the same
failed stops and the same sampled flag. All remaining mixed coordinates are
integrated after the twelve pure nonlinear coordinates. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem joint_shell_probability (h d : ℕ) (hd : 4 ≤ 2*d) {c B R t H J M Q V δ P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hP : 0 ≤ P₀) (L : ℝ) :
    ∃ γ s₀ η C A : ℝ, 0 < γ ∧ 0 < s₀ ∧ 0 < η ∧ 0 < A ∧
      ∀ {l r b : ℝ}, 0 < l → l ≤ 1 → 0 < r → r/(γ*l) ≤ s₀ → 0 ≤ b →
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ L →
      let j := softFlagEmbedding h
      let e := slopeIndexEquiv (by omega : 1 ≤ 2*d) j
      let ρ := δ*r^3/(2*γ^4)
      ∀ (E : Set (TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) j → ℝ))), MeasurableSet E →
        (∀ z ∈ E, ‖z.1‖ ≤ ρ*b) →
        (∀ z ∈ E, FailedShellSection (by omega) p U l r δ hδ c B R t H J M Q V C z) →
        ∀ K : (slopeJetRemainder hd j → ℝ) → ℝ≥0∞,
        (∀ y, HasProjectedJetWindow hd p U y hδ c B R t H J M Q V P₀ η
          ((fun u ↦ (splitAfterSlopes hd j).symm (u,y)) ⁻¹' positiveSlopeSupport E) (K y)) →
          law ((3+h)+1) (2*d) ((fun F ↦ splitTiltJet e (projectiveTaylorBlock le_rfl p U F)) ⁻¹' E)
            ≤ ENNReal.ofReal (A*ρ^2*(r/(γ*l))*b)*(∫⁻ y, K y) := by
  obtain ⟨γ,s₀,C,A,hγ,hs₀,hA,Hs⟩ := physical_shell_window_probability (c := c) (B := B) h d (by omega)
    hδ hR ht hH hJ hM hQ hV L
  obtain ⟨η,hη,Hv⟩ := projected_jet_window_volume (c := c) (L := L) h d hd hδ hR ht hJ hM hP
  obtain ⟨D,hD,Hdensity⟩ := uniform_projectiveTaylorBlock_volume (n := 3+h) (d := d) (le_rfl : 2*d ≤ 2*d) L
  refine ⟨γ,s₀,η,C,A,hγ,hs₀,hη,hA,?_⟩
  intro l r b hl hl₁ hr hrs hb p U hp j e ρ E hE hs hf K hw
  let μ := law ((3+h)+1) (2*d)
  let f (G : Form ((3+h)+1) (2*d)) := splitTiltJet e (projectiveTaylorBlock le_rfl p U G)
  have hn (N : Set (TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) j → ℝ))) (hN : MeasurableSet N)
      (hz : volume N = 0) : μ (f ⁻¹' N) = 0 := by
    apply le_antisymm _ bot_le
    apply (Hdensity p U hp _ ((splitTiltJet e).measurable hN)).trans_eq
    rw [(splitTiltJet_preserving e).measure_preimage hN.nullMeasurableSet,hz,mul_zero]
    rfl
  let Y := positiveSlopeSupport E
  have hY := measurableSet_positiveSlopeSupport hE
  let E' := E ∩ (Prod.snd ⁻¹' Y)
  have hE' : MeasurableSet E' := hE.inter (measurable_snd hY)
  have hmass := mass_restrict_slope_support μ f hn hE
  change μ (f ⁻¹' E) ≤ _
  rw [hmass]
  apply (Hs hl hl₁ hr hrs hb p U hp Y hY E' hE' (fun _ hz ↦ hz.2)
    (fun z hz ↦ hs z hz.1) (fun z hz ↦ hf z hz.1)).trans
  exact mul_le_mul_of_nonneg_left (Hv hp Y hY K hw) bot_le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
