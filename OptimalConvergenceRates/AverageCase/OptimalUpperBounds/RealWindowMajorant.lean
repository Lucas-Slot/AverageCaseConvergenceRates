import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SelectedRealWindowShell

/-! A common measurable majorant for the heights of all sampled witnesses on a form. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Uniform integral bounds for all selections give a single measurable majorant for every
element of every fiber, even when the correspondence of admissible heights is nonmeasurable. -/
theorem measurable_majorant_of_all_selections {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Set ℝ≥0∞) (K : ℝ≥0∞)
    (h : ∀ f : Ω → ℝ≥0∞, (∀ ω, f ω ≠ 0 → f ω ∈ Z ω) →
      ∃ g : Ω → ℝ≥0∞, Measurable g ∧ (∀ ω, f ω ≤ g ω) ∧ (∫⁻ ω, g ω ∂μ) ≤ K) :
    ∃ g : Ω → ℝ≥0∞, Measurable g ∧ (∀ ω, ∀ z ∈ Z ω, z ≤ g ω) ∧ (∫⁻ ω, g ω ∂μ) ≤ K := by
  classical
  let S ω := insert 0 (Z ω)
  choose u _ hu hm using fun ω ↦ exists_seq_tendsto_sSup
    (show (S ω).Nonempty from ⟨0, Or.inl rfl⟩) (OrderTop.bddAbove _)
  have hc (n : ℕ) := h (fun ω ↦ u ω n) fun ω hne ↦ (hm ω n).resolve_left hne
  choose g hg hle hmean using hc
  refine ⟨fun ω ↦ liminf (fun n ↦ g n ω) atTop, Measurable.liminf hg, ?_, ?_⟩
  · intro ω z hz
    refine (le_sSup (s := S ω) (Or.inr hz)).trans ?_
    rw [← (hu ω).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n ↦ hle n ω)
  · exact (lintegral_liminf_le hg).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hmean).frequently)

/-- A positive height belongs to the selected shell when the same bound holds throughout
shrinking disks. The centers and their radii of validity may depend on the sampled form. -/
def SelectedRealWindowDisk (S : Set (Fin 2 → ℝ)) (ε : ℕ → ℝ)
    (W : ℕ → (Fin 2 → ℝ) → ℝ≥0∞) (z : ℝ≥0∞) : Prop :=
  ∀ᶠ n in atTop, ∃ x : Fin 2 → ℝ, ∀ y ∈ closedBall x (ε n), y ∈ S ∧ z ≤ W n y

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
