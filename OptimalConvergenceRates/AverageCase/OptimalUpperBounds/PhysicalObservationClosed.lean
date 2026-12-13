import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalObservationCoordinates

/-! Closedness of all physical objective tests in continuous families. Scaling a real
unit ball fixes the quantifier domain as the shell radius varies. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem observation_closed_forall {X I : Type*} [TopologicalSpace X] {P : X → I → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  convert isClosed_iInter h using 1
  ext x
  simp

def observationJetTests {h d : ℕ} (a : ComplexObservationData h d) (σ S M V : ℝ) : Prop :=
  (∀ z ∈ ball 0 S, 1 / 2 ≤ ‖observationDataDenominator a z‖ ∧ ‖observationDataValue a z‖ ≤ M) ∧
  ‖fiberGradient (observationDataValue a) 0‖ ≤ M * σ ^ 2 ∧
  ‖fiberHessian (observationDataValue a) 0 - diagonalHessian (1 + h) 2‖ ≤ min (M * σ) (1 / 8) ∧
  (∀ u : Fin 2 → ℂ, ‖hardGradientEval _ (1 + h)
    ((fderiv ℂ (fderiv ℂ (observationDataValue a)) 0) (u, 0))‖ ≤ M * σ * ‖u‖) ∧
  ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → (observationDataValue a (realSlice ((8 * σ) • x), 0)).re ≤ V * σ ^ 4

theorem isClosed_observationJetTests {X : Type*} [TopologicalSpace X] {h d : ℕ}
    {a : X → ComplexObservationData h d} {σ : X → ℝ} (ha : Continuous a) (hσ : Continuous σ)
    (hreal : ∀ x (v : Fin 2 → ℝ), observationDataDenominator (a x) (realSlice v, 0) ≠ 0)
    (S M V : ℝ) : IsClosed {x | observationJetTests (a x) (σ x) S M V} := by
  have hn x : observationDataDenominator (a x) 0 ≠ 0 := by
    change observationDataDenominator (a x) (0, 0) ≠ 0
    simpa only [show realSlice (0 : Fin 2 → ℝ) = 0 by ext i; simp [realSlice]] using hreal x 0
  have H x := observationDataJet_continuity (hn x)
  have hg : Continuous fun x ↦ fiberGradient (observationDataValue (a x)) 0 :=
    continuous_iff_continuousAt.mpr fun x ↦ (H x).1.comp ha.continuousAt
  have hh : Continuous fun x ↦ fiberHessian (observationDataValue (a x)) 0 :=
    continuous_iff_continuousAt.mpr fun x ↦ (H x).2.1.comp ha.continuousAt
  have hm (u : Fin 2 → ℂ) : Continuous fun x ↦ hardGradientEval _ (1 + h)
      ((fderiv ℂ (fderiv ℂ (observationDataValue (a x))) 0) (u, 0)) :=
    continuous_iff_continuousAt.mpr fun x ↦ ((H x).2.2 u).comp ha.continuousAt
  unfold observationJetTests
  apply IsClosed.inter
  · apply observation_closed_forall
    intro z
    by_cases hz : z ∈ ball 0 S
    · simp only [hz, forall_const]
      let C := {x | 1 / 2 ≤ ‖observationDataDenominator (a x) z‖}
      have hc : IsClosed C := isClosed_le continuous_const
        (observationDataDenominator_continuous.comp (ha.prodMk continuous_const)).norm
      apply hc.isClosed_le _ continuousOn_const
      intro x hx
      have hy : observationDataDenominator (a x) z ≠ 0 :=
        norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hx)
      have hinner : ContinuousAt (fun y : X ↦ (a y, z)) x := (ha.prodMk continuous_const).continuousAt
      have hval := (observationDataValue_contDiffAt hy).continuousAt.comp (f := fun y : X ↦ (a y, z)) hinner
      exact hval.norm.continuousWithinAt
    · simp [hz]
  apply IsClosed.inter (isClosed_le hg.norm (continuous_const.mul (hσ.pow 2)))
  apply IsClosed.inter (isClosed_le (hh.sub continuous_const).norm ((continuous_const.mul hσ).min continuous_const))
  apply IsClosed.inter
  · exact observation_closed_forall fun u ↦ isClosed_le (hm u).norm ((continuous_const.mul hσ).mul continuous_const)
  · apply observation_closed_forall
    intro v
    by_cases hv : ‖v‖ ≤ 1
    · simp only [hv, forall_const]
      have hp : Continuous (fun x ↦ (realSlice ((8 * σ x) • v), (0 : Fin (1 + h) → ℂ))) := by
        unfold realSlice
        fun_prop
      apply isClosed_le _ (continuous_const.mul (hσ.pow 4))
      apply Complex.continuous_re.comp
      apply continuous_iff_continuousAt.mpr
      intro x
      have hinner := (ha.prodMk hp).continuousAt (x := x)
      have hval := (observationDataValue_contDiffAt (hreal x ((8 * σ x) • v))).continuousAt.comp
        (f := fun y : X ↦ (a y, realSlice ((8 * σ y) • v), (0 : Fin (1 + h) → ℂ))) hinner
      exact hval
    · simp [hv]

theorem observationJetTests_iff {h d : ℕ} (F : Form ((3 + h) + 1) (2 * d))
    (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h)) {a δ : ℝ} (ha : 0 < a) (hδ : δ ≠ 0)
    (N : ObservationHardFrame h) {r : ℝ} (hr : 0 ≤ r) (K Z S M V : ℝ) :
    let b := realObservationData F p (observationMatrixOf (physicalObservationFrame U ha.ne' hδ N))
      (2 / (δ ^ 2 * a ^ 4))
    PhysicalObservationTests F p U ha.ne' hδ N r K Z S M V ↔
      (∀ w, ‖N w‖ ≤ K * a * ‖w‖) ∧
      (∀ i j, |physicalObservationFrame U ha.ne' hδ N (Pi.single j 1) i| ≤ Z) ∧
      observationJetTests b (r / a) S M V := by
  intro b
  obtain ⟨hp, hf⟩ := observationDataValue_eq F p U ha.ne' hδ N
  change observationDataPoint b = _ at hp
  change observationDataValue b = _ at hf
  unfold observationJetTests observationDataDenominator
  rw [hp, hf]
  have hs : 0 ≤ 8 * (r / a) := by positivity
  constructor
  · intro h
    refine ⟨h.hard_bound, h.frame_bound, fun z hz ↦ ⟨h.denominator z hz, h.amplitude z hz⟩,
      h.gradient, h.hessian, h.mixed, fun v hv ↦ h.real_soft _ ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_of_le_one_right hs hv
  · rintro ⟨hN, hT, hb, hg, hh, hm, hv⟩
    refine ⟨hN, hT, fun z hz ↦ (hb z hz).1, fun z hz ↦ (hb z hz).2, hg, hh, hm, ?_⟩
    intro x hx
    rcases hs.eq_or_lt with hz | hs
    · have hnx := hx.trans hz.ge
      have hx₀ : x = 0 := norm_le_zero_iff.mp hnx
      simpa only [hx₀, smul_zero] using hv 0 (by simp)
    · let u := (8 * (r / a))⁻¹ • x
      have he : (8 * (r / a)) • u = x := smul_inv_smul₀ hs.ne' _
      rw [← he]
      apply hv
      change ‖(8 * (r / a))⁻¹ • x‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_le_iff₀ hs, mul_one]
      exact hx

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
