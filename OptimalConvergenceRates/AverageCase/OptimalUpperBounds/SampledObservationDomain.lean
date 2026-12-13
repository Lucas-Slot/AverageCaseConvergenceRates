import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalObservationTests
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalObservationSection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledObservationDisk

/-! # Physical observation domains on a sampled radius shell

Every sampled residual in a bounded frame chart passes a common family of physical tests.
Conversely the tests supply a comparison residual at the original resolution. -/

noncomputable section

open Set Metric Complex Filter
open scoped Topology
open OptimalConvergenceRates.QuarticConvergence OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physicalObservationObjective_real {h d : ℕ} (F : Form ((3 + h) + 1) (2 * d))
    (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h)) {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : ObservationHardFrame h) (v : Fin 2 → ℝ) (w : Fin (1 + h) → ℝ) :
    physicalObservationObjective F p U ha hδ N (realSlice v, realSlice w) =
      (((2 / (δ ^ 2 * a ^ 4)) * (affineProjectiveValue F (p + U (physicalBlockPoint ha hδ N v w)) -
      spherePolyMin F.toMvPolynomial) : ℝ) : ℂ) := by
  have hsum (x y : Fin (3 + h) → ℝ) : realSlice x + realSlice y = realSlice (x + y) := by
    ext1 i
    simp [realSlice]
  simp only [physicalObservationObjective, physicalObservationPoint, physicalObservationFrame,
    packFlagProduct_real, complexFrame_real, LinearEquiv.trans_apply, hsum, centeredChart,
    Complex.ofReal_mul, Complex.ofReal_sub]
  exact congrArg (fun z : ℂ ↦ ((2 / (δ ^ 2 * a ^ 4) : ℝ) : ℂ) *
    (z - spherePolyMin F.toMvPolynomial)) (projectiveValue_ofReal F (p + U (physicalBlockPoint ha hδ N v w)))

theorem sampled_observation_domain (h : ℕ) {δ c Z t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    ∃ K s : ℝ, 0 < K ∧ 0 < s ∧ s < t ∧ ∀ {d : ℕ} {a B R H J M Q V l : ℝ} {ha : 0 < a}
      {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
      {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
      a ≤ 1 → ‖frameParameters p U‖ ≤ Z → l ≤ a → a ≤ 2 * l →
      F ∈ physicalObservationDomain p U hδ.ne' P.r l
        (4 * max 1 (Real.sqrt ((3 / 4 : ℝ) * c))⁻¹) K s M V := by
  obtain ⟨K, s, hK, hs, hst, hh⟩ := sampled_observation_disk h (c := c) (Z := Z) hδ ht
  refine ⟨K, s, hK, hs, hst, ?_⟩
  intro d a B R H J M Q V l ha p U F P S ha₁ hp hla hal
  obtain ⟨hframe, hden, _, heq, hb⟩ := hh S ha₁ hp
  let f := physicalObservationObjective F p U ha.ne' hδ.ne' S.N
  have he : S.f =ᶠ[𝓝 0] f := by
    filter_upwards [closedBall_mem_nhds (0 : ObservationBlock h) hs] with z hz
    exact heq hz
  have h₁ := he.fderiv_eq (𝕜 := ℂ)
  have h₂ := (he.fderiv (𝕜 := ℂ)).fderiv_eq (𝕜 := ℂ)
  refine ⟨a, ha, S.N, hla, hal, S.hard_bound, hframe,
    fun z hz ↦ hden z (ball_subset_closedBall hz), fun z hz ↦ hb z (ball_subset_closedBall hz),
    ?_, ?_, ?_, ?_⟩
  · simpa only [fiberGradient, h₁] using S.physical_jets.2.2.1
  · simpa only [fiberHessian, h₂] using S.physical_jets.2.2.2.1
  · simpa only [h₂] using S.physical_jets.2.2.2.2
  · intro x hx
    have hz : realSlice (0 : Fin (1 + h) → ℝ) = 0 := by ext i; simp [realSlice]
    have hv := physicalObservationObjective_real F p U ha.ne' hδ.ne' S.N x 0
    rw [← S.physical_value, hz] at hv
    rw [hv]
    exact S.real_soft_bound x hx

theorem physicalObservationDomain_sections (h : ℕ) {K s M : ℝ} (hK : 0 ≤ K) (hs : 0 < s)
    (hM : 0 ≤ M) :
    ∃ R t H J η : ℝ, 0 < R ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < η ∧
      ∀ {d : ℕ} (hd : 2 ≤ d) {r l δ c B Q V : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1 / 2)
        (hl : 0 < l) (hδ : 0 < δ) (hQ : 0 ≤ Q) (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
        (F : Form ((3 + h) + 1) (2 * d)), r / l ≤ η →
        F ∈ physicalObservationDomain p U hδ.ne' r l
          (4 * max 1 (Real.sqrt ((3 / 4 : ℝ) * c))⁻¹) K s M V →
        ∃ (a : ℝ) (ha : 0 < a) (P : StoppingInput (3 + h)), l ≤ a ∧ a ≤ 2 * l ∧
          P.r = r ∧ Nonempty (SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) := by
  obtain ⟨R, t, H, J, η, hR, ht, hH, hJ, hη, hh⟩ := physical_observation_section h hK hs hM
  refine ⟨R, t, H, J, η, hR, ht, hH, hJ, hη, ?_⟩
  rintro d hd r l δ c B Q V hr hr₁ hl hδ hQ p U F hsmall ⟨a, ha, N, hla, hal, hT⟩
  have hσ := (div_le_div_of_nonneg_left hr.le hl hla).trans hsmall
  let f := physicalObservationObjective F p U ha.ne' hδ.ne' N
  have hfa : AnalyticOnNhd ℂ f (ball 0 s) := by
    intro z hz
    have hd₀ := hT.denominator z hz
    have hn := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hd₀)
    let E := physicalObservationFrame U ha.ne' hδ.ne' N
    exact analyticAt_const.mul ((analyticAt_centeredChart F hn).comp
      (analyticAt_const.add (((complexFrame E).analyticAt _).comp
        (f := packFlagProduct h) ((packFlagProduct h).analyticAt z))))
  obtain ⟨P, hP, hS⟩ := hh hd hr hr₁ ha hδ c B Q V hQ p U F N f hσ hT.hard_bound
    hT.frame_bound (physicalObservationObjective_real F p U ha.ne' hδ.ne' N)
    hfa hT.amplitude hT.gradient hT.hessian hT.mixed hT.real_soft
  exact ⟨a, ha, P, hla, hal, hP, hS⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
