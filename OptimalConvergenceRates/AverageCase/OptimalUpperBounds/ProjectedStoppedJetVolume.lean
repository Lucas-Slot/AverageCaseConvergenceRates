import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReferenceSlopeVariation

/-! Volume of the nonlinear coefficients after projection along both soft slopes.
Each point of the projected set can lift to a different slope and stopping witness. -/

noncomputable section
open Set Metric Complex Filter Finset MeasureTheory
open scoped ENNReal Topology
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def slopeFiberCoordinates {h d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) (G : Form ((3+h)+1) (2*d)) :=
  (splitTiltJet (slopeIndexEquiv hd (softFlagEmbedding h)) (projectiveTaylorBlock le_rfl p U G)).2

theorem projected_stopped_jet_volume (h d : ℕ) (hd : 4 ≤ 2*d) {c δ R t J M L P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hP : 0 ≤ P₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 → ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        {B H Q V : ℝ} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V), P.r/a ≤ η →
        ∀ (T : ChartFrame 2) {m : ℝ}, m ≠ 0 → (∀ z ∈ ball 0 (P₀+5), ‖complexFrame T z‖ ≤ η) →
        ∀ (G : Form ((3+h)+1) (2*d)), G-F ∈ hardPlaneKernel p U → ∀ x : Fin 2 → ℝ, ‖x‖ ≤ P₀ →
        ∀ E W : Set (Fin 12 → ℝ),
        let forms := physicalCoefficientForm hd p U T m (δ*a) G
        let Z := slopeFiberCoordinates (by omega : 1 ≤ 2*d) p U
        (∀ u ∈ E, ∃ (G' : Form ((3+h)+1) (2*d)) (P' : StoppingInput (3+h)) (b : ℝ) (hb : 0 < b),
          Z (forms u) = Z G' ∧ a ≤ 2*b ∧ b ≤ 2*a ∧ P'.r/b ≤ η ∧
          ∃ S' : SampledPlanarResidual G' p U P' b δ hb hδ c B R t H J M Q V,
            (fun i ↦ (binaryComplexRow i (S'.targetSection a T m) (realSlice x)).re) ∈ W) →
          volume E ≤ 2*volume W := by
  classical
  obtain ⟨r,hr,hslope⟩ := reference_target_slope_variation (c := c) (L := L) h d (by omega) hδ hR
  obtain ⟨b₀,hb₀,hhard⟩ := target_hard_bounds (c := c) (L := L) h d (by omega) hδ hR ht hM
  obtain ⟨bMax,τ,hbMax,hb',hτ,hvol⟩ := physical_jet_target_volume (c := c) (L := L) h d hd hδ hR hP
    (lt_min hb₀ (by positivity : 0 < r/2))
  obtain ⟨e,he,heτ,Hhard⟩ := hhard hτ
  obtain ⟨g,hg,Hgraph⟩ := transported_stationary_section (c := c) (L := L) h d (by omega) hδ hR ht hJ hM hbMax
  let η := min e (min g (r/2))
  have hη : 0 < η := lt_min he (lt_min hg (by positivity))
  have hηe : η ≤ e := min_le_left ..
  have hηg : η ≤ g := (min_le_right ..).trans (min_le_left ..)
  have hηr : η ≤ r/2 := (min_le_right ..).trans (min_le_right ..)
  have hbr : bMax ≤ r/2 := hb'.trans (min_le_right ..)
  refine ⟨η,hη,?_⟩
  intro p U hp a ha ha₁ F P B H Q V S hσ T m hm hT G hGF x hx E W forms Z hlift
  let D := ball (0 : Fin 2 → ℂ) (P₀+5)
  let μ : ℝ := 2/(δ^2*a^4)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hxD : realSlice x ∈ D := mem_ball_zero_iff.mpr (by linarith [(norm_realSlice_le x).trans hx])
  have hdisk {z : Fin 2 → ℂ} (hz : z ∈ D) {w : Fin (1+h) → ℂ} (hw : ‖w‖ ≤ bMax) :
      ‖(complexFrame T z,w)‖ < r := max_lt (lt_of_le_of_lt ((hT z hz).trans hηr) (by linarith))
        (lt_of_le_of_lt (hw.trans hbr) (by linarith))
  have hentry (u) (hu : u ∈ E) :
      (∀ z ∈ D, ‖fiberGradient (S.targetValue T μ (forms u)) (z,0)‖ < τ ∧
        ∀ w ∈ closedBall 0 bMax, ‖fiberHessian (S.targetValue T μ (forms u)) (z,w)-diagonalHessian (1+h) 2‖ < 1) ∧
      ∃ K : (Fin 2 → ℂ) → (Fin (1+h) → ℂ),
        (∀ᶠ z in 𝓝 (realSlice x), ‖K z‖ ≤ bMax ∧ fiberGradient (S.targetValue T μ (forms u)) (z,K z) = 0) ∧
        (fun i ↦ (binaryComplexRow i (fun z ↦ S.targetValue T m (forms u) (z,K z)) (realSlice x)).re) ∈ W := by
    obtain ⟨G',P',b,hb,hZ,hab,hba,hσ',S',hbox⟩ := hlift u hu
    have hsub : forms u-F ∈ hardPlaneKernel p U := sub_add_sub_cancel (forms u) G F ▸
      (hardPlaneKernel p U).add_mem (physicalCoefficientForm_mem_fiber hd p U T m (δ*a) G u) hGF
    have hG' : G'-F ∈ hardPlaneKernel p U := sub_add_sub_cancel G' (forms u) F ▸
      (hardPlaneKernel p U).add_mem (frozen_slopes_mem_hardPlaneKernel (by omega) p U G' (forms u) hZ.symm) hsub
    obtain ⟨_,hchange⟩ := hslope hp ha ha₁ S (forms u) G' hZ T μ
    constructor
    · intro z hz
      have hh := Hhard hp ha hb ha₁ S S' hab hba hG' (hσ.trans hηe) T z ((hT z hz).trans hηe)
      have hz₀ : ‖(0 : Fin (1+h) → ℂ)‖ ≤ bMax := by simpa using hbMax.le
      refine ⟨((congrArg norm (hchange z 0 (hdisk hz hz₀)).2.1).trans_lt hh.1),?_⟩
      intro w hw
      rw [(hchange z w (hdisk hz (mem_closedBall_zero_iff.mp hw))).2.2]
      exact hh.2 w (closedBall_subset_closedBall (hb'.trans (min_le_left ..)) hw)
    · let ψ := (((a/b:ℝ):ℂ) • complexFrame T)
      let K (z) := complexFrame (hardBlockChange S.N S'.N).symm (S'.G (ψ z))
      have hgraph (z) (hz : z ∈ D) := Hgraph hp ha hb ha₁ S S' hab hba hG' (hσ'.trans hηg) T z ((hT z hz).trans hηg)
      have hx' := ((hgraph _ hxD).2.1)
      have hsec : AnalyticAt ℂ (S'.targetSection a T m) (realSlice x) := analyticAt_const.mul
        ((S'.analytic_section _ (mem_ball_zero_iff.mpr hx')).comp (f := ψ) (ψ.analyticAt _))
      let κ := (m:ℂ)*(spherePolyMin G'.toMvPolynomial : ℂ)
      obtain ⟨A,hval⟩ := hslope hp ha ha₁ S (forms u) G' hZ T m
      have heq : (fun z ↦ S.targetValue T m (forms u) (z,K z)) =ᶠ[𝓝 (realSlice x)]
          fun z ↦ S'.targetSection a T m z+(A z+κ) := by
        filter_upwards [isOpen_ball.mem_nhds hxD] with z hz
        have hg' := hgraph z hz
        have hK : S.targetValue T m G' (z,K z) = S'.targetSection a T m z+κ := hg'.2.2.2 m
        rw [(hval z (K z) (hdisk hz hg'.1)).1,hK]
        abel
      refine ⟨K,mem_of_superset (isOpen_ball.mem_nhds hxD) (fun z hz ↦
        ⟨(hgraph z hz).1,((hchange z (K z) (hdisk hz (hgraph z hz).1)).2.1).trans (hgraph z hz).2.2.1⟩),?_⟩
      simpa only [binaryComplexRow_add_affine_of_germ A κ heq hsec] using hbox
  let K (u : Fin 12 → ℝ) := if hu : u ∈ E then (hentry u hu).2.choose else 0
  apply hvol hp ha ha₁ S T hm hμ.ne' (fun z hz ↦ (hT z hz).trans (hηe.trans heτ)) G E
    (fun u hu ↦ (hentry u hu).1) x hx K _ W
  · intro u hu
    simpa only [K,dif_pos hu] using (hentry u hu).2.choose_spec.2
  · intro u hu
    simpa only [K,dif_pos hu] using (hentry u hu).2.choose_spec.1

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
