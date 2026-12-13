import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedJetVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransportedSection

/-! A fixed-center volume estimate for the actual residuals selected at the
terminal stops. The physical coefficient volume uses the true widths at
the selected center in the prescribed outer normalization. -/

noncomputable section
open Set Metric Complex Filter Finset MeasureTheory
open scoped Topology ENNReal
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def SampledPlanarResidual.targetSection {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (aRef : ℝ) (T : ChartFrame 2) (m : ℝ) (z : Fin 2 → ℂ) :=
  ((m/(2/(δ^2*a^4)) : ℝ) : ℂ)*S.b (((aRef/a : ℝ) : ℂ) • complexFrame T z)

theorem true_stopped_jet_volume (h d : ℕ) (hd : 4 ≤ 2*d) {c δ R t J M L P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hP : 0 ≤ P₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 → ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        {B H Q V : ℝ} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V), P.r/a ≤ η →
        ∀ (T : ChartFrame 2) {m : ℝ}, m ≠ 0 → (∀ z ∈ ball 0 (P₀+5), ‖complexFrame T z‖ ≤ η) →
        ∀ (G : Form ((3+h)+1) (2*d)), G-F ∈ hardPlaneKernel p U → ∀ (x : Fin 2 → ℝ), ‖x‖ ≤ P₀ →
        ∀ (E : Set (Fin 12 → ℝ)) (W : Set (Fin 12 → ℝ)),
        let forms := physicalCoefficientForm hd p U T m (δ*a) G
        (∀ u ∈ E, ∃ (P' : StoppingInput (3+h)) (b : ℝ) (hb : 0 < b),
          a ≤ 2*b ∧ b ≤ 2*a ∧ P'.r/b ≤ η ∧
          ∃ S' : SampledPlanarResidual (forms u) p U P' b δ hb hδ c B R t H J M Q V,
            (fun i ↦ (binaryComplexRow i (S'.targetSection a T m) (realSlice x)).re) ∈ W) →
          volume E ≤ 2*volume W := by
  classical
  obtain ⟨bMax,τ,hbMax,hτ,hvol⟩ := stopped_jet_target_volume (c := c) (L := L) h d hd hδ hR ht hM hP
  obtain ⟨η,hη,hgraph⟩ := transported_stationary_section (c := c) (L := L) h d (by omega) hδ hR ht hJ hM hbMax
  refine ⟨min τ η,lt_min hτ hη,?_⟩
  intro p U hp a ha ha₁ F P B H Q V S hσ T m hm hT G hGF x hx E W forms he
  let D := ball (0 : Fin 2 → ℂ) (P₀+5)
  let μ : ℝ := 2/(δ^2*a^4)
  have hxD : realSlice x ∈ D := mem_ball_zero_iff.mpr (by linarith [(norm_realSlice_le x).trans hx])
  have hgraphs (u) (hu : u ∈ E) : ∃ K : (Fin 2 → ℂ) → (Fin (1+h) → ℂ),
      (∀ᶠ z in 𝓝 (realSlice x), ‖K z‖ ≤ bMax ∧ fiberGradient (S.targetValue T μ (forms u)) (z,K z) = 0) ∧
        (fun i ↦ (binaryComplexRow i (fun z ↦ S.targetValue T m (forms u) (z,K z)) (realSlice x)).re) ∈ W := by
    obtain ⟨P',b,hb,hab,hba,hσ',S',hbox⟩ := he u hu
    have hsub : forms u-F ∈ hardPlaneKernel p U := sub_add_sub_cancel (forms u) G F ▸
      (hardPlaneKernel p U).add_mem (physicalCoefficientForm_mem_fiber hd p U T m (δ*a) G u) hGF
    let ψ := (((a/b:ℝ):ℂ) • complexFrame T)
    let K (z) := complexFrame (hardBlockChange S.N S'.N).symm (S'.G (ψ z))
    have hg (z) (hz : z ∈ D) := hgraph hp ha hb ha₁ S S' hab hba hsub (hσ'.trans (min_le_right ..)) T z
      ((hT z hz).trans (min_le_right ..))
    have hx' := ((hg _ hxD).2.1)
    have hsec : AnalyticAt ℂ (S'.targetSection a T m) (realSlice x) := analyticAt_const.mul
      ((S'.analytic_section _ (mem_ball_zero_iff.mpr hx')).comp (f := ψ) (ψ.analyticAt _))
    let κ := (m:ℂ)*(spherePolyMin (forms u).toMvPolynomial : ℂ)
    have hval : (fun z ↦ S.targetValue T m (forms u) (z,K z)) =ᶠ[𝓝 (realSlice x)]
        fun z ↦ S'.targetSection a T m z+κ := mem_of_superset (isOpen_ball.mem_nhds hxD)
          (fun z hz ↦ (hg z hz).2.2.2 m)
    refine ⟨K,mem_of_superset (isOpen_ball.mem_nhds hxD) (fun z hz ↦ ⟨(hg z hz).1,(hg z hz).2.2.1⟩),?_⟩
    simpa only [binaryComplexRow_add_const_of_germ κ hval hsec] using hbox
  let K (u : Fin 12 → ℝ) := if hu : u ∈ E then (hgraphs u hu).choose else 0
  apply hvol hp ha ha₁ S (hσ.trans (min_le_left ..)) T hm (fun z hz ↦ (hT z hz).trans (min_le_left ..))
    G hGF E _ x hx K _ W
  · intro u hu
    simpa only [K,dif_pos hu] using (hgraphs u hu).choose_spec.2
  · intro u hu
    obtain ⟨P',b,hb,hl,hr,_,S',_⟩ := he u hu
    exact ⟨P',b,hb,hl,hr,⟨S'⟩⟩
  · intro u hu
    simpa only [K,dif_pos hu] using (hgraphs u hu).choose_spec.1

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
