import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveStationarySection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFrameBounds

/-! A true stationary section at every sampled point and frame of a
physical planar stop. The constants are uniform in the entire
curvature hierarchy and in the two free slope coefficients. -/

noncomputable section
open Set Metric Complex Finset
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_stationary_section {h : ℕ} {c L A δ M : ℝ} (hc : 0 < c) (hL : 1 ≤ L)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ τ t H J M' R C : ℝ, 0 < τ ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < M' ∧ 0 < R ∧ 0 ≤ C ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {P : StoppingInput (3+h)} {T : StoppingInput 2}
        (F : Form ((3+h)+1) (2*d)) (p x : Fin (3+h) → ℝ) (W V : RealFrame (3+h)),
        P.f = translatedChart F p → ‖x‖ < (P.L : ℝ) → ∀ {r s : ℝ}, 0 < r → r ≤ s → 0 < s → s ≤ 1 →
        StoppedFlagAt P x W L A r s → HardBlockAt P T x W c →
        let a : ℝ := T.L
        let σ := r/a
        let D := parentWidth a (fun i ↦ frameJet P x W (secondAxes i i))
        σ ≤ τ → (∀ i, frameColumn V i = D i • frameColumn W i) →
        (∀ i, |(a^4)⁻¹ * frameJet P x V (firstAxis i)| ≤ A*σ^3) →
        (∀ i j, i.val < 2 → |(a^4)⁻¹ * frameJet P x V (secondAxes i j)| ≤ A*σ^2) →
        (∀ i j, 2 ≤ i.val → (a^4)⁻¹ * frameJet P x V (secondAxes i j) = if i=j then 1 else 0) →
        AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4 : ℝ)) →
        (∀ z ∈ closedBall 0 (1/4 : ℝ), ‖parentChart P a δ x V z‖ ≤ M) →
        ∀ {η : ℝ}, 0 ≤ η → 2*η ≤ 1/4 → (Fintype.card (FlagAxis h) : ℝ)*η ≤ 1/4 →
        ∀ u ∈ flagSamplingBox h η r s,
          ∃ (K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
            (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
            (B : (HardFlagAxis h → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
            (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)),
            SampledFlagGeometry u a σ A (2+δ⁻¹+2*Real.sqrt A*(1+δ⁻¹)) (max 1 (Real.sqrt ((3/4 : ℝ)*c))⁻¹)
              D (realSlice (fun i ↦ reindexFlag h (u none) i / D i / δ)) K N B ∧
            let y := p + (x + W (reindexFlag h (u none)))
            let U := (coordinateFlagFrame K).trans W
            let E := coordinateFlagFrame (sampledBlockFrame a δ (ne_of_gt (show 0 < a from T.radius_pos)) hδ.ne' N)
            let slots := univ.map (softFlagEmbedding h)
            let S := rectangularFrame (fun i j ↦ a * reindexFlag h (K (Pi.single (.inl j) 1)) i / D i)
            let o := realSlice (fun i ↦ reindexFlag h (u none) i / D i / δ)
            let f (z : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) := ((2/δ^2 : ℝ) : ℂ) * parentChart P a δ x V
              (o + S z.1 + castCoordinates (flagProductSize h).symm (hardGraphEmbedding (sampledHardGraph B) z.2))
            let e := packFlagProduct h
            let g (z) := f (e.symm (I (e z)))
            (∀ z ∈ ball 0 R, AnalyticAt ℂ I z ∧ ‖I z‖ ≤ 8*‖z‖ ∧ ‖I z-z‖ ≤ C*‖z‖^5 ∧
              I z + tiltError d slots y (complexFrame (E.trans U)) (I z) = z ∧
              (∀ i ∉ slots, I z i = z i) ∧ ((∀ i, (z i).im=0) → ∀ i, (I z i).im=0) ∧
              ∀ v ∈ closedBall 0 R, v + tiltError d slots y (complexFrame (E.trans U)) v = z → v = I z) ∧
            AnalyticOnNhd ℂ f (ball 0 t) ∧ (∀ z ∈ ball 0 t, ‖f z‖ ≤ M') ∧
            ‖fiberGradient f 0‖ ≤ M'*σ^2 ∧ ‖fiberHessian f 0 - diagonalHessian (1+h) 2‖ ≤ M'*σ ∧
            (∀ u : Fin 2 → ℂ, ‖hardGradientEval _ (1+h) ((fderiv ℂ (fderiv ℂ f) 0) (u,0))‖ ≤ M'*σ*‖u‖) ∧
            HasStationarySection g σ t H J M' := by
  let H₀ := max 1 (Real.sqrt ((3/4 : ℝ)*c))⁻¹
  let D := 2+δ⁻¹+2*Real.sqrt A*(1+δ⁻¹)
  let D' := max 1 (max D (((1+h : ℕ) : ℝ)*H₀))
  have hH₀ : 1 ≤ H₀ := le_max_left ..
  have hL₀ := zero_le_one.trans hL
  have hH₀' := zero_le_one.trans hH₀
  have hD' : 1 ≤ D' := le_max_left ..
  have hDD : D ≤ D' := (le_max_left ..).trans (le_max_right ..)
  have hHD : ((1+h : ℕ) : ℝ)*H₀ ≤ D' := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨S₀,M',hS₀,hM',hjets⟩ := physical_fiber_jets (1+h) hδ hA hM hD'
  obtain ⟨R,C,hR,hC,hinv⟩ := exact_soft_chart_inverse_order_five_unique (3+h)
    (show 0 ≤ L*δ*(4*H₀) by positivity)
  obtain ⟨t,H,J,ht,hH,_,hJ,hstation⟩ := projective_stationary_section (h := h) hR hS₀ hC hM'.le hM'.le
  let τ := min 1 (min t S₀)
  have hτ : 0 < τ := lt_min zero_lt_one (lt_min ht hS₀)
  refine ⟨τ,min t S₀,H,J,M',R,C,hτ,lt_min ht hS₀,hH,hJ,hM',hR,hC,?_⟩
  intro d hd P T F p x W V hf hx r s hr hrs hs hs' Hw Hb a σ Dphys hσ hcol hg hsoft hhard ha hb η hη hη' hdim u hu
  have ha₀ : 0 < a := T.radius_pos
  have hσ₀ : 0 < σ := div_pos hr ha₀
  have hσ₁ := hσ.trans (min_le_left .. : τ ≤ 1)
  have hσt := hσ.trans ((min_le_right ..).trans (min_le_left ..) : τ ≤ t)
  have hσS := hσ.trans ((min_le_right ..).trans (min_le_right ..) : τ ≤ S₀)
  obtain ⟨K,N,B,hgeometry⟩ :=
    sampled_flag_geometry hc hA hr.le hrs hs hs' hδ Hw Hb hη hη' hdim hu hσ₁
  have hdata := hgeometry
  obtain ⟨hK,hKn,hKi,hN,hB,hHmat,hSmat,hdisks,hdisks',_⟩ := hdata
  let y := p + (x + W (reindexFlag h (u none)))
  let U := (coordinateFlagFrame K).trans W
  let E := coordinateFlagFrame (sampledBlockFrame a δ ha₀.ne' hδ.ne' N)
  let slots := univ.map (softFlagEmbedding h)
  let S := rectangularFrame (fun i j ↦ a * reindexFlag h (K (Pi.single (.inl j) 1)) i / Dphys i)
  let o := realSlice (fun i ↦ reindexFlag h (u none) i / Dphys i / δ)
  have hframe := (sampled_physical_frame_bounds ha₀ T.radius_le hδ hH₀ hL (le_refl ‖y‖)
    W Hw.forward Hw.backward K hKn hKi N hN).2
  obtain ⟨I,hI⟩ := hinv d hd slots y (E.trans U) hframe
  obtain ⟨hfa,hfb,hfg,hfh,hfm⟩ := hjets (flagProductSize h) hσ₀ hσS hx hg hsoft hhard ha hb o S (sampledHardGraph B)
    (fun z ↦ (hdisks z).trans (mul_le_mul_of_nonneg_right hDD (add_nonneg hσ₀.le (norm_nonneg _))))
    (fun z i hi ↦ (hdisks' z i hi).trans (mul_le_mul_of_nonneg_right hDD (sq_nonneg _))) (hB.trans hHD)
  have hDphys (i) : 0 < Dphys i := (parentWidth_estimates ha₀
    (by positivity : 0 < (3/4 : ℝ)*c) _ Hb.diagonal i).1
  have hDs (i : Fin 2) : Dphys (flagAxisEquiv h (.inl i)) = a := if_pos i.isLt
  have sub := ball_subset_ball (x := (0 : (Fin 2 → ℂ) × (Fin (1+h) → ℂ))) (min_le_right t S₀)
  refine ⟨K,N,B,I,hgeometry,?_,hfa.mono sub,fun z hz ↦ hfb z (sub hz),hfg,hfh,hfm,?_⟩
  · intro z hz
    obtain ⟨hm,he,hinv',hIa,hi,hr',hu'⟩ := hI z hz
    exact ⟨hIa,hm,he,hinv',hi,hr',hu'⟩
  · apply HasStationarySection.mono_radius (t := t) _ (min_le_left ..)
    exact hstation hσ₀.le hσt (m := 2/(δ^2*a^4)) (by positivity) F y U E I _
      (sampled_projective_objective F p x P hf W V ha₀ hδ u K hK N B Dphys hDphys hDs hcol hHmat hSmat)
      (fun z hz ↦ (hI z hz).2.2.2.1) (fun z hz ↦ ⟨(hI z hz).1,(hI z hz).2.1⟩)
      (fun z hz ↦ (hI z hz).2.2.2.2.2.1) hfa hfb hfg hfh hfm

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
