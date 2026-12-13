import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedPlanarSection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryFlagIncidence
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalObservationCoordinates

/-! Jet bounds and planar residuals on the same sampled flag of a stopped projective chart. -/

noncomputable section

open Set Metric MeasureTheory
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem conditionedCharts_given_frame {n : ℕ} {Z : ℝ} (hZ : 0 ≤ Z) {p : AffineParameters n}
    (hp : p ∈ conditionedCharts n Z) {U : ChartFrame n} (hU : p = (frameParameters p.1 U).1) :
    ‖frameParameters p.1 U‖ ≤ max Z (Z^2) := by
  obtain ⟨V,hV,hbound⟩ := conditionedCharts_frame hZ hp
  have he : observationMatrixOf V = observationMatrixOf U := congrArg Prod.snd (hV.symm.trans hU)
  have he' : V = U := LinearEquiv.ext fun v ↦ by
    simpa only [observationMatrixOf_mulVec] using congrArg (fun M ↦ M.mulVec v) he
  exact he' ▸ hbound

theorem jetWidth_change_scale {r a s K : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hK : 1 ≤ K) (hsa : s ≤ K*a) (i : Fin 10) :
    jetWidth r s i ≤ K^2 * jetWidth r a i := by
  have hK₀ := zero_le_one.trans hK
  have hK₂ : K ≤ K^2 := by nlinarith [mul_nonneg hK₀ (sub_nonneg.mpr hK)]
  have hs' := hsa.trans (mul_le_mul_of_nonneg_right hK₂ ha)
  have hs₂ := pow_le_pow_left₀ hs hsa 2
  rw [mul_pow] at hs₂
  have hconst (x : ℝ) (hx : 0 ≤ x) : x ≤ K^2*x := le_mul_of_one_le_left hx (hK.trans hK₂)
  have hlin (x : ℝ) (hx : 0 ≤ x) : x*s ≤ K^2*(x*a) := by
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hs' hx
  fin_cases i
  · exact hconst (r^3) (pow_nonneg hr _)
  · exact hlin (r^2) (sq_nonneg r)
  · exact hconst (r^2) (sq_nonneg r)
  · exact hconst (r^2) (sq_nonneg r)
  · exact hlin r hr
  · exact hconst r hr
  · exact hs₂
  · exact hs'
  · exact hconst r hr
  · exact hs'

/-- A stopped chart sweeps an entire box of physical flags. On each flag the original
planar residual and the Gaussian jet inequalities hold at the same center and frame.
All sampling and jet constants are uniform in the stopping path and its radius. -/
theorem stopped_planar_flag_sampling (h d : ℕ) (hd : 2 ≤ d) {c B K₀ F₀ X : ℝ}
    (hc : 0 < c) (hB : 1 ≤ B) (hK : 0 ≤ K₀) (hF₀ : 0 ≤ F₀) (hX : 0 ≤ X) :
    ∃ Z C₀ g δ τ R t H J M Q V : ℝ, 0 ≤ Z ∧ 0 ≤ C₀ ∧ 0 < g ∧ ∃ hδ : 0 < δ,
      0 < τ ∧ 0 < R ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < M ∧ 0 < Q ∧ 0 ≤ V ∧
      ∀ (F : Form ((3+h)+1) (2*d)) (p : Fin (3+h) → ℝ)
        {P : StoppingInput (3+h)} {T : StoppingInput 2}, ‖F‖ ≤ F₀ → ‖p‖ ≤ X →
        P.f = translatedChart F p → ReachesStoppedResidual c B P T → P.K ≤ K₀ →
        P.r/(T.L : ℝ) ≤ τ →
        ∃ (W : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ)) (base : PhysicalFlagSample h),
          |LinearMap.det W.symm.toLinearMap| = 1 ∧
          ∀ u ∈ flagSamplingBox h g P.r (planarShellScale P T c),
            let θ (j : Option (FlagAxis h)) := base j + W (u j)
            let z := physicalFlagParameters θ
            θ ∈ physicalFlagDomain h Z ∧ ‖F‖ ≤ max Z (Z^2) ∧ ∃ U : ChartFrame (3+h),
              z = (frameParameters z.1 U).1 ∧ ‖frameParameters z.1 U‖ ≤ max Z (Z^2) ∧
              (∀ i : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) z.1 U F
                (derivativeSlotEmbedding (by omega) i)| ≤ C₀ * jetWidth P.r (T.L:ℝ) (slotKind i)) ∧
              Nonempty (SampledPlanarResidual F z.1 U P (T.L:ℝ) δ T.radius_pos hδ c B R t H J M Q V) := by
  obtain ⟨L,A,δ,τ,R,t,H,J,M,Q,V,hL,hA,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,hsec⟩ :=
    stopped_planar_section h hc hB hK
  obtain ⟨Z,D,hZ,hD,hjets⟩ := nested_flag_sampling_jets (h := h) (by omega : 3 ≤ 2*d)
    hF₀ (show 0 ≤ X+1 by linarith) (zero_lt_one.trans_le hL) hA.le
  let k := max 1 (max (((min 1 (c/4))^(3+h))⁻¹) (2/c))
  have hk : 1 ≤ k := le_max_left ..
  let N : ℝ := Fintype.card (FlagAxis h)
  let g := 1/(8*(N+1))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hg : 0 < g := by dsimp [g]; positivity
  have hg₁ : 2*g ≤ 1/4 := by dsimp [g]; field_simp; linarith
  have hg₂ : N*g ≤ 1/4 := by dsimp [g]; field_simp; linarith
  refine ⟨Z,D*k^2,g,δ,τ,R,t,H,J,M,Q,V,hZ,mul_nonneg hD (sq_nonneg _),hg,hδ,
    hτ,hR,ht,hH,hJ,hM,hQ,hV,?_⟩
  intro F p P T hF hp hf path hPK hσ
  obtain ⟨x,W,_,hflag,hsample⟩ := hsec hd F p hf path hPK hσ
  have hn := hflag.projectiveAt hp hf
  let e := reindexFlag h
  let W' := (e.trans W).trans e.symm
  let x' := e.symm (p+x)
  change NestedFlagAt F x' W' (X+1) L A P.r (planarShellScale P T c) at hn
  refine ⟨W',adaptedSampleBase x' W',hn.2.1,?_⟩
  intro u hu θ z
  obtain ⟨K,hcol,hres⟩ := hsample hg.le hg₁ hg₂ u hu
  obtain ⟨hrs,hs,hsa,_,_⟩ := planarShellScale_bounds path hc
  have hjet := hjets P.threshold_pos hrs hs hF hn hg.le (by linarith only [hg₁]) hg₂ u hu
  change (F,θ) ∈ sampledFlagJetSet _ (physicalFlagDomain h Z) _ _ _ _ _ at hjet
  let U := (coordinateFlagFrame K).trans W
  let y := p+(x+W (e (u none)))
  have hcol' (j) : θ (some j) = W' (K (Pi.single j 1)) := by
    rw [hcol,map_add]
    rfl
  have hpar := sample_frame_parameters x' (u none) W' K θ rfl hcol'
  have he : coordinateFlagFrame W' = W := LinearEquiv.ext fun v ↦ by
    simp [W',e,coordinateFlagFrame]
  rw [he] at hpar
  have hcenter : e (x'+W' (u none)) = y := by simp [e,x',W',y,add_assoc]
  change z = (frameParameters (e (x'+W' (u none))) U).1 at hpar
  rw [hcenter] at hpar
  have hy : z.1 = y := congrArg Prod.fst hpar
  have hpar' : z = (frameParameters z.1 U).1 := by rw [hy]; exact hpar
  refine ⟨hjet.1,hjet.2.1,U,hpar',conditionedCharts_given_frame hZ hjet.1.2 hpar',?_,?_⟩
  · intro i
    have hi := hjet.2.2 i
    change |movingTaylorBlock (F,z) _| ≤ D * _ at hi
    rw [hpar,movingTaylorBlock_eq (by omega : 3 ≤ 2*d)] at hi
    rw [hy,mul_assoc]
    exact hi.trans (mul_le_mul_of_nonneg_left (jetWidth_change_scale P.threshold_pos.le
      T.radius_pos.le (P.threshold_pos.le.trans hrs) hk
      (hsa.trans (mul_le_mul_of_nonneg_right (le_max_right ..) T.radius_pos.le)) _) hD)
  · rw [hy]
    exact hres

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
