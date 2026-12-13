import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalStationarySection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalResidualTrace
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalSoftValue
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedParentCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPlanarResidual

/-! A planar section of the original projective objective at a sampled flag.
Its real values on the target disk are fourth order. Every local square
certificate for the section lifts to the initial chart at the same physical height. -/

noncomputable section
open Set Metric Complex Finset
open scoped ComplexOrder
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stopped_planar_section (h : ℕ) {c B K₀ : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hK : 0 ≤ K₀) :
    ∃ L A δ τ R t H J M Q V : ℝ, 1 ≤ L ∧ 0 < A ∧ ∃ hδ : 0 < δ,
      0 < τ ∧ 0 < R ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < M ∧ 0 < Q ∧ 0 ≤ V ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ (F : Form ((3+h)+1) (2*d)) (p : Fin (3+h) → ℝ)
        {P : StoppingInput (3+h)} {T : StoppingInput 2}, P.f = translatedChart F p →
        ReachesStoppedResidual c B P T → P.K ≤ K₀ → P.r/(T.L : ℝ) ≤ τ →
        let s := planarShellScale P T c
        ∃ (x : Fin (3+h) → ℝ) (W : RealFrame (3+h)), ‖x‖ ≤ (P.L : ℝ)/2 ∧
          StoppedFlagAt P x W L A P.r s ∧
          ∀ {η : ℝ}, 0 ≤ η → 2*η ≤ 1/4 → (Fintype.card (FlagAxis h) : ℝ)*η ≤ 1/4 →
          ∀ u ∈ flagSamplingBox h η P.r s,
            ∃ K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ),
              (∀ j, K (Pi.single j 1) = (1/2 : ℝ) • Pi.single j 1 + u (some j)) ∧
              Nonempty (SampledPlanarResidual F (p + (x + W (reindexFlag h (u none))))
                ((coordinateFlagFrame K).trans W) P (T.L : ℝ) δ T.radius_pos hδ c B R t H J M Q V) := by
  obtain ⟨L,A,δ,M₀,q,J₀,hL,hA,hδ,_,hM₀,hq,hq₁,hJ₀,hparent⟩ :=
    stopped_parent_coordinates_with_graph (3+h) hc hB hK
  obtain ⟨τ₀,t,H,J,M,R,C,hτ₀,ht,hH,hJ,hM,hR,hC,hsec⟩ :=
    physical_stationary_section (h := h) hc hL hA.le hδ hM₀.le
  let D := 2+δ⁻¹+2*Real.sqrt A*(1+δ⁻¹)
  let H₀ := max 1 (Real.sqrt ((3/4 : ℝ)*c))⁻¹
  let k := ((1+h : ℕ) : ℝ)
  let D' := max D (max (2*Real.sqrt A) (k*H₀))
  let X := 8*(J₀/δ+D')*(1+D')
  let Y := J₀/δ+D'+D'*X
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hH₀ : 1 ≤ H₀ := le_max_left ..
  have h₀ := zero_le_one.trans hH₀
  have hD' : 0 ≤ D' := hD.trans (le_max_left ..)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  obtain ⟨τ₁,Q,hτ₁,hQ,htrace⟩ :=
    physical_residual_trace (h := h) hR (show 0 ≤ L*δ*(4*H₀) by positivity) hX hY hq ht hH
  let Z := 1+9*D+k*H₀*(2*Real.sqrt A)+M
  have hZ : 0 < Z := by dsimp [Z,k]; positivity
  let τ := min (min 1 (min τ₀ τ₁)) (min (min (t/2) (R/2)) ((1/8)/Z))
  have hτ : 0 < τ := lt_min (lt_min zero_lt_one (lt_min hτ₀ hτ₁))
    (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  let V := sampledValueBound (3+h) δ A D (B^4) M₀
  refine ⟨L,A,δ,τ,R,t,H,J,M,Q,V,hL,hA,hδ,hτ,hR,ht,hH,hJ,hM,hQ,?_,?_⟩
  · dsimp [V,sampledValueBound]; positivity
  intro d hd F p P T hf path hPK hστ s
  let a : ℝ := T.L
  let σ := P.r/a
  have ha : 0 < a := T.radius_pos
  have hσ : 0 < σ := div_pos P.threshold_pos ha
  have hle : σ ≤ min 1 (min τ₀ τ₁) := hστ.trans (min_le_left ..)
  have hr : P.r ≤ a := (div_le_one ha).mp (hle.trans (min_le_left ..))
  have hτ' : σ ≤ min (min (t/2) (R/2)) ((1/8)/Z) := hστ.trans (min_le_right ..)
  have hσt : σ < t := lt_of_le_of_lt (hτ'.trans ((min_le_left ..).trans (min_le_left ..))) (by linarith)
  have hσR : σ < R := lt_of_le_of_lt (hτ'.trans ((min_le_left ..).trans (min_le_right ..))) (by linarith)
  have hz := (le_div_iff₀ hZ).mp (hτ'.trans (min_le_right ..))
  have hsmall (b : ℝ) (hb : b ≤ Z) : b*σ ≤ 1/8 := (mul_le_mul_of_nonneg_right hb hσ.le).trans (by linarith only [hz])
  have hkH : 0 ≤ k*H₀*(2*Real.sqrt A) := by dsimp [k]; positivity
  have hdisk := hsmall (9*D) (by dsimp only [Z]; linarith)
  have hgraph := hsmall (k*H₀*(2*Real.sqrt A)) (by dsimp only [Z]; linarith)
  have hmet := hsmall M (by dsimp only [Z]; linarith)
  obtain ⟨x,W,V',hx,hw,hb,hg,hcol,hval,hgrad,hsoft,hhard,hpa,hpb⟩ := hparent path hPK hr
  have hx' : ‖x‖ < (P.L : ℝ) := by linarith [P.radius_pos]
  obtain ⟨hrs,hs,_,_,_⟩ := planarShellScale_bounds path hc
  refine ⟨x,W,hx,hw,?_⟩
  intro η hη hη' hdim u hu
  obtain ⟨K,N,B',I,hgeom,hI,hfa,hfb,hfg,hfh,hfm,hS⟩ := hsec hd F p x W V' hf hx' P.threshold_pos hrs
    (P.threshold_pos.trans_le hrs) hs hw hb (hle.trans ((min_le_right ..).trans (min_le_left ..)))
    hcol hgrad hsoft hhard hpa hpb hη hη' hdim u hu
  let y := p + (x + W (reindexFlag h (u none)))
  let U := (coordinateFlagFrame K).trans W
  let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' N)
  let d' := parentWidth a (fun i ↦ frameJet P x W (secondAxes i i))
  let S := rectangularFrame (fun i j ↦ a * reindexFlag h (K (Pi.single (.inl j) 1)) i / d' i)
  let o := realSlice (fun i ↦ reindexFlag h (u none) i / d' i / δ)
  let f (z : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) := ((2/δ^2 : ℝ) : ℂ) * parentChart P a δ x V'
    (o + S z.1 + castCoordinates (flagProductSize h).symm (hardGraphEmbedding (sampledHardGraph B') z.2))
  let m := 2/(δ^2*a^4)
  have hm : 0 < m := by dsimp [m]; positivity
  have hdata := hgeom
  obtain ⟨hcolK,hKn,hKi,hN,_,hmat,hmat',_⟩ := hdata
  have hframe := (sampled_physical_frame_bounds ha T.radius_le hδ hH₀ hL (le_refl ‖y‖)
    W hw.forward hw.backward K hKn hKi N hN).2
  obtain ⟨v,w,hvw,hreal⟩ := physical_terminal_surface x W V' hq₁ (zero_le_one.trans hJ₀) hc hA.le hδ
    hD h₀ hσ.le hg hb u K N B' hcol hgeom (by linarith only [hgraph])
  have hid (z : Fin 2 → ℝ) (hz : ‖z‖ ≤ q) :
      f (v (realSlice z),w (realSlice z)) = (m : ℂ)*T.f (realSlice (a • z)) := by
    refine ((hreal z hz).2.2).trans ?_
    dsimp only [m]
    rw [Complex.real_smul,←mul_assoc,←Complex.ofReal_mul]
    congr 2
    ring
  obtain ⟨b,G,he,hG,hGr,hba,hbb,hbr,hmin,htr⟩ := htrace hσ (hle.trans ((min_le_right ..).trans (min_le_right ..)))
    (by omega : 1 ≤ d) y (E.trans U) hframe I (fun z hz ↦ (hI z hz).2.2.2.2.2.2) v w hvw
    (fun z hz ↦ ⟨(hreal z hz).1,(hreal z hz).2.1⟩) f T.f ha hm hid hS
  have hfv := physical_soft_value F p x hf hx' V' hA.le hD hM₀.le hσ.le hval hsoft hhard hpa hpb
    u d' K N B' hdisk hgeom
  refine ⟨K,hcolK,N,hN,I,f,b,G,?_,?_,⟨C,hC,fun z hz ↦ (hI z hz).2.2.1⟩,
    hfa 0 (mem_ball_self ht),hfh.trans (by linarith only [hmet]),
    ⟨hfa,hfb,hfg,le_min hfh (hfh.trans hmet),hfm⟩,he,fun z hz ↦ (hG z hz).1,
    fun z hz ↦ (hG z hz).2.1,fun z hz ↦ (hG z hz).2.2,fun z hz ↦ (hI z hz).1,
    hGr,hba,hbb,fun z hz ↦ (hbr z hz).1,?_,hfv,?_,?_⟩
  · exact sampled_projective_objective F p x P hf W V' ha hδ u K hcolK N B' d'
      (fun i ↦ (parentWidth_estimates ha (by positivity : 0 < (3/4 : ℝ)*c) _ hb.diagonal i).1)
      (fun j ↦ if_pos j.isLt) hcol hmat hmat'
  · intro z hz
    obtain ⟨ha',hn,_,hi,hh,hr',hu'⟩ := hI z hz
    exact ⟨hn,hi,hr',hu'⟩
  · intro z hz w hw
    simpa only [flagPullback,packFlagReal,←packFlagProduct_real] using hmin z hz w hw
  · apply stationary_soft_disk_value hσR I (fun z hz ↦ (hI z hz).2.1) (fun z hz ↦ (hI z hz).2.2.2.2.2.1)
      (fun z hz ↦ (hI z hz).2.2.2.2.1) f b (fun z hz ↦ (hbr z (hz.trans_lt hσt)).2) hfv
  · intro k η C hb'
    have hleaf := htr hb'
    have hrad : T.r ≤ a*σ := by
      rw [show a*σ=P.r by dsimp [σ]; field_simp]
      exact path.terminal.2.2.1
    have hh := path.lift hc (zero_le_one.trans hB) zero_lt_one le_rfl (hleaf.mono (by simpa using hrad : 1*T.r ≤ a*σ) le_rfl)
    simpa only [mul_one] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
