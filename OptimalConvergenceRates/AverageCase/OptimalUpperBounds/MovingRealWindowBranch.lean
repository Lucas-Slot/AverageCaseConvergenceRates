import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowDepth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowOrigin
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowOriginDet

/-! Selection and depth for the physical one- and two-well branches. All input quartic
tests are at the signed origin. The output disk follows the actual selected center. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

/-- The exponentially small physical cap, or a physical cap at the reciprocal height and
its measured majorant throughout sufficiently small disks about the selected center. -/
def SampledPlanarResidual.realWindowDepthResult {h d : ℕ} (hd : 2 ≤ d)
    {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
    {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {j : ℝ} (hj : 0 < j) (A b : ℝ) (two : Bool) (x : Plane) (e : Fin 2 → Plane)
    (κ γ G C₀ l w X D T₀ V₀ C K B₀ C₁ K₁ : ℝ) (u N : ℕ) : Prop :=
  let f := realChartValue (S.signedProfile P.threshold_pos hj A b)
  let ρ := P.r / (a * j)
  let τ := C * ρ / (Real.sqrt A * j ^ 2)
  let T := K * (N + 2 : ℝ) ^ u
  let ν := a ^ 4 / (A * P.r ^ 4)
  let k := 2 / (δ ^ 2 * a ^ 4)
  let RR := transverseWorkingRadius (2 * 8 ^ 6 * V₀) (κ / 4) (2 * (G * Q + X))
  let Y := transverseWeightCost (2 * 8 ^ 6 * V₀) (κ / 4) (2 * (G * Q + X)) T
  let F₅ := (T + 28 ^ 6 * V₀ * X) * C ^ 2
  let Δ := C₁ * ((F₅ + 1 + (T + 1) * C ^ 2 + (24 / t) ^ 5 * M * G ^ 5 * X + 2 * G) * ρ)
  let E := retainedFlagWindow h (by omega : 4 ≤ 2 * d) P.r l (4 * C₀) K₁
  chartCertificate P.f (pathRadiusFraction c (3 + h) * P.r) (k⁻¹ * (ν⁻¹ * (T * (3/4) ^ (N+3))))
    (max (2 * B) (k⁻¹ * max (max V₀ (ν⁻¹ * (T * (384 * 9 ^ (N+4))))) (2 * H ^ 2)))
    (8 * (N+5) + 1 + 2 * (1+h)^2 + ((3+h)-2)) ∨
  ∃ i : Fin 2, let axis := movingRealAxis f (e i) κ w x
    let m := measuredTransverseMinimum axis (movingRealRows f x) RR
    let g := Y * τ ^ 3 / max τ |m|
    chartCertificate P.f (pathRadiusFraction c (3 + h) * P.r) (k⁻¹ * (ν⁻¹ * g))
      (max (2 * B) (k⁻¹ * max (ν⁻¹ * Y) (2 * H ^ 2)))
      (15 + 2 * (1+h)^2 + ((3+h)-2)) ∧
    ∃ r > 0, ∀ {d₀ : ℝ}, d₀ ≤ r → ∀ y ∈ closedBall x d₀,
      ENNReal.ofReal g ≤ mixedRealWellHeight (by omega) two (rationalDenominator d p U)
        j b (1 + 8 * C₀) l B₀ Δ ((1 / 2 : ℝ) / 2) (max D V₀ + 1) (T + 1) X (2 * Y)
        RR τ (T₀ * d₀) (γ / 8) E
        (signedMixedOutput h (by omega) 1 (y, S.signedWellObservation (by omega) hj A b 1 0 y))

set_option maxHeartbeats 1000000 in
/-- Uniform real-well alternatives on the original sampled residual. The amplitude-bin
lower bound and the quartic regime with slack are tested before moving the center.
The resulting common center works for every truncation order. -/
theorem sampled_real_well_branch (h d : ℕ) (hd : 2 ≤ d)
    {R t J M V G Z C₀ c δ Q A₀ W κ γ η : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hQ : 0 ≤ Q) (hA₀ : 0 < A₀) (hW : 0 ≤ W)
    (hκ : 0 < κ) (hγ : 0 < γ) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ (Bcap X w T₀ D V₀ C ε ε₁ ε₂ K B₀ C₁ K₁ : ℝ) (u : ℕ),
      0 < Bcap ∧ 0 < X ∧ 0 < w ∧ w ≤ 1 ∧ 0 < T₀ ∧ 0 < D ∧ 0 < V₀ ∧ 0 < C ∧
      0 < ε ∧ 0 < ε₁ ∧ 0 < ε₂ ∧ 0 < K ∧ 0 < B₀ ∧ 0 < C₁ ∧ 0 < K₁ ∧
    ∀ {l a B H : ℝ} {ha : 0 < a} {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
      {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
      ‖F‖ ≤ Z → ‖frameParameters p U‖ ≤ Z → 0 < l → l ≤ a → a ≤ 2 * l → a ≤ 1 →
      let σ := P.r / a
      σ ≤ 1 → σ ≤ t / 4 → J * σ ^ 2 ≤ min R (t / 8) / 4 →
      (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2 * d) p U F
        (derivativeSlotEmbedding (by omega) k)| ≤ C₀ * jetWidth P.r a (slotKind k)) →
      ∀ {j A : ℝ} (hj : 0 < j) (hA : 0 < A) (b : ℝ), 1 + j + |b| ≤ G →
      Real.sqrt A * j ^ 2 ≤ A₀ →
      let ρ := P.r / (a * j)
      ρ ≤ 1 → ρ * G * X ≤ t / 2 → ρ / (Real.sqrt A * j ^ 2) ≤ ε →
      ∀ v : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile P.threshold_pos hj A b) v 0 →
      (∀ z : Plane, ‖z‖ ≤ 1 → |directionalCoeff v (realSlice z) 4| ≤ W) →
      let f := realChartValue (S.signedProfile P.threshold_pos hj A b)
      A ≤ |(movingRealRows (realChartValue S.b) 0).2.2 0| →
      ∀ (two : Bool) (e : Fin 2 → Plane), (two = false → e 1 = e 0) →
      (∀ i, NondegenerateWell f (e i) κ) →
      RealWellOriginRegime two ((movingRealRows f 0).2.2, e) η γ ε₁ ε₂ →
      (∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3 + h) * P.r) 0
        (max (2 * B) ((2 / (δ ^ 2 * a ^ 4))⁻¹ * max (M * Bcap) (2 * H ^ 2)))
        (k + 2 * (1+h)^2 + ((3+h)-2))) ∨
      ∃ x : Plane, ‖x‖ + 1 ≤ X ∧ ∀ N : ℕ,
        S.realWindowDepthResult hd hj A b two x e κ γ G C₀ l w X D T₀ V₀ C K B₀ C₁ K₁ u N := by
  obtain ⟨Bs, Cs, X, w, εs, T₀, D, hBs, hCs, hX, hw, hw₁, hεs, hT₀, hD, hselect⟩ :=
    sampled_moving_real_vertex hM ht hQ hG hA₀ hW (lt_min hκ (mul_pos (sq_pos_of_pos hκ) hγ)) hκ
  obtain ⟨Bd, Cd, J₀, hBd, hCd, hJ₀, hder⟩ := signed_well_derivatives hM ht hQ hG hA₀ hW
  obtain ⟨B₁, C₂, εd, _, hC₂, hεd, hder⟩ := hder hX.le
  obtain ⟨V₀, C, εv, ε₁, ε₂, K, B₀, C₁, K₁, u, hV₀, hC, hεv, hε₁, hε₂, hK,
    hB₀, hC₁, hK₁, hdepth⟩ := sampled_real_depth_shrinking_disk (ζ := 1 / 2) (c := c) h d hd
      hR ht hJ hM hV hG hZ hC₀ hδ hQ hA₀ hW hκ hγ hη hη₁ (by norm_num) hX.le
  obtain ⟨θ, hθ, hpersist⟩ := movingRealVertex_regime_of_origin hJ₀.le hκ hη hγ hε₁ hε₂ hX.le
  let ε := min (εs / Cs) (min (εd / Cd) (min (εv / C) (θ / (C₂ * Cd))))
  have hε : 0 < ε := lt_min (div_pos hεs hCs) (lt_min (div_pos hεd hCd)
    (lt_min (div_pos hεv hC) (div_pos hθ (mul_pos hC₂ hCd))))
  refine ⟨max Bs Bd, X, w, T₀, D, V₀, C, ε, min ε₁ (κ / 2), min ε₂ (κ / 2), K, B₀, C₁, K₁, u,
    hBs.trans_le (le_max_left ..), hX, hw, hw₁, hT₀, hD, hV₀, hC, hε,
    lt_min hε₁ (by positivity), lt_min hε₂ (by positivity), hK,
    hB₀, hC₁, hK₁, ?_⟩
  intro l a B H ha p U F P S hF hp hl hla hal ha₁ σ hσ hσt hsep hbox j A hj hA b
    hG' hA' ρ hρ₁ hρX hsmall v hv hfour f hlead two e hsame horig hreg
  let z := ρ / (Real.sqrt A * j ^ 2)
  have heq (k : ℝ) : k * (P.r / a) / (Real.sqrt A * j ^ 3) = z * k := by
    dsimp only [z, ρ]
    field_simp
    <;> ring
  have hs : z * Cs ≤ εs := (le_div_iff₀ hCs).mp (hsmall.trans (min_le_left ..))
  have hd' : z * Cd ≤ εd := (le_div_iff₀ hCd).mp
    (hsmall.trans ((min_le_right .. : ε ≤ _).trans (min_le_left ..)))
  have hv' : z * C ≤ εv := (le_div_iff₀ hC).mp (hsmall.trans
    ((min_le_right .. : ε ≤ _).trans ((min_le_right ..).trans (min_le_left ..))))
  have hθ' : z * (C₂ * Cd) ≤ θ := (le_div_iff₀ (mul_pos hC₂ hCd)).mp (hsmall.trans
    ((min_le_right .. : ε ≤ _).trans ((min_le_right ..).trans (min_le_right ..))))
  have hcap {L : ℝ} (hL : L ≤ max Bs Bd) {k : ℕ} (hk : k ≤ 3)
      (hsq : LocalSquareFactors P.f (pathRadiusFraction c (3 + h) * P.r) 0
        (max (2 * B) ((2 / (δ ^ 2 * a ^ 4))⁻¹ * max (M * L) (2 * H ^ 2)))
        (k + 2 * (1+h)^2 + ((3+h)-2))) :
      ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3 + h) * P.r) 0
        (max (2 * B) ((2 / (δ ^ 2 * a ^ 4))⁻¹ * max (M * max Bs Bd) (2 * H ^ 2)))
        (k + 2 * (1+h)^2 + ((3+h)-2)) := by
    refine ⟨k, hk, hsq.mono le_rfl (max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (max_le_max (mul_le_mul_of_nonneg_left hL hM) le_rfl) (by positivity)))⟩
  have hz : realSlice (0 : Plane) = 0 := by ext i; simp [realSlice]
  have hf₀ : AnalyticAt ℝ f 0 := analytic_realChartValue (hz.symm ▸ hv.analyticAt)
  have hlin := realWellOrigin_linear_det hf₀ hκ hγ hsame horig (min_le_right ..) (min_le_right ..) hreg
  rcases hselect S P.threshold_pos hj hA b rfl hG' hA' ((heq Cs).trans_le hs) v hv hfour
    two e hsame horig hlin with hvtx | ⟨k, hk, hsq⟩
  · let S₀ := Classical.choice hvtx
    rcases hder S P.threshold_pos hj hA b rfl hG' hA' ((heq Cd).trans_le hd') v hv hfour with
      ⟨_, h₄, _, _, h₅⟩ | ⟨k, hk, hsq⟩
    · have hnorm : ‖(movingRealRows f 0).2.2‖ ≤ J₀ := by
        simp only [movingRealRows, vertex_output_rows]
        exact (vertexRows_norm (by simp [Pi.norm_single]) (by simp [Pi.norm_single]) _).trans h₄
      have h₅' (y : Plane) (hy : y ∈ closedBall 0 X) : ‖iteratedFDeriv ℝ 5 f y‖ ≤ θ := by
        apply (h₅ y hy).trans
        rw [heq Cd]
        linarith only [hθ']
      have hreg' := hpersist S₀ hw hw₁ hnorm (fun i ↦ (horig i).2.1) h₅'
        (hreg.mono_depth (min_le_left ..) (min_le_left ..))
      have hτ : C * ρ / (Real.sqrt A * j ^ 2) ≤ εv := by
        convert hv' using 1 <;> dsimp only [z] <;> ring
      refine Or.inr ⟨S₀.point, S₀.inside, fun N ↦ ?_⟩
      exact hdepth S hF hp hl hla hal ha₁ hσ hσt hsep hbox hj hA b hG' hA' hρ₁ hρX
        hτ v hv hfour (by simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using hlead)
        hw hw₁ S₀ hreg' N
    · exact Or.inl (hcap (le_max_right ..) hk hsq)
  · exact Or.inl (hcap (le_max_left ..) hk hsq)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
