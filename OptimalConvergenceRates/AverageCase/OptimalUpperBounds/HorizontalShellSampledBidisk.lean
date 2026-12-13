import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellPhysicalWiener
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellPacketCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellSampledPackets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellSeparatedFamily
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedTargetBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedVertexRadius

/-! # The common analytic quartic of the actual sampled signed section -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds


private theorem horizontal_large_radius {D η Q : ℝ} (hD : 0 ≤ D) (hη : 0 < η) :
    ∃ S : ℝ, Q ≤ S ∧ 0 < S ∧ (1+D)/S ≤ 1 ∧ 1728*((1+D)/S) ≤ η/1024 := by
  let S := max Q (max (1+D) (1769472*(1+D)/η))
  have hl : 1+D ≤ S := (le_max_left ..).trans (le_max_right ..)
  have hS : 0 < S := by linarith
  refine ⟨S,le_max_left ..,hS,(div_le_one hS).mpr hl,?_⟩
  have H := (div_le_iff₀ hη).mp ((le_max_right ..).trans (le_max_right ..) :
    1769472*(1+D)/η ≤ S)
  rw [← mul_div_assoc,div_le_div_iff₀ hS (by norm_num : (0:ℝ) < 1024)]
  linarith


private theorem horizontal_transverse_compression {W η : ℝ} (hW : 0 ≤ W) (hη : 0 < η) :
    ∃ r : DiskCompression, 0 < (r:ℝ) ∧ ∀ {N : ℝ}, N ≤ η/512 →
      N + (r:ℝ)*(405*W+N) ≤ η/128 := by
  let K := 405*W+η+1
  have hK : 0 < K := by dsimp [K]; positivity
  let r : DiskCompression := ⟨η/(1024*K),by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      dsimp [K]; linarith⟩
  have hr : 0 < (r:ℝ) := by change 0 < η/(1024*K); positivity
  have hRK : (r:ℝ)*K = η/1024 := by change η/(1024*K)*K = _; field_simp
  refine ⟨r,hr,fun {N} hN ↦ ?_⟩
  have hNK : 405*W+N ≤ K := by dsimp [K]; linarith
  linarith [mul_le_mul_of_nonneg_left hNK r.property.1]


private theorem horizontal_high_cutoff {D D₆ S η : ℝ} (hD : 0 ≤ D) (hD₆ : 0 ≤ D₆)
    (hS : 0 < S) (hη : 0 < η) : ∃ ε > 0, ε ≤ 1 ∧ ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ ε →
      8748*D*τ*S + 8192*D₆*τ^2*S^2 ≤ η/1024 := by
  let L := 8748*D*S+8192*D₆*S^2+1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨min 1 (η/(1024*L)),lt_min zero_lt_one (by positivity),min_le_left ..,?_⟩
  intro τ hτ hτε
  have hτ₁ := hτε.trans (min_le_left ..)
  have hτ' := (le_div_iff₀ (by positivity : 0 < 1024*L)).mp (hτε.trans (min_le_right ..))
  have hs : τ^2 ≤ τ := by simpa [sq] using mul_le_mul_of_nonneg_left hτ₁ hτ
  dsimp only [L] at hτ'
  nlinarith only [hτ',hτ,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 8192*D₆*S^2)]


/-- At fixed normalized horizontal radius, the true sampled signed profile has a
single parameter-holomorphic quartic on a uniform transverse disk, or gives the physical
cap certificate. The radius and the compression are fixed before the sample. -/
theorem signed_horizontal_prepared_bidisk {M t Q G Z W η Q₀ : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hη : 0 < η) (hQ₀ : 0 ≤ Q₀) :
    ∃ (B₀ C S₀ ε : ℝ) (ρ : DiskCompression), 0 < B₀ ∧ 0 < C ∧ Q₀ ≤ S₀ ∧ 0 < S₀ ∧
      0 < (ρ:ℝ) ∧ 0 < ε ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ), P.r=r →
      1+j+|b| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A b) q 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
      let a₄ := directionalCoeff q (Pi.single 0 1) 4
      η ≤ a₄ →
      HorizontalPreparedBidisk (S.signedProfile hr hj A b) S₀ ρ a₄ ∨
      ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀,C,D,hB,hC,hD,hstop⟩ := signed_target_bounds hM ht hQ hG hZ hW
  obtain ⟨S₀,hS,hpos,hDS,hlow⟩ := horizontal_large_radius (Q:=Q₀) hD.le hη
  obtain ⟨ρ,hρ,hcompress⟩ := horizontal_transverse_compression hW hη
  obtain ⟨D₆,ε₁,hD₆,hε₁,hparent⟩ := signed_vertex_parent hM ht hG hZ hC
    (by positivity : 0 ≤ 4*S₀)
  obtain ⟨ε₂,hε₂,hε₂₁,hcut⟩ := horizontal_high_cutoff hD.le hD₆.le hpos hη
  refine ⟨B₀,C,S₀,min ε₁ ε₂,ρ,hB,hC,hS,hpos,hρ,lt_min hε₁ hε₂,?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA b hPr hG' hZ' τ hτε q hq hfour a₄ h₄
  have hτ₂ := hτε.trans (min_le_right ..)
  rcases hstop S hr hj hA b hPr hG' hZ' (hτ₂.trans hε₂₁) q hq hfour with H | hcap
  · left
    obtain ⟨T,hT,hTL,h₆,_⟩ := hparent S hr hj hA b hG' hZ' (hτε.trans (min_le_left ..))
    have hSL : S₀/(T.L:ℝ) ≤ 1/8 := by
      apply (div_le_iff₀ (show 0 < (T.L:ℝ) from T.radius_pos)).mpr
      linarith only [hTL]
    have hτ : 0 ≤ τ := by dsimp [τ]; positivity
    rw [← hT]
    apply T.horizontalWiener_prepared (hT ▸ hq) hpos hSL hW hfour
      (T.horizontalWiener_remainder (hT ▸ hq) hD.le hτ hpos hDS hSL h₆
        (fun i ↦ H.1 (⟨i.val,by omega⟩ : Fin 5)) H.2) ρ (hη.trans_le h₄)
    have Hhi := hcut hτ hτ₂
    exact (hcompress (by linarith)).trans (by linarith)
  · exact Or.inr hcap


open scoped ComplexOrder ComplexConjugate in
/-- The nonnegative quartic witnessing the actual sampled bidisk either has a square-root
sized central root cloud, or has bounded disjoint analytic packets on the whole target strip. -/
theorem horizontal_prepared_bidisk_cluster_alternative :
    ∃ k > 0, ∀ {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {ρ : DiskCompression},
    HorizontalPreparedBidisk f S ρ a₄ →
    ∃ (V : BidiskWiener) (a : ℂ → Fin 4 → ℂ) (p q : ℂ),
      ‖V-seriesMonomial (0,0)‖ ≤ 1/64 ∧ AnalyticOnNhd ℂ a (ball 0 1) ∧
      (∀ y : ℂ, ‖y‖ ≤ 1 → (∀ i, ‖a y i‖ ≤ 1/64) ∧ ∀ i, conj (a (conj y) i) = a y i) ∧
      (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → f ((S:ℂ) • ![x,(ρ:ℂ)*y])*wienerEval V (x,y) =
        (a₄:ℂ)*(S:ℂ)^4*horizontalMonicValue (a y) x) ∧
      (∀ x y : ℝ, |x| < 1 → |y| < 1 → 0 ≤ horizontalMonicValue (a y) x) ∧
      0 ≤ p.im ∧ 0 ≤ q.im ∧ ‖p‖ ≤ 1/2 ∧ ‖q‖ ≤ 1/2 ∧
      (∀ z, horizontalMonicValue (a 0) z = (z-p)*(z-conj p)*(z-q)*(z-conj q)) ∧
      let Δ := max ‖p-(p.re:ℂ)‖ ‖q-(p.re:ℂ)‖
      ∀ {T : ℝ}, 0 < T → Δ ≤ Real.sqrt (T/k) ∨ HorizontalPacketLift a p.re Δ T ![p,conj p,q,conj q] ∨
        HorizontalPacketLift a p.re Δ T ![p,q,conj p,conj q] := by
  obtain ⟨k,hk,H⟩ := horizontal_prepared_pair_alternative
  refine ⟨k,hk,?_⟩
  intro f S a₄ ρ hprep
  obtain ⟨V,a,hV,ha,hA,he,hn⟩ := hprep
  have hn' (x y : ℝ) (hx : |x| < 1) (hy : |y| < 1) : 0 ≤ horizontalMonicValue (a y) x := by
    rw [horizontalMonicValue_axis_eq]
    exact hn x y hx hy
  have hline : NonnegativeDiameter (horizontalMonicValue (a 0)) (3/4) := by
    intro x hx
    have Hx : |x| < 3/4 := by simpa [mem_ball_zero_iff,Real.norm_eq_abs] using hx
    simpa using hn' x 0 (by linarith) (by norm_num)
  obtain ⟨p,q,hp,hq,hp',hq',hroots⟩ := horizontal_monic_conjugates (hA 0 (by norm_num)).1 hline
  refine ⟨V,a,p,q,hV,ha,hA,fun x y hx hy ↦ ?_,hn',hp,hq,hp',hq',hroots,?_⟩
  · rw [horizontalMonicValue_axis_eq]
    exact he x y hx hy
  · intro Δ T hT
    by_cases hw : T ≤ k*Δ^2
    · exact Or.inr (H ha (fun y hy i ↦ ((hA y hy).1 i).trans (by norm_num))
        (fun s w hs hw ↦ hn' s w (by linarith) (by linarith)) hp hq hp' hq' hroots hT hw)
    · apply Or.inl
      apply Real.le_sqrt_of_sq_le
      exact (le_div_iff₀ hk).mpr (by linarith)


/-- The diagonal map of the normalized strip lands inside the preparation bidisk. -/
theorem horizontal_rectangle_map {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1) :
    let φ := fun z : Fin 2 → ℂ ↦ (z 0,(T:ℂ)*z 1)
    (∀ z, AnalyticAt ℂ φ z) ∧ ∀ z, ‖z‖ ≤ 1/4 → φ z ∈ ball (0:ℂ × ℂ) 1 := by
  intro φ
  constructor
  · intro z
    exact ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).prod
      (analyticAt_const.mul ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z))
  · intro z hz
    have h₀ : ‖z 0‖ < 1 := ((norm_le_pi_norm z 0).trans hz).trans_lt (by norm_num)
    have h₁ : ‖(T:ℂ)*z 1‖ < 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hT]
      exact ((mul_le_of_le_one_left (norm_nonneg _) hT₁).trans
        ((norm_le_pi_norm z 1).trans hz)).trans_lt (by norm_num)
    exact mem_ball_zero_iff.mpr (max_lt h₀ h₁)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
