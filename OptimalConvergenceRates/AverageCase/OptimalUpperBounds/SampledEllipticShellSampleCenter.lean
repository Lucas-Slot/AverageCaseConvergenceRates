import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMoving
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledWellParent

/-! # The unique trace center on the signed sampled planar shell -/

noncomputable section

open Set Metric Complex Polynomial Finset Matrix
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_standard_coeff (P : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (P.L : ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x))
    (k : ℕ) (i : Fin (k+1)) :
    (realBinaryRow p k).coeff i = vertexJets (realChartValue P.f) ![0,1] ![1,0] k x i := by
  have he : vertexFrameLinear ![1,0] ![0,1] = ContinuousLinearMap.id ℂ _ := by
    apply ContinuousLinearMap.ext
    intro z; funext j
    fin_cases j <;> simp [vertexFrameLinear, realSlice, smul_eq_mul]
  obtain ⟨l,hl⟩ := i
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : l ≤ k)
  simpa only [vertexJetCoeff, vertexFrameSeries, he, FormalMultilinearSeries.compContinuousLinearMap_id]
    using vertex_frame_coeff P hx hp ![1,0] ![0,1] l j

theorem elliptic_center_cubic (P : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (P.L : ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x))
    (hc : ellipticCenterField (realChartValue P.f) x = 0) :
    ∃ a b : ℝ, realBinaryRow p 3 = circleHarmonic 3 a b := by
  let q := realBinaryRow p 3
  have h₀ := congrFun hc (0 : Fin 2)
  have h₁ := congrFun hc (1 : Fin 2)
  change (3 * _ + _) / 4 = 0 at h₀
  change (_ + 3 * _) / 4 = 0 at h₁
  rw [← elliptic_standard_coeff P hx hp 3 3, ← elliptic_standard_coeff P hx hp 3 1] at h₀
  rw [← elliptic_standard_coeff P hx hp 3 2, ← elliptic_standard_coeff P hx hp 3 0] at h₁
  have hx' : cubicTraceX q = 0 := h₀
  have hy' : cubicTraceY q = 0 := h₁
  refine ⟨(q.coeff 3 - q.coeff 1)/4, (q.coeff 2 - q.coeff 0)/4, ?_⟩
  simpa only [hx', hy', map_zero, zero_mul, add_zero, mul_zero] using
    cubic_trace_decomposition q (binaryRow_degree _)

/-- The target disk and the fifth-derivative budget are chosen before the signed sample.
At the returned center the true cubic is exactly harmonic and the true fourth jet
has moved by at most the fifth-derivative bound times the displacement. -/
theorem sampled_elliptic_trace_center {M t Q G Z : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) :
    ∃ B₀ C ε R₀ D : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < R₀ ∧ 0 < D ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {y : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F y U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      P.r = r → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) p 0 →
      (∀ i, ‖(realBinaryRow p 4 - roundQuarticRow).coeff i‖ ≤ 1/40) →
      let f := S.signedProfile hr hj A e
      (∃ x ∈ closedBall 0 R₀, ellipticCenterField (realChartValue f) x = 0 ∧
        (∀ y ∈ closedBall 0 R₀, ellipticCenterField (realChartValue f) y = 0 → y=x) ∧
        ∀ w : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt f w (realSlice x) →
          (∃ u v, realBinaryRow w 3 = circleHarmonic 3 u v) ∧
          ∀ i : Fin 5, |(realBinaryRow w 4).coeff i - (realBinaryRow p 4).coeff i| ≤ D*τ*‖x‖) ∨
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (3+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀,C,B₁,hB₀,hC,hB₁,Hwell⟩ := signed_well_derivatives hM ht hQ hG hZ (by norm_num : (0 : ℝ) ≤ 2)
  let R₀ := 2*B₁+1
  have hX : 0 < R₀ := by dsimp [R₀]; positivity
  obtain ⟨M₁,K,ε₁,_,hK,hε₁,Hdisk⟩ := Hwell hX.le
  obtain ⟨D,ε₂,_,hε₂,Hparent⟩ := signed_vertex_parent hM ht hG hZ hC hX.le
  let ε := min ε₁ (min ε₂ (1/(4*K*R₀)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  refine ⟨B₀,C,ε,R₀,K,hB₀,hC,hε,hX,hK,?_⟩
  intro h d a δ c B R H J V ha hδ y U F P S r j A hr hj hA e hPr hG' hZ' τ hτε p hp hc f
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hKτ : 0 ≤ K*τ := mul_nonneg hK.le hτ.le
  have hsmall : K*τ*R₀ ≤ 1/4 := by
    have H₀ := (le_div_iff₀ (by positivity : 0 < 4*K*R₀)).mp
      (hτε.trans ((min_le_right ..).trans (min_le_right ..)))
    linarith only [H₀]
  have Hq := (round_taylor_fourth (p := p) (by norm_num : (0 : ℝ) ≤ 1/40) le_rfl hc).1
  have hfour (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) : |directionalCoeff p (realSlice v) 4| ≤ 2 := by
    rw [abs_of_nonneg ((by positivity : 0 ≤ ‖v‖^4/8).trans (Hq v).1)]
    simpa using (Hq v).2.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) hv (n := 4)) (by norm_num : (0:ℝ) ≤ 2))
  rcases Hdisk S hr hj hA e hPr hG' hZ' (hτε.trans (min_le_left ..)) p hp hfour with
    ⟨h₃, _, han, _, h₅⟩ | ⟨k, hk, hs⟩
  · obtain ⟨T, hf, hL, _, _, _⟩ := Hparent S hr hj hA e hG' hZ' (hτε.trans ((min_le_right ..).trans (min_le_left ..)))
    have hstd (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) : ‖(![u,v] : Fin 2 → ℝ)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i; fin_cases i <;> assumption
    have hN := hstd 1 0 (by norm_num) (by norm_num)
    have hE := hstd 0 1 (by norm_num) (by norm_num)
    have hzero : (0 : Fin 2 → ℝ) ∈ closedBall 0 R₀ := mem_closedBall_self hX.le
    have hinside {x : Fin 2 → ℝ} (hx : x ∈ closedBall 0 R₀) : ‖x‖ < (T.L : ℝ) :=
      (mem_closedBall_zero_iff.mp hx).trans_lt (by linarith only [hL, hX])
    have h0 : realSlice (0 : Fin 2 → ℝ) = 0 := by funext i; simp [realSlice]
    have hpt : HasFPowerSeriesAt T.f p (realSlice 0) := by rwa [hf,h0]
    have hcf (i : Fin 5) : |vertexJets (realChartValue f) ![0,1] ![1,0] 4 0 i - roundQuarticRow.coeff i| ≤ 1/40 := by
      change |vertexJets (realChartValue (S.signedProfile hr hj A e)) _ _ 4 0 i - _| ≤ _
      rw [← hf, ← elliptic_standard_coeff T (hinside hzero) hpt]
      simpa only [coeff_sub, Real.norm_eq_abs] using hc i
    have hinit : ‖ellipticCenterField (realChartValue f) 0‖ ≤ R₀/2 :=
      (ellipticTraceRows_bound _).trans ((vertexRows_norm hE hN _).trans (h₃.trans (by dsimp [R₀]; linarith)))
    obtain ⟨x,hx,hctr,huniq⟩ := actual_elliptic_trace_center hX.le hKτ hsmall han h₅ hcf hinit
    refine Or.inl ⟨x,hx,hctr,huniq,?_⟩
    intro w hw
    have hft : T.f = f := hf
    rw [← hft] at hw
    rw [← hf] at hctr
    refine ⟨elliptic_center_cubic T (hinside hx) hw hctr,?_⟩
    intro i
    rw [elliptic_standard_coeff T (hinside hx) hw, elliptic_standard_coeff T (hinside hzero) hpt, hft]
    have hdrift := vertexJets_lipschitz (k := 4) (convex_closedBall _ _) han h₅ hE hN hx hzero
    exact (norm_le_pi_norm _ i).trans (by simpa only [sub_zero] using hdrift)
  · exact Or.inr ⟨0, k+2*(1+h)^2+((3+h)-2), le_rfl, le_rfl, by omega, hs⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
