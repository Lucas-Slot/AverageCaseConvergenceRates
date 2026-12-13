import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticMovingNormalCenter
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedPositiveSquareNeighborhood
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedWellDerivatives
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedVertexRadius

/-! Common quartic and cubic centering for the actual signed residual of a
Kostlan sample. All constants and the coordinate map are uniform over samples. -/

noncomputable section

open Set Metric Complex Polynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_measured_quartic_block (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    ellipticRawQuartic (ellipticMeasuredRows f x) = (movingRealRows f x).2.2 := by
  ext i
  simp only [movingRealRows,binaryOutputEquiv_values]
  fin_cases i <;> rfl

/-- At small target-to-parent ratio a near-round measured quartic has a common
normal center, or the sampled problem already has an exact certificate.
The same Taylor parent carries the size and tail bounds on the centering disk. -/
theorem sampled_elliptic_normal_center {M t Q G Z : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) :
    ∃ B₀ C R₀ D : ℝ, 0 < B₀ ∧ 0 < C ∧ 1 ≤ R₀ ∧ 1 ≤ D ∧
    ∀ θ > 0, ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
    ∃ g : (Fin 5 → ℝ) → Fin 5 → ℝ,
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {y : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F y U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      P.r = r → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      let f := realChartValue (S.signedProfile hr hj A e)
      τ ≤ ε → ‖(movingRealRows f 0).2.2-roundQuarticCoefficients‖ ≤ η →
      (∃ (T : TaylorParent 2) (x : Fin 2 → ℝ), T.f = S.signedProfile hr hj A e ∧
        2*R₀ ≤ (T.L:ℝ) ∧ 1/(T.L:ℝ)^2 ≤ D*τ^2 ∧ T.K/(T.L:ℝ)^2 ≤ D*τ^2 ∧
        (T.K+1)*(T.L:ℝ)^4 ≤ (a^4/(A*r^4))*D ∧
        (∀ k ≤ 4, ∀ z ∈ closedBall 0 R₀, ‖iteratedFDeriv ℝ k f z‖ ≤ D) ∧
        (∀ z ∈ closedBall 0 R₀, ‖iteratedFDeriv ℝ 5 f z‖ ≤ D*τ) ∧ EllipticNormalCenter g R₀ θ f x) ∨
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (3+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀,C,B₁,hB₀,hC,hB₁,Hwell⟩ :=
    signed_well_derivatives hM ht hQ hG hZ (by norm_num : (0:ℝ) ≤ 2)
  let R₀ := 8*B₁+1
  have hR : 1 ≤ R₀ := by dsimp [R₀]; linarith
  have hR₀ := zero_le_one.trans hR
  obtain ⟨D₁,K,ε₁,_,hK,hε₁,Hdisk⟩ := Hwell hR₀
  obtain ⟨D₂,ε₂,_,hε₂,Hparent⟩ := signed_vertex_parent hM ht hG hZ hC hR₀
  let D := max (max 1 D₁) (max K (max D₂ (M+Z^2/(2*G/t)^4)))
  have hD : 1 ≤ D := (le_max_left ..).trans (le_max_left ..)
  have hD₁ : D₁ ≤ D := (le_max_right ..).trans (le_max_left ..)
  have hKD : K ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hD₂ : D₂ ≤ D := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hDamp : M+Z^2/(2*G/t)^4 ≤ D := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨B₀,C,R₀,D,hB₀,hC,hR,hD,?_⟩
  intro θ hθ
  obtain ⟨η,κ,hη,hκ,g,Hcenter⟩ := elliptic_moving_normal_center hR hD hθ
  let ε := min ε₁ (min ε₂ (κ/K))
  refine ⟨ε,min η (1/40),lt_min hε₁ (lt_min hε₂ (div_pos hκ hK)),lt_min hη (by norm_num),g,?_⟩
  intro h d a δ c B R H J V ha hδ y U F P S r j A hr hj hA e hPr hG' hZ' τ f hτε hnear
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  obtain ⟨T,hT,hsize,htail,hrad,hamp⟩ := Hparent S hr hj hA e hG' hZ'
    (hτε.trans ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨p,hp⟩ := T.family.analytic 0 (mem_closedBall_self T.radius_pos.le)
  have hpt : HasFPowerSeriesAt T.f p (realSlice (0 : Fin 2 → ℝ)) := by
    simpa only [show realSlice (0 : Fin 2 → ℝ)=0 by ext i; simp [realSlice]] using hp
  have hnearT : ‖(movingRealRows (realChartValue T.f) 0).2.2-roundQuarticCoefficients‖ ≤ 1/40 := by
    rw [hT]; exact hnear.trans (min_le_right ..)
  have hpos : 0 < (T.L:ℝ) := T.radius_pos
  have hcoef := T.measured_quartic_near (x:=0) (by simpa only [norm_zero] using hpos) hpt
    (by norm_num [roundQuarticCoefficients] : roundQuarticCoefficients 0 ≠ 0) (by norm_num) hnearT
  rw [roundQuarticCoefficients_polynomial] at hcoef
  have Hq := (round_taylor_fourth (p:=p) (by norm_num : (0:ℝ) ≤ 1/40) le_rfl hcoef).1
  have hfour (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) : |directionalCoeff p (realSlice v) 4| ≤ 2 := by
    rw [abs_of_nonneg ((by positivity : 0 ≤ ‖v‖^4/8).trans (Hq v).1)]
    simpa using (Hq v).2.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) hv (n:=4)) (by norm_num : (0:ℝ) ≤ 2))
  rw [hT] at hp
  rcases Hdisk S hr hj hA e hPr hG' hZ' (hτε.trans (min_le_left ..)) p hp hfour with
    ⟨h₃,_,han,hlo,h₅⟩ | ⟨k,hk,hcert⟩
  · have hsmall : K*τ ≤ κ := by
      rw [mul_comm]; exact (le_div_iff₀ hK).mp (hτε.trans ((min_le_right ..).trans (min_le_right ..)))
    have hlow (k : ℕ) (hk : k ≤ 4) (z : Fin 2 → ℝ) (hz : z ∈ closedBall 0 R₀) :
        ‖iteratedFDeriv ℝ k f z‖ ≤ D := (hlo k hk z hz).trans hD₁
    have H := Hcenter f han (hlow 3 (by decide)) (hlow 4 le_rfl) (fun z hz ↦ (h₅ z hz).trans hsmall)
      (h₃.trans (by dsimp only [R₀]; linarith)) (by
        rw [elliptic_measured_quartic_block,ellipticQuarticChart_round]
        exact hnear.trans (min_le_left ..))
    obtain ⟨x,hx⟩ := H
    exact Or.inl ⟨T,x,hT,hsize,hrad.trans (mul_le_mul_of_nonneg_right hD₂ (sq_nonneg _)),
      htail.trans (mul_le_mul_of_nonneg_right hD₂ (sq_nonneg _)),
      hamp.trans (mul_le_mul_of_nonneg_left hDamp (by positivity)),hlow,
      fun z hz ↦ (h₅ z hz).trans (mul_le_mul_of_nonneg_right hKD hτ.le),hx⟩
  · exact Or.inr ⟨0,k+2*(1+h)^2+((3+h)-2),le_rfl,le_rfl,by omega,hcert⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
