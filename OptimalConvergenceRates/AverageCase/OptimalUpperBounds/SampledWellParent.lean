import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedVertexRadius
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedWellDerivatives
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFrameCoverage

/-! The enlarged analytic disk, the low derivatives, the fifth derivative
and the amplitude bound for the same signed sampled parent. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_well_parent {M t Q G Z W X : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hX : 0 ≤ X) :
    ∃ B₀ C ε D : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ D ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ), P.r=r → 1+j+|b| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ v : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt (S.signedProfile hr hj A b) v 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff v (realSlice y) 4| ≤ W) →
      let f := realChartValue (S.signedProfile hr hj A b)
      (∃ T : TaylorParent 2, T.f=S.signedProfile hr hj A b ∧ 2*X ≤ T.L ∧ 1/(T.L : ℝ)^2 ≤ D*τ^2 ∧
        T.K/(T.L : ℝ)^2 ≤ D*τ^2 ∧ (T.K+1)*(T.L : ℝ)^4 ≤ (a^4/(A*r^4))*D ∧
        ∀ x : Fin 2 → ℝ, ‖x‖ ≤ X → (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f x‖ ≤ D) ∧ ‖iteratedFDeriv ℝ 5 f x‖ ≤ D*τ) ∨
      ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀,C,_,hB₀,hC,_,Hder⟩ := signed_well_derivatives hM ht hQ hG hZ hW
  obtain ⟨M₁,K₁,ε₁,hM₁,hK₁,hε₁,hdisk⟩ := Hder hX
  obtain ⟨D₀,ε₂,hD₀,hε₂,hparent⟩ := signed_vertex_parent hM ht hG hZ hC hX
  let V₀ := M+Z^2/(2*G/t)^4
  let D := 1+D₀+M₁+K₁+V₀
  have hG₀ := zero_lt_one.trans_le hG
  have hV : 0 ≤ V₀ := by dsimp [V₀]; positivity
  have hD : 1 ≤ D ∧ D₀ ≤ D ∧ M₁ ≤ D ∧ K₁ ≤ D ∧ V₀ ≤ D := by
    dsimp only [D]; refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [hD₀,hM₁,hK₁,hV]
  let ε := min 1 (min ε₁ ε₂)
  refine ⟨B₀,C,ε,D,hB₀,hC,lt_min zero_lt_one (lt_min hε₁ hε₂),min_le_left ..,hD.1,?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA b hPr hG' hZ' τ hτε v hv hw f
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hη := hτε.trans (min_le_right .. : ε ≤ min ε₁ ε₂)
  rcases hdisk S hr hj hA b hPr hG' hZ' (hη.trans (min_le_left ..)) v hv hw with ⟨_,_,_,hlow,h₅⟩|hs
  · obtain ⟨T,hf,hL,h₆,hradius,hamp⟩ := hparent S hr hj hA b hG' hZ' (hη.trans (min_le_right ..))
    have hscale := mul_le_mul_of_nonneg_right hD.2.1 (sq_nonneg τ)
    exact Or.inl ⟨T,hf,hL,hradius.trans hscale,h₆.trans hscale,
      hamp.trans (mul_le_mul_of_nonneg_left hD.2.2.2.2 (by positivity)),fun x hx ↦
        ⟨fun k hk ↦ (hlow k hk x (mem_closedBall_zero_iff.mpr hx)).trans hD.2.2.1,
         (h₅ x (mem_closedBall_zero_iff.mpr hx)).trans (mul_le_mul_of_nonneg_right hD.2.2.2.1 hτ.le)⟩⟩
  · exact Or.inr hs

theorem SampledPlanarResidual.lift_signed_cap {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) {r j A G η D : ℝ}
    (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ) (hPr : P.r=r) (hQ : 0 ≤ Q) (hG : 1+j+|b| ≤ G)
    {m : ℕ} (hcert : chartCertificate (S.signedProfile hr hj A b) (G*Q) η D m) :
    let ν := a^4/(A*r^4)
    let k := 2/(δ^2*a^4)
    chartCertificate P.f (pathRadiusFraction c (3+h)*r) (k⁻¹*(ν⁻¹*η))
      (max (2*B) (k⁻¹*max (ν⁻¹*D) (2*H^2))) (m+2*(1+h)^2+((3+h)-2)) := by
  have hx : (1+|b|)*(Q*(P.r/a)) ≤ G*Q*(r/(a*j)*j) := by
    rw [hPr,show r/(a*j)*j=r/a by field_simp]
    have H' := mul_le_mul_of_nonneg_right (by linarith only [hG,hj] : 1+|b| ≤ G) hQ
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right H' (div_pos hr ha).le
  have hy : Q*(P.r/a) ≤ G*Q*(r/(a*j)) := by
    rw [hPr,show r/a=(r/(a*j))*j by field_simp]
    have H' := mul_le_mul_of_nonneg_right (by linarith only [hG,abs_nonneg b] : j ≤ G) hQ
    convert mul_le_mul_of_nonneg_right H' (div_pos hr (mul_pos ha hj)).le using 1 <;> ring
  simpa only [hPr] using S.lift_signed_certificate hr hj hA b m hx hy hcert

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
