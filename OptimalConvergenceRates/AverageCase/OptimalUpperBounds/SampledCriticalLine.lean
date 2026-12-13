import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTranslatedDepth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedVertexRadius
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedWellDerivatives

/-! The critical-line alternative for the actual sampled objective, with the
square factors lifted to the original stopped cap and the failed jets in
the signed real coordinates used in the probability estimates. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_critical_line {M t Q G Z W κ X : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hκ : 0 < κ) (hX : 0 ≤ X) :
    ∃ (B₀ C ε K : ℝ) (u : ℕ), 0 < B₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < K ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ), P.r=r → 1+j+|b| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ v : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt (S.signedProfile hr hj A b) v 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff v (realSlice y) 4| ≤ W) →
      let f := realChartValue (S.signedProfile hr hj A b)
      ∀ {x e : Fin 2 → ℝ} {s : ℝ}, ‖x‖ ≤ X → e 0^2+e 1^2=1 → |s| ≤ 1 →
      let q := vertexJets f e (vertexNormal e) 4 x
      mixedCubicAtSlope (vertexJets f e (vertexNormal e) 3 x) s=0 →
      angularQuarticSlope q s=0 → κ ≤ angularQuarticCurvature q s →
      ∀ N : ℕ, let T := K*(N+2 : ℝ)^u
        let ν := a^4/(A*r^4)
        let k := 2/(δ^2*a^4)
        chartCertificate P.f (pathRadiusFraction c (3+h)*r) (k⁻¹*(ν⁻¹*(T*(3/4)^(N+3))))
          (max (2*B) (k⁻¹*max (max (M*B₀) (ν⁻¹*(T*(384*9^(N+4))))) (2*H^2)))
          (8*(N+5)+1+2*(1+h)^2+((3+h)-2)) ∨
        VertexWeakLineBounds (vertexLineCoeff f x e s) (binaryQuarticValue q 1 s) T τ := by
  obtain ⟨B₀,C,B₁,hB₀,hC,_,Hder⟩ := signed_well_derivatives hM ht hQ hG hZ hW
  obtain ⟨M₁,K₁,ε₁,hM₁,hK₁,hε₁,hdisk⟩ := Hder hX
  obtain ⟨D₀,ε₂,hD₀,hε₂,hparent⟩ := signed_vertex_parent hM ht hG hZ hC hX
  let D := 1+D₀+M₁+K₁
  let l := 1+512*(G*Q+X)+32*D/κ
  have hD : 1 ≤ D := by dsimp only [D]; linarith only [hD₀,hM₁,hK₁]
  have hD' := zero_lt_one.trans_le hD
  have hG₀ := zero_lt_one.trans_le hG
  have hspan : 0 ≤ 512*(G*Q+X) := by positivity
  have hl : 1 ≤ l := by dsimp only [l]; linarith only [hspan,show 0 ≤ 32*D/κ by positivity]
  have hlarge : 32*D ≤ κ*l^2 := by
    have H' : 32*D/κ ≤ l := by dsimp only [l]; linarith only [hspan]
    have Hl : l ≤ l^2 := by simpa [sq] using le_mul_of_one_le_right (zero_le_one.trans hl) hl
    simpa only [mul_comm _ κ] using (div_le_iff₀ hκ).mp (H'.trans Hl)
  obtain ⟨K,u,hK,Hcrit⟩ := vertex_critical_depth_estimate hD hκ hl hlarge
  let ε := min 1 (min ε₁ ε₂)
  have heps : 0 < ε := lt_min zero_lt_one (lt_min hε₁ hε₂)
  refine ⟨B₀,C,ε,K,u,hB₀,hC,heps,hK,?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA b hPr hG' hZ' τ hτε v hv hw f x e s hx he hs q hmix hslope hcurv N T ν k
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hm₁ : M₁ ≤ D := by dsimp only [D]; linarith only [hD₀,hK₁]
  have hk₁ : K₁ ≤ D := by dsimp only [D]; linarith only [hD₀,hM₁]
  have hd₀ : D₀ ≤ D := by dsimp only [D]; linarith only [hM₁,hK₁]
  have hη := hτε.trans (min_le_right .. : ε ≤ min ε₁ ε₂)
  have hMbound (y : ℝ) (hy : y ≤ max (M*B₀) (ν⁻¹*(T*(384*9^(N+4))))) : max (2*B) (k⁻¹*max y (2*H^2)) ≤
      max (2*B) (k⁻¹*max (max (M*B₀) (ν⁻¹*(T*(384*9^(N+4))))) (2*H^2)) :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left (max_le_max hy le_rfl) (inv_nonneg.mpr hk.le))
  rcases hdisk S hr hj hA b hPr hG' hZ' (hη.trans (min_le_left ..)) v hv hw with
    ⟨_,_,_,hlow,h₅⟩|⟨m,hm,hcert⟩
  · obtain ⟨P₀,hf,hL,h₆,hradius,_⟩ := hparent S hr hj hA b hG' hZ' (hη.trans (min_le_right ..))
    have hcover : 2*(G*Q+‖x‖) ≤ l/256 := by
      dsimp only [l]
      linarith only [hx,show 0 ≤ 32*D/κ by positivity]
    have Hc := Hcrit P₀ ((mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2)).trans hL)
      he hs hτ (hτε.trans (min_le_left ..)) hcover
      (h₆.trans (mul_le_mul_of_nonneg_right hd₀ (sq_nonneg _)))
      (hradius.trans (mul_le_mul_of_nonneg_right hd₀ (sq_nonneg _)))
    rw [hf] at Hc
    rcases Hc (fun i hi ↦ (hlow i hi x (mem_closedBall_zero_iff.mpr hx)).trans hm₁)
      ((h₅ x (mem_closedBall_zero_iff.mpr hx)).trans (mul_le_mul_of_nonneg_right hk₁ hτ.le))
      hmix hslope hcurv N with Hs|Hj
    · left
      have hx' : (1+|b|)*(Q*(P.r/a)) ≤ G*Q*(r/(a*j)*j) := by
        rw [hPr,show r/(a*j)*j=r/a by field_simp]
        have H' := mul_le_mul_of_nonneg_right (by linarith only [hG',hj] : 1+|b| ≤ G) hQ
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right H' (div_pos hr ha).le
      have hy' : Q*(P.r/a) ≤ G*Q*(r/(a*j)) := by
        rw [hPr,show r/a=(r/(a*j))*j by field_simp]
        have H' := mul_le_mul_of_nonneg_right (by linarith only [hG',abs_nonneg b] : j ≤ G) hQ
        convert mul_le_mul_of_nonneg_right H' (div_pos hr (mul_pos ha hj)).le using 1 <;> ring
      have hh := S.lift_signed_certificate hr hj hA b _ hx' hy' Hs
      rw [hPr] at hh
      exact hh.weaken_bounds le_rfl (hMbound _ (le_max_right ..)) le_rfl
    · exact Or.inr Hj
  · left
    exact ⟨0,m+2*(1+h)^2+((3+h)-2),le_rfl,by positivity,by omega,hcert.mono le_rfl
      (hMbound _ (le_max_left ..))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
