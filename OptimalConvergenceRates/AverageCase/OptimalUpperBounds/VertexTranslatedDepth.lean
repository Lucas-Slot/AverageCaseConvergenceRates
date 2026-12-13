import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFifthDepth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexCriticalJetEstimate

/-! Depth-dependent positivity tests at the actual center in its undilated
weak direction. The translated parent keeps the analytic ratio of the
signed chart. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_translated_parent (P : TaylorParent 2) {x n e : Fin 2 → ℝ} {D τ : ℝ} (hD : 1 ≤ D)
    (hx : 2*‖x‖ ≤ (P.L : ℝ)) (hn : ‖n‖ ≤ 2) (he : ‖e‖ ≤ 2)
    (hr : 1/(P.L : ℝ)^2 ≤ D*τ^2) (ht : P.K/(P.L : ℝ)^2 ≤ D*τ^2) :
    ∃ V : TaylorParent 2, V.f=P.f ∘ vertexFrameChart x n e ∧
      1/(V.L : ℝ)^2 ≤ (2*8^6*D)*τ^2 ∧ 2*V.K/(V.L : ℝ)^2 ≤ (2*8^6*D)*τ^2 ∧
      (V.K+1)*(V.L : ℝ)^4 ≤ (P.K+1)*(P.L : ℝ)^4 := by
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  let L : NNReal := ⟨(P.L : ℝ)/8,by positivity⟩
  have hL' : 0 < (L : ℝ) := by change 0 < (P.L : ℝ)/8; positivity
  have hspan : ‖x‖+(‖n‖+‖e‖)*(L : ℝ) ≤ P.L := by
    have hh := mul_le_mul_of_nonneg_right (add_le_add hn he) hL'.le
    change ‖x‖+(‖n‖+‖e‖)*((P.L : ℝ)/8) ≤ _
    change (‖n‖+‖e‖)*((P.L : ℝ)/8) ≤ (2+2)*((P.L : ℝ)/8) at hh
    linarith only [hx,hh]
  let V := P.atVertex x n e L hL' hspan
  refine ⟨V,rfl,?_,?_,?_⟩
  · change 1/((P.L : ℝ)/8)^2 ≤ _
    calc _ = 64*(1/(P.L : ℝ)^2) := by ring
         _ ≤ 64*(D*τ^2) := mul_le_mul_of_nonneg_left hr (by norm_num)
         _ ≤ _ := by nlinarith only [mul_nonneg (zero_le_one.trans hD) (sq_nonneg τ)]
  · have hh := P.atVertex_tail x n e L hL' hspan
    change V.K/(V.L : ℝ)^2=P.K*(P.L : ℝ)^4/((P.L : ℝ)/8)^6 at hh
    rw [mul_div_assoc,hh]
    calc _ = (2*8^6)*(P.K/(P.L : ℝ)^2) := by field_simp
         _ ≤ _ := (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2*8^6)).trans_eq (by ring)
  · change (P.K*(P.L : ℝ)^4/((P.L : ℝ)/8)^4+1)*((P.L : ℝ)/8)^4 ≤ _
    rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul,add_mul,one_mul]
    exact add_le_add le_rfl (pow_le_pow_left₀ (by positivity : 0 ≤ (P.L : ℝ)/8)
      (by linarith only [hL] : (P.L : ℝ)/8 ≤ (P.L : ℝ)) 4)

def vertexDepthCost (D K : ℝ) :=
  max ((1+(8192+64*D)*(2*(K+1))^2)*D) (1024*(D+1)^2*(2*K+1+(D+1)))

theorem vertex_translated_depth (P : TaylorParent 2) {x e : Fin 2 → ℝ} {s D K τ : ℝ}
    (hD : 1 ≤ D) (hK : 1 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hx : 2*‖x‖ ≤ (P.L : ℝ))
    (he : e 0^2+e 1^2=1) (hs : |s| ≤ 1)
    (hr : 1/(P.L : ℝ)^2 ≤ D*τ^2) (ht : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hd : ‖iteratedFDeriv ℝ 4 (realChartValue P.f) x‖ ≤ D) :
    let j := vertexLineCoeff (realChartValue P.f) x e s
    let a := binaryQuarticValue (vertexJets (realChartValue P.f) e (vertexNormal e) 4 x) 1 s
    let B := vertexDepthCost (2*8^6*D) K
    vertexLineJetMass j ≤ K*(|a|+τ^2) → max (-a) 0 ≤ B*τ^2 ∧ |j 0 5| ≤ B*τ*Real.sqrt (|a|+τ^2) := by
  intro j a B hJ
  let n := vertexTiltedNormal e s 1
  let u := vertexTiltedWeak e s 1
  obtain ⟨hu,hn⟩ := vertex_tilted_norm he hs zero_le_one
  norm_num only [mul_one] at hn hu
  obtain ⟨V,hV,hVL,hVK,_⟩ := vertex_translated_parent P hD hx hn hu hr ht
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hx' : ‖x‖ < (P.L : ℝ) := by linarith only [hx,hL]
  obtain ⟨p,hp⟩ := P.family.analytic _ (ball_subset_closedBall (mem_ball_zero_iff.mpr
    (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ))))
  let v := vertexFrameSeries p n u
  have hv : HasFPowerSeriesAt V.f v 0 := hV ▸ vertexFrameSeries_analytic hp n u
  have heq : vertexJetCoeff v = j := by
    funext i k; simpa only [one_pow,one_mul] using vertex_line_dilate P hx' hp e s 1 i k
  have h₄ : vertexJetCoeff v 0 4=a := by
    simpa only [one_pow,one_mul] using (vertex_tilted_coefficients P hx' hp e s 1).2.1
  have hbd := (vertex_frame_coeff_bound P hx' hp hn hu 0 4).trans
    (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (2 : ℝ)^(0+4)))
  change |vertexJetCoeff v 0 4| ≤ D*2^(0+4) at hbd
  have hB : 1 ≤ 2*8^6*D := by linarith only [hD]
  have hmass : D*2^(0+4 : ℕ) ≤ 2*8^6*D := by norm_num <;> linarith only [hD]
  have hh := vertex_depth_tests V hv hB hK hτ hτ₁ hVL hVK (hbd.trans hmass)
  simp only [h₄,heq] at hh
  obtain ⟨hneg,h₅⟩ := hh hJ
  exact ⟨hneg.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg τ)),
    h₅.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hτ.le) (Real.sqrt_nonneg _))⟩

structure VertexWeakLineBounds (j : ℕ → ℕ → ℝ) (a B τ : ℝ) : Prop where
  mass : vertexLineJetMass j ≤ B*(|a|+τ^2)
  negative_depth : max (-a) 0 ≤ B*τ^2
  fifth : |j 0 5| ≤ B*τ*Real.sqrt (|a|+τ^2)

theorem vertex_critical_depth_estimate {D κ l : ℝ} (hD : 1 ≤ D) (hκ : 0 < κ) (hl : 1 ≤ l)
    (hlarge : 32*D ≤ κ*l^2) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ (P : TaylorParent 2) {x e : Fin 2 → ℝ} {s τ R : ℝ},
    2*‖x‖ ≤ (P.L : ℝ) → e 0^2+e 1^2=1 → |s| ≤ 1 → 0 < τ → τ ≤ 1 →
    2*(R+‖x‖) ≤ l/256 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 → 1/(P.L : ℝ)^2 ≤ D*τ^2 →
    let f := realChartValue P.f
    (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f x‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f x‖ ≤ D*τ →
    let q := vertexJets f e (vertexNormal e) 4 x
    let b := vertexJets f e (vertexNormal e) 3 x
    mixedCubicAtSlope b s=0 → angularQuarticSlope q s=0 → κ ≤ angularQuarticCurvature q s →
    ∀ N : ℕ, let B := C*(N+2 : ℝ)^d
      chartCertificate P.f R (B*(3/4)^(N+3)) (B*(384*9^(N+4))) (8*(N+5)+1) ∨
      VertexWeakLineBounds (vertexLineCoeff f x e s) (binaryQuarticValue q 1 s) B τ := by
  obtain ⟨C,d,hC,H⟩ := vertex_critical_jet_estimate hD hκ hl hlarge
  let K (N : ℕ) := 1+C*(N+2 : ℝ)^d
  let D' := 2*8^6*D
  have hK : CutoffPolynomialBound id K :=
    (CutoffPolynomialBound.const id 1).add ((CutoffPolynomialBound.const id C).mul ((CutoffPolynomialBound.degree id).pow d))
  have hcost : CutoffPolynomialBound id (fun N ↦ vertexDepthCost D' (K N)) := by
    unfold vertexDepthCost
    repeat' first | assumption | apply CutoffPolynomialBound.const | apply CutoffPolynomialBound.max |
      apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.pow
  obtain ⟨C',d',hC',H'⟩ := hK.max hcost
  refine ⟨C',d',hC',?_⟩
  intro P x e s τ R hcenter he hs hτ hτ₁ hcover htail hrad f hd hd₅ q b hmix hslope hcurv N B
  have hKN : 1 ≤ K N := by dsimp [K]; exact le_add_of_nonneg_right (by positivity)
  have hcK : C*(N+2 : ℝ)^d ≤ K N := le_add_of_nonneg_left zero_le_one
  have HM := (le_abs_self _).trans (H' N)
  have hKB : K N ≤ B := (le_max_left ..).trans HM
  have hcostB : vertexDepthCost D' (K N) ≤ B := (le_max_right ..).trans HM
  have hcB := hcK.trans hKB
  rcases H P hcenter he hs hτ hτ₁ hcover htail hrad hd hd₅ hmix hslope hcurv N with Hs|Hj
  · exact Or.inl (Hs.weaken_bounds (mul_le_mul_of_nonneg_right hcB (by positivity))
      (mul_le_mul_of_nonneg_right hcB (by positivity)) le_rfl)
  · have hm := Hj.trans (mul_le_mul_of_nonneg_right hcK (add_nonneg (abs_nonneg _) (sq_nonneg _)))
    obtain ⟨hn,h₅⟩ := vertex_translated_depth P hD hKN hτ hτ₁ hcenter he hs hrad htail (hd 4 (by decide)) hm
    exact Or.inr ⟨hm.trans (mul_le_mul_of_nonneg_right hKB (by positivity)),
      hn.trans (mul_le_mul_of_nonneg_right hcostB (sq_nonneg τ)),
      h₅.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcostB hτ.le) (Real.sqrt_nonneg _))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
