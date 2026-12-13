import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexRealLineJets

/-! A critical well on a prescribed disk gives either local squares or
bounds on the undilated real jets at the common center. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_critical_jet_estimate {D κ l : ℝ} (hD : 1 ≤ D) (hκ : 0 < κ) (hl : 1 ≤ l)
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
      vertexLineJetMass (vertexLineCoeff f x e s) ≤ B*(|binaryQuarticValue q 1 s|+τ^2) := by
  obtain ⟨C,d,hC,H⟩ := vertex_critical_line hD hκ hl hlarge
  let M := D*(2*l)^5
  let A := 1+4*M^2
  let F := 2*M^2+5*M
  let Z := A*C+8*F/κ
  have hD₀ := zero_lt_one.trans_le hD
  have hl₀ := zero_lt_one.trans_le hl
  have hM : 0 < M := by dsimp [M]; positivity
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hZ₁ : A*C ≤ Z := le_add_of_nonneg_right (by positivity)
  have hZ₂ : 8*F/κ ≤ Z := le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hA) hC.le)
  have hCZ := (le_mul_of_one_le_left hC.le hA).trans hZ₁
  refine ⟨Z,d,hC.trans_le hCZ,?_⟩
  intro P x e s τ R hcenter he hs hτ hτ₁ hcover htail hrad f hd hd₅ q b hmix hslope hcurv N B
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hx : ‖x‖ < (P.L : ℝ) := by linarith only [hcenter,hL]
  obtain ⟨p,hp⟩ := P.family.analytic _ (ball_subset_closedBall (mem_ball_zero_iff.mpr
    (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ))))
  let n := vertexTiltedNormal e s l
  let u := vertexTiltedWeak e s l
  let v := vertexFrameSeries p n u
  let c := vertexJetCoeff v
  let j := vertexLineCoeff f x e s
  have heq (i k : ℕ) : c i k=l^(i+k)*j i k := vertex_line_dilate P hx hp e s l i k
  obtain ⟨hu,hn⟩ := vertex_tilted_norm he hs hl₀.le
  have hc (i k : ℕ) (hik : i+k ≤ 5) : |c i k| ≤ M := by
    apply (vertex_frame_coeff_bound P hx hp hn hu i k).trans
    apply mul_le_mul _ (pow_le_pow_right₀ (by linarith only [hl] : 1 ≤ 2*l) hik) (by positivity) hD₀.le
    by_cases h : i+k ≤ 4
    · exact hd _ h
    · rw [show i+k=5 by omega]
      exact hd₅.trans (mul_le_of_le_one_right hD₀.le hτ₁)
  have hm : 0 ≤ c 0 0 := by
    change 0 ≤ vertexJetCoeff (vertexFrameSeries p n u) 0 0
    rw [vertex_line_constant P hx hp]
    exact (Complex.nonneg_iff.mp (P.family.nonnegative x hx.le)).1
  let w := |binaryQuarticValue q 1 s|
  have hw : 0 ≤ w := abs_nonneg _
  by_cases hval : w ≤ κ/8
  · rcases H P hcenter he hs hτ hτ₁ hcover htail hrad hd hd₅ hmix hslope hcurv hval p hp N with Hs|⟨hc₂₂,Hj⟩
    · left
      have hh := mul_le_mul_of_nonneg_right hCZ (by positivity : 0 ≤ (N+2 : ℝ)^d)
      exact Hs.weaken_bounds (mul_le_mul_of_nonneg_right hh (by positivity))
        (mul_le_mul_of_nonneg_right hh (by positivity)) le_rfl
    · right
      have H' := vertex_real_mass_le hl heq hm (inv_mul_cancel₀ hc₂₂.ne') (hc 2 2 (by decide))
      change vertexLineJetMass j ≤ A*vertexPhysicalJetSize v (c 2 2)⁻¹ at H'
      have hB := mul_le_mul_of_nonneg_right hZ₁ (by positivity : 0 ≤ (N+2 : ℝ)^d)
      calc _ ≤ A*(C*(N+2 : ℝ)^d*(w+τ^2)) := H'.trans (mul_le_mul_of_nonneg_left Hj (zero_le_one.trans hA))
           _ = ((A*C)*(N+2 : ℝ)^d)*(w+τ^2) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hB (add_nonneg hw (sq_nonneg _))
  · right
    have hj (i k : ℕ) (h : i+k ≤ 5) : |j i k| ≤ M := by
      have h' := hc i k h
      rw [heq,abs_mul,abs_of_nonneg (pow_nonneg hl₀.le _)] at h'
      exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hl)).trans h'
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hj 1 1 (by decide)) 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hj 1 0 (by decide)) 2
    rw [sq_abs] at h₁ h₂
    have hraw : vertexLineJetMass j ≤ F := by
      dsimp only [vertexLineJetMass,F]
      linarith only [h₁,h₂,hj 0 0 (by decide),hj 0 1 (by decide),hj 0 2 (by decide),
        hj 0 3 (by decide),hj 0 5 (by decide)]
    have hbase : F ≤ (8*F/κ)*w := by
      have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hval) (by positivity : 0 ≤ 8*F/κ)
      calc F = (8*F/κ)*(κ/8) := by field_simp
           _ ≤ _ := hh
    have hZB : Z ≤ B := le_mul_of_one_le_right (hC.le.trans hCZ)
      (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) N]))
    exact hraw.trans (hbase.trans (mul_le_mul (hZ₂.trans hZB) (le_add_of_nonneg_right (sq_nonneg _))
      hw (hC.le.trans (hCZ.trans hZB))))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
