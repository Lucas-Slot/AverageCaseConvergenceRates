import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTwoWellDepth

/-! The isolated angular well with elliptic complementary quadratic.
The unused direction remains uncompressed in the final division test. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_well_det {e : Fin 2 → ℝ} (he : e 0^2+e 1^2=1) (s : ℝ) :
    vertexDet (vertexWellAxis e s) (vertexWellNormal e s)=1+s^2 := by
  change (e 0+s*(-e 1))*(e 0-s*e 1)-(e 1+s*e 0)*(-e 1-s*e 0)=1+s^2
  nlinarith only [he,congrArg (fun t : ℝ ↦ t*s^2) he]

set_option maxHeartbeats 650000 in
theorem vertex_one_well_depth {D R X κ η : ℝ} (hD : 1 ≤ D) (hR : 0 ≤ R) (hX : 0 ≤ X)
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ ε E : ℝ, 0 < ε ∧ 0 < E ∧ ∀ (P : TaylorParent 2) {x e : Fin 2 → ℝ} {s a K τ : ℝ},
    ‖x‖ ≤ X → 2*X ≤ (P.L : ℝ) → e 0^2+e 1^2=1 → |s| ≤ 1 → 1 ≤ K → 0 < τ →
    1/(P.L : ℝ)^2 ≤ D*τ^2 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
    let f := realChartValue P.f
    (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f x‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f x‖ ≤ D*τ →
    let u := vertexWellAxis e s
    let n := vertexWellNormal e s
    let j := vertexPlaneJet f x u n
    |a| ≤ ε → η ≤ j 2 2 → 4*η^2 ≤ 4*j 2 2*j 4 0-(j 3 1)^2 →
    VertexCriticalAxis f x u n κ a → VertexWeakLineBounds j a K τ →
    chartCertificate P.f R 0 (1296*((P.K+1)*(P.L : ℝ)^4)) 6 ∨ |a| ≤ E*(K+1)^4*τ^2 := by
  let D' := 2*8^6*D
  let M := 32*D
  let R' := 4*(R+X)
  have hd := zero_lt_one.trans_le hD
  have hD' : 1 ≤ D' := by dsimp [D']; linarith only [hD]
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hD]
  have hM' := zero_lt_one.trans_le hM
  have hR' : 0 ≤ R' := by dsimp [R']; positivity
  obtain ⟨E,hE,H⟩ := vertex_one_positive_depth hD' hR' hM hη hη₁
  let B := 1+E*(32*D+9)^4
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  let ε := min 1 (η^5/(2220*M^4))
  refine ⟨ε,B,lt_min zero_lt_one (by positivity),zero_lt_one.trans_le hB,?_⟩
  intro P x e s a K τ hx hL he hs hK hτ hr ht f hdisk h₅ u n j ha hfloor hdisc Hax W
  have hKP : K ≤ B*(K+1)^4 := by
    have hh : K+1 ≤ (K+1)^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hK] : 1 ≤ K+1) (by decide : 1 ≤ 4)
    exact (by linarith only [hK] : K ≤ K+1).trans (hh.trans (le_mul_of_one_le_left (by positivity) hB))
  by_cases ha' : a ≤ τ^2
  · exact Or.inr ((vertex_small_signed_depth hK W ha').trans (mul_le_mul_of_nonneg_right hKP (sq_nonneg _)))
  have ha₀ := (sq_nonneg τ).trans_lt (lt_of_not_ge ha')
  rw [abs_of_pos ha₀] at ha ⊢
  obtain ⟨r,hr₀,hr₂⟩ := vertex_depth_compression ha₀ (ha.trans (min_le_left ..))
  have hcenter : 2*‖x‖ ≤ (P.L : ℝ) := (mul_le_mul_of_nonneg_left hx (by norm_num)).trans hL
  have hL₀ : 0 < (P.L : ℝ) := P.radius_pos
  have hx' : ‖x‖ < (P.L : ℝ) := by linarith only [hcenter,hL₀]
  obtain ⟨hu,hn⟩ := vertex_well_axis_norm he hs
  obtain ⟨p,hp⟩ := P.family.analytic _ (ball_subset_closedBall (mem_ball_zero_iff.mpr
    (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ))))
  let q := vertexFrameSeries p u n
  let F := realBinaryRow q 4
  have hf := analytic_realChartValue (P.family.analytic _ (ball_subset_closedBall (mem_ball_zero_iff.mpr
    (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ)))))
  have heq (i k : ℕ) : vertexJetCoeff q k i=j i k :=
    (vertex_frame_coeff P hx' hp u n k i).trans (vertexPlaneJet_reverse hf u n i k)
  have h₂ : F.coeff 2=j 2 2 := heq 2 2
  have h₃ : F.coeff 1=j 3 1 := heq 3 1
  have h₄ : F.coeff 0=j 4 0 := heq 4 0
  have hsmall := (le_div_iff₀ (by positivity : 0 < 2220*M^4)).mp (ha.trans (min_le_right ..))
  have hform := vertex_one_line_quartic P hx' hp Hax
  have hcoeff (i k : ℕ) (hik : i+k ≤ 4) : |vertexJetCoeff q i k| ≤ M := by
    apply (vertex_frame_coeff_bound P hx' hp hu hn i k).trans
    have hh := mul_le_mul (hdisk _ hik) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i+k ≤ 5 by omega))
      (by positivity) hd.le
    exact hh.trans_eq (by dsimp only [M]; ring)
  let A := 32*D+8*(K+1)
  have hA₁ : 1 ≤ A := by dsimp only [A]; linarith only [hK,hD]
  have hAD : 32*D ≤ A := by dsimp only [A]; linarith only [hK]
  have hAW : 8*(1:ℝ)*(K+1) ≤ A := by dsimp only [A]; linarith only [hD]
  have W' := vertex_oblique_axis_windows hK (le_rfl : (1:ℝ) ≤ 1) hτ hr₀ r.property.2
    (hr₂ ▸ (le_of_not_ge ha')) (by norm_num : |(0:ℝ)| ≤ 1) (by norm_num : |(1:ℝ)| ≤ 1)
    Hax.mixed_cubic (hr₂ ▸ W)
  simp only [zero_smul,one_smul,zero_add] at W'
  have hy : VertexAxisWindows (vertexPlaneJet f x n u) (fullCompression : ℝ) A τ := by
    have hraw (i k : ℕ) : vertexPlaneJet f x n u i k = vertexJetCoeff q i k := (vertex_frame_coeff P hx' hp u n i k).symm
    refine ⟨?_,?_,?_⟩
    · intro k hk; rw [hraw]; simpa [fullCompression] using (hcoeff 0 k (by omega)).trans hAD
    · intro k hk; rw [hraw]; simpa [fullCompression] using (hcoeff 1 k (by omega)).trans hAD
    · rw [hraw]
      have h := (vertex_frame_coeff_bound P hx' hp hu hn 0 5).trans (mul_le_mul_of_nonneg_right h₅ (by positivity))
      have hh := mul_le_mul_of_nonneg_right hAD hτ.le
      change _ ≤ A*τ*1
      apply h.trans
      norm_num
      linarith only [hh]
  have hrows := vertex_plane_depth_rows P hx' hp hu hn hd.le hτ.le hAD (fun k hk ↦ hdisk k (by omega)) h₅ r fullCompression
    (W'.mono hr₀.le hτ.le hAW) hy
  obtain ⟨V,hV,hVL,hVK,hamp⟩ := vertex_translated_parent P hD hcenter hu hn hr ht
  have hq : HasFPowerSeriesAt V.f q 0 := hV ▸ vertexFrameSeries_analytic hp u n
  have htail : V.K/(V.L : ℝ)^2 ≤ D'*τ^2 := by
    rw [mul_div_assoc] at hVK
    linarith only [hVK,show 0 ≤ V.K/(V.L : ℝ)^2 by positivity [V.bound_nonneg]]
  rcases H V hq r hr₀ hA₁ hτ (vertex_reciprocal_radius hD' hτ.le hVL) htail
    (hfloor.trans_eq h₂.symm) (by change 4*η^2 ≤ 4*F.coeff 2*F.coeff 0-(F.coeff 1)^2; rw [h₂,h₃,h₄]; exact hdisc) (hcoeff 2 2 (by decide)) (hcoeff 1 3 (by decide))
    (hcoeff 0 4 (by decide)) (by rw [hr₂,mul_comm]; exact hsmall) (by rw [hr₂]; exact hform) hrows with Hs|Hj
  · left
    rw [hV] at Hs
    have hdet : 1 ≤ |vertexDet u n| := by
      rw [vertex_well_det he s,abs_of_pos (by positivity)]; exact le_add_of_nonneg_right (sq_nonneg _)
    have hcov : 4*(R+‖x‖) ≤ 1*R' := by dsimp only [R']; linarith only [hx]
    exact (vertex_oblique_coverage x u n zero_lt_one hu hn hdet hR hcov Hs).weaken_bounds le_rfl
      (mul_le_mul_of_nonneg_left hamp (by norm_num)) le_rfl
  · right
    rw [hr₂] at Hj
    have hA' : A+1 ≤ (32*D+9)*(K+1) := by
      dsimp only [A]
      nlinarith only [hK,mul_nonneg hd.le (zero_le_one.trans hK)]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ A+1) hA' 4) hE.le
    rw [mul_pow,←mul_assoc] at hh
    have hb' : E*(32*D+9)^4 ≤ B := le_add_of_nonneg_left zero_le_one
    exact Hj.trans (mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_right hb' (by positivity))) (sq_nonneg _))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
