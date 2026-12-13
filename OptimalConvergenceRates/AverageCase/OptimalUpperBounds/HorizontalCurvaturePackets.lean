import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCurvatureVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellSeparatedFamily

/-! Continuation of the horizontal quadratic factors at the vertical curvature scale. -/

noncomputable section

open Set Metric
open scoped ComplexOrder ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- On a strip of width T a larger root radius than the curvature estimate
permits gives a separated factorization throughout the strip. -/
theorem horizontal_curvature_pair_alternative :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a : ℂ → Fin 4 → ℂ}, AnalyticOnNhd ℂ a (ball 0 1) →
    (∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, ‖a y i‖ ≤ 1) →
    (∀ x y : ℝ, |x| ≤ 3/4 → |y| ≤ 1/2 → 0 ≤ horizontalMonicValue (a y) x) →
    ∀ {p q : ℂ}, 0 ≤ p.im → 0 ≤ q.im → ‖p‖ ≤ 1/2 → ‖q‖ ≤ 1/2 →
    (∀ z, horizontalMonicValue (a 0) z = (z-p)*(z-conj p)*(z-q)*(z-conj q)) →
    let D := max ‖p-(p.re:ℂ)‖ ‖q-(p.re:ℂ)‖
    ∀ {s : FormalMultilinearSeries ℂ ℂ ℂ},
      HasFPowerSeriesAt (fun y ↦ horizontalMonicValue (a y) p.re) s 0 →
    ∀ {T B : ℝ}, 0 < T → T ≤ 1/4 → D ≤ B → (s.coeff 2).re ≤ B^2 →
      D^2 ≤ K*T*B ∨ HorizontalPacketLift a p.re D T ![p,conj p,q,conj q] ∨
      HorizontalPacketLift a p.re D T ![p,q,conj p,conj q] := by
  obtain ⟨ε,hε,H⟩ := horizontal_pair_lift_of_centered_coefficients
  let K := max 1 (1024000000000/ε)
  have hK : 1 ≤ K := le_max_left .. 
  have hKε : 1024000000000 ≤ K*ε := (div_le_iff₀ hε).mp (le_max_right ..)
  refine ⟨K,hK,?_⟩
  intro a ha hb hn p q hpi hqi hpn hqn he D s hs T B hT hT₁ hDB hcurv
  by_cases h : D^2 ≤ K*T*B
  · exact Or.inl h
  have hlarge := lt_of_not_ge h
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (le_max_left ..)
  have hB₀ := hD₀.trans hDB
  have hTB := mul_nonneg hT.le hB₀
  have hKD : 0 < D^2 := (mul_nonneg (mul_nonneg (zero_le_one.trans hK) hT.le) hB₀).trans_lt hlarge
  have hD : 0 < D := by
    rcases eq_or_lt_of_le hD₀ with he | hpos
    · rw [← he] at hKD; norm_num at hKD
    · exact hpos
  have hscale : T*B ≤ D^2 := by nlinarith only [hlarge,mul_le_mul_of_nonneg_right hK hTB]
  have hT₂ : T ≤ B := by
    apply le_of_mul_le_mul_right (a:=B) _ (hD.trans_le hDB)
    nlinarith only [hscale,pow_le_pow_left₀ hD₀ hDB 2]
  have hsmall : 1024000000000*(T*B) < ε*D^2 := by
    nlinarith only [mul_lt_mul_of_pos_right hlarge hε,mul_le_mul_of_nonneg_right hKε hTB]
  obtain ⟨hc,hD₁,r,hr,hfac⟩ := horizontal_pair_center_data hpn hqn he
  right
  apply H ha hpi hqi he hD hT (by linarith only [hT₁])
  intro y hy
  apply lt_of_le_of_lt (horizontal_cluster_coefficient_estimate hD (by positivity) (fun x hx ↦
    horizontal_curvature_value_variation ha hb hn hc hD hD₁ hDB hT₁ hT₂ hr hfac hs hcurv hx
      (mem_ball_zero_iff.mp hy).le))
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith only [mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos hD),mul_le_mul_of_nonneg_left hscale hTB]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
