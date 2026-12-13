import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellComplexVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellQuarticVariation

/-! # The transverse variation of the prepared quartic at its horizontal root diameter -/

noncomputable section

open Set Metric
open scoped ComplexOrder

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem horizontal_monic_outer_bound (a : Fin 4 → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) {x : ℂ} (hx : ‖x‖ ≤ 3) :
    ‖horizontalMonicValue a x‖ ≤ 121 := by
  have H (i : Fin 4) (k : ℕ) : ‖a i*x^k‖ ≤ 3^k := by
    rw [norm_mul,norm_pow]
    simpa using mul_le_mul (ha i) (pow_le_pow_left₀ (norm_nonneg _) hx k)
      (pow_nonneg (norm_nonneg _) _) zero_le_one
  have H4 : ‖x^4‖ ≤ 3^4 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx 4
  unfold horizontalMonicValue
  have h1 : ‖a 1*x‖ ≤ 3 := by simpa only [pow_one] using H 1 1
  have h0 := (norm_add_le (x^4) (a 0)).trans (add_le_add H4 (ha 0))
  have hlin := (norm_add_le (x^4+a 0) (a 1*x)).trans (add_le_add h0 h1)
  have hquad := (norm_add_le (x^4+a 0+a 1*x) (a 2*x^2)).trans (add_le_add hlin (H 2 2))
  exact (norm_add_le (x^4+a 0+a 1*x+a 2*x^2) (a 3*x^3)).trans
    ((add_le_add hquad (H 3 3)).trans_eq (by norm_num))


private theorem translated_quartic_analytic {a : ℂ → Fin 4 → ℂ}
    (ha : AnalyticOnNhd ℂ a (ball 0 1)) (c : ℝ) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ horizontalMonicValue (a (z.2/4)) ((c:ℂ)+z.1))
      (closedBall 0 2) := by
  intro z hz
  have hy : z.2/4 ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_div,Complex.norm_ofNat]
    have H := (le_max_right .. : ‖z.2‖ ≤ ‖z‖).trans (mem_closedBall_zero_iff.mp hz)
    linarith
  have Y : AnalyticAt ℂ (fun w : ℂ × ℂ ↦ w.2/4) z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z).div analyticAt_const (by norm_num)
  have h (i : Fin 4) : AnalyticAt ℂ (fun w : ℂ × ℂ ↦ a (w.2/4) i) z :=
    (analyticAt_pi_iff.mp (ha _ hy) i).comp (f := fun w : ℂ × ℂ ↦ w.2/4) Y
  have X : AnalyticAt ℂ (fun w : ℂ × ℂ ↦ (c:ℂ)+w.1) z :=
    analyticAt_const.add ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z)
  exact (((((X.pow 4).add (h 0)).add ((h 1).mul X)).add ((h 2).mul (X.pow 2)))).add
    ((h 3).mul (X.pow 3))

private theorem translated_quartic_bound {a : ℂ → Fin 4 → ℂ}
    (ha : ∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, ‖a y i‖ ≤ 1) {c : ℝ} (hc : |c| ≤ 1/2)
    (z : ℂ × ℂ) (hz : z ∈ closedBall 0 2) : ‖horizontalMonicValue (a (z.2/4)) ((c:ℂ)+z.1)‖ ≤ 121 := by
  have hy := (le_max_right .. : ‖z.2‖ ≤ ‖z‖).trans (mem_closedBall_zero_iff.mp hz)
  have hx := (le_max_left .. : ‖z.1‖ ≤ ‖z‖).trans (mem_closedBall_zero_iff.mp hz)
  have hcy : ‖z.2/4‖ ≤ 1 := by rw [norm_div,Complex.norm_ofNat]; linarith
  apply horizontal_monic_outer_bound _ (ha _ hcy)
  have H := norm_add_le (c:ℂ) z.1
  rw [Complex.norm_real,Real.norm_eq_abs] at H
  linarith


private theorem translated_quartic_small {r : Fin 4 → ℂ} {a : Fin 4 → ℂ} {c Δ : ℝ} (hΔ : 0 < Δ)
    (hr : ∀ i, dist (c:ℂ) (r i) ≤ Δ) (he : ∀ z, horizontalMonicValue a z = ∏ i, (z-r i))
    (x : ℝ) (hx : x = 0 ∨ x = Δ/4) : ‖horizontalMonicValue a ((c:ℂ)+x)‖ ≤ 625*(Δ/4)^4 := by
  have hnorm : ‖(x:ℂ)‖ ≤ Δ/4 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    rcases hx with rfl | rfl
    · rw [abs_zero]; positivity
    · rw [abs_of_pos (by positivity)]
  have H (i : Fin 4) : ‖(c:ℂ)+x-r i‖ ≤ 5*(Δ/4) := by
    have H' := norm_add_le ((c:ℂ)-r i) (x:ℂ)
    rw [show (c:ℂ)-r i+(x:ℂ) = (c:ℂ)+x-r i by ring] at H'
    have h := hr i
    rw [dist_eq_norm] at h
    linarith
  rw [he,norm_prod]
  calc _ ≤ ∏ _i : Fin 4, 5*(Δ/4) := Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
           (fun i _ ↦ H i)
       _ = _ := by simp; ring

/-- On the translated disk of one root diameter, the actual monic quartic varies by
at most a constant times `J Δ² + J²`. It is only necessary to know nonnegativity in
the original unit rectangle, even for the largest allowed diameter. -/
theorem horizontal_prepared_value_variation {a : ℂ → Fin 4 → ℂ}
    (ha : AnalyticOnNhd ℂ a (ball 0 1)) (hB : ∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, ‖a y i‖ ≤ 1)
    (hn : ∀ s w : ℝ, |s| ≤ 3/4 → |w| ≤ 1/2 → 0 ≤ horizontalMonicValue (a w) s)
    {r : Fin 4 → ℂ} {c Δ J : ℝ} (hc : |c| ≤ 1/2) (hΔ : 0 < Δ) (hΔ₁ : Δ ≤ 1) (hJ : J ≤ 1/4)
    (hr : ∀ i, dist (c:ℂ) (r i) ≤ Δ) (he : ∀ z, horizontalMonicValue (a 0) z = ∏ i, (z-r i))
    {x y : ℂ} (hx : ‖x‖ ≤ Δ) (hy : ‖y‖ ≤ J) :
    ‖horizontalMonicValue (a y) ((c:ℂ)+x) - horizontalMonicValue (a 0) ((c:ℂ)+x)‖
      ≤ 100000*(J*Δ^2+J^2) := by
  let F (z : ℂ × ℂ) := horizontalMonicValue (a (z.2/4)) ((c:ℂ)+z.1)
  have hpos (v : ℝ) (hv : v = 0 ∨ v = Δ/4) : NonnegativeDiameter (fun w ↦ F (v,w)) 1 := by
    intro w hw
    have hw' : |w| < 1 := by simpa [mem_ball_zero_iff,Real.norm_eq_abs] using hw
    have hv' : |v| ≤ Δ/4 := by rcases hv with rfl | rfl <;> simp [abs_of_nonneg (by positivity : 0 ≤ Δ/4)] <;> positivity
    have hs : |c+v| ≤ 3/4 := by linarith [abs_add_le c v]
    have hsw : |w/4| ≤ 1/2 := by rw [abs_div]; norm_num; linarith
    simpa [F] using hn (c+v) (w/4) hs hsw
  have H := horizontal_cluster_complex_variation (F := F) (A := 625) (M := 121)
    (δ := Δ/4) (L := 4) (J := 4*J) (by norm_num) (by norm_num) (by positivity)
    (by linarith) (by norm_num) (by linarith) (by linarith) (translated_quartic_analytic ha c)
    (translated_quartic_bound hB hc) hpos (by
      intro v hv; simpa [F] using translated_quartic_small hΔ hr he v hv)
    x (4*y) (by linarith) (by rw [norm_mul,Complex.norm_ofNat]; linarith)
  have hJ' := (norm_nonneg y).trans hy
  simp only [F,show 4*y/4=y by ring,zero_div] at H
  nlinarith only [H,mul_nonneg hJ' (sq_nonneg Δ),sq_nonneg J]


theorem horizontal_cluster_coefficient_mem {a b : Fin 4 → ℂ} {c Δ ε T : ℝ}
    (hΔ : 0 < Δ) (hT : 0 ≤ T) (hT₂ : T ≤ Δ^2) (hsmall : 25600000*T < ε*Δ^2)
    (hv : ∀ x : ℂ, ‖x‖ ≤ Δ → ‖horizontalMonicValue a ((c:ℂ)+x) -
      horizontalMonicValue b ((c:ℂ)+x)‖ ≤ 100000*(T*Δ^2+T^2)) :
    horizontalClusterCoefficients a c ((Δ:ℂ)/2) ∈
      ball (horizontalClusterCoefficients b c ((Δ:ℂ)/2)) ε := by
  apply lt_of_le_of_lt (horizontal_cluster_coefficient_estimate hΔ (by positivity) hv)
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith only [mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos hΔ),
    mul_le_mul_of_nonneg_left hT₂ hT]


theorem horizontal_cluster_coefficients_analytic {a : ℂ → Fin 4 → ℂ}
    (ha : AnalyticOnNhd ℂ a (ball 0 1)) (c : ℝ) (d : ℂ) {T : ℝ} (hT : T ≤ 1) :
    AnalyticOnNhd ℂ (fun y ↦ horizontalClusterCoefficients (a y) c d) (ball 0 T) := by
  intro y hy
  have H := ha y ((ball_subset_ball hT) hy)
  have H' (i : Fin 4) := analyticAt_pi_iff.mp H i
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i <;> simp [horizontalClusterCoefficients,horizontalMonicValue] <;> fun_prop (disch := assumption)


/-- The normalized quadratic factors continue throughout a disk of radius proportional to the
square of the horizontal root diameter. -/
theorem horizontal_prepared_factor_continuation {a : ℂ → Fin 4 → ℂ}
    (ha : AnalyticOnNhd ℂ a (ball 0 1)) (hB : ∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, ‖a y i‖ ≤ 1)
    (hn : ∀ s w : ℝ, |s| ≤ 3/4 → |w| ≤ 1/2 → 0 ≤ horizontalMonicValue (a w) s)
    {r : Fin 4 → ℂ} {c Δ ε T : ℝ} (hc : |c| ≤ 1/2) (hΔ : 0 < Δ) (hΔ₁ : Δ ≤ 1)
    (hr : ∀ i, dist (c:ℂ) (r i) ≤ Δ) (he : ∀ z, horizontalMonicValue (a 0) z = ∏ i, (z-r i))
    {x : Fin 4 → ℂ} (hchart : HorizontalQuadraticChart x ε)
    (h₀ : horizontalClusterCoefficients (a 0) c ((Δ:ℂ)/2) = horizontalQuadraticProduct x)
    (hT : 0 < T) (hT₁ : T ≤ 1/4) (hT₂ : T ≤ Δ^2) (hsmall : 25600000*T < ε*Δ^2) :
    ∃ b : ℂ → Fin 4 → ℂ, b 0 = x ∧ AnalyticOnNhd ℂ b (ball 0 T) ∧
      ∀ y ∈ ball (0:ℂ) T, horizontalQuadraticProduct (b y) =
        horizontalClusterCoefficients (a y) c ((Δ:ℂ)/2) ∧ dist (b y) x < 2 ∧
        ∀ t : ℂ, t^2+b y 1*t+b y 0 = 0 → t^2+b y 3*t+b y 2 ≠ 0 := by
  apply horizontal_chart_factor_family hT hchart
    (horizontal_cluster_coefficients_analytic ha c ((Δ:ℂ)/2) (by linarith)) h₀
  intro y hy
  exact horizontal_cluster_coefficient_mem hΔ hT.le hT₂ hsmall (fun z hz ↦
    horizontal_prepared_value_variation ha hB hn hc hΔ hΔ₁ hT₁ hr he hz (mem_ball_zero_iff.mp hy).le)


theorem horizontal_cluster_width_small {ε Δ T : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ)
    (hΔ₁ : Δ ≤ 1) (hT : T ≤ min (1/4) (ε/51200000)*Δ^2) :
    T ≤ 1/4 ∧ T ≤ Δ^2 ∧ 25600000*T < ε*Δ^2 := by
  have H := hT.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg Δ))
  have K := hT.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg Δ))
  exact ⟨by linarith [pow_le_one₀ hΔ.le hΔ₁ (n:=2)],by linarith [sq_nonneg Δ],
    by nlinarith only [K,mul_pos hε (sq_pos_of_pos hΔ)]⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
