import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedFourthUnitDisk
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowLeading
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticDyadicBins

/-! A true quartic at a stopped planar residual admits the five-axis selection
at a cutoff proportional to the stopping ratio. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

theorem sampled_fourth_directional {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (ht : 0 < t)
    {v : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hv : HasFPowerSeriesAt S.b v 0) (u : Plane) :
    binaryQuarticValue (movingRealRows (realChartValue S.b) 0).2.2 (u 0) (u 1) =
      directionalCoeff v (realSlice u) 4 := by
  have hz : realSlice (0 : Plane) = 0 := by ext i; simp [realSlice]
  have hf := analytic_realChartValue (hz.symm ▸ hv.analyticAt)
  unfold movingRealRows
  rw [show binaryQuarticValue _ _ _ = _ from (unitWellCoeff_output_quartic hf u).symm, unitWellCoeff_pure]
  have hr := realSlice_tensor (k := 4) isOpen_ball S.analytic_section (0 : Plane)
    (hz.symm ▸ mem_ball_self ht) (fun _ ↦ u)
  change iteratedFDeriv ℝ 4 (fun y ↦ (S.b (realSlice y)).re) 0 (fun _ ↦ u) / _ = _
  rw [hr, hz]
  obtain ⟨r, hr⟩ := hv
  have H := congrArg Complex.re (hr.factorial_smul (realSlice u) 4)
  norm_num [nsmul_eq_mul, directionalCoeff, Nat.factorial] at H ⊢
  linarith only [H]

theorem sampled_true_quartic_lower {t M V : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hV : 0 ≤ V) :
    ∃ C > 0, ∀ {h d : ℕ} {a δ c B R H J Q : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
    P.r/a ≤ t/8 → ∀ u : Plane, ‖u‖ ≤ 1 →
      -(C*(P.r/a)) ≤ binaryQuarticValue (movingRealRows (realChartValue S.b) 0).2.2 (u 0) (u 1) := by
  let L := t/2
  have hL : 0 < L := by dsimp [L]; positivity
  let M₀ := Real.sqrt M
  let F₀ := Real.sqrt V * L^2
  have hM₀ : 0 ≤ M₀ := Real.sqrt_nonneg _
  have hF₀ : 0 ≤ F₀ := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  let K := 81*(2*M₀^2 + 2*(16*M₀)*(2*F₀+16*M₀))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨(K+1)/L^5, by positivity, ?_⟩
  intro h d a δ c B R H J Q ha hδ p U F P S hratio u hu
  let r := P.r/a
  have hr : 0 < r := div_pos P.threshold_pos ha
  have hr' : r/L ≤ 1/4 := (div_le_iff₀ hL).mpr (by dsimp [r, L]; linarith only [hratio])
  let E := (L : ℂ) • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)
  have he (z : Fin 2 → ℂ) : ‖E z‖ = L * ‖z‖ := by
    simp [E, norm_smul, Real.norm_of_nonneg hL.le]
  have hreal (v : Plane) : E (realSlice v) = realSlice (L • v) := by
    ext i
    simp [E, realSlice, smul_eq_mul]
  have hrealnorm (v : Plane) : ‖L • v‖ = L*‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
  have hEt (z : Fin 2 → ℂ) (hz : z ∈ closedBall 0 1) : E z ∈ ball 0 t := by
    rw [mem_ball_zero_iff, he]
    exact (mul_le_of_le_one_right hL.le (mem_closedBall_zero_iff.mp hz)).trans_lt (by dsimp [L]; linarith)
  obtain ⟨v, hv⟩ := S.analytic_section 0 (mem_ball_self ht)
  let v' := v.compContinuousLinearMap E
  have hv' : HasFPowerSeriesAt (S.b ∘ E) v' 0 :=
    (show HasFPowerSeriesAt S.b v (E 0) by simpa using hv).compContinuousLinearMap
  have H' := signed_fourth_unit_disk hv' hM₀ hF₀ (div_pos hr hL) hr'
    (fun z hz ↦ (S.analytic_section _ (hEt z hz)).comp (E.analyticAt _))
    (fun z hz ↦ (S.section_bound _ (hEt z hz)).trans_eq (Real.sq_sqrt hM).symm)
    (fun v hv ↦ by
      change 0 ≤ S.b (E (realSlice v)); rw [hreal]
      exact S.nonnegative _ (by rw [hrealnorm]; exact (mul_le_of_le_one_right hL.le hv).trans_lt (by dsimp [L]; linarith)))
    (fun v hv ↦ by
      change (S.b (E (realSlice v))).re ≤ _
      rw [hreal]
      apply (S.small_value _ (by rw [hrealnorm, mul_comm]; exact (le_div_iff₀ hL).mp hv)).trans_eq
      dsimp [F₀, r]
      rw [mul_pow, Real.sq_sqrt hV]
      field_simp) u
  have hh : directionalCoeff v' (realSlice u) 4 = directionalCoeff v (realSlice u) 4 * L^4 :=
    directionalCoeff_smul v (realSlice u) 4 L
  rw [hh] at H'
  rw [sampled_fourth_directional S ht hv]
  change -(K*(r/L))*‖u‖^4 ≤ _ at H'
  have hbound := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg u) hu : ‖u‖^4 ≤ 1)
    (show 0 ≤ K*(r/L) by positivity)
  have hl : -(K*(r/L)) ≤ directionalCoeff v (realSlice u) 4 * L^4 := by nlinarith only [H', hbound]
  apply le_of_mul_le_mul_right (a := L^4) _ (pow_pos hL _)
  apply le_trans _ hl
  change -((K+1)/L^5*r)*L^4 ≤ -(K*(r/L))
  field_simp
  nlinarith only [hr.le, hL.le]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
