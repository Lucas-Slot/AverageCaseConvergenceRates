import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedTargetBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TargetDiskDerivatives

/-! Uniform real derivatives for the center equations of a sampled signed
profile. Bounds at the origin are chosen before the center disk. -/

noncomputable section
open Set Metric Complex
open scoped Topology ComplexOrder
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signed_well_derivatives {M t Q G Z W : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) :
    ∃ B₀ C B₁ : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < B₁ ∧
    ∀ {P₀ : ℝ}, 0 ≤ P₀ → ∃ M₁ K ε : ℝ, 0 < M₁ ∧ 0 < K ∧ 0 < ε ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r = r →
      1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 4| ≤ W) →
      let g := realChartValue (S.signedProfile hr hj A e)
      (‖iteratedFDeriv ℝ 3 g 0‖ ≤ B₁ ∧ ‖iteratedFDeriv ℝ 4 g 0‖ ≤ B₁ ∧
        (∀ x ∈ closedBall 0 P₀, AnalyticAt ℝ g x) ∧
        (∀ k ≤ 4, ∀ x ∈ closedBall 0 P₀, ‖iteratedFDeriv ℝ k g x‖ ≤ M₁) ∧
        (∀ x ∈ closedBall 0 P₀, ‖iteratedFDeriv ℝ 5 g x‖ ≤ K*τ)) ∨
        ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
          (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀, C, D, hB₀, hC, hD, hstop⟩ := signed_target_bounds hM ht hQ hG hZ hW
  let c₁ := 2*G/t
  have hG₀ := zero_lt_one.trans_le hG
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  let D₁ := M*c₁^6/C^2
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
  obtain ⟨B₁, hB₁, hder⟩ := target_well_derivatives hD.le hD₁
  refine ⟨B₀, C, B₁, hB₀, hC, hB₁, ?_⟩
  intro P₀ hP₀
  obtain ⟨M₁, K, hM₁, hK, hdisk⟩ := hder hP₀
  let ε := min 1 (C/(4*(P₀+1)*c₁*Z))
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  refine ⟨M₁, K, ε, hM₁, hK, hε, ?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA e hPr he hZ' τ hτε q hq hfour g
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ := hτε.trans (min_le_left .. : ε ≤ 1)
  rcases hstop S hr hj hA e hPr he hZ' hτ₁ q hq hfour with hlow | hsuccess
  · left
    let s := r/(a*j)
    let L := (c₁*s)⁻¹
    let ν := a^4/(A*r^4)
    have hs : 0 < s := div_pos hr (mul_pos ha hj)
    have hL : 0 < L := inv_pos.mpr (mul_pos hc₁ hs)
    have hν : 0 < ν := by dsimp [ν]; positivity
    have hA' := Real.sqrt_pos.mpr hA
    have hsc : C*s = τ*(Real.sqrt A*j^2) := by dsimp [τ, s]; field_simp
    have hspan := (mul_le_mul_of_nonneg_left hZ' hτ.le)
    rw [← hsc] at hspan
    have hrad := (le_div_iff₀ (by positivity : 0 < 4*(P₀+1)*c₁*Z)).mp (hτε.trans (min_le_right ..))
    have hsmall := (mul_le_mul_of_nonneg_left hspan (by positivity : 0 ≤ 4*(P₀+1)*c₁))
    have hPL : P₀ < L/2 := by
      change P₀ < (c₁*s)⁻¹/2
      rw [inv_eq_one_div, div_div, lt_div_iff₀ (by positivity)]
      apply lt_of_mul_lt_mul_left (a := C)
      · nlinarith only [hsmall, hrad, mul_pos (mul_pos hc₁ hs) hC, hC]
      · exact hC.le
    let T := signedChartFrame hs.ne' hj.ne' e
    have hin (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ L) : ‖complexFrame T z‖ < t := by
      have hh := (signedChartFrame_norm hs hj e z).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left he hs.le) hz (norm_nonneg _) (by positivity))
      have hid : s*G*L = t/2 := by dsimp [L, c₁]; field_simp
      exact hh.trans_lt (hid.trans_lt (by linarith))
    have htail : ν*M/L^6 ≤ D₁*τ^2 := by
      apply le_of_eq
      dsimp [ν, L, s, D₁, τ]
      field_simp
      rw [Real.sq_sqrt hA.le]
      <;> ring
    apply hdisk hq hL hPL hτ hτ₁ htail _ _ _ hlow.1 hlow.2
    · intro z hz
      exact analyticAt_const.mul ((S.analytic_section _ (mem_ball_zero_iff.mpr
        (hin z (mem_ball_zero_iff.mp hz).le))).comp ((complexFrame T).analyticAt z))
    · intro z hz
      change ‖(ν : ℂ)*S.b (complexFrame T z)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.le]
      exact mul_le_mul_of_nonneg_left (S.section_bound _ (mem_ball_zero_iff.mpr
        (hin z (mem_ball_zero_iff.mp hz).le))) hν.le
    · filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) hL] with x hx
      change ((ν : ℂ)*S.b (complexFrame T (realSlice x))).im = 0
      have hm := hin (realSlice x) ((norm_realSlice_le x).trans (mem_ball_zero_iff.mp hx).le)
      rw [complexFrame_real, norm_realSlice_eq] at hm
      rw [complexFrame_real]
      exact (Complex.nonneg_iff.mp (mul_nonneg (Complex.zero_le_real.mpr hν.le) (S.nonnegative _ hm))).2.symm
  · exact Or.inr hsuccess

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
