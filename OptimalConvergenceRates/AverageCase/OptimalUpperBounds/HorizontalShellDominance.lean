import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealToComplexError
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledWellParent

/-! # Dominance of the actual horizontal fourth on a large fixed disk -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Dominant quartic estimate at a prescribed horizontal dilation. The low Taylor
coefficients cost one inverse radius; the fifth and sixth terms have separate small factors. -/
theorem horizontal_quartic_dominance {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {R : NNReal} {M D D₆ τ a S : ℝ} (hR : 0 < R)
    (hS : 1 ≤ S) (hD : 0 ≤ D) (hτ : 0 ≤ τ) (ha : 0 < a) (hSR : 2*S ≤ (R:ℝ)/2)
    (hd : DifferentiableOn ℂ f (closedBall 0 R)) (hM : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M)
    (hhigh : M/(R:ℝ)^6 ≤ D₆*τ^2) (hlow : ∀ k < 4, ‖p.coeff k‖ ≤ D)
    (hfour : p.coeff 4 = (a:ℂ)) (hfifth : ‖p.coeff 5‖ ≤ D*τ)
    (hsmall : 4*D*(2*S)^3 + D*τ*(2*S)^5 + 2*(D₆*τ^2)*(2*S)^6 ≤ a*S^4/256)
    {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖f ((S:ℂ)*z)/((a:ℂ)*(S:ℂ)^4) - z^4‖ ≤ 1/256 := by
  let w := (S:ℂ)*z
  let T := complexLineTaylor p 5
  have hS₀ := zero_lt_one.trans_le hS
  have hR₀ : 0 < (R:ℝ) := hR
  have hw : ‖w‖ ≤ 2*S := by
    rw [show ‖w‖ = S*‖z‖ by simp [w, Real.norm_of_nonneg hS₀.le]]
    linarith only [mul_le_mul_of_nonneg_left hz hS₀.le]
  have herr := complexLineTaylor_remainder hp hR hd hM 5 (hw.trans hSR)
  have hM₀ := (norm_nonneg _).trans (hM 0 (mem_closedBall_self R.coe_nonneg))
  have hhigh₀ : 0 ≤ D₆*τ^2 := (div_nonneg hM₀ (pow_nonneg hR₀.le 6)).trans hhigh
  have htail : ‖f w-T.eval w‖ ≤ 2*(D₆*τ^2)*(2*S)^6 := by
    apply herr.trans
    rw [div_pow]
    calc _ = 2*(M/(R:ℝ)^6)*‖w‖^6 := by ring
         _ ≤ _ := by gcongr
  let A := ∑ k ∈ Finset.range 4, p.coeff k * w^k
  have hlow' : ‖A‖ ≤ 4*D*(2*S)^3 := by
    calc _ ≤ ∑ k ∈ Finset.range 4, ‖p.coeff k * w^k‖ := norm_sum_le ..
         _ ≤ ∑ _k ∈ Finset.range 4, D*(2*S)^3 := by
           apply Finset.sum_le_sum
           intro k hk
           rw [norm_mul, norm_pow]
           have hk' := Finset.mem_range.mp hk
           exact mul_le_mul (hlow _ hk') ((pow_le_pow_left₀ (norm_nonneg w) hw k).trans
             (pow_le_pow_right₀ (by linarith) (by omega : k ≤ 3))) (by positivity) hD
         _ = _ := by simp; ring
  have hT : T.eval w = A + (a:ℂ)*w^4 + p.coeff 5*w^5 := by
    simp only [T, complexLineTaylor, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [show 5+1 = (4+1)+1 by decide, Finset.sum_range_succ, Finset.sum_range_succ, hfour]
  have hleft : f w - (a:ℂ)*w^4 = (f w-T.eval w)+A+p.coeff 5*w^5 := by rw [hT]; ring
  have hnum : ‖f w - (a:ℂ)*w^4‖ ≤ a*S^4/256 := by
    rw [hleft]
    have h5 : ‖p.coeff 5 * w^5‖ ≤ D*τ*(2*S)^5 := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul hfifth (pow_le_pow_left₀ (norm_nonneg w) hw _) (by positivity) (by positivity)
    linarith only [norm_add_le ((f w-T.eval w)+A) (p.coeff 5*w^5), norm_add_le (f w-T.eval w) A,
      htail,hlow',h5,hsmall]
  have hn : (a:ℂ)*(S:ℂ)^4 ≠ 0 := by exact_mod_cast (mul_pos ha (pow_pos hS₀ 4)).ne'
  have he : f w / ((a:ℂ)*(S:ℂ)^4)-z^4 = (f w-(a:ℂ)*w^4)/((a:ℂ)*(S:ℂ)^4) := by
    apply (eq_div_iff hn).mpr
    rw [sub_mul, div_mul_cancel₀ _ hn]
    dsimp [w]
    ring
  change ‖f w / _ - z^4‖ ≤ _
  rw [he, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hS₀.le, div_le_iff₀ (by positivity)]
  linarith only [hnum]

/-- Choose the large disk before choosing the cutoff on the analytic ratio.
The sixth-order budget may depend on the chosen disk. -/
theorem horizontal_dominance_scales {D η : ℝ} (hD : 0 ≤ D) (hη : 0 < η) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ {D₆ : ℝ}, 0 ≤ D₆ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ {τ a : ℝ}, 0 ≤ τ → τ ≤ ε → η ≤ a →
      4*D*(2*S)^3 + D*τ*(2*S)^5 + 2*(D₆*τ^2)*(2*S)^6 ≤ a*S^4/256 := by
  let S := max 1 (32768*D/η)
  have hS : 1 ≤ S := le_max_left .. 
  have hS₀ := zero_lt_one.trans_le hS
  have hbase := (div_le_iff₀ hη).mp (le_max_right .. : 32768*D/η ≤ S)
  have h₀ : 4*D*(2*S)^3 ≤ η*S^4/1024 := by
    nlinarith only [mul_le_mul_of_nonneg_right hbase (pow_nonneg hS₀.le 3)]
  refine ⟨S,hS,?_⟩
  intro D₆ hD₆
  let A := D*(2*S)^5
  let B := 2*D₆*(2*S)^6
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let ε := min 1 (η*S^4/(1024*(A+B+1)))
  refine ⟨ε,lt_min zero_lt_one (by positivity),min_le_left ..,?_⟩
  intro τ a hτ hε ha
  have hτ₁ := hε.trans (min_le_left .. : ε ≤ 1)
  have hτ₂ : τ^2 ≤ τ := by nlinarith only [mul_le_mul_of_nonneg_left hτ₁ hτ]
  have htail := (le_div_iff₀ (by positivity : 0 < 1024*(A+B+1))).mp (hε.trans (min_le_right ..))
  have he : D*τ*(2*S)^5 + 2*(D₆*τ^2)*(2*S)^6 = A*τ+B*τ^2 := by dsimp [A,B]; ring
  rw [add_assoc,he]
  nlinarith only [h₀, htail, hτ, mul_le_mul_of_nonneg_left hτ₂ hB,
    mul_le_mul_of_nonneg_right ha (pow_nonneg hS₀.le 4), mul_pos hη (pow_pos hS₀ 4)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
