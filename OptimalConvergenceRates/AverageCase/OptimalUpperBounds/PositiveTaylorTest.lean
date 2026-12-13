import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnalyticCaps
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveCubicTest

/-! A quantitative positive-value/positive-curvature alternative for the actual
directional Taylor coefficients of a bounded holomorphic stopping family. -/

noncomputable section

open Set Metric Finset Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem geometric_taylor_remainder {E : Type*} [NormedAddCommGroup E] {b : E}
    {a : ℕ → E} (hs : HasSum a b) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hb : ∀ k, ‖a k‖ ≤ M*t^k) (m : ℕ) :
    ‖b-∑ k ∈ range m, a k‖ ≤ 2*M*t^m := by
  have he := hs.summable.sum_add_tsum_nat_add m
  rw [hs.tsum_eq] at he
  rw [show b-(∑ k ∈ range m, a k) = ∑' k, a (k+m) from by rw [← he]; abel]
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (M*t^m)
  apply (tsum_of_norm_bounded hg _).trans_eq (by ring)
  intro k
  apply (hb _).trans
  rw [pow_add]
  calc M*(t^k*t^m) = M*t^m*t^k := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' k) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def directionalCoeff (p : FormalMultilinearSeries ℂ E ℂ) (v : E) (k : ℕ) :=
  (p k (fun _ ↦ v)).re

theorem directionalCoeff_smul (p : FormalMultilinearSeries ℂ E ℂ) (v : E) (k : ℕ) (u : ℝ) :
    directionalCoeff p ((u:ℂ) • v) k = directionalCoeff p v k*u^k := by
  have H := (p k).map_smul_univ (fun _ ↦ (u:ℂ)) (fun _ ↦ v)
  simp only [prod_const,card_univ,Fintype.card_fin,smul_eq_mul] at H
  unfold directionalCoeff
  rw [H,← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

/-- At every real direction of norm at most one, nonnegativity on the diameter supplies
the quartic-remainder test. The constant is uniform in the direction. -/
theorem directional_cubic_nonnegative {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (hp : HasFPowerSeriesAt f p 0) {R : NNReal} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (closedBall 0 R)) {M : ℝ}
    (hM : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) {v : E} (hv : ‖v‖ ≤ 1) {u : ℝ}
    (hu : |u| ≤ (R:ℝ)/2) (hn : 0 ≤ (f ((u:ℂ) • v)).re) :
    0 ≤ (f 0).re + directionalCoeff p v 1*u + directionalCoeff p v 2*u^2 +
      directionalCoeff p v 3*u^3 + (2*M/(R:ℝ)^4)*u^4 := by
  let z := (u:ℂ) • v
  have hR' : 0 < (R:ℝ) := hR
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self R.coe_nonneg))
  have hz : ‖z‖ ≤ |u| := by
    rw [show ‖z‖ = |u| *‖v‖ by simp [z,norm_smul,Real.norm_eq_abs]]
    exact mul_le_of_le_one_right (abs_nonneg _) hv
  obtain ⟨hb,hs⟩ := directional_taylor_control hp hR hd hM z
  have H := geometric_taylor_remainder (hs (by linarith)) hM' (by positivity)
    ((div_le_iff₀ hR').mpr (by linarith)) hb 4
  have hpow : 2*M*(‖z‖/(R:ℝ))^4 ≤ (2*M/(R:ℝ)^4)*u^4 := by
    rw [div_pow, show u^4 = |u|^4 by rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ u^4)]]
    calc 2*M*(‖z‖^4/(R:ℝ)^4) ≤ 2*M*(|u|^4/(R:ℝ)^4) := by gcongr
         _ = _ := by ring
  have HH := (abs_le.mp ((Complex.abs_re_le_norm _).trans (H.trans hpow))).2
  have hz₀ : p 0 (fun _ ↦ z) = f 0 := by
    simpa using hp.coeff_zero (fun _ ↦ z)
  simp only [Complex.sub_re, map_sum, sum_range_succ, sum_range_zero, zero_add, hz₀] at HH
  change (f z).re - ((f 0).re + directionalCoeff p z 1 + directionalCoeff p z 2 +
    directionalCoeff p z 3) ≤ _ at HH
  simp only [z,directionalCoeff_smul,pow_one] at HH
  linarith

/-- A common threshold for the normalized family. A small value forces a uniformly
positive second Taylor coefficient in one of the tested real directions. -/
theorem normalized_analytic_alternative {R : NNReal} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ (f : E → ℂ) (p : FormalMultilinearSeries ℂ E ℂ),
      HasFPowerSeriesAt f p 0 → DifferentiableOn ℂ f (closedBall 0 R) →
      (∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) → ∀ V : Set E, (∀ v ∈ V, ‖v‖ ≤ 1) →
      (∀ v ∈ V, ∀ u : ℝ, |u| ≤ (R:ℝ)/2 → 0 ≤ (f ((u:ℂ) • v)).re) →
      (1 ≤ (f 0).re ∨ ∃ v ∈ V, 1 ≤ |directionalCoeff p v 1| ∨
        1 ≤ |directionalCoeff p v 2| ∨ 1 ≤ |directionalCoeff p v 3|) →
      t^4 < (f 0).re ∨ ∃ v ∈ V, t^2 < directionalCoeff p v 2 := by
  let K := 2*M/(R:ℝ)^4
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let t := min (min 1 ((R:ℝ)/2)) (1/(8*(K+2)))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ := (min_le_left .. : t ≤ min 1 ((R:ℝ)/2)).trans (min_le_left ..)
  have htR := (min_le_left .. : t ≤ min 1 ((R:ℝ)/2)).trans (min_le_right ..)
  have hsmall : 4*(K+2)*t < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 8*(K+2))).mp (min_le_right .. : t ≤ 1/(8*(K+2)))
    linarith
  refine ⟨t,ht,ht₁,?_⟩
  intro f p hp hd hb V hv hn hjet
  have H := normalized_cubic_split (I := V) (b₀ := (f 0).re)
    (fun v ↦ directionalCoeff p v 1) (fun v ↦ directionalCoeff p v 2)
    (fun v ↦ directionalCoeff p v 3) ht ht₁ hK hsmall
    (fun v u hu ↦ directional_cubic_nonnegative hp hR hd hb (hv v v.property) (hu.trans htR)
      (hn v v.property u (hu.trans htR)))
  simpa only [Subtype.exists,exists_prop] using H (by simpa only [Subtype.exists,exists_prop] using hjet)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
