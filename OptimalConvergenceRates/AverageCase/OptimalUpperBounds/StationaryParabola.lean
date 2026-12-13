import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveTaylorTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Replacing an analytic hard-stationary graph by its quadratic Taylor
parabola preserves the physical soft Taylor coefficients through order five. -/

noncomputable section

open Set Metric Finset Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stationary_fiber_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {R : NNReal} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hstat : fderiv ℂ f 0 = 0) {M : ℝ} (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M)
    (v : E) (hv : ‖v‖ ≤ (R:ℝ)/2) :
    ‖f v-f 0‖ ≤ (2*M/(R:ℝ)^2)*‖v‖^2 := by
  obtain ⟨p,hp⟩ := hf 0 (mem_closedBall_self R.coe_nonneg)
  have hg : p 1 = 0 := (continuousMultilinearCurryFin1 ℂ E ℂ).injective
    (by simpa only [map_zero] using hp.fderiv_eq.symm.trans hstat)
  have H := directional_taylor_control hp hR (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt) hb v
  have hR' : 0 < (R:ℝ) := hR
  have HM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_closedBall_self R.coe_nonneg))
  have he := geometric_taylor_remainder (H.2 (by linarith)) HM (by positivity)
    ((div_le_iff₀ hR').mpr (by linarith)) H.1 2
  have h₀ : p 0 (fun _ ↦ v) = f 0 := by simpa using hp.coeff_zero (fun _ ↦ v)
  simp only [sum_range_succ,sum_range_zero,zero_add,hg,h₀,ContinuousMultilinearMap.zero_apply,add_zero] at he
  apply he.trans_eq
  rw [div_pow]; ring

/-- An analytic one-dimensional error of order at least `m` has no Taylor
coefficient below `m`. The bound only uses the common physical disk. -/
theorem coeff_zero_of_power_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {p : FormalMultilinearSeries ℂ ℂ E} (hp : HasFPowerSeriesAt f p 0)
    {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hd : DifferentiableOn ℂ f (closedBall 0 R))
    (m : ℕ) (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ K*‖z‖^m) {k : ℕ} (hk : k < m) :
    p.coeff k = 0 := by
  by_contra hn
  let c := ‖p.coeff k‖
  have hc : 0 < c := norm_pos_iff.mpr hn
  let t := min (min R 1) (c/(2*(K+1)))
  have ht : 0 < t := by dsimp [t]; positivity
  have htr := (min_le_left .. : t ≤ min R 1).trans (min_le_left ..)
  have ht₁ := (min_le_left .. : t ≤ min R 1).trans (min_le_right ..)
  let ρ : NNReal := ⟨t,ht.le⟩
  have HB (z : ℂ) (hz : z ∈ closedBall 0 ρ) : ‖f z‖ ≤ K*t^m :=
    (hb z (closedBall_subset_closedBall htr hz)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) _) hK)
  have H := (directional_taylor_control hp (R := ρ) (show 0 < ρ from ht)
    (hd.mono (closedBall_subset_closedBall htr)) HB (1:ℂ)).1 k
  change c ≤ K*t^m*(‖(1:ℂ)‖/t)^k at H
  rw [norm_one,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos ht k)] at H
  have he : c ≤ K*t^(m-k) := by
    apply (le_of_mul_le_mul_right (a := t^k) _ (pow_pos ht k))
    simpa only [mul_assoc,← pow_add,Nat.sub_add_cancel hk.le] using H
  have hp₁ : t^(m-k) ≤ t := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show m-k ≠ 0 by omega)
    rw [hj,pow_succ]
    exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le ht₁)
  have hh := he.trans (mul_le_mul_of_nonneg_left hp₁ hK)
  have hsmall := (le_div_iff₀ (by positivity : 0 < 2*(K+1))).mp (min_le_right .. : t ≤ c/(2*(K+1)))
  nlinarith only [hh,hsmall,ht,hc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def graphParabola (p : FormalMultilinearSeries ℂ ℂ E) (z : ℂ) : E :=
  ∑ i ∈ range 3, z^i • p.coeff i

theorem graph_parabola_error {g : ℂ → E} {s : FormalMultilinearSeries ℂ ℂ E}
    (hs : HasFPowerSeriesAt g s 0) {L : NNReal} (hL : 0 < L)
    (hd : DifferentiableOn ℂ g (closedBall 0 L)) {B : ℝ} (hb : ∀ z ∈ closedBall 0 L, ‖g z‖ ≤ B)
    (z : ℂ) (hz : ‖z‖ ≤ (L:ℝ)/2) :
    ‖graphParabola s z - g z‖ ≤ (2*B/(L:ℝ)^3)*‖z‖^3 := by
  have hL' : 0 < (L:ℝ) := hL
  have hB := (norm_nonneg _).trans (hb 0 (mem_closedBall_self L.coe_nonneg))
  have H := directional_taylor_control hs hL hd hb z
  have he := geometric_taylor_remainder (H.2 (by linarith)) hB (by positivity)
    ((div_le_iff₀ hL').mpr (by linarith)) H.1 3
  rw [norm_sub_rev]
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff] at he
  apply he.trans_eq
  rw [div_pow]; ring

/-- The soft-line jets of the true objective on the stationary graph and its
degree-two parabola agree. The number of hard directions is arbitrary. -/
theorem stationary_parabola_coefficients {F : ℂ → E → ℂ}
    {g : ℂ → E} {s : FormalMultilinearSeries ℂ ℂ E} (hs : HasFPowerSeriesAt g s 0)
    {L R : NNReal} (hL : 0 < L) (hR : 0 < R) (hd : DifferentiableOn ℂ g (closedBall 0 L))
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hb : ∀ z ∈ closedBall 0 L, ‖g z‖ ≤ B)
    {t : ℝ} (ht : 0 < t) (htL : t ≤ (L:ℝ)/2) (htR : (2*B/(L:ℝ)^3)*t^3 ≤ (R:ℝ)/2)
    (hf : ∀ z ∈ closedBall 0 t, AnalyticOnNhd ℂ (fun u ↦ F z (g z + u)) (closedBall 0 R))
    (hfB : ∀ z ∈ closedBall 0 t, ∀ u ∈ closedBall 0 R, ‖F z (g z+u)‖ ≤ M)
    (hstat : ∀ z ∈ closedBall 0 t, fderiv ℂ (fun u ↦ F z (g z+u)) 0 = 0)
    {p q : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt (fun z ↦ F z (g z)) p 0)
    (hq : HasFPowerSeriesAt (fun z ↦ F z (graphParabola s z)) q 0)
    (hpd : DifferentiableOn ℂ (fun z ↦ F z (g z)) (closedBall 0 t))
    (hqd : DifferentiableOn ℂ (fun z ↦ F z (graphParabola s z)) (closedBall 0 t))
    {k : ℕ} (hk : k ≤ 5) : p.coeff k = q.coeff k := by
  let A := 2*B/(L:ℝ)^3
  let D := 2*M/(R:ℝ)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have H := coeff_zero_of_power_error (hq.sub hp) ht (mul_nonneg hD (sq_nonneg A)) (hqd.sub hpd) 6
  have hzero := H (fun z hz ↦ ?_) (show k < 6 by omega)
  · change q.coeff k-p.coeff k = 0 at hzero
    exact (sub_eq_zero.mp hzero).symm
  · have hz' := mem_closedBall_zero_iff.mp hz
    let v := graphParabola s z - g z
    have hv : ‖v‖ ≤ A*‖z‖^3 := graph_parabola_error hs hL hd hb z (hz'.trans htL)
    have hvR := hv.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' 3) hA).trans htR)
    have H := stationary_fiber_increment hR (hf z hz) (hstat z hz) (hfB z hz) v hvR
    simp only [add_zero] at H
    rw [show g z+v = graphParabola s z by dsimp [v]; abel] at H
    exact H.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hD).trans_eq (by ring))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
