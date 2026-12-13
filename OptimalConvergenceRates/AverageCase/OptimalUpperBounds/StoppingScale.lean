import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveTaylorTest
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Selection and attainment of the stopping scale from the first four real
directional Taylor coefficients of the actual residual. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem select_jet_scale {V : Type*} [TopologicalSpace V] {T : Set V}
    (hT : IsCompact T) (hne : T.Nonempty)
    (J : Fin 4 → V → ℝ) (hc : ∀ i, ContinuousOn (J i) T)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 < L)
    (hcap : ∀ i v, v ∈ T → |J i v| ≤ (K*L)^(4-i.val)) :
    ∃ S : ℝ, 0 ≤ S ∧ S ≤ L/8 ∧
      (∀ i v, v ∈ T → |J i v| ≤ (max 1 (8*K)*S)^(4-i.val)) ∧
      ∃ i v, v ∈ T ∧ S^(4-i.val) ≤ |J i v| := by
  classical
  have H (i : Fin 4) := hT.exists_isMaxOn hne (hc i).abs
  choose v hv hmax using H
  let root (i : Fin 4) := |J i (v i)| ^ (((4-i.val : ℕ) : ℝ)⁻¹)
  have hk (i : Fin 4) : 4-i.val ≠ 0 := by omega
  have hroot (i) : root i ^ (4-i.val) = |J i (v i)| :=
    Real.rpow_inv_natCast_pow (abs_nonneg _) (hk i)
  have hroot₀ (i) : 0 ≤ root i := Real.rpow_nonneg (abs_nonneg _) _
  obtain ⟨j,_,hj⟩ := (Set.toFinite (Set.univ : Set (Fin 4))).isCompact.exists_isMaxOn
    Set.univ_nonempty (continuous_of_discreteTopology (f := root)).continuousOn
  let S := min (L/8) (root j)
  have hS : 0 ≤ S := le_min (by positivity) (hroot₀ j)
  have hjcap : root j ≤ K*L := (pow_le_pow_iff_left₀ (hroot₀ j) (mul_nonneg hK hL.le) (hk j)).mp
    ((hroot j).le.trans (hcap j _ (hv j)))
  have hrootS : root j ≤ max 1 (8*K)*S := by
    rcases le_total (L/8) (root j) with h | h
    · rw [show S = L/8 from min_eq_left h]
      calc _ ≤ K*L := hjcap
           _ = (8*K)*(L/8) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
    · rw [show S = root j from min_eq_right h]
      exact le_mul_of_one_le_left (hroot₀ j) (le_max_left ..)
  refine ⟨S,hS,min_le_left ..,?_,j,v j,hv j,?_⟩
  · intro i x hx
    apply (hmax i hx).trans
    change |J i (v i)| ≤ _
    rw [← hroot]
    exact pow_le_pow_left₀ (hroot₀ _) ((hj (Set.mem_univ i)).trans hrootS) _
  · rw [← hroot]
    exact pow_le_pow_left₀ hS (min_le_right ..) _

/-- Uniform amplitude on the parent ball gives the scale dichotomy even when
the parent-radius cutoff is active. The same scale furnishes an attained real
jet of normalized size at least one whenever the scale is positive. -/
theorem analytic_stopping_scale {n : ℕ} {R : NNReal} (hR : 0 < R) {K : ℝ} (hK : 0 ≤ K)
    {f : (Fin n → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hd : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ K*(R:ℝ)^4) :
    ∃ S : ℝ, 0 ≤ S ∧ S ≤ (R:ℝ)/8 ∧
      (∀ (i : Fin 4) (v : Fin n → ℝ), ‖v‖ ≤ 1 →
        |directionalCoeff p (fun j ↦ (v j:ℂ)) i| ≤ (max 1 (8*max 1 K)*S)^(4-i.val)) ∧
      ∃ (i : Fin 4) (v : Fin n → ℝ), ‖v‖ ≤ 1 ∧
        S^(4-i.val) ≤ |directionalCoeff p (fun j ↦ (v j:ℂ)) i| := by
  let J (i : Fin 4) (v : Fin n → ℝ) := directionalCoeff p (fun j ↦ (v j:ℂ)) i
  have hc (i : Fin 4) : Continuous (J i) := by
    apply Complex.continuous_re.comp
    exact (p i).cont.comp (by fun_prop)
  have hR' : 0 < (R:ℝ) := hR
  have hK' : 1 ≤ max 1 K := le_max_left ..
  have hK₀ : 0 ≤ max 1 K := zero_le_one.trans hK'
  have hcap (i : Fin 4) (v : Fin n → ℝ) (hv : v ∈ closedBall 0 1) :
      |J i v| ≤ (max 1 K*(R:ℝ))^(4-i.val) := by
    let w (j : Fin n) : ℂ := v j
    have hw : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j ↦ by
      simpa [w] using (norm_le_pi_norm v j).trans (mem_closedBall_zero_iff.mp hv))
    have hh := (directional_taylor_control hp hR hd hb w).1 i
    have hi : 1 ≤ 4-i.val := by omega
    have hm : K ≤ (max 1 K)^(4-i.val) :=
      (le_max_right ..).trans (by simpa using pow_le_pow_right₀ hK' hi)
    apply (Complex.abs_re_le_norm _).trans hh |>.trans
    calc _ ≤ (K*(R:ℝ)^4)*(1/(R:ℝ))^i.val :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hw hR'.le) _) (by positivity)
         _ = K*(R:ℝ)^(4-i.val) := by fin_cases i <;> norm_num <;> field_simp <;> ring
         _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hm (by positivity)
  have H := select_jet_scale (isCompact_closedBall (0 : Fin n → ℝ) 1)
    ⟨0,mem_closedBall_self zero_le_one⟩ J (fun i ↦ (hc i).continuousOn) hK₀ hR' hcap
  simpa only [mem_closedBall_zero_iff,J] using H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
