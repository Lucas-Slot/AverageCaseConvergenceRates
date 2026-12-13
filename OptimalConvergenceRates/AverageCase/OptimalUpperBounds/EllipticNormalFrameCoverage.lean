import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalFrameRows

/-! Pullback of a local square certificate from the normal frame to the
original sampling disk, at the same repair height and amplitude. -/

noncomputable section

open Set Metric Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_normal_frame_coverage {f : (Fin 2 → ℂ) → ℂ} {x : Fin 2 → ℝ}
    {s d R r η B : ℝ} {m : ℕ} (hs : |s| ≤ 1) (hd : |d| ≤ 2) (hd₀ : d ≠ 0)
    (hcover : 2*(R+‖x‖) ≤ r)
    (H : LocalSquareFactors (f ∘ vertexFrameChart x ![1,0] (ellipticNormalVertical s d)) r η B m) :
    LocalSquareFactors f R η B m := by
  let φ (z : Fin 2 → ℂ) := let v := z-realSlice x; ![v 0+(s:ℂ)*v 1,(d:ℂ)*v 1]
  apply H.pullback φ
  · intro z _
    apply analyticAt_pi_iff.mpr
    have hproj (i : Fin 2) : AnalyticAt ℂ (fun w : Fin 2 → ℂ ↦ w i-realSlice x i) z :=
      ((ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).sub analyticAt_const
    intro i
    fin_cases i
    · exact (hproj 0).add (analyticAt_const.mul (hproj 1))
    · exact analyticAt_const.mul (hproj 1)
  · intro z hz
    let v := z-realSlice x
    have hv : ‖v‖ ≤ R+‖x‖ := (norm_sub_le ..).trans (add_le_add hz (norm_realSlice_le x))
    have hv' (i : Fin 2) := (norm_le_pi_norm v i).trans hv
    have h₀ : 0 ≤ R+‖x‖ := (norm_nonneg v).trans hv
    have hr : 0 ≤ r := (by positivity : 0 ≤ 2*(R+‖x‖)).trans hcover
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    fin_cases i
    · change ‖v 0+(s:ℂ)*v 1‖ ≤ r
      apply (norm_add_le ..).trans
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have h := mul_le_mul hs (hv' 1) (norm_nonneg _) zero_le_one
      linarith only [hv' 0,h,hcover]
    · change ‖(d:ℂ)*v 1‖ ≤ r
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul hd (hv' 1) (norm_nonneg _) (by norm_num)).trans hcover
  · intro y _
    let v := y-x
    let z : Fin 2 → ℝ := ![v 0+s*v 1,d*v 1]
    refine ⟨z,?_,?_⟩
    · ext i; fin_cases i <;> simp [φ,z,v,realSlice]
    · rw [Function.comp_apply,vertexFrameChart_real]
      have hback : x+(z 0) • (![1,0] : Fin 2 → ℝ)+(z 1) • ellipticNormalVertical s d = y := by
        ext i; fin_cases i
        · change x 0+((y 0-x 0)+s*(y 1-x 1))*1+(d*(y 1-x 1))*(-s/d)=y 0
          field_simp [hd₀]; ring
        · change x 1+((y 0-x 0)+s*(y 1-x 1))*0+(d*(y 1-x 1))*(1/d)=y 1
          field_simp [hd₀]; ring
      rw [hback]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
