import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRecenteredHighRows

/-! The balanced first four rows give an oscillation bound on the real minimizer's
scale. Applying Cauchy's estimate there controls the quadratic and cubic rows at
any center within the prescribed multiple of that scale. -/

noncomputable section

open Set Metric Complex Finset Filter
open scoped Topology ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem elliptic_complex_row_on_disk (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0) {k : ℕ} {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 < R)
    (hb : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) k| ≤ B)
    (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ R) :
    ‖p k (fun _ ↦ z)‖ ≤ (k+1 : ℝ)*(B*3^k)*R^k := by
  have hre : ∀ᶠ v in 𝓝 (0 : Fin 2 → ℝ), (P.f (realSlice v)).im = 0 := by
    filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) P.radius_pos] with v hv
    exact (Complex.nonneg_iff.mp (P.family.nonnegative v (mem_ball_zero_iff.mp hv).le)).2.symm
  let w := ((R⁻¹ : ℝ) : ℂ) • z
  have hw : ‖w‖ ≤ 1 := by
    rw [show ‖w‖ = R⁻¹*‖z‖ by simp [w,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]]
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hR.le)).trans_eq (inv_mul_cancel₀ hR.ne')
  have he : (R : ℂ) • w = z := by simp [w,smul_smul,hR.ne']
  have H := (p k).map_smul_univ (fun _ ↦ (R : ℂ)) (fun _ ↦ w)
  simp only [he,prod_const,card_univ,Fintype.card_fin,smul_eq_mul] at H
  rw [H,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR.le,mul_comm]
  have hh := real_binary_block_bound hp hre hB hb w hw
  push_cast at hh
  exact mul_le_mul_of_nonneg_right hh (pow_nonneg hR.le _)

theorem elliptic_parent_oscillation (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    {D S τ A r : ℝ} (hD : 0 ≤ D) (hS : 0 < S) (hL : S ≤ (P.L : ℝ)/2) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hA : 1 ≤ A) (hr : 0 < r) (hrS : A*r ≤ S)
    (hrows : ∀ j ∈ Set.Icc 1 4, ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 →
      |directionalCoeff p (realSlice v) j| ≤ D*r^(4-j))
    (h₅ : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ D*τ/S)
    (h₆ : P.K*(S/(P.L : ℝ))^2 ≤ D*τ) (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ A*r) :
    ‖P.f z-P.f 0‖ ≤ 3080*D*A^4*r^4 := by
  let R := A*r
  have hR : 0 < R := mul_pos (zero_lt_one.trans_le hA) hr
  let M := D*A^4*r^4
  have hpart (j : ℕ) (hj : j ∈ Set.Icc 1 4) : ‖p j (fun _ ↦ z)‖ ≤ 405*M := by
    have H := elliptic_complex_row_on_disk P hp (show 0 ≤ D*r^(4-j) by positivity) hR (hrows j hj) z hz
    have hnum : (j+1 : ℝ)*3^j ≤ 405 := by have := hj.2; interval_cases j <;> norm_num
    have hpow : r^(4-j)*r^j = r^4 := by rw [←pow_add,Nat.sub_add_cancel hj.2]
    calc _ ≤ (j+1 : ℝ)*(D*r^(4-j)*3^j)*R^j := H
         _ = ((j+1 : ℝ)*3^j)*D*A^j*(r^(4-j)*r^j) := by dsimp [R]; ring
         _ ≤ 405*D*A^4*r^4 := by rw [hpow]; gcongr; exact hj.2
         _ = _ := by dsimp only [M]; ring
  have htail := (elliptic_parent_quartic_error_subdisk P hp hS hL hD hτ h₅ h₆ hR hrS hz).2
  have htail' : ‖ellipticQuarticRemainder P p z‖ ≤ 1460*M := htail.trans (by
    calc 1460*D*τ*R^4 ≤ 1460*D*R^4 :=
           mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hτ₁) (pow_nonneg hR.le _)
         _ = _ := by dsimp [M,R]; ring)
  let t (j : ℕ) := p j (fun _ ↦ z)
  have he : P.f z-P.f 0 = ellipticQuarticRemainder P p z + t 1 + t 2 + t 3 + t 4 := by
    simp only [ellipticQuarticRemainder,sum_range_succ,sum_range_zero,zero_add,hp.coeff_zero,t]
    abel
  rw [he]
  calc _ ≤ ‖ellipticQuarticRemainder P p z‖ + ‖t 1‖ + ‖t 2‖ + ‖t 3‖ + ‖t 4‖ := by grw [norm_add_le,norm_add_le,norm_add_le,norm_add_le]
       _ ≤ 1460*M+405*M+405*M+405*M+405*M := by gcongr <;> exact hpart _ (by decide)
       _ = _ := by dsimp [M]; ring

/-- At the displaced center the quadratic row is of order `(S U)^2` and the
cubic row is of order `S U`. The bound has no dependence on the constant row. -/
theorem elliptic_recentered_low_rows (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (y : Fin 2 → ℂ) {q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hq : HasFPowerSeriesAt (fun z ↦ P.f (y+z)) q 0)
    {D S τ A U : ℝ} (hD : 0 ≤ D) (hS : 0 < S) (hL : S ≤ (P.L : ℝ)/2) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hA : 0 ≤ A) (hU : 0 < U) (hAU : (A+1)*U ≤ 1) (hy : ‖y‖ ≤ A*(S*U))
    (hrows : ∀ j ∈ Set.Icc 1 4, ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 →
      |directionalCoeff p (realSlice v) j| ≤ D*(S*U)^(4-j))
    (h₅ : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ D*τ/S)
    (h₆ : P.K*(S/(P.L : ℝ))^2 ≤ D*τ) (v : Fin 2 → ℂ) :
    ‖q 2 (fun _ ↦ v)‖ ≤ (3080*D*(A+1)^4)*(S*U)^2*‖v‖^2 ∧
      ‖q 3 (fun _ ↦ v)‖ ≤ (3080*D*(A+1)^4)*(S*U)*‖v‖^3 := by
  let R : NNReal := ⟨S*U,mul_nonneg hS.le hU.le⟩
  have hR : 0 < R := mul_pos hS hU
  have hrS : (A+1)*(S*U) ≤ S := calc
    _ = S*((A+1)*U) := by ring
    _ ≤ _ := mul_le_of_le_one_right hS.le hAU
  let F (z : Fin 2 → ℂ) := P.f (y+z)-P.f 0
  let Q := constFormalMultilinearSeries ℂ (Fin 2 → ℂ) (P.f 0)
  have hQ : HasFPowerSeriesAt (fun _ : Fin 2 → ℂ ↦ P.f 0) Q 0 := hasFPowerSeriesAt_const
  have hF : HasFPowerSeriesAt F (q-Q) 0 := hq.sub hQ
  have hin (z : Fin 2 → ℂ) (hz : z ∈ closedBall 0 (R : ℝ)) : ‖y+z‖ ≤ (A+1)*(S*U) := by
    have hz' : ‖z‖ ≤ S*U := mem_closedBall_zero_iff.mp hz
    exact (norm_add_le y z).trans (by linarith only [hy,hz'])
  have hh (z : Fin 2 → ℂ) (hz : z ∈ closedBall 0 (R : ℝ)) : AnalyticAt ℂ F z ∧ ‖F z‖ ≤ 3080*D*(A+1)^4*(S*U)^4 := by
    have h := hin z hz
    have hP := P.family.analytic _ (mem_closedBall_zero_iff.mpr ((h.trans hrS).trans (by linarith only [hL,P.radius_pos.le])))
    exact ⟨(hP.comp (analyticAt_const.add analyticAt_id)).sub analyticAt_const,
      elliptic_parent_oscillation P hp hD hS hL hτ hτ₁ (by linarith only [hA]) (mul_pos hS hU) hrS hrows h₅ h₆ _ h⟩
  have hb := (directional_taylor_control hF hR (fun z hz ↦ (hh z hz).1.differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hh z hz).2) v).1
  have h₂ := hb 2
  have h₃ := hb 3
  change ‖q 2 (fun _ ↦ v)-Q 2 (fun _ ↦ v)‖ ≤ _ at h₂
  change ‖q 3 (fun _ ↦ v)-Q 3 (fun _ ↦ v)‖ ≤ _ at h₃
  have hz (k : ℕ) (hk : k ≠ 0) : Q k = 0 := constFormalMultilinearSeries_apply_of_nonzero hk
  rw [hz 2 (by decide),ContinuousMultilinearMap.zero_apply,sub_zero] at h₂
  rw [hz 3 (by decide),ContinuousMultilinearMap.zero_apply,sub_zero] at h₃
  exact ⟨h₂.trans_eq (by change _*(S*U)^4*(‖v‖/(S*U))^2 = _; field_simp <;> ring),
    h₃.trans_eq (by change _*(S*U)^4*(‖v‖/(S*U))^3 = _; field_simp <;> ring)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
