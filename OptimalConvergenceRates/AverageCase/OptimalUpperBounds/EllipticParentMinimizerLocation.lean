import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticParentTaylorRepair

/-! The leading elliptic quartic localizes all points below the value at the
origin. This places a true minimizer of the sampled Taylor parent inside the
comparison disk before any choice of centered Taylor coefficients. -/

noncomputable section

open Set Metric Complex MvPolynomial
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem elliptic_scaled_weighted_row (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    {k : ℕ} (hk : k ≤ 4) {S J : ℝ} (hS : 0 < S) (hJ : 0 ≤ J)
    (hb : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) k| ≤ S^(4-k)*J) :
    ‖homogeneousWiener k (ellipticScaledRow p S k)‖ ≤ 2025*J := by
  have H := ellipticScaledRow_bound p hS (show 0 ≤ S^(4-k)*J by positivity) k hb
  have hid : S^k*S^(4-k)=S^4 := by rw [←pow_add,Nat.add_sub_of_le hk]
  have hs : S^k/S^4*(S^(4-k)*J*3^k)=J*3^k := by
    calc _ = (S^k*S^(4-k))*(J*3^k)/S^4 := by ring
         _ = J*3^k := by rw [hid]; field_simp
  have hc : (k+1 : ℝ)^2*3^k ≤ 2025 := by interval_cases k <;> norm_num
  rw [hs] at H
  exact H.trans ((by ring : (k+1 : ℝ)^2*(J*3^k)=(k+1 : ℝ)^2*3^k*J).le.trans
    (mul_le_mul_of_nonneg_right hc hJ))

private theorem elliptic_outer_dominance {c D U τ v : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (hU : 0 < U) (hτ : 0 ≤ τ) (hUv : U ≤ v) (hv₁ : v ≤ 1)
    (hscale : 12*D*U ≤ c*v) (hsmall : 24*D*τ ≤ c) :
    D*U^3*v + D*U^2*v^2 + D*U*v^3 + 6*(D*τ)*v^5 < c*v^4 := by
  have hv := hU.trans_le hUv
  have h₁ : D*U^3*v ≤ D*U*v^3 := by
    calc _ = (D*U*v)*U^2 := by ring
         _ ≤ (D*U*v)*v^2 := by gcongr
         _ = _ := by ring
  have h₂ : D*U^2*v^2 ≤ D*U*v^3 := by
    calc _ = (D*U*v^2)*U := by ring
         _ ≤ (D*U*v^2)*v := by gcongr
         _ = _ := by ring
  have h₃ := mul_le_mul_of_nonneg_right hscale (pow_nonneg hv.le 3)
  have h₄ := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hv.le 4)
  have h₅ : 6*(D*τ)*v^5 ≤ 6*(D*τ)*v^4 := by
    rw [pow_succ v 4]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hv.le _) hv₁) (by positivity)
  nlinarith only [h₁,h₂,h₃,h₄,h₅,mul_pos hc (pow_pos hv 4)]

set_option maxHeartbeats 1300000 in
/-- Every point of the real comparison disk below the central value is within
`A U` of the center. In particular a genuine minimizer lies within this radius.
The low rows and the fifth are those of the same analytic parent. -/
theorem elliptic_parent_minimizer_location {c D : ℝ} (hc : 0 < c) (hD : 1 ≤ D) :
    ∃ A ε : ℝ, 1 ≤ A ∧ 0 < ε ∧
    ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {S τ U R : ℝ}, 0 < S → S/(P.L : ℝ) ≤ 1/8 →
      0 ≤ τ → τ ≤ ε → 0 < U → 0 ≤ R → R ≤ 1 →
      (∀ k ∈ Set.Icc 1 3, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 →
        |directionalCoeff p (realSlice x) k| ≤ S^(4-k)*(D*U^(4-k))) →
      (∀ x : Fin 2 → ℝ, c*ellipticRadius x^4 ≤ directionalCoeff p (realSlice x) 4) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ/S) →
      P.K*(S/(P.L : ℝ))^2 ≤ D*τ →
      let f := fun x ↦ (P.f (realSlice (S • x))).re
      (∀ x, ellipticRadius x ≤ R → f x ≤ (P.f 0).re → ellipticRadius x < A*U) ∧
        ∃ z, ellipticRadius z ≤ R ∧ ellipticRadius z < A*U ∧ ∀ x, ellipticRadius x ≤ R → f z ≤ f x := by
  let B := 17000*D
  let A := 1+12*B/c
  have hB : 0 < B := by dsimp [B]; linarith
  have hA : 1 ≤ A := by dsimp [A]; linarith only [div_nonneg (by positivity : 0 ≤ 12*B) hc.le]
  refine ⟨A,c/(24*B),hA,by positivity,?_⟩
  intro P p hp S τ U R hS hSL hτ hε hU hR hR₁ hrows hq h₅ h₆ f
  let q := ellipticScaledRow p S
  let row (k : ℕ) (x : Fin 2 → ℝ) := eval x (ellipticRow k (q k))
  let E := (tailTaylorPart p S).1
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hE := P.elliptic_tail_bound hp hS hSL hD₀ hτ h₆ h₅
  have hlow (k : ℕ) (hk : k ∈ Set.Icc 1 3) (x : Fin 2 → ℝ) :
      |row k x| ≤ B*U^(4-k)*ellipticRadius x^k := by
    have hk₄ : k ≤ 4 := hk.2.trans (by decide)
    have H := elliptic_scaled_weighted_row p hk₄ hS (show 0 ≤ D*U^(4-k) by positivity) (hrows k hk)
    exact (ellipticRow_global_bound hk₄ _ (ellipticScaledRow_degree ..) x).trans
      (mul_le_mul_of_nonneg_right (H.trans (by dsimp only [B]; nlinarith only [mul_nonneg hD₀ (pow_nonneg hU.le (4-k))]))
        (pow_nonneg (ellipticRadius_nonneg x) k))
  have sublevel (x : Fin 2 → ℝ) (hx : ellipticRadius x ≤ R) (hfx : f x ≤ (P.f 0).re) :
      ellipticRadius x < A*U := by
    let v := ellipticRadius x
    have hv₁ : v ≤ 1 := hx.trans hR₁
    have hv : 0 ≤ v := ellipticRadius_nonneg x
    have hnx : ‖x‖ ≤ v := norm_le_ellipticRadius x
    let z : ℂ × ℂ := ((x 0 : ℂ),(x 1 : ℂ))
    have hz : ‖z‖ ≤ v := max_le (by simpa only [z,Complex.norm_real] using (norm_le_pi_norm x 0).trans hnx)
      (by simpa only [z,Complex.norm_real] using (norm_le_pi_norm x 1).trans hnx)
    have ht : |(wienerEval E z).re| ≤ 6*(B*τ)*v^5 :=
      (Complex.abs_re_le_norm _).trans ((quintic_wiener_eval_norm E (P.elliptic_tail_low hp hS hSL)
        (hz.trans hv₁)).trans (mul_le_mul (by gcongr) (pow_le_pow_left₀ (norm_nonneg _) hz _)
          (by positivity) (by positivity)))
    have hh := congrArg Complex.re (P.elliptic_taylor_expansion hp hS hSL x (hnx.trans hv₁))
    have he : (S : ℂ) • realSlice x = realSlice (S • x) := by ext1 i; simp [realSlice]
    rw [← Complex.ofReal_pow,← Complex.ofReal_inv,he] at hh
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re] at hh
    change (S^4)⁻¹*f x = (P.f 0).re/S^4+row 1 x+row 2 x+row 3 x+row 4 x+(wienerEval E z).re at hh
    have hsub : row 1 x + row 2 x + row 3 x + row 4 x + (wienerEval E z).re ≤ 0 := by
      have hf := mul_le_mul_of_nonneg_left hfx (inv_nonneg.mpr (pow_nonneg hS.le 4))
      rw [div_eq_inv_mul] at hh
      linarith only [hh,hf]
    have hpos : c*v^4 ≤ row 4 x := by
      simpa only [row,q,ellipticScaledRow_direction p S (by decide : 4 ≤ 4),div_self (pow_ne_zero 4 hS.ne'),one_mul] using hq x
    have h₁ : -(B*U^3*v) ≤ row 1 x := by simpa only [Nat.reduceSub,pow_one,v] using (abs_le.mp (hlow 1 (by decide) x)).1
    have h₂ : -(B*U^2*v^2) ≤ row 2 x := by simpa only [Nat.reduceSub,v] using (abs_le.mp (hlow 2 (by decide) x)).1
    have h₃ : -(B*U*v^3) ≤ row 3 x := by simpa only [Nat.reduceSub,pow_one,v] using (abs_le.mp (hlow 3 (by decide) x)).1
    by_contra! hfar
    have hAU : U ≤ v := (le_mul_of_one_le_left hU.le hA).trans hfar
    have hscale : 12*B*U ≤ c*v := by
      have h := mul_le_mul_of_nonneg_left hfar hc.le
      have he' : c*(A*U)=c*U+12*B*U := by dsimp [A]; field_simp <;> ring
      rw [he'] at h
      linarith only [h,mul_nonneg hc.le hU.le]
    have hsmall := (le_div_iff₀ (show 0 < 24*B by positivity)).mp hε
    have hcontra := elliptic_outer_dominance hc hB.le hU hτ hAU hv₁ hscale (by linarith only [hsmall])
    linarith only [hsub,hpos,h₁,h₂,h₃,(abs_le.mp ht).1,hcontra]
  refine ⟨sublevel,?_⟩
  let K := {x : Fin 2 → ℝ | ellipticRadius x ≤ R}
  have h₀ : (0 : Fin 2 → ℝ) ∈ K := by simpa [K,ellipticRadius,squaredDistance] using hR
  have hclosed : IsClosed K := isClosed_le (by unfold ellipticRadius squaredDistance; fun_prop) continuous_const
  have hcompact : IsCompact K := (isCompact_closedBall (0 : Fin 2 → ℝ) R).of_isClosed_subset hclosed
    (fun x hx ↦ mem_closedBall_zero_iff.mpr ((norm_le_ellipticRadius x).trans hx))
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hsL : S ≤ P.L := by have H := (div_le_iff₀ hL).mp hSL; linarith only [H,hL]
  have hcont : ContinuousOn f K := by
    intro x hx
    have hsx : ‖realSlice (S • x)‖ ≤ P.L := by
      rw [norm_realSlice_eq,norm_smul,Real.norm_of_nonneg hS.le]
      exact (mul_le_of_le_one_right hS.le (((norm_le_ellipticRadius x).trans hx).trans hR₁)).trans hsL
    have hP := (P.family.analytic _ (mem_closedBall_zero_iff.mpr hsx)).continuousAt
    have hscale : Continuous fun y : Fin 2 → ℝ ↦ S • y := by fun_prop
    have hmap : Continuous fun y : Fin 2 → ℝ ↦ realSlice (S • y) :=
      continuous_pi fun i ↦ Complex.continuous_ofReal.comp ((continuous_apply i).comp hscale)
    have hcomp := hP.comp (f := fun y : Fin 2 → ℝ ↦ realSlice (S • y)) (x := x) hmap.continuousAt
    exact (Complex.continuous_re.continuousAt.comp hcomp).continuousWithinAt
  obtain ⟨z,hz,hm⟩ := hcompact.exists_isMinOn ⟨0,h₀⟩ hcont
  refine ⟨z,hz,sublevel z hz ?_,fun x hx ↦ hm hx⟩
  have hzero : realSlice (0 : Fin 2 → ℝ) = 0 := by ext i; simp [realSlice]
  have hh : f z ≤ f 0 := hm h₀
  simpa only [f,smul_zero,hzero] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
