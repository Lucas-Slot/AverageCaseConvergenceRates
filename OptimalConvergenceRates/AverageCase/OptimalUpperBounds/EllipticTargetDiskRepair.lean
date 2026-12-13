import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticComparisonDiskRepair

/-! Localized repair on any prescribed fixed target disk in the original fine
coordinates. The growth test uses the unscaled real objective and the same
linear-tilt sampling disk as the Gaussian event. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_scale_growth (value : (Fin 2 → ℝ) → ℝ) {S Y κ γ : ℝ} (hS : 0 < S)
    (hκ : S^2*γ ≤ κ)
    (hg : HasQuadraticGrowth (fun v ↦ value (WithLp.ofLp v)) (tiltSamplingDisk Y) κ 0) :
    HasQuadraticGrowth (fun v ↦ value (S • WithLp.ofLp v)/S^4) (tiltSamplingDisk (Y/S)) γ 0 := by
  obtain ⟨_,⟨z,hz,rfl⟩,h⟩ := hg
  let a := S⁻¹ • z
  have haz : S • a = z := by simp [a,smul_smul,hS.ne']
  have ha : ‖a‖ ≤ Y/S := by
    change ‖S⁻¹ • z‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hS.le),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (inv_nonneg.mpr hS.le)
  refine ⟨WithLp.toLp 2 a,⟨a,mem_closedBall_zero_iff.mpr ha,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hx' : ‖S • x‖ ≤ Y := by
    rw [norm_smul,Real.norm_of_nonneg hS.le,mul_comm]
    exact (le_div_iff₀ hS).mp (mem_closedBall_zero_iff.mp hx)
  have H := h (WithLp.toLp 2 (S • x)) ⟨S • x,mem_closedBall_zero_iff.mpr hx',rfl⟩
  simp [tiltedObjective] at H ⊢
  change _ ≤ value (S • x)/S^4-value (S • a)/S^4
  rw [haz,←sub_div,le_div_iff₀ (pow_pos hS 4)]
  have he : WithLp.toLp 2 (S • x)-WithLp.toLp 2 z = S • (WithLp.toLp 2 x-WithLp.toLp 2 a) := by
    rw [←haz]
    ext1 i
    change S*x i-S*a i=S*(x i-a i)
    ring
  change κ*‖WithLp.toLp 2 (S • x)-WithLp.toLp 2 z‖^2 ≤ value (S • x)-value z at H
  rw [he,norm_smul,Real.norm_of_nonneg hS.le,mul_pow] at H
  calc _ = (S^2*γ)*(S^2*‖WithLp.toLp 2 x-WithLp.toLp 2 a‖^2) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right hκ (by positivity)).trans H

set_option maxHeartbeats 1500000 in
theorem elliptic_target_disk_repair {c D T : ℝ} (hc : 0 < c) (hD : 1 ≤ D) :
    ∃ K ε : ℝ, 1 ≤ K ∧ 0 < ε ∧
    ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → 128*max 1 T ≤ (P.L : ℝ) → ∀ {τ U Y : ℝ},
      0 < τ → 0 < U → K*τ ≤ U → τ ≤ ε → K*U ≤ Y → Y ≤ 2*max 1 T → (P.f 0).re ≤ D →
      (∀ j ∈ Set.Icc 1 4, ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) j| ≤ D*U^(4-j)) →
      (∀ v : Fin 2 → ℝ, c*ellipticRadius v^4 ≤ directionalCoeff p (realSlice v) 4) →
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ D*τ) →
      P.K/(P.L : ℝ)^2 ≤ D*τ →
      (∃ h ∈ Set.Icc 0 (K*τ*U^5), ∃ m ≤ 37, LocalSquareFactors P.f T h K m) ∧
      (HasQuadraticGrowth (fun v ↦ (P.f (realSlice (WithLp.ofLp v))).re) (tiltSamplingDisk Y) (K*τ*U^3) 0 →
        ∃ m ≤ 37, LocalSquareFactors P.f T 0 K m) := by
  obtain ⟨B,ε,hB,hε,repair⟩ := elliptic_comparison_disk_repair hc hD
  let S := 4*max 1 T
  have hS₁ : 1 ≤ S := by dsimp [S]; linarith only [le_max_left 1 T]
  have hS : 0 < S := zero_lt_one.trans_le hS₁
  let K := max (max B (S^4*B)) (max (B*S) (S^3))
  have hBK : B ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hBV : S^4*B ≤ K := (le_max_right ..).trans (le_max_left ..)
  have hBH : B*S ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hK₃ : S^3 ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,ε/S^2,hB.trans hBK,by positivity,?_⟩
  intro P p hp hL τ U Y hτ hU hτU hτε hUY hY h₀ hrows hpos h₅ h₆
  have hT : T ≤ S/4 := (le_max_right 1 T).trans_eq (by dsimp [S]; ring)
  have hτ' : S^2*τ ≤ U/S := (le_div_iff₀ hS).mpr (calc
    _ = S^3*τ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hK₃ hτ.le).trans hτU)
  have hY' : B*(U/S) ≤ Y/S := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hBK hU.le).trans hUY) hS.le
  have hSL : S/(P.L : ℝ) ≤ 1/32 := by
    apply (div_le_iff₀ (show 0 < (P.L : ℝ) from P.radius_pos)).mpr
    dsimp [S]
    linarith only [hL]
  have hSδ : S*(U/S)=U := by field_simp
  have hp₅ (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) : |directionalCoeff p (realSlice v) 5| ≤ D*(S^2*τ)/S := by
    calc _ ≤ D*τ := h₅ v hv
         _ ≤ S*(D*τ) := le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hD) hτ.le) hS₁
         _ = _ := by field_simp <;> ring
  have hp₆ : P.K*(S/(P.L : ℝ))^2 ≤ D*(S^2*τ) := by
    calc _ = S^2*(P.K/(P.L : ℝ)^2) := by ring
         _ ≤ S^2*(D*τ) := mul_le_mul_of_nonneg_left h₆ (sq_nonneg _)
         _ = _ := by ring
  obtain ⟨shifted,success⟩ := repair P hp hS hSL (mul_pos (pow_pos hS 2) hτ) (div_pos hU hS) hτ'
    (by have H := (le_div_iff₀ (pow_pos hS 2)).mp hτε; linarith only [H]) hY'
    ((div_le_iff₀ hS).mpr (by dsimp [S]; linarith only [hY]))
    (h₀.trans (le_mul_of_one_le_right (zero_le_one.trans hD) (one_le_pow₀ hS₁)))
    (by simpa only [hSδ] using hrows) hpos hp₅ hp₆
  constructor
  · obtain ⟨h,hh,m,hm,hf⟩ := shifted
    refine ⟨S^4*h,⟨mul_nonneg (pow_nonneg hS.le _) hh.1,?_⟩,m,hm,hf.mono hT hBV⟩
    calc _ ≤ S^4*(B*(S^2*τ)*(U/S)^5) := mul_le_mul_of_nonneg_left hh.2 (pow_nonneg hS.le _)
         _ = (B*S)*τ*U^5 := by field_simp <;> ring
         _ ≤ _ := by gcongr
  · intro hg
    have hcurv : S^2*(B*(S^2*τ)*(U/S)^3) ≤ K*τ*U^3 := by
      calc _ = (B*S)*τ*U^3 := by field_simp <;> ring
           _ ≤ _ := by gcongr
    obtain ⟨m,hm,hf⟩ := success (elliptic_scale_growth (fun x ↦ (P.f (realSlice x)).re) hS hcurv hg)
    exact ⟨m,hm,hf.mono hT hBV⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
