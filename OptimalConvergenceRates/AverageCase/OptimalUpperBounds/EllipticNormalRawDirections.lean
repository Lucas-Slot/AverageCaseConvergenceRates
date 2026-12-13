import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalRadialScale

/-! The inverse of the normalizing frame recovers the original translated
profile. Its directional distortion is uniform on the measured charts. -/

noncomputable section

open Set Metric Complex Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticNormalFromRaw (s d : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![y 0+s*y 1,d*y 1]

theorem elliptic_normal_from_raw_norm {s d : ℝ} (hs : |s| ≤ 1) (hd : |d| ≤ 2) (y : Fin 2 → ℝ) :
    ‖ellipticNormalFromRaw s d y‖ ≤ 2*‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  have H (i : Fin 2) : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
  intro i; fin_cases i
  · change |y 0+s*y 1| ≤ _
    have ht := abs_add_le (y 0) (s*y 1)
    rw [abs_mul] at ht
    have hu := mul_le_mul hs (H 1) (abs_nonneg _) zero_le_one
    linarith only [ht,hu,H 0]
  · change |d*y 1| ≤ _
    rw [abs_mul]
    exact mul_le_mul hd (H 1) (abs_nonneg _) (by norm_num)

theorem elliptic_radius_from_raw {s d : ℝ} (hs : |s| ≤ 1) (hd : 1/2 < d) (y : Fin 2 → ℝ) :
    ellipticRadius y ≤ 6*ellipticRadius (ellipticNormalFromRaw s d y) := by
  let v := ellipticNormalFromRaw s d y
  have h₀ : |y 0+s*y 1| ≤ ‖v‖ := norm_le_pi_norm v 0
  have hy : |d*y 1| ≤ ‖v‖ := norm_le_pi_norm v 1
  rw [abs_mul,abs_of_pos (by linarith : 0 < d)] at hy
  have h₁ : |y 1| ≤ 2*‖v‖ := by nlinarith only [hy,mul_le_mul_of_nonneg_right hd.le (abs_nonneg (y 1))]
  have hh : |s*y 1| ≤ 2*‖v‖ := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans h₁
  have hp := norm_sub_le (y 0+s*y 1) (s*y 1)
  simp only [Real.norm_eq_abs] at hp
  rw [add_sub_cancel_right] at hp
  have hn : ‖y‖ ≤ 3*‖v‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i; fin_cases i
    · change |y 0| ≤ _; linarith only [hp,h₀,hh]
    · change |y 1| ≤ _; linarith only [h₁,norm_nonneg v]
  calc ellipticRadius y ≤ 2*‖y‖ := ellipticRadius_le_twice_sup y
       _ ≤ 6*ellipticRadius v := by linarith only [hn,norm_le_ellipticRadius v]

theorem elliptic_restore_chart (x : Fin 2 → ℝ) (s : ℝ) {d : ℝ} (hd : d ≠ 0) :
    vertexFrameChart x ![1,0] (ellipticNormalVertical s d) ∘ vertexFrameChart 0 ![1,0] ![s,d] =
      fun z ↦ realSlice x+z := by
  have hdc : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  funext z
  have he : vertexFrameChart 0 ![1,0] ![s,d] z = ![z 0+(s:ℂ)*z 1,(d:ℂ)*z 1] := by
    ext1 i; fin_cases i <;> simp [vertexFrameChart,realSlice,smul_eq_mul] <;> ring
  rw [Function.comp_apply,he]
  ext1 i; fin_cases i <;> simp [vertexFrameChart,ellipticNormalVertical,realSlice,smul_eq_mul] <;>
    field_simp [hdc] <;> ring

theorem elliptic_frame_raw_direction (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (s d : ℝ) (y : Fin 2 → ℝ) (k : ℕ) :
    directionalCoeff (vertexFrameSeries p ![1,0] ![s,d]) (realSlice y) k =
      directionalCoeff p (realSlice (ellipticNormalFromRaw s d y)) k := by
  have he : vertexFrameLinear ![1,0] ![s,d] (realSlice y) = realSlice (ellipticNormalFromRaw s d y) := by
    ext1 i; fin_cases i <;> simp [vertexFrameLinear,ellipticNormalFromRaw,realSlice,smul_eq_mul] <;> ring
  change (p k (fun _ ↦ vertexFrameLinear ![1,0] ![s,d] (realSlice y))).re=_
  rw [he]; rfl

theorem elliptic_directional_on_double (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (k : ℕ) {W : ℝ} (H : ∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff p (realSlice y) k| ≤ W)
    (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 2) : |directionalCoeff p (realSlice v) k| ≤ 2^k*W := by
  let u := (1/2:ℝ) • v
  have hu : ‖u‖ ≤ 1 := by dsimp only [u]; rw [norm_smul]; norm_num; linarith only [hv]
  have he : realSlice v = ((2:ℝ):ℂ) • realSlice u := by ext1 i; simp [realSlice,u,smul_eq_mul] <;> ring
  rw [he,directionalCoeff_smul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)]
  exact (mul_le_mul_of_nonneg_right (H u hu) (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq (mul_comm ..)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
