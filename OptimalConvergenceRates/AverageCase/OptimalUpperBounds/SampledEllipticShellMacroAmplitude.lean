import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordTaylorTail

/-! # Uniform normalized amplitude of the actual parent on a truncated macro disk -/

noncomputable section
open Set Metric Complex Finset Filter
open scoped Topology ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_macro_amplitude (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {R B A : ℝ} (hR : 1≤R) (hL : R≤(P.L:ℝ)/2)
    (hB : 0≤B) (hA : 0≤A)
    (hlow : ∀ (i : Fin 5) (x : Fin 2 → ℝ), ‖x‖≤1 → |directionalCoeff p (realSlice x) i| ≤ B)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ A)
    (z : Fin 2 → ℂ) (hz : ‖z‖≤R) :
    ‖P.f z‖ ≤ (2025*B+1458*A*R+2*P.K/(P.L:ℝ)^2*R^2)*R^4 := by
  have hr := zero_lt_one.trans_le hR
  have hL₀ : 0<(P.L:ℝ) := P.radius_pos
  have hre : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), (P.f (realSlice x)).im=0 := by
    filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) hL₀] with x hx
    exact (Complex.nonneg_iff.mp (P.family.nonnegative x (mem_ball_zero_iff.mp hx).le)).2.symm
  let y := (↑(R⁻¹):ℂ) • z
  have hy : ‖y‖≤1 := by
    rw [show ‖y‖=R⁻¹*‖z‖ by simp [y,norm_smul,Real.norm_of_nonneg hr.le]]
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')
  have hyz : (R:ℂ) • y=z := by simp [y,smul_smul,hr.ne']
  have H (i : ℕ) (hi : i∈range 5) : ‖p i (fun _ ↦ z)‖ ≤ 405*B*R^4 := by
    have hh := (p i).map_smul_univ (fun _ ↦ (R:ℂ)) (fun _ ↦ y)
    simp only [hyz,prod_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
    rw [hh,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
    have hn := mem_range.mp hi
    have hb := real_binary_block_bound hp hre hB (hlow ⟨i,hn⟩) y hy
    have h₁ : ((i+1:ℕ):ℝ) ≤ 5 := by exact_mod_cast (show i+1≤5 by omega)
    have h₂ : (3:ℝ)^i ≤ 81 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) (by omega : i≤4)).trans_eq (by norm_num)
    have h₃ : R^i ≤ R^4 := pow_le_pow_right₀ hR (by omega)
    have hc := mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ hB) (by positivity) (by norm_num : (0:ℝ)≤5)
    exact (mul_le_mul h₃ (hb.trans hc) (norm_nonneg _) (pow_nonneg hr.le _)).trans_eq (by ring)
  have hsum : ‖∑ j ∈ range 5, p j (fun _ ↦ z)‖≤2025*B*R^4 := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum H).trans_eq
    simp <;> ring
  have ht := (elliptic_parent_quartic_error P hp hr hL hA h₅ hz).2
  exact ((norm_le_norm_sub_add (P.f z) (∑ j ∈ range 5, p j (fun _ ↦ z))).trans
    (add_le_add ht hsum)).trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
