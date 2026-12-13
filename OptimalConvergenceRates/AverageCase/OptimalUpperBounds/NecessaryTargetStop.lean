import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FiveBlockTargetStop
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealBinaryAmplitude
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFactorRescaling

/-! On failure of a uniform local square certificate the planar Taylor
blocks through degree five are controlled by the fourth block and the
sixth-order remainder. The squared factor bound uses the original
complex amplitude. -/

noncomputable section
open Set Metric Complex Finset
open scoped Topology ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem planar_jet_maximum (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) :
    ∃ (k : Fin 6) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 ∧ ∀ (i : Fin 6) (u : Fin 2 → ℝ), ‖u‖ ≤ 1 →
      |directionalCoeff p (realSlice u) i| ≤ |directionalCoeff p (realSlice v) k| := by
  let V := closedBall (0 : Fin 2 → ℝ) 1
  have hc (i : Fin 6) : Continuous (fun x : Fin 2 → ℝ ↦ |directionalCoeff p (realSlice x) i|) := by
    exact (Complex.continuous_re.comp ((p i).cont.comp (by
      change Continuous (fun x : Fin 2 → ℝ ↦ fun _ : Fin i.val ↦ realSliceMap 2 x)
      fun_prop))).abs
  have H (i : Fin 6) := (isCompact_closedBall (0 : Fin 2 → ℝ) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩ (hc i).continuousOn
  choose v hv hmax using H
  let F (i : Fin 6) := |directionalCoeff p (realSlice (v i)) i|
  obtain ⟨i,_,hi⟩ := (Set.toFinite (Set.univ : Set (Fin 6))).isCompact.exists_isMaxOn
    Set.univ_nonempty (continuous_of_discreteTopology (f := F)).continuousOn
  exact ⟨i,v i,mem_closedBall_zero_iff.mp (hv i),fun j u hu ↦
    (hmax j (mem_closedBall_zero_iff.mpr hu)).trans (hi (Set.mem_univ j))⟩

theorem necessary_target_stop :
    ∃ R B A : ℝ, 0 < R ∧ 0 < B ∧ 0 < A ∧ ∀ {N D : ℝ}, 0 ≤ D →
      ∀ (f : (Fin 2 → ℂ) → ℂ) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ),
        StoppingFamily 2 f 1 N → HasFPowerSeriesAt f p 0 →
        (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 4| ≤ D) →
        (∀ z : Fin 2 → ℂ, ‖z‖ ≤ 1 → ‖f z-∑ i ∈ range 6, p i (fun _ ↦ z)‖ ≤ D) →
          (∀ (i : Fin 6) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) i| ≤ D*A) ∨
            ∃ m ≤ 3, LocalSquareFactors f R 0 (N*B) m := by
  obtain ⟨R,B,ε,hR,hB,hε,H⟩ := uniform_planar_five_block_test (K := 9001) (by norm_num)
  let A := max 1 ε⁻¹
  have hA : 1 ≤ A := le_max_left ..
  refine ⟨R,B,A,hR,hB,zero_lt_one.trans_le hA,?_⟩
  intro N D hD f p hF hp hfour htail
  obtain ⟨k,v,hv,hmax⟩ := planar_jet_maximum p
  let M := |directionalCoeff p (realSlice v) k|
  by_cases hsmall : M ≤ D*A
  · exact Or.inl (fun i u hu ↦ (hmax i u hu).trans hsmall)
  have hlarge := lt_of_not_ge hsmall
  have hDM : D < M := (le_mul_of_one_le_right hD hA).trans_lt hlarge
  have hM : 0 < M := hD.trans_lt hDM
  have hεM : D/M ≤ ε := by
    apply (div_le_iff₀ hM).mpr
    have hh : D/ε ≤ M := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (le_max_right ..) hD).trans hlarge.le
    linarith only [(div_le_iff₀ hε).mp hh]
  have hN : M ≤ N := by
    have hh := (directional_taylor_control hp (R := 1) (by norm_num) hF.analytic.differentiableOn hF.bound
      (realSlice v)).1 k
    simp only [NNReal.coe_one,one_pow,mul_one,div_one] at hh
    exact (Complex.abs_re_le_norm _).trans (hh.trans (mul_le_of_le_one_right
      (by have h := hF.bound 0 (mem_closedBall_self (by norm_num)); norm_num at h; exact (norm_nonneg _).trans h)
      (pow_le_one₀ (norm_nonneg _) ((norm_realSlice_le v).trans hv))))
  have hre : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), (f (realSlice x)).im=0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) (by norm_num : (0 : ℝ) < 1)] with x hx
    exact (Complex.nonneg_iff.mp (hF.nonnegative x (mem_ball_zero_iff.mp hx).le)).2.symm
  have hamp (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ 9001*M := by
    have hbound (i : ℕ) (hi : i ∈ range 6) : ‖p i (fun _ ↦ z)‖ ≤ 1500*M := by
      have hi' := mem_range.mp hi
      have hh := real_binary_block_bound hp hre hM.le (hmax ⟨i,hi'⟩) z hz
      have h₁ : ((i+1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show i+1 ≤ 6 by omega)
      have h₂ : (3 : ℝ)^i ≤ 243 := by
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : i ≤ 5)).trans_eq (by norm_num)
      exact hh.trans ((mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ hM.le) (by positivity)
        (by norm_num)).trans (by linarith))
    have ht := norm_add_le (f z-∑ i ∈ range 6, p i (fun _ ↦ z)) (∑ i ∈ range 6, p i (fun _ ↦ z))
    rw [sub_add_cancel] at ht
    have hs := (norm_sum_le ..).trans (sum_le_sum hbound)
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at hs
    linarith only [ht,htail z hz,hs,hDM]
  let g := ((M⁻¹ : ℝ) : ℂ) • f
  let q := ((M⁻¹ : ℝ) : ℂ) • p
  have hg : StoppingFamily 2 g 1 9001 := by
    refine ⟨hF.analytic.const_smul,?_,?_⟩
    · intro z hz
      change ‖((M⁻¹ : ℝ) : ℂ)*f z‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
      simpa [hM.ne',mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_left (hamp z (mem_closedBall_zero_iff.mp hz)) (inv_nonneg.mpr hM.le)
    · intro x hx
      exact mul_nonneg (by exact_mod_cast inv_nonneg.mpr hM.le) (hF.nonnegative x hx)
  have hq : HasFPowerSeriesAt g q 0 := hp.const_smul
  have hcoeff (u : Fin 2 → ℝ) (i : ℕ) :
      |directionalCoeff q (realSlice u) i| = |directionalCoeff p (realSlice u) i| /M := by
    simp [q,directionalCoeff,Complex.mul_re,abs_mul,abs_of_pos hM,div_eq_mul_inv,mul_comm]
    exact Or.inl (by field_simp)
  have hk : k.val ≠ 4 := by
    intro he
    have hh : M ≤ D := by simpa only [M,he] using hfour v hv
    exact hDM.not_ge hh
  obtain ⟨m,hm,hu⟩ := H g q hg hq (fun u hu ↦ by
    rw [hcoeff]
    exact (div_le_div_of_nonneg_right (hfour u hu) hM.le).trans hεM)
    ⟨v,k,hv,by omega,by rw [hcoeff]; exact (div_self hM.ne').ge⟩
  have hs := LocalSquareFactors.rescale_amplitude (a := 1) (f := f) zero_lt_one hM.le hu (by
    intro x _
    simp [g,smul_eq_mul,←mul_assoc,hM.ne'])
  exact Or.inr ⟨m,hm,(by simpa only [one_mul,mul_zero] using hs : LocalSquareFactors f R 0 (M*B) m).mono
    le_rfl (mul_le_mul_of_nonneg_right hN hB.le)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
