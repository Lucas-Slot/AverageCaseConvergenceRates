import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinWienerFlow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerNormalForm

/-! Terminal quartic and coordinate map for the shallow-direction normal
form, with a bound on the quartic throughout both compressed disks. -/

noncomputable section
open Set Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem thin_normal_form {r d : DiskCompression} (hr : 0 < (r:ℝ)) (hd : 0 < (d:ℝ))
    {C ε η : ℝ} (hC : 0 < C) (hη : 0 ≤ η) {U V} (h : ThinInverseBounds r d C U V)
    {g P H : WienerPair} {tail : BidiskWiener} (hP : ThinGradientBound r d P ε) (hH : ThinGradientBound r d H η)
    (hs : 16*C*(ε+η) ≤ 1) (hb : 2*C*thinSize r d tail ≤ 1/256)
    (hbase : ∀ F, wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F=F)
    {f : ℂ × ℂ → ℂ} (hf : HasWienerGradient f (g+P)) (htail : HasWienerGradient (wienerEval tail) H) :
    ∃ D : BidiskWiener, ∃ Y : WienerPair, thinSize r d D ≤ 2*thinSize r d tail ∧
      ‖Y-(1/2:ℝ) • bidiskVariables‖ ≤ 2*C*thinSize r d tail ∧
      ∀ z : ℂ × ℂ, ∀ hz : ‖z‖ ≤ 1,
        f (pairCharacter z hz Y)+wienerQuarticValue D (pairCharacter z hz Y)=
        f ((1/2:ℝ) • z)+wienerEval tail ((1/2:ℝ) • z) := by
  let Z := (1/2:ℝ) • bidiskVariables
  have hZ : ‖Z‖ ≤ 1/2 := by simp [Z,norm_smul,bidiskVariables_norm]
  obtain ⟨γ,h₀,hγ⟩ := thin_reverse_flow hr hd hC hη h hP hH hs tail hb Z hZ
  let D := C⁻¹ • (γ 1).1
  let Y := (γ 1).2
  have h₁ := hγ 1 (by norm_num)
  rw [mul_one] at h₁
  refine ⟨D,Y,?_,h₁.2.1,fun z hz ↦ ?_⟩
  · rw [← thinCoordinates_norm]
    change ‖thinCoordinates r d (C⁻¹ • (γ 1).1)‖ ≤ _
    rw [map_smul,norm_smul,thinCoordinates_norm,Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
    exact (mul_le_mul_of_nonneg_left h₁.1 (inv_nonneg.mpr hC.le)).trans_eq (by field_simp)
  · have hs' (t) (ht : t ∈ Icc (0:ℝ) 1) : thinSize r d (γ t).1 ≤ 1/256 ∧ ‖(γ t).2‖ < 1 := by
      obtain ⟨hD,hY,_⟩ := hγ t ht
      have hh := mul_le_of_le_one_right (show 0 ≤ 2*C*thinSize r d tail from
        mul_nonneg (by positivity) ((norm_nonneg _).trans (thinSize_controls r d hr hd _).1)) ht.2
      have hh' := norm_add_le ((γ t).2-Z) Z
      rw [sub_add_cancel] at hh'
      exact ⟨hD.trans (hh.trans hb),by linarith⟩
    have hh := wiener_flow_invariant_of_division (U := U) (V := V) (P := P) hC hf htail γ
      (fun t ht ↦ (thin_perturbed_division hr hd hC.le (by positivity : 0 ≤ 1/(10*C)) h g _
        (thin_gradient_along hr hd hC hη hP hH hs ht (hs' t ht).1) (by field_simp; linarith) hbase).2 tail |>.1)
      (fun t ht ↦ ⟨(hs' t ht).2,(hγ t ht).2.2⟩) hz
    dsimp only at hh
    simpa only [h₀,Z,map_smul,pairCharacter_variables,smul_zero,wienerQuarticValue,lp.coeFn_zero,
      Pi.zero_apply,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero,add_zero] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
