import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerConservation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerRealImage

/-! The terminal coordinate series and the small quartic drift of the
squarefree deformation, including the value identity on the closed bidisk. -/

noncomputable section
open Set Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wiener_lift_normal_form {U V : BidiskWiener →L[ℝ] BidiskWiener} {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) {g P H : WienerPair} {tail : BidiskWiener}
    (S : ℝ → BidiskWiener → BidiskWiener) (hS : WienerLiftEstimates S C H tail)
    (hdiv : ∀ t ∈ Icc (0:ℝ) 1, ∀ D : BidiskWiener, ‖D‖ ≤ 1/256 →
      let F := S t D
      let e := gradientAlong C P H t D
      wienerMul (g.1+e.1) (U F)+wienerMul (g.2+e.2) (V F)+wienerLow F=tail)
    (htail : 2*C*‖tail‖ ≤ 1/256)
    {f : ℂ × ℂ → ℂ} (hf : HasWienerGradient f (g+P)) (hH : HasWienerGradient (wienerEval tail) H) :
    ∃ D : BidiskWiener, ∃ Y : WienerPair, ‖D‖ ≤ 2*‖tail‖ ∧
      ‖Y-(1/2:ℝ) • bidiskVariables‖ ≤ 2*C*‖tail‖ ∧
      ∀ z : ℂ × ℂ, ∀ hz : ‖z‖ ≤ 1,
        f (pairCharacter z hz Y)+wienerQuarticValue D (pairCharacter z hz Y) =
        f ((1/2:ℝ) • z)+wienerEval tail ((1/2:ℝ) • z) := by
  let Z := (1/2:ℝ) • bidiskVariables
  have hZ : ‖Z‖ ≤ 1/2 := by simp [Z,norm_smul,bidiskVariables_norm]
  obtain ⟨γ,h₀,hγ⟩ := wiener_lift_flow U V hC hU hV H tail S hS htail Z hZ
  let D := C⁻¹ • (γ 1).1
  let Y := (γ 1).2
  have h₁ := hγ 1 (by norm_num)
  rw [mul_one] at h₁
  refine ⟨D,Y,?_,h₁.2.1,fun z hz ↦ ?_⟩
  · dsimp [D]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
    exact (mul_le_mul_of_nonneg_left h₁.1 (inv_nonneg.mpr hC.le)).trans_eq (by field_simp)
  · have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖(γ t).1‖ ≤ 1/256 ∧ ‖(γ t).2‖ < 1 ∧
        HasDerivWithinAt γ (wienerLiftField U V C S t (γ t)) (Icc 0 1) t := by
      obtain ⟨hD,hY,hd⟩ := hγ t ht
      have hh := mul_le_of_le_one_right (show 0 ≤ 2*C*‖tail‖ by positivity) ht.2
      have hh' := norm_add_le ((γ t).2-Z) Z
      rw [sub_add_cancel] at hh'
      exact ⟨hD.trans (hh.trans htail),by linarith,hd⟩
    have hh := wiener_lift_invariant (U := U) (V := V) (P := P) hC S hf hH γ
      (fun t ht ↦ hdiv t ht _ (hb t ht).1) (fun t ht ↦ (hb t ht).2) hz
    dsimp only at hh
    simpa only [h₀,Z,map_smul,pairCharacter_variables,smul_zero,wienerQuarticValue,lp.coeFn_zero,
      Pi.zero_apply,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero,add_zero] using hh

theorem wiener_normal_form {U V : BidiskWiener →L[ℝ] BidiskWiener} {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) {g P H : WienerPair} {tail : BidiskWiener}
    (hbase : ∀ F, wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F=F)
    (hPH : 8*C*(‖P‖+‖H‖) ≤ 1) (htail : 2*C*‖tail‖ ≤ 1/256)
    {f : ℂ × ℂ → ℂ} (hf : HasWienerGradient f (g+P)) (hH : HasWienerGradient (wienerEval tail) H) :
    ∃ D : BidiskWiener, ∃ Y : WienerPair, ‖D‖ ≤ 2*‖tail‖ ∧
      ‖Y-(1/2:ℝ) • bidiskVariables‖ ≤ 2*C*‖tail‖ ∧
      ∀ z : ℂ × ℂ, ∀ hz : ‖z‖ ≤ 1,
        f (pairCharacter z hz Y)+wienerQuarticValue D (pairCharacter z hz Y) =
        f ((1/2:ℝ) • z)+wienerEval tail ((1/2:ℝ) • z) := by

  apply wiener_lift_normal_form hC hU hV (S := dividedTail U V C P H tail) _ _ htail hf hH
  · intro t s ht hs D E hD hE
    exact dividedTail_estimates U V hC hU hV P H tail hPH ht hs hD hE
  · intro t ht D hD
    exact wienerHomotopy_division U V hbase _ ((wienerGradientChange_norm U V hC.le hU hV _).trans
      (gradientAlong_small hC P H hPH ht hD)) tail

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
