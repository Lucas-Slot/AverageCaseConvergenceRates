import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTerminalImage
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTailRepair

/-! A bounded coordinate and contact pullback of a shifted Wiener
certificate on the fixed inner disk, with one additional real square. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wiener_contact_pullback (S T A : BidiskWiener) (Y : WienerPair) {ε h B δ : ℝ} {m : ℕ}
    (hA' : ‖A‖ ≤ 1) (hY : ‖Y-(1/2 : ℝ) • bidiskVariables‖ ≤ 1/256)
    (hh : 0 ≤ h) (hB : 0 ≤ B) (hδ : 0 < δ) (hb : ε+h*3 ≤ δ)
    (hv : ∀ z : ℂ × ℂ, ∀ hz : ‖z‖ ≤ 1, ‖Complex.exp (wienerEval A z)*
      wienerEval T (pairCharacter z hz Y)-wienerEval S ((1/2 : ℝ) • z)‖ ≤ ε)
    (H : LocalSquareFactors (fun z : Fin 2 → ℂ ↦ wienerEval T (z 0,z 1)) (1/8) h B m) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦ wienerEval S (z 0,z 1)) (1/16)
      (2*δ) (max (3*δ) (3*B)) (m+1) := by
  let P (z : Fin 2 → ℂ) := wienerEval T (z 0,z 1)
  let pair := (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).prod
    (ContinuousLinearMap.proj (1 : Fin 2))
  let w := (2 : ℂ) • pair
  let φ (z : Fin 2 → ℂ) : Fin 2 → ℂ := ![wienerEval Y.1 (w z),wienerEval Y.2 (w z)]
  let u (z : Fin 2 → ℂ) := Complex.exp (wienerEval A (w z)/2)
  let F (z : Fin 2 → ℂ) := wienerEval S (pair z)
  let e (z : Fin 2 → ℂ) := F z-u z^2*P (φ z)
  have hpair (z : Fin 2 → ℂ) : ‖pair z‖ ≤ ‖z‖ := max_le (norm_le_pi_norm z 0) (norm_le_pi_norm z 1)
  have hw (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/16) : ‖w z‖ < 1 := by
    change ‖(2 : ℂ) • pair z‖ < 1
    rw [norm_smul]; norm_num
    linarith only [(hpair z).trans hz]
  have hw₂ (z : Fin 2 → ℂ) : (1/2 : ℝ) • w z = pair z := by
    ext1 <;> simp [w,Complex.real_smul] <;> ring
  have heval (b : BidiskWiener) (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/16) :
      AnalyticAt ℂ (fun p ↦ wienerEval b (w p)) z :=
    (wienerEval_analytic b _ (mem_ball_zero_iff.mpr (hw z hz))).comp (w.analyticAt z)
  have hφ (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/16) :
      AnalyticAt ℂ φ z ∧ ‖φ z‖ ≤ 1/8 := by
    have hz' := (hw z hz).le
    have hy := (pairCharacter_norm hz' (Y-(1/2 : ℝ) • bidiskVariables)).trans hY
    rw [map_sub,map_smul,pairCharacter_variables,hw₂] at hy
    have hy' := norm_add_le (pairCharacter (w z) hz' Y - pair z) (pair z)
    rw [sub_add_cancel] at hy'
    have hbound : ‖pairCharacter (w z) hz' Y‖ ≤ 1/8 := by linarith only [hy',hy,(hpair z).trans hz]
    constructor
    · apply analyticAt_pi_iff.mpr
      intro i; fin_cases i
      · exact heval Y.1 z hz
      · exact heval Y.2 z hz
    · apply (pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (1/8 : ℝ))).mpr
      intro i; fin_cases i
      · exact (le_max_left ..).trans hbound
      · exact (le_max_right ..).trans hbound
  have hu₂ (z) : u z^2 = Complex.exp (wienerEval A (w z)) := by
    change Complex.exp (_/2)^2 = _
    rw [sq,← Complex.exp_add]; congr 1; ring
  have hu (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/16) : AnalyticAt ℂ u z ∧ ‖u z‖^2 ≤ 3 := by
    refine ⟨((heval A z hz).div_const).cexp,?_⟩
    rw [← norm_pow,hu₂,Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((wienerEval_norm _ (hw z hz).le).trans hA'))).trans
      Real.exp_one_lt_three.le
  have he (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/16) : AnalyticAt ℂ e z ∧ ‖e z‖ ≤ ε := by
    have hz' := (hw z hz).le
    have hPa : AnalyticAt ℂ P (φ z) := (wienerEval_analytic T _ (mem_ball_zero_iff.mpr
      ((hpair _).trans_lt ((hφ z hz).2.trans_lt (by norm_num))))).comp (pair.analyticAt _)
    have hFa : AnalyticAt ℂ F z := (wienerEval_analytic S _ (mem_ball_zero_iff.mpr
      ((hpair _).trans_lt (hz.trans_lt (by norm_num))))).comp (pair.analyticAt _)
    refine ⟨hFa.sub (((hu z hz).1.pow 2).mul (hPa.comp (hφ z hz).1)),?_⟩
    change ‖F z-u z^2*P (φ z)‖ ≤ _
    rw [norm_sub_rev,hu₂]
    have hPφ : P (φ z) = wienerEval T (pairCharacter (w z) hz' Y) := rfl
    rw [hPφ]
    change ‖Complex.exp (wienerEval A (w z))*_ - wienerEval S (pair z)‖ ≤ _
    simpa only [hw₂] using hv (w z) hz'
  have hcert := contact_tail_pullback (F := F) (δ := δ) hh hB (by norm_num : (0 : ℝ) ≤ 3) hδ hb H φ u e hφ hu he (by
      intro x hx
      let z := realSlice x
      have hwreal : w z = (((2*x 0 : ℝ) : ℂ),((2*x 1 : ℝ) : ℂ)) := by
        ext1 <;> simp [w,pair,z,realSlice]
      obtain ⟨p,hp⟩ := wienerEval_real Y.1 (2*x 0) (2*x 1)
      obtain ⟨q,hq⟩ := wienerEval_real Y.2 (2*x 0) (2*x 1)
      obtain ⟨v,hv'⟩ := wienerEval_real A (2*x 0) (2*x 1)
      have hp' : wienerEval Y.1 (w z) = p := by rw [hwreal]; exact hp
      have hq' : wienerEval Y.2 (w z) = q := by rw [hwreal]; exact hq
      have hr : φ z = realSlice ![p,q] := by ext i; fin_cases i <;> first | exact hp' | exact hq'
      have hureal : (u z).im = 0 := by
        change (Complex.exp (wienerEval A (w z)/2)).im = 0
        rw [hwreal,hv',show (v : ℂ)/2 = ((v/2 : ℝ) : ℂ) by push_cast; rfl,← ofReal_exp,ofReal_im]
      obtain ⟨c,hc⟩ := wienerEval_real S (x 0) (x 1)
      obtain ⟨c',hc'⟩ := wienerEval_real T p q
      change F z = (c : ℂ) at hc
      change P (realSlice ![p,q]) = (c' : ℂ) at hc'
      refine ⟨![p,q],hr,hureal,?_,?_⟩
      · change (e z).im = 0
        simp [e,hr,hc,hc',sub_im,mul_im,pow_two,hureal]
      · change F z = u z^2*P (realSlice ![p,q])+e z
        rw [← hr]; dsimp only [e]; ring)
  exact hcert

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
