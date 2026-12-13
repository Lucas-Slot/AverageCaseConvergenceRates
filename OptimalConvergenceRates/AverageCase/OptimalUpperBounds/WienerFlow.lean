import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerHomotopyBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProtectedODE

/-! A whole unit of the reverse deformation in the space of absolutely
summable bidisk series. The terminal series give a holomorphic spatial map. -/

noncomputable section

open Set Metric
open scoped NNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wienerLiftField_bound (U V : BidiskWiener →L[ℝ] BidiskWiener) {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) (H : WienerPair) (tail : BidiskWiener)
    (S : ℝ → BidiskWiener → BidiskWiener)
    (hS : WienerLiftEstimates S C H tail) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (X : WienerFlowState)
    (hX : ‖X.1‖ ≤ 1/256) (hZ : ‖X.2‖ ≤ 1) : ‖wienerLiftField U V C S t X‖ ≤ 2*C*‖tail‖ := by
  let F := S t X.1
  have hh : ‖F‖ ≤ 2*‖tail‖ := (hS ht ht hX hX).1
  have hb (J : BidiskWiener →L[ℝ] BidiskWiener) (hJ : ‖J‖ ≤ C) :
      ‖wienerSubst (J F) X.2‖ ≤ 2*C*‖tail‖ :=
    (wienerSubst_norm _ hZ).trans ((J.le_opNorm _).trans ((mul_le_mul hJ hh (norm_nonneg _) hC.le).trans_eq (by ring)))
  refine max_le ?_ (max_le (hb U hU) (hb V hV))
  change ‖C • F‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg hC.le]
  exact (mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by ring)

theorem wienerLiftField_difference (U V : BidiskWiener →L[ℝ] BidiskWiener) {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) (H : WienerPair) (tail : BidiskWiener)
    (S : ℝ → BidiskWiener → BidiskWiener)
    (hS : WienerLiftEstimates S C H tail) {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (X Y : WienerFlowState) (hX : ‖X.1‖ ≤ 1/256) (hY : ‖Y.1‖ ≤ 1/256)
    (hZ : ‖X.2‖ ≤ 3/4) (hW : ‖Y.2‖ ≤ 3/4) :
    let K := C*(4*(2*C)*‖tail‖)*(C⁻¹*4+‖H‖)+16*C*‖tail‖
    ‖wienerLiftField U V C S t X-wienerLiftField U V C S s Y‖ ≤
      K*max |t-s| ‖X-Y‖ := by
  intro K
  let b := max |t-s| ‖X-Y‖
  let J := 4*(2*C)*‖tail‖
  let D := J*(C⁻¹*4+‖H‖)
  let F := S t X.1
  let G := S s Y.1
  have hb : 0 ≤ b := (abs_nonneg _).trans (le_max_left ..)
  have hxy : ‖X.1-Y.1‖ ≤ b := (le_max_left .. : ‖X.1-Y.1‖ ≤ ‖X-Y‖).trans (le_max_right ..)
  have hzw : ‖X.2-Y.2‖ ≤ b := (le_max_right .. : ‖X.2-Y.2‖ ≤ ‖X-Y‖).trans (le_max_right ..)
  have hj : 0 ≤ J := by dsimp [J]; positivity
  have hF := (hS ht hs hX hY).2
  have hG := (hS hs hs hY hY).1
  have hd : ‖F-G‖ ≤ D*b := by
    apply hF.trans
    have hh := add_le_add (mul_le_mul_of_nonneg_left hxy (show 0 ≤ C⁻¹*4 by positivity))
      (mul_le_mul_of_nonneg_right (le_max_left |t-s| ‖X-Y‖) (norm_nonneg H))
    calc _ ≤ J*(C⁻¹*4*b+b*‖H‖) := mul_le_mul_of_nonneg_left hh hj
         _ = _ := by dsimp [D]; ring
  have hbase : C*(D*b) ≤ K*b := by
    dsimp [K,D,J]
    nlinarith [mul_nonneg (mul_nonneg hC.le (norm_nonneg tail)) hb]
  have hZ' := hZ.trans (by norm_num : (3/4:ℝ) ≤ 1)
  have hW' := hW.trans (by norm_num : (3/4:ℝ) ≤ 1)
  have hsub (T : BidiskWiener →L[ℝ] BidiskWiener) (hT : ‖T‖ ≤ C) :
      ‖wienerSubst (T F) X.2-wienerSubst (T G) Y.2‖ ≤ K*b := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (wienerSubst (T G) X.2) _).trans
    have h₁ : ‖wienerSubst (T F) X.2-wienerSubst (T G) X.2‖ ≤ C*(D*b) := by
      change ‖wienerSubstMap X.2 hZ' (T F)-wienerSubstMap X.2 hZ' (T G)‖ ≤ _
      rw [← map_sub,← map_sub]
      exact (wienerSubst_norm _ hZ').trans ((T.le_opNorm _).trans (mul_le_mul hT hd (norm_nonneg _) hC.le))
    have h₂ : ‖wienerSubst (T G) X.2-wienerSubst (T G) Y.2‖ ≤ (8*b)*(C*(2*‖tail‖)) := by
      apply (wienerSubst_lipschitz (q := (3/4:ℝ)) (by norm_num) (by norm_num) hZ hW _).trans
      apply mul_le_mul _ ((T.le_opNorm _).trans (mul_le_mul hT hG (norm_nonneg _) hC.le)) (norm_nonneg _) (by positivity)
      rw [div_le_iff₀ (by norm_num)]
      linarith only [hzw]
    exact (add_le_add h₁ h₂).trans_eq (by dsimp [K,D,J]; ring)
  refine max_le ?_ (max_le (hsub U hU) (hsub V hV))
  change ‖C • F-C • G‖ ≤ K*b
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hC.le]
  exact (mul_le_mul_of_nonneg_left hd hC.le).trans hbase

theorem wiener_lift_flow (U V : BidiskWiener →L[ℝ] BidiskWiener) {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) (H : WienerPair) (tail : BidiskWiener)
    (S : ℝ → BidiskWiener → BidiskWiener)
    (hS : WienerLiftEstimates S C H tail) (hb : 2*C*‖tail‖ ≤ 1/256) (Z : WienerPair) (hZ : ‖Z‖ ≤ 1/2) :
    ∃ γ : ℝ → WienerFlowState, γ 0=(0,Z) ∧ ∀ t ∈ Icc (0:ℝ) 1,
      ‖(γ t).1‖ ≤ (2*C*‖tail‖)*t ∧ ‖(γ t).2-Z‖ ≤ (2*C*‖tail‖)*t ∧
      HasDerivWithinAt γ (wienerLiftField U V C S t (γ t)) (Icc 0 1) t := by
  let a : NNReal := 1/256
  let L : NNReal := ⟨2*C*‖tail‖,by positivity⟩
  let K : NNReal := ⟨C*(4*(2*C)*‖tail‖)*(C⁻¹*4+‖H‖)+16*C*‖tail‖,by positivity⟩
  let X₀ : WienerFlowState := (0,Z)
  have hK : (K : ℝ) = C*(4*(2*C)*‖tail‖)*(C⁻¹*4+‖H‖)+16*C*‖tail‖ := rfl
  have hL : (L : ℝ) = 2*C*‖tail‖ := rfl
  let f := wienerLiftField U V C S
  have hbox (X : WienerFlowState) (hx : X ∈ closedBall X₀ a) : ‖X.1‖ ≤ 1/256 ∧ ‖X.2‖ ≤ 3/4 := by
    have hh := mem_closedBall_iff_norm.mp hx
    have h₁ : ‖X.1-0‖ ≤ (a:ℝ) := (le_max_left .. : ‖X.1-0‖ ≤ ‖X-X₀‖).trans hh
    have h₂ : ‖X.2-Z‖ ≤ (a:ℝ) := (le_max_right .. : ‖X.2-Z‖ ≤ ‖X-X₀‖).trans hh
    have h₃ := norm_add_le (X.2-Z) Z
    rw [sub_add_cancel] at h₃
    norm_num [a] at h₁ h₂
    exact ⟨h₁,by linarith⟩
  obtain ⟨γ,hstart,hγ⟩ := protected_unit_flow (E := WienerFlowState) f X₀ (a := a) (L := L) (K := K) (by exact_mod_cast hb)
    (fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun X hx Y hy ↦ by
      simpa only [hK,f,dist_eq_norm,sub_self,abs_zero,max_eq_right (norm_nonneg _)] using
        wienerLiftField_difference U V hC hU hV H tail S hS ht ht X Y (hbox _ hx).1 (hbox _ hy).1 (hbox _ hx).2 (hbox _ hy).2)
    (fun X hX ↦ LipschitzOnWith.continuousOn (K := K) (LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ by
      simpa only [hK,f,dist_eq_norm,sub_self,norm_zero,max_eq_left (abs_nonneg (t-s)),Real.norm_eq_abs] using
        wienerLiftField_difference U V hC hU hV H tail S hS ht hs X X (hbox _ hX).1 (hbox _ hX).1 (hbox _ hX).2 (hbox _ hX).2))
    (fun t ht X hX ↦ wienerLiftField_bound U V hC hU hV H tail S hS ht X (hbox _ hX).1 ((hbox _ hX).2.trans (by norm_num)))
  refine ⟨γ,hstart,fun t ht ↦ ?_⟩
  obtain ⟨_,hder,hn⟩ := hγ t ht
  have h₁ : ‖(γ t).1-0‖ ≤ (L:ℝ)*t := (le_max_left .. : ‖(γ t).1-0‖ ≤ ‖γ t-X₀‖).trans hn
  exact ⟨by simpa only [hL,sub_zero] using h₁,(le_max_right .. : ‖(γ t).2-Z‖ ≤ ‖γ t-X₀‖).trans hn,hder⟩

theorem reverseWienerField_bound (U V : BidiskWiener →L[ℝ] BidiskWiener) {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) (P H : WienerPair) (tail : BidiskWiener)
    (hPH : 8*C*(‖P‖+‖H‖) ≤ 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (X : WienerFlowState)
    (hX : ‖X.1‖ ≤ 1/256) (hZ : ‖X.2‖ ≤ 1) : ‖reverseWienerField U V C P H tail t X‖ ≤ 2*C*‖tail‖ := by

  exact wienerLiftField_bound U V hC hU hV H tail (dividedTail U V C P H tail)
    (by intro t s ht hs D E hD hE; exact dividedTail_estimates U V hC hU hV P H tail hPH ht hs hD hE) ht X hX hZ

theorem reverseWienerField_difference (U V : BidiskWiener →L[ℝ] BidiskWiener) {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) (P H : WienerPair) (tail : BidiskWiener)
    (hPH : 8*C*(‖P‖+‖H‖) ≤ 1) {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (X Y : WienerFlowState) (hX : ‖X.1‖ ≤ 1/256) (hY : ‖Y.1‖ ≤ 1/256)
    (hZ : ‖X.2‖ ≤ 3/4) (hW : ‖Y.2‖ ≤ 3/4) :
    let K := C*(4*(2*C)*‖tail‖)*(C⁻¹*4+‖H‖)+16*C*‖tail‖
    ‖reverseWienerField U V C P H tail t X-reverseWienerField U V C P H tail s Y‖ ≤
      K*max |t-s| ‖X-Y‖ := by

  exact wienerLiftField_difference U V hC hU hV H tail (dividedTail U V C P H tail)
    (by intro t s ht hs D E hD hE; exact dividedTail_estimates U V hC hU hV P H tail hPH ht hs hD hE) ht hs X Y hX hY hZ hW

theorem reverse_wiener_flow (U V : BidiskWiener →L[ℝ] BidiskWiener) {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) (P H : WienerPair) (tail : BidiskWiener)
    (hPH : 8*C*(‖P‖+‖H‖) ≤ 1) (hb : 2*C*‖tail‖ ≤ 1/256) (Z : WienerPair) (hZ : ‖Z‖ ≤ 1/2) :
    ∃ γ : ℝ → WienerFlowState, γ 0=(0,Z) ∧ ∀ t ∈ Icc (0:ℝ) 1,
      ‖(γ t).1‖ ≤ (2*C*‖tail‖)*t ∧ ‖(γ t).2-Z‖ ≤ (2*C*‖tail‖)*t ∧
      HasDerivWithinAt γ (reverseWienerField U V C P H tail t (γ t)) (Icc 0 1) t := by

  exact wiener_lift_flow U V hC hU hV H tail (dividedTail U V C P H tail)
    (by intro t s ht hs D E hD hE; exact dividedTail_estimates U V hC hU hV P H tail hPH ht hs hD hE) hb Z hZ

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
