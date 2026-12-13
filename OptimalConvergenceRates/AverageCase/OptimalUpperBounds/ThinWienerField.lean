import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinHomotopyBounds

/-! Uniform speed and Lipschitz bounds for the reverse flow in the
coordinates representing the thin-disk coefficient norm. -/

noncomputable section
open Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def thinReverseField (r t : DiskCompression) (U V : BidiskWiener →L[ℝ] BidiskWiener) (C : ℝ)
    (P H : WienerPair) (tail : BidiskWiener) (u : ℝ) (X : WienerFlowState) : WienerFlowState :=
  let I := thinCoordinates r t
  let F := dividedTail U V C P H tail u (I.symm X.1)
  (C • I F,wienerSubst (U F) X.2,wienerSubst (V F) X.2)

theorem thinCoordinates_symm_norm (r t : DiskCompression) (X : BidiskWiener) :
    thinSize r t ((thinCoordinates r t).symm X)=‖X‖ := by
  rw [← thinCoordinates_norm,ContinuousLinearEquiv.apply_symm_apply]

theorem thin_reverse_field_bound {r t : DiskCompression} (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    {C ε η : ℝ} (hC : 0 < C) (hη : 0 ≤ η) {U V} (h : ThinInverseBounds r t C U V)
    {P H : WienerPair} (hP : ThinGradientBound r t P ε) (hH : ThinGradientBound r t H η)
    (hs : 16*C*(ε+η) ≤ 1) (tail : BidiskWiener) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (X : WienerFlowState)
    (hX : ‖X.1‖ ≤ 1/256) (hZ : ‖X.2‖ ≤ 1) :
    ‖thinReverseField r t U V C P H tail u X‖ ≤ 2*C*thinSize r t tail := by
  let I := thinCoordinates r t
  let F := dividedTail U V C P H tail u (I.symm X.1)
  have hD : thinSize r t (I.symm X.1) ≤ 1/256 := (thinCoordinates_symm_norm ..).le.trans hX
  have hh : thinSize r t F ≤ 2*thinSize r t tail := (thin_divided_tail hr ht hC hη h hP hH hs tail hu hu hD hD).1
  have hb (J : BidiskWiener →L[ℝ] BidiskWiener) (hJ : ‖J F‖ ≤ C*thinSize r t F) :
      ‖wienerSubst (J F) X.2‖ ≤ 2*C*thinSize r t tail :=
    (wienerSubst_norm _ hZ).trans (hJ.trans ((mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by ring)))
  refine max_le ?_ (max_le (hb U (h.x _)) (hb V (h.y _)))
  change ‖C • I F‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg hC.le,thinCoordinates_norm]
  exact (mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by ring)

theorem thin_reverse_field_difference {r t : DiskCompression} (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    {C ε η : ℝ} (hC : 0 < C) (hη : 0 ≤ η) {U V} (h : ThinInverseBounds r t C U V)
    {P H : WienerPair} (hP : ThinGradientBound r t P ε) (hH : ThinGradientBound r t H η)
    (hs : 16*C*(ε+η) ≤ 1) (tail : BidiskWiener) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (X Y : WienerFlowState) (hX : ‖X.1‖ ≤ 1/256) (hY : ‖Y.1‖ ≤ 1/256)
    (hZ : ‖X.2‖ ≤ 3/4) (hW : ‖Y.2‖ ≤ 3/4) :
    let M := thinSize r t tail
    let K := C*(20*C*M)*(C⁻¹*8+η)+16*C*M
    ‖thinReverseField r t U V C P H tail u X-thinReverseField r t U V C P H tail v Y‖ ≤ K*max |u-v| ‖X-Y‖ := by
  intro M K
  let b := max |u-v| ‖X-Y‖
  let I := thinCoordinates r t
  let J := 20*C*M
  let D := J*(C⁻¹*8+η)
  let F := dividedTail U V C P H tail u (I.symm X.1)
  let G := dividedTail U V C P H tail v (I.symm Y.1)
  have hb : 0 ≤ b := (abs_nonneg _).trans (le_max_left ..)
  have hM : 0 ≤ M := (norm_nonneg _).trans (thinSize_controls r t hr ht _).1
  have hxy : ‖X.1-Y.1‖ ≤ b := (le_max_left .. : ‖X.1-Y.1‖ ≤ ‖X-Y‖).trans (le_max_right ..)
  have hzw : ‖X.2-Y.2‖ ≤ b := (le_max_right .. : ‖X.2-Y.2‖ ≤ ‖X-Y‖).trans (le_max_right ..)
  have hj : 0 ≤ J := by dsimp only [J]; positivity
  have hX' : thinSize r t (I.symm X.1) ≤ 1/256 := (thinCoordinates_symm_norm ..).le.trans hX
  have hY' : thinSize r t (I.symm Y.1) ≤ 1/256 := (thinCoordinates_symm_norm ..).le.trans hY
  have hh := (thin_divided_tail hr ht hC hη h hP hH hs tail hu hv hX' hY').2
  have hG := (thin_divided_tail hr ht hC hη h hP hH hs tail hv hv hY' hY').1
  have hx : thinSize r t (I.symm X.1-I.symm Y.1) ≤ b := by rw [← map_sub,thinCoordinates_symm_norm]; exact hxy
  have hd : thinSize r t (F-G) ≤ D*b := by
    apply hh.trans
    have H' := add_le_add (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ C⁻¹*8))
      (mul_le_mul_of_nonneg_right (le_max_left |u-v| ‖X-Y‖) hη)
    exact (mul_le_mul_of_nonneg_left H' hj).trans_eq (by dsimp only [D]; ring)
  have hbase : C*(D*b) ≤ K*b := by
    dsimp only [K,D,J]
    nlinarith only [mul_nonneg (mul_nonneg hC.le hM) hb]
  have hZ' := hZ.trans (by norm_num : (3/4:ℝ) ≤ 1)
  have hsub (T : BidiskWiener →L[ℝ] BidiskWiener) (hT : ∀ F, ‖T F‖ ≤ C*thinSize r t F) :
      ‖wienerSubst (T F) X.2-wienerSubst (T G) Y.2‖ ≤ K*b := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (wienerSubst (T G) X.2) _).trans
    have h₁ : ‖wienerSubst (T F) X.2-wienerSubst (T G) X.2‖ ≤ C*(D*b) := by
      change ‖wienerSubstMap X.2 hZ' (T F)-wienerSubstMap X.2 hZ' (T G)‖ ≤ _
      rw [← map_sub,← map_sub]
      exact (wienerSubst_norm _ hZ').trans ((hT _).trans (mul_le_mul_of_nonneg_left hd hC.le))
    have h₂ : ‖wienerSubst (T G) X.2-wienerSubst (T G) Y.2‖ ≤ (8*b)*(C*(2*M)) := by
      apply (wienerSubst_lipschitz (q := (3/4:ℝ)) (by norm_num) (by norm_num) hZ hW _).trans
      apply mul_le_mul _ ((hT _).trans (mul_le_mul_of_nonneg_left hG hC.le)) (norm_nonneg _) (by positivity)
      rw [div_le_iff₀ (by norm_num)]
      linarith only [hzw]
    exact (add_le_add h₁ h₂).trans_eq (by dsimp only [K,D,J]; ring)
  refine max_le ?_ (max_le (hsub U h.x) (hsub V h.y))
  change ‖C • I F-C • I G‖ ≤ _
  rw [← smul_sub,← map_sub,norm_smul,Real.norm_of_nonneg hC.le,thinCoordinates_norm]
  exact (mul_le_mul_of_nonneg_left hd hC.le).trans hbase

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
