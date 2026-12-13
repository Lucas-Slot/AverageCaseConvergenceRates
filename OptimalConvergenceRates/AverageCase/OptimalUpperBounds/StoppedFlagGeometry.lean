import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LiftedFrameJets

/-! Scale-weighted derivative and conditioning bounds at a physical flag. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def stopWeight {n : ℕ} (r a : ℝ) (i : Fin n) : ℝ :=
  if i.val < 2 then r else if i.val = 2 then a else 1

@[simp] theorem stopWeight_castSucc {n : ℕ} (r a : ℝ) (i : Fin n) :
    stopWeight r a i.castSucc = stopWeight r a i := rfl

theorem le_stopWeight {n : ℕ} {r a : ℝ} (hra : r ≤ a) (ha : a ≤ 1) (i : Fin n) :
    r ≤ stopWeight r a i := by
  unfold stopWeight
  split_ifs <;> first | exact le_rfl | exact hra | exact hra.trans ha

structure StoppedFlagAt {n : ℕ} (P : StoppingInput n) (x : Fin n → ℝ) (W : RealFrame n)
    (L A r a : ℝ) : Prop where
  center : ‖x‖ ≤ (P.L : ℝ)
  det : |W.toLinearMap.det| = 1
  forward : ∀ z, ‖W z‖ ≤ L*‖z‖
  backward : ∀ z, ‖W.symm z‖ ≤ L*‖z‖
  gradient : ∀ i, |frameJet P x W (firstAxis i)| ≤ A*r^3
  hessian : ∀ i j, |frameJet P x W (secondAxes i j)| ≤ A*stopWeight r a i*stopWeight r a j
  cubic : ∀ i j k, |frameJet P x W (thirdAxes i j k)| ≤ A*(stopWeight r a i+stopWeight r a j+stopWeight r a k)

theorem stopped_identity_flag {n : ℕ} (P : StoppingInput n) {J B r a : ℝ} (hJ : P.K ≤ J)
    (hB : 1 ≤ B) (hr : P.r ≤ r) (hra : r ≤ a) (ha : a ≤ 1) (hjet : HasStoppedJets P B) :
    StoppedFlagAt P 0 (LinearEquiv.refl ℝ _) 1 (64^3*(81*(4*B^4+2*J)+164*J)) r a := by
  let M := 81*(4*B^4+2*J)+164*J
  have hP := P.bound_nonneg
  have hJ' := hP.trans hJ
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 ≤ 64^3*M := by positivity
  have hw (i : Fin n) := le_stopWeight hra ha i
  have hr' := P.threshold_pos.le.trans hr
  have bound {k : ℕ} (hk : k ≤ 3) (v : Fin k → Fin n) :
      |frameJet P 0 (LinearEquiv.refl ℝ _) v| ≤ 64^3*M*r^(4-k) := by
    have H := stopped_real_tensors hk P hB hjet (x := 0)
      (by simp only [norm_zero]; positivity [P.threshold_pos]) (fun i ↦ Pi.single (v i) (1:ℝ))
      (fun i ↦ by simp [Pi.norm_single])
    apply H.trans
    have hM' : 81*(4*B^4+2*P.K)+164*P.K ≤ M := by dsimp [M]; linarith
    exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64) hk)
      hM' (by positivity) (by positivity)) (pow_le_pow_left₀ P.threshold_pos.le hr _)
      (pow_nonneg P.threshold_pos.le _) hA
  refine ⟨by simp,by simp,by simp,by simp,fun i ↦ bound (by decide : 1 ≤ 3) (firstAxis i),?_,?_⟩
  · intro i j
    apply (bound (by decide : 2 ≤ 3) (secondAxes i j)).trans
    change 64^3*M*r^2 ≤ _
    simpa only [sq,mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul (hw i) (hw j) hr' (hr'.trans (hw i))) hA
  · intro i j k
    apply (bound le_rfl (thirdAxes i j k)).trans
    simp only [show 4-3=1 by decide,pow_one]
    apply mul_le_mul_of_nonneg_left _ hA
    linarith [hw i,hw j,hw k]

theorem ReductionLink.protected_frame_bound {n k : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c) (hk : k ≤ 3)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ (T.L:ℝ)) (V : RealFrame (n+1)) {D : ℝ} (hD : 1 ≤ D)
    (hV : ∀ z, ‖V z‖ ≤ D*‖z‖) (i : Fin k → Fin (n+1)) (hB : 0 ≤ B) :
    |frameJet P (l.liftPoint x) V i| ≤ (64*D)^3*B*l.S^(4-k) := by
  have hD₀ : 0 < D := by linarith
  let v (j) := D⁻¹ • frameColumn V (i j)
  have hv (j) : ‖v j‖ ≤ 1 := by
    rw [show ‖v j‖ = _ from norm_smul _ _,Real.norm_of_nonneg (inv_nonneg.mpr hD₀.le)]
    have h : ‖frameColumn V (i j)‖ ≤ D := by simpa [frameColumn,Pi.norm_single] using hV (Pi.single (i j) 1)
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hD₀.le)).trans_eq (inv_mul_cancel₀ hD₀.ne')
  have H := l.protected_tensors hk (l.liftPoint_bounds hl hc hx).1 v hv
  have he (j) : frameColumn V (i j) = D • v j := by simp [v,smul_smul,hD₀.ne']
  rw [frameJet]
  simp_rw [he]
  rw [ContinuousMultilinearMap.map_smul_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,abs_mul,
    abs_of_nonneg (pow_nonneg hD₀.le _)]
  apply (mul_le_mul_of_nonneg_left H (pow_nonneg hD₀.le _)).trans
  have hS := P.threshold_pos.trans_le l.threshold_le
  calc _ = (64*D)^k*l.M*l.S^(4-k) := by ring
       _ ≤ (64*D)^3*B*l.S^(4-k) := by
         apply mul_le_mul_of_nonneg_right _ (pow_nonneg hS.le _)
         apply (mul_le_mul_of_nonneg_left hl.2.2 (by positivity)).trans
         exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 64*D) hk) hB

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
