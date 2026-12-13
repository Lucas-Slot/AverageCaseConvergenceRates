import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinPerturbation

/-! Division of the perturbed quartic gradient with simultaneous control
of both normal velocities and of the low polynomial in the thin disks. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure ThinInverseBounds (r t : DiskCompression) (C : ℝ)
    (U V : BidiskWiener →L[ℝ] BidiskWiener) : Prop where
  x : ∀ F, ‖U F‖ ≤ C*thinSize r t F
  y : ∀ F, ‖V F‖ ≤ C*thinSize r t F
  horizontal : ∀ F, ‖wienerThin true r (V F)‖ ≤ C*(r:ℝ)*thinSize r t F
  vertical : ∀ F, ‖wienerThin false t (U F)‖ ≤ C*(t:ℝ)*thinSize r t F

theorem thinSize_low (r t : DiskCompression) (F : BidiskWiener) :
    thinSize r t (wienerLow F) ≤ thinSize r t F := by
  have H (X : BidiskWiener) : ‖wienerLow X‖ ≤ ‖X‖ :=
    (wienerLow.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) wienerLow_norm)
  unfold thinSize
  rw [wienerThin_low,wienerThin_low]
  exact add_le_add (add_le_add (H _) (mul_le_mul_of_nonneg_left (H _) (by positivity)))
    (mul_le_mul_of_nonneg_left (H _) (by positivity))

theorem ThinInverseBounds.resolvent {r t : DiskCompression} (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) {U V} (h : ThinInverseBounds r t C U V)
    {e : WienerPair} (he : ThinGradientBound r t e ε) (hs : 5*C*ε ≤ 1/2) :
    let D := wienerGradientChange U V e
    (1+D)*neumannResolvent D=1 ∧ neumannResolvent D*(1+D)=1 ∧
      ∀ F, thinSize r t (neumannResolvent D F) ≤ 2*thinSize r t F := by
  apply thin_resolvent r t hr ht
  intro F
  exact (thin_gradient_change r t hr ht U V hC hε e he F (h.x F) (h.y F) (h.horizontal F) (h.vertical F)).trans
    (mul_le_mul_of_nonneg_right hs ((norm_nonneg _).trans (thinSize_controls r t hr ht F).1))

theorem thin_perturbed_division {r t : DiskCompression} (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) {U V} (h : ThinInverseBounds r t C U V)
    (g e : WienerPair) (he : ThinGradientBound r t e ε) (hs : 5*C*ε ≤ 1/2)
    (hdiv : ∀ F, wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F=F) :
    let J := neumannResolvent (wienerGradientChange U V e)
    ThinInverseBounds r t (2*C) (U.comp J) (V.comp J) ∧ ∀ F,
      wienerMul (g.1+e.1) (U (J F))+wienerMul (g.2+e.2) (V (J F))+wienerLow (J F)=F ∧
      thinSize r t (wienerLow (J F)) ≤ 2*thinSize r t F := by
  intro J
  obtain ⟨hi,_,hb⟩ := h.resolvent hr ht hC hε he hs
  have H (k : ℝ) (hk : 0 ≤ k) (F : BidiskWiener) : k*thinSize r t (J F) ≤ 2*k*thinSize r t F :=
    (mul_le_mul_of_nonneg_left (hb F) hk).trans_eq (by ring)
  refine ⟨⟨fun F ↦ (h.x _).trans (H _ hC F),fun F ↦ (h.y _).trans (H _ hC F),
    fun F ↦ ((h.horizontal _).trans (H _ (mul_nonneg hC hr.le) F)).trans_eq (by ring),
    fun F ↦ ((h.vertical _).trans (H _ (mul_nonneg hC ht.le) F)).trans_eq (by ring)⟩,?_⟩
  intro F
  refine ⟨?_,(thinSize_low r t _).trans (hb F)⟩
  have hh := congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L F) hi
  change J F+(wienerMul e.1 (U (J F))+wienerMul e.2 (V (J F)))=F at hh
  simp only [map_add,ContinuousLinearMap.add_apply]
  calc _ = (wienerMul g.1 (U (J F))+wienerMul g.2 (V (J F))+wienerLow (J F))+
      (wienerMul e.1 (U (J F))+wienerMul e.2 (V (J F))) := by abel
       _ = F := by rw [hdiv]; exact hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
