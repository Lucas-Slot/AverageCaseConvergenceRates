import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedFlagGeometry

/-! Extend the two soft axes and the middle axis through one reduction.
The curvature scale controls every tensor involving the new last axis. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem StoppedFlagAt.lift {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B L A r a : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    (hB : 0 ≤ B) (hL : 1 ≤ L) (hA : 0 ≤ A) (hr : 0 < r) (hra : r ≤ a) (ha : a ≤ 1)
    (hscale : l.S ≤ stopWeight r a (Fin.last n)) {x : Fin n → ℝ} {W : RealFrame n}
    (H : StoppedFlagAt T x W L A r a) :
    let D := ((n:ℝ)+1)*(1+2/c)*L
    let A' := max ((splitFrameScale n)⁻¹^3*A) ((64*D)^3*B)
    StoppedFlagAt P (l.liftPoint x) (l.liftFrame x W) D A' r a := by
  intro D A'
  let V := l.liftFrame x W
  let y := l.liftPoint x
  let β := splitFrameScale n
  have hβ : 0 < β := by dsimp [β,splitFrameScale]; positivity
  have hβ₁ : β ≤ 1 := by dsimp [β,splitFrameScale]; apply (div_le_iff₀ (by positivity)).mpr; linarith [Nat.cast_nonneg n (α := ℝ)]
  have hγ : 1 ≤ β⁻¹ := (one_le_inv₀ hβ).mpr hβ₁
  have hD : 1 ≤ D := by
    have H₁ : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg n (α := ℝ)]
    have H₂ : 1 ≤ 1+2/c := by linarith [div_pos (by norm_num : (0:ℝ)<2) hc]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le H₁ H₂) hL
  have hframe (v) := extendedFlagFrame_bounds l.rotation W (fderiv ℝ (linkGraph l) x) hL
    (by positivity : 0 ≤ 2/c) (l.graph_norm_bound hl hc H.center) H.forward H.backward v
  have hV (z) : ‖V z‖ ≤ D*‖z‖ := (hframe z).1
  have hback (z) : ‖V.symm z‖ ≤ D*‖z‖ := (hframe z).2
  have hS := P.threshold_pos.trans_le l.threshold_le
  have hw (i : Fin (n+1)) : 0 ≤ stopWeight r a i := hr.le.trans (le_stopWeight hra ha i)
  have hcst : 0 ≤ (64*D)^3*B := by positivity
  have hA' : 0 ≤ A' := hcst.trans (le_max_right ..)
  have previous {k : ℕ} (hk : k ≤ 3) {p q w : ℝ} (hw : 0 ≤ w)
      (hp : β^k*p=q) (hq : |q| ≤ A*w) : |p| ≤ A'*w := by
    have he : p=β⁻¹^k*q := by rw [← hp,inv_pow,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hβ.ne'),one_mul]
    rw [he,abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hβ.le) _)]
    calc _ ≤ β⁻¹^k*(A*w) := mul_le_mul_of_nonneg_left hq (by positivity)
         _ = (β⁻¹^k*A)*w := by ring
         _ ≤ A'*w := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
           (pow_le_pow_right₀ hγ hk) hA).trans (le_max_left ..)) hw
  obtain ⟨hg,hgz,hh,hhz,ht⟩ := l.axis_jet_identities hl hc H.center W
  have ambient {k : ℕ} (hk : k ≤ 3) (v : Fin k → Fin (n+1)) :
      |frameJet P y V v| ≤ A'*l.S^(4-k) :=
    (l.protected_frame_bound hl hc hk H.center V hD hV v hB).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hS.le _))
  have liftCubic (i j k : Fin (n+1)) (h : i=Fin.last n ∨ j=Fin.last n ∨ k=Fin.last n) :
      |frameJet P y V (thirdAxes i j k)| ≤ A'*(stopWeight r a i+stopWeight r a j+stopWeight r a k) := by
    apply (ambient le_rfl (thirdAxes i j k)).trans
    simp only [show 4-3=1 by decide,pow_one]
    apply mul_le_mul_of_nonneg_left _ hA'
    rcases h with h | h | h <;> rw [← h] at hscale <;> linarith [hw i,hw j,hw k]
  refine ⟨(l.liftPoint_bounds hl hc H.center).2.trans (by linarith [P.L.coe_nonneg]),
    extendedFlagFrame_det _ _ _ H.det,hV,hback,?_,?_,?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hgz,abs_zero]; positivity
    · exact previous (k := 1) (by decide) (by positivity) (by simpa only [pow_one] using hg j) (H.gradient j)
  · intro i j
    refine Fin.lastCases ?_ (fun s ↦ ?_) i
    · refine Fin.lastCases ?_ (fun t ↦ ?_) j
      · apply (ambient (by decide : 2 ≤ 3) _).trans
        change A'*l.S^2 ≤ _
        rw [sq,mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hscale hscale hS.le (hw _)) hA'
      · rw [(hhz t).1,abs_zero]; exact mul_nonneg (mul_nonneg hA' (hw _)) (hw _)
    · refine Fin.lastCases ?_ (fun t ↦ ?_) j
      · rw [(hhz s).2,abs_zero]; exact mul_nonneg (mul_nonneg hA' (hw _)) (hw _)
      · simp only [stopWeight_castSucc,mul_assoc]
        exact previous (k := 2) (by decide) (mul_nonneg (hw s.castSucc) (hw t.castSucc))
          (hh s t) (by simpa only [mul_assoc] using H.hessian s t)
  · intro i j k
    refine Fin.lastCases (liftCubic _ _ _ (Or.inl rfl)) (fun s ↦ ?_) i
    refine Fin.lastCases (liftCubic _ _ _ (Or.inr (Or.inl rfl))) (fun t ↦ ?_) j
    refine Fin.lastCases (liftCubic _ _ _ (Or.inr (Or.inr rfl))) (fun u ↦ ?_) k
    exact previous (k := 3) le_rfl (add_nonneg (add_nonneg (hw s.castSucc) (hw t.castSucc)) (hw u.castSucc))
      (ht s t u) (H.cubic s t u)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
