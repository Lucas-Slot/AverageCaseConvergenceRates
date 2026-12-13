import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReductionPath

/-! Any improvement in the local certificate at a stopped residual pulls back
through the entire path at the same physical height. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def linkRadiusFraction (c : ℝ) (n : ℕ) := min 1 (c/(8*(splitInverseBound n+1)))

theorem linkRadiusFraction_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < linkRadiusFraction c n := by
  dsimp [linkRadiusFraction,splitInverseBound]
  positivity

theorem ReductionLink.lift {n m : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B δ h A : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    (hB : 0 ≤ B) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (H : LocalSquareFactors T.f (δ*T.r) h A m) :
    LocalSquareFactors P.f (linkRadiusFraction c n*δ*P.r) h (max (2*B) A) (m+1) := by
  have hr := P.threshold_pos
  have hD : 0 ≤ splitInverseBound n := by dsimp [splitInverseBound]; positivity
  have hρ := hc.trans_le hl.1
  have hS := P.threshold_pos.trans_le l.threshold_le
  have hSL : l.S ≤ 1 := by linarith [P.radius_le,l.scale_le]
  have h₁ : splitInverseBound n*linkRadiusFraction c n ≤ c/8 := by
    have H₁ := (le_div_iff₀ (by positivity : 0 < 8*(splitInverseBound n+1))).mp
      (min_le_right .. : linkRadiusFraction c n ≤ c/(8*(splitInverseBound n+1)))
    change linkRadiusFraction c n*(8*(splitInverseBound n+1)) ≤ c at H₁
    nlinarith [(linkRadiusFraction_pos hc n).le]
  have hd : splitInverseBound n*(linkRadiusFraction c n*δ*P.r) ≤ δ*((c/8)*P.r) := by
    calc _ = (splitInverseBound n*linkRadiusFraction c n)*(δ*P.r) := by ring
         _ ≤ (c/8)*(δ*P.r) := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hδ.le P.threshold_pos.le)
         _ = _ := by ring
  have h₂ : c/8*P.r < l.S*(l.ρ/4) := by
    calc _ < (l.ρ/4)*P.r := mul_lt_mul_of_pos_right (by linarith [hl.1] : c/8 < l.ρ/4) P.threshold_pos
         _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right l.threshold_le (by positivity)
  have h₃ := hd.trans_lt ((mul_le_of_le_one_left (by positivity) hδ₁).trans_lt h₂)
  rw [l.child_function] at H
  apply (lift_square_factors l.reduction hS (hd.trans _) (h₃.trans_le _) (h₃.trans_le _) H).mono le_rfl
  · apply max_le_max _ le_rfl
    by_cases h : 0 ≤ l.M
    · exact (mul_le_of_le_one_left (by linarith : 0 ≤ 2*l.M) (pow_le_one₀ hS.le hSL)).trans (by linarith [hl.2.2])
    · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hS.le 4) (by linarith)).trans (by linarith)
  · rw [l.child_threshold]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [hl.1] : c/8 ≤ l.ρ/4) hr.le) hδ.le
  · gcongr
    linarith
  · gcongr
    exact l.inner_le

def pathRadiusFraction (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => linkRadiusFraction c n * pathRadiusFraction c n

theorem pathRadiusFraction_bounds {c : ℝ} (hc : 0 < c) (n : ℕ) :
    0 < pathRadiusFraction c n ∧ pathRadiusFraction c n ≤ 1 := by
  induction n with
  | zero => exact ⟨zero_lt_one,le_rfl⟩
  | succ n ih =>
    exact ⟨mul_pos (linkRadiusFraction_pos hc n) ih.1,
      (mul_le_of_le_one_left ih.1.le (min_le_left ..)).trans ih.2⟩

theorem ReachesStoppedResidual.lift {n k m : ℕ} {P : StoppingInput n} {T : StoppingInput k}
    {c B δ h A : ℝ} (H : ReachesStoppedResidual c B P T) (hc : 0 < c) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hu : LocalSquareFactors T.f (δ*T.r) h A m) :
    LocalSquareFactors P.f (pathRadiusFraction c n*δ*P.r) h (max (2*B) A) (m+(n-k)) := by
  induction H with
  | stop P _ _ =>
    rw [Nat.sub_self,Nat.add_zero]
    apply hu.mono _ (le_max_right ..)
    calc _ = pathRadiusFraction c _ * (δ*P.r) := by ring
         _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hδ.le P.threshold_pos.le) (pathRadiusFraction_bounds hc _).2
  | @step n k P U T l hl tail ih =>
    have hk := tail.terminal.2.1
    have hd := pathRadiusFraction_bounds hc n
    have H' := l.lift hl hc hB (mul_pos hd.1 hδ) ((mul_le_of_le_one_left hδ.le hd.2).trans hδ₁) (ih hu)
    simpa only [pathRadiusFraction,← max_assoc,max_self,← mul_assoc,show m+(n+1-k)=m+(n-k)+1 by omega] using H'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
