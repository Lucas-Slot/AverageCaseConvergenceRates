import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinDivision

/-! The derivative of the low quartic in the rescaled coordinates of
either thin disk. Differentiating a normal coordinate costs one reciprocal
radius, while the tangential derivative has no such cost. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem thin_low_derivative (e x : Bool) (r : DiskCompression) (F : BidiskWiener) :
    (if x=e then (1:ℝ) else (r:ℝ)) • wienerThin e r (wienerLowDerivative x F)=
      wienerLowDerivative x (wienerThin e r F) := by
  let c : ℝ := if x=e then 1 else r
  have H : c • ((wienerThin e r).comp (wienerLowDerivative x)) =
      (wienerLowDerivative x).comp (wienerThin e r) := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,wienerThin_monomial,map_smul,
      wienerLowDerivative,coefficientSeriesLift_monomial]
    by_cases h : (i,j) ∈ lowPowers
    · cases e <;> cases x <;> cases i <;> cases j <;>
        simp [lowDerivativeColumn,h,c,normalDegree,smul_smul,pow_succ,mul_left_comm,mul_comm,mul_assoc]
    · simp [lowDerivativeColumn,h]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L F) H

theorem thin_low_gradient_bound (r t : DiskCompression) (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ)) (F : BidiskWiener) :
    ThinGradientBound r t (lowGradient F) (8*thinSize r t F) := by
  let M := thinSize r t F
  obtain ⟨hb,hx,hy⟩ := thinSize_controls r t hr ht F
  have hM : 0 ≤ M := (norm_nonneg _).trans hb
  have H (x : Bool) (G : BidiskWiener) : ‖wienerLowDerivative x G‖ ≤ 4*‖G‖ :=
    ((wienerLowDerivative x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (wienerLowDerivative_norm _) (norm_nonneg _))
  have hs (e : Bool) (p : DiskCompression) (hp : 0 < (p:ℝ)) (h : ‖wienerThin e p F‖ ≤ (p:ℝ)^2*M) :
      ‖wienerThin e p (wienerLowDerivative e F)‖ ≤ (8*M)*(p:ℝ)^2 ∧
      ‖wienerThin e p (wienerLowDerivative (!e) F)‖ ≤ (8*M)*(p:ℝ) := by
    have H₁ := thin_low_derivative e e p F
    simp at H₁
    have H₂ := congrArg norm (thin_low_derivative e (!e) p F)
    have hne : (!e) ≠ e := by cases e <;> decide
    rw [if_neg hne,norm_smul,Real.norm_of_nonneg hp.le] at H₂
    have hb' (x : Bool) := (H x _).trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
    constructor
    · rw [H₁]
      nlinarith only [hb' e,mul_nonneg (sq_nonneg (p:ℝ)) hM]
    · apply le_of_mul_le_mul_left (a := (p:ℝ)) _ hp
      rw [H₂]
      nlinarith only [hb' (!e),mul_nonneg (sq_nonneg (p:ℝ)) hM]
  obtain ⟨hr₁,hr₂⟩ := hs true r hr hx
  obtain ⟨ht₁,ht₂⟩ := hs false t ht hy
  exact ⟨by change ‖wienerLowDerivative true F‖+‖wienerLowDerivative false F‖ ≤ 8*M; linarith only [H true F,H false F,hb],
    hr₁,hr₂,ht₂,ht₁⟩

theorem ThinGradientBound.add {r t e f ε η} (h : ThinGradientBound r t e ε) (k : ThinGradientBound r t f η) :
    ThinGradientBound r t (e+f) (ε+η) := by
  constructor
  · exact (add_le_add (norm_add_le e.1 f.1) (norm_add_le e.2 f.2)).trans (by linarith only [h.bulk,k.bulk])
  all_goals
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_mul]
    first | exact (norm_add_le ..).trans (add_le_add h.horizontal k.horizontal)
          | exact (norm_add_le ..).trans (add_le_add h.horizontalNormal k.horizontalNormal)
          | exact (norm_add_le ..).trans (add_le_add h.vertical k.vertical)
          | exact (norm_add_le ..).trans (add_le_add h.verticalNormal k.verticalNormal)

theorem ThinGradientBound.smul {r t e ε} (h : ThinGradientBound r t e ε) (u : ℝ) :
    ThinGradientBound r t (u • e) (|u| *ε) := by
  constructor
  · change ‖u • e.1‖+‖u • e.2‖ ≤ _
    simpa only [norm_smul,Real.norm_eq_abs,← mul_add] using
      (show ‖u • e.1‖+‖u • e.2‖ ≤ |u| *ε by rw [norm_smul,norm_smul,Real.norm_eq_abs,← mul_add]; gcongr; exact h.bulk)
  all_goals
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,norm_smul,Real.norm_eq_abs,mul_assoc]
    first | exact mul_le_mul_of_nonneg_left h.horizontal (abs_nonneg _)
          | exact mul_le_mul_of_nonneg_left h.horizontalNormal (abs_nonneg _)
          | exact mul_le_mul_of_nonneg_left h.vertical (abs_nonneg _)
          | exact mul_le_mul_of_nonneg_left h.verticalNormal (abs_nonneg _)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
