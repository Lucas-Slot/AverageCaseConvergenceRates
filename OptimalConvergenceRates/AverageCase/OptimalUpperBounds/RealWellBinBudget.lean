import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWellBinResolution
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWellFailureHeight

/-! Uniform cutoff and logarithmic costs of the measured real-well bin. -/

noncomputable section

open Set Real MeasureTheory
open scoped ENNReal

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def RealWellMeasuredWindow.unitLogCost {h d : ℕ} (W : RealWellMeasuredWindow)
    (hd : 4 ≤ 2*d) (two : Bool) (C δ : ℝ) :=
  realWindowCostCoefficient (h := h) hd two C δ W.flagBound W.retainedBound W.fifthBound W.hardBound
    ((1/2:ℝ)/2) W.fifthWidth 1 W.derivativeBound W.shallowBound W.centerBound W.heightBound
    W.separation (exp (-1))

theorem realWindowCostCoefficient_logs {h d : ℕ} (W : RealWellMeasuredWindow)
    (hd : 4 ≤ 2*d) (two : Bool) (C δ θ τ : ℝ) (hD : 0 ≤ W.derivativeBound) :
    |realWindowCostCoefficient (h := h) hd two C δ W.flagBound W.retainedBound W.fifthBound W.hardBound
      ((1/2:ℝ)/2) W.fifthWidth θ W.derivativeBound W.shallowBound W.centerBound W.heightBound
      W.separation τ| ≤ |W.unitLogCost (h := h) hd two C δ| * (1+|log θ|)*(1+|log τ|) := by
  classical
  let v := min (1/2:ℝ) (((1/2:ℝ)/2)/(16*(W.derivativeBound+1)))
  let P := (δ^2/2)*(C*((2^12*δ^14)⁻¹*2)*(δ^2/4)) *
    ((2*W.retainedBound)^Fintype.card {i // i ∉ range (retainedFlagEmbedding (h := h) hd)} *
      (2*W.flagBound)^Fintype.card (MixedComplementFlagSlot h)) *
    (10*(4*(max 1 W.fifthBound)^2)*(W.hardBound/v^5*W.fifthWidth)) *
    realWindowMomentCoefficient two W.derivativeBound W.shallowBound W.centerBound W.heightBound W.separation
  have he (θ τ : ℝ) : realWindowCostCoefficient (h := h) hd two C δ W.flagBound W.retainedBound
      W.fifthBound W.hardBound ((1/2:ℝ)/2) W.fifthWidth θ W.derivativeBound W.shallowBound
      W.centerBound W.heightBound W.separation τ = P*(1-log θ)*(2*W.derivativeBound-2*log τ) := by
    dsimp only [P,v,realWindowCostCoefficient]
    rw [log_inv,log_inv]
    ring
  have hθ : |1-log θ| ≤ 1+|log θ| := by simpa only [abs_one] using abs_sub (1:ℝ) (log θ)
  have hτ : |2*W.derivativeBound-2*log τ| ≤ (2*W.derivativeBound+2)*(1+|log τ|) := by
    have hh := abs_sub (2*W.derivativeBound) (2*log τ)
    rw [abs_mul,abs_mul,abs_of_nonneg hD,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    nlinarith only [hh,mul_nonneg hD (abs_nonneg (log τ)),hD]
  rw [RealWellMeasuredWindow.unitLogCost,he,he,log_exp,log_one,sub_zero,mul_one,
    show 2*W.derivativeBound-2*(-1) = 2*W.derivativeBound+2 by ring]
  simp only [abs_mul,abs_of_nonneg (show 0 ≤ 2*W.derivativeBound+2 by positivity)]
  calc
    _ ≤ (|P| * (1+|log θ|))*((2*W.derivativeBound+2)*(1+|log τ|)) := by gcongr
    _ = _ := by ring

private theorem sampled_unitLogCost_polynomial {h d : ℕ} (hd : 4 ≤ 2*d) (two : Bool)
    (κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M Dobs δ : ℝ) (u : ℕ) :
    CutoffPolynomialBound id (fun N ↦ (sampledRealWellWindow κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M u N
      ).unitLogCost (h := h) hd two Dobs δ) := by
  have hT : CutoffPolynomialBound id (fun N : ℕ ↦ K*(N+2:ℝ)^u) :=
    (CutoffPolynomialBound.const id K).mul ((CutoffPolynomialBound.degree id).pow u)
  have hY := transverse_weight_cost_polynomial (2*8^6*V₀) (κ/4) (2*(G*Q+X)) hT
  cases two <;> dsimp only [RealWellMeasuredWindow.unitLogCost,realWindowCostCoefficient,
    sampledRealWellWindow,realWindowMomentCoefficient,Bool.false_eq_true,if_false,if_true]
  all_goals
    simp only [div_eq_mul_inv]
    repeat' first | exact hT | exact hY | apply CutoffPolynomialBound.const | apply CutoffPolynomialBound.mul |
      apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.pow

theorem real_bin_log_bound {r k x : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hl : k*r ≤ x) (hu : x ≤ 1) : 1+|log x| ≤ (1+|log k|)*(1+|log r|) := by
  have h := log_le_log (mul_pos hk hr) hl
  rw [log_mul hk.ne' hr.ne'] at h
  rw [abs_of_nonpos (log_nonpos (mul_nonneg hk.le hr.le |>.trans hl) hu)]
  nlinarith only [h,neg_le_abs (log k),neg_le_abs (log r),mul_nonneg (abs_nonneg (log k)) (abs_nonneg (log r))]

/-- At fixed radius and truncation order, the measured-height budget has only
two logarithmic factors. The width loss is explicit for the later horizontal restart. -/
theorem real_well_bin_budget {h d : ℕ} (hd : 4 ≤ 2*d) (two : Bool)
    {κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M Dobs δ α₀ d₀ : ℝ}
    (hG : 1 ≤ G) (hD : 0 ≤ D) (hC : 0 < C) (hα₀ : 0 < α₀) (hd₀ : 0 < d₀) (u : ℕ) :
    ∃ (B : ℝ) (v : ℕ), 0 < B ∧ ∀ (N : ℕ) {r l α j : ℝ}, 0 < r → 0 < l → l ≤ 1 →
      0 < α → α ≤ α₀ → 0 < j → j ≤ G → d₀*r ≤ 1 → C*r/(l*α*j^3) ≤ 1 →
      let W := sampledRealWellWindow κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M u N
      ENNReal.ofReal (j^2)*W.budget (h := h) hd two Dobs δ r l α j (d₀*r) ≤ ENNReal.ofReal
        ((r^(6+4*h)*l^h/l^3)*r^32*(B*(N+2:ℝ)^v)*(1+|log r|)^2*(1/j)^20) := by
  obtain ⟨b,v,hb,hcost⟩ := sampled_unitLogCost_polynomial (h := h) hd two κ γ G C₀ X D T₀ V₀ C K
    B₀ C₁ K₁ Q t M Dobs δ u
  let k := C/(α₀*G^3)
  have hG' := zero_lt_one.trans_le hG
  have hk : 0 < k := by dsimp [k]; positivity
  let B := (1+(T₀/2)^2)*b*(1+|log d₀|)*(1+|log k|)*α₀^17*C^13
  refine ⟨B,v,by dsimp [B]; positivity,?_⟩
  intro N r l α j hr hl hl₁ hα hα' hj hjG hθ hτ W
  let θ := d₀*r
  let τ := C*1*r/(l*α*j^3)
  have hθlog := real_bin_log_bound hr hd₀ (x := θ) le_rfl hθ
  have hτlo : k*r ≤ τ := by
    have hden := mul_le_mul ((mul_le_of_le_one_left hα.le hl₁).trans hα')
      (pow_le_pow_left₀ hj.le hjG 3) (pow_nonneg hj.le _) hα₀.le
    calc k*r = C*r/(α₀*G^3) := by dsimp [k]; ring
         _ ≤ C*r/(l*α*j^3) := div_le_div_of_nonneg_left (mul_nonneg hC.le hr.le) (by positivity) hden
         _ = _ := by dsimp [τ]; ring
  have hτlog := real_bin_log_bound hr hk hτlo (by simpa only [τ,mul_one] using hτ)
  have hder : 0 ≤ W.derivativeBound := by
    change 0 ≤ max D V₀ + 1
    linarith only [hD,le_max_left D V₀]
  let coeff := realWindowCostCoefficient (h := h) hd two Dobs δ W.flagBound W.retainedBound W.fifthBound
    W.hardBound ((1/2:ℝ)/2) W.fifthWidth θ W.derivativeBound W.shallowBound W.centerBound W.heightBound W.separation τ
  have hcoeff : coeff ≤ (b*(N+2:ℝ)^v)*((1+|log d₀|)*(1+|log r|))*((1+|log k|)*(1+|log r|)) := by
    apply (le_abs_self coeff).trans
    apply (realWindowCostCoefficient_logs (h := h) W hd two Dobs δ θ τ hder).trans
    exact mul_le_mul (mul_le_mul (hcost N) hθlog (by positivity) (by positivity)) hτlog
      (by positivity) (by positivity)
  let A := (r^(6+4*h)*l^h/l^3)*r^32
  have hsp : 0 ≤ A := by dsimp [A]; positivity
  have hnorm : (1/j)^33*j^11*j^2=(1/j)^20 := by field_simp
  change ENNReal.ofReal (j^2)*(ENNReal.ofReal ((T₀/2)^2)*
    ENNReal.ofReal (coeff*(A*α^17*j^11*(1/j)^33*C^13))) ≤ _
  rw [← ENNReal.ofReal_mul (sq_nonneg (T₀/2)),← ENNReal.ofReal_mul (sq_nonneg j)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = coeff*((T₀/2)^2)*(A*α^17*(1/j)^20*C^13) := by rw [← hnorm]; ring
    _ ≤ ((b*(N+2:ℝ)^v)*((1+|log d₀|)*(1+|log r|))*((1+|log k|)*(1+|log r|)))*
        ((T₀/2)^2)*(A*α^17*(1/j)^20*C^13) := by gcongr
    _ ≤ ((b*(N+2:ℝ)^v)*((1+|log d₀|)*(1+|log r|))*((1+|log k|)*(1+|log r|)))*
        (1+(T₀/2)^2)*(A*α₀^17*(1/j)^20*C^13) := by gcongr <;> linarith
    _ = _ := by dsimp only [B,A]; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
