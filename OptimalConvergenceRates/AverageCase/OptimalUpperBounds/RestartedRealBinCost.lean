import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWellBinBudget
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedRealWindowBudget

/-! The density bound for a restarted real well has polynomial truncation cost
uniformly in the restart length. The remaining width ratio is explicit. -/

noncomputable section

open Set Real MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The restarted guard costs an inverse polynomial in the truncation order,
applied to the fine Taylor ratio. Its physical tolerance is proportional to the shell radius. -/
theorem restarted_real_window_guard {κ γ G C₀ X Xv D E T C K B₀ C₁ K₁ t M : ℝ}
    (hG : 1 ≤ G) (hC₀ : 0 ≤ C₀) (hX : 0 ≤ X) (hD : 0 ≤ D) (hE : 0 ≤ E) (hC : 0 < C)
    (hK : 0 ≤ K) (hC₁ : 0 < C₁) (ht : 0 < t) (hM : 0 ≤ M) (u : ℕ) :
    ∃ e₀ d₀ : ℝ, 0 < e₀ ∧ 0 < d₀ ∧ d₀ ≤ 1 ∧ ∀ (N : ℕ) {r l α j ℓ : ℝ},
      0 < r → 0 < l → l ≤ 1 → 0 < α → 0 < j → j ≤ G → 0 < ℓ →
      ℓ*r/(l*α*j^3) ≤ e₀/(N+2 : ℝ)^u →
      (restartedRealWindow κ γ G C₀ X Xv D E T C (K*(N+2 : ℝ)^u) B₀ C₁ K₁ t M ℓ).guardAtScale
        ℓ r l α j (d₀*r) := by
  obtain ⟨e₀,d₀,he₀,hd₀,hd₁,H⟩ := real_well_measured_guard (zero_lt_one.trans_le hG) hC hK hC₁ u
  refine ⟨e₀,d₀,he₀,hd₀,hd₁,?_⟩
  intro N r l α j ℓ hr hl hl₁ hα hj hjG hℓ hsmall
  apply H N _ hr hl hl₁ hα hj hjG hℓ rfl rfl _ _ _ hsmall
  · change 1 ≤ 1+8*C₀
    linarith
  · change 0 ≤ E+1
    positivity
  · dsimp only [restartedRealWindow]
    rw [mul_comm (2*G) C₁]
    apply mul_le_mul_of_nonneg_left _ hC₁.le
    apply le_add_of_nonneg_left
    positivity

private theorem restarted_unitLogCost_polynomial {ι : Type*} (N : ι → ℕ) {length : ι → ℝ}
    (hℓ : CutoffPolynomialBound N length) {h d : ℕ} (hd : 4 ≤ 2*d) (two : Bool)
    (κ γ G C₀ X Xv D E T C K B₀ C₁ K₁ t M Dobs δ : ℝ) (u : ℕ) :
    CutoffPolynomialBound N (fun i ↦
      (restartedRealWindow κ γ G C₀ X Xv D E T C (K*(N i+2 : ℝ)^u) B₀ C₁ K₁ t M (length i)
        ).unitLogCost (h := h) hd two Dobs δ) := by
  have hp := (CutoffPolynomialBound.const N K).mul ((CutoffPolynomialBound.degree N).pow u)
  have hY := transverse_weight_cost_polynomial (2*8^6*E) (κ/4) (2*(8+Xv)) hp
  cases two <;> dsimp only [RealWellMeasuredWindow.unitLogCost,realWindowCostCoefficient,
    restartedRealWindow,realWindowMomentCoefficient,Bool.false_eq_true,if_false,if_true]
  all_goals
    simp only [div_eq_mul_inv]
    repeat' first | exact hℓ | exact hp | exact hY | apply CutoffPolynomialBound.const |
      apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.pow

/-- Uniform in the fine length between the horizontal mesh and one. The true
fine Taylor ratio and the physical fifth tolerance contribute one logarithm each. -/
theorem restarted_real_bin_budget {h d : ℕ} (hd : 4 ≤ 2*d) (two : Bool)
    {κ γ G C₀ X Xv D E T C K B₀ C₁ K₁ t M Dobs δ α₀ d₀ : ℝ}
    (hG : 0 < G) (hE : 0 ≤ E) (hC : 0 < C) (hα₀ : 0 < α₀) (hd₀ : 0 < d₀) (u : ℕ) :
    ∃ (B : ℝ) (v : ℕ), 0 < B ∧ ∀ (N : ℕ) {r l α j ℓ : ℝ}, 0 < r → 0 < l → l ≤ 1 →
      0 < α → α ≤ α₀ → 0 < j → j ≤ G → j ≤ ℓ → ℓ ≤ 1 → d₀*r ≤ 1 →
      C*ℓ*r/(l*α*j^3) ≤ 1 →
      let W := restartedRealWindow κ γ G C₀ X Xv D E T C (K*(N+2 : ℝ)^u) B₀ C₁ K₁ t M ℓ
      W.budgetAtScale (h := h) hd two ℓ Dobs δ r l α j (d₀*r) ≤ ENNReal.ofReal
        ((r^(6+4*h)*l^h/l^3)*r^32*(B*(N+2 : ℝ)^v)*(1+|log r|)^2*α^17*j^11*(ℓ/j)^33) := by
  let I := ℕ × Icc (0 : ℝ) 1
  let order (i : I) := i.1
  let length (i : I) := (i.2 : ℝ)
  have hlength : CutoffPolynomialBound order length :=
    CutoffPolynomialBound.of_nonnegative (B := 1) (fun i ↦ i.2.property.1) (fun i ↦ i.2.property.2)
  obtain ⟨b,v,hb,hcost⟩ := restarted_unitLogCost_polynomial (h := h) order hlength hd two κ γ G C₀ X Xv D E T C
    K B₀ C₁ K₁ t M Dobs δ u
  let k := C/(α₀*G^2)
  have hk : 0 < k := by dsimp only [k]; positivity
  let B := (1+(T/2)^2)*b*(1+|log d₀|)*(1+|log k|)*C^13
  refine ⟨B,v,by dsimp only [B]; positivity,?_⟩
  intro N r l α j ℓ hr hl hl₁ hα hα' hj hjG hjℓ hℓ₁ hθ hτ W
  let θ := d₀*r
  let τ := C*ℓ*r/(l*α*j^3)
  have hθlog := real_bin_log_bound hr hd₀ (x := θ) le_rfl hθ
  have hden := mul_le_mul ((mul_le_of_le_one_left hα.le hl₁).trans hα')
    (pow_le_pow_left₀ hj.le hjG 2) (pow_nonneg hj.le _) hα₀.le
  have hτlo : k*r ≤ τ := calc
    k*r = C*r/(α₀*G^2) := by dsimp only [k]; ring
    _ ≤ C*r/(l*α*j^2) := div_le_div_of_nonneg_left (mul_nonneg hC.le hr.le) (by positivity) hden
    _ = C*j*r/(l*α*j^3) := by field_simp
    _ ≤ τ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjℓ hC.le) hr.le) (by positivity)
  have hτlog := real_bin_log_bound hr hk hτlo hτ
  have hder : 0 ≤ W.derivativeBound := by change 0 ≤ E+1; positivity
  let coeff := realWindowCostCoefficient (h := h) hd two Dobs δ W.flagBound W.retainedBound W.fifthBound W.hardBound
    ((1/2:ℝ)/2) W.fifthWidth θ W.derivativeBound W.shallowBound W.centerBound W.heightBound W.separation τ
  have hu : |W.unitLogCost (h := h) hd two Dobs δ| ≤ b*(N+2 : ℝ)^v :=
    hcost (N,⟨ℓ,(hj.trans_le hjℓ).le,hℓ₁⟩)
  have hcoeff : coeff ≤ (b*(N+2:ℝ)^v)*((1+|log d₀|)*(1+|log r|))*((1+|log k|)*(1+|log r|)) := by
    apply (le_abs_self coeff).trans
    apply (realWindowCostCoefficient_logs (h := h) W hd two Dobs δ θ τ hder).trans
    exact mul_le_mul (mul_le_mul hu hθlog (by positivity) (by positivity)) hτlog (by positivity) (by positivity)
  let A := (r^(6+4*h)*l^h/l^3)*r^32
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hℓ : 0 < ℓ := hj.trans_le hjℓ
  change ENNReal.ofReal ((T/2)^2)*ENNReal.ofReal (coeff*(A*α^17*j^11*(ℓ/j)^33*C^13)) ≤ _
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (1+(T/2)^2)*((b*(N+2:ℝ)^v)*((1+|log d₀|)*(1+|log r|))*((1+|log k|)*(1+|log r|))*
        (A*α^17*j^11*(ℓ/j)^33*C^13)) := by
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff (by positivity))
        (sq_nonneg (T/2))).trans (mul_le_mul_of_nonneg_right (by linarith : (T/2)^2 ≤ 1+(T/2)^2)
          (by positivity))
    _ = _ := by dsimp only [A,B]; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
