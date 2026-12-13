import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPolynomialCutoff
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPencilBudget

/-! Finite polynomial parameters in the contact flow. The linear and mixed
coordinates use the square root of the vertex height as their own scale. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev VertexParameters (N : ℕ) := (Fin (N+1) → ℝ) × ℝ × ℝ

/-- Degrees two through N+2 are stored at their ordinary scale. -/
def vertexParameterPolynomial {N : ℕ} (t : ℝ) (s : VertexParameters N) : BidiskWiener :=
  (t*s.2.1) • seriesMonomial (1,0) +
    ∑ i : Fin (N+1), s.1 i • seriesMonomial (i.val+2,0)

def vertexParameterDerivative {N : ℕ} (t : ℝ) (s : VertexParameters N) : BidiskWiener :=
  (t*s.2.1) • seriesMonomial (0,0) +
    ∑ i : Fin (N+1), ((i.val+2 : ℝ)*s.1 i) • seriesMonomial (i.val+1,0)

def vertexParameterRate (N : ℕ) (t : ℝ) (V : VertexVelocity) : VertexParameters N :=
  (fun i ↦ V.pure (i.val+2,0),V.pure (1,0)/t,V.mixed/(2*t))

theorem vertexParameter_rows {N : ℕ} (t : ℝ) (s : VertexParameters N) :
    wienerVertical (vertexParameterPolynomial t s) = 0 ∧
    wienerRow 1 (vertexParameterPolynomial t s) = (t*s.2.1) • seriesMonomial (0,0) ∧
    wienerVertical (vertexParameterDerivative t s) = (t*s.2.1) • seriesMonomial (0,0) ∧
    wienerRow 1 (vertexParameterDerivative t s) = (2*s.1 0) • seriesMonomial (0,0) := by
  simp [vertexParameterPolynomial,vertexParameterDerivative,map_sum,Finset.smul_sum,
    Fin.val_eq_zero_iff,ite_smul,Finset.sum_ite_eq']

private theorem vertexParameter_components {N : ℕ} (s : VertexParameters N) :
    (∀ i, |s.1 i| ≤ ‖s‖) ∧ |s.2.1| ≤ ‖s‖ ∧ |s.2.2| ≤ ‖s‖ :=
  ⟨fun i ↦ (norm_le_pi_norm s.1 i).trans (le_max_left ..),
    (le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩

theorem vertexParameter_norms {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (s : VertexParameters N) :
    ‖vertexParameterPolynomial t s‖ ≤ (N+2 : ℝ)*‖s‖ ∧
    ‖vertexParameterDerivative t s‖ ≤ (N+2 : ℝ)^2*‖s‖ := by
  obtain ⟨h₁,h₂,_⟩ := vertexParameter_components s
  have ha : |t*s.2.1| ≤ ‖s‖ := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans h₂
  have hs (M : Fin (N+1) → BidiskWiener) (B : ℝ) (h : ∀ i, ‖M i‖ ≤ B) :
      ‖∑ i, M i‖ ≤ (N+1 : ℝ)*B := by
    exact (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ ↦ h i)).trans_eq (by simp))
  have hp := hs (fun i ↦ s.1 i • seriesMonomial (i.val+2,0)) ‖s‖
    (fun i ↦ by simpa [norm_smul,Real.norm_eq_abs] using h₁ i)
  have hd := hs (fun i ↦ ((i.val+2 : ℝ)*s.1 i) • seriesMonomial (i.val+1,0)) ((N+2 : ℝ)*‖s‖)
    (fun i ↦ by
      simp only [norm_smul,norm_seriesMonomial,mul_one,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (show 0 ≤ (i.val+2 : ℝ) by positivity)]
      exact mul_le_mul (by exact_mod_cast (show i.val+2 ≤ N+2 by omega)) (h₁ _) (abs_nonneg _)
        (by positivity))
  constructor
  · apply (norm_add_le ..).trans
    simp only [norm_smul,Real.norm_eq_abs,norm_seriesMonomial,mul_one]
    linarith only [ha,hp]
  · apply (norm_add_le ..).trans
    simp only [norm_smul,Real.norm_eq_abs,norm_seriesMonomial,mul_one]
    nlinarith only [ha,hd,mul_nonneg (Nat.cast_nonneg N) (norm_nonneg s),norm_nonneg s]

/-- Every retained coefficient is the time derivative of its polynomial
parameter. The contact multiplier absorbs the constant row exactly. -/
theorem vertexParameterRate_polynomial (N : ℕ) {t : ℝ} (ht : 0 < t) (V : VertexVelocity)
    (hv : wienerVertical V.pure = 0) :
    vertexParameterPolynomial t (vertexParameterRate N t V) = vertexCutoff (N+2) V.pure ∧
    2*t*(vertexParameterRate N t V).2.2 = V.mixed := by
  have h₀ : V.pure (0,0) = 0 := by
    rw [← wienerRow_coefficient _ 0 0,wienerRow_zero,hv]
    rfl
  constructor
  · rw [vertexCutoff_finite,show N+2+1 = 2+(N+1) by omega,Finset.sum_range_add]
    simp only [vertexParameterPolynomial,vertexParameterRate]
    rw [show t*(V.pure (1,0)/t) = V.pure (1,0) by field_simp,
      Fin.sum_univ_eq_sum_range (fun j ↦ V.pure (j+2,0) • seriesMonomial (j+2,0)) (N+1)]
    simp [h₀,Finset.sum_range_succ,Nat.add_comm 2]
  · dsimp [vertexParameterRate]; field_simp

theorem vertexParameterRate_norm (N : ℕ) {t K B : ℝ} (ht : 0 < t) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (V : VertexVelocity) (hp : ‖V.pure‖ ≤ 72*K^2*B/t)
    (h₁ : ‖wienerRow 1 V.pure‖ ≤ 12*B) (hd : |V.mixed| ≤ 12*B) :
    ‖vertexParameterRate N t V‖ ≤ 72*K^2*B/t := by
  have h : 0 ≤ 72*K^2*B/t := by positivity
  have hlo : 12*B/t ≤ 72*K^2*B/t := div_le_div_of_nonneg_right
    (by nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hK) hB,hB]) ht.le
  have hlin : |V.pure (1,0)| ≤ 12*B := by
    rw [← wienerRow_coefficient _ 1 0]
    exact (lp.norm_apply_le_norm one_ne_zero _ _).trans h₁
  refine max_le ((pi_norm_le_iff_of_nonneg h).mpr fun i ↦
    (lp.norm_apply_le_norm one_ne_zero V.pure (i.val+2,0)).trans hp) (max_le ?_ ?_)
  · change |V.pure (1,0)/t| ≤ _
    rw [abs_div,abs_of_pos ht]
    exact (div_le_div_of_nonneg_right hlin ht.le).trans hlo
  · change |V.mixed/(2*t)| ≤ _
    rw [abs_div,abs_of_pos (show 0 < 2*t by positivity)]
    exact ((div_le_div_of_nonneg_right hd (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) ht (by linarith))).trans hlo

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
