import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseAffineSquare

/-! Complex disk bounds for the affine-line restriction and its divided
slope. All constants are uniform in the shallow Taylor windows. -/

noncomputable section

open Finset Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_axis_sum_bound {a : ℕ → ℂ} {n d : ℕ} (hnd : n ≤ d+1) {y : ℂ} {T A : ℝ}
    (hT : 1 ≤ T) (hy : ‖y‖ ≤ T) (hA : 0 ≤ A) (ha : ∀ i < n, ‖a i‖ ≤ A) :
    ‖∑ i ∈ range n, a i*y^i‖ ≤ n*A*T^d := by
  apply (norm_sum_le ..).trans
  calc ∑ i ∈ range n, ‖a i*y^i‖ ≤ ∑ _i ∈ range n, A*T^d := by
         apply sum_le_sum
         intro i hi
         have hi' := mem_range.mp hi
         rw [norm_mul,norm_pow]
         exact mul_le_mul (ha i hi') ((pow_le_pow_left₀ (norm_nonneg y) hy i).trans
           (pow_le_pow_right₀ hT (by omega))) (by positivity) hA
       _ = _ := by simp; ring

theorem transverse_complex_mixed_bound {k : ℕ} (a : ℕ → ℂ) {x y : ℂ} {T A : ℝ}
    (hT : 0 ≤ T) (hx : ‖x‖ ≤ T) (hy : ‖y‖ ≤ T) (hA : 0 ≤ A) (ha : ∀ i < k+1, ‖a i‖ ≤ A) :
    ‖∑ i ∈ range (k+1), a i*x^i*y^(k-i)‖ ≤ (k+1 : ℝ)*A*T^k := by
  apply (norm_sum_le ..).trans
  calc ∑ i ∈ range (k+1), ‖a i*x^i*y^(k-i)‖ ≤ ∑ _i ∈ range (k+1), A*T^k := by
         apply sum_le_sum
         intro i hi
         have hi' := mem_range.mp hi
         rw [norm_mul,norm_mul,norm_pow,norm_pow,mul_assoc]
         apply mul_le_mul (ha i hi') _ (by positivity) hA
         have H := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx i)
           (pow_le_pow_left₀ (norm_nonneg _) hy (k-i)) (by positivity) (pow_nonneg hT _)
         rwa [←pow_add,show i+(k-i)=k by omega] at H
       _ = _ := by simp; ring

theorem transverse_complex_fifth_bound {c : ℕ → ℕ → ℂ} {x y : ℂ} {T A : ℝ}
    (hT : 0 ≤ T) (hx : ‖x‖ ≤ T) (hy : ‖y‖ ≤ T) (hA : 0 ≤ A) (ha : ∀ i < 4, ‖c (i+2) (3-i)‖ ≤ A) :
    ‖vertexTransverseFifth c x y‖ ≤ 4*A*T^3 := by
  simpa only [vertexTransverseFifth,Nat.cast_ofNat,show (3 : ℝ)+1=4 by norm_num] using
    transverse_complex_mixed_bound (k := 3) (fun i ↦ c (i+2) (3-i)) hT hx hy hA ha

theorem transverse_complex_quadratic_bound {c : ℕ → ℕ → ℂ} {x y : ℂ} {T A : ℝ} (hT : 1 ≤ T)
    (hx : ‖x‖ ≤ T) (hy : ‖y‖ ≤ T) (hA : 0 ≤ A) (ha : ∀ i j, i+j ≤ 4 → ‖c i j‖ ≤ A) :
    ‖vertexTransverseQuadratic c x y‖ ≤ 6*A*T^2 := by
  have ht := zero_le_one.trans hT
  have h₁ : 1 ≤ T^2 := one_le_pow₀ hT
  have h₂ : T ≤ T^2 := by rw [sq]; exact le_mul_of_one_le_right ht hT
  calc
    _ ≤ ‖c 2 0‖+‖c 3 0*x‖+‖c 2 1*y‖+‖c 4 0*x^2‖+‖c 3 1*x*y‖+‖c 2 2*y^2‖ := by
      unfold vertexTransverseQuadratic
      repeat' grw [norm_add_le]
    _ ≤ A+A*T+A*T+A*T^2+A*T*T+A*T^2 := by
      simp only [norm_mul,norm_pow]
      gcongr <;> first | exact ha _ _ (by decide) | assumption
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h₁ hA,mul_le_mul_of_nonneg_left h₂ hA]

theorem transverse_divided_bound {c : ℕ → ℕ → ℂ} {x y w : ℂ} {T A : ℝ}
    (hT : 1 ≤ T) (hx : ‖x‖ ≤ T) (hy : ‖y‖ ≤ T) (hw : ‖w‖ ≤ T) (hA : 0 ≤ A)
    (h₅ : ∀ i j, i+j=5 → ‖c i j‖ ≤ A) (h₁ : ∀ j ≤ 4, ‖c 1 j‖ ≤ A) :
    ‖transverseDividedSlope c x y w‖ ≤ 16*A*T^3 := by
  let q := y^2+y*w+w^2
  let s := y^3+y^2*w+y*w^2+w^3
  have ht := zero_le_one.trans hT
  have hl : ‖y+w‖ ≤ 2*T := (norm_add_le ..).trans (by linarith only [hy,hw])
  have hq : ‖q‖ ≤ 3*T^2 := calc
    _ ≤ ‖y^2‖+‖y*w‖+‖w^2‖ := by dsimp only [q]; repeat' grw [norm_add_le]
    _ ≤ T^2+T*T+T^2 := by simp only [norm_mul,norm_pow]; gcongr
    _ = _ := by ring
  have hs : ‖s‖ ≤ 4*T^3 := calc
    _ ≤ ‖y^3‖+‖y^2*w‖+‖y*w^2‖+‖w^3‖ := by dsimp only [s]; repeat' grw [norm_add_le]
    _ ≤ T^3+T^2*T+T*T^2+T^3 := by simp only [norm_mul,norm_pow]; gcongr
    _ = _ := by ring
  have h₀₃ : 1 ≤ T^3 := one_le_pow₀ hT
  have h₁₃ : T ≤ T^3 := by simpa only [pow_one] using pow_le_pow_right₀ hT (by decide : 1 ≤ 3)
  have h₂₃ := pow_le_pow_right₀ hT (by decide : 2 ≤ 3)
  calc
    _ ≤ ‖x‖*(‖c 2 3‖*‖q‖+‖c 3 2‖*‖x‖*‖y+w‖+‖c 4 1‖*‖x‖^2)+
        (‖c 1 1‖+‖c 1 2‖*‖y+w‖+‖c 1 3‖*‖q‖+‖c 1 4‖*‖s‖) := by
      change ‖x*(c 2 3*q+c 3 2*x*(y+w)+c 4 1*x^2)+(c 1 1+c 1 2*(y+w)+c 1 3*q+c 1 4*s)‖ ≤ _
      grw [norm_add_le]
      simp only [norm_mul,norm_pow]
      gcongr
      all_goals repeat' grw [norm_add_le]
      all_goals simp only [norm_mul,norm_pow] <;> exact le_rfl
    _ ≤ T*(A*(3*T^2)+A*T*(2*T)+A*T^2)+(A+A*(2*T)+A*(3*T^2)+A*(4*T^3)) := by
      gcongr <;> first | exact h₅ _ _ (by decide) | exact h₁ _ (by decide) | assumption
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left h₀₃ hA,mul_le_mul_of_nonneg_left h₁₃ hA,
        mul_le_mul_of_nonneg_left h₂₃ hA]

theorem transverse_line_bound {c : ℕ → ℕ → ℂ} {x w : ℂ} {T A : ℝ} (hT : 1 ≤ T)
    (hx : ‖x‖ ≤ T) (hw : ‖w‖ ≤ T) (hA : 0 ≤ A) (hlow : ∀ i j, i+j ≤ 4 → ‖c i j‖ ≤ A)
    (h₅ : ∀ i j, i+j=5 → ‖c i j‖ ≤ A) (h₁ : ∀ j ≤ 4, ‖c 1 j‖ ≤ A) :
    ‖transverseLineRestriction c x w‖ ≤ 15*A*T^5 := by
  have ht := zero_le_one.trans hT
  have hq := transverse_complex_quadratic_bound hT hx hw hA hlow
  have hf := transverse_complex_fifth_bound ht hx hw hA (fun i hi ↦ h₅ _ _ (by omega))
  have hl : ‖vertexTransverseLinear c w‖ ≤ 5*A*T^4 := by
    exact_mod_cast transverse_axis_sum_bound (n := 5) (d := 4) (by decide) hT hw hA (fun j hj ↦ h₁ _ (by omega))
  calc
    _ ≤ ‖x‖^2*(‖vertexTransverseQuadratic c x w‖+‖vertexTransverseFifth c x w‖)+‖x‖*‖vertexTransverseLinear c w‖ := by
      unfold transverseLineRestriction
      grw [norm_add_le]
      simp only [norm_mul,norm_pow]
      gcongr
      exact norm_add_le ..
    _ ≤ T^2*(6*A*T^2+4*A*T^3)+T*(5*A*T^4) := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (by decide : 4 ≤ 5)) hA]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
