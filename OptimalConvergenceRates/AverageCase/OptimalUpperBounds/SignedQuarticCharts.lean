import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedChartJacobian

/-! Selection and depression of a signed binary quartic. Five fixed unit
directions suffice to find a positive leading coefficient comparable with
the coefficient norm above the small-amplitude cutoff. -/

noncomputable section
open Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def binaryQuarticValue (q : Fin 5 → ℝ) (X Y : ℝ) :=
  q 0*X^4+q 1*X^3*Y+q 2*X^2*Y^2+q 3*X*Y^3+q 4*Y^4

def quarticTestAxis : Fin 5 → Fin 2 → ℝ :=
  ![![1,0],![0,1],![3/5,4/5],![3/5,-4/5],![4/5,3/5]]

theorem quarticTestAxis_unit (i : Fin 5) : (quarticTestAxis i 0)^2+(quarticTestAxis i 1)^2=1 := by
  fin_cases i <;> norm_num [quarticTestAxis]

theorem quartic_norm_of_five_axes (q : Fin 5 → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hb : ∀ i, |binaryQuarticValue q (quarticTestAxis i 0) (quarticTestAxis i 1)| ≤ w) : ‖q‖ ≤ 100*w := by
  have H (i : Fin 5) := abs_le.mp (hb i)
  obtain ⟨l₀,u₀⟩ := H 0
  obtain ⟨l₁,u₁⟩ := H 1
  obtain ⟨l₂,u₂⟩ := H 2
  obtain ⟨l₃,u₃⟩ := H 3
  obtain ⟨l₄,u₄⟩ := H 4
  norm_num [quarticTestAxis,binaryQuarticValue] at l₀ u₀ l₁ u₁ l₂ u₂ l₃ u₃ l₄ u₄
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le]
  fin_cases i <;> first
    | change -(100*w) ≤ q 0 ∧ q 0 ≤ 100*w
    | change -(100*w) ≤ q 1 ∧ q 1 ≤ 100*w
    | change -(100*w) ≤ q 2 ∧ q 2 ≤ 100*w
    | change -(100*w) ≤ q 3 ∧ q 3 ≤ 100*w
    | change -(100*w) ≤ q 4 ∧ q 4 ≤ 100*w
  all_goals constructor <;> linarith

theorem signed_quartic_leading_axis (q : Fin 5 → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hlarge : 200*ε < ‖q‖)
    (hn : ∀ x y : ℝ, x^2+y^2=1 → -ε ≤ binaryQuarticValue q x y) :
    ∃ i : Fin 5, ‖q‖/200 ≤ binaryQuarticValue q (quarticTestAxis i 0) (quarticTestAxis i 1) := by
  by_contra! h
  have hh := quartic_norm_of_five_axes q (show 0 ≤ ‖q‖/200 by positivity)
    (fun i ↦ abs_le.mpr ⟨by linarith [hn _ _ (quarticTestAxis_unit i)],(h i).le⟩)
  linarith

def quarticShear (q : Fin 5 → ℝ) (x : ℝ) : Fin 5 → ℝ := ![
  q 0,4*q 0*x+q 1,6*q 0*x^2+3*q 1*x+q 2,
  4*q 0*x^3+3*q 1*x^2+2*q 2*x+q 3,binaryQuarticValue q x 1]

theorem quarticShear_value (q : Fin 5 → ℝ) (s X Y : ℝ) :
    binaryQuarticValue (quarticShear q s) X Y = binaryQuarticValue q (X+s*Y) Y := by
  simp [binaryQuarticValue,quarticShear]
  ring

def depressionShear (q : Fin 5 → ℝ) := -q 1/(4*q 0)

theorem quartic_depression (q : Fin 5 → ℝ) (hq : 0 < q 0) :
    (quarticShear q (depressionShear q)) 1 = 0 ∧ |depressionShear q| ≤ ‖q‖/(4*q 0) := by
  constructor
  · simp [quarticShear,depressionShear]
    <;> field_simp
    <;> ring
  · rw [depressionShear,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 4*q 0)]
    exact div_le_div_of_nonneg_right (norm_le_pi_norm q 1) (by positivity)

def shearBinQuartic (c : Fin 5 → ℝ) (A J e : ℝ) : Fin 5 → ℝ := fun i ↦
  (quarticShear c e i)/(A*J^i.val)

theorem shearBinQuartic_value (c : Fin 5 → ℝ) {A J : ℝ} (hA : 0 < A) (hJ : 0 < J)
    (e X Y : ℝ) : binaryQuarticValue (shearBinQuartic c A J e) X Y =
      binaryQuarticValue c (J*X+e*Y) Y/(A*J^4) := by
  rw [←quarticShear_value]
  simp [binaryQuarticValue,shearBinQuartic,Fin.val_zero,Fin.val_one]
  field_simp
  <;> ring

theorem shearBinQuartic_bound (c : Fin 5 → ℝ) {A J e : ℝ} (hA : 0 < A) (hJ : 0 < J)
    (h₀ : A ≤ c 0 ∧ c 0 ≤ 2*A) (h₁ : c 1 = 0)
    (h₂ : |c 2| ≤ A*J^2) (h₃ : |c 3| ≤ A*J^3) (h₄ : |c 4| ≤ A*J^4) (he : |e| ≤ J) :
    1 ≤ shearBinQuartic c A J e 0 ∧ shearBinQuartic c A J e 0 ≤ 2 ∧
      ‖shearBinQuartic c A J e‖ ≤ 24 := by
  have hc : |c 0| ≤ 2*A := by simpa only [abs_of_pos (hA.trans_le h₀.1)] using h₀.2
  have he2 := pow_le_pow_left₀ (abs_nonneg e) he 2
  have he3 := pow_le_pow_left₀ (abs_nonneg e) he 3
  have he4 := pow_le_pow_left₀ (abs_nonneg e) he 4
  have H₁ := mul_le_mul hc he (abs_nonneg _) (by positivity)
  have H₂ := mul_le_mul hc he2 (by positivity) (by positivity)
  have H₃ := mul_le_mul hc he3 (by positivity) (by positivity)
  have H₄ := mul_le_mul hc he4 (by positivity) (by positivity)
  have H₂₁ := mul_le_mul h₂ he (abs_nonneg _) (by positivity)
  have H₂₂ := mul_le_mul h₂ he2 (by positivity) (by positivity)
  have H₃₁ := mul_le_mul h₃ he (abs_nonneg _) (by positivity)
  have hz : shearBinQuartic c A J e 0 = c 0/A := by simp [shearBinQuartic,quarticShear]
  refine ⟨hz ▸ (one_le_div hA).mpr h₀.1,hz ▸ (div_le_iff₀ hA).mpr h₀.2,?_⟩
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)).mpr
  intro i
  rw [Real.norm_eq_abs,shearBinQuartic,abs_div,abs_of_pos (by positivity : 0 < A*J^i.val),div_le_iff₀ (by positivity)]
  have tri3 (u v w : ℝ) : |u+v+w| ≤ |u|+|v|+|w| :=
    (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
  have tri4 (u v w x : ℝ) : |u+v+w+x| ≤ |u|+|v|+|w|+|x| :=
    (abs_add_le ..).trans (add_le_add (tri3 ..) le_rfl)
  fin_cases i
  · simpa [shearBinQuartic,quarticShear] using hc.trans (by linarith : 2*A ≤ 24*A)
  · change |4*c 0*e+c 1| ≤ 24*(A*J^1)
    rw [h₁,add_zero,abs_mul,abs_mul,pow_one]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith only [H₁,mul_pos hA hJ]
  · change |6*c 0*e^2+3*c 1*e+c 2| ≤ 24*(A*J^2)
    rw [h₁,mul_zero,zero_mul,add_zero]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 6),abs_pow]
    nlinarith only [H₂,h₂,mul_pos hA (pow_pos hJ 2)]
  · change |4*c 0*e^3+3*c 1*e^2+2*c 2*e+c 3| ≤ 24*(A*J^3)
    rw [h₁,mul_zero,zero_mul,add_zero]
    apply (tri3 ..).trans
    simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0 : ℝ) < 4),abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [H₃,H₂₁,h₃,mul_pos hA (pow_pos hJ 3)]
  · change |binaryQuarticValue c e 1| ≤ 24*(A*J^4)
    simp only [binaryQuarticValue,h₁,zero_mul,mul_one,one_pow,add_zero]
    apply (tri4 ..).trans
    simp only [abs_mul,abs_pow]
    nlinarith only [H₄,H₂₂,H₃₁,h₄,mul_pos hA (pow_pos hJ 4)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
