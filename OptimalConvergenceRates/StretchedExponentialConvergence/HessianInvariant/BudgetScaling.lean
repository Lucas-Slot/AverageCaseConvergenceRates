import OptimalConvergenceRates.StretchedExponentialConvergence.UniformParameters

/-!
# Scaling of the explicit Gevrey derivative bases

The scalar and triangular derivative bases are homogeneous in their input base.
After fixed-center normalization their spectral and amplitude parameters are fixed,
so replacing the input base by `B / t` causes only the same factor `1 / t`.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

theorem sqrtGevreyBase_div (η C B c : ℝ) {t : ℝ} (ht : 0 < t) :
    sqrtGevreyBase η C (B / t) c = sqrtGevreyBase η C B c / t := by
  unfold sqrtGevreyBase
  have h₁ : C * (B / t) / (2 * c) = (C * B / (2 * c)) / t := by ring
  have h₂ : (2 : ℝ) ^ (1 + η) * (B / t) = ((2 : ℝ) ^ (1 + η) * B) / t := by ring
  have h₃ : B / t * (1 + C / c) = (B * (1 + C / c)) / t := by ring
  rw [h₁, h₂, h₃, max_div_div_right ht.le, ← mul_div_assoc,
    max_div_div_right ht.le]

theorem schurPairBase_div (lo C B : ℝ) {t : ℝ} (ht : 0 < t) :
    schurPairBase lo C (B / t) = schurPairBase lo C B / t := by
  unfold schurPairBase
  rw [div_mul_eq_mul_div, max_div_div_right ht.le, ← mul_div_assoc]

theorem schurTailBase_div (lo C B : ℝ) {t : ℝ} (ht : 0 < t) :
    schurTailBase lo C (B / t) = schurTailBase lo C B / t := by
  unfold schurTailBase
  rw [schurPairBase_div lo C B ht, max_div_div_right ht.le,
    ← mul_div_assoc, max_div_div_right ht.le]

theorem schurRowBase_div (η lo C B : ℝ) {t : ℝ} (ht : 0 < t) :
    schurRowBase η lo C (B / t) = schurRowBase η lo C B / t := by
  unfold schurRowBase
  rw [sqrtGevreyBase_div η C B lo ht, schurPairBase_div lo C B ht,
    max_div_div_right ht.le, ← mul_div_assoc, max_div_div_right ht.le]

theorem triangularGevreyBase_div (d : ℕ) (η lo C B : ℝ) {t : ℝ} (ht : 0 < t) :
    triangularGevreyBase d η lo C (B / t) = triangularGevreyBase d η lo C B / t := by
  induction d generalizing C B with
  | zero => simp [triangularGevreyBase]
  | succ d ih =>
      simp only [triangularGevreyBase, schurRowBase_div η lo C B ht,
        schurTailBase_div lo C B ht, ih, max_div_div_right ht.le]

theorem partitionBase_div (η C B : ℝ) {t : ℝ} (ht : 0 < t) :
    partitionBase η C (B / t) = partitionBase η C B / t := by
  unfold partitionBase
  rw [← mul_div_assoc, sqrtGevreyBase_div _ _ _ _ ht,
    div_mul_eq_mul_div, max_div_div_right ht.le, ← mul_div_assoc]

theorem gevreyPeriodicBumpBase_mul (η α t : ℝ) :
    gevreyPeriodicBumpBase η (α * t) = gevreyPeriodicBumpBase η α / t := by
  unfold gevreyPeriodicBumpBase
  rw [div_mul_eq_div_div]

theorem globalCutoffBase_mul (η α : ℝ) {t : ℝ} (ht : 0 < t) :
    globalCutoffBase η (α * t) = globalCutoffBase η α / t := by
  unfold globalCutoffBase
  rw [gevreyPeriodicBumpBase_mul, partitionBase_div _ _ _ ht]

/-- The fixed unit derivative budget of a coordinate causes only an inequality. -/
theorem localFactorBase_scaled_le (n : ℕ) (η α lo C B : ℝ) {t : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) :
    localFactorBase n η (α * t) lo C (B / t) ≤
      localFactorBase n η α lo C B / t := by
  have hunit : (1 : ℝ) ≤ 1 / t := (le_div_iff₀ ht).2 (by simpa using ht₁)
  unfold localFactorBase
  rw [gevreyPeriodicBumpBase_mul, partitionBase_div _ _ _ ht,
    triangularGevreyBase_div n η lo C B ht]
  calc
    _ ≤ 2 * max
        (partitionBase η (gevreyPeriodicBumpAmplitude η) (gevreyPeriodicBumpBase η α) / t)
        (2 * max (triangularGevreyBase n η lo C B / t) (1 / t)) := by gcongr
    _ = _ := by
      rw [max_div_div_right ht.le, ← mul_div_assoc,
        max_div_div_right ht.le, ← mul_div_assoc]

/-- A smaller scalar lower bound costs at most the same reciprocal factor in the base. -/
theorem sqrtGevreyBase_lower_scaled_le (η U B β : ℝ) {s : ℝ}
    (hB : 0 ≤ B) (_hβ : 0 < β) (hs : 0 < s) (hs₁ : s ≤ 1) :
    sqrtGevreyBase η U B (β * s) ≤ sqrtGevreyBase η U B β / s := by
  rw [← sqrtGevreyBase_div η U B β hs]
  have hBB : B ≤ B / s := (le_div_iff₀ hs).2 (mul_le_of_le_one_right hB hs₁)
  have hfst : U * B / (2 * (β * s)) = U * (B / s) / (2 * β) := by ring
  have hlast : B * (1 + U / (β * s)) ≤ B / s * (1 + U / β) := by
    have hleft : B * (1 + U / (β * s)) = B + (B * U / β) / s := by ring
    have hright : B / s * (1 + U / β) = B / s + (B * U / β) / s := by ring
    rw [hleft, hright]
    exact add_le_add hBB le_rfl
  unfold sqrtGevreyBase
  rw [hfst]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
    (max_le_max (mul_le_mul_of_nonneg_left hBB (by positivity)) hlast) (by norm_num))

/-- The exterior base inherits the cubic gap scale; its cutoff has only linear scaling. -/
theorem exteriorFactorBase_scaled_le (η β U B V : ℝ) {t : ℝ}
    (hB : 0 ≤ B) (hV : 0 ≤ V) (hβ : 0 < β) (ht : 0 < t) (ht₁ : t ≤ 1) :
    exteriorFactorBase η (β * t ^ 3) U B (V / t) ≤
      exteriorFactorBase η β U B V / t ^ 3 := by
  have ht3 : 0 < t ^ 3 := pow_pos ht _
  have ht3₁ : t ^ 3 ≤ 1 := pow_le_one₀ ht.le ht₁
  have ht3t : t ^ 3 ≤ t := by
    calc
      t ^ 3 = t * t ^ 2 := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le ht₁) ht.le
      _ = t := mul_one _
  unfold exteriorFactorBase
  calc
    _ ≤ 2 * max (V / t ^ 3) (sqrtGevreyBase η U B β / t ^ 3) :=
      mul_le_mul_of_nonneg_left (max_le_max
        (div_le_div_of_nonneg_left hV ht3 ht3t)
        (sqrtGevreyBase_lower_scaled_le η U B β hB hβ ht3 ht3₁)) (by norm_num)
    _ = _ := by rw [max_div_div_right ht3.le, ← mul_div_assoc]

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
