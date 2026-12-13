import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPlanarResidual
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFactorRescaling

/-! # A comparison input for the signed density estimate

A section used to compare Taylor observations needs a stopping input of the
specified radius. Its value at the origin supplies a constant input: evaluating
each of its square factors there gives the certificate for that input. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def constantStoppingInput (n : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1 / 2)
    (b : ℂ) (hb : 0 ≤ b) : StoppingInput n where
  f _ := b
  L := 1
  K := ‖b‖
  r := r
  threshold_pos := hr
  threshold_le := hr₁
  radius_le := le_rfl
  bound_nonneg := norm_nonneg _
  family := ⟨fun _ _ ↦ analyticAt_const, fun _ _ ↦ by simp, fun _ _ ↦ hb⟩

/-- Evaluation and amplitude scaling preserve the individual squared-amplitude budget.
Extra factor slots can be filled with zero. -/
theorem LocalSquareFactors.constant_value {n m k : ℕ} {f : (Fin n → ℂ) → ℂ} {R h C s A : ℝ}
    (H : LocalSquareFactors f R h C m) (hR : 0 ≤ R) {v : ℝ} (hv : 0 ≤ v)
    (hC : v * C ≤ A) (hA : 0 ≤ A) (k' : ℕ) :
    LocalSquareFactors (fun _ : Fin k → ℂ ↦ (v : ℂ) * f 0) s (v * h) A (m + k') := by
  obtain ⟨u, hu, he⟩ := H
  have hn : ‖(0 : Fin n → ℂ)‖ ≤ R := by simpa using hR
  obtain ⟨hi, hsum⟩ := he 0 (by simpa using hR)
  have hz : realSlice (0 : Fin n → ℝ) = 0 := by ext i; simp [realSlice]
  rw [hz] at hi hsum
  let c := Real.sqrt v
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc₂ : c ^ 2 = v := Real.sq_sqrt hv
  have hcc : (c : ℂ) ^ 2 = (v : ℂ) := by exact_mod_cast hc₂
  let w (i : Fin m) (_ : Fin k → ℂ) : ℂ := (c : ℂ) * u i 0
  let q (_ : Fin k') (_ : Fin k → ℂ) : ℂ := 0
  refine ⟨Fin.addCases w q, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i z _ ↦ ?_) (fun i z _ ↦ ?_) j
    · simp only [Fin.addCases_left, w]
      refine ⟨analyticAt_const, ?_⟩
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hc, hc₂]
      exact (mul_le_mul_of_nonneg_left (hu i 0 hn).2 hv).trans hC
    · simp [q, analyticAt_const, hA]
  · intro x _
    constructor
    · intro j
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · simp [w, Complex.mul_im, hi]
      · simp [q]
    · rw [Complex.ofReal_mul, ← mul_add, hsum, Finset.mul_sum, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, w, q, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero, add_zero, mul_pow, hcc]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
