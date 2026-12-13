import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledScalarFunctions

/-! A vector-valued inner-map chain rule for scale-aware scalar jets. -/

open Set

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

theorem HasScaledJetBoundAt.comp_vector
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℕ} {t M K : ℝ} {g : F → ℝ} {f : E → F} {x : E}
    (hg : HasScaledJetBoundAt q t M g (f x))
    (hf : ContDiff ℝ q f)
    (ht1 : t ≤ 1) (hK : 1 ≤ K)
    (hfderiv : ∀ i, 1 ≤ i → i ≤ q →
      ‖iteratedFDeriv ℝ i f x‖ ≤ K ^ i) :
    HasScaledJetBoundAt q t
      ((Nat.factorial q : ℝ) * (M + 1) ^ (q + 1) * K ^ q) (g ∘ f) x := by
  have ht := hg.2.1
  have hM := hg.2.2.1
  have hbase : 1 ≤ (M + 1) / t := by
    apply (le_div_iff₀ ht).2
    linarith
  refine ⟨hg.1.comp hf, ht, by positivity, ?_⟩
  intro j hj
  have houter : ∀ i, i ≤ j →
      ‖iteratedFDeriv ℝ i g (f x)‖ ≤ (M + 1) * ((M + 1) / t) ^ j := by
    intro i hi
    rcases i with _ | i
    · rw [norm_iteratedFDeriv_zero]
      have hvalue := hg.2.2.2 0 (by omega)
      simp only [pow_zero, mul_one] at hvalue
      have hvalue0 : ‖g (f x)‖ ≤ M := by
        simpa only [norm_iteratedFDeriv_zero] using hvalue
      calc
        ‖g (f x)‖ ≤ M := hvalue0
        _ ≤ M + 1 := by linarith
        _ ≤ (M + 1) * ((M + 1) / t) ^ j := by
          calc
            M + 1 = (M + 1) * 1 := by ring
            _ ≤ (M + 1) * ((M + 1) / t) ^ j :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hbase) (by linarith)
    · have hgeom := hg.deriv_le_geometric (k := i + 1) (by omega) (by omega)
      exact (hgeom.trans (pow_le_pow_right₀ hbase hi)).trans <| by
        have hpow : 0 ≤ ((M + 1) / t) ^ j := pow_nonneg (by positivity) j
        nlinarith
  have hcomp := norm_iteratedFDeriv_comp_le hg.1 hf (by exact_mod_cast hj) x
    houter (fun i hi1 hij ↦ hfderiv i hi1 (hij.trans hj))
  calc
    ‖iteratedFDeriv ℝ j (g ∘ f) x‖ * t ^ j ≤
        ((Nat.factorial j : ℝ) * (M + 1) * ((M + 1) / t) ^ j * K ^ j) * t ^ j := by
      exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using hcomp)
        (pow_nonneg ht.le j)
    _ = (Nat.factorial j : ℝ) * (M + 1) ^ (j + 1) * K ^ j := by
      rw [div_pow]
      field_simp [ne_of_gt ht]
      rw [pow_succ]
      ring
    _ ≤ (Nat.factorial q : ℝ) * (M + 1) ^ (q + 1) * K ^ q := by
      have hM1 : 1 ≤ M + 1 := by linarith
      gcongr

end OptimalConvergenceRates.AverageCase.UpperBounds
