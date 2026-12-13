import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledJetCalculus

/-!
# Additive closure of scale-aware scalar jets

Together with the product theorem in `ScaledJetCalculus`, these lemmas provide the
entrywise algebra needed by scalar Schur elimination.
-/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem HasScaledJetBoundAt.add {q : ℕ} {t Mf Mg : ℝ}
    {f g : E → ℝ} {x : E}
    (hf : HasScaledJetBoundAt q t Mf f x)
    (hg : HasScaledJetBoundAt q t Mg g x) :
    HasScaledJetBoundAt q t (Mf + Mg) (fun y ↦ f y + g y) x := by
  refine ⟨hf.1.add hg.1, hf.2.1, add_nonneg hf.2.2.1 hg.2.2.1, ?_⟩
  intro j hj
  have hadd :
      iteratedFDeriv ℝ j (fun y ↦ f y + g y) x =
        iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x := by
    exact iteratedFDeriv_add_apply
      ((hf.1.of_le (by exact_mod_cast hj)).contDiffAt)
      ((hg.1.of_le (by exact_mod_cast hj)).contDiffAt)
  rw [hadd]
  calc
    ‖iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x‖ * t ^ j ≤
        (‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖) * t ^ j := by
      exact mul_le_mul_of_nonneg_right
        (norm_add_le (iteratedFDeriv ℝ j f x) (iteratedFDeriv ℝ j g x))
        (pow_nonneg hf.2.1.le j)
    _ = ‖iteratedFDeriv ℝ j f x‖ * t ^ j +
        ‖iteratedFDeriv ℝ j g x‖ * t ^ j := by ring
    _ ≤ Mf + Mg := add_le_add (hf.2.2.2 j hj) (hg.2.2.2 j hj)

theorem HasScaledJetBoundAt.neg {q : ℕ} {t M : ℝ}
    {f : E → ℝ} {x : E}
    (hf : HasScaledJetBoundAt q t M f x) :
    HasScaledJetBoundAt q t M (fun y ↦ -f y) x := by
  refine ⟨hf.1.neg, hf.2.1, hf.2.2.1, ?_⟩
  intro j hj
  change ‖iteratedFDeriv ℝ j (-f) x‖ * t ^ j ≤ M
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact hf.2.2.2 j hj

theorem HasScaledJetBoundAt.sub {q : ℕ} {t Mf Mg : ℝ}
    {f g : E → ℝ} {x : E}
    (hf : HasScaledJetBoundAt q t Mf f x)
    (hg : HasScaledJetBoundAt q t Mg g x) :
    HasScaledJetBoundAt q t (Mf + Mg) (fun y ↦ f y - g y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem hasScaledJetBoundAt_const {q : ℕ} {t M c : ℝ} {x : E}
    (ht : 0 < t) (hM : 0 ≤ M) (hc : ‖c‖ ≤ M) :
    HasScaledJetBoundAt q t M (fun _ : E ↦ c) x := by
  refine ⟨contDiff_const, ht, hM, ?_⟩
  intro j _hj
  cases j with
  | zero =>
      simpa [norm_iteratedFDeriv_zero] using hc
  | succ j =>
      rw [iteratedFDeriv_succ_const]
      simp [hM]

end OptimalConvergenceRates.AverageCase.UpperBounds
