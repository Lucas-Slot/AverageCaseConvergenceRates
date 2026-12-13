import OptimalConvergenceRates.AverageCase.UpperBounds.SharpRootJets

open Finset Set Filter
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

/-- Uniform sharp square-root budgets.  The constant is selected before the spaces, functions,
and point.  The scaled quantity is `w(x)^(j-1) * ‖D^j w(x)‖`, avoiding negative powers. -/
theorem exists_uniform_sharpRoot_jet_budget (q : ℕ)
    {H R U : ℝ} (hH : 0 ≤ H) (hR : 1 ≤ R) (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {F w : E → ℝ} {x : E},
        ContDiff ℝ q F → ContDiff ℝ q w →
        (fun y ↦ w y * w y) =ᶠ[𝓝 x] F →
        0 < w x → w x ≤ R →
        (∀ j, j ≤ q → ‖iteratedFDeriv ℝ j F x‖ ≤ H) →
        ‖iteratedFDeriv ℝ 1 w x‖ ≤ U →
        ∀ j, 1 ≤ j → j ≤ q →
          w x ^ (j - 1) * ‖iteratedFDeriv ℝ j w x‖ ≤ C := by
  induction q with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intro E _ _ F w x hFsmooth hwsmooth hsq hwpos hwR hF hfirst j hj hjq
      omega
  | succ q ih =>
      cases q with
      | zero =>
          refine ⟨U + 1, by linarith, ?_⟩
          intro E _ _ F w x hFsmooth hwsmooth hsq hwpos hwR hF hfirst j hj hjq
          have hjone : j = 1 := by omega
          subst j
          simpa using hfirst.trans (by linarith)
      | succ m =>
          obtain ⟨C, hC, hbudget⟩ := ih
          let Cnext : ℝ := max C
            (H * R ^ m + 2 * (2 : ℝ) ^ (m + 1) * C ^ 2) + 1
          have hCnext : 0 < Cnext := by
            dsimp [Cnext]
            linarith [le_max_left C
              (H * R ^ m + 2 * (2 : ℝ) ^ (m + 1) * C ^ 2)]
          refine ⟨Cnext, hCnext, ?_⟩
          intro E _ _ F w x hFsmooth hwsmooth hsq hwpos hwR hF hfirst j hj hjq
          have hFsmoothOld : ContDiff ℝ (m + 1) F := hFsmooth.of_le (by norm_num)
          have hwsmoothOld : ContDiff ℝ (m + 1) w := hwsmooth.of_le (by norm_num)
          have hFOld : ∀ k, k ≤ m + 1 → ‖iteratedFDeriv ℝ k F x‖ ≤ H :=
            fun k hk ↦ hF k (hk.trans (by omega))
          by_cases hjold : j ≤ m + 1
          · calc
              _ ≤ max C (H * R ^ m + 2 * (2 : ℝ) ^ (m + 1) * C ^ 2) :=
                (hbudget hFsmoothOld hwsmoothOld hsq hwpos hwR hFOld hfirst
                  j hj hjold).trans (le_max_left _ _)
              _ ≤ Cnext := by dsimp [Cnext]; linarith
          · have hjtop : j = m + 2 := by omega
            subst j
            have hiso := sharpRoot_highDerivative_isolation
              (m := m + 1) (by omega) hFsmooth hwsmooth hsq hwpos.le
            have hscaled := mul_le_mul_of_nonneg_left hiso (pow_nonneg hwpos.le m)
            have hFtop : ‖iteratedFDeriv ℝ (m + 2) F x‖ ≤ H := hF _ (by omega)
            have hpowR : w x ^ m ≤ R ^ m := pow_le_pow_left₀ hwpos.le hwR m
            have hinput : w x ^ m * ‖iteratedFDeriv ℝ (m + 2) F x‖ ≤
                H * R ^ m := by
              calc
                _ ≤ w x ^ m * H := by gcongr
                _ ≤ R ^ m * H := by gcongr
                _ = H * R ^ m := by ring
            have hterm (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
                w x ^ m *
                    (‖iteratedFDeriv ℝ (i + 1) w x‖ *
                      ‖iteratedFDeriv ℝ (m + 1 - i) w x‖) ≤ C ^ 2 := by
              have him : i < m + 1 := Finset.mem_range.mp hi
              have hleft := hbudget hFsmoothOld hwsmoothOld hsq hwpos hwR hFOld
                hfirst (i + 1) (by omega) (by omega)
              have hright := hbudget hFsmoothOld hwsmoothOld hsq hwpos hwR hFOld
                hfirst (m + 1 - i) (by omega) (by omega)
              have hleft' : w x ^ i * ‖iteratedFDeriv ℝ (i + 1) w x‖ ≤ C := by
                simpa using hleft
              have hidxRight : m + 1 - i - 1 = m - i := by omega
              rw [hidxRight] at hright
              have hright' : w x ^ (m - i) *
                  ‖iteratedFDeriv ℝ (m + 1 - i) w x‖ ≤ C := hright
              have hpow : w x ^ m = w x ^ i * w x ^ (m - i) := by
                rw [← pow_add]
                congr 1
                omega
              calc
                w x ^ m *
                    (‖iteratedFDeriv ℝ (i + 1) w x‖ *
                      ‖iteratedFDeriv ℝ (m + 1 - i) w x‖) =
                    (w x ^ i * ‖iteratedFDeriv ℝ (i + 1) w x‖) *
                      (w x ^ (m - i) *
                        ‖iteratedFDeriv ℝ (m + 1 - i) w x‖) := by
                          rw [hpow]
                          ring
                _ ≤ C * C := mul_le_mul hleft' hright'
                  (mul_nonneg (pow_nonneg hwpos.le _) (norm_nonneg _)) hC.le
                _ = C ^ 2 := by ring
            have hsum : w x ^ m *
                  (∑ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1) : ℝ) *
                    ‖iteratedFDeriv ℝ (i + 1) w x‖ *
                      ‖iteratedFDeriv ℝ (m + 1 - i) w x‖) ≤
                (2 : ℝ) ^ (m + 1) * C ^ 2 := by
              rw [Finset.mul_sum]
              calc
                ∑ i ∈ Finset.range (m + 1), w x ^ m *
                    (((m + 1).choose (i + 1) : ℝ) *
                      ‖iteratedFDeriv ℝ (i + 1) w x‖ *
                        ‖iteratedFDeriv ℝ (m + 1 - i) w x‖) ≤
                    ∑ i ∈ Finset.range (m + 1),
                      ((m + 1).choose (i + 1) : ℝ) * C ^ 2 := by
                        apply Finset.sum_le_sum
                        intro i hi
                        calc
                          w x ^ m * (((m + 1).choose (i + 1) : ℝ) *
                              ‖iteratedFDeriv ℝ (i + 1) w x‖ *
                                ‖iteratedFDeriv ℝ (m + 1 - i) w x‖) =
                              ((m + 1).choose (i + 1) : ℝ) *
                                (w x ^ m * (‖iteratedFDeriv ℝ (i + 1) w x‖ *
                                  ‖iteratedFDeriv ℝ (m + 1 - i) w x‖)) := by ring
                          _ ≤ ((m + 1).choose (i + 1) : ℝ) * C ^ 2 := by
                            gcongr
                            exact hterm i hi
                _ ≤ (2 : ℝ) ^ (m + 1) * C ^ 2 := by
                  rw [← Finset.sum_mul]
                  gcongr
                  calc
                    ∑ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1) : ℝ) ≤
                        ∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : ℝ) := by
                          have hdecomp := Finset.sum_range_succ'
                            (fun i ↦ ((m + 1).choose i : ℝ)) (m + 1)
                          calc
                            _ ≤ (∑ i ∈ Finset.range (m + 1),
                                ((m + 1).choose (i + 1) : ℝ)) +
                                ((m + 1).choose 0 : ℝ) := by
                                  have hz : 0 ≤ (((m + 1).choose 0 : ℕ) : ℝ) :=
                                    Nat.cast_nonneg _
                                  linarith
                            _ = _ := hdecomp.symm
                    _ = (2 : ℝ) ^ (m + 1) := by
                      exact_mod_cast Nat.sum_range_choose (m + 1)
            have hmain : w x ^ (m + 1) *
                ‖iteratedFDeriv ℝ (m + 2) w x‖ ≤
                  H * R ^ m + 2 * (2 : ℝ) ^ (m + 1) * C ^ 2 := by
              have hscaled' :
                  2 * (w x ^ (m + 1) *
                    ‖iteratedFDeriv ℝ (m + 2) w x‖) ≤
                    H * R ^ m + 2 * ((2 : ℝ) ^ (m + 1) * C ^ 2) := by
                calc
                  2 * (w x ^ (m + 1) *
                      ‖iteratedFDeriv ℝ (m + 2) w x‖) =
                      w x ^ m * (2 * w x *
                        ‖iteratedFDeriv ℝ (m + 2) w x‖) := by ring
                  _ ≤ w x ^ m *
                      (‖iteratedFDeriv ℝ (m + 2) F x‖ +
                        2 * ∑ i ∈ Finset.range (m + 1),
                          ((m + 1).choose (i + 1) : ℝ) *
                            ‖iteratedFDeriv ℝ (i + 1) w x‖ *
                              ‖iteratedFDeriv ℝ (m + 1 - i) w x‖) := hscaled
                  _ ≤ H * R ^ m + 2 * ((2 : ℝ) ^ (m + 1) * C ^ 2) := by
                    calc
                      _ = w x ^ m * ‖iteratedFDeriv ℝ (m + 2) F x‖ +
                          2 * (w x ^ m *
                            ∑ i ∈ Finset.range (m + 1),
                              ((m + 1).choose (i + 1) : ℝ) *
                                ‖iteratedFDeriv ℝ (i + 1) w x‖ *
                                  ‖iteratedFDeriv ℝ (m + 1 - i) w x‖) := by ring
                      _ ≤ H * R ^ m + 2 * ((2 : ℝ) ^ (m + 1) * C ^ 2) := by
                        gcongr
              have hnonneg : 0 ≤ w x ^ (m + 1) *
                  ‖iteratedFDeriv ℝ (m + 2) w x‖ :=
                mul_nonneg (pow_nonneg hwpos.le _) (norm_nonneg _)
              linarith
            calc
              _ ≤ max C (H * R ^ m + 2 * (2 : ℝ) ^ (m + 1) * C ^ 2) :=
                hmain.trans (le_max_right _ _)
              _ ≤ Cnext := by dsimp [Cnext]; linarith

end OptimalConvergenceRates.AverageCase.UpperBounds
