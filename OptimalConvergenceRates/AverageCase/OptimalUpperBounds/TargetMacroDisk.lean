import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NecessaryTargetStop

/-! The target stop with a macro disk. The sixth-order remainder controls
the even envelope as far as the reciprocal target ratio. Positivity on the
diameters then recovers the small fifth coefficient on every failed chart. -/

noncomputable section
open Set Metric Complex Finset
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem target_macro_disk :
    ∃ R B A : ℝ, 0 < R ∧ 0 < B ∧ 0 < A ∧ ∀ {L : NNReal} {K D τ : ℝ}, 2 ≤ (L : ℝ) →
      0 ≤ K → 0 ≤ D → 0 < τ → τ ≤ 1 → 1/τ ≤ (L : ℝ)/2 → 2*K/(L : ℝ)^2 ≤ D*τ^2 →
      ∀ (f : (Fin 2 → ℂ) → ℂ) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ),
        StoppingFamily 2 f L K → HasFPowerSeriesAt f p 0 →
        (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 4| ≤ D) →
          ((∀ (i : Fin 5) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) i| ≤ A*D) ∧
            ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ A*D*τ) ∨
            ∃ m ≤ 3, LocalSquareFactors f R 0 (K*(L:ℝ)^4*B) m := by
  obtain ⟨R,B,A,hR,hB,hA,H⟩ := necessary_target_stop
  let C := 512*(2*A+2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨R,B,C,hR,hB,hC,?_⟩
  intro L K D τ hL hK hD hτ hτ₁ hτL htail f p hf hp hfour
  have hL₀ : 0 < (L:ℝ) := by linarith
  let N := K*(L:ℝ)^4
  have hN : 0 ≤ N := mul_nonneg hK (pow_nonneg hL₀.le 4)
  have h₁ : closedBall (0 : Fin 2 → ℂ) 1 ⊆ closedBall 0 (L:ℝ) := closedBall_subset_closedBall (by linarith)
  have hf₁ : StoppingFamily 2 f 1 N := ⟨hf.analytic.mono h₁,fun z hz ↦ by
    simpa [N] using hf.bound z (h₁ hz),fun x hx ↦ hf.nonnegative x (hx.trans (by change (1:ℝ) ≤ L; linarith))⟩
  have he (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1) : ‖f z - ∑ i ∈ range 6, p i (fun _ ↦ z)‖ ≤ D := by
    obtain ⟨h,hs⟩ := directional_taylor_control hp (show 0 < L from hL₀) hf.analytic.differentiableOn hf.bound z
    have hh := geometric_taylor_remainder (hs (by linarith)) hN (by positivity)
      ((div_le_iff₀ hL₀).mpr (by linarith)) h 6
    apply hh.trans
    have e : 2*N*(‖z‖/(L:ℝ))^6 = (2*K/(L:ℝ)^2)*‖z‖^6 := by dsimp [N]; field_simp
    rw [e]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz)).trans
      (htail.trans (mul_le_of_le_one_right hD (pow_le_one₀ hτ.le hτ₁)))
  rcases H hD f p hf₁ hp hfour he with hlow | hsuccess
  · left
    refine ⟨fun i v hv ↦ (hlow ⟨i.val,by omega⟩ v hv).trans (by
      change D*A ≤ C*D
      dsimp [C]
      nlinarith only [mul_nonneg hA.le hD,hD]),?_⟩
    intro v hv
    let s := 1/τ
    have hs : 0 < s := one_div_pos.mpr hτ
    have hs₁ : 1 ≤ s := (one_le_div hτ).mpr hτ₁
    let b := directionalCoeff p (realSlice v)
    have hh := (positive_fifth_family_test (show 0 < L from hL₀) hK hf hp v hv hs.le hτL).2.2
    change |b 5*s^5| ≤ 512*(|b 0| + |b 2| *s^2 + |b 4| *s^4 + (2*K/(L:ℝ)^2)*s^6) at hh
    rw [abs_mul,abs_of_pos (pow_pos hs 5)] at hh
    have h₀ : |b 0| ≤ D*A*s^4 := (hlow 0 v hv).trans
      (le_mul_of_one_le_right (mul_nonneg hD hA.le) (one_le_pow₀ hs₁))
    have h₂ : |b 2| *s^2 ≤ D*A*s^4 :=
      mul_le_mul (hlow 2 v hv) (pow_le_pow_right₀ hs₁ (by norm_num : 2 ≤ 4)) (by positivity) (by positivity)
    have h₄ := mul_le_mul_of_nonneg_right (hfour v hv) (pow_nonneg hs.le 4)
    change |b 4| *s^4 ≤ D*s^4 at h₄
    have h₆ : (2*K/(L:ℝ)^2)*s^6 ≤ D*s^4 :=
      (mul_le_mul_of_nonneg_right htail (pow_nonneg hs.le 6)).trans_eq (by dsimp [s]; field_simp)
    have H' : |b 5| *s^5 ≤ C*D*s^4 := by dsimp [C]; linarith only [hh,h₀,h₂,h₄,h₆]
    apply (le_of_mul_le_mul_right (a := s^5) _ (pow_pos hs 5))
    exact H'.trans_eq (by dsimp [s]; field_simp)
  · exact Or.inr hsuccess

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
