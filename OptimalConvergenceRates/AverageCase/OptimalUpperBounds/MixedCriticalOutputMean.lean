import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWellOutputMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledMixedFifthWindow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedFifthWindowCosts
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedWeakDirection

/-! Conditional integration of the mixed fifth in the exact critical direction
of the measured quartic. At fixed pure outputs there are at most ten directions.
Taking the largest participating height retains the transverse Hessian weight. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem mixed_critical_output_mean {β : Type*} [MeasurableSpace β] (μ : Measure β)
    (F : (Fin 5 → ℝ) → RealWellSlice → β → ℝ≥0∞)
    (P : (Fin 5 → ℝ) → RealWellSlice → (Fin 2 → ℝ) → Prop)
    (T : (Fin 5 → ℝ) → (Fin 2 → ℝ) → Set β)
    (w : (Fin 5 → ℝ) → RealWellSlice → (Fin 2 → ℝ) → ℝ≥0∞)
    {A V : ℝ≥0∞} (hV : V ≠ ⊤)
    (hT : ∀ q z e, P q z e → μ (T q e) ≤ V)
    (hF : ∀ q z b, F q z b ≠ 0 → ∃ e ∈ quarticCriticalAxes q, P q z e ∧ b ∈ T q e ∧ F q z b ≤ w q z e)
    (hmean : ∀ f : (Fin 5 → ℝ) → RealWellSlice → ℝ≥0∞,
      (∀ q z, f q z ≠ 0 → ∃ e, P q z e ∧ f q z ≤ w q z e) → (∫⁻ q, ∫⁻ z, f q z) ≤ A) :
    (∫⁻ q, ∫⁻ z, ∫⁻ b, F q z b ∂μ) ≤ 10*V*A := by
  classical
  let I (q z) := (quarticCriticalAxes q).filter (P q z)
  let f (q z) := (I q z).sup (w q z)
  have hc : (10:ℝ≥0∞)*V ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hV
  have he (q z) : (∫⁻ b, F q z b ∂μ) ≤ (10*V)*f q z := by
    let U := ⋃ i ∈ I q z, T q i
    have hu : μ U ≤ 10*V := by
      apply (measure_biUnion_finset_le (I q z) (T q)).trans
      calc _ ≤ ∑ _i ∈ I q z, V := sum_le_sum (fun e he ↦ hT q z e (mem_filter.mp he).2)
           _ = ((I q z).card:ℝ≥0∞)*V := by simp [nsmul_eq_mul]
           _ ≤ 10*V := by
             have hcard := (card_filter_le (s := quarticCriticalAxes q) (p := P q z)).trans (quarticCriticalAxes_card q)
             exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) bot_le
    have hmajor (b : β) : F q z b ≤ U.indicator (fun _ ↦ f q z) b := by
      by_cases hb : F q z b=0
      · rw [hb]; exact bot_le
      obtain ⟨e,he,hP,hb',hw⟩ := hF q z b hb
      have hm : e ∈ I q z := mem_filter.mpr ⟨he,hP⟩
      have hU : b ∈ U := mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hm,hb'⟩⟩
      rw [indicator_of_mem hU]
      exact hw.trans (le_sup hm)
    apply (lintegral_mono hmajor).trans ((lintegral_indicator_const_le U (f q z)).trans ?_)
    exact (mul_le_mul_of_nonneg_left hu bot_le).trans_eq (mul_comm ..)
  have hf := hmean f (by
    intro q z hf
    have hn : (I q z).Nonempty := by
      by_contra! h
      exact hf (by simp [f,h])
    obtain ⟨e,he,hs⟩ := (I q z).exists_mem_eq_sup hn (w q z)
    exact ⟨e,(mem_filter.mp he).2,hs.le⟩)
  apply (lintegral_mono (fun q ↦ lintegral_mono (he q))).trans
  simp_rw [lintegral_const_mul' (10*V) _ hc]
  exact mul_le_mul_of_nonneg_left hf bot_le

theorem weak_mixed_fifth_volume {h : ℕ} (d : ℕ) (D J : MvPolynomial (Fin (3+h)) ℝ) (i : Fin (1+h))
    (q : Fin 5 → ℝ) (u : Fin 2 → ℝ) (j e : ℝ) {B H l ε θ η K : ℝ}
    (hl : 0 < l) (hB : 0 ≤ B) (hH : 0 < H) (hη : 0 < η) (hK : 0 ≤ K) (hε : 0 < ε)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hhard : mixedHardAdmissible J i H l)
    (hu : u 0^2+u 1^2=1) (hq : ‖q‖ ≤ K) (h₀ : η ≤ |q 0|) (hweak : |binaryQuarticValue q (u 0) (u 1)| ≤ η/4) :
    let η' := min (1/2) (η/(16*(K+1)))
    θ ≤ H/η'^5*ε →
      volume (rawFifthWindow d D J 1 i (signedFifthDirection j e u) l B ε) ≤
        ENNReal.ofReal (l*(4*(max 1 B)^2)*(H/η'^5*ε)*(1+Real.log θ⁻¹)) := by
  intro η' hθ'
  have hu' := weak_quartic_transverse q u hη hK hu hq h₀ hweak
  exact raw_mixed_fifth_log_bound d D J 1 i (signedFifthDirection j e u) hl hB hH
    (lt_min (by norm_num) (by positivity) : 0 < η') hu' hε hθ hθ₁ hθ' hhard.1 hhard.2

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
