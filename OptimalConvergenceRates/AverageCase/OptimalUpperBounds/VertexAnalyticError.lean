import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerMovingEvaluation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerHalfGradient
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerAxisProjection

/-! The true analytic error after the real vertex shear has the form
`A(X/4,Y/4) + X B(X/4,Y/4)`. Restriction from the larger disk
bounds both derivatives and preserves the smaller budget on the axis. -/

noncomputable section

open Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem vertex_error_term (k : ℕ) (hk : k ≤ 1) (F : BidiskWiener) :
    ∃ (E : BidiskWiener) (G : WienerPair), ‖E‖ ≤ ‖F‖ ∧ ‖G‖ ≤ ‖F‖ ∧
      HasWienerGradient (wienerEval E) G ∧
      (∀ z : ℂ × ℂ, ‖z‖ ≤ 1 → wienerEval E z = z.1^k * wienerEval F (z.1/4,z.2/4)) ∧
      (0 < k → wienerVertical E = 0 ∧ wienerVertical G.2 = 0) := by
  let c (i : ℕ × ℕ) := F i / 4^(i.1+i.2)
  let A (i : ℕ × ℕ) := c i • seriesMonomial (i.1+k,i.2)
  let B (i : ℕ × ℕ) := monomialGradient (i.1+k,i.2) (c i)
  have hc (i) : ‖c i‖ = ‖F i‖ / 4^(i.1+i.2) := by simp [c,norm_div,norm_pow]
  have hnum (n : ℕ) : (n : ℝ)+1 ≤ 4^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n)]
  have hA (i : ℕ × ℕ) : ‖A i‖ ≤ ‖F i‖ := by
    simp only [A,norm_smul,norm_seriesMonomial,mul_one,hc]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
  have hB (i : ℕ × ℕ) : ‖B i‖ ≤ ‖F i‖ := by
    apply (monomialGradient_norm _ _).trans
    rw [hc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    push_cast
    have hh := hnum (i.1+i.2)
    push_cast at hh
    linarith only [hh,show (k : ℝ) ≤ 1 by exact_mod_cast hk]
  have hAs := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) hA (coefficient_norm_sum F).summable
  have hBs := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) hB (coefficient_norm_sum F).summable
  refine ⟨∑' i, A i, ∑' i, B i,
    (norm_tsum_le_tsum_norm hAs).trans (hasSum_le hA hAs.hasSum (coefficient_norm_sum F)),
    (norm_tsum_le_tsum_norm hBs).trans (hasSum_le hB hBs.hasSum (coefficient_norm_sum F)),
    HasWienerGradient.tsum hAs.of_norm hBs (fun i ↦ wiener_monomial_gradient _ _),?_,?_⟩
  · intro z hz
    rw [wienerEval_tsum hAs.of_norm hz]
    change _ = z.1^k * ∑' i : ℕ × ℕ, _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    change wienerCharacter z hz (c i • seriesMonomial (i.1+k,i.2)) = _
    simp [c,wienerCharacter,bidiskMonomial,Complex.real_smul,div_pow,pow_add]
    <;> ring
  · intro hpos
    constructor
    · rw [wienerVertical.map_tsum hAs.of_norm]
      simp [A,hpos.ne']
    · let L := wienerVertical.comp (ContinuousLinearMap.snd ℝ BidiskWiener BidiskWiener)
      change L (∑' i, B i) = 0
      rw [L.map_tsum hBs.of_norm]
      simp [L,B,monomialGradient,hpos.ne']

/-- Joint bounds for the full error, its gradient, and the two vertical
quantities entering the weighted contact inverse. -/
theorem vertex_analytic_error (A B : BidiskWiener) :
    ∃ (E : BidiskWiener) (G : WienerPair),
      ‖E‖ ≤ ‖A‖+‖B‖ ∧ ‖G‖ ≤ ‖A‖+‖B‖ ∧
      ‖wienerVertical E‖ ≤ ‖A‖ ∧ ‖wienerVertical G.2‖ ≤ ‖A‖ ∧
      HasWienerGradient (wienerEval E) G ∧
      ∀ z : ℂ × ℂ, ‖z‖ ≤ 1 → wienerEval E z =
        wienerEval A (z.1/4,z.2/4)+z.1*wienerEval B (z.1/4,z.2/4) := by
  obtain ⟨P,U,hP,hU,hgP,heP,_⟩ := vertex_error_term 0 (by decide) A
  obtain ⟨Q,V,hQ,hV,hgQ,heQ,hv⟩ := vertex_error_term 1 (by decide) B
  obtain ⟨hvQ,hvV⟩ := hv zero_lt_one
  have hvn (T : BidiskWiener) : ‖wienerVertical T‖ ≤ ‖T‖ :=
    (wienerVertical.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) wienerVertical_norm)
  refine ⟨P+Q,U+V,(norm_add_le ..).trans (add_le_add hP hQ),
    (norm_add_le ..).trans (add_le_add hU hV),?_,?_,hgP.add_series hgQ,?_⟩
  · simpa only [map_add,hvQ,add_zero] using! (hvn P).trans hP
  · change ‖wienerVertical (U.2+V.2)‖ ≤ _
    rw [map_add,hvV,add_zero]
    exact (hvn _).trans ((le_max_right ..).trans hU)
  · intro z hz
    have h := (wienerCharacter z hz).map_add P Q
    simpa [wienerCharacter_eval,heP z hz,heQ z hz] using h

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
