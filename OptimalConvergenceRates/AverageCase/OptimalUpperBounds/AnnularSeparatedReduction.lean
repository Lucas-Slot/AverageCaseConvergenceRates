import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SeparatedPlanarFailures

/-! The only residual height integral is over genuinely separated planar scales.
The power cost of varying their separation is explicit. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan OptimalConvergenceRates.AverageCase.OptimalBounds
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem annular_separated_reduction {k d : ℕ} (hd : 3 ≤ 2*d) :
    let n := 3+k
    ∃ (L : NNReal) (K c B D C J γ : ℝ) (s₀ A : ℕ), 0 < L ∧ L ≤ 1 ∧ 0 < K ∧ 0 < c ∧ c ≤ 1 ∧
      1 ≤ B ∧ 0 < D ∧ 0 < C ∧ 0 < J ∧ 0 < γ ∧ 1 ≤ A ∧
      ∀ {r R V S : ℝ} {N s : ℕ}, 0 < r → r ≤ (L:ℝ)/2 → 0 < R → R ≤ c*r → B ≤ V → n+7 ≤ N →
        s₀ ≤ s → A*(2*d) ≤ s →
        let δ := (1/((n:ℝ)+1))*R/4
        let E := J*(8*(s:ℝ))^n*(4*Form.coefficientRadiusBound (n+1) (2*d)+D+
          3*((N:ℝ)*V+D))*Real.exp (-γ*s*δ)
        240*(A:ℝ) ≤ s*δ → ENNReal.ofReal (annularMeanGap (n+1) (2*d) s) ≤
          ENNReal.ofReal (E+C*(max 1 (2/c*S))^14*r^32)+
            ∫⁻ t in Ioo (0:ℝ) (D*r^4), law (n+1) (2*d) (separatedPlanarFailureEvent K c B r R t V S N) := by
  intro n
  obtain ⟨L,K,c,B,D,C,J,γ,s₀,A,hL,hL₁,hK,hc,hc₁,hB,hD,hC,hJ,hγ,hA,H⟩ := annular_planar_reduction (k := k) hd
  obtain ⟨C',hC',hsplit⟩ := separated_planar_integral (k := k) hd hK.le hc hB
  refine ⟨L,K,c,B,D,C+D*C',J,γ,s₀,A,hL,hL₁,hK,hc,hc₁,hB,hD,by positivity,hJ,hγ,hA,?_⟩
  intro r R V S N s hr hrL hR hRc hV hN hs hd' δ E hres
  have hr₁ : r ≤ 1 := by have : (L:ℝ) ≤ 1 := hL₁; linarith
  have hV' := (zero_le_one.trans hB).trans hV
  have hF := Form.coefficientRadiusBound_pos (n+1) (2*d)
  have he : 0 ≤ E := by dsimp only [E]; positivity
  let W := max 1 (2/c*S)
  have hW : 1 ≤ W := le_max_left ..
  have H' := H hr hrL hR hRc hV hN hs hd' hres
  apply (H'.trans (add_le_add le_rfl (hsplit (R := R) (V := V) (N := N) (L := S) hr hr₁ hD.le))).trans
  rw [← add_assoc,← ENNReal.ofReal_add (add_nonneg he (mul_nonneg hC.le (pow_nonneg hr.le _)))
    (by positivity [zero_le_one.trans hW] : 0 ≤ D*C'*W^14*r^32)]
  apply add_le_add _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ hW (n := 14)) (mul_nonneg hC.le (pow_nonneg hr.le 32))
  change E+C*r^32+D*C'*W^14*r^32 ≤ E+(C+D*C')*W^14*r^32
  nlinarith only [hh]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
