import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PackedFifthSection

/-! Conditional area of the physical fifth test on the two original mixed
Taylor coordinates. The mixed cubic is in units of the stopping radius. -/

noncomputable section

open Set Metric MeasureTheory Complex
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem packed_mixed_fifth_area {h : ℕ} (d : ℕ) (D J : MvPolynomial (Fin (3+h)) ℝ) (i : Fin 2)
    (j : Fin (1+h)) (u : Fin 2 → ℝ) {a B H η ε : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hH : 0 < H) (hη : 0 < η) (hα : η ≤ |u i|) (hε : 0 < ε) (hsmall : H/η^5*ε ≤ 1) :
    let g := packedFlagJet J
    let e : Fin (1+h) → ℝ := Pi.single j 1
    (∀ z : Fin (1+h) → ℝ, z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) 0 (0,z) (0,z)) →
    fderiv ℝ (fderiv ℝ g) 0 (0,e) (0,e) ≤ H*a^2 →
    let μ := (volume : Measure ℝ).restrict (Icc (-B) B)
    (μ.prod μ) {z : ℝ × ℝ | |a*(mixedFifthSection d D J i j u (a*z.1) z.2).re| ≤ ε} ≤
      ENNReal.ofReal ((2*max 1 B)*(H/η^5*ε)*(2*B+2*Real.log (H/η^5*ε)⁻¹)) := by
  intro g e hpos hdiag μ
  let l := realHardTangent g u
  let p := (realHardMatrix g).inverse e
  let b₀ := (realHardBend g l).2 j
  let intercept (k : ℝ) := a*(mixedFifthSection d D J i j u (a*k) 0).re
  have hb : Measurable intercept := (continuous_const.mul
    (continuous_re.comp ((mixed_fifth_section_continuous d D J i j u).comp (continuous_const.mul continuous_id)))).measurable
  have hi := real_hard_inverse_diagonal (packedFlagJet_contDiff J) hpos j
  change 1 ≤ fderiv ℝ (fderiv ℝ g) 0 (0,e) (0,e)*p j at hi
  have he : e ≠ 0 := by intro hh; have := congrFun hh j; simpa [e] using this
  have hp : 0 < p j := pos_of_mul_pos_right (zero_lt_one.trans_le hi) (hpos e he).le
  have hminor : 1 ≤ H*a^2*p j := hi.trans (mul_le_mul_of_nonneg_right hdiag hp.le)
  apply (measure_mono ?_).trans (physical_mixed_minor_area (b₀ := b₀) hB ha hH hη hα hε hsmall hminor intercept hb)
  intro z hz
  change |a*(mixedFifthSection d D J i j u (a*z.1) z.2).re| ≤ ε at hz
  change |a*(u i)^3*(b₀-(u i)^2*a*z.1*p j)*z.2+intercept z.1| ≤ ε
  rw [mixed_fifth_section_affine,Complex.add_re,ofReal_re] at hz
  convert hz using 2 <;> dsimp only [b₀,l,p,e,g,intercept] <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
