import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexParentLongitudinal

/-! A transverse-line positivity test before the shear. The first transverse
coefficient is square-root small when the value at the vertex is small. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_parent_transverse_slope {P : TaylorParent 2} (v : VertexTestFrame P) {t D : ℝ}
    (h₆ : 2*P.K/(P.L : ℝ)^2 ≤ t) (hD : 1 ≤ D)
    (hcoeff : ∀ i, 1 ≤ i → i ≤ 5 → |v.coeff i 0| ≤ D) :
    (v.coeff 1 0)^2 ≤ 16*D*(v.coeff 0 0+4096*t) := by
  let c := v.coeff
  have hD₀ := zero_lt_one.trans_le hD
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hT : 1 ≤ v.T := (by norm_num : (1 : ℝ) ≤ 4).trans v.radius_le
  have hTL := (div_le_div_of_nonneg_right hT hL.le).trans v.parent_le
  have hL' : 1 ≤ (P.L : ℝ) := by have := (div_le_iff₀ hL).mp hTL; linarith
  let U := vertexSixthRemainder v.p 1
  have hU : ‖U‖ ≤ 4096*t := by
    apply (vertexSixthRemainder_bound P v.analytic zero_lt_one hTL).trans
    convert mul_le_mul_of_nonneg_left h₆ (by norm_num : (0 : ℝ) ≤ 4096) using 1 <;> ring
  have ht (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ c 0 0+c 1 0*x+4*D*x^2+4096*t := by
    have hz : ‖(![x,0] : Fin 2 → ℝ)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i; fin_cases i <;> simp [hx]
    have hn := (Complex.nonneg_iff.mp (P.family.nonnegative ![x,0] (hz.trans hL'))).1
    change 0 ≤ (P.f (realSlice ![x,0])).re at hn
    have he := vertex_physical_expansion P v.analytic zero_lt_one hTL ![x,0] hz
    rw [← Complex.ofReal_sum,vertex_taylor_polynomial] at he
    rw [he] at hn
    have he' : (wienerEval U ((x : ℂ),0)).re ≤ 4096*t :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((wienerEval_norm _
        (max_le (by simpa using hx) (by simp) : ‖((x : ℂ),(0 : ℂ))‖ ≤ 1)).trans hU))
    change _ ≤ _ at hn
    simp [vertexRawCore,vertexPureValue,vertexWeakValue,vertexMixedValue,sum_range_succ,
      ← show c=vertexJetCoeff v.p from rfl,← show U=vertexSixthRemainder v.p 1 from rfl] at hn
    have H (i : ℕ) (h₂ : 2 ≤ i) (h₅ : i ≤ 5) : c i 0*x^i ≤ D*x^2 := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_pow,← sq_abs]
      exact mul_le_mul (hcoeff _ (by omega) h₅)
        (pow_le_pow_of_le_one (abs_nonneg x) hx h₂) (by positivity) hD₀.le
    simp only [← Complex.ofReal_pow,Complex.ofReal_re] at hn
    nlinarith only [hn,he',H 2 (by decide) (by decide),H 3 (by decide) (by decide),
      H 4 (by decide) (by decide),H 5 (by decide) (by decide)]
  let x := -(c 1 0)/(8*D)
  have hx : |x| ≤ 1 := by
    rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 8*D),div_le_one (by positivity)]
    linarith only [hcoeff 1 le_rfl (by decide),hD]
  have H := mul_nonneg (show 0 ≤ 16*D by positivity) (ht x hx)
  change (c 1 0)^2 ≤ 16*D*(c 0 0+4096*t)
  have he : 16*D*(c 0 0+c 1 0*x+4*D*x^2+4096*t)=16*D*(c 0 0+4096*t)-(c 1 0)^2 := by
    dsimp [x]
    field_simp [hD₀.ne'] <;> ring
  linarith only [he ▸ H]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
