import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseCharacteristics
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseTerminalRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarterIntervalPencil

/-! The terminal matrix pencil stays positive outside the real rectangle
covered by the characteristics. Its shift on that rectangle therefore
suffices for interval matrix factorization. -/

noncomputable section

open Set Metric Complex Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem transverse_quadratic_outside {a b c D y : ℝ} (hD : 0 ≤ D)
    (ha : -D/64 ≤ a) (hb : |b| ≤ D/64) (hc : D/2 ≤ c) (hy : 1/4 ≤ |y|) :
    0 ≤ a+b*y+c*y^2 := by
  have h₁ : 1/16 ≤ y^2 := by
    have H := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4) hy 2
    rw [sq_abs] at H
    norm_num at H
    exact H
  have h₂ : |y|/4 ≤ y^2 := by
    have H := mul_le_mul_of_nonneg_right hy (abs_nonneg y)
    nlinarith only [H,sq_abs y]
  have hby := (neg_le_neg (mul_le_mul_of_nonneg_right hb (abs_nonneg y))).trans
    (by simpa only [abs_mul] using neg_abs_le (b*y))
  nlinarith only [ha,hby,mul_le_mul_of_nonneg_right hc (sq_nonneg y),
    mul_le_mul_of_nonneg_left h₁ hD,mul_le_mul_of_nonneg_left h₂ hD,mul_nonneg hD (sq_nonneg y)]

theorem transverse_terminal_squares {d : TransversePencilData} {N : ℕ} {a δ : ℝ}
    (h : TransverseFlowDomain d N a) (s : TransverseParameters N) (hs : ‖s‖ ≤ a) (p : ℝ[X])
    (hp : p.natDegree ≤ 4) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hCv : ∀ x y : ℝ, ‖((x : ℂ),(y : ℂ))‖ ≤ 1/4 →
      wienerEval d.C (x,y) = ((p.eval x : ℝ) : ℂ))
    (hC : ∀ x : ℝ, |x| ≤ 1/4 → |p.eval x| ≤ (x^2+d.t^2)/128)
    (hn : ∀ x y : ℝ, ‖((x : ℂ),(y : ℂ))‖ ≤ 1/4 →
      0 ≤ (wienerEval (d.core+transversePolynomial N d.t s) (x,y)).re+δ) :
    ∃ m ≤ 8*(N+4+1), LocalSquareFactors
      (fun z : Fin 2 → ℂ ↦ wienerEval (d.core+transversePolynomial N d.t s) (z 0,z 1))
      (1/8) δ (32*(2*3^(N+4))^2) m := by
  let R := transverseRowPolynomial d.t s
  let A := p+R 0+C δ
  let B := C (1/2 : ℝ)*R 1
  let C' := X^2+C (d.t^2)+R 2
  have eA (x : ℝ) : A.eval x = p.eval x+(R 0).eval x+δ := by simp [A]
  have eB (x : ℝ) : 2*B.eval x = (R 1).eval x := by simp [B]
  have eC (x : ℝ) : C'.eval x = x^2+d.t^2+(R 2).eval x := by simp [C']
  have dr (j : ℕ) : (R j).natDegree ≤ 2*(N+4) := (transverseRowPolynomial_degree ..).trans (by omega)
  have da : A.natDegree ≤ 2*(N+4) := (natDegree_add_le _ _).trans
    (max_le ((natDegree_add_le _ _).trans (max_le (hp.trans (by omega)) (dr _))) (by simp))
  have db : B.natDegree ≤ 2*(N+4) := (natDegree_C_mul_le _ _).trans (dr _)
  have dc : C'.natDegree ≤ 2*(N+4) := (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (by simp)) (dr _))
  have hN := mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)) h.radius_nonneg
  have ha : a ≤ d.t/1024 := by linarith only [h.radius,hN,h.radius_nonneg]
  have hr (j : ℕ) (x : ℝ) (hx : |x| ≤ 1/4) : |(R j).eval x| ≤ (x^2+d.t^2)/512 := by
    apply (transverseRowPolynomial_bound h.positive.le s j (hx.trans (by norm_num))).trans
    have ht := mul_le_mul_of_nonneg_left (hs.trans ha) (add_nonneg h.positive.le (abs_nonneg x))
    nlinarith only [ht,sq_nonneg (d.t-|x|),sq_abs x,sq_nonneg x,sq_nonneg d.t]
  have hu (x : ℝ) (hx : |x| ≤ 1/4) : x^2+d.t^2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hh
    nlinarith only [hh,h.depth]
  have he (x y : ℝ) (hz : ‖((x : ℂ),(y : ℂ))‖ ≤ 1/4) :
      wienerEval (d.core+transversePolynomial N d.t s) (x,y)+(δ : ℂ) =
        ((A.eval x+2*B.eval x*y+C'.eval x*y^2 : ℝ) : ℂ) := by
    have hz' := hz.trans (by norm_num : (1 : ℝ)/4 ≤ 1)
    have hm (i : ℕ × ℕ) : wienerCharacter ((x : ℂ),(y : ℂ)) hz' (seriesMonomial i) =
        (x : ℂ)^i.1*(y : ℂ)^i.2 := coefficientSeriesLift_monomial ..
    rw [← wienerCharacter_eval _ hz',map_add,TransversePencilData.core,map_add,map_add,map_smul,hm,hm,
      wienerCharacter_eval,wienerCharacter_eval,hCv _ _ hz,transversePolynomial_real _ _ _ _ hz',eA,eB,eC]
    simp only [Complex.real_smul]
    dsimp only [R]
    push_cast
    ring
  apply quarter_interval_pencil_factors (M := 2) (by norm_num) (N+4) A B C' da db dc
  · intro x hx
    rw [eC]
    linarith only [(abs_le.mp (hr 2 x hx)).1,sq_nonneg x,sq_nonneg d.t]
  · intro x y hx
    by_cases hy : |y| ≤ 1/4
    · have hxy : ‖((x : ℂ),(y : ℂ))‖ ≤ 1/4 := max_le (by simpa using hx) (by simpa using hy)
      have H := congrArg Complex.re (he x y hxy)
      simp only [add_re,ofReal_re] at H
      linarith only [hn x y hxy,H]
    · rw [eA,eB,eC]
      apply transverse_quadratic_outside (D := x^2+d.t^2) (by positivity) _ _ _ (le_of_not_ge hy)
      · linarith only [(abs_le.mp (hC x hx)).1,(abs_le.mp (hr 0 x hx)).1,hδ,sq_nonneg x,sq_nonneg d.t]
      · linarith only [hr 1 x hx,sq_nonneg x,sq_nonneg d.t]
      · linarith only [(abs_le.mp (hr 2 x hx)).1,sq_nonneg x,sq_nonneg d.t]
  · intro x hx
    rw [eA,eC]
    constructor <;> linarith only [hu x hx,(abs_le.mp (hC x hx)).2,(abs_le.mp (hr 0 x hx)).2,
      (abs_le.mp (hr 2 x hx)).2,hδ']
  · intro x hx
    apply he
    apply max_le <;> rw [Complex.norm_real] <;> exact (norm_le_pi_norm x _).trans (hx.trans (by norm_num))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
