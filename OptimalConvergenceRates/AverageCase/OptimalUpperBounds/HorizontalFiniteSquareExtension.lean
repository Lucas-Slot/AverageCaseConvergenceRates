import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalDoubledRowEstimate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalWienerSquareExtension

/-! Any fixed finite family of bounded local Wiener squares for a prepared
quartic extends to horizontal quadratic polynomials on the whole line.
The same transverse compression works for every such family. -/

noncomputable section

open Set Metric
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

abbrev QuadraticFactorIndex (ι : Type*) := Bool ⊕ ((ι ⊕ ι) × (ι ⊕ ι))

/-- A common bound for the inverse transverse width and the output coefficient
norm in the finite-family horizontal extension. -/
def horizontalExtensionCost (m M : ℝ) : ℝ :=
  let T := 2+m+M
  let D := horizontalDoubledCost T
  let K := horizontalDivisionCost (2*(T+1))
  1+2*K+(4*D*K)^4*wienerDivisionCost m M

theorem one_le_horizontalExtensionCost {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) :
    1 ≤ horizontalExtensionCost m M := by
  let T := 2+m+M
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hK := zero_le_one.trans (one_le_horizontalDivisionCost (by positivity : 0 ≤ 2*(T+1)))
  have hW : 0 ≤ wienerDivisionCost m M := by dsimp only [wienerDivisionCost]; positivity
  change 1 ≤ 1+2*horizontalDivisionCost (2*(T+1))+_ * wienerDivisionCost m M
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem horizontal_extension_cost_polynomial {ι : Type*} {N : ι → ℕ} {m M : ι → ℝ}
    (hm : CutoffPolynomialBound N m) (hM : CutoffPolynomialBound N M) :
    CutoffPolynomialBound N (fun i ↦ horizontalExtensionCost (m i) (M i)) := by
  dsimp only [horizontalExtensionCost,wienerDivisionCost]
  repeat' first | exact hm | exact hM | apply CutoffPolynomialBound.const |
    apply horizontal_division_cost_polynomial | apply horizontal_doubled_cost_polynomial |
    apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.pow

theorem finite_quartic_square_extension_controlled (ι : Type*) [Fintype ι] {M : ℝ} (hM : 0 ≤ M) :
    let B := horizontalExtensionCost (Fintype.card ι) M
    let δ := 1/B
    ∀ (F : ι → BidiskWiener) (ρ : DiskCompression)
      (p : ℂ → Fin 4 → ℂ), (∀ i, ‖F i‖ ≤ M) →
      ‖wienerAxis true (wienerSquareSum F)-seriesMonomial (4,0)‖ ≤ δ → (ρ:ℝ) ≤ δ →
      AnalyticOnNhd ℂ p (ball 0 1) → (∀ y : ℝ, ‖y‖ < 1 → ∀ k, conj (p y k)=p y k) →
      (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → wienerEval (wienerThin true ρ (wienerSquareSum F)) (x,y) =
        (quartic (p y)).eval x) →
      ∃ q : ℂ → Fin 3 → QuadraticFactorIndex ι → ℂ, AnalyticOnNhd ℂ q (ball 0 1) ∧
        (∀ y : ℝ, ‖y‖ < 1 → ∀ k i, (q y k i).im=0) ∧
        (∀ y : ℂ, ‖y‖ < 1 → ‖q y‖ ≤ B) ∧
        ∀ x y : ℂ, ‖y‖ < 1 → ∑ i, (q y 2 i*x^2+q y 1 i*x+q y 0 i)^2 = (quartic (p y)).eval x := by
  intro B δ F ρ p hF haxis hρ hp hr hpoly
  let n : ℝ := Fintype.card ι
  let T := 2+n+M
  let U := 2*(T+1)
  let D := horizontalDoubledCost T
  let K := horizontalDivisionCost U
  let b := 1/(4*D*K)
  let W := wienerDivisionCost n M
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hT : 2 ≤ T := by dsimp only [T]; linarith
  have hT₀ : 0 ≤ T := by linarith
  have hU : 2 ≤ U := by dsimp only [U]; linarith
  have hU₀ : 0 ≤ U := by linarith
  have hD₁ : 1 ≤ D := one_le_horizontalDoubledCost hT₀
  have hK₁ : 1 ≤ K := one_le_horizontalDivisionCost hU₀
  have hD := zero_lt_one.trans_le hD₁
  have hK := zero_lt_one.trans_le hK₁
  have hW : 0 < W := by dsimp only [W,wienerDivisionCost]; positivity
  have hB : 0 < B := zero_lt_one.trans_le (one_le_horizontalExtensionCost hn hM)
  have hc : n ≤ T := by dsimp only [T]; linarith
  have hb : 0 < b := by dsimp only [b]; positivity
  have hpay : K*(D*b)=1/4 := by dsimp only [b]; field_simp
  have hDb : D*b ≤ 1/4 := (le_mul_of_one_le_left (mul_nonneg hD.le hb.le) hK₁).trans_eq hpay
  have hb₁ : b ≤ 1 := (le_mul_of_one_le_left hb.le hD₁).trans (hDb.trans (by norm_num))
  obtain ⟨δ',_,hd',Hdiv⟩ := finite_wiener_cubic_data_controlled ι hM (pow_pos hb 4) (pow_le_one₀ hb.le hb₁)
  have hwB : (4*D*K)^4*W ≤ B := by
    change _ ≤ 1+2*K+(4*D*K)^4*W
    linarith
  have htol : δ ≤ δ' := by
    rw [hd']
    change 1/B ≤ b^4/W
    have hh := one_div_le_one_div_of_le (by positivity : 0 < (4*D*K)^4*W) hwB
    refine hh.trans_eq ?_
    dsimp only [b]
    rw [one_div_pow, div_div]
  obtain ⟨r,ha,hs,hd,hnear⟩ := Hdiv F ρ p hF (haxis.trans htol) (hρ.trans htol) hpoly
  let z (y : ℂ) : FiniteCoefficients ι := (p y,r y)
  have hcard : (Fintype.card (ι ⊕ ι) : ℝ) ≤ U := by
    rw [Fintype.card_sum,Nat.cast_add]
    change n+n ≤ 2*(T+1)
    linarith
  obtain ⟨q,hq,hqr,hqb,hqs⟩ := finite_quadratic_slices_of_bounds (B := K) (fun y ↦ doubledData (z y))
    (fun y hy ↦ (doubledData_analytic _).comp ((hp y hy).prod (ha y hy))) (fun y hy ↦ by
      refine ⟨hr _ hy,doubledData_fixed (hr _ hy) ?_⟩
      intro k i
      simpa using hs (y:ℂ) k i) (by
      intro y hy
      obtain ⟨h₁,h₂,h₃⟩ := quantitative_doubled_rows (axisJets F) (z y) hT hc
        ((axisJets_norm F hM hF).trans (by dsimp only [T]; linarith)) hb.le hb₁ (hnear y hy)
      have hlead : 1/2 ≤ ‖leading (doubledData (z y)).2‖ := by linarith only [h₂,hDb]
      obtain ⟨hw,hsc⟩ := quantitative_division_rows (doubledData (z y)) hU hcard h₁ hlead
        (mul_nonneg hD.le hb.le) (hDb.trans (by norm_num)) h₃
      exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hlead),hw,
        lt_of_le_of_lt (hsc.trans_eq hpay) (by norm_num),quartic_dvd_doubled_rows (hd y hy)⟩)
  have hKB : 2*K ≤ B := by
    change _ ≤ 1+2*K+(4*D*K)^4*W
    linarith only [mul_nonneg (pow_nonneg (by positivity : 0 ≤ 4*D*K) 4) hW.le]
  exact ⟨q,hq,hqr,fun y hy ↦ (hqb y hy).trans hKB,hqs⟩

theorem finite_quartic_square_extension (ι : Type*) [Fintype ι] {M : ℝ} (hM : 0 ≤ M) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ (F : ι → BidiskWiener) (ρ : DiskCompression)
      (p : ℂ → Fin 4 → ℂ), (∀ i, ‖F i‖ ≤ M) →
      ‖wienerAxis true (wienerSquareSum F)-seriesMonomial (4,0)‖ ≤ δ → (ρ:ℝ) ≤ δ →
      AnalyticOnNhd ℂ p (ball 0 1) → (∀ y : ℝ, ‖y‖ < 1 → ∀ k, conj (p y k)=p y k) →
      (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → wienerEval (wienerThin true ρ (wienerSquareSum F)) (x,y) =
        (quartic (p y)).eval x) →
      ∃ q : ℂ → Fin 3 → QuadraticFactorIndex ι → ℂ, AnalyticOnNhd ℂ q (ball 0 1) ∧
        (∀ y : ℝ, ‖y‖ < 1 → ∀ k i, (q y k i).im=0) ∧
        (∀ y : ℂ, ‖y‖ < 1 → ‖q y‖ ≤ B) ∧
        ∀ x y : ℂ, ‖y‖ < 1 → ∑ i, (q y 2 i*x^2+q y 1 i*x+q y 0 i)^2 = (quartic (p y)).eval x := by
  let B := horizontalExtensionCost (Fintype.card ι) M
  have hB : 0 < B := zero_lt_one.trans_le (one_le_horizontalExtensionCost (Nat.cast_nonneg _) hM)
  exact ⟨1/B,B,by positivity,hB,finite_quartic_square_extension_controlled ι hM⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
