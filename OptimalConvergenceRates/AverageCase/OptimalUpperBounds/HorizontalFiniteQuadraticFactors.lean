import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalDoubledCubicRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalQuadraticSliceFactors

/-! Holomorphic horizontal quadratic factors from finitely many cubic
remainders. The two copies of the scalar term share the normalization with
all two-by-two minors. -/

noncomputable section

open Set Metric
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

variable {ι : Type*} [Fintype ι]

private theorem analytic_minor_products {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
    {a b : E → ι → ℂ} (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) :
    AnalyticAt ℂ (fun w ↦ minorProducts (a w) (b w)) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  cases i with
  | inl i => exact analytic_dot ha hb
  | inr ij =>
    have H := analyticAt_pi_iff.mp ha
    have H' := analyticAt_pi_iff.mp hb
    exact ((H ij.1).mul (H' ij.2)).sub ((H ij.2).mul (H' ij.1))

theorem finite_quadratic_coefficients_analytic {z : FiniteCoefficients ι} (hz : leading z.2 ≠ 0) :
    AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ finiteQuadraticCoefficients w.1 w.2) z := by
  obtain ⟨T,A,B⟩ := division_rows_analytic hz
  have H := analytic_dot A A
  have hd : AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ minorScalars (ι := ι)
      (remainderOne w.1 w.2 ⬝ᵥ remainderOne w.1 w.2)) z := by
    apply analyticAt_pi_iff.mpr
    intro i
    cases i with
    | inl i => exact H
    | inr i => exact analyticAt_const
  have S := input_row z 3
  apply analytic_three_rows
  · exact (analytic_minor_products T B).add hd
  · exact (analytic_minor_products S B).add (analytic_minor_products T A)
  · exact analytic_minor_products S A

private theorem fixed_minor_products {a b : ι → ℂ} (ha : ∀ i, conj (a i)=a i)
    (hb : ∀ i, conj (b i)=b i) (i : Bool ⊕ (ι × ι)) : conj (minorProducts a b i)=minorProducts a b i := by
  cases i with
  | inl i => exact fixed_dot ha hb
  | inr i => simp [minorProducts,ha,hb]

private theorem finite_quadratic_coefficients_fixed {p : Fin 4 → ℂ} {r : Fin 4 → ι → ℂ}
    (hp : ∀ k, conj (p k)=p k) (hr : ∀ k i, conj (r k i)=r k i) (k : Fin 3) (i : Bool ⊕ (ι × ι)) :
    conj (finiteQuadraticCoefficients p r k i)=finiteQuadraticCoefficients p r k i := by
  obtain ⟨hs,ht,ha,hb⟩ := fixed_division_rows hp hr
  fin_cases k
  · change conj (minorProducts (quotientZero p r) (remainderZero p r) i+
      minorScalars (ι := ι) (remainderOne p r ⬝ᵥ remainderOne p r) i)=_
    rw [map_add,fixed_minor_products ht hb]
    cases i <;> simp [finiteQuadraticCoefficients,minorScalars,fixed_dot ha ha]
  · change conj (minorProducts (r 3) (remainderZero p r) i+
      minorProducts (quotientZero p r) (remainderOne p r) i)=_
    rw [map_add,fixed_minor_products (hr 3) hb,fixed_minor_products ht ha]
    rfl
  · exact fixed_minor_products (hr 3) ha i

/-- Normalize the horizontal quadratic coefficients with the stated amplitude
bound when their common scalar lies in the disk of radius one half about one. -/
theorem finite_quadratic_slices_of_bounds {B : ℝ} (z : ℂ → FiniteCoefficients ι)
    (hz : AnalyticOnNhd ℂ z (ball 0 1))
    (hreal : ∀ y : ℝ, ‖y‖ < 1 → (∀ k, conj ((z y).1 k)=(z y).1 k) ∧ ∀ k i, conj ((z y).2 k i)=(z y).2 k i)
    (hdata : ∀ y : ℂ, ‖y‖ < 1 → leading (z y).2 ≠ 0 ∧ ‖finiteQuadraticCoefficients (z y).1 (z y).2‖ ≤ B ∧
      ‖scalar (z y).1 (z y).2-1‖ < 1/2 ∧ quartic (z y).1 ∣ cubicSquareSum (z y).2) :
    ∃ q : ℂ → Fin 3 → Bool ⊕ (ι × ι) → ℂ, AnalyticOnNhd ℂ q (ball 0 1) ∧
      (∀ y : ℝ, ‖y‖ < 1 → ∀ k i, (q y k i).im=0) ∧
      (∀ y : ℂ, ‖y‖ < 1 → ‖q y‖ ≤ 2*B) ∧
      ∀ x y : ℂ, ‖y‖ < 1 → ∑ i, (q y 2 i*x^2+q y 1 i*x+q y 0 i)^2 = (quartic (z y).1).eval x := by
  let s (y : ℂ) := 2*scalar (z y).1 (z y).2
  let w (y : ℂ) := finiteQuadraticCoefficients (z y).1 (z y).2
  have hn {y : ℂ} (hy : ‖y‖ < 1) : leading (z y).2 ≠ 0 :=
    (hdata y hy).1
  apply normalize_quadratic_slices (T := 2) (by norm_num) s w (fun y ↦ (z y).1)
  · intro y hy
    exact analyticAt_const.mul ((scalar_analytic (hn (mem_ball_zero_iff.mp hy))).comp (hz y hy))
  · intro y hy
    exact (finite_quadratic_coefficients_analytic (hn (mem_ball_zero_iff.mp hy))).comp (hz y hy)
  · intro y hy
    obtain ⟨hp,hr⟩ := hreal y hy
    exact ⟨by simp only [s,map_mul,map_ofNat,(fixed_division_rows hp hr).1],finite_quadratic_coefficients_fixed hp hr⟩
  · intro y hy
    obtain ⟨_,hw,hs,_⟩ := hdata y hy
    refine ⟨hw,?_⟩
    rw [show s y-((2:ℝ):ℂ) = 2*(scalar (z y).1 (z y).2-1) by dsimp only [s]; push_cast; ring,norm_mul]
    norm_num
    linarith only [hs]
  · intro x y hy
    exact finite_quadratic_coefficients_square (hdata y hy).2.2.2 (hn hy) x

theorem finite_quadratic_slice_factors (ι : Type*) [Fintype ι] (M : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ (z : ℂ → FiniteCoefficients ι), AnalyticOnNhd ℂ z (ball 0 1) →
      (∀ y : ℝ, ‖y‖ < 1 → (∀ k, conj ((z y).1 k)=(z y).1 k) ∧ ∀ k i, conj ((z y).2 k i)=(z y).2 k i) →
      (∀ y : ℂ, ‖y‖ < 1 → ‖z y‖ ≤ M ∧ κ ≤ ‖leading (z y).2‖ ∧
        cancellationDefect (z y) ≤ ε ∧ quartic (z y).1 ∣ cubicSquareSum (z y).2) →
      ∃ q : ℂ → Fin 3 → Bool ⊕ (ι × ι) → ℂ, AnalyticOnNhd ℂ q (ball 0 1) ∧
        (∀ y : ℝ, ‖y‖ < 1 → ∀ k i, (q y k i).im=0) ∧
        (∀ y : ℂ, ‖y‖ < 1 → ‖q y‖ ≤ B) ∧
        ∀ x y : ℂ, ‖y‖ < 1 → ∑ i, (q y 2 i*x^2+q y 1 i*x+q y 0 i)^2 = (quartic (z y).1).eval x := by
  obtain ⟨ε,B,hε,hB,H⟩ := uniform_quadratic_coefficient_stability
    (fun z : FiniteCoefficients ι ↦ finiteQuadraticCoefficients z.1 z.2)
    (fun _ hz ↦ (finite_quadratic_coefficients_analytic hz).continuousAt) M hκ
  refine ⟨ε,2*B,hε,by positivity,?_⟩
  intro z hz hreal hdata
  apply finite_quadratic_slices_of_bounds z hz hreal
  intro y hy
  obtain ⟨h₁,h₂,h₃,hd⟩ := hdata y hy
  obtain ⟨hw,hs⟩ := H (z y) h₁ h₂
  exact ⟨norm_pos_iff.mp (hκ.trans_le h₂),hw,hs h₃,hd⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
