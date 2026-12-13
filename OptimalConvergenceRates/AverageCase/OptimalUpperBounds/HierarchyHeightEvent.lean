import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PivotHeightEvent

/-! Height tails stated for the sphere hierarchy gap itself, including
the polynomial gluing error and the finite union over pivots. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem hierarchy_height_event {k d : ℕ} (hd : 3 ≤ 2*d) :
    let n := 3+k
    ∃ (L : NNReal) (A : ℕ) (ρ D J V γ : ℝ), 0 < L ∧ L ≤ 1 ∧ 0 < ρ ∧ 0 < D ∧
      0 < J ∧ 0 < V ∧ 0 < γ ∧ ∀ {r : ℝ}, 0 < r → r ≤ (L:ℝ)/2 → ∀ s : ℕ,
      240*(A:ℝ) ≤ s*(ρ*r) → A*(2*d) ≤ s →
      let E := V*(8*(s:ℝ))^n*Real.exp (-γ*s*r)
      (∀ G : Form (n+1) (2*d), G.bwNorm ≤ 2 → sphereSOSError G.toMvPolynomial s ≤ D*r^4+E) ∧
      law (n+1) (2*d) {G | G.bwNorm ≤ 2 ∧ E < sphereSOSError G.toMvPolynomial s} ≤ ENNReal.ofReal (J*r^14) ∧
      (∀ a, r ≤ a → a ≤ 1 → law (n+1) (2*d) {G | G.bwNorm ≤ 2 ∧
        D*r^5/a+E < sphereSOSError G.toMvPolynomial s} ≤ ENNReal.ofReal (J*r^14*a^14)) := by
  intro n
  obtain ⟨L,c,B,D,J,hL,hL₁,hc,hc₁,hB,hD,hJ,H⟩ := pivot_height_incidence (k := k) hd
  obtain ⟨A,C₀,c₀,hA,hC,hc₀,hglue⟩ := gap_le_of_chart_heights (n := n) (by dsimp [n]; omega)
  let ρ := (1/((n:ℝ)+1))*c/4
  let K := Form.coefficientRadiusBound (n+1) (2*d)
  have hK : 0 < K := Form.coefficientRadiusBound_pos ..
  let N := n+7
  let V := C₀*(4*K+D+3*((N:ℝ)*B+D))
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨L,A,ρ,D,J,V,c₀*ρ,hL,hL₁,hρ,hD,hJ,hV,mul_pos hc₀ hρ,?_⟩
  intro r hr hrL s hs hs' E
  obtain ⟨hdet,hzero,htail⟩ := H hr hrL
  have hr₁ : r ≤ 1 := by have : (L:ℝ) ≤ 1 := hL₁; linarith
  have hr' : c*r ≤ 1 := mul_le_one₀ hc₁ hr.le hr₁
  have heq : (1/((n:ℝ)+1))*(c*r)/4 = ρ*r := by dsimp [ρ]; ring
  have bound (G : Form (n+1) (2*d)) (hG : G.bwNorm ≤ 2) {a : ℝ} (ha : 0 ≤ a) (haD : a ≤ D)
      (hF : chartHeightsBounded G (c*r) a B N) : sphereSOSError G.toMvPolynomial s ≤ a+E := by
    have hh := hglue G (mul_pos hc hr) hr' ha hB₀ (heq ▸ hs) hs' hF
    rw [heq] at hh
    have hcoeff : G.coeffL1 ≤ 2*K := G.coeffL1_le_bwNorm_mul_coefficientRadiusBound.trans
      (mul_le_mul_of_nonneg_right hG hK.le)
    apply hh.trans
    apply add_le_add le_rfl
    change _ ≤ (C₀*(4*K+D+3*((N:ℝ)*B+D)))*(8*(s:ℝ))^n*Real.exp (-(c₀*ρ)*s*r)
    rw [show -(c₀*ρ)*(s:ℝ)*r = -c₀*s*(ρ*r) by ring]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [mul_right_comm C₀]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith
  refine ⟨fun G hG ↦ bound G hG (by positivity) (mul_le_of_le_one_right hD.le (pow_le_one₀ hr.le hr₁)) (hdet G hG),?_,?_⟩
  · apply le_trans _ hzero
    apply measure_mono
    rintro G ⟨hG,hh⟩
    exact ⟨hG,fun hf ↦ hh.not_ge (by simpa only [zero_add] using bound G hG le_rfl hD.le hf)⟩
  · intro a hra ha₁
    have ha := hr.trans_le hra
    have hb : D*r^5/a ≤ D := by
      apply (div_le_iff₀ ha).mpr
      have hp : r^5 ≤ r := by simpa only [pow_one] using pow_le_pow_of_le_one hr.le hr₁ (by decide : 1 ≤ 5)
      exact mul_le_mul_of_nonneg_left (hp.trans hra) hD.le
    apply le_trans _ (htail a hra ha₁)
    apply measure_mono
    rintro G ⟨hG,hh⟩
    exact ⟨hG,fun hf ↦ hh.not_ge (bound G hG (by positivity) hb hf)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
