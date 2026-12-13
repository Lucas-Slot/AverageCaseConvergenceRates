import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GrowthQuartics

/-! # The globally nonnegative quartic used in localized elliptic repair

Inside the comparison disk either quadratic growth or a constant shift pays for
the subtracted quartic. Outside it the elliptic fourth term absorbs the cubic. -/

noncomputable section

open MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticRepairQuartic (p : MvPolynomial (Fin 2) ℝ) (curv reserve shift : ℝ) :=
  p - C (curv/2)*squaredDistancePolynomial 0 - C reserve*(squaredDistancePolynomial 0)^2 + C shift

theorem ellipticRepairQuartic_degree {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree ≤ 4)
    (curv reserve shift : ℝ) : (ellipticRepairQuartic p curv reserve shift).totalDegree ≤ 4 := by
  have h := squaredDistance_degree (0 : Fin 2 → ℝ)
  have h₂ : (squaredDistancePolynomial 0 ^ 2).totalDegree ≤ 4 := (totalDegree_pow ..).trans (by omega)
  apply (totalDegree_add ..).trans (max_le _ (by simp))
  apply (totalDegree_sub ..).trans (max_le _ ((totalDegree_mul ..).trans (by simpa using h₂)))
  exact (totalDegree_sub ..).trans (max_le hp ((totalDegree_mul ..).trans (by simp; omega)))

def ellipticRadius (x : Fin 2 → ℝ) : ℝ := Real.sqrt (squaredDistance 0 x)

theorem ellipticRadius_sq (x : Fin 2 → ℝ) : ellipticRadius x ^ 2 = squaredDistance 0 x :=
  Real.sq_sqrt (squaredDistance_nonneg ..)

/-- The inner cost estimates apply to the real part of any analytic Taylor
remainder bounded in modulus by `E*τ*v^5` at Euclidean distance `v`. -/
theorem ellipticRepairQuartic_nonneg (p₂ p₃ p₄ : MvPolynomial (Fin 2) ℝ)
    {c B E K L U τ curv shift : ℝ} (hc : 0 < c) (hE : 0 ≤ E) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hU : 0 ≤ U) (hτ : 0 ≤ τ) (hcurv : 0 ≤ curv) (hshift : 0 ≤ shift)
    (hcubic : B ≤ c/2*L) (hsmall : K*τ*U ≤ c/2)
    (hpay : 2*(E*L^3+K*L^2)*τ*U^3 ≤ curv ∨ (E*L^5+K*L^4)*τ*U^5 ≤ shift)
    (h₂ : ∀ x, curv/2*ellipticRadius x^2 ≤ eval x p₂)
    (h₃ : ∀ x, -(B*U*ellipticRadius x^3) ≤ eval x p₃)
    (h₄ : ∀ x, c*ellipticRadius x^4 ≤ eval x p₄)
    (hcomp : ∀ x, ellipticRadius x ≤ L*U → curv*ellipticRadius x^2 ≤
      eval x p₂+eval x p₃+eval x p₄+E*τ*ellipticRadius x^5)
    (x : Fin 2 → ℝ) :
    0 ≤ eval x (ellipticRepairQuartic (p₂+p₃+p₄) curv (K*τ*U) shift) := by
  let v := ellipticRadius x
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  simp only [ellipticRepairQuartic,map_add,map_sub,map_mul,map_pow,eval_C,eval_squaredDistance,
    ← ellipticRadius_sq x]
  change 0 ≤ eval x p₂ + eval x p₃ + eval x p₄ - curv/2*v^2 - K*τ*U*(v^2)^2 + shift
  by_cases h : v ≤ L*U
  · have H := hcomp x h
    change curv*v^2 ≤ eval x p₂+eval x p₃+eval x p₄+E*τ*v^5 at H
    rcases hpay with hp | hp
    · have hcost : E*τ*v^5+K*τ*U*(v^2)^2 ≤ curv/2*v^2 := by
        calc _ = (E*τ*v^3+K*τ*U*v^2)*v^2 := by ring
             _ ≤ (E*τ*(L*U)^3+K*τ*U*(L*U)^2)*v^2 := by gcongr
             _ = ((E*L^3+K*L^2)*τ*U^3)*v^2 := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hp]) (sq_nonneg _)
      linarith only [H,hcost,hshift]
    · have hcost : E*τ*v^5+K*τ*U*(v^2)^2 ≤ shift := by
        calc _ ≤ E*τ*(L*U)^5+K*τ*U*((L*U)^2)^2 := by gcongr
             _ = (E*L^5+K*L^4)*τ*U^5 := by ring
             _ ≤ _ := hp
      linarith only [H,hcost,mul_nonneg hcurv (sq_nonneg v)]
  · have hfar : B*U ≤ (c-K*τ*U)*v := calc
      B*U ≤ (c/2*L)*U := mul_le_mul_of_nonneg_right hcubic hU
      _ = c/2*(L*U) := by ring
      _ ≤ c/2*v := mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hsmall]) hv
    have H := mul_le_mul_of_nonneg_right hfar (pow_nonneg hv 3)
    have hq := h₂ x
    have hc₃ := h₃ x
    have hc₄ := h₄ x
    change curv/2*v^2 ≤ _ at hq
    change -(B*U*v^3) ≤ _ at hc₃
    change c*v^4 ≤ _ at hc₄
    linarith only [hq,hc₃,hc₄,H,hshift]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
