import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! The two globally nonnegative quartics used for a planar residual with
quadratic growth, at an interior minimum and at a distant minimum. -/

noncomputable section

open Set Metric Complex MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def squaredDistancePolynomial (a : Fin 2 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  (X 0-C (a 0))^2 + (X 1-C (a 1))^2

def squaredDistance (a x : Fin 2 → ℝ) := (x 0-a 0)^2+(x 1-a 1)^2

theorem squaredDistance_nonneg (a x : Fin 2 → ℝ) : 0 ≤ squaredDistance a x := by
  dsimp [squaredDistance]; positivity

@[simp] theorem eval_squaredDistance (a x : Fin 2 → ℝ) :
    eval x (squaredDistancePolynomial a)=squaredDistance a x := by
  simp [squaredDistancePolynomial,squaredDistance]

theorem squaredDistance_degree (a : Fin 2 → ℝ) : (squaredDistancePolynomial a).totalDegree ≤ 2 := by
  have H (i : Fin 2) : (X i-C (a i)).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (max_le (by simp) (by simp))
  have hpow (i : Fin 2) : ((X i-C (a i))^2).totalDegree ≤ 2 :=
    (totalDegree_pow ..).trans (by have := H i; omega)
  exact (totalDegree_add ..).trans (max_le (hpow 0) (hpow 1))

def interiorGrowthQuartic (p : MvPolynomial (Fin 2) ℝ) (a : Fin 2 → ℝ) (curv ε L : ℝ) :=
  p - C (curv/2)*squaredDistancePolynomial a + C (4*ε+curv/L)*squaredDistancePolynomial a^2

def distantGrowthQuartic (p : MvPolynomial (Fin 2) ℝ) (a : Fin 2 → ℝ) (curv ε L : ℝ) :=
  p - C curv + C (4*ε+curv/L^2)*squaredDistancePolynomial a^2

theorem growthQuartic_degrees {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree ≤ 4)
    (a : Fin 2 → ℝ) (curv ε L : ℝ) :
    (interiorGrowthQuartic p a curv ε L).totalDegree ≤ 4 ∧
    (distantGrowthQuartic p a curv ε L).totalDegree ≤ 4 := by
  have h := squaredDistance_degree a
  have h₂ : (squaredDistancePolynomial a^2).totalDegree ≤ 4 := (totalDegree_pow ..).trans (by omega)
  constructor
  · apply (totalDegree_add ..).trans (max_le ((totalDegree_sub ..).trans (max_le hp _)) _)
    · exact (totalDegree_mul ..).trans (by simpa using (show (squaredDistancePolynomial a).totalDegree ≤ 4 by omega))
    · exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using h₂)
  · apply (totalDegree_add ..).trans (max_le ((totalDegree_sub ..).trans (max_le hp (by simp))) _)
    exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using h₂)

private theorem outer_error {u ε : ℝ} (hu : 1 ≤ u) (hε : 0 ≤ ε) : ε*(1+u)^2 ≤ (4*ε)*u^2 := by
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1+u) (by linarith : 1+u ≤ 2*u) 2
  exact (mul_le_mul_of_nonneg_left h hε).trans_eq (by ring)

theorem interiorGrowthQuartic_nonneg {p : MvPolynomial (Fin 2) ℝ} {a : Fin 2 → ℝ} {curv ε L : ℝ}
    (hc : 0 ≤ curv) (hε : 0 ≤ ε) (hL : 1 ≤ L)
    (hglobal : ∀ x, -(ε*(1+squaredDistance a x)^2) ≤ eval x p)
    (hinside : ∀ x, squaredDistance a x ≤ L → curv/2*squaredDistance a x ≤ eval x p)
    (x : Fin 2 → ℝ) : 0 ≤ eval x (interiorGrowthQuartic p a curv ε L) := by
  let u := squaredDistance a x
  have hu : 0 ≤ u := squaredDistance_nonneg ..
  have hL₀ : 0 < L := by linarith
  simp only [interiorGrowthQuartic,map_add,map_sub,map_mul,map_pow,eval_C,eval_squaredDistance]
  change 0 ≤ eval x p - curv/2*u + (4*ε+curv/L)*u^2
  by_cases hh : u ≤ L
  · exact add_nonneg (sub_nonneg.mpr (hinside x hh)) (by positivity)
  have he := outer_error (hL.trans (le_of_not_ge hh)) hε
  have ht := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_of_not_ge hh) hL₀.le) (mul_nonneg hc hu)
  rw [div_self hL₀.ne'] at ht
  have heq : u/L*(curv*u) = curv/L*u^2 := by ring
  nlinarith [hglobal x,show 0 ≤ curv*u from mul_nonneg hc hu]

theorem distantGrowthQuartic_nonneg {p : MvPolynomial (Fin 2) ℝ} {a : Fin 2 → ℝ} {curv ε L : ℝ}
    (hc : 0 ≤ curv) (hε : 0 ≤ ε) (hL : 1 ≤ L)
    (hglobal : ∀ x, -(ε*(1+squaredDistance a x)^2) ≤ eval x p)
    (hinside : ∀ x, squaredDistance a x ≤ L → curv ≤ eval x p)
    (x : Fin 2 → ℝ) : 0 ≤ eval x (distantGrowthQuartic p a curv ε L) := by
  let u := squaredDistance a x
  have hu : 0 ≤ u := squaredDistance_nonneg ..
  have hL₀ : 0 < L := by linarith
  simp only [distantGrowthQuartic,map_add,map_sub,map_mul,map_pow,eval_C,eval_squaredDistance]
  change 0 ≤ eval x p - curv + (4*ε+curv/L^2)*u^2
  by_cases hh : u ≤ L
  · exact add_nonneg (sub_nonneg.mpr (hinside x hh)) (by positivity)
  have he := outer_error (hL.trans (le_of_not_ge hh)) hε
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀.le (le_of_not_ge hh) 2)
    (div_nonneg hc (sq_nonneg L))
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hL₀.ne')] at ht
  nlinarith [hglobal x]

theorem quartic_polynomial_factors {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree ≤ 4)
    (hpos : ∀ x, 0 ≤ eval x p) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hb : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 2*T → eval x p ≤ M^2) :
    ∃ m ≤ 6, LocalSquareFactors (complexPolynomialValue p) T 0 ((9*M)^2) m := by
  obtain ⟨m,hm,q,hq,he⟩ := bivariate_quartic_sos hp hpos
  refine ⟨m,hm,fun i ↦ complexPolynomialValue (q i),?_,?_⟩
  · intro i z hz
    refine ⟨analytic_complexPolynomialValue _ _,?_⟩
    have H (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 2*T) : |eval x (q i)| ≤ M := by
      have hh := hb x hx
      rw [he,map_sum] at hh
      simp only [map_pow] at hh
      have hi := (single_le_sum (s := univ) (f := fun j ↦ (eval x (q j))^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans hh
      nlinarith [sq_abs (eval x (q i)),abs_nonneg (eval x (q i))]
    have h := polynomial_chart_complex_growth (hq i) hT H hz
    apply pow_le_pow_left₀ (norm_nonneg _) _
    exact h.trans_eq (by ring)
  · intro x _
    constructor
    · intro i
      change (complexPolynomialValue (q i) (realSlice x)).im = 0
      rw [complexPolynomialValue_real]; rfl
    · simp only [complexPolynomialValue_real,Complex.ofReal_zero,add_zero,← Complex.ofReal_pow,← Complex.ofReal_sum]
      exact congrArg Complex.ofReal (by rw [he,map_sum]; simp only [map_pow])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
