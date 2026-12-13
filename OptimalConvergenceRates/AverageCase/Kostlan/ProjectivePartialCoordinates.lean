import OptimalConvergenceRates.AverageCase.Kostlan.RationalMixedDerivatives

/-! The density theorem for the projective Taylor block controls ordinary mixed derivatives. -/

noncomputable section

open Finset MvPolynomial
namespace OptimalConvergenceRates.AverageCase.Kostlan

theorem partialExponent_degree {n : ℕ} (l : List (Fin n)) :
    (partialExponent l).degree = l.length := by
  induction l with
  | nil => simp [partialExponent]
  | cons i l ih => simp [partialExponent, map_add, ih]

def partialJetIndex {n D q : ℕ} (hq : q ≤ D) (l : List (Fin n)) (hl : l.length ≤ q) :
    PoleJetIndex n D q :=
  let e := partialExponent l
  have he : ∑ i, e i ≤ q := by rw [← Finsupp.degree_eq_sum,partialExponent_degree]; exact hl
  ⟨poleTaylorIndex (fun i ↦ e i) (he.trans hq), by simpa using he⟩

@[simp] theorem partialJetIndex_exponent {n D q : ℕ} (hq : q ≤ D) (l : List (Fin n)) (hl : l.length ≤ q) :
    tangentExponent (partialJetIndex hq l hl).val = partialExponent l := by
  ext i
  simp [partialJetIndex]

def affineProjectiveValue {n d : ℕ} (G : Form (n+1) (2*d)) (v : Fin n → ℝ) : ℝ :=
  eval v (exponentPolynomial tangentExponent G) / (1 + ∑ i, v i^2)^d

theorem eval_rationalDenominator {n : ℕ} (d : ℕ) (x : Fin n → ℝ) (U : ChartFrame n) (w : Fin n → ℝ) :
    eval w (rationalDenominator d x U) = (1 + ∑ i, (x+U w) i^2)^d := by
  simp [rationalDenominator,eval_affinePullback]

theorem projectiveTaylorBlock_mixedPartial {n d q : ℕ} (hq : q ≤ 2*d) (G : Form (n+1) (2*d))
    (x : Fin n → ℝ) (U : ChartFrame n) (l : List (Fin n)) (hl : l.length ≤ q) :
    mixedPartial l (fun w ↦ affineProjectiveValue G (x + U w)) 0 =
      (partialMultiplicity l 0 : ℝ) * projectiveTaylorBlock hq x U G (partialJetIndex hq l hl) := by
  let a := rationalDenominator d x U
  let p := affinePullback x U (exponentPolynomial tangentExponent G)
  have ha (w) : eval w a ≠ 0 := by
    rw [show eval w a = _ from eval_rationalDenominator d x U w]
    positivity
  have H := mixedPartial_quotientJet p a ha l (by simpa only [partialExponent_degree] using hl)
  have he (w) : eval w p / eval w a = affineProjectiveValue G (x + U w) := by
    rw [show eval w a = _ from eval_rationalDenominator d x U w]
    exact congrArg (fun t ↦ t / _) (eval_affinePullback x U _ w)
  simp_rw [he] at H
  rw [H]
  congr 1
  let j := quotientJetEquiv (q := q) (a : MvPowerSeries (Fin n) ℝ) (rationalDenominator_unit d x U)
    (finiteJet n q (p : MvPowerSeries (Fin n) ℝ))
  change j.val.coeff (partialExponent l) = j.val.coeff (tangentExponent (partialJetIndex hq l hl).val)
  rw [partialJetIndex_exponent]

theorem projectiveTaylorBlock_abs_le_partial {n d q : ℕ} (hq : q ≤ 2*d) (G : Form (n+1) (2*d))
    (x : Fin n → ℝ) (U : ChartFrame n) (l : List (Fin n)) (hl : l.length ≤ q) :
    |projectiveTaylorBlock hq x U G (partialJetIndex hq l hl)| ≤
      |mixedPartial l (fun w ↦ affineProjectiveValue G (x + U w)) 0| := by
  rw [projectiveTaylorBlock_mixedPartial hq G x U l hl, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (partialMultiplicity l 0) : (0 : ℝ) ≤ _)]
  apply le_mul_of_one_le_left (abs_nonneg _)
  exact_mod_cast (show 1 ≤ partialMultiplicity l 0 from partialMultiplicity_pos l 0)

end OptimalConvergenceRates.AverageCase.Kostlan
