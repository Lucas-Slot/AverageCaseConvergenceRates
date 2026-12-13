import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.InfinitesimalRotations
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.ProjectedCoefficients

/-! The projected angular and scalar columns of the coefficient Jacobian are diagonal. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan SphereBallTransfers

private theorem block_mul {h : ℕ} (T S : ℕ) (u w : Fin 3 → ℕ) (v z : Fin h → ℕ) :
    blockMonomial T u v * blockMonomial S w z = blockMonomial (T+S) (u+w) (v+z) := by
  simp [blockMonomial, monomial_mul_monomial, blockPowers_add]

private theorem pole_block (h : ℕ) (k : ℕ) :
    poleVar h^k = blockMonomial k 0 (0 : Fin h → ℕ) := by
  simp [poleVar, poleIndex, X_pow_eq_monomial, blockMonomial, blockPowers_axis]

private theorem soft_block (h : ℕ) (i : Fin 3) (k : ℕ) :
    (softVar i : MvPolynomial (Fin (4+h)) ℝ)^k = blockMonomial 0 (Pi.single i k) 0 := by
  rw [softVar, X_pow_eq_monomial, blockMonomial]
  apply congrArg (fun e : Fin (4+h) →₀ ℕ ↦ MvPolynomial.monomial e (1:ℝ))
  ext l
  refine Fin.addCases (fun t ↦ ?_) (fun j ↦ ?_) l
  · refine Fin.cases ?_ (fun j ↦ ?_) t
    · change Finsupp.single (softIndex h i) k (poleIndex h) = _
      simp [Finsupp.single_eq_of_ne (pole_ne_soft h i)]
    · change Finsupp.single (softIndex h i) k (softIndex h j) = _
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  · change Finsupp.single (softIndex h i) k (normalIndex h j) = _
    simp [Finsupp.single_eq_of_ne (normal_ne_soft h i j)]

private theorem normal_block (h : ℕ) (j : Fin h) :
    normalVar j = blockMonomial 0 0 (Pi.single j 1) := by
  change (X (normalIndex h j) : MvPolynomial (Fin (4+h)) ℝ) = _
  rw [← pow_one (X _), X_pow_eq_monomial, blockMonomial]
  apply congrArg (fun e : Fin (4+h) →₀ ℕ ↦ MvPolynomial.monomial e (1:ℝ))
  ext l
  refine Fin.addCases (fun t ↦ ?_) (fun k ↦ ?_) l
  · refine Fin.cases ?_ (fun i ↦ ?_) t
    · change Finsupp.single (normalIndex h j) 1 (poleIndex h) = _
      simp [Finsupp.single_eq_of_ne (pole_ne_normal h j)]
    · change Finsupp.single (normalIndex h j) 1 (softIndex h i) = _
      simp [Finsupp.single_eq_of_ne (soft_ne_normal h i j)]
  · change Finsupp.single (normalIndex h j) 1 (normalIndex h k) = _
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

private theorem pole_block_one (h : ℕ) : poleVar h = blockMonomial 1 0 0 := by
  simpa only [pow_one] using pole_block h 1
private theorem soft_block_one (h : ℕ) (i : Fin 3) :
    (softVar i : MvPolynomial (Fin (4+h)) ℝ) = blockMonomial 0 (Pi.single i 1) 0 := by
  simpa only [pow_one] using soft_block h i 1

private theorem block_one (h : ℕ) : blockMonomial 0 0 (0 : Fin h → ℕ) = 1 := by
  simpa only [pow_zero] using (pole_block h 0).symm

def Motion.diagonal {h : ℕ} (c : ℝ) : Motion h → ℝ
  | .constant => 1
  | .poleNormal _ | .softNormal _ _ => 2
  | .poleSoft _ => 4*c

theorem Motion.diagonal_pos {h : ℕ} {c : ℝ} (hc : 0 < c) (m : Motion h) : 0 < m.diagonal c := by
  cases m <;> simp only [diagonal] <;> positivity

theorem column_projected {h d : ℕ} (hd : 2 ≤ d) (c : ℝ) (m b : Motion h) :
    (m.column d c).coeff (monomialFinsupp (b.index (D := 2*d) (by omega))) =
      if m = b then m.diagonal c else 0 := by
  let e := monomialFinsupp (b.index (D := 2*d) (by omega))
  change (m.column d c).coeff e = _
  have H (a : Motion h) : (a.leading d).coeff e = if a = b then 1 else 0 :=
    leading_projected hd a b
  cases m with
  | constant =>
    simpa [Motion.column, Motion.leading, Motion.radialPower, Motion.polePower, Motion.soft, Motion.normal,
      Motion.diagonal, block_one] using H .constant
  | poleNormal j =>
    have H' := H (.poleNormal j)
    rw [column_poleNormal, pole_block_one, normal_block, block_mul]
    simp only [zero_add, add_zero, two_mul, MvPolynomial.coeff_add]
    change ((Motion.poleNormal j).leading d).coeff e + ((Motion.poleNormal j).leading d).coeff e = _
    rw [H']
    split_ifs <;> norm_num [Motion.diagonal]
  | softNormal i j =>
    have hz (k : Fin 3) : (sphereQuadratic (4+h)^(d-2) * (normalVar j * softVar i * softVar k^2)).coeff e = 0 := by
      rw [normal_block, soft_block h k 2, soft_block_one, block_mul, block_mul]
      simpa only [zero_add, add_zero, e] using extra_normal_projected (D := 2*d) (by omega) b (d-2) 0 i k j
    rw [column_softNormal]
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_sum, coeff_C_mul, hz,
      mul_zero, sum_const_zero, sub_zero, two_mul, MvPolynomial.coeff_add]
    rw [normal_block, soft_block_one, block_mul]
    simp only [zero_add, add_zero]
    change ((Motion.softNormal i j).leading d).coeff e + ((Motion.softNormal i j).leading d).coeff e = _
    rw [H]
    split_ifs <;> norm_num [Motion.diagonal]
  | poleSoft i =>
    rw [column_poleSoft, coeff_sum, sum_eq_single i]
    · rw [coeff_C_mul, pole_block_one, soft_block h i 2, soft_block_one, block_mul, block_mul]
      have hsum : (Pi.single i 1 : Fin 3 → ℕ) + Pi.single i 2 = Pi.single i 3 := by
        funext k
        by_cases he : k = i <;> simp [Pi.single_apply, he]
      simp only [zero_add, add_zero, hsum, softSlope, if_true]
      change (4*c) * ((Motion.poleSoft i).leading d).coeff e = _
      rw [H]
      split_ifs <;> simp [Motion.diagonal]
    · intro k _ hki
      rw [coeff_C_mul, pole_block_one, soft_block h k 2, soft_block_one, block_mul, block_mul]
      simp only [zero_add, add_zero, e, mixed_soft_projected (D := 2*d) (by omega) b (d-2) 1 (Ne.symm hki), mul_zero]
    · simp

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
