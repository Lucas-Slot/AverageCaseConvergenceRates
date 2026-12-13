import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.RescaledFamily
import OptimalConvergenceRates.AverageCase.Kostlan.Basic

/-! The retained ordinary coefficient slots and the weight estimate on their box. -/

noncomputable section

open Finset MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open SphereBallTransfers Kostlan

def softDegree {h D : ℕ} (a : MonomialIndex (4+h) D) : ℕ :=
  ∑ i : Fin 3, (a.1 (i.succ.castAdd h)).val

def normalDegree {h D : ℕ} (a : MonomialIndex (4+h) D) : ℕ :=
  ∑ i : Fin h, (a.1 (Fin.natAdd 4 i)).val

/-- At normal degree zero omit the scalar slot and the three pure soft cubes.
At normal degree one omit the constant and linear soft slots. -/
def retained {h D : ℕ} (a : MonomialIndex (4+h) D) : Prop :=
  (normalDegree a = 0 → 0 < softDegree a ∧
    (softDegree a = 3 → ∀ i : Fin 3, (a.1 (i.succ.castAdd h)).val ≠ 3)) ∧
  (normalDegree a = 1 → 2 ≤ softDegree a)

instance {h D : ℕ} (a : MonomialIndex (4+h) D) : Decidable (retained a) :=
  by unfold retained; infer_instance

def widthExponent {h D : ℕ} (a : MonomialIndex (4+h) D) : ℕ :=
  if normalDegree a = 0 then 4 - softDegree a else 0

def coefficientBox {h D : ℕ} (η r : ℝ) : Set (Form (4+h) D) :=
  {G | ∀ a, if retained a then |G a| ≤ η * r ^ widthExponent a else G a = 0}

private theorem monomial_blocks {h D : ℕ} (a : MonomialIndex (4+h) D)
    (x : Fin (4+h) → ℝ) (hx : x ∈ sphereSet (4+h)) :
    |eval x (Kostlan.monomial a)| ≤
      Real.sqrt (softSq x) ^ softDegree a * Real.sqrt (normalSq x) ^ normalDegree a := by
  have hc := (Hypercube_mem_iff x).mp (QuarticConvergence.sphereSet_subset_hypercube hx)
  have hs (i : Fin 3) : |x (i.succ.castAdd h)| ≤ Real.sqrt (softSq x) := by
    apply (Real.le_sqrt (abs_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)).mpr
    rw [sq_abs]
    exact single_le_sum (f := fun i : Fin 3 ↦ x (i.succ.castAdd h)^2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  have hn (i : Fin h) : |x (Fin.natAdd 4 i)| ≤ Real.sqrt (normalSq x) := by
    apply (Real.le_sqrt (abs_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)).mpr
    rw [sq_abs]
    exact single_le_sum (f := fun i : Fin h ↦ x (Fin.natAdd 4 i)^2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  simp only [Kostlan.monomial, map_prod, map_pow, eval_X, abs_prod, abs_pow]
  rw [Fin.prod_univ_add, Fin.prod_univ_succ, mul_assoc]
  apply le_trans (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (abs_nonneg _) (abs_le.mpr (hc _))))
  simp only [softDegree, normalDegree, ← prod_pow_eq_pow_sum]
  apply mul_le_mul
  · exact prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hs i) _)
  · exact prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hn i) _)
  · positivity
  · positivity

private theorem soft_interpolation (r U : ℝ) (hr : 0 ≤ r) (hU : 0 ≤ U) (hU1 : U ≤ 1) (j : ℕ) :
    r^(4-j)*U^j ≤ r^4 + U^4 := by
  by_cases hj : j ≤ 4
  · rcases le_total U r with h | h
    · calc r^(4-j)*U^j ≤ r^(4-j)*r^j :=
             mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU h j) (by positivity)
           _ ≤ _ := by rw [← pow_add, Nat.sub_add_cancel hj]; exact le_add_of_nonneg_right (by positivity)
    · calc r^(4-j)*U^j ≤ U^(4-j)*U^j :=
             mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h _) (by positivity)
           _ ≤ _ := by rw [← pow_add, Nat.sub_add_cancel hj]; exact le_add_of_nonneg_left (by positivity)
  · rw [Nat.sub_eq_zero_of_le (by omega : 4 ≤ j), pow_zero, one_mul]
    exact (pow_le_pow_of_le_one hU hU1 (by omega : 4 ≤ j)).trans (le_add_of_nonneg_left (by positivity))

theorem weighted_monomial {h D : ℕ} (a : MonomialIndex (4+h) D) (ha : retained a)
    {r : ℝ} (hr : 0 ≤ r) (x : Fin (4+h) → ℝ) (hx : x ∈ sphereSet (4+h)) :
    r^widthExponent a * |eval x (Kostlan.monomial a)| ≤ perturbationWeight r x := by
  let U := Real.sqrt (softSq x)
  let V := Real.sqrt (normalSq x)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hU2 : U^2 = softSq x := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hV2 : V^2 = normalSq x := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdec : x ((0 : Fin 4).castAdd h)^2 + softSq x + normalSq x = 1 := by
    have hsum : ∑ i, x i ^ 2 = 1 := by
      change eval x (sphereQuadratic _) = 1 at hx
      simpa [sphereQuadratic] using hx
    rw [Fin.sum_univ_add, Fin.sum_univ_succ] at hsum
    exact hsum
  have hu1 : U ≤ 1 := by nlinarith [sq_nonneg (x ((0 : Fin 4).castAdd h)), sq_nonneg V]
  have hv1 : V ≤ 1 := by nlinarith [sq_nonneg (x ((0 : Fin 4).castAdd h)), sq_nonneg U]
  have hw : perturbationWeight r x = r^4 + U^4 + V^2 := by
    dsimp [perturbationWeight]
    rw [← hU2, ← hV2]
    ring
  apply (mul_le_mul_of_nonneg_left (monomial_blocks a x hx) (pow_nonneg hr _)).trans
  change r^widthExponent a * (U^softDegree a * V^normalDegree a) ≤ _
  rw [hw, widthExponent]
  split_ifs with hn
  · rw [hn, pow_zero, mul_one]
    exact (soft_interpolation r U hr hU hu1 _).trans (le_add_of_nonneg_right (sq_nonneg _))
  · rw [pow_zero, one_mul]
    by_cases hn1 : normalDegree a = 1
    · rw [hn1, pow_one]
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hU hu1 (ha.2 hn1)) hV
      nlinarith [sq_nonneg (U^2-V), sq_nonneg (r^2), sq_nonneg V, sq_nonneg (U^2)]
    · have h := mul_le_mul (pow_le_one₀ hU hu1 : U^softDegree a ≤ 1)
             (pow_le_pow_of_le_one hV hv1 (by omega : 2 ≤ normalDegree a)) (by positivity) zero_le_one
      nlinarith [sq_nonneg (U^2), sq_nonneg (r^2)]

theorem coefficientBox_weight {h D : ℕ} {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r)
    {G : Form (4+h) D} (hG : G ∈ coefficientBox η r) (x : Fin (4+h) → ℝ) (hx : x ∈ sphereSet (4+h)) :
    |eval x G.toMvPolynomial| ≤ Fintype.card (MonomialIndex (4+h) D) * η * perturbationWeight r x := by
  have hW : 0 ≤ perturbationWeight r x := by
    unfold perturbationWeight normalSq
    positivity
  simp only [Form.toMvPolynomial, map_sum, map_mul, eval_C]
  apply (abs_sum_le_sum_abs ..).trans
  calc ∑ a, |G a * eval x (Kostlan.monomial a)| ≤ ∑ _ : MonomialIndex (4+h) D, η * perturbationWeight r x := by
         apply sum_le_sum
         intro a _
         have hg := hG a
         by_cases ha : retained a
         · rw [if_pos ha] at hg
           rw [abs_mul]
           calc _ ≤ (η*r^widthExponent a)*|eval x (Kostlan.monomial a)| :=
                      mul_le_mul_of_nonneg_right hg (abs_nonneg _)
                _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (weighted_monomial a ha hr x hx) hη
         · rw [if_neg ha] at hg
           simp [hg, mul_nonneg hη hW]
       _ = _ := by simp [mul_assoc]

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
