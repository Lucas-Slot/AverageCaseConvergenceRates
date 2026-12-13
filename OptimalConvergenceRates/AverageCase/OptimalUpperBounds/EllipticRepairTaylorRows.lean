import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticAnalyticTailDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalQuarticJet
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRepairQuartic

/-! The radial multiplier sends the actual cubic row into the fifth-order tail.
The bounds here retain the cubic size and the Euclidean radius independently. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ellipticRadius_nonneg (x : Fin 2 → ℝ) : 0 ≤ ellipticRadius x := Real.sqrt_nonneg _

theorem norm_le_ellipticRadius (x : Fin 2 → ℝ) : ‖x‖ ≤ ellipticRadius x := by
  apply (pi_norm_le_iff_of_nonneg (ellipticRadius_nonneg _)).mpr
  intro i
  have H := ellipticRadius_sq x
  simp only [squaredDistance,Pi.zero_apply,sub_zero] at H
  have hr := ellipticRadius_nonneg x
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) hr).mp
  rw [sq_abs,H]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem ellipticRadius_smul {s : ℝ} (hs : 0 ≤ s) (x : Fin 2 → ℝ) :
    ellipticRadius (s • x) = s * ellipticRadius x := by
  have H := ellipticRadius_sq (s • x)
  have he := ellipticRadius_sq x
  simp only [squaredDistance,Pi.zero_apply,sub_zero,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_add] at H he
  apply (sq_eq_sq₀ (ellipticRadius_nonneg _) (mul_nonneg hs (ellipticRadius_nonneg _))).mp
  rw [H,mul_pow,he]

private theorem wienerEval_shifted_monomial (v : ℕ × ℕ) (Q : BidiskWiener) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    wienerEval (wienerShift v Q) z = bidiskMonomial v z*wienerEval Q z := by
  rw [← wienerMul_monomial,wienerEval_mul _ _ hz]
  have H : wienerCharacter z hz (seriesMonomial v) = bidiskMonomial v z := coefficientSeriesLift_monomial ..
  exact congrArg (fun w ↦ w*wienerEval Q z) H

/-- A fifth-order Wiener tail is bounded by the fifth power of the distance
to the center, with the coefficient norm measured on the full unit bidisk. -/
theorem quintic_wiener_eval_norm (E : BidiskWiener) (h₀ : wienerLow E=0) {z : ℂ × ℂ}
    (hz : ‖z‖ ≤ 1) : ‖wienerEval E z‖ ≤ 6*‖E‖*‖z‖^5 := by
  obtain ⟨Q,hQ,H⟩ := quintic_wiener_quotients E
  let e := wienerCharacter z hz
  have hh := congrArg (fun F ↦ e F) H
  rw [h₀,zero_add,map_sum] at hh
  change ‖e E‖ ≤ _
  rw [← hh]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _i : Fin 6, ‖E‖*‖z‖^5 := by
            apply sum_le_sum
            intro i _
            change ‖wienerEval (wienerShift _ _) z‖ ≤ _
            rw [wienerEval_shifted_monomial _ _ hz,norm_mul,mul_comm]
            apply mul_le_mul ((wienerEval_norm _ hz).trans (hQ i)) _ (norm_nonneg _) (norm_nonneg _)
            change ‖z.1^i.val*z.2^(5-i.val)‖ ≤ _
            rw [norm_mul,norm_pow,norm_pow,show ‖z‖^5=‖z‖^i.val*‖z‖^(5-i.val) by
              rw [← pow_add,Nat.add_sub_of_le (show i.val ≤ 5 by omega)]]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) _)
              (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _) (by positivity) (by positivity)
       _ = _ := by simp; ring

/-- Polynomial realization of a single normalized real homogeneous Taylor row. -/
def ellipticRow (k : ℕ) (q : Polynomial ℝ) := wienerQuartic (homogeneousWiener k q)

theorem ellipticRow_eval {k : ℕ} (hk : k ≤ 4) (q : Polynomial ℝ) (hq : q.natDegree ≤ k)
    (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (ellipticRow k q) =
      ∑ i ∈ q.support, q.coeff i * (x 0^i * x 1^(k-i)) := by
  rw [ellipticRow,← quarticAtPoint_eval,homogeneousWiener_sum,map_sum]
  apply sum_congr rfl
  intro i hi
  have hik := (Polynomial.le_natDegree_of_mem_supp _ hi).trans hq
  rw [map_smul,quarticAtPoint_monomial _ _ (by dsimp; omega)]
  rfl

theorem ellipticRow_smul {k : ℕ} (hk : k ≤ 4) (q : Polynomial ℝ) (hq : q.natDegree ≤ k)
    (s : ℝ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval (s • x) (ellipticRow k q) = s^k*MvPolynomial.eval x (ellipticRow k q) := by
  rw [ellipticRow_eval hk q hq,ellipticRow_eval hk q hq,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hik := (Polynomial.le_natDegree_of_mem_supp _ hi).trans hq
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [show s^k=s^i*s^(k-i) by rw [← pow_add,Nat.add_sub_of_le hik]]
  ring

theorem ellipticRow_global_bound {k : ℕ} (hk : k ≤ 4) (q : Polynomial ℝ) (hq : q.natDegree ≤ k)
    (x : Fin 2 → ℝ) :
    |MvPolynomial.eval x (ellipticRow k q)| ≤ ‖homogeneousWiener k q‖ * ellipticRadius x^k := by
  by_cases h : ellipticRadius x=0
  · have hx : x=0 := norm_le_zero_iff.mp ((norm_le_ellipticRadius x).trans_eq h)
    subst x
    have H := ellipticRow_smul hk q hq 0 (0 : Fin 2 → ℝ)
    rw [zero_smul] at H
    rw [h,H,abs_mul,abs_pow,abs_zero,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [ellipticRow] using wienerQuartic_growth (homogeneousWiener k q) (0 : Fin 2 → ℝ)
  · let r := ellipticRadius x
    have hr : 0 < r := lt_of_le_of_ne (ellipticRadius_nonneg _) (Ne.symm h)
    let y := r⁻¹ • x
    have hy : ‖y‖ ≤ 1 := by
      change ‖r⁻¹ • x‖ ≤ 1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (mul_le_mul_of_nonneg_left (norm_le_ellipticRadius x) (inv_nonneg.mpr hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')
    have he : r • y = x := by simp [y,smul_smul,hr.ne']
    have hv := ellipticRow_smul hk q hq r y
    rw [he] at hv
    have H := wienerQuartic_growth (homogeneousWiener k q) y
    rw [max_eq_left hy,one_pow,mul_one] at H
    rw [hv,abs_mul,abs_pow,abs_of_pos hr,mul_comm]
    exact mul_le_mul_of_nonneg_right H (pow_nonneg hr.le _)

theorem wienerLow_shift_homogeneous {k : ℕ} (q : Polynomial ℝ) (hq : q.natDegree ≤ k)
    (v : ℕ × ℕ) (hv : 4 < v.1+v.2+k) : wienerLow (wienerShift v (homogeneousWiener k q)) = 0 := by
  rw [homogeneousWiener_sum,map_sum,map_sum]
  apply sum_eq_zero
  intro i hi
  have hik := (Polynomial.le_natDegree_of_mem_supp _ hi).trans hq
  have hhigh : ¬(v+(i,k-i)).1+(v+(i,k-i)).2 ≤ 4 := by dsimp; omega
  change ¬v.1+i+(v.2+(k-i)) ≤ 4 at hhigh
  simp [map_smul,wienerShift_monomial,wienerLow,wienerLowColumn,hhigh]

def ellipticCubicTail (q : Polynomial ℝ) : BidiskWiener :=
  wienerShift (2,0) (homogeneousWiener 3 q)+wienerShift (0,2) (homogeneousWiener 3 q)

theorem ellipticCubicTail_norm (q : Polynomial ℝ) :
    ‖ellipticCubicTail q‖ ≤ 2*‖homogeneousWiener 3 q‖ :=
  (norm_add_le ..).trans ((add_le_add (wienerShift_le ..) (wienerShift_le ..)).trans_eq (two_mul _).symm)

theorem ellipticCubicTail_low (q : Polynomial ℝ) (hq : q.natDegree ≤ 3) : wienerLow (ellipticCubicTail q)=0 := by
  rw [ellipticCubicTail,map_add,wienerLow_shift_homogeneous q hq _ (by decide),
    wienerLow_shift_homogeneous q hq _ (by decide),add_zero]

theorem ellipticCubicTail_real (q : Polynomial ℝ) (hq : q.natDegree ≤ 3) {x : Fin 2 → ℝ} (hx : ‖x‖ ≤ 1) :
    wienerEval (ellipticCubicTail q) ((x 0:ℂ),(x 1:ℂ)) =
      (squaredDistance 0 x * MvPolynomial.eval x (ellipticRow 3 q) : ℝ) := by
  let z : ℂ × ℂ := ((x 0:ℂ),(x 1:ℂ))
  have hz : ‖z‖ ≤ 1 := max_le (by simpa only [z,Complex.norm_real] using (norm_le_pi_norm x 0).trans hx)
    (by simpa only [z,Complex.norm_real] using (norm_le_pi_norm x 1).trans hx)
  let F := homogeneousWiener 3 q
  have hreal : ![z.1,z.2] = realSlice x := by funext i; fin_cases i <;> rfl
  have hh := wienerLow_eval F hz
  rw [homogeneousWiener_low (by decide : 3 ≤ 4) q hq,hreal,complexPolynomialValue_real] at hh
  change wienerCharacter z hz (ellipticCubicTail q) = _
  rw [ellipticCubicTail,map_add]
  simp only [wienerCharacter_eval,wienerEval_shifted_monomial _ _ hz]
  change bidiskMonomial (2,0) z*wienerEval F z + bidiskMonomial (0,2) z*wienerEval F z = _
  rw [hh]
  simp only [z,bidiskMonomial,squaredDistance,Pi.zero_apply,sub_zero,pow_zero,one_mul,mul_one,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow,ellipticRow,F]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
