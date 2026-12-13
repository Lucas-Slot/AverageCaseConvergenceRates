import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerQuartic

/-! Outside the fixed real disk the low polynomial in the thin norm is
controlled by a shallow pure quartic plus a transverse quadratic term. -/

noncomputable section
open Finset MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem thinPower_bound {r v : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (hv₁ : v ≤ 1) (k : ℕ) :
    v^k ≤ (r^2+v^2)*(1+(r^2)⁻¹*r^k) := by
  rcases k with _|k
  · simp only [pow_zero,mul_one]
    have h : r^2*(r^2)⁻¹=1 := mul_inv_cancel₀ (pow_pos hr 2).ne'
    nlinarith only [h,sq_nonneg r,sq_nonneg v,mul_nonneg (sq_nonneg v) (inv_nonneg.mpr (sq_nonneg r))]
  rcases k with _|k
  · change v^1 ≤ (r^2+v^2)*(1+(r^2)⁻¹*r^1)
    rw [pow_one,pow_one]
    have h : (r^2)⁻¹*r=r⁻¹ := by field_simp
    rw [h]
    apply (le_of_mul_le_mul_left (a := r) _ hr)
    calc r*v ≤ r^2+v^2 := by nlinarith [sq_nonneg (r-v)]
         _ ≤ r*((r^2+v^2)*(1+r⁻¹)) := by
           have he : r*((r^2+v^2)*(1+r⁻¹)) = r*(r^2+v^2)+(r^2+v^2) := by field_simp <;> ring
           rw [he]; exact le_add_of_nonneg_left (mul_nonneg hr.le (add_nonneg (sq_nonneg r) (sq_nonneg v)))
  · have H : v^(k+1+1) ≤ v^2 := pow_le_pow_of_le_one hv hv₁ (by omega)
    exact H.trans ((le_add_of_nonneg_left (sq_nonneg r)).trans (le_mul_of_one_le_right
      (add_nonneg (sq_nonneg r) (sq_nonneg v)) (by linarith only [show 0 ≤ (r^2)⁻¹*r^(k+1+1) by positivity])))

theorem thinCoordinates_apply (r t : DiskCompression) (F : BidiskWiener) (i : ℕ × ℕ) :
    thinCoordinates r t F i=thinWeight r t i*F i := by
  simp only [thinCoordinates,ContinuousLinearEquiv.equivOfInverse_apply,wienerDiagonal_apply]

def normalIndex (e : Bool) : Fin 2 := if e then 1 else 0
def tangentIndex (e : Bool) : Fin 2 := if e then 0 else 1

theorem thin_quartic_growth (e : Bool) (r t : DiskCompression) (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    (F : BidiskWiener) (x : Fin 2 → ℝ) :
    let R := max 1 ‖x‖
    let a : ℝ := if e then (r:ℝ) else (t:ℝ)
    |eval x (wienerQuartic F)| ≤ thinSize r t F*(a^2*R^4+|x (normalIndex e)|^2*R^2) := by
  intro R a
  let v := |x (normalIndex e)|/R
  let I := thinCoordinates r t
  have ha : 0 < a := by cases e <;> first | exact hr | exact ht
  have hR : 1 ≤ R := le_max_left ..
  have hR₀ := zero_lt_one.trans_le hR
  have hb (i : Fin 2) : |x i| ≤ R := (norm_le_pi_norm x i).trans (le_max_right ..)
  have hv : 0 ≤ v := div_nonneg (abs_nonneg _) hR₀.le
  have hv₁ : v ≤ 1 := (div_le_one hR₀).mpr (hb _)
  have hw (i : ℕ × ℕ) : 1+(a^2)⁻¹*a^(normalDegree e i) ≤ thinWeight r t i := by
    have hr' := r.property.1
    have ht' := t.property.1
    cases e <;> simp only [thinWeight,a,Bool.false_eq_true,ite_false,ite_true]
    · linarith only [show 0 ≤ ((r:ℝ)^2)⁻¹*(r:ℝ)^(normalDegree true i) by positivity]
    · exact le_add_of_nonneg_right (by positivity)
  have hpower (i : ℕ × ℕ) (hi : i ∈ lowPowers) :
      |x 0|^i.1*|x 1|^i.2 ≤ R^4*v^(normalDegree e i) := by
    let u (j : Fin 2) := |x j|/R
    have hu (j : Fin 2) : 0 ≤ u j := div_nonneg (abs_nonneg _) hR₀.le
    have hu₁ (j : Fin 2) : u j ≤ 1 := (div_le_one hR₀).mpr (hb _)
    have hx (j : Fin 2) : |x j|=R*u j := by dsimp [u]; field_simp
    rw [hx 0,hx 1,mul_pow,mul_pow]
    calc _ = R^(i.1+i.2)*(u 0^i.1*u 1^i.2) := by rw [pow_add]; ring
         _ ≤ _ := by
           apply mul_le_mul (pow_le_pow_right₀ hR ((mem_lowPowers _).mp hi)) _ (by positivity [hu 0,hu 1]) (by positivity)
           cases e
           · exact mul_le_of_le_one_right (pow_nonneg (hu 0) _) (pow_le_one₀ (hu 1) (hu₁ 1))
           · exact mul_le_of_le_one_left (pow_nonneg (hu 1) _) (pow_le_one₀ (hu 0) (hu₁ 0))
  let M := (a^2+v^2)*R^4
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have he (i : ℕ × ℕ) (hi : i ∈ lowPowers) : |F i| *(|x 0|^i.1*|x 1|^i.2) ≤ ‖I F i‖*M := by
    have hp := (thinPower_bound ha hv hv₁ (normalDegree e i)).trans
      (mul_le_mul_of_nonneg_left (hw i) (add_nonneg (sq_nonneg a) (sq_nonneg v)))
    have HH := mul_le_mul_of_nonneg_left ((hpower i hi).trans (mul_le_mul_of_nonneg_left hp (pow_nonneg hR₀.le 4))) (abs_nonneg (F i))
    change _ ≤ ‖thinCoordinates r t F i‖*M
    rw [thinCoordinates_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (zero_le_one.trans (thinWeight_bounds r t i).1)]
    exact HH.trans_eq (by dsimp only [M]; ring)
  simp only [wienerQuartic,map_sum,map_mul,map_pow,eval_C,eval_X]
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ i ∈ lowPowers, ‖I F i‖*M := by
         apply sum_le_sum
         intro i hi
         simpa only [abs_mul,abs_pow,mul_assoc] using he i hi
       _ ≤ ‖I F‖*M := by
         rw [← sum_mul,← (coefficient_norm_sum (I F)).tsum_eq]
         exact mul_le_mul_of_nonneg_right ((coefficient_norm_sum _).summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)) hM
       _ = _ := by rw [thinCoordinates_norm]; dsimp only [M,v]; field_simp <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
