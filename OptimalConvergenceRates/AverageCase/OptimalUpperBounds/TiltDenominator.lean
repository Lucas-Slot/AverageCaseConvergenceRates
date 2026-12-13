import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ExactTiltRatio

/-! The leading part of the denominator in an arbitrary translated affine
frame is the power of the squared norm of its linear displacement. -/

noncomputable section

open Finset MvPolynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem leading_quadratic_power {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ 1)
    (hq : q.IsHomogeneous 2) (d : ℕ) :
    homogeneousComponent (2*d) ((p+q)^d) = q^d := by
  have hb : (p+q).totalDegree ≤ 2 := (totalDegree_add ..).trans (max_le (by omega) hq.totalDegree_le)
  have he (k : ℕ) : ((p+q)^(k+1)-q^(k+1)).totalDegree ≤ 2*k+1 := by
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      have h : (p+q)^(k+1+1)-q^(k+1+1) = ((p+q)^(k+1)-q^(k+1))*(p+q)+q^(k+1)*p := by ring
      rw [h]
      apply (totalDegree_add ..).trans (max_le _ _)
      · exact (totalDegree_mul ..).trans (by omega)
      · have hh := (hq.pow (k+1)).totalDegree_le
        exact (totalDegree_mul ..).trans (by omega)
  cases d with
  | zero => simpa using homogeneousComponent_eq_self (isHomogeneous_one (σ := Fin n) (R := ℝ))
  | succ k =>
    have hz := homogeneousComponent_eq_zero (φ := (p+q)^(k+1)-q^(k+1)) (n := 2*(k+1)) (by have := he k; omega)
    rw [map_sub,homogeneousComponent_eq_self (hq.pow (k+1)),sub_eq_zero] at hz
    exact hz

def tiltLinearForm {n : ℕ} (U : ChartFrame n) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∑ j, C (U (Pi.single j 1) i)*X j

theorem tiltLinearForm_eval {n : ℕ} (U : ChartFrame n) (i : Fin n) (w : Fin n → ℝ) :
    eval w (tiltLinearForm U i)=U w i := by
  have he : w=∑ j, w j • Pi.single j (1:ℝ) := by ext j; simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [he,map_sum]
  simp [tiltLinearForm,Finset.sum_apply,smul_eq_mul,mul_comm]

theorem rationalDenominator_leading {n : ℕ} (x : Fin n → ℝ) (U : ChartFrame n) (d : ℕ) :
    homogeneousComponent (2*d) (rationalDenominator d x U) = (∑ i, (tiltLinearForm U i)^2)^d := by
  let q := ∑ i, (tiltLinearForm U i)^2
  let p := 1+∑ i, (C (x i)^2 + C (2*x i)*tiltLinearForm U i)
  have hlin (i : Fin n) : (tiltLinearForm U i).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun j _ ↦ isHomogeneous_C_mul_X ..)
  have hq : q.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ (fun i _ ↦ (hlin i).pow 2)
  have hp : p.totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans (max_le (by simp) _)
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_add ..).trans (max_le _ ((hlin i).C_mul _).totalDegree_le)
    exact (totalDegree_pow ..).trans (by simp only [totalDegree_C,mul_zero,zero_mul]; decide)
  have haf : rationalDenominator d x U=(p+q)^d := by
    rw [rationalDenominator,map_pow]
    congr 1
    simp only [map_add,map_one,map_sum,map_pow,affinePullback,aeval_X]
    change 1+∑ i, (C (x i)+tiltLinearForm U i)^2=p+q
    dsimp only [p,q]
    rw [add_assoc,← sum_add_distrib]
    apply congrArg (1+·)
    apply sum_congr rfl
    intro i _
    rw [map_mul,show (C (2:ℝ) : MvPolynomial (Fin n) ℝ)=2 by exact map_ofNat C 2]
    ring
  rw [haf,leading_quadratic_power p q hp hq]

theorem exactTiltCoordinate_physical {n d : ℕ} (hd : 1 ≤ 2*d) (x : Fin n → ℝ) (U : ChartFrame n)
    (i : Fin n) (w : Fin n → ℝ) :
    exactTiltCoordinate hd x U i w =
      w i*(1-((∑ j, (U w j)^2)/(1+∑ j, (x j+U w j)^2))^d) := by
  rw [exactTiltCoordinate_ratio hd x U i w,rationalDenominator_leading]
  simp only [map_pow,map_sum,tiltLinearForm_eval,rationalDenominator,eval_affinePullback,
    map_add,map_one,eval_X,Pi.add_apply,div_pow]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
