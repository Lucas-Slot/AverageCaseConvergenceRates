import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalFiniteSquareCancellation

/-! Quadratic coefficients for a finite sum of cubics whose squared norm
is divisible by the prepared monic quartic. -/

noncomputable section

open Polynomial Finset

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

variable {ι K : Type*} [Fintype ι] [Field K]

def cubicSquareSum (r : Fin 4 → ι → K) : K[X] := ∑ i, (cubic (fun k ↦ r k i))^2

private theorem sum_cubic_rows (s : ι → Fin 4 → K) :
    (∑ i, cubic (s i)) = cubic (fun k ↦ ∑ i, s i k) := by
  simp only [cubic,map_sum,sum_mul,sum_add_distrib]

private theorem finite_cubic_quotient {p : Fin 4 → K} {r : Fin 4 → ι → K}
    (hd : quartic p ∣ cubicSquareSum r) :
    cubicSquareSum r = quartic p*(C (leading r)*X^2+C (middle p r)*X+C (constant p r)) := by
  let a i := r 3 i*r 3 i
  let b i := 2*(r 3 i*r 2 i)-a i*p 3
  let d i := r 2 i*r 2 i+2*(r 3 i*r 1 i)-b i*p 3-a i*p 2
  let v (i : ι) : Fin 4 → K := ![r 0 i*r 0 i-p 0*d i,
    2*(r 1 i*r 0 i)-p 1*d i-p 0*b i,
    r 1 i*r 1 i+2*(r 2 i*r 0 i)-p 2*d i-p 1*b i-p 0*a i,
    2*(r 3 i*r 0 i+r 2 i*r 1 i)-p 3*d i-p 2*b i-p 1*a i]
  let q i := C (a i)*X^2+C (b i)*X+C (d i)
  have he (i : ι) : (cubic (fun k ↦ r k i))^2-quartic p*q i = cubic (v i) := by
    simp [cubic,quartic,v,q,a,b,d,map_ofNat]
    ring
  have ha : leading r=∑ i, a i := rfl
  have hb : middle p r=∑ i, b i := by simp only [middle,ha,dotProduct,b,mul_sum,sum_mul,sum_sub_distrib]
  have hc : constant p r=∑ i, d i := by
    simp only [constant,ha,hb,dotProduct,d,mul_sum,sum_mul,sum_sub_distrib,sum_add_distrib]
  have hq : C (leading r)*X^2+C (middle p r)*X+C (constant p r)=∑ i, q i := by
    simp only [ha,hb,hc,q,map_sum,sum_mul,sum_add_distrib]
  have hrem : cubicSquareSum r-quartic p*(C (leading r)*X^2+C (middle p r)*X+C (constant p r)) =
      cubic (fun k ↦ ∑ i, v i k) := by
    rw [hq,cubicSquareSum,mul_sum,←sum_sub_distrib,←sum_cubic_rows]
    exact sum_congr rfl fun i _ ↦ he i
  apply sub_eq_zero.mp
  rw [hrem]
  have hdvd := dvd_sub hd (dvd_mul_right (quartic p) (C (leading r)*X^2+C (middle p r)*X+C (constant p r)))
  rw [hrem] at hdvd
  apply eq_zero_of_dvd_of_natDegree_lt hdvd
  rw [quartic_natDegree]
  exact (natDegree_cubic_le ..).trans_lt (by decide : 3 < 4)

def finiteQuadraticCoefficients (p : Fin 4 → K) (r : Fin 4 → ι → K) : Fin 3 → Bool ⊕ (ι × ι) → K :=
  let s := r 3
  let t := quotientZero p r
  let a := remainderOne p r
  let b := remainderZero p r
  ![minorProducts t b+minorScalars (ι := ι) (a ⬝ᵥ a),minorProducts s b+minorProducts t a,minorProducts s a]

private theorem dot_linear_values (s t a b : ι → K) (x : K) :
    (∑ i, (s i*x+t i)*(a i*x+b i)) =
      (s ⬝ᵥ a)*x^2+((s ⬝ᵥ b)+(t ⬝ᵥ a))*x+(t ⬝ᵥ b) := by
  simp only [dotProduct,add_mul,sum_mul,←sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- The output squares represent twice the scalar `scalar p r` times the
quartic. Each output is quadratic in the horizontal variable. -/
theorem finite_quadratic_coefficients_square {p : Fin 4 → K} {r : Fin 4 → ι → K}
    (hd : quartic p ∣ cubicSquareSum r) (hc : leading r ≠ 0) (x : K) :
    let w := finiteQuadraticCoefficients p r
    ∑ i, (w 2 i*x^2+w 1 i*x+w 0 i)^2 = (2*scalar p r)*(quartic p).eval x := by
  intro w
  let s := r 3
  let t := quotientZero p r
  let a := remainderOne p r
  let b := remainderZero p r
  let h : K[X] := X^2+C (linearCoeff p r)*X+C (constantCoeff p r)
  let S i := C (s i)*X+C (t i)
  let V i := C (a i)*X+C (b i)
  have hdiv (i : ι) : h*S i+V i=cubic (fun k ↦ r k i) := by
    simp only [h,S,V,s,t,a,b,cubic,quotientZero,remainderOne,remainderZero,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul]
    ring
  have hh : h*C (leading r) = C (leading r)*X^2+C (middle p r)*X+C (constant p r) := by
    rw [show h=X^2+C (linearCoeff p r)*X+C (constantCoeff p r) from rfl,add_mul,add_mul,
      mul_right_comm (C (linearCoeff p r)),←C_mul,←C_mul,linearCoeff,constantCoeff,
      div_mul_cancel₀ _ hc,div_mul_cancel₀ _ hc]
    ring
  have H := finite_quadratic_square_cancellation (u:=linearCoeff p r) (v:=constantCoeff p r)
    (c:=leading r) (P:=quartic p) s t a b (by
      change ∑ i, (h*S i+V i)^2 = h*C (leading r)*quartic p
      simp only [hdiv]
      exact (finite_cubic_quotient hd).trans (by rw [hh]; ring))
  have he (i : Bool ⊕ (ι × ι)) : ((minorProducts S V + minorScalars (ι := ι) (C (a ⬝ᵥ a))) i).eval x =
      w 2 i*x^2+w 1 i*x+w 0 i := by
    cases i with
    | inl i =>
      change (S ⬝ᵥ V+C (a ⬝ᵥ a)).eval x =
        (s ⬝ᵥ a)*x^2+((s ⬝ᵥ b)+(t ⬝ᵥ a))*x+((t ⬝ᵥ b)+(a ⬝ᵥ a))
      simp only [dotProduct,S,V,eval_add,eval_finsetSum,eval_mul,eval_C,eval_X]
      rw [dot_linear_values s t a b x]
      simp only [dotProduct]
      ring
    | inr ij =>
      simp [w,finiteQuadraticCoefficients,minorProducts,minorScalars,S,V,s,t,a,b]
      ring
  have Hx := congrArg (Polynomial.eval x) H
  change (∑ i, ((minorProducts S V+minorScalars (ι := ι) (C (a ⬝ᵥ a))) i)^2).eval x =
    (C (2*(a ⬝ᵥ a)*leading r)*quartic p).eval x at Hx
  simp only [eval_finsetSum,eval_pow,he,eval_mul,eval_C] at Hx
  simpa only [scalar,←mul_assoc] using Hx

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
