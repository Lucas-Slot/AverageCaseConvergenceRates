import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCubicSquareReduction

/-! Quadratic cancellation for any finite number of horizontal factors.
Lagrange's identity gives a pair of scalar squares and the squares of all
two-by-two minors. -/

noncomputable section

open Polynomial Finset

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

section Ring

variable {ι R : Type*} [Fintype ι] [CommRing R]

private theorem sum_pair_products (a b : ι → R) :
    (∑ i, ∑ j, a i*b j) = (∑ i, a i)*(∑ j, b j) := by
  simp only [← mul_sum, ← sum_mul]

theorem sum_squared_minors (s v : ι → R) :
    (∑ i, ∑ j, (s i*v j-s j*v i)^2) =
      2*((s ⬝ᵥ s)*(v ⬝ᵥ v)-(s ⬝ᵥ v)^2) := by
  calc _ = ∑ i, ∑ j, ((s i*s i)*(v j*v j)+(v i*v i)*(s j*s j)-2*((s i*v i)*(s j*v j))) := by
             apply sum_congr rfl
             intro i _
             apply sum_congr rfl
             intro j _
             ring
       _ = _ := by
             simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_pair_products,dotProduct]
             simp only [← sum_mul]
             ring

/-- Two copies of the dot product, followed by all minors of two rows. -/
def minorProducts (s v : ι → R) : Bool ⊕ (ι × ι) → R :=
  Sum.elim (fun _ ↦ s ⬝ᵥ v) (fun ij ↦ s ij.1*v ij.2-s ij.2*v ij.1)

def minorScalars (d : R) : Bool ⊕ (ι × ι) → R :=
  Sum.elim (fun _ ↦ d) (fun _ ↦ 0)

private theorem minor_products_norm (s v : ι → R) (d : R) :
    (∑ i, ((minorProducts s v + minorScalars (ι := ι) d) i)^2) =
      2*((s ⬝ᵥ s)*(v ⬝ᵥ v)+2*d*(s ⬝ᵥ v)+d^2) := by
  rw [Fintype.sum_sum_type]
  simp only [Pi.add_apply,minorProducts,minorScalars,Sum.elim_inl,Sum.elim_inr,add_zero,
    Fintype.sum_prod_type, Fintype.sum_bool, sum_squared_minors]
  ring

private theorem expand_row_square (h : R) (s v : ι → R) :
    (∑ i, (h*s i+v i)^2) = h*(h*(s ⬝ᵥ s)+2*(s ⬝ᵥ v))+(v ⬝ᵥ v) := by
  calc _ = ∑ i, (h^2*(s i*s i)+(2*h)*(s i*v i)+v i*v i) :=
             sum_congr rfl (fun i _ ↦ by ring)
       _ = _ := by simp only [sum_add_distrib,←mul_sum,dotProduct]; ring

end Ring

section Field

variable {ι K : Type*} [Fintype ι] [Field K]

private theorem sum_line_squares (a b : ι → K) :
    (∑ i, (C (a i)*X+C (b i))^2) =
      C (a ⬝ᵥ a)*X^2+C (2*(a ⬝ᵥ b))*X+C (b ⬝ᵥ b) := by
  calc _ = ∑ i, (C (a i*a i)*X^2+C (2*(a i*b i))*X+C (b i*b i)) := by
             apply sum_congr rfl
             intro i _
             simp only [map_mul,map_ofNat]
             ring
       _ = _ := by simp only [dotProduct,mul_sum,map_sum,sum_add_distrib,sum_mul]

private theorem line_square_quotient {a b : ι → K} {u v : K}
    (hd : (X^2+C u*X+C v) ∣ ∑ i, (C (a i)*X+C (b i))^2) :
    (∑ i, (C (a i)*X+C (b i))^2) = (X^2+C u*X+C v)*C (a ⬝ᵥ a) := by
  let h : K[X] := X^2+C u*X+C v
  let l := 2*(a ⬝ᵥ b)-u*(a ⬝ᵥ a)
  let k := (b ⬝ᵥ b)-v*(a ⬝ᵥ a)
  have he : (∑ i, (C (a i)*X+C (b i))^2)-h*C (a ⬝ᵥ a) = C l*X+C k := by
    rw [sum_line_squares]
    simp only [l,k,h,map_sub,map_mul,map_ofNat]
    ring
  have hdiv : h ∣ C l*X+C k := he ▸ dvd_sub hd (dvd_mul_right h _)
  have hdeg : h.natDegree = 2 := by
    simpa [h] using Polynomial.natDegree_quadratic (b:=u) (c:=v) (one_ne_zero : (1:K) ≠ 0)
  apply sub_eq_zero.mp
  rw [he]
  apply eq_zero_of_dvd_of_natDegree_lt hdiv
  rw [hdeg]
  exact (natDegree_linear_le (a:=l) (b:=k)).trans_lt (by decide)

theorem finite_quadratic_square_cancellation {u v c : K} {P : K[X]}
    (s t a b : ι → K) :
    let h : K[X] := X^2+C u*X+C v
    let S (i : ι) := C (s i)*X+C (t i)
    let V (i : ι) := C (a i)*X+C (b i)
    let d := a ⬝ᵥ a
    (∑ i, (h*S i+V i)^2) = h*C c*P →
      (∑ i, ((minorProducts S V + minorScalars (ι := ι) (C d)) i)^2) = C (2*d*c)*P := by
  intro h S V d hp
  have hdeg : h.natDegree = 2 := by
    simpa [h] using Polynomial.natDegree_quadratic (b:=u) (c:=v) (one_ne_zero : (1:K) ≠ 0)
  have hh : h ≠ 0 := fun he ↦ by simp [he] at hdeg
  rw [expand_row_square] at hp
  have hdot : (∑ i, (V i)^2) = V ⬝ᵥ V := by simp only [dotProduct,pow_two]
  have hdvd : h ∣ ∑ i, (V i)^2 :=
    ⟨C c*P-(h*(S ⬝ᵥ S)+2*(S ⬝ᵥ V)),by rw [hdot]; linear_combination hp⟩
  have hv : V ⬝ᵥ V = h*C d :=
    hdot.symm.trans (line_square_quotient (u := u) (v := v) (a := a) (b := b) hdvd)
  rw [hv,←mul_add,mul_assoc] at hp
  have hquot := mul_left_cancel₀ hh hp
  rw [minor_products_norm,map_mul,map_mul,map_ofNat,hv]
  linear_combination 2*C d*hquot

end Field

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
