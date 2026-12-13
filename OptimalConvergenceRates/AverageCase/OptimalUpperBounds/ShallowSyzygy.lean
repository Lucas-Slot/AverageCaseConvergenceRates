import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowLineDivision

/-! The expensive preimage of the pure quintic is tangent to the shallow
line. Its transverse component has no pure quadratic coefficient. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def shallowSyzygyX (a b c : ℝ) : ℝ[X] := C (2*a)*X^2+C (3*b)*X+C (4*c)
def shallowSyzygyY (a b : ℝ) : ℝ[X] := -(C (2*a)*X+C b)

theorem shallow_syzygy_identity (m a b c : ℝ) :
    (shallowQuartic m a b c).derivative*shallowSyzygyX a b c+
      transverseQuarticDerivative (shallowQuartic m a b c)*shallowSyzygyY a b =
      C (8*a*m)*X^5 + C (12*b*m)*X^4 + C (16*c*m)*X^3 := by
  simp [shallowQuartic,shallowSyzygyX,shallowSyzygyY,transverseQuarticDerivative,
    derivative_mul,derivative_pow,Polynomial.C_ofNat]
  ring

theorem shallow_pure_preimage {m a b c : ℝ} (ha : a ≠ 0) (hm : m ≠ 0)
    (u₄ v₄ u₃ v₃ : ℝ[X])
    (h₄ : (shallowQuartic m a b c).derivative*u₄+transverseQuarticDerivative (shallowQuartic m a b c)*v₄=X^4)
    (h₃ : (shallowQuartic m a b c).derivative*u₃+transverseQuarticDerivative (shallowQuartic m a b c)*v₃=X^3) :
    let q := shallowQuartic m a b c
    let u := -(C (3*b/(2*a))*u₄+C (2*c/a)*u₃)
    let v := -(C (3*b/(2*a))*v₄+C (2*c/a)*v₃)
    let s := C ((8*a)⁻¹)*shallowSyzygyX a b c
    let t := C ((8*a)⁻¹)*shallowSyzygyY a b
    q.derivative*(u+C m⁻¹*s)+transverseQuarticDerivative q*(v+C m⁻¹*t)=X^5 := by
  intro q u v s t
  let α := 3*b/(2*a)
  let β := 2*c/a
  have he : C m⁻¹ * C ((8*a)⁻¹) * (C (8*a*m)*X^5 + C (12*b*m)*X^4 + C (16*c*m)*X^3) =
      X^5 + C α*X^4+C β*X^3 := by
    have H₅ : m⁻¹*(8*a)⁻¹*(8*a*m)=1 := by field_simp
    have H₄ : m⁻¹*(8*a)⁻¹*(12*b*m)=α := by dsimp [α]; field_simp <;> ring
    have H₃ : m⁻¹*(8*a)⁻¹*(16*c*m)=β := by dsimp [β]; field_simp <;> ring
    simp only [mul_add,← mul_assoc,← map_mul,H₅,H₄,H₃,map_one,one_mul]
  calc _ = C m⁻¹*C ((8*a)⁻¹)*(q.derivative*shallowSyzygyX a b c+transverseQuarticDerivative q*shallowSyzygyY a b) -
         C α*(q.derivative*u₄+transverseQuarticDerivative q*v₄)-C β*(q.derivative*u₃+transverseQuarticDerivative q*v₃) := by
           dsimp [u,v,s,t,α,β]; ring
       _ = _ := by rw [shallow_syzygy_identity,h₄,h₃,he]; ring

theorem shallow_syzygy_bounds {a b c η K : ℝ} (hK : 1 ≤ K) (hη : 0 < η) (ha : η ≤ a)
    (ha' : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K) :
    let s := C ((8*a)⁻¹)*shallowSyzygyX a b c
    let t := C ((8*a)⁻¹)*shallowSyzygyY a b
    s.natDegree ≤ 2 ∧ t.natDegree ≤ 1 ∧ ∀ j, |s.coeff j| ≤ K/η ∧ |t.coeff j| ≤ K/η := by
  intro s t
  let u := ![2*a,3*b,0,0,4*c]
  let v := ![0,0,-(2*a),-b,0]
  have hK' := zero_le_one.trans hK
  have hU (i : Fin 5) : |u i| ≤ 4*K := by fin_cases i <;> simp [u,abs_mul] <;> linarith
  have hV (i : Fin 5) : |v i| ≤ 4*K := by fin_cases i <;> simp [v,abs_mul] <;> linarith
  obtain ⟨_,hy,H⟩ := shallowField_coefficient_control u (by positivity) hU
  obtain ⟨hx,_,G⟩ := shallowField_coefficient_control v (by positivity) hV
  have he : shallowSyzygyX a b c=shallowFieldY u := by simp [shallowSyzygyX,shallowFieldY,u]
  have h'e : shallowSyzygyY a b=shallowFieldX v := by simp [shallowSyzygyY,shallowFieldX,v]; ring
  have bound (z : ℝ) (hz : |z| ≤ 4*K) : |(8*a)⁻¹*z| ≤ K/η := by
    rw [abs_mul,abs_inv,abs_of_pos (mul_pos (by norm_num) (hη.trans_le ha)),mul_comm,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity [hη.trans_le ha]) hη).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hz hη.le,mul_le_mul_of_nonneg_left ha hK',mul_nonneg hK' hη.le]
  refine ⟨(natDegree_C_mul_le ..).trans (he ▸ hy),(natDegree_C_mul_le ..).trans (h'e ▸ hx),?_⟩
  intro j
  simp only [s,t,coeff_C_mul,he,h'e]
  exact ⟨bound _ (H j).2,bound _ (G j).1⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
