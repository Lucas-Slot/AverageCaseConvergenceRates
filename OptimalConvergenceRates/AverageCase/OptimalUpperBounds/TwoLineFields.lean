import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TwoLineMatrix
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowLineDivision

/-! Quadratic vector fields for the four mixed quintics at two shallow angular minima. -/

noncomputable section
open Matrix Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def twoLineQuartic (a b c α β : ℝ) : ℝ[X] :=
  C a*X^4+C (α*a)*X^3+C c*X^2+C (β*b)*X+C b

def quadraticField (u v w : ℝ) : ℝ[X] := C u*X^2+C v*X+C w

def twoLineFieldX (α : ℝ) (w : Fin 4 → ℝ) := quadraticField (-α*w 0/4) (w 2) (w 3)
def twoLineFieldY (β : ℝ) (w : Fin 4 → ℝ) := quadraticField (w 0) (w 1) (-β*w 3/4)

def twoLineTarget (v : Fin 4 → ℝ) : ℝ[X] :=
  C (v 0)*X^4+C (v 1)*X^3+C (v 2)*X^2+C (v 3)*X

theorem twoLineFields_division (a b c α β : ℝ) (w : Fin 4 → ℝ) :
    let q := twoLineQuartic a b c α β
    q.derivative*twoLineFieldX α w+transverseQuarticDerivative q*twoLineFieldY β w =
      twoLineTarget (twoLineMatrix a b c α β *ᵥ w) := by
  intro q
  apply Polynomial.funext
  intro x
  simp [q,twoLineQuartic,transverseQuarticDerivative,twoLineFieldX,twoLineFieldY,quadraticField,
    twoLineTarget,twoLineMatrix,twoLineBase,twoLineFirst,twoLineSecond,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ,derivative_mul,derivative_pow]
  ring

theorem quadraticField_control {u v w J : ℝ} (hu : |u| ≤ J) (hv : |v| ≤ J) (hw : |w| ≤ J) :
    (quadraticField u v w).natDegree ≤ 2 ∧ ∀ j, |(quadraticField u v w).coeff j| ≤ J := by
  let z : Fin 5 → ℝ := ![u,v,0,0,w]
  have hJ := (abs_nonneg _).trans hw
  have H (i : Fin 5) : |z i| ≤ J := by fin_cases i <;> simp [z,hu,hv,hw,hJ]
  obtain ⟨_,h₂,h₃⟩ := shallowField_coefficient_control z hJ H
  exact ⟨h₂,fun j ↦ (h₃ j).2⟩

theorem two_line_mixed_preimages {K κ : ℝ} (hK : 1 ≤ K) (hκ : 0 < κ) :
    ∃ ε C₀ : ℝ, 0 < ε ∧ 0 < C₀ ∧ ∀ {a b c α β : ℝ}, 0 ≤ a → 0 ≤ b → a+b ≤ ε →
      κ ≤ c → |c| ≤ K → |α| ≤ K → |β| ≤ K → ∀ {B : ℝ}, 0 < B →
      ∀ v : Fin 4 → ℝ, (∀ i, |v i| ≤ B) →
      ∃ U V : ℝ[X], U.natDegree ≤ 2 ∧ V.natDegree ≤ 2 ∧
        (∀ j, |U.coeff j| ≤ C₀*B ∧ |V.coeff j| ≤ C₀*B) ∧
        (twoLineQuartic a b c α β).derivative*U+
          transverseQuarticDerivative (twoLineQuartic a b c α β)*V=twoLineTarget v := by
  obtain ⟨ε,C₁,hε,hC,H⟩ := two_line_matrix_division hK hκ
  let D := C₁/κ^4
  have hD : 0 < D := div_pos hC (pow_pos hκ 4)
  have hK' := zero_lt_one.trans_le hK
  refine ⟨ε,K*D,hε,mul_pos hK' hD,?_⟩
  intro a b c α β ha hb hsum hc hck hα hβ B hB v hv
  obtain ⟨w,hw,hw'⟩ := H ha hb hsum hc hck hα hβ (fun i ↦ v i/B)
    (fun i ↦ by rw [abs_div,abs_of_pos hB]; exact (div_le_one hB).mpr (hv i))
  let z := B • w
  have hmat : twoLineMatrix a b c α β *ᵥ z=v := by
    rw [show z=B • w from rfl,Matrix.mulVec_smul,hw]
    ext i
    change B*(v i/B)=v i
    field_simp
  have hz (i) : |z i| ≤ D*B := by
    change |B*w i| ≤ _
    rw [abs_mul,abs_of_pos hB,mul_comm]
    exact mul_le_mul_of_nonneg_right (hw' i) hB.le
  let J := K*D*B
  have hz' (i) : |z i| ≤ J := by
    apply (hz i).trans
    dsimp only [J]
    nlinarith only [mul_le_mul_of_nonneg_right hK (mul_nonneg hD.le hB.le)]
  have hscale {u : ℝ} (hu : |u| ≤ K) (i : Fin 4) : |-u*z i/4| ≤ J := by
    rw [abs_div,abs_mul,abs_neg]
    norm_num
    have hh := mul_le_mul hu (hz i) (abs_nonneg _) hK'.le
    dsimp only [J]
    nlinarith only [hh,mul_nonneg hK'.le (mul_nonneg hD.le hB.le)]
  obtain ⟨hx,hx'⟩ := quadraticField_control (hscale hα 0) (hz' 2) (hz' 3)
  obtain ⟨hy,hy'⟩ := quadraticField_control (hz' 0) (hz' 1) (hscale hβ 3)
  refine ⟨twoLineFieldX α z,twoLineFieldY β z,hx,hy,fun j ↦ ⟨hx' j,hy' j⟩,?_⟩
  rw [twoLineFields_division,hmat]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
