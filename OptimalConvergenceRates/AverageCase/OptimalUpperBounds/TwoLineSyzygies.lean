import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TwoLineFields

/-! The two pure-quintic vector fields and their values on the opposite axis. -/

noncomputable section
open Matrix Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def twoLineSyzygyX (side : Bool) (a b c α β : ℝ) :=
  if side then quadraticField (2*c) (3*β*b) (4*b) else quadraticField (-α*a) (-2*c) 0
def twoLineSyzygyY (side : Bool) (a b c α β : ℝ) :=
  if side then quadraticField 0 (-2*c) (-β*b) else quadraticField (4*a) (3*α*a) (2*c)
def twoLineCorrection (side : Bool) (a b c α β : ℝ) : Fin 4 → ℝ :=
  if side then ![-(12*β*b+4*α*c),-(16*b+8*α*β*b),-(12*α*b),0]
  else ![0,-(12*β*a),-(16*a+8*β*α*a),-(12*α*a+4*β*c)]

theorem twoLineSyzygy_identity (side : Bool) (a b c α β : ℝ) :
    let q := twoLineQuartic a b c α β
    q.derivative*twoLineSyzygyX side a b c α β+transverseQuarticDerivative q*twoLineSyzygyY side a b c α β =
      C (if side then a else b)*(C (8*c)*X^(if side then 5 else 0)-
        twoLineTarget (twoLineCorrection side a b c α β)) := by
  intro q
  apply Polynomial.funext
  intro x
  cases side <;> simp [q,twoLineQuartic,twoLineSyzygyX,twoLineSyzygyY,quadraticField,twoLineTarget,
    twoLineCorrection,transverseQuarticDerivative,derivative_mul,derivative_pow] <;> ring

theorem twoLineSyzygy_values (side : Bool) (a b c α β : ℝ) :
    let u := twoLineSyzygyX side a b c α β
    let v := twoLineSyzygyY side a b c α β
    (u.coeff 2,v.coeff 2)=(if side then (2*c,0) else (-α*a,4*a)) ∧
    (u.coeff 0,v.coeff 0)=(if side then (4*b,-β*b) else (0,2*c)) := by
  cases side <;> simp [twoLineSyzygyX,twoLineSyzygyY,quadraticField,mul_assoc,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

theorem twoLineSyzygy_bounds {a b c α β K : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) (hc : |c| ≤ K) (hα : |α| ≤ K) (hβ : |β| ≤ K)
    (side : Bool) :
    let u := twoLineSyzygyX side a b c α β
    let v := twoLineSyzygyY side a b c α β
    u.natDegree ≤ 2 ∧ v.natDegree ≤ 2 ∧ (∀ j, |u.coeff j| ≤ 4*K ∧ |v.coeff j| ≤ 4*K) ∧
      ∀ i, |twoLineCorrection side a b c α β i| ≤ 32*K^2 := by
  have hK' := zero_le_one.trans hK
  have ha' := abs_of_nonneg ha
  have hb' := abs_of_nonneg hb
  have haK {t : ℝ} (ht : |t| ≤ K) : |t| * a ≤ K :=
    (mul_le_of_le_one_right (abs_nonneg _) ha₁).trans ht
  have hbK {t : ℝ} (ht : |t| ≤ K) : |t| * b ≤ K :=
    (mul_le_of_le_one_right (abs_nonneg _) hb₁).trans ht
  have h₁ := haK hα
  have h₂ := haK hβ
  have h₃ := hbK hα
  have h₄ := hbK hβ
  have h₅ := mul_le_mul hα hc (abs_nonneg _) hK'
  have h₆ := mul_le_mul hβ hc (abs_nonneg _) hK'
  have h₇ := mul_le_mul hα h₄ (mul_nonneg (abs_nonneg _) hb) hK'
  have h₈ := mul_le_mul hβ h₁ (mul_nonneg (abs_nonneg _) ha) hK'
  have hK₂ : K ≤ K^2 := by nlinarith [mul_nonneg hK' (sub_nonneg.mpr hK)]
  intro u v
  have hu : u.natDegree ≤ 2 ∧ ∀ j, |u.coeff j| ≤ 4*K := by
    cases side <;> apply quadraticField_control <;> simp [abs_mul,ha',hb'] <;> linarith
  have hv : v.natDegree ≤ 2 ∧ ∀ j, |v.coeff j| ≤ 4*K := by
    cases side <;> apply quadraticField_control <;> simp [abs_mul,ha',hb'] <;> linarith
  refine ⟨hu.1,hv.1,fun j ↦ ⟨hu.2 j,hv.2 j⟩,?_⟩
  intro i
  cases side <;> fin_cases i <;> simp [twoLineCorrection,abs_mul,ha',hb'] <;>
    first | apply (abs_add_le ..).trans; simp [abs_mul,ha',hb'] <;> nlinarith | nlinarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
