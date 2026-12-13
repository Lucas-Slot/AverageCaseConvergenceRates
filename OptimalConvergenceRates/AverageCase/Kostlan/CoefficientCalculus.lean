import OptimalConvergenceRates.AverageCase.Kostlan.FormGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Differentiation of ordinary coefficients of polynomial families, with no
choice of norm on the infinite polynomial ring. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.Kostlan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

def CoeffSmooth (P : E → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ a, ContDiff ℝ 1 (fun z ↦ (P z).coeff a)

namespace CoeffSmooth

theorem const (p : MvPolynomial (Fin n) ℝ) : CoeffSmooth (fun _ : E ↦ p) :=
  fun _ ↦ contDiff_const

theorem scalar {f : E → ℝ} (hf : ContDiff ℝ 1 f) : CoeffSmooth (fun z ↦ (C (f z) : MvPolynomial (Fin n) ℝ)) := by
  intro a
  simp only [coeff_C]
  split_ifs
  · exact hf
  · exact contDiff_const

theorem add {P Q : E → MvPolynomial (Fin n) ℝ} (hP : CoeffSmooth P) (hQ : CoeffSmooth Q) :
    CoeffSmooth (fun z ↦ P z + Q z) := fun a ↦ (hP a).add (hQ a)

theorem sub {P Q : E → MvPolynomial (Fin n) ℝ} (hP : CoeffSmooth P) (hQ : CoeffSmooth Q) :
    CoeffSmooth (fun z ↦ P z - Q z) := fun a ↦ (hP a).sub (hQ a)

theorem mul {P Q : E → MvPolynomial (Fin n) ℝ} (hP : CoeffSmooth P) (hQ : CoeffSmooth Q) :
    CoeffSmooth (fun z ↦ P z * Q z) := by
  intro a
  simp only [coeff_mul]
  exact ContDiff.sum fun v _ ↦ (hP v.1).mul (hQ v.2)

theorem pow {P : E → MvPolynomial (Fin n) ℝ} (hP : CoeffSmooth P) (d : ℕ) :
    CoeffSmooth (fun z ↦ P z ^ d) := by
  induction d with
  | zero => simpa using (const (E := E) (1 : MvPolynomial (Fin n) ℝ))
  | succ d ih => simpa only [pow_succ] using ih.mul hP

theorem sum {ι : Type*} (T : Finset ι) (P : ι → E → MvPolynomial (Fin n) ℝ)
    (hP : ∀ i ∈ T, CoeffSmooth (P i)) : CoeffSmooth (fun z ↦ ∑ i ∈ T, P i z) := by
  intro a
  simp only [coeff_sum]
  exact ContDiff.sum fun i hi ↦ hP i hi a

theorem substitute {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (g : Fin m → E → MvPolynomial (Fin n) ℝ)
    (hg : ∀ i, CoeffSmooth (g i)) : CoeffSmooth (fun z ↦ aeval (fun i ↦ g i z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [aeval_C, algebraMap_eq] using const (E := E) (C c : MvPolynomial (Fin n) ℝ)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, aeval_X] using hp.mul (hg i)

theorem toForm {P : E → MvPolynomial (Fin n) ℝ} (hP : CoeffSmooth P) (D : ℕ) :
    ContDiff ℝ 1 (fun z ↦ Form.ofPolynomial D (P z)) :=
  contDiff_pi.mpr fun a ↦ hP (monomialFinsupp a)

end CoeffSmooth

/-- Each real coefficient has the prescribed derivative at the parameter origin. -/
def HasCoeffDeriv (P : ℝ → MvPolynomial (Fin n) ℝ) (v : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ a, HasDerivAt (fun t ↦ (P t).coeff a) (v.coeff a) 0

namespace HasCoeffDeriv

theorem const (p : MvPolynomial (Fin n) ℝ) : HasCoeffDeriv (fun _ ↦ p) 0 := by
  intro a
  simpa using hasDerivAt_const (0:ℝ) (p.coeff a)

theorem scalar {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v 0) :
    HasCoeffDeriv (fun t ↦ (C (f t) : MvPolynomial (Fin n) ℝ)) (C v) := by
  intro a
  simp only [coeff_C]
  split_ifs
  · exact hf
  · exact hasDerivAt_const 0 0

theorem add {P Q : ℝ → MvPolynomial (Fin n) ℝ} {v w} (hP : HasCoeffDeriv P v)
    (hQ : HasCoeffDeriv Q w) : HasCoeffDeriv (fun t ↦ P t + Q t) (v+w) :=
  fun a ↦ (hP a).add (hQ a)

theorem sub {P Q : ℝ → MvPolynomial (Fin n) ℝ} {v w} (hP : HasCoeffDeriv P v)
    (hQ : HasCoeffDeriv Q w) : HasCoeffDeriv (fun t ↦ P t - Q t) (v-w) :=
  fun a ↦ (hP a).sub (hQ a)

theorem mul {P Q : ℝ → MvPolynomial (Fin n) ℝ} {v w} (hP : HasCoeffDeriv P v)
    (hQ : HasCoeffDeriv Q w) : HasCoeffDeriv (fun t ↦ P t * Q t) (v*Q 0 + P 0*w) := by
  intro a
  simp only [MvPolynomial.coeff_add, coeff_mul, ← sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ ↦ (hP i.1).mul (hQ i.2)

end HasCoeffDeriv
end OptimalConvergenceRates.AverageCase.Kostlan
