import OptimalConvergenceRates.AverageCase.Kostlan.CoefficientCalculus
import OptimalConvergenceRates.AverageCase.SpherePlaneRotation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Rotations act smoothly on coefficient space. The angular derivative at zero
is the difference of the two infinitesimal coordinate shears. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan

theorem planePullback_zero {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    planePullback i j 0 p = p := by
  have he : planeCoordinates i j (C (Real.cos 0)) (C (Real.sin 0)) X = (X : Fin n → MvPolynomial (Fin n) ℝ) := by
    funext l
    by_cases hi : l = i <;> by_cases hj : l = j <;> simp_all [planeCoordinates]
  rw [planePullback, he, aeval_X_left_apply]

theorem planePullback_homogeneous {n D : ℕ} (i j : Fin n) (θ : ℝ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous D) :
    (planePullback i j θ p).IsHomogeneous D := by
  let f := planeCoordinates i j (C (Real.cos θ)) (C (Real.sin θ)) X
  have hlin (l : Fin n) : (f l).IsHomogeneous 1 := by
    dsimp [f, planeCoordinates]
    split_ifs
    · exact (isHomogeneous_C_mul_X ..).sub (isHomogeneous_C_mul_X ..)
    · exact (isHomogeneous_C_mul_X ..).add (isHomogeneous_C_mul_X ..)
    · exact isHomogeneous_X .. 
  simpa only [planePullback, aeval_def, algebraMap_eq, one_mul] using
    hp.eval₂ C f (fun z ↦ isHomogeneous_C _ z) hlin

theorem planePullback_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n D : ℕ} (i j : Fin n) {θ : E → ℝ} (hθ : ContDiff ℝ 1 θ)
    {P : E → MvPolynomial (Fin n) ℝ} (hP : CoeffSmooth P) (hD : ∀ z, (P z).IsHomogeneous D) :
    CoeffSmooth (fun z ↦ planePullback i j (θ z) (P z)) := by
  have hc : CoeffSmooth (fun z ↦ (C (Real.cos (θ z)) : MvPolynomial (Fin n) ℝ)) :=
    CoeffSmooth.scalar (Real.contDiff_cos.comp hθ)
  have hs : CoeffSmooth (fun z ↦ (C (Real.sin (θ z)) : MvPolynomial (Fin n) ℝ)) :=
    CoeffSmooth.scalar (Real.contDiff_sin.comp hθ)
  have hX (l : Fin n) : CoeffSmooth (fun z ↦ planePullback i j (θ z) (X l)) := by
    simp only [planePullback, aeval_X, planeCoordinates]
    split_ifs
    · exact (hc.mul (CoeffSmooth.const _)).sub (hs.mul (CoeffSmooth.const _))
    · exact (hs.mul (CoeffSmooth.const _)).add (hc.mul (CoeffSmooth.const _))
    · exact CoeffSmooth.const _
  have hq (q : MvPolynomial (Fin n) ℝ) : CoeffSmooth (fun z ↦ planePullback i j (θ z) q) :=
    CoeffSmooth.substitute q _ (fun l ↦ by simpa only [planePullback, aeval_X] using hX l)
  have he (z : E) : planePullback i j (θ z) (P z) = ∑ a : MonomialIndex n D,
      C ((P z).coeff (monomialFinsupp a)) * planePullback i j (θ z) (Kostlan.monomial a) := by
    conv_lhs => rw [← Form.toMvPolynomial_ofPolynomial (hD z)]
    simp only [Form.toMvPolynomial, map_sum, map_mul, planePullback, aeval_C, algebraMap_eq, Form.ofPolynomial]
  simp_rw [he]
  exact CoeffSmooth.sum _ _ (fun a _ ↦ (CoeffSmooth.scalar (hP _)).mul (hq _))

def rotationGenerator {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ := X i * pderiv j p - X j * pderiv i p

theorem planePullback_hasCoeffDeriv {n : ℕ} {i j : Fin n} (hij : i ≠ j) (p : MvPolynomial (Fin n) ℝ) :
    HasCoeffDeriv (fun θ ↦ planePullback i j θ p) (rotationGenerator i j p) := by
  have hc : HasCoeffDeriv (fun θ ↦ (C (Real.cos θ) : MvPolynomial (Fin n) ℝ)) 0 := by
    simpa using HasCoeffDeriv.scalar (n := n) (Real.hasDerivAt_cos 0)
  have hs : HasCoeffDeriv (fun θ ↦ (C (Real.sin θ) : MvPolynomial (Fin n) ℝ)) 1 := by
    simpa using HasCoeffDeriv.scalar (n := n) (Real.hasDerivAt_sin 0)
  have hX (l : Fin n) : HasCoeffDeriv (fun θ ↦ planePullback i j θ (X l)) (rotationGenerator i j (X l)) := by
    by_cases hi : l = i
    · subst l
      simpa [planePullback, rotationGenerator, planeCoordinates, hij, hij.symm] using
        (hc.mul (HasCoeffDeriv.const (X i))).sub (hs.mul (HasCoeffDeriv.const (X j)))
    by_cases hj : l = j
    · subst l
      simpa [planePullback, rotationGenerator, planeCoordinates, hij, hij.symm] using
        (hs.mul (HasCoeffDeriv.const (X i))).add (hc.mul (HasCoeffDeriv.const (X j)))
    simpa [planePullback, rotationGenerator, planeCoordinates, hi, hj] using
      HasCoeffDeriv.const (X l : MvPolynomial (Fin n) ℝ)
  induction p using MvPolynomial.induction_on with
  | C c => simpa [planePullback, rotationGenerator, pderiv_C] using HasCoeffDeriv.const (C c : MvPolynomial (Fin n) ℝ)
  | add p q hp hq =>
    have hh : rotationGenerator i j (p+q) = rotationGenerator i j p + rotationGenerator i j q := by
      simp only [rotationGenerator, map_add]; ring
    simpa only [map_add, hh] using hp.add hq
  | mul_X p l hp =>
    have hh : rotationGenerator i j (p * X l) =
        rotationGenerator i j p * X l + p * rotationGenerator i j (X l) := by
      simp only [rotationGenerator, pderiv_mul]; ring
    simpa only [map_mul, hh, planePullback_zero] using hp.mul (hX l)

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
