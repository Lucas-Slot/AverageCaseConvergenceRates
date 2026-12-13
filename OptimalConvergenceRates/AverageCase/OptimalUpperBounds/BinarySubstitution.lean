import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryFormJacobian
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NormalizedPhysicalSlots
import Mathlib.Algebra.MvPolynomial.Funext

/-! The binary substitution matrix acts on the actual homogeneous soft
polynomials, including the normalization of each physical impulse. -/

noncomputable section
open Finset MvPolynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def binaryBasisPolynomial (j : ℕ) (i : Fin (j+1)) : MvPolynomial (Fin 2) ℝ :=
  X 0^i.rev.val * X 1^i.val

theorem binaryColumn_natDegree_le (j : ℕ) (a b c d : ℝ) (i : Fin (j+1)) :
    (binaryColumn j a b c d i).natDegree ≤ j := by
  let L (s t : ℝ) := Polynomial.C s + Polynomial.C t*Polynomial.X
  have hL (s t : ℝ) : (L s t).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le (by simp) (Polynomial.natDegree_mul_le .. |>.trans (by simp))
  have hpow (s t : ℝ) (k : ℕ) : ((L s t)^k).natDegree ≤ k :=
    (Polynomial.natDegree_pow_le ..).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right k (hL s t))
  exact (Polynomial.natDegree_mul_le ..).trans ((Nat.add_le_add (hpow c d i.val) (hpow a b i.rev.val)).trans
    (by simp [Fin.val_rev]; omega))

theorem binaryBasis_scaled (j : ℕ) (k : Fin (j+1)) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    x^j * (y/x)^k.val = x^k.rev.val*y^k.val := by
  have hj : k.rev.val+k.val=j := by simp [Fin.val_rev]; omega
  have he : x^j = x^k.rev.val*x^k.val := (congrArg (fun n : ℕ ↦ x^n) hj).symm.trans (pow_add ..)
  rw [he,div_pow]
  field_simp

theorem binary_substitution_polynomial (j : ℕ) (a b c d : ℝ) (k : Fin (j+1)) :
    (C a*X 0+C b*X 1)^k.rev.val * (C c*X 0+C d*X 1)^k.val =
      ∑ i : Fin (j+1), C (binaryFormChange j a b c d i k)*binaryBasisPolynomial j i := by
  apply MvPolynomial.funext_set (fun _ : Fin 2 ↦ Set.Ioi (0:ℝ)) (fun _ ↦ Set.Ioi_infinite 0)
  intro x hx
  have hx₀ : 0 < x 0 := hx 0 (Set.mem_univ _)
  let t := x 1/x 0
  let p := binaryColumn j a b c d k

  have he : p.eval t = ∑ i : Fin (j+1), (binaryFormChange j a b c d i k)*t^i.val := by
    change p.eval t = ∑ i : Fin (j+1), p.coeff i.val*t^i.val
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i*t^i) (j+1)]
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (binaryColumn_natDegree_le j a b c d k)) t
  have hcol : p.eval t = (c+d*t)^k.val*(a+b*t)^k.rev.val := by simp [p,binaryColumn]
  have hlin (a b : ℝ) : a*x 0+b*x 1=x 0*(a+b*t) := by dsimp [t]; field_simp
  have hj : k.val+k.rev.val=j := by simp [Fin.val_rev]; omega
  simp only [map_mul,map_add,map_pow,map_sum,eval_C,eval_X,binaryBasisPolynomial]
  calc _ = (x 0)^j*p.eval t := by
             have hpow : x 0^j = x 0^k.val*x 0^k.rev.val := (congrArg (fun n : ℕ ↦ x 0^n) hj).symm.trans (pow_add ..)
             rw [hcol,hlin a b,hlin c d,mul_pow,mul_pow,hpow]
             ring
       _ = ∑ i : Fin (j+1), (binaryFormChange j a b c d i k)*(x 0^i.rev.val*x 1^i.val) := by
             rw [he,mul_sum]
             apply sum_congr rfl
             intro i _
             rw [←binaryBasis_scaled j i hx₀.ne']
             ring

theorem tiltLinearForm_binary (T : ChartFrame 2) (i : Fin 2) :
    tiltLinearForm T i = C (T (Pi.single 0 1) i)*X 0+C (T (Pi.single 1 1) i)*X 1 := by
  rw [tiltLinearForm,Fin.sum_univ_two]

def frameBinaryChange (j : ℕ) (T : ChartFrame 2) :=
  binaryFormChange j (T (Pi.single 0 1) 0) (T (Pi.single 1 1) 0) (T (Pi.single 0 1) 1) (T (Pi.single 1 1) 1)

theorem frameBinaryChange_polynomial (j : ℕ) (T : ChartFrame 2) (k : Fin (j+1)) :
    (tiltLinearForm T 0)^k.rev.val * (tiltLinearForm T 1)^k.val =
      ∑ i : Fin (j+1), C (frameBinaryChange j T i k)*binaryBasisPolynomial j i := by
  rw [tiltLinearForm_binary,tiltLinearForm_binary]
  exact binary_substitution_polynomial j _ _ _ _ k

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
