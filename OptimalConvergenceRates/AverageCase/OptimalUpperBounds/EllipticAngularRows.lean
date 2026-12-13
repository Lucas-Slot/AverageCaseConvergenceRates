import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticAngularPolynomial
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HomogeneousWienerGradient

/-! The angular derivative of the true frozen Taylor polynomial is the
sum of its homogeneous angular rows, in the same Wiener norm used for
the elliptic flow. -/

noncomputable section

open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticRotation : WienerPair →L[ℝ] BidiskWiener :=
  (wienerMul ((2:ℝ) • seriesMonomial (0,1))).comp (ContinuousLinearMap.fst ℝ _ _)+
    (wienerMul ((-2:ℝ) • seriesMonomial (1,0))).comp (ContinuousLinearMap.snd ℝ _ _)

theorem ellipticRotation_apply (g : WienerPair) : ellipticRotation g =
    wienerMul g.1 ((2:ℝ) • seriesMonomial (0,1))+wienerMul g.2 ((-2:ℝ) • seriesMonomial (1,0)) := by
  rw [wienerMul_comm g.1,wienerMul_comm g.2]
  rfl

private theorem angular_monomial (k i : ℕ) (hk : k ≤ 4) (hi : i ≤ k) (c : ℝ) :
    ellipticAngularDerivative k (monomial i c)=
      monomial (i-1) (2*c*i)-monomial (i+1) (2*c*(k-i:ℕ)) := by
  rw [ellipticAngularDerivative,derivative_monomial]
  simp only [←C_mul_X_pow_eq_monomial,map_mul,map_natCast,map_ofNat]
  interval_cases k <;> interval_cases i <;> norm_num <;> ring

private theorem angular_monomial_gradient (k i : ℕ) (hk : k ≤ 4) (hi : i ≤ k) (c : ℝ) :
    ellipticRotation (monomialGradient (i,k-i) c)=
      homogeneousWiener k (ellipticAngularDerivative k (monomial i c)) := by
  rw [angular_monomial k i hk hi]
  change wienerMul ((2:ℝ) • seriesMonomial (0,1)) ((c*i) • seriesMonomial (i-1,k-i))+
    wienerMul ((-2:ℝ) • seriesMonomial (1,0)) ((c*(k-i:ℕ)) • seriesMonomial (i,k-i-1))=_
  simp only [map_smul,smul_apply,
    wienerMul_monomial,wienerShift_monomial,map_sub,homogeneousWiener_monomial,smul_smul]
  interval_cases k <;> interval_cases i <;> norm_num <;> module

theorem elliptic_rotation_homogeneous (k : ℕ) (hk : k ≤ 4) (q : ℝ[X]) (hq : q.natDegree ≤ k) :
    ellipticRotation (homogeneousGradient k q)=homogeneousWiener k (ellipticAngularDerivative k q) := by
  rw [homogeneousGradient,map_sum]
  calc _ = ∑ i ∈ q.support, homogeneousWiener k (ellipticAngularDerivative k (monomial i (q.coeff i))) :=
         sum_congr rfl fun i hi ↦ angular_monomial_gradient k i hk ((le_natDegree_of_mem_supp _ hi).trans hq) _
       _ = _ := by
         rw [←map_sum]
         congr 1
         simp only [ellipticAngularDerivative,←mul_sum,sum_sub_distrib,←map_sum,←q.as_sum_support]

theorem elliptic_angular_degree (k : ℕ) (hk : k ≤ 4) (q : ℝ[X]) (hq : q.natDegree ≤ k) :
    (ellipticAngularDerivative k q).natDegree ≤ k := by
  have he : ellipticAngularDerivative k q=∑ i ∈ q.support, ellipticAngularDerivative k (monomial i (q.coeff i)) := by
    simp only [ellipticAngularDerivative,←mul_sum,sum_sub_distrib,←map_sum,←q.as_sum_support]
  rw [he]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hik := (le_natDegree_of_mem_supp _ hi).trans hq
  rw [angular_monomial k i hk hik]
  by_cases h : k=i
  · subst k
    simpa only [Nat.sub_self,Nat.cast_zero,mul_zero,monomial_zero_right,sub_zero] using
      (natDegree_monomial_le (m := i-1) (2*q.coeff i*i)).trans (Nat.sub_le ..)
  · exact (natDegree_sub_le ..).trans (max_le ((natDegree_monomial_le ..).trans (by omega))
      ((natDegree_monomial_le ..).trans (by omega)))

theorem elliptic_radial_angular (a b : ℝ) :
    ellipticAngularDerivative 2 (C a*(1+X^2))=0 ∧
      ellipticAngularDerivative 4 (C b*(1+X^2)^2)=0 := by
  constructor <;> simp [ellipticAngularDerivative,derivative_mul,derivative_add,derivative_pow] <;>
    norm_num [show C (2:ℝ)=(2:ℝ[X]) by norm_cast, show C (4:ℝ)=(4:ℝ[X]) by norm_cast] <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
