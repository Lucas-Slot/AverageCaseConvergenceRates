import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerSeries
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuinticDivision

/-! Degreewise homogenization in the bidisk Wiener space. The finite quartic
gradient inverse supplies preimages of all six degree-five monomials. -/

noncomputable section

open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def homogeneousWiener (k : ℕ) : ℝ[X] →ₗ[ℝ] BidiskWiener :=
  Polynomial.lsum fun i ↦ (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (seriesMonomial (i,k-i))

@[simp] theorem homogeneousWiener_monomial (k i : ℕ) (x : ℝ) :
    homogeneousWiener k (monomial i x) = x • seriesMonomial (i,k-i) := by
  simp [homogeneousWiener,Polynomial.lsum_apply,Polynomial.sum_monomial_index]

theorem homogeneousWiener_mul (k l : ℕ) (p q : ℝ[X]) (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ l) :
    wienerMul (homogeneousWiener k p) (homogeneousWiener l q) = homogeneousWiener (k+l) (p*q) := by
  have H (i j : ℕ) (hi : i ∈ p.support) (hj : j ∈ q.support) :
      (i,k-i)+(j,l-j)=(i+j,k+l-(i+j)) := by
    have := (le_natDegree_of_mem_supp _ hi).trans hp
    have := (le_natDegree_of_mem_supp _ hj).trans hq
    refine Prod.ext ?_ ?_
    · rfl
    · change k-i+(l-j) = k+l-(i+j)
      omega
  calc _ = wienerMul (homogeneousWiener k (∑ i ∈ p.support, monomial i (p.coeff i)))
                    (homogeneousWiener l (∑ j ∈ q.support, monomial j (q.coeff j))) :=
             congrArg₂ (fun a b ↦ wienerMul (homogeneousWiener k a) (homogeneousWiener l b))
               p.as_sum_support q.as_sum_support
       _ = homogeneousWiener (k+l) ((∑ i ∈ p.support, monomial i (p.coeff i))*
                    (∑ j ∈ q.support, monomial j (q.coeff j))) := by
             simp only [map_sum,Finset.sum_mul,Finset.mul_sum,ContinuousLinearMap.sum_apply]
             apply sum_congr rfl
             intro i hi
             apply sum_congr rfl
             intro j hj
             have hrem := congrArg Prod.snd (H j i hj hi)
             change k-j+(l-i) = k+l-(j+i) at hrem
             simp [monomial_mul_monomial,smul_smul,hrem,mul_comm,Nat.add_comm i j]
       _ = _ := by rw [← p.as_sum_support,← q.as_sum_support]

theorem squarefree_wiener_columns (q : ℝ[X]) (hq : q.natDegree = 4) (hs : Squarefree q) :
    ∃ U V : Fin 6 → BidiskWiener, ∀ i,
      wienerMul (homogeneousWiener 3 q.derivative) (U i) +
        wienerMul (homogeneousWiener 3 (transverseQuarticDerivative q)) (V i) =
        seriesMonomial (i.val,5-i.val) := by
  obtain ⟨J,hJ⟩ := squarefree_quintic_division q hq hs
  let p (i : Fin 6) : degreeLT ℝ 6 := ⟨monomial i.val 1,mem_degreeLT.mpr (by
    simp [degree_monomial,i.isLt])⟩
  let u (i : Fin 6) := (J (p i)).2.val
  let v (i : Fin 6) := (J (p i)).1.val
  have hdeg (w : degreeLT ℝ 3) : w.val.natDegree ≤ 2 := by
    by_cases hw : w.val = 0
    · simp [hw]
    · have h := (natDegree_lt_iff_degree_lt hw).mpr (mem_degreeLT.mp w.property)
      omega
  refine ⟨fun i ↦ homogeneousWiener 2 (u i),fun i ↦ homogeneousWiener 2 (v i),?_⟩
  intro i
  rw [homogeneousWiener_mul _ _ _ _ (by rw [natDegree_derivative,hq]) (hdeg _),
    homogeneousWiener_mul _ _ _ _ (transverseQuarticDerivative_degree hq.le) (hdeg _),← map_add]
  have H := hJ (p i)
  change q.derivative*u i+transverseQuarticDerivative q*v i=monomial i.val 1 at H
  rw [H,homogeneousWiener_monomial,one_smul]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
