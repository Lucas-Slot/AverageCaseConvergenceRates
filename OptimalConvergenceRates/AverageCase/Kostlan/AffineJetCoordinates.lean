import OptimalConvergenceRates.AverageCase.Kostlan.FiniteJetLaw
import OptimalConvergenceRates.AverageCase.Kostlan.JetAlgebra

/-! Ordinary low-degree coordinates as the full space of affine Taylor polynomials. -/

noncomputable section

open Finset MvPolynomial
namespace OptimalConvergenceRates.AverageCase.Kostlan

def tangentExponent {n D : ℕ} (a : MonomialIndex (n+1) D) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (a.val i.castSucc).val)

@[simp] theorem tangentExponent_apply {n D : ℕ} (a : MonomialIndex (n+1) D) (i : Fin n) :
    tangentExponent a i = (a.val i.castSucc).val := rfl

theorem tangentExponent_injective (n D : ℕ) : Function.Injective (@tangentExponent n D) := by
  intro a b hab
  have he (i : Fin n) : (a.val i.castSucc).val = (b.val i.castSucc).val := congrArg (· i) hab
  have ha := a.property
  have hb := b.property
  rw [Fin.sum_univ_castSucc] at ha hb
  simp_rw [he] at ha
  apply Subtype.ext
  funext i
  apply Fin.ext
  refine Fin.lastCases ?_ he i
  omega

def jetPolynomial {n D q : ℕ} (z : PoleJetIndex n D q → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ a, MvPolynomial.monomial (tangentExponent a.val) (z a)

private theorem jetPolynomial_degree {n D q : ℕ} (z : PoleJetIndex n D q → ℝ) :
    (jetPolynomial z).totalDegree ≤ q := by
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_monomial_le ..).trans
  change (tangentExponent a.val).degree ≤ q
  rw [Finsupp.degree_eq_sum]
  exact a.property

private theorem jetPolynomial_coeff {n D q : ℕ} (z : PoleJetIndex n D q → ℝ) (a : PoleJetIndex n D q) :
    (jetPolynomial z).coeff (tangentExponent a.val) = z a := by
  classical
  rw [jetPolynomial, coeff_sum]
  rw [sum_eq_single a]
  · simp
  · intro j _ hj
    have hh : tangentExponent j.val ≠ tangentExponent a.val :=
      fun h ↦ hj (Subtype.ext (tangentExponent_injective _ _ h))
    simp [coeff_monomial, hh, Ne.symm hh]
  · simp

/-- Dehomogenizing the low-degree homogeneous coefficients is a linear equivalence
onto all affine Taylor polynomials up to order `q ≤ D`. -/
def jetCoordinatesEquiv {n D q : ℕ} (hq : q ≤ D) : (PoleJetIndex n D q → ℝ) ≃ₗ[ℝ] JetSpace n q where
  toFun z := ⟨jetPolynomial z, (mem_restrictTotalDegree _ _ _).mpr (jetPolynomial_degree z)⟩
  invFun p a := p.val.coeff (tangentExponent a.val)
  left_inv z := funext (jetPolynomial_coeff z)
  right_inv p := by
    apply Subtype.ext
    apply MvPolynomial.ext
    intro e
    by_cases he : e.degree ≤ q
    · have hsum : ∑ i, e i ≤ q := by rwa [← Finsupp.degree_eq_sum]
      let a := poleTaylorIndex (fun i ↦ e i) (hsum.trans hq)
      let j : PoleJetIndex n D q := ⟨a,by simpa [a] using hsum⟩
      have ha : tangentExponent j.val = e := by ext i; simp [j,a]
      change (jetPolynomial (fun a : PoleJetIndex n D q ↦ p.val.coeff (tangentExponent a.val))).coeff e = p.val.coeff e
      rw [← ha, jetPolynomial_coeff]
    · have hz {f : MvPolynomial (Fin n) ℝ} (hd : f.totalDegree ≤ q) : f.coeff e = 0 := by
        by_contra h
        exact he ((le_totalDegree (Finsupp.mem_support_iff.mpr h)).trans hd)
      exact (hz (jetPolynomial_degree _)).trans (hz ((mem_restrictTotalDegree _ _ _).mp p.property)).symm
  map_add' x y := by
    apply Subtype.ext
    simp [jetPolynomial,sum_add_distrib]
  map_smul' t x := by
    apply Subtype.ext
    simp [jetPolynomial, smul_sum, Pi.smul_apply, smul_monomial]

end OptimalConvergenceRates.AverageCase.Kostlan
