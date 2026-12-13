/-
  OptimalConvergenceRates/AverageCase/Kostlan/Basic.lean

  Ordinary monomial coordinates for homogeneous polynomials of arbitrary degree and dimension.
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import OptimalConvergenceRates.QuarticConvergence.Sphere.Hierarchy

open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan

open QuarticConvergence

/-- Multi-indices of ordinary monomials of total degree `D` in `n` variables. -/
abbrev MonomialIndex (n D : ℕ) :=
  {a : Fin n → Fin (D + 1) // ∑ i, (a i).val = D}

/-- Homogeneous degree-`D` forms in `n` variables, represented by ordinary monomial
coefficients. -/
abbrev Form (n D : ℕ) := MonomialIndex n D → ℝ

/-- The ordinary monomial associated with a homogeneous multi-index. -/
def monomial {n D : ℕ} (a : MonomialIndex n D) : MvPolynomial (Fin n) ℝ :=
  ∏ i, X i ^ (a.1 i).val

namespace Form

/-- Convert ordinary monomial coefficients to an `MvPolynomial`. -/
def toMvPolynomial {n D : ℕ} (G : Form n D) : MvPolynomial (Fin n) ℝ :=
  ∑ a, C (G a) * monomial a

/-- The coefficient ℓ¹ norm in ordinary monomial coordinates. -/
def coeffL1 {n D : ℕ} (G : Form n D) : ℝ :=
  ∑ a, |G a|

/-- The coefficient ℓ¹ distance in ordinary monomial coordinates. -/
def coeffDist {n D : ℕ} (G H : Form n D) : ℝ :=
  ∑ a, |G a - H a|

@[simp]
theorem coeffL1_nonneg {n D : ℕ} (G : Form n D) : 0 ≤ G.coeffL1 := by
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem coeffDist_nonneg {n D : ℕ} (G H : Form n D) : 0 ≤ G.coeffDist H := by
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

end Form

theorem monomial_totalDegree_le {n D : ℕ} (a : MonomialIndex n D) :
    (monomial a).totalDegree ≤ D := by
  calc
    (monomial a).totalDegree ≤
        ∑ i : Fin n, (X i ^ (a.1 i).val : MvPolynomial (Fin n) ℝ).totalDegree := by
      simpa [monomial] using
        (MvPolynomial.totalDegree_finsetProd (Finset.univ : Finset (Fin n))
          (fun i ↦ (X i : MvPolynomial (Fin n) ℝ) ^ (a.1 i).val))
    _ = D := by simpa using a.2

theorem Form.toMvPolynomial_totalDegree_le {n D : ℕ} (G : Form n D) :
    G.toMvPolynomial.totalDegree ≤ D := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a _
  exact (MvPolynomial.totalDegree_mul _ _).trans <| by
    simpa using monomial_totalDegree_le a

/-- Every homogeneous monomial has absolute value at most one on the unit sphere. -/
theorem abs_eval_monomial_le_one {n D : ℕ} (a : MonomialIndex n D) (x : Fin n → ℝ)
    (hx : x ∈ SphereBallTransfers.sphereSet n) :
    |MvPolynomial.eval x (monomial a)| ≤ 1 := by
  have hxCube := QuarticConvergence.sphereSet_subset_hypercube hx
  have hcoord (i : Fin n) : |x i| ≤ 1 := by
    have hi := (Hypercube_mem_iff x).mp hxCube i
    rw [abs_le]
    exact hi
  simp only [monomial, map_prod, map_pow, eval_X, abs_prod, abs_pow]
  calc
    ∏ i, |x i| ^ (a.1 i).val ≤ ∏ _i : Fin n, (1 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        exact pow_le_one₀ (abs_nonneg _) (hcoord i)
    _ = 1 := by simp

/-- Evaluation on the sphere is controlled by the ordinary coefficient ℓ¹ norm. -/
theorem Form.abs_eval_toMvPolynomial_le_coeffL1 {n D : ℕ} (G : Form n D)
    (x : Fin n → ℝ) (hx : x ∈ SphereBallTransfers.sphereSet n) :
    |MvPolynomial.eval x G.toMvPolynomial| ≤ G.coeffL1 := by
  calc
    |MvPolynomial.eval x G.toMvPolynomial| =
        |∑ a, G a * MvPolynomial.eval x (monomial a)| := by
      simp [Form.toMvPolynomial]
    _ ≤ ∑ a, |G a * MvPolynomial.eval x (monomial a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |G a| := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_eval_monomial_le_one a x hx)
    _ = G.coeffL1 := rfl

@[simp]
theorem Form.toMvPolynomial_zero {n D : ℕ} :
    Form.toMvPolynomial (0 : Form n D) = 0 := by
  simp [Form.toMvPolynomial]

theorem Form.toMvPolynomial_sub {n D : ℕ} (G H : Form n D) :
    (G - H).toMvPolynomial = G.toMvPolynomial - H.toMvPolynomial := by
  simp [Form.toMvPolynomial, sub_mul]

theorem Form.toMvPolynomial_smul {n D : ℕ} (c : ℝ) (G : Form n D) :
    (c • G).toMvPolynomial = C c * G.toMvPolynomial := by
  simp only [Form.toMvPolynomial, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc, ← C_mul]

/-- Evaluation differences on the sphere are controlled by coefficient ℓ¹ distance. -/
theorem Form.abs_eval_sub_le_coeffDist {n D : ℕ} (G H : Form n D) (x : Fin n → ℝ)
    (hx : x ∈ SphereBallTransfers.sphereSet n) :
    |MvPolynomial.eval x G.toMvPolynomial - MvPolynomial.eval x H.toMvPolynomial| ≤
      G.coeffDist H := by
  rw [← map_sub, ← Form.toMvPolynomial_sub]
  simpa [Form.coeffL1, Form.coeffDist] using
    (G - H).abs_eval_toMvPolynomial_le_coeffL1 x hx

/-- The sparse exponent vector attached to a homogeneous monomial index. -/
def monomialFinsupp {n D : ℕ} (a : MonomialIndex n D) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (a.1 i).val)

@[simp]
theorem monomialFinsupp_apply {n D : ℕ} (a : MonomialIndex n D) (i : Fin n) :
    monomialFinsupp a i = (a.1 i).val := by
  simp [monomialFinsupp]

theorem monomialFinsupp_injective {n D : ℕ} :
    Function.Injective (monomialFinsupp : MonomialIndex n D → Fin n →₀ ℕ) := by
  intro a b hab
  apply Subtype.ext
  funext i
  apply Fin.ext
  simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f i) hab

/-- The repository monomial is Mathlib sparse-monomial notation with coefficient one. -/
theorem monomial_eq_sparse {n D : ℕ} (a : MonomialIndex n D) :
    monomial a = MvPolynomial.monomial (monomialFinsupp a) 1 := by
  classical
  rw [monomial, MvPolynomial.prod_X_pow]
  congr 2
  ext i
  simp [monomialFinsupp]

/-- Every repository monomial is homogeneous of its declared total degree. -/
theorem monomial_isHomogeneous {n D : ℕ} (a : MonomialIndex n D) :
    (monomial a).IsHomogeneous D := by
  rw [monomial_eq_sparse]
  apply MvPolynomial.isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum]
  simpa [monomialFinsupp] using a.2

/-- A represented form is genuinely homogeneous, not merely degree bounded. -/
theorem Form.toMvPolynomial_isHomogeneous {n D : ℕ} (G : Form n D) :
    G.toMvPolynomial.IsHomogeneous D := by
  unfold Form.toMvPolynomial
  exact MvPolynomial.IsHomogeneous.sum (Finset.univ : Finset (MonomialIndex n D))
    (fun a ↦ MvPolynomial.C (G a) * monomial a) D
    (fun a _ ↦ (monomial_isHomogeneous a).C_mul (G a))

/-- Coefficient extraction recovers an ordinary homogeneous-form coordinate. -/
@[simp]
theorem Form.coeff_toMvPolynomial {n D : ℕ} (G : Form n D)
    (a : MonomialIndex n D) :
    G.toMvPolynomial.coeff (monomialFinsupp a) = G a := by
  classical
  unfold Form.toMvPolynomial
  simp_rw [monomial_eq_sparse]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _hb hba
    simp [monomialFinsupp_injective.ne hba]
  · simp

/-- The coordinate representation of homogeneous forms is injective. -/
theorem Form.toMvPolynomial_injective {n D : ℕ} :
    Function.Injective (Form.toMvPolynomial : Form n D → MvPolynomial (Fin n) ℝ) := by
  intro G H hGH
  funext a
  rw [← G.coeff_toMvPolynomial a, ← H.coeff_toMvPolynomial a, hGH]

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
