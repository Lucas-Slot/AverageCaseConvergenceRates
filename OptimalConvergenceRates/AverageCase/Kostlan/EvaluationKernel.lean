import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import OptimalConvergenceRates.AverageCase.Kostlan.Jets

/-!
# The Kostlan evaluation kernel

Standard-coordinate evaluation is represented by an explicit Euclidean vector. Its Gram
kernel is the degree-`D` power of the ambient dot product. This is the finite-dimensional
identity underlying orthogonal invariance of the Kostlan ensemble.
-/

open Finset MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan

/-- The natural-valued exponent function underlying a bounded homogeneous multi-index. -/
def multiIndexNat {n D : ℕ} (a : MonomialIndex n D) : Fin n → ℕ :=
  fun i ↦ (a.1 i).val

@[simp]
theorem multiIndexNat_apply {n D : ℕ} (a : MonomialIndex n D) (i : Fin n) :
    multiIndexNat a i = (a.1 i).val := rfl

theorem multiIndexNat_mem_piAntidiag {n D : ℕ} (a : MonomialIndex n D) :
    multiIndexNat a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) D := by
  rw [Finset.mem_piAntidiag]
  constructor
  · change (∑ i, (a.1 i).val) = D
    exact a.2
  · simp

/-- Convert a natural exponent vector of total degree `D` to the bounded repository index. -/
def monomialIndexOfPiAntidiag {n D : ℕ} (k : Fin n → ℕ)
    (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) D) :
    MonomialIndex n D :=
  ⟨fun i ↦ ⟨k i, by
      have hsum : ∑ j : Fin n, k j = D := by
        have := (Finset.mem_piAntidiag.mp hk).1
        simpa using this
      have hle : k i ≤ ∑ j : Fin n, k j :=
        Finset.single_le_sum (fun j _hj ↦ Nat.zero_le (k j)) (Finset.mem_univ i)
      rw [hsum] at hle
      omega⟩,
    by
      have := (Finset.mem_piAntidiag.mp hk).1
      simpa using this⟩

/-- Homogeneous bounded indices are equivalent to natural exponent vectors in the finite
multinomial antidiagonal. -/
def monomialIndexEquivPiAntidiag (n D : ℕ) :
    MonomialIndex n D ≃
      {k : Fin n → ℕ // k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) D} where
  toFun a := ⟨multiIndexNat a, multiIndexNat_mem_piAntidiag a⟩
  invFun k := monomialIndexOfPiAntidiag k.1 k.2
  left_inv a := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl
  right_inv k := by
    apply Subtype.ext
    funext i
    rfl

/-- The Kostlan variance weight is the corresponding multinomial coefficient. -/
theorem variance_eq_multinomial {n D : ℕ} (a : MonomialIndex n D) :
    variance a =
      (Nat.multinomial (Finset.univ : Finset (Fin n)) (multiIndexNat a) : NNReal) := by
  unfold variance
  apply (div_eq_iff (by positivity : (∏ i,
    (Nat.factorial (a.1 i).val : NNReal)) ≠ 0)).2
  norm_cast
  rw [show (∏ i : Fin n, Nat.factorial (a.1 i).val) =
      ∏ i ∈ (Finset.univ : Finset (Fin n)), Nat.factorial (multiIndexNat a i) by
    simp [multiIndexNat]]
  rw [mul_comm, Nat.multinomial_spec]
  rw [show (∑ i : Fin n, multiIndexNat a i) = D by
    change (∑ i, (a.1 i).val) = D
    exact a.2]

/-- The Euclidean representer of evaluating a standard Kostlan coefficient vector at `x`. -/
def evaluationVector (n D : ℕ) (x : Fin n → ℝ) : StandardCoeff n D :=
  WithLp.toLp 2 fun a ↦
    Real.sqrt (variance a : ℝ) * ∏ i, x i ^ (a.1 i).val

theorem inner_evaluationVector (n D : ℕ) (x y : Fin n → ℝ) :
    ⟪evaluationVector n D x, evaluationVector n D y⟫_ℝ = dot x y ^ D := by
  classical
  rw [PiLp.inner_apply]
  simp only [evaluationVector, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
  have hterm (a : MonomialIndex n D) :
      (Real.sqrt (variance a : ℝ) * ∏ i, y i ^ (a.1 i).val) *
          (Real.sqrt (variance a : ℝ) * ∏ i, x i ^ (a.1 i).val) =
        (Nat.multinomial (Finset.univ : Finset (Fin n)) (multiIndexNat a) : ℝ) *
          ∏ i, (x i * y i) ^ multiIndexNat a i := by
    have hv : 0 ≤ (variance a : ℝ) := NNReal.coe_nonneg _
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hv]
    rw [variance_eq_multinomial]
    norm_cast
    rw [← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_pow]
    simp [multiIndexNat, mul_comm]
  simp_rw [hterm]
  calc
    (∑ a : MonomialIndex n D,
        (Nat.multinomial (Finset.univ : Finset (Fin n)) (multiIndexNat a) : ℝ) *
          ∏ i, (x i * y i) ^ multiIndexNat a i) =
        ∑ k : {k : Fin n → ℕ //
            k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) D},
          (Nat.multinomial (Finset.univ : Finset (Fin n)) k.1 : ℝ) *
            ∏ i, (x i * y i) ^ k.1 i := by
      apply Fintype.sum_equiv (monomialIndexEquivPiAntidiag n D)
      intro a
      rfl
    _ = dot x y ^ D := by
      have hsum :
          (∑ k : {k : Fin n → ℕ //
              k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) D},
            (Nat.multinomial (Finset.univ : Finset (Fin n)) k.1 : ℝ) *
              ∏ i, (x i * y i) ^ k.1 i) =
            ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) D,
              (Nat.multinomial (Finset.univ : Finset (Fin n)) k : ℝ) *
                ∏ i, (x i * y i) ^ k i := by
        symm
        exact Finset.sum_subtype _ (by simp) _
      rw [hsum]
      rw [← Finset.sum_pow_eq_sum_piAntidiag
        (Finset.univ : Finset (Fin n)) (fun i ↦ x i * y i) D]
      simp [dot]
/-- Evaluation is represented by the kernel vector in the Euclidean coefficient space. -/
theorem inner_evaluationVector_right (n D : ℕ) (x : Fin n → ℝ)
    (z : StandardCoeff n D) :
    ⟪evaluationVector n D x, z⟫_ℝ = evalStandard z x := by
  classical
  rw [PiLp.inner_apply, evalStandard_eq_sum]
  simp only [evaluationVector, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro a _ha
  ring

/-- Evaluation vectors span every standard Kostlan coefficient direction. -/
theorem span_range_evaluationVector_eq_top (n D : ℕ) :
    Submodule.span ℝ (Set.range (evaluationVector n D)) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  rw [Submodule.eq_bot_iff]
  intro z hz
  have hEval (x : Fin n → ℝ) : evalStandard z x = 0 := by
    have hmem : evaluationVector n D x ∈
        Submodule.span ℝ (Set.range (evaluationVector n D)) :=
      Submodule.subset_span (Set.mem_range_self x)
    have hinner := (Submodule.mem_orthogonal
      (Submodule.span ℝ (Set.range (evaluationVector n D))) z).mp hz _ hmem
    simpa [inner_evaluationVector_right] using hinner
  have hpoly : (standardToForm z).toMvPolynomial = 0 :=
    (standardToForm z).toMvPolynomial_isHomogeneous.eq_zero_of_forall_eval_eq_zero
      (by simpa [evalStandard, Form.eval] using hEval)
  have hform : standardToForm z = 0 := by
    apply Form.toMvPolynomial_injective
    simpa using hpoly
  calc
    z = formToStandard (standardToForm z) := (formToStandard_standardToForm z).symm
    _ = formToStandard 0 := congrArg formToStandard hform
    _ = 0 := by ext a; simp [formToStandard]

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
