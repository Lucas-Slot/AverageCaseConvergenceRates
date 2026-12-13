import OptimalConvergenceRates.StretchedExponentialConvergence.FourierDifferentiation
import OptimalConvergenceRates.StretchedExponentialConvergence.TrigPolynomialBridge
import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Finite Fourier algebra and truncation

Truncation uses the symmetric signed frequency box. Absolute summability and Fourier
reconstruction give a pointwise error bounded by the omitted coefficient mass.
The finite algebra operations below preserve exact frequency-support budgets.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open UnitAddTorus
open scoped ComplexConjugate Pointwise

namespace FiniteFourierPolynomial

variable {n : ℕ}

/-- Evaluation as an additive homomorphism, for finite sum and residual identities. -/
def evalAddHom (y : UnitAddTorus (Fin n)) : FiniteFourierPolynomial n →+ ℂ where
  toFun q := q.eval y
  map_zero' := eval_zero y
  map_add' q r := eval_add q r y

@[simp] theorem eval_finset_sum {ι : Type*} (s : Finset ι)
    (q : ι → FiniteFourierPolynomial n) (y : UnitAddTorus (Fin n)) :
    (∑ a ∈ s, q a).eval y = ∑ a ∈ s, (q a).eval y :=
  map_sum (evalAddHom y) q s

@[simp] theorem eval_sub (q r : FiniteFourierPolynomial n) (y : UnitAddTorus (Fin n)) :
    (q - r).eval y = q.eval y - r.eval y :=
  map_sub (evalAddHom y) q r

/-- Finite convolution, represented in the additive group algebra. -/
def mul (q r : FiniteFourierPolynomial n) : FiniteFourierPolynomial n :=
  (AddMonoidAlgebra.ofCoeff q * AddMonoidAlgebra.ofCoeff r).coeff

private def characterEvaluation (y : UnitAddTorus (Fin n)) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ)
    { toFun := fun ω ↦ mFourier ω.toAdd y
      map_one' := by simp [mFourier_zero]
      map_mul' := fun a b ↦ mFourier_add }

private theorem characterEvaluation_eq (q : AddMonoidAlgebra ℂ (Fin n → ℤ))
    (y : UnitAddTorus (Fin n)) : characterEvaluation y q = eval q.coeff y := by
  simp only [characterEvaluation, AddMonoidAlgebra.lift_apply', Algebra.algebraMap_self,
    RingHom.id_apply, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, eval]

@[simp] theorem eval_mul (q r : FiniteFourierPolynomial n) (y : UnitAddTorus (Fin n)) :
    (mul q r).eval y = q.eval y * r.eval y := by
  have h : characterEvaluation y (AddMonoidAlgebra.ofCoeff q * AddMonoidAlgebra.ofCoeff r) =
      characterEvaluation y (AddMonoidAlgebra.ofCoeff q) *
        characterEvaluation y (AddMonoidAlgebra.ofCoeff r) := map_mul (characterEvaluation y) _ _
  simpa only [characterEvaluation_eq, mul, AddMonoidAlgebra.coeff_ofCoeff] using h

theorem support_mul_subset_box {q r : FiniteFourierPolynomial n} {s t : ℕ}
    (hq : q.support ⊆ frequencyBox n s) (hr : r.support ⊆ frequencyBox n t) :
    (mul q r).support ⊆ frequencyBox n (s + t) := by
  intro ω hω
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset
      (AddMonoidAlgebra.ofCoeff q) (AddMonoidAlgebra.ofCoeff r) hω)
  apply (mem_frequencyBox _ _).2
  intro i
  have hai := (mem_frequencyBox s a).1 (hq ha) i
  have hbi := (mem_frequencyBox t b).1 (hr hb) i
  simpa only [Pi.add_apply, Nat.cast_add] using (abs_add_le (a i) (b i)).trans (add_le_add hai hbi)

/-- Coefficient conjugation together with frequency reversal represents pointwise conjugation. -/
def conjugate (q : FiniteFourierPolynomial n) : FiniteFourierPolynomial n :=
  ∑ ω ∈ q.support, Finsupp.single (-ω) (conj (q ω))

@[simp] theorem eval_conjugate (q : FiniteFourierPolynomial n) (y : UnitAddTorus (Fin n)) :
    q.conjugate.eval y = conj (q.eval y) := by
  unfold conjugate
  rw [eval_finset_sum]
  simp only [eval_single, mFourier_neg]
  simp only [eval, Finsupp.sum, map_sum, map_mul]

theorem support_conjugate_subset_box {q : FiniteFourierPolynomial n} {s : ℕ}
    (hq : q.support ⊆ frequencyBox n s) : q.conjugate.support ⊆ frequencyBox n s := by
  intro ω hω
  obtain ⟨a, ha, hω⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hω)
  have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hω)
  rw [heq]
  apply (mem_frequencyBox _ _).2
  intro i
  simpa only [Pi.neg_apply, abs_neg] using (mem_frequencyBox s a).1 (hq ha) i

/-- A finite Fourier polynomial whose evaluation is the squared complex modulus. -/
def normSquare (q : FiniteFourierPolynomial n) : FiniteFourierPolynomial n :=
  mul q q.conjugate

@[simp] theorem eval_normSquare (q : FiniteFourierPolynomial n) (y : UnitAddTorus (Fin n)) :
    q.normSquare.eval y = (‖q.eval y‖ ^ 2 : ℝ) := by
  rw [normSquare, eval_mul, eval_conjugate, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem support_normSquare_subset_box {q : FiniteFourierPolynomial n} {s : ℕ}
    (hq : q.support ⊆ frequencyBox n s) : q.normSquare.support ⊆ frequencyBox n (2 * s) := by
  simpa only [normSquare, two_mul] using support_mul_subset_box hq (support_conjugate_subset_box hq)

end FiniteFourierPolynomial

/-- Symmetric finite truncation of the integral Fourier coefficients. -/
def fourierTruncation {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ) (s : ℕ) :
    FiniteFourierPolynomial n :=
  Finsupp.onFinset (frequencyBox n s)
    (fun ω ↦ if ω ∈ frequencyBox n s then mFourierCoeff g ω else 0)
    (by intro ω hω; by_contra h; simp [h] at hω)

@[simp] theorem fourierTruncation_apply {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ) (s : ℕ)
    (ω : Fin n → ℤ) :
    fourierTruncation g s ω = if ω ∈ frequencyBox n s then mFourierCoeff g ω else 0 := rfl

theorem support_fourierTruncation_subset {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ) (s : ℕ) :
    (fourierTruncation g s).support ⊆ frequencyBox n s := Finsupp.support_onFinset_subset

theorem eval_fourierTruncation {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ) (s : ℕ)
    (y : UnitAddTorus (Fin n)) :
    (fourierTruncation g s).eval y =
      ∑ ω ∈ frequencyBox n s, mFourierCoeff g ω * mFourier ω y := by
  unfold FiniteFourierPolynomial.eval Finsupp.sum
  rw [Finset.sum_subset (support_fourierTruncation_subset g s)]
  · apply Finset.sum_congr rfl
    intro ω hω
    simp only [fourierTruncation_apply, ite_eq_left hω]
  · intro ω hω hnot
    change fourierTruncation g s ω * mFourier ω y = 0
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]

theorem l1Norm_fourierTruncation_le {n : ℕ} {g : UnitAddTorus (Fin n) → ℂ}
    (hg : Summable (fun ω ↦ ‖mFourierCoeff g ω‖)) (s : ℕ) :
    (fourierTruncation g s).l1Norm ≤ fourierL1Norm g := by
  rw [FiniteFourierPolynomial.l1Norm_eq_tsum]
  apply Summable.tsum_le_tsum _ (FiniteFourierPolynomial.summable_norm _) hg
  intro ω
  by_cases hω : ω ∈ frequencyBox n s <;> simp [fourierTruncation_apply, hω]

/-- Absolute convergence reconstructs a continuous torus function pointwise. -/
theorem hasSum_fourier_of_summable {n : ℕ} (g : C(UnitAddTorus (Fin n), ℂ))
    (hg : Summable (fun ω ↦ ‖mFourierCoeff g ω‖)) (y : UnitAddTorus (Fin n)) :
    HasSum (fun ω ↦ mFourierCoeff g ω * mFourier ω y) (g y) := by
  simpa only [smul_eq_mul] using hasSum_mFourier_series_apply_of_summable hg.of_norm y

theorem norm_le_fourierL1Norm {n : ℕ} (g : C(UnitAddTorus (Fin n), ℂ))
    (hg : Summable (fun ω ↦ ‖mFourierCoeff g ω‖)) (y : UnitAddTorus (Fin n)) :
    ‖g y‖ ≤ fourierL1Norm g := by
  rw [← (hasSum_fourier_of_summable g hg y).tsum_eq]
  have hnorm : Summable (fun ω ↦ ‖mFourierCoeff g ω * mFourier ω y‖) := by
    simpa only [norm_mul, norm_mFourier_apply, mul_one] using hg
  simpa only [norm_mul, norm_mFourier_apply, mul_one, fourierL1Norm] using
    norm_tsum_le_tsum_norm hnorm

theorem norm_eval_fourierTruncation_le {n : ℕ} {g : UnitAddTorus (Fin n) → ℂ}
    (hg : Summable (fun ω ↦ ‖mFourierCoeff g ω‖)) (s : ℕ) (y : UnitAddTorus (Fin n)) :
    ‖(fourierTruncation g s).eval y‖ ≤ fourierL1Norm g :=
  (FiniteFourierPolynomial.norm_eval_le_l1Norm _ _).trans (l1Norm_fourierTruncation_le hg s)

theorem coefficientTailNorm_nonneg {n : ℕ} (c : (Fin n → ℤ) → ℂ) (s : ℕ) :
    0 ≤ coefficientTailNorm c s := tsum_nonneg (fun _ ↦ norm_nonneg _)

/-- The pointwise truncation error is at most the exact omitted coefficient mass. -/
theorem norm_sub_fourierTruncation_le {n : ℕ} (g : C(UnitAddTorus (Fin n), ℂ))
    (hg : Summable (fun ω ↦ ‖mFourierCoeff g ω‖)) (s : ℕ) (y : UnitAddTorus (Fin n)) :
    ‖g y - (fourierTruncation g s).eval y‖ ≤ coefficientTailNorm (mFourierCoeff g) s := by
  let c : (Fin n → ℤ) → ℂ := fun ω ↦ mFourierCoeff g ω * mFourier ω y
  have hnorm : Summable (fun ω ↦ ‖c ω‖) := by
    simpa only [c, norm_mul, norm_mFourier_apply, mul_one] using hg
  have hsplit := hnorm.of_norm.sum_add_tsum_subtype_compl (frequencyBox n s)
  have hsum : (∑' ω, c ω) = g y := (hasSum_fourier_of_summable g hg y).tsum_eq
  have herr : g y - (fourierTruncation g s).eval y =
      ∑' ω : {ω // ω ∉ frequencyBox n s}, c ω := by
    rw [eval_fourierTruncation]
    change g y - ∑ ω ∈ frequencyBox n s, c ω = _
    rw [hsum] at hsplit
    exact eq_sub_of_add_eq' hsplit |>.symm
  rw [herr]
  have hbound := norm_tsum_le_tsum_norm (hnorm.subtype (fun ω ↦ ω ∉ frequencyBox n s))
  simp only [c, norm_mul, norm_mFourier_apply, mul_one] at hbound
  refine hbound.trans_eq ?_
  apply tsum_congr_set_coe (fun ω ↦ ‖mFourierCoeff g ω‖)
  ext ω
  change (ω ∉ frequencyBox n s) ↔ s < frequencyRadius ω
  simp only [mem_frequencyBox_iff_radius_le, not_le]

end OptimalConvergenceRates.StretchedExponentialConvergence
