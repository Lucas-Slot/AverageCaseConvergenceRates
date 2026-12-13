import OptimalConvergenceRates.StretchedExponentialConvergence.FourierNorm

/-!
# Finite Fourier residual repair

Every frequency in `[-2*s,2*s]^n` is a difference of frequencies in `[-s,s]^n`.
A normalized complex square then repairs each coefficient using exactly its absolute
value. Summing over every frequency avoids choosing conjugate-pair representatives.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open scoped ComplexConjugate

variable {n : ℕ}

/-- Coordinatewise support in the integer frequency box `[-s,s]^n`. -/
def frequencyInBox (s : ℕ) (ω : Fin n → ℤ) : Prop :=
  ∀ i, |ω i| ≤ (s : ℤ)

/-- The first root frequency in the splitting of a residual frequency. -/
def frequencySplitLeft (s : ℕ) (ω : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ if 0 ≤ ω i then (s : ℤ) else -(s : ℤ)

/-- The second root frequency; subtracting it from the first recovers `ω`. -/
def frequencySplitRight (s : ℕ) (ω : Fin n → ℤ) : Fin n → ℤ :=
  frequencySplitLeft s ω - ω

theorem frequencySplitLeft_mem (s : ℕ) (ω : Fin n → ℤ) :
    frequencyInBox s (frequencySplitLeft s ω) := by
  intro i
  dsimp [frequencySplitLeft]
  split <;> simp

theorem frequencySplitRight_mem {s : ℕ} {ω : Fin n → ℤ}
    (hω : frequencyInBox (2 * s) ω) : frequencyInBox s (frequencySplitRight s ω) := by
  intro i
  have hi := abs_le.mp (hω i)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hi
  apply abs_le.mpr
  dsimp [frequencySplitRight, frequencySplitLeft]
  split <;> omega

theorem frequencySplit_sub (s : ℕ) (ω : Fin n → ℤ) :
    frequencySplitLeft s ω - frequencySplitRight s ω = ω := by
  simp only [frequencySplitRight, sub_sub_cancel]

/-- A coefficientwise repair root. The formula also gives zero when `c = 0`. -/
def complexRepairRoot (c u v : ℂ) : ℂ :=
  (c * u + (‖c‖ : ℂ) * v) / (Real.sqrt (2 * ‖c‖) : ℂ)

/-- A single repaired coefficient is a complex squared modulus, with no loss in its
absolute-value budget. No conjugate-symmetry hypothesis is needed for this identity. -/
theorem normSq_complexRepairRoot (c u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Complex.normSq (complexRepairRoot c u v) =
      ‖c‖ + (c * u * conj v).re := by
  by_cases hc : c = 0
  · simp [complexRepairRoot, hc]
  have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcross : c * u * conj ((‖c‖ : ℂ) * v) =
      (‖c‖ : ℂ) * (c * u * conj v) := by
    simp only [map_mul, Complex.conj_ofReal]
    ring
  have hnum : Complex.normSq (c * u + (‖c‖ : ℂ) * v) =
      2 * ‖c‖ * (‖c‖ + (c * u * conj v).re) := by
    rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_eq_norm_sq c,
      Complex.normSq_eq_norm_sq u, Complex.normSq_eq_norm_sq v, hu, hv, hcross]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hden : Complex.normSq (Real.sqrt (2 * ‖c‖) : ℂ) = 2 * ‖c‖ := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]
  rw [complexRepairRoot, Complex.normSq_div, hnum, hden]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- Fourier characters have pointwise modulus one. -/
theorem norm_mFourier_apply (ω : Fin n → ℤ) (y : UnitAddTorus (Fin n)) :
    ‖UnitAddTorus.mFourier ω y‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

/-- A repaired Fourier coefficient is the sum of the squares of the real and imaginary
parts of a root using two frequencies from the prescribed root box. -/
theorem complexRepairRoot_mFourier_sq (s : ℕ) (ω : Fin n → ℤ) (c : ℂ)
    (y : UnitAddTorus (Fin n)) :
    let r := complexRepairRoot c
      (UnitAddTorus.mFourier (frequencySplitLeft s ω) y)
      (UnitAddTorus.mFourier (frequencySplitRight s ω) y)
    r.re ^ 2 + r.im ^ 2 = ‖c‖ + (c * UnitAddTorus.mFourier ω y).re := by
  dsimp only
  simp only [pow_two]
  rw [← Complex.normSq_apply, normSq_complexRepairRoot c _ _
    (norm_mFourier_apply _ _) (norm_mFourier_apply _ _)]
  congr 2
  rw [mul_assoc, ← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add,
    ← sub_eq_add_neg, frequencySplit_sub]

/-- The finite Fourier polynomial realizing a single coefficient's repair root. -/
def fourierRepairRoot (s : ℕ) (ω : Fin n → ℤ) (c : ℂ) : FiniteFourierPolynomial n :=
  Finsupp.single (frequencySplitLeft s ω) (c / (Real.sqrt (2 * ‖c‖) : ℂ)) +
    Finsupp.single (frequencySplitRight s ω)
      ((‖c‖ : ℂ) / (Real.sqrt (2 * ‖c‖) : ℂ))

theorem eval_fourierRepairRoot (s : ℕ) (ω : Fin n → ℤ) (c : ℂ)
    (y : UnitAddTorus (Fin n)) :
    (fourierRepairRoot s ω c).eval y = complexRepairRoot c
      (UnitAddTorus.mFourier (frequencySplitLeft s ω) y)
      (UnitAddTorus.mFourier (frequencySplitRight s ω) y) := by
  simp only [fourierRepairRoot, FiniteFourierPolynomial.eval_add,
    FiniteFourierPolynomial.eval_single, complexRepairRoot]
  ring

/-- A residual coefficient in the doubled box is repaired using only frequencies in
the original box, including in the zero-coefficient case. -/
theorem fourierRepairRoot_support {s : ℕ} {ω : Fin n → ℤ}
    (hω : frequencyInBox (2 * s) ω) (c : ℂ) :
    ∀ ν ∈ (fourierRepairRoot s ω c).support, frequencyInBox s ν := by
  classical
  intro ν hν
  by_cases ha : ν = frequencySplitLeft s ω
  · exact ha ▸ frequencySplitLeft_mem s ω
  by_cases hb : ν = frequencySplitRight s ω
  · exact hb ▸ frequencySplitRight_mem hω
  have hzero : (fourierRepairRoot s ω c) ν = 0 := by
    simp [fourierRepairRoot, Ne.symm ha, Ne.symm hb]
  exact False.elim ((Finsupp.mem_support_iff.mp hν) hzero)

/-- The finite residual-repair identity. Summing over all supported frequencies gives
the exact coefficient ℓ¹ budget, with no conjugate-pair selection or dimension factor. -/
theorem finiteFourier_residualRepair_identity (q : FiniteFourierPolynomial n) (s : ℕ)
    (y : UnitAddTorus (Fin n)) :
    (q.eval y).re + q.l1Norm =
      ∑ ω ∈ q.support,
        (((fourierRepairRoot s ω (q ω)).eval y).re ^ 2 +
          ((fourierRepairRoot s ω (q ω)).eval y).im ^ 2) := by
  simp only [eval_fourierRepairRoot, complexRepairRoot_mFourier_sq]
  simp only [FiniteFourierPolynomial.eval, FiniteFourierPolynomial.l1Norm, Finsupp.sum,
    Complex.re_sum, Finset.sum_add_distrib]
  exact add_comm _ _

/-- A real finite Fourier residual supported in the doubled box becomes a finite sum
of real squares after adding its coefficient norm. Each complex root has support in
the original box; its real and imaginary parts supply the two displayed real roots. -/
theorem finiteFourier_residualRepair (q : FiniteFourierPolynomial n) (s : ℕ)
    (hsupport : ∀ ω ∈ q.support, frequencyInBox (2 * s) ω)
    (f : UnitAddTorus (Fin n) → ℝ)
    (hreal : ∀ y, q.eval y = (f y : ℂ)) :
    ∃ N : ℕ, ∃ root : Fin N → FiniteFourierPolynomial n,
      (∀ a ω, ω ∈ (root a).support → frequencyInBox s ω) ∧
      ∀ y, f y + q.l1Norm =
        ∑ a, (((root a).eval y).re ^ 2 + ((root a).eval y).im ^ 2) := by
  classical
  let e := (Fintype.equivFin {ω // ω ∈ q.support}).symm
  refine ⟨Fintype.card {ω // ω ∈ q.support},
    fun a ↦ fourierRepairRoot s (e a).val (q (e a).val), ?_, ?_⟩
  · intro a ω hω
    exact fourierRepairRoot_support (hsupport _ (e a).property) _ ω hω
  · intro y
    calc
      f y + q.l1Norm = (q.eval y).re + q.l1Norm := by rw [hreal, Complex.ofReal_re]
      _ = ∑ ω ∈ q.support,
          (((fourierRepairRoot s ω (q ω)).eval y).re ^ 2 +
            ((fourierRepairRoot s ω (q ω)).eval y).im ^ 2) :=
        finiteFourier_residualRepair_identity q s y
      _ = ∑ ω : {ω // ω ∈ q.support},
          (((fourierRepairRoot s ω.val (q ω.val)).eval y).re ^ 2 +
            ((fourierRepairRoot s ω.val (q ω.val)).eval y).im ^ 2) :=
        (Finset.sum_coe_sort _ _).symm
      _ = ∑ a,
          (((fourierRepairRoot s (e a).val (q (e a).val)).eval y).re ^ 2 +
            ((fourierRepairRoot s (e a).val (q (e a).val)).eval y).im ^ 2) :=
        (e.sum_comp _).symm

end OptimalConvergenceRates.StretchedExponentialConvergence
