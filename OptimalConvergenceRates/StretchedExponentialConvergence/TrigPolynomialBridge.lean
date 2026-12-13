import OptimalConvergenceRates.StretchedExponentialConvergence.TrigSOS
import OptimalConvergenceRates.StretchedExponentialConvergence.CubeDescent

/-!
# Polynomial realization of finite Fourier roots

Frequencies in `[-s,s]^n` are represented in paired cosine/sine variables by
polynomials of total degree at most `n*s`. Their real and imaginary parts provide
the real polynomial roots needed by direct product-circle descent.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open MvPolynomial QuarticConvergence
open scoped ComplexConjugate

variable {n : ℕ}

/-- Extract the real coefficients of a complex multivariate polynomial. -/
def polynomialRealPart {σ : Type*} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d).re

/-- Extract the imaginary coefficients of a complex multivariate polynomial. -/
def polynomialImagPart {σ : Type*} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d).im

theorem polynomialRealPart_totalDegree_le {σ : Type*} (P : MvPolynomial σ ℂ) :
    (polynomialRealPart P).totalDegree ≤ P.totalDegree := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  exact (MvPolynomial.totalDegree_monomial_le d _).trans (MvPolynomial.le_totalDegree hd)

theorem polynomialImagPart_totalDegree_le {σ : Type*} (P : MvPolynomial σ ℂ) :
    (polynomialImagPart P).totalDegree ≤ P.totalDegree := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  exact (MvPolynomial.totalDegree_monomial_le d _).trans (MvPolynomial.le_totalDegree hd)

theorem eval_polynomialRealPart {σ : Type*} (P : MvPolynomial σ ℂ) (z : σ → ℝ) :
    MvPolynomial.eval z (polynomialRealPart P) =
      (MvPolynomial.eval (fun i ↦ (z i : ℂ)) P).re := by
  classical
  conv_rhs => rw [P.as_sum]
  simp only [polynomialRealPart, map_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [MvPolynomial.eval_monomial, Finsupp.prod, ← Complex.ofReal_pow,
    ← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

theorem eval_polynomialImagPart {σ : Type*} (P : MvPolynomial σ ℂ) (z : σ → ℝ) :
    MvPolynomial.eval z (polynomialImagPart P) =
      (MvPolynomial.eval (fun i ↦ (z i : ℂ)) P).im := by
  classical
  conv_rhs => rw [P.as_sum]
  simp only [polynomialImagPart, map_sum, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [MvPolynomial.eval_monomial, Finsupp.prod, ← Complex.ofReal_pow,
    ← Complex.ofReal_prod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add]

/-- The paired real coordinates of the product of Fourier unit circles. -/
def torusCirclePoint (y : UnitAddTorus (Fin n)) : CubeCircleVar n → ℝ :=
  fun v ↦ if v.2 then (fourier 1 (y v.1)).im else (fourier 1 (y v.1)).re

theorem torusCirclePoint_mem (y : UnitAddTorus (Fin n)) :
    torusCirclePoint y ∈ ProductCircle n := by
  intro i
  dsimp [torusCirclePoint]
  rw [← Complex.normSq_add_mul_I, Complex.re_add_im]
  simp only [Circle.normSq_coe]

/-- The linear paired-coordinate expression for one positive or negative frequency. -/
def circleFrequencyLinear (i : Fin n) (k : ℤ) : MvPolynomial (CubeCircleVar n) ℂ :=
  X (i, false) + C (if 0 ≤ k then Complex.I else -Complex.I) * X (i, true)

theorem circleFrequencyLinear_totalDegree_le (i : Fin n) (k : ℤ) :
    (circleFrequencyLinear i k).totalDegree ≤ 1 := by
  unfold circleFrequencyLinear
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · simp
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    simp

/-- The paired-coordinate polynomial for an integer Fourier frequency. -/
def circleFrequencyPolynomial (ω : Fin n → ℤ) : MvPolynomial (CubeCircleVar n) ℂ :=
  ∏ i, circleFrequencyLinear i (ω i) ^ (ω i).natAbs

theorem circleFrequencyPolynomial_totalDegree_le (ω : Fin n → ℤ) :
    (circleFrequencyPolynomial ω).totalDegree ≤ ∑ i, (ω i).natAbs := by
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  exact (MvPolynomial.totalDegree_pow _ _).trans (by
    simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left (ω i).natAbs (circleFrequencyLinear_totalDegree_le i (ω i))))

theorem circleFrequencyPolynomial_totalDegree_le_mul {s : ℕ} {ω : Fin n → ℤ}
    (hω : frequencyInBox s ω) :
    (circleFrequencyPolynomial ω).totalDegree ≤ n * s := by
  apply (circleFrequencyPolynomial_totalDegree_le ω).trans
  calc
    ∑ i, (ω i).natAbs ≤ ∑ _i : Fin n, s := by
      apply Finset.sum_le_sum
      intro i hi
      have hi : ((ω i).natAbs : ℤ) ≤ (s : ℤ) := by
        simpa only [Int.natCast_natAbs] using hω i
      exact_mod_cast hi
    _ = n * s := by simp

theorem eval_circleFrequencyLinear (i : Fin n) (k : ℤ) (y : UnitAddTorus (Fin n)) :
    MvPolynomial.eval (fun v ↦ (torusCirclePoint y v : ℂ)) (circleFrequencyLinear i k) =
      if 0 ≤ k then fourier 1 (y i) else conj (fourier 1 (y i)) := by
  by_cases hk : 0 ≤ k
  · simpa [circleFrequencyLinear, torusCirclePoint, hk, mul_comm] using
      Complex.re_add_im (fourier 1 (y i))
  · apply Complex.ext <;> simp [circleFrequencyLinear, torusCirclePoint, hk]

theorem fourier_nat_eq_pow (m : ℕ) (t : UnitAddCircle) :
    fourier (m : ℤ) t = fourier 1 t ^ m := by
  induction m with
  | zero => simp only [Nat.cast_zero, fourier_zero, pow_zero]
  | succ m ih => rw [Nat.cast_add, Nat.cast_one, fourier_add, ih, pow_succ]

theorem eval_circleFrequencyPolynomial (ω : Fin n → ℤ) (y : UnitAddTorus (Fin n)) :
    MvPolynomial.eval (fun v ↦ (torusCirclePoint y v : ℂ))
      (circleFrequencyPolynomial ω) = UnitAddTorus.mFourier ω y := by
  simp only [circleFrequencyPolynomial, map_prod, map_pow, eval_circleFrequencyLinear,
    UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i hi
  cases hω : ω i with
  | ofNat m =>
      exact (fourier_nat_eq_pow m (y i)).symm
  | negSucc m =>
      simp only [Int.negSucc_not_nonneg, ite_false, Int.natAbs_negSucc]
      rw [Int.negSucc_eq, fourier_neg]
      simpa only [Nat.cast_add, Nat.cast_one, map_pow] using
        congrArg (starRingEnd ℂ) (fourier_nat_eq_pow (m + 1) (y i)).symm

/-- The complex paired-coordinate realization of a finite Fourier polynomial. -/
def finiteFourierPolynomialLift (q : FiniteFourierPolynomial n) :
    MvPolynomial (CubeCircleVar n) ℂ :=
  ∑ ω ∈ q.support, C (q ω) * circleFrequencyPolynomial ω

theorem finiteFourierPolynomialLift_totalDegree_le {s : ℕ}
    (q : FiniteFourierPolynomial n)
    (hsupport : ∀ ω ∈ q.support, frequencyInBox s ω) :
    (finiteFourierPolynomialLift q).totalDegree ≤ n * s := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro ω hω
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simpa only [MvPolynomial.totalDegree_C, zero_add] using
    circleFrequencyPolynomial_totalDegree_le_mul (hsupport ω hω)

theorem eval_finiteFourierPolynomialLift (q : FiniteFourierPolynomial n)
    (y : UnitAddTorus (Fin n)) :
    MvPolynomial.eval (fun v ↦ (torusCirclePoint y v : ℂ))
      (finiteFourierPolynomialLift q) = q.eval y := by
  simp only [finiteFourierPolynomialLift, map_sum, map_mul, MvPolynomial.eval_C,
    eval_circleFrequencyPolynomial, FiniteFourierPolynomial.eval, Finsupp.sum]

/-- The first Fourier character parametrizes every complex unit-circle point. -/
theorem exists_fourier_one_eq (z : Circle) :
    ∃ t : UnitAddCircle, fourier 1 t = (z : ℂ) := by
  refine ⟨((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
  rw [fourier_one, AddCircle.toCircle_apply_mk]
  have htwoPi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  rw [div_one, mul_div_cancel₀ _ htwoPi]
  exact congrArg (fun w : Circle ↦ (w : ℂ)) (Circle.exp_arg z)

/-- Every paired product-circle point is the image of a torus point. -/
theorem torusCirclePoint_surjOn :
    Set.SurjOn (torusCirclePoint (n := n)) Set.univ (ProductCircle n) := by
  intro z hz
  have hnorm (i : Fin n) : ‖(z (i, false) : ℂ) + z (i, true) * Complex.I‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    simpa only [one_pow] using hz i
  have hcircle (i : Fin n) :
      ∃ t : UnitAddCircle, fourier 1 t = (z (i, false) : ℂ) + z (i, true) * Complex.I :=
    exists_fourier_one_eq ⟨_, mem_sphere_zero_iff_norm.mpr (hnorm i)⟩
  choose y hy using hcircle
  refine ⟨y, Set.mem_univ _, ?_⟩
  funext v
  rcases v with ⟨i, b⟩
  cases b <;> simp [torusCirclePoint, hy]

/-- The real polynomial root associated with a finite Fourier polynomial. -/
def finiteFourierRealRoot (q : FiniteFourierPolynomial n) :
    MvPolynomial (CubeCircleVar n) ℝ := polynomialRealPart (finiteFourierPolynomialLift q)

/-- The imaginary polynomial root associated with a finite Fourier polynomial. -/
def finiteFourierImagRoot (q : FiniteFourierPolynomial n) :
    MvPolynomial (CubeCircleVar n) ℝ := polynomialImagPart (finiteFourierPolynomialLift q)

theorem finiteFourierRealRoot_totalDegree_le {s : ℕ} (q : FiniteFourierPolynomial n)
    (hsupport : ∀ ω ∈ q.support, frequencyInBox s ω) :
    (finiteFourierRealRoot q).totalDegree ≤ n * s :=
  (polynomialRealPart_totalDegree_le _).trans
    (finiteFourierPolynomialLift_totalDegree_le q hsupport)

theorem finiteFourierImagRoot_totalDegree_le {s : ℕ} (q : FiniteFourierPolynomial n)
    (hsupport : ∀ ω ∈ q.support, frequencyInBox s ω) :
    (finiteFourierImagRoot q).totalDegree ≤ n * s :=
  (polynomialImagPart_totalDegree_le _).trans
    (finiteFourierPolynomialLift_totalDegree_le q hsupport)

theorem eval_finiteFourierRealRoot (q : FiniteFourierPolynomial n)
    (y : UnitAddTorus (Fin n)) :
    MvPolynomial.eval (torusCirclePoint y) (finiteFourierRealRoot q) = (q.eval y).re := by
  rw [finiteFourierRealRoot, eval_polynomialRealPart, eval_finiteFourierPolynomialLift]

theorem eval_finiteFourierImagRoot (q : FiniteFourierPolynomial n)
    (y : UnitAddTorus (Fin n)) :
    MvPolynomial.eval (torusCirclePoint y) (finiteFourierImagRoot q) = (q.eval y).im := by
  rw [finiteFourierImagRoot, eval_polynomialImagPart, eval_finiteFourierPolynomialLift]

/-- A finite Fourier SOS for a cube polynomial gives its canonical preordering
certificate. The full weighted degree is exactly bounded by `2*n*s`. -/
theorem finiteFourierSOS_to_boxPreordering {N s : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (q : Fin N → FiniteFourierPolynomial n)
    (hsupport : ∀ a ω, ω ∈ (q a).support → frequencyInBox s ω)
    (hidentity : ∀ y, cosineLift p y =
      ∑ a, (((q a).eval y).re ^ 2 + ((q a).eval y).im ^ 2)) :
    p ∈ BoxPreordering n (2 * n * s) := by
  classical
  let P : Fin (N + N) → MvPolynomial (CubeCircleVar n) ℝ :=
    Fin.addCases (fun a ↦ finiteFourierRealRoot (q a))
      (fun a ↦ finiteFourierImagRoot (q a))
  apply productCircleSOS_to_boxPreordering_of_degree_le_mul P
  · intro a
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) a
    · simpa only [P, Fin.addCases_left] using
        finiteFourierRealRoot_totalDegree_le (q j) (hsupport j)
    · simpa only [P, Fin.addCases_right] using
        finiteFourierImagRoot_totalDegree_le (q j) (hsupport j)
  · intro z hz
    obtain ⟨y, _, rfl⟩ := torusCirclePoint_surjOn hz
    change cosineLift p y = ∑ a, (MvPolynomial.eval (torusCirclePoint y) (P a)) ^ 2
    rw [Fin.sum_univ_add]
    simp only [P, Fin.addCases_left, Fin.addCases_right, eval_finiteFourierRealRoot,
      eval_finiteFourierImagRoot]
    rw [← Finset.sum_add_distrib]
    exact hidentity y

/-- Exact finite residual repair followed by polynomial realization and cube descent.
The repair adds precisely the coefficient ℓ¹ norm and stays at cube order `2*n*s`. -/
theorem finiteFourier_residualRepair_to_boxPreordering (q : FiniteFourierPolynomial n)
    (s : ℕ) (hsupport : ∀ ω ∈ q.support, frequencyInBox (2 * s) ω)
    (p : MvPolynomial (Fin n) ℝ)
    (heval : ∀ y, q.eval y = (cosineLift p y : ℂ)) :
    p + C q.l1Norm ∈ BoxPreordering n (2 * n * s) := by
  obtain ⟨N, root, hroot, hidentity⟩ :=
    finiteFourier_residualRepair q s hsupport (cosineLift p) heval
  apply finiteFourierSOS_to_boxPreordering root hroot
  intro y
  simpa only [cosineLift, map_add, MvPolynomial.eval_C] using hidentity y

/-- A finite Fourier approximation and its real residual give a cube certificate after
adding the residual coefficient norm. Only the combined identity must be a cosine lift;
the individual approximation roots and residual need not be invariant under reflections. -/
theorem finiteFourier_approximation_to_boxPreordering {N s : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (q : Fin N → FiniteFourierPolynomial n)
    (e : FiniteFourierPolynomial n)
    (hroot : ∀ a ω, ω ∈ (q a).support → frequencyInBox s ω)
    (hsupport : ∀ ω ∈ e.support, frequencyInBox (2 * s) ω)
    (hreal : ∀ y, (e.eval y).im = 0)
    (happrox : ∀ y, cosineLift p y =
      (∑ a, (((q a).eval y).re ^ 2 + ((q a).eval y).im ^ 2)) + (e.eval y).re) :
    p + C e.l1Norm ∈ BoxPreordering n (2 * n * s) := by
  have heval (y : UnitAddTorus (Fin n)) : e.eval y = ((e.eval y).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hreal y
  obtain ⟨M, repair, hrepairSupport, hrepair⟩ :=
    finiteFourier_residualRepair e s hsupport (fun y ↦ (e.eval y).re) heval
  let root : Fin (N + M) → FiniteFourierPolynomial n := Fin.addCases q repair
  apply finiteFourierSOS_to_boxPreordering root
  · intro a
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) a
    · simpa only [root, Fin.addCases_left] using hroot j
    · simpa only [root, Fin.addCases_right] using hrepairSupport j
  · intro y
    rw [show cosineLift (p + C e.l1Norm) y = cosineLift p y + e.l1Norm by
      simp only [cosineLift, map_add, MvPolynomial.eval_C]]
    rw [happrox, add_assoc, hrepair, Fin.sum_univ_add]
    simp only [root, Fin.addCases_left, Fin.addCases_right]

end OptimalConvergenceRates.StretchedExponentialConvergence
