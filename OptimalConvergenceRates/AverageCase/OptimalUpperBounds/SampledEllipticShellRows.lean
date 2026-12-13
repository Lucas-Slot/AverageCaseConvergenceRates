import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticAngularRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryCoefficientControl

/-! # Coefficient tests for the normalized elliptic Taylor rows

A linear or a quadratic always satisfies the angular coefficient test. For a cubic
at its true trace-free center the test follows from its two harmonic coordinates. -/

noncomputable section

open Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_angular_add (k : ℕ) (u v : ℝ[X]) :
    ellipticAngularDerivative k (u + v) = ellipticAngularDerivative k u + ellipticAngularDerivative k v := by
  simp only [ellipticAngularDerivative, map_add]
  ring

theorem elliptic_angular_const_mul (k : ℕ) (a : ℝ) (u : ℝ[X]) :
    ellipticAngularDerivative k (C a * u) = C a * ellipticAngularDerivative k u := by
  simp [ellipticAngularDerivative, derivative_mul]
  ring

private def coeffMass (q : ℝ[X]) : ℝ := ∑ k ∈ q.support, |q.coeff k|

private theorem coeffMass_nonneg (q : ℝ[X]) : 0 ≤ coeffMass q :=
  Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)

private theorem abs_coeff_le_mass (q : ℝ[X]) (k : ℕ) : |q.coeff k| ≤ coeffMass q := by
  classical
  by_cases h : k ∈ q.support
  · exact Finset.single_le_sum (fun j (_ : j ∈ q.support) ↦ abs_nonneg (q.coeff j)) h
  · simpa only [notMem_support_iff.mp h, abs_zero] using coeffMass_nonneg q

/-- A common coefficient constant works for every nonconstant harmonic slot through degree four. -/
theorem harmonic_angular_comparable :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (i : Fin 4) (a b : ℝ) (k : ℕ),
      let g := ellipticAngularDerivative (i.val + 1) (circleHarmonic (i.val + 1) a b)
      |g.coeff k| ≤ B * ‖circleEval g‖ := by
  classical
  let U (i : Fin 4) := ellipticAngularDerivative (i.val + 1) (circleHarmonicPair (i.val + 1)).1
  let V (i : Fin 4) := ellipticAngularDerivative (i.val + 1) (circleHarmonicPair (i.val + 1)).2
  let c (i : Fin 4) := coeffMass (U i) + coeffMass (V i)
  have hc (i : Fin 4) : 0 ≤ c i := add_nonneg (coeffMass_nonneg _) (coeffMass_nonneg _)
  let B := 1 + ∑ i, c i
  have hb : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg (fun i _ ↦ hc i))
  refine ⟨B, hb, ?_⟩
  intro i a b k g
  have h := elliptic_harmonic_detects i.val a b
  have he : g = C a * U i + C b * V i := by
    simp only [g, circleHarmonic, elliptic_angular_add, elliptic_angular_const_mul, U, V]
  have hC : c i ≤ B := (single_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 4))) ↦ hc j)
    (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  change max |a| |b| ≤ ‖circleEval g‖ at h
  calc |g.coeff k| = |a * (U i).coeff k + b * (V i).coeff k| := by rw [he, coeff_add, coeff_C_mul, coeff_C_mul]
       _ ≤ |a| * |(U i).coeff k| + |b| * |(V i).coeff k| := by
         simpa only [abs_mul] using (abs_add_le (a * (U i).coeff k) (b * (V i).coeff k))
       _ ≤ ‖circleEval g‖ * coeffMass (U i) + ‖circleEval g‖ * coeffMass (V i) :=
         add_le_add (mul_le_mul ((le_max_left ..).trans h) (abs_coeff_le_mass ..) (abs_nonneg _) (norm_nonneg _))
           (mul_le_mul ((le_max_right ..).trans h) (abs_coeff_le_mass ..) (abs_nonneg _) (norm_nonneg _))
       _ = c i * ‖circleEval g‖ := by dsimp [c]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)

/-- The angular derivatives of every linear and every quadratic are harmonic.
The discarded quadratic coordinate is its radial part. -/
theorem low_angular_harmonic (j : Fin 2) (q : ℝ[X]) (hd : q.natDegree ≤ j.val + 1) :
    ∃ a b : ℝ, ellipticAngularDerivative (j.val + 1) q =
      ellipticAngularDerivative (j.val + 1) (circleHarmonic (j.val + 1) a b) := by
  fin_cases j
  · change q.natDegree ≤ 1 at hd
    refine ⟨q.coeff 1, q.coeff 0, ?_⟩
    change ellipticAngularDerivative 1 q = ellipticAngularDerivative 1 _
    congr 1
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (n := 2) (by omega)]
    simp [circleHarmonic, circleHarmonicPair, Finset.sum_range_succ, add_comm]
  · change q.natDegree ≤ 2 at hd
    let a := (q.coeff 2 - q.coeff 0) / 2
    let b := q.coeff 1 / 2
    let radial := (q.coeff 2 + q.coeff 0) / 2
    refine ⟨a, b, ?_⟩
    have he : q = circleHarmonic 2 a b + C radial * (1 + X ^ 2) := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
      apply Polynomial.funext
      intro z
      simp [circleHarmonic, circleHarmonicPair, a, b, radial, Finset.sum_range_succ]
      <;> ring
    change ellipticAngularDerivative 2 q = _
    rw [he, elliptic_angular_add, (elliptic_radial_angular radial 0).1, add_zero]

theorem angular_jet_ceiling {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} {D : ℝ}
    (hD : 0 ≤ D) (i : Fin 4)
    (hj : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) (i.val + 1)| ≤ D) :
    ‖circleEval (ellipticAngularDerivative (i.val + 1) (realBinaryRow p (i.val + 1)))‖ ≤ 3240 * D := by
  let k := i.val + 1
  let q := realBinaryRow p k
  have hk : k ≤ 4 := by dsimp [k]; omega
  have hdeg : q.natDegree < 5 := (binaryRow_degree _).trans_lt (by omega)
  have he : ‖circleEval q‖ ≤ 405 * D := by
    change ‖q.eval₂ ofRealHom I‖ ≤ _
    rw [eval₂_eq_sum_range' ofRealHom hdeg]
    calc _ ≤ ∑ j ∈ range 5, ‖ofRealHom (q.coeff j) * I ^ j‖ := norm_sum_le ..
         _ ≤ ∑ _j ∈ range 5, D * 3^4 := by
           apply sum_le_sum
           intro j hj'
           simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
           change ‖((q.coeff j : ℝ) : ℂ)‖ ≤ _
           rw [Complex.norm_real]
           exact (realBinaryRow_inner hD hj j).trans (mul_le_mul_of_nonneg_left
             (pow_le_pow_right₀ (by norm_num) hk) hD)
         _ = _ := by norm_num <;> ring
  change ‖circleEval (ellipticAngularDerivative k q)‖ ≤ _
  rw [circleEval_angular, norm_mul, norm_mul, norm_mul]
  simp only [norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_natCast]
  have hkr : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  calc _ ≤ (2 * 4) * (405 * D) := mul_le_mul (by linarith) he (norm_nonneg _) (by norm_num)
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
