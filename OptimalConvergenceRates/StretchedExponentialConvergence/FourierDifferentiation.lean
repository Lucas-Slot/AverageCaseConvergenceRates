import OptimalConvergenceRates.StretchedExponentialConvergence.FourierTail
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coordinate differentiation and Fourier coefficient decay

The product Haar integral is split at one coordinate by a measure-preserving
equivalence. Periodic one-dimensional integration by parts then gives coefficient
decay without a polarization loss or an unproved multivariate differentiation rule.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open MeasureTheory UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Fubini's theorem with any one coordinate separated from the product torus. -/
theorem integral_torus_insertNth {n : ℕ} {f : UnitAddTorus (Fin (n + 1)) → ℂ}
    (hf : Continuous f) (j : Fin (n + 1)) :
    (∫ x, f x) = ∫ y : UnitAddTorus (Fin n), ∫ t : UnitAddCircle, f (j.insertNth t y) := by
  have hcont : Continuous
      (fun p : UnitAddCircle × UnitAddTorus (Fin n) ↦ f (j.insertNth p.1 p.2)) :=
    hf.comp (Continuous.finInsertNth (A := fun _ : Fin (n + 1) ↦ UnitAddCircle)
      j continuous_fst continuous_snd)
  have hint : Integrable
      (fun p : UnitAddCircle × UnitAddTorus (Fin n) ↦ f (j.insertNth p.1 p.2)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    (∫ x, f x) = ∫ p : UnitAddCircle × UnitAddTorus (Fin n), f (j.insertNth p.1 p.2) := by
      symm
      have hpres :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) j).symm
      simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk] using hpres.integral_comp' f
    _ = _ := integral_prod_symm _ hint

/-- A Fourier character splits exactly into the selected and remaining coordinates. -/
theorem mFourier_insertNth {n : ℕ} (ω : Fin (n + 1) → ℤ) (j : Fin (n + 1))
    (t : UnitAddCircle) (y : UnitAddTorus (Fin n)) :
    mFourier ω (j.insertNth t y) =
      fourier (ω j) t * mFourier (fun i ↦ ω (j.succAbove i)) y := by
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [Fin.prod_univ_succAbove _ j]
  simp

/-- The integral coefficient is an outer integral of one-dimensional slice coefficients. -/
theorem mFourierCoeff_eq_integral_slice {n : ℕ} {g : UnitAddTorus (Fin (n + 1)) → ℂ}
    (hg : Continuous g) (ω : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    mFourierCoeff g ω = ∫ y : UnitAddTorus (Fin n),
      mFourier (fun i ↦ -ω (j.succAbove i)) y *
        fourierCoeff (fun t : UnitAddCircle ↦ g (j.insertNth t y)) (ω j) := by
  simp only [mFourierCoeff, smul_eq_mul]
  have hcont : Continuous (fun t ↦ mFourier (-ω) t * g t) :=
    (mFourier (-ω)).continuous.mul hg
  rw [integral_torus_insertNth hcont j]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [smul_eq_mul, mFourier_insertNth, Pi.neg_apply, fourierCoeff]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  ring

/-- The normalized Haar probability measure introduces no extra factor in a slice bound. -/
theorem norm_mFourierCoeff_le_of_slice {n : ℕ} {g : UnitAddTorus (Fin (n + 1)) → ℂ}
    (hg : Continuous g) (ω : Fin (n + 1) → ℤ) (j : Fin (n + 1)) {M : ℝ}
    (hM : ∀ y : UnitAddTorus (Fin n),
      ‖fourierCoeff (fun t : UnitAddCircle ↦ g (j.insertNth t y)) (ω j)‖ ≤ M) :
    ‖mFourierCoeff g ω‖ ≤ M := by
  rw [mFourierCoeff_eq_integral_slice hg ω j]
  have h := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (UnitAddTorus (Fin n))))
    (f := fun y ↦ mFourier (fun i ↦ -ω (j.succAbove i)) y *
      fourierCoeff (fun t : UnitAddCircle ↦ g (j.insertNth t y)) (ω j)) (C := M)
    (Filter.Eventually.of_forall (fun y ↦ ?_))
  · simpa using h
  · simpa [norm_mul, mFourier, fourier_apply, norm_prod] using hM y

/-- Interval and circle coefficients agree under the period-one normalization. -/
theorem fourierCoeff_eq_fourierCoeffOn_unit (f : UnitAddCircle → ℂ) (m : ℤ) :
    fourierCoeff f m =
      fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (fun t : ℝ ↦ f (t : UnitAddCircle)) m := by
  rw [fourierCoeff_eq_intervalIntegral f m 0, fourierCoeffOn_eq_integral]
  simp

/-- Iterated derivatives preserve period one because differentiation commutes with translation. -/
theorem periodic_iteratedDeriv {f : ℝ → ℂ} (hf : Function.Periodic f 1) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) 1 := by
  have heq : (fun t ↦ f (t + 1)) = f := funext hf
  have h := congrArg (iteratedDeriv k) heq
  rw [iteratedDeriv_comp_add_const] at h
  exact fun t ↦ congrFun h t

/-- The derivative-chain estimate specializes to actual iterated derivatives of a smooth lift. -/
theorem norm_fourierCoeffOn_unit_le_of_iteratedDeriv {f : ℝ → ℂ} {m : ℤ} {M : ℝ}
    (hm : m ≠ 0) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hperiod : Function.Periodic f 1) (k : ℕ)
    (hM : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖iteratedDeriv k f t‖ ≤ M) :
    ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f m‖ ≤
      (1 / (2 * Real.pi * |(m : ℝ)|)) ^ k * M := by
  have hderiv (j : ℕ) (t : ℝ) :
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv j
      (by exact_mod_cast (ENat.natCast_lt_top j)) t).hasDerivAt
  simpa only [iteratedDeriv_zero] using norm_fourierCoeffOn_unit_le_of_derivatives
    (F := fun j ↦ iteratedDeriv j f) hm
    (fun j ↦ by simpa using periodic_iteratedDeriv hperiod j 0)
    (fun j t _ ↦ hderiv j t)
    (fun j ↦ (hf.continuous_iteratedDeriv j
      (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).intervalIntegrable 0 1) k hM

/-- The real periodic lift of a torus function in one coordinate, with other coordinates fixed. -/
def coordinateLift {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ) (j : Fin n)
    (x : UnitAddTorus (Fin n)) (t : ℝ) : ℂ :=
  g (Function.update x j (t : UnitAddCircle))

theorem coordinateLift_periodic {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ) (j : Fin n)
    (x : UnitAddTorus (Fin n)) : Function.Periodic (coordinateLift g j x) 1 := by
  intro t
  simp only [coordinateLift, AddCircle.coe_add_period]

theorem coordinateLift_insertNth {n : ℕ} (g : UnitAddTorus (Fin (n + 1)) → ℂ)
    (j : Fin (n + 1)) (y : UnitAddTorus (Fin n)) (t : ℝ) :
    coordinateLift g j (j.insertNth 0 y) t = g (j.insertNth (t : UnitAddCircle) y) := by
  unfold coordinateLift
  congr 1
  apply funext
  exact j.forall_iff_succAbove.2 ⟨by simp, fun i ↦ by simp⟩

/-- Uniform coordinate derivative bounds imply the Fourier coefficient estimate directly.
The assumptions concern actual iterated derivatives of the periodic real lift, not coefficients.
-/
theorem norm_mFourierCoeff_le_of_coordinate_iteratedDeriv {n : ℕ}
    {g : UnitAddTorus (Fin n) → ℂ} (hg : Continuous g) (ω : Fin n → ℤ) (j : Fin n)
    (hω : ω j ≠ 0) (k : ℕ) {C : ℝ}
    (hsmooth : ∀ x, ContDiff ℝ (↑(⊤ : ℕ∞)) (coordinateLift g j x))
    (hC : ∀ x t, t ∈ Set.uIoc (0 : ℝ) 1 →
      ‖iteratedDeriv k (coordinateLift g j x) t‖ ≤ C) :
    ‖mFourierCoeff g ω‖ ≤ (1 / (2 * Real.pi * |(ω j : ℝ)|)) ^ k * C := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
      apply norm_mFourierCoeff_le_of_slice hg ω j
      intro y
      rw [fourierCoeff_eq_fourierCoeffOn_unit]
      have heq : (fun t : ℝ ↦ g (j.insertNth (t : UnitAddCircle) y)) =
          coordinateLift g j (j.insertNth 0 y) :=
        funext (fun t ↦ (coordinateLift_insertNth g j y t).symm)
      rw [heq]
      exact norm_fourierCoeffOn_unit_le_of_iteratedDeriv hω (hsmooth _)
        (coordinateLift_periodic g j _) k (hC _)

/-- Choosing a coordinate attaining the sup radius incurs no dimension or polarization loss. -/
theorem norm_mFourierCoeff_le_radius_of_coordinate_iteratedDeriv {n : ℕ}
    {g : UnitAddTorus (Fin n) → ℂ} (hg : Continuous g) (k : ℕ) {C : ℝ}
    (hsmooth : ∀ j x, ContDiff ℝ (↑(⊤ : ℕ∞)) (coordinateLift g j x))
    (hC : ∀ j x t, t ∈ Set.uIoc (0 : ℝ) 1 →
      ‖iteratedDeriv k (coordinateLift g j x) t‖ ≤ C)
    (ω : Fin n → ℤ) (hω : ω ≠ 0) :
    ‖mFourierCoeff g ω‖ ≤
      (C / (2 * Real.pi) ^ k) * (frequencyRadius ω : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨j, hj, hj₀⟩ := exists_coordinate_natAbs_eq_radius hω
  have h := norm_mFourierCoeff_le_of_coordinate_iteratedDeriv hg ω j hj₀ k
    (hsmooth j) (hC j)
  have habs : |(ω j : ℝ)| = (frequencyRadius ω : ℝ) := by
    have hi : |ω j| = (frequencyRadius ω : ℤ) := by rw [← Int.natCast_natAbs, hj]
    exact_mod_cast hi
  rw [habs] at h
  convert h using 1
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
  simp only [mul_inv, mul_pow, inv_pow, div_eq_mul_inv]
  ring

/-- Coordinate derivative control supplies the hypotheses of the signed-shell tail theorem. -/
theorem coefficientTailNorm_le_of_coordinate_iteratedDeriv {n k s : ℕ}
    {g : UnitAddTorus (Fin n) → ℂ} {C : ℝ} (hg : Continuous g)
    (hn : 1 ≤ n) (hk : n + 1 ≤ k) (hs : 1 ≤ s) (hC₀ : 0 ≤ C)
    (hsmooth : ∀ j x, ContDiff ℝ (↑(⊤ : ℕ∞)) (coordinateLift g j x))
    (hC : ∀ j x t, t ∈ Set.uIoc (0 : ℝ) 1 →
      ‖iteratedDeriv k (coordinateLift g j x) t‖ ≤ C) :
    coefficientTailNorm (mFourierCoeff g) s ≤
      (C / (2 * Real.pi) ^ k) * (2 * (n : ℝ) * 3 ^ (n - 1)) *
        (s : ℝ) ^ ((n : ℝ) - k) / ((k : ℝ) - n) := by
  apply coefficientTailNorm_le_of_coeff_decay hn hk hs (by positivity)
  exact norm_mFourierCoeff_le_radius_of_coordinate_iteratedDeriv hg k hsmooth hC

/-- An admissible coordinate derivative bound proves absolute Fourier summability. -/
theorem summable_norm_mFourierCoeff_of_coordinate_iteratedDeriv {n k : ℕ}
    {g : UnitAddTorus (Fin n) → ℂ} {C : ℝ} (hg : Continuous g)
    (hn : 1 ≤ n) (hk : n + 1 ≤ k) (hC₀ : 0 ≤ C)
    (hsmooth : ∀ j x, ContDiff ℝ (↑(⊤ : ℕ∞)) (coordinateLift g j x))
    (hC : ∀ j x t, t ∈ Set.uIoc (0 : ℝ) 1 →
      ‖iteratedDeriv k (coordinateLift g j x) t‖ ≤ C) :
    Summable (fun ω ↦ ‖mFourierCoeff g ω‖) := by
  apply summable_norm_of_coeff_decay hn hk (show 0 ≤ C / (2 * Real.pi) ^ k by positivity)
  exact norm_mFourierCoeff_le_radius_of_coordinate_iteratedDeriv hg k hsmooth hC

/-- The periodic lift of a complex torus function to real coordinate space. -/
def torusRealLift {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ) (y : Fin n → ℝ) : ℂ :=
  g (fun i ↦ (y i : UnitAddCircle))

theorem torus_coe_surjective (n : ℕ) :
    Function.Surjective (fun y : Fin n → ℝ ↦ (fun i ↦ (y i : UnitAddCircle))) := by
  intro x
  choose y hy using (fun i ↦ QuotientAddGroup.mk_surjective (x i))
  exact ⟨y, funext hy⟩

theorem coordinateLift_coe {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ) (j : Fin n)
    (y : Fin n → ℝ) (t : ℝ) :
    coordinateLift g j (fun i ↦ (y i : UnitAddCircle)) t =
      torusRealLift g (Function.update y j t) := by
  unfold coordinateLift torusRealLift
  congr 1
  funext i
  by_cases hi : i = j <;> simp [hi, Function.update_of_ne]

/-- Smoothness of the full real lift supplies smoothness of every real coordinate slice. -/
theorem coordinateLift_contDiff_of_realLift {n : ℕ} {g : UnitAddTorus (Fin n) → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) (torusRealLift g)) (j : Fin n)
    (x : UnitAddTorus (Fin n)) : ContDiff ℝ (↑(⊤ : ℕ∞)) (coordinateLift g j x) := by
  obtain ⟨y, rfl⟩ := torus_coe_surjective n x
  have heq : coordinateLift g j (fun i ↦ (y i : UnitAddCircle)) =
      fun t ↦ torusRealLift g (Function.update y j t) :=
    funext (coordinateLift_coe g j y)
  rw [heq]
  exact hg.comp (contDiff_update _ y j)

/-- Uniform derivative bounds of the full real lift transfer to all torus coordinate slices. -/
theorem coordinateLift_bound_of_realLift {n k : ℕ} {g : UnitAddTorus (Fin n) → ℂ} {C : ℝ}
    (j : Fin n)
    (hC : ∀ y t, t ∈ Set.uIoc (0 : ℝ) 1 →
      ‖iteratedDeriv k (fun v ↦ torusRealLift g (Function.update y j v)) t‖ ≤ C) :
    ∀ x t, t ∈ Set.uIoc (0 : ℝ) 1 →
      ‖iteratedDeriv k (coordinateLift g j x) t‖ ≤ C := by
  intro x t ht
  obtain ⟨y, rfl⟩ := torus_coe_surjective n x
  have heq : coordinateLift g j (fun i ↦ (y i : UnitAddCircle)) =
      fun v ↦ torusRealLift g (Function.update y j v) :=
    funext (coordinateLift_coe g j y)
  rw [heq]
  exact hC y t ht

/-- Fourier coefficient decay from smoothness and derivatives of the real periodic lift. -/
theorem norm_mFourierCoeff_le_of_realLift_iteratedDeriv {n : ℕ}
    {g : UnitAddTorus (Fin n) → ℂ} (hg : Continuous g)
    (hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (torusRealLift g))
    (ω : Fin n → ℤ) (j : Fin n) (hω : ω j ≠ 0) (k : ℕ) {C : ℝ}
    (hC : ∀ y t, t ∈ Set.uIoc (0 : ℝ) 1 →
      ‖iteratedDeriv k (fun v ↦ torusRealLift g (Function.update y j v)) t‖ ≤ C) :
    ‖mFourierCoeff g ω‖ ≤ (1 / (2 * Real.pi * |(ω j : ℝ)|)) ^ k * C :=
  norm_mFourierCoeff_le_of_coordinate_iteratedDeriv hg ω j hω k
    (coordinateLift_contDiff_of_realLift hsmooth j) (coordinateLift_bound_of_realLift j hC)

/-- The signed-shell Fourier tail follows from actual derivatives of the real periodic lift. -/
theorem coefficientTailNorm_le_of_realLift_iteratedDeriv {n k s : ℕ}
    {g : UnitAddTorus (Fin n) → ℂ} {C : ℝ} (hg : Continuous g)
    (hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (torusRealLift g))
    (hn : 1 ≤ n) (hk : n + 1 ≤ k) (hs : 1 ≤ s) (hC₀ : 0 ≤ C)
    (hC : ∀ j y t, t ∈ Set.uIoc (0 : ℝ) 1 →
      ‖iteratedDeriv k (fun v ↦ torusRealLift g (Function.update y j v)) t‖ ≤ C) :
    coefficientTailNorm (mFourierCoeff g) s ≤
      (C / (2 * Real.pi) ^ k) * (2 * (n : ℝ) * 3 ^ (n - 1)) *
        (s : ℝ) ^ ((n : ℝ) - k) / ((k : ℝ) - n) :=
  coefficientTailNorm_le_of_coordinate_iteratedDeriv hg hn hk hs hC₀
    (coordinateLift_contDiff_of_realLift hsmooth)
    (fun j ↦ coordinateLift_bound_of_realLift j (hC j))

end OptimalConvergenceRates.StretchedExponentialConvergence
