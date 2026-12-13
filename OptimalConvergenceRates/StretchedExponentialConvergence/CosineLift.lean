import OptimalConvergenceRates.BasicNotions.Defs
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The cosine lift of a polynomial on the cube

The real lift uses the period-one convention `cos (2 * π * y)`. Its torus version is
defined using the real part of the first Fourier character, so the normalization agrees
with `UnitAddTorus.mFourier` and normalized Haar measure.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open MvPolynomial

variable {n : ℕ}

/-- The coordinatewise, period-one cosine map from real space to the cube. -/
def cosineMap (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.cos (2 * Real.pi * y i)

/-- The period-one real lift, used for differentiation. -/
def periodicCosineLift (p : MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ) : ℝ :=
  eval (cosineMap y) p

/-- The cosine map on the unit torus, with Fourier normalization `exp (2 * π * I * y)`. -/
def torusCosineMap (y : UnitAddTorus (Fin n)) : Fin n → ℝ :=
  fun i ↦ (fourier 1 (y i)).re

/-- The real-valued cosine lift on the unit torus. -/
def cosineLift (p : MvPolynomial (Fin n) ℝ) (y : UnitAddTorus (Fin n)) : ℝ :=
  eval (torusCosineMap y) p

/-- The cosine lift centered at the polynomial's minimum on the cube. -/
def centeredCosineLift (p : MvPolynomial (Fin n) ℝ) (y : UnitAddTorus (Fin n)) : ℝ :=
  cosineLift p y - polyMin p

theorem cosineMap_mem_hypercube (y : Fin n → ℝ) : cosineMap y ∈ Hypercube n := by
  apply (Hypercube_mem_iff _).2
  intro i
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem continuous_cosineMap : Continuous (cosineMap (n := n)) := by
  apply continuous_pi
  intro i
  exact Real.continuous_cos.comp (continuous_const.mul (continuous_apply i))

theorem continuous_periodicCosineLift (p : MvPolynomial (Fin n) ℝ) :
    Continuous (periodicCosineLift p) :=
  (MvPolynomial.continuous_eval p).comp continuous_cosineMap

theorem contDiff_cosineMap (k : WithTop ℕ∞) : ContDiff ℝ k (cosineMap (n := n)) := by
  apply contDiff_pi.2
  intro i
  exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i))

/-- The periodic lift is smooth at every order, independently of any conditioning hypotheses. -/
theorem contDiff_periodicCosineLift (p : MvPolynomial (Fin n) ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (periodicCosineLift p) := by
  unfold periodicCosineLift
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using
      (contDiff_const : ContDiff ℝ k (fun _ : Fin n → ℝ ↦ c))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
      have hi := (contDiff_pi.1 (contDiff_cosineMap (n := n) k)) i
      simpa only [map_mul, eval_X] using hp.mul hi

/-- Every cube point is the cosine image of the explicit coordinatewise arccosine lift. -/
theorem cosineMap_arccos (x : Fin n → ℝ) (hx : x ∈ Hypercube n) :
    cosineMap (fun i ↦ Real.arccos (x i) / (2 * Real.pi)) = x := by
  funext i
  have hi := (Hypercube_mem_iff x).1 hx i
  dsimp [cosineMap]
  rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  exact Real.cos_arccos hi.1 hi.2

theorem cosineMap_surjOn :
    Set.SurjOn (cosineMap (n := n)) Set.univ (Hypercube n) := by
  intro x hx
  exact ⟨fun i ↦ Real.arccos (x i) / (2 * Real.pi), Set.mem_univ _, cosineMap_arccos x hx⟩

theorem range_cosineMap : Set.range (cosineMap (n := n)) = Hypercube n := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact cosineMap_mem_hypercube y
  · intro hx
    exact ⟨_, cosineMap_arccos x hx⟩

/-- The real lift is invariant under all integer translations, coordinate by coordinate. -/
theorem cosineMap_add_int (y : Fin n → ℝ) (k : Fin n → ℤ) :
    cosineMap (fun i ↦ y i + (k i : ℝ)) = cosineMap y := by
  funext i
  dsimp [cosineMap]
  convert Real.cos_add_int_mul_two_pi (2 * Real.pi * y i) (k i) using 1
  congr 1
  ring

theorem periodicCosineLift_add_int (p : MvPolynomial (Fin n) ℝ)
    (y : Fin n → ℝ) (k : Fin n → ℤ) :
    periodicCosineLift p (fun i ↦ y i + (k i : ℝ)) = periodicCosineLift p y := by
  simp only [periodicCosineLift, cosineMap_add_int]

@[simp] theorem torusCosineMap_coe (y : Fin n → ℝ) :
    torusCosineMap (fun i ↦ (y i : UnitAddCircle)) = cosineMap y := by
  funext i
  dsimp only [torusCosineMap, cosineMap]
  rw [fourier_coe_apply]
  simp [Complex.exp_re]

@[simp] theorem cosineLift_coe (p : MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ) :
    cosineLift p (fun i ↦ (y i : UnitAddCircle)) = periodicCosineLift p y := by
  simp only [cosineLift, periodicCosineLift, torusCosineMap_coe]

theorem continuous_torusCosineMap : Continuous (torusCosineMap (n := n)) := by
  apply continuous_pi
  intro i
  exact Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply i))

theorem continuous_cosineLift (p : MvPolynomial (Fin n) ℝ) : Continuous (cosineLift p) :=
  (MvPolynomial.continuous_eval p).comp continuous_torusCosineMap

theorem continuous_centeredCosineLift (p : MvPolynomial (Fin n) ℝ) :
    Continuous (centeredCosineLift p) :=
  (continuous_cosineLift p).sub continuous_const

theorem torusCosineMap_mem_hypercube (y : UnitAddTorus (Fin n)) :
    torusCosineMap y ∈ Hypercube n := by
  apply (Hypercube_mem_iff _).2
  intro i
  apply abs_le.mp
  change |(fourier 1 (y i)).re| ≤ 1
  calc |(fourier 1 (y i)).re| ≤ ‖fourier 1 (y i)‖ := Complex.abs_re_le_norm _
    _ = 1 := by simp only [fourier_apply, Circle.norm_coe]

theorem torusCosineMap_surjOn :
    Set.SurjOn (torusCosineMap (n := n)) Set.univ (Hypercube n) := by
  intro x hx
  refine ⟨fun i ↦ (Real.arccos (x i) / (2 * Real.pi) : ℝ), Set.mem_univ _, ?_⟩
  rw [torusCosineMap_coe]
  exact cosineMap_arccos x hx

theorem range_torusCosineMap : Set.range (torusCosineMap (n := n)) = Hypercube n := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact torusCosineMap_mem_hypercube y
  · intro hx
    obtain ⟨y, _, hy⟩ := torusCosineMap_surjOn hx
    exact ⟨y, hy⟩

/-- The values of the torus lift are exactly the polynomial's values on the cube. -/
theorem range_cosineLift (p : MvPolynomial (Fin n) ℝ) :
    Set.range (cosineLift p) = (fun x ↦ eval x p) '' Hypercube n := by
  rw [← range_torusCosineMap, ← Set.range_comp]
  rfl

/-- Taking the infimum on the torus gives the existing cube minimum. -/
theorem sInf_range_cosineLift (p : MvPolynomial (Fin n) ℝ) :
    sInf (Set.range (cosineLift p)) = polyMin p := by
  rw [range_cosineLift]
  rfl

theorem polyMin_le_cosineLift (p : MvPolynomial (Fin n) ℝ)
    (y : UnitAddTorus (Fin n)) : polyMin p ≤ cosineLift p y :=
  polyMin_le_eval p _ (torusCosineMap_mem_hypercube y)

theorem exists_cosineLift_eq_polyMin (p : MvPolynomial (Fin n) ℝ) :
    ∃ y : UnitAddTorus (Fin n), cosineLift p y = polyMin p := by
  obtain ⟨x, hx, hmin⟩ := polyMin_mem p
  obtain ⟨y, _, hy⟩ := torusCosineMap_surjOn hx
  exact ⟨y, by simpa only [cosineLift, hy] using hmin⟩

theorem centeredCosineLift_nonneg (p : MvPolynomial (Fin n) ℝ)
    (y : UnitAddTorus (Fin n)) : 0 ≤ centeredCosineLift p y :=
  sub_nonneg.mpr (polyMin_le_cosineLift p y)

theorem abs_cosineLift_le_polySupNorm (p : MvPolynomial (Fin n) ℝ)
    (y : UnitAddTorus (Fin n)) : |cosineLift p y| ≤ polySupNorm p :=
  polySupNorm_eval_le p _ le_rfl _ (torusCosineMap_mem_hypercube y)

theorem abs_periodicCosineLift_le_polySupNorm (p : MvPolynomial (Fin n) ℝ)
    (y : Fin n → ℝ) : |periodicCosineLift p y| ≤ polySupNorm p :=
  polySupNorm_eval_le p _ le_rfl _ (cosineMap_mem_hypercube y)

theorem polySupNorm_le_of_cosineLift_bound (p : MvPolynomial (Fin n) ℝ) (c : ℝ)
    (hc : ∀ y, |cosineLift p y| ≤ c) : polySupNorm p ≤ c := by
  apply polySupNorm_le_of_bound
  intro x hx
  obtain ⟨y, _, hy⟩ := torusCosineMap_surjOn hx
  simpa only [cosineLift, hy] using hc y

@[simp] theorem cosineLift_sub_C (p : MvPolynomial (Fin n) ℝ) (c : ℝ)
    (y : UnitAddTorus (Fin n)) : cosineLift (p - C c) y = cosineLift p y - c := by
  simp [cosineLift]

theorem cosineLift_sub_polyMin (p : MvPolynomial (Fin n) ℝ) :
    cosineLift (p - C (polyMin p)) = centeredCosineLift p := by
  funext y
  simp only [cosineLift_sub_C, centeredCosineLift]

theorem abs_polyMin_le_polySupNorm (p : MvPolynomial (Fin n) ℝ) :
    |polyMin p| ≤ polySupNorm p := by
  obtain ⟨y, hy⟩ := exists_cosineLift_eq_polyMin p
  rw [← hy]
  exact abs_cosineLift_le_polySupNorm p y

theorem centeredCosineLift_le_two_mul_polySupNorm (p : MvPolynomial (Fin n) ℝ)
    (y : UnitAddTorus (Fin n)) : centeredCosineLift p y ≤ 2 * polySupNorm p := by
  have h := abs_cosineLift_le_polySupNorm p y
  have hmin := abs_polyMin_le_polySupNorm p
  have hlift := (abs_le.mp h).2
  have hmin' := (abs_le.mp hmin).1
  dsimp [centeredCosineLift]
  linarith

end OptimalConvergenceRates.StretchedExponentialConvergence
