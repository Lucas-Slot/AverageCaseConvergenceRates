import OptimalConvergenceRates.AverageCase.UpperBounds.PlaneRotationGeometry
import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.UniformSplit
import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FilterContinuousCancellation
import OptimalConvergenceRates.AverageCase.UpperBounds.IteratedKernelApply

/-!
# Second differences along arbitrary sphere-plane rotations

The exact rotation-flow derivative identities turn a uniform bound on every ordered
two-letter plane-rotation word into a quadratic symmetric-increment bound.
-/

open Finset MvPolynomial Set MeasureTheory
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- Integral Taylor remainder for a one-dimensional `C²` curve, with no stationarity
assumption: the affine part is subtracted explicitly. -/
theorem line_secondOrderRemainder_eq_integral
    {H H₁ H₂ : ℝ → ℝ}
    (hH₁ : ∀ r, HasDerivAt H (H₁ r) r)
    (hH₂ : ∀ r, HasDerivAt H₁ (H₂ r) r)
    (hH₂cont : Continuous H₂) (c : ℝ) :
    H c - H 0 - c * H₁ 0 =
      ∫ s in Set.Icc (0 : ℝ) 1, (1 - s) * (c ^ 2 * H₂ (s * c)) := by
  let φ : ℝ → ℝ := fun s ↦ H (s * c) - s * c * H₁ 0
  let φ₁ : ℝ → ℝ := fun s ↦ c * H₁ (s * c) - c * H₁ 0
  let φ₂ : ℝ → ℝ := fun s ↦ c ^ 2 * H₂ (s * c)
  have hφ₁ (s : ℝ) : HasDerivAt φ (φ₁ s) s := by
    have hcomp := (hH₁ (s * c)).comp s ((hasDerivAt_id s).mul_const c)
    have hlinear := ((hasDerivAt_id s).mul_const c).mul_const (H₁ 0)
    dsimp only [φ, φ₁]
    convert hcomp.sub hlinear using 1
    · funext y
      simp only [Pi.sub_apply, Function.comp_apply, id_eq]
    · ring
  have hφ₂ (s : ℝ) : HasDerivAt φ₁ (φ₂ s) s := by
    have hcomp := (hH₂ (s * c)).comp s ((hasDerivAt_id s).mul_const c)
    have hfirst := hcomp.const_mul c
    dsimp only [φ₁, φ₂]
    convert hfirst.sub_const (c * H₁ 0) using 1
    · funext y
      simp only [Function.comp_apply, id_eq]
    · ring
  have hφ₂cont : Continuous φ₂ := by
    exact continuous_const.mul (hH₂cont.comp (continuous_id.mul continuous_const))
  have hzero : φ₁ 0 = 0 := by
    simp [φ₁]
  have hTaylor := QuarticConvergence.integralTaylor_two hφ₁ hφ₂ hφ₂cont hzero
  calc
    H c - H 0 - c * H₁ 0 = φ 1 - φ 0 := by simp [φ]; ring
    _ = ∫ s in Set.Icc (0 : ℝ) 1, (1 - s) * φ₂ s := hTaylor
    _ = ∫ s in Set.Icc (0 : ℝ) 1, (1 - s) * (c ^ 2 * H₂ (s * c)) := by
      rfl

/-- A uniform bound on the second derivative controls the affine Taylor remainder on every
real segment. The unit-interval integral is bounded by its (slightly non-sharp) supremum. -/
theorem abs_line_secondOrderRemainder_le
    {H H₁ H₂ : ℝ → ℝ}
    (hH₁ : ∀ r, HasDerivAt H (H₁ r) r)
    (hH₂ : ∀ r, HasDerivAt H₁ (H₂ r) r)
    (hH₂cont : Continuous H₂) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ r, |H₂ r| ≤ M) (c : ℝ) :
    |H c - H 0 - c * H₁ 0| ≤ M * c ^ 2 := by
  rw [line_secondOrderRemainder_eq_integral hH₁ hH₂ hH₂cont c]
  have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
    (G := ℝ) (C := M * c ^ 2)
    (f := fun s : ℝ ↦ (1 - s) * (c ^ 2 * H₂ (s * c)))
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg (sq_nonneg c)]
      calc
        (1 - s) * (c ^ 2 * |H₂ (s * c)|) ≤
            1 * (c ^ 2 * M) :=
          mul_le_mul (by linarith [hs.1])
            (mul_le_mul_of_nonneg_left (hbound (s * c)) (sq_nonneg c))
            (mul_nonneg (sq_nonneg c) (abs_nonneg _)) (by linarith [hs.2])
        _ = M * c ^ 2 := by ring)
  have hMc : 0 ≤ M * c ^ 2 := mul_nonneg hM (sq_nonneg c)
  simpa [Real.norm_eq_abs, abs_of_nonneg hMc, Measure.restrict_apply_univ,
    Real.volume_real_Icc_of_le zero_le_one] using hnorm

/-- The two affine terms cancel between opposite points of a rotation orbit. -/
theorem abs_line_symmetricSecondDifference_le
    {H H₁ H₂ : ℝ → ℝ}
    (hH₁ : ∀ r, HasDerivAt H (H₁ r) r)
    (hH₂ : ∀ r, HasDerivAt H₁ (H₂ r) r)
    (hH₂cont : Continuous H₂) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ r, |H₂ r| ≤ M) (c : ℝ) :
    |H c + H (-c) - 2 * H 0| ≤ 2 * M * c ^ 2 := by
  let R : ℝ → ℝ := fun r ↦ H r - H 0 - r * H₁ 0
  have hplus : |R c| ≤ M * c ^ 2 := by
    exact abs_line_secondOrderRemainder_le hH₁ hH₂ hH₂cont hM hbound c
  have hminus : |R (-c)| ≤ M * (-c) ^ 2 := by
    exact abs_line_secondOrderRemainder_le hH₁ hH₂ hH₂cont hM hbound (-c)
  calc
    |H c + H (-c) - 2 * H 0| = |R c + R (-c)| := by
      congr 1
      simp only [R]
      ring
    _ ≤ |R c| + |R (-c)| := abs_add_le _ _
    _ ≤ M * c ^ 2 + M * (-c) ^ 2 := add_le_add hplus hminus
    _ = 2 * M * c ^ 2 := by ring

/-- A uniform two-letter arbitrary-plane rotation-word bound gives a quadratic symmetric
increment along every great-circle flow. -/
theorem spherePlaneRotation_symmetricSecondDifference_le {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {M : ℝ} (hM : 0 ≤ M)
    (hsecond : ∀ (plane : SphereRotationPlane n) (z : sphereSet n),
      |spherePlaneRotationWordValue [plane, plane] f z.1| ≤ M)
    (plane : SphereRotationPlane n) (x : sphereSet n) (t : ℝ) :
    |f (sphereRotationPlaneFlow plane t x).1 +
        f (sphereRotationPlaneFlow plane (-t) x).1 - 2 * f x.1| ≤
      2 * M * t ^ 2 := by
  let H : ℝ → ℝ := fun r ↦ f (sphereRotationPlaneFlow plane r x).1
  let H₁ : ℝ → ℝ := fun r ↦ spherePlaneRotationValue f plane
    (sphereRotationPlaneFlow plane r x).1
  let H₂ : ℝ → ℝ := fun r ↦ spherePlaneRotationWordValue [plane, plane] f
    (sphereRotationPlaneFlow plane r x).1
  have hX : ContDiff ℝ 1 (spherePlaneRotationValue f plane) := by
    apply contDiff_spherePlaneRotationValue_nat
    convert hf using 1
    norm_num
  have hH₁ (r : ℝ) : HasDerivAt H (H₁ r) r := by
    exact hasDerivAt_comp_sphereRotationPlaneFlow (hf.of_le (by norm_num)) plane x r
  have hH₂ (r : ℝ) : HasDerivAt H₁ (H₂ r) r := by
    simpa [H₁, H₂, spherePlaneRotationWordValue] using
      (hasDerivAt_comp_sphereRotationPlaneFlow hX plane x r)
  have hword : ContDiff ℝ 0 (spherePlaneRotationWordValue [plane, plane] f) := by
    apply contDiff_spherePlaneRotationWordValue
    simpa using hf
  have hH₂cont : Continuous H₂ := by
    have hflow : Continuous (fun r ↦ (sphereRotationPlaneFlow plane r x).1) :=
      continuous_iff_continuousAt.2 fun r ↦
        (hasDerivAt_sphereRotationPlaneFlow plane x r).continuousAt
    exact hword.continuous.comp hflow
  have hbound (r : ℝ) : |H₂ r| ≤ M :=
    hsecond plane (sphereRotationPlaneFlow plane r x)
  simpa [H, sphereRotationPlaneFlow_zero] using
    abs_line_symmetricSecondDifference_le hH₁ hH₂ hH₂cont hM hbound t

/-- Uniform control of every arbitrary-plane rotation word up to a fixed order.  Including the
empty word makes the endpoint cases of the axial-reflection estimate quantitative. -/
def HasSpherePlaneRotationWordBound {n : ℕ} (q : ℕ)
    (f : (Fin n → ℝ) → ℝ) (M : ℝ) : Prop :=
  ContDiff ℝ q f ∧ 0 ≤ M ∧
    ∀ (word : List (SphereRotationPlane n)), word.length ≤ q →
      ∀ z : sphereSet n, |spherePlaneRotationWordValue word f z.1| ≤ M

/-- Jordan’s sine inequality converts squared angular distance to squared chordal distance with
an explicit dimension-free constant. -/
theorem sphereAngularDistance_sq_le_pi_sq_div_four_mul_chordal {n : ℕ}
    (y x : sphereSet n) :
    sphereAngularDistance y x ^ 2 ≤
      (Real.pi ^ 2 / 4) * sphereChordalSq y.1 x.1 := by
  let θ := sphereAngularDistance y x
  have hθ0 : 0 ≤ θ := sphereAngularDistance_nonneg y x
  have hθpi : θ ≤ Real.pi := sphereAngularDistance_le_pi y x
  have hhalf0 : 0 ≤ θ / 2 := by positivity
  have hhalfpi : θ / 2 ≤ Real.pi / 2 := by linarith
  have hsin0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hhalf0 (hhalfpi.trans (by linarith [Real.pi_pos]))
  have hjordan : 2 / Real.pi * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin hhalf0 hhalfpi
  have hlinear : 2 / Real.pi * θ ≤ 2 * Real.sin (θ / 2) := by
    calc
      2 / Real.pi * θ = 2 * (2 / Real.pi * (θ / 2)) := by ring
      _ ≤ 2 * Real.sin (θ / 2) := by nlinarith
  have hscaled0 : 0 ≤ 2 / Real.pi * θ := by positivity
  have hsinScaled0 : 0 ≤ 2 * Real.sin (θ / 2) := by positivity
  have hlower : (2 / Real.pi * θ) ^ 2 ≤ sphereChordalSq y.1 x.1 := by
    calc
      (2 / Real.pi * θ) ^ 2 ≤ (2 * Real.sin (θ / 2)) ^ 2 :=
        (sq_le_sq₀ hscaled0 hsinScaled0).2 hlinear
      _ = sphereChordalSq y.1 x.1 := by
        rw [sphereChordalSq_eq_four_mul_sin_half_sq]
        ring
  calc
    sphereAngularDistance y x ^ 2 =
        (Real.pi ^ 2 / 4) * (2 / Real.pi * θ) ^ 2 := by
      dsimp only [θ]
      field_simp [ne_of_gt Real.pi_pos]
      ring
    _ ≤ (Real.pi ^ 2 / 4) * sphereChordalSq y.1 x.1 :=
      mul_le_mul_of_nonneg_left hlower (by positivity)

/-- A two-jet bound for arbitrary rotation planes implies the axial symmetric-increment
hypothesis used by the normalized zonal-kernel cancellation theorem.  The empty-word part of the
same bound covers the parallel endpoints, where the great-circle plane is not canonical. -/
theorem spherePlaneRotationWordBound_axialReflection_secondDifference_le {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {M : ℝ}
    (hjet : HasSpherePlaneRotationWordBound 2 f M) (x y : sphereSet n) :
    |f y.1 + f (sphereAxialReflection x y).1 - 2 * f x.1| ≤
      (2 * ((1 + Real.pi ^ 2) * M)) * sphereChordalSq y.1 x.1 := by
  have hf : ContDiff ℝ 2 f := hjet.1
  have hM : 0 ≤ M := hjet.2.1
  have hzero (z : sphereSet n) : |f z.1| ≤ M := by
    simpa [spherePlaneRotationWordValue] using hjet.2.2 [] (by norm_num) z
  by_cases hend : (dot y.1 x.1) ^ 2 = 1
  · rcases sq_eq_one_iff.mp hend with hdot | hdot
    · have hy : y = x := sphereSet_eq_of_dot_eq_one y x (by simpa [dot] using hdot)
      subst y
      simp [sphereAxialReflection_self, sphereChordalSq]
      ring
    · have hdotSum : ∑ i, y.1 i * x.1 i = -1 := by simpa [dot] using hdot
      have hchord : sphereChordalSq y.1 x.1 = 4 := by
        rw [sphereChordalSq_eq_two_mul_one_sub_dot y.2 x.2, hdotSum]
        ring
      have htri :
          |f y.1 + f (sphereAxialReflection x y).1 - 2 * f x.1| ≤
            |f y.1| + |f (sphereAxialReflection x y).1| + 2 * |f x.1| := by
        calc
          |f y.1 + f (sphereAxialReflection x y).1 - 2 * f x.1| =
              |(f y.1 + f (sphereAxialReflection x y).1) + (-2 * f x.1)| := by
                congr 1
                ring
          _ ≤ |f y.1 + f (sphereAxialReflection x y).1| + |-2 * f x.1| :=
            abs_add_le _ _
          _ ≤ (|f y.1| + |f (sphereAxialReflection x y).1|) + |-2 * f x.1| :=
            add_le_add (abs_add_le _ _) (le_refl _)
          _ = |f y.1| + |f (sphereAxialReflection x y).1| + 2 * |f x.1| := by
            rw [abs_mul]
            norm_num
      calc
        |f y.1 + f (sphereAxialReflection x y).1 - 2 * f x.1| ≤
            |f y.1| + |f (sphereAxialReflection x y).1| + 2 * |f x.1| := htri
        _ ≤ M + M + 2 * M := by
          exact add_le_add
            (add_le_add (hzero y) (hzero (sphereAxialReflection x y)))
            (mul_le_mul_of_nonneg_left (hzero x) (by norm_num))
        _ = 4 * M := by ring
        _ ≤ (2 * ((1 + Real.pi ^ 2) * M)) * sphereChordalSq y.1 x.1 := by
          rw [hchord]
          nlinarith [sq_nonneg Real.pi]
  · obtain ⟨plane, hplus, hminus⟩ :=
      exists_sphereRotationPlane_endpoints_of_dot_sq_ne_one x y hend
    have hflow := spherePlaneRotation_symmetricSecondDifference_le
      hf hM (fun p z ↦ hjet.2.2 [p, p] (by norm_num) z) plane x
        (sphereAngularDistance y x)
    have hang := sphereAngularDistance_sq_le_pi_sq_div_four_mul_chordal y x
    have hcoeff : Real.pi ^ 2 / 2 ≤ 2 * (1 + Real.pi ^ 2) := by
      nlinarith [sq_nonneg Real.pi]
    calc
      |f y.1 + f (sphereAxialReflection x y).1 - 2 * f x.1| =
          |f (sphereRotationPlaneFlow plane (sphereAngularDistance y x) x).1 +
            f (sphereRotationPlaneFlow plane (-sphereAngularDistance y x) x).1 -
              2 * f x.1| := by rw [hplus, hminus]
      _ ≤ 2 * M * sphereAngularDistance y x ^ 2 := hflow
      _ ≤ 2 * M * ((Real.pi ^ 2 / 4) * sphereChordalSq y.1 x.1) :=
        mul_le_mul_of_nonneg_left hang (mul_nonneg (by norm_num) hM)
      _ = ((Real.pi ^ 2 / 2) * M) * sphereChordalSq y.1 x.1 := by ring
      _ ≤ (2 * (1 + Real.pi ^ 2) * M) * sphereChordalSq y.1 x.1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff hM)
          (sphereChordalSq_nonneg y.1 x.1)
      _ = (2 * ((1 + Real.pi ^ 2) * M)) * sphereChordalSq y.1 x.1 := by ring

/-- Concatenating ordered rotation words means applying the right word first and the left word
second, consistently with the convention that the head acts last. -/
theorem spherePlaneRotationWordValue_append {n : ℕ}
    (left right : List (SphereRotationPlane n)) (f : (Fin n → ℝ) → ℝ) :
    spherePlaneRotationWordValue (left ++ right) f =
      spherePlaneRotationWordValue left (spherePlaneRotationWordValue right f) := by
  induction left with
  | nil => rfl
  | cons plane left ih =>
      simp only [List.cons_append, spherePlaneRotationWordValue]
      rw [ih]

/-- The concrete ambient residual of one normalized zonal-kernel step. -/
noncomputable def sphereKernelResidualAmbient {n : ℕ} (p k : ℕ)
    (base : sphereSet n) (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  f z - normalizedFunctionZonalKernelValue p k base (fun y ↦ f y.1) z

/-- One normalized zonal-kernel residual consumes two arbitrary-plane rotation derivatives and
gains a uniform factor of `k⁻²`.  This is the concrete replacement for the overly strong
abstract seminorm hypothesis on all continuous functions. -/
theorem exists_spherePlaneRotationWordBound_kernelResidual {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q k : ℕ), 1 ≤ k → ∀ (base : sphereSet n)
        (f : (Fin n → ℝ) → ℝ) (M : ℝ),
        HasSpherePlaneRotationWordBound (q + 2) f M →
        HasSpherePlaneRotationWordBound q
          (sphereKernelResidualAmbient (n + 3) k base f)
          ((C / (k : ℝ) ^ 2) * M) := by
  obtain ⟨C₀, hC₀, hfilter⟩ := packingContinuous_exists_fixedPower_filterError_bound hn
  refine ⟨(1 + Real.pi ^ 2) * C₀, mul_nonneg (by positivity) hC₀, ?_⟩
  intro q k hk base f M hjet
  have hf0 : ContDiff ℝ 0 f := hjet.1.of_le (by norm_num)
  have hresidual : ContDiff ℝ q (sphereKernelResidualAmbient (n + 3) k base f) := by
    unfold sphereKernelResidualAmbient
    apply ContDiff.sub
    · apply hjet.1.of_le
      exact_mod_cast (show q ≤ q + 2 by omega)
    · exact contDiff_normalizedFunctionZonalKernelValue (by omega) (n + 3) k base hf0
  refine ⟨hresidual, mul_nonneg (div_nonneg (mul_nonneg (by positivity) hC₀)
    (sq_nonneg (k : ℝ))) hjet.2.1, ?_⟩
  intro word hword x
  let g : (Fin n → ℝ) → ℝ := spherePlaneRotationWordValue word f
  have hfword : ContDiff ℝ word.length f := by
    apply hjet.1.of_le
    exact_mod_cast (show word.length ≤ q + 2 by omega)
  have hg2 : ContDiff ℝ 2 g := by
    dsimp only [g]
    apply contDiff_spherePlaneRotationWordValue
    apply hjet.1.of_le
    exact_mod_cast (show 2 + word.length ≤ q + 2 by omega)
  have hgjet : HasSpherePlaneRotationWordBound 2 g M := by
    refine ⟨hg2, hjet.2.1, ?_⟩
    intro preword hpreword z
    have hlength : (preword ++ word).length ≤ q + 2 := by
      simp only [List.length_append]
      omega
    simpa only [g, spherePlaneRotationWordValue_append] using
      hjet.2.2 (preword ++ word) hlength z
  have hA : 0 ≤ (1 + Real.pi ^ 2) * M :=
    mul_nonneg (by positivity) hjet.2.1
  have herr := hfilter k hk base (fun z : sphereSet n ↦ g z.1)
    (hg2.continuous.comp continuous_subtype_val) x ((1 + Real.pi ^ 2) * M) hA
    (fun y ↦ spherePlaneRotationWordBound_axialReflection_secondDifference_le hgjet x y)
  unfold sphereKernelResidualAmbient
  rw [spherePlaneRotationWordValue_kernelResidual (by omega) (n + 3) k base
    word hfword x]
  change |g x.1 - normalizedFunctionZonalKernelValue (n + 3) k base
      (fun z : sphereSet n ↦ g z.1) x.1| ≤ _
  rw [abs_sub_comm]
  change |packingContinuousZonalFilterError (n + 3) k base
      (fun z : sphereSet n ↦ g z.1) x| ≤ _
  calc
    |packingContinuousZonalFilterError (n + 3) k base
        (fun z : sphereSet n ↦ g z.1) x| ≤
        ((1 + Real.pi ^ 2) * M) * (C₀ / (k : ℝ) ^ 2) := herr
    _ = (((1 + Real.pi ^ 2) * C₀) / (k : ℝ) ^ 2) * M := by ring

/-- Iterating a concrete two-derivative rotation-word estimate consumes exactly `2m` derivatives
and multiplies the word bound by `ρ^m`. -/
theorem hasSpherePlaneRotationWordBound_iterate_twoStep {n : ℕ}
    (R : ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℝ)) (ρ : ℝ)
    (hstep : ∀ (q : ℕ) (f : (Fin n → ℝ) → ℝ) (M : ℝ),
      HasSpherePlaneRotationWordBound (q + 2) f M →
      HasSpherePlaneRotationWordBound q (R f) (ρ * M))
    (m q : ℕ) (f : (Fin n → ℝ) → ℝ) (M : ℝ)
    (hjet : HasSpherePlaneRotationWordBound (q + 2 * m) f M) :
    HasSpherePlaneRotationWordBound q ((R^[m]) f) (ρ ^ m * M) := by
  induction m generalizing q with
  | zero => simpa using hjet
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hsource : HasSpherePlaneRotationWordBound ((q + 2) + 2 * m) f M := by
        convert hjet using 1
        omega
      have hmid := ih (q + 2) hsource
      have hout := hstep q ((R^[m]) f) (ρ ^ m * M) hmid
      convert hout using 1
      rw [pow_succ]
      ring

/-- Twelve concrete normalized-kernel residuals turn a rotation-word bound of order `24` into a
zeroth-order residual bound with decay `k⁻²⁴`. -/
theorem exists_spherePlaneRotationWordBound_kernelResidual_twelve {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (base : sphereSet n)
        (f : (Fin n → ℝ) → ℝ) (M : ℝ),
        HasSpherePlaneRotationWordBound 24 f M →
        HasSpherePlaneRotationWordBound 0
          (((sphereKernelResidualAmbient (n + 3) k base)^[12]) f)
          ((C ^ 12 / (k : ℝ) ^ 24) * M) := by
  obtain ⟨C, hC, hstep⟩ := exists_spherePlaneRotationWordBound_kernelResidual hn
  refine ⟨C, hC, ?_⟩
  intro k hk base f M hjet
  have hiter := hasSpherePlaneRotationWordBound_iterate_twoStep
    (sphereKernelResidualAmbient (n + 3) k base) (C / (k : ℝ) ^ 2)
    (fun q g B hg ↦ hstep q k hk base g B hg) 12 0 f M (by simpa using hjet)
  convert hiter using 1
  rw [div_pow]
  congr 2
  rw [← pow_mul]

/-- Restricting an iterated ambient residual to the sphere agrees pointwise with iterating the
residual of the function-level normalized sphere operator. -/
theorem sphereKernelResidualAmbient_iterate_apply {n : ℕ} (p k : ℕ)
    (base : sphereSet n) (m : ℕ) (f : (Fin n → ℝ) → ℝ) (x : sphereSet n) :
    (((sphereKernelResidualAmbient p k base)^[m]) f) x.1 =
      ((kernelResidual (normalizedSphereKernelOperator p k base))^[m])
        (fun y : sphereSet n ↦ f y.1) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hrestr :
          (fun y : sphereSet n ↦ ((sphereKernelResidualAmbient p k base)^[m]) f y.1) =
            ((kernelResidual (normalizedSphereKernelOperator p k base))^[m])
              (fun y : sphereSet n ↦ f y.1) := by
        funext y
        exact ih y
      change ((sphereKernelResidualAmbient p k base)^[m]) f x.1 -
          normalizedFunctionZonalKernelValue p k base
            (fun y : sphereSet n ↦ ((sphereKernelResidualAmbient p k base)^[m]) f y.1) x.1 =
        ((kernelResidual (normalizedSphereKernelOperator p k base))^[m])
            (fun y : sphereSet n ↦ f y.1) x -
          normalizedFunctionZonalKernelValue p k base
            (((kernelResidual (normalizedSphereKernelOperator p k base))^[m])
              (fun y : sphereSet n ↦ f y.1)) x.1
      rw [ih x, hrestr]

/-- The ambient residual iterate is exactly the public continuous-map Boolean residual whenever
the source restriction is continuous. -/
theorem sphereKernelResidualAmbient_iterate_eq_continuousBooleanResidual_apply {n : ℕ}
    (hn : 0 < n) (p k : ℕ) (base : sphereSet n) (m : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous (fun x : sphereSet n ↦ f x.1))
    (x : sphereSet n) :
    (((sphereKernelResidualAmbient p k base)^[m]) f) x.1 =
      (let F : C(sphereSet n, ℝ) := ⟨fun y ↦ f y.1, hf⟩
       (F - booleanIterate (sphereKernelContinuousLinearMap hn p k base) m F) x) := by
  let F : C(sphereSet n, ℝ) := ⟨fun y ↦ f y.1, hf⟩
  have hboolean := congrArg (fun v : sphereSet n → ℝ ↦ v x)
    (booleanResidual_eq_iterate (normalizedSphereKernelOperator p k base) m
      (fun y : sphereSet n ↦ f y.1))
  calc
    (((sphereKernelResidualAmbient p k base)^[m]) f) x.1 =
        ((kernelResidual (normalizedSphereKernelOperator p k base))^[m])
          (fun y : sphereSet n ↦ f y.1) x :=
      sphereKernelResidualAmbient_iterate_apply p k base m f x
    _ = f x.1 - booleanIterate (normalizedSphereKernelOperator p k base) m
          (fun y : sphereSet n ↦ f y.1) x := hboolean.symm
    _ = (F - booleanIterate (sphereKernelContinuousLinearMap hn p k base) m F) x := by
      change f x.1 - booleanIterate (normalizedSphereKernelOperator p k base) m
          (fun y : sphereSet n ↦ f y.1) x =
        f x.1 - booleanIterate (sphereKernelContinuousLinearMap hn p k base) m F x
      congr 1
      exact (booleanIterate_sphereKernelContinuousLinearMap_apply
        hn p k base m F x).symm

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
