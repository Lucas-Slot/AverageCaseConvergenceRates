import OptimalConvergenceRates.StretchedExponentialConvergence.FlatPowerDerivatives
import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyScalar

/-!
# Explicit Gevrey estimates for normalized cutoffs

All amplitudes and derivative bases are explicit. Normalization and affine scaling
preserve the Gevrey order of the flat exponential.
-/

noncomputable section

open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence

/-- An odd integer steepness chosen solely from the positive Gevrey excess. -/
def cutoffSteepness (η : ℝ) : ℕ := 2 * Nat.ceil (1 / η) + 1

theorem cutoffSteepness_odd (η : ℝ) : Odd (cutoffSteepness η) := by
  refine ⟨Nat.ceil (1 / η), ?_⟩
  unfold cutoffSteepness
  omega

theorem cutoffSteepness_pos (η : ℝ) : 0 < cutoffSteepness η := by
  unfold cutoffSteepness
  omega

theorem inv_cutoffSteepness_le {η : ℝ} (hη : 0 < η) :
    1 / (cutoffSteepness η : ℝ) ≤ η := by
  have ha : (0 : ℝ) < cutoffSteepness η := by exact_mod_cast cutoffSteepness_pos η
  apply (div_le_iff₀ ha).mpr
  have hceil := (div_le_iff₀ hη).mp (Nat.le_ceil (1 / η))
  have hn : (0 : ℝ) ≤ Nat.ceil (1 / η) := Nat.cast_nonneg _
  simp only [cutoffSteepness, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  nlinarith

/-- Iterated differentiation of a scalar affine composition. -/
theorem iteratedDeriv_comp_affine {f : ℝ → ℝ} {k : ℕ} (hf : ContDiff ℝ k f)
    (a b x : ℝ) :
    iteratedDeriv k (fun y ↦ f (a * y + b)) x =
      a ^ k * iteratedDeriv k f (a * x + b) := by
  have hg : ContDiff ℝ k (fun y ↦ f (y + b)) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [show (fun y ↦ f (a * y + b)) = (fun y ↦ (fun z ↦ f (z + b)) (a * y)) by rfl,
    iteratedDeriv_comp_const_mul hg a, iteratedDeriv_comp_add_const]

/-- Affine composition costs the absolute slope in the derivative base. -/
theorem HasGevreyDerivBoundAt.comp_affine {f : ℝ → ℝ} {x η C B : ℝ}
    (hsmooth : ContDiff ℝ ∞ f) (a b : ℝ)
    (hf : HasGevreyDerivBoundAt f (a * x + b) η C B) :
    HasGevreyDerivBoundAt (fun y ↦ f (a * y + b)) x η C (|a| * B) := by
  refine ⟨hsmooth.contDiffAt.comp x
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const), fun k ↦ ?_⟩
  rw [iteratedDeriv_comp_affine (hsmooth.of_le (by simp)) a b x, abs_mul, abs_pow]
  calc
    |a| ^ k * |iteratedDeriv k f (a * x + b)| ≤
        |a| ^ k * (C * B ^ k * gevreyWeight η k) :=
      mul_le_mul_of_nonneg_left (hf.bound k) (pow_nonneg (abs_nonneg _) _)
    _ = C * (|a| * B) ^ k * gevreyWeight η k := by rw [mul_pow]; ring

/-- Explicit derivative base for the flat exponential. -/
def flatPowerBase (a : ℕ) (η : ℝ) : ℝ := 6 * (a + 1) * Real.exp η

theorem flatPowerBase_pos (a : ℕ) (η : ℝ) : 0 < flatPowerBase a η := by
  unfold flatPowerBase
  positivity

theorem hasGevreyDerivBoundAt_flatPower {a : ℕ} (ha : Odd a) {η : ℝ}
    (hη : 1 / (a : ℝ) ≤ η) (x : ℝ) :
    HasGevreyDerivBoundAt (flatPower a) x η 1 (flatPowerBase a η) := by
  refine ⟨(contDiff_flatPower a (⊤ : ℕ∞)).contDiffAt, fun k ↦ ?_⟩
  simpa only [one_mul, flatPowerBase] using
    abs_iteratedDeriv_flatPower_le_gevreyWeight ha hη k x

/-- The fixed lower bound for the transition denominator. -/
def flatTransitionLower (a : ℕ) : ℝ := Real.exp (-(2 : ℝ) ^ a)

theorem flatTransitionLower_pos (a : ℕ) : 0 < flatTransitionLower a := Real.exp_pos _

/-- Amplitude after dividing by the transition denominator. -/
def flatTransitionAmplitude (a : ℕ) : ℝ := (flatTransitionLower a)⁻¹

/-- Explicit derivative base after normalizing the transition. -/
def flatTransitionBase (a : ℕ) (η : ℝ) : ℝ :=
  2 * max (flatPowerBase a η)
    (flatPowerBase a η * (1 + 2 / flatTransitionLower a))

theorem flatTransitionAmplitude_pos (a : ℕ) : 0 < flatTransitionAmplitude a :=
  inv_pos.mpr (flatTransitionLower_pos a)

theorem flatTransitionBase_pos (a : ℕ) (η : ℝ) : 0 < flatTransitionBase a η := by
  unfold flatTransitionBase
  exact mul_pos (by norm_num) ((flatPowerBase_pos a η).trans_le (le_max_left _ _))

theorem hasGevreyDerivBoundAt_flatTransition {a : ℕ} (ha : Odd a) {η : ℝ}
    (hη : 1 / (a : ℝ) ≤ η) (x : ℝ) :
    HasGevreyDerivBoundAt (flatTransition a) x η
      (flatTransitionAmplitude a) (flatTransitionBase a η) := by
  have hηnonneg : 0 ≤ η := (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ)).trans hη
  have hleft := hasGevreyDerivBoundAt_flatPower ha hη x
  have hright : HasGevreyDerivBoundAt (fun y ↦ flatPower a (1 - y)) x η 1
      (flatPowerBase a η) := by
    have h := HasGevreyDerivBoundAt.comp_affine (contDiff_flatPower a (⊤ : ℕ∞)) (-1) 1
      (hasGevreyDerivBoundAt_flatPower ha hη ((-1) * x + 1))
    simpa only [neg_one_mul, neg_add_eq_sub, abs_neg, abs_one, one_mul] using h
  have hden := hleft.add hright
  have h := hleft.div hden hηnonneg (by norm_num) (by norm_num)
    (flatPowerBase_pos a η).le (flatPowerBase_pos a η).le
    (flatTransitionLower_pos a) (flatPower_denom_lower a x)
  change HasGevreyDerivBoundAt (fun y ↦ flatPower a y /
    (flatPower a y + flatPower a (1 - y))) x η _ _
  simpa only [flatTransitionAmplitude, flatTransitionBase,
    one_mul, show (1 : ℝ) + 1 = 2 by norm_num] using h

/-- The amplitude of the compact cutoff obtained by multiplying two transitions. -/
def flatBumpAmplitude (a : ℕ) : ℝ := (flatTransitionAmplitude a) ^ 2

/-- The derivative base includes the inverse transition width. -/
def flatBumpBase (a : ℕ) (η inner outer : ℝ) : ℝ :=
  2 * (flatTransitionBase a η / (outer - inner))

theorem flatBumpAmplitude_pos (a : ℕ) : 0 < flatBumpAmplitude a :=
  pow_pos (flatTransitionAmplitude_pos a) 2

theorem flatBumpBase_pos (a : ℕ) (η : ℝ) {inner outer : ℝ} (hio : inner < outer) :
    0 < flatBumpBase a η inner outer := by
  exact mul_pos (by norm_num) (div_pos (flatTransitionBase_pos a η) (sub_pos.mpr hio))

theorem hasGevreyDerivBoundAt_flatBump {a : ℕ} (ha : Odd a) {η : ℝ}
    (hη : 1 / (a : ℝ) ≤ η) {inner outer : ℝ} (hio : inner < outer) (x : ℝ) :
    HasGevreyDerivBoundAt (flatBump a inner outer) x η
      (flatBumpAmplitude a) (flatBumpBase a η inner outer) := by
  have hd : 0 < outer - inner := sub_pos.mpr hio
  have hηnonneg : 0 ≤ η := (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ)).trans hη
  have hleft : HasGevreyDerivBoundAt
      (fun y ↦ flatTransition a ((y + outer) / (outer - inner))) x η
      (flatTransitionAmplitude a) (flatTransitionBase a η / (outer - inner)) := by
    have h := HasGevreyDerivBoundAt.comp_affine (contDiff_flatTransition a (⊤ : ℕ∞))
      (outer - inner)⁻¹ (outer / (outer - inner))
      (hasGevreyDerivBoundAt_flatTransition ha hη
        ((outer - inner)⁻¹ * x + outer / (outer - inner)))
    convert h using 1
    · funext y
      congr 1
      ring
    · rw [abs_of_pos (inv_pos.mpr hd)]
      ring
  have hright : HasGevreyDerivBoundAt
      (fun y ↦ flatTransition a ((outer - y) / (outer - inner))) x η
      (flatTransitionAmplitude a) (flatTransitionBase a η / (outer - inner)) := by
    have h := HasGevreyDerivBoundAt.comp_affine (contDiff_flatTransition a (⊤ : ℕ∞))
      (-(outer - inner)⁻¹) (outer / (outer - inner))
      (hasGevreyDerivBoundAt_flatTransition ha hη
        (-(outer - inner)⁻¹ * x + outer / (outer - inner)))
    convert h using 1
    · funext y
      congr 1
      ring
    · rw [abs_neg, abs_of_pos (inv_pos.mpr hd)]
      ring
  have h := hleft.mul hright hηnonneg (flatTransitionAmplitude_pos a).le
    (flatTransitionAmplitude_pos a).le (div_pos (flatTransitionBase_pos a η) hd).le
  change HasGevreyDerivBoundAt (fun y ↦
    flatTransition a ((y + outer) / (outer - inner)) *
      flatTransition a ((outer - y) / (outer - inner))) x η _ _
  simpa only [flatBumpAmplitude, flatBumpBase, pow_two] using h

end OptimalConvergenceRates.StretchedExponentialConvergence
