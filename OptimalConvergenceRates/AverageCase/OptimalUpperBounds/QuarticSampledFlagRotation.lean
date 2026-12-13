import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealQuarticAxisPersistence
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AdaptedFlagSample

/-! The five initial real rotations act on the two soft coordinates of each
sampled flag and preserve the sampler's translation and hard directions. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

/-- The oriented real planar rotation with first column the chosen quartic test axis. -/
def quarticTestRotation (i : Fin 5) : ChartFrame 2 :=
  let e := quarticTestAxis i
  { toFun := fun v ↦ ![e 0*v 0-e 1*v 1, e 1*v 0+e 0*v 1]
    invFun := fun v ↦ ![e 0*v 0+e 1*v 1, -e 1*v 0+e 0*v 1]
    left_inv := by
      intro v
      ext k
      fin_cases k <;> simp <;> dsimp only [e]
        <;> nlinarith only [congrArg (fun z : ℝ ↦ z*v 0) (quarticTestAxis_unit i),
          congrArg (fun z : ℝ ↦ z*v 1) (quarticTestAxis_unit i)]
    right_inv := by
      intro v
      ext k
      fin_cases k <;> simp <;> dsimp only [e]
        <;> nlinarith only [congrArg (fun z : ℝ ↦ z*v 0) (quarticTestAxis_unit i),
          congrArg (fun z : ℝ ↦ z*v 1) (quarticTestAxis_unit i)]
    map_add' := by intro v w; ext k; fin_cases k <;> simp <;> ring
    map_smul' := by intro a v; ext k; fin_cases k <;> simp [smul_eq_mul] <;> ring }

theorem quarticTestRotation_first (i : Fin 5) :
    quarticTestRotation i (Pi.single 0 1) = quarticTestAxis i := by
  ext k
  fin_cases k <;> simp [quarticTestRotation, Pi.single_apply]

def softFlagRotation (h : ℕ) (R : ChartFrame 2) : ChartFrame (3 + h) :=
  let E := LinearEquiv.sumArrowLequivProdArrow (Fin 2) (HardFlagAxis h) ℝ ℝ
  coordinateFlagFrame ((E.trans (R.prodCongr (LinearEquiv.refl ℝ _))).trans E.symm)

/-- Right composition on the linear part of raw affine parameters, including at a
singular matrix. -/
def rotateAffineParameters {n : ℕ} (T : ChartFrame n) (A : AffineParameters n) : AffineParameters n :=
  (A.1, fun i j ↦ ∑ k, A.2 i k * T (Pi.single j 1) k)

theorem continuous_rotateAffineParameters {n : ℕ} (T : ChartFrame n) : Continuous (rotateAffineParameters T) := by
  unfold rotateAffineParameters
  fun_prop

private theorem linearFrame_expansion {n : ℕ} (U : ChartFrame n) (v : Fin n → ℝ) (i : Fin n) :
    U v i = ∑ k, U (Pi.single k 1) i * v k := by
  have H : v = ∑ k, v k • Pi.single k (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [H, map_sum]
  simp [Finset.sum_apply, mul_comm]

theorem rotateAffineParameters_frame {n : ℕ} (p : Fin n → ℝ) (U T : ChartFrame n) :
    rotateAffineParameters T (frameParameters p U).1 = (frameParameters p (T.trans U)).1 := by
  refine Prod.ext rfl ?_
  ext i j
  exact (linearFrame_expansion U (T (Pi.single j 1)) i).symm

/-- The inverse data after the same right composition. -/
def rotateFrameParameters {n : ℕ} (T : ChartFrame n) (P : FrameParameters n) : FrameParameters n :=
  (rotateAffineParameters T P.1, (T.symm P.2.1, fun i j ↦ T.symm (fun k ↦ P.2.2 k j) i))

theorem rotateFrameParameters_frame {n : ℕ} (p : Fin n → ℝ) (U T : ChartFrame n) :
    rotateFrameParameters T (frameParameters p U) = frameParameters p (T.trans U) := by
  apply Prod.ext (rotateAffineParameters_frame p U T)
  refine Prod.ext ?_ rfl
  change T.symm (-(U.symm p)) = -(T.symm (U.symm p))
  simp

theorem continuous_rotateFrameParameters {n : ℕ} (T : ChartFrame n) : Continuous (rotateFrameParameters T) := by
  unfold rotateFrameParameters
  apply Continuous.prodMk ((continuous_rotateAffineParameters T).comp continuous_fst)
  apply Continuous.prodMk
  · exact T.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_fst.comp continuous_snd)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply i).comp (T.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_pi (fun k ↦ (continuous_apply j).comp ((continuous_apply k).comp
      (continuous_snd.comp continuous_snd)))))

/-- All five rotated frames and their inverses admit one bound over the original
bounded parameter set. -/
theorem quartic_rotated_frames_bound (h : ℕ) (Z : ℝ) :
    ∃ B > 0, ∀ (i : Fin 5) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)),
      ‖frameParameters p U‖ ≤ Z → ‖frameParameters p ((softFlagRotation h (quarticTestRotation i)).trans U)‖ ≤ B := by
  let D := closedBall (0 : FrameParameters (3+h)) Z
  have H (i : Fin 5) : ∃ K : ℝ, ∀ x ∈ D, ‖rotateFrameParameters (softFlagRotation h (quarticTestRotation i)) x‖ ≤ K := by
    have hc := (isCompact_closedBall (0 : FrameParameters (3+h)) Z).image
      (continuous_rotateFrameParameters (softFlagRotation h (quarticTestRotation i)))
    obtain ⟨K, hK⟩ := hc.isBounded.exists_norm_le
    exact ⟨K, fun x hx ↦ hK _ ⟨x, hx, rfl⟩⟩
  choose K hK using H
  use 1 + ∑ j, |K j|
  constructor
  · positivity
  intro i p U hU
  rw [← rotateFrameParameters_frame]
  have hi := hK i _ (mem_closedBall_zero_iff.mpr hU)
  linarith only [hi, le_abs_self (K i), single_le_sum (f := fun j ↦ |K j|)
    (fun j _ ↦ abs_nonneg _) (mem_univ i)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
