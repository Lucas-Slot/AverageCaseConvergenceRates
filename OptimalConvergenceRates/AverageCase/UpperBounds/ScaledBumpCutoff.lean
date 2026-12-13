import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledJetCalculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Uniformly rescaled smooth patch cutoffs

A single compactly supported smooth bump is translated and dilated to the curvature scale.
The exact rescaling formula for iterated Frechet derivatives gives a uniform scale-`t` jet
budget, independently of the patch center.
-/

open Set Metric
open scoped Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A fixed smooth bump equal to one on the radius-`1/2` ball and supported on the radius-`1`
ball. -/
def unitPatchBump : ContDiffBump (0 : E) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

@[simp] theorem unitPatchBump_rIn : (unitPatchBump E).rIn = 1 / 2 := rfl

@[simp] theorem unitPatchBump_rOut : (unitPatchBump E).rOut = 1 := rfl

/-- Translation and dilation of the fixed bump to outer radius `ρ t` around `c`. -/
def scaledPatchCutoff (ρ t : ℝ) (c x : E) : ℝ :=
  unitPatchBump E ((ρ * t)⁻¹ • (x - c))

theorem scaledPatchCutoff_contDiff (ρ t : ℝ) (c : E) (q : ℕ∞) :
    ContDiff ℝ q (scaledPatchCutoff E ρ t c) := by
  unfold scaledPatchCutoff
  exact (unitPatchBump E).contDiff.comp
    ((contDiff_id.sub contDiff_const).const_smul (ρ * t)⁻¹)

theorem scaledPatchCutoff_nonneg (ρ t : ℝ) (c x : E) :
    0 ≤ scaledPatchCutoff E ρ t c x :=
  (unitPatchBump E).nonneg

theorem scaledPatchCutoff_le_one (ρ t : ℝ) (c x : E) :
    scaledPatchCutoff E ρ t c x ≤ 1 :=
  (unitPatchBump E).le_one

theorem scaledPatchCutoff_eq_one {ρ t : ℝ} (hρt : 0 < ρ * t)
    (c x : E) (hx : dist x c ≤ (ρ * t) / 2) :
    scaledPatchCutoff E ρ t c x = 1 := by
  apply (unitPatchBump E).one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hρt, unitPatchBump_rIn]
  rw [inv_mul_le_iff₀ hρt]
  convert hx using 1 <;> simp [dist_eq_norm] <;> ring

theorem scaledPatchCutoff_eq_zero {ρ t : ℝ} (hρt : 0 < ρ * t)
    (c x : E) (hx : ρ * t ≤ dist x c) :
    scaledPatchCutoff E ρ t c x = 0 := by
  apply (unitPatchBump E).zero_of_le_dist
  rw [unitPatchBump_rOut, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hρt]
  rw [le_inv_mul_iff₀ hρt]
  simpa [dist_eq_norm] using hx

theorem dist_lt_of_scaledPatchCutoff_ne_zero {ρ t : ℝ} (hρt : 0 < ρ * t)
    (c x : E) (hx : scaledPatchCutoff E ρ t c x ≠ 0) :
    dist x c < ρ * t := by
  exact lt_of_not_ge fun h ↦ hx (scaledPatchCutoff_eq_zero E hρt c x h)

/-- All derivatives of the fixed bump through a prescribed finite order admit one global
strictly positive bound. -/
theorem exists_unitPatchBump_iteratedFDeriv_bound (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, j ≤ q → ∀ x : E,
      ‖iteratedFDeriv ℝ j (unitPatchBump E) x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    (unitPatchBump E).hasCompactSupport.exists_bound_iteratedFDeriv
      (unitPatchBump E).contDiff q
  refine ⟨C + 1, by linarith, fun j hj x ↦ (hbound j hj x).trans ?_⟩
  linarith

/-- For fixed relative patch radius `ρ`, every translated radius-`ρt` cutoff has one common
scale-`t` jet budget. -/
theorem exists_scaledPatchCutoff_jet_bound (q : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : ℝ) (c x : E), 0 < t →
      HasScaledJetBoundAt q t B (scaledPatchCutoff E ρ t c) x := by
  obtain ⟨C, hC, hbound⟩ := exists_unitPatchBump_iteratedFDeriv_bound E q
  let B : ℝ := C * (ρ⁻¹ + 1) ^ q
  have hρinv : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hbase : 1 ≤ ρ⁻¹ + 1 := by linarith
  have hbasepos : 0 < ρ⁻¹ + 1 := zero_lt_one.trans_le hbase
  have hB : 0 < B := mul_pos hC (pow_pos hbasepos q)
  refine ⟨B, hB, ?_⟩
  intro t c x ht
  refine ⟨scaledPatchCutoff_contDiff E ρ t c q, ht, hB.le, ?_⟩
  intro j hj
  have hρt : 0 < ρ * t := mul_pos hρ ht
  have hderiv :
      iteratedFDeriv ℝ j (scaledPatchCutoff E ρ t c) x =
        (ρ * t)⁻¹ ^ j •
          iteratedFDeriv ℝ j (unitPatchBump E)
            ((ρ * t)⁻¹ • (x - c)) := by
    unfold scaledPatchCutoff
    rw [iteratedFDeriv_comp_sub (f := fun z ↦
      unitPatchBump E ((ρ * t)⁻¹ • z))]
    rw [iteratedFDeriv_comp_const_smul]
    exact (unitPatchBump E).contDiff
  rw [hderiv, norm_smul, Real.norm_eq_abs, abs_pow, abs_inv,
    abs_of_pos hρt]
  have hscale : (ρ * t)⁻¹ ^ j * t ^ j = ρ⁻¹ ^ j := by
    rw [← mul_pow]
    congr 1
    field_simp [ne_of_gt ht, ne_of_gt hρ]
  calc
    (ρ * t)⁻¹ ^ j * ‖iteratedFDeriv ℝ j (unitPatchBump E)
          ((ρ * t)⁻¹ • (x - c))‖ * t ^ j =
        ((ρ * t)⁻¹ ^ j * t ^ j) *
          ‖iteratedFDeriv ℝ j (unitPatchBump E)
            ((ρ * t)⁻¹ • (x - c))‖ := by ring
    _ = ρ⁻¹ ^ j * ‖iteratedFDeriv ℝ j (unitPatchBump E)
          ((ρ * t)⁻¹ • (x - c))‖ := by rw [hscale]
    _ ≤ ρ⁻¹ ^ j * C := by
      gcongr
      exact hbound j hj _
    _ ≤ (ρ⁻¹ + 1) ^ q * C := by
      gcongr
      exact (pow_le_pow_left₀ hρinv (by linarith) j).trans
        (pow_le_pow_right₀ hbase hj)
    _ = B := by simp [B, mul_comm]

end OptimalConvergenceRates.AverageCase.UpperBounds
