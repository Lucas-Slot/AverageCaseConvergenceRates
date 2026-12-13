import OptimalConvergenceRates.AverageCase.Kostlan.CoefficientDensity
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.Expectation
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.MovingFamily
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.MovingFamilyVolume
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.ParameterBox

/-! Compact moving images and the probability of a hard sphere objective. -/

noncomputable section

open Finset MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan OptimalBounds

def movingCoefficientDerivative {h d : ℕ} (hd : 2 ≤ d) (c : ℝ) :
    Form (4+h) (2*d) →L[ℝ] Form (4+h) (2*d) :=
  (fderiv ℝ (movingFamily (h := h) hd c) 0).comp (ContinuousLinearMap.inr ℝ ℝ _)

/-- Conversion of the projected Jacobian calculation at the origin to a
uniform probability estimate for the actual Kostlan law. -/
theorem hard_event_mass_of_nonsingular {h d : ℕ} (hd : 2 ≤ d)
    (hdet : ∀ c : ℝ, 0 < c → (movingCoefficientDerivative (h := h) hd c).det ≠ 0) :
    ∃ a b B : ℝ, 0 < a ∧ 0 < b ∧ 0 < B ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      b / ((s:ℝ)+1)^28 ≤ (law (4+h) (2*d)).real (boundedGapEvent (4+h) (2*d) s a B) := by
  obtain ⟨c, ε, b, a, hc, hε, hb, hb1, ha, j, hj⟩ := exists_gap_on_retainedBox (h := h) hd
  let F := movingFamily (h := h) hd c
  have hF : ContDiff ℝ 1 F := smooth_movingFamily hd c
  obtain ⟨ρ, m, hρ, hm, hvol⟩ := uniform_slice_volume volume
    (hF.contDiffAt.hasStrictFDerivAt (by decide)) (hdet c hc)
  let η := min ε (ρ/2)
  have hη : 0 < η := lt_min hε (half_pos hρ)
  have hηρ : η < ρ := (min_le_right ..).trans_lt (half_lt_self hρ)
  let K := F '' ((Icc (0:ℝ) 1) ×ˢ closedBall (0 : Form (4+h) (2*d)) η)
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).image hF.continuous
  obtain ⟨γ,hγ,hdensity⟩ := compact_volume_le_law hK
  obtain ⟨B,hB⟩ := (hK.image Form.continuous_bwNorm).bddAbove
  obtain ⟨l,hl⟩ := movingFamily_gap (h := h) hd
  obtain ⟨n,hn⟩ := exists_nat_gt (b/ρ)
  have hm' : 0 < (m:ℝ) := hm
  let V := (2*η)^Fintype.card (MonomialIndex (4+h) (2*d))
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨a, γ*m*V*b^28, max 1 B, ha, by positivity, zero_lt_one.trans_le (le_max_left ..),
    max n (max j l), ?_⟩
  intro s hs
  let r := b / ((s:ℝ)+1)
  have hr : 0 < r := div_pos hb (by positivity)
  have hcast : (n:ℝ) ≤ s := by exact_mod_cast (show n ≤ s by omega)
  have hrρ : r < ρ := (div_lt_iff₀ (by positivity : 0 < (s:ℝ)+1)).mpr (by
    have H := (div_lt_iff₀ hρ).mp (hn.trans_le hcast)
    nlinarith)
  have hr1 : r ≤ 1 := (div_le_one (by positivity : 0 < (s:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) s])
  let T := parameterBox h (2*d) η r
  let S := (fun z ↦ F (r,z)) '' T
  have hT : IsCompact T := isCompact_Icc
  have hS : IsCompact S := hT.image (hF.continuous.comp (continuous_const.prodMk continuous_id))
  have hSK : S ⊆ K := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(r,z), ⟨⟨hr.le,hr1⟩, mem_closedBall_zero_iff.mpr (parameterBox_norm hη.le ⟨hr.le,hr1⟩ hz)⟩, rfl⟩
  have hgap : S ⊆ boundedGapEvent (4+h) (2*d) s a (max 1 B) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_, (hB (mem_image_of_mem _ (hSK ⟨z,hz,rfl⟩))).trans (le_max_right ..)⟩
    change _ ≤ sphereSOSError (movingFamily hd c (r,z)).toMvPolynomial s
    rw [hl s (by omega)]
    exact hj s (by omega) _ (parameterBox_retained (min_le_left ..) hr.le hz)
  have hv := hvol (show |r| < ρ by rwa [abs_of_pos hr]) T (fun z hz ↦
    mem_ball_zero_iff.mpr ((parameterBox_norm hη.le ⟨hr.le,hr1⟩ hz).trans_lt hηρ))
  have hve : (m:ℝ)*volume.real T ≤ volume.real S := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using
      ENNReal.toReal_mono hS.measure_lt_top.ne hv
  have he := (mul_le_mul_of_nonneg_left hve hγ.le).trans (hdensity S hSK hS.measurableSet)
  have hvT : volume.real T = V*r^28 := parameterBox_volume (by omega) hη.le hr.le
  rw [hvT] at he
  apply le_trans _ (he.trans (measureReal_mono hgap))
  dsimp only [r]
  rw [div_pow]
  ring_nf
  exact le_rfl

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
