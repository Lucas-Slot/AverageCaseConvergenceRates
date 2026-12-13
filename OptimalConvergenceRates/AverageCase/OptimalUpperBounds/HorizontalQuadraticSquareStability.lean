import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalQuadraticSquareCoefficients
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform control of the scalar used to normalize the four quadratic
squares. The comparison data are the horizontal Taylor coefficients over a
fourfold zero of the monic quartic. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

variable {ι : Type*} [Fintype ι]

def cancellationDefect (z : FiniteCoefficients ι) : ℝ :=
  ‖z.1‖+‖z.2 1‖+‖z.2 2 ⬝ᵥ z.2 2-1‖+‖z.2 3 ⬝ᵥ z.2 2‖

theorem cancellationDefect_continuous : Continuous (cancellationDefect (ι := ι)) := by
  change Continuous (fun z : FiniteCoefficients ι ↦ ‖z.1‖+‖z.2 1‖+‖z.2 2 ⬝ᵥ z.2 2-1‖+‖z.2 3 ⬝ᵥ z.2 2‖)
  simp only [dotProduct]
  fun_prop

private theorem scalar_eq_one {p : Fin 4 → ℂ} {r : Fin 4 → ι → ℂ} (h₃ : leading r ≠ 0)
    (hp : p=0) (h₁ : r 1=0) (h₂ : r 2 ⬝ᵥ r 2=1) (h₃₂ : r 3 ⬝ᵥ r 2=0) :
    scalar p r=1 := by
  have hm : middle p r=0 := by simp [middle,hp,h₃₂]
  have hc : constant p r=1 := by simp [constant,hp,h₁,h₂,hm]
  have hA : remainderOne p r = (-(leading r)⁻¹) • r 3 := by
    simp [remainderOne,linearCoeff,constantCoeff,hm,hc,h₁,neg_smul]
  rw [scalar,hA,smul_dotProduct,dotProduct_smul]
  change -(leading r)⁻¹*(-(leading r)⁻¹*leading r)*leading r=1
  field_simp

private theorem scalar_eq_one_of_defect {z : FiniteCoefficients ι} (h₃ : leading z.2 ≠ 0)
    (h : cancellationDefect z ≤ 0) : scalar z.1 z.2=1 := by
  unfold cancellationDefect at h
  have h₀ := norm_nonneg z.1
  have h₁ := norm_nonneg (z.2 1)
  have h₂ := norm_nonneg (z.2 2 ⬝ᵥ z.2 2-1)
  have h₄ := norm_nonneg (z.2 3 ⬝ᵥ z.2 2)
  exact scalar_eq_one h₃ (norm_eq_zero.mp (by linarith)) (norm_eq_zero.mp (by linarith))
    (sub_eq_zero.mp (norm_eq_zero.mp (by linarith))) (norm_eq_zero.mp (by linarith))

/-- Bounds are uniform in the size of the cubic data and a lower bound for
their leading quadratic form. A small defect keeps the common normalizing
scalar in the disk of radius one half about one. -/
theorem uniform_quadratic_coefficient_stability {E : Type*} [NormedAddCommGroup E]
    (w : FiniteCoefficients ι → E) (hw : ∀ z, leading z.2 ≠ 0 → ContinuousAt w z)
    (M : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ z : FiniteCoefficients ι, ‖z‖ ≤ M → κ ≤ ‖leading z.2‖ →
      ‖w z‖ ≤ B ∧
      (cancellationDefect z ≤ ε → ‖scalar z.1 z.2-1‖ < 1/2) := by
  let S : Set (FiniteCoefficients ι) := closedBall 0 M ∩ {z | κ ≤ ‖leading z.2‖}
  have hc : Continuous (fun z : FiniteCoefficients ι ↦ leading z.2) :=
    continuous_iff_continuousAt.mpr fun z ↦ (leading_analytic z).continuousAt
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hc.norm)
  have hn {z : FiniteCoefficients ι} (hz : z ∈ S) : leading z.2 ≠ 0 :=
    norm_pos_iff.mp (hκ.trans_le hz.2)
  have hs : ContinuousOn (fun z : FiniteCoefficients ι ↦ scalar z.1 z.2) S :=
    fun z hz ↦ (scalar_analytic (hn hz)).continuousAt.continuousWithinAt
  have hq : ContinuousOn w S := fun z hz ↦ (hw z (hn hz)).continuousWithinAt
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hq
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let bad : Set S := {v | 1/2 ≤ ‖scalar v.val.1 v.val.2-1‖}
  have hb : IsClosed bad := isClosed_le continuous_const (hs.restrict.sub continuous_const).norm
  have hpos (v : S) (hv : v ∈ bad) : 0 < cancellationDefect v.val := by
    by_contra! h
    have H := scalar_eq_one_of_defect (hn v.property) h
    change 1/2 ≤ ‖scalar v.val.1 v.val.2-1‖ at hv
    rw [H] at hv
    norm_num at hv
  obtain ⟨ε,hε,he⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ bad, ε < cancellationDefect v.val := by
    by_cases h : bad.Nonempty
    · obtain ⟨v,hv,hm⟩ := hb.isCompact.exists_isMinOn h
        ((cancellationDefect_continuous.comp continuous_subtype_val).continuousOn)
      refine ⟨cancellationDefect v.val/2, by linarith [hpos v hv], fun w hw ↦ ?_⟩
      exact (by linarith [hpos v hv] : cancellationDefect v.val/2 < cancellationDefect v.val).trans_le (hm hw)
    · exact ⟨1,zero_lt_one,fun v hv ↦ (h ⟨v,hv⟩).elim⟩
  refine ⟨ε,max 1 B,hε,zero_lt_one.trans_le (le_max_left ..),fun z hz h₃ ↦ ?_⟩
  have hmem : z ∈ S := ⟨mem_closedBall_zero_iff.mpr hz,h₃⟩
  refine ⟨(hB z hmem).trans (le_max_right ..),fun h ↦ ?_⟩
  by_contra! hbad
  exact (not_lt_of_ge h) (he ⟨z,hmem⟩ hbad)

theorem uniform_quadratic_square_stability (M : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ z : Coefficients, ‖z‖ ≤ M → κ ≤ ‖leading z.2‖ →
      ‖quadraticCoefficients z.1 z.2‖ ≤ B ∧
      (cancellationDefect z ≤ ε → ‖scalar z.1 z.2-1‖ < 1/2) :=
  uniform_quadratic_coefficient_stability (fun z ↦ quadraticCoefficients z.1 z.2)
    (fun _ hz ↦ (quadraticCoefficients_analytic hz).2.continuousAt) M hκ

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
