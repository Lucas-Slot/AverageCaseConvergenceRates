import OptimalConvergenceRates.AverageCase.UpperBounds.DyadicTail

/-!
# Normalized small-Hessian tails

The normalized bad event is replaced by a null-measurable dyadic cover.  The raw
weighted estimates of orders zero and four control, respectively, the inner ball and
the dyadic shells.  This file performs the normalization rather than assuming it as a
separate analytic input.
-/

open MeasureTheory Set Filter

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- Integrating the indicator of a null-measurable set gives its real-valued measure. -/
theorem integral_indicator_one₀ {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} (hs : NullMeasurableSet s μ) :
    ∫ x : α, s.indicator (fun _y : α ↦ (1 : ℝ)) x ∂μ = μ.real s := by
  let t := toMeasurable μ s
  have hst : t =ᵐ[μ] s := hs.toMeasurable_ae_eq
  have hind : t.indicator (fun _y : α ↦ (1 : ℝ)) =ᵐ[μ]
      s.indicator (fun _y : α ↦ (1 : ℝ)) := by
    filter_upwards [hst] with x hx
    by_cases hxt : x ∈ t <;> simp_all [Set.indicator]
  calc
    ∫ x : α, s.indicator (fun _y : α ↦ (1 : ℝ)) x ∂μ =
        ∫ x : α, t.indicator (fun _y : α ↦ (1 : ℝ)) x ∂μ :=
      integral_congr_ae hind.symm
    _ = μ.real t := integral_indicator_one (measurableSet_toMeasurable μ s)
    _ = μ.real s := by simp [t, measureReal_def, measure_toMeasurable]

/-- The normalized tail bound used in the final expectation split.  Its bad set is the
dyadic raw-event cover of the normalized event; this is enough because the actual
normalized bad event is contained in the cover. -/
def HasNormalizedSmallHessianTail (n D : ℕ) : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ →
      NullMeasurableSet (normalizedSmallHessianCover n D t) (law n D) ∧
      (law n D).real (normalizedSmallHessianCover n D t) ≤ C * t ^ 2 ∧
      Integrable
        ((normalizedSmallHessianCover n D t).indicator
          (fun G : Form n D ↦ G.bwNorm))
        (law n D) ∧
      ∫ G : Form n D,
          (normalizedSmallHessianCover n D t).indicator
            (fun H : Form n D ↦ H.bwNorm) G ∂(law n D) ≤ C * t ^ 2

/-- The raw zeroth- and fourth-moment small-Hessian estimates imply the normalized
probability and radius-weighted tail required by the expectation split. -/
theorem hasNormalizedSmallHessianTail_of_raw {n D : ℕ}
    (hzero : HasRawSmallHessianProbabilityTail n D)
    (hfour : HasRawSmallHessianFourthTail n D) :
    HasNormalizedSmallHessianTail n D := by
  have hzeroContract := hzero
  obtain ⟨C₀, hC₀, hzeroBound⟩ := hzero
  obtain ⟨C₄, hC₄, hfourBound⟩ := hfour
  refine ⟨C₀ + 9 * C₄, 1, by positivity, by norm_num, ?_⟩
  intro t ht _htone
  let A := rawSmallHessianEvent n D t
  let S := dyadicSmallHessianUnion n D t
  let E := normalizedSmallHessianCover n D t
  have hcover : E = A ∪ S := by
    simp only [E, A, S, normalizedSmallHessianCover, dyadicSmallHessianUnion,
      dyadicSmallHessianPiece]
  have hA : NullMeasurableSet A (law n D) := by
    simpa [A] using rawSmallHessianEvent_nullMeasurable
  have hS : NullMeasurableSet S (law n D) := by
    dsimp [S, dyadicSmallHessianUnion]
    exact NullMeasurableSet.iUnion fun j ↦
      dyadicSmallHessianPiece_nullMeasurable j
  have hE : NullMeasurableSet E (law n D) := by
    rw [hcover]
    exact hA.union hS
  have hAprobInt : Integrable (A.indicator (fun _G : Form n D ↦ (1 : ℝ)))
      (law n D) := by simpa [A] using (hzeroBound t ht).1
  have hAprob :
      ∫ G : Form n D, A.indicator (fun _H : Form n D ↦ (1 : ℝ)) G ∂(law n D) ≤
        C₀ * t ^ 2 := by simpa [A] using (hzeroBound t ht).2
  have hSprobInt : Integrable (S.indicator (fun _G : Form n D ↦ (1 : ℝ)))
      (law n D) := (integrable_const 1).indicator₀ hS
  have hSprob :
      ∫ G : Form n D, S.indicator (fun _H : Form n D ↦ (1 : ℝ)) G ∂(law n D) ≤
        8 * C₄ * t ^ 2 := by
    rw [integral_indicator₀ hS]
    simpa [S] using
      dyadicSmallHessianUnion_probability_bound hfourBound hC₄.le ht
  have hEprobInt : Integrable (E.indicator (fun _G : Form n D ↦ (1 : ℝ)))
      (law n D) := (integrable_const 1).indicator₀ hE
  have hprobPointwise (G : Form n D) :
      E.indicator (fun _H : Form n D ↦ (1 : ℝ)) G ≤
        A.indicator (fun _H : Form n D ↦ (1 : ℝ)) G +
          S.indicator (fun _H : Form n D ↦ (1 : ℝ)) G := by
    rw [hcover]
    by_cases hGA : G ∈ A <;> by_cases hGS : G ∈ S <;>
      simp [Set.indicator, hGA, hGS]
  have hprobIntegral :
      ∫ G : Form n D, E.indicator (fun _H : Form n D ↦ (1 : ℝ)) G ∂(law n D) ≤
        (C₀ + 8 * C₄) * t ^ 2 := by
    calc
      ∫ G : Form n D, E.indicator (fun _H : Form n D ↦ (1 : ℝ)) G ∂(law n D) ≤
          ∫ G : Form n D,
            (A.indicator (fun _H : Form n D ↦ (1 : ℝ)) G +
              S.indicator (fun _H : Form n D ↦ (1 : ℝ)) G) ∂(law n D) :=
        integral_mono hEprobInt (hAprobInt.add hSprobInt) hprobPointwise
      _ = (∫ G : Form n D, A.indicator (fun _H : Form n D ↦ (1 : ℝ)) G
              ∂(law n D)) +
            ∫ G : Form n D, S.indicator (fun _H : Form n D ↦ (1 : ℝ)) G
              ∂(law n D) := integral_add hAprobInt hSprobInt
      _ ≤ C₀ * t ^ 2 + 8 * C₄ * t ^ 2 := add_le_add hAprob hSprob
      _ = (C₀ + 8 * C₄) * t ^ 2 := by ring
  have hprob : (law n D).real E ≤ (C₀ + 9 * C₄) * t ^ 2 := by
    rw [← integral_indicator_one₀ (law n D) hE]
    calc
      ∫ G : Form n D, E.indicator (fun _H : Form n D ↦ (1 : ℝ)) G ∂(law n D) ≤
          (C₀ + 8 * C₄) * t ^ 2 := hprobIntegral
      _ ≤ (C₀ + 9 * C₄) * t ^ 2 := by
        nlinarith [sq_nonneg t]
  have hAradius := rawSmallHessianEvent_radius_bound
    (hzeroBound t ht) (hfourBound t ht)
  have hSradiusInt : Integrable (S.indicator (fun G : Form n D ↦ G.bwNorm))
      (law n D) := (integrable_bwNorm n D).indicator₀ hS
  have hSradius :
      ∫ G : Form n D, S.indicator (fun H : Form n D ↦ H.bwNorm) G ∂(law n D) ≤
        8 * C₄ * t ^ 2 := by
    rw [integral_indicator₀ hS]
    simpa [S] using dyadicSmallHessianUnion_radius_bound hfourBound ht
  have hEradiusInt : Integrable (E.indicator (fun G : Form n D ↦ G.bwNorm))
      (law n D) := (integrable_bwNorm n D).indicator₀ hE
  have hradiusPointwise (G : Form n D) :
      E.indicator (fun H : Form n D ↦ H.bwNorm) G ≤
        A.indicator (fun H : Form n D ↦ H.bwNorm) G +
          S.indicator (fun H : Form n D ↦ H.bwNorm) G := by
    rw [hcover]
    by_cases hGA : G ∈ A <;> by_cases hGS : G ∈ S <;>
      simp [Set.indicator, hGA, hGS, Form.bwNorm_nonneg]
  have hradius :
      ∫ G : Form n D, E.indicator (fun H : Form n D ↦ H.bwNorm) G ∂(law n D) ≤
        (C₀ + 9 * C₄) * t ^ 2 := by
    calc
      ∫ G : Form n D, E.indicator (fun H : Form n D ↦ H.bwNorm) G ∂(law n D) ≤
          ∫ G : Form n D,
            (A.indicator (fun H : Form n D ↦ H.bwNorm) G +
              S.indicator (fun H : Form n D ↦ H.bwNorm) G) ∂(law n D) :=
        integral_mono hEradiusInt (hAradius.1.add hSradiusInt) hradiusPointwise
      _ = (∫ G : Form n D, A.indicator (fun H : Form n D ↦ H.bwNorm) G
              ∂(law n D)) +
            ∫ G : Form n D, S.indicator (fun H : Form n D ↦ H.bwNorm) G
              ∂(law n D) := integral_add hAradius.1 hSradiusInt
      _ ≤ (C₀ + C₄) * t ^ 2 + 8 * C₄ * t ^ 2 :=
        add_le_add hAradius.2 hSradius
      _ = (C₀ + 9 * C₄) * t ^ 2 := by ring
  exact ⟨hE, hprob, hEradiusInt, hradius⟩

/-- The original weighted raw tail contracts supply the normalized tail automatically. -/
theorem hasNormalizedSmallHessianTail_of_weighted {n D : ℕ}
    (h : HasRequiredRawSmallHessianTails n D) :
    HasNormalizedSmallHessianTail n D :=
  hasNormalizedSmallHessianTail_of_raw
    (hasRawSmallHessianProbabilityTail_of_weighted h.1)
    (hasRawSmallHessianFourthTail_of_weighted h.2)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
