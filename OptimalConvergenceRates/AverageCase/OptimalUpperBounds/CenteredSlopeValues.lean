import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledProjectiveObjective

/-! On a fixed projective Taylor fiber the centered physical objective
in exact soft coordinates changes by a linear form and the difference
of the two spherical minima. The change is independent of every hard
coordinate, also on the hard stationary section. -/

noncomputable section
open Set Metric Complex Finset
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def softFlagEmbedding (h : ℕ) : Fin 2 ↪ Fin (3+h) :=
  Function.Embedding.inl.trans (flagAxisEquiv h).toEmbedding

theorem coordinateBlockFrame_soft {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (J : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
    (v : Fin (3+h) → ℝ) (i : Fin 2) :
    coordinateFlagFrame (sampledBlockFrame a δ ha hδ J) v (softFlagEmbedding h i) =
      (δ * a) * v (softFlagEmbedding h i) := by
  let w := (reindexFlag h).symm v
  have he : v = reindexFlag h w := ((reindexFlag h).apply_symm_apply _).symm
  rw [he,coordinateFlagFrame_reindex]
  change reindexFlag h _ (flagAxisEquiv h (.inl i)) = _ * reindexFlag h w (flagAxisEquiv h (.inl i))
  simpa only [reindexFlag,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]
    using sampledBlockFrame_soft ha hδ J w i

def sampledExactObjective {h d : ℕ} (p : Fin (3+h) → ℝ) (U T : ChartFrame (3+h))
    (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)) (m : ℝ) (F : Form ((3+h)+1) (2*d))
    (v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) :=
  (m : ℂ) * centeredChart F (realSlice p + complexFrame (T.trans U) (I (packFlagProduct h v)))

theorem sampled_exact_objective_real {h d : ℕ} (p : Fin (3+h) → ℝ) (U T : ChartFrame (3+h))
    (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)) (m : ℝ) (F : Form ((3+h)+1) (2*d))
    (v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) (w : Fin (3+h) → ℝ) (hw : I (packFlagProduct h v) = realSlice w) :
    sampledExactObjective p U T I m F v =
      ((m * (affineProjectiveValue F (p + U (T w)) - spherePolyMin F.toMvPolynomial) : ℝ) : ℂ) := by
  rw [sampledExactObjective,hw,complexFrame_real]
  have he : realSlice p + realSlice ((T.trans U) w) = realSlice (p+U (T w)) := by ext i; simp [realSlice]
  rw [he,centeredChart,show projectiveValue F (realSlice (p+U (T w))) = _ from projectiveValue_ofReal F _]
  push_cast
  rfl

theorem sampled_exact_objective_slopes {h d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U T : ChartFrame (3+h)) (s : Finset (Fin (3+h))) (hs : ∀ i, softFlagEmbedding h i ∈ s)
    (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)) (m b : ℝ)
    (hT : ∀ w i, T w (softFlagEmbedding h i) = b * w (softFlagEmbedding h i))
    (G H : Form ((3+h)+1) (2*d)) (v : Fin 2 → ℝ) (u : Fin (1+h) → ℝ) :
    let j := softFlagEmbedding h
    let L (F : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd j) (projectiveTaylorBlock le_rfl p U F)
    let z := (realSlice v,realSlice u)
    let y := packFlagProduct h z
    (L G).2 = (L H).2 → (∀ i, (I y i).im = 0) →
      I y + tiltError d s p (complexFrame (T.trans U)) (I y) = y →
      sampledExactObjective p U T I m G z = sampledExactObjective p U T I m H z +
        (((m*b) * ∑ i : Fin 2, ((L G).1 i-(L H).1 i)*v i +
          m * (spherePolyMin H.toMvPolynomial - spherePolyMin G.toMvPolynomial) : ℝ) : ℂ) := by
  intro j L z y hL hreal he
  let w (i : Fin (3+h)) := (I y i).re
  let η := reindexFlag h (Sum.elim v (u ∘ hardFlagIndex h))
  have hw : I y = realSlice w := funext fun i ↦ Complex.ext rfl (hreal i)
  have hy : y = realSlice η := packFlagProduct_real v u
  have hη (i : Fin 2) : η (j i) = v i := by
    change reindexFlag h _ (flagAxisEquiv h (.inl i)) = _
    simp [reindexFlag]
  have hv := frozen_tilt_values hd p U T j s hs b hT G H w η (by rw [← hw,← hy]; exact he) hL
  change affineProjectiveValue G _ = affineProjectiveValue H _ + b * ∑ i, ((L G).1 i-(L H).1 i)*η (j i) at hv
  simp only [hη] at hv
  rw [sampled_exact_objective_real p U T I m G z w hw,sampled_exact_objective_real p U T I m H z w hw,hv]
  push_cast
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
