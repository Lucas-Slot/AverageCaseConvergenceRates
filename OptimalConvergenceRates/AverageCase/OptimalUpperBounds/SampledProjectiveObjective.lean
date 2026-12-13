import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProductTiltCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledFlagGeometry
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartTaylorCoordinates

/-! Identification of the normalized sampled parent objective with the
original homogeneous form evaluated in the fixed projective Taylor frame. -/

noncomputable section
open Set Metric Complex
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem translatedChart_real_value {n d : ℕ} (G : Form (n+1) (2*d)) (p z : Fin n → ℝ) :
    translatedChart G p (realSlice z) =
      ((affineProjectiveValue G (p+z) - spherePolyMin G.toMvPolynomial : ℝ) : ℂ) := by
  have he : (fun i ↦ (p i : ℂ) + realSlice z i) = realSlice (p+z) := by ext i; simp [realSlice]
  rw [translatedChart,he,centeredChart,Complex.ofReal_sub]
  exact congrArg (fun v : ℂ ↦ v - ((spherePolyMin G.toMvPolynomial : ℝ) : ℂ)) (projectiveValue_ofReal G (p+z))

theorem packFlagProduct_real {h : ℕ} (v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :
    packFlagProduct h (realSlice v,realSlice w) =
      realSlice (reindexFlag h (Sum.elim v (w ∘ hardFlagIndex h))) := by
  ext1 i
  obtain ⟨j,rfl⟩ := (flagAxisEquiv h).surjective i
  cases j with
  | inl j => rw [(packFlagProduct_axes ..).1]; simp [realSlice,reindexFlag]
  | inr j => rw [(packFlagProduct_axes ..).2]; simp [realSlice,reindexFlag]

theorem sampled_projective_objective {h d : ℕ} (G : Form ((3+h)+1) (2*d))
    (p x : Fin (3+h) → ℝ) (P : StoppingInput (3+h)) (hf : P.f = translatedChart G p)
    (W V : RealFrame (3+h)) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (u : PhysicalFlagSample h) (K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
    (hK : ∀ j, K (Pi.single j 1) = (1/2 : ℝ) • Pi.single j 1 + u (some j))
    (J : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
    (B : (HardFlagAxis h → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (D : Fin (3+h) → ℝ) (hD : ∀ i, 0 < D i) (hs : ∀ j, D (flagAxisEquiv h (.inl j)) = a)
    (hcol : ∀ i, frameColumn V i = D i • frameColumn W i)
    (hH : ∀ w i, (sampledHardMatrix u).mulVec (J w) (.inr i) = D (flagAxisEquiv h (.inr i))*w i)
    (hS : ∀ w i, (sampledHardMatrix u).mulVec (J w) (.inl i) = a*B w i)
    (v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :
    let S := rectangularFrame (fun i j ↦ a * reindexFlag h (K (Pi.single (.inl j) 1)) i / D i)
    let o := realSlice (fun i ↦ reindexFlag h (u none) i / D i / δ)
    let y := p + (x + W (reindexFlag h (u none)))
    let U := (coordinateFlagFrame K).trans W
    let T := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' J)
    let m := 2 / (δ^2 * a^4)
    ((2/δ^2 : ℝ) : ℂ) * parentChart P a δ x V
      (o + S (realSlice v) + castCoordinates (flagProductSize h).symm
        (hardGraphEmbedding (sampledHardGraph B) (realSlice w))) =
      ((m * (affineProjectiveValue G (y + U (T (reindexFlag h (Sum.elim v (w ∘ hardFlagIndex h))))) -
        spherePolyMin G.toMvPolynomial) : ℝ) : ℂ) := by
  intro S o y U T m
  let z := Sum.elim v (w ∘ hardFlagIndex h)
  let Y := realSlice (reindexFlag h (Sum.elim (B (w ∘ hardFlagIndex h)) (w ∘ hardFlagIndex h)))
  have he : castCoordinates (flagProductSize h) Y = hardGraphEmbedding (sampledHardGraph B) (realSlice w) := by
    simpa [Y,Function.comp_def] using sampled_product_real B (w ∘ hardFlagIndex h)
  have he' : castCoordinates (flagProductSize h).symm (hardGraphEmbedding (sampledHardGraph B) (realSlice w)) = Y := by
    rw [← he]
    ext1 i
    simp [castCoordinates_apply]
  have hdisp := sampled_parent_displacement ha hδ u K hK J B D hD hs hH hS z
  change o + S (realSlice v) + Y = _ at hdisp
  rw [he',sampled_parent_value P x W V hδ D hD hcol u K _ z _ hdisp,hf,translatedChart_real_value]
  change ((2/δ^2 : ℝ) : ℂ) * (((a^4)⁻¹ : ℝ) •
    ((affineProjectiveValue G (p + ((x + W (reindexFlag h (u none))) + U (T (reindexFlag h z)))) -
      spherePolyMin G.toMvPolynomial : ℝ) : ℂ)) = _
  rw [← add_assoc,Complex.real_smul]
  dsimp only [m,y,z]
  push_cast
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
