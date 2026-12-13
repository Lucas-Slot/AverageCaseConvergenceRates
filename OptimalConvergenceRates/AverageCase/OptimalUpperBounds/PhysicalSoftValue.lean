import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SoftDiskInverse
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalTerminalSurface

/-! A uniform fourth-order bound for the actual sampled projective objective
on the real soft coordinate disk with hard coordinates zero. -/

noncomputable section
open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def sampledValueBound (n : ℕ) (δ A D J M : ℝ) :=
  (2/δ^2)*(2*J+(n : ℝ)^2*δ^2*A*(9*D)^2+(n : ℝ)*δ^2*(81*D)^2+1024*M*(9*D)^4)

theorem physical_soft_value {h d : ℕ} (F : Form ((3+h)+1) (2*d)) (p x : Fin (3+h) → ℝ)
    {P : StoppingInput (3+h)} (hP : P.f = translatedChart F p) (hx : ‖x‖ < (P.L : ℝ)) (V : RealFrame (3+h))
    {a δ A D H J σ M : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (hval : |(a^4)⁻¹*realChartValue P.f x| ≤ J*σ^4)
    (hsoft : ∀ i j, i.val < 2 → |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ A*σ^2)
    (hhard : ∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j) = if i=j then 1 else 0)
    (hf : AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4 : ℝ)))
    (hb : ∀ z ∈ closedBall 0 (1/4 : ℝ), ‖parentChart P a δ x V z‖ ≤ M)
    (u : PhysicalFlagSample h) (d' : Fin (3+h) → ℝ) (K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (B : (HardFlagAxis h → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (hsmall : 9*D*σ ≤ 1/8) :
    let S := rectangularFrame (fun i j ↦ a * reindexFlag h (K (Pi.single (.inl j) 1)) i / d' i)
    let o := realSlice (fun i ↦ reindexFlag h (u none) i / d' i / δ)
    SampledFlagGeometry u a σ A D H d' o K N B →
    ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 8*σ →
      (((2/δ^2 : ℝ) : ℂ) * parentChart P a δ x V
        (o + S (realSlice v) + castCoordinates (flagProductSize h).symm
          (hardGraphEmbedding (sampledHardGraph B) 0))).re ≤ sampledValueBound (3+h) δ A D J M*σ^4 := by
  intro S o geom v hv
  obtain ⟨_,_,_,_,_,_,_,ho,hH,_⟩ := geom
  have hh : (parentChart P a δ x V 0).re ≤ J*σ^4 := by
    rw [parentChart, map_zero, add_zero, Complex.smul_re]
    exact (le_abs_self _).trans hval
  have h := sampled_soft_value F p x hP hx V hA hD hM hσ hh hsoft hhard hf hb o S ho hH
    (by
      intro w hw i
      simp [o, S, rectangularFrame_apply, realSlice, Complex.mul_im, hw])
    hsmall (realSlice v) ((norm_realSlice_le v).trans hv) (fun _ ↦ rfl)
  rw [map_zero, map_zero, add_zero, ← Complex.real_smul, Complex.smul_re]
  simpa only [smul_eq_mul, sampledValueBound, mul_assoc] using
    mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2/δ^2 by positivity)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
