import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ExactSampledReal
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentValueVariation

/-! Small real values on the entire sampled soft disk follow from the
original stopped value, positivity and the sampled displacement bounds. -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem translated_parent_nonnegative {n d : ℕ} (F : Form (n+1) (2*d)) (p x : Fin n → ℝ)
    {P : StoppingInput n} (hf : P.f = translatedChart F p) (V : RealFrame n) (a δ : ℝ)
    (z : Fin n → ℂ) (hr : ∀ i, (z i).im = 0) : 0 ≤ parentChart P a δ x V z := by
  let w (i : Fin n) := (z i).re
  have he : z = realSlice w := funext fun i ↦ Complex.ext rfl (hr i)
  have hh : realSlice x + parentChartMap δ V (realSlice w) = realSlice (x + δ • V w) := by
    change realSlice x + (δ : ℂ) • complexFrame V (realSlice w) = _
    rw [complexFrame_real]
    ext1 i
    simp [realSlice,smul_eq_mul]
  rw [parentChart,he,hh,hf,translatedChart_real_value,Complex.real_smul]
  rw [← Complex.ofReal_mul,Complex.zero_le_real]
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (affineProjectiveValue_min ..)

theorem sampled_soft_value {n d : ℕ} (F : Form (n+1) (2*d)) (p x : Fin n → ℝ)
    {P : StoppingInput n} (hP : P.f = translatedChart F p) (hx : ‖x‖ < (P.L : ℝ)) (V : RealFrame n)
    {a δ A D J σ M : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (hval : (parentChart P a δ x V 0).re ≤ J*σ^4)
    (hsoft : ∀ i j, i.val < 2 → |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ A*σ^2)
    (hhard : ∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j) = if i=j then 1 else 0)
    (hf : AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4 : ℝ)))
    (hb : ∀ z ∈ closedBall 0 (1/4 : ℝ), ‖parentChart P a δ x V z‖ ≤ M)
    (o : Fin n → ℂ) (S : (Fin 2 → ℂ) →L[ℂ] (Fin n → ℂ))
    (ho : ∀ v, ‖o+S v‖ ≤ D*(σ+‖v‖)) (hH : ∀ v (i : Fin n), 2 ≤ i.val → ‖(o+S v) i‖ ≤ D*(σ+‖v‖)^2)
    (hr : ∀ v : Fin 2 → ℂ, (∀ i, (v i).im = 0) → ∀ i, ((o+S v) i).im = 0)
    (hsmall : 9*D*σ ≤ 1/8) (v : Fin 2 → ℂ) (hv : ‖v‖ ≤ 8*σ) (hvr : ∀ i, (v i).im = 0) :
    (parentChart P a δ x V (o+S v)).re ≤
      (2*J+(n : ℝ)^2*δ^2*A*(9*D)^2+(n : ℝ)*δ^2*(81*D)^2+1024*M*(9*D)^4)*σ^4 := by
  have hθ : σ + ‖v‖ ≤ 9 * σ := by linarith
  have hsize := (ho v).trans (mul_le_mul_of_nonneg_left hθ hD)
  have hsize' : ‖o+S v‖ ≤ 9*D*σ := by linarith only [hsize]
  apply positive_parent_value hx hA (by positivity) (by positivity) hM hσ hval hsoft hhard hf hb
    (le_min (hsize'.trans hsmall) hsize')
  · intro i hi
    have H := (hH v i hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hσ (norm_nonneg v)) hθ 2) hD)
    nlinarith only [H]
  · apply (Complex.nonneg_iff.mp (translated_parent_nonnegative F p x hP V a δ (-(o+S v)) ?_)).1
    intro i
    change (-((o+S v) i)).im = 0
    rw [Complex.neg_im,hr v hvr i,neg_zero]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
