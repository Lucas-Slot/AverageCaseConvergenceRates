import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalTiltProbability

/-! Conversion from physical additive slopes on a stationary section
to the slope coordinates of the planar growth estimate. Reflection of
the disk accounts for the sign of the linear objective. -/

noncomputable section
open Set Metric Complex Finset
open scoped RealInnerProductSpace
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stationary_slope_units {r α D : ℝ} (hr : 0 < r) (hα : 0 < α)
    (b : (Fin 2 → ℂ) → ℂ) (v₀ : TiltPlane)
    (hb : ContinuousOn (fun u : Fin 2 → ℝ ↦ (b (realSlice (-(r • u)))).re) (closedBall 0 D)) :
    let ρ := r^3/α
    ∃ P : TiltPlane → ℝ, ContinuousOn P (tiltSamplingDisk D) ∧
      ∀ (v : TiltPlane) (t : ℝ) (g : (Fin 2 → ℂ) → ℂ),
        (∀ u : Fin 2 → ℝ, ‖u‖ ≤ D →
          (g (realSlice (-(r • u)))).re = (b (realSlice (-(r • u)))).re +
            α * ∑ i : Fin 2, (v i-v₀ i)*(-(r*u i)) + t) →
        let a := ρ⁻¹ • v
        v = ρ • a ∧ ∀ u : Fin 2 → ℝ, ‖u‖ ≤ D →
          (normalizedResidual (fun z ↦ g (-z)) r (realSlice u)).re =
            tiltedObjective P a (WithLp.toLp 2 u) + t/r^4 := by
  intro ρ
  let P (y : TiltPlane) := (b (realSlice (-(r • y.ofLp)))).re / r^4 +
    ρ⁻¹ * inner ℝ v₀ y
  have hρ : 0 < ρ := div_pos (pow_pos hr _) hα
  have hbase : ContinuousOn (fun y : TiltPlane ↦ (b (realSlice (-(r • y.ofLp)))).re) (tiltSamplingDisk D) := by
    apply hb.comp (PiLp.continuous_ofLp ..).continuousOn
    rintro y ⟨u,hu,rfl⟩
    exact hu
  refine ⟨P,(hbase.div_const _).add ((continuous_const.mul (continuous_const.inner continuous_id)).continuousOn),?_⟩
  intro v t g hg a
  refine ⟨(by simp [a,smul_smul,hρ.ne']), ?_⟩
  intro u hu
  have he : -(realSlice (r • u)) = realSlice (-(r • u)) := by ext i; simp [realSlice]
  have hinner (w : TiltPlane) : inner ℝ w (WithLp.toLp 2 u) = ∑ i, w i * u i := by
    simp [PiLp.inner_apply,Real.inner_apply,mul_comm]
  rw [normalizedResidual_real,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change (r ^ 4)⁻¹ * (g (-(realSlice (r • u)))).re = _
  rw [he,hg u hu]
  simp only [tiltedObjective,P,a,real_inner_smul_left]
  simp only [hinner,WithLp.ofLp_toLp]
  have hsum : ∑ i : Fin 2, (v i-v₀ i)*(-(r*u i)) =
      -r * ((∑ i, v i*u i) - ∑ i, v₀ i*u i) := by
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hsum]
  dsimp only [ρ]
  field_simp <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
