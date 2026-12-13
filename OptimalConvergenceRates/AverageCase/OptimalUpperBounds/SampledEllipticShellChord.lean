import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellCluster

/-! # The angular coefficients of the signed elliptic chord -/

noncomputable section

open Complex
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- At the signed chord parameter `-2 Re(v conj e)`, the cubic contribution
to the angular minimum has just a second and a fourth harmonic. -/
theorem elliptic_signed_chord_cubic (c v e : ℂ) (he : ‖e‖ = 1) :
    3 * (c*v*e^2).re - 2 * (v*conj e).re * (c*e^3).re =
      (2*c*v*e^2 - c*conj v*e^4).re := by
  have he' : e * conj e = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; norm_num
  have h : (2 * ((v*conj e).re : ℂ)) * (c*e^3) =
      c*v*e^2 + c*conj v*e^4 := by
    have hv := Complex.add_conj (v*conj e)
    push_cast at hv
    rw [← hv]
    simp only [map_mul, starRingEnd_self_apply]
    linear_combination c*v*e^2 * he'
  have hr := congrArg Complex.re h
  simp [Complex.mul_re] at hr ⊢
  linarith

/-- The window on the fourth angular coefficient controls the cubic times the
radius. The window on the second then controls the traceless quadratic. -/
theorem elliptic_signed_chord_windows {c v H : ℂ} {W : ℝ}
    (h₂ : ‖H + 2*c*v‖ ≤ W) (h₄ : ‖-c*conj v‖ ≤ W) :
    ‖c‖*‖v‖ ≤ W ∧ ‖H‖ ≤ 3*W := by
  have hc : ‖c‖*‖v‖ ≤ W := by simpa using h₄
  have h : ‖H‖ ≤ ‖H+2*c*v‖ + ‖2*c*v‖ := by
    simpa using norm_sub_le (H+2*c*v) (2*c*v)
  have he : ‖2*c*v‖ = 2*(‖c‖*‖v‖) := by simp [mul_assoc]
  rw [he] at h
  exact ⟨hc,by linarith⟩


/-- The trace cubic has a direction-independent signed chord contribution at
the radial chord minimizer, even if the two trace slots do not vanish. -/
theorem elliptic_trace_chord (L : ℂ →ₗ[ℝ] ℝ) (v e : ℂ) (he : ‖e‖ = 1) (q : ℝ) :
    let b := (v*conj e).re
    L (v+q • e)*Complex.normSq (v+q • e)-L v*Complex.normSq v-
      q*(L e*Complex.normSq v+2*b*L v) = q^2*(L v+(2*b+q)*L e) := by
  intro b
  have he' : e.re*e.re+e.im*e.im = 1 := by
    simpa [Complex.normSq_apply,he] using Complex.normSq_eq_norm_sq e
  have hn : Complex.normSq (v+q • e) = Complex.normSq v+2*q*b+q^2 := by
    simp [Complex.normSq_apply,b,Complex.mul_re,smul_eq_mul]
    linear_combination q^2*he'
  rw [hn,map_add,map_smul]
  simp only [smul_eq_mul]
  ring

theorem elliptic_trace_radial_chord (L : ℂ →ₗ[ℝ] ℝ) (v e : ℂ) (he : ‖e‖ = 1) :
    let b := (v*conj e).re
    let q := -2*b
    L (v+q • e)*Complex.normSq (v+q • e)-L v*Complex.normSq v-
      q*(L e*Complex.normSq v+2*b*L v) = q^2*L v := by
  intro b q
  rw [elliptic_trace_chord L v e he q]
  dsimp only [b,q]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
