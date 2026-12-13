import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticParentHarmonicWindows

/-! The two-line jet restrictions give the initial four-harmonic bounds on a
positive radial bin. The chord comparison radius may be a fixed multiple of its conic radius. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_two_line_scaled_modes {R A W τ : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hτ : 0 ≤ τ) (hsmall : W*τ*A^2 ≤ 1/2) {v l H c k : ℂ}
    (hu : |Complex.normSq v-R^2| ≤ W*τ*(A*R)^2)
    (hl : ‖l‖ ≤ W*τ*(A*R)^3) (hH : ‖H‖ ≤ W*τ*(A*R)^2)
    (hc : ‖c‖*‖v‖ ≤ W*τ*(A*R)^2) (hk : ‖k‖ ≤ W*τ) :
    let B := W*(1+A^3+2*A^2)
    R/2 ≤ ‖v‖ ∧ ‖ellipticScaledModes R (ellipticTaylorHarmonics l H c k)‖ ≤ τ*R^4*B := by
  intro B
  have hv : R/2 ≤ ‖v‖ := by
    have H := (abs_le.mp hu).1
    rw [Complex.normSq_eq_norm_sq] at H
    by_contra! h
    nlinarith only [H,mul_le_mul_of_nonneg_right hsmall (sq_nonneg R),
      pow_lt_pow_left₀ h (norm_nonneg v) (by decide : 2 ≠ 0),sq_pos_of_pos hR]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hc' : ‖c‖ ≤ (2*W*A^2)*τ*R := by
    apply le_of_mul_le_mul_right (a := R) _ hR
    nlinarith only [mul_le_mul_of_nonneg_left hv (norm_nonneg c),hc]
  have hWl : W*A^3 ≤ B := by dsimp only [B]; nlinarith only [hW,mul_nonneg hW (sq_nonneg A)]
  have hWh : W*A^2 ≤ B := by dsimp only [B]; nlinarith only [hW,mul_nonneg hW (sq_nonneg A),mul_nonneg hW (pow_nonneg hA 3)]
  have hWc : 2*W*A^2 ≤ B := by dsimp only [B]; nlinarith only [hW,mul_nonneg hW (pow_nonneg hA 3)]
  have hWk : W ≤ B := by dsimp only [B]; nlinarith only [mul_nonneg hW (sq_nonneg A),mul_nonneg hW (pow_nonneg hA 3)]
  have h₀ : ‖l‖ ≤ B*τ*R^3 := by
    nlinarith only [hl,mul_le_mul_of_nonneg_right hWl (mul_nonneg hτ (pow_nonneg hR.le 3))]
  have h₁ : ‖H‖ ≤ B*τ*R^2 := by
    nlinarith only [hH,mul_le_mul_of_nonneg_right hWh (mul_nonneg hτ (sq_nonneg R))]
  have h₂ : ‖c‖ ≤ B*τ*R := by nlinarith only [hc',mul_le_mul_of_nonneg_right hWc (mul_nonneg hτ hR.le)]
  have h₃ := hk.trans (mul_le_mul_of_nonneg_right hWk hτ)
  have hcj (j : Fin 4) : ‖ellipticTaylorHarmonics l H c k j‖ ≤ B*τ*R^(3-j.val) := by
    fin_cases j <;> norm_num [ellipticTaylorHarmonics,norm_div] <;>
      linarith only [h₀,h₁,h₂,h₃,norm_nonneg l,norm_nonneg H,norm_nonneg c,norm_nonneg k]
  refine ⟨hv,(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_⟩
  simp only [ellipticScaledModes,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR.le]
  have he : R^(j.val+1)*R^(3-j.val)=R^4 := by rw [←pow_add]; congr 1; omega
  calc _ ≤ R^(j.val+1)*(B*τ*R^(3-j.val)) := mul_le_mul_of_nonneg_left (hcj j) (pow_nonneg hR.le _)
       _ = τ*R^4*B := by linear_combination B*τ*he

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
