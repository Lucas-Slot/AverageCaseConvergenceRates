import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseAffineColumn
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.IntervalMatrixFactors

/-! The true Taylor matrix has a bounded Gram factorization above the
positive Hessian threshold. The weak column has order the analytic ratio
on the complex target independently of the size of the chosen margin. -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_physical_line_gram (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {D B τ v G K A J : ℝ} (hD : 1 ≤ D) (hG : 0 ≤ G)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hJ : 0 ≤ J) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hτv : τ ≤ v)
    (hDτ : 64*D^2*τ ≤ 1) (hK₀ : K^2*τ ≤ v) (hmargin : 2*(J*τ) ≤ v)
    (hrad : 1/(P.L : ℝ)^2 ≤ D*τ^2) (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hb : VertexShallowTransverseRows (vertexJetCoeff p) D B τ)
    (hwin : TransverseMatrixWindows (vertexJetCoeff p) v D G K A τ) :
    let H := transverseGlobalMinorCost D K D G J (32768*D^2) A
    Nonempty (TransverseLineGram (vertexJetCoeff p) (H*τ^3/v) (J*τ)) :=
  transverse_line_gram (fun y ↦ by linarith only [hmargin,hwin.axis y,hτv,hτ])
    (transverse_physical_minor P hp hD hG hK hA hJ hτ hτ₁ hτv hDτ hK₀ hmargin hrad htail hb hwin)

def transverseWeakAmplitude (A r : ℝ) := (64*A+257)*(1+2*r)^8

theorem TransverseLineGram.weak_bound {c : ℕ → ℕ → ℝ} {ρ margin A τ r : ℝ} (g : TransverseLineGram c ρ margin)
    (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hρ : ρ ≤ τ^2)
    (hC : ∀ y, |transverseAxisSix c y| ≤ A*τ^2*(1+|y|)^6)
    (i : Fin g.rows) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖intervalPolyValue (g.weak i) z‖ ≤ transverseWeakAmplitude A r*τ := by
  let S := 64*A+257
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have H (y : ℝ) (hy : |y| ≤ 1) : |(g.weak i).eval y| ≤ S*τ := by
    have H₀ := (single_le_sum (s := univ) (f := fun i ↦ ((g.weak i).eval y)^2)
      (fun i _ ↦ sq_nonneg _) (mem_univ i)).trans (g.weak_norm y).le
    have h₁ : 1+|y| ≤ 2 := by linarith only [hy]
    have h₂ : 1+y^2 ≤ 2 := by have H := pow_le_pow_left₀ (abs_nonneg _) hy 2; rw [sq_abs,one_pow] at H; linarith
    have hC' := (le_abs_self _).trans ((hC y).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₁ 6) (mul_nonneg hA (sq_nonneg τ)))))
    have hρ' := mul_le_mul hρ (pow_le_pow_left₀ (by positivity) h₂ 8) (by positivity) (sq_nonneg τ)
    have hSS : 64*A+256 ≤ S^2 := by
      dsimp only [S]; nlinarith only [sq_nonneg A,hA]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hS hτ)).mp
    rw [sq_abs,mul_pow]
    nlinarith only [H₀,hC',hρ',mul_le_mul_of_nonneg_right hSS (sq_nonneg τ)]
  have he := scalar_interval_growth (natDegree_map_le.trans (g.weak_degree i))
    (P := (g.weak i).map Complex.ofRealHom) (M := S*τ)
    (fun t ht ↦ by
      change ‖intervalPolyValue (g.weak i) (t : ℂ)‖ ≤ _
      rw [intervalPolyValue_real,norm_real,Real.norm_eq_abs]
      exact H t ht) z
  change _ ≤ (S*(1+2*r)^8)*τ
  apply he.trans
  calc S*τ*(1+2*‖z‖)^8 ≤ S*τ*(1+2*r)^8 := by gcongr
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
