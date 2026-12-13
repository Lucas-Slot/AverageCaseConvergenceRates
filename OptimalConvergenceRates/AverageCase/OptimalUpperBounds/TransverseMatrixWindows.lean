import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseOrdinateGeometry
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseGlobalMinor

/-! Uniform bounds for the matrix entries of the actual shallow Taylor
series. One positivity test at the minimizing ordinate controls the mixed
entry on the whole line. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_axis_six_bound {c : ℕ → ℕ → ℝ} {Y D B τ y : ℝ} (hY : 1 ≤ Y) (hy : |y| ≤ Y)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hweak : ∀ i ≤ 5, |c 0 i| ≤ B*τ^2) (h₆ : |c 0 6| ≤ D*τ^2) :
    |transverseAxisSix c y| ≤ (6*B+D)*τ^2*Y^6 := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_pow]
  have hc := vertex_transverse_constant_bound c hY hy (mul_nonneg hB (sq_nonneg _)) hweak
  have h := mul_le_mul h₆ (pow_le_pow_left₀ (abs_nonneg _) hy 6) (by positivity) (mul_nonneg hD (sq_nonneg _))
  have hpad := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by decide : 5 ≤ 6))
    (mul_nonneg (by positivity : 0 ≤ 6*B) (sq_nonneg τ))
  nlinarith only [hc,h,hpad]

theorem transverse_quadratic_axis_upper {c : ℕ → ℕ → ℝ} {S D w : ℝ} (hS : 1 ≤ S) (hw : |w| ≤ S)
    (hD : 0 ≤ D) (hc : ∀ i j, i+j ≤ 4 → |c i j| ≤ D) :
    transverseAxisQuadratic c w ≤ 3*D*S^2 := by
  have hS' := zero_le_one.trans hS
  have H₁ : c 2 1*w ≤ D*S := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul (hc 2 1 (by decide)) hw (abs_nonneg _) hD)
  have H₂ := mul_le_mul ((le_abs_self _).trans (hc 2 2 (by decide)))
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2) (sq_nonneg w) hD
  have H₀ := (le_abs_self _).trans (hc 2 0 (by decide))
  unfold transverseAxisQuadratic
  nlinarith only [H₀,H₁,H₂,mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hS) hD,
    mul_le_mul_of_nonneg_left (show S ≤ S^2 by rw [sq]; exact le_mul_of_one_le_right hS' hS) hD]

def transverseDerivativeCost (D W : ℝ) :=
  (1+D+3*D*(1+W)^2)+2*W*D

def transverseLinearCost (D B W : ℝ) :=
  let S := 1+W
  let G := 1+D+3*D*S^2
  let E := 9*D*S^4+D*S^5
  let V := 32768*D^2*S^7
  (6*B+D)*S^6+1+G+D+2*E+V+32*W*(D+B+1)*S^3

structure TransverseMatrixWindows (c : ℕ → ℕ → ℝ) (v D G K A τ : ℝ) : Prop where
  minimum_upper : v ≤ D
  axis : ∀ y, v ≤ transverseAxisQuadratic c y
  derivative : ∀ y, |transverseAxisDerivative c y| ≤ G*Real.sqrt (transverseAxisQuadratic c y)
  mixed : ∀ y, |vertexTransverseLinear c y| ≤ (K*(1+|y|)^4)*τ*Real.sqrt (transverseAxisQuadratic c y)
  weak : ∀ y, |transverseAxisSix c y| ≤ A*τ^2*(1+|y|)^6

theorem transverse_matrix_windows (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {D B W τ R w σ k : ℝ} (hD : 1 ≤ D) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hR : 1 ≤ R) (hwR : |w| ≤ R) (hwW : |w| ≤ W) (hkW : |k| ≤ W)
    (hSL : (1+W)/(P.L : ℝ) ≤ 1/8) (hrad : 1/(P.L : ℝ)^2 ≤ D*τ^2) (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hb : VertexShallowTransverseRows (vertexJetCoeff p) D B τ) :
    let c := vertexJetCoeff p
    let v := vertexTransverseMinimum c R
    2*c 2 2*w= -(c 2 1) → c 2 2=σ^2 → 2*σ*k=1 → τ ≤ v →
      TransverseMatrixWindows c v D (transverseDerivativeCost D W) (transverseLinearCost D B W) (6*B+D) τ := by
  intro c v hw hσ hk hv
  let S := 1+W
  let M := 3*D*S^2
  let G := 1+D+M
  let E := 9*D*S^4+D*S^5
  let V := 32768*D^2*S^7
  let K := (6*B+D)*S^6+1+G+D+2*E+V
  let A := D+B+1
  let b := transverseAxisDerivative c w
  let q := transverseAxisQuadratic c w
  have hd := zero_lt_one.trans_le hD
  have hR₀ := zero_le_one.trans hR
  have hS : 1 ≤ S := le_add_of_nonneg_right hW
  have hs := zero_lt_one.trans_le hS
  have hwS : |w| ≤ S := hwW.trans (le_add_of_nonneg_left zero_le_one)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hpt (x : ℝ) (hx : |x| ≤ 1) : v ≤ q+b*x+c 4 0*x^2 := by
    refine (transverse_minimum_pointwise c hR₀ (hx.trans hR) hwR).trans_eq ?_
    dsimp only [q,b,vertexTransverseQuadratic,transverseAxisQuadratic,transverseAxisDerivative]; ring
  have hvq : v ≤ q := by simpa using hpt 0 (by norm_num)
  have hq := (hτ.trans_le hv).trans_le hvq
  have hqM := transverse_quadratic_axis_upper hS hwS hd.le hb.lower_rows
  have ha := hb.lower_rows 4 0 (by decide)
  have hder : |b| ≤ G*Real.sqrt q := transverse_quadratic_derivative hq hqM hd.le ((le_abs_self _).trans ha)
    (fun x hx ↦ (hτ.trans_le hv).le.trans (hpt x hx))
  have h₆ := (transverse_sextic_coefficient P hp (by decide : 0+6=6)).trans htail
  have hC := (le_abs_self _).trans (transverse_axis_six_bound hS hwS hd.le hB hb.weak h₆)
  have hlin : |vertexTransverseLinear c w| ≤ K*τ*Real.sqrt q := by
    have hcW : transverseAxisSix c w ≤ ((6*B+D)*S^6)*τ^2 := hC.trans_eq (by ring)
    apply transverse_matrix_linear_bound hτ hτ₁ (hv.trans hvq) hd.le hE hV hG hcW ha hder
    intro x hx
    have H := transverse_matrix_envelope P hp hS hSL hD hτ hτ₁ hrad htail hb.fifth_row hx hwS
    change 0 ≤ transverseAxisSix c w+x*vertexTransverseLinear c w+x^2*(q+b*x+c 4 0*x^2)+
      9*D*τ*S^4*x^2+D*τ^2*S^5*|x|+32768*D^2*S^7*τ^3 at H
    dsimp only [E,V]
    nlinarith only [H,show 0 ≤ D*S^5*τ*x^2 by positivity,
      show 0 ≤ 9*D*S^4*τ^2*|x| by positivity]
  have h₅ (i j : ℕ) (h : i+j=5) : |c i j| ≤ A*τ := (hb.fifth_row _ _ h).trans
    (mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith only [hB]) hτ.le)
  have hglob (y : ℝ) := transverse_global_slopes hw hσ hk hq.le hd.le hG hK hA hτ.le
    (hb.lower_rows 3 1 (by decide)) hder hlin h₅ hb.slope y
  have hvD := transverse_minimum_pointwise c hR₀ (x := 0) (y := 0) (by simpa using hR₀) (by simpa using hR₀)
  refine ⟨?_,fun y ↦ hvq.trans (transverse_ordinate_growth hw hσ hk hq.le y).1,?_,?_,?_⟩
  · have H : v ≤ c 2 0 := by simpa [vertexTransverseQuadratic] using hvD
    exact H.trans ((le_abs_self _).trans (hb.lower_rows 2 0 (by decide)))
  · intro y
    apply (hglob y).1.trans
    change (G+2*|k| *D)*_ ≤ (G+2*W*D)*_
    gcongr
  · intro y
    apply (hglob y).2.trans
    change ((K+32*|k| *A*(1+|w|)^3)*(1+|y|)^4)*τ*_ ≤ ((K+32*W*A*S^3)*(1+|y|)^4)*τ*_
    have hSW : 1+|w| ≤ S := add_le_add le_rfl hwW
    gcongr
  · intro y
    exact transverse_axis_six_bound (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left zero_le_one)
      hd.le hB hb.weak h₆

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
