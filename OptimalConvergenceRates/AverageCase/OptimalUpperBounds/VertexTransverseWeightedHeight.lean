import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePositiveHeight

/-! A single height majorant valid on the entire unused Hessian fiber.
Its center is the true cubic and quartic offset on one fixed square.
The same majorant holds on the original sampled disk after centering. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseWeightCost (D κ r B : ℝ) :=
  let T := transverseWorkingRadius D κ r
  (max 1 (max (vertexTransverseFloorCost T D B) (max (transversePositiveCost D κ r B) (transverseHeightCost D κ r B))))^2

theorem transverse_weight_cost_polynomial {ι : Type*} {N : ι → ℕ} {B : ι → ℝ} (D κ r : ℝ)
    (hB : CutoffPolynomialBound N B) : CutoffPolynomialBound N (fun i ↦ transverseWeightCost D κ r (B i)) := by
  dsimp only [transverseWeightCost,vertexTransverseFloorCost]
  repeat' first | assumption | apply CutoffPolynomialBound.const | apply CutoffPolynomialBound.max |
    apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.pow |
    apply transverse_positive_cost_polynomial | apply transverse_height_cost_polynomial

theorem transverse_weighted_height (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {D B τ r κ : ℝ} (hD : 1 ≤ D) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hr : 0 ≤ r) (hτ : 0 < τ) (hε : τ ≤ transversePositiveLimit D κ r)
    (hrad : 1/(P.L : ℝ)^2 ≤ D*τ^2) (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hb : VertexShallowTransverseRows (vertexJetCoeff p) D B τ)
    (hcurv : κ ≤ 2*vertexJetCoeff p 2 2-4*vertexJetCoeff p 0 4) :
    let T := transverseWorkingRadius D κ r
    let v := vertexTransverseMinimum (vertexJetCoeff p) T
    let Y := transverseWeightCost D κ r B
    chartCertificate P.f r (Y*τ^3/max τ |v|) Y 15 := by
  intro T v Y
  let F := vertexTransverseFloorCost T D B
  let H := transversePositiveCost D κ r B
  let K := transverseHeightCost D κ r B
  let Z : ℝ := max 1 (max F (max H K))
  have hZ : 1 ≤ Z := le_max_left ..
  have hZ₀ := zero_lt_one.trans_le hZ
  have hFY : F ≤ Z := (le_max_left ..).trans (le_max_right ..)
  have hHY : H ≤ Z := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hKY : K ≤ Z := ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hZY : Z ≤ Y := by change Z ≤ Z^2; rw [sq]; exact le_mul_of_one_le_right hZ₀.le hZ
  have hZτ := le_mul_of_one_le_left hτ.le hZ
  have hε' := hε.trans (min_le_left .. : transversePositiveLimit D κ r ≤ transverseRatioLimit D κ r)
  obtain ⟨hS,_,hST,_,_,_,_,hsmall⟩ := transverse_height_domain hD hκ hr
  have hT : 0 ≤ T := zero_le_one.trans (hS.trans hST)
  by_cases hv : Z*τ ≤ v
  · have hh := transverse_positive_height P hp hD hB hκ hr hτ hε hrad htail hb hcurv
      ((mul_le_mul_of_nonneg_right hHY hτ.le).trans hv)
    rw [abs_of_pos (hτ.trans_le (hZτ.trans hv)),max_eq_right (hZτ.trans hv)]
    exact hh.weaken_bounds (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hHY.trans hZY)
      (by positivity : 0 ≤ τ^3)) (hτ.trans_le (hZτ.trans hv)).le) (hHY.trans hZY) le_rfl
  · have hτ₁ := (hsmall P.radius_pos hτ hε' hrad).1
    have hfloor := vertex_transverse_minimum_floor P hp hT (zero_le_one.trans hD) hB hτ hτ₁ hrad htail hb.weak
      (fun i hi ↦ hb.fifth_row _ _ (by omega)) hb.lower_rows
    change -F*τ ≤ v at hfloor
    have hab : |v| ≤ Z*τ := abs_le.mpr ⟨by linarith only [hfloor,mul_le_mul_of_nonneg_right hFY hτ.le],le_of_not_ge hv⟩
    have hm := max_le hZτ hab
    have hcert := transverse_height_uniform P hp hD hB hκ hr hτ hε' hrad htail hb hcurv
    refine hcert.weaken_bounds ((le_div_iff₀ (hτ.trans_le (le_max_left ..))).mpr ?_) (hKY.trans hZY) (by decide)
    change K*τ^2*max τ |v| ≤ Z^2*τ^3
    calc _ ≤ (Z*τ^2)*(Z*τ) := mul_le_mul (mul_le_mul_of_nonneg_right hKY (sq_nonneg _)) hm
          (hτ.trans_le (le_max_left ..)).le (by positivity)
         _ = _ := by ring

theorem vertex_shallow_transverse_weighted (P : TaylorParent 2) {x : Fin 2 → ℝ} {D B τ κ R X : ℝ}
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hκ : 0 < κ) (hR : 0 ≤ R) (hX : 0 ≤ X) (hx : ‖x‖ ≤ X)
    (hcenter : 2*‖x‖ ≤ (P.L : ℝ)) (hτ : 0 < τ)
    (hε : τ ≤ transversePositiveLimit (2*8^6*D) κ (2*(R+X)))
    (hr : 1/(P.L : ℝ)^2 ≤ D*τ^2) (ht : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hd : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (realChartValue P.f) x‖ ≤ D)
    (h₅ : ‖iteratedFDeriv ℝ 5 (realChartValue P.f) x‖ ≤ D*τ)
    (w : VertexWellDirection (realChartValue P.f) x κ) (ha : |w.depth| ≤ B*τ^2)
    (hm : vertexLineJetMass w.coeff ≤ B*τ^2) :
    let E := 2*8^6*D
    let r := 2*(R+X)
    let T := transverseWorkingRadius E κ r
    let v := vertexTransverseMinimum w.coeff T
    let Y := transverseWeightCost E κ r B
    chartCertificate P.f R (Y*τ^3/max τ |v|) Y 15 := by
  intro E r T v Y
  obtain ⟨V,u,hV,hu,hu',hVL,hVK,_,hb,hc⟩ := vertex_shallow_transverse_parent P hD hB hτ hκ hcenter hr ht hd h₅ w ha hm
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hcrit := vertex_well_critical_axis P (by linarith only [hcenter,hL] : ‖x‖ < (P.L : ℝ))
    w.e w.s hκ.le w.mixed_cubic w.stationary w.curvature
  have h₄ : w.coeff 0 4=w.depth := hcrit.depth
  rw [← h₄] at hc
  have hE : 1 ≤ E := by dsimp only [E]; norm_num <;> linarith only [hD]
  have hr₀ : 0 ≤ r := by dsimp only [r]; positivity
  have h := transverse_weighted_height V hu hE hB hκ hr₀ hτ hε hVL hVK
  rw [hu'] at h
  have H := h hb hc
  rw [hV] at H
  apply vertex_tilted_coverage x w.e w.unit w.s zero_lt_one hr₀
    (by change 2*(R+‖x‖) ≤ 1*(2*(R+X)); linarith only [hx])
  simpa only [vertexTiltedNormal,vertexTiltedWeak,one_smul,VertexWellDirection.axis,vertexWellNormal,vertexWellAxis] using H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
