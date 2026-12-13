import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePreparedHeight
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseHeightDomain

/-! The squared-ratio height certificate at a shallow real well, on the
original disk. Its height and factor amplitude have polynomial dependence
on the longitudinal Taylor window. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseHeightCost (D κ r B : ℝ) :=
  let T := transverseWorkingRadius D κ r
  let W := transverseShearBound D κ
  let A := D+B+1
  let J := 16*W*A*T^3
  let L := 6*B*T^5+8192*D*T^6
  let E := 1+L+J^2
  max (L+2*E) (max ((2*W*T^2+J)^2) (max (15*A*T^5+L) (3*E)))

theorem transverse_height_cost_polynomial {ι : Type*} {N : ι → ℕ} {B : ι → ℝ} (D κ r : ℝ)
    (hB : CutoffPolynomialBound N B) : CutoffPolynomialBound N (fun i ↦ transverseHeightCost D κ r (B i)) := by
  dsimp only [transverseHeightCost]
  repeat' first | assumption | apply CutoffPolynomialBound.const | apply CutoffPolynomialBound.max |
    apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.pow

theorem transverse_height_uniform (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {D B τ r κ : ℝ} (hD : 1 ≤ D) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hr : 0 ≤ r) (hτ : 0 < τ) (hε : τ ≤ transverseRatioLimit D κ r)
    (hradius : 1/(P.L : ℝ)^2 ≤ D*τ^2) (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hb : VertexShallowTransverseRows (vertexJetCoeff p) D B τ)
    (hcurv : κ ≤ 2*vertexJetCoeff p 2 2-4*vertexJetCoeff p 0 4) :
    chartCertificate P.f r (transverseHeightCost D κ r B*τ^2) (transverseHeightCost D κ r B) 4 := by
  let S := transverseAxisRadius D κ
  let W := transverseShearBound D κ
  let T := transverseWorkingRadius D κ r
  let A := D+B+1
  let J := 16*W*A*T^3
  let L := 6*B*T^5+8192*D*T^6
  let E := 1+L+J^2
  let C := transverseHeightCost D κ r B
  obtain ⟨hS,hW,hST,hrT,hcover,hSκ,_,hsmall⟩ := transverse_height_domain hD hκ hr
  obtain ⟨hτ₁,hTL,hSτ⟩ := hsmall P.radius_pos hτ hε hradius
  have hd := zero_lt_one.trans_le hD
  have hT : 1 ≤ T := hS.trans hST
  have ht := zero_lt_one.trans_le hT
  have hw := zero_lt_one.trans_le hW
  have hSL := (div_le_div_of_nonneg_right hST P.radius_pos.le).trans hTL
  have hc := transverse_positive_curvature P hp hd.le hS hSL htail hSκ hSτ
    ((le_abs_self _).trans (hb.lower_rows 0 0 (by decide)))
    ((le_abs_self _).trans (hb.lower_rows 0 2 (by decide))) hcurv
  obtain ⟨α,β,σ,k,hα,hβ,hσ,hk,hαW,hβW,hσW,hkW⟩ := transverse_shear_parameters hD hκ hb.lower_rows hc
  have hg : |α| *(r+1)+|β| ≤ T := (add_le_add (mul_le_mul_of_nonneg_right hαW (by positivity)) hβW).trans hcover
  have H := transverse_prepared_height P hp (by positivity : 0 < r+1) (by linarith : r < r+1) hrT hT hTL
    hd.le hB hτ hτ₁ htail hb hα hβ hσ hk hg
  let J' := 16*|k| *A*T^3
  let E' := 1+L+J'^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hJ' : 0 ≤ J' := by dsimp only [J']; positivity
  have hJJ : J' ≤ J := by dsimp only [J',J]; gcongr
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hE' : 0 ≤ E' := by dsimp only [E']; positivity
  have hEE : E' ≤ E := add_le_add le_rfl (pow_le_pow_left₀ hJ' hJJ 2)
  have hτ₂ : τ^2 ≤ 1 := pow_le_one₀ hτ.le hτ₁
  have hδ : E'*τ^2 ≤ E := (mul_le_of_le_one_right hE' hτ₂).trans hEE
  have hB₀ : max ((2*W*T^2+J)^2) (max (15*A*T^5+L) (3*E)) ≤ C := le_max_right ..
  have hH₀ : L+2*E ≤ C := le_max_left ..
  change LocalSquareFactors P.f r (L*τ^2+2*(E'*τ^2))
    (max ((2*|σ| *T^2+J')^2) (max (15*A*T^5+L*τ^2) (3*(E'*τ^2)))) 4 at H
  refine ⟨L*τ^2+2*(E'*τ^2),4,by positivity,?_,le_rfl,H.mono le_rfl (?_ : _ ≤ C)⟩
  · change _ ≤ C*τ^2
    calc _ = (L+2*E')*τ^2 := by ring
         _ ≤ C*τ^2 := mul_le_mul_of_nonneg_right ((add_le_add le_rfl
           (mul_le_mul_of_nonneg_left hEE (by norm_num))).trans hH₀) (sq_nonneg _)
  · apply le_trans _ hB₀
    apply max_le_max
    · gcongr
    · apply max_le_max
      · exact add_le_add le_rfl (mul_le_of_le_one_right hL hτ₂)
      · exact mul_le_mul_of_nonneg_left hδ (by norm_num)

theorem vertex_shallow_transverse_height (P : TaylorParent 2) {x : Fin 2 → ℝ} {D B τ κ R X : ℝ}
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hκ : 0 < κ) (hR : 0 ≤ R) (hX : 0 ≤ X) (hx : ‖x‖ ≤ X)
    (hcenter : 2*‖x‖ ≤ (P.L : ℝ)) (hτ : 0 < τ)
    (hε : τ ≤ transverseRatioLimit (2*8^6*D) κ (2*(R+X)))
    (hr : 1/(P.L : ℝ)^2 ≤ D*τ^2) (ht : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hd : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (realChartValue P.f) x‖ ≤ D)
    (h₅ : ‖iteratedFDeriv ℝ 5 (realChartValue P.f) x‖ ≤ D*τ)
    (w : VertexWellDirection (realChartValue P.f) x κ) (ha : |w.depth| ≤ B*τ^2)
    (hm : vertexLineJetMass w.coeff ≤ B*τ^2) :
    let C := transverseHeightCost (2*8^6*D) κ (2*(R+X)) B
    chartCertificate P.f R (C*τ^2) C 4 := by
  intro C
  obtain ⟨V,v,hV,hv,hv',hVL,hVK,_,hb,hc⟩ := vertex_shallow_transverse_parent P hD hB hτ hκ hcenter hr ht hd h₅ w ha hm
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hcrit := vertex_well_critical_axis P (by linarith only [hcenter,hL] : ‖x‖ < (P.L : ℝ))
    w.e w.s hκ.le w.mixed_cubic w.stationary w.curvature
  have h₄ : w.coeff 0 4=w.depth := hcrit.depth
  rw [← h₄] at hc
  have hE : 1 ≤ 2*8^6*D := by norm_num <;> linarith only [hD]
  have h := transverse_height_uniform V hv hE hB hκ (by positivity : 0 ≤ 2*(R+X)) hτ hε hVL hVK
  rw [hv'] at h
  have H := h hb hc
  rw [hV] at H
  apply vertex_tilted_coverage x w.e w.unit w.s zero_lt_one (by positivity : 0 ≤ 2*(R+X))
    (by linarith only [hx] : 2*(R+‖x‖) ≤ 1*(2*(R+X)))
  simpa only [vertexTiltedNormal,vertexTiltedWeak,one_smul,VertexWellDirection.axis,vertexWellNormal,vertexWellAxis] using H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
