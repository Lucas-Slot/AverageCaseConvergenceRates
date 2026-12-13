import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePreparedMatrix
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTransverseHeight

/-! The inverse-minimum height at a shallow well. The analytic radius is
uniform in the cutoff and the threshold and amplitudes grow polynomially
in the longitudinal Taylor window. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transversePositiveLimit (D κ r : ℝ) :=
  min (transverseRatioLimit D κ r) (1/(64*D^2))

theorem transverse_positive_limit_pos {D κ r : ℝ} (hD : 1 ≤ D) (hκ : 0 < κ) (hr : 0 ≤ r) :
    0 < transversePositiveLimit D κ r := by
  have hd := zero_lt_one.trans_le hD
  exact lt_min (transverse_height_domain hD hκ hr).2.2.2.2.2.2.1 (by positivity)

def transversePositiveCost (D κ r B : ℝ) :=
  let T := transverseWorkingRadius D κ r
  let W := transverseShearBound D κ
  let A := 6*B+D
  let K := transverseLinearCost D B W
  let G := transverseDerivativeCost D W
  let M := 2*(6*D*T^2+D+1)
  let L := transverseWeakAmplitude A r
  let U := (D+1)*(r+W*r+W)+M
  let V := (D+1)*W+2*M
  let J := 1+4*(9*D*T^4+24*L*V)
  let H := transverseGlobalMinorCost D K D G J (32768*D^2) A
  let C := transverseShiftCost D T H r
  max (1+2*J+K^2+H) (max (2*C) (transverseMatrixAmplitude D r L U C))

theorem transverse_positive_cost_polynomial {ι : Type*} {N : ι → ℕ} {B : ι → ℝ} (D κ r : ℝ)
    (hB : CutoffPolynomialBound N B) : CutoffPolynomialBound N (fun i ↦ transversePositiveCost D κ r (B i)) := by
  dsimp only [transversePositiveCost,transverseLinearCost,transverseGlobalMinorCost,transverseMinorCost,
    transverseShiftCost,transverseWeakAmplitude,transverseMatrixAmplitude]
  repeat' first | assumption | apply CutoffPolynomialBound.const | apply CutoffPolynomialBound.max |
    apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.pow

theorem transverse_positive_height (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {D B τ r κ : ℝ} (hD : 1 ≤ D) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hr : 0 ≤ r) (hτ : 0 < τ) (hε : τ ≤ transversePositiveLimit D κ r)
    (hrad : 1/(P.L : ℝ)^2 ≤ D*τ^2) (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hb : VertexShallowTransverseRows (vertexJetCoeff p) D B τ)
    (hcurv : κ ≤ 2*vertexJetCoeff p 2 2-4*vertexJetCoeff p 0 4) :
    let T := transverseWorkingRadius D κ r
    let v := vertexTransverseMinimum (vertexJetCoeff p) T
    let Y := transversePositiveCost D κ r B
    Y*τ ≤ v → chartCertificate P.f r (Y*τ^3/v) Y 15 := by
  intro T v Y hY
  let S := transverseAxisRadius D κ
  let W := transverseShearBound D κ
  let A := 6*B+D
  let K := transverseLinearCost D B W
  let G := transverseDerivativeCost D W
  let M := 2*(6*D*T^2+D+1)
  let L := transverseWeakAmplitude A r
  let U := (D+1)*(r+W*r+W)+M
  let V := (D+1)*W+2*M
  let J := 1+4*(9*D*T^4+24*L*V)
  let H := transverseGlobalMinorCost D K D G J (32768*D^2) A
  let C := transverseShiftCost D T H r
  let c := vertexJetCoeff p
  have hd := zero_lt_one.trans_le hD
  obtain ⟨hS,hW,hST,hrT,hcover,hSκ,_,hsmall⟩ := transverse_height_domain hD hκ hr
  have hT : 1 ≤ T := hS.trans hST
  have ht := zero_lt_one.trans_le hT
  have hw : 0 ≤ W := zero_le_one.trans hW
  have hR : 1 ≤ r+1 := by linarith only [hr]
  have hrR : r < r+1 := by linarith
  have hε' := le_min_iff.mp hε
  obtain ⟨hτ₁,hTL,hSτ⟩ := hsmall P.radius_pos hτ hε'.1 hrad
  have hDτ : 64*D^2*τ ≤ 1 := by
    simpa only [mul_comm _ τ] using (le_div_iff₀ (by positivity : 0 < 64*D^2)).mp hε'.2
  have hSL := (div_le_div_of_nonneg_right hST P.radius_pos.le).trans hTL
  have hc := transverse_positive_curvature P hp hd.le hS hSL htail hSκ hSτ
    ((le_abs_self _).trans (hb.lower_rows 0 0 (by decide)))
    ((le_abs_self _).trans (hb.lower_rows 0 2 (by decide))) hcurv
  obtain ⟨α,β,σ,k,hα,hβ,hσ,hk,hαW,hβW,_,hkW⟩ := transverse_shear_parameters hD hκ hb.lower_rows hc
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK : 0 ≤ K := by dsimp only [K,transverseLinearCost]; positivity
  have hG : 0 ≤ G := by dsimp only [G,transverseDerivativeCost]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hL : 0 ≤ L := by dsimp only [L,transverseWeakAmplitude]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hJ : 1 ≤ J := le_add_of_nonneg_right (by positivity)
  have hJ₀ := zero_le_one.trans hJ
  have hH : 0 ≤ H := by dsimp only [H,transverseGlobalMinorCost,transverseMinorCost]; positivity
  have hthreshold : 1+2*J+K^2+H ≤ Y := le_max_left ..
  have hthreshold' {t : ℝ} (h : t ≤ 1+2*J+K^2+H) : t*τ ≤ v :=
    (mul_le_mul_of_nonneg_right (h.trans hthreshold) hτ.le).trans hY
  have hτv : τ ≤ v := by simpa only [one_mul] using hthreshold' (by linarith only [hH,hJ,sq_nonneg K] : 1 ≤ 1+2*J+K^2+H)
  have hmargin : 2*(J*τ) ≤ v := by simpa only [mul_assoc] using hthreshold' (by linarith only [hH,sq_nonneg K] : 2*J ≤ 1+2*J+K^2+H)
  have hK₀ := hthreshold' (by linarith only [hJ,hH] : K^2 ≤ 1+2*J+K^2+H)
  have hpad := hthreshold' (by linarith only [hJ,sq_nonneg K] : H ≤ 1+2*J+K^2+H)
  have hv := hτ.trans_le hτv
  have hρ : H*τ^3/v ≤ τ^2 := (div_le_iff₀ hv).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hpad (sq_nonneg τ)])
  have hW₁ : 1+W ≤ T := by
    apply le_trans _ hcover
    change 1+W ≤ W*(r+1)+W
    linarith only [mul_le_mul_of_nonneg_left hR hw,hW]
  have hwcenter : 2*c 2 2*(-β)= -(c 2 1) := by change 2*c 2 2*β=c 2 1 at hβ; linarith only [hβ]
  have hwW : |-β| ≤ W := by simpa only [abs_neg] using hβW
  have hwT := hwW.trans (le_trans (le_add_of_nonneg_left zero_le_one) hW₁)
  have hwin := transverse_matrix_windows P hp hD hB hw hτ hτ₁ hT hwT hwW hkW
    ((div_le_div_of_nonneg_right hW₁ P.radius_pos.le).trans hTL) hrad htail hb hwcenter hσ hk hτv
  have hm := mul_pos (zero_lt_one.trans_le hJ) hτ
  have hm_v : J*τ < v := by linarith only [hm,hmargin]
  have hmD := hm_v.le.trans hwin.minimum_upper
  obtain ⟨g⟩ := transverse_physical_line_gram P hp hD hG hK hA hJ₀ hτ hτ₁ hτv hDτ hK₀ hmargin hrad htail hb hwin
  obtain ⟨a⟩ := transverse_affine_column g hwcenter (sub_pos.mpr (hm_v.trans_le (hwin.axis (-β))))
  have hgraph := (add_le_add (mul_le_mul_of_nonneg_right hαW (zero_le_one.trans hR)) hβW).trans hcover
  obtain ⟨b⟩ := transverse_graph_factors hd.le hT (zero_lt_one.trans_le hR) hrT hgraph hm.le hmD hm_v hb.lower_rows a
  have HH := transverse_prepared_matrix P hp hD hw hM hA hH hJ hr hR hrR (hrR.trans_le hrT) hT hTL
    hτ hτ₁ hτv hwin.minimum_upper hmD hρ hrad htail hb hwin.weak hα hβ hαW hβW g a b
    (by change 4*(9*D*T^4+24*L*V) ≤ 1+4*(9*D*T^4+24*L*V); linarith)
  have hcost : max (2*C) (transverseMatrixAmplitude D r L U C) ≤ Y := le_max_right ..
  exact HH.weaken_bounds (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hcost)
    (by positivity : 0 ≤ τ^3)) hv.le) ((le_max_right ..).trans hcost) le_rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
