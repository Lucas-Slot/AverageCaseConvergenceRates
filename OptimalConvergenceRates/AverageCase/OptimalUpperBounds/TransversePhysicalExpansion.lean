import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseAffineSquare
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerCoordinateImage

/-! The affine restriction and the sixth-order error in physical complex
coordinates. On real points the equality is with the original objective. -/

noncomputable section

open Set Metric Finset Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexComplexJet (c : ℕ → ℕ → ℝ) (i j : ℕ) : ℂ := c i j

theorem transverse_line_real (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    transverseLineRestriction (vertexComplexJet c) (x : ℂ) (y : ℂ) = (transverseLineRestriction c x y : ℝ) := by
  simp [transverseLineRestriction,vertexTransverseQuadratic,vertexTransverseFifth,vertexTransverseLinear,vertexComplexJet]

theorem transverse_constant_real (c : ℕ → ℕ → ℝ) (y : ℝ) :
    vertexTransverseConstant (vertexComplexJet c) (y : ℂ) = (vertexTransverseConstant c y : ℝ) := by
  simp [vertexTransverseConstant,vertexComplexJet]

theorem transverse_divided_real (c : ℕ → ℕ → ℝ) (x y w : ℝ) :
    transverseDividedSlope (vertexComplexJet c) (x : ℂ) y w = (transverseDividedSlope c x y w : ℝ) := by
  simp [transverseDividedSlope,vertexComplexJet]

def transversePhysicalTail (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  wienerEval (vertexSixthRemainder p T) (z 0/T,z 1/T)

theorem transverse_physical_expansion (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L : ℝ) ≤ 1/8)
    (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ T) :
    let a := vertexComplexJet (vertexJetCoeff p)
    P.f (realSlice x) = transverseLineRestriction a (x 0) (x 1)+vertexTransverseConstant a (x 1)+
      transversePhysicalTail p T (realSlice x) := by
  intro a
  have he : ![x 0,x 1]=x := by funext i; fin_cases i <;> rfl
  have H := vertex_physical_expansion P hp hT hTL x hx
  have H' := vertex_transverse_taylor p (x 0) (x 1)
  rw [he] at H'
  rw [← ofReal_sum,H'] at H
  rw [transverse_line_real,transverse_constant_real]
  simpa only [transverseLineRestriction,ofReal_add,ofReal_mul,ofReal_pow,transversePhysicalTail,realSlice] using H

def transverseWienerValue (F : BidiskWiener) (T : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  wienerEval F (z 0/T,z 1/T)

theorem transverse_wiener_disk (F : BidiskWiener) {T : ℝ} (hT : 0 < T) :
    (∀ z : Fin 2 → ℂ, ‖z‖ ≤ T → ‖transverseWienerValue F T z‖ ≤ ‖F‖) ∧
    (∀ z : Fin 2 → ℂ, ‖z‖ < T → AnalyticAt ℂ (transverseWienerValue F T) z) ∧
    ∀ x : Fin 2 → ℝ, (transverseWienerValue F T (realSlice x)).im=0 := by
  have hn (z : Fin 2 → ℂ) (i : Fin 2) : ‖z i/(T : ℂ)‖=‖z i‖/T := by
    rw [norm_div,norm_real,Real.norm_of_nonneg hT.le]
  refine ⟨?_,?_,?_⟩
  · intro z hz
    apply wienerEval_norm
    apply max_le <;> rw [hn,div_le_one hT] <;> exact (norm_le_pi_norm z _).trans hz
  · intro z hz
    have hproj (i : Fin 2) : AnalyticAt ℂ (fun w : Fin 2 → ℂ ↦ w i) z :=
      (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
    apply (wienerEval_analytic F _ _).comp
      (f := fun z : Fin 2 → ℂ ↦ (z 0/(T : ℂ),z 1/(T : ℂ))) ((hproj 0).div_const.prod (hproj 1).div_const)
    apply mem_ball_zero_iff.mpr
    apply max_lt <;> rw [hn,div_lt_one hT] <;> exact (norm_le_pi_norm z _).trans_lt hz
  · intro x
    obtain ⟨v,hv⟩ := wienerEval_real F (x 0/T) (x 1/T)
    simpa only [transverseWienerValue,realSlice,←ofReal_div,hv,ofReal_im]

theorem transverse_tail_disk {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} {T : ℝ} (hT : 0 < T) :
    (∀ z : Fin 2 → ℂ, ‖z‖ ≤ T → ‖transversePhysicalTail p T z‖ ≤ ‖vertexSixthRemainder p T‖) ∧
    (∀ z : Fin 2 → ℂ, ‖z‖ < T → AnalyticAt ℂ (transversePhysicalTail p T) z) ∧
    ∀ x : Fin 2 → ℝ, (transversePhysicalTail p T (realSlice x)).im=0 :=
  transverse_wiener_disk (vertexSixthRemainder p T) hT

theorem transverse_restriction_positive (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T D B τ : ℝ} (hT : 1 ≤ T) (hTL : T/(P.L : ℝ) ≤ 1/8)
    (hB : 0 ≤ B) (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2) (hc : ∀ i ≤ 5, |vertexJetCoeff p 0 i| ≤ B*τ^2)
    (x y : ℝ) (hx : |x| ≤ T) (hy : |y| ≤ T) :
    0 ≤ transverseLineRestriction (vertexJetCoeff p) x y+(6*B*T^5+8192*D*T^6)*τ^2 := by
  have ht := zero_lt_one.trans_le hT
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have htL : T ≤ (P.L : ℝ) := by have H := (div_le_iff₀ hL).mp hTL; linarith only [H,hL]
  let z : Fin 2 → ℝ := ![x,y]
  have hz : ‖z‖ ≤ T := by
    apply (pi_norm_le_iff_of_nonneg ht.le).mpr
    intro i; fin_cases i
    · exact hx
    · exact hy
  have he := transverse_physical_expansion P hp ht hTL z hz
  have hn := (Complex.nonneg_iff.mp (P.family.nonnegative z (hz.trans htL))).1
  change 0 ≤ (P.f (realSlice z)).re at hn
  rw [he,transverse_line_real,transverse_constant_real,add_re,add_re,ofReal_re,ofReal_re] at hn
  have hb := vertex_transverse_constant_bound (vertexJetCoeff p) hT hy (mul_nonneg hB (sq_nonneg _)) hc
  have hw := ((transverse_tail_disk (p := p) ht).1 _ ((norm_realSlice_le z).trans hz)).trans
    (vertexSixthRemainder_bound P hp ht hTL)
  rw [mul_div_assoc] at hw
  change 0 ≤ transverseLineRestriction (vertexJetCoeff p) x y+vertexTransverseConstant (vertexJetCoeff p) y+
    (transversePhysicalTail p T (realSlice z)).re at hn
  nlinarith only [hn,(le_abs_self _).trans hb,(le_abs_self _).trans ((abs_re_le_norm _).trans hw),
    mul_le_mul_of_nonneg_right htail (by positivity : 0 ≤ 8192*T^6)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
