import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalQuarticCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticGradientColumns

/-! The regular elliptic quartic test on its physical radius proportional
to the parent radius times the quartic floor. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem regular_quartic_scale {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧
      ∀ (P : StoppingInput 2) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ),
        P.K ≤ K → HasFPowerSeriesAt P.f p 0 →
        ∀ {B h C : ℝ}, 0 ≤ B → 0 < h → h ≤ 1 → B/P.L ≤ η^2*h^2 →
        (∀ (i : Fin 4) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) i| ≤ B^(4-i.val)) →
        (∀ x : Fin 2 → ℝ, h*‖x‖^4 ≤ directionalCoeff p (realSlice x) 4) →
        0 < C → C*h ≤ D →
        ∀ U V : BidiskWiener →L[ℝ] BidiskWiener, ‖U‖ ≤ C → ‖V‖ ≤ C →
        (∀ F, wienerMul (homogeneousGradient 4 (realBinaryRow p 4)).1 (U F)+
          wienerMul (homogeneousGradient 4 (realBinaryRow p 4)).2 (V F)+wienerLow F=F) →
        ∃ m ≤ 6, LocalSquareFactors P.f ((η*h*P.L)/4) 0 ((η*h*P.L)^4*(1296*(K+1))) m := by
  let R := 1728+4096*K
  have hR : 0 < R := by dsimp [R]; positivity
  let η := min (1/8:ℝ) (1/(2048*(D+1)*R))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η ≤ 1/8 := min_le_left ..
  have H := (le_div_iff₀ (by positivity : 0 < 2048*(D+1)*R)).mp (min_le_right (1/8:ℝ) (1/(2048*(D+1)*R)))
  change η*(2048*(D+1)*R) ≤ 1 at H
  have h₀ : R*η ≤ 1/256 := by nlinarith only [H,mul_nonneg hD (mul_nonneg hR.le hη.le)]
  have h₁ : D*(R*η) ≤ 1/2048 := by nlinarith only [H,mul_nonneg hR.le hη.le]
  refine ⟨η,hη,hη₁,?_⟩
  intro P p hPK hp B h C hB hh hh₁ hBL hj hQ hC hCh U V hU hV hdiv
  let T := η*h*(P.L:ℝ)
  have hL : 0 < (P.L:ℝ) := P.radius_pos
  have hT : 0 < T := by dsimp [T]; positivity
  have he : T/P.L = η*h := by dsimp [T]; field_simp
  have hBT : B/T ≤ η*h := by
    apply (div_le_iff₀ hT).mpr
    exact ((div_le_iff₀ hL).mp hBL).trans_eq (by dsimp [T]; ring)
  have hEh : η*h ≤ 1/8 := (mul_le_of_le_one_right hη.le hh₁).trans hη₁
  have hK' := P.bound_nonneg
  let a := 1728*(B/T)
  let b := 2048*P.K*(T/P.L)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsum : a+2*b ≤ (R*η)*h := by
    have hupper := mul_le_mul_of_nonneg_right hPK (mul_nonneg hη.le hh.le)
    dsimp [a,b]
    rw [he]
    dsimp [R]
    nlinarith only [hBT,hupper]
  have hcost : C*(a+2*b) ≤ 1/2048 := calc
    _ ≤ C*((R*η)*h) := mul_le_mul_of_nonneg_left hsum hC.le
    _ = (C*h)*(R*η) := by ring
    _ ≤ D*(R*η) := mul_le_mul_of_nonneg_right hCh (mul_nonneg hR.le hη.le)
    _ ≤ _ := h₁
  have hsmall : 256*(a+2*b) ≤ h := by linarith [mul_le_mul_of_nonneg_right h₀ hh.le]
  obtain ⟨m,hm,hs⟩ := physical_quartic_certificate P hp hB hj hT (he.trans_le hEh)
    (hBT.trans (hEh.trans (by norm_num))) hh₁ hQ U V hC hU hV hdiv
    (show 8*C*(a+b) ≤ 1 by nlinarith only [hcost,mul_nonneg hC.le hb])
    (show 2*C*b ≤ 1/256 by nlinarith only [hcost,mul_nonneg hC.le ha,mul_nonneg hC.le hb]) hsmall
  exact ⟨m,hm,hs.mono le_rfl (mul_le_mul_of_nonneg_left (by linarith : 1296*(P.K+1) ≤ 1296*(K+1)) (pow_nonneg hT.le _))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
