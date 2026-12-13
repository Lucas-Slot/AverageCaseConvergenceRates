import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticQuinticDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerResolvent

/-! Division using the angular derivative of the full frozen quartic.
The cost of perturbing the two radial gradients is uniform. Only the
error in the dominating angular component is divided by its size. -/

noncomputable section

open Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wienerMul_assoc (a b c : BidiskWiener) : wienerMul (wienerMul a b) c=wienerMul a (wienerMul b c) := by
  have H : (wienerMul c).comp (wienerMul a)=(wienerMul a).comp (wienerMul c) := by
    apply coefficientSeries_ext
    intro i
    simp only [ContinuousLinearMap.comp_apply]
    rw [wienerMul_comm a (seriesMonomial i),wienerMul_comm c (seriesMonomial i),
      wienerMul_monomial,wienerMul_shift,wienerMul_shift,wienerMul_comm a c]
  rw [wienerMul_comm _ c,wienerMul_comm b c]
  exact congrArg (fun T : BidiskWiener →L[ℝ] BidiskWiener ↦ T b) H

private theorem wiener_comp_norm (f : BidiskWiener) (T : BidiskWiener →L[ℝ] BidiskWiener) {C : ℝ} (hT : ‖T‖ ≤ C) :
    ‖(wienerMul f).comp T‖ ≤ ‖f‖*C :=
  ((wienerMul f).opNorm_comp_le T).trans (mul_le_mul
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (wienerMul_bound f)) hT (norm_nonneg _) (norm_nonneg _))

/-- Turning the third generator back into a linear combination of the
two actual gradients preserves the independent bounds on the two errors. -/
theorem angular_gradient_division {a b g : BidiskWiener}
    {U V W : BidiskWiener →L[ℝ] BidiskWiener} {C D : ℝ}
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) (hW : ‖W‖ ≤ D)
    (hid : ∀ F, wienerMul a (U F)+wienerMul b (V F)+wienerMul g (W F)+wienerLow F=F)
    (f₁ f₂ c₁ c₂ : BidiskWiener) :
    let G := wienerMul f₁ c₁+wienerMul f₂ c₂
    ∃ J₁ J₂ B : BidiskWiener →L[ℝ] BidiskWiener,
      ‖J₁‖ ≤ C+‖c₁‖*D ∧ ‖J₂‖ ≤ C+‖c₂‖*D ∧
      ‖B‖ ≤ (‖f₁-a‖+‖f₂-b‖)*C+‖G-g‖*D ∧
      ∀ F, wienerMul f₁ (J₁ F)+wienerMul f₂ (J₂ F)+wienerLow F=F+B F := by
  intro G
  let J₁ := U+(wienerMul c₁).comp W
  let J₂ := V+(wienerMul c₂).comp W
  let B := (wienerMul (f₁-a)).comp U+(wienerMul (f₂-b)).comp V+(wienerMul (G-g)).comp W
  refine ⟨J₁,J₂,B,(norm_add_le ..).trans (add_le_add hU (wiener_comp_norm _ W hW)),
    (norm_add_le ..).trans (add_le_add hV (wiener_comp_norm _ W hW)),?_,fun F ↦ ?_⟩
  · rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add (wiener_comp_norm _ U hU) (wiener_comp_norm _ V hV))) (wiener_comp_norm _ W hW))
  · calc _ = (wienerMul a (U F)+wienerMul b (V F)+wienerMul g (W F)+wienerLow F)+B F := by
           simp only [J₁,J₂,B,G,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,map_add,map_sub,
             ContinuousLinearMap.sub_apply,← wienerMul_assoc]
           abel
         _ = F+B F := by rw [hid]

theorem elliptic_angular_division (g : ℝ[X]) {j : ℕ} (hj : j ≤ 4) (hg : g.natDegree ≤ j)
    {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) (hval : h ≤ ‖circleEval g‖)
    (hcoeff : ∀ i, |g.coeff i| ≤ B*h) (f₁ f₂ c₁ c₂ : BidiskWiener) :
    let a := homogeneousWiener 3 (X*(1+X^2))
    let b := homogeneousWiener 3 (1+X^2)
    let G := wienerMul f₁ c₁+wienerMul f₂ c₂
    let C := 6*(1+2*B)
    let D := 6*h⁻¹
    ∃ J₁ J₂ E : BidiskWiener →L[ℝ] BidiskWiener,
      ‖J₁‖ ≤ C+‖c₁‖*D ∧ ‖J₂‖ ≤ C+‖c₂‖*D ∧
      ‖E‖ ≤ (‖f₁-a‖+‖f₂-b‖)*C+‖G-homogeneousWiener j g‖*D ∧
      ∀ F, wienerMul f₁ (J₁ F)+wienerMul f₂ (J₂ F)+wienerLow F=F+E F := by
  intro a b G C D
  obtain ⟨u,v,w,H⟩ := elliptic_wiener_columns g hj hg hh hB hval hcoeff
  obtain ⟨U,V,W,hU,hV,hW,hid⟩ := wiener_three_generator_division a b (homogeneousWiener j g) u v w
    (C := C) (D := D) (by dsimp [C]; positivity) (by dsimp [D]; positivity)
    (fun i ↦ (H i).1) (fun i ↦ (H i).2.1) (fun i ↦ (H i).2.2.1) (fun i ↦ (H i).2.2.2)
  exact angular_gradient_division hU hV hW hid f₁ f₂ c₁ c₂

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
