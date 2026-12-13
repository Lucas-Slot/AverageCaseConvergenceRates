import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticAngularDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerSquareCertificate

/-! Removing the analytic tail at a dominating angular component.
The fixed error in the degree-five division is included in the resolvent
throughout the reverse flow. -/

noncomputable section

open Set Metric Complex Polynomial MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wiener_normal_form_with_error {U V E : BidiskWiener →L[ℝ] BidiskWiener} {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) (hE : ‖E‖ ≤ 1/8) {g H : WienerPair} {tail : BidiskWiener}
    (hbase : ∀ F, wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F=F+E F)
    (hH : 8*C*‖H‖ ≤ 1) (htail : 2*C*‖tail‖ ≤ 1/256)
    {f : ℂ × ℂ → ℂ} (hf : HasWienerGradient f g) (ht : HasWienerGradient (wienerEval tail) H) :
    ∃ D : BidiskWiener, ∃ Y : WienerPair, ‖D‖ ≤ 2*‖tail‖ ∧
      ‖Y-(1/2:ℝ) • bidiskVariables‖ ≤ 2*C*‖tail‖ ∧
      ∀ z : ℂ × ℂ, ∀ hz : ‖z‖ ≤ 1,
        f (pairCharacter z hz Y)+wienerQuarticValue D (pairCharacter z hz Y)=
          f ((1/2:ℝ) • z)+wienerEval tail ((1/2:ℝ) • z) := by
  let G (t : ℝ) (D : BidiskWiener) := E+wienerGradientChange U V (gradientAlong C 0 H t D)
  let S (t : ℝ) (D : BidiskWiener) := neumannResolvent (G t D) tail
  have hn {t : ℝ} {D : BidiskWiener} (h₁ : t ∈ Icc (0:ℝ) 1) (hD : ‖D‖ ≤ 1/256) : ‖G t D‖ ≤ 1/2 := by
    have hgrad : ‖gradientAlong C 0 H t D‖ ≤ C⁻¹*(4*‖D‖)+‖H‖ := by
      simp only [gradientAlong,zero_add]
      apply (norm_add_le ..).trans
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hC.le),Real.norm_of_nonneg (sub_nonneg.mpr h₁.2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (lowGradient_bound _) (inv_nonneg.mpr hC.le))
        (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [h₁.1]))
    have h := (norm_add_le E _).trans (add_le_add hE ((wienerGradientChange_norm U V hC.le hU hV _).trans
      (mul_le_mul_of_nonneg_left hgrad (by positivity))))
    apply h.trans
    rw [show 2*C*(C⁻¹*(4*‖D‖)+‖H‖)=8*‖D‖+2*C*‖H‖ by field_simp; ring]
    linarith
  apply wiener_lift_normal_form (g := g) (P := 0) hC hU hV S _ _ htail (by simpa using hf) ht
  · intro t s ht hs D K hD hK
    obtain ⟨_,_,hN⟩ := neumannResolvent_inverse _ (hn ht hD)
    refine ⟨((neumannResolvent (G t D)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _)),?_⟩
    let δ := C⁻¹*4*‖D-K‖+|t-s| *‖H‖
    have hd : ‖G t D-G s K‖ ≤ (2*C)*δ := by
      dsimp only [G]
      rw [add_sub_add_left_eq_sub,← wienerGradientChange_sub]
      exact (wienerGradientChange_norm U V hC.le hU hV _).trans
        (mul_le_mul_of_nonneg_left (gradientAlong_difference hC 0 H t s D K) (by positivity))
    change ‖(neumannResolvent (G t D)-neumannResolvent (G s K)) tail‖ ≤ _
    apply ((neumannResolvent (G t D)-neumannResolvent (G s K)).le_opNorm _).trans
    calc _ ≤ (4*((2*C)*δ))*‖tail‖ := mul_le_mul_of_nonneg_right
           ((neumannResolvent_lipschitz _ _ (hn ht hD) (hn hs hK)).trans (mul_le_mul_of_nonneg_left hd (by norm_num))) (norm_nonneg _)
         _ = _ := by dsimp only [δ]; ring
  · intro t ht D hD
    let F := S t D
    let e := gradientAlong C 0 H t D
    have hh := congrArg (fun J : BidiskWiener →L[ℝ] BidiskWiener ↦ J tail) (neumannResolvent_inverse _ (hn ht hD)).1
    change F+(E F+(wienerMul e.1 (U F)+wienerMul e.2 (V F)))=tail at hh
    change wienerMul (g.1+e.1) (U F)+wienerMul (g.2+e.2) (V F)+wienerLow F=tail
    calc _ = (wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F)+
             (wienerMul e.1 (U F)+wienerMul e.2 (V F)) := by simp only [map_add,ContinuousLinearMap.add_apply]; abel
         _ = _ := by rw [hbase,add_assoc]; exact hh

set_option maxHeartbeats 1000000 in
/-- A dominant homogeneous angular generator gives six analytic squares
at zero shift for the entire nonnegative profile. -/
theorem elliptic_angular_certificate (q : ℝ[X]) {j : ℕ} (hj : j ≤ 4) (hq : q.natDegree ≤ j)
    {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B) (hval : s ≤ ‖circleEval q‖)
    (hcoeff : ∀ i, |q.coeff i| ≤ B*s) (f₁ f₂ c₁ c₂ : BidiskWiener)
    (Q : MvPolynomial (Fin 2) ℝ) (A tail : BidiskWiener) (H : WienerPair)
    (hQ : Q.totalDegree ≤ 4) {h M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x : Fin 2 → ℝ, h*‖x‖^4 ≤ MvPolynomial.eval x Q ∧ MvPolynomial.eval x Q ≤ M*‖x‖^4)
    (hsmall : 256*(‖A‖+2*‖tail‖) ≤ h) (hf : HasWienerGradient (perturbedQuarticValue Q A) (f₁,f₂))
    (ht : HasWienerGradient (wienerEval tail) H)
    (hpos : ∀ a b : ℝ, ‖((a:ℂ),(b:ℂ))‖ ≤ 1 →
      0 ≤ (perturbedQuarticValue Q A ((1/2:ℝ) • ((a:ℂ),(b:ℂ)))+wienerEval tail ((1/2:ℝ) • ((a:ℂ),(b:ℂ)))).re) :
    let a := homogeneousWiener 3 (Polynomial.X*(1+Polynomial.X^2))
    let b := homogeneousWiener 3 (1+Polynomial.X^2)
    let G := wienerMul f₁ c₁+wienerMul f₂ c₂
    let C := 6*(1+2*B)
    let D := 6*s⁻¹
    let K := C+max ‖c₁‖ ‖c₂‖*D
    (‖f₁-a‖+‖f₂-b‖)*C+‖G-homogeneousWiener j q‖*D ≤ 1/8 →
    8*K*‖H‖ ≤ 1 → 2*K*‖tail‖ ≤ 1/256 →
    ∃ m ≤ 6, LocalSquareFactors (fun z : Fin 2 → ℂ ↦ perturbedQuarticValue Q A (z 0,z 1)+
      wienerEval tail (z 0,z 1)) (1/4) 0 (81*(16*(M+‖A‖+2*‖tail‖))) m := by
  intro a b G C D K he hH htail
  obtain ⟨U,V,E,hU,hV,hE,Hid⟩ := elliptic_angular_division q hj hq hs hB hval hcoeff f₁ f₂ c₁ c₂
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 < K := by dsimp [K,C]; positivity
  have hU' : ‖U‖ ≤ K := hU.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left ‖c₁‖ ‖c₂‖) hD) C)
  have hV' : ‖V‖ ≤ K := hV.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right ‖c₁‖ ‖c₂‖) hD) C)
  obtain ⟨D',Y,hD',hY,hy⟩ := wiener_normal_form_with_error (U := U) (V := V) (E := E) (g := (f₁,f₂))
    (f := perturbedQuarticValue Q A) (H := H) (tail := tail) hK hU' hV' (hE.trans he) Hid hH htail hf ht
  exact wiener_square_certificate_of_normal_form Q A hQ hM hb hsmall D' Y hD' (hY.trans htail) hy hpos

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
