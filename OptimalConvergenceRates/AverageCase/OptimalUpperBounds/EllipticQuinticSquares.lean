import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticAnalyticTailDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticMixedSquare
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerCoordinateImage
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! # Absorbing the full analytic fifth tail into quartic and sextic squares

Each quintic monomial is the product of a quadratic and a cubic. The chosen
positive weights make the sums of their squares exactly radial in both degrees. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def secondWeight : Fin 6 → ℝ := ![4,8,1,1,1,1]
private def thirdWeight : Fin 6 → ℝ := ![1,1,1,9,9,3]

private def secondMonomial (i : Fin 6) (z : ℂ × ℂ) : ℂ :=
  bidiskMonomial (min i.val 2,2-min i.val 2) z

private def thirdMonomial (i : Fin 6) (z : ℂ × ℂ) : ℂ :=
  bidiskMonomial (i.val-min i.val 2,3-(i.val-min i.val 2)) z

private theorem reserve_weights (i : Fin 6) :
    1 ≤ secondWeight i ∧ secondWeight i ≤ 8 ∧ 1 ≤ thirdWeight i ∧ thirdWeight i ≤ 9 := by
  fin_cases i <;> norm_num [secondWeight,thirdWeight]

private theorem reserve_identities (z : ℂ × ℂ) :
    (∑ i : Fin 6, (secondWeight i : ℂ)*secondMonomial i z^2) = 4*(z.1^2+z.2^2)^2 ∧
    (∑ i : Fin 6, (thirdWeight i : ℂ)*thirdMonomial i z^2) = 3*(z.1^2+z.2^2)^3 ∧
    ∀ i, secondMonomial i z * thirdMonomial i z = bidiskMonomial (i.val,5-i.val) z := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Fin.sum_univ_succ,secondWeight,secondMonomial,bidiskMonomial] <;> ring
  · norm_num [Fin.sum_univ_succ,thirdWeight,thirdMonomial,bidiskMonomial] <;> ring
  · intro i
    fin_cases i <;> norm_num [secondMonomial,thirdMonomial,bidiskMonomial] <;> ring

private theorem quintic_quotient_values {F : BidiskWiener} (h₀ : wienerLow F=0)
    {Q : Fin 6 → BidiskWiener} (hQ : wienerLow F+∑ i : Fin 6, wienerShift (i.val,5-i.val) (Q i)=F)
    {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    ∑ i : Fin 6, wienerEval (Q i) z * (secondMonomial i z * thirdMonomial i z) = wienerEval F z := by
  let e := wienerCharacter z hz
  have H := congrArg (fun v ↦ e v) hQ
  rw [h₀,zero_add,map_sum] at H
  refine (sum_congr rfl fun i _ ↦ ?_).trans H
  rw [(reserve_identities z).2.2 i,show wienerShift (i.val,5-i.val) =
    wienerMul (seriesMonomial (i.val,5-i.val)) from (wienerMul_monomial _).symm]
  change _ = wienerEval (wienerMul _ _) z
  rw [wienerEval_mul _ _ hz,show wienerEval (seriesMonomial (i.val,5-i.val)) z = _ from
    coefficientSeriesLift_monomial (fun k ↦ bidiskMonomial k z) 1 (fun k ↦ bidiskMonomial_bound k hz) _,mul_comm]

set_option maxHeartbeats 650000 in
/-- Fixed-disk analytic SOS for a quintic tail with radial reserves of different scales.
The smallness threshold uses the geometric mean of the quartic and sextic coefficients. -/
theorem elliptic_quintic_squares (F : BidiskWiener) (h₀ : wienerLow F = 0) {a b T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsmall : ‖F‖ ≤ Real.sqrt a * Real.sqrt b/4) (hT : T < 1) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦
      4*(a:ℂ)*(z 0^2+z 1^2)^2 + 3*(b:ℂ)*(z 0^2+z 1^2)^3 + wienerEval F (z 0,z 1))
      T 0 (5*(Real.sqrt (8*a)+Real.sqrt (9*b))^2) 12 := by
  classical
  obtain ⟨Q,hQ,H⟩ := quintic_wiener_quotients F
  let U := closedBall (0 : Fin 2 → ℂ) T
  let Z (z : Fin 2 → ℂ) := (z 0,z 1)
  have hz (z) (hu : z ∈ U) : ‖Z z‖ < 1 :=
    (max_le (norm_le_pi_norm z 0) (norm_le_pi_norm z 1)).trans_lt
      ((mem_closedBall_zero_iff.mp hu).trans_lt hT)
  let A (i : Fin 6) := a*secondWeight i
  let B (i : Fin 6) := b*thirdWeight i
  have ha₁ (i) : a ≤ A i := le_mul_of_one_le_right ha.le (reserve_weights i).1
  have hb₁ (i) : b ≤ B i := le_mul_of_one_le_right hb.le (reserve_weights i).2.2.1
  have hs (i : Fin 6) (z : Fin 2 → ℂ) (hu : z ∈ U) :
      ‖wienerEval (Q i) (Z z)‖ ≤ Real.sqrt (A i) * Real.sqrt (B i)/4 := by
    refine ((wienerEval_norm _ (hz z hu).le).trans ((hQ i).trans hsmall)).trans ?_
    gcongr
    · exact ha₁ i
    · exact hb₁ i
  have hc (i : Fin 2) (z : Fin 2 → ℂ) : AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ z i) z :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  have hZ (z : Fin 2 → ℂ) : AnalyticAt ℂ Z z := (hc 0 z).prod (hc 1 z)
  choose p q hp hq Hpair using fun i : Fin 6 ↦ analytic_mixed_square_block
    (ha.trans_le (ha₁ i)) (hb.trans_le (hb₁ i)) (fun z ↦ wienerEval (Q i) (Z z))
    (fun z ↦ secondMonomial i (Z z)) (fun z ↦ thirdMonomial i (Z z))
    (fun z hu ↦ (wienerEval_analytic _ _ (mem_ball_zero_iff.mpr (hz z hu))).comp (hZ z))
    (fun z _ ↦ ((hc 0 z).pow _).mul ((hc 1 z).pow _))
    (fun z _ ↦ ((hc 0 z).pow _).mul ((hc 1 z).pow _))
    (hs i) (fun z hu ↦ ⟨bidiskMonomial_bound _ (hz z hu).le,bidiskMonomial_bound _ (hz z hu).le⟩)
  let v (i : Fin 6 × Bool) := if i.2 then p i.1 else q i.1
  let e : (Fin 6 × Bool) ≃ Fin 12 := Fintype.equivFinOfCardEq (by decide)
  have hbound (i : Fin 6) : 5*(Real.sqrt (A i)+Real.sqrt (B i))^2 ≤
      5*(Real.sqrt (8*a)+Real.sqrt (9*b))^2 := by
    have hA : A i ≤ 8*a := (mul_le_mul_of_nonneg_left (reserve_weights i).2.1 ha.le).trans_eq (mul_comm ..)
    have hB : B i ≤ 9*b := (mul_le_mul_of_nonneg_left (reserve_weights i).2.2.2 hb.le).trans_eq (mul_comm ..)
    gcongr
  refine ⟨fun i ↦ v (e.symm i),?_,?_⟩
  · intro i z h
    have hu : z ∈ U := mem_closedBall_zero_iff.mpr h
    change AnalyticAt ℂ (v (e.symm i)) z ∧ ‖v (e.symm i) z‖^2 ≤ _
    rcases heq : e.symm i with ⟨k,s⟩
    cases s
    · exact ⟨hq k z hu,(Hpair k z hu).2.2.1.trans (hbound k)⟩
    · exact ⟨hp k z hu,(Hpair k z hu).2.1.trans (hbound k)⟩
  · intro x hx
    let z := realSlice x
    have hu : z ∈ U := mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans hx)
    have hreal (i : Fin 6) : (p i z).im=0 ∧ (q i z).im=0 := by
      obtain ⟨s,hs⟩ := wienerEval_real (Q i) (x 0) (x 1)
      apply (Hpair i z hu).2.2.2
      · change (wienerEval (Q i) ((x 0:ℂ),(x 1:ℂ))).im=0
        rw [hs,ofReal_im]
      · simp [secondMonomial,bidiskMonomial,Z,z,realSlice,← ofReal_pow,← ofReal_mul]
      · simp [thirdMonomial,bidiskMonomial,Z,z,realSlice,← ofReal_pow,← ofReal_mul]
    constructor
    · intro i
      change (v (e.symm i) z).im=0
      rcases heq : e.symm i with ⟨k,s⟩
      cases s
      · exact (hreal k).2
      · exact (hreal k).1
    · change _ + (0:ℂ) = ∑ i : Fin 12, v (e.symm i) z^2
      rw [add_zero,e.symm.sum_comp (fun i ↦ v i z^2),Fintype.sum_prod_type]
      simp only [Fintype.sum_bool,v,if_true,if_false,Bool.false_eq_true]
      rw [sum_congr rfl (fun i _ ↦ (Hpair i z hu).1)]
      simp only [Finset.sum_add_distrib,A,B,Complex.ofReal_mul,mul_assoc,← Finset.mul_sum]
      have hmiddle := quintic_quotient_values h₀ H (hz z hu).le
      rw [(reserve_identities (Z z)).1,(reserve_identities (Z z)).2.1,hmiddle]
      dsimp only [Z,z]
      ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
