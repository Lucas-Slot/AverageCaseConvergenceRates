import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HyperbolaDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerCoordinateImage

/-! A stationary displacement on the hyperbola extends to a real Wiener
series on the whole bidisk. On the conic, replacing `1/X` by `-Y/a`
in the two perturbation terms makes the fixed-point equation holomorphic
even at the coordinate axes. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def conicGraphInput (D : BidiskWiener) : BidiskWiener × BidiskWiener :=
  ((1/2 : ℝ) • bidiskVariables.1, (1/2 : ℝ) • (bidiskVariables.2+D))

theorem conicGraphInput_norm {D : BidiskWiener} (hD : ‖D‖ ≤ 1/2) : ‖conicGraphInput D‖ ≤ 3/4 := by
  apply max_le
  · simp [conicGraphInput, bidiskVariables, norm_smul]; norm_num
  · change ‖(1/2 : ℝ) • (bidiskVariables.2+D)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have hh := norm_add_le bidiskVariables.2 D
    rw [show ‖bidiskVariables.2‖ = 1 from norm_seriesMonomial _] at hh
    linarith

theorem conicGraphInput_dist (D E : BidiskWiener) : ‖conicGraphInput D-conicGraphInput E‖ ≤ ‖D-E‖/2 := by
  apply max_le
  · simp [conicGraphInput] <;> positivity
  · change ‖(1/2 : ℝ) • (bidiskVariables.2+D)-(1/2 : ℝ) • (bidiskVariables.2+E)‖ ≤ _
    rw [←smul_sub,add_sub_add_left_eq_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith

theorem conicGraphInput_eval (D : BidiskWiener) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    (wienerEval (conicGraphInput D).1 z,wienerEval (conicGraphInput D).2 z) =
      (z.1/2,(z.2+wienerEval D z)/2) := by
  have H := pairCharacter_variables hz
  have h₀ : wienerCharacter z hz bidiskVariables.1 = z.1 := congrArg Prod.fst H
  have h₁ : wienerCharacter z hz bidiskVariables.2 = z.2 := congrArg Prod.snd H
  ext1 <;> simp only [conicGraphInput, ←wienerCharacter_eval _ hz, map_smul, map_add,
    Complex.real_smul, h₀, h₁] <;> push_cast <;> ring

/-- The two arguments already include the signed scalar divisors. The shifts
supply the factors `Y²` and `Y` in the extended stationary equation. -/
theorem conic_graph_fixed_point (F G : BidiskWiener) (hsmall : ‖F‖+‖G‖ ≤ 1/8) :
    ∃ D : BidiskWiener, ‖D‖ ≤ ‖F‖+‖G‖ ∧
      D = wienerShift (0,2) (wienerSubst F (conicGraphInput D)) +
          wienerShift (0,1) (wienerSubst G (conicGraphInput D)) := by
  let T (D : BidiskWiener) := wienerShift (0,2) (wienerSubst F (conicGraphInput D)) +
    wienerShift (0,1) (wienerSubst G (conicGraphInput D))
  let B : Set BidiskWiener := closedBall 0 (1/2)
  have hshift (i) (v : BidiskWiener) : ‖wienerShift i v‖ ≤ ‖v‖ :=
    ((wienerShift i).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (wienerShift_norm i))
  have hT (D : BidiskWiener) (hD : D ∈ B) : ‖T D‖ ≤ ‖F‖+‖G‖ := by
    have H := (conicGraphInput_norm (mem_closedBall_zero_iff.mp hD)).trans (by norm_num : (3/4 : ℝ) ≤ 1)
    exact (norm_add_le ..).trans (add_le_add ((hshift _ _).trans (wienerSubst_norm F H))
      ((hshift _ _).trans (wienerSubst_norm G H)))
  have hm : MapsTo T B B := fun D hD ↦ mem_closedBall_zero_iff.mpr ((hT D hD).trans (by linarith))
  have hc : ContractingWith (1/2 : NNReal) (hm.restrict T B B) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have hsub (I : BidiskWiener) (k) :
        ‖wienerShift k (wienerSubst I (conicGraphInput x.val))-
          wienerShift k (wienerSubst I (conicGraphInput y.val))‖ ≤ (4*‖x.val-y.val‖)*‖I‖ := by
      rw [←map_sub]
      apply (hshift _ _).trans
      apply (wienerSubst_lipschitz (q := (3/4 : ℝ)) (by norm_num) (by norm_num)
        (conicGraphInput_norm (mem_closedBall_zero_iff.mp x.property))
        (conicGraphInput_norm (mem_closedBall_zero_iff.mp y.property)) I).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [show (1:ℝ)-3/4=1/4 by norm_num]
      linarith only [conicGraphInput_dist x.val y.val]
    change dist (T x.val) (T y.val) ≤ ((1/2 : NNReal):ℝ)*dist x.val y.val
    simp only [dist_eq_norm]
    simp only [T,add_sub_add_comm]
    apply (norm_add_le ..).trans
    apply (add_le_add (hsub F (0,2)) (hsub G (0,1))).trans
    have H := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 4*‖x.val-y.val‖ by positivity)
    norm_num
    linarith only [H]
  obtain ⟨D,hD,hfix,_⟩ := hc.exists_fixedPoint' (f := T) isClosed_closedBall.isComplete hm
    (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1/2)) (edist_ne_top _ _)
  have he : T D = D := hfix
  exact ⟨D,he ▸ hT D hD,he.symm⟩

/-- The input series are the pure and mixed perturbation derivatives on
the double-size bidisk. On `xy=-a` the output solves the original normal
stationary equation, with a bound uniform in the neck parameter. -/
theorem hyperbola_stationary_lift (F G : BidiskWiener) {a : ℝ} (ha : a ≠ 0)
    (hsmall : ‖F‖/a^2+‖G‖/|a| ≤ 1/4) :
    ∃ D : BidiskWiener, ‖D‖ ≤ (‖F‖/a^2+‖G‖/|a|)/2 ∧
      ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → x*y = -(a:ℂ) →
        let d := wienerEval D (x,y)
        let z := (x/2,(y+d)/2)
        2*x^2*d+wienerEval F z+x*wienerEval G z = 0 := by
  let f := (-(1/(2*a^2))) • F
  let g := (1/(2*a)) • G
  have hb : ‖f‖+‖g‖ = (‖F‖/a^2+‖G‖/|a|)/2 := by
    simp [f,g,norm_smul,Real.norm_eq_abs,abs_mul,abs_div,abs_of_nonneg (sq_nonneg a)]
    ring
  obtain ⟨D,hD,he⟩ := conic_graph_fixed_point f g (by rw [hb]; linarith)
  refine ⟨D,hD.trans_eq hb,?_⟩
  intro x y hx hy heq d z
  have hz : ‖(x,y)‖ ≤ 1 := max_le hx hy
  have hn := (conicGraphInput_norm (hD.trans (by rw [hb]; linarith))).trans (by norm_num : (3/4:ℝ) ≤ 1)
  have hp := congrArg (wienerCharacter (x,y) hz) he
  rw [map_add,wienerCharacter_eval,wienerCharacter_eval,wienerCharacter_eval,
    wienerEval_shift _ _ hz,wienerEval_shift _ _ hz,
    wienerSubst_eval _ hn hz,wienerSubst_eval _ hn hz,conicGraphInput_eval D hz] at hp
  have hz' : ‖z‖ ≤ 1 := by
    rw [show z = (wienerEval (conicGraphInput D).1 (x,y),wienerEval (conicGraphInput D).2 (x,y)) from
      (conicGraphInput_eval D hz).symm]
    exact max_le ((wienerEval_norm _ hz).trans ((le_max_left ..).trans hn))
      ((wienerEval_norm _ hz).trans ((le_max_right ..).trans hn))
  change d = bidiskMonomial (0,2) (x,y)*wienerEval f z+bidiskMonomial (0,1) (x,y)*wienerEval g z at hp
  simp only [bidiskMonomial,pow_zero,pow_one,one_mul,f,g,←wienerCharacter_eval _ hz',map_smul,
    Complex.real_smul] at hp
  simp only [wienerCharacter_eval] at hp
  rw [hp]
  push_cast
  field_simp [ha]
  linear_combination (norm := ring) (-(x*y)+(a:ℂ)) * (wienerEval F z) * heq +
    x * (a:ℂ) * (wienerEval G z) * heq

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
