import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerSubstitution
import Mathlib.Topology.MetricSpace.Contracting

/-! A small perturbation of the half-size bidisk coordinate map covers the
real quarter disk. The right inverse itself has real Wiener coefficients. -/

noncomputable section
open Set Metric Complex
open scoped NNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def bidiskVariables : BidiskWiener × BidiskWiener :=
  (seriesMonomial (1,0), seriesMonomial (0,1))

theorem bidiskVariables_norm : ‖bidiskVariables‖ = 1 := by
  simp [bidiskVariables, Prod.norm_def]

def pairCharacter (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) :
    (BidiskWiener × BidiskWiener) →L[ℝ] (ℂ × ℂ) :=
  (wienerCharacter z hz).prodMap (wienerCharacter z hz)

theorem pairCharacter_norm {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) (W : BidiskWiener × BidiskWiener) :
    ‖pairCharacter z hz W‖ ≤ ‖W‖ :=
  max_le ((wienerEval_norm _ hz).trans (le_max_left ..)) ((wienerEval_norm _ hz).trans (le_max_right ..))

theorem pairCharacter_variables {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    pairCharacter z hz bidiskVariables = z := by
  ext1 <;> simp [pairCharacter,bidiskVariables,wienerCharacter,bidiskMonomial]

theorem wienerEval_real (F : BidiskWiener) (x y : ℝ) :
    ∃ r : ℝ, wienerEval F (x,y) = r := by
  refine ⟨∑' i : ℕ × ℕ, F i * (x^i.1*y^i.2),?_⟩
  simp [wienerEval,bidiskMonomial,Complex.ofReal_tsum,Complex.real_smul]

theorem wiener_coordinate_right_inverse (E A : BidiskWiener × BidiskWiener)
    (hE : ‖E‖ ≤ 1/256) (hA : ‖A‖ ≤ 1/4) :
    ∃ W : BidiskWiener × BidiskWiener, ‖W‖ ≤ 3/4 ∧
      (1/2 : ℝ) • W + (wienerSubst E.1 W, wienerSubst E.2 W) = A := by
  let S (X : BidiskWiener × BidiskWiener) := (wienerSubst E.1 X,wienerSubst E.2 X)
  let T (X : BidiskWiener × BidiskWiener) := (2 : ℝ) • (A-S X)
  let B : Set (BidiskWiener × BidiskWiener) := closedBall 0 (3/4)
  have he {X : BidiskWiener × BidiskWiener} (hX : X ∈ B) : ‖S X‖ ≤ ‖E‖ := by
    have hh := (mem_closedBall_zero_iff.mp hX).trans (by norm_num : (3/4 : ℝ) ≤ 1)
    exact max_le ((wienerSubst_norm _ hh).trans (le_max_left ..)) ((wienerSubst_norm _ hh).trans (le_max_right ..))
  have hm : MapsTo T B B := by
    intro X hX
    apply mem_closedBall_zero_iff.mpr
    dsimp only [T]
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [norm_sub_le A (S X),he hX]
  have hc : ContractingWith (1/2 : NNReal) (hm.restrict T B B) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun X Y ↦ ?_⟩
    have hh (F : BidiskWiener) (hF : ‖F‖ ≤ ‖E‖) :
        ‖wienerSubst F X.val - wienerSubst F Y.val‖ ≤ (8*‖X.val-Y.val‖)*‖E‖ := by
      apply (wienerSubst_lipschitz (q := (3/4:ℝ)) (by norm_num) (by norm_num)
        (mem_closedBall_zero_iff.mp X.property) (mem_closedBall_zero_iff.mp Y.property) F).trans
      rw [show (1:ℝ)-3/4=1/4 by norm_num,div_div_eq_mul_div]
      apply mul_le_mul _ hF (norm_nonneg _) (by positivity)
      ring_nf
      exact le_rfl
    have hn : ‖S X.val-S Y.val‖ ≤ (8*‖X.val-Y.val‖)*‖E‖ :=
      max_le (hh E.1 (le_max_left ..)) (hh E.2 (le_max_right ..))
    change dist (T X.val) (T Y.val) ≤ ((1/2 : NNReal):ℝ)*dist X.val Y.val
    simp only [dist_eq_norm,T]
    rw [← smul_sub,sub_sub_sub_cancel_left,norm_smul,norm_sub_rev,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hE (norm_nonneg (X.val-Y.val)),norm_nonneg (X.val-Y.val)]
  obtain ⟨W,hW,hw,_⟩ := hc.exists_fixedPoint' (f := T) isClosed_closedBall.isComplete hm
    (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 3/4)) (edist_ne_top _ _)
  have heq : (2:ℝ) • (A-S W) = W := hw
  refine ⟨W,mem_closedBall_zero_iff.mp hW,?_⟩
  change (1/2:ℝ) • W+S W=A
  calc (1/2:ℝ) • W+S W = (1/2:ℝ) • ((2:ℝ) • (A-S W))+S W := by rw [heq]
       _ = A := by rw [smul_smul]; norm_num

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
