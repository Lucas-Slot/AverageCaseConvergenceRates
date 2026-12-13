import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ScaledTaylorRows

/-! The low polynomial and high tail in the normalized planar Taylor
expansion, with the two operator perturbation budgets used by the flow. -/

noncomputable section
open Set Metric Complex Polynomial Finset Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wienerGradient_smul {F : BidiskWiener} {G : WienerPair}
    (h : HasWienerGradient (wienerEval F) G) (a : ℝ) :
    HasWienerGradient (wienerEval (a • F)) (a • G) := by
  intro z hz
  have he (f : BidiskWiener) {x : ℂ × ℂ} (hx : ‖x‖ ≤ 1) :
      wienerEval (a • f) x = (a:ℂ)*wienerEval f x := (wienerCharacter x hx).map_smul a f
  have hloc : wienerEval (a • F) =ᶠ[𝓝 z] (fun x ↦ (a:ℂ)*wienerEval F x) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with x hx
    exact he _ (mem_ball_zero_iff.mp hx).le
  have hh := ((h z hz).const_mul (a:ℂ)).congr_of_eventuallyEq hloc
  convert hh using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [he _ hz.le]
  ring

theorem scaledTaylorTerm_gradient (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) (k : ℕ) :
    HasWienerGradient (wienerEval (scaledTaylorTerm p T k).1) (scaledTaylorTerm p T k).2 :=
  wienerGradient_smul (homogeneousWiener_gradient k (realBinaryRow p k)) _

def smallTaylorPart (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) : WienerFlowState :=
  ∑ i : Fin 4, scaledTaylorTerm p T i

def tailTaylorPart (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) : WienerFlowState :=
  ∑' j, scaledTaylorTerm p T (j+5)

theorem smallTaylorPart_estimate {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} {B T : ℝ}
    (hB : 0 ≤ B) (hT : 0 < T) (hBT : B/T ≤ 1)
    (h : ∀ (i : Fin 4) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) i| ≤ B^(4-i.val)) :
    ‖smallTaylorPart p T‖ ≤ 1728*(B/T) := by
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _i : Fin 4, 432*(B/T) := sum_le_sum fun i _ ↦ scaledTaylorTerm_low hB hT hBT h i
       _ = _ := by simp; ring

theorem tailTaylorPart_estimate (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L:ℝ) ≤ 1/8) :
    Summable (fun j ↦ ‖scaledTaylorTerm p T (j+5)‖) ∧ ‖tailTaylorPart p T‖ ≤ 2048*P.K*(T/P.L) := by
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (1024*P.K*(T/P.L))
  constructor
  · exact hs.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (scaledTaylorTerm_tail P hp hT hTL)
  · apply (tsum_of_norm_bounded hs (scaledTaylorTerm_tail P hp hT hTL)).trans_eq
    ring

theorem wienerGradient_sumStates {ι : Type*} (X : ι → WienerFlowState)
    (hX : Summable (fun i ↦ ‖X i‖)) (h : ∀ i, HasWienerGradient (wienerEval (X i).1) (X i).2) :
    HasWienerGradient (wienerEval (∑' i, X i).1) (∑' i, X i).2 := by
  let L := ContinuousLinearMap.fst ℝ BidiskWiener WienerPair
  let J := ContinuousLinearMap.snd ℝ BidiskWiener WienerPair
  have hG := hX.of_nonneg_of_le (fun i ↦ norm_nonneg (X i).2) (fun i ↦ le_max_right ..)
  have H := HasWienerGradient.tsum (L.summable hX.of_norm) hG h
  change HasWienerGradient (wienerEval (L (∑' i, X i))) (J (∑' i, X i))
  rwa [L.map_tsum hX.of_norm,J.map_tsum hX.of_norm]

theorem smallTaylorPart_gradient (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) :
    HasWienerGradient (wienerEval (smallTaylorPart p T).1) (smallTaylorPart p T).2 := by
  simpa only [smallTaylorPart,tsum_fintype] using wienerGradient_sumStates (fun i : Fin 4 ↦ scaledTaylorTerm p T i)
    (hasSum_fintype _).summable (fun i ↦ scaledTaylorTerm_gradient p T i)

theorem tailTaylorPart_gradient (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ)
    (hX : Summable (fun j ↦ ‖scaledTaylorTerm p T (j+5)‖)) :
    HasWienerGradient (wienerEval (tailTaylorPart p T).1) (tailTaylorPart p T).2 :=
  wienerGradient_sumStates _ hX (fun j ↦ scaledTaylorTerm_gradient p T (j+5))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
