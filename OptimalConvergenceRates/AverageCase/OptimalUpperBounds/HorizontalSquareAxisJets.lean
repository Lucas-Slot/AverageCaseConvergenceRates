import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalWienerAxisCoefficients

/-! Four horizontal coefficient identities for a finite sum of analytic squares.
A small perturbation of the fourth monomial makes their total error small in
the same Wiener norm as horizontal division. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

abbrev FiniteAxisJets (ι : Type*) := Fin 6 → ι → ℝ

abbrev AxisJets := FiniteAxisJets (Fin 4)

variable {ι : Type*} [Fintype ι]

private def axisTerm (F : BidiskWiener) (k : ℕ) : ℝ := F (k,0)

def axisJets (F : ι → BidiskWiener) : FiniteAxisJets ι := fun k i ↦ axisTerm (F i) k

def wienerSquareSum (F : ι → BidiskWiener) : BidiskWiener := ∑ i, wienerMul (F i) (F i)

theorem wienerSquareSum_value (F : ι → BidiskWiener) {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    wienerEval (wienerSquareSum F) (x,y) = ∑ i, (wienerEval (F i) (x,y))^2 := by
  let e := wienerCharacter (x,y) (max_le hx hy)
  change e (∑ i, wienerMul (F i) (F i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa [e,wienerCharacter_eval,pow_two] using wienerEval_mul (F i) (F i) (max_le hx hy)

theorem wienerSquareSum_norm_card (F : ι → BidiskWiener) {M : ℝ} (hF : ∀ i, ‖F i‖ ≤ M) :
    ‖wienerSquareSum F‖ ≤ (Fintype.card ι : ℝ)*M^2 := by
  refine (norm_sum_le ..).trans ?_
  calc _ ≤ ∑ _i : ι, M^2 := Finset.sum_le_sum fun i _ ↦
         (wienerMul_bound _ _).trans (by rw [sq]; exact mul_le_mul (hF i) (hF i) (norm_nonneg _) ((norm_nonneg _).trans (hF i)))
       _ = _ := by simp

theorem wienerSquareSum_norm (F : Fin 4 → BidiskWiener) {M : ℝ} (hF : ∀ i, ‖F i‖ ≤ M) :
    ‖wienerSquareSum F‖ ≤ 4*M^2 := by simpa using wienerSquareSum_norm_card F hF

theorem axisJets_norm (F : ι → BidiskWiener) {M : ℝ} (hM : 0 ≤ M) (hF : ∀ i, ‖F i‖ ≤ M) :
    ‖axisJets F‖ ≤ M :=
  (pi_norm_le_iff_of_nonneg hM).mpr fun k ↦ (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦
    (lp.norm_apply_le_norm (by norm_num : (1:ENNReal) ≠ 0) _ _).trans (hF i)

/-- The coefficients of horizontal orders zero, two, four and five. -/
def squareMoments (g : FiniteAxisJets ι) : Fin 4 → ℝ :=
  ![g 0 ⬝ᵥ g 0, 2*(g 0 ⬝ᵥ g 2)+g 1 ⬝ᵥ g 1,
    2*(g 0 ⬝ᵥ g 4)+2*(g 1 ⬝ᵥ g 3)+g 2 ⬝ᵥ g 2,
    2*(g 0 ⬝ᵥ g 5)+2*(g 1 ⬝ᵥ g 4)+2*(g 2 ⬝ᵥ g 3)]

def momentOrders : Fin 4 → ℕ := ![0,2,4,5]

def targetMoments : Fin 4 → ℝ := ![0,0,1,0]

def axisMomentError (g : FiniteAxisJets ι) := ‖squareMoments g-targetMoments‖

theorem axisMomentError_continuous : Continuous (axisMomentError (ι := ι)) := by
  change Continuous (fun g : FiniteAxisJets ι ↦ ‖squareMoments g-targetMoments‖)
  apply Continuous.norm
  apply Continuous.sub _ continuous_const
  apply continuous_pi
  intro i
  fin_cases i <;> simp [squareMoments,dotProduct] <;> fun_prop

theorem squareMoments_coeff (F : ι → BidiskWiener) (k : Fin 4) :
    squareMoments (axisJets F) k = wienerSquareSum F (momentOrders k,0) := by
  have hc (n : ℕ) : wienerSquareSum F (n,0) = ∑ i : ι, ∑ j ∈ Finset.range (n+1),
      axisTerm (F i) j * axisTerm (F i) (n-j) := by
    change wienerCoefficient (n,0) (∑ i, wienerMul (F i) (F i)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ axis_product_coefficient _ _ _)
  rw [hc]
  fin_cases k <;> norm_num [squareMoments,momentOrders,dotProduct,axisJets,Finset.sum_range_succ,
    Finset.mul_sum,←Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

theorem axisMomentError_le (F : ι → BidiskWiener) :
    axisMomentError (axisJets F) ≤ ‖wienerAxis true (wienerSquareSum F)-seriesMonomial (4,0)‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  have H := lp.norm_apply_le_norm (by norm_num : (1:ENNReal) ≠ 0)
    (wienerAxis true (wienerSquareSum F)-seriesMonomial (4,0)) (momentOrders k,0)
  rw [lp.coeFn_sub,Pi.sub_apply,axis_projection_coefficient] at H
  have ht : (seriesMonomial (4,0) : BidiskWiener) (momentOrders k,0) = targetMoments k := by
    fin_cases k <;> norm_num [targetMoments,momentOrders,seriesMonomial,lp.coeFn_single,Pi.single_apply]
  simpa only [Pi.sub_apply,squareMoments_coeff,if_true,ht] using H

/-- At the fourfold-root model the first two factor rows vanish, the second
order row is a real unit vector and the cubic row is orthogonal to it. -/
theorem jets_of_zero_moment_error {g : FiniteAxisJets ι} (h : axisMomentError g=0) :
    g 0=0 ∧ g 1=0 ∧ g 2 ⬝ᵥ g 2=1 ∧ g 3 ⬝ᵥ g 2=0 := by
  have he : squareMoments g=targetMoments := sub_eq_zero.mp (norm_eq_zero.mp h)
  have hz {v : ι → ℝ} (hv : v ⬝ᵥ v=0) : v=0 := by
    funext i
    have H := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦
      mul_self_nonneg (v j))).mp hv i (Finset.mem_univ _)
    exact (mul_self_eq_zero.mp H)
  have h₀ : g 0=0 := hz (congrFun he 0)
  have h₁ : g 1=0 := hz (by simpa [squareMoments,targetMoments,h₀] using congrFun he 1)
  have h₂ : g 2 ⬝ᵥ g 2=1 := by simpa [squareMoments,targetMoments,h₀,h₁] using congrFun he 2
  have h₅ : 2*(g 2 ⬝ᵥ g 3)=0 := by simpa [squareMoments,targetMoments,h₀,h₁] using congrFun he 3
  exact ⟨h₀,h₁,h₂,by rw [dotProduct_comm]; linarith⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
