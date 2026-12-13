import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RootConditionedDivision

/-! A root test for exact local squares of the actual planar objective. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem quartic_of_distinct_roots (q : ℝ[X]) (z : Fin 4 → ℂ) (hinj : Function.Injective z)
    (he : q.map Complex.ofRealHom=Lagrange.nodal univ z) : q.natDegree=4 ∧ Squarefree q := by
  have hd := natDegree_map_eq_of_injective Complex.ofRealHom.injective q
  rw [he,Lagrange.natDegree_nodal] at hd
  have hsep : q.Separable := (separable_map Complex.ofRealHom).mp (by
    rw [he]; exact separable_prod_X_sub_C_iff.mpr hinj)
  exact ⟨by simpa using hd.symm,PerfectField.separable_iff_squarefree.mp hsep⟩

set_option maxHeartbeats 600000 in
theorem regular_quartic_root_scale {K D R : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hR : 1 ≤ R) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧
      ∀ (P : StoppingInput 2) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ),
        P.K ≤ K → HasFPowerSeriesAt P.f p 0 →
        ∀ {B h : ℝ}, 0 ≤ B → 0 < h → h ≤ 1 → B/P.L ≤ η^2*h^2 →
        (∀ (i : Fin 4) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) i| ≤ B^(4-i.val)) →
        (∀ x : Fin 2 → ℝ, h*‖x‖^4 ≤ directionalCoeff p (realSlice x) 4) →
        ∀ z : Fin 4 → ℂ, Function.Injective z → (∀ i, ‖z i‖ ≤ R) →
        (realBinaryRow p 4).map Complex.ofRealHom=Lagrange.nodal univ z →
        (1+quarticRootCost z)*h ≤ D →
        ∃ m ≤ 6, LocalSquareFactors P.f ((η*h*P.L)/4) 0 ((η*h*P.L)^4*(1296*(K+1))) m := by
  obtain ⟨C,hC,H⟩ := root_conditioned_division hR
  obtain ⟨η,hη,hη',hs⟩ := regular_quartic_scale hK (mul_nonneg hC.le hD)
  refine ⟨η,hη,hη',?_⟩
  intro P p hPK hp B h hB hh hh₁ hBL hj hfloor z hinj hz hq hcost
  let q := realBinaryRow p 4
  have he : q.map Complex.ofRealHom=Lagrange.nodal univ z := hq
  obtain ⟨hd,hsep⟩ := quartic_of_distinct_roots q z hinj he
  obtain ⟨U,V,hU,hV,hdiv⟩ := H q z hd hsep hinj hz he
  have hC' : 0 < C*(1+quarticRootCost z) := mul_pos hC (by linarith [quarticRootCost_nonneg z])
  exact hs P p hPK hp hB hh hh₁ hBL hj hfloor hC' (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcost hC.le)
    U V hU hV hdiv

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
