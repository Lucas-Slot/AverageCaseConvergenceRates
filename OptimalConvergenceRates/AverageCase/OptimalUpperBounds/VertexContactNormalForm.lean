import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexCharacteristicIdentity

/-! A unit-time contact normal form with a controlled coordinate map and
scalar logarithm. Its error decays geometrically with the retained degree. -/

noncomputable section
open Set Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem VertexFlowDomain.radius_small {d : VertexPencilData} {N : ℕ} {K η a : ℝ}
    (h : VertexFlowDomain d N K η a) : a ≤ 1/1024 := by
  have hη : 0 ≤ η := by linarith only [h.radius_pos,h.radius_mixed]
  have hk := le_mul_of_one_le_left hη (one_le_pow₀ (n := 2) h.one_le)
  linarith only [hk,h.tolerance,h.radius_mixed]

theorem vertex_contact_normal_form {d : VertexPencilData} {N : ℕ} {K η a : ℝ}
    (h : VertexFlowDomain d N K η a) (hC : HasWienerGradient (wienerEval d.C) (d.Cx,0))
    (hE : HasWienerGradient (wienerEval d.E) (d.Ex,d.Ey)) :
    ∃ s : VertexParameters N, ‖s‖ ≤ a ∧ ∃ A : BidiskWiener, ‖A‖ ≤ a ∧
      ∃ Y : WienerPair, ‖Y-(1/2 : ℝ) • bidiskVariables‖ ≤ a ∧
      ∀ z : ℂ × ℂ, ∀ hz : ‖z‖ ≤ 1,
        ‖Complex.exp (wienerEval A z)*wienerEval (d.current 1 s).series (pairCharacter z hz Y) -
          wienerEval d.series ((1/2 : ℝ) • z)‖ ≤ Real.exp 1*(3/4)^(N+3)*a := by
  obtain ⟨γ,h₀,H⟩ := vertex_parameter_flow h
  let V (t : ℝ) := (d.current t (γ t)).velocity d.E
  let W (t : ℝ) := (V t).characteristic
  have hW : ContinuousOn W (Icc 0 1) := by
    intro t ht
    obtain ⟨_,hs,hd⟩ := H t ht
    let J (p : ℝ × VertexParameters N) := (d.current p.1 p.2).velocity d.E
    have hr : VertexVelocity.RegularAt J (t,γ t) := h.velocity_regular ht hs
    have hc : ContinuousWithinAt (fun u ↦ (u,γ u)) (Icc 0 1) t := continuousWithinAt_id.prodMk hd.continuousWithinAt
    exact (hr.factor.continuousAt.comp_continuousWithinAt (f := fun u ↦ (u,γ u)) hc).prodMk
      ((hr.x.continuousAt.comp_continuousWithinAt (f := fun u ↦ (u,γ u)) hc).prodMk (hr.y.continuousAt.comp_continuousWithinAt (f := fun u ↦ (u,γ u)) hc))
  have hw (t : ℝ) (ht : t ∈ Icc 0 1) : ‖W t‖ ≤ a := by
    obtain ⟨_,_,_,_,_,_,ha,hx,hy,_⟩ := h.velocity_bounds ht (H t ht).2.1
    let B := vertexWeight d.t d.E
    have hB := vertexWeight_nonneg h.height_pos.le d.E
    have hk : K ≤ K^2 := by nlinarith only [h.one_le,sq_nonneg (K-1)]
    have hb (m : ℝ) (hm : m ≤ 72*K^2) : m*B/d.t ≤ a :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hB) h.height_pos.le).trans h.speed
    exact max_le (ha.trans (hb _ (by nlinarith only [hk,sq_nonneg K])))
      (max_le (hx.trans (hb _ (by nlinarith only [hk,sq_nonneg K])))
        (hy.trans (hb _ (by nlinarith only [sq_nonneg K]))))
  let Z := (1/2 : ℝ) • bidiskVariables
  have hZ : ‖Z‖ ≤ 1/2 := by simp [Z,norm_smul,bidiskVariables_norm]
  obtain ⟨G,hG₀,hG⟩ := contact_characteristic_flow W hW h.radius_pos.le
    (h.radius_small.trans (by norm_num)) hw Z hZ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hi : d.current 0 (0 : VertexParameters N) = d := by
    cases d
    simp [VertexPencilData.current,vertexParameterPolynomial,vertexParameterDerivative]
  refine ⟨γ 1,(H 1 h1).2.1,(G 1).1,by simpa using (hG 1 h1).1,
    (G 1).2,by simpa only [Z,mul_one] using (hG 1 h1).2.1,?_⟩
  intro z hz
  have he := vertex_characteristic_error h hC hE γ G (fun t ht ↦ (H t ht).2) (fun t ht ↦ by
    obtain ⟨hA,_,hy,hd⟩ := hG t ht
    exact ⟨hA.trans ((mul_le_of_le_one_right h.radius_pos.le ht.2).trans
      (h.radius_small.trans (by norm_num))),hy,hd⟩) z hz
  have hAZ : wienerEval 0 z = 0 := (wienerCharacter z hz).map_zero
  have hYZ : pairCharacter z hz Z = (1/2 : ℝ) • z := by rw [show Z = _ from rfl,map_smul,pairCharacter_variables]
  simpa only [h₀,hi,hG₀,hAZ,Complex.exp_zero,one_mul,hYZ] using he

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
