import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseParameterFlow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ContactCharacteristicFlow

/-! Conservation through the transverse deformation up to the discarded
horizontal tail. There is no scalar integrating factor for this pencil. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_characteristic_derivative {d : TransversePencilData} {N : ℕ} {a : ℝ}
    (h : TransverseFlowDomain d N a) (hc : d.HasCoreGradient)
    (hE : HasWienerGradient (wienerEval d.E) (d.Ex,d.Ey))
    (γ : ℝ → TransverseParameters N) (G : ℝ → WienerFlowState) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hs : ‖γ t‖ ≤ a) (hG : ‖(G t).2‖ < 1)
    (hγ : HasDerivWithinAt γ (transverseParameterField d N t (γ t)) (Icc 0 1) t)
    (hdG : let V := d.velocity t (γ t)
      HasDerivWithinAt G (contactCharacteristicField V.characteristic (G t)) (Icc 0 1) t)
    (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) :
    let y u := pairCharacter z hz (G u).2
    let V := d.velocity t (γ t)
    HasDerivWithinAt (fun u ↦ wienerEval (d.current u (γ u)) (y u))
      (-wienerEval (V.low-transverseCutoff N V.low) (y t)) (Icc 0 1) t := by
  intro y V
  have hn := (pairCharacter_norm hz (G t).2).trans_lt hG
  change ‖y t‖ < 1 at hn
  let e := wienerCharacter (y t) hn.le
  let P := transverseHorizontalColumn d.t d.c₀ d.c₁ d.D+d.errorX t (γ t)
  let Q := transverseVerticalColumn d.t+d.errorY t (γ t)
  let X := (1/2 : ℝ) • V.x
  let Y := (1/2 : ℝ) • V.y
  have hy : HasDerivWithinAt y (e X,e Y) (Icc 0 1) t := by
    have hh := ((pairCharacter z hz).comp (ContinuousLinearMap.snd ℝ BidiskWiener WienerPair)).hasFDerivAt.comp_hasDerivWithinAt t hdG
    change HasDerivWithinAt y (wienerEval (wienerSubst X (G t).2) z,wienerEval (wienerSubst Y (G t).2) z)
      (Icc 0 1) t at hh
    rwa [wienerSubst_eval _ hG.le hz,wienerSubst_eval _ hG.le hz] at hh
  have hd := (h.velocity_bounds ht hs).1
  change wienerMul P V.x+wienerMul Q V.y+V.low = d.E at hd
  have hh := congrArg e hd
  have hm (p q : BidiskWiener) : e (wienerMul p q) = e p*e q := wienerEval_mul _ _ hn.le
  simp only [map_add,hm] at hh
  have H := wiener_moving_path (P := fun u ↦ d.current u (γ u))
    (transverse_current_time_derivative h.positive hγ) hy hn
    ((2 : ℝ) • P,(2 : ℝ) • Q) (d.current_gradient hc hE t (γ t))
  convert! H using 1
  change -e (V.low-transverseCutoff N V.low) =
    e (transverseCutoff N V.low-d.E) + (e ((2 : ℝ) • P)*e X+e ((2 : ℝ) • Q)*e Y)
  simp only [X,Y,map_sub,map_smul,Complex.real_smul]
  push_cast
  linear_combination -hh

theorem transverse_characteristic_error {d : TransversePencilData} {N : ℕ} {a : ℝ}
    (h : TransverseFlowDomain d N a) (hc : d.HasCoreGradient)
    (hE : HasWienerGradient (wienerEval d.E) (d.Ex,d.Ey))
    (γ : ℝ → TransverseParameters N) (G : ℝ → WienerFlowState)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ a ∧
      HasDerivWithinAt γ (transverseParameterField d N t (γ t)) (Icc 0 1) t)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ‖(G t).2‖ ≤ 3/4 ∧
      HasDerivWithinAt G (contactCharacteristicField (d.velocity t (γ t)).characteristic (G t)) (Icc 0 1) t)
    (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) :
    let value t := wienerEval (d.current t (γ t)) (pairCharacter z hz (G t).2)
    ‖value 1-value 0‖ ≤ (3/4)^(N+3)*a := by
  intro value
  let L t := (d.velocity t (γ t)).low
  let rate t := -wienerEval (L t-transverseCutoff N (L t)) (pairCharacter z hz (G t).2)
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt value (rate t) (Icc 0 1) t :=
    transverse_characteristic_derivative h hc hE γ G ht (hγ t ht).1 ((hG t ht).1.trans_lt (by norm_num))
      (hγ t ht).2 (hG t ht).2 z hz
  apply norm_image_sub_le_of_norm_deriv_le_segment_01' hd
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.le⟩
  have he := h.velocity_bounds ht' (hγ t ht').1
  have hL : transverseLow (L t) = L t := he.2.1
  have hZ := (hG t ht').1
  have hZ' := hZ.trans (by norm_num : (3 : ℝ)/4 ≤ 1)
  have hl : ‖wienerLine (L t)‖ ≤ a :=
    (wienerLine.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) wienerLine_norm).trans
      ((le_add_of_nonneg_right (div_nonneg (norm_nonneg _) h.positive.le)).trans
        (he.2.2.2.2.2.trans h.speed)))
  let P := wienerLine (L t)
  have herr := vertex_cutoff_tail (N+2) P (wienerLine_retract _) hZ' ((le_max_left ..).trans hZ) (by norm_num)
  change ‖-wienerEval (L t-transverseCutoff N (L t)) (wienerEval (G t).2.1 z,wienerEval (G t).2.2 z)‖ ≤ _
  rw [norm_neg,transverse_cutoff_tail_eq N _ hL,← wienerSubst_eval _ hZ' hz]
  exact (wienerEval_norm _ hz).trans (herr.trans (mul_le_mul_of_nonneg_left hl (by positivity)))

theorem transverse_normal_form {d : TransversePencilData} {N : ℕ} {a : ℝ}
    (h : TransverseFlowDomain d N a) (hc : d.HasCoreGradient)
    (hE : HasWienerGradient (wienerEval d.E) (d.Ex,d.Ey)) :
    ∃ s : TransverseParameters N, ‖s‖ ≤ a ∧ ∃ Y : WienerPair,
      ‖Y-(1/2 : ℝ) • bidiskVariables‖ ≤ 1/1024 ∧
      ∀ z : ℂ × ℂ, ∀ hz : ‖z‖ ≤ 1,
        ‖wienerEval (d.core+transversePolynomial N d.t s) (pairCharacter z hz Y) -
          wienerEval (d.core+d.E) ((1/2 : ℝ) • z)‖ ≤ (3/4)^(N+3)*a := by
  obtain ⟨γ,h₀,H⟩ := transverse_parameter_flow h
  let W (t : ℝ) := (d.velocity t (γ t)).characteristic
  have hW : ContinuousOn W (Icc 0 1) := by
    intro t ht
    obtain ⟨hs,hd⟩ := H t ht
    have hr := h.velocity_regular (z := (t,γ t)) ht hs
    have hv : ContinuousWithinAt (fun u ↦ (u,γ u)) (Icc 0 1) t := continuousWithinAt_id.prodMk hd.continuousWithinAt
    have hx := hr.x.continuousAt.comp_continuousWithinAt (f := fun u ↦ (u,γ u)) hv
    have hy := hr.y.continuousAt.comp_continuousWithinAt (f := fun u ↦ (u,γ u)) hv
    exact continuousWithinAt_const.prodMk (((continuousWithinAt_const (b := (1/2 : ℝ))).smul hx).prodMk (((continuousWithinAt_const (b := (1/2 : ℝ))).smul hy)))
  let Z := (1/2 : ℝ) • bidiskVariables
  have hZ : ‖Z‖ ≤ 1/2 := by simp [Z,norm_smul,bidiskVariables_norm]
  obtain ⟨G,hG₀,hG⟩ := contact_characteristic_flow W hW (B := 1/1024) (by norm_num) (by norm_num)
    (fun u hu ↦ h.characteristic_bound hu (H u hu).1) Z hZ
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨γ 1,(H 1 h1).1,(G 1).2,by simpa only [Z,mul_one] using (hG 1 h1).2.1,?_⟩
  intro z hz
  have hh := transverse_characteristic_error h hc hE γ G H (fun u hu ↦ (hG u hu).2.2) z hz
  have hYZ : pairCharacter z hz Z = (1/2 : ℝ) • z := by rw [show Z = _ from rfl,map_smul,pairCharacter_variables]
  simpa only [h₀,hG₀,hYZ,TransversePencilData.current,sub_self,zero_smul,add_zero,sub_zero,
    one_smul,map_zero] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
