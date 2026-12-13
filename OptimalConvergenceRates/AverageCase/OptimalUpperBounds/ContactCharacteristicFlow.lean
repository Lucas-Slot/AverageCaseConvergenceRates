import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerConservation

/-! Simultaneous evolution of the spatial chart and the logarithm of the
contact unit in the bidisk Wiener space. -/

noncomputable section
open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def contactCharacteristicField (v : WienerFlowState) (p : WienerFlowState) : WienerFlowState :=
  (wienerSubst v.1 p.2,wienerSubst v.2.1 p.2,wienerSubst v.2.2 p.2)

private theorem component_norms (v : WienerFlowState) :
    ‖v.1‖ ≤ ‖v‖ ∧ ‖v.2.1‖ ≤ ‖v‖ ∧ ‖v.2.2‖ ≤ ‖v‖ :=
  ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..)⟩

theorem contact_characteristic_flow (V : ℝ → WienerFlowState) (hV : ContinuousOn V (Icc 0 1))
    {B : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 1/4) (hv : ∀ t ∈ Icc 0 1, ‖V t‖ ≤ B)
    (Z : WienerPair) (hZ : ‖Z‖ ≤ 1/2) :
    ∃ γ : ℝ → WienerFlowState, γ 0 = (0,Z) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(γ t).1‖ ≤ B*t ∧ ‖(γ t).2-Z‖ ≤ B*t ∧ ‖(γ t).2‖ ≤ 3/4 ∧
      HasDerivWithinAt γ (contactCharacteristicField (V t) (γ t)) (Icc 0 1) t := by
  let L : NNReal := ⟨B,hB⟩
  let K : NNReal := ⟨8*B,by positivity⟩
  let X₀ : WienerFlowState := (0,Z)
  have hbox (p : WienerFlowState) (hp : p ∈ closedBall X₀ (1/4 : ℝ)) : ‖p.2‖ ≤ 3/4 := by
    have hh := (le_max_right .. : ‖p.2-Z‖ ≤ ‖p-X₀‖).trans (mem_closedBall_iff_norm.mp hp)
    have h := norm_add_le (p.2-Z) Z
    rw [sub_add_cancel] at h
    linarith
  obtain ⟨γ,h₀,H⟩ := protected_unit_flow (fun t p ↦ contactCharacteristicField (V t) p) X₀
    (a := (1/4 : NNReal)) (L := L) (K := K) (by exact_mod_cast hB') (by
      intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro p hp q hq
      have hp' := hbox p (by simpa using hp)
      have hq' := hbox q (by simpa using hq)
      have hcomp (A : BidiskWiener) (hA : ‖A‖ ≤ ‖V t‖) :
          ‖wienerSubst A p.2-wienerSubst A q.2‖ ≤ (K : ℝ)*‖p-q‖ := by
        apply (wienerSubst_lipschitz (q := (3/4 : ℝ)) (by norm_num) (by norm_num) hp' hq' _).trans
        change _ ≤ (8*B)*‖p-q‖
        have hdist : ‖p.2-q.2‖ ≤ ‖p-q‖ := le_max_right ..
        have hh := mul_le_mul hdist (hA.trans (hv t ht)) (norm_nonneg _) (norm_nonneg _)
        linear_combination 8*hh
      obtain ⟨h₁,h₂,h₃⟩ := component_norms (V t)
      simp only [dist_eq_norm]
      exact max_le (hcomp _ h₁) (max_le (hcomp _ h₂) (hcomp _ h₃))) (by
      intro p hp
      have hp' := hbox p (by simpa using hp)
      let S := wienerSubstMap p.2 (hp'.trans (by norm_num))
      exact (S.continuous.comp_continuousOn hV.fst).prodMk
        ((S.continuous.comp_continuousOn hV.snd.fst).prodMk (S.continuous.comp_continuousOn hV.snd.snd)))
    (by
      intro t ht p hp
      have hp' := hbox p (by simpa using hp)
      have hsub (A : BidiskWiener) (hA : ‖A‖ ≤ ‖V t‖) : ‖wienerSubst A p.2‖ ≤ B :=
        (wienerSubst_norm _ (hp'.trans (by norm_num))).trans (hA.trans (hv _ ht))
      obtain ⟨h₁,h₂,h₃⟩ := component_norms (V t)
      exact max_le (hsub _ h₁) (max_le (hsub _ h₂) (hsub _ h₃)))
  refine ⟨γ,h₀,fun t ht ↦ ?_⟩
  obtain ⟨hmem,hder,hdrift⟩ := H t ht
  have ha := (le_max_left .. : ‖(γ t).1-0‖ ≤ ‖γ t-X₀‖).trans hdrift
  change ‖(γ t).1-0‖ ≤ B*t at ha
  exact ⟨by simpa only [sub_zero] using ha,(le_max_right ..).trans hdrift,hbox _ (by simpa using hmem),hder⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
