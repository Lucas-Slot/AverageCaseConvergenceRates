import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerPerturbation

/-! A canonical, Lipschitz choice of the perturbed right inverse along
the quartic homotopy. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def neumannResolvent (D : E →L[ℝ] E) := ∑' i : ℕ, (-D)^i

theorem neumannResolvent_inverse (D : E →L[ℝ] E) (hd : ‖D‖ ≤ 1/2) :
    (1+D)*neumannResolvent D=1 ∧ neumannResolvent D*(1+D)=1 ∧ ‖neumannResolvent D‖ ≤ 2 := by
  have hn : ‖-D‖ < 1 := by rw [norm_neg]; linarith
  have h := tsum_geometric_le_of_norm_lt_one (-D) hn
  rw [norm_neg] at h
  have h₁ : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hi : (1-‖D‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0 < 1-‖D‖)]; linarith
  exact ⟨by simpa only [neumannResolvent,sub_neg_eq_add] using mul_neg_geom_series (-D) hn,
    by simpa only [neumannResolvent,sub_neg_eq_add] using geom_series_mul_neg (-D) hn,
    by dsimp [neumannResolvent]; linarith⟩

theorem neumannResolvent_lipschitz (D J : E →L[ℝ] E) (hD : ‖D‖ ≤ 1/2) (hJ : ‖J‖ ≤ 1/2) :
    ‖neumannResolvent D - neumannResolvent J‖ ≤ 4*‖D-J‖ := by
  obtain ⟨_,hD',hnD⟩ := neumannResolvent_inverse D hD
  obtain ⟨hJ',_,hnJ⟩ := neumannResolvent_inverse J hJ
  have he : neumannResolvent D - neumannResolvent J =
      neumannResolvent D*(J-D)*neumannResolvent J := by
    rw [show J-D=(1+J)-(1+D) by abel,mul_sub,sub_mul,mul_assoc,hJ',hD',mul_one,one_mul]
  rw [he,norm_sub_rev D J]
  apply (norm_mul_le ..).trans
  apply ((mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))).trans
  calc _ ≤ (2*‖J-D‖)*2 := mul_le_mul (mul_le_mul_of_nonneg_right hnD (norm_nonneg _)) hnJ (norm_nonneg _) (by positivity)
       _ = _ := by ring

def wienerGradientChange (U V : BidiskWiener →L[ℝ] BidiskWiener)
    (e : BidiskWiener × BidiskWiener) : BidiskWiener →L[ℝ] BidiskWiener :=
  (wienerMul e.1).comp U + (wienerMul e.2).comp V

theorem wienerGradientChange_norm (U V : BidiskWiener →L[ℝ] BidiskWiener) {C : ℝ} (hC : 0 ≤ C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) (e : BidiskWiener × BidiskWiener) :
    ‖wienerGradientChange U V e‖ ≤ (2*C)*‖e‖ := by
  have H (v : BidiskWiener) : ‖wienerMul v‖ ≤ ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (wienerMul_bound v)
  have he (v : BidiskWiener) (hv : ‖v‖ ≤ ‖e‖) (T : BidiskWiener →L[ℝ] BidiskWiener) (ht : ‖T‖ ≤ C) :
      ‖(wienerMul v).comp T‖ ≤ ‖e‖*C :=
    ((wienerMul v).opNorm_comp_le T).trans (mul_le_mul ((H v).trans hv) ht (norm_nonneg _) (norm_nonneg _))
  apply (norm_add_le ..).trans
  linarith [he e.1 (le_max_left ..) U hU,he e.2 (le_max_right ..) V hV]

theorem wienerGradientChange_sub (U V : BidiskWiener →L[ℝ] BidiskWiener)
    (e b : BidiskWiener × BidiskWiener) :
    wienerGradientChange U V (e-b) = wienerGradientChange U V e-wienerGradientChange U V b := by
  ext1 x
  simp [wienerGradientChange,ContinuousLinearMap.comp_apply]
  abel

theorem wienerHomotopy_division {g₁ g₂ : BidiskWiener} (U V : BidiskWiener →L[ℝ] BidiskWiener)
    (hbase : ∀ F, wienerMul g₁ (U F)+wienerMul g₂ (V F)+wienerLow F=F)
    (e : BidiskWiener × BidiskWiener) (he : ‖wienerGradientChange U V e‖ ≤ 1/2) (H : BidiskWiener) :
    let F := neumannResolvent (wienerGradientChange U V e) H
    wienerMul (g₁+e.1) (U F)+wienerMul (g₂+e.2) (V F)+wienerLow F=H := by
  intro F
  have hid := (neumannResolvent_inverse _ he).1
  have hh := congrArg (fun J : BidiskWiener →L[ℝ] BidiskWiener ↦ J H) hid
  change F+(wienerMul e.1 (U F)+wienerMul e.2 (V F))=H at hh
  simp only [map_add,ContinuousLinearMap.add_apply]
  calc _ = (wienerMul g₁ (U F)+wienerMul g₂ (V F)+wienerLow F) +
          (wienerMul e.1 (U F)+wienerMul e.2 (V F)) := by abel
       _ = _ := by rw [hbase]; exact hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
