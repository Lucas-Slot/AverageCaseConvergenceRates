import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GrowthRadii

/-! A quantitative real growth minimum anywhere in the sampling disk
gives exact squares on the prescribed target disk, with uniform amplitude. -/

noncomputable section
open Set Metric Complex MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem disk_growth_certificate {T F : ℝ} (hT : 0 ≤ T) (hF : 0 ≤ F) :
    ∃ D C V : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ 0 < V ∧ ∀ {f : (Fin 2 → ℂ) → ℂ} {ε K κ : ℝ},
      0 ≤ ε → 0 ≤ K → 0 < κ → κ ≤ 1 → C*(ε+K) ≤ κ →
      (∀ z, ‖z‖ ≤ D → AnalyticAt ℂ f z) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ D → (f (realSlice x)).im=0) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 2*T → (f (realSlice x)).re ≤ F) →
      (∀ a : Fin 2 → ℝ, ‖a‖ ≤ D → ∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 4 ∧
        (∀ x, -(ε*(1+squaredDistance a x)^2) ≤ eval x p) ∧
        ∀ z, ‖z-realSlice a‖ ≤ D → ‖f z-complexPolynomialValue p z‖ ≤ K*‖z-realSlice a‖^5) →
      (∃ a : Fin 2 → ℝ, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ D → κ*squaredDistance a x ≤ (f (realSlice x)).re) →
      ∃ m ≤ 8, LocalSquareFactors f T 0 V m := by
  obtain ⟨A,L₀,L,R,C,hA,hL₀,hL,hR,hC,hfar,h₀,h₁,hwide,H⟩ := growth_radii hT
  let D := A+R
  let W := 1+F+R^5+5*(2*R^2)^2
  let V := (9*W)^2+5*(T+A)^2+3
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hTD : T ≤ D := by dsimp [D]; linarith
  have hRD : R ≤ D := by dsimp [D]; linarith
  have hAD : A ≤ D := by dsimp [D]; linarith
  refine ⟨D,C,V,hD,hC,hV,?_⟩
  intro f ε K κ hε hK hκ hκ' hsmall hf hr hbound hQ hg
  obtain ⟨a,ha⟩ := hg
  obtain ⟨HK,H₅,Hin,Hout⟩ := H hε hK hκ hsmall
  have htot := (le_mul_of_one_le_left (add_nonneg hε hK) hC).trans (hsmall.trans hκ')
  have he' : ε ≤ 1 := by linarith only [htot,hK]
  have hK' : K ≤ 1 := by linarith only [htot,hε]
  have hN (d : ℝ) (hd : 1 ≤ d) :
      0 ≤ 1+F+K*R^5+(4*ε+κ/d)*(2*R^2)^2 ∧
      1+F+K*R^5+(4*ε+κ/d)*(2*R^2)^2 ≤ W := by
    have hd₀ := zero_lt_one.trans_le hd
    have hqq := (div_le_one hd₀).mpr (hκ'.trans hd)
    exact ⟨by positivity,add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hK'))
      (mul_le_mul_of_nonneg_right (by linarith only [he',hqq] : 4*ε+κ/d ≤ 5) (sq_nonneg _))⟩
  have hsq (N : ℝ) (hN₀ : 0 ≤ N) (hNW : N ≤ W) : (9*N)^2 ≤ V := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 9*N) (mul_le_mul_of_nonneg_left hNW (by norm_num : (0:ℝ) ≤ 9)) 2
    dsimp [V]; linarith only [hh,sq_nonneg (T+A)]
  by_cases hc : ‖a‖ ≤ A
  · obtain ⟨p,hp,hfloor,herr⟩ := hQ a (hc.trans hAD)
    have hmap (z : Fin 2 → ℂ) (hz : ‖z-realSlice a‖ < R) : ‖z‖ ≤ D := by
      have hh := norm_sub_norm_le z (realSlice a)
      rw [norm_realSlice_eq] at hh
      dsimp [D]; linarith
    have hu := pow_le_pow_left₀ (add_nonneg hT (norm_nonneg _)) (add_le_add le_rfl hc) 2
    have hδ : 0 ≤ 4*ε+κ/L := by positivity
    obtain ⟨m,hm,Hm⟩ := interior_growth_test p hp a hκ hε hK hL hT hF h₁ (by linarith only [hwide,hc])
      hfloor (fun x hx ↦ ha x (by
        have hdist := (Real.le_sqrt (norm_nonneg _) (zero_le_one.trans hL)).mpr ((norm_sub_sq_le_distance a x).trans hx)
        have hreal := hmap (realSlice x) (by rw [realSlice_sub_norm]; exact hdist.trans_lt h₁)
        rwa [norm_realSlice_eq] at hreal)) hbound (fun z hz ↦ hf z (hmap z hz))
      (fun x hx ↦ hr x (by simpa only [norm_realSlice_eq] using hmap (realSlice x) hx))
      (fun z hz ↦ herr z (hz.le.trans hRD)) HK
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) hδ)).trans Hin)
    refine ⟨m,hm,Hm.mono le_rfl (max_le (hsq _ (hN L hL).1 (hN L hL).2) ?_)⟩
    have hκ'' : 5*(κ/2) ≤ 5 := by linarith
    have hh := mul_le_mul hκ'' hu (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 5)
    dsimp [V]; linarith only [hh,sq_nonneg (9*W)]
  · obtain ⟨p,hp,hfloor,herr⟩ := hQ 0 (by simpa using zero_le_one.trans hD)
    have hreal : realSlice (0 : Fin 2 → ℝ)=0 := by ext i; simp [realSlice]
    simp only [hreal,sub_zero] at herr
    obtain ⟨m,hm,Hm⟩ := distant_growth_test p hp a hκ hε hK hL₀ hT hF h₀
      (by linarith only [hwide,hA]) (hfar.trans (le_of_not_ge hc)) hfloor (fun x hx ↦ ha x (by
        have hh := norm_sub_sq_le_distance 0 x
        rw [sub_zero] at hh
        exact ((Real.le_sqrt (norm_nonneg _) (zero_le_one.trans hL₀)).mpr (hh.trans hx)).trans (h₀.le.trans hRD)))
      hbound (fun z hz ↦ hf z ((mem_closedBall_zero_iff.mp hz).trans hTD))
      (fun x hx ↦ hr x (hx.trans hTD)) (fun z hz ↦ herr z (hz.le.trans hRD)) H₅ Hout
    have hw := hN (L₀^2) (one_le_pow₀ hL₀)
    refine ⟨m,by omega,Hm.mono le_rfl (max_le (hsq _ hw.1 hw.2) ?_)⟩
    dsimp [V]; linarith only [hκ',sq_nonneg (9*W),sq_nonneg (T+A)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
