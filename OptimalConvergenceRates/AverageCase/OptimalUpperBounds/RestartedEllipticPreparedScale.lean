import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedEllipticNormalAngular
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticPreparedRound
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedDiskDerivatives

/-! A horizontal restart with bounded true jets and near-round fourth row
produces a physical elliptic radial event at its own grid center. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem restarted_elliptic_prepared_scale {D b : ℝ} (hD : 1 ≤ D) :
    ∃ P C K E ε η : ℝ, 1 ≤ P ∧ 1 ≤ C ∧ C ≤ K ∧ K ≤ E ∧ 0 < ε ∧ 0 < η ∧
    ∀ (T : TaylorParent 2) (x₀ : Fin 2 → ℝ) {ℓ τ σ : ℝ}, 0 < ℓ → 0 < τ → ℓ*τ ≤ σ → σ ≤ ε →
      ‖x₀‖ ≤ (T.L:ℝ)/2 → 1/(T.L:ℝ)^2 ≤ D*τ^2 → T.K/(T.L:ℝ)^2 ≤ D*τ^2 →
      let f := microProfile (realChartValue T.f) x₀ ℓ
      let F := complexMicroProfile T.f x₀ ℓ
      (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f 0‖ ≤ D*(ℓ*τ) →
      ‖(movingRealRows f 0).2.2-roundQuarticCoefficients‖ ≤ η →
      (∃ m ≤ 37, LocalSquareFactors F b 0 E m) ∨
      ∃ (bin : EllipticRadialBin) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1/2 ∧ σ ≤ C*ρ^2 ∧
        (bin = .small → ρ = Real.sqrt σ) ∧ ∀ U : ℝ, ρ ≤ U → U ≤ 2*ρ →
        bin.preparedCenter (.normal (D:=4*C+1)) K σ U P ℓ x₀ (realChartValue T.f) ∧
        ∃ v ∈ Set.Icc 0 (K*σ*U^5), ∃ m ≤ 37, LocalSquareFactors F b v E m := by
  obtain ⟨len,A,hlen,hA,disk⟩ := horizontal_restart_disk_parent hD
  let P := 8*D+1
  have hP : 1 ≤ P := by dsimp only [P]; linarith only [hD]
  have hP₀ := zero_lt_one.trans_le hP
  obtain ⟨M,C₅,ε₁,hM,h₅,hε₁,onDisk⟩ := disk hP₀.le
  let D₁ := max (max 1 M) (max C₅ ((A+1)/len^2))
  have hD₁ : 1 ≤ D₁ := (le_max_left ..).trans (le_max_left ..)
  have hMD : M ≤ D₁ := (le_max_right ..).trans (le_max_left ..)
  have h₅D : C₅ ≤ D₁ := (le_max_left ..).trans (le_max_right ..)
  have hrD : (A+1)/len^2 ≤ D₁ := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨W,A₀,ε₂,θ,hW,hA₀,hε₂,hθ,hθ',angular⟩ :=
    elliptic_bounded_parent_angular (b:=b) (B:=len) hP hD₁ hA.le
  obtain ⟨η,δ,hη,hδ,g,center⟩ := elliptic_moving_normal_center hP hD₁ hθ
  obtain ⟨C,K,hC,hCK,radial⟩ := elliptic_normal_prepared_scale (b:=b) hW hP₀
  obtain ⟨ε₃,hε₃,prepare⟩ := radial K le_rfl
  let E := max K A₀
  let ε := min ε₁ (min ε₂ (min ε₃ (δ/C₅)))
  refine ⟨P,C,K,E,ε,η,hP,hC,hCK,le_max_left ..,lt_min hε₁ (lt_min hε₂ (lt_min hε₃ (div_pos hδ h₅))),hη,?_⟩
  intro T x₀ ℓ τ σ hℓ hτ hsσ hσε hx hr ht f F hlow hfifth hnear
  let s := ℓ*τ
  have hs : 0 < s := mul_pos hℓ hτ
  have hσ := hs.trans_le hsσ
  have hsε := hsσ.trans hσε
  have h₂ := hsε.trans (min_le_right ..)
  have h₃ := h₂.trans (min_le_right ..)
  obtain ⟨T₁,hT,hL,hA',hspan,ha,hjets,hfive⟩ := onDisk T x₀ hℓ hτ (hsε.trans (min_le_left ..)) hx hr ht hlow hfifth
  have he : realChartValue T₁.f=f := by rw [hT,realChartValue_complexMicroProfile]
  have hrad {v : ℝ} (hv : v ≤ A+1) : v/(T₁.L:ℝ)^2 ≤ D₁*s^2 := by
    calc _ = (v/len^2)*s^2 := by rw [hL]; dsimp only [s]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hv (sq_nonneg _)).trans hrD) (sq_nonneg _)
  have hlow' (k : ℕ) (hk : k ≤ 4) (x : Fin 2 → ℝ) (hx : x ∈ closedBall 0 P) :
      ‖iteratedFDeriv ℝ k f x‖ ≤ D₁ := (hjets k hk x hx).trans hMD
  have hsmall : C₅*s ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ h₅).mp (h₃.trans (min_le_right ..))
  obtain ⟨x,Hx⟩ := center f ha (hlow' 3 (by decide)) (hlow' 4 le_rfl)
    (fun z hz ↦ (hfive z hz).trans hsmall) ((hlow 3 (by decide)).trans (by dsimp only [P]; linarith))
    (by rw [elliptic_measured_quartic_block,ellipticQuarticChart_round]; exact hnear)
  have hxin : x ∈ closedBall (0 : Fin 2 → ℝ) P := mem_closedBall_zero_iff.mpr (Hx.center_norm.trans (by linarith))
  have H := angular T₁ (he.symm ▸ Hx) hs (h₂.trans (min_le_left ..)) hA'.le
    (by rw [hL]; exact (div_mul_cancel₀ _ hs.ne').le)
    (by linarith only [hspan]) (hrad (by linarith only [hA] : 1 ≤ A+1))
    (hrad (hA'.le.trans (by linarith))) (by rw [he]; exact fun k hk ↦ hlow' k hk x hxin)
    (by rw [he]; exact (hfive x hxin).trans (mul_le_mul_of_nonneg_right h₅D hs.le))
  rcases H with hJ | ⟨m,hm,hfac⟩
  · obtain ⟨J⟩ := hJ
    by_cases exact₀ : ∃ m ≤ 37, LocalSquareFactors T₁.f b 0 K m
    · obtain ⟨m,hm,hfac⟩ := exact₀
      exact Or.inl ⟨m,hm,(hT ▸ hfac).mono le_rfl (le_max_left ..)⟩
    · obtain ⟨bin,ρ,hρ,hρ₁,hσρ,_,hbin,hwin⟩ := prepare (he.symm ▸ Hx)
        (J.enlargeScale (zero_le_one.trans hW) hs.le hsσ) hθ' hσ
        (hσε.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))) exact₀ hℓ he
      refine Or.inr ⟨bin,ρ,hρ,hρ₁,hσρ,hbin,?_⟩
      intro U hρU hUρ
      obtain ⟨hw,v,hv,m,hm,hfac⟩ := hwin U hρU hUρ
      exact ⟨hw,v,hv,m,hm,(hT ▸ hfac).mono le_rfl (le_max_left ..)⟩
  · exact Or.inl ⟨m,by omega,(hT ▸ hfac).mono le_rfl (le_max_right ..)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
