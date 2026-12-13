import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedDiskDerivatives
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealQuarticRootClassification
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowOriginDet
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowOrigin

/-! A real-root model selects a common vertex of the true restarted profile.
The coefficient neighborhood and cutoff may be set after the depth tolerances.
The same vertex can be used at every truncation order. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem horizontal_restart_real_vertex {q : Fin 5 → ℝ} {e₀ : Fin 2 → ℝ} {D : ℝ} (hD : 1 ≤ D)
    (he : e₀ 0^2+e₀ 1^2 = 1) (hz : binaryQuarticValue q (e₀ 0) (e₀ 1) = 0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q x y) (hfour : ¬IsFourthPowerQuartic q) :
    ∃ (two : Bool) (κ η γ X w T E b K : ℝ), 0 < κ ∧ 0 < η ∧ η ≤ 1 ∧ 0 < γ ∧ 0 < X ∧
      0 < T ∧ 1 ≤ E ∧ 0 < b ∧ 0 < K ∧ 0 < w ∧ ∃ hw : w ≤ 1,
      ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → 0 < ε₂ → ∃ Rq ε : ℝ, 0 < Rq ∧ 0 < ε ∧
      ∀ (P : TaylorParent 2) (x : Fin 2 → ℝ) {ℓ τ : ℝ}, 0 < ℓ → 0 < τ → ℓ*τ ≤ ε →
      ‖x‖ ≤ (P.L : ℝ)/2 → 1/(P.L : ℝ)^2 ≤ D*τ^2 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
      let f := microProfile (realChartValue P.f) x ℓ
      (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f 0‖ ≤ D*(ℓ*τ) →
      ‖(movingRealRows f 0).2.2-q‖ < Rq →
      ∃ V : TaylorParent 2, V.f = complexMicroProfile P.f x ℓ ∧
        (V.L : ℝ) = b/(ℓ*τ) ∧ V.K = K ∧ 2*(X+1) ≤ (V.L : ℝ) ∧
        1/(V.L : ℝ)^2 ≤ E*(ℓ*τ)^2 ∧ V.K/(V.L : ℝ)^2 ≤ E*(ℓ*τ)^2 ∧
        ∃ e : Fin 2 → Fin 2 → ℝ, ∃ v : MovingRealVertex (realChartValue V.f) two e κ w X E T,
          v.regime hw η γ ε₁ ε₂ ∧
          (∀ k ≤ 4, ‖iteratedFDeriv ℝ k (realChartValue V.f) v.point‖ ≤ E) ∧
          ‖iteratedFDeriv ℝ 5 (realChartValue V.f) v.point‖ ≤ E*(ℓ*τ) := by
  obtain ⟨two,Hroot⟩ : ∃ t : Bool, RealQuarticRootNeighborhood q t := by
    rcases real_quartic_double_root_neighborhood he hz hn hfour with H | H
    · exact ⟨false,H⟩
    · exact ⟨true,H⟩
  obtain ⟨κ,η,γ,hκ,hη,hη₁,hγ,Hball⟩ := Hroot.ball
  let k := min κ (κ^2*γ)
  have hk : 0 < k := lt_min hκ (by positivity)
  have hD₀ := zero_lt_one.trans_le hD
  let A := (2*max 1 (2*D)/k)*D
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let X := 2*A+2
  have hX : 0 < X := by dsimp only [X]; positivity
  obtain ⟨b,K,hb,hK,Hdisk⟩ := horizontal_restart_disk_parent hD
  obtain ⟨M,C,εp,hM,hC,hεp,Hparent⟩ := Hdisk hX.le
  let E := max (max 1 (max (1/b^2) (K/b^2))) (max M C)
  have hE : 1 ≤ E := (le_max_left ..).trans (le_max_left ..)
  have hME : M ≤ E := (le_max_left ..).trans (le_max_right ..)
  have hCE : C ≤ E := (le_max_right ..).trans (le_max_right ..)
  have hsize : A ≤ X/2 := by dsimp only [X]; linarith
  obtain ⟨w,εv,T,hw,hw₁,hεv,hT,Hsel⟩ := real_well_vertex_with_charts hX.le hD₀.le hM.le hk hκ hsize
  refine ⟨two,κ,η,γ,X,w,T,E,b,K,hκ,hη,hη₁,hγ,hX,hT,hE,hb,hK,hw,hw₁,?_⟩
  intro ε₁ ε₂ h₁ h₂
  obtain ⟨Rq,hRq,Hnear⟩ := Hball (min ε₁ (κ/2)) (min ε₂ (κ/2))
    (lt_min h₁ (half_pos hκ)) (lt_min h₂ (half_pos hκ))
  obtain ⟨θ,hθ,Hpersist⟩ := movingRealVertex_regime_of_origin hD₀.le hκ hη hγ h₁ h₂ hX.le
  let ε := min εp (min εv θ/C)
  refine ⟨Rq,ε,hRq,lt_min hεp (div_pos (lt_min hεv hθ) hC),?_⟩
  intro P x ℓ τ hℓ hτ hε hx hrad htail f hj h₅ hnear
  let s := ℓ*τ
  have hs : 0 < s := mul_pos hℓ hτ
  obtain ⟨V,hV,hL,hKV,hlen,ha,hjets,hfive⟩ :=
    Hparent P x hℓ hτ (hε.trans (min_le_left ..)) hx hrad htail hj h₅
  have hid : realChartValue V.f = f := by rw [hV,realChartValue_complexMicroProfile]
  change ∀ y ∈ closedBall 0 X, AnalyticAt ℝ f y at ha
  change ∀ k ≤ 4, ∀ y ∈ closedBall 0 X, ‖iteratedFDeriv ℝ k f y‖ ≤ M at hjets
  change ∀ y ∈ closedBall 0 X, ‖iteratedFDeriv ℝ 5 f y‖ ≤ C*s at hfive
  rw [← hid] at ha hjets hfive hj hnear
  have h0 := ha 0 (mem_closedBall_self hX.le)
  obtain ⟨e,hsame,hwell,hreg⟩ := Hnear (realChartValue V.f) h0 hnear
  have hdet := realWellOrigin_linear_det h0 hκ hγ hsame hwell (min_le_right ..) (min_le_right ..) hreg
  have hCε : C*s ≤ min εv θ := (mul_comm ..).le.trans ((le_div_iff₀ hC).mp (hε.trans (min_le_right ..)))
  obtain ⟨hch,z,_,hz',heq,hmin,hthick,_⟩ := Hsel _ (realWindowProjection two) e hwell hdet
    ha (hj 3 (by decide)) (hj 4 (by decide)) (hjets 3 (by decide)) (hjets 4 (by decide))
    (fun y hy ↦ (hfive y hy).trans (hCε.trans (min_le_left ..)))
  have hinside : ‖z‖+1 ≤ X := by change ‖z‖ ≤ 2*A at hz'; dsimp only [X]; linarith only [hz']
  let v : MovingRealVertex (realChartValue V.f) two e κ w X E T :=
    MovingRealVertex.of_center hinside (fun i ↦ (hwell i).1) hsame ha
      (fun y hy ↦ (hjets 3 (by decide) y hy).trans hME) hch heq
      (fun i ↦ ⟨(hmin i).1,(hmin i).2.1,(hmin i).2.2.1⟩) (by
        intro d hd y hy
        have hy' : y ∈ closedBall 0 X := closedBall_subset_closedBall'
          (by rw [dist_zero_right]; linarith only [hinside,hd]) hy
        exact ⟨hy',fun i ↦ (hthick y hy' i).trans (mul_le_mul_of_nonneg_left
          ((dist_eq_norm y z) ▸ mem_closedBall.mp hy) hT.le)⟩)
  have hnorm : ‖(movingRealRows (realChartValue V.f) 0).2.2‖ ≤ D := by
    simp only [movingRealRows,vertex_output_rows]
    exact (vertexRows_norm (by simp [Pi.norm_single]) (by simp [Pi.norm_single]) _).trans (hj 4 (by decide))
  have hpoint : v.point ∈ closedBall 0 X := mem_closedBall_zero_iff.mpr (by linarith only [v.inside])
  have hscale (A : ℝ) (hA : A/b^2 ≤ E) : A/(V.L : ℝ)^2 ≤ E*s^2 := by
    calc _ = (A/b^2)*s^2 := by rw [hL]; dsimp only [s]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  have hE₁ : 1/b^2 ≤ E := (le_max_left ..).trans ((le_max_right ..).trans (le_max_left ..))
  have hEK : K/b^2 ≤ E := (le_max_right ..).trans ((le_max_right ..).trans (le_max_left ..))
  refine ⟨V,hV,hL,hKV,hlen,hscale 1 hE₁,hKV.symm ▸ hscale K hEK,e,v,?_,
    fun i hi ↦ (hjets i hi _ hpoint).trans hME,
    (hfive _ hpoint).trans (mul_le_mul_of_nonneg_right hCE hs.le)⟩
  exact Hpersist v hw hw₁ hnorm (fun i ↦ (hwell i).2.1)
    (fun y hy ↦ (hfive y hy).trans (hCε.trans (min_le_right ..)))
    (hreg.mono_depth (min_le_left ..) (min_le_left ..))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
