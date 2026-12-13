import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedRealVertex
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowMeasuredRows

/-! Local certificate and measured alternatives for the real-root branch after
a horizontal restart. The Hessian, slopes and fifth derivative use the same
vertex as the reciprocal-height estimate. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem horizontal_restart_real_root_bounds {q : Fin 5 → ℝ} {e₀ : Fin 2 → ℝ} {D : ℝ} (hD : 1 ≤ D)
    (he : e₀ 0^2+e₀ 1^2 = 1) (hz : binaryQuarticValue q (e₀ 0) (e₀ 1) = 0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q x y) (hfour : ¬IsFourthPowerQuartic q) :
    ∃ (two : Bool) (κ γ X w T E b K C Rq ε : ℝ) (u : ℕ), 0 < κ ∧ 0 < γ ∧ 0 < X ∧
      0 < T ∧ 1 ≤ E ∧ 0 < b ∧ 0 < K ∧ 0 < C ∧ 0 < Rq ∧ 0 < ε ∧ 0 < w ∧ ∃ hw : w ≤ 1,
      ∀ (P : TaylorParent 2) (x : Fin 2 → ℝ) {ℓ τ : ℝ}, 0 < ℓ → 0 < τ → ℓ*τ ≤ ε →
      ‖x‖ ≤ (P.L : ℝ)/2 → 1/(P.L : ℝ)^2 ≤ D*τ^2 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
      let f := microProfile (realChartValue P.f) x ℓ
      (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f 0‖ ≤ D*(ℓ*τ) →
      ‖(movingRealRows f 0).2.2-q‖ < Rq →
      ∃ V : TaylorParent 2, V.f = complexMicroProfile P.f x ℓ ∧
        ∃ e : Fin 2 → Fin 2 → ℝ, ∃ v : MovingRealVertex (realChartValue V.f) two e κ w X E T,
        let s := ℓ*τ
        let z := v.point
        let a := v.direction hw
        let rows := movingRealRows (realChartValue V.f) z
        (two = true → ∀ i, γ/8 < |vertexDet (wellAxis (a i).e (a i).s)
            (wellAxis (a (Fin.rev i)).e (a (Fin.rev i)).s)|) ∧
        ∀ N : ℕ, let B := C*(N+2 : ℝ)^u
          chartCertificate V.f 8 (B*(3/4)^(N+3))
            (max (B*(384*9^(N+4))) (1296*((K+1)*(b/s)^4))) (8*(N+5)+1) ∨
          VertexRealWellHessianBounds a E B s ∧
          ∃ i, |(a i).depth| ≤ B*s^2 ∧ vertexLineJetMass (a i).coeff ≤ B*s^2 ∧
            let dir := wellAxis (a i).e (a i).s
            let A := 2*8^6*E
            let r := 2*(8+X)
            let m := measuredTransverseMinimum dir rows (transverseWorkingRadius A (κ/4) r)
            let Y := transverseWeightCost A (κ/4) r B
            ShallowMeasuredRows rows (slopeCoefficients (realChartValue V.f) z) dir E B s ∧
            |unitWellCoeff (realChartValue V.f) z dir 0 5| ≤ B*s^2 ∧
            chartCertificate V.f 8 (Y*s^3/max s |m|) Y 15 := by
  obtain ⟨two,κ,η,γ,X,w,T,E,b,K,hκ,hη,hη₁,hγ,hX,hT,hE,hb,hK,hw,hw₁,Hvertex⟩ :=
    horizontal_restart_real_vertex hD he hz hn hfour
  obtain ⟨ε₁,ε₂,C,u,h₁,h₂,hC,Hdepth⟩ :=
    vertex_real_well_depths hE (by norm_num : (0 : ℝ) ≤ 8) hX.le hκ hη hη₁ hγ
  obtain ⟨Rq,εv,hRq,hεv,Hselect⟩ := Hvertex h₁ h₂
  let η₀ := transversePositiveLimit (2*8^6*E) (κ/4) (2*(8+X))
  have hη₀ : 0 < η₀ := transverse_positive_limit_pos
    (by norm_num; linarith only [hE]) (by positivity) (by positivity)
  let ε := min εv (min 1 η₀)
  refine ⟨two,κ,γ,X,w,T,E,b,K,C,Rq,ε,u,hκ,hγ,hX,hT,hE,hb,hK,hC,hRq,
    lt_min hεv (lt_min zero_lt_one hη₀),hw,hw₁,?_⟩
  intro P x ℓ τ hℓ hτ hε hx hrad htail f hj h₅ hnear
  obtain ⟨V,hV,hL,hKV,hlen,hr,ht,e,v,hreg,hjets,hfive⟩ :=
    Hselect P x hℓ hτ (hε.trans (min_le_left ..)) hx hrad htail hj h₅ hnear
  refine ⟨V,hV,e,v,?_⟩
  intro s z a rows
  have hs : 0 < s := mul_pos hℓ hτ
  have hcut := hε.trans (min_le_right .. : ε ≤ min 1 η₀)
  have hs₁ := hcut.trans (min_le_left ..)
  have hzX : ‖z‖ ≤ X := by linarith only [v.inside]
  have hXlen : 2*X ≤ (V.L : ℝ) := by linarith only [hlen]
  have hzlen := (mul_le_mul_of_nonneg_left hzX (by norm_num : (0 : ℝ) ≤ 2)).trans hXlen
  refine ⟨?_,?_⟩
  · intro ht' i
    exact v.regime_separation hγ hreg i ht'
  intro N B
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  rcases Hdepth V hzX hXlen hs hs₁ hr ht hjets hfive a (v.regime_depth hreg) N with hcap | hbounds
  · exact Or.inl (by simpa only [hKV,hL] using hcap)
  · refine Or.inr ⟨vertex_real_well_hessian_bounds V hE hB hs hs₁ hκ hzlen hr ht
      hjets hfive a hbounds,?_⟩
    obtain ⟨i,hi,hm⟩ := hbounds.shallow
    obtain ⟨hrows,hfifth,hminimum⟩ := vertex_unit_rows V
      (by linarith only [hzlen,V.radius_pos] : ‖z‖ < (V.L : ℝ)) hκ hB hs hjets (a i) hi hm
    have hweighted := vertex_unit_transverse_weighted V hE hB hκ (by norm_num : (0 : ℝ) ≤ 8)
      hX.le hzX hzlen hs (hcut.trans (min_le_right ..)) hr ht hjets hfive (a i) hi hm
    dsimp only at hweighted
    rw [hminimum] at hweighted
    exact ⟨i,hi,hm,hrows,hfifth,hweighted⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
