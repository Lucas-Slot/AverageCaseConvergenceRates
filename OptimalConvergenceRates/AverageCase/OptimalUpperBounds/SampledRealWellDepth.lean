import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticTransport
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowMeasuredRows

/-! The effective depth and longitudinal jet bounds for real wells of the
actual sampled objective. The success alternative uses the original cap,
with its height, amplitude, and number of factors in physical units. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The measured leading quartic changes by at most the fifth derivative times
the distance to the observational center. -/
theorem signed_leading_quartic_drift {f : (Fin 2 → ℝ) → ℝ} {D X : ℝ} {x : Fin 2 → ℝ}
    (hX : 0 ≤ X) (hD : 0 ≤ D) (hx : ‖x‖ ≤ X)
    (hf : ∀ z ∈ closedBall 0 X, AnalyticAt ℝ f z)
    (h₅ : ∀ z ∈ closedBall 0 X, ‖iteratedFDeriv ℝ 5 f z‖ ≤ D) :
    let q (y : Fin 2 → ℝ) := binaryOutputEquiv (fun j ↦ binaryTaylorRow j f y)
    |(q x).2.2 0 - (q 0).2.2 0| ≤ D * X := by
  intro q
  let u : Fin 2 → ℝ := Pi.single 0 1
  have hu : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by
    intro i
    fin_cases i <;> norm_num [u, Pi.single_apply])
  have hid (y : Fin 2 → ℝ) : unitWellCoeff f y u 0 4 = (q y).2.2 0 := by
    rw [unitWellCoeff_pure, show q y = _ from vertex_output_rows f y]
    exact (vertexJets_pure f y u (Pi.single 1 1) 4).symm
  have hy := mem_closedBall_zero_iff.mpr hx
  have hz : (0 : Fin 2 → ℝ) ∈ closedBall 0 X := mem_closedBall_self hX
  have h := pure_well_lipschitz 4 (convex_closedBall 0 X) hf h₅ hy hz u
  rw [hid x, hid 0, sub_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg u) hu)
    (mul_nonneg hD (norm_nonneg x))).trans ((mul_one _).le.trans (mul_le_mul_of_nonneg_left hx hD)))

theorem sampled_real_well_depths_with_leading {M t Q G Z W κ γ η X : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hκ : 0 < κ)
    (hγ : 0 < γ) (hη : 0 < η) (hη₁ : η ≤ 1) (hX : 0 ≤ X) :
    ∃ (V₀ C ε ε₁ ε₂ K : ℝ) (u : ℕ), 0 < V₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < ε₁ ∧ 0 < ε₂ ∧ 0 < K ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ), P.r=r → 1+j+|b| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ v : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt (S.signedProfile hr hj A b) v 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff v (realSlice y) 4| ≤ W) →
      let f := realChartValue (S.signedProfile hr hj A b)
      ∀ {x : Fin 2 → ℝ}, ‖x‖ ≤ X → ∀ w : Fin 2 → VertexWellDirection f x κ, VertexRealWellRegime w η γ ε₁ ε₂ →
      ∀ N : ℕ, let T := K*(N+2 : ℝ)^u
        let ν := a^4/(A*r^4)
        let k := 2/(δ^2*a^4)
        chartCertificate P.f (pathRadiusFraction c (3+h)*r) (k⁻¹*(ν⁻¹*(T*(3/4)^(N+3))))
          (max (2*B) (k⁻¹*max (max V₀ (ν⁻¹*(T*(384*9^(N+4))))) (2*H^2)))
          (8*(N+5)+1+2*(1+h)^2+((3+h)-2)) ∨
        ((let q (y : Fin 2 → ℝ) := binaryOutputEquiv (fun j ↦ binaryTaylorRow j f y)
          |(q x).2.2 0 - (q 0).2.2 0| ≤ V₀ * τ * X) ∧ VertexRealWellHessianBounds w V₀ T τ ∧
          (let Y := transverseHeightCost (2*8^6*V₀) κ (2*(G*Q+X)) T
           chartCertificate P.f (pathRadiusFraction c (3+h)*r) (k⁻¹*(ν⁻¹*(Y*τ^2)))
             (max (2*B) (k⁻¹*max (ν⁻¹*Y) (2*H^2))) (4+2*(1+h)^2+((3+h)-2))) ∧
          ∃ i, |(w i).depth| ≤ T*τ^2 ∧ vertexLineJetMass (w i).coeff ≤ T*τ^2 ∧
            let E := 2*8^6*V₀
            let R₀ := 2*(G*Q+X)
            let u := wellAxis (w i).e (w i).s
            let q := binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x)
            let v := measuredTransverseMinimum u q (transverseWorkingRadius E (κ/4) R₀)
            let Y := transverseWeightCost E (κ/4) R₀ T
            ShallowMeasuredRows q (slopeCoefficients f x) u V₀ T τ ∧ |unitWellCoeff f x u 0 5| ≤ T*τ^2 ∧
            |unitWellCoeff (realChartValue S.b) 0 (signedFifthDirection j b u) 0 5| ≤
              (T+28^6*V₀*X)*C^2*(r/(a*j)) ∧
            chartCertificate P.f (pathRadiusFraction c (3+h)*r) (k⁻¹*(ν⁻¹*(Y*τ^3/max τ |v|)))
              (max (2*B) (k⁻¹*max (ν⁻¹*Y) (2*H^2))) (15+2*(1+h)^2+((3+h)-2))) := by
  obtain ⟨B₀,C,ε₀,D,hB₀,hC,hε₀,hε₁₀,hD,Hparent⟩ := sampled_well_parent hM ht hQ hG hZ hW hX
  have hd := zero_lt_one.trans_le hD
  have hG₀ := zero_lt_one.trans_le hG
  let V₀ := max (M*B₀) (1296*D)
  have hV₀ : 0 < V₀ := lt_of_lt_of_le (by positivity : 0 < 1296*D) (le_max_right ..)
  obtain ⟨ε₁,ε₂,K,u,hε₁,hε₂,hK,Hdepth⟩ := vertex_real_well_depths hD (mul_nonneg hG₀.le hQ) hX hκ hη hη₁ hγ
  have hDV : D ≤ V₀ := (by linarith only [hd] : D ≤ 1296*D).trans (le_max_right ..)
  have hd' := hD.trans hDV
  have hE : 1 ≤ 2*8^6*V₀ := by norm_num <;> linarith only [hd']
  let η₀ := transversePositiveLimit (2*8^6*V₀) κ (2*(G*Q+X))
  have hη₀ : 0 < η₀ := transverse_positive_limit_pos hE hκ (by positivity : 0 ≤ 2*(G*Q+X))
  let η₁ := transversePositiveLimit (2*8^6*V₀) (κ/4) (2*(G*Q+X))
  have hη₁' : 0 < η₁ := transverse_positive_limit_pos hE (by positivity) (by positivity)
  let ε := min ε₀ (min η₀ η₁)
  refine ⟨V₀,C,ε,ε₁,ε₂,K,u,hV₀,hC,lt_min hε₀ (lt_min hη₀ hη₁'),hε₁,hε₂,hK,?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA b hPr hG' hZ' τ hτε v hv hw f x hx w hreg N T ν k
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτε₀ := hτε.trans (min_le_left .. : ε ≤ ε₀)
  have hτεη := hτε.trans ((min_le_right .. : ε ≤ min η₀ η₁).trans (min_le_left ..))
  have hτεη₁ := hτε.trans ((min_le_right .. : ε ≤ min η₀ η₁).trans (min_le_right ..))
  have hτ₁ := hτε₀.trans hε₁₀
  have hk : 0 < k := by dsimp [k]; positivity
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  let Y := max V₀ (ν⁻¹*(T*(384*9^(N+4))))
  have hcap (y : ℝ) (hy : y ≤ Y) : max (2*B) (k⁻¹*max y (2*H^2)) ≤ max (2*B) (k⁻¹*max Y (2*H^2)) :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left (max_le_max hy le_rfl) (inv_nonneg.mpr hk.le))
  rcases Hparent S hr hj hA b hPr hG' hZ' hτε₀ v hv hw with ⟨P₀,hf,hL,hrad,htail,hamp,hjet⟩|⟨m,hm,hs⟩
  · have H' := Hdepth P₀ hx hL hτ hτ₁ hrad htail
    rw [hf] at H'
    rcases H' (hjet x hx).1 (hjet x hx).2 w hreg N with Hs|Hj
    · left
      have hh := S.lift_signed_cap hr hj hA b hPr hQ hG' Hs
      refine hh.weaken_bounds le_rfl (hcap _ ?_) le_rfl
      rw [←div_eq_inv_mul,div_le_iff₀ hν]
      apply max_le
      · calc _ = (ν⁻¹*(T*(384*9^(N+4))))*ν := by dsimp only [T]; field_simp
             _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hν.le
      · calc _ ≤ 1296*(ν*D) := mul_le_mul_of_nonneg_left hamp (by norm_num)
             _ = (1296*D)*ν := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right .. : 1296*D ≤ V₀).trans (le_max_left ..)) hν.le
    · have hctr := (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2)).trans hL
      have hrad' := hrad.trans (mul_le_mul_of_nonneg_right hDV (sq_nonneg τ))
      have htail' := htail.trans (mul_le_mul_of_nonneg_right hDV (sq_nonneg τ))
      have hh := vertex_real_well_hessian_bounds P₀ hd' hT.le hτ hτ₁ hκ hctr hrad' htail'
      have hs := vertex_shallow_transverse_height P₀ hd' hT.le hκ (mul_nonneg hG₀.le hQ) hX hx
        hctr hτ (hτεη.trans (min_le_left ..)) hrad' htail'
      have hweighted := vertex_unit_transverse_weighted P₀ hd' hT.le hκ (mul_nonneg hG₀.le hQ) hX hx
        hctr hτ hτεη₁ hrad' htail'
      have hL₀ : 0 < (P₀.L : ℝ) := P₀.radius_pos
      have hmeasured := vertex_unit_rows P₀ (D := V₀) (by linarith only [hctr,hL₀] : ‖x‖ < (P₀.L : ℝ)) hκ hT.le hτ
      rw [hf] at hh hs hweighted hmeasured
      have hjets (k : ℕ) (hk : k ≤ 4) := ((hjet x hx).1 k hk).trans hDV
      have hfifth := (hjet x hx).2.trans (mul_le_mul_of_nonneg_right hDV hτ.le)
      obtain ⟨i,hi,hmass⟩ := Hj.shallow
      obtain ⟨hrows,hfive,hmin⟩ := hmeasured hjets (w i) hi hmass
      have hwcert := hweighted hjets hfifth (w i) hi hmass
      dsimp only at hwcert
      rw [hmin] at hwcert
      have hphys := sampled_real_fifth_tolerance S hr hj hA b P₀ hf x _ (wellAxis_unit (w i).unit _) hX hV₀.le hL hx htail' hfive
      have han (y : Fin 2 → ℝ) (hy : y ∈ closedBall 0 X) : AnalyticAt ℝ f y := by
        change AnalyticAt ℝ (realChartValue (S.signedProfile hr hj A b)) y
        rw [← hf]
        apply analytic_realChartValue
        apply P₀.family.analytic
        apply ball_subset_closedBall
        apply mem_ball_zero_iff.mpr
        exact (norm_realSlice_le y).trans_lt ((mem_closedBall_zero_iff.mp hy).trans_lt
          (by linarith only [hL, P₀.radius_pos] : X < (P₀.L : ℝ)))
      have hdrift := signed_leading_quartic_drift hX (mul_nonneg hV₀.le hτ.le) hx han
        (fun y hy ↦ ((hjet y (mem_closedBall_zero_iff.mp hy)).2).trans
          (mul_le_mul_of_nonneg_right hDV hτ.le))
      exact Or.inr ⟨hdrift, hh hjets hfifth w Hj,S.lift_signed_cap hr hj hA b hPr hQ hG' (hs hjets hfifth (w i) hi hmass),
        i,hi,hmass,hrows,hfive,hphys,S.lift_signed_cap hr hj hA b hPr hQ hG' hwcert⟩
  · left
    exact ⟨0,m+2*(1+h)^2+((3+h)-2),le_rfl,by positivity,by omega,hs.mono le_rfl
      (hcap _ ((le_max_left .. : M*B₀ ≤ V₀).trans (le_max_left ..)))⟩

theorem sampled_real_well_depths {M t Q G Z W κ γ η X : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hκ : 0 < κ)
    (hγ : 0 < γ) (hη : 0 < η) (hη₁ : η ≤ 1) (hX : 0 ≤ X) :
    ∃ (V₀ C ε ε₁ ε₂ K : ℝ) (u : ℕ), 0 < V₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < ε₁ ∧ 0 < ε₂ ∧ 0 < K ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ), P.r=r → 1+j+|b| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ v : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt (S.signedProfile hr hj A b) v 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff v (realSlice y) 4| ≤ W) →
      let f := realChartValue (S.signedProfile hr hj A b)
      ∀ {x : Fin 2 → ℝ}, ‖x‖ ≤ X → ∀ w : Fin 2 → VertexWellDirection f x κ, VertexRealWellRegime w η γ ε₁ ε₂ →
      ∀ N : ℕ, let T := K*(N+2 : ℝ)^u
        let ν := a^4/(A*r^4)
        let k := 2/(δ^2*a^4)
        chartCertificate P.f (pathRadiusFraction c (3+h)*r) (k⁻¹*(ν⁻¹*(T*(3/4)^(N+3))))
          (max (2*B) (k⁻¹*max (max V₀ (ν⁻¹*(T*(384*9^(N+4))))) (2*H^2)))
          (8*(N+5)+1+2*(1+h)^2+((3+h)-2)) ∨
        (VertexRealWellHessianBounds w V₀ T τ ∧
          (let Y := transverseHeightCost (2*8^6*V₀) κ (2*(G*Q+X)) T
           chartCertificate P.f (pathRadiusFraction c (3+h)*r) (k⁻¹*(ν⁻¹*(Y*τ^2)))
             (max (2*B) (k⁻¹*max (ν⁻¹*Y) (2*H^2))) (4+2*(1+h)^2+((3+h)-2))) ∧
          ∃ i, |(w i).depth| ≤ T*τ^2 ∧ vertexLineJetMass (w i).coeff ≤ T*τ^2 ∧
            let E := 2*8^6*V₀
            let R₀ := 2*(G*Q+X)
            let u := wellAxis (w i).e (w i).s
            let q := binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x)
            let v := measuredTransverseMinimum u q (transverseWorkingRadius E (κ/4) R₀)
            let Y := transverseWeightCost E (κ/4) R₀ T
            ShallowMeasuredRows q (slopeCoefficients f x) u V₀ T τ ∧ |unitWellCoeff f x u 0 5| ≤ T*τ^2 ∧
            |unitWellCoeff (realChartValue S.b) 0 (signedFifthDirection j b u) 0 5| ≤
              (T+28^6*V₀*X)*C^2*(r/(a*j)) ∧
            chartCertificate P.f (pathRadiusFraction c (3+h)*r) (k⁻¹*(ν⁻¹*(Y*τ^3/max τ |v|)))
              (max (2*B) (k⁻¹*max (ν⁻¹*Y) (2*H^2))) (15+2*(1+h)^2+((3+h)-2))) := by
  obtain ⟨V₀, C, ε, ε₁, ε₂, K, u, hV₀, hC, hε, hε₁, hε₂, hK, hs⟩ :=
    sampled_real_well_depths_with_leading hM ht hQ hG hZ hW hκ hγ hη hη₁ hX
  refine ⟨V₀, C, ε, ε₁, ε₂, K, u, hV₀, hC, hε, hε₁, hε₂, hK, ?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA b hPr hG' hA' τ hsmall
    q hq hfour f x hx w hreg N T ν k
  exact (hs S hr hj hA b hPr hG' hA' hsmall q hq hfour hx w hreg N).imp_right And.right

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
