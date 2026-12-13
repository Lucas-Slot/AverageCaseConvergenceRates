import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedEllipticPreparedScale
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHorizontalRestartFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedQuarticCharts

/-! A failed narrow near-round signed sample selects a point on the fixed
horizontal grid with a prepared radial event and a physical height bound. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_restarted_elliptic_round {M t Q G Z A₀ δ B H : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hA₀ : 0 < A₀) (hδ : 0 < δ) :
    ∃ X J₀ P₀ C K T j₀ ε η V₀ : ℝ, 0 ≤ X ∧ 1 ≤ J₀ ∧ 1 ≤ P₀ ∧ 1 ≤ C ∧ C ≤ K ∧
      0 < T ∧ 0 < j₀ ∧ J₀*j₀ ≤ 1 ∧ 0 < ε ∧ 0 < η ∧
    ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r=r → r ≤ a → a ≤ 1 →
      A ≤ A₀ → j ≤ j₀ → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let f := realChartValue (S.signedProfile hr hj A e)
      let β := (r/a)/(Real.sqrt A*j^3)
      let ℓ := J₀*j
      β ≤ ε → ∀ {σ : ℝ}, ℓ*(T*β) ≤ σ → σ ≤ ε →
      ‖(movingRealRows f 0).2.2-roundQuarticCoefficients‖ ≤ η →
      ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → V₀ ≤ V' →
        (2+(2*(37+1))^2+1)+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N →
      ∃ g ∈ horizontalShellGrid X j, |g| ≤ X ∧ ∃ (bin : EllipticRadialBin) (ρ : ℝ),
        0 < ρ ∧ ρ ≤ 1/2 ∧ σ ≤ C*ρ^2 ∧ (bin = .small → ρ = Real.sqrt σ) ∧
        ∀ W : ℝ, ρ ≤ W → W ≤ 2*ρ → bin.preparedCenter (.normal (D:=4*C+1)) K σ W P₀ ℓ (Pi.single 0 g) f ∧
          y ≤ (2*δ^2*A*r^4*ℓ^4*σ)*(K*W^5) := by
  obtain ⟨X,D,T,hX,hD,hT,cost,_,restart⟩ := sampled_horizontal_restart_factors_controlled (B:=B) (H:=H)
    hM ht hQ hG hZ (by norm_num : (0:ℝ) < 120) (by norm_num : (0:ℝ) < 1/8) hA₀ hδ
  obtain ⟨P₀,C,K,E,ε₁,η,hP,hC,hCK,hKE,hε₁,hη,prepare⟩ := restarted_elliptic_prepared_scale (b:=8) hD
  have hK := zero_lt_one.trans_le (hC.trans hCK)
  obtain ⟨J₀,V₁,j₀,ε₂,Y,hJ,hj₀,hε₂,hY,hJj,_,_,_,_,_,choose⟩ := restart 37 (hK.le.trans hKE)
  obtain ⟨Bφ,Tφ,ε₃,Dφ,hBφ,hTφ,hε₃,_,hDφ,parent⟩ := sampled_well_parent hM ht hQ hG hZ
    (by norm_num : (0:ℝ) ≤ 120) hX
  let Vφ := max (2*B) ((δ^2/2)*max (M*Bφ) (2*H^2))
  let ε := min ε₂ (min (ε₃/Tφ) (min ((η/2)/(Dφ*Tφ*(X+1))) (min ε₁ (Y/K))))
  have hDφ₀ := zero_lt_one.trans_le hDφ
  have hε : 0 < ε := lt_min hε₂ (lt_min (div_pos hε₃ hTφ) (lt_min (by positivity)
    (lt_min hε₁ (div_pos hY hK))))
  refine ⟨X,J₀,P₀,C,K,T,j₀,ε,min (1/8) (η/2),max V₁ Vφ,hX,hJ,hP,hC,hCK,hT,hj₀,hJj,hε,lt_min (by norm_num) (half_pos hη),?_⟩
  intro h d a c R J V ha p U F P S r j A hr hj hA e hPr hra ha₁ hAA hjj he hZ' f β ℓ hβε σ hsσ hσε hnear R' V' y N hR' hV' hN hy hfail
  let q := (movingRealRows f 0).2.2
  obtain ⟨hpos,hq⟩ := elliptic_near_round_quartic_bounds (hnear.trans (min_le_left ..))
  obtain ⟨v,hv,hfirst,hfour⟩ := S.signed_bin_fourth_bounds_of_ne_zero hr hj hA e hM ht
    ((by norm_num : (0:ℝ) < 1/8).trans_le hpos).ne' hq
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hℓ : 0 < ℓ := mul_pos (zero_lt_one.trans_le hJ) hj
  have hjℓ : j ≤ ℓ := le_mul_of_one_le_left hj.le hJ
  have hℓ₁ : ℓ ≤ 1 := (mul_le_mul_of_nonneg_left hjj (zero_le_one.trans hJ)).trans hJj
  have hσ := (mul_pos hℓ (mul_pos hT hβ)).trans_le hsσ
  have hφ : Tφ*(r/a)/(Real.sqrt A*j^3) ≤ ε₃ := by
    rw [mul_div_assoc,mul_comm Tφ]
    exact (le_div_iff₀ hTφ).mp (hβε.trans ((min_le_right ..).trans (min_le_left ..)))
  have hε' := hβε.trans ((min_le_right ..).trans (min_le_right ..))
  have hσ' := hσε.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hV₁ := (le_max_left V₁ Vφ).trans hV'
  have shrink {z : ℝ} (hc : chartCertificate P.f (pathRadiusFraction c (3+h)*r) z V₁
      ((2+(2*(37+1))^2+1)+2*(1+h)^2+((3+h)-2))) (hz : z ≤ y) : False := by
    obtain ⟨u,n,hu,hu',hn,hf⟩ := hc
    exact hfail ⟨u,n,hu,hu'.trans hz,hn.trans hN,hf.mono hR' hV₁⟩
  rcases parent S hr hj hA e hPr he hZ' hφ v hv hfour with ⟨T₁,hT₁,hTX,_,_,_,hjet⟩ | ⟨k,hk,hfact⟩
  · rcases choose S hr hj hA e hPr hra ha₁ hAA hjj he hZ' (hβε.trans (min_le_left ..)) v hv hfour
      (hfirst.symm ▸ hpos) hjℓ hℓ₁ with hearly | ⟨g,hg,hgx,T₂,hT₂,hx,hrad,htail,hlo,hfive,lift⟩
    · exact (shrink hearly hy).elim
    let x := Pi.single (M:=fun _ : Fin 2 ↦ ℝ) 0 g
    have hnx : ‖x‖ ≤ X := by simpa only [x,Pi.norm_single,Real.norm_eq_abs] using hgx
    have hxy : ‖x+ℓ • (0 : Fin 2 → ℝ)‖ ≤ X := by simpa only [smul_zero,add_zero] using hnx
    have hmove := T₁.micro_quartic_drift hT₁ hX hTX hℓ (fun z hz ↦ (hjet z hz).2) x 0 hxy
    simp only [smul_zero,add_zero,mul_div_assoc Tφ] at hmove
    have hlim := (le_div_iff₀ (by positivity : 0 < Dφ*Tφ*(X+1))).mp (hε'.trans (min_le_left ..))
    have hdist : ‖(movingRealRows (microProfile f x ℓ) 0).2.2-q‖ ≤ η/2 := by
      apply hmove.trans
      calc Dφ*(Tφ*β)*‖x‖ ≤ Dφ*(Tφ*β)*(X+1) := mul_le_mul_of_nonneg_left (by linarith only [hnx]) (by positivity)
           _ = β*(Dφ*Tφ*(X+1)) := by ring
           _ ≤ _ := hlim
    have hq' := norm_sub_le_norm_sub_add_norm_sub (movingRealRows (microProfile f x ℓ) 0).2.2 q roundQuarticCoefficients
    have hμ : ‖(movingRealRows (microProfile (realChartValue T₂.f) x ℓ) 0).2.2-roundQuarticCoefficients‖ ≤ η := by
      rw [hT₂]; linarith only [hq',hdist,hnear.trans (min_le_right .. : min (1/8:ℝ) (η/2) ≤ η/2)]
    have H := prepare T₂ x hℓ (mul_pos hT hβ) hsσ (hσ'.trans (min_le_left ..)) hx
      (by simpa only [β,mul_div_assoc T] using hrad) (by simpa only [β,mul_div_assoc T] using htail)
      (by rw [hT₂]; simpa only [mul_div_assoc T] using hlo)
      (by rw [hT₂]; simpa only [mul_div_assoc T] using hfive) hμ
    rcases H with ⟨m,hm,hfac⟩ | ⟨bin,ρ,hρ,hρ₁,hσρ,hsmall,hwin⟩
    · rw [hT₂] at hfac
      have hz := lift (v:=0) le_rfl hY.le hm hfac
      exact (shrink hz (by simpa only [mul_zero] using hy)).elim
    · refine ⟨g,hg,hgx,bin,ρ,hρ,hρ₁,hσρ,hsmall,?_⟩
      intro W hρW hWρ
      obtain ⟨hw,z,hz,m,hm,hfac⟩ := hwin W hρW hWρ
      rw [hT₂] at hfac hw
      have hW := hρ.trans_le hρW
      have hW₁ : W ≤ 1 := by linarith only [hWρ,hρ₁]
      have hσK : K*σ ≤ Y := by rw [mul_comm]; exact (le_div_iff₀ hK).mp (hσ'.trans (min_le_right ..))
      have hzY := hz.2.trans ((mul_le_of_le_one_right (mul_nonneg hK.le hσ.le) (pow_le_one₀ hW.le hW₁)).trans hσK)
      have hh := lift hz.1 hzY hm hfac
      refine ⟨hw,(le_of_not_ge (shrink hh)).trans ?_⟩
      calc _ = (2*δ^2*A*r^4*ℓ^4)*z := by ring
           _ ≤ (2*δ^2*A*r^4*ℓ^4)*(K*σ*W^5) := mul_le_mul_of_nonneg_left hz.2 (by positivity)
           _ = _ := by ring
  · have hfac := mul_le_mul_of_nonneg_right (signed_parent_factor_bound (δ:=δ) ha ha₁)
      ((mul_nonneg hM hBφ.le).trans (le_max_left (M*Bφ) (2*H^2)))
    have hVV := (le_max_right V₁ Vφ).trans hV'
    exact (hfail ⟨0,_,le_rfl,hy,by omega,hfact.mono hR' ((max_le_max_left _ hfac).trans hVV)⟩).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
