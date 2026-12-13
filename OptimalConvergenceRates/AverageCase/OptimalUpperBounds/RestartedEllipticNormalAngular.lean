import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalPreparedScale

/-! On a restarted Taylor disk the radius times the perturbation scale and the
parent amplitude are bounded. The early angular certificate then has a
uniform amplitude on the restarted target. -/

noncomputable section

open Set Metric Complex Polynomial Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_frame_amplitude_bound (T F : TaylorParent 2) {s E A B : ℝ} (hs : 0 ≤ s)
    (hE : 0 ≤ E) (hA : T.K ≤ A) (hB : (T.L:ℝ)*s ≤ B)
    (hr : 1/(F.L:ℝ)^2 ≤ E*s^2) (ha : (F.K+1)*(F.L:ℝ)^4 ≤ (T.K+1)*(T.L:ℝ)^4) :
    F.K+1 ≤ (A+1)*(E*B^2)^2 := by
  have hL : 0 < (F.L:ℝ) := F.radius_pos
  have H := (div_le_iff₀ (sq_pos_of_pos hL)).mp hr
  have hF : 0 ≤ F.K+1 := by linarith only [F.bound_nonneg]
  have hT : 0 ≤ T.K+1 := by linarith only [T.bound_nonneg]
  have hLT : 0 < (T.L:ℝ) := T.radius_pos
  have hB' := mul_nonneg hLT.le hs
  calc F.K+1 ≤ (F.K+1)*(E*s^2*(F.L:ℝ)^2)^2 := le_mul_of_one_le_right hF (one_le_pow₀ H)
       _ = ((F.K+1)*(F.L:ℝ)^4)*(E*s^2)^2 := by ring
       _ ≤ ((T.K+1)*(T.L:ℝ)^4)*(E*s^2)^2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
       _ = (T.K+1)*(E*((T.L:ℝ)*s)^2)^2 := by ring
       _ ≤ _ := mul_le_mul (add_le_add_left hA 1) (pow_le_pow_left₀ (mul_nonneg hE (sq_nonneg _))
         (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB' hB 2) hE) 2) (sq_nonneg _) (hT.trans (add_le_add_left hA 1))

theorem elliptic_bounded_parent_angular {P b D A B : ℝ} (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hA : 0 ≤ A) : ∃ W E ε θ : ℝ, 1 ≤ W ∧ 0 ≤ E ∧ 0 < ε ∧ 0 < θ ∧ θ ≤ 1/8 ∧
    ∀ (T : TaylorParent 2) {g x s}, EllipticNormalCenter g P θ (realChartValue T.f) x →
      0 < s → s ≤ ε → T.K ≤ A → (T.L:ℝ)*s ≤ B → 2*P ≤ (T.L:ℝ) →
      1/(T.L:ℝ)^2 ≤ D*s^2 → T.K/(T.L:ℝ)^2 ≤ D*s^2 →
      (∀ k ≤ 4, ‖iteratedFDeriv ℝ k (realChartValue T.f) x‖ ≤ D) →
      ‖iteratedFDeriv ℝ 5 (realChartValue T.f) x‖ ≤ D*s →
      Nonempty (EllipticAngularParent T.f x (ellipticNormalCoordinates g (realChartValue T.f) x) W s
        ((T.K+1)*(T.L:ℝ)^4)) ∨ ∃ m ≤ 6, LocalSquareFactors T.f b 0 E m := by
  let D₁ := 2*8^6*D
  have hD₁ : 1 ≤ D₁ := by dsimp only [D₁]; linarith only [hD]
  let P₀ := max 1 (8*(b+P))
  obtain ⟨η,R,L,ε,hη,hR,hL,hε,test⟩ := elliptic_normal_parent_angular (le_max_left .. : 1 ≤ P₀) hD₁
  let θ := min (1/8) (η/8)
  let W := max D₁ L
  let E := R^4*(1296*((A+1)*(D₁*B^2)^2))
  have hW := hD₁.trans (le_max_left D₁ L)
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ' : θ ≤ 1/8 := min_le_left ..
  refine ⟨W,E,ε,θ,hW,by dsimp only [E]; positivity,hε,hθ,hθ',?_⟩
  intro T g x s H hs hσε hTA hTB hlen hrad htail hlow hfifth
  let w := ellipticNormalCoordinates g (realChartValue T.f) x
  have hnx : ‖x‖ ≤ P := H.center_norm.trans (by linarith)
  have hx := mem_closedBall_zero_iff.mpr hnx
  have hxin : ‖x‖ < (T.L:ℝ) := by linarith only [hnx,hlen,hP]
  obtain ⟨p,hp⟩ := T.family.analytic _ (ball_subset_closedBall (mem_ball_zero_iff.mpr
    (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (T.L:ℝ))))
  obtain ⟨_,_,hq₁,hd,hdb⟩ := H.parameter_bounds hθ'
  have hd₀ : w 2 ≠ 0 := by linarith only [hd]
  let q := g (ellipticRawQuartic (ellipticMeasuredRows (realChartValue T.f) x))
  have hf := H.frame x hx
  have hpar (i : Fin 5) : |q i-ellipticRoundParameters i| ≤ θ :=
    (norm_le_pi_norm (q-ellipticRoundParameters) i).trans hf.1.le
  have hcoord {a : ℝ} (h : |a-0| ≤ θ) : |a| ≤ θ := by simpa only [sub_zero] using h
  have hθ₈ : 8*θ ≤ η := by linarith only [min_le_right (1/8:ℝ) (η/8)]
  have hquart (i : ℕ) : ‖(Polynomial.C (w 0)*(1+X^2)^2+circleHarmonic 4 (w 3) (w 4)-roundQuarticRow).coeff i‖ ≤ η :=
    (elliptic_normal_quartic_closeness (hpar 0) (hcoord (hpar 3)) (hcoord (hpar 4)) i).trans hθ₈
  have hw : ellipticNonlinearJetChart w=ellipticMeasuredRows (realChartValue T.f) x := hf.2.2.1
  obtain ⟨h₇,h₈⟩ := H.trace_zero
  have hquad := elliptic_normal_frame_quadratic T hxin hp w hw hd₀
  obtain ⟨hc,hq⟩ := elliptic_normal_frame_rows T hxin hp w hw hd₀ h₇ h₈
  obtain ⟨N,hN,hnp,hnr,hnt,hna,hn5,hn5',hnlo⟩ := elliptic_translated_normal_parent T hp hD hs hq₁ hd
    (by linarith only [hnx,hlen]) hrad htail hlow hfifth
  have ht : N.K/(N.L:ℝ)^2 ≤ D₁*s^2 :=
    (div_le_div_of_nonneg_right (by linarith only [N.bound_nonneg]) (sq_nonneg _)).trans hnt
  rcases test N hnp hs hσε hnr ht hn5 hnlo (fun i ↦ hq.symm ▸ hquart i) (w 0) (w 5) (w 6) (w 3) (w 4) hc hq with
    hwin | ⟨m,hm,hfactors⟩
  · have hwin' := mul_le_mul_of_nonneg_right (le_max_right D₁ L) hs.le
    have H₁ := mul_le_mul_of_nonneg_right (le_max_left D₁ L) (sq_nonneg s)
    have H₂ := mul_le_mul_of_nonneg_right (le_max_left D₁ L) hs.le
    have hAmp : 0 ≤ (T.K+1)*(T.L:ℝ)^4 := mul_nonneg (by linarith only [T.bound_nonneg]) (pow_nonneg T.radius_pos.le _)
    exact Or.inl ⟨⟨N,_,hN,hnp,hnr.trans H₁,hnt.trans H₁,hna.trans (le_mul_of_one_le_right hAmp hW),
      fun k hk v hv ↦ (hnlo k hk v hv).trans (le_max_left ..),fun y hy ↦ (hn5' y hy).trans H₂,hquad,hc,hq,
      hwin.1.trans hwin',hwin.2.1.trans hwin',hwin.2.2.1.trans hwin',hwin.2.2.2.trans hwin'⟩⟩
  · rw [hN] at hfactors
    have hcover : 2*(b+‖x‖) ≤ P₀/4 := by linarith only [hnx,le_max_right 1 (8*(b+P))]
    have hfac := elliptic_normal_frame_coverage hq₁ hdb hd₀ hcover hfactors
    have hcap := elliptic_frame_amplitude_bound T N hs.le (zero_le_one.trans hD₁) hTA hTB hnr hna
    exact Or.inr ⟨m,hm,hfac.mono le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap (by norm_num)) (by positivity))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
