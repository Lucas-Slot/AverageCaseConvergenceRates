import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTransverseMinimum
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexRealWellDepth

/-! The shallow real well supplies the weak-line Taylor windows and the
lower bound on the unused Hessian minimum in the same frame. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_shallow_axis_windows {c : ℕ → ℕ → ℝ} {a B τ : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ)
    (h₄ : c 0 4=a) (ha : |a| ≤ B*τ^2) (hm : vertexLineJetMass c ≤ B*τ^2) :
    (∀ i ≤ 5, |c 0 i| ≤ B*τ^2) ∧ |c 1 0| ≤ (B+1)*τ ∧ |c 1 1| ≤ (B+1)*τ := by
  unfold vertexLineJetMass at hm
  have H (z : ℝ) (hz : z^2 ≤ B*τ^2) : |z| ≤ (B+1)*τ := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow]
    apply hz.trans (mul_le_mul_of_nonneg_right _ (sq_nonneg _))
    nlinarith only [sq_nonneg B,hB]
  refine ⟨?_,H _ ?_,H _ ?_⟩
  · intro i hi
    interval_cases i <;> first | exact h₄ ▸ ha |
      linarith only [hm,sq_nonneg (c 1 1),sq_nonneg (c 1 0),abs_nonneg (c 0 0),
        abs_nonneg (c 0 1),abs_nonneg (c 0 2),abs_nonneg (c 0 3),abs_nonneg (c 0 5)]
  all_goals linarith only [hm,sq_nonneg (c 1 1),sq_nonneg (c 1 0),abs_nonneg (c 0 0),
    abs_nonneg (c 0 1),abs_nonneg (c 0 2),abs_nonneg (c 0 3),abs_nonneg (c 0 5)]

structure VertexShallowTransverseRows (c : ℕ → ℕ → ℝ) (D B τ : ℝ) : Prop where
  lower_rows : ∀ i j, i+j ≤ 4 → |c i j| ≤ D
  fifth_row : ∀ i j, i+j=5 → |c i j| ≤ D*τ
  weak : ∀ i ≤ 5, |c 0 i| ≤ B*τ^2
  slope : ∀ j ≤ 4, |c 1 j| ≤ (D+B+1)*τ

theorem vertex_shallow_transverse_parent (P : TaylorParent 2) {x : Fin 2 → ℝ} {D B τ κ : ℝ}
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hτ : 0 < τ) (hκ : 0 < κ) (hx : 2*‖x‖ ≤ (P.L : ℝ))
    (hr : 1/(P.L : ℝ)^2 ≤ D*τ^2) (ht : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hd : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (realChartValue P.f) x‖ ≤ D)
    (h₅ : ‖iteratedFDeriv ℝ 5 (realChartValue P.f) x‖ ≤ D*τ)
    (w : VertexWellDirection (realChartValue P.f) x κ) (ha : |w.depth| ≤ B*τ^2)
    (hm : vertexLineJetMass w.coeff ≤ B*τ^2) :
    let E := 2*8^6*D
    ∃ (V : TaylorParent 2) (v : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ),
      V.f=P.f ∘ vertexFrameChart x (vertexWellNormal w.e w.s) w.axis ∧ HasFPowerSeriesAt V.f v 0 ∧
      vertexJetCoeff v=w.coeff ∧ 1/(V.L : ℝ)^2 ≤ E*τ^2 ∧ V.K/(V.L : ℝ)^2 ≤ E*τ^2 ∧
      (V.K+1)*(V.L : ℝ)^4 ≤ (P.K+1)*(P.L : ℝ)^4 ∧
      VertexShallowTransverseRows w.coeff E B τ ∧ κ ≤ 2*w.coeff 2 2-4*w.depth := by
  intro E
  let n := vertexTiltedNormal w.e w.s 1
  let u := vertexTiltedWeak w.e w.s 1
  obtain ⟨hu,hn⟩ := vertex_tilted_norm w.unit w.slope_bound zero_le_one
  norm_num only [mul_one] at hn hu
  obtain ⟨V,hV,hVL,hVK,hamp⟩ := vertex_translated_parent P hD hx hn hu hr ht
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hx' : ‖x‖ < (P.L : ℝ) := by linarith only [hx,hL]
  obtain ⟨p,hp⟩ := P.family.analytic _ (ball_subset_closedBall (mem_ball_zero_iff.mpr
    (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ))))
  let v := vertexFrameSeries p n u
  have hv : HasFPowerSeriesAt V.f v 0 := hV ▸ vertexFrameSeries_analytic hp n u
  have heq : vertexJetCoeff v=w.coeff := by
    funext i j
    change vertexJetCoeff (vertexFrameSeries p (vertexTiltedNormal w.e w.s 1) (vertexTiltedWeak w.e w.s 1)) i j =
      vertexLineCoeff (realChartValue P.f) x w.e w.s i j
    simpa only [one_pow,one_mul] using vertex_line_dilate P hx' hp w.e w.s 1 i j
  have hc := vertex_well_critical_axis P hx' w.e w.s hκ.le w.mixed_cubic w.stationary w.curvature
  have hrows (i j : ℕ) := vertex_frame_coeff_bound P hx' hp hn hu i j
  change ∀ i j, |vertexJetCoeff v i j| ≤ _ at hrows
  rw [heq] at hrows
  obtain ⟨hweak,hlin,hmix⟩ := vertex_shallow_axis_windows hB hτ hc.depth ha hm
  have hdpos := zero_lt_one.trans_le hD
  have hbig : 32*D ≤ E := by dsimp only [E]; norm_num <;> linarith only [hD]
  have hE := (by positivity : 0 ≤ 32*D).trans hbig
  have hlower (i j : ℕ) (hk : i+j ≤ 4) : |w.coeff i j| ≤ E := by
    have H := mul_le_mul (hd _ hk) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
      (by positivity : 0 ≤ (2:ℝ)^(i+j)) hdpos.le
    exact (hrows i j).trans (H.trans (by norm_num <;> linarith only [hbig,hdpos]))
  have hfifth (i j : ℕ) (hk : i+j=5) : |w.coeff i j| ≤ E*τ := by
    have H := hrows i j
    rw [hk] at H
    exact H.trans ((mul_le_mul_of_nonneg_right h₅ (by norm_num : 0 ≤ (2:ℝ)^5)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hbig hτ.le]))
  have hc₁₂ : w.coeff 1 2=0 := hc.mixed_cubic
  have hc₁₃ : w.coeff 1 3=0 := hc.stationary
  have hframe : V.f=P.f ∘ vertexFrameChart x (vertexWellNormal w.e w.s) w.axis := by
    simpa only [n,u,vertexTiltedNormal,vertexTiltedWeak,one_smul,VertexWellDirection.axis,vertexWellNormal,
      vertexWellAxis] using hV
  refine ⟨V,v,hframe,hv,heq,hVL,?_,hamp,⟨hlower,hfifth,hweak,?_⟩,hc.curvature⟩
  · rw [mul_div_assoc] at hVK
    linarith only [hVK,mul_nonneg hE (sq_nonneg τ)]
  · have H : (B+1)*τ ≤ (E+B+1)*τ := mul_le_mul_of_nonneg_right (by linarith only [hE]) hτ.le
    intro j hj
    interval_cases j
    · exact hlin.trans H
    · exact hmix.trans H
    · rw [hc₁₂,abs_zero]; positivity
    · rw [hc₁₃,abs_zero]; positivity
    · exact (hfifth 1 4 (by decide)).trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) hτ.le)

theorem vertex_shallow_unused_hessian (P : TaylorParent 2) {x : Fin 2 → ℝ} {D B τ κ : ℝ}
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hκ : 0 < κ) (hx : 2*‖x‖ ≤ (P.L : ℝ))
    (hr : 1/(P.L : ℝ)^2 ≤ D*τ^2) (ht : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hd : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (realChartValue P.f) x‖ ≤ D)
    (h₅ : ‖iteratedFDeriv ℝ 5 (realChartValue P.f) x‖ ≤ D*τ)
    (w : VertexWellDirection (realChartValue P.f) x κ) (ha : |w.depth| ≤ B*τ^2)
    (hm : vertexLineJetMass w.coeff ≤ B*τ^2) :
    ∀ R : ℝ, 0 ≤ R → -vertexTransverseFloorCost R (2*8^6*D) B*τ ≤ vertexTransverseMinimum w.coeff R := by
  obtain ⟨V,v,_,hv,hv',hVL,hVK,_,hb,_⟩ := vertex_shallow_transverse_parent P hD hB hτ hκ hx hr ht hd h₅ w ha hm
  intro R hR
  have H := vertex_transverse_minimum_floor V hv hR (by positivity : 0 ≤ 2*8^6*D) hB hτ hτ₁ hVL hVK
  rw [hv'] at H
  exact H hb.weak (fun i hi ↦ hb.fifth_row _ _ (by omega)) hb.lower_rows

structure VertexRealWellHessianBounds {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} {κ : ℝ}
    (w : Fin 2 → VertexWellDirection f x κ) (D B τ : ℝ) : Prop extends VertexRealWellBounds w B τ where
  unused_hessian : ∃ i, |(w i).depth| ≤ B*τ^2 ∧ vertexLineJetMass (w i).coeff ≤ B*τ^2 ∧
    ∀ R : ℝ, 0 ≤ R → -vertexTransverseFloorCost R (2*8^6*D) B*τ ≤ vertexTransverseMinimum (w i).coeff R

theorem vertex_real_well_hessian_bounds (P : TaylorParent 2) {x : Fin 2 → ℝ} {D B τ κ : ℝ}
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hκ : 0 < κ) (hx : 2*‖x‖ ≤ (P.L : ℝ))
    (hr : 1/(P.L : ℝ)^2 ≤ D*τ^2) (ht : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hd : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (realChartValue P.f) x‖ ≤ D)
    (h₅ : ‖iteratedFDeriv ℝ 5 (realChartValue P.f) x‖ ≤ D*τ)
    (w : Fin 2 → VertexWellDirection (realChartValue P.f) x κ) (H : VertexRealWellBounds w B τ) :
    VertexRealWellHessianBounds w D B τ := by
  obtain ⟨i,ha,hm⟩ := H.shallow
  exact ⟨H,i,ha,hm,vertex_shallow_unused_hessian P hD hB hτ hτ₁ hκ hx hr ht hd h₅ _ ha hm⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
