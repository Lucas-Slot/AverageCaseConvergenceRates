import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCurvatureCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TargetDiskDerivatives

/-! Fourth-order growth and the corresponding real jets at the horizontal root cluster. -/

noncomputable section

open Set Metric
open scoped Topology ComplexOrder

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem horizontal_radius_of_small_curvature {D b K j L : ℝ} (hD : 0 ≤ D) (hj : 0 < j)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hb : b ≤ L*j) (h : D^2 ≤ K*j*(b+D)) :
    D ≤ max 1 (K*(1+L))*j := by
  by_cases hs : D ≤ j
  · exact hs.trans (le_mul_of_one_le_left hj.le (le_max_left ..))
  have hd := hj.trans (lt_of_not_ge hs)
  have hsum : b+D ≤ (1+L)*D := by
    nlinarith only [hb,mul_le_mul_of_nonneg_left (le_of_not_ge hs) hL]
  have hbound : D ≤ K*(1+L)*j := by
    apply le_of_mul_le_mul_right (a:=D) _ hd
    nlinarith only [h,mul_le_mul_of_nonneg_left hsum (mul_nonneg hK hj.le)]
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hj.le)

namespace HorizontalCurvatureQuartic

variable {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {ρ : DiskCompression}
    (P : HorizontalCurvatureQuartic f S ρ a₄)

def center : Fin 2 → ℝ := Pi.single 0 (S*P.first.re)

/-- Undoing the preparation and its two dilations bounds the original objective on
a complex ball about the real center of the roots. -/
theorem physical_disk {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1/4) (hS : 0 < S)
    (hρ : 0 < (ρ:ℝ)) (h₄ : 0 ≤ a₄) (hD : P.rootRadius ≤ s) (hb : P.verticalCurvature ≤ s) :
    let F (z : Fin 2 → ℂ) := f (realSlice P.center+z)
    AnalyticOnNhd ℂ F (ball 0 ((S*(ρ:ℝ))*s)) ∧ ∀ z ∈ ball 0 ((S*(ρ:ℝ))*s),
      ‖F z‖ ≤ (40000000*a₄*S^4)*s^4 := by
  intro F
  let R := S*(ρ:ℝ)
  let X (z : Fin 2 → ℂ) := z 0/(S:ℂ)
  let Y (z : Fin 2 → ℂ) := z 1/(R:ℂ)
  let φ (z : Fin 2 → ℂ) := ((P.first.re:ℂ)+X z,Y z)
  have hR : 0 < R := mul_pos hS hρ
  have hRS : R ≤ S := mul_le_of_le_one_right hS.le ρ.property.2
  obtain ⟨hc,_,r,hr,he⟩ := horizontal_pair_center_data P.roots.2.2.1 P.roots.2.2.2 P.axis
  have hxs (z : Fin 2 → ℂ) (hz : z ∈ ball 0 (R*s)) : ‖X z‖ ≤ s ∧ ‖Y z‖ ≤ s := by
    have H (i : Fin 2) := (norm_le_pi_norm z i).trans (mem_ball_zero_iff.mp hz).le
    dsimp only [X,Y]
    rw [norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hS.le,
      Complex.norm_real,Real.norm_of_nonneg hR.le]
    exact ⟨(div_le_iff₀ hS).mpr (by nlinarith only [H 0,mul_le_mul_of_nonneg_right hRS hs.le]),
      (div_le_iff₀ hR).mpr (by nlinarith only [H 1])⟩
  have hm (z : Fin 2 → ℂ) (hz : z ∈ ball 0 (R*s)) : φ z ∈ ball 0 1 := by
    obtain ⟨hx,hy⟩ := hxs z hz
    have ht := norm_add_le (P.first.re:ℂ) (X z)
    rw [Complex.norm_real,Real.norm_eq_abs] at ht
    exact mem_ball_zero_iff.mpr (max_lt (by linarith only [ht,hc,hx,hs₁])
      (by linarith only [hy,hs₁]))
  have hX (z : Fin 2 → ℂ) : AnalyticAt ℂ X z :=
    ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).div_const
  have hY (z : Fin 2 → ℂ) : AnalyticAt ℂ Y z :=
    ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).div_const
  have hφ (z : Fin 2 → ℂ) : AnalyticAt ℂ φ z := (analyticAt_const.add (hX z)).prod (hY z)
  obtain ⟨u,hu,huv⟩ := horizontal_reciprocal_unit_square P.unitSeries P.unit_close
  let m (z : Fin 2 → ℂ) := horizontalTranslatedMonic P.coeff P.first.re (X z,Y z)
  let g (z : Fin 2 → ℂ) := (u (φ z))^2*((a₄:ℂ)*(S:ℂ)^4*m z)
  have eqn (z : Fin 2 → ℂ) (hz : z ∈ ball 0 (R*s)) : F z = g z := by
    have hv := mem_ball_zero_iff.mp (hm z hz)
    have h := P.prepared (φ z).1 (φ z).2 ((le_max_left .. : ‖(φ z).1‖ ≤ ‖φ z‖).trans_lt hv)
      ((le_max_right .. : ‖(φ z).2‖ ≤ ‖φ z‖).trans_lt hv)
    have hSc : (S:ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    have hρc : ((ρ:ℝ):ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hmap : (S:ℂ) • ![(φ z).1,(ρ:ℂ)*(φ z).2] = realSlice P.center+z := by
      ext i
      fin_cases i <;> simp [φ,X,Y,R,center,realSlice,smul_eq_mul,Pi.single_apply] <;> field_simp <;> ring
    rw [hmap] at h
    change F z*wienerEval P.unitSeries (φ z) = (a₄:ℂ)*(S:ℂ)^4*m z at h
    dsimp only [g]
    rw [← h,show (u (φ z))^2*(F z*wienerEval P.unitSeries (φ z)) =
      F z*((u (φ z))^2*wienerEval P.unitSeries (φ z)) by ring,(huv _ (hm z hz)).1,mul_one]
  constructor
  · intro z hz
    have hxy := hxs z hz
    have hxy' : (X z,Y z) ∈ closedBall (0 : ℂ × ℂ) (1/2) := mem_closedBall_zero_iff.mpr
      (max_le (by linarith only [hxy.1,hs₁]) (by linarith only [hxy.2,hs₁]))
    have hm' : AnalyticAt ℂ m z :=
      (horizontalTranslatedMonic_analytic P.analytic _ _ hxy').comp
        (f:=fun v ↦ (X v,Y v)) ((hX z).prod (hY z))
    have hg : AnalyticAt ℂ g z :=
      (((hu _ (hm z hz)).comp (f:=φ) (hφ z)).pow 2).mul (analyticAt_const.mul hm')
    apply hg.congr
    filter_upwards [isOpen_ball.mem_nhds hz] with v hv
    exact (eqn v hv).symm
  · intro z hz
    have hcurv : (P.verticalSeries.coeff 2).re ≤ s^2 := by
      apply le_trans _ (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2)
      change _ ≤ (Real.sqrt _)^2
      rw [Real.sq_sqrt']
      exact le_max_left .. 
    have H : ‖m z‖ ≤ 20000000*s^4 := horizontal_curvature_scale_bidisk P.analytic
      (fun y hy i ↦ ((P.coefficients y hy).1 i).trans (by norm_num))
      (fun x y hx hy ↦ P.nonnegative _ _ (by linarith) (by linarith))
      hc hs hs₁ hD hr he P.vertical hcurv _ _ (hxs z hz).1 (hxs z hz).2
    rw [eqn z hz]
    simp only [g,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg h₄,Real.norm_of_nonneg hS.le]
    apply (mul_le_mul (huv _ (hm z hz)).2.1
      (mul_le_mul_of_nonneg_left H (mul_nonneg h₄ (pow_nonneg hS.le _))) (by positivity) (by norm_num)).trans_eq
    ring

/-- All real derivatives through order three of the objective satisfy the
scale-four jet bounds throughout the inner half of the same disk. -/
theorem real_jets {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1/4) (hS : 0 < S)
    (hρ : 0 < (ρ:ℝ)) (h₄ : 0 ≤ a₄) (hD : P.rootRadius ≤ s) (hb : P.verticalCurvature ≤ s)
    {k : ℕ} (hk : k ≤ 3) {x : Fin 2 → ℝ} (hx : ‖x‖ ≤ (S*(ρ:ℝ))*s/2) :
    ‖iteratedFDeriv ℝ k (realChartValue f) (P.center+x)‖ ≤
      (16/(S*(ρ:ℝ)))^k*(40000000*a₄*S^4)*s^(4-k) := by
  let b := S*(ρ:ℝ)
  let F (z : Fin 2 → ℂ) := f (realSlice P.center+z)
  obtain ⟨hf,hM⟩ := P.physical_disk hs hs₁ hS hρ h₄ hD hb
  have hb' : 0 < b := mul_pos hS hρ
  let δ := b*s/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have hx' : ‖realSlice x‖ < b*s-(k:ℝ)*δ := by
    have H := mul_le_mul_of_nonneg_right hk' hδ.le
    dsimp only [δ] at H ⊢
    nlinarith only [H,hx,norm_realSlice_le x,mul_pos hb' hs]
  have hdiff := realChartValue_norm_jet (k:=k) isOpen_ball hf
    (mem_ball_zero_iff.mpr ((norm_realSlice_le x).trans_lt (by nlinarith only [hx,mul_pos hb' hs])))
  have hcauchy := chart_iteratedFDeriv_bound hδ hf hM k (mem_ball_zero_iff.mpr hx')
  have hfun : realChartValue F = (fun y ↦ realChartValue f (P.center+y)) := by
    funext y
    have he : realSlice (P.center+y) = realSlice P.center+realSlice y := by
      funext i; simp [realSlice]
    simp only [realChartValue,F,he]
  change ‖iteratedFDeriv ℝ k (realChartValue F) x‖ ≤ _ at hdiff
  rw [hfun,iteratedFDeriv_comp_add_left] at hdiff
  apply (hdiff.trans hcauchy).trans_eq
  change (2/δ)^k*(_*s^4) = (16/b)^k*_*s^(4-k)
  dsimp only [δ]
  interval_cases k <;> norm_num <;> field_simp [hs.ne',hb'.ne'] <;> ring

/-- Below a fixed multiple of the width, vertical curvature gives all four small
jets required by the horizontal grid restart. The constants are uniform over
the prepared objectives and over their widths. -/
theorem low_curvature_center_jets {K L W S : ℝ} {ρ : DiskCompression}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hW : 0 ≤ W) (hS : 0 < S) (hρ : 0 < (ρ:ℝ)) :
    ∃ j₀ D : ℝ, 0 < j₀ ∧ 0 ≤ D ∧ ∀ {f : (Fin 2 → ℂ) → ℂ} {a₄ j : ℝ}
      (P : HorizontalCurvatureQuartic f S ρ a₄), 0 ≤ a₄ → a₄ ≤ W → 0 < j → j ≤ j₀ →
      P.rootRadius^2 ≤ K*j*(P.verticalCurvature+P.rootRadius) → P.verticalCurvature ≤ L*j →
      ∀ k < 4, ‖iteratedFDeriv ℝ k (realChartValue f) P.center‖ ≤ D*j^(4-k) := by
  let R := max (max 1 (K*(1+L))) L
  let C := max 1 (16/(S*(ρ:ℝ)))
  have hR : 1 ≤ R := (le_max_left ..).trans (le_max_left ..)
  have hC : 1 ≤ C := le_max_left ..
  have hR₀ := zero_lt_one.trans_le hR
  let A := 40000000*W*S^4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨1/(4*R),C^3*A*R^4,by positivity,mul_nonneg (mul_nonneg (by positivity) hA) (by positivity),?_⟩
  intro f a₄ j P h₄ h₄W hj hj₀ hsize hb k hk
  have hw : R*j ≤ 1/4 := by
    have H := (le_div_iff₀ (by positivity : 0 < 4*R)).mp hj₀
    nlinarith only [H]
  have hD : P.rootRadius ≤ R*j := (horizontal_radius_of_small_curvature P.rootRadius_nonneg hj hK hL hb hsize).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) hj.le)
  have hB := hb.trans (mul_le_mul_of_nonneg_right (le_max_right .. : L ≤ R) hj.le)
  have H := P.real_jets (mul_pos hR₀ hj) hw hS hρ h₄ hD hB (k:=k) (by omega)
    (x:=0) (by rw [norm_zero]; positivity)
  rw [add_zero,mul_pow R j] at H
  have ha : 40000000*a₄*S^4 ≤ A := by
    dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_right h₄W (by positivity : 0 ≤ S^4)]
  have hc' : (16/(S*(ρ:ℝ)))^k ≤ C^3 :=
    (pow_le_pow_left₀ (by positivity) (le_max_right ..) k).trans (pow_le_pow_right₀ hC (by omega))
  have hr' : R^(4-k) ≤ R^4 := pow_le_pow_right₀ hR (by omega)
  apply H.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hj.le _)
  exact mul_le_mul (mul_le_mul hc' ha (by positivity) (by positivity)) hr' (by positivity)
    (mul_nonneg (by positivity) hA)

end HorizontalCurvatureQuartic
end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
