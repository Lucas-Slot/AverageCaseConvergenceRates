import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCurvatureJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FiveBlockTargetStop

/-! Local bounded squares at the scale of a large vertical quadratic coefficient. -/

noncomputable section

open Set Metric
open scoped ComplexOrder

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A nonzero quadratic coefficient rules out a stopped planar input at a
fixed sufficiently small radius, independently of its quartic coefficient. -/
theorem vertical_quadratic_local_squares {K : ℝ} (hK : 0 ≤ K) :
    ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ ∀ {f : (Fin 2 → ℂ) → ℂ} {s : FormalMultilinearSeries ℂ ℂ ℂ},
      StoppingFamily 2 f 1 K → HasFPowerSeriesAt (fun y ↦ f (Pi.single 1 y)) s 0 →
      1 ≤ (s.coeff 2).re → ∃ m ≤ 3, LocalSquareFactors f R 0 B m := by
  obtain ⟨c,B,hc,_,hB,H⟩ := stationary_stopping 1 hK
  let r := 1/(2*B)
  have hB₀ := zero_lt_one.trans_le hB
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1/2 := (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)).mpr (by linarith)
  have hBr : B*r = 1/2 := by dsimp [r]; field_simp
  refine ⟨c*r,B,mul_pos hc hr,hB₀,?_⟩
  intro f s hf hs hs₂
  let P : StoppingInput 2 := ⟨f,1,K,r,hr,by simpa using hr₁,by norm_num,hK,hf⟩
  rcases H P rfl with hex | ⟨k,T,hstop⟩
  · exact hex
  obtain ⟨q,hq,hjet⟩ := planar_stopped_jets hstop
  let L : ℂ →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.single ℂ (fun _ : Fin 2 ↦ ℂ) 1
  have hq' : HasFPowerSeriesAt f q (L 0) := by simpa [P] using hq
  have he := (hq'.compContinuousLinearMap (u:=L)).eq_formalMultilinearSeries hs
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ (p.coeff 2).re) he
  let v : Fin 2 → ℝ := Pi.single 1 1
  have hv : ‖v‖ ≤ 1 := by simp [v,Pi.norm_single]
  have hw : realSlice v = L 1 := by ext i; by_cases h : i=1 <;> simp [realSlice,v,L,Pi.single_apply,h]
  have H := hjet (2:Fin 4) v hv
  change |directionalCoeff q (realSlice v) 2| ≤ (B*r)^2 at H
  change directionalCoeff q (L 1) 2 = (s.coeff 2).re at hcoeff
  rw [hw,hcoeff,hBr] at H
  linarith only [hs₂,(le_abs_self (s.coeff 2).re).trans H]

/-- A sufficiently large curvature-to-width ratio makes both the root cloud
and the strip arbitrarily small on the curvature scale. -/
theorem horizontal_large_curvature_separation {K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ) :
    ∃ C > 0, ∀ {D b j : ℝ}, 0 ≤ D → 0 < j → C*j ≤ b →
      D^2 ≤ K*j*(b+D) → D ≤ b ∧ D+j ≤ γ*(b/128) := by
  let η := min 1 (γ/256)
  have he : 0 < η := lt_min zero_lt_one (by positivity)
  have he₁ : η ≤ 1 := min_le_left ..
  let C := (2*K+1)/η^2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro D b j hD hj hb h
  have hb₀ := (mul_pos hC hj).trans_le hb
  have hcost : (2*K+1)*j ≤ η^2*b := by
    have H := mul_le_mul_of_nonneg_left hb (sq_nonneg η)
    rw [show η^2*(C*j) = (2*K+1)*j by dsimp [C]; field_simp] at H
    exact H
  have he₂ : η^2 ≤ η := by simpa [sq] using mul_le_of_le_one_left he.le he₁
  have hcurv : 2*K*j ≤ b := by
    nlinarith only [hcost,hj.le,mul_le_mul_of_nonneg_right (he₂.trans he₁) hb₀.le]
  have hDb : D ≤ b := by
    by_contra! hbig
    have hd := hb₀.trans hbig
    have H := (mul_lt_mul_of_pos_left hbig hd)
    nlinarith only [h,H,mul_le_mul_of_nonneg_right hcurv hd.le,
      mul_le_mul_of_nonneg_left hbig.le (mul_nonneg hK hj.le)]
  have hsq : D^2 ≤ (η*b)^2 := by
    nlinarith only [h,mul_le_mul_of_nonneg_left hDb (mul_nonneg hK hj.le),
      mul_le_mul_of_nonneg_right hcost hb₀.le,mul_nonneg hj.le hb₀.le]
  have hDη : D ≤ η*b := by
    by_contra! hbig
    nlinarith only [hsq,mul_self_lt_mul_self (mul_nonneg he.le hb₀.le) hbig]
  have hjη : j ≤ η*b := by
    nlinarith only [hcost,mul_le_mul_of_nonneg_right he₂ hb₀.le,mul_nonneg hK hj.le]
  refine ⟨hDb,?_⟩
  nlinarith only [hDη,hjη,mul_le_mul_of_nonneg_right (min_le_right 1 (γ/256)) hb₀.le]

namespace HorizontalCurvatureQuartic

variable {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {ρ : DiskCompression}
    (P : HorizontalCurvatureQuartic f S ρ a₄)

def monicAtCenter (z : Fin 2 → ℂ) :=
  horizontalTranslatedMonic P.coeff P.first.re (z 0,z 1)

theorem verticalCurvature_le : P.verticalCurvature ≤ 22 := by
  let g (y : ℂ) := horizontalMonicValue (P.coeff y) P.first.re
  have analytic : AnalyticOnNhd ℂ g (closedBall 0 (1/2)) := by
    intro z hz
    have H := horizontalTranslatedMonic_analytic P.analytic P.first.re ((0:ℂ),z)
      (mem_closedBall_zero_iff.mpr (max_le (by norm_num) (mem_closedBall_zero_iff.mp hz)))
    simpa only [Function.comp_def,horizontalTranslatedMonic,add_zero,g] using
      H.comp (f:=fun t : ℂ ↦ ((0:ℂ),t)) (by fun_prop)
  have bound (z : ℂ) (hz : z ∈ closedBall 0 (1/2)) : ‖g z‖ ≤ 121 := by
    simpa only [g,horizontalTranslatedMonic,add_zero] using horizontalTranslatedMonic_bound
      ((Complex.abs_re_le_norm _).trans P.roots.2.2.1)
      (fun y hy i ↦ ((P.coefficients y hy).1 i).trans (by norm_num)) ((0:ℂ),z)
      (mem_closedBall_zero_iff.mpr (max_le (by norm_num) (mem_closedBall_zero_iff.mp hz)))
  have H := (directional_taylor_control P.vertical (R:=(1/2:NNReal)) (by norm_num)
    analytic.differentiableOn bound (1:ℂ)).1 2
  change ‖P.verticalSeries.coeff 2‖ ≤ _ at H
  norm_num at H
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num,((Complex.re_le_norm _).trans H).trans_eq (by norm_num)⟩

private theorem curvature_stopping_family (hb : 0 < P.verticalCurvature)
    (hD : P.rootRadius ≤ P.verticalCurvature) :
    let b := P.verticalCurvature
    StoppingFamily 2 (normalizedResidual P.monicAtCenter (b/128)) 1 (20000000*128^4) := by
  intro b
  let t := b/128
  have ht : 0 < t := by dsimp only [t,b]; positivity
  have ht₁ : t ≤ 1/4 := by dsimp only [t,b]; linarith only [P.verticalCurvature_le]
  have htb : t ≤ b := by dsimp only [t]; linarith only [hb]
  have htcoord {z : Fin 2 → ℂ} (hz : ‖z‖ ≤ 1) (i : Fin 2) : ‖(t:ℂ)*z i‖ ≤ t := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le ((norm_le_pi_norm z i).trans hz)
  have pairmem {z : Fin 2 → ℂ} (hz : ‖z‖ ≤ 1) :
      ((t:ℂ)*z 0,(t:ℂ)*z 1) ∈ closedBall (0 : ℂ × ℂ) (1/2) :=
    mem_closedBall_zero_iff.mpr (max_le (by linarith only [htcoord hz 0,ht₁])
      (by linarith only [htcoord hz 1,ht₁]))
  have hA (y : ℂ) (hy : ‖y‖ ≤ 1) (i : Fin 4) := ((P.coefficients y hy).1 i).trans
    (by norm_num : (1:ℝ)/64 ≤ 1)
  obtain ⟨hc,_,r,hr,he⟩ := horizontal_pair_center_data P.roots.2.2.1 P.roots.2.2.2 P.axis
  constructor
  · intro z hz
    have H := horizontalTranslatedMonic_analytic P.analytic P.first.re _ (pairmem (mem_closedBall_zero_iff.mp hz))
    have pair : AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ ((t:ℂ)*z 0,(t:ℂ)*z 1)) z :=
      (analyticAt_const.mul ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)).prod
        (analyticAt_const.mul ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z))
    exact (H.comp (f:=fun z : Fin 2 → ℂ ↦ ((t:ℂ)*z 0,(t:ℂ)*z 1)) pair).const_smul (c:=(t^4)⁻¹)
  · intro z hz
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have H : ‖P.monicAtCenter ((t:ℂ) • z)‖ ≤ 20000000*b^4 := by
      by_cases hsmall : b ≤ 1/4
      · have hb₂ : (P.verticalSeries.coeff 2).re ≤ b^2 := by
          change _ ≤ (Real.sqrt _)^2
          rw [Real.sq_sqrt']; exact le_max_left ..
        exact horizontal_curvature_scale_bidisk P.analytic hA
          (fun x y hx hy ↦ P.nonnegative _ _ (by linarith) (by linarith)) hc hb hsmall hD
          hr he P.vertical hb₂ _ _ ((htcoord hz' 0).trans htb) ((htcoord hz' 1).trans htb)
      · have H := horizontalTranslatedMonic_bound hc hA _ (pairmem hz')
        apply H.trans
        nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) (le_of_not_ge hsmall) 4]
    change ‖(t^4)⁻¹ • P.monicAtCenter ((t:ℂ) • z)‖ ≤ (20000000*128^4)*(1:ℝ)^4
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq
    dsimp only [t]; field_simp [show b ≠ 0 from hb.ne']
  · intro x hx
    have htx (i : Fin 2) : |t*x i| ≤ t := by
      rw [abs_mul,abs_of_pos ht]
      exact mul_le_of_le_one_right ht.le ((norm_le_pi_norm x i).trans hx)
    have H := P.nonnegative (P.first.re+t*x 0) (t*x 1)
      (by linarith only [abs_add_le P.first.re (t*x 0),htx 0,hc,ht₁])
      (by linarith only [htx 1,ht₁])
    apply smul_nonneg (by positivity : 0 ≤ (t^4)⁻¹)
    simpa [t,monicAtCenter,horizontalTranslatedMonic] using H

/-- On the vertical curvature scale the residual has a uniformly bounded real
vector of at most three squares on a fixed disk. -/
theorem curvature_local_squares :
    ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ ∀ {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {ρ : DiskCompression}
      (P : HorizontalCurvatureQuartic f S ρ a₄), 0 < P.verticalCurvature →
      P.rootRadius ≤ P.verticalCurvature → ∃ m ≤ 3, LocalSquareFactors
        (normalizedResidual P.monicAtCenter (P.verticalCurvature/128)) R 0 B m := by
  obtain ⟨R,B,hR,hB,H⟩ := vertical_quadratic_local_squares (by norm_num : (0:ℝ) ≤ 20000000*128^4)
  refine ⟨R,B,hR,hB,?_⟩
  intro f S a₄ ρ P hb hD
  let b := P.verticalCurvature
  let t := b/128
  let g (y : ℂ) := horizontalMonicValue (P.coeff y) P.first.re
  have hline : normalizedResidual g t = fun y ↦ normalizedResidual P.monicAtCenter t (Pi.single 1 y) := by
    funext y
    simp [normalizedResidual,g,monicAtCenter,horizontalTranslatedMonic,Pi.single_apply]
  apply H (P.curvature_stopping_family hb hD) (s:=normalizedJet P.verticalSeries t)
  · rw [← hline]
    exact normalizedResidual_series P.vertical t
  · change 1 ≤ directionalCoeff (normalizedJet P.verticalSeries t) (1:ℂ) 2
    rw [normalizedJet_direction]
    have hb' : (P.verticalSeries.coeff 2).re = b^2 :=
      (Real.sq_sqrt (Real.sqrt_pos.mp hb).le).symm
    change 1 ≤ (P.verticalSeries.coeff 2).re*t^2/t^4
    rw [hb']
    have ht : 0 < t := div_pos hb (by norm_num)
    apply (le_div_iff₀ (pow_pos ht _)).mpr
    dsimp only [t]
    nlinarith only [pow_nonneg hb.le 4]

/-- The factors are uniform before the separation tolerance is chosen. On
every large-curvature failure the inner disk contains the entire root cloud
and the target strip with any prescribed relative margin. -/
theorem large_curvature_local_certificate :
    ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ ∀ {K γ : ℝ}, 0 ≤ K → 0 < γ → ∃ C > 0,
    ∀ {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {ρ : DiskCompression}
      (P : HorizontalCurvatureQuartic f S ρ a₄) {j : ℝ}, 0 < j → C*j ≤ P.verticalCurvature →
      P.rootRadius^2 ≤ K*j*(P.verticalCurvature+P.rootRadius) →
      let t := P.verticalCurvature/128
      P.rootRadius+j ≤ γ*t ∧ ∃ m ≤ 3, LocalSquareFactors (normalizedResidual P.monicAtCenter t) R 0 B m := by
  obtain ⟨R,B,hR,hB,H⟩ := curvature_local_squares
  refine ⟨R,B,hR,hB,?_⟩
  intro K γ hK hγ
  obtain ⟨C,hC,hsmall⟩ := horizontal_large_curvature_separation hK hγ
  refine ⟨C,hC,?_⟩
  intro f S a₄ ρ P j hj hlarge hsize t
  obtain ⟨hDb,hsmall⟩ := hsmall P.rootRadius_nonneg hj hlarge hsize
  exact ⟨hsmall,H P ((mul_pos hC hj).trans_le hlarge) hDb⟩

end HorizontalCurvatureQuartic
end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
