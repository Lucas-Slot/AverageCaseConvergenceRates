import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCurvaturePackets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellSampledBidisk

/-! The curvature estimate on the horizontal rectangle for the prepared objective. -/

noncomputable section

open Set Metric
open scoped ComplexOrder ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A choice of the prepared quartic, its two conjugate pairs, and its vertical
Taylor series at the real part of the first pair. All come from the same objective. -/
structure HorizontalCurvatureQuartic (f : (Fin 2 → ℂ) → ℂ) (S : ℝ) (ρ : DiskCompression) (a₄ : ℝ) where
  unitSeries : BidiskWiener
  coeff : ℂ → Fin 4 → ℂ
  first : ℂ
  second : ℂ
  verticalSeries : FormalMultilinearSeries ℂ ℂ ℂ
  unit_close : ‖unitSeries-seriesMonomial (0,0)‖ ≤ 1/64
  analytic : AnalyticOnNhd ℂ coeff (ball 0 1)
  coefficients : ∀ y : ℂ, ‖y‖ ≤ 1 → (∀ i, ‖coeff y i‖ ≤ 1/64) ∧
    ∀ i, conj (coeff (conj y) i) = coeff y i
  prepared : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
    f ((S:ℂ) • ![x,(ρ:ℂ)*y])*wienerEval unitSeries (x,y) =
      (a₄:ℂ)*(S:ℂ)^4*horizontalMonicValue (coeff y) x
  nonnegative : ∀ x y : ℝ, |x| < 1 → |y| < 1 → 0 ≤ horizontalMonicValue (coeff y) x
  roots : 0 ≤ first.im ∧ 0 ≤ second.im ∧ ‖first‖ ≤ 1/2 ∧ ‖second‖ ≤ 1/2
  axis : ∀ z, horizontalMonicValue (coeff 0) z =
    (z-first)*(z-conj first)*(z-second)*(z-conj second)
  vertical : HasFPowerSeriesAt (fun y ↦ horizontalMonicValue (coeff y) first.re) verticalSeries 0

theorem HorizontalPreparedBidisk.curvature_quartic {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ}
    {ρ : DiskCompression} (hf : HorizontalPreparedBidisk f S ρ a₄) :
    Nonempty (HorizontalCurvatureQuartic f S ρ a₄) := by
  obtain ⟨_,_,H⟩ := horizontal_prepared_bidisk_cluster_alternative
  obtain ⟨V,a,p,q,hV,ha,hA,he,hn,hp,hq,hp',hq',hroots,_⟩ := H hf
  have H := horizontalTranslatedMonic_analytic ha p.re ((0:ℂ),0) (mem_closedBall_self (by norm_num))
  have hs : AnalyticAt ℂ (fun y ↦ horizontalMonicValue (a y) p.re) 0 := by
    simpa only [Function.comp_def,horizontalTranslatedMonic,add_zero] using
      H.comp (f:=fun t : ℂ ↦ ((0:ℂ),t)) (by fun_prop)
  obtain ⟨s,hs⟩ := hs
  exact ⟨⟨V,a,p,q,s,hV,ha,hA,he,hn,⟨hp,hq,hp',hq'⟩,hroots,hs⟩⟩

namespace HorizontalCurvatureQuartic

variable {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {ρ : DiskCompression}
    (P : HorizontalCurvatureQuartic f S ρ a₄)

def rootRadius : ℝ := max ‖P.first-(P.first.re:ℂ)‖ ‖P.second-(P.first.re:ℂ)‖

def verticalCurvature : ℝ := Real.sqrt (P.verticalSeries.coeff 2).re

theorem rootRadius_nonneg : 0 ≤ P.rootRadius := (norm_nonneg _).trans (le_max_left ..)

private theorem monic_squares {T : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1/4) (hD : 0 < P.rootRadius)
    (hlift : HorizontalPacketLift P.coeff P.first.re P.rootRadius T
        ![P.first,conj P.first,P.second,conj P.second] ∨
      HorizontalPacketLift P.coeff P.first.re P.rootRadius T
        ![P.first,P.second,conj P.first,conj P.second]) :
    ∃ m ≤ 4, LocalSquareFactors (fun z : Fin 2 → ℂ ↦
      horizontalMonicValue (P.coeff ((T:ℂ)*z 1)) (z 0)) (1/4) 0 144 m := by
  have hA (y : ℂ) (hy : y ∈ ball 0 T) := P.coefficients y
    ((mem_ball_zero_iff.mp hy).le.trans (by linarith only [hT₁]))
  rcases hlift with h | h
  · obtain ⟨l,r,hl,hr,hd,hs⟩ := h.physical_reflected_factors hD hT
      (fun y hy ↦ (hA y hy).1) (fun y hy ↦ (hA y hy).2) false
      (horizontal_physical_pair_base _ _ _ _ false)
    refine ⟨4,le_rfl,horizontal_real_packet_certificate hT hl hr (fun y hy ↦ (hA y hy).1) ?_ hd hs⟩
    intro y hy x hx
    have Hx : |x| < 3/4 := by simpa [mem_ball_zero_iff,Real.norm_eq_abs] using hx
    have Hy : |y| < T := by simpa [mem_ball_zero_iff,Real.norm_eq_abs] using hy
    exact P.nonnegative _ _ (by linarith) (by linarith)
  · obtain ⟨l,r,hl,hr,hd,hs⟩ := h.physical_reflected_factors hD hT
      (fun y hy ↦ (hA y hy).1) (fun y hy ↦ (hA y hy).2) true
      (horizontal_physical_pair_base _ _ _ _ true)
    exact ⟨2,by decide,(horizontal_conjugate_packet_certificate hT hl hr hd hs).mono le_rfl (by norm_num)⟩

/-- Undo the nonvanishing preparation unit and both coordinate dilations on the whole strip. -/
theorem physical_squares {T B : ℝ} {m : ℕ} (h₄ : 0 ≤ a₄) (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hs : LocalSquareFactors (fun z : Fin 2 → ℂ ↦ horizontalMonicValue (P.coeff ((T:ℂ)*z 1)) (z 0))
      (1/4) 0 B m) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦ f ![(S:ℂ)*z 0,((S*(ρ:ℝ)*T:ℝ):ℂ)*z 1])
      (1/4) 0 ((2*a₄*S^4)*B) m := by
  let φ (z : Fin 2 → ℂ) := (z 0,(T:ℂ)*z 1)
  obtain ⟨hφ,hmem⟩ := horizontal_rectangle_map hT hT₁
  obtain ⟨u,hu,huv⟩ := horizontal_reciprocal_unit_square P.unitSeries P.unit_close
  let L : ℝ := Real.sqrt a₄*S^2
  have hL : L^2 = a₄*S^4 := by rw [show L^2 = (Real.sqrt a₄)^2*S^4 by dsimp [L]; ring,Real.sq_sqrt h₄]
  have hLc : (L:ℂ)^2 = (a₄:ℂ)*(S:ℂ)^4 := by exact_mod_cast hL
  apply horizontal_local_square_multiplier hs (fun z ↦ (L:ℂ)*u (φ z))
  · intro z hz
    refine ⟨analyticAt_const.mul ((hu _ (hmem z hz)).comp (f:=φ) (hφ z)),?_⟩
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,hL]
    nlinarith only [mul_le_mul_of_nonneg_left (huv _ (hmem z hz)).2.1 (mul_nonneg h₄ (by positivity : 0 ≤ S^4))]
  · intro x hx
    let z := realSlice x
    have hz := hmem z ((norm_realSlice_le x).trans hx)
    have hreal : (wienerEval P.unitSeries (φ z)).im = 0 := by
      obtain ⟨v,hv⟩ := wienerEval_real P.unitSeries (x 0) (T*x 1)
      simpa only [φ,z,realSlice,Complex.ofReal_mul,Complex.ofReal_im] using congrArg Complex.im hv
    have huR : (u (φ (realSlice x))).im = 0 := (huv _ hz).2.2 hreal
    refine ⟨by simp [Complex.mul_im,huR],?_⟩
    have hxy := mem_ball_zero_iff.mp hz
    have he := P.prepared (φ z).1 (φ z).2 ((le_max_left .. : ‖(φ z).1‖ ≤ ‖φ z‖).trans_lt hxy)
      ((le_max_right .. : ‖(φ z).2‖ ≤ ‖φ z‖).trans_lt hxy)
    have hmap : (S:ℂ) • ![(φ z).1,(ρ:ℂ)*(φ z).2] = ![(S:ℂ)*z 0,((S*(ρ:ℝ)*T:ℝ):ℂ)*z 1] := by
      ext i
      fin_cases i <;> simp [φ,smul_eq_mul] <;> ring
    rw [hmap] at he
    have hu' := (huv _ hz).1
    change f ![(S:ℂ)*z 0,((S*(ρ:ℝ)*T:ℝ):ℂ)*z 1] = ((L:ℂ)*u (φ z))^2*
      horizontalMonicValue (P.coeff (φ z).2) (φ z).1
    rw [mul_pow,hLc]
    calc
      _ = f ![(S:ℂ)*z 0,((S*(ρ:ℝ)*T:ℝ):ℂ)*z 1]*(u (φ z)^2*wienerEval P.unitSeries (φ z)) := by
        rw [hu',mul_one]
      _ = u (φ z)^2*(f ![(S:ℂ)*z 0,((S*(ρ:ℝ)*T:ℝ):ℂ)*z 1]*wienerEval P.unitSeries (φ z)) := by ring
      _ = _ := by rw [he]; ring

/-- Failure of bounded analytic squares on the physical rectangle forces
D² ≤ K T (b + D) for the actual prepared quartic. -/
theorem rectangle_alternative :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {ρ : DiskCompression}
      (P : HorizontalCurvatureQuartic f S ρ a₄), 0 ≤ a₄ → ∀ {T : ℝ}, 0 < T → T ≤ 1/4 →
      P.rootRadius^2 ≤ K*T*(P.verticalCurvature+P.rootRadius) ∨ ∃ m ≤ 4,
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦ f ![(S:ℂ)*z 0,((S*(ρ:ℝ)*T:ℝ):ℂ)*z 1])
        (1/4) 0 ((2*a₄*S^4)*144) m := by
  obtain ⟨K,hK,H⟩ := horizontal_curvature_pair_alternative
  refine ⟨K,hK,?_⟩
  intro f S a₄ ρ P h₄ T hT hT₁
  have hD := P.rootRadius_nonneg
  have hb : 0 ≤ P.verticalCurvature := Real.sqrt_nonneg _
  have hcurv : (P.verticalSeries.coeff 2).re ≤ (P.verticalCurvature+P.rootRadius)^2 := by
    have h₀ : (P.verticalSeries.coeff 2).re ≤ P.verticalCurvature^2 := by
      by_cases hc : 0 ≤ (P.verticalSeries.coeff 2).re
      · exact (Real.sq_sqrt hc).ge
      · exact (le_of_not_ge hc).trans (sq_nonneg _)
    exact h₀.trans (pow_le_pow_left₀ hb (by linarith only [hD]) 2)
  by_cases h : 0 < P.rootRadius
  · rcases H P.analytic (fun y hy i ↦ ((P.coefficients y hy).1 i).trans (by norm_num))
      (fun x y hx hy ↦ P.nonnegative _ _ (by linarith) (by linarith))
      P.roots.1 P.roots.2.1 P.roots.2.2.1 P.roots.2.2.2 P.axis P.vertical hT hT₁
      (show P.rootRadius ≤ P.verticalCurvature+P.rootRadius by linarith only [hb]) hcurv with hsize | hlift
    · exact Or.inl hsize
    · obtain ⟨m,hm,hs⟩ := P.monic_squares hT hT₁ h hlift
      exact Or.inr ⟨m,hm,P.physical_squares h₄ hT.le (by linarith only [hT₁]) hs⟩
  · left
    simp only [le_antisymm (le_of_not_gt h) hD,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hK) hT.le) hb

end HorizontalCurvatureQuartic

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
