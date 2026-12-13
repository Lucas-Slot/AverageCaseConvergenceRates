import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalRestartParent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltGrowthCertificate

/-! Quadratic growth of the actual tilted objective on a fixed disk gives
an exact sum of squares at the mesh scale of a horizontal restart. -/

noncomputable section

open Set Metric
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem horizontal_restart_tilt {D : ℝ} (hD : 1 ≤ D) :
    ∃ X C V ε : ℝ, 1 ≤ X ∧ 0 < C ∧ 0 < V ∧ 0 < ε ∧
      ∀ (P : TaylorParent 2) (x : Fin 2 → ℝ) {ℓ τ κ : ℝ},
      0 < ℓ → 0 < τ → ℓ*τ ≤ ε → ‖x‖ ≤ (P.L : ℝ)/2 →
      1/(P.L : ℝ)^2 ≤ D*τ^2 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
      let f := microProfile (realChartValue P.f) x ℓ
      (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f 0‖ ≤ D*(ℓ*τ) →
      C*(ℓ*τ) ≤ κ → κ ≤ 1 → ∀ {Q : TiltPlane → ℝ} {a : TiltPlane},
      (∃ t : ℝ, ∀ y : Fin 2 → ℝ, ‖y‖ ≤ X → f y = tiltedObjective Q a (WithLp.toLp 2 y)+t) →
      HasQuadraticGrowth Q (tiltSamplingDisk X) κ a →
      ∃ k ≤ 8, LocalSquareFactors (complexMicroProfile P.f x ℓ) 8 0 V k := by
  obtain ⟨b,K,hb,hK,H⟩ := horizontal_restart_family hD
  obtain ⟨X,C,V,r₀,hX,hC,hV,h₀,Htilt⟩ :=
    tilt_growth_certificate (Real.sqrt_nonneg K) hK.le (by norm_num : (0 : ℝ) ≤ 8)
  refine ⟨X,C/b,V,b*min 1 r₀,hX,by positivity,hV,mul_pos hb (lt_min zero_lt_one h₀),?_⟩
  intro P x ℓ τ κ hℓ hτ hε hx hrad htail f hj h₅ hκ hκ₁ Q a ha hg
  let r := ℓ*τ/b
  have hr : 0 < r := div_pos (mul_pos hℓ hτ) hb
  have hrs : r ≤ min 1 r₀ := (div_le_iff₀ hb).mpr (by linarith only [hε])
  let R : NNReal := ⟨r⁻¹,(inv_pos.mpr hr).le⟩
  have hR : 0 < (R : ℝ) := inv_pos.mpr hr
  have hRr : (R : ℝ)*r = 1 := inv_mul_cancel₀ hr.ne'
  have hR₁ : 1 ≤ (R : ℝ) := by
    apply le_of_mul_le_mul_right (a := r) _ hr
    rw [one_mul,hRr]
    exact hrs.trans (min_le_left ..)
  have he : (R : ℝ)*(ℓ*τ) = b := by
    change (ℓ*τ/b)⁻¹*(ℓ*τ)=b
    field_simp
  have Hlarge := H P x hℓ hτ hx hrad htail hj h₅ R hR₁ he.le
  have Hsmall := H P x hℓ hτ hx hrad htail hj h₅ 1 (by norm_num) (by
    change 1*(ℓ*τ) ≤ b
    rw [one_mul]
    exact hε.trans (mul_le_of_le_one_right hb.le (min_le_left ..)))
  let g := complexMicroProfile P.f x ℓ
  let F := normalizedResidual g R
  have hin (z : Fin 2 → ℂ) (hz : z ∈ closedBall 0 1) :
      ((R : ℝ) : ℂ) • z ∈ closedBall 0 (R : ℝ) := by
    rw [mem_closedBall_zero_iff,norm_smul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.mp hz)
  have hcomp (z : Fin 2 → ℂ) : normalizedResidual F r z = g z := by
    change (r^4)⁻¹ • (((r⁻¹)^4)⁻¹ • g (((r⁻¹ : ℝ) : ℂ) • ((r : ℂ) • z))) = g z
    rw [smul_smul,smul_smul,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast hr.ne'),
      one_smul,inv_pow,inv_inv,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_smul]
  obtain ⟨t,ht⟩ := ha
  obtain ⟨k,hk,hfac⟩ := Htilt hr (hrs.trans (min_le_right ..))
    (show C*r ≤ κ by rw [show C*r = C/b*(ℓ*τ) by dsimp only [r]; ring]; exact hκ) hκ₁ (f := F)
    (fun z hz ↦ ((Hlarge.analytic _ (hin z hz)).comp
      (f := fun w : Fin 2 → ℂ ↦ ((R : ℝ) : ℂ) • w) (by fun_prop)).const_smul
        (c := (((R : ℝ)^4)⁻¹ : ℝ)))
    (fun z hz ↦ by
      change ‖(((R : ℝ)^4)⁻¹ : ℝ) • g _‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg (by positivity),Real.sq_sqrt hK.le]
      exact (mul_le_mul_of_nonneg_left (Hlarge.bound _ (hin z hz)) (by positivity :
        0 ≤ ((R : ℝ)^4)⁻¹)).trans_eq (by field_simp))
    (fun y hy ↦ by
      rw [show F (realSlice y) = _ from normalizedResidual_real g R y]
      apply mul_nonneg (Complex.zero_le_real.mpr (by positivity))
      apply Hlarge.nonnegative
      rw [norm_smul,Real.norm_of_nonneg hR.le]
      exact mul_le_of_le_one_right hR.le hy)
    (fun y hy ↦ by
      rw [show F (realSlice y) = _ from normalizedResidual_real g R y,
        Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
      have hy' : ‖(R : ℝ) • y‖ ≤ 1 := by
        rw [norm_smul,Real.norm_of_nonneg hR.le]
        exact (mul_le_mul_of_nonneg_left hy hR.le).trans_eq hRr
      have hh := Hsmall.bound _ (mem_closedBall_zero_iff.mpr ((norm_realSlice_le _).trans hy'))
      have hyK : (g (realSlice ((R : ℝ) • y))).re ≤ K := (Complex.re_le_norm _).trans (by simpa using hh)
      exact (mul_le_mul_of_nonneg_left hyK (by positivity : 0 ≤ ((R : ℝ)^4)⁻¹)).trans_eq
        (by change ((r⁻¹)^4)⁻¹*K=K*r^4; rw [inv_pow,inv_inv,mul_comm]))
    ⟨t,fun y hy ↦ by
      rw [hcomp]
      change realChartValue (complexMicroProfile P.f x ℓ) y = _
      rw [realChartValue_complexMicroProfile]
      exact ht y hy⟩ hg
  have lifted := hfac.rescale_quartic (f := g) hR (fun y _ ↦ by
    simp only [F,normalizedResidual,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
    field_simp)
  have hlen : (R : ℝ)*(r*8) = 8 := by rw [← mul_assoc,hRr,one_mul]
  have hbound : (R : ℝ)^4*(r^4*V)=V := by
    rw [← mul_assoc,← mul_pow,hRr,one_pow,one_mul]
  exact ⟨k,hk,by simpa only [hlen,hbound] using lifted⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
