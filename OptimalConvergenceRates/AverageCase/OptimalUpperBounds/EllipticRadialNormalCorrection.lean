import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticPhysicalTrace

/-! Correct a lift by a multiple of uv-a. Its value on the conic is
preserved, and its radial derivative vanishes there. Cauchy's estimate
controls the cost on a half-sized bidisk. -/

noncomputable section

open Set Metric Complex Filter
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticEuler (f : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ := fderiv ℂ f x x

theorem ellipticEuler_analytic {f : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (ellipticEuler f) x :=
  (hf.fderiv.contDiffAt.clm_apply contDiffAt_id).analyticAt

theorem ellipticEuler_deriv {f : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hf : AnalyticAt ℂ f x) :
    HasDerivAt (fun t : ℂ ↦ f ((1+t) • x)) (ellipticEuler f x) 0 := by
  let L := fderiv ℂ f x
  have hL : HasFDerivAt f L ((1+(0 : ℂ)) • x) := by simpa using hf.differentiableAt.hasFDerivAt
  have hs : HasDerivAt (fun t : ℂ ↦ (1+t) • x) x 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const x)
  exact hL.comp_hasDerivAt 0 hs

def ellipticNormalCorrection (a : ℝ) (f : ℂ × ℂ → ℂ) (x : ℂ × ℂ) :=
  f x - ((x.1*x.2-a)/(2*(a : ℂ)))*ellipticEuler f x

theorem elliptic_normal_correction {a L A : ℝ} (ha : 0 < a) (hL : 0 < L)
    {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 L)) (hb : ∀ x ∈ ball (0 : ℂ × ℂ) L, ‖f x‖ ≤ A)
    (hre : ∀ x ∈ ball (0 : ℂ × ℂ) L, x.2=conj x.1 → (f x).im=0) :
    AnalyticOnNhd ℂ (ellipticNormalCorrection a f) (ball 0 L) ∧
      ∀ x ∈ ball (0 : ℂ × ℂ) (L/2), ‖ellipticNormalCorrection a f x‖ ≤ (1+(L^2+a)/(2*a))*A ∧
        (x.2=conj x.1 → (ellipticNormalCorrection a f x).im=0) ∧
        (x.1*x.2=(a:ℂ) → ellipticNormalCorrection a f x = f x ∧
          HasDerivAt (fun t : ℂ ↦ ellipticNormalCorrection a f ((1+t) • x)) 0 0) := by
  refine ⟨fun x hx ↦ (hf x hx).sub (((analyticAt_fst.mul analyticAt_snd).sub analyticAt_const).div_const.mul
    (ellipticEuler_analytic (hf x hx))),?_⟩
  intro x hx
  have hxL := ball_subset_ball (by linarith : L/2 ≤ L) hx
  have hscale (t : ℂ) (ht : ‖t‖ ≤ 1) : (1+t) • x ∈ ball 0 L := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),mul_div_cancel_left₀] using ellipticRadialMap_mem hx ht
  have hrad := ellipticEuler_deriv (hf x hxL)
  have he : ‖ellipticEuler f x‖ ≤ A := by
    have H : AnalyticOnNhd ℂ (fun t : ℂ ↦ f ((1+t) • x)) (closedBall 0 1) := fun t ht ↦
      (hf _ (hscale t (mem_closedBall_zero_iff.mp ht))).comp (f := fun t : ℂ ↦ (1+t) • x)
        ((analyticAt_const.add analyticAt_id).smul analyticAt_const)
    have hdiff : DiffContOnCl ℂ (fun t : ℂ ↦ f ((1+t) • x)) (ball 0 1) :=
      DiffContOnCl.mk_ball (H.differentiableOn.mono ball_subset_closedBall) H.continuousOn
    simpa only [hrad.deriv,div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hdiff
      (fun t ht ↦ hb _ (hscale t (mem_closedBall_zero_iff.mp (sphere_subset_closedBall ht))))
  have hcoef : ‖(x.1*x.2-a)/(2*(a:ℂ))‖ ≤ (L^2+a)/(2*a) := by
    have h₁ := (le_max_left ‖x.1‖ ‖x.2‖).trans (mem_ball_zero_iff.mp hxL).le
    have h₂ := (le_max_right ‖x.1‖ ‖x.2‖).trans (mem_ball_zero_iff.mp hxL).le
    have hh := norm_sub_le (x.1*x.2) (a:ℂ)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le] at hh
    rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact div_le_div_of_nonneg_right (by nlinarith only [hh,mul_le_mul h₁ h₂ (norm_nonneg _) hL.le]) (by positivity)
  have hcor := norm_sub_le (f x) (((x.1*x.2-a)/(2*(a:ℂ)))*ellipticEuler f x)
  rw [norm_mul] at hcor
  refine ⟨by dsimp only [ellipticNormalCorrection]; linarith only [hcor,hb x hxL,mul_le_mul hcoef he (norm_nonneg _) (by positivity)],?_,?_⟩
  · intro hxr
    have hd : HasDerivAt (fun t : ℂ ↦ f ((1+t) • x)) (ellipticEuler f x) ((0:ℝ):ℂ) := hrad
    have hh := imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd.comp_ofReal
    have H : (fun t : ℝ ↦ (f ((1+(t:ℂ)) • x)).im) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0:ℝ)) zero_lt_one)] with t ht
      exact hre _ (hscale _ (by simpa [Real.norm_eq_abs] using (mem_ball_zero_iff.mp ht).le)) (ellipticRadialMap_real hxr (Complex.ofReal_im t))
    have hLre : (ellipticEuler f x).im=0 := hh.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq H)
    have hcoe : (x.1*x.2-a)/(2*(a:ℂ)) = (((‖x.1‖^2-a)/(2*a) : ℝ) : ℂ) := by rw [hxr,Complex.mul_conj']; push_cast; rfl
    simp only [ellipticNormalCorrection,hcoe,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,hLre,hre x hxL hxr,mul_zero,zero_mul,add_zero,sub_zero]
  · intro hxy
    refine ⟨by simp [ellipticNormalCorrection,hxy],?_⟩
    let B (t : ℂ) := ((1+t) • x).1*((1+t) • x).2 - (a:ℂ)
    have hB (t : ℂ) : B t=(a:ℂ)*((1+t)^2-1) := by
      dsimp [B]; change (1+t)*x.1*((1+t)*x.2)-a=_
      linear_combination (1+t)^2*hxy
    have hdB : HasDerivAt B (2*(a:ℂ)) 0 := by
      rw [funext hB]
      convert! ((((hasDerivAt_id (0:ℂ)).const_add 1).pow 2).sub_const 1 |>.const_mul (a:ℂ)) using 1 <;> simp <;> ring
    have heder := ellipticEuler_deriv (ellipticEuler_analytic (hf x hxL))
    have H := hrad.sub ((hdB.div_const (2*(a:ℂ))).mul heder)
    have hB₀ : B 0 = 0 := by simp [hB]
    have hn : (2*(a:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha.ne')
    have Hd := H
    simp only [hB₀,zero_div,zero_mul,div_self hn,one_mul,zero_add,add_zero,sub_self,one_smul] at Hd
    apply Hd.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t ↦ rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
