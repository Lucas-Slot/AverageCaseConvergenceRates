import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticPhysicalAnnularFactor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConicLaurentSplit

/-! The two-sided annular amplitude controls the holomorphic lifts in the
coordinates u,v. Conjugation interchanges these two coordinates on the
elliptic real slice. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_annular_laurent_parts {s A : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hA : 0 ≤ A)
    {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (openAnnulus (s/2) (s/2)⁻¹))
    (hb : ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = s⁻¹ → ‖H z‖ ≤ A) :
    ∃ P N : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧ AnalyticOnNhd ℂ N (ball 0 1) ∧
      (∀ w : ℂ, ‖w‖ ≤ 1/2 → ‖P w‖ ≤ 2*A ∧ ‖N w‖ ≤ 2*A) ∧
      ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → u*v = (s:ℂ)^2 → H (u/s) = P u+N v := by
  let a := (s:ℂ)^2
  have ha : ‖a‖ = s^2 := by simp [a,norm_pow,Real.norm_of_nonneg hs.le]
  have ha₀ : a ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')
  have ha₁ : ‖a‖ < 1 := by rw [ha]; nlinarith only [mul_lt_mul_of_pos_left hs₁ hs,hs₁]
  let f (z : ℂ) := H (z/s)
  have hn (z : ℂ) : ‖z/(s:ℂ)‖ = ‖z‖/s := by simp [norm_div,Real.norm_of_nonneg hs.le]
  have hu : 1/s < (s/2)⁻¹ := by rw [inv_div]; exact div_lt_div_of_pos_right (by norm_num) hs
  have hinc (z : ℂ) (hl : s^2 ≤ ‖z‖) (hh : ‖z‖ ≤ 1) : z/(s:ℂ) ∈ openAnnulus (s/2) (s/2)⁻¹ := by
    change s/2 < ‖z/(s:ℂ)‖ ∧ ‖z/(s:ℂ)‖ < (s/2)⁻¹
    rw [hn]
    exact ⟨(lt_div_iff₀ hs).mpr (by nlinarith only [hl,sq_pos_of_pos hs]),(div_le_div_of_nonneg_right hh hs.le).trans_lt hu⟩
  have hf : AnalyticOnNhd ℂ f (closedBall 0 1 \ ball 0 ‖a‖) := by
    intro z hz
    have hl := le_of_not_gt (fun h ↦ hz.2 (mem_ball_zero_iff.mpr h))
    rw [ha] at hl
    exact (hH _ (hinc z hl (mem_closedBall_zero_iff.mp hz.1))).comp (f := fun z : ℂ ↦ z/s) analyticAt_id.div_const
  obtain ⟨P,N,hP,hN,_,hPN,hEq⟩ := conic_laurent_split ha₀ ha₁ hf hA hA
    (fun z hz ↦ hb _ (Or.inr (by rw [hn,show ‖z‖ = 1 by simpa [mem_sphere] using hz, one_div])))
    (fun z hz ↦ hb _ (Or.inl (by rw [hn,show ‖z‖ = s^2 by simpa [mem_sphere,ha] using hz]; field_simp)))
  refine ⟨P,N,hP,hN,fun w hw ↦ ⟨(hPN w hw).1,(hPN w hw).2.trans (mul_le_of_le_one_right (by positivity) (hw.trans (by norm_num)))⟩,?_⟩
  intro u v hlu hlv huv
  have hun : u ≠ 0 := fun h ↦ ha₀ (by simpa [a,h] using huv.symm)
  have hu' : ‖a‖ < ‖u‖ := by
    change ‖(s:ℂ)^2‖ < ‖u‖
    rw [←huv,norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hun) hlv
  have hv : a/u = v := (div_eq_iff hun).mpr ((mul_comm ..).trans huv).symm
  simpa only [f,hv] using hEq u hu' hlu

theorem elliptic_real_imag_lifts {s A : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hA : 0 ≤ A)
    {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (openAnnulus (s/2) (s/2)⁻¹))
    (hb : ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = s⁻¹ → ‖H z‖ ≤ A) :
    ∃ f g : ℂ × ℂ → ℂ,
      (∀ x ∈ ball (0 : ℂ × ℂ) 1, AnalyticAt ℂ f x ∧ AnalyticAt ℂ g x) ∧
      (∀ x ∈ closedBall (0 : ℂ × ℂ) (1/2), ‖f x‖ ≤ 4*A ∧ ‖g x‖ ≤ 4*A) ∧
      (∀ x : ℂ × ℂ, x.2=conj x.1 → (f x).im=0 ∧ (g x).im=0) ∧
      ∀ x ∈ ball (0 : ℂ × ℂ) 1, x.1*x.2=(s:ℂ)^2 →
        (f x)^2+(g x)^2 = H (x.1/s)*ellipticCircleReflect H (x.1/s) := by
  obtain ⟨P,N,hP,hN,hbnd,he⟩ := elliptic_annular_laurent_parts hs hs₁ hA hH hb
  let W (x : ℂ × ℂ) := P x.1+N x.2
  let V (x : ℂ × ℂ) := diskReflect N x.1 + diskReflect P x.2
  let f (x : ℂ × ℂ) := (W x+V x)/2
  let g (x : ℂ × ℂ) := (W x-V x)/(2*I)
  refine ⟨f,g,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := max_lt_iff.mp (mem_ball_zero_iff.mp hx)
    have hW : AnalyticAt ℂ W x := ((hP _ (mem_ball_zero_iff.mpr hx₁)).comp analyticAt_fst).add
      ((hN _ (mem_ball_zero_iff.mpr hx₂)).comp analyticAt_snd)
    have hV : AnalyticAt ℂ V x := ((diskReflect_analyticAt (hN _ (mem_ball_zero_iff.mpr (by simpa using hx₁)))).comp analyticAt_fst).add
      ((diskReflect_analyticAt (hP _ (mem_ball_zero_iff.mpr (by simpa using hx₂)))).comp analyticAt_snd)
    exact ⟨(hW.add hV).div_const,(hW.sub hV).div_const⟩
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp (mem_closedBall_zero_iff.mp hx)
    have hW : ‖W x‖ ≤ 4*A := (norm_add_le ..).trans (by linarith only [(hbnd _ hx₁).1,(hbnd _ hx₂).2])
    have hV : ‖V x‖ ≤ 4*A := (norm_add_le ..).trans (by
      simp only [diskReflect,Complex.norm_conj]
      linarith only [(hbnd (conj x.1) (by simpa using hx₁)).2,(hbnd (conj x.2) (by simpa using hx₂)).1])
    constructor
    · change ‖(W x+V x)/2‖ ≤ _
      rw [norm_div]; norm_num
      linarith only [norm_add_le (W x) (V x),hW,hV]
    · change ‖(W x-V x)/(2*I)‖ ≤ _
      rw [norm_div,norm_mul,Complex.norm_I]; norm_num
      linarith only [norm_sub_le (W x) (V x),hW,hV]
  · intro x hx
    have hc : V x = conj (W x) := by simp [V,W,diskReflect,hx,add_comm]
    simp only [f,g,hc]
    constructor
    · simp [Complex.div_ofNat_im]
    · have hI : ((2 : ℂ)*I)⁻¹ = -(I/2) := by
        apply inv_eq_of_mul_eq_one_right
        calc (2*I)*(-(I/2)) = -I^2 := by ring
             _ = 1 := by rw [Complex.I_sq]; norm_num
      rw [div_eq_mul_inv,hI]
      simp [Complex.mul_im]
  · intro x hx hxy
    obtain ⟨hx₁,hx₂⟩ := max_lt_iff.mp (mem_ball_zero_iff.mp hx)
    have hneq : x.1 ≠ 0 := fun h ↦ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs.ne')) (by simpa [h] using hxy.symm)
    have hW : H (x.1/s) = W x := he _ _ hx₁ hx₂ hxy
    have hxy' : conj x.2*conj x.1 = (s:ℂ)^2 := by simpa only [map_mul,map_pow,conj_ofReal,mul_comm (conj x.1)] using congrArg (starRingEnd ℂ) hxy
    have harg : conj ((x.1/(s:ℂ))⁻¹) = conj x.2/(s:ℂ) := by
      have hh : (x.1/(s:ℂ))⁻¹ = x.2/(s:ℂ) := by rw [inv_div]; field_simp [hneq,Complex.ofReal_ne_zero.mpr hs.ne']; linear_combination -hxy
      simpa only [map_div₀,conj_ofReal] using congrArg (starRingEnd ℂ) hh
    have hV : ellipticCircleReflect H (x.1/s) = V x := by
      change conj (H (conj ((x.1/(s:ℂ))⁻¹))) = _
      rw [harg,he _ _ (by simpa using hx₂) (by simpa using hx₁) hxy']
      simp only [V,diskReflect,map_add,add_comm]
    rw [hW,hV]
    change ((W x+V x)/2)^2+((W x-V x)/(2*I))^2 = _
    rw [div_pow,div_pow,mul_pow,Complex.I_sq]
    ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
