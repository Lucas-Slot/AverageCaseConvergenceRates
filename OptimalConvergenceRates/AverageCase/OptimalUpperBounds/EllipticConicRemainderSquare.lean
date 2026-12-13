import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticBoundedConicDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveUnit

/-! Completing the two conic lifts by a real analytic square on a fixed bidisk. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_conic_remainder_square {b L a c V A : ℝ} (hb : 0 < b) (hbL : b < L)
    (ha : 0 < a) (hab : a < b^2) (hsmall : V+2*A^2 ≤ (b^2-a)^2/2)
    {F p q : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (ball 0 L))
    (hp : AnalyticOnNhd ℂ p (ball 0 L)) (hq : AnalyticOnNhd ℂ q (ball 0 L))
    (hbound : ∀ x ∈ closedBall (0 : ℂ × ℂ) b, ‖F x-(x.1*x.2-a)^2-c‖ ≤ V ∧
      ‖p x‖ ≤ A ∧ ‖q x‖ ≤ A)
    (hreal : ∀ x ∈ ball (0 : ℂ × ℂ) b, x.2=conj x.1 → (F x).im=0 ∧ (p x).im=0 ∧ (q x).im=0)
    (hcon : ∀ x ∈ ball (0 : ℂ × ℂ) L, x.1*x.2=(a:ℂ) →
      F x-c=(p x)^2+(q x)^2 ∧ HasDerivAt (fun t : ℂ ↦ F ((1+t) • x)) 0 0 ∧
      HasDerivAt (fun t : ℂ ↦ p ((1+t) • x)) 0 0 ∧ HasDerivAt (fun t : ℂ ↦ q ((1+t) • x)) 0 0) :
    ∃ k : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ k (ball 0 b) ∧ ∀ x ∈ ball (0 : ℂ × ℂ) b,
      ‖k x‖ ≤ 2*(b^2+a) ∧ (x.2=conj x.1 → (k x).im=0) ∧
      F x = c+(p x)^2+(q x)^2+(k x)^2 := by
  let B (x : ℂ × ℂ) := x.1*x.2-(a:ℂ)
  let E (x : ℂ × ℂ) := F x-(B x)^2-c-(p x)^2-(q x)^2
  have hB (x : ℂ × ℂ) : AnalyticAt ℂ B x := (analyticAt_fst.mul analyticAt_snd).sub analyticAt_const
  have hE : AnalyticOnNhd ℂ E (ball 0 L) := fun x hx ↦
    (((((hF x hx).sub ((hB x).pow 2)).sub analyticAt_const).sub ((hp x hx).pow 2)).sub ((hq x hx).pow 2))
  have he (x : ℂ × ℂ) (hx : x ∈ closedBall 0 b) : ‖E x‖ ≤ V+2*A^2 := by
    obtain ⟨h₁,h₂,h₃⟩ := hbound x hx
    have H := norm_sub_le (F x-(B x)^2-c-(p x)^2) ((q x)^2)
    have H' := norm_sub_le (F x-(B x)^2-c) ((p x)^2)
    rw [norm_pow] at H H'
    change ‖F x-(B x)^2-c‖ ≤ V at h₁
    dsimp only [E]
    linarith only [H,H',h₁,pow_le_pow_left₀ (norm_nonneg _) h₂ 2,pow_le_pow_left₀ (norm_nonneg _) h₃ 2]
  have hae : ‖(a:ℂ)‖=a := by simp [Real.norm_of_nonneg ha.le]
  obtain ⟨Q,hQ,hdiv,hQb⟩ := elliptic_bounded_conic_division (Complex.ofReal_ne_zero.mpr ha.ne')
    hb hbL (hae.symm ▸ hab) hE he (fun x hx hxy ↦ by
      simp only [E,B,hxy,sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero,(hcon x hx hxy).1]
      ring) (fun x hx hxy ↦ by
      obtain ⟨_,hd,hp',hq'⟩ := hcon x hx hxy
      have h₀ : B x=0 := sub_eq_zero.mpr hxy
      have hS : AnalyticAt ℂ (fun t : ℂ ↦ (1+t) • x) 0 :=
        (analyticAt_const.add analyticAt_id).smul analyticAt_const
      have hdB := ((hB ((1+(0:ℂ)) • x)).comp (f := fun t : ℂ ↦ (1+t) • x) hS).differentiableAt.hasDerivAt
      have H := (((hd.sub (hdB.pow 2)).sub_const (c:ℂ)).sub (hp'.pow 2)).sub (hq'.pow 2)
      simp only [Function.comp_apply,add_zero,one_smul,h₀,Nat.cast_ofNat,Nat.reduceSub,
        pow_one,mul_zero,zero_mul,sub_zero] at H
      exact H.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ rfl))
  have hQsmall (x : ℂ × ℂ) (hx : x ∈ ball 0 b) : ‖Q x‖ ≤ 1/2 := by
    have H := hQb _ (ball_subset_closedBall hx)
    rw [hae] at H
    exact H.trans ((div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hab))).mpr (by linarith))
  have hEL : ball (0 : ℂ × ℂ) b ⊆ ball 0 L := ball_subset_ball hbL.le
  obtain ⟨S,hS,hSq,hSn,hSr⟩ := analytic_sqrt_unit (f := fun x ↦ 1+Q x)
    (fun x hx ↦ analyticAt_const.add (hQ x (hEL hx))) (fun x hx ↦ by
      have H := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hQsmall x hx))).1
      rw [Complex.add_re,Complex.one_re]; linarith)
  refine ⟨fun x ↦ B x*S x,fun x hx ↦ (hB x).mul (hS x hx),?_⟩
  intro x hx
  have hdiv' : (B x)^2*Q x=E x := hdiv _ (hEL hx)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (mem_ball_zero_iff.mp hx)
    have hbnd : ‖B x‖ ≤ b^2+a := (norm_sub_le ..).trans (by
      rw [norm_mul,hae,sq]; exact add_le_add (mul_le_mul h₁.le h₂.le (norm_nonneg _) hb.le) le_rfl)
    have hs := hSn x hx
    have hh := norm_add_le (1:ℂ) (Q x)
    rw [norm_one] at hh
    have hs₂ : ‖S x‖ ≤ 2 := by nlinarith only [hs,hh,hQsmall x hx,sq_nonneg (‖S x‖-2)]
    rw [norm_mul,mul_comm (2:ℝ)]
    exact mul_le_mul hbnd hs₂ (norm_nonneg _) (by positivity)
  · intro hxr
    have hBr : conj (B x) = B x := by simp [B,hxr,Complex.mul_conj']
    by_cases hz : B x=0
    · simp [hz]
    obtain ⟨hFr,hpr,hqr⟩ := hreal x hx hxr
    have hEr : conj (E x)=E x := by
      simp only [E,map_sub,map_pow,hBr,conj_ofReal,Complex.conj_eq_iff_im.mpr hFr,
        Complex.conj_eq_iff_im.mpr hpr,Complex.conj_eq_iff_im.mpr hqr]
    have hc := congrArg (starRingEnd ℂ) hdiv'
    simp only [map_mul,map_pow,hBr,hEr] at hc
    have hQr := Complex.conj_eq_iff_im.mp (mul_left_cancel₀ (pow_ne_zero 2 hz) (hc.trans hdiv'.symm))
    exact Complex.conj_eq_iff_im.mp (by rw [map_mul,hBr,Complex.conj_eq_iff_im.mpr
      (hSr x hx (by simp [Complex.add_im,hQr]))])
  · rw [mul_pow,hSq x hx]
    dsimp only [E] at hdiv'
    linear_combination -hdiv'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
