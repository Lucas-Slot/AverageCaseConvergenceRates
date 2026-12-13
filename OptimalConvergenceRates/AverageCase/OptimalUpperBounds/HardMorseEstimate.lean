import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardMorseSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartDerivativeBounds

/-! A small perturbation of a positive hard Hessian gives a uniform analytic
sum of squares on the full parameter cylinder. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stationary_hessian_error {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : F → ℂ} {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (ha : AnalyticOnNhd ℂ g (ball 0 R))
    (h₀ : g 0=0) (hgrad : fderiv ℂ g 0=0) (hb : ∀ v ∈ ball 0 R, ‖fderiv ℂ (fderiv ℂ g) v‖ ≤ A)
    {v : F} (hv : v ∈ ball 0 R) : ‖g v‖ ≤ A*R^2 := by
  have hc := convex_ball (0:F) R
  have hzero := mem_ball_self (x := (0:F)) hR
  have hG (w : F) (hw : w ∈ ball 0 R) : ‖fderiv ℂ g w‖ ≤ A*R := by
    have H := hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
      (fun z hz ↦ (ha z hz).fderiv.differentiableAt) hb hzero hw
    rw [hgrad,sub_zero,sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le hA)
  have H := hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun z hz ↦ (ha z hz).differentiableAt) hG hzero hv
  rw [h₀,sub_zero,sub_zero] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hv).le (mul_nonneg hA hR.le)).trans_eq (by ring))

theorem perturbed_hard_morse_squares {n : ℕ} (hn : 0 < n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U X : Set E} {R : ℝ} (hR : 0 < R)
    (f : E × (Fin n → ℂ) → ℂ) (ha : ∀ x ∈ U, ∀ v, ‖v‖ < R → AnalyticAt ℂ f (x,v))
    (hr : ∀ x ∈ U, x ∈ X → ∀ v, ‖v‖ < R → (∀ j, (v j).im=0) → (f (x,v)).im=0) :
    let g (x : E) (v : Fin n → ℂ) := f (x,v)-f (x,0)-∑ i, (v i)^2
    (∀ x ∈ U, fderiv ℂ (g x) 0=0) → (∀ x ∈ U, ∀ v ∈ ball 0 R,
      ‖fderiv ℂ (fderiv ℂ (g x)) v‖ ≤ 1/(8*(n:ℝ))) →
    ∃ p q : Fin n → Fin n → E × (Fin n → ℂ) → ℂ,
      (∀ i j, AnalyticOnNhd ℂ (p i j) (U ×ˢ ball 0 R) ∧ AnalyticOnNhd ℂ (q i j) (U ×ˢ ball 0 R)) ∧
      ∀ x ∈ U, ∀ v, ‖v‖ < R →
        (∑ i, ∑ j, ((p i j (x,v))^2+(q i j (x,v))^2))=f (x,v)-f (x,0) ∧
        (∀ i j, ‖p i j (x,v)‖^2 ≤ 2*R^2 ∧ ‖q i j (x,v)‖^2 ≤ 2*R^2) ∧
        (x ∈ X → (∀ i, (v i).im=0) → ∀ i j, (p i j (x,v)).im=0 ∧ (q i j (x,v)).im=0) := by
  intro g hgrad hhess
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hzero : ‖(0:Fin n → ℂ)‖ < R := by simpa using hR
  have hg (x) (hx : x ∈ U) (v : Fin n → ℂ) (hv : ‖v‖ < R) :
      AnalyticAt ℂ (fun p : E × (Fin n → ℂ) ↦ g p.1 p.2) (x,v) := by
    apply ((ha x hx v hv).sub ((ha x hx 0 hzero).comp (f := fun p : E × (Fin n → ℂ) ↦ (p.1,0))
      (analyticAt_fst.prod analyticAt_const))).sub
    apply Finset.analyticAt_fun_sum
    intro i _
    exact ((((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_snd).pow 2)
  have hslice (x) (hx : x ∈ U) : AnalyticOnNhd ℂ (g x) (ball 0 R) := fun v hv ↦
    (hg x hx v (mem_ball_zero_iff.mp hv)).comp (f := fun z : Fin n → ℂ ↦ (x,z)) (analyticAt_const.prod analyticAt_id)
  let A := 1/(8*(n:ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply hard_morse_squares hn hR (M := A*R^2) (by dsimp only [A]; field_simp; norm_num)
  · refine ⟨hg,fun x hx v hv ↦ stationary_hessian_error hR hA (hslice x hx)
      (by simp [g]) (hgrad x hx) (hhess x hx) (mem_ball_zero_iff.mpr hv),?_⟩
    intro x hx hX v hv hv'
    simp [sub_im,hr x hx hX v hv hv',hr x hx hX 0 hzero (by simp),Complex.im_sum,sq,Complex.mul_im,hv']
  · intro x hx i
    let L := ContinuousLinearMap.single ℂ (fun _ : Fin n ↦ ℂ) i
    have h := ((hslice x hx 0 (mem_ball_self hR)).differentiableAt.hasFDerivAt)
    rw [hgrad x hx] at h
    have hh : HasFDerivAt (g x) (0 : (Fin n → ℂ) →L[ℂ] ℂ) (L 0) := by simpa only [map_zero] using h
    have h' := hh.comp (0:ℂ) (L.hasFDerivAt (x := 0))
    simpa [g,L,Function.comp_def] using h'.hasDerivAt.deriv

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
