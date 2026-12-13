import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealHardGraph
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryFiberTaylor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardMorseEstimate

/-! Quantitative hard-variable Morse splitting at a sampled point. A small
gradient and a fiber Hessian close to twice the identity on the enlarged
cylinder suffice for bounded analytic squares on the original cylinder. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stationary_fiber_squares {n : ℕ} (hn : 0 < n) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {U X : Set E} (hU : IsOpen U)
    {R : ℝ} (hR : 0 < R) (f : E × (Fin n → ℂ) → ℂ)
    (ha : ∀ x ∈ U, ∀ z, ‖z‖ < 2*R → AnalyticAt ℂ f (x,z))
    (hr : ∀ x ∈ U, x ∈ X → ∀ z : Fin n → ℂ, ‖z‖ < 2*R → (∀ i, (z i).im=0) → (f (x,z)).im=0)
    (hstart : ∀ x ∈ U, ‖fiberGradient f (x,0)‖ ≤ R/2)
    (hh : ∀ x ∈ U, ∀ z, ‖z‖ < 2*R → ‖fiberHessian f (x,z)-diagonalHessian n 2‖ ≤ 1/(8*(n:ℝ))) :
    ∃ (G : E → (Fin n → ℂ)) (p q : Fin n → Fin n → E × (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, ‖G x‖ ≤ ‖fiberGradient f (x,0)‖ ∧ fiberGradient f (x,G x)=0 ∧
        AnalyticAt ℂ G x ∧ (x ∈ X → ∀ i, (G x i).im=0) ∧
        ∀ z ∈ closedBall 0 R, fiberGradient f (x,z)=0 → z=G x) ∧
      (∀ i j, AnalyticOnNhd ℂ (p i j) (U ×ˢ ball 0 (R/2)) ∧ AnalyticOnNhd ℂ (q i j) (U ×ˢ ball 0 (R/2))) ∧
      ∀ x ∈ U, ∀ v, ‖v‖ < R/2 →
        (∑ i, ∑ j, ((p i j (x,v))^2+(q i j (x,v))^2))=f (x,v)-f (x,G x) ∧
        (∀ i j, ‖p i j (x,v)‖^2 ≤ 2*R^2 ∧ ‖q i j (x,v)‖^2 ≤ 2*R^2) ∧
        (x ∈ X → (∀ i, (v i).im=0) → ∀ i j, (p i j (x,v)).im=0 ∧ (q i j (x,v)).im=0) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have hsmall : 1/(8*(n:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨G,hG⟩ := real_fiber_gradient_graph hU hR f ha hr hstart (fun x hx z hz ↦
    (hh x hx z ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith))).trans hsmall)
  let F (v : E × (Fin n → ℂ)) := f (v.1,G v.1+v.2)
  have hG₀ (x) (hx : x ∈ U) : ‖G x‖ ≤ R/2 := (hG x hx).2.1.trans (hstart x hx)
  have hsum (x) (hx : x ∈ U) (v : Fin n → ℂ) (hv : ‖v‖ < R) : ‖G x+v‖ < 2*R :=
    (norm_add_le ..).trans_lt (by linarith [hG₀ x hx])
  have haF (x) (hx : x ∈ U) (v : Fin n → ℂ) (hv : ‖v‖ < R) : AnalyticAt ℂ F (x,v) :=
    (ha _ hx _ (hsum _ hx _ hv)).comp (f := fun z : E × (Fin n → ℂ) ↦ (z.1,G z.1+z.2))
      (analyticAt_fst.prod (((hG x hx).2.2.2.1.comp analyticAt_fst).add analyticAt_snd))
  have hrF (x) (hx : x ∈ U) (hX : x ∈ X) (v : Fin n → ℂ) (hv : ‖v‖ < R) (hreal : ∀ j, (v j).im=0) :
      (F (x,v)).im=0 := hr x hx hX _ (hsum _ hx _ hv) (fun i ↦ by
        simp [(hG x hx).2.2.2.2.2 hX i,hreal i,add_im])
  have he (x : E) : (fun v ↦ F (x,v)-F (x,0)-∑ i, (v i)^2)=centeredFiberError f x (G x) := by
    funext w
    simp [F,centeredFiberError]
  obtain ⟨p,q,hpq,hval⟩ := perturbed_hard_morse_squares (X := X) hn hR F haF hrF
    (fun x hx ↦ by
      dsimp only
      rw [he]
      exact centeredFiberError_stationary x (G x) (ha _ hx _ ((hG₀ x hx).trans_lt (by linarith))) (hG x hx).2.2.1)
    (fun x hx v hv ↦ by
      have hz := hsum _ hx _ (mem_ball_zero_iff.mp hv)
      dsimp only
      rw [he,centeredFiberError_hessian x (G x) v (ha x hx _ hz)]
      exact hh x hx _ hz)
  let φ (z : E × (Fin n → ℂ)) := (z.1,z.2-G z.1)
  have hφ (x) (hx : x ∈ U) (v : Fin n → ℂ) (hv : ‖v‖ < R/2) : ‖v-G x‖ < R :=
    (norm_sub_le ..).trans_lt (by linarith [hG₀ x hx])
  have haφ (x) (hx : x ∈ U) (v : Fin n → ℂ) : AnalyticAt ℂ φ (x,v) :=
    analyticAt_fst.prod (analyticAt_snd.sub ((hG x hx).2.2.2.1.comp analyticAt_fst))
  refine ⟨G,fun i j ↦ p i j ∘ φ,fun i j ↦ q i j ∘ φ,fun x hx ↦ ?_,fun i j ↦ ?_,fun x hx v hv ↦ ?_⟩
  · obtain ⟨_,hg,hg',hg'',hu,hr'⟩ := hG x hx
    exact ⟨hg,hg',hg'',hr',hu⟩
  · have H (g : E × (Fin n → ℂ) → ℂ) (hg : AnalyticOnNhd ℂ g (U ×ˢ ball 0 R)) :
        AnalyticOnNhd ℂ (g ∘ φ) (U ×ˢ ball 0 (R/2)) := by
      rintro ⟨x,v⟩ ⟨hx,hv⟩
      exact (hg (φ (x,v)) ⟨hx,mem_ball_zero_iff.mpr (hφ x hx v (mem_ball_zero_iff.mp hv))⟩).comp (haφ x hx v)
    exact ⟨H _ (hpq i j).1,H _ (hpq i j).2⟩
  · obtain ⟨heq,hb,hr'⟩ := hval x hx _ (hφ x hx v hv)
    refine ⟨?_,hb,fun hX hreal ↦ hr' hX (fun i ↦ by simp [sub_im,hreal i,(hG x hx).2.2.2.2.2 hX i])⟩
    simpa [φ,F,add_sub_cancel] using heq

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
