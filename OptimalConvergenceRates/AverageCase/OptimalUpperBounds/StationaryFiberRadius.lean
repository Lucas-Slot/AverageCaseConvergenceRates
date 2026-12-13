import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FiberJetEstimates

/-! A single pair of protected radii works for every sampled hard graph
with the same outer analytic bound and the stated jets at the origin. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stationary_fiber_radius {n : ℕ} (hn : 0 < n) {R M A : ℝ} (hR : 0 < R)
    (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ S t J : ℝ, 0 < S ∧ 0 < t ∧ t ≤ S ∧ 2*S ≤ R/4 ∧ 0 ≤ J ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {X : Set E} {σ : ℝ},
      0 ≤ σ → σ ≤ t → ∀ (f : E × (Fin n → ℂ) → ℂ),
      AnalyticOnNhd ℂ f (ball 0 R) → (∀ z ∈ ball 0 R, ‖f z‖ ≤ M) →
      (∀ x ∈ X, ∀ z : Fin n → ℂ, (x,z) ∈ ball 0 R → (∀ i, (z i).im=0) → (f (x,z)).im=0) →
      ‖fiberGradient f 0‖ ≤ A*σ^2 → ‖fiberHessian f 0-diagonalHessian n 2‖ ≤ A*σ →
      (∀ x : E, ‖hardGradientEval E n ((fderiv ℂ (fderiv ℂ f) 0) (x,0))‖ ≤ A*σ*‖x‖) →
      ∃ (G : E → (Fin n → ℂ)) (p q : Fin n → Fin n → E × (Fin n → ℂ) → ℂ),
        (∀ x ∈ ball 0 t, ‖G x‖ ≤ J*(σ+‖x‖)^2 ∧ ‖G x‖ ≤ S/2 ∧
          fiberGradient f (x,G x)=0 ∧ AnalyticAt ℂ G x ∧ (x ∈ X → ∀ i, (G x i).im=0)) ∧
        (∀ i j, AnalyticOnNhd ℂ (p i j) (ball 0 t ×ˢ ball 0 (S/2)) ∧
          AnalyticOnNhd ℂ (q i j) (ball 0 t ×ˢ ball 0 (S/2))) ∧
        ∀ x ∈ ball 0 t, ∀ v, ‖v‖ < S/2 →
          (∑ i, ∑ j, ((p i j (x,v))^2+(q i j (x,v))^2))=f (x,v)-f (x,G x) ∧
          (∀ i j, ‖p i j (x,v)‖^2 ≤ 2*S^2 ∧ ‖q i j (x,v)‖^2 ≤ 2*S^2) ∧
          (x ∈ X → (∀ i, (v i).im=0) → ∀ i j, (p i j (x,v)).im=0 ∧ (q i j (x,v)).im=0) := by
  let H := (16/R)^3*M
  let J := A+64*M/R^3
  let N := 8*(n:ℝ)
  let S := min (R/8) (1/(2*N*(1+A+H)))
  let t := min 1 (min S (S/(8*(1+J))))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hS : 0 < S := lt_min (by positivity) (by positivity)
  have ht : 0 < t := lt_min zero_lt_one (lt_min hS (by positivity))
  have htS : t ≤ S := (min_le_right ..).trans (min_le_left ..)
  have hmin : S ≤ R/8 := min_le_left ..
  have hSR : 2*S ≤ R/4 := by linarith only [hmin]
  have hSH := (le_div_iff₀ (by positivity : 0 < 2*N*(1+A+H))).mp (min_le_right .. : S ≤ 1/(2*N*(1+A+H)))
  have htJ := (le_div_iff₀ (by positivity : 0 < 8*(1+J))).mp ((min_le_right ..).trans (min_le_right ..) : t ≤ S/(8*(1+J)))
  have ht₁ : t ≤ 1 := min_le_left ..
  refine ⟨S,t,J,hS,ht,htS,hSR,hJ,?_⟩
  intro E _ _ _ X σ hσ hσ' f ha hb hr hg hh hm
  obtain ⟨hess,grad⟩ := fiber_jet_estimates hR hM hA hσ f ha hb hg hh hm
  have hnorm (x : E) (hx : x ∈ ball 0 t) (v : Fin n → ℂ) (hv : ‖v‖ < 2*S) :
      ‖(x,v)‖ ≤ 2*S := max_le (by linarith only [mem_ball_zero_iff.mp hx,htS,hS]) hv.le
  have hmap (x : E) (hx : x ∈ ball 0 t) (v : Fin n → ℂ) (hv : ‖v‖ < 2*S) :
      (x,v) ∈ ball 0 R := mem_ball_zero_iff.mpr (by linarith only [hnorm x hx v hv,hSR,hR])
  have hg' (x : E) (hx : x ∈ ball 0 t) : ‖fiberGradient f (x,0)‖ ≤ J*(σ+‖x‖)^2 :=
    grad x (by linarith only [mem_ball_zero_iff.mp hx,htS,hSR,hS])
  have ht' (x : E) (hx : x ∈ ball 0 t) : ‖fiberGradient f (x,0)‖ ≤ S/2 := by
    have hu := pow_le_pow_left₀ (add_nonneg hσ (norm_nonneg x))
      (by linarith only [hσ',mem_ball_zero_iff.mp hx] : σ+‖x‖ ≤ 2*t) 2
    have htq := mul_le_mul_of_nonneg_left (sq_le ht.le ht₁) hJ
    nlinarith only [hg' x hx,mul_le_mul_of_nonneg_left hu hJ,htq,htJ,ht.le]
  obtain ⟨G,p,q,hG,hpq,hsq⟩ := stationary_fiber_squares hn (X := X) isOpen_ball hS f
    (fun x hx z hz ↦ ha _ (hmap x hx z hz)) (fun x hx hX z hz ↦ hr _ hX _ (hmap x hx z hz)) ht' (fun x hx z hz ↦ by
      have hv := hnorm x hx z hz
      have h := hess (x,z) (hv.trans hSR)
      change ‖fiberHessian f (x,z)-diagonalHessian n 2‖ ≤ A*σ+H*‖(x,z)‖ at h
      apply h.trans
      change A*σ+H*‖(x,z)‖ ≤ 1/N
      apply (le_div_iff₀ hN).mpr
      have h₁ := mul_le_mul_of_nonneg_left (hσ'.trans htS) hA
      have h₂ := mul_le_mul_of_nonneg_left hv hH
      nlinarith only [hSH,mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hN.le,
        mul_nonneg (mul_nonneg hA hS.le) hN.le,mul_nonneg hS.le hN.le])
  exact ⟨G,p,q,fun x hx ↦ ⟨(hG x hx).1.trans (hg' x hx),(hG x hx).1.trans (ht' x hx),
    (hG x hx).2.1,(hG x hx).2.2.1,(hG x hx).2.2.2.1⟩,hpq,hsq⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
