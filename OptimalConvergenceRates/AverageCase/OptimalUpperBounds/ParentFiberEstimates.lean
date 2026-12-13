import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentGraphPullback

/-! Derivative estimates on an affine sampled hard plane. The fiber Hessian
is compared with twice the identity in the sampled coordinates. The gradient
bound at zero remains quadratic in the displaced soft scale. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem smul_diagonalHessian (k : ℕ) (u d : ℂ) :
    u • diagonalHessian k d=diagonalHessian k (u*d) := by
  ext v w
  change u*(diagonalHessian k d v w)=diagonalHessian k (u*d) v w
  simp only [diagonalHessian_apply,Finset.mul_sum,mul_assoc]

theorem parent_fiber_hessian {k : ℕ} {P : StoppingInput (2+k)} {x : Fin (2+k) → ℝ}
    (hx : ‖x‖ < (P.L:ℝ)) {V : RealFrame (2+k)} {a δ A σ M : ℝ} (hδ : 0 < δ)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hsoft : ∀ i j, i.val < 2 → |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ A*σ^2)
    (hhard : ∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j)=if i=j then 1 else 0)
    (hf : AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4:ℝ)))
    (hb : ∀ z ∈ closedBall 0 (1/4:ℝ), ‖parentChart P a δ x V z‖ ≤ M)
    (o : Fin (2+k) → ℂ) (S : (Fin 2 → ℂ) →L[ℂ] (Fin (2+k) → ℂ))
    (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ)) (u : Fin 2 → ℂ) (v : Fin k → ℂ)
    (hz : ‖o+S u+hardGraphEmbedding B v‖ ≤ 1/16) :
    let z := o+S u+hardGraphEmbedding B v
    let f := parentGraphChart (parentChart P a δ x V) o S B ((2/δ^2:ℝ):ℂ)
    ‖fiberHessian f (u,v)-diagonalHessian k 2‖ ≤
      (2/δ^2)*(((2+k:ℕ):ℝ)^2*(δ^2*(A*σ^2))+64^3*M*‖z‖)*(max 1 ‖B‖)^2 := by
  intro z f
  let w : ℂ := ((2/δ^2:ℝ):ℂ)
  have he : w*((δ:ℂ)^2)=2 := by
    change ((2/δ^2:ℝ):ℂ)*(δ:ℂ)^2=2
    norm_cast; field_simp
  have ha := hf z (mem_closedBall_zero_iff.mpr (hz.trans (by norm_num)))
  have hh := parent_hessian_variation hx hA hM hsoft hhard hf hb hz
  have H := hessian_graph_distance _ ((δ:ℂ)^2) B (by positivity [norm_nonneg z]) hh
  change ‖fiberHessian (parentGraphChart _ o S B w) (u,v)-diagonalHessian k 2‖ ≤ _
  rw [parentGraphChart_hessian _ _ _ _ _ _ _ ha,← he,← smul_diagonalHessian,
    ← smul_sub,norm_smul,show ‖w‖=2/δ^2 by simp [w,Real.norm_of_nonneg (by positivity : 0 ≤ 2/δ^2)]]
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)

theorem parent_fiber_gradient {k : ℕ} {P : StoppingInput (2+k)} {x : Fin (2+k) → ℝ}
    (hx : ‖x‖ < (P.L:ℝ)) {V : RealFrame (2+k)} {a δ A D H σ θ M : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hσ : 0 ≤ σ) (hθ : σ ≤ θ) (hθ₁ : θ ≤ 1)
    (hg : ∀ i, |(a^4)⁻¹*frameJet P x V (firstAxis i)| ≤ A*σ^3)
    (hsoft : ∀ i j, i.val < 2 → |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ A*σ^2)
    (hhard : ∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j)=if i=j then 1 else 0)
    (hf : AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4:ℝ)))
    (hb : ∀ z ∈ closedBall 0 (1/4:ℝ), ‖parentChart P a δ x V z‖ ≤ M)
    (o : Fin (2+k) → ℂ) (S : (Fin 2 → ℂ) →L[ℂ] (Fin (2+k) → ℂ))
    (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ)) (u : Fin 2 → ℂ)
    (hz : ‖o+S u‖ ≤ min (1/16) (D*θ))
    (hz' : ∀ i : Fin (2+k), 2 ≤ i.val → ‖(o+S u) i‖ ≤ H*θ^2) :
    let n : ℝ := ((2+k:ℕ):ℝ)
    let f := parentGraphChart (parentChart P a δ x V) o S B ((2/δ^2:ℝ):ℂ)
    ‖fiberGradient f (u,0)‖ ≤ (2/δ^2)*(4096*M*D^2+n*|δ| *A+n^2*δ^2*A+n*δ^2*H)*
      max 1 ‖B‖*θ^2 := by
  intro n f
  have hg' (i) := (hg i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ hθ _) hA)
  have hs' (i j) (hi : i.val < 2) := (hsoft i j hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ hθ _) hA)
  have hh := full_parent_gradient hx hA hD hH hM (hσ.trans hθ) hθ₁ hg' hs' hhard hf hb hz hz'
  have ha := hf (o+S u) (mem_closedBall_zero_iff.mpr (hz.trans ((min_le_left ..).trans (by norm_num))))
  have H' := parentGraphChart_gradient (parentChart P a δ x V) o S B ((2/δ^2:ℝ):ℂ) u 0 (by simpa using ha)
  simp only [map_zero,add_zero,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 2/δ^2)] at H'
  apply H'.trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (zero_le_one.trans (le_max_left ..))).trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
