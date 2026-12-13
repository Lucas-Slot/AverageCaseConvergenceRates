import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentFiberEstimates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SoftHardDerivative

/-! The true sampled affine chart has uniformly bounded analytic amplitude,
hard Hessian error of order σ, mixed derivative of order σ, and hard gradient
of order σ². These bounds persist when one passes to exact tilt coordinates. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_fiber_jets (k : ℕ) {δ A M D : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hD : 1 ≤ D) :
    ∃ R J : ℝ, 0 < R ∧ 0 < J ∧ ∀ {σ a : ℝ}, 0 < σ → σ ≤ R → ∀ {P : StoppingInput (2+k)}
      {x : Fin (2+k) → ℝ} {V : RealFrame (2+k)}, ‖x‖ < (P.L:ℝ) →
      (∀ i, |(a^4)⁻¹*frameJet P x V (firstAxis i)| ≤ A*σ^3) →
      (∀ i j, i.val < 2 → |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ A*σ^2) →
      (∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j)=if i=j then 1 else 0) →
      AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4:ℝ)) →
      (∀ z ∈ closedBall 0 (1/4:ℝ), ‖parentChart P a δ x V z‖ ≤ M) →
      ∀ (o : Fin (2+k) → ℂ) (S : (Fin 2 → ℂ) →L[ℂ] (Fin (2+k) → ℂ)) (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ)),
        (∀ u, ‖o+S u‖ ≤ D*(σ+‖u‖)) → (∀ u (i : Fin (2+k)), 2 ≤ i.val → ‖(o+S u) i‖ ≤ D*(σ+‖u‖)^2) →
        ‖B‖ ≤ D →
        let f := parentGraphChart (parentChart P a δ x V) o S B ((2/δ^2:ℝ):ℂ)
        AnalyticOnNhd ℂ f (ball 0 R) ∧ (∀ z ∈ ball 0 R, ‖f z‖ ≤ J) ∧
        ‖fiberGradient f 0‖ ≤ J*σ^2 ∧ ‖fiberHessian f 0-diagonalHessian k 2‖ ≤ J*σ ∧
        ∀ u : Fin 2 → ℂ, ‖hardGradientEval _ k ((fderiv ℂ (fderiv ℂ f) 0) (u,0))‖ ≤ J*σ*‖u‖ := by
  let R := 1/(64*D)
  let n : ℝ := ((2+k : ℕ):ℝ)
  let b := 2/δ^2
  let Z := 4096*M*D^2+n*|δ| *A+n^2*δ^2*A+n*δ^2*D
  let G := b*Z*D
  let H := b*(n^2*δ^2*A+64^3*M*D)*D^2
  let J := 1+b*M+16*G+H
  have hD₀ := zero_lt_one.trans_le hD
  have hR : 0 < R := by dsimp [R]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hR' : R ≤ 1/2 := by dsimp [R]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hDR : D*R=1/64 := by dsimp [R]; field_simp
  refine ⟨R,J,hR,hJ,?_⟩
  intro σ a hσ hσR P x V hx hg hs hh hf hb o S B ho hsoft hB f
  have hB' := max_le hD hB
  have hDσ := (mul_le_mul_of_nonneg_left hσR hD₀.le).trans_eq hDR
  have hmap (z : (Fin 2 → ℂ) × (Fin k → ℂ)) (hz : z ∈ ball 0 R) :
      ‖o+S z.1+hardGraphEmbedding B z.2‖ ≤ 1/16 := by
    have hu := (le_max_left .. : ‖z.1‖ ≤ ‖z‖).trans (mem_ball_zero_iff.mp hz).le
    have hv := (le_max_right .. : ‖z.2‖ ≤ ‖z‖).trans (mem_ball_zero_iff.mp hz).le
    have hhard := ((hardGraphEmbedding B).le_opNorm z.2).trans (mul_le_mul ( (hardGraphEmbedding_norm B).trans hB') hv (norm_nonneg _) hD₀.le)
    linarith only [norm_add_le (o+S z.1) (hardGraphEmbedding B z.2),hhard,ho z.1,mul_le_mul_of_nonneg_left hu hD₀.le,hDR,hDσ]
  have ha (z : (Fin 2 → ℂ) × (Fin k → ℂ)) (hz : z ∈ ball 0 R) : AnalyticAt ℂ f z :=
    parentGraphChart_analytic _ _ _ _ _ _ (hf _ (mem_closedBall_zero_iff.mpr ((hmap z hz).trans (by norm_num))))
  have hgrad (u : Fin 2 → ℂ) (hu : u ∈ ball 0 σ) : ‖fiberGradient f (u,0)‖ ≤ (4*G)*σ^2 := by
    let θ := σ+‖u‖
    have hθ : σ ≤ θ := le_add_of_nonneg_right (norm_nonneg _)
    have hθ' : θ ≤ 2*σ := by dsimp [θ]; linarith only [mem_ball_zero_iff.mp hu]
    have hθ₁ : θ ≤ 1 := by linarith only [hθ',hσR,hR']
    have huv : ‖o+S u‖ ≤ 1/16 := by
      have hh' := mul_le_mul_of_nonneg_left hθ' hD₀.le
      linarith only [ho u,hh',hDσ]
    have h := parent_fiber_gradient hx hA hD₀.le hD₀.le hM hσ.le hθ hθ₁ hg hs hh hf hb o S B u (le_min huv (ho u)) (hsoft u)
    change ‖fiberGradient f (u,0)‖ ≤ b*Z*max 1 ‖B‖*θ^2 at h
    apply h.trans
    have H' := mul_le_mul (mul_le_mul_of_nonneg_left hB' (mul_nonneg hb₀ hZ))
      (pow_le_pow_left₀ (hσ.le.trans hθ) hθ' 2) (sq_nonneg _) hG
    nlinarith only [H']
  have hbM := mul_nonneg hb₀ hM
  refine ⟨ha,fun z hz ↦ ?_,?_,?_,?_⟩
  · have H' := hb _ (mem_closedBall_zero_iff.mpr ((hmap z hz).trans (by norm_num : (1/16:ℝ) ≤ 1/4)))
    change ‖(b:ℂ)*_‖ ≤ J
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb₀]
    exact (mul_le_mul_of_nonneg_left H' hb₀).trans (by dsimp [J]; linarith)
  · exact (hgrad 0 (mem_ball_self hσ)).trans (mul_le_mul_of_nonneg_right (by dsimp [J]; linarith) (sq_nonneg σ))
  · have ho' : ‖o‖ ≤ D*σ := by simpa using ho 0
    have hz : ‖o+S 0+hardGraphEmbedding B 0‖ ≤ 1/16 := by simpa using ho'.trans (hDσ.trans (by norm_num))
    have h := parent_fiber_hessian hx hδ hA hM hs hh hf hb o S B 0 0 hz
    simp only [map_zero,add_zero] at h
    have hsmall := sq_le hσ.le (hσR.trans (hR'.trans (by norm_num)))
    have hh₁ := add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ n^2*δ^2*A))
      (mul_le_mul_of_nonneg_left ho' (by positivity : 0 ≤ 64^3*M))
    change ‖fiberHessian f (0,0)-diagonalHessian k 2‖ ≤ b*(n^2*(δ^2*(A*σ^2))+64^3*M*‖o‖)*(max 1 ‖B‖)^2 at h
    have H' : b*(n^2*(δ^2*(A*σ^2))+64^3*M*‖o‖) ≤ b*((n^2*δ^2*A+64^3*M*D)*σ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hh₁]) hb₀
    apply h.trans
    have hm := mul_le_mul H' (pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..)) hB' 2) (sq_nonneg _)
      (by positivity : 0 ≤ b*((n^2*δ^2*A+64^3*M*D)*σ))
    calc _ ≤ _ := hm
         _ = H*σ := by dsimp only [H]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [J]; linarith) hσ.le
  · intro u
    have H' := soft_hard_derivative f (by positivity : 0 ≤ 4*G) hσ
      (fun z hz ↦ ha (z,0) (mem_ball_zero_iff.mpr (by simpa [Prod.norm_def] using (mem_ball_zero_iff.mp hz).trans_le hσR))) hgrad u
    exact H'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [J]; linarith) hσ.le) (norm_nonneg _))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
