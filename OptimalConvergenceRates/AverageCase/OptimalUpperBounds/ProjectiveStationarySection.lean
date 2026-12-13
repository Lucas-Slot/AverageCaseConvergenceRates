import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ExactSampledReal
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlatStationaryFiber

/-! A stationary section for the actual sampled projective objective.
The scalar residual varies affinely in the two free slope coordinates
when evaluated on this section. -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem projective_stationary_section {h : ℕ} {R S C M A : ℝ} (hR : 0 < R)
    (hS : 0 < S) (hC : 0 ≤ C) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ t H J : ℝ, 0 < t ∧ 0 < H ∧ t ≤ H ∧ 0 ≤ J ∧ ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ t →
      ∀ {d : ℕ} {m : ℝ}, 0 ≤ m → ∀ (F : Form ((3+h)+1) (2*d)) (p : Fin (3+h) → ℝ)
        (U T : ChartFrame (3+h)) (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ))
        (f : (Fin 2 → ℂ) × (Fin (1+h) → ℂ) → ℂ),
        (∀ v w, f (realSlice v,realSlice w) =
          ((m * (affineProjectiveValue F (p + U (T (reindexFlag h (Sum.elim v (w ∘ hardFlagIndex h))))) -
            spherePolyMin F.toMvPolynomial) : ℝ) : ℂ)) →
        AnalyticOnNhd ℂ I (ball 0 R) →
        (∀ z ∈ ball 0 R, ‖I z‖ ≤ 8*‖z‖ ∧ ‖I z-z‖ ≤ C*‖z‖^5) →
        (∀ z ∈ ball 0 R, (∀ i, (z i).im = 0) → ∀ i, (I z i).im = 0) →
        AnalyticOnNhd ℂ f (ball 0 S) → (∀ z ∈ ball 0 S, ‖f z‖ ≤ M) →
        ‖fiberGradient f 0‖ ≤ A*σ^2 → ‖fiberHessian f 0-diagonalHessian (1+h) 2‖ ≤ A*σ →
        (∀ u : Fin 2 → ℂ, ‖hardGradientEval _ (1+h) ((fderiv ℂ (fderiv ℂ f) 0) (u,0))‖ ≤ A*σ*‖u‖) →
        let E := packFlagProduct h
        let g (z) := f (E.symm (I (E z)))
        HasStationarySection g σ t H J M := by
  obtain ⟨t,H,J,ht,hH,htH,hJ,Hstat⟩ := stationary_flat_fiber
    (by omega : 0 < 1+h) hR hS hC hM hA
  refine ⟨t,H,J,ht,hH,htH,hJ,?_⟩
  intro σ hσ hσ' d m hm F p U T I f hvalues hI hIb hIr hf hb hg hh hmix E g
  obtain ⟨ha,hb'⟩ := isometry_flat_chart E (fun z ↦ norm_packFlagProduct z) hI hIb
  exact Hstat hσ hσ' _ f ha hb' hf hb (fun x z hz hreal ↦ by
    let Z := (realSlice x,z)
    have hpack : E Z ∈ ball 0 R := mem_ball_zero_iff.mpr ((norm_packFlagProduct Z).trans_lt
      (hz.trans_le (min_le_left ..)))
    have hr (i : Fin (3+h)) : (E Z i).im = 0 := by
      obtain ⟨j,rfl⟩ := (flagAxisEquiv h).surjective i
      cases j with
      | inl j => rw [show E Z (flagAxisEquiv h (.inl j)) = Z.1 j from (packFlagProduct_axes Z).1 j]; rfl
      | inr j => rw [show E Z (flagAxisEquiv h (.inr j)) = Z.2 (hardFlagIndex h j) from (packFlagProduct_axes Z).2 j]; exact hreal _
    obtain ⟨he,hn⟩ := exact_sampled_real_identification F p U T hm I f hvalues Z (hIr _ hpack hr)
    exact he.symm ▸ hn) hg hh hmix

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
