import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! # Four angular derivatives of a holomorphic signed-chord error -/

noncomputable section
open Set Metric Complex Polynomial Filter Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A uniform holomorphic value error on a fixed-width tube controls the
real fourth angular derivative through the factor `4! / ρ⁴`. The real chart
and the polynomial model need only agree locally up to this error. -/
theorem elliptic_holomorphic_chord_jets {A : Set ℝ} {f : ℝ → ℝ} (p : ℝ[X]) (E : ℂ → ℂ)
    {ρ M : ℝ} (hρ : 0 < ρ)
    (hE : ∀ x ∈ A, DiffContOnCl ℂ E (ball (x:ℂ) ρ))
    (hM : ∀ x ∈ A, ∀ z ∈ sphere (x:ℂ) ρ, ‖E z‖ ≤ M)
    (he : ∀ x ∈ A, f =ᶠ[𝓝 x] fun y ↦ p.eval y+(E y).re) :
    ∃ g₁ g₂ g₃ g₄ : ℝ → ℝ, (∀ x ∈ A, HasDerivAt f (g₁ x) x) ∧
      (∀ x ∈ A, HasDerivAt g₁ (g₂ x) x) ∧ (∀ x ∈ A, HasDerivAt g₂ (g₃ x) x) ∧
      (∀ x ∈ A, HasDerivAt g₃ (g₄ x) x) ∧ ∀ x ∈ A,
      |g₄ x-(derivative^[4] p).eval x| ≤ 24*M/ρ^4 := by
  let G (j : ℕ) (x : ℝ) := (derivative^[j] p).eval x+(iteratedDeriv j E (x:ℂ)).re
  have hd (j : ℕ) (x : ℝ) (hx : x ∈ A) : HasDerivAt (G j) (G (j+1) x) x := by
    have H (i : ℕ) : AnalyticAt ℂ (iteratedDeriv i E) (x:ℂ) := by
      induction i with
      | zero => simpa using (hE x hx).differentiableOn.analyticAt (ball_mem_nhds _ hρ)
      | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
    have HE := (H j).differentiableAt.hasDerivAt.real_of_complex
    have Hp := (derivative^[j] p).hasDerivAt x
    convert Hp.add HE using 1 <;> simp only [G,Function.iterate_succ_apply',iteratedDeriv_succ] <;> rfl
  refine ⟨G 1,G 2,G 3,G 4,?_,hd 1,hd 2,hd 3,?_⟩
  · intro x hx
    apply (hd 0 x hx).congr_of_eventuallyEq
    simpa [G] using he x hx
  · intro x hx
    have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 4 hρ (hE x hx) (hM x hx)
    simp only [G,add_sub_cancel_left]
    exact (Complex.abs_re_le_norm _).trans (by norm_num [Nat.factorial] at H ⊢; exact H)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
