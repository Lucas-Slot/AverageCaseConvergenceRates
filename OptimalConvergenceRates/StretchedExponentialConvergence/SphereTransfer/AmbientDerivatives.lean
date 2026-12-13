import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.Radial
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! # The ambient Hessian of a polynomial in coordinates -/

noncomputable section

open MvPolynomial Finset
open scoped BigOperators

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

open QuarticConvergence

/-- The second Fréchet derivative evaluated twice in one direction is the usual Hessian
quadratic form, using the repository's formal partial derivatives. -/
theorem iteratedFDeriv_two_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x v : Fin n → ℝ) :
    iteratedFDeriv ℝ 2 (fun y ↦ MvPolynomial.eval y p) x (fun _ ↦ v) =
      ∑ i, (∑ j, MvPolynomial.eval x (pderiv j (pderiv i p)) * v j) * v i := by
  let line : ℝ → Fin n → ℝ := fun u ↦ x + u • v
  let f : ℝ → ℝ := fun u ↦ MvPolynomial.eval (line u) p
  let f' : ℝ → ℝ := fun u ↦ ∑ i, MvPolynomial.eval (line u) (pderiv i p) * v i
  have hline (u : ℝ) : HasDerivAt line v u := by
    convert (hasDerivAt_const (x := u) x).add ((hasDerivAt_id' u).smul_const v) using 1
    simp
  have hlineDiff : ContDiff ℝ 2 line := by dsimp [line]; fun_prop
  have hderiv : deriv line = fun _ ↦ v := funext (fun u ↦ (hline u).deriv)
  have hline₂ : iteratedDeriv 2 line 0 = 0 := by
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_one]
    exact deriv_const _ _
  have hf (u : ℝ) : HasDerivAt f (f' u) u := by
    have h := (hasFDerivAt_mvPolynomial_eval p (line u)).comp_hasDerivAt u (hline u)
    simpa [f, f', Function.comp_def, mvPolynomialEvalFDeriv, mul_comm] using h
  have hf' : HasDerivAt f'
      (∑ i, (∑ j, MvPolynomial.eval x (pderiv j (pderiv i p)) * v j) * v i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have h := (hasFDerivAt_mvPolynomial_eval (pderiv i p) (line 0)).comp_hasDerivAt
      0 (hline 0)
    convert h.mul_const (v i) using 1 <;>
      simp [mvPolynomialEvalFDeriv, line, mul_comm]
  have hsecond : iteratedDeriv 2 f 0 =
      ∑ i, (∑ j, MvPolynomial.eval x (pderiv j (pderiv i p)) * v j) * v i := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, show deriv f = f' from
      funext (fun u ↦ (hf u).deriv)]
    exact hf'.deriv
  have hcomp := iteratedDeriv_vcomp_two (x := (0 : ℝ))
    (mvPolynomial_eval_contDiff p 2).contDiffAt hlineDiff.contDiffAt
  have hcomp' : iteratedDeriv 2 f 0 =
      iteratedFDeriv ℝ 2 (fun y ↦ MvPolynomial.eval y p) x (fun _ ↦ v) := by
    simpa only [Function.comp_def, hderiv, hline₂, map_zero, add_zero, line,
      zero_smul, add_zero, f] using hcomp
  exact hcomp'.symm.trans hsecond

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
