import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.CosineSection
import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.Radial
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! # The scaled cosine Hessian at an ambient stationary point -/

noncomputable section

open MvPolynomial Set
open scoped Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

/-- Velocity of the coordinatewise map `y ↦ 2*cos(2πy)`. -/
def scaledCosineVelocity {n : ℕ} (y v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ -4 * Real.pi * Real.sin (2 * Real.pi * y i) * v i

theorem scaledCube_mem_nhds_of_inner {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, |x i| ≤ 1) : ScaledHypercube 2 n ∈ 𝓝 x := by
  apply set_pi_mem_nhds (Set.toFinite _) (fun i _ ↦ ?_)
  exact Icc_mem_nhds (by linarith [(abs_le.mp (hx i)).1])
    (by linarith [(abs_le.mp (hx i)).2])

theorem scaledCube_fderiv_eq_zero_of_localMin {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1)
    (hmin : IsLocalMinOn (fun z ↦ eval z P) (ScaledHypercube 2 n) x) :
    fderiv ℝ (fun z ↦ eval z P) x = 0 :=
  (hmin.isLocalMin (scaledCube_mem_nhds_of_inner hx)).fderiv_eq_zero

theorem iteratedFDeriv_scaledCosine_at_stationary {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ) (y v : Fin n → ℝ)
    (hstationary : fderiv ℝ (fun x ↦ eval x P) (fun i ↦ 2 * cosineMap y i) = 0) :
    iteratedFDeriv ℝ 2 (periodicCosineLift (polyScale 2 P)) y (fun _ ↦ v) =
      iteratedFDeriv ℝ 2 (fun x ↦ eval x P) (fun i ↦ 2 * cosineMap y i)
        (fun _ ↦ scaledCosineVelocity y v) := by
  let line : ℝ → Fin n → ℝ := fun u ↦ y + u • v
  let g : ℝ → Fin n → ℝ := fun u i ↦ 2 * cosineMap (line u) i
  have hline (u : ℝ) : HasDerivAt line v u := by
    convert (hasDerivAt_const (x := u) y).add ((hasDerivAt_id' u).smul_const v) using 1
    simp
  have hlineDiff : ContDiff ℝ 2 line := by dsimp [line]; fun_prop
  have hgDiff : ContDiff ℝ 2 g := by dsimp [g, cosineMap, line]; fun_prop
  have hderiv : deriv line = fun _ ↦ v := funext (fun u ↦ (hline u).deriv)
  have hline₂ : iteratedDeriv 2 line 0 = 0 := by
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_one]
    exact deriv_const _ _
  have hg : HasDerivAt g (scaledCosineVelocity y v) 0 := by
    rw [hasDerivAt_pi]
    intro i
    have harg := (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (y i)).const_mul
      (2 * Real.pi)
    convert harg.cos.const_mul 2 using 1 <;>
      simp [g, cosineMap, line, scaledCosineVelocity]
    ring
  have hleft := iteratedDeriv_vcomp_two (x := (0 : ℝ))
    (contDiff_periodicCosineLift (polyScale 2 P) 2).contDiffAt hlineDiff.contDiffAt
  have hright := iteratedDeriv_vcomp_two (x := (0 : ℝ))
    (QuarticConvergence.mvPolynomial_eval_contDiff P 2).contDiffAt hgDiff.contDiffAt
  have hleft' : iteratedDeriv 2 (fun u ↦ periodicCosineLift (polyScale 2 P) (line u)) 0 =
      iteratedFDeriv ℝ 2 (periodicCosineLift (polyScale 2 P)) y (fun _ ↦ v) := by
    simpa only [Function.comp_def, hderiv, hline₂, map_zero, add_zero, line,
      zero_smul, add_zero] using hleft
  have hright' : iteratedDeriv 2 (fun u ↦ eval (g u) P) 0 =
      iteratedFDeriv ℝ 2 (fun x ↦ eval x P) (fun i ↦ 2 * cosineMap y i)
        (fun _ ↦ scaledCosineVelocity y v) := by
    simpa only [Function.comp_def, hg.deriv, g, line, zero_smul, add_zero,
      hstationary, zero_apply, add_zero] using hright
  rw [← hleft', ← hright']
  congr 1
  funext u
  exact polyScale_eval 2 P (cosineMap (line u))

/-- On the inner cube the scaled cosine differential expands Euclidean squared length. -/
theorem sum_sq_le_scaledCosineVelocity {n : ℕ} (y v : Fin n → ℝ)
    (hy : ∀ i, |2 * cosineMap y i| ≤ 1) :
    ∑ i, (v i) ^ 2 ≤ ∑ i, (scaledCosineVelocity y v i) ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  have hc := abs_le.mp (hy i)
  dsimp only [cosineMap] at hc
  have hcos : Real.cos (2 * Real.pi * y i) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Real.cos (2 * Real.pi * y i) - 1 / 2),
      sq_nonneg (Real.cos (2 * Real.pi * y i) + 1 / 2)]
  have hsin : (3 / 4 : ℝ) ≤ Real.sin (2 * Real.pi * y i) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * y i)]
  have hcoef : (1 : ℝ) ≤ 16 * Real.pi ^ 2 * Real.sin (2 * Real.pi * y i) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ 16 * Real.pi ^ 2)
    nlinarith [Real.pi_gt_three]
  calc
    (v i) ^ 2 ≤ (16 * Real.pi ^ 2 * Real.sin (2 * Real.pi * y i) ^ 2) * (v i) ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef (sq_nonneg (v i))
    _ = (scaledCosineVelocity y v i) ^ 2 := by unfold scaledCosineVelocity; ring

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
