import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.PolynomialTaylor
import OptimalConvergenceRates.BasicNotions.SphereSOS
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A single quadratic in the tangent variables gives the directional Taylor
polynomial of a root on every great circle through the pole. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

private def Agree (f g : ℝ → ℝ) : Prop :=
  ∀ j ≤ 2, iteratedDeriv j f 0 = iteratedDeriv j g 0

private theorem agree_add {f g u v : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (hu : ContDiff ℝ ⊤ u) (hv : ContDiff ℝ ⊤ v) (hfu : Agree f u) (hgv : Agree g v) :
    Agree (f+g) (u+v) := by
  intro j hj
  rw [iteratedDeriv_add (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt,
    iteratedDeriv_add (hu.of_le (by simp)).contDiffAt (hv.of_le (by simp)).contDiffAt,
    hfu j hj, hgv j hj]

private theorem agree_mul {f g u v : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (hu : ContDiff ℝ ⊤ u) (hv : ContDiff ℝ ⊤ v) (hfu : Agree f u) (hgv : Agree g v) :
    Agree (f*g) (u*v) := by
  intro j hj
  rw [iteratedDeriv_mul (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt,
    iteratedDeriv_mul (hu.of_le (by simp)).contDiffAt (hv.of_le (by simp)).contDiffAt]
  apply sum_congr rfl
  intro i hi
  rw [hfu i (by have := mem_range.mp hi; omega), hgv (j-i) (by omega)]

private theorem agree_eval {n : ℕ} {u v : Fin n → ℝ → ℝ} (hu : ∀ i, ContDiff ℝ ⊤ (u i))
    (hv : ∀ i, ContDiff ℝ ⊤ (v i)) (he : ∀ i, Agree (u i) (v i)) (p : MvPolynomial (Fin n) ℝ) :
    Agree (fun t ↦ eval (fun i ↦ u i t) p) (fun t ↦ eval (fun i ↦ v i t) p) := by
  have smooth (p : MvPolynomial (Fin n) ℝ) (w : Fin n → ℝ → ℝ)
      (hw : ∀ i, ContDiff ℝ ⊤ (w i)) : ContDiff ℝ ⊤ (fun t ↦ eval (fun i ↦ w i t) p) := by
    simp_rw [eval_eq']
    fun_prop (disch := assumption)
  induction p using MvPolynomial.induction_on with
  | C c => simp [Agree]
  | add p q hp hq =>
    simpa only [map_add, Pi.add_def] using agree_add (smooth p u hu) (smooth q u hu)
      (smooth p v hv) (smooth q v hv) hp hq
  | mul_X p i hp =>
    simpa only [map_mul, eval_X, Pi.mul_def] using agree_mul (smooth p u hu) (hu i) (smooth p v hv)
      (hv i) hp (he i)

private theorem agree_circle_coordinate (a b : ℝ) :
    Agree (fun t ↦ a*Real.cos t + b*Real.sin t) (fun t ↦ a*(1-t^2/2)+b*t) := by
  have hc : Agree Real.cos (fun t ↦ 1-t^2/2) := by
    intro j hj
    have d : deriv (fun t : ℝ ↦ 1-t^2/2) = fun t ↦ -t := by
      funext t
      simpa using (by
        convert (hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).pow 2).div_const 2) using 1
        <;> simp <;> ring : HasDerivAt (fun t : ℝ ↦ 1-t^2/2) (-t) t).deriv
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      simp [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin, d]
  have hs : Agree Real.sin id := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      simp [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin]
  exact agree_add (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (agree_mul contDiff_const Real.contDiff_cos contDiff_const (by fun_prop) (fun _ _ ↦ rfl) hc)
    (agree_mul contDiff_const Real.contDiff_sin contDiff_const contDiff_id (fun _ _ ↦ rfl) hs)

/-- Substitute the second-order parametrization before retaining the quadratic part. -/
def tangentQuadratic {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a : Fin n → ℝ)
    (b : Fin n → MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  quadraticPart (eval₂ C (fun i ↦ C (a i) * (1 - C (1/2) * SphereBallTransfers.sphereQuadratic 3)
    + b i) p)

theorem tangentQuadratic_degree {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a : Fin n → ℝ)
    (b : Fin n → MvPolynomial (Fin 3) ℝ) : (tangentQuadratic p a b).totalDegree ≤ 2 :=
  quadraticPart_degree _

theorem eval_tangentQuadratic {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a : Fin n → ℝ)
    (b : Fin n → MvPolynomial (Fin 3) ℝ) (hb : ∀ i, (b i).IsHomogeneous 1)
    (x : Fin 3 → ℝ) (hx : ∑ i, x i ^ 2 = 1) (t : ℝ) :
    let f := fun u ↦ eval (fun i ↦ a i * Real.cos u + eval x (b i) * Real.sin u) p
    eval (fun i ↦ t*x i) (tangentQuadratic p a b) =
      f 0 + t*deriv f 0 + t^2/2 * iteratedDeriv 2 f 0 := by
  intro f
  let g := fun u : ℝ ↦ eval (fun i ↦ a i * (1-u^2/2) + eval x (b i)*u) p
  have hag : Agree f g := agree_eval (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)
    (fun i ↦ agree_circle_coordinate (a i) (eval x (b i))) p
  unfold tangentQuadratic
  rw [eval_quadraticPart_line]
  have hz (u : ℝ) : eval (fun i ↦ u*x i) (SphereBallTransfers.sphereQuadratic 3) = u^2 := by
    simp [SphereBallTransfers.sphereQuadratic, mul_pow, ← Finset.mul_sum, hx]
  have hline : (fun u : ℝ ↦ eval (fun i ↦ u*x i) (eval₂ C
      (fun i ↦ C (a i) * (1-C (1/2)*SphereBallTransfers.sphereQuadratic 3) + b i) p)) = g := by
    funext u
    rw [← eval_assoc]
    apply congrArg (fun z ↦ eval z p)
    funext i
    simp [Function.comp_def, hz, Kostlan.eval_scaled_argument (hb i), g]
    ring
  change _ = _
  rw [hline]
  have h0 := hag 0 (by decide)
  have h1 := hag 1 (by decide)
  have h2 := hag 2 (by decide)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
  rw [h0, h1, h2]

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
