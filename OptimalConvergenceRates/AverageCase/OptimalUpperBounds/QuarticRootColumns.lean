import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRootInterpolation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticGradientColumns

/-! A bound for both quadratic preimages of every quintic monomial.
The dependence on clustered roots is the sum of inverse squared slopes. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem quartic_root_columns {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Fin 4 → ℂ), Function.Injective z → (∀ i, ‖z i‖ ≤ R) →
      let q := Lagrange.nodal univ z
      ∀ (i : Fin 6) (u v : ℂ[X]), u.natDegree ≤ 2 → v.natDegree ≤ 2 →
        q.derivative*u+(Polynomial.C 4*q-X*q.derivative)*v=X^i.val →
        ∀ j, ‖u.coeff j‖ ≤ C*(1+quarticRootCost z) ∧ ‖v.coeff j‖ ≤ C*(1+quarticRootCost z) := by
  let S := R+1
  let B := (S+R)^3
  let D := S^5
  let F := D+4*B*(D*B)
  let C₀ := D*B+(S+1)*F
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hS : 1 ≤ S := by dsimp [S]; linarith
  have hS' := zero_lt_one.trans_le hS
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := pow_pos hS' _
  have hF : 0 < F := by dsimp [F]; positivity
  have hC : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀,hC,?_⟩
  intro z hinj hz q i u v hu hv he j
  let t := u-X*v
  let K := quarticRootCost z
  have hK : 0 ≤ K := quarticRootCost_nonneg _
  have hKR : 0 ≤ 1+K := by positivity
  have ht : t.natDegree ≤ 3 := by
    apply (natDegree_sub_le ..).trans (max_le (by omega) _)
    apply (natDegree_mul_le ..).trans
    simp only [natDegree_X]
    omega
  have eqn (w : ℂ) : q.derivative.eval w*t.eval w+4*q.eval w*v.eval w=w^i.val := by
    have H := congrArg (Polynomial.eval w) he
    simp only [eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_pow] at H
    simp only [t,eval_sub,eval_mul,eval_X]
    linear_combination H
  have hpow (w : ℂ) (hw : ‖w‖ ≤ S) : ‖w^i.val‖ ≤ D := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hw _).trans (pow_le_pow_right₀ hS (by have := i.isLt; omega))
  have hroot (j : Fin 4) : q.derivative.eval (z j)*t.eval (z j)=(z j)^i.val := by
    simpa [q,Lagrange.eval_nodal_at_node (mem_univ j)] using eqn (z j)
  have hcirc (w : ℂ) (hw : ‖w‖ = S) :
      ‖u.eval w‖ ≤ C₀*(1+K) ∧ ‖v.eval w‖ ≤ C₀*(1+K) := by
    have hT := quartic_root_interpolation z hinj hr.le hS'.le hD.le hz t ht (fun j ↦ z j^i.val)
      (fun j ↦ hpow _ ((hz j).trans (by dsimp [S]; linarith))) hroot w hw.le
    change ‖t.eval w‖ ≤ D*B*K at hT
    obtain ⟨hq,hq'⟩ := quartic_outer_circle z hr.le hz w hw
    have hb (w' : ℂ) (hw' : 1 ≤ ‖w'‖) : ‖v.eval w‖ ≤ ‖4*w'*v.eval w‖ := by
      rw [norm_mul,norm_mul]
      apply le_mul_of_one_le_left (norm_nonneg _)
      norm_num
      linarith
    have hsolve : 4*q.eval w*v.eval w=w^i.val-q.derivative.eval w*t.eval w := by linear_combination eqn w
    have hv' : ‖v.eval w‖ ≤ F*(1+K) := by
      apply (hb _ hq).trans
      rw [hsolve]
      apply (norm_sub_le ..).trans
      rw [norm_mul]
      apply (add_le_add (hpow w hw.le) (mul_le_mul hq' hT (norm_nonneg _) (by positivity))).trans
      change D+(4*B)*(D*B*K) ≤ _
      dsimp [F]; nlinarith only [mul_nonneg hD.le hK,mul_pos hB (mul_pos hD hB)]
    have hu' : u.eval w = t.eval w+w*v.eval w := by simp [t]
    refine ⟨?_,hv'.trans (mul_le_mul_of_nonneg_right (by dsimp [C₀]; nlinarith [mul_pos hS' hF,mul_pos hD hB]) hKR)⟩
    rw [hu']
    apply (norm_add_le ..).trans
    rw [norm_mul,hw]
    apply (add_le_add hT (mul_le_mul_of_nonneg_left hv' hS'.le)).trans
    dsimp [C₀]
    nlinarith only [mul_pos hD hB,mul_pos hF (by positivity : 0 < 1+K)]
  exact ⟨outer_circle_coefficients u hS (mul_nonneg hC.le hKR) (fun w hw ↦ (hcirc w hw).1) j,
    outer_circle_coefficients v hS (mul_nonneg hC.le hKR) (fun w hw ↦ (hcirc w hw).2) j⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
