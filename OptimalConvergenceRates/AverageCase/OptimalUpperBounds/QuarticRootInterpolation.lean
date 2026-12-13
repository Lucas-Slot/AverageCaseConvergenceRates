import Mathlib.LinearAlgebra.Lagrange
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryTaylorRows

/-! Quantitative interpolation for the inverse of the two gradients of a
binary quartic. Evaluating at the four simple roots costs the square
of the reciprocal derivative at each individual root. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def quarticRootCost (z : Fin 4 → ℂ) : ℝ :=
  ∑ i, ‖(Lagrange.nodal univ z).derivative.eval (z i)‖⁻¹^2

theorem quarticRootCost_nonneg (z : Fin 4 → ℂ) : 0 ≤ quarticRootCost z := by
  dsimp [quarticRootCost]; positivity

theorem nodal_erase_bound (z : Fin 4 → ℂ) {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hz : ∀ i, ‖z i‖ ≤ R) (w : ℂ) (hw : ‖w‖ ≤ S) (i : Fin 4) :
    ‖(Lagrange.nodal (univ.erase i) z).eval w‖ ≤ (S+R)^3 := by
  rw [Lagrange.eval_nodal,norm_prod]
  calc _ ≤ ∏ _j ∈ univ.erase i, (S+R) := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
           (fun j _ ↦ (norm_sub_le ..).trans (add_le_add hw (hz j)))
       _ = _ := by simp

theorem quartic_root_interpolation (z : Fin 4 → ℂ) (hinj : Function.Injective z)
    {R S V : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hV : 0 ≤ V) (hz : ∀ i, ‖z i‖ ≤ R)
    (v : ℂ[X]) (hdeg : v.natDegree ≤ 3) (p : Fin 4 → ℂ) (hp : ∀ i, ‖p i‖ ≤ V)
    (hval : ∀ i, (Lagrange.nodal univ z).derivative.eval (z i)*v.eval (z i) = p i)
    (w : ℂ) (hw : ‖w‖ ≤ S) :
    ‖v.eval w‖ ≤ V*(S+R)^3*quarticRootCost z := by
  let q := Lagrange.nodal univ z
  let d (i : Fin 4) := q.derivative.eval (z i)
  have he (i : Fin 4) : Lagrange.nodalWeight univ z i = (d i)⁻¹ :=
    Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ i)
  have hne (i : Fin 4) : d i ≠ 0 := by
    have H := Lagrange.nodalWeight_ne_zero hinj.injOn (mem_univ i)
    intro h
    apply H
    rw [he,h,inv_zero]
  have hd : v.degree < (univ : Finset (Fin 4)).card := by
    apply v.degree_le_natDegree.trans_lt
    norm_cast; simpa using Nat.lt_succ_of_le hdeg
  have hpoly := Lagrange.eq_interpolate hinj.injOn hd
  rw [hpoly,Lagrange.interpolate_apply,eval_finsetSum]
  apply (norm_sum_le ..).trans
  simp only [quarticRootCost,mul_sum]
  apply sum_le_sum
  intro i _
  have hb : (Lagrange.basis univ z i).eval w =
      (d i)⁻¹*(Lagrange.nodal (univ.erase i) z).eval w := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ i),← Lagrange.nodal_erase_eq_nodal_div (mem_univ i),
      eval_mul,eval_C,he]
  have hv : v.eval (z i) = p i*(d i)⁻¹ := by rw [← hval i]; change _ = (d i*_)*(d i)⁻¹; field_simp [hne i]
  rw [eval_mul,eval_C,hv,hb,norm_mul,norm_mul,norm_mul,norm_inv]
  calc _ = (‖p i‖*‖(Lagrange.nodal (univ.erase i) z).eval w‖)*(‖d i‖⁻¹^2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (hp i) (nodal_erase_bound z hR hS hz w hw i)
         (norm_nonneg _) hV) (sq_nonneg _)

theorem quartic_outer_circle (z : Fin 4 → ℂ) {R : ℝ} (hR : 0 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R)
    (w : ℂ) (hw : ‖w‖ = R+1) :
    1 ≤ ‖(Lagrange.nodal univ z).eval w‖ ∧
      ‖(Lagrange.nodal univ z).derivative.eval w‖ ≤ 4*((R+1)+R)^3 := by
  constructor
  · rw [Lagrange.eval_nodal,norm_prod]
    apply one_le_prod₀
    intro i _
    linarith [norm_sub_norm_le w (z i),hz i]
  · rw [Lagrange.derivative_nodal,eval_finsetSum]
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _i : Fin 4, ((R+1)+R)^3 := sum_le_sum fun i _ ↦ nodal_erase_bound z hR (by positivity) hz w hw.le i
         _ = _ := by simp

theorem outer_circle_coefficients (p : ℂ[X]) {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hp : ∀ z : ℂ, ‖z‖=R → ‖p.eval z‖ ≤ M) (i : ℕ) : ‖p.coeff i‖ ≤ M := by
  let q := p.comp (C (R:ℂ)*X)
  have hR' : 0 ≤ R := zero_le_one.trans hR
  have h := circle_coefficient_bound q hM (fun w hw ↦ by
    rw [show q.eval w=p.eval ((R:ℂ)*w) by simp [q]]
    apply hp; simp [norm_mul,hw,Real.norm_of_nonneg hR']) i
  simp only [q,comp_C_mul_X_coeff,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR'] at h
  exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR)).trans (by simpa [mul_comm] using h)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
