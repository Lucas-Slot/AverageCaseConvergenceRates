import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.IntervalSubstitution
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Complex growth from a real interval for vectors of polynomials. -/

noncomputable section

open Finset Polynomial Metric Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def intervalTransform (p : ℂ[X]) (d : ℕ) :=
  C ((2:ℂ)⁻¹ ^ d) * homogeneousSubst d p (1+X^2) (C 2*X)

private theorem intervalTransform_eval {p : ℂ[X]} {d : ℕ} (hp : p.natDegree ≤ d)
    {w : ℂ} (hw : w ≠ 0) : (intervalTransform p d).eval w =
      w^d * p.eval ((w+w⁻¹)/2) := by
  rw [intervalTransform, eval_mul, eval_C, eval_homogeneousSubst _ _ _ hp]
  · simp only [eval_add,eval_one,eval_pow,eval_X,eval_mul,eval_C]
    rw [show (1+w^2)/(2*w)=(w+w⁻¹)/2 by field_simp; ring]
    rw [mul_pow, inv_pow]
    field_simp
  · simp [hw]

private theorem disk_joukowski (z : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ w+w⁻¹=2*z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-1) (show 0 < 2 by decide)
  have he : (z+s)*(z-s)=1 := by linear_combination -hs
  have ha : z+s ≠ 0 := left_ne_zero_of_mul_eq_one he
  have hb : z-s ≠ 0 := right_ne_zero_of_mul_eq_one he
  have hnorm := congrArg norm he
  rw [norm_mul, norm_one] at hnorm
  by_cases h : ‖z+s‖ ≤ 1
  · refine ⟨_,ha,h,?_⟩
    rw [show (z+s)⁻¹=z-s by exact inv_eq_of_mul_eq_one_right he]; ring
  · refine ⟨_,hb,?_,?_⟩
    · nlinarith [norm_nonneg (z-s)]
    · rw [show (z-s)⁻¹=z+s by exact inv_eq_of_mul_eq_one_left he]; ring

def evalRowVector {ι : Type*} [Fintype ι] (p : ι → ℂ[X]) (z : ℂ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ (p i).eval z

private theorem disk_growth {ι : Type*} [Fintype ι] {p : ι → ℂ[X]} {d : ℕ} {M : ℝ}
    (hd : ∀ i, (p i).natDegree ≤ d)
    (hM : ∀ x : ℝ, |x| ≤ 1 → ‖evalRowVector p x‖ ≤ M)
    {w : ℂ} (hw : w ≠ 0) (hw₁ : ‖w‖ ≤ 1) :
    ‖evalRowVector p ((w+w⁻¹)/2)‖ ≤ M*(‖w‖⁻¹)^d := by
  let T (i : ι) := intervalTransform (p i) d
  have H (v : ℂ) (hv : v ≠ 0) : evalRowVector T v = v^d • evalRowVector p ((v+v⁻¹)/2) := by
    ext i
    exact intervalTransform_eval (hd i) hv
  have hf : Differentiable ℂ (evalRowVector T) := by
    apply (differentiable_piLp 2).mpr
    exact fun i ↦ (T i).differentiable
  have hbd (v : ℂ) (hv : v ∈ frontier (ball (0:ℂ) 1)) : ‖evalRowVector T v‖ ≤ M := by
    have hv₁ : ‖v‖ = 1 := by simpa [frontier_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0), mem_sphere, dist_zero_right] using hv
    have hv₀ : v ≠ 0 := by intro h; simp [h] at hv₁
    have he : (v+v⁻¹)/2 = (v.re:ℂ) := by rw [Complex.inv_eq_conj hv₁, Complex.add_conj]; push_cast; ring
    rw [H v hv₀, norm_smul, norm_pow, hv₁, one_pow, one_mul, he]
    exact hM _ ((Complex.abs_re_le_norm v).trans_eq hv₁)
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf.diffContOnCl hbd
    (z := w) (by simpa [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0), mem_closedBall, dist_zero_right] using hw₁)
  rw [H w hw, norm_smul, norm_pow] at h
  have hp : 0 < ‖w‖ ^ d := pow_pos (norm_pos_iff.mpr hw) _
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ hp).mpr (by rwa [mul_comm])

/-- Bernstein–Walsh growth on any fixed complex disk, uniformly in the vector dimension. -/
theorem interval_complex_growth {ι : Type*} [Fintype ι] {p : ι → ℂ[X]} {d : ℕ} {M : ℝ}
    (hd : ∀ i, (p i).natDegree ≤ d) (hM : ∀ x : ℝ, |x| ≤ 1 → ‖evalRowVector p x‖ ≤ M)
    (z : ℂ) : ‖evalRowVector p z‖ ≤ M*(1+2*‖z‖)^d := by
  obtain ⟨w, hw, hw₁, he⟩ := disk_joukowski z
  have hz : (w+w⁻¹)/2=z := by rw [he]; ring
  have h := disk_growth hd hM hw hw₁
  rw [hz] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (hM 0 (by norm_num)))
  apply pow_le_pow_left₀ (by positivity)
  have hh : w⁻¹=2*z-w := by linear_combination he
  calc ‖w‖⁻¹ = ‖w⁻¹‖ := (norm_inv _).symm
       _ ≤ ‖2*z‖+‖w‖ := hh ▸ norm_sub_le _ _
       _ ≤ _ := by rw [norm_mul]; norm_num; linarith

private theorem inverse_radius_in_strip {z w : ℂ} (hw : w ≠ 0) (hw₁ : ‖w‖ ≤ 1)
    (he : w+w⁻¹=2*z) (hx : |z.re| ≤ 1/2) : ‖w‖⁻¹ ≤ 1+4*|z.im| := by
  let r := ‖w‖
  let u := w/(r:ℂ)
  have hr : 0 < r := norm_pos_iff.mpr hw
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hu : ‖u‖=1 := by simp [u, norm_div, Real.norm_of_nonneg hr.le, r, hw]
  have hw' : w = (r:ℂ)*u := by dsimp [u]; field_simp
  have H : (r:ℂ)*u+(r⁻¹:ℝ)*(starRingEnd ℂ u)=2*z := by
    conv_rhs => rw [← he, hw']
    rw [mul_inv_rev, Complex.inv_eq_conj hu, Complex.ofReal_inv, mul_comm (starRingEnd ℂ u)]
  have hre : (r+r⁻¹)*u.re=2*z.re := by
    have hh := congrArg Complex.re H
    simp at hh
    linarith
  have him : (r-r⁻¹)*u.im=2*z.im := by
    have hh := congrArg Complex.im H
    simp at hh
    linarith
  have hsum : 2 ≤ r+r⁻¹ := by
    apply (mul_le_mul_iff_left₀ hr).mp
    rw [add_mul,inv_mul_cancel₀ hr.ne']
    nlinarith [sq_nonneg (r-1)]
  have hdiff : 0 ≤ r⁻¹-r := by change r ≤ 1 at hw₁; linarith
  have habs : (r+r⁻¹)*|u.re|=2*|z.re| := by
    simpa [abs_mul, abs_of_nonneg (by linarith : 0 ≤ r+r⁻¹)] using congrArg abs hre
  have habsi : (r⁻¹-r)*|u.im|=2*|z.im| := by
    simpa [abs_mul, abs_of_nonpos (by linarith : r-r⁻¹ ≤ 0), neg_sub] using congrArg abs him
  have hu₁ : |u.re| ≤ 1/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hsum) (abs_nonneg u.re)]
  have hu₂ : 1/2 ≤ |u.im| := by
    have hh := Complex.sq_norm_sub_sq_re u
    rw [hu, ← sq_abs u.re, ← sq_abs u.im] at hh
    nlinarith [abs_nonneg u.im, abs_nonneg u.re,
      mul_nonneg (sub_nonneg.mpr hu₁) (by linarith [abs_nonneg u.re] : 0 ≤ 1/2+|u.re|)]
  change r⁻¹ ≤ _
  change r ≤ 1 at hw₁
  nlinarith [mul_nonneg hdiff (sub_nonneg.mpr hu₂)]

/-- On the width-`1/(d+1)` tube above the middle half of the interval the vector
bound costs only an absolute constant, independently of its degree and row count. -/
theorem interval_tube_growth {ι : Type*} [Fintype ι] {p : ι → ℂ[X]} {d : ℕ} {M : ℝ}
    (hd : ∀ i, (p i).natDegree ≤ d) (hM : ∀ x : ℝ, |x| ≤ 1 → ‖evalRowVector p x‖ ≤ M)
    {z : ℂ} (hx : |z.re| ≤ 1/2) (hy : |z.im| ≤ 1/((d:ℝ)+1)) :
    ‖evalRowVector p z‖ ≤ M*Real.exp 4 := by
  obtain ⟨w, hw, hw₁, he⟩ := disk_joukowski z
  have hz : (w+w⁻¹)/2=z := by rw [he]; ring
  have h := disk_growth hd hM hw hw₁
  rw [hz] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (hM 0 (by norm_num)))
  have ht := inverse_radius_in_strip hw hw₁ he hx
  calc (‖w‖⁻¹)^d ≤ (Real.exp (4*|z.im|))^d := by
         apply pow_le_pow_left₀ (by positivity)
         linarith [Real.add_one_le_exp (4*|z.im|)]
       _ ≤ Real.exp 4 := by
         rw [← Real.exp_nat_mul, Real.exp_le_exp]
         have hh := (le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)).mp hy
         nlinarith [abs_nonneg z.im]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
