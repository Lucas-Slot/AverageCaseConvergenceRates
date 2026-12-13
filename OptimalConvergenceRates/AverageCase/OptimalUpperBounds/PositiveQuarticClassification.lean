import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Squarefree.Basic

/-! A positive real quartic with a multiple complex root is a positive scalar times
the square of an irreducible real quadratic. -/

noncomputable section

open Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem positive_quartic_root_classification (q : ℝ[X]) (hd : q.natDegree = 4)
    (hp : ∀ x : ℝ, 0 < q.eval x) :
    Squarefree q ∨ ∃ (a : ℝ) (u : ℝ[X]), 0 < a ∧ u.Monic ∧ Irreducible u ∧
      u.natDegree = 2 ∧ q = C a * u^2 := by
  classical
  by_cases h : Squarefree q
  · exact Or.inl h
  right
  have hq : q ≠ 0 := by intro hz; simp [hz] at hd
  rw [squarefree_iff_no_irreducibles hq] at h
  push Not at h
  obtain ⟨p,hp',b,hb⟩ := h
  have hb₀ : b ≠ 0 := by rintro rfl; simp [hb] at hq
  have hdeg := congrArg natDegree hb
  rw [natDegree_mul (mul_ne_zero hp'.ne_zero hp'.ne_zero) hb₀,
    natDegree_mul hp'.ne_zero hp'.ne_zero,hd] at hdeg
  have hno (x : ℝ) : p.eval x ≠ 0 := by
    intro hx
    have H := hp x
    simp [hb,hx] at H
  have hlin : p.natDegree ≠ 1 := by
    intro hh
    obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hp'.ne_zero,hh]; rfl)
    exact hno x hx
  have hpd : p.natDegree = 2 := by have := hp'.natDegree_le_two; have := hp'.natDegree_pos; omega
  have hb' : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have he : q = C (b.coeff 0)*p^2 := by
    calc q = p*p*b := hb
         _ = p*p*C (b.coeff 0) := congrArg (p*p*·) hb'
         _ = _ := by ring
  have ha : 0 < b.coeff 0 := by
    have H := hp 0
    rw [he,eval_mul,eval_C,eval_pow] at H
    exact pos_of_mul_pos_left H (sq_nonneg _)
  let u := p * C p.leadingCoeff⁻¹
  have hl := leadingCoeff_ne_zero.mpr hp'.ne_zero
  have hu : u.Monic := by simp [u,Monic,leadingCoeff_mul,hl]
  have hi : Irreducible u := by
    exact (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hl)))).mpr hp'
  have hud : u.natDegree = 2 := by simpa [u,natDegree_mul_C (inv_ne_zero hl)] using hpd
  refine ⟨(b.coeff 0)*p.leadingCoeff^2,u,mul_pos ha (sq_pos_of_ne_zero hl),hu,hi,hud,?_⟩
  rw [he]
  calc C (b.coeff 0)*p^2 = C (b.coeff 0)*(p^2*(C p.leadingCoeff*C p.leadingCoeff⁻¹)^2) := by
         rw [← C_mul,mul_inv_cancel₀ hl,map_one,one_pow,mul_one]
       _ = _ := by dsimp [u]; simp only [map_mul,map_pow,mul_pow]; ring

/-- In the repeated-root case the two linear forms that put the quadratic in circle
coordinates are real and independent. -/
theorem positive_quartic_square_coordinates (q : ℝ[X]) (hd : q.natDegree = 4)
    (hp : ∀ x : ℝ, 0 < q.eval x) (h : ¬Squarefree q) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < c ∧ ∀ x : ℝ, q.eval x = a*((x+b)^2+c^2)^2 := by
  obtain ⟨a,p,ha,hm,_,hdp,he⟩ := (positive_quartic_root_classification q hd hp).resolve_left h
  have hc : p.coeff 2 = 1 := by simpa only [← hdp] using hm.coeff_natDegree
  have hpoly (x : ℝ) : p.eval x = x^2 + p.coeff 1*x + p.coeff 0 := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow,hdp]
    norm_num [Finset.sum_range_succ,hc] <;> ring
  let b := p.coeff 1/2
  let k := p.coeff 0-b^2
  have hv (x : ℝ) : p.eval x = (x+b)^2+k := by rw [hpoly]; dsimp [b,k]; ring
  have hnr (x : ℝ) : p.eval x ≠ 0 := by
    intro hz
    have H := hp x
    simp [he,hz] at H
  have hk : 0 < k := by
    by_contra! hneg
    let x := -b+Real.sqrt (-k)
    have hrs := Real.sq_sqrt (neg_nonneg.mpr hneg)
    apply hnr x
    rw [hv,show x+b = Real.sqrt (-k) by dsimp [x]; ring,hrs,neg_add_cancel]
  exact ⟨a,b,Real.sqrt k,ha,Real.sqrt_pos.mpr hk,fun x ↦ by
    rw [he,eval_mul,eval_C,eval_pow,hv,Real.sq_sqrt hk.le]⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
