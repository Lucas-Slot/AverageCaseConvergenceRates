import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Division of homogeneous binary quintics by the two partial derivatives of
a squarefree binary quartic. In the affine chart the second partial is
`4 q - X q'` by Euler's identity. -/

noncomputable section

open Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseQuarticDerivative (q : ℝ[X]) := C 4 * q - X * q.derivative

theorem transverseQuarticDerivative_degree {q : ℝ[X]} (hq : q.natDegree ≤ 4) :
    (transverseQuarticDerivative q).natDegree ≤ 3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  obtain _ | k := k
  · omega
  rw [transverseQuarticDerivative,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_derivative]
  by_cases h : k = 3
  · subst k; norm_num; ring
  · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < k+1 by omega)]
    ring

theorem quartic_partials_coprime {q : ℝ[X]} (hs : Squarefree q) :
    IsCoprime q.derivative (transverseQuarticDerivative q) := by
  obtain ⟨u,v,huv⟩ := (PerfectField.separable_iff_squarefree.mpr hs : q.Separable)
  let w := C (4⁻¹:ℝ)*u
  have hw : w*C 4 = u := by
    calc _ = (C (4⁻¹:ℝ)*C 4)*u := by dsimp [w]; ring
         _ = _ := by rw [← map_mul]; norm_num
  refine ⟨v+w*X,w,?_⟩
  calc _ = (w*C 4)*q+v*q.derivative := by dsimp [transverseQuarticDerivative]; ring
       _ = 1 := by rw [hw]; exact huv

/-- A single linear inverse works for all six target monomials at once.
The source is two polynomials of degree at most two and the target has
degree at most five. This is the degree-five inverse in the deformation. -/
theorem squarefree_quintic_division (q : ℝ[X]) (hq : q.natDegree = 4) (hs : Squarefree q) :
    ∃ J : degreeLT ℝ 6 →ₗ[ℝ] (degreeLT ℝ 3 × degreeLT ℝ 3), ∀ p,
      q.derivative * (J p).2.val + transverseQuarticDerivative q * (J p).1.val = p.val := by
  have ha : q.derivative.natDegree = 3 := by rw [natDegree_derivative,hq]
  have hb := transverseQuarticDerivative_degree hq.le
  let D := sylvesterMap q.derivative (transverseQuarticDerivative q) ha.le hb
  have hinj : Function.Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    rintro ⟨u,v⟩ h
    have hh := congrArg Subtype.val h
    change q.derivative*v.val + transverseQuarticDerivative q*u.val = 0 at hh
    have hdvd : q.derivative ∣ transverseQuarticDerivative q * u.val := by
      refine ⟨-v.val,?_⟩
      linear_combination hh
    have hu : u.val = 0 := by
      by_contra hn
      have hdeg := natDegree_le_of_dvd ((quartic_partials_coprime hs).dvd_of_dvd_mul_left hdvd) hn
      have hu' := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp u.property)
      omega
    have hv : v.val = 0 := by
      rw [hu,mul_zero,add_zero] at hh
      apply (mul_eq_zero.mp hh).resolve_left
      intro hn
      simp [hn] at ha
    exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)
  have he := (degreeLT.addLinearEquiv ℝ 3 3).symm.finrank_eq
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj
  let e := LinearEquiv.ofBijective D ⟨hinj,hsurj⟩
  exact ⟨e.symm.toLinearMap,fun p ↦ congrArg Subtype.val (e.apply_symm_apply p)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
