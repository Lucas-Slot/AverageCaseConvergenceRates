import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularDomain
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-! Clearing four negative Fourier indices gives a polynomial of degree at
most eight. A nonzero such polynomial admits a reciprocal pair of circles
on which its modulus is bounded away from zero. -/

noncomputable section

open Set Metric Complex Finset Polynomial
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticCentralPolynomial (a : Fin 9 → ℂ) : Polynomial ℂ :=
  ∑ j : Fin 9, Polynomial.monomial (j : ℕ) (a j)

theorem ellipticCentralPolynomial_eval (a : Fin 9 → ℂ) (z : ℂ) :
    (ellipticCentralPolynomial a).eval z = ∑ j : Fin 9, a j*z^(j : ℕ) := by
  simp [ellipticCentralPolynomial,Polynomial.eval_finset_sum]

theorem ellipticCentralPolynomial_ne_zero {a : Fin 9 → ℂ} (ha : a ≠ 0) : ellipticCentralPolynomial a ≠ 0 := by
  intro h
  apply ha
  ext j
  have he := congrArg (fun p : Polynomial ℂ ↦ p.coeff (j : ℕ)) h
  simpa [ellipticCentralPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Fin.val_inj] using he

theorem ellipticCentralPolynomial_norm {a : Fin 9 → ℂ} {z : ℂ} {L : ℝ} (hL : 1 ≤ L) (hz : ‖z‖ ≤ L) :
    ‖(ellipticCentralPolynomial a).eval z‖ ≤ 9 * L^8 * ‖a‖ := by
  rw [ellipticCentralPolynomial_eval]
  calc _ ≤ ∑ j : Fin 9, ‖a j*z^(j : ℕ)‖ := norm_sum_le _ _
       _ ≤ ∑ _j : Fin 9, ‖a‖*L^8 := Finset.sum_le_sum (fun j _ ↦ by
            rw [norm_mul,norm_pow]
            exact mul_le_mul (norm_le_pi_norm a j)
              ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ hL (by omega : (j : ℕ) ≤ 8)))
              (by positivity) (norm_nonneg _))
       _ = _ := by simp; ring

theorem ellipticCentralPolynomial_eval_sub (a b : Fin 9 → ℂ) (z : ℂ) :
    (ellipticCentralPolynomial (a-b)).eval z = (ellipticCentralPolynomial a).eval z -
      (ellipticCentralPolynomial b).eval z := by
  simp only [ellipticCentralPolynomial_eval,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem ellipticCentralPolynomial_avoiding_circles {a : Fin 9 → ℂ} (ha : a ≠ 0) :
    ∃ s ∈ Ioo (1/2 : ℝ) (3/4), ∃ δ > 0, ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = s⁻¹ →
      δ ≤ ‖(ellipticCentralPolynomial a).eval z‖ := by
  classical
  let P := ellipticCentralPolynomial a
  let Z := P.roots.toFinset
  let B := Z.image norm ∪ Z.image (fun z : ℂ ↦ ‖z‖⁻¹)
  obtain ⟨s,hs,hsB⟩ := (Set.Ioo_infinite (show (1/2 : ℝ) < 3/4 by norm_num)).exists_notMem_finset B
  have hs₀ : 0 < s := lt_trans (by norm_num) hs.1
  let S := sphere (0 : ℂ) s ∪ sphere 0 s⁻¹
  have hS : IsCompact S := (isCompact_sphere _ _).union (isCompact_sphere _ _)
  have heS : (s : ℂ) ∈ S := Or.inl (by simp [mem_sphere,Real.norm_of_nonneg hs₀.le])
  have hzS (z : ℂ) (hz : z ∈ S) : ‖z‖ = s ∨ ‖z‖ = s⁻¹ := by simpa [S,mem_sphere] using hz
  have hne (z : ℂ) (hz : z ∈ S) : P.eval z ≠ 0 := by
    intro h
    have hzZ : z ∈ Z := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (ellipticCentralPolynomial_ne_zero ha)).mpr h)
    apply hsB
    rcases hzS z hz with H|H
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,hzZ,H⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hzZ,by rw [H,inv_inv]⟩)
  obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn ⟨_,heS⟩ P.continuous.norm.continuousOn
  refine ⟨s,hs,‖P.eval z‖,norm_pos_iff.mpr (hne z hz),fun w hw ↦ hmin (by simpa [S,mem_sphere] using hw)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
