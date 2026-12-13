import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellRejectedChord

/-! # The constant angular slot at a rejected real line-pair subtraction -/

noncomputable section
open Set Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_rejected_chord_constant {f F : ℂ → ℝ} {D : Set ℂ} {v c k : ℂ}
    {a t R η W : ℝ} (ht : 0≤t) (hR : 0≤R) (hc : ‖c‖≤W) (hk : ‖k‖≤W)
    (hpos : 0≤F 1)
    (hin : ∀ z ∈ D, ‖z-v‖≤R → F (z-v)≤‖z-v‖^2*(f z-f v))
    (hout : ∀ z ∈ D, R≤‖z-v‖ → t*‖z-v‖^4≤f z-f v)
    (hreal : ∀ z, |F z-ellipticHomogeneousChordModel a c k z|≤η*‖z‖^4)
    (hfail : ¬∃ n m : ℂ, ‖n‖=1 ∧ ‖m‖=1 ∧ ∀ z ∈ D,
      t*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2≤f z-f v) :
    |a|≤2*W+η+t*R^2 := by
  have H (d : ℂ) (j : ℕ) (z : ℂ) : |(d*z^j).re|≤‖d‖*‖z‖^j :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_pow])
  have he (z : ℂ) : |F z-a*‖z‖^4| ≤ (2*W+η)*‖z‖^4 := by
    calc _ ≤ |F z-ellipticHomogeneousChordModel a c k z|+
          |ellipticHomogeneousChordModel a c k z-a*‖z‖^4| := abs_sub_le .. 
         _ ≤ η*‖z‖^4+(|(c*z^2).re| * ‖z‖^2+|(k*z^4).re|) := by
           apply add_le_add (hreal z)
           rw [show ellipticHomogeneousChordModel a c k z-a*‖z‖^4=(c*z^2).re*‖z‖^2+(k*z^4).re by
             dsimp [ellipticHomogeneousChordModel]; ring]
           calc _ ≤ |(c*z^2).re*‖z‖^2| + |(k*z^4).re| := abs_add_le ..
                _ = _ := by rw [abs_mul,abs_of_nonneg (sq_nonneg ‖z‖)]
         _ ≤ η*‖z‖^4+((W*‖z‖^2)*‖z‖^2+W*‖z‖^4) := by
           exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right ((H c 2 z).trans
             (mul_le_mul_of_nonneg_right hc (sq_nonneg _))) (sq_nonneg _))
             ((H k 4 z).trans (mul_le_mul_of_nonneg_right hk (pow_nonneg (norm_nonneg _) 4))))
         _ = _ := by ring
  apply abs_le.mpr
  constructor
  · have hh := (abs_le.mp (he 1)).2
    simp only [norm_one,one_pow,mul_one] at hh
    linarith only [hh,hpos,mul_nonneg ht (sq_nonneg R)]
  · by_contra! h
    have Hpair (z : ℂ) : t*R^2*(conj (1:ℂ)*z).re^2*(conj (1:ℂ)*z).re^2 ≤ F z := by
      have hh := (abs_le.mp (he z)).1
      have hz := mul_le_mul_of_nonneg_right h.le (pow_nonneg (norm_nonneg z) 4)
      have hr : z.re^4≤‖z‖^4 := by
        have h₄ : |z.re|^4=z.re^4 := by rw [←abs_pow,abs_of_nonneg (by positivity)]
        rw [←h₄]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 4
      simp only [map_one,one_mul]
      nlinarith only [hh,hz,mul_le_mul_of_nonneg_left hr (mul_nonneg ht (sq_nonneg R))]
    exact hfail ⟨1,1,norm_one,norm_one,elliptic_chord_pair_subtract ht hR norm_one norm_one le_rfl Hpair hin hout⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
