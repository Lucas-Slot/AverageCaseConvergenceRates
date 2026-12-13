import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLaurentPolynomial

/-! # Uniform size of the signed polynomial error on the complex angular annulus -/

noncomputable section
open Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_laurent_chord_bound (c T k v w q : ℂ) {τ R : ℝ} (hτ : 0 ≤ τ)
    (hc : ‖c‖≤τ) (hT : ‖T‖≤τ) (hk : ‖k‖≤τ) (hv : ‖v‖≤R)
    (hw : ‖w‖≤64) (hi : ‖w⁻¹‖≤64) :
    ‖ellipticLaurentChordError c T k v w q‖ ≤ 10^12*τ*(‖q‖+(R+‖q‖)^2) := by
  let L := R+‖q‖
  let s := ellipticLaurentShift v w+q
  have hL : 0 ≤ L := add_nonneg ((norm_nonneg v).trans hv) (norm_nonneg q)
  have hvL : ‖v‖ ≤ L := hv.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hs : ‖s‖≤129*L := by
    have H := norm_add_le (v*w⁻¹) (conj v*w)
    simp only [norm_mul,Complex.norm_conj] at H
    have H₁ := mul_le_mul_of_nonneg_left hw (norm_nonneg v)
    have H₂ := mul_le_mul_of_nonneg_left hi (norm_nonneg v)
    apply (norm_add_le ..).trans
    simp only [ellipticLaurentShift,norm_neg]
    dsimp only [L]
    linarith only [H,H₁,H₂,hv,norm_nonneg q,norm_nonneg v]
  have H (d : ℂ) (n : ℕ) := elliptic_laurent_term_bound d n hw hi
  have h₁ := (H c 3).trans (mul_le_mul_of_nonneg_right hc (by norm_num))
  have h₂ := (H T 1).trans (mul_le_mul_of_nonneg_right hT (by norm_num))
  have h₃ : ‖ellipticLaurentTerm (k*v^2) 2 w‖ ≤ τ*L^2*64^2 := by
    apply (H _ _).trans
    rw [norm_mul,norm_pow]
    gcongr
  have h₄ : ‖ellipticLaurentTerm (k*v) 3 w‖ ≤ τ*L*64^3 := by
    apply (H _ _).trans
    rw [norm_mul]
    gcongr
  have h₅ := (H k 4).trans (mul_le_mul_of_nonneg_right hk (by norm_num))
  have hA := (norm_add_le (ellipticLaurentTerm c 3 w) (ellipticLaurentTerm T 1 w)).trans
    (add_le_add h₁ h₂)
  let A := q*(ellipticLaurentTerm c 3 w+ellipticLaurentTerm T 1 w)
  let B := 6*ellipticLaurentTerm (k*v^2) 2 w
  let C := 4*s*ellipticLaurentTerm (k*v) 3 w
  let D := s^2*ellipticLaurentTerm k 4 w
  have hn : ‖A+B+C+D‖ ≤ ‖A‖+‖B‖+‖C‖+‖D‖ := by
    calc _ ≤ ‖A+B+C‖+‖D‖ := norm_add_le .. 
         _ ≤ (‖A+B‖+‖C‖)+‖D‖ := by gcongr; exact norm_add_le ..
         _ ≤ _ := by gcongr; exact norm_add_le ..
  change ‖A+B+C+D‖ ≤ _
  apply hn.trans
  simp only [A,B,C,D,norm_mul,norm_pow,Complex.norm_ofNat]
  calc _ ≤ ‖q‖*(τ*64^3+τ*64^1)+6*(τ*L^2*64^2)+4*(129*L)*(τ*L*64^3)+
             (129*L)^2*(τ*64^4) := by gcongr
       _ ≤ 10^12*τ*(‖q‖+L^2) := by
         nlinarith only [mul_nonneg hτ (norm_nonneg q),mul_nonneg hτ (sq_nonneg L)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
