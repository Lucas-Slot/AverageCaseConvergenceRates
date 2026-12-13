import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLinePair

/-! # The complete signed quotient of the actual centered fourth-order model -/

noncomputable section
open Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticCenteredPolynomial (a : ℝ) (l H c T k z : ℂ) : ℝ :=
  (Complex.normSq z-a)^2+(l*z+H*z^2+c*z^3+k*z^4).re+(T*z).re*Complex.normSq z

def ellipticModelGradient (a : ℝ) (l H c T k v e : ℂ) : ℝ :=
  4*(Complex.normSq v-a)*(v*conj e).re+(l*e+2*H*v*e+3*c*v^2*e+4*k*v^3*e).re+
    (T*e).re*Complex.normSq v+2*(v*conj e).re*(T*v).re

def ellipticModelQuotient (a : ℝ) (H c T k v e : ℂ) (q : ℝ) : ℝ :=
  (q+2*(v*conj e).re)^2+2*(Complex.normSq v-a)+(H*e^2).re+3*(c*v*e^2).re+q*(c*e^3).re+
    (T*v).re+(2*(v*conj e).re+q)*(T*e).re+
    (6*(k*v^2*e^2).re+4*q*(k*v*e^3).re+q^2*(k*e^4).re)

/-- The signed quotient includes the tangent chord `q=0` without division. -/
theorem elliptic_centered_model_chord (a : ℝ) (l H c T k v e : ℂ) (he : ‖e‖=1) (q : ℝ) :
    ellipticCenteredPolynomial a l H c T k (v+(q:ℂ)*e) - ellipticCenteredPolynomial a l H c T k v =
      q*ellipticModelGradient a l H c T k v e+q^2*ellipticModelQuotient a H c T k v e q := by
  have he' : e.re*e.re+e.im*e.im=1 := by simpa [Complex.normSq_apply,he] using Complex.normSq_eq_norm_sq e
  have hn : Complex.normSq (v+(q:ℂ)*e) = Complex.normSq v+2*q*(v*conj e).re+q^2 := by
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    linear_combination q^2*he'
  have hL : (T*(v+(q:ℂ)*e)).re=(T*v).re+q*(T*e).re := by
    simp [Complex.mul_re,Complex.mul_im]; ring
  let P (z : ℂ) := l*z+H*z^2+c*z^3+k*z^4
  have hp : P (v+(q:ℂ)*e) = P v+(q:ℂ)*(l*e+2*H*v*e+3*c*v^2*e+4*k*v^3*e)+
      ((q^2:ℝ):ℂ)*(H*e^2+(3:ℂ)*(c*v*e^2)+(q:ℂ)*(c*e^3)+(6:ℂ)*(k*v^2*e^2)+
        ((4*q:ℝ):ℂ)*(k*v*e^3)+((q^2:ℝ):ℂ)*(k*e^4)) := by dsimp [P]; push_cast; ring
  have hr (r : ℝ) (z : ℂ) : ((r:ℂ)*z).re=r*z.re := by simp [Complex.mul_re]
  have Hre := congrArg Complex.re hp
  have h3 (z : ℂ) : ((3:ℂ)*z).re=3*z.re := by simp
  have h6 (z : ℂ) : ((6:ℂ)*z).re=6*z.re := by simp
  dsimp only [ellipticCenteredPolynomial,ellipticModelGradient,ellipticModelQuotient]
  rw [hn,hL]
  dsimp only [P] at Hre
  simp only [Complex.add_re,hr,h3,h6] at Hre ⊢
  linear_combination Hre

/-- At the unperturbed signed minimum the only angular errors in the quartic
Taylor polynomial come from the small fourth harmonic. -/
theorem elliptic_centered_model_chord_error (a : ℝ) (H c T k v e : ℂ) (he : ‖e‖=1) :
    let q := -2*(v*conj e).re
    |ellipticModelQuotient a H c T k v e q -
      (2*(Complex.normSq v-a)+(T*v).re+((H+2*c*v)*e^2-c*conj v*e^4).re)| ≤
      18*‖k‖*‖v‖^2 := by
  intro q
  have hc := elliptic_signed_chord_cubic c v e he
  have Hq := elliptic_chord_quartic_error k v e he
  dsimp only at Hq
  convert Hq using 2
  dsimp [ellipticModelQuotient,q]
  rw [show (H+2*c*v)*e^2 = H*e^2+(2*c*v)*e^2 by ring]
  simp only [Complex.sub_re,Complex.add_re] at hc ⊢
  linear_combination hc

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
