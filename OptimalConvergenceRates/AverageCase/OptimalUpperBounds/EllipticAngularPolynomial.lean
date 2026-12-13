import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HomogeneousWiener
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The angular derivative of a homogeneous binary polynomial in the
chart (Y=1). On the repeated complex direction (X=i) it detects
both independent real harmonic components. -/

noncomputable section

open Polynomial Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def circleEval : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom Complex.ofRealHom Complex.I

@[simp] theorem circleEval_X : circleEval X=I := Polynomial.eval₂_X ..
@[simp] theorem circleEval_C (x : ℝ) : circleEval (C x)=(x : ℂ) := Polynomial.eval₂_C ..

def ellipticAngularDerivative (j : ℕ) (g : ℝ[X]) :=
  C 2*((1+X^2)*g.derivative-C (j:ℝ)*X*g)

theorem circleEval_angular (j : ℕ) (g : ℝ[X]) :
    circleEval (ellipticAngularDerivative j g)= -2*(j:ℂ)*I*circleEval g := by
  simp [ellipticAngularDerivative,Complex.I_sq]
  <;> ring

def circleHarmonicPair : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1,0)
  | j+1 => let h := circleHarmonicPair j; (X*h.1-h.2,h.1+X*h.2)

theorem circleHarmonicPair_eval (j : ℕ) :
    circleEval (circleHarmonicPair (j+1)).1=I*(2*I)^j ∧
      circleEval (circleHarmonicPair (j+1)).2=(2*I)^j := by
  induction j with
  | zero => simp [circleHarmonicPair]
  | succ j ih =>
    simp only [circleHarmonicPair] at *
    simp only [map_sub,map_add,map_mul,circleEval_X] at *
    constructor
    · rw [ih.1,ih.2]
      rw [pow_succ]
      linear_combination -((2*I)^j)*(by exact Complex.I_sq : I^2 = -1)
    · rw [ih.1,ih.2,pow_succ]
      ring

def circleHarmonic (j : ℕ) (a b : ℝ) :=
  C a*(circleHarmonicPair j).1+C b*(circleHarmonicPair j).2

theorem circleHarmonic_norm (j : ℕ) (a b : ℝ) :
    ‖circleEval (circleHarmonic (j+1) a b)‖=2^j*‖(b : ℂ)+a*I‖ := by
  rw [circleHarmonic,map_add,map_mul,map_mul,circleEval_C,circleEval_C,
    (circleHarmonicPair_eval j).1,(circleHarmonicPair_eval j).2]
  rw [show (a:ℂ)*(I*(2*I)^j)+b*(2*I)^j=(2*I)^j*(b+a*I) by ring,norm_mul,norm_pow,norm_mul]
  simp

theorem elliptic_harmonic_detects (j : ℕ) (a b : ℝ) :
    max |a| |b| ≤ ‖circleEval (ellipticAngularDerivative (j+1) (circleHarmonic (j+1) a b))‖ := by
  let z : ℂ := (b:ℂ)+a*I
  have ha : |a| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  have hb : |b| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  rw [circleEval_angular,norm_mul,norm_mul,norm_mul,circleHarmonic_norm]
  simp only [norm_neg,Complex.norm_ofNat,Complex.norm_I,mul_one,Complex.norm_natCast,
    Nat.cast_add,Nat.cast_one]
  rw [show ‖(j:ℂ)+1‖=(j:ℝ)+1 by rw [←Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]]
  change max |a| |b| ≤ 2*((j:ℝ)+1)*(2^j*‖z‖)
  calc _ ≤ ‖z‖ := max_le ha hb
       _ ≤ 2^j*‖z‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
       _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) j])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
