import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPhysicalTaylor

/-! A two-point positivity test for the unused transverse Hessian. On the
two real roots of z²-xz-t, the perturbed quartic reduces to an affine
function. The roots have opposite signs, so its constant term is
nonnegative. This works at every x in the inner interval. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_quadratic_floor {a b c L C ε t R : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) {x : ℝ} (hx : |x| ≤ R)
    (hn : ∀ z : ℝ, |z| ≤ R+1 → 0 ≤ z^2*(a*z^2+b*z+c+ε)+z*L+C) :
    0 ≤ t*(a*x^2+b*x+c+ε)+a*t^2+C := by
  let d := Real.sqrt (x^2+4*t)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hs : d^2=x^2+4*t := Real.sq_sqrt (by positivity)
  have hxd : |x| ≤ d := by
    apply (sq_le_sq₀ (abs_nonneg x) hd).mp
    rw [sq_abs,hs]; linarith only [ht]
  have hdx : d ≤ |x|+2 := by
    apply (sq_le_sq₀ hd (by positivity)).mp
    rw [hs]
    nlinarith only [sq_abs x,abs_nonneg x,ht₁]
  let u := (x+d)/2
  let v := (x-d)/2
  have hu : 0 ≤ u := by dsimp [u]; linarith only [neg_abs_le x,hxd]
  have hv : v ≤ 0 := by dsimp [v]; linarith only [le_abs_self x,hxd]
  have huR : |u| ≤ R+1 := by rw [abs_of_nonneg hu]; dsimp [u]; linarith only [le_abs_self x,hdx,hx]
  have hvR : |v| ≤ R+1 := by rw [abs_of_nonpos hv]; dsimp [v]; linarith only [neg_abs_le x,hdx,hx]
  have huq : u^2=x*u+t := by dsimp [u]; nlinarith only [hs]
  have hvq : v^2=x*v+t := by dsimp [v]; nlinarith only [hs]
  let k := t*(a*x^2+b*x+c+ε)+a*t^2+C
  let l := x*(a*x^2+b*x+c+ε)+t*(2*a*x+b)+L
  have H (z : ℝ) (hz : z^2=x*z+t) (hR : |z| ≤ R+1) : 0 ≤ k+z*l := by
    have he : z^2*(a*z^2+b*z+c+ε)+z*L+C=k+z*l := by
      dsimp only [k,l]
      linear_combination (a*z^2+(a*x+b)*z+(a*x^2+b*x+c+ε+a*t))*hz
    exact (hn z hR).trans_eq he
  change 0 ≤ k
  rcases le_total 0 l with hl|hl
  · linarith only [H v hvq hvR,mul_nonpos_of_nonpos_of_nonneg hv hl]
  · linarith only [H u huq huR,mul_nonpos_of_nonneg_of_nonpos hu hl]

theorem transverse_quadratic_floor_of_bounds {a b c L C D K t R : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (ha : a ≤ D) (hC : C ≤ K*t^2) {x : ℝ} (hx : |x| ≤ R)
    (hn : ∀ z : ℝ, |z| ≤ R+1 → 0 ≤ z^2*(a*z^2+b*z+c+D*t)+z*L+C) :
    -(2*D+K)*t ≤ a*x^2+b*x+c := by
  have h := transverse_quadratic_floor ht ht₁ hx hn
  apply le_of_mul_le_mul_left (a := t) _ ht
  nlinarith only [h,hC,mul_le_mul_of_nonneg_right ha (sq_nonneg t)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
