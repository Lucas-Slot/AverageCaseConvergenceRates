import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLaurentTail

/-! # Exact signed-quotient identity for a true minimizer of a Taylor parent -/

noncomputable section
open Set Metric Complex Finset Filter
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticParentValue (P : TaylorParent 2) (z : ℂ) : ℝ :=
  (P.f (realSlice (ellipticPlanePoint z))).re

/-- At the true minimum, the first derivative of the complete Taylor remainder
cancels the polynomial gradient. The resulting signed identity includes zero. -/
theorem elliptic_centered_parent_stationarity (P : TaylorParent 2)
    (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (d a : ℝ) (l H c T k v w : ℂ) (hw : ‖w‖=1)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z)
    (hmin : IsLocalMin (fun q : ℝ ↦ ellipticParentValue P (v+(q:ℂ)*w)) 0)
    (hV : AnalyticAt ℂ (fun q : ℂ ↦ ellipticParentLaurentTail P p v (w,q)) 0) :
    (ellipticModelGradient a l H c T k v w+
      (axisSlope (ellipticQuarticRemainder P p ∘ ellipticLaurentPlane v) (w,0)).re=0) ∧
    ∀ q : ℝ, ellipticParentValue P (v+(q:ℂ)*w)-ellipticParentValue P v =
      q^2*(ellipticModelQuotient a H c T k v w q+(ellipticParentLaurentTail P p v (w,q)).re) := by
  let U := ellipticQuarticRemainder P p ∘ ellipticLaurentPlane v
  let L := ellipticModelGradient a l H c T k v w+(axisSlope U (w,0)).re
  let Q (q : ℝ) := ellipticModelQuotient a H c T k v w q+(ellipticParentLaurentTail P p v (w,q)).re
  have ht (q : ℝ) : (U (w,q)).re = ellipticParentValue P (v+(q:ℂ)*w)-
      (d+ellipticCenteredPolynomial a l H c T k (v+(q:ℂ)*w)) := by
    change (ellipticQuarticRemainder P p (ellipticLaurentPlane v (w,q))).re=_
    rw [elliptic_laurent_plane_real v w hw q]
    simp only [ellipticQuarticRemainder,Complex.sub_re,hjet,ellipticParentValue]
  have hid (q : ℝ) : ellipticParentValue P (v+(q:ℂ)*w)-ellipticParentValue P v = q*L+q^2*Q q := by
    have H₁ := axisSlope_mul U (w,(q:ℂ))
    have H₂ := axisSlope_mul (axisSlope U) (w,(q:ℂ))
    have HH : U (w,q)-U (w,0)-(q:ℂ)*axisSlope U (w,0)=((q^2:ℝ):ℂ)*ellipticParentLaurentTail P p v (w,q) := by
      change (q:ℂ)*axisSlope U (w,q)=U (w,q)-U (w,0) at H₁
      change (q:ℂ)*ellipticParentLaurentTail P p v (w,q)=axisSlope U (w,q)-axisSlope U (w,0) at H₂
      push_cast; linear_combination -H₁-(q:ℂ)*H₂
    have H₃ := congrArg Complex.re HH
    have hreal (r : ℝ) (z : ℂ) : ((r:ℂ)*z).re=r*z.re := by simp [Complex.mul_re]
    have hz := ht 0
    simp only [Complex.ofReal_zero,zero_mul,add_zero] at hz
    simp only [Complex.sub_re,hreal,ht q,hz] at H₃
    have H₄ := elliptic_centered_model_chord a l H c T k v w hw q
    dsimp only [L,Q]
    linear_combination H₃+H₄
  have hQ : DifferentiableAt ℝ Q 0 := by
    have hh : DifferentiableAt ℝ (fun r : ℝ ↦ ellipticModelQuotient a H c T k v w r) 0 := by
      unfold ellipticModelQuotient
      fun_prop
    exact hh.add hV.differentiableAt.hasDerivAt.real_of_complex.differentiableAt
  have hD := ((hasDerivAt_const (0:ℝ) (ellipticParentValue P v)).add ((hasDerivAt_id 0).mul_const L)).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul hQ.hasDerivAt)
  have he (q : ℝ) : ellipticParentValue P (v+(q:ℂ)*w) = ellipticParentValue P v+q*L+q^2*Q q := by
    linarith only [hid q]
  have hd : HasDerivAt (fun q : ℝ ↦ ellipticParentValue P (v+(q:ℂ)*w)) L 0 := by
    rw [funext he]
    convert hD using 1 <;> norm_num <;> rfl
  have hL : L=0 := hmin.hasDerivAt_eq_zero hd
  refine ⟨hL,?_⟩
  intro q
  simpa only [hL,mul_zero,zero_add] using hid q

theorem elliptic_centered_parent_chord (P : TaylorParent 2)
    (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (d a : ℝ) (l H c T k v w : ℂ) (hw : ‖w‖=1)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z)
    (hmin : IsLocalMin (fun q : ℝ ↦ ellipticParentValue P (v+(q:ℂ)*w)) 0)
    (hV : AnalyticAt ℂ (fun q : ℂ ↦ ellipticParentLaurentTail P p v (w,q)) 0) :
    ∀ q : ℝ, ellipticParentValue P (v+(q:ℂ)*w)-ellipticParentValue P v =
      q^2*(ellipticModelQuotient a H c T k v w q+(ellipticParentLaurentTail P p v (w,q)).re) :=
  (elliptic_centered_parent_stationarity P p d a l H c T k v w hw hjet hmin hV).2

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
