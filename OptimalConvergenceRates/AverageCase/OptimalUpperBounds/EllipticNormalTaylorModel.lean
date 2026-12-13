import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticNormalAngular
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredLinePairRows

/-! Identification of the normalized, measured Taylor series with the centered
elliptic polynomial on every real ray, including horizontal directions. -/

noncomputable section

open Set Metric Complex Polynomial Finset Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_homogeneous_direction (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (k : ℕ) (v : Fin 2 → ℝ) :
    directionalCoeff p (realSlice v) k =
      ∑ i ∈ range (k+1), (realBinaryRow p k).coeff i * (v 0)^i * (v 1)^(k-i) := by
  rw [directionalCoeff,binaryTensor_expansion,Complex.re_sum]
  simp only [realBinaryRow,binaryRow,finsetSum_coeff,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_eq_single (firstMultiplicity s)]
  · rw [coeff_monomial_same]
    simp only [realSlice,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    ring
  · intro j _ hj
    rw [coeff_monomial,if_neg (Ne.symm hj),zero_mul,zero_mul]
  · intro hh
    exact (hh (mem_range.mpr (Nat.lt_succ_of_le (firstMultiplicity_le s)))).elim

/-- Two real harmonic coordinates are stored as the coefficient of an ordinary
complex power in the centered polynomial. -/
def ellipticHarmonicCoefficient (a b : ℝ) : ℂ := ⟨a,-b⟩

private theorem low_rows_monomial {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} {w : Fin 12 → ℝ}
    (h₂ : realBinaryRow p 2=C (w 11)*(1+X^2)+circleHarmonic 2 (w 9) (w 10))
    (h₃ : realBinaryRow p 3=circleHarmonic 3 (w 5) (w 6))
    (h₄ : realBinaryRow p 4=C (w 0)*(1+X^2)^2+circleHarmonic 4 (w 3) (w 4)) :
    let l := realBinaryRow p 1
    l = monomial 1 (l.coeff 1)+monomial 0 (l.coeff 0) ∧
    realBinaryRow p 2 = monomial 2 (w 11+w 9)+monomial 1 (2*w 10)+monomial 0 (w 11-w 9) ∧
    realBinaryRow p 3 = monomial 3 (w 5)+monomial 2 (3*w 6)+monomial 1 (-3*w 5)+monomial 0 (-w 6) ∧
    realBinaryRow p 4 = monomial 4 (w 0+w 3)+monomial 3 (4*w 4)+monomial 2 (2*w 0-6*w 3)+
      monomial 1 (-4*w 4)+monomial 0 (w 0+w 3) := by
  intro l
  have hd : l.natDegree ≤ 1 := binaryRow_degree _
  refine ⟨?_,?_,?_,?_⟩
  · conv_lhs => rw [l.as_sum_range_C_mul_X_pow' (n:=2) (by omega)]
    simp [C_mul_X_pow_eq_monomial,sum_range_succ,add_comm]
  all_goals first | rw [h₂] | rw [h₃] | rw [h₄]
  all_goals apply Polynomial.funext; intro z; simp [circleHarmonic,circleHarmonicPair,eval_monomial]; ring

theorem elliptic_normal_harmonic_rows {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} {w : Fin 12 → ℝ}
    (h₂ : realBinaryRow p 2=C (w 11)*(1+X^2)+circleHarmonic 2 (w 9) (w 10))
    (h₃ : realBinaryRow p 3=circleHarmonic 3 (w 5) (w 6))
    (h₄ : realBinaryRow p 4=C (w 0)*(1+X^2)^2+circleHarmonic 4 (w 3) (w 4)) (z : ℂ) :
    let l := realBinaryRow p 1
    let row := directionalCoeff p (realSlice (ellipticPlanePoint z))
    row 1 = (ellipticHarmonicCoefficient (l.coeff 1) (l.coeff 0)*z).re ∧
    row 2 = w 11*normSq z+(ellipticHarmonicCoefficient (w 9) (w 10)*z^2).re ∧
    row 3 = (ellipticHarmonicCoefficient (w 5) (w 6)*z^3).re ∧
    row 4 = w 0*(normSq z)^2+(ellipticHarmonicCoefficient (w 3) (w 4)*z^4).re := by
  intro l row
  obtain ⟨hl,hq,hc,hk⟩ := low_rows_monomial h₂ h₃ h₄
  have rule (i : ℕ) := elliptic_homogeneous_direction p i (ellipticPlanePoint z)
  refine ⟨?_,?_,?_,?_⟩
  · rw [show row 1 = _ from rule 1,hl]
    norm_num [sum_range_succ,coeff_monomial,ellipticPlanePoint,ellipticHarmonicCoefficient,Complex.mul_re,l]
    <;> ring
  · rw [show row 2 = _ from rule 2,hq]
    norm_num [sum_range_succ,coeff_monomial,ellipticPlanePoint,ellipticHarmonicCoefficient,Complex.normSq_apply,
      pow_succ,Complex.mul_re,Complex.mul_im] <;> ring
  · rw [show row 3 = _ from rule 3,hc]
    norm_num [sum_range_succ,coeff_monomial,ellipticPlanePoint,ellipticHarmonicCoefficient,
      pow_succ,Complex.mul_re,Complex.mul_im] <;> ring
  · rw [show row 4 = _ from rule 4,hk]
    norm_num [sum_range_succ,coeff_monomial,ellipticPlanePoint,ellipticHarmonicCoefficient,Complex.normSq_apply,
      pow_succ,Complex.mul_re,Complex.mul_im] <;> ring

/-- Coefficients of the linear, traceless quadratic, cubic and quartic harmonics
after the radial quartic amplitude has been set to one. -/
def ellipticMeasuredHarmonics (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (w : Fin 12 → ℝ) :
    Fin 4 → ℂ := fun i ↦ (((w 0)⁻¹:ℝ):ℂ) * ![
      ellipticHarmonicCoefficient ((realBinaryRow p 1).coeff 1) ((realBinaryRow p 1).coeff 0),
      ellipticHarmonicCoefficient (w 9) (w 10), ellipticHarmonicCoefficient (w 5) (w 6),
      ellipticHarmonicCoefficient (w 3) (w 4)] i

def ellipticMeasuredRadialParameter (w : Fin 12 → ℝ) : ℝ := -((w 0)⁻¹*w 11)/2

theorem EllipticAngularParent.harmonic_bounds {f x w D τ A}
    (J : EllipticAngularParent f x w D τ A) (hγ : 1/8 ≤ w 0) (i : Fin 4) :
    ‖ellipticMeasuredHarmonics J.series w i‖ ≤ (16*D)*τ := by
  obtain ⟨hl,hh,hc,hk⟩ := J.angular
  have hq := (low_rows_monomial J.quadratic J.cubic J.quartic).2.1
  rw [hq] at hh
  norm_num [coeff_monomial] at hh
  have hq' : max |w 9| |w 10| ≤ D*τ := by
    convert max_le hh.1 hh.2 using 1 <;> congr 2 <;> ring
  have hγ₀ : 0 < w 0 := by linarith
  have hi : (w 0)⁻¹ ≤ 8 := by rw [inv_eq_one_div,div_le_iff₀ hγ₀]; linarith
  have hbound {a b : ℝ} (h : max |a| |b| ≤ D*τ) :
      ‖(((w 0)⁻¹:ℝ):ℂ)*ellipticHarmonicCoefficient a b‖ ≤ (16*D)*τ := by
    have H := Complex.norm_le_abs_re_add_abs_im (ellipticHarmonicCoefficient a b)
    simp only [ellipticHarmonicCoefficient,abs_neg] at H
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hγ₀.le)]
    exact (mul_le_mul hi (H.trans (by linarith only [(le_max_left ..).trans h,(le_max_right ..).trans h]
      : |a|+|b| ≤ 2*(D*τ))) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  fin_cases i
  · exact hbound hl
  · exact hbound hq'
  · exact hbound hc
  · exact hbound hk

theorem EllipticAngularParent.centered_model {f x w D τ A}
    (J : EllipticAngularParent f x w D τ A) (hγ : w 0 ≠ 0) (z : ℂ) :
    let a := ellipticMeasuredRadialParameter w
    let h := ellipticMeasuredHarmonics J.series w
    let q := (((w 0)⁻¹:ℝ):ℂ) • J.series
    (∑ j ∈ range 5, q j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      ((w 0)⁻¹*(J.parent.f 0).re-a^2)+ellipticCenteredPolynomial a (h 0) (h 1) (h 2) 0 (h 3) z := by
  intro a h q
  let v := realSlice (ellipticPlanePoint z)
  have hc : directionalCoeff J.series v 0=(J.parent.f 0).re := by
    simp only [directionalCoeff,J.expansion.coeff_zero]
  have H := elliptic_normal_harmonic_rows J.quadratic J.cubic J.quartic z
  have hreal (t : ℝ) (u v : ℂ) : ((t:ℂ)*u*v).re=t*(u*v).re := by
    rw [mul_assoc,Complex.mul_re]; simp
  rw [Complex.re_sum]
  change (∑ j ∈ range 5, directionalCoeff q v j)=_
  simp only [q,elliptic_scaled_direction,sum_range_succ,sum_range_zero,zero_add,hc]
  rw [show directionalCoeff J.series v 1=_ from H.1,show directionalCoeff J.series v 2=_ from H.2.1,
    show directionalCoeff J.series v 3=_ from H.2.2.1,show directionalCoeff J.series v 4=_ from H.2.2.2]
  rw [show h 2 = (((w 0)⁻¹:ℝ):ℂ)*ellipticHarmonicCoefficient (w 5) (w 6) from rfl,
    show h 3 = (((w 0)⁻¹:ℝ):ℂ)*ellipticHarmonicCoefficient (w 3) (w 4) from rfl]
  simp only [a,h,ellipticMeasuredHarmonics,ellipticMeasuredRadialParameter,ellipticCenteredPolynomial,
    cons_val_zero,cons_val_one,head_cons,cons_val_succ,Complex.add_re,zero_mul,Complex.zero_re,add_zero,hreal]
  field_simp [hγ]
  <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
