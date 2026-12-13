import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WellHermiteRows
import Mathlib.Algebra.Polynomial.Roots

/-! A fixed nonradial quartic supplies only finitely many candidate axes
to the center integral, even when the initial frame depends on the sample. -/

noncomputable section
open Set Finset Matrix Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def quarticAngularDerivative (q : Fin 5 → ℝ) (x y : ℝ) :=
  q 1*x^4 + (2*q 2-4*q 0)*x^3*y + 3*(q 3-q 1)*x^2*y^2 +
    (4*q 4-2*q 2)*x*y^3 - q 3*y^4

def quarticSlopePoly (q : Fin 5 → ℝ) : ℝ[X] :=
  C (q 1)+C (2*q 2-4*q 0)*X+C (3*(q 3-q 1))*X^2+
    C (4*q 4-2*q 2)*X^3-C (q 3)*X^4

theorem quarticSlopePoly_eval (q : Fin 5 → ℝ) (s : ℝ) :
    (quarticSlopePoly q).eval s = angularQuarticSlope q s := by
  simp [quarticSlopePoly, angularQuarticSlope]

theorem quarticAngularDerivative_chart (q : Fin 5 → ℝ) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    quarticAngularDerivative q x y = x^4*(quarticSlopePoly q).eval (y/x) := by
  rw [quarticSlopePoly_eval]
  dsimp only [quarticAngularDerivative, angularQuarticSlope]
  field_simp <;> ring

theorem quarticAngularDerivative_deriv (q : Fin 5 → ℝ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ binaryQuarticValue q (x-t*y) (y+t*x))
      (quarticAngularDerivative q x y) 0 := by
  have ha : HasDerivAt (fun t : ℝ ↦ x-t*y) (0-y) 0 :=
    (hasDerivAt_const _ _).sub (hasDerivAt_mul_const y)
  have hb : HasDerivAt (fun t : ℝ ↦ y+t*x) (0+x) 0 :=
    (hasDerivAt_const _ _).add (hasDerivAt_mul_const x)
  have h₀ := (ha.pow 4).const_mul (q 0)
  have h₁ := ((ha.pow 3).const_mul (q 1)).mul hb
  have h₂ := ((ha.pow 2).const_mul (q 2)).mul (hb.pow 2)
  have h₃ := (ha.const_mul (q 3)).mul (hb.pow 3)
  have h₄ := (hb.pow 4).const_mul (q 4)
  convert! ((((h₀.add h₁).add h₂).add h₃).add h₄) using 1 <;>
    simp [Pi.pow_apply, binaryQuarticValue, quarticAngularDerivative] <;> ring

theorem wellAxis_quartic_stationarity {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : AnalyticAt ℝ f x) (e : Fin 2 → ℝ) (s : ℝ) :
    let Q := (binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x)).2.2
    let a := wellAxis e s
    quarticAngularDerivative Q (a 0) (a 1) =
      ((Real.sqrt (1+s^2))⁻¹)^4 * angularQuarticSlope (vertexJets f e (vertexNormal e) 4 x) s := by
  intro Q a
  let n := vertexNormal e
  let d := e+s • n
  let b := vertexJets f e n 4 x
  have he : (fun t : ℝ ↦ binaryQuarticValue b (1-t*s) (s+t)) =
      fun t ↦ binaryQuarticValue Q (d 0-t*d 1) (d 1+t*d 0) := by
    funext t
    rw [vertex_output_quartic hf e n]
    congr 1 <;> simp [d, n, vertexNormal, smul_eq_mul, show vecHead e = e 0 from rfl,
      show vecHead (vecTail e) = e 1 from rfl] <;> ring
  have hb := quarticAngularDerivative_deriv b 1 s
  change HasDerivAt (fun t : ℝ ↦ binaryQuarticValue b (1-t*s) (s+t*1)) _ 0 at hb
  simp only [mul_one] at hb
  rw [he] at hb
  have H := (quarticAngularDerivative_deriv Q (d 0) (d 1)).unique hb
  have hd : quarticAngularDerivative Q (d 0) (d 1) = angularQuarticSlope b s := by
    simpa [quarticAngularDerivative, angularQuarticSlope] using H
  rw [← hd]
  let scale := (Real.sqrt (1+s^2))⁻¹
  change quarticAngularDerivative Q (scale*d 0) (scale*d 1) =
    scale^4*quarticAngularDerivative Q (d 0) (d 1)
  unfold quarticAngularDerivative
  ring

theorem angular_derivative_zero_of_poly {q : Fin 5 → ℝ} (h : quarticSlopePoly q = 0) (x y : ℝ) :
    quarticAngularDerivative q x y = 0 := by
  have H (s : ℝ) : angularQuarticSlope q s = 0 := by rw [←quarticSlopePoly_eval, h]; simp
  have H₀ := H 0
  have H₁ := H 1
  have H₂ := H (-1)
  have H₃ := H 2
  have H₄ := H (-2)
  norm_num [angularQuarticSlope] at H₀ H₁ H₂ H₃ H₄
  have h₃ : q 3 = 0 := by linarith
  have ha : 2*q 2-4*q 0 = 0 := by linarith
  have hb : 4*q 4-2*q 2 = 0 := by linarith
  simp [quarticAngularDerivative, H₀, h₃, ha, hb]

theorem quarticSlopePoly_ne_zero_at_well {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : AnalyticAt ℝ f x) {e : Fin 2 → ℝ} {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w)
    (hchart : AngularChart c w (vertexJets f e (vertexNormal e) 4 x)) :
    quarticSlopePoly ((binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x)).2.2) ≠ 0 := by
  intro hz
  let b := vertexJets f e (vertexNormal e) 4 x
  have hzero : angularQuarticSlope b = fun _ ↦ 0 := by
    funext s
    have H := wellAxis_quartic_stationarity hf e s
    dsimp only at H
    rw [angular_derivative_zero_of_poly hz] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (by positivity)
  have hh := angularQuarticSlope_deriv b 0
  rw [hzero] at hh
  have he := hh.unique (hasDerivAt_const 0 (0:ℝ))
  have hl := hchart.1 0 (show (0:ℝ) ∈ Icc (-w) w from ⟨neg_nonpos.mpr hw,hw⟩)
  change c ≤ angularQuarticCurvature b 0 at hl
  linarith

def quarticCriticalAxes (q : Fin 5 → ℝ) : Finset (Fin 2 → ℝ) :=
  let Z := (quarticSlopePoly q).roots.toFinset
  let v : Fin 2 → ℝ := ![1,0]
  {![0,1],![0,-1]} ∪ (Z.image (wellAxis v) ∪ Z.image (fun s ↦ -wellAxis v s))

theorem quarticCriticalAxes_card (q : Fin 5 → ℝ) : (quarticCriticalAxes q).card ≤ 10 := by
  classical
  let p := quarticSlopePoly q
  have hp : p.natDegree ≤ 4 := by
    dsimp only [p, quarticSlopePoly]
    compute_degree
  let Z := p.roots.toFinset
  have hZ : Z.card ≤ 4 := (Multiset.toFinset_card_le _).trans (p.card_roots'.trans hp)
  apply (Finset.card_union_le ..).trans
  have htwo : ({![0,1],![0,-1]} : Finset (Fin 2 → ℝ)).card ≤ 2 :=
    (card_insert_le ..).trans (by simp)
  have him (f : ℝ → Fin 2 → ℝ) : (Z.image f).card ≤ 4 := card_image_le.trans hZ
  exact (add_le_add htwo ((Finset.card_union_le ..).trans (add_le_add (him _) (him _))))

theorem mem_quarticCriticalAxes {q : Fin 5 → ℝ} (hp : quarticSlopePoly q ≠ 0)
    {v : Fin 2 → ℝ} (hv : v 0^2+v 1^2 = 1) (hcrit : quarticAngularDerivative q (v 0) (v 1) = 0) :
    v ∈ quarticCriticalAxes q := by
  classical
  by_cases hx : v 0 = 0
  · have hy : v 1 = 1 ∨ v 1 = -1 := by rw [hx] at hv; rcases le_total 0 (v 1) with h | h <;> [left; right] <;> nlinarith
    rcases hy with hy | hy <;>
      have he : v = ![0,v 1] := by ext i; fin_cases i <;> first | exact hx | rfl
    all_goals rw [he, hy]; simp [quarticCriticalAxes]
  · let s := v 1/v 0
    rw [quarticAngularDerivative_chart q hx] at hcrit
    have hroot := (mul_eq_zero.mp hcrit).resolve_left (pow_ne_zero _ hx)
    have hs : s ∈ (quarticSlopePoly q).roots.toFinset := by
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hroot)
    let e : Fin 2 → ℝ := ![1,0]
    let d := (Real.sqrt (1+s^2))⁻¹
    have ht : 0 < 1+s^2 := by positivity
    have hsq : (v 0)^2*(1+s^2)=1 := by
      calc _ = (v 0)^2+(v 1)^2 := by dsimp [s]; field_simp <;> ring
           _ = 1 := hv
    have hd : d^2*(1+s^2)=1 := by dsimp [d]; rw [inv_pow, Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne']
    have hvd : (v 0)^2=d^2 := mul_right_cancel₀ ht.ne' (hsq.trans hd.symm)
    have hdir : wellAxis e s = ![d,d*s] := by ext i; fin_cases i <;> simp [wellAxis, e, vertexNormal, smul_eq_mul, d]
    have hy : v 0*s = v 1 := by dsimp [s]; field_simp
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hvd with h | h
    · have heq : wellAxis e s = v := by rw [hdir, ←h, hy]; ext i; fin_cases i <;> rfl
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨s, hs, heq⟩))
    · have heq : -wellAxis e s = v := by
        rw [hdir]
        ext i
        fin_cases i
        · exact h.symm
        · change -(d*s) = v 1
          rw [← hy, h]; ring
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨s, hs, heq⟩))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
