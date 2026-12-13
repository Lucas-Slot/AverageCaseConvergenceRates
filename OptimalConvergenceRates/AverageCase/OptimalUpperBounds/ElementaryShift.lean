import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PlanarQuarticShift
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticChartError
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BivariateQuarticSOS
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveUnit
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TaylorPolynomials

/-! The elementary shift on every two-variable stop in unit parent coordinates. -/

noncomputable section

open Set Metric Finset Complex MvPolynomial
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def realSlice {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℂ := x i

theorem norm_realSlice_le {n : ℕ} (x : Fin n → ℝ) : ‖realSlice x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa [realSlice] using norm_le_pi_norm x i

def complexPolynomialValue {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℂ) :=
  MvPolynomial.eval₂Hom ofRealHom z p

theorem complexPolynomialValue_real {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    complexPolynomialValue p (realSlice x) = (eval x p : ℂ) :=
  (MvPolynomial.map_eval₂Hom (RingHom.id ℝ) x ofRealHom p).symm

theorem analytic_complexPolynomialValue {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℂ) :
    AnalyticAt ℂ (complexPolynomialValue p) z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    change AnalyticAt ℂ (fun w ↦ MvPolynomial.eval₂Hom ofRealHom w (C a)) z
    simp only [eval₂Hom_C]
    exact analyticAt_const
  | add p q hp hq =>
    change AnalyticAt ℂ (fun w ↦ MvPolynomial.eval₂Hom ofRealHom w (p+q)) z
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have H := (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z
    change AnalyticAt ℂ (fun w ↦ MvPolynomial.eval₂Hom ofRealHom w (p*X i)) z
    simp only [map_mul]
    apply hp.mul
    have he (w : Fin n → ℂ) : (MvPolynomial.eval₂Hom ofRealHom w) (X i) = w i := MvPolynomial.eval₂Hom_X' ..
    simp only [he]
    exact H

theorem real_quartic_approximation {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) {M r : ℝ} (hb : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (x : Fin n → ℝ) (hx : ‖x‖ ≤ r) :
    |eval x (realTaylor p 4) - (f (realSlice x)).re| ≤ 2*M*r^5 := by
  have H := directional_taylor_control hp (R := 1) zero_lt_one
    (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt) hb (realSlice x)
  simp only [NNReal.coe_one,div_one] at H
  have hx' := (norm_realSlice_le x).trans hx
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_closedBall_self zero_le_one))
  have he := geometric_taylor_remainder (H.2 (by linarith)) hM (norm_nonneg _) (hx'.trans hr') H.1 5
  rw [abs_sub_comm,eval_realTaylor]
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 5) (by positivity))

/-- Uniform in the analytic residual, a positive shift of order `r⁵` gives six
quadratic squares and one bounded holomorphic square on a complex quarter-radius
cap. With parent radius `L` and amplitude `L⁴` the shift is `r⁵/L`. -/
theorem elementary_planar_shift {M F : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ 2048*M^2 ≤ C ∧ ∀ (r : ℝ), 0 < r → r ≤ 1/4 →
      ∀ f : (Fin 2 → ℂ) → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) →
      (∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M^2) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → 0 ≤ f (realSlice x)) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ r → (f (realSlice x)).re ≤ F^2*r^4) →
      ∃ (m : ℕ) (u : Fin m → (Fin 2 → ℂ) → ℂ), m ≤ 7 ∧
        (∀ i z, ‖z‖ ≤ r/4 → AnalyticAt ℂ (u i) z ∧ ‖u i z‖^2 ≤ A*r^4) ∧
        (∀ x : Fin 2 → ℝ, ‖x‖ ≤ r/4 → (∀ i, (u i (realSlice x)).im = 0) ∧
          f (realSlice x) + ((C*r^5:ℝ):ℂ) = ∑ i, u i (realSlice x)^2) := by
  let K := 81*(2*M^2+2*(16*M)*(2*F+16*M))
  let J := 2*M^2+5*K
  let D := 81*J+1188*M^2+1
  let B := Real.sqrt (F^2+J+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBs : B^2 = F^2+J+1 := Real.sq_sqrt (by positivity)
  refine ⟨2*D,81*B^2+3*D,by positivity,by positivity,by dsimp [D]; nlinarith [sq_nonneg M],?_⟩
  intro r hr hr' f hf hb hn hval
  obtain ⟨p,hp⟩ := hf 0 (mem_closedBall_self zero_le_one)
  let Q := realTaylor p 4
  let P := Q+quarticCorrection K r
  have hQ : Q.totalDegree ≤ 4 := realTaylor_degree .. 
  have hP : P.totalDegree ≤ 4 := (totalDegree_add ..).trans (max_le hQ (quarticCorrection_degree ..))
  have heQ := real_quartic_approximation hp hf hb hr.le (by linarith : r ≤ 1/2)
  have hpos (x : Fin 2 → ℝ) : 0 ≤ eval x P := by
    have H := planar_quartic_lower hM hF (by positivity : 0 ≤ 2*M^2) hr hr' Q hQ hf hb hn hval heQ x
    have HH := (quarticCorrection_bounds hK hr.le x).1
    change 0 ≤ eval x (Q + quarticCorrection K r)
    rw [map_add]
    change -(K*r*(r^4+‖x‖^4)) ≤ eval x Q at H
    linarith
  have hreal (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ r) : |(f (realSlice x)).re-eval x P| ≤ J*r^5 := by
    have hc := quarticCorrection_bounds hK hr.le x
    have h₀ : 0 ≤ eval x (quarticCorrection K r) := (by positivity : 0 ≤ K*r*(r^4+‖x‖^4)).trans hc.1
    have H := abs_le.mp (heQ x hx)
    change |(f (realSlice x)).re-eval x (Q+quarticCorrection K r)| ≤ _
    rw [map_add]
    change |(f (realSlice x)).re-(eval x Q+_)| ≤ (2*M^2+5*K)*r^5
    dsimp only [Q] at *
    apply abs_le.mpr
    constructor <;> linarith [hc.2 hx]
  have herr (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r/4) : ‖f z-complexPolynomialValue P z‖ ≤ D*r^5 := by
    have H := quartic_chart_error f hr (by linarith) (fun z hz ↦ hf z (ball_subset_closedBall hz))
      (fun z hz ↦ hb z (ball_subset_closedBall hz)) P hP (η := J*r^5) (fun x hx ↦ ?_) z hz
    · exact H.trans (by dsimp [D]; nlinarith [pow_nonneg hr.le 5,mul_nonneg (sq_nonneg M) (pow_nonneg hr.le 5)])
    · have h := (Complex.nonneg_iff.mp (hn x (hx.trans (by linarith)))).2
      have hh : f (realSlice x) = ((f (realSlice x)).re:ℂ) := by apply Complex.ext <;> simp [← h]
      change ‖f (realSlice x)-(eval x P:ℂ)‖ ≤ _
      rw [hh, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      exact hreal x hx
  obtain ⟨m,hm,q,hq,hdec⟩ := bivariate_quartic_sos hP hpos
  have hrow (i : Fin m) (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ r) : |eval x (q i)| ≤ B*r^2 := by
    have hsq : (eval x (q i))^2 ≤ eval x P := by
      rw [hdec,map_sum]
      simp only [map_pow]
      exact single_le_sum (s := univ) (f := fun i ↦ (eval x (q i))^2)
        (fun i _ ↦ sq_nonneg _) (mem_univ i)
    have H := (abs_le.mp (hreal x hx)).1
    have hr₅ : r^5 ≤ r^4 := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by linarith)
    nlinarith [hval x hx,mul_le_mul_of_nonneg_left hr₅ hJ,abs_nonneg (eval x (q i)),
      sq_abs (eval x (q i)),mul_nonneg hB (sq_nonneg r),congrArg (fun z : ℝ ↦ z*r^4) hBs]
  let e (z : Fin 2 → ℂ) := f z-complexPolynomialValue P z
  let S := closedBall (0 : Fin 2 → ℂ) (r/4)
  have he (z) (hz : z ∈ S) : AnalyticAt ℂ e z :=
    (hf z (closedBall_subset_closedBall (by linarith) hz)).sub (analytic_complexPolynomialValue P z)
  obtain ⟨v,hv,hs,hnorm,hvr⟩ := shifted_error_square (δ := D*r^5) (by positivity) he
    (fun z hz ↦ herr z (mem_closedBall_zero_iff.mp hz))
  let u : Fin (m+1) → (Fin 2 → ℂ) → ℂ := Fin.cons v (fun i ↦ complexPolynomialValue (q i))
  refine ⟨m+1,u,by omega,?_,?_⟩
  · intro j z hz
    have hz' : z ∈ S := mem_closedBall_zero_iff.mpr hz
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · refine ⟨hv z hz', (hnorm z hz').trans ?_⟩
      have hr₅ : r^5 ≤ r^4 := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hr₅ (by positivity : 0 ≤ 3*D),
        mul_nonneg (sq_nonneg B) (pow_nonneg hr.le 4)]
    · refine ⟨analytic_complexPolynomialValue _ _,?_⟩
      have H := polynomial_chart_complex_growth (hq i) (R := r/4) (by positivity)
        (fun x hx ↦ hrow i x (hx.trans (by linarith))) hz
      change ‖complexPolynomialValue (q i) z‖^2 ≤ _
      change ‖complexPolynomialValue (q i) z‖ ≤ _ at H
      nlinarith [sq_le_sq₀ (norm_nonneg _) (show 0 ≤ B*r^2*3^2 by positivity) |>.mpr H,
        mul_nonneg hD.le (pow_nonneg hr.le 4)]
  · intro x hx
    have hz : realSlice x ∈ S := mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans hx)
    have hfR := (Complex.nonneg_iff.mp (hn x (hx.trans (by linarith)))).2
    constructor
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · apply hvr _ hz
        simp [e,complexPolynomialValue_real,← hfR]
      · simp [u,complexPolynomialValue_real]
    · rw [Fin.sum_univ_succ]
      simp only [u,Fin.cons_zero,Fin.cons_succ,hs _ hz,e]
      have h := congrArg (fun p ↦ complexPolynomialValue p (realSlice x)) hdec
      simp only [complexPolynomialValue,map_sum,map_pow] at h
      change _ = _ + ∑ i, (MvPolynomial.eval₂Hom _ _ (q i))^2
      rw [← h]
      unfold complexPolynomialValue
      push_cast
      ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
