import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.IntervalGramBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticLineBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveUnit
import Mathlib.Analysis.Analytic.Polynomial

/-! Local analytic squares for a quadratic in Y whose three coefficient
polynomials form a positive matrix on the real X interval. The number
of squares is linear in the degree and their bounds grow exponentially
on a fixed complex disk. -/

noncomputable section

open Set Metric Polynomial Finset Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def intervalPolyValue (p : ℝ[X]) (z : ℂ) := (p.map Complex.ofRealHom).eval z

@[simp] theorem intervalPolyValue_real (p : ℝ[X]) (x : ℝ) : intervalPolyValue p x = ((p.eval x : ℝ) : ℂ) :=
  Polynomial.eval_map_apply (p := p) Complex.ofRealHom x

private theorem half_interval_growth {p : ℝ[X]} {d : ℕ} (hd : p.natDegree ≤ d) {M : ℝ}
    (hm : ∀ x : ℝ, |x| ≤ 1/2 → |p.eval x| ≤ M) (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ‖intervalPolyValue p z‖ ≤ M*3^d := by
  let P := (p.map Complex.ofRealHom).comp (C (1/2 : ℂ)*X)
  have he (v : ℂ) : P.eval v = intervalPolyValue p ((1/2)*v) := by simp [P,intervalPolyValue,eval_comp]
  have hP : P.natDegree ≤ d := by
    apply natDegree_comp_le.trans
    have H : (C (1/2 : ℂ)*X).natDegree ≤ 1 := by simp
    have hd' : (p.map Complex.ofRealHom).natDegree ≤ d := natDegree_map_le.trans hd
    simpa using Nat.mul_le_mul hd' H
  have H := scalar_interval_growth hP (M := M) (fun x hx ↦ by
    rw [he,show (1/2 : ℂ)*x = ((x/2 : ℝ) : ℂ) by push_cast; ring,intervalPolyValue_real,
      Complex.norm_real,Real.norm_eq_abs]
    exact hm _ (by rw [abs_div]; norm_num; linarith)) (2*z)
  rw [he,show (1/2 : ℂ)*(2*z)=z by ring,norm_mul] at H
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0 (by norm_num))
  apply H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) _ d) hM)
  norm_num
  linarith only [hz]

private theorem interval_row_growth {r d : ℕ} {a : ℝ[X]} {P Q : Fin r → ℝ[X]}
    (h : a = (∑ i, (P i)^2)+(1-X^2)*∑ i, (Q i)^2)
    (hp : ∀ i, (P i).natDegree ≤ d) (hq : ∀ i, (Q i).natDegree ≤ d)
    {M : ℝ} (hM : 0 ≤ M) (ha : ∀ x : ℝ, |x| ≤ 1/2 → a.eval x ≤ M^2)
    (i : Fin r) (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ‖intervalPolyValue (P i) z‖ ≤ (2*M)*3^d ∧ ‖intervalPolyValue (Q i) z‖ ≤ (2*M)*3^d := by
  have hx (x : ℝ) (hr : |x| ≤ 1/2) : |(P i).eval x| ≤ 2*M ∧ |(Q i).eval x| ≤ 2*M := by
    obtain ⟨hb,hc⟩ := interval_square_bounds h hr
    have e (T : Fin r → ℝ[X]) : ((T i).eval x)^2 ≤ ∑ j, ((T j).eval x)^2 :=
      single_le_sum (f := fun j ↦ ((T j).eval x)^2) (fun j _ ↦ sq_nonneg _) (mem_univ i)
    constructor <;> apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) <;>
      rw [sq_abs] <;> nlinarith only [e P,e Q,hb,hc,ha x hr,sq_nonneg M]
  exact ⟨half_interval_growth (hp _) (fun x hr ↦ (hx x hr).1) z hz,
    half_interval_growth (hq _) (fun x hr ↦ (hx x hr).2) z hz⟩

private theorem sum_square_pencil {r : ℕ} (P R : Fin r → ℝ) (y : ℝ) :
    ∑ i, (P i+y*R i)^2 = (∑ i, (P i)^2)+2*y*(∑ i, P i*R i)+y^2*(∑ i, (R i)^2) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def intervalPencilValue (a b c : ℝ[X]) (z : Fin 2 → ℂ) : ℂ :=
  intervalPolyValue a (z 0)+2*intervalPolyValue b (z 0)*z 1+intervalPolyValue c (z 0)*(z 1)^2

theorem interval_matrix_factors (d : ℕ) (a b c : ℝ[X])
    (da : a.natDegree ≤ 2*d) (db : b.natDegree ≤ 2*d) (dc : c.natDegree ≤ 2*d)
    (ha : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ a.eval x) (hc : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ c.eval x)
    (hdet : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ a.eval x*c.eval x-(b.eval x)^2)
    {M : ℝ} (hM : 0 ≤ M) (hdiag : ∀ x : ℝ, |x| ≤ 1/2 → a.eval x ≤ M^2 ∧ c.eval x ≤ M^2) :
    ∃ m ≤ 8*(d+1), LocalSquareFactors (intervalPencilValue a b c) (1/2) 0 (32*(M*3^d)^2) m := by
  obtain ⟨r,hr,P,Q,R,S,h₁,h₂,h₃,hdeg⟩ := bounded_interval_matrix_sos d a b c da db dc ha hc hdet
  let L := M*3^d
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let U := closedBall (0 : Fin 2 → ℂ) (1/2)
  let g (z : Fin 2 → ℂ) := 1-(z 0)^2
  have hnorm (z : Fin 2 → ℂ) (hz : z ∈ U) (i : Fin 2) : ‖z i‖ ≤ 1/2 :=
    (norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.mp hz)
  have hsq (z : Fin 2 → ℂ) (hz : z ∈ U) : ‖(z 0)^2‖ ≤ 1/4 :=
    (norm_pow ..).le.trans ((pow_le_pow_left₀ (norm_nonneg _) (hnorm z hz 0) 2).trans_eq (by norm_num))
  have hproj (i : Fin 2) (z : Fin 2 → ℂ) : AnalyticAt ℂ (fun u : Fin 2 → ℂ ↦ u i) z :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  obtain ⟨w,hw,hws,hwb,hwr⟩ := analytic_sqrt_unit (U := U) (f := g)
    (fun z _ ↦ analyticAt_const.sub ((hproj 0 z).pow 2)) (by
    intro z hz
    change 0 < (1-(z 0)^2).re
    rw [sub_re,one_re]; linarith only [(re_le_norm _).trans (hsq z hz)])
  let F (p q : ℝ[X]) (z : Fin 2 → ℂ) := intervalPolyValue p (z 0)+z 1*intervalPolyValue q (z 0)
  have hFa (p q : ℝ[X]) (z : Fin 2 → ℂ) : AnalyticAt ℂ (F p q) z := by
    have poly (p : ℝ[X]) : AnalyticAt ℂ (fun u : Fin 2 → ℂ ↦ intervalPolyValue p (u 0)) z :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (p.map Complex.ofRealHom) (z 0) (mem_univ _)).comp (f := fun u : Fin 2 → ℂ ↦ u 0) (hproj 0 z)
    exact (poly p).add ((hproj 1 z).mul (poly q))
  have hbound (p q : ℝ[X]) (z : Fin 2 → ℂ) (hz : z ∈ U)
      (hp : ‖intervalPolyValue p (z 0)‖ ≤ (2*M)*3^d) (hq : ‖intervalPolyValue q (z 0)‖ ≤ (2*M)*3^d) :
      ‖F p q z‖ ≤ 3*L := by
    apply (norm_add_le ..).trans
    rw [norm_mul]
    dsimp [L]
    linarith only [hp,mul_le_mul (hnorm z hz 1) hq (norm_nonneg _) (by norm_num)]
  let A (i : Fin r) := F (P i) (R i)
  let B (i : Fin r) (z : Fin 2 → ℂ) := w z*F (Q i) (S i) z
  have hAB (i : Fin r) (z : Fin 2 → ℂ) (hz : z ∈ U) :
      ‖A i z‖^2 ≤ 32*L^2 ∧ ‖B i z‖^2 ≤ 32*L^2 := by
    have H := interval_row_growth h₁ (fun i ↦ (hdeg i).1) (fun i ↦ (hdeg i).2.2.1.trans (Nat.sub_le ..))
      hM (fun x hx ↦ (hdiag x hx).1) i (z 0) (hnorm z hz 0)
    have J := interval_row_growth h₃ (fun i ↦ (hdeg i).2.1) (fun i ↦ (hdeg i).2.2.2.trans (Nat.sub_le ..))
      hM (fun x hx ↦ (hdiag x hx).2) i (z 0) (hnorm z hz 0)
    have hA := pow_le_pow_left₀ (norm_nonneg _) (hbound _ _ z hz H.1 J.1) 2
    have hB := pow_le_pow_left₀ (norm_nonneg _) (hbound _ _ z hz H.2 J.2) 2
    have hw' : ‖w z‖^2 ≤ 2 := by
      rw [hwb z hz]
      apply (norm_sub_le ..).trans
      rw [norm_one]; linarith only [hsq z hz]
    refine ⟨hA.trans (by nlinarith only [sq_nonneg L]),?_⟩
    change ‖w z*F (Q i) (S i) z‖^2 ≤ _
    rw [norm_mul,mul_pow]
    nlinarith only [mul_le_mul hw' hB (sq_nonneg _) (by norm_num),sq_nonneg L]
  refine ⟨r+r,by omega,Fin.addCases A B,?_,?_⟩
  · intro j
    refine Fin.addCases (fun i z hz ↦ ?_) (fun i z hz ↦ ?_) j
    · simpa only [Fin.addCases_left] using! And.intro (hFa (P i) (R i) z) (hAB i z (mem_closedBall_zero_iff.mpr hz)).1
    · have hzu : z ∈ U := mem_closedBall_zero_iff.mpr hz
      simpa only [Fin.addCases_right] using! And.intro ((hw z hzu).mul (hFa (Q i) (S i) z)) (hAB i z hzu).2
  · intro x hx
    let z := realSlice x
    have hzu : z ∈ U := mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans hx)
    have hf (p q : ℝ[X]) : F p q z = ((p.eval (x 0)+x 1*q.eval (x 0) : ℝ) : ℂ) := by
      simp [F,z,realSlice]
    have hgw : (w z).im = 0 := hwr z hzu (by simp [g,z,realSlice,← Complex.ofReal_pow])
    constructor
    · intro j
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · simp only [Fin.addCases_left]
        change (F (P i) (R i) z).im = 0
        rw [hf,ofReal_im]
      · simp only [Fin.addCases_right]
        change (w z*F (Q i) (S i) z).im = 0
        rw [hf]; simp [mul_im,hgw]
    · have hval (x y : ℝ) : (∑ i, ((P i).eval x+y*(R i).eval x)^2) +
          (1-x^2)*(∑ i, ((Q i).eval x+y*(S i).eval x)^2) =
          a.eval x+2*b.eval x*y+c.eval x*y^2 := by
        have h₁' := congrArg (fun p : ℝ[X] ↦ p.eval x) h₁
        have h₂' := congrArg (fun p : ℝ[X] ↦ p.eval x) h₂
        have h₃' := congrArg (fun p : ℝ[X] ↦ p.eval x) h₃
        simp only [eval_add,eval_finsetSum,eval_pow,eval_mul,eval_sub,eval_X,eval_one] at h₁' h₂' h₃'
        rw [sum_square_pencil,sum_square_pencil,h₁',h₂',h₃']
        ring
      rw [Fin.sum_univ_add]
      change intervalPencilValue a b c z + _ = _
      simp only [Fin.addCases_left,Fin.addCases_right,A,B,hf,mul_pow,← Finset.mul_sum,hws z hzu,g,z,
        realSlice,intervalPencilValue,intervalPolyValue_real,Complex.ofReal_zero,add_zero]
      exact_mod_cast (hval (x 0) (x 1)).symm

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
