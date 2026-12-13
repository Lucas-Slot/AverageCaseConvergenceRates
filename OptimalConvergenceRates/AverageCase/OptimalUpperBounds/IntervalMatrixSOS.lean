import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.IntervalSubstitution
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LineMatrixSOS

/-! Polynomial Gram factorization of a two-by-two matrix on the closed interval. -/

noncomputable section

open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def intervalLift (d : ℕ) (p : ℝ[X]) := homogeneousSubst (2*d) p (1-X^2) (1+X^2)

private theorem intervalLift_degree (d : ℕ) (p : ℝ[X]) : (intervalLift d p).natDegree ≤ 4*d := by
  apply (homogeneousSubst_degree (2*d) 2 ..).trans (show (2*d)*2 ≤ 4*d by omega)
  · exact (natDegree_sub_le ..).trans (by simp)
  · exact (natDegree_add_le ..).trans (by simp)

private theorem intervalLift_eval {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ 2*d) (t : ℝ) :
    (intervalLift d p).eval t = p.eval ((1-t^2)/(1+t^2))*(1+t^2)^(2*d) := by
  unfold intervalLift
  rw [eval_homogeneousSubst _ _ _ hp]
  · simp
  · simp; positivity

private theorem restore_entry {d r : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ 2*d)
    (f g P Q R S : Fin r → ℝ[X])
    (hfg : intervalLift d p = ∑ i, f i*g i)
    (hf : ∀ i x u v, u ≠ (0:ℝ) → u^2=(1+x)/2 → v^2=(1-x)/2 →
      (f i).eval (v/u)*u^(2*d)=(P i).eval x + v*u*(Q i).eval x)
    (hg : ∀ i x u v, u ≠ (0:ℝ) → u^2=(1+x)/2 → v^2=(1-x)/2 →
      (g i).eval (v/u)*u^(2*d)=(R i).eval x + v*u*(S i).eval x) :
    p = (∑ i, P i*R i)+(1-X^2)*∑ i, (C (1/2:ℝ)*Q i)*(C (1/2:ℝ)*S i) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (show (-1:ℝ) < 1 by norm_num)).mono
  intro x hx
  obtain ⟨hl,hr⟩ := hx
  let u := Real.sqrt ((1+x)/2)
  let v := Real.sqrt ((1-x)/2)
  have hu₂ : u^2=(1+x)/2 := Real.sq_sqrt (by linarith)
  have hv₂ : v^2=(1-x)/2 := Real.sq_sqrt (by linarith)
  have hu : u ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have H (w : ℝ) (hw : w^2=(1-x)/2) :
      p.eval x = ∑ i, ((P i).eval x+w*u*(Q i).eval x)*((R i).eval x+w*u*(S i).eval x) := by
    have hu₂' : u^2 ≠ 0 := pow_ne_zero _ hu
    have hb : (1+(w/u)^2)*u^2=1 := by rw [div_pow]; field_simp; linarith
    have hd : 1+(w/u)^2 ≠ 0 := by positivity
    have hx' : (1-(w/u)^2)/(1+(w/u)^2)=x := by
      apply (div_eq_iff hd).mpr
      rw [div_pow]
      field_simp
      nlinarith [hu₂, hw]
    have hh := congrArg (fun z : ℝ[X] ↦ z.eval (w/u)) hfg
    change (intervalLift d p).eval (w/u) = (∑ i, f i*g i).eval (w/u) at hh
    rw [intervalLift_eval hp,hx',eval_finsetSum] at hh
    calc p.eval x = (p.eval x*(1+(w/u)^2)^(2*d))*(u^(2*d)*u^(2*d)) := by
           have he : u^(2*d)*u^(2*d) = (u^2)^(2*d) := by
             rw [← pow_add, ← pow_mul]; congr 1; omega
           rw [he, mul_assoc, ← mul_pow, hb, one_pow, mul_one]
         _ = _ := by
           rw [hh,sum_mul]
           apply sum_congr rfl
           intro i _
           rw [eval_mul, ← hf i x u w hu hu₂ hw, ← hg i x u w hu hu₂ hw]
           ring
  have h₁ := H v hv₂
  have h₂ := H (-v) (by simpa using hv₂)
  have hsq : (v*u)^2 = (1-x^2)/4 := by rw [mul_pow,hv₂,hu₂]; ring
  change p.eval x = _
  simp only [eval_add,eval_mul,eval_finsetSum,eval_sub,eval_pow,eval_X,eval_one,eval_C]
  set A := ∑ i, (P i).eval x*(R i).eval x
  set B := ∑ i, (Q i).eval x*(S i).eval x
  have hcomb : 2*p.eval x = 2*A+2*(v*u)^2*B := by
    calc _ = p.eval x + p.eval x := by ring
         _ = _ := by
           nth_rw 1 [h₁]
           nth_rw 1 [h₂]
           dsimp [A,B]
           rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
           apply sum_congr rfl
           intro i _
           ring
  have hb : ∑ i, (1/2*(Q i).eval x)*(1/2*(S i).eval x) = (1/4:ℝ)*B := by
    dsimp [B]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hb]
  rw [hsq] at hcomb
  linarith

/-- On the closed interval a positive semidefinite matrix has polynomial square
rows and additional square rows weighted by `1-X²`, with the precise half-degrees. -/
theorem interval_matrix_sos (d : ℕ) (a b c : ℝ[X]) (da : a.natDegree ≤ 2*d)
    (db : b.natDegree ≤ 2*d) (dc : c.natDegree ≤ 2*d)
    (ha : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ a.eval x) (hc : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ c.eval x)
    (hdet : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ a.eval x*c.eval x-(b.eval x)^2) :
    ∃ r : ℕ, ∃ P Q R S : Fin r → ℝ[X],
      a = (∑ i, (P i)^2)+(1-X^2)*∑ i, (Q i)^2 ∧
      b = (∑ i, P i*R i)+(1-X^2)*∑ i, Q i*S i ∧
      c = (∑ i, (R i)^2)+(1-X^2)*∑ i, (S i)^2 ∧
      ∀ i, (P i).natDegree ≤ d ∧ (R i).natDegree ≤ d ∧
        (Q i).natDegree ≤ d-1 ∧ (S i).natDegree ≤ d-1 := by
  have hI (t : ℝ) : (1-t^2)/(1+t^2) ∈ Set.Icc (-1:ℝ) 1 := by
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr; linarith
    · apply (div_le_iff₀ (by positivity)).mpr; nlinarith [sq_nonneg t]
  have hpos (t : ℝ) : 0 ≤ (1+t^2)^(2*d) := by positivity
  obtain ⟨r,f,g,hf,hfg,hg,df,dg⟩ := line_matrix_sos (intervalLift d a) (intervalLift d b) (intervalLift d c)
    (fun t ↦ by rw [intervalLift_eval da]; exact mul_nonneg (ha _ (hI _)) (hpos _))
    (fun t ↦ by rw [intervalLift_eval dc]; exact mul_nonneg (hc _ (hI _)) (hpos _)) (by
      intro t
      rw [eval_sub,eval_mul,eval_pow,intervalLift_eval da,intervalLift_eval db,intervalLift_eval dc]
      convert mul_nonneg (hdet _ (hI t)) (sq_nonneg ((1+t^2)^(2*d))) using 1 <;> ring)
  choose P Q dp dq hP using fun i ↦ halfAngleDecomposition d (f i)
    (by have := (df i).trans (intervalLift_degree d a); omega)
  choose R S dr ds hR using fun i ↦ halfAngleDecomposition d (g i)
    (by have := (dg i).trans (intervalLift_degree d c); omega)
  refine ⟨r,P,fun i ↦ C (1/2:ℝ)*Q i,R,fun i ↦ C (1/2:ℝ)*S i,?_,
    restore_entry db f g P Q R S hfg hP hR,?_,?_⟩
  · simpa only [← sq] using restore_entry da f f P Q P Q (by simpa only [← sq] using hf) hP hP
  · simpa only [← sq] using restore_entry dc g g R S R S (by simpa only [← sq] using hg) hR hR
  · exact fun i ↦ ⟨dp i,dr i,(natDegree_C_mul_le ..).trans (dq i),(natDegree_C_mul_le ..).trans (ds i)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
