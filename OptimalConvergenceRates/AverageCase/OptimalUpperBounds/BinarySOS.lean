import OptimalConvergenceRates.BasicNotions.SOS
import Mathlib.Analysis.Polynomial.Factorization
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Polynomial.Homogenize

/-! Two-square factorizations for globally nonnegative univariate real polynomials. -/

noncomputable section

open Polynomial Filter Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem factor_at_real_zero {p : ℝ[X]} (hp : ∀ t, 0 ≤ p.eval t) {a : ℝ}
    (ha : p.eval a = 0) : ∃ q : ℝ[X], p = (X-C a)^2 * q ∧ ∀ t, 0 ≤ q.eval t := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr ha
  have hm : IsLocalMin (fun t ↦ p.eval t) a := Eventually.of_forall (fun t ↦ by
    change p.eval a ≤ p.eval t
    rw [ha]
    exact hp t)
  have hder := hm.deriv_eq_zero
  rw [p.deriv, hg, derivative_mul] at hder
  have hg0 : g.eval a = 0 := by simpa using hder
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hg0
  have he : p = (X-C a)^2 * q := by rw [hg, hq]; ring
  refine ⟨q, he, ?_⟩
  have haway (t : ℝ) (ht : t ≠ a) : 0 ≤ q.eval t := by
    have hh := hp t
    rw [he, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hh
    exact nonneg_of_mul_nonneg_right hh (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
  intro t
  rcases eq_or_ne t a with ht | h
  · subst t
    apply ge_of_tendsto (q.continuous.continuousAt.continuousWithinAt
      (s := Set.Ioi a))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact haway x (ne_of_gt hx)
  · exact haway t h

private theorem quadratic_factor {f : ℝ[X]} (hm : f.Monic) (hirr : Irreducible f)
    (hd : f.natDegree = 2) :
    ∃ b v : ℝ, 0 < v ∧ f = (X + C b)^2 + C v := by
  let b := f.coeff 1 / 2
  let v := f.coeff 0 - b^2
  have h2 : f.coeff 2 = 1 := hd ▸ hm.coeff_natDegree
  have hpoly : f = (X + C b)^2 + C v := by
    calc
      f = ∑ i ∈ Finset.range 3, C (f.coeff i) * X^i :=
        f.as_sum_range_C_mul_X_pow' (by omega)
      _ = _ := by
        have hb : C (f.coeff 1) = C b + C b := by rw [← map_add]; congr 1; dsimp [b]; ring
        simp [Finset.sum_range_succ, h2, v, hb, map_sub, map_pow]
        ring
  refine ⟨b, v, ?_, hpoly⟩
  by_contra! h
  have hs := Real.sq_sqrt (neg_nonneg.mpr h)
  apply hirr.not_isRoot_of_natDegree_ne_one (by omega) (x := Real.sqrt (-v) - b)
  rw [IsRoot.def, hpoly]
  simp only [eval_add, eval_pow, eval_X, eval_C]
  nlinarith

private theorem two_squares (p : ℝ[X]) (hp : ∀ t, 0 ≤ p.eval t) :
    ∃ a b : ℝ[X], p = a^2 + b^2 := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases hz : d = 0
    · have hpol := eq_C_of_natDegree_eq_zero (hd.trans hz)
      have hc : 0 ≤ p.coeff 0 := by rw [p.coeff_zero_eq_eval_zero]; exact hp 0
      refine ⟨C (Real.sqrt (p.coeff 0)), 0, ?_⟩
      simpa [← map_pow, Real.sq_sqrt hc] using hpol
    have hp0 : p ≠ 0 := by intro h; simp [h] at hd; omega
    by_cases hr : ∃ t, p.eval t = 0
    · obtain ⟨t, ht⟩ := hr
      obtain ⟨q, hq, hn⟩ := factor_at_real_zero hp ht
      have hq0 : q ≠ 0 := by intro h; simp [h] at hq; contradiction
      have hs := natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero t)) hq0
      rw [← hq, hd, natDegree_pow, natDegree_X_sub_C] at hs
      obtain ⟨a, b, hab⟩ := ih q.natDegree (by omega) q hn rfl
      exact ⟨(X-C t)*a, (X-C t)*b, by rw [hq, hab]; ring⟩
    · obtain ⟨f, hm, hirr, q, he⟩ := exists_monic_irreducible_factor p
        (not_isUnit_of_natDegree_pos p (by omega))
      have hq0 : q ≠ 0 := by intro h; simp [h] at he; contradiction
      have hf1 : f.natDegree ≠ 1 := by
        intro h
        apply hr
        refine ⟨-f.coeff 0, ?_⟩
        rw [he, eval_mul]
        have hv : f.eval (-(f.coeff 0)) = 0 := by
          exact (congrArg (fun P : ℝ[X] ↦ P.eval (-f.coeff 0)) (hm.eq_X_add_C h)).trans
            (by simp)
        simp [hv]
      have hf2 : f.natDegree = 2 := by
        have := hirr.natDegree_pos
        have := hirr.natDegree_le_two
        omega
      obtain ⟨b, v, hv, hf⟩ := quadratic_factor hm hirr hf2
      have hn (t : ℝ) : 0 ≤ q.eval t := by
        have hh := hp t
        rw [he, eval_mul, hf] at hh
        simp only [eval_add, eval_pow, eval_X, eval_C] at hh
        exact nonneg_of_mul_nonneg_right hh (by positivity)
      have hs := natDegree_mul hirr.ne_zero hq0
      rw [← he, hf2, hd] at hs
      obtain ⟨u, w, huw⟩ := ih q.natDegree (by omega) q hn rfl
      let g : ℝ[X] := C (Real.sqrt v)
      have hg : g^2 = C v := by simp [g, ← map_pow, Real.sq_sqrt hv.le]
      refine ⟨(X+C b)*u - g*w, (X+C b)*w + g*u, ?_⟩
      rw [he, hf, huw, ← hg]
      ring

/-- A nonnegative polynomial is a sum of two squares, with the half-degree
bound holding for each factor. -/
theorem univariate_two_squares {p : ℝ[X]} (hp : ∀ t, 0 ≤ p.eval t) :
    ∃ a b : ℝ[X], p = a ^ 2 + b ^ 2 ∧
      2 * a.natDegree ≤ p.natDegree ∧ 2 * b.natDegree ≤ p.natDegree := by
  obtain ⟨a, b, he⟩ := two_squares p hp
  have h := sum_sq_natDegree_leading_bound ![a, b]
  exact ⟨a, b, he, by simpa [he, Fin.sum_univ_two] using h 0,
    by simpa [he, Fin.sum_univ_two] using h 1⟩

private def binaryChart (p : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  MvPolynomial.aeval ![X, 1] p

private theorem binaryChart_degree {d : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.IsHomogeneous d) : (binaryChart p).natDegree ≤ d := by
  classical
  unfold binaryChart
  rw [p.as_sum, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro e he
  have hd : d = e 0 + e 1 := by
    rw [← Fin.sum_univ_two, ← Finsupp.degree_eq_sum]
    exact hp.degree_eq_sum_deg_support he
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
    ← Polynomial.C_eq_algebraMap]
  first | omega | exact (natDegree_C_mul_le ..).trans (by simp; omega)

private theorem eval_binaryChart (p : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (binaryChart p).eval t = MvPolynomial.eval ![t, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [binaryChart]
  | add p q hp hq => simpa [binaryChart] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    fin_cases i <;> simp_all [binaryChart]

/-- Every globally nonnegative real homogeneous binary form of degree `2*d`
is a sum of two squares of homogeneous forms of degree `d`. -/
theorem binary_form_two_squares {d : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hd : p.IsHomogeneous (2*d)) (hp : ∀ x, 0 ≤ MvPolynomial.eval x p) :
    ∃ a b : MvPolynomial (Fin 2) ℝ,
      a.IsHomogeneous d ∧ b.IsHomogeneous d ∧ p = a^2 + b^2 := by
  obtain ⟨a, b, he, ha, hb⟩ := univariate_two_squares
    (fun t ↦ (eval_binaryChart p t).symm ▸ hp ![t, 1])
  have hn := binaryChart_degree hd
  have ha' : a.natDegree ≤ d := by omega
  have hb' : b.natDegree ≤ d := by omega
  refine ⟨a.homogenize d, b.homogenize d, a.isHomogeneous_homogenize,
    b.isHomogeneous_homogenize, ?_⟩
  calc
    p = (binaryChart p).homogenize (2*d) := (homogenize_eq_of_isHomogeneous hd rfl).symm
    _ = _ := by
      rw [he, homogenize_add, two_mul, pow_two, pow_two, homogenize_mul a a ha' ha',
        homogenize_mul b b hb' hb', ← sq, ← sq]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
