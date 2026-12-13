import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellPreparation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Multiset.Fintype

/-! # The four horizontal roots and the bounded analytic unit -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- On each transverse slice the horizontal remainder is a cubic with analytic coefficients. -/
theorem horizontal_remainder_cubic (P : BidiskWiener) {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    let a (i : ℕ) := wienerEval (wienerRow i P) (0,y)
    wienerEval (wienerRemainder (4,0) P) (x,y) = a 0 + x*a 1 + x^2*a 2 + x^3*a 3 := by
  intro a
  let e := wienerCharacter (x,y) (max_le hx hy)
  let v := wienerCharacter ((0:ℂ),y) (max_le (by simp) hy)
  let b (i : ℕ) := v.comp (wienerRow i)
  have he (m : ℕ × ℕ) : e (seriesMonomial m) = bidiskMonomial m (x,y) :=
    coefficientSeriesLift_monomial ..
  have hv (m : ℕ × ℕ) : v (seriesMonomial m) = bidiskMonomial m (0,y) :=
    coefficientSeriesLift_monomial ..
  have H : e.comp (wienerRemainder (4,0)) = b 0 + x • b 1 + x^2 • b 2 + x^3 • b 3 := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    rcases i with _|_|_|_|i <;>
      simp [b, he, hv, bidiskMonomial, Prod.le_def, smul_eq_mul, Nat.succ_eq_add_one]
  exact congrArg (fun T : BidiskWiener →L[ℝ] ℂ ↦ T P) H

theorem horizontal_quartic_roots (a : ℕ → ℂ) :
    ∃ r : Fin 4 → ℂ, ∀ x : ℂ,
      x^4 + (a 0 + x*a 1 + x^2*a 2 + x^3*a 3) = ∏ i, (x-r i) := by
  classical
  let p : Polynomial ℂ := Polynomial.X^4 + (Polynomial.C (a 0) +
    Polynomial.X*Polynomial.C (a 1) + Polynomial.X^2*Polynomial.C (a 2) +
    Polynomial.X^3*Polynomial.C (a 3))
  have hm : p.Monic := by dsimp [p]; monicity!
  have hd : p.natDegree = 4 := by dsimp [p]; compute_degree!
  have hs := IsAlgClosed.splits p
  have hc : Fintype.card p.roots = 4 := by rw [Multiset.card_coe, ← hs.natDegree_eq_card_roots, hd]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i ↦ (e i : ℂ), ?_⟩
  intro x
  have he := hs.eval_eq_prod_roots_of_monic hm x
  calc _ = p.eval x := by simp [p]; ring
       _ = (p.roots.map (fun v ↦ x-v)).prod := he
       _ = ∏ v : p.roots, (x-(v : ℂ)) := by
         change _ = (Finset.univ.val.map (fun v : p.roots ↦ x-(v : ℂ))).prod
         rw [Multiset.map_univ]
       _ = _ := (e.prod_comp (fun v : p.roots ↦ x-(v : ℂ))).symm

theorem small_quartic_root {a : ℕ → ℂ} {x : ℂ}
    (ha : ∀ i, ‖a i‖ ≤ 1/64)
    (hx : x^4 + (a 0 + x*a 1 + x^2*a 2 + x^3*a 3) = 0) : ‖x‖ ≤ 1/2 := by
  let q := ‖x‖
  have hq : 0 ≤ q := norm_nonneg _
  have hx' : x^4 = -(a 0 + x*a 1 + x^2*a 2 + x^3*a 3) := eq_neg_of_add_eq_zero_left hx
  have H : q^4 ≤ 1/64 + q*(1/64) + q^2*(1/64) + q^3*(1/64) := by
    calc _ = ‖a 0 + x*a 1 + x^2*a 2 + x^3*a 3‖ := by rw [← norm_neg, ← hx', norm_pow]
         _ ≤ ‖a 0 + x*a 1 + x^2*a 2‖ + ‖x^3*a 3‖ := norm_add_le ..
         _ ≤ (‖a 0 + x*a 1‖ + ‖x^2*a 2‖) + ‖x^3*a 3‖ := by gcongr; exact norm_add_le ..
         _ ≤ (‖a 0‖ + ‖x*a 1‖ + ‖x^2*a 2‖) + ‖x^3*a 3‖ := by gcongr; exact norm_add_le ..
         _ ≤ _ := by simp only [norm_mul, norm_pow]; dsimp only [q]; gcongr <;> apply ha
  have hq₁ : q ≤ 1 := by
    by_contra! h
    have h₀ : 1 ≤ q^4 := one_le_pow₀ h.le
    have h₁ : q ≤ q^4 := by simpa using pow_le_pow_right₀ h.le (by decide : 1 ≤ 4)
    have h₂ := pow_le_pow_right₀ h.le (by decide : 2 ≤ 4)
    have h₃ := pow_le_pow_right₀ h.le (by decide : 3 ≤ 4)
    linarith
  by_contra! hh
  have h : (1/2:ℝ)^4 < q^4 := by gcongr
  norm_num at h
  linarith [pow_le_one₀ hq hq₁ (n := 2), pow_le_one₀ hq hq₁ (n := 3)]

/-- Quantitative horizontal preparation. The same analytic unit works for every
transverse parameter. Each slice has four roots counted with multiplicity in the half disk. -/
theorem horizontal_wiener_four_roots (E : BidiskWiener) (hE : ‖E‖ ≤ 1/128) :
    ∃ V : BidiskWiener, (∀ z : ℂ × ℂ, ‖z‖ ≤ 1 →
      1/2 ≤ ‖wienerEval V z‖ ∧ ‖wienerEval V z‖ ≤ 2) ∧
      ∀ y : ℂ, ‖y‖ ≤ 1 → ∃ r : Fin 4 → ℂ, (∀ i, ‖r i‖ ≤ 1/2) ∧
        ∀ x : ℂ, ‖x‖ ≤ 1 → x^4 + wienerEval E (x,y) =
          (wienerEval V (x,y))⁻¹ * ∏ i, (x-r i) := by
  obtain ⟨V, P, hV, hP, hlow, hid⟩ := horizontal_wiener_preparation 4 E (hE.trans (by norm_num))
  have hm (i : ℕ × ℕ) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
      wienerCharacter z hz (seriesMonomial i) = bidiskMonomial i z := coefficientSeriesLift_monomial ..
  have hunit (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) :
      1/2 ≤ ‖wienerEval V z‖ ∧ ‖wienerEval V z‖ ≤ 2 := by
    have H := (wienerEval_norm (V-seriesMonomial (0,0)) hz).trans hV
    change ‖wienerCharacter z hz (V-seriesMonomial (0,0))‖ ≤ _ at H
    rw [map_sub, hm, wienerCharacter_eval] at H
    simp only [bidiskMonomial, pow_zero, mul_one] at H
    have ha := norm_sub_norm_le (1:ℂ) (wienerEval V z)
    have hb := norm_sub_norm_le (wienerEval V z) (1:ℂ)
    rw [norm_sub_rev] at ha
    rw [norm_one] at ha hb
    constructor <;> linarith
  refine ⟨V, hunit, ?_⟩
  intro y hy
  let a (i : ℕ) := wienerEval (wienerRow i P) (0,y)
  have ha (i : ℕ) : ‖a i‖ ≤ 1/64 :=
    ((wienerEval_norm _ (max_le (by simp) hy)).trans (wienerRow_le i P)).trans (by linarith)
  obtain ⟨r, hr⟩ := horizontal_quartic_roots a
  refine ⟨r, fun i ↦ small_quartic_root ha ((hr (r i)).trans
    (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))), ?_⟩
  intro x hx
  have hz : ‖(x,y)‖ ≤ 1 := max_le hx hy
  have H := congrArg (wienerCharacter (x,y) hz) hid
  change wienerEval (wienerMul (seriesMonomial (4,0)+E) V) (x,y) =
    wienerCharacter (x,y) hz (seriesMonomial (4,0)+P) at H
  rw [wienerEval_mul _ _ hz, ← wienerCharacter_eval _ hz, map_add, hm,
    map_add, hm, wienerCharacter_eval, wienerCharacter_eval] at H
  simp only [bidiskMonomial, pow_zero, mul_one] at H
  have hpoly := horizontal_remainder_cubic P hx hy
  rw [hlow] at hpoly
  rw [hpoly, hr] at H
  have hne : wienerEval V (x,y) ≠ 0 := norm_ne_zero_iff.mp
    (ne_of_gt (lt_of_lt_of_le (by norm_num) (hunit (x,y) hz).1))
  rw [← H]
  field_simp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
