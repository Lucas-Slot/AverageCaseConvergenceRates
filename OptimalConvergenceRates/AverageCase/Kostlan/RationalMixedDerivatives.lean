import OptimalConvergenceRates.AverageCase.Kostlan.RationalJetRemainder
import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.Radial
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Identification of ordinary projective Taylor coordinates with ordered mixed
Fréchet derivatives of the rational chart. -/

noncomputable section

open Finset MvPolynomial
open OptimalConvergenceRates.QuarticConvergence
namespace OptimalConvergenceRates.AverageCase.Kostlan

def coordinatePartial {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def mixedPartial {n : ℕ} : List (Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], f => f
  | i :: l, f => mixedPartial l (coordinatePartial i f)

def seriesPartial {n : ℕ} : List (Fin n) → MvPowerSeries (Fin n) ℝ → MvPowerSeries (Fin n) ℝ
  | [], f => f
  | i :: l, f => seriesPartial l (MvPowerSeries.pderiv i f)

def partialExponent {n : ℕ} : List (Fin n) → Fin n →₀ ℕ
  | [] => 0
  | i :: l => partialExponent l + Finsupp.single i 1

/-- Each occurrence of a repeated coordinate contributes the number of earlier
copies plus one. At exponent zero this is precisely the multivariate factorial. -/
def partialMultiplicity {n : ℕ} : List (Fin n) → (Fin n →₀ ℕ) → ℕ
  | [], _ => 1
  | i :: l, e => partialMultiplicity l e * ((e + partialExponent l) i + 1)

theorem partialMultiplicity_pos {n : ℕ} (l : List (Fin n)) (e : Fin n →₀ ℕ) :
    0 < partialMultiplicity l e := by
  induction l with
  | nil => exact Nat.one_pos
  | cons i l ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem seriesPartial_coeff {n : ℕ} (l : List (Fin n)) (p : MvPowerSeries (Fin n) ℝ)
    (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (seriesPartial l p) =
      (partialMultiplicity l e : ℝ) * MvPowerSeries.coeff (e + partialExponent l) p := by
  induction l generalizing p with
  | nil => simp [seriesPartial,partialExponent,partialMultiplicity]
  | cons i l ih =>
    rw [seriesPartial, ih, MvPowerSeries.coeff_pderiv, partialExponent, partialMultiplicity]
    push_cast
    rw [add_assoc]
    ring

private theorem gradient_single {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    mvPolynomialEvalFDeriv p x (Pi.single i 1) = eval x (pderiv i p) := by
  simp [mvPolynomialEvalFDeriv, Pi.single_apply]

private theorem quotient_partial {n : ℕ} (p a : MvPolynomial (Fin n) ℝ)
    (ha : ∀ x, eval x a ≠ 0) (i : Fin n) :
    coordinatePartial i (fun x ↦ eval x p / eval x a) =
      fun x ↦ eval x (pderiv i p * a - p * pderiv i a) / eval x (a^2) := by
  funext x
  let v : Fin n → ℝ := Pi.single i 1
  let L (t : ℝ) := x + t • v
  have hL : HasDerivAt L v 0 := by
    simpa only [L, Pi.add_def, one_smul, zero_add] using
      (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' 0).smul_const v)
  have he (f : MvPolynomial (Fin n) ℝ) : HasDerivAt (fun t ↦ eval (L t) f) (eval x (pderiv i f)) 0 := by
    have H := (hasFDerivAt_mvPolynomial_eval f (L 0)).comp_hasDerivAt 0 hL
    simpa only [Function.comp_def, L, zero_smul, add_zero, v, gradient_single] using H
  have hF : DifferentiableAt ℝ (fun y ↦ eval y p / eval y a) x := by
    simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def] using
      (hasFDerivAt_mvPolynomial_eval p x).differentiableAt.mul
        ((hasFDerivAt_mvPolynomial_eval a x).differentiableAt.inv (ha x))
  have hFx : DifferentiableAt ℝ (fun x ↦ eval x p / eval x a) (L 0) := by simpa [L] using hF
  have hnum := (he p).div (he a) (by simpa [L] using ha x)
  have H := (hFx.hasFDerivAt.comp_hasDerivAt 0 hL).unique hnum
  simpa [coordinatePartial,v,L, mul_comm, Pi.div_def] using H

private theorem eval_origin_series {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    MvPowerSeries.constantCoeff (p : MvPowerSeries (Fin n) ℝ) = eval 0 p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, eval_zero]

/-- Differentiating a cleared denominator analytically and formally produces the
same rational identity in every order. -/
theorem mixedPartial_rational {n : ℕ} (l : List (Fin n)) (p a : MvPolynomial (Fin n) ℝ)
    (ha : ∀ x, eval x a ≠ 0) (S : MvPowerSeries (Fin n) ℝ)
    (hS : (a : MvPowerSeries (Fin n) ℝ) * S = p) :
    mixedPartial l (fun x ↦ eval x p / eval x a) 0 = (seriesPartial l S).constantCoeff := by
  induction l generalizing p a S with
  | nil =>
    have H := congrArg MvPowerSeries.constantCoeff hS
    rw [map_mul, eval_origin_series, eval_origin_series] at H
    change eval 0 p / eval 0 a = S.constantCoeff
    exact (div_eq_iff (ha 0)).mpr (by rw [← H, mul_comm])
  | cons i l ih =>
    rw [mixedPartial, quotient_partial p a ha i, seriesPartial]
    apply ih
    · intro x
      simp [ha x]
    · have h := congrArg (MvPowerSeries.pderiv i) hS
      rw [Derivation.leibniz, MvPowerSeries.pderiv_coe, MvPowerSeries.pderiv_coe] at h
      simp only [smul_eq_mul] at h
      have coesub (b c : MvPolynomial (Fin n) ℝ) : ((b-c : MvPolynomial (Fin n) ℝ) : MvPowerSeries (Fin n) ℝ) = b-c :=
        MvPolynomial.coeToMvPowerSeries.ringHom.map_sub b c
      simp only [coesub, MvPolynomial.coe_mul, MvPolynomial.coe_pow]
      rw [← h, ← hS]
      ring

/-- A low ordinary Taylor coefficient times its exact multiplicity is the mixed derivative.
The conclusion uses the usual iterated coordinate components of the Fréchet derivative. -/
theorem mixedPartial_quotientJet {n q : ℕ} (p a : MvPolynomial (Fin n) ℝ)
    (ha : ∀ x, eval x a ≠ 0) (l : List (Fin n)) (hl : (partialExponent l).degree ≤ q) :
    let j := quotientJetEquiv (q := q) (a : MvPowerSeries (Fin n) ℝ)
      (eval_origin_series a ▸ ha 0) (finiteJet n q (p : MvPowerSeries (Fin n) ℝ))
    mixedPartial l (fun x ↦ eval x p / eval x a) 0 =
      (partialMultiplicity l 0 : ℝ) * j.val.coeff (partialExponent l) := by
  intro j
  let A := (a : MvPowerSeries (Fin n) ℝ)
  let N := (p : MvPowerSeries (Fin n) ℝ)
  have hA : A.constantCoeff ≠ 0 := (eval_origin_series a).trans_ne (ha 0)
  rw [mixedPartial_rational l p a ha (A⁻¹*N) (by
    change A * (A⁻¹*N) = N
    rw [← mul_assoc,MvPowerSeries.mul_inv_cancel _ hA,one_mul]),
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, seriesPartial_coeff, zero_add]
  congr 1
  let e := partialExponent l
  let t := finiteJet n q N
  change MvPowerSeries.coeff e (A⁻¹*N) =
    ((A⁻¹*(t.val : MvPowerSeries (Fin n) ℝ)).truncTotal (q+1)).coeff e
  have hd : e.degree < q+1 := Nat.lt_succ_of_le hl
  rw [MvPowerSeries.coeff_truncTotal _ hd,
    ← MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul A⁻¹ N hd,
    ← MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul A⁻¹ (t.val : MvPowerSeries (Fin n) ℝ) hd]
  rw [show (t.val : MvPowerSeries (Fin n) ℝ).truncTotal (q+1) = t.val from
    congrArg Subtype.val (finiteJet_coe t)]
  rfl

end OptimalConvergenceRates.AverageCase.Kostlan
