import OptimalConvergenceRates.AverageCase.UpperBounds.HighOrderRadial
import OptimalConvergenceRates.AverageCase.UpperBounds.ProjectedFactorSeminormReduction

/-! Uniform high-order radial bounds for centered Bombieri--Weyl unit forms. -/

open Finset Set MvPolynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

theorem sphereRotNorm_sum_le {n : ℕ} (hn : 0 < n) (q : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) :
    sphereRotNorm q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sphereRotNorm q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sphereRotNorm_zero hn]
  | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (sphereRotNorm_add_le hn q (f a) (∑ i ∈ s, f i)).trans
        (add_le_add le_rfl ih)

theorem sphereSupNorm_one {n : ℕ} (hn : 0 < n) :
    sphereSupNorm (1 : MvPolynomial (Fin n) ℝ) = 1 := by
  apply le_antisymm
  · apply sphereSupNorm_le_of_bound hn
    simp
  · obtain ⟨x, hx⟩ := sphereSet_nonempty hn
    simpa using sphereSupNorm_eval_le (1 : MvPolynomial (Fin n) ℝ) x hx

@[simp] theorem sphereRotNorm_C {n : ℕ} (hn : 0 < n) (q : ℕ) (c : ℝ) :
    sphereRotNorm q (C c : MvPolynomial (Fin n) ℝ) = |c| := by
  induction q with
  | zero =>
      change sphereSupNorm (C c : MvPolynomial (Fin n) ℝ) = |c|
      rw [show (C c : MvPolynomial (Fin n) ℝ) = c • 1 by
          rw [MvPolynomial.smul_eq_C_mul]
          simp,
        sphereSupNorm_smul hn, sphereSupNorm_one hn, mul_one]
  | succ q ih =>
      simp [sphereRotNorm, rotationDeriv, ih, sphereRotNorm_zero hn]

def formSphereRotBudget (n D q : ℕ) : ℝ :=
  ∑ a : MonomialIndex n D, sphereRotNorm q (monomial a)

theorem formSphereRotBudget_nonneg {n D q : ℕ} (hn : 0 < n) :
    0 ≤ formSphereRotBudget n D q := by
  unfold formSphereRotBudget
  exact Finset.sum_nonneg fun a _ ↦ sphereRotNorm_nonneg hn q (monomial a)

theorem sphereRotNorm_monomial_le_budget {n D q : ℕ} (hn : 0 < n)
    (a : MonomialIndex n D) :
    sphereRotNorm q (monomial a) ≤ formSphereRotBudget n D q := by
  unfold formSphereRotBudget
  exact Finset.single_le_sum
    (fun b _ ↦ sphereRotNorm_nonneg hn q (monomial b)) (Finset.mem_univ a)

theorem sphereRotNorm_toMvPolynomial_le {n D : ℕ} (hn : 0 < n) (q : ℕ)
    (G : Form n D) :
    sphereRotNorm q G.toMvPolynomial ≤
      G.coeffL1 * formSphereRotBudget n D q := by
  classical
  calc
    sphereRotNorm q G.toMvPolynomial =
        sphereRotNorm q (∑ a, (G a) • monomial a) := by
      congr 1
      simp [Form.toMvPolynomial, MvPolynomial.smul_eq_C_mul]
    _ ≤ ∑ a, sphereRotNorm q ((G a) • monomial a) := by
      simpa using sphereRotNorm_sum_le hn q Finset.univ
        (fun a ↦ (G a) • monomial a)
    _ = ∑ a, |G a| * sphereRotNorm q (monomial a) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [sphereRotNorm_smul hn]
    _ ≤ ∑ a, |G a| * formSphereRotBudget n D q := by
      gcongr with a ha
      exact sphereRotNorm_monomial_le_budget hn a
    _ = G.coeffL1 * formSphereRotBudget n D q := by
      rw [Form.coeffL1, Finset.sum_mul]

theorem abs_spherePolyMin_toMvPolynomial_le_coeffL1 {n D : ℕ} (hn : 0 < n)
    (G : Form n D) : |spherePolyMin G.toMvPolynomial| ≤ G.coeffL1 := by
  obtain ⟨x, hx, hmin⟩ := spherePolyMin_mem hn G.toMvPolynomial
  rw [← hmin]
  exact G.abs_eval_toMvPolynomial_le_coeffL1 x hx

theorem sphereRotNorm_centeredForm_le {n D : ℕ} (hn : 0 < n) (q : ℕ)
    (G : Form n D) :
    sphereRotNorm q
        (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial)) ≤
      G.coeffL1 * (formSphereRotBudget n D q + 1) := by
  have hG := sphereRotNorm_toMvPolynomial_le hn q G
  have hmin := abs_spherePolyMin_toMvPolynomial_le_coeffL1 hn G
  calc
    sphereRotNorm q (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial)) ≤
        sphereRotNorm q G.toMvPolynomial +
          sphereRotNorm q (-C (spherePolyMin G.toMvPolynomial)) := by
      simpa [sub_eq_add_neg] using sphereRotNorm_add_le hn q G.toMvPolynomial
        (-C (spherePolyMin G.toMvPolynomial))
    _ = sphereRotNorm q G.toMvPolynomial + |spherePolyMin G.toMvPolynomial| := by
      rw [sphereRotNorm_neg hn, sphereRotNorm_C hn]
    _ ≤ G.coeffL1 * formSphereRotBudget n D q + G.coeffL1 := add_le_add hG hmin
    _ = G.coeffL1 * (formSphereRotBudget n D q + 1) := by ring

/-- A single positive constant controls all ambient derivatives through order `q` of the
nonnegative radial extension of every centered BW-unit form, at every sphere point. -/
theorem exists_centeredCompactRadialExtension_deriv_bound {n D : ℕ}
    (hn : 0 < n) (q : ℕ) :
    ∃ H : ℝ, 0 < H ∧ ∀ (G : Form n D), G.bwNorm = 1 →
      ∀ j, j ≤ q → ∀ x, x ∈ sphereSet n →
        ‖iteratedFDeriv ℝ j
          (compactRadialExtension
            (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial))) x‖ ≤ H := by
  obtain ⟨K, hK, hradial⟩ :=
    exists_compactRadialExtension_deriv_le_sphereRotNorm_on_sphere hn q
  let R := Form.coefficientRadiusBound n D
  let B := formSphereRotBudget n D q + 1
  let H := K * R * B + 1
  have hR : 0 < R := Form.coefficientRadiusBound_pos n D
  have hB : 0 < B := by
    dsimp [B]
    linarith [formSphereRotBudget_nonneg (D := D) (q := q) hn]
  have hH : 0 < H := by
    dsimp [H]
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    positivity
  refine ⟨H, hH, ?_⟩
  intro G hunit j hj x hx
  have hcoeff : G.coeffL1 ≤ R := by
    calc
      G.coeffL1 ≤ G.bwNorm * R := G.coeffL1_le_bwNorm_mul_coefficientRadiusBound
      _ = R := by rw [hunit, one_mul]
  have hrot : sphereRotNorm q
      (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial)) ≤ R * B := by
    calc
      _ ≤ G.coeffL1 * B := sphereRotNorm_centeredForm_le hn q G
      _ ≤ R * B := mul_le_mul_of_nonneg_right hcoeff hB.le
  calc
    ‖iteratedFDeriv ℝ j
        (compactRadialExtension
          (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial))) x‖ ≤
        K * sphereRotNorm q
          (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial)) :=
      hradial _ j hj x hx
    _ ≤ K * (R * B) := mul_le_mul_of_nonneg_left hrot (zero_le_one.trans hK)
    _ ≤ H := by dsimp [H]; linarith

end OptimalConvergenceRates.AverageCase.UpperBounds
