/-
  OptimalConvergenceRates/AverageCase/SphereGap.lean

  Real-valued sphere SOS hierarchy error and its generic positive-homogeneity properties.
-/
import OptimalConvergenceRates.AverageCase.Kostlan.BombieriWeyl

open MvPolynomial Set

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase

open QuarticConvergence SphereBallTransfers

/-- The error of the order-`s` sphere SOS lower bound. -/
def sphereSOSError {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : ℕ) : ℝ :=
  spherePolyMin p - sSup (sphereSOSFeasible p s)

/-- When the feasible set is nonempty, `sphereSOSError` is exactly the gap from the
repository's `WithBot`-valued sphere SOS bound. -/
theorem sphereSOSBound_eq_sub_sphereSOSError {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : ℕ)
    (h : (sphereSOSFeasible p s).Nonempty) :
    sphereSOSBound p s = (spherePolyMin p - sphereSOSError p s : ℝ) := by
  rw [sphereSOSBound, dite_eq_left h]
  simp [sphereSOSError]

/-- The real sphere-SOS error is nonnegative as soon as the feasible set is nonempty. -/
theorem sphereSOSError_nonneg_of_feasible {n s : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hsphere : (sphereSet n).Nonempty) (hfeasible : (sphereSOSFeasible p s).Nonempty) :
    0 ≤ sphereSOSError p s := by
  unfold sphereSOSError
  exact sub_nonneg.mpr <| csSup_le hfeasible fun l hl ↦
    sphereSOSFeasible_le_spherePolyMin hsphere p s hl

/-- A centered sphere-SOS certificate gives a direct bound on the real-valued error. -/
theorem sphereSOSError_le_of_certificate {n s : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (epsilon : ℝ) (hsphere : (sphereSet n).Nonempty)
    (hcert : SphereSOSMod
      (p - MvPolynomial.C (spherePolyMin p) + MvPolynomial.C epsilon) s) :
    sphereSOSError p s ≤ epsilon := by
  have hfeasible : spherePolyMin p - epsilon ∈ sphereSOSFeasible p s := by
    change SphereSOSMod (p - MvPolynomial.C (spherePolyMin p - epsilon)) s
    convert hcert using 1
    simp only [map_sub]
    ring
  have hle := le_csSup (sphereSOSFeasible_bddAbove hsphere p s) hfeasible
  unfold sphereSOSError
  linarith

/-- Once feasible, the real-valued sphere-SOS error decreases with the hierarchy order. -/
theorem sphereSOSError_antitone_of_feasible {n r s : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hsphere : (sphereSet n).Nonempty) (hr : (sphereSOSFeasible p r).Nonempty)
    (hrs : r ≤ s) : sphereSOSError p s ≤ sphereSOSError p r := by
  have hle : sSup (sphereSOSFeasible p r) ≤ sSup (sphereSOSFeasible p s) :=
    csSup_le_csSup (sphereSOSFeasible_bddAbove hsphere p s) hr
      (fun _ hl ↦ hl.mono hrs)
  unfold sphereSOSError
  linarith

/-- The sphere oscillation of a Kostlan-coordinate form is controlled by twice its ordinary
coefficient `ℓ¹` norm. -/
theorem Kostlan.Form.spherePolyOscillation_toMvPolynomial_le_two_coeffL1
    {n D : ℕ} (hn : 0 < n) (G : Kostlan.Form n D) :
    spherePolyOscillation G.toMvPolynomial ≤ 2 * G.coeffL1 := by
  obtain ⟨xmax, hxmax, hmax⟩ := spherePolyMax_mem hn G.toMvPolynomial
  obtain ⟨xmin, hxmin, hmin⟩ := spherePolyMin_mem hn G.toMvPolynomial
  have hxmaxBound := G.abs_eval_toMvPolynomial_le_coeffL1 xmax hxmax
  have hxminBound := G.abs_eval_toMvPolynomial_le_coeffL1 xmin hxmin
  unfold spherePolyOscillation
  rw [← hmax, ← hmin]
  calc
    MvPolynomial.eval xmax G.toMvPolynomial - MvPolynomial.eval xmin G.toMvPolynomial ≤
        |MvPolynomial.eval xmax G.toMvPolynomial| +
          |MvPolynomial.eval xmin G.toMvPolynomial| := by
      rw [sub_eq_add_neg]
      exact add_le_add (le_abs_self _) (neg_le_abs _)
    _ ≤ G.coeffL1 + G.coeffL1 := add_le_add hxmaxBound hxminBound
    _ = 2 * G.coeffL1 := by ring

/-- Sphere oscillation is therefore linear in the Bombieri--Weyl radius, with a constant
depending only on the fixed dimension and degree. -/
theorem Kostlan.Form.spherePolyOscillation_toMvPolynomial_le_bwNorm
    {n D : ℕ} (hn : 0 < n) (G : Kostlan.Form n D) :
    spherePolyOscillation G.toMvPolynomial ≤
      (2 * Kostlan.Form.coefficientRadiusBound n D) * G.bwNorm := by
  calc
    spherePolyOscillation G.toMvPolynomial ≤ 2 * G.coeffL1 :=
      G.spherePolyOscillation_toMvPolynomial_le_two_coeffL1 hn
    _ ≤ 2 * (G.bwNorm * Kostlan.Form.coefficientRadiusBound n D) := by
      gcongr
      exact G.coeffL1_le_bwNorm_mul_coefficientRadiusBound
    _ = (2 * Kostlan.Form.coefficientRadiusBound n D) * G.bwNorm := by ring

/-- The minimum over the sphere commutes with multiplication by a nonnegative scalar. -/
theorem spherePolyMin_const_mul {n : ℕ} (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    spherePolyMin (C c * p) = c * spherePolyMin p := by
  obtain ⟨xp, hxp, hp⟩ := spherePolyMin_mem hn p
  obtain ⟨xcp, hxcp, hcp⟩ := spherePolyMin_mem hn (C c * p)
  have hu := spherePolyMin_le_eval (C c * p) xp hxp
  have hl := spherePolyMin_le_eval p xcp hxcp
  simp only [map_mul, eval_C] at hu hcp
  rw [hp] at hu
  apply le_antisymm hu
  rw [← hcp]
  exact mul_le_mul_of_nonneg_left hl hc

/-- Feasibility for a positively scaled polynomial is equivalent to feasibility after dividing
the lower value by the scalar. -/
theorem mem_sphereSOSFeasible_const_mul_iff {n s : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {c l : ℝ} (hc : 0 < c) :
    l ∈ sphereSOSFeasible (C c * p) s ↔ l / c ∈ sphereSOSFeasible p s := by
  constructor
  · intro h
    have hscaled := h.nonneg_scale (inv_nonneg.mpr hc.le)
    change SphereSOSMod (p - C (l / c)) s
    convert hscaled using 1
    rw [mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc.ne', C_1, one_mul, ← C_mul]
    congr 2
    rw [div_eq_mul_inv, mul_comm]
  · intro h
    have hscaled := h.nonneg_scale hc.le
    change SphereSOSMod (C c * p - C l) s
    convert hscaled using 1
    rw [mul_sub, ← C_mul]
    congr 2
    field_simp

/-- The feasible-set supremum is positively homogeneous whenever both feasible sets are
nonempty. -/
theorem sSup_sphereSOSFeasible_const_mul {n s : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {c : ℝ} (hc : 0 < c)
    (hpne : (sphereSOSFeasible p s).Nonempty)
    (hcpne : (sphereSOSFeasible (C c * p) s).Nonempty)
    (hsphere : (sphereSet n).Nonempty) :
    sSup (sphereSOSFeasible (C c * p) s) = c * sSup (sphereSOSFeasible p s) := by
  have hpbdd := sphereSOSFeasible_bddAbove hsphere p s
  have hcpbdd := sphereSOSFeasible_bddAbove hsphere (C c * p) s
  apply le_antisymm
  · apply csSup_le hcpne
    intro l hl
    have hdiv := le_csSup hpbdd ((mem_sphereSOSFeasible_const_mul_iff p hc).mp hl)
    have hmul := mul_le_mul_of_nonneg_left hdiv hc.le
    calc
      l = c * (l / c) := by field_simp
      _ ≤ c * sSup (sphereSOSFeasible p s) := hmul
  · have haux : sSup (sphereSOSFeasible p s) ≤
        sSup (sphereSOSFeasible (C c * p) s) / c := by
      apply csSup_le hpne
      intro l hl
      have hscaled : c * l ∈ sphereSOSFeasible (C c * p) s := by
        apply (mem_sphereSOSFeasible_const_mul_iff p hc).mpr
        simpa [hc.ne'] using hl
      have hle := le_csSup hcpbdd hscaled
      rw [mul_comm c l] at hle
      exact (le_div_iff₀ hc).mpr hle
    simpa [mul_comm] using (le_div_iff₀ hc).mp haux

/-- The real sphere-SOS error is positively homogeneous once both feasible sets are nonempty. -/
theorem sphereSOSError_const_mul_of_feasible {n s : ℕ}
    (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) {c : ℝ} (hc : 0 < c)
    (hpne : (sphereSOSFeasible p s).Nonempty)
    (hcpne : (sphereSOSFeasible (C c * p) s).Nonempty) :
    sphereSOSError (C c * p) s = c * sphereSOSError p s := by
  unfold sphereSOSError
  rw [spherePolyMin_const_mul hn p hc.le,
    sSup_sphereSOSFeasible_const_mul p hc hpne hcpne
      (sphereSet_nonempty hn)]
  ring

end AverageCase
end OptimalConvergenceRates

end
