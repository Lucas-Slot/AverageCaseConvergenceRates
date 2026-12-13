import OptimalConvergenceRates.QuarticConvergence.Sphere.Kernel.Repair

/-! Quadrature assembly and repair for center-dependent local SOS approximants. -/

noncomputable section

open Finset MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds
open QuarticConvergence SphereBallTransfers

/-- Combine locally accurate polynomial squares by a polynomial partition of unity.
The residual shift uses the total quadrature weight, uniformly in the number of centers and roots. -/
theorem repair_weighted_local_squares {n : ℕ} (hn : 3 ≤ n) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {N m l D : ℕ} (F : MvPolynomial (Fin n) ℝ)
      (K Q : Fin N → MvPolynomial (Fin n) ℝ) (w : Fin N → ℝ) {Z ε : ℝ},
      0 < Z → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ i, (K i).totalDegree ≤ l) → (∀ i, (Q i).totalDegree ≤ 2*m) →
      (∀ i, SphereSOSMod (Q i) m) → 1 ≤ D → 2*(m+l) ≤ D → F.totalDegree ≤ D →
      (∀ x ∈ sphereSet n, ∑ i, w i * (eval x (K i))^2 = Z) →
      (∀ x ∈ sphereSet n, ∀ i, |(eval x (K i))^2 * (eval x F - eval x (Q i))| ≤ ε) →
      SphereSOSMod (F + C (2*(ε/Z))) (A*D) := by
  obtain ⟨A,hA,hrepair⟩ := spherePolynomialKernelRepair hn
  refine ⟨A,hA,?_⟩
  intro N m l D F K Q w Z ε hZ hw hsum hK hQ hsos hD hml hF hmass htail
  let S := ∑ i, C (w i / Z) * (Q i * (K i)^2)
  have hcert : SphereSOSMod S (m+l) := by
    apply sphereSOSMod_finset_sum
    intro i _
    exact (((hsos i).mul_sq (K i)).mono (Nat.add_le_add_left (hK i) m)).nonneg_scale
      (div_nonneg (hw i) hZ.le)
  have hdeg : S.totalDegree ≤ D := by
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul ..).trans
    simp only [totalDegree_C, zero_add]
    apply (totalDegree_mul ..).trans
    have := (totalDegree_pow (K i) 2).trans (Nat.mul_le_mul_left 2 (hK i))
    have := hQ i
    omega
  have herr : sphereSupNorm (F-S) ≤ ε/Z := by
    apply sphereSupNorm_le_of_bound (by omega)
    intro x hx
    have he : Z * eval x (F-S) =
        ∑ i, w i * ((eval x (K i))^2 * (eval x F - eval x (Q i))) := by
      simp only [S, map_sub, map_sum, map_mul, map_pow, eval_C]
      rw [mul_sub, ← hmass x hx, sum_mul]
      rw [hmass x hx, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      field_simp
    rw [le_div_iff₀ hZ, mul_comm, ← abs_of_pos hZ, ← abs_mul, he]
    calc |∑ i, _| ≤ ∑ i, |w i * ((eval x (K i))^2 * (eval x F - eval x (Q i)))| :=
           abs_sum_le_sum_abs .. 
         _ ≤ ∑ i, w i * ε := by
           apply sum_le_sum
           intro i _
           rw [abs_mul, abs_of_nonneg (hw i)]
           exact mul_le_mul_of_nonneg_left (htail x hx i) (hw i)
         _ = ε := by rw [← sum_mul, hsum, one_mul]
  have hr := hasDegreeLinearRepair_of_spherePolynomialKernels (by omega)
    (sphereRestrictionKernelPrincipal_of_three_le hn) hrepair D (F-S) hD
    ((totalDegree_sub ..).trans (max_le hF hdeg))
  have hs : m+l ≤ A*D := calc
    m+l ≤ D := by omega
    _ ≤ A*D := by simpa using Nat.mul_le_mul_right D hA
  have hc : SphereSOSMod (C (2*(ε/Z) - 2*sphereSupNorm (F-S)) : MvPolynomial (Fin n) ℝ) (A*D) :=
    sphereSOSMod_const (by linarith)
  convert (hr.add (hcert.mono hs)).add hc using 1
  simp only [map_sub]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
