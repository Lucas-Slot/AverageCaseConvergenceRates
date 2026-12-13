import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GluingKernel

/-! Exact positive quadrature for the peak-normalized polynomial kernel. -/

noncomputable section

open Finset MeasureTheory MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds
open QuarticConvergence SphereBallTransfers
open SpherePolynomialQuadrature

def peakZonalRoot {n : ℕ} (l m : ℕ) (v : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  C ((2*(l:ℝ)+1)⁻¹^(2*m)) * sphereDirichletZonalRoot (2*m) l v

theorem peakZonalRoot_degree {n : ℕ} (l m : ℕ) (v : Fin n → ℝ) :
    (peakZonalRoot l m v).totalDegree ≤ 2*m*l := by
  apply (totalDegree_mul ..).trans
  simpa using sphereDirichletZonalRoot_totalDegree_le (2*m) l v

theorem eval_peakZonalRoot {n : ℕ} (l m : ℕ) (v x : Fin n → ℝ) :
    eval x (peakZonalRoot l m v) = ((peakKernel l).eval (∑ i, v i * x i))^(2*m) := by
  simp [peakZonalRoot, eval_sphereDirichletZonalRoot, peakKernel_eval, div_eq_inv_mul, mul_pow]

private theorem peakZonalRoot_sq {n : ℕ} (l m : ℕ) (v x : Fin n → ℝ) :
    (eval x (peakZonalRoot l m v))^2 = (2*(l:ℝ)+1)⁻¹^(4*m) *
      eval v (sphereDirichletZonalKernel (2*m) l x) := by
  rw [eval_sphereDirichletZonalKernel_comm, eval_sphereDirichletZonalKernel, eval_peakZonalRoot,
    ← pow_mul, peakKernel_eval, div_eq_inv_mul, mul_pow]
  congr 2 <;> omega

/-- All centers have the same discrete mass. The lower bound is uniform in
the bandwidth and kernel power, with dimension equal to that of the sphere. -/
theorem exists_peakQuadrature {n : ℕ} (hn : 3 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ {l m : ℕ}, 1 ≤ l → 1 ≤ m → ∃ (N : ℕ)
      (w : Fin N → ℝ) (v : Fin N → sphereSet n) (Z : ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ c / ((8*l*m:ℕ):ℝ)^(n-1) ≤ Z ∧
      ∀ x : sphereSet n, ∑ i, w i * (eval x.val (peakZonalRoot l m (v i).val))^2 = Z := by
  obtain ⟨c,hc,hmass⟩ := powered_kernel_mass_lower hn
  refine ⟨c,hc,?_⟩
  intro l m hl hm
  obtain ⟨x₀,hx₀⟩ := sphereSet_nonempty (by omega : 0 < n)
  let xbase : sphereSet n := ⟨x₀,hx₀⟩
  let L := 2*(2*m*l)
  obtain ⟨N,⟨Q⟩⟩ := SpherePolynomialQuadrature.exists_exact n L (by omega)
  let a := (2*(l:ℝ)+1)⁻¹^(4*m)
  let Z := a * continuousZonalKernelMass (2*m) l xbase.val
  refine ⟨N,Q.weight,Q.node,Z,Q.weight_nonneg,Q.sum_weight_eq_one (by omega),?_,?_⟩
  · apply (hmass hl hm xbase).trans_eq
    change _ = a * ∫ v : sphereSet n, eval v.val (sphereDirichletZonalKernel (2*m) l xbase.val)
      ∂normalizedSphereMeasure n
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    rw [← peakZonalRoot_sq l m v.val xbase.val, eval_peakZonalRoot, ← pow_mul]
    congr 1 <;> omega
  · intro x
    simp_rw [peakZonalRoot_sq]
    calc _ = a * ∑ i, Q.weight i * eval (Q.node i).val (sphereDirichletZonalKernel (2*m) l x.val) := by
           rw [mul_sum]
           apply sum_congr rfl
           intro i _
           dsimp [a]
           ring
         _ = a * continuousZonalKernelMass (2*m) l x.val := by
           rw [Q.exact _ (sphereDirichletZonalKernel_totalDegree_le ..)]
           rfl
         _ = Z := congrArg (a * ·) (continuousZonalKernelMass_eq_on_sphere (by omega) _ _ x xbase)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
