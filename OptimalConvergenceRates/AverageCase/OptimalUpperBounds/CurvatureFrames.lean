import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DirectionalCurvature
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Rotating a physical curvature direction onto the last axis. The complex
coordinate maps on supremum-norm balls have dimension-only bounds. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev RealRotation (n : ℕ) := EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)

def realRotationFrame {n : ℕ} (Q : RealRotation n) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans Q.toLinearEquiv).trans
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))

def rotationMatrix {n : ℕ} (Q : RealRotation n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ Q (EuclideanSpace.single j 1) i

def complexRotation {n : ℕ} (Q : RealRotation n) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ((rotationMatrix Q).map Complex.ofRealHom).mulVecLin.toContinuousLinearMap

theorem rotationMatrix_bound {n : ℕ} (Q : RealRotation n) (i j : Fin n) :
    |rotationMatrix Q i j| ≤ 1 := by
  apply (PiLp.norm_apply_le (Q (EuclideanSpace.single j 1)) i).trans
  rw [Q.norm_map,PiLp.norm_single,norm_one]

theorem complexRotation_bound {n : ℕ} (Q : RealRotation n) (z : Fin n → ℂ) :
    ‖complexRotation Q z‖ ≤ (n:ℝ)*‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (n:ℝ)*‖z‖)).mpr
  intro i
  change ‖∑ j, (rotationMatrix Q i j:ℂ)*z j‖ ≤ _
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _j : Fin n, ‖z‖ := by
        apply sum_le_sum
        intro j _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (rotationMatrix_bound Q i j)).trans (norm_le_pi_norm z j)
       _ = _ := by simp

theorem realRotationFrame_apply {n : ℕ} (Q : RealRotation n) (z : Fin n → ℝ) (i : Fin n) :
    realRotationFrame Q z i = ∑ j, rotationMatrix Q i j*z j := by
  have he : z = ∑ j, z j • Pi.single j (1:ℝ) := by ext k; simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_comm]
  rfl

theorem complexRotation_real {n : ℕ} (Q : RealRotation n) (z : Fin n → ℝ) :
    complexRotation Q (fun i ↦ (z i:ℂ)) = fun i ↦ (realRotationFrame Q z i:ℂ) := by
  ext i
  change (∑ j, (rotationMatrix Q i j:ℂ)*(z j:ℂ)) = _
  rw [realRotationFrame_apply]
  push_cast
  rfl

private theorem toEuclidean_bound {n : ℕ} {v : Fin n → ℝ} (hv : ‖v‖ ≤ 1) :
    ‖WithLp.toLp 2 v‖ ≤ (n:ℝ)+1 := by
  rw [EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_left (by positivity)).mpr
  have H (i : Fin n) : ‖v i‖^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm v i).trans hv) 2
  calc _ ≤ ∑ _i : Fin n, (1:ℝ) := sum_le_sum fun i _ ↦ H i
       _ ≤ _ := by simp; nlinarith [sq_nonneg (n:ℝ)]

/-- The selected vertical column is a positive multiple of the physical
curvature direction. Normalizing the Euclidean vector loses at most the
square of a dimension constant in the directional second coefficient. -/
theorem rotation_of_curvature {n : ℕ} (p : FormalMultilinearSeries ℂ (Fin (n+1) → ℂ) ℂ)
    {v : Fin (n+1) → ℝ} (hv : ‖v‖ ≤ 1) {m : ℝ} (hm : 0 < m)
    (hcurv : m ≤ directionalCoeff p (fun i ↦ (v i:ℂ)) 2) :
    ∃ Q : RealRotation (n+1), m/((n:ℝ)+2)^2 ≤
      directionalCoeff p (complexRotation Q (Pi.single (Fin.last n) 1)) 2 := by
  let V := WithLp.toLp 2 v
  have hn : V ≠ 0 := by
    intro hz
    have hz' : v = 0 := congrArg WithLp.ofLp hz
    subst v
    have H := (hm.trans_le hcurv).ne'
    apply H
    change ((p 2) (fun _ ↦ (0 : Fin (n+1) → ℂ))).re = 0
    exact congrArg Complex.re ((p 2).toMultilinearMap.map_coord_zero (m := fun _ ↦ (0 : Fin (n+1) → ℂ)) (0 : Fin 2) rfl)
  have hnorm := norm_pos_iff.mpr hn
  let e := EuclideanSpace.single (Fin.last n) (1:ℝ)
  let u := ‖V‖⁻¹ • V
  have h₁ : ‖e‖ = ‖u‖ := by simp [e,u,PiLp.norm_single,norm_smul,Real.norm_of_nonneg,hn]
  let Q : RealRotation (n+1) := (ℝ ∙ (e-u))ᗮ.reflection
  have hQ : Q e = u := Submodule.reflection_sub h₁
  have hcol : complexRotation Q (Pi.single (Fin.last n) 1) = ((‖V‖⁻¹:ℝ):ℂ) • (fun i ↦ (v i:ℂ)) := by
    have H := complexRotation_real Q (Pi.single (Fin.last n) 1)
    have hsing : (fun i : Fin (n+1) ↦ (((Pi.single (Fin.last n) (1:ℝ) : Fin (n+1) → ℝ) i):ℂ)) = Pi.single (Fin.last n) 1 := by
      ext i
      by_cases h : Fin.last n = i <;> simp [Pi.single_apply,h]
    rw [hsing] at H
    rw [H]
    funext i
    have he := congrArg (fun z : EuclideanSpace ℝ (Fin (n+1)) ↦ z i) hQ
    change realRotationFrame Q (Pi.single (Fin.last n) 1) i = ‖V‖⁻¹*v i at he
    simp [he,Pi.smul_apply,smul_eq_mul]
  refine ⟨Q,?_⟩
  rw [hcol,directionalCoeff_smul]
  have hV : ‖V‖ ≤ (n:ℝ)+2 := by have H := toEuclidean_bound hv; push_cast at H; change ‖V‖ ≤ _ at H; linarith
  calc _ ≤ m/‖V‖^2 := div_le_div_of_nonneg_left hm.le (sq_pos_of_pos hnorm)
                         (pow_le_pow_left₀ hnorm.le hV 2)
       _ ≤ _ := by rw [inv_pow, ← div_eq_mul_inv]; exact div_le_div_of_nonneg_right hcurv (sq_nonneg _)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
