import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GrowthCertificates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShiftedFactorUnit

/-! The two radial multipliers used on the fixed complex disk in elliptic repair. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticRadialPolynomial (z : Fin 2 → ℂ) : ℂ := z 0^2+z 1^2

theorem ellipticRadialPolynomial_real (x : Fin 2 → ℝ) :
    ellipticRadialPolynomial (realSlice x) = (squaredDistance 0 x : ℂ) := by
  simp [ellipticRadialPolynomial,realSlice,squaredDistance]

theorem ellipticRadialPolynomial_analytic (z : Fin 2 → ℂ) : AnalyticAt ℂ ellipticRadialPolynomial z :=
  (((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).pow 2).add
    (((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).pow 2)

theorem ellipticRadialPolynomial_bound (z : Fin 2 → ℂ) : ‖ellipticRadialPolynomial z‖ ≤ 2*‖z‖^2 := by
  apply (norm_add_le ..).trans
  rw [norm_pow,norm_pow,two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z 0) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z 1) 2)

theorem LocalSquareFactors.elliptic_radial_unit {f : (Fin 2 → ℂ) → ℂ} {m : ℕ} {t B : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (H : LocalSquareFactors f (1/2) 0 B m) :
    LocalSquareFactors (fun z ↦ (1-(t:ℂ)*ellipticRadialPolynomial z)*f z)
      (1/2) 0 (2*max 0 B) (m+1) := by
  have hu (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/2) :
      AnalyticAt ℂ (fun z ↦ 1-(t:ℂ)*ellipticRadialPolynomial z) z ∧
        ‖(1-(t:ℂ)*ellipticRadialPolynomial z)-1‖ ≤ 1/2 := by
    refine ⟨analyticAt_const.sub (analyticAt_const.mul (ellipticRadialPolynomial_analytic z)),?_⟩
    rw [sub_sub_cancel_left,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
    calc t*‖ellipticRadialPolynomial z‖ ≤ 1*(2*(1/2:ℝ)^2) := by
           exact mul_le_mul ht₁ ((ellipticRadialPolynomial_bound z).trans
             (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by norm_num)))
             (norm_nonneg _) zero_le_one
         _ = _ := by norm_num
  have hr (x : Fin 2 → ℝ) (_ : ‖x‖ ≤ 1/2) :
      (1-(t:ℂ)*ellipticRadialPolynomial (realSlice x)).im=0 := by
    simp [ellipticRadialPolynomial_real,Complex.mul_im]
  simpa only [mul_zero] using H.mul_near_one (u := fun z ↦ 1-(t:ℂ)*ellipticRadialPolynomial z)
    le_rfl hu hr

/-- Multiplication by the radial quadratic adds the coordinate times each original square. -/
theorem LocalSquareFactors.elliptic_radial_mul {f : (Fin 2 → ℂ) → ℂ} {m : ℕ} {t B : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (H : LocalSquareFactors f (1/2) 0 B m) :
    LocalSquareFactors (fun z ↦ (t:ℂ)*ellipticRadialPolynomial z*f z) (1/2) 0 B (2*m) := by
  classical
  obtain ⟨u,hu,hs⟩ := H
  let v (k : Fin 2 × Fin m) (z : Fin 2 → ℂ) := (Real.sqrt t:ℂ)*z k.1*u k.2 z
  let e : (Fin 2 × Fin m) ≃ Fin (2*m) := Fintype.equivFinOfCardEq (by simp)
  have hc : ((Real.sqrt t : ℝ):ℂ)^2 = (t:ℂ) := by exact_mod_cast Real.sq_sqrt ht
  refine ⟨fun i ↦ v (e.symm i),?_,?_⟩
  · intro i z hz
    let k := e.symm i
    refine ⟨(analyticAt_const.mul ((ContinuousLinearMap.proj k.1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)).mul
      (hu k.2 z hz).1,?_⟩
    change ‖(Real.sqrt t:ℂ)*z k.1*u k.2 z‖^2 ≤ B
    simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ht]
    refine (mul_le_of_le_one_left (sq_nonneg _) ?_).trans (hu k.2 z hz).2
    exact mul_le_one₀ ht₁ (sq_nonneg _) (pow_le_one₀ (norm_nonneg _)
      ((norm_le_pi_norm z k.1).trans (hz.trans (by norm_num))))
  · intro x hx
    let z := realSlice x
    obtain ⟨hr,he⟩ := hs x hx
    refine ⟨fun i ↦ by simp [v,Complex.mul_im,realSlice,hr],?_⟩
    change (t:ℂ)*ellipticRadialPolynomial z*f z + (0:ℂ) = ∑ i, v (e.symm i) z^2
    change f z+(0:ℂ)=_ at he
    rw [add_zero] at he ⊢
    rw [e.symm.sum_comp (fun i ↦ v i z^2),Fintype.sum_prod_type,he]
    simp only [v,mul_pow,hc,← Finset.mul_sum,Fin.sum_univ_two,ellipticRadialPolynomial]
    ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
