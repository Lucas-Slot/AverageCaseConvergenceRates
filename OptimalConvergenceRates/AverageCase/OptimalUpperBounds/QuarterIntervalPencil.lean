import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.IntervalMatrixFactors
import Mathlib.Algebra.QuadraticDiscriminant

/-! The interval matrix theorem on the quarter disk covered by the inverse
characteristics. A scalar height may already be included in the constant
coefficient polynomial of the matrix. -/

noncomputable section

open Set Metric Complex Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem quarter_interval_pencil_factors {f : (Fin 2 → ℂ) → ℂ} {h M : ℝ} (hM : 0 ≤ M)
    (d : ℕ) (a b c : ℝ[X]) (da : a.natDegree ≤ 2*d) (db : b.natDegree ≤ 2*d) (dc : c.natDegree ≤ 2*d)
    (hc : ∀ x : ℝ, |x| ≤ 1/4 → 0 ≤ c.eval x)
    (hpos : ∀ x y : ℝ, |x| ≤ 1/4 → 0 ≤ a.eval x+2*b.eval x*y+c.eval x*y^2)
    (hdiag : ∀ x : ℝ, |x| ≤ 1/4 → a.eval x ≤ M^2 ∧ c.eval x ≤ M^2)
    (he : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1/8 → f (realSlice x)+(h : ℂ) =
      ((a.eval (x 0)+2*b.eval (x 0)*x 1+c.eval (x 0)*(x 1)^2 : ℝ) : ℂ)) :
    ∃ m ≤ 8*(d+1), LocalSquareFactors f (1/8) h (32*(M*3^d)^2) m := by
  let T (p : ℝ[X]) := p.comp (C (1/4)*X)
  have hT (p : ℝ[X]) (x : ℝ) : (T p).eval x = p.eval (x/4) := by
    simp [T,eval_comp]
    congr 1
    ring
  have hd (p : ℝ[X]) : (T p).natDegree ≤ p.natDegree := by
    apply natDegree_comp_le.trans
    have H : (C (1/4 : ℝ)*X).natDegree ≤ 1 := by simp
    simpa using Nat.mul_le_mul_left p.natDegree H
  have hq (x : ℝ) (hx : |x| ≤ 1) : |x/4| ≤ 1/4 := by rw [abs_div]; norm_num; linarith
  have hi {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : |x/4| ≤ 1/4 := hq x (abs_le.mpr hx)
  obtain ⟨m,hm,H⟩ := interval_matrix_factors d (T a) (T b) (T c) ((hd _).trans da)
    ((hd _).trans db) ((hd _).trans dc) (fun x hx ↦ by
      simpa only [hT,mul_zero,pow_two,add_zero] using hpos (x/4) 0 (hi hx))
    (fun x hx ↦ by simpa only [hT] using hc _ (hi hx)) (fun x hx ↦ by
      simp only [hT]
      have hd' := discrim_le_zero (a := c.eval (x/4)) (b := 2*b.eval (x/4)) (c := a.eval (x/4))
        (fun y ↦ by simpa only [sq,add_comm,add_assoc,add_left_comm,mul_assoc] using hpos (x/4) y (hi hx))
      dsimp [discrim] at hd'
      nlinarith only [hd']) hM (fun x hx ↦ by simpa only [hT] using hdiag _ (hq x (hx.trans (by norm_num))))
  obtain ⟨u,hu,hu'⟩ := H
  let φ (z : Fin 2 → ℂ) : Fin 2 → ℂ := ![4*z 0,z 1]
  have hφ (z : Fin 2 → ℂ) : AnalyticAt ℂ φ z := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact analyticAt_const.mul ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
    · exact (ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  have hφn (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/8) : ‖φ z‖ ≤ 1/2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)).mpr
    intro i
    fin_cases i
    · change ‖4*z 0‖ ≤ _
      rw [norm_mul]
      norm_num
      linarith only [(norm_le_pi_norm z 0).trans hz]
    · exact (norm_le_pi_norm z 1).trans (hz.trans (by norm_num))
  refine ⟨m,hm,fun i z ↦ u i (φ z),fun i z hz ↦
    ⟨(hu i _ (hφn z hz)).1.comp (f := φ) (hφ z),(hu i _ (hφn z hz)).2⟩,?_⟩
  intro x hx
  let y : Fin 2 → ℝ := ![4*x 0,x 1]
  have hreal : φ (realSlice x) = realSlice y := by ext i; fin_cases i <;> simp [φ,y,realSlice]
  have hy := hφn _ ((norm_realSlice_le x).trans hx)
  rw [hreal,norm_realSlice_eq] at hy
  obtain ⟨hur,hue⟩ := hu' y hy
  refine ⟨fun i ↦ by simpa only [hreal] using! hur i,?_⟩
  simp only [hreal,he x hx]
  have Hreal (p : ℝ[X]) : intervalPolyValue (T p) (4*(x 0 : ℂ)) = ((p.eval (x 0) : ℝ) : ℂ) := by
    rw [show 4*(x 0 : ℂ) = ((4*x 0 : ℝ) : ℂ) by push_cast; rfl,intervalPolyValue_real,hT]
    congr 2
    ring
  simpa [intervalPencilValue,realSlice,y,Hreal] using hue

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
