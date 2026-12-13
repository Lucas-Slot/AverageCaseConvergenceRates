import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalLocalFactorWiener
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalWienerSquareExtension

/-! Horizontal translation and dilation of the actual monic quartic.
Its transverse coefficients agree with the compressed local Wiener model on
the full complex bidisk. -/

noncomputable section

open Set Metric Polynomial
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

def scaledCoefficients (c σ : ℝ) (a : Fin 4 → ℂ) : Fin 4 → ℂ :=
  let v : ℂ := c
  let t : ℂ := σ
  ![horizontalMonicValue a v/t^4,(4*v^3+a 1+2*v*a 2+3*v^2*a 3)/t^3,
    (6*v^2+a 2+3*v*a 3)/t^2,(4*v+a 3)/t]

theorem scaledCoefficients_eval (c : ℝ) {σ : ℝ} (hσ : 0 < σ) (a : Fin 4 → ℂ) (x : ℂ) :
    (quartic (scaledCoefficients c σ a)).eval x =
      ((σ:ℂ)^4)⁻¹*horizontalMonicValue a ((c:ℂ)+(σ:ℂ)*x) := by
  have hn : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  simp [scaledCoefficients,quartic,cubic,horizontalMonicValue]
  field_simp
  ring

private theorem scaledCoefficients_analytic (c σ : ℝ) (a : Fin 4 → ℂ) :
    AnalyticAt ℂ (scaledCoefficients c σ) a := by
  have h (i : Fin 4) : AnalyticAt ℂ (fun a : Fin 4 → ℂ ↦ a i) a :=
    (ContinuousLinearMap.proj i : (Fin 4 → ℂ) →L[ℂ] ℂ).analyticAt a
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i <;> simp [scaledCoefficients,horizontalMonicValue,div_eq_mul_inv]
  all_goals apply AnalyticAt.mul _ analyticAt_const
  · apply AnalyticAt.add _ ((h 3).mul analyticAt_const)
    apply AnalyticAt.add _ ((h 2).mul analyticAt_const)
    exact (analyticAt_const.add (h 0)).add ((h 1).mul analyticAt_const)
  · apply AnalyticAt.add _ (analyticAt_const.mul (h 3))
    exact (analyticAt_const.add (h 1)).add (analyticAt_const.mul (h 2))
  · exact (analyticAt_const.add (h 2)).add (analyticAt_const.mul (h 3))
  · exact analyticAt_const.add (h 3)

private theorem scaledCoefficients_fixed (c σ : ℝ) (a : Fin 4 → ℂ) (h : ∀ i, conj (a i)=a i)
    (i : Fin 4) : conj (scaledCoefficients c σ a i)=scaledCoefficients c σ a i := by
  fin_cases i <;> simp [scaledCoefficients,horizontalMonicValue,h,map_ofNat]

/-- On a bidisk a monic polynomial with holomorphic transverse coefficients
is determined by its agreement with a Wiener series on the real slice. -/
private theorem monic_wiener_identity (A : BidiskWiener) (p : ℂ → Fin 4 → ℂ) (hp : AnalyticOnNhd ℂ p (ball 0 1))
    (h : ∀ x y : ℝ, ‖x‖ < 1 → ‖y‖ < 1 → wienerEval A (x,y)=(quartic (p y)).eval (x:ℂ)) :
    ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → wienerEval A (x,y)=(quartic (p y)).eval x := by
  let f (z : Fin 2 → ℂ) := wienerEval A (z 0,z 1)
  let g (z : Fin 2 → ℂ) := (quartic (p (z 1))).eval (z 0)
  have hc (z : Fin 2 → ℂ) (i : Fin 2) : AnalyticAt ℂ (fun w : Fin 2 → ℂ ↦ w i) z :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  have hf : AnalyticOnNhd ℂ f (ball 0 1) := fun z hz ↦
    (wienerEval_analytic A (z 0,z 1) (mem_ball_zero_iff.mpr (max_lt
      ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz))
      ((norm_le_pi_norm z 1).trans_lt (mem_ball_zero_iff.mp hz))))).comp
        (f:=fun v : Fin 2 → ℂ ↦ (v 0,v 1)) ((hc z 0).prod (hc z 1))
  have hg : AnalyticOnNhd ℂ g (ball 0 1) := by
    intro z hz
    have H (k : Fin 4) : AnalyticAt ℂ (fun v : Fin 2 → ℂ ↦ p (v 1) k) z :=
      (analyticAt_pi_iff.mp (hp _ (mem_ball_zero_iff.mpr
        ((norm_le_pi_norm z 1).trans_lt (mem_ball_zero_iff.mp hz)))) k).comp
          (f:=fun v : Fin 2 → ℂ ↦ v 1) (hc z 1)
    simp only [g,quartic,cubic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    exact ((hc z 0).pow 4).add (((((H 3).mul ((hc z 0).pow 3)).add
      ((H 2).mul ((hc z 0).pow 2))).add ((H 1).mul (hc z 0))).add (H 0))
  have he := eqOn_polydisk_of_real zero_lt_one hf hg (fun w hw ↦
    h (w 0) (w 1) ((norm_le_pi_norm w 0).trans_lt hw) ((norm_le_pi_norm w 1).trans_lt hw))
  intro x y hx hy
  exact he (mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr
    (fun i ↦ show ‖(![x,y] : Fin 2 → ℂ) i‖ < 1 by fin_cases i <;> assumption)))

variable {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {d : DiskCompression}

def stripCoefficients (P : HorizontalCurvatureQuartic f S d a₄) (σ : ℝ) (ρ : DiskCompression)
    (y : ℂ) := scaledCoefficients P.first.re σ (P.coeff ((σ:ℂ)*(ρ:ℂ)*y))

theorem stripCoefficients_eval (P : HorizontalCurvatureQuartic f S d a₄) {σ : ℝ} (hσ : 0 < σ)
    (ρ : DiskCompression) (x y : ℂ) :
    (quartic (stripCoefficients P σ ρ y)).eval x =
      ((σ:ℂ)^4)⁻¹*horizontalMonicValue (P.coeff ((σ:ℂ)*(ρ:ℂ)*y)) ((P.first.re:ℂ)+(σ:ℂ)*x) :=
  scaledCoefficients_eval _ hσ _ _

/-- Compression of a local square vector at an arbitrary real horizontal center. -/
theorem centered_strip_model {ι : Type*} [Fintype ι] (p : ℂ → Fin 4 → ℂ) (c : ℝ) {σ : ℝ}
    (hp : AnalyticOnNhd ℂ p (ball 0 1))
    (hr : ∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, conj (p (conj y) i)=p y i)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (ρ : DiskCompression) (F : ι → BidiskWiener)
    (hF : ∀ x : Fin 2 → ℝ, ‖x‖ < 1 → normalizedResidual (fun z : Fin 2 → ℂ ↦ horizontalTranslatedMonic p c (z 0,z 1)) σ (realSlice x) =
      ∑ i, (wienerEval (F i) ((x 0:ℂ),(x 1:ℂ)))^2) :
    AnalyticOnNhd ℂ (fun y : ℂ ↦ scaledCoefficients c σ (p ((σ:ℂ)*(ρ:ℂ)*y))) (ball 0 1) ∧
      (∀ y : ℝ, ‖y‖ < 1 → ∀ i, conj (scaledCoefficients c σ (p ((σ:ℂ)*(ρ:ℂ)*y)) i)=scaledCoefficients c σ (p ((σ:ℂ)*(ρ:ℂ)*y)) i) ∧
      ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → wienerEval (wienerThin true ρ (wienerSquareSum F)) (x,y) =
        (quartic (scaledCoefficients c σ (p ((σ:ℂ)*(ρ:ℂ)*y)))).eval x := by
  let T : ℂ := (σ:ℂ)*(ρ:ℂ)
  have hT : ‖T‖ ≤ 1 := by
    rw [show ‖T‖=σ*(ρ:ℝ) by simp [T,Complex.norm_real,Real.norm_of_nonneg hσ.le,Real.norm_of_nonneg ρ.property.1]]
    exact (mul_le_of_le_one_left ρ.property.1 hσ₁).trans ρ.property.2
  have hmem {y : ℂ} (hy : ‖y‖ < 1) : T*y ∈ ball 0 1 :=
    mem_ball_zero_iff.mpr (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hT).trans_lt hy)
  have ha : AnalyticOnNhd ℂ (fun y : ℂ ↦ scaledCoefficients c σ (p ((σ:ℂ)*(ρ:ℂ)*y))) (ball 0 1) := by
    intro y hy
    exact (scaledCoefficients_analytic _ _ _).comp
      ((hp _ (hmem (mem_ball_zero_iff.mp hy))).comp (f:=fun v : ℂ ↦ T*v) (by fun_prop))
  refine ⟨ha,?_,monic_wiener_identity _ _ ha ?_⟩
  · intro y hy i
    apply scaledCoefficients_fixed
    intro k
    have h := hr (T*(y:ℂ)) (mem_ball_zero_iff.mp (hmem (by simpa using hy))).le k
    simpa [T] using h
  · intro x y hx hy
    have hxy : ‖(ρ:ℝ)*y‖ < 1 := by
      rw [norm_mul,Real.norm_of_nonneg ρ.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ρ.property.2).trans_lt hy
    let w : Fin 2 → ℝ := ![x,(ρ:ℝ)*y]
    have hw : ‖w‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr (fun i ↦ by
      fin_cases i <;> first | exact hx | exact hxy)
    have h := hF w hw
    have hx' : ‖(x:ℂ)‖ < 1 := by simpa using hx
    have hy' : ‖(y:ℂ)‖ < 1 := by simpa using hy
    rw [horizontal_thin_eval _ _ hx'.le hy'.le,wienerSquareSum_value _ hx'.le
      (by simpa only [← Complex.ofReal_mul,Complex.norm_real] using hxy.le),scaledCoefficients_eval c hσ]
    simpa [w,normalizedResidual,horizontalTranslatedMonic,
      realSlice,Complex.real_smul,mul_assoc] using h.symm

theorem stripCoefficients_model (P : HorizontalCurvatureQuartic f S d a₄) {σ : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (ρ : DiskCompression) (F : Fin 4 → BidiskWiener)
    (hF : ∀ x : Fin 2 → ℝ, ‖x‖ < 1 → normalizedResidual P.monicAtCenter σ (realSlice x) =
      ∑ i, (wienerEval (F i) ((x 0:ℂ),(x 1:ℂ)))^2) :
    AnalyticOnNhd ℂ (stripCoefficients P σ ρ) (ball 0 1) ∧
      (∀ y : ℝ, ‖y‖ < 1 → ∀ i, conj (stripCoefficients P σ ρ y i)=stripCoefficients P σ ρ y i) ∧
      ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → wienerEval (wienerThin true ρ (wienerSquareSum F)) (x,y) =
        (quartic (stripCoefficients P σ ρ y)).eval x :=
  centered_strip_model P.coeff P.first.re P.analytic (fun y hy ↦ (P.coefficients y hy).2) hσ hσ₁ ρ F hF

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
