import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCubicSquareReduction
import Mathlib.Analysis.Analytic.Constructions

/-! The four quadratic factors as explicit coefficient functions on the
complex coefficient space of a monic quartic and four cubics. -/

noncomputable section

open Polynomial Set Metric
open scoped Quaternion

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

section Field

variable {K : Type*} [Field K]

def productStar (a b : Fin 4 → K) : Fin 4 → K :=
  Quaternion.equivTuple K (((Quaternion.equivTuple K).symm a)*star ((Quaternion.equivTuple K).symm b))

theorem productStar_formula (a b : Fin 4 → K) : productStar a b =
    ![a ⬝ᵥ b, -a 0*b 1+a 1*b 0-a 2*b 3+a 3*b 2,
      -a 0*b 2+a 2*b 0-a 3*b 1+a 1*b 3, -a 0*b 3+a 3*b 0-a 1*b 2+a 2*b 1] := by
  ext i
  fin_cases i <;> simp [productStar,Quaternion.equivTuple,QuaternionAlgebra.equivTuple,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    dotProduct,Fin.sum_univ_four] <;> ring

def quadraticCoefficients (p : Fin 4 → K) (r : Fin 4 → Fin 4 → K) : Fin 3 → Fin 4 → K :=
  let t := quotientZero p r
  let a := remainderOne p r
  let b := remainderZero p r
  ![productStar t b+Pi.single 0 (a ⬝ᵥ a),productStar (r 3) b+productStar t a,
    productStar (r 3) a]

private theorem quadratic_product_coordinates (s t a b : Fin 4 → K) (d : K) (i : Fin 4) :
    let q := (Quaternion.equivTuple K).symm
    let W := horizontalQuaternionLinear (q s) (q t)*star (horizontalQuaternionLinear (q a) (q b))+
      ((C d : K[X]):ℍ[K[X]])
    Quaternion.equivTuple _ W i = C (productStar s a i)*X^2+
C (productStar s b i+productStar t a i)*X+C (productStar t b i+(Pi.single 0 d : Fin 4 → K) i) := by
  intro q W
  fin_cases i <;> simp [W,q,horizontalQuaternionLinear,productStar,
    Quaternion.equivTuple,QuaternionAlgebra.equivTuple,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul,Pi.single_apply] <;> ring

theorem quadraticVector_coordinates (p : Fin 4 → K) (r : Fin 4 → Fin 4 → K) (i : Fin 4) :
    let w := quadraticCoefficients p r
    Quaternion.equivTuple _ (quadraticVector p r) i = C (w 2 i)*X^2+C (w 1 i)*X+C (w 0 i) := by
  intro w
  let a := remainderOne p r
  have hd : Quaternion.normSq ((Quaternion.equivTuple K).symm a) = a ⬝ᵥ a := by
    simp [Quaternion.equivTuple,QuaternionAlgebra.equivTuple,Quaternion.normSq_def',dotProduct,
      Fin.sum_univ_four,pow_two]
  dsimp only [quadraticVector]
  rw [hd]
  exact quadratic_product_coordinates (r 3) (quotientZero p r) a (remainderZero p r) _ i

/-- An exact sum of squares in every horizontal slice. -/
theorem quadraticCoefficients_square {p : Fin 4 → K} {r : Fin 4 → Fin 4 → K}
    (hd : quartic p ∣ Quaternion.normSq (cubicVector r)) (h₃ : leading r ≠ 0) (x : K) :
    let w := quadraticCoefficients p r
    ∑ i, (w 2 i*x^2+w 1 i*x+w 0 i)^2 = scalar p r*(quartic p).eval x := by
  intro w
  have he (i : Fin 4) := congrArg (Polynomial.eval x) (quadraticVector_coordinates p r i)
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at he
  have h := congrArg (Polynomial.eval x) (quadraticVector_norm hd h₃)
  rw [Quaternion.normSq_def',eval_mul,eval_C] at h
  simp only [eval_add,eval_pow] at h
  rw [Fin.sum_univ_four]
  simp only [w,← he]
  exact h

end Field

abbrev FiniteCoefficients (ι : Type*) := (Fin 4 → ℂ) × (Fin 4 → ι → ℂ)

abbrev Coefficients := FiniteCoefficients (Fin 4)

variable {ι : Type*} [Fintype ι]

theorem analytic_dot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
    {a b : E → ι → ℂ} (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) :
    AnalyticAt ℂ (fun y ↦ a y ⬝ᵥ b y) z := by
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ (analyticAt_pi_iff.mp ha i).mul (analyticAt_pi_iff.mp hb i)

private theorem analytic_productStar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
    {a b : E → Fin 4 → ℂ} (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) :
    AnalyticAt ℂ (fun y ↦ productStar (a y) (b y)) z := by
  have h₁ := analyticAt_pi_iff.mp ha
  have h₂ := analyticAt_pi_iff.mp hb
  have hd := analytic_dot ha hb
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · simpa [productStar_formula] using hd
  all_goals simp [productStar_formula] <;> fun_prop (disch := assumption)

theorem leading_analytic (z : FiniteCoefficients ι) : AnalyticAt ℂ (fun v : FiniteCoefficients ι ↦ leading v.2) z := by
  have hr := analyticAt_pi_iff.mp ((ContinuousLinearMap.snd ℂ _ _).analyticAt z) (3:Fin 4)
  exact analytic_dot hr hr

theorem input_row (z : FiniteCoefficients ι) (k : Fin 4) :
    AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ w.2 k) z :=
  analyticAt_pi_iff.mp ((ContinuousLinearMap.snd ℂ _ _).analyticAt z) k

theorem input_coeff (z : FiniteCoefficients ι) (k : Fin 4) :
    AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ w.1 k) z :=
  analyticAt_pi_iff.mp ((ContinuousLinearMap.fst ℂ _ _).analyticAt z) k

private theorem middle_analytic (z : FiniteCoefficients ι) :
    AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ middle w.1 w.2) z :=
  (analyticAt_const.mul (analytic_dot (input_row z 3) (input_row z 2))).sub
    ((leading_analytic z).mul (input_coeff z 3))

private theorem constant_analytic (z : FiniteCoefficients ι) :
    AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ constant w.1 w.2) z :=
  (((analytic_dot (input_row z 2) (input_row z 2)).add
    (analyticAt_const.mul (analytic_dot (input_row z 3) (input_row z 1)))).sub
    ((middle_analytic z).mul (input_coeff z 3))).sub ((leading_analytic z).mul (input_coeff z 2))

theorem division_rows_analytic {z : FiniteCoefficients ι} (hz : leading z.2 ≠ 0) :
    AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ quotientZero w.1 w.2) z ∧
    AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ remainderOne w.1 w.2) z ∧
    AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ remainderZero w.1 w.2) z := by
  have U : AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ linearCoeff w.1 w.2) z :=
    (middle_analytic z).div (leading_analytic z) hz
  have V : AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ constantCoeff w.1 w.2) z :=
    (constant_analytic z).div (leading_analytic z) hz
  have T : AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ quotientZero w.1 w.2) z :=
    analyticAt_pi_iff.mpr (fun i ↦ (analyticAt_pi_iff.mp (input_row z 2) i).sub
      (U.mul (analyticAt_pi_iff.mp (input_row z 3) i)))
  refine ⟨T,analyticAt_pi_iff.mpr (fun i ↦ ?_),analyticAt_pi_iff.mpr (fun i ↦ ?_)⟩
  · exact ((analyticAt_pi_iff.mp (input_row z 1) i).sub
      (V.mul (analyticAt_pi_iff.mp (input_row z 3) i))).sub (U.mul (analyticAt_pi_iff.mp T i))
  · exact (analyticAt_pi_iff.mp (input_row z 0) i).sub (V.mul (analyticAt_pi_iff.mp T i))

theorem scalar_analytic {z : FiniteCoefficients ι} (hz : leading z.2 ≠ 0) :
    AnalyticAt ℂ (fun w : FiniteCoefficients ι ↦ scalar w.1 w.2) z :=
  (analytic_dot (division_rows_analytic hz).2.1 (division_rows_analytic hz).2.1).mul (leading_analytic z)

theorem analytic_three_rows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
    {a b c : E → ι → ℂ} (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z)
    (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun w ↦ ![a w,b w,c w]) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private theorem analytic_single_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
    {d : E → ℂ} (hd : AnalyticAt ℂ d z) :
    AnalyticAt ℂ (fun w ↦ Pi.single (0:Fin 4) (d w) : E → Fin 4 → ℂ) z := by
  let L := ContinuousLinearMap.single ℂ (fun _ : Fin 4 ↦ ℂ) 0
  exact (L.analyticAt (d z)).comp hd

private theorem analytic_quadratic_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} {s t a b : E → Fin 4 → ℂ} (hs : AnalyticAt ℂ s z) (ht : AnalyticAt ℂ t z)
    (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) :
    AnalyticAt ℂ (fun w ↦ ![productStar (t w) (b w)+Pi.single 0 (a w ⬝ᵥ a w),
      productStar (s w) (b w)+productStar (t w) (a w), productStar (s w) (a w)]) z := by
  apply analytic_three_rows
  · exact (analytic_productStar ht hb).add (analytic_single_zero (analytic_dot ha ha))
  · exact (analytic_productStar hs hb).add (analytic_productStar ht ha)
  · exact analytic_productStar hs ha

/-- All reduced coefficients and their common scalar are holomorphic wherever
the leading sum of squares of the cubic terms is nonzero. -/
theorem quadraticCoefficients_analytic {z : Coefficients} (hz : leading z.2 ≠ 0) :
    AnalyticAt ℂ (fun v : Coefficients ↦ scalar v.1 v.2) z ∧
    AnalyticAt ℂ (fun v : Coefficients ↦ quadraticCoefficients v.1 v.2) z := by
  obtain ⟨T,A,B⟩ := division_rows_analytic hz
  constructor
  · exact (analytic_dot A A).mul (leading_analytic z)
  · exact analytic_quadratic_formula (input_row z 3) T A B

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
