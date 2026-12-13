import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HomogeneousWiener
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerEvaluation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnalyticCaps
import Mathlib.Analysis.Polynomial.Fourier

/-! Binary Taylor rows as homogeneous Wiener polynomials. Parseval on the
unit circle bounds every coefficient using only the diagonal Taylor estimate. -/

noncomputable section
open Set Metric Complex Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def firstMultiplicity {k : ℕ} (s : Fin k → Fin 2) : ℕ := (univ.filter fun i ↦ s i=0).card

theorem firstMultiplicity_le {k : ℕ} (s : Fin k → Fin 2) : firstMultiplicity s ≤ k := by
  simpa [firstMultiplicity] using Finset.card_le_card (filter_subset (fun i ↦ s i=0) univ)

theorem binary_product {K : Type*} [CommMonoid K] {k : ℕ} (s : Fin k → Fin 2) (z : Fin 2 → K) :
    ∏ j, z (s j) = z 0 ^ firstMultiplicity s * z 1 ^ (k-firstMultiplicity s) := by
  let p (i : Fin k) := s i=0
  have hh (i : Fin k) : z (s i) = if p i then z 0 else z 1 := by
    dsimp [p]
    generalize s i=j
    fin_cases j <;> simp
  simp_rw [hh]
  rw [Finset.prod_ite]
  simp only [prod_const]
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) p
  simp only [card_univ,Fintype.card_fin] at hc
  change _^_ * _^_ = _^(univ.filter p).card * _^(k-(univ.filter p).card)
  congr 2
  omega

def binaryRow {K : Type*} [Semiring K] {k : ℕ} (c : (Fin k → Fin 2) → K) : K[X] :=
  ∑ s, monomial (firstMultiplicity s) (c s)

theorem binaryRow_degree {K : Type*} [Semiring K] {k : ℕ} (c : (Fin k → Fin 2) → K) :
    (binaryRow c).natDegree ≤ k :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ ↦ (natDegree_monomial_le ..).trans (firstMultiplicity_le s)

def binaryTensorColumn {k : ℕ} (A : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Fin 2 → ℂ) ℂ)
    (s : Fin k → Fin 2) : ℂ := A (fun j ↦ Pi.single (s j) 1)

theorem binaryTensor_expansion {k : ℕ} (A : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Fin 2 → ℂ) ℂ)
    (z : Fin 2 → ℂ) : A (fun _ ↦ z) =
      ∑ s, binaryTensorColumn A s * (z 0^firstMultiplicity s*z 1^(k-firstMultiplicity s)) := by
  let G (_ : Fin k) (i : Fin 2) : Fin 2 → ℂ := z i • Pi.single i 1
  have he (j : Fin k) : z = ∑ i, G j i := by
    funext l
    simp [G,Finset.sum_apply,Pi.single_apply]
  calc _ = A (fun j ↦ ∑ i, G j i) := congrArg A (funext he)
       _ = ∑ s : Fin k → Fin 2, A (fun j ↦ G j (s j)) := A.toMultilinearMap.map_sum G
       _ = _ := by
         apply sum_congr rfl
         intro s _
         rw [← binary_product s z,mul_comm]
         exact A.toMultilinearMap.map_smul_univ (fun j ↦ z (s j)) _

theorem binaryRow_chart {k : ℕ} (A : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Fin 2 → ℂ) ℂ) (z : ℂ) :
    (binaryRow (binaryTensorColumn A)).eval z = A (fun _ ↦ ![z,1]) := by
  simp [binaryRow,binaryTensor_expansion,Polynomial.eval_finsetSum]

theorem realRow_coeff {k : ℕ} (c : (Fin k → Fin 2) → ℂ) (i : ℕ) :
    (binaryRow fun s ↦ (c s).re).coeff i = ((binaryRow c).coeff i).re := by
  simp only [binaryRow,finsetSum_coeff,coeff_monomial,Complex.re_sum]
  apply sum_congr rfl
  intro s _
  split <;> simp

theorem realRow_wiener_value {k : ℕ} (A : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Fin 2 → ℂ) ℂ)
    (x : Fin 2 → ℝ) (hx : ‖((x 0:ℂ),(x 1:ℂ))‖ ≤ 1) :
    wienerEval (homogeneousWiener k (binaryRow fun s ↦ (binaryTensorColumn A s).re)) (x 0,x 1) =
      ((A (fun _ ↦ fun i ↦ (x i:ℂ))).re : ℂ) := by
  rw [binaryTensor_expansion,← wienerCharacter_eval _ hx]
  simp only [binaryRow,map_sum,homogeneousWiener_monomial,map_smul,Complex.re_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro s _
  simp only [wienerCharacter,coefficientSeriesLift_monomial,bidiskMonomial,Complex.real_smul]
  simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

theorem circle_coefficient_bound (p : ℂ[X]) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : ℂ, ‖z‖=1 → ‖p.eval z‖ ≤ M) (i : ℕ) : ‖p.coeff i‖ ≤ M := by
  by_cases hi : i ∈ p.support
  · have hs := Finset.single_le_sum (f := fun j ↦ ‖p.coeff j‖^2) (fun j _ ↦ sq_nonneg _) hi
    rw [p.sum_sq_norm_coeff_eq_circleAverage] at hs
    have hh : Real.circleAverage (fun z ↦ ‖p.eval z‖^2) 0 1 ≤ M^2 := by
      apply Real.circleAverage_mono_on_of_le_circle
      · exact (p.continuous.norm.pow 2).continuousOn.circleIntegrable'
      · intro z hz
        exact pow_le_pow_left₀ (norm_nonneg _) (h z (by simpa using hz)) _
    nlinarith
  · simp [Polynomial.notMem_support_iff.mp hi,hM]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
