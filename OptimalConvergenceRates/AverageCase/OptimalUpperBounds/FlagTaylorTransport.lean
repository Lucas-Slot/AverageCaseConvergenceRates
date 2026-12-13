import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TranslatedDerivativeTensor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WeightedFlagTranslations

/-! The displacement estimates for the actual gradient, Hessian, and cubic of a
smooth objective, controlled by its fourth derivatives along the sampled segment. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def firstAxis {n : ℕ} (i : Fin n) : Fin 1 → Fin n := fun _ ↦ i

def secondAxes {n : ℕ} (i j : Fin n) : Fin 2 → Fin n := Fin.cons j (firstAxis i)

def thirdAxes {n : ℕ} (i j k : Fin n) : Fin 3 → Fin n := Fin.cons k (secondAxes i j)

theorem flag_taylor_transport {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (δ : Fin n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hfourth : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i : Fin 4 → Fin n, |tensorComponent f i (t • δ)| ≤ B) :
    let l := ∑ j, |δ j|
    let g i := tensorComponent f (firstAxis i)
    let H i j := tensorComponent f (secondAxes i j)
    let T i j k := tensorComponent f (thirdAxes i j k)
    (∀ i, |g i δ| ≤ |g i 0| + (∑ j, |H i j 0| * |δ j|) +
      (∑ j, ∑ k, |T i j k 0| * |δ j| * |δ k|) + B*l^3) ∧
    (∀ i j, |H i j δ| ≤ |H i j 0| + (∑ k, |T i j k 0| * |δ k|) + B*l^2) ∧
    (∀ i j k, |T i j k δ| ≤ |T i j k 0| + B*l) := by
  intro l g H T
  have ht (i j k) (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
      |T i j k (t • δ)| ≤ |T i j k 0| + B*l := by
    simpa only [l,Finset.mul_sum] using tensorComponent_segment_bound hf (thirdAxes i j k) δ
      (fun _ ↦ B) (fun u hu p ↦ hfourth u hu _) h
  have hh (i j) (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
      |H i j (t • δ)| ≤ |H i j 0| + (∑ k, |T i j k 0| * |δ k|) + B*l^2 := by
    have H' := tensorComponent_segment_bound hf (secondAxes i j) δ
      (fun k ↦ |T i j k 0| + B*l) (fun u hu k ↦ ht i j k u hu) h
    apply H'.trans_eq
    simp_rw [add_mul,sum_add_distrib,← Finset.mul_sum]
    change _ = _ + _ + B*l^2
    dsimp only [H]
    ring
  have h1 : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨?_,fun i j ↦ by simpa only [one_smul] using hh i j 1 h1,
    fun i j k ↦ by simpa only [one_smul] using ht i j k 1 h1⟩
  intro i
  have H' := tensorComponent_segment_bound hf (firstAxis i) δ
    (fun j ↦ |H i j 0| + (∑ k, |T i j k 0| * |δ k|) + B*l^2)
    (fun u hu j ↦ hh i j u hu) h1
  simp only [one_smul] at H'
  apply H'.trans_eq
  simp_rw [add_mul,sum_add_distrib,Finset.sum_mul,← Finset.mul_sum]
  have he (j k) : |T i j k 0| * |δ k| * |δ j| = |T i j k 0| * |δ j| * |δ k| := by ring
  simp_rw [he]
  change _ = _ + _ + B*l^3
  dsimp only [g]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
