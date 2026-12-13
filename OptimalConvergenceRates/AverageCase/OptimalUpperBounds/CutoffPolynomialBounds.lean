import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ScaleBudgets

/-! Uniform polynomial estimates in a cutoff degree. The index may include
the objective, parent, frame, and all its bounded physical parameters. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def CutoffPolynomialBound {ι : Type*} (N : ι → ℕ) (f : ι → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ i, |f i| ≤ C*(N i+2 : ℝ)^d

namespace CutoffPolynomialBound

variable {ι : Type*} {N : ι → ℕ} {f g : ι → ℝ}

theorem bounded {B : ℝ} (h : ∀ i, |f i| ≤ B) : CutoffPolynomialBound N f :=
  ⟨1+|B|,0,by positivity,fun i ↦ (h i).trans (by simp; linarith only [le_abs_self B])⟩

theorem of_nonnegative {B : ℝ} (h : ∀ i, 0 ≤ f i) (h' : ∀ i, f i ≤ B) : CutoffPolynomialBound N f :=
  bounded (B := B) fun i ↦ by rw [abs_of_nonneg (h i)]; exact h' i

theorem const (N : ι → ℕ) (a : ℝ) : CutoffPolynomialBound N (fun _ ↦ a) :=
  bounded fun _ ↦ le_rfl

theorem degree (N : ι → ℕ) : CutoffPolynomialBound N (fun i ↦ (N i+2 : ℝ)) :=
  ⟨1,1,zero_lt_one,fun i ↦ by simp [abs_of_nonneg (by positivity : 0 ≤ (N i+2 : ℝ))]⟩

theorem add (hf : CutoffPolynomialBound N f) (hg : CutoffPolynomialBound N g) :
    CutoffPolynomialBound N (fun i ↦ f i+g i) := by
  obtain ⟨C,d,hC,H⟩ := hf
  obtain ⟨D,e,hD,J⟩ := hg
  refine ⟨C+D,d+e,add_pos hC hD,?_⟩
  intro i
  have hn : 1 ≤ (N i+2 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) (N i)]
  have h₁ := (H i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (Nat.le_add_right d e)) hC.le)
  have h₂ := (J i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (Nat.le_add_left e d)) hD.le)
  exact (abs_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem mul (hf : CutoffPolynomialBound N f) (hg : CutoffPolynomialBound N g) :
    CutoffPolynomialBound N (fun i ↦ f i*g i) := by
  obtain ⟨C,d,hC,H⟩ := hf
  obtain ⟨D,e,hD,J⟩ := hg
  refine ⟨C*D,d+e,mul_pos hC hD,?_⟩
  intro i
  rw [abs_mul,pow_add]
  exact (mul_le_mul (H i) (J i) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem pow (hf : CutoffPolynomialBound N f) (k : ℕ) : CutoffPolynomialBound N (fun i ↦ (f i)^k) := by
  obtain ⟨C,d,hC,H⟩ := hf
  refine ⟨C^k,d*k,pow_pos hC k,?_⟩
  intro i
  rw [abs_pow,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (H i) _

theorem max (hf : CutoffPolynomialBound N f) (hg : CutoffPolynomialBound N g) :
    CutoffPolynomialBound N (fun i ↦ Max.max (f i) (g i)) := by
  obtain ⟨C,d,hC,H⟩ := hf
  obtain ⟨D,e,hD,J⟩ := hg
  let a i := C*(N i+2 : ℝ)^d
  let b i := D*(N i+2 : ℝ)^e
  have ha : CutoffPolynomialBound N a := (const N C).mul ((degree N).pow d)
  have hb : CutoffPolynomialBound N b := (const N D).mul ((degree N).pow e)
  obtain ⟨R,k,hR,hk⟩ := ha.add hb
  refine ⟨R,k,hR,?_⟩
  intro i
  apply le_trans _ (hk i)
  have h₁ := (abs_nonneg _).trans (H i)
  have h₂ := (abs_nonneg _).trans (J i)
  have hh : 0 ≤ a i+b i := add_nonneg h₁ h₂
  change |Max.max (f i) (g i)| ≤ |a i+b i|
  rw [abs_of_nonneg hh]
  rcases le_total (f i) (g i) with h|h
  · rw [max_eq_right h]; exact (J i).trans (le_add_of_nonneg_left h₁)
  · rw [max_eq_left h]; exact (H i).trans (le_add_of_nonneg_right h₂)

end CutoffPolynomialBound
end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
