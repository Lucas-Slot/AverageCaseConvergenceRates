import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledGraphInverse
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TerminalParentGraph

/-! The terminal surface in sampled product coordinates. The inverse
Schur complement preserves the linear soft and quadratic hard scales
on every prescribed multiple of the target disk. -/

noncomputable section
open Set Metric Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_terminal_graph {k : ℕ} {σ m D J R : ℝ} (hσ : 0 ≤ σ) (hm : 0 ≤ m)
    (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (S : (Fin 2 → ℂ) →L[ℂ] (Fin (2+k) → ℂ)) (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ))
    (hB : ‖B‖ ≤ D) (hsmall : ‖B‖ * m ≤ 1 / 8) (hm' : m ≤ D * σ)
    (hsoft : ∀ v, ‖softProjection k (S v) - (1/2 : ℂ) • v‖ ≤ (1/4 : ℝ) * ‖v‖)
    (hhard : ∀ v, ‖hardProjection k (S v)‖ ≤ m * ‖v‖)
    (hSreal : ∀ v, S (fun i ↦ conj (v i)) = fun i ↦ conj (S v i))
    (hBreal : ∀ v, B (fun i ↦ conj (v i)) = fun i ↦ conj (B v i))
    (o : Fin (2+k) → ℂ) (ho : ‖o‖ ≤ D * σ)
    (hoh : ∀ i : Fin (2+k), 2 ≤ i.val → ‖o i‖ ≤ D * σ^2) (hor : ∀ i, (o i).im = 0)
    (Z : (Fin 2 → ℂ) → (Fin (2+k) → ℂ))
    (hZ : ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ Z z ∧ ‖Z z‖ ≤ J * ‖z‖ ∧
      ∀ i : Fin (2+k), 2 ≤ i.val → ‖Z z i‖ ≤ J * ‖z‖^2)
    (hZr : ∀ z : Fin 2 → ℝ, ‖z‖ ≤ R → ∀ i, (Z (realSlice z) i).im = 0) :
    let A := 8 * (J+D) * (1+D)
    let H := J+D+D*A
    ∃ (x : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (y : (Fin 2 → ℂ) → (Fin k → ℂ)),
      (∀ z, o + S (x z) + hardGraphEmbedding B (y z) = Z z) ∧
      (∀ z, ‖z‖ ≤ R → σ+‖z‖ ≤ 1 → AnalyticAt ℂ x z ∧ AnalyticAt ℂ y z ∧
        ‖x z‖ ≤ A * (σ+‖z‖) ∧ ‖y z‖ ≤ H * (σ+‖z‖)^2) ∧
      ∀ z : Fin 2 → ℝ, ‖z‖ ≤ R → (∀ i, (x (realSlice z) i).im = 0) ∧
        ∀ i, (y (realSlice z) i).im = 0 := by
  intro A H
  obtain ⟨X,Y,hf,hi,hX,hY⟩ := sampled_graph_inverse S B hm hsmall hsoft hhard
  let w (z : Fin 2 → ℂ) := Z z - o
  let x (z : Fin 2 → ℂ) := X (w z)
  let y (z : Fin 2 → ℂ) := Y (w z)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨x,y,?_,?_,?_⟩
  · intro z
    rw [add_assoc,show S (x z) + hardGraphEmbedding B (y z) = w z from hf _]
    dsimp only [w]
    abel
  · intro z hz hsmall'
    have hz' := hZ z hz
    have han : AnalyticAt ℂ w z := hz'.1.sub analyticAt_const
    refine ⟨(X.analyticAt _).comp han, (Y.analyticAt _).comp han, ?_⟩
    let θ := σ + ‖z‖
    have hθ : 0 ≤ θ := add_nonneg hσ (norm_nonneg _)
    have h₁ : ∀ i : Fin (2+k), ‖w z i‖ ≤ (J+D)*θ := by
      intro i
      apply (norm_sub_le (Z z i) (o i)).trans
      apply (add_le_add ((norm_le_pi_norm _ i).trans hz'.2.1) ((norm_le_pi_norm _ i).trans ho)).trans
      dsimp only [θ]
      nlinarith only [mul_nonneg hJ hσ,mul_nonneg hD (norm_nonneg z)]
    have hs : ‖softProjection k (w z)‖ ≤ (J+D)*θ :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg hJ hD) hθ)).mpr
        (fun i ↦ h₁ (Fin.castAdd k i))
    have hh : ‖hardProjection k (w z)‖ ≤ (J+D)*θ^2 := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg hJ hD) (sq_nonneg θ))).mpr
      intro i
      let j := Fin.natAdd 2 i
      have hj : 2 ≤ j.val := by simp [j]
      apply (norm_sub_le (Z z j) (o j)).trans
      apply (add_le_add (hz'.2.2 j hj) (hoh j hj)).trans
      have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z)
        (le_add_of_nonneg_left hσ : ‖z‖ ≤ θ) 2) hJ
      have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ
        (le_add_of_nonneg_right (norm_nonneg z) : σ ≤ θ) 2) hD
      nlinarith only [h₁,h₂]
    have hx : ‖x z‖ ≤ A*θ := by
      apply (hX _).trans
      have hb := mul_le_mul hB (hh.trans (mul_le_mul_of_nonneg_left (sq_le hθ hsmall') (add_nonneg hJ hD)))
        (norm_nonneg _) hD
      apply (mul_le_mul_of_nonneg_left (add_le_add hs hb) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq
      dsimp only [A]
      ring
    refine ⟨hx, (hY _).trans ?_⟩
    have hmθ := hm'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg z)) hD)
    have hh' := mul_le_mul hmθ hx (norm_nonneg _) (mul_nonneg hD hθ)
    apply (add_le_add hh hh').trans_eq
    dsimp only [H]
    ring
  · intro z hz
    apply sampled_graph_inverse_real S B hSreal hBreal hf hi
    intro i
    change (Z (realSlice z) i - o i).im = 0
    rw [sub_im,hZr z hz i,hor i,sub_self]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
