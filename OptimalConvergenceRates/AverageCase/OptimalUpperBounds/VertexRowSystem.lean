import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFrame
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexCorrection

/-! Quantitative inversion of the two center equations on a prescribed disk.
Both the single angular well and the pair of transverse wells use the same
two-dimensional inversion bound. -/

noncomputable section
open Set Metric Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexDet (u v : Fin 2 → ℝ) := u 0 * v 1 - u 1 * v 0

def vertexRowEquiv (u v : Fin 2 → ℝ) (h : vertexDet u v ≠ 0) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := ![vertexDot u z, vertexDot v z]
  invFun z := ![(v 1 * z 0 - u 1 * z 1) / vertexDet u v,
    (u 0 * z 1 - v 0 * z 0) / vertexDet u v]
  map_add' x y := by ext i; fin_cases i <;> simp [vertexDot] <;> ring
  map_smul' t x := by ext i; fin_cases i <;> simp [vertexDot] <;> ring
  left_inv z := by
    ext i
    fin_cases i <;> simp [vertexDot] <;> field_simp [h] <;> unfold vertexDet <;> ring
  right_inv z := by
    ext i
    fin_cases i <;> simp [vertexDot] <;> field_simp [h] <;> unfold vertexDet <;> ring

theorem vertexRow_inverse_bound {u v : Fin 2 → ℝ} {M κ : ℝ} (hκ : 0 < κ)
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hd : κ ≤ |vertexDet u v|) (z : Fin 2 → ℝ) :
    let h := abs_pos.mp (hκ.trans_le hd)
    ‖(vertexRowEquiv u v h).symm z‖ ≤ (2*M/κ) * ‖z‖ := by
  intro h
  have hM := (norm_nonneg u).trans hu
  have hrow (w w' : Fin 2 → ℝ) (hw : ‖w‖ ≤ M) (hw' : ‖w'‖ ≤ M)
      (i j k l : Fin 2) : |(w i*z j - w' k*z l)/vertexDet u v| ≤ (2*M/κ)*‖z‖ := by
    rw [abs_div, div_le_iff₀ (hκ.trans_le hd)]
    apply (abs_sub ..).trans
    rw [abs_mul, abs_mul]
    have hb (a : Fin 2 → ℝ) (ha : ‖a‖ ≤ M) (b c : Fin 2) :
        |a b| * |z c| ≤ M*‖z‖ :=
      mul_le_mul ((norm_le_pi_norm a b).trans ha) (norm_le_pi_norm z c) (abs_nonneg _) hM
    have H := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2*M/κ)*‖z‖)
    have he : (2*M/κ)*‖z‖*κ = 2*M*‖z‖ := by field_simp
    linarith only [H, he, hb w hw i j, hb w' hw' k l]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact hrow v u hv hu 1 0 1 1
  · exact hrow u v hu hv 0 1 0 0

theorem solve_vertex_rows {u v : Fin 2 → ℝ} (F G : (Fin 2 → ℝ) → ℝ)
    {P M κ δ B : ℝ} (hP : 0 ≤ P) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hd : κ ≤ |vertexDet u v|)
    (hsmall : (2*M/κ)*δ ≤ 1/2) (hinit : (2*M/κ)*B ≤ P/2)
    (hF : |F 0| ≤ B) (hG : |G 0| ≤ B)
    (herr : ∀ x ∈ closedBall 0 P, ∀ y ∈ closedBall 0 P,
      |F x-F y-vertexDot u (x-y)| ≤ δ*‖x-y‖ ∧
      |G x-G y-vertexDot v (x-y)| ≤ δ*‖x-y‖) :
    ∃ x ∈ closedBall 0 P, ‖x‖ ≤ 2*((2*M/κ)*B) ∧ F x = 0 ∧ G x = 0 ∧
      ∀ y ∈ closedBall 0 P, F y = 0 → G y = 0 → y = x := by
  let L := vertexRowEquiv u v (abs_pos.mp (hκ.trans_le hd))
  let S (x : Fin 2 → ℝ) := ![F x, G x]
  have hM := (norm_nonneg u).trans hu
  have hI : 0 ≤ 2*M/κ := by positivity
  have hinv (z : Fin 2 → ℝ) := vertexRow_inverse_bound hκ hu hv hd z
  have h₀ : ‖S 0‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans hF)).mpr
    intro i
    fin_cases i
    · exact hF
    · exact hG
  have hpair (x) (hx : x ∈ closedBall 0 P) (y) (hy : y ∈ closedBall 0 P) :
      ‖S x-S y-L (x-y)‖ ≤ δ*‖x-y‖ := by
    obtain ⟨h₁, h₂⟩ := herr x hx y hy
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hδ (norm_nonneg _))).mpr
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  let R := 2*((2*M/κ)*B)
  have hB := (abs_nonneg _).trans hF
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hsub : closedBall (0 : Fin 2 → ℝ) R ⊆ closedBall 0 P :=
    closedBall_subset_closedBall (by dsimp only [R]; linarith only [hinit])
  have horigin := (hinv _).trans (mul_le_mul_of_nonneg_left h₀ hI)
  obtain ⟨x, hx, hzero, huniq⟩ := correct_vertex L S hP hI hinv hsmall (horigin.trans hinit) hpair
  obtain ⟨y, hy, hyzero, _⟩ := correct_vertex L S hR hI hinv hsmall (horigin.trans_eq (by dsimp [R]; ring))
    (fun z hz w hw ↦ hpair z (hsub hz) w (hsub hw))
  have hdist : ‖x‖ ≤ R := huniq y (hsub hy) hyzero ▸ mem_closedBall_zero_iff.mp hy
  refine ⟨x, hx, hdist, congrFun hzero 0, congrFun hzero 1, ?_⟩
  intro y hy hyF hyG
  apply huniq y hy
  ext i
  fin_cases i
  · exact hyF
  · exact hyG

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
