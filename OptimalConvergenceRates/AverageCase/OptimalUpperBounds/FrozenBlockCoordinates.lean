import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenHardMetric

/-! On a fixed Taylor fiber two witnesses use different physical block
normalizations. Conversion acts by a scalar on the two soft coordinates
and by a uniformly bounded linear equivalence on the hard coordinates. -/

noncomputable section
open Set Metric Complex
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def hardBlockCoordinates (h : ℕ) : (Fin (1+h) → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ) where
  toFun w := w ∘ hardFlagIndex h
  invFun v := v ∘ (hardFlagIndex h).symm
  left_inv w := funext fun _ ↦ by simp
  right_inv w := funext fun _ ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hardBlockChange {h : ℕ} (N N' : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) :
    ChartFrame (1+h) :=
  (((hardBlockCoordinates h).trans N).trans N'.symm).trans (hardBlockCoordinates h).symm

def physicalBlockPoint {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :=
  coordinateFlagFrame (sampledBlockFrame a δ ha hδ N) (reindexFlag h (Sum.elim v (w ∘ hardFlagIndex h)))

theorem physicalBlockPoint_formula {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :
    physicalBlockPoint ha hδ N v w = reindexFlag h
      (Sum.elim ((δ*a) • v) (δ • N (w ∘ hardFlagIndex h))) := by
  rw [physicalBlockPoint,coordinateFlagFrame_reindex]
  rfl

theorem physicalBlockPoint_change {h : ℕ} {a b δ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hδ : δ ≠ 0)
    (N N' : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :
    physicalBlockPoint ha hδ N v w = physicalBlockPoint hb hδ N' ((a/b) • v) (hardBlockChange N N' w) := by
  rw [physicalBlockPoint_formula,physicalBlockPoint_formula]
  apply congrArg (reindexFlag h)
  ext1 i
  cases i with
  | inl i =>
    change δ*a*v i = δ*b*(a/b*v i)
    field_simp
  | inr i =>
    have H : (hardBlockChange N N' w) ∘ hardFlagIndex h = N'.symm (N (w ∘ hardFlagIndex h)) := by
      ext1 j
      simp [hardBlockChange,hardBlockCoordinates]
    change δ * N _ i = δ * N' _ i
    rw [H,LinearEquiv.apply_symm_apply]

theorem physicalBlockPoint_line {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (w : Fin (1+h) → ℝ) (t : ℝ) :
    physicalBlockPoint ha hδ N 0 (t • w) = t • physicalBlockPoint ha hδ N 0 w := by
  rw [physicalBlockPoint_formula,physicalBlockPoint_formula,←(reindexFlag h).map_smul]
  apply congrArg (reindexFlag h)
  have he : (t • w) ∘ hardFlagIndex h = t • (w ∘ hardFlagIndex h) := rfl
  rw [he,map_smul]
  ext1 i
  cases i with
  | inl i => simp
  | inr i => change δ*(t*N _ i) = t*(δ*N _ i); ring

theorem physicalBlockPoint_hard {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (w : Fin (1+h) → ℝ) (i : Fin 2) :
    physicalBlockPoint ha hδ N 0 w (softFlagEmbedding h i) = 0 := by
  simp [physicalBlockPoint_formula,reindexFlag,softFlagEmbedding]

theorem hard_block_bound_of_values {h d : ℕ} (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (F G : Form ((3+h)+1) (2*d)) {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hba : a ≤ 2*b)
    (N N' : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
    (f g : (Fin 2 → ℂ) × (Fin (1+h) → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf' : ‖fiberHessian f 0-diagonalHessian (1+h) 2‖ ≤ 1) (hg' : ‖fiberHessian g 0-diagonalHessian (1+h) 2‖ ≤ 1) :
    let m := 2/(δ^2*a^4)
    let m' := 2/(δ^2*b^4)
    (∀ v w, f (realSlice v,realSlice w) = ((m*(affineProjectiveValue F
      (p+U (physicalBlockPoint ha.ne' hδ.ne' N v w))-spherePolyMin F.toMvPolynomial) : ℝ) : ℂ)) →
    (∀ v w, g (realSlice v,realSlice w) = ((m'*(affineProjectiveValue G
      (p+U (physicalBlockPoint hb.ne' hδ.ne' N' v w))-spherePolyMin G.toMvPolynomial) : ℝ) : ℂ)) →
    (∀ w : Fin (3+h) → ℝ, (∀ i, w (softFlagEmbedding h i) = 0) →
      affineProjectiveValue G (p+U w) = affineProjectiveValue F (p+U w)) →
    ∀ w, ‖hardBlockChange N N' w‖ ≤ Real.sqrt (16*(2*((1+h : ℕ) : ℝ)+1))*‖w‖ := by
  intro m m' hF hG hL w
  let T := hardBlockChange N N'
  let u := physicalBlockPoint ha.ne' hδ.ne' N 0 w
  have hm : 0 < m := by dsimp [m]; positivity
  have hm' : 0 < m' := by dsimp [m']; positivity
  have he : u = physicalBlockPoint hb.ne' hδ.ne' N' 0 (T w) := by
    simpa [u,T] using physicalBlockPoint_change ha.ne' hb.ne' hδ.ne' N N' 0 w
  have hzero : realSlice (0 : Fin 2 → ℝ) = 0 := by ext i; simp [realSlice]
  have hline₁ (t : ℝ) : (f (0,realSlice (t • w))).re =
      m * (affineProjectiveValue F (p + U (t • u)) - spherePolyMin F.toMvPolynomial) := by
    simpa [hzero,physicalBlockPoint_line,u] using congrArg Complex.re (hF 0 (t • w))
  have hline₂ (t : ℝ) : (g (0,realSlice (t • T w))).re =
      m' * (affineProjectiveValue G (p + U (t • u)) - spherePolyMin G.toMvPolynomial) := by
    rw [he]
    simpa [hzero,physicalBlockPoint_line] using congrArg Complex.re (hG 0 (t • T w))
  let l (t : ℝ) := (f (0,realSlice (t • w))).re
  let l' (t : ℝ) := (g (0,realSlice (t • T w))).re
  have heq : l' = fun t : ℝ ↦ (m'/m)*l t +
      m'*(spherePolyMin F.toMvPolynomial-spherePolyMin G.toMvPolynomial) := by
    funext t
    have H := hL (t • u) (fun i ↦ by simp [u,physicalBlockPoint_hard])
    dsimp only [l,l']
    rw [hline₁,hline₂,H]
    field_simp
    ring
  have H : (fiberHessian g 0 (realSlice (T w)) (realSlice (T w))).re =
      (m'/m)*(fiberHessian f 0 (realSlice w) (realSlice w)).re := by
    rw [←physical_hard_line_second hg,←physical_hard_line_second hf]
    change deriv (deriv l') 0 = (m'/m)*deriv (deriv l) 0
    rw [heq,deriv_add_const',deriv_const_mul_field',deriv_const_mul_field]
  apply frozen_metric_comparison (div_nonneg hm'.le hm.le) _ hg' hf' H
  have hpower := pow_le_pow_left₀ ha.le hba 4
  have hratio : m'/m = a^4/b^4 := by dsimp [m,m']; field_simp
  rw [hratio,div_le_iff₀ (pow_pos hb 4)]
  nlinarith only [hpower]

theorem frozen_hard_block_bound {h d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (F G : Form ((3+h)+1) (2*d)) {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hba : a ≤ 2*b)
    (N N' : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
    (f g : (Fin 2 → ℂ) × (Fin (1+h) → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf' : ‖fiberHessian f 0-diagonalHessian (1+h) 2‖ ≤ 1) (hg' : ‖fiberHessian g 0-diagonalHessian (1+h) 2‖ ≤ 1) :
    let m := 2/(δ^2*a^4)
    let m' := 2/(δ^2*b^4)
    let L (H : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd (softFlagEmbedding h))
      (projectiveTaylorBlock le_rfl p U H)
    (∀ v w, f (realSlice v,realSlice w) = ((m*(affineProjectiveValue F
      (p+U (physicalBlockPoint ha.ne' hδ.ne' N v w))-spherePolyMin F.toMvPolynomial) : ℝ) : ℂ)) →
    (∀ v w, g (realSlice v,realSlice w) = ((m'*(affineProjectiveValue G
      (p+U (physicalBlockPoint hb.ne' hδ.ne' N' v w))-spherePolyMin G.toMvPolynomial) : ℝ) : ℂ)) →
    (L G).2 = (L F).2 →
    ∀ w, ‖hardBlockChange N N' w‖ ≤ Real.sqrt (16*(2*((1+h : ℕ) : ℝ)+1))*‖w‖ := by
  intro m m' L hF hG hL
  exact hard_block_bound_of_values p U F G ha hb hδ hba N N' f g hf hg hf' hg' hF hG
    (fun w hw ↦ (frozen_hard_values hd p U (softFlagEmbedding h) F G w hw hL))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
