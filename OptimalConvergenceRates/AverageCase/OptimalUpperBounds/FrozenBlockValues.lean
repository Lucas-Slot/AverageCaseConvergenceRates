import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenBlockInverse

/-! The true projective objectives in two different normalized hard frames
on one frozen Taylor fiber differ by an explicit affine soft tilt. -/

noncomputable section
open Set Metric Complex Finset
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def flagPullback {h : ℕ} (f : (Fin 2 → ℂ) × (Fin (1+h) → ℂ) → ℂ)
    (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)) (x : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) : ℝ :=
  (f ((packFlagProduct h).symm (I (realSlice (packFlagReal x w))))).re

def ExactFlagInverse {h : ℕ} (d : ℕ) (p : Fin (3+h) → ℝ) (T : ChartFrame (3+h)) (R : ℝ)
    (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)) : Prop :=
  let slots := univ.map (softFlagEmbedding h)
  ∀ z ∈ ball 0 R, ‖I z‖ ≤ 8*‖z‖ ∧
    I z + tiltError d slots p (complexFrame T) (I z) = z ∧
    ((∀ i, (z i).im = 0) → ∀ i, (I z i).im = 0) ∧
    ∀ v ∈ closedBall 0 R, v + tiltError d slots p (complexFrame T) v = z → v = I z

theorem flagPullback_real {h : ℕ} (f : (Fin 2 → ℂ) × (Fin (1+h) → ℂ) → ℂ)
    (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)) (x v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ)
    (he : I (realSlice (packFlagReal x w)) = realSlice (packFlagReal v w)) :
    flagPullback f I x w = (f (realSlice v,realSlice w)).re := by
  rw [flagPullback,he,packFlagReal,←packFlagProduct_real,ContinuousLinearEquiv.symm_apply_apply]

theorem frozen_block_values {h d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (F G : Form ((3+h)+1) (2*d)) {a b δ R D : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hD : 0 ≤ D) (hab : a/b ≤ D) (N N' : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
    (hT : ∀ w, ‖hardBlockChange N N' w‖ ≤ D*‖w‖)
    (f g : (Fin 2 → ℂ) × (Fin (1+h) → ℂ) → ℂ)
    (I I' : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)) :
    let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' N)
    let E' := coordinateFlagFrame (sampledBlockFrame b δ hb.ne' hδ.ne' N')
    let m := 2/(δ^2*a^4)
    let m' := 2/(δ^2*b^4)
    let T := hardBlockChange N N'
    let j := softFlagEmbedding h
    let L (H : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd j) (projectiveTaylorBlock le_rfl p U H)
    (∀ v w, f (realSlice v,realSlice w) = ((m*(affineProjectiveValue F
      (p+U (physicalBlockPoint ha.ne' hδ.ne' N v w))-spherePolyMin F.toMvPolynomial) : ℝ) : ℂ)) →
    (∀ v w, g (realSlice v,realSlice w) = ((m'*(affineProjectiveValue G
      (p+U (physicalBlockPoint hb.ne' hδ.ne' N' v w))-spherePolyMin G.toMvPolynomial) : ℝ) : ℂ)) →
    ExactFlagInverse d p (E.trans U) R I → ExactFlagInverse d p (E'.trans U) R I' →
    (L G).2 = (L F).2 → ∀ x w, let S := max ‖x‖ ‖w‖
      S < R → D*S < R → 8*D*S ≤ R →
      flagPullback g I' ((a/b) • x) (T w) = m'/m*flagPullback f I x w +
        m'*(δ*a*∑ i, ((L G).1 i-(L F).1 i)*x i + spherePolyMin F.toMvPolynomial-spherePolyMin G.toMvPolynomial) := by
  intro E E' m m' T j L hF hG hI hI' hs x w S hSR hDS hsize
  let z := realSlice (packFlagReal x w)
  have hz : z ∈ ball 0 R := mem_ball_zero_iff.mpr ((packFlagReal_norm x w).trans_lt hSR)
  obtain ⟨hn,hinv,hr,_⟩ := hI z hz
  obtain ⟨v,hv,hv'⟩ := frozen_block_inverse hd p U ha hb hδ hD N N' hab hT x w I I' hDS hsize
    (hr (fun _ ↦ rfl)) (by simpa only [z,packFlagReal_norm] using hn) hinv
    (fun z hz ↦ (hI' z hz).2.2.2)
  rw [flagPullback_real _ _ _ _ _ hv', flagPullback_real _ _ _ _ _ hv,hF,hG,
    ←physicalBlockPoint_change ha.ne' hb.ne' hδ.ne' N N' v w]
  rw [hv] at hinv
  have H := frozen_tilt_values hd p U E j (univ.map j) (fun i ↦ mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    (δ*a) (coordinateBlockFrame_soft ha.ne' hδ.ne' N) G F (packFlagReal v w) (packFlagReal x w) hinv hs
  have hj (i : Fin 2) : packFlagReal x w (j i) = x i := by simp [packFlagReal,j,softFlagEmbedding,reindexFlag]
  simp only [hj] at H
  change affineProjectiveValue G (p+U (physicalBlockPoint ha.ne' hδ.ne' N v w)) = _ at H
  simp only [Complex.ofReal_re,H]
  have hm : 0 < m := by dsimp [m]; positivity
  dsimp only [L,E,packFlagReal,physicalBlockPoint]
  field_simp
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
