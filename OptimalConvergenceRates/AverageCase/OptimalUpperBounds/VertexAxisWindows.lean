import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexObliqueRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTranslatedDepth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPositiveDepth

/-! The longitudinal Taylor windows in oblique coordinates at a positive
well. One transverse input costs the square root of the well depth. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexJetEntry (f : (Fin 2 → ℝ) → ℝ) (x u n : Fin 2 → ℝ) (k i : ℕ) :=
  iteratedFDeriv ℝ k f x (vertexAxes u n k i)/(((k-i).factorial : ℝ)*i.factorial)

def vertexPlaneJet (f : (Fin 2 → ℝ) → ℝ) (x u n : Fin 2 → ℝ) (i j : ℕ) :=
  vertexJetEntry f x u n (i+j) i

theorem vertexPlaneJet_reverse {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (hf : AnalyticAt ℝ f x)
    (u n : Fin 2 → ℝ) (i j : ℕ) : vertexPlaneJet f x n u j i = vertexPlaneJet f x u n i j := by
  dsimp only [vertexPlaneJet]
  rw [Nat.add_comm j i]
  have H := vertexJets_reverse hf u n (i+j) (⟨i,by omega⟩ : Fin (i+j+1))
  change vertexJetEntry f x u n (i+j) i=vertexJetEntry f x n u (i+j) _ at H
  simpa only [Fin.val_rev,show i+j+1-(i+1)=j by omega] using H.symm

theorem vertexPlaneJet_pure (f : (Fin 2 → ℝ) → ℝ) (x u v n : Fin 2 → ℝ) (k : ℕ) :
    vertexPlaneJet f x u v 0 k=vertexPlaneJet f x u n 0 k := by
  simp only [vertexPlaneJet,Nat.zero_add]
  exact (vertexJets_pure f x u v k).trans (vertexJets_pure f x u n k).symm

theorem vertexPlaneJet_first (f : (Fin 2 → ℝ) → ℝ) (x u n : Fin 2 → ℝ) (α β : ℝ) (j : ℕ) :
    vertexPlaneJet f x u (α • u+β • n) 1 j =
      ((j : ℝ)+1)*α*vertexPlaneJet f x u n 0 (j+1)+β*vertexPlaneJet f x u n 1 j := by
  simp only [vertexPlaneJet,Nat.one_add,Nat.succ_eq_add_one,Nat.zero_add]
  exact vertexJets_first_normal f x u n α β j

structure VertexAxisWindows (j : ℕ → ℕ → ℝ) (r A τ : ℝ) : Prop where
  pure : ∀ k ≤ 3, |j 0 k| ≤ A*r^2
  mixed : ∀ k ≤ 2, |j 1 k| ≤ A*r
  fifth : |j 0 5| ≤ A*τ*r

theorem vertex_oblique_axis_windows {f : (Fin 2 → ℝ) → ℝ} {x u n : Fin 2 → ℝ} {α β K M r τ : ℝ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hτ : 0 < τ) (hr : 0 < r) (hr₁ : r ≤ 1) (hsep : τ^2 ≤ r^2)
    (hα : |α| ≤ M) (hβ : |β| ≤ M) (hmix : vertexPlaneJet f x u n 1 2=0)
    (H : VertexWeakLineBounds (vertexPlaneJet f x u n) (r^2) K τ) :
    VertexAxisWindows (vertexPlaneJet f x u (α • u+β • n)) r (8*M*(K+1)) τ := by
  let j := vertexPlaneJet f x u n
  let v := α • u+β • n
  let A := 8*M*(K+1)
  have hk := zero_lt_one.trans_le hK
  have hm := zero_lt_one.trans_le hM
  have hK' : 2*K ≤ A := by dsimp only [A]; nlinarith only [le_mul_of_one_le_left hk.le hM,hM,hK]
  have hB := H.mass
  rw [abs_of_nonneg (sq_nonneg r)] at hB
  change vertexLineJetMass j ≤ K*(r^2+τ^2) at hB
  have hh : vertexLineJetMass j ≤ 2*K*r^2 := by
    nlinarith only [hB,mul_le_mul_of_nonneg_left hsep hk.le]
  change (j 1 1)^2+(j 1 0)^2+|j 0 0|+(|j 0 1|+|j 0 3|+|j 0 5|)+|j 0 2| ≤ _ at hh
  have hlow (k : ℕ) (hk' : k ≤ 3) : |j 0 k| ≤ 2*K*r^2 := by
    interval_cases k <;> linarith only [hh,sq_nonneg (j 1 1),sq_nonneg (j 1 0),abs_nonneg (j 0 0),
      abs_nonneg (j 0 1),abs_nonneg (j 0 2),abs_nonneg (j 0 3),abs_nonneg (j 0 5)]
  have hsquare (z : ℝ) (hz : z^2 ≤ 2*K*r^2) : |z| ≤ 2*K*r := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [sq_abs]
    have hk' : 2*K ≤ (2*K)^2 := by nlinarith only [hK,sq_nonneg (K-1)]
    exact hz.trans ((mul_le_mul_of_nonneg_right hk' (sq_nonneg r)).trans_eq (mul_pow ..).symm)
  have htrans (k : ℕ) (hk' : k ≤ 2) : |j 1 k| ≤ 2*K*r := by
    interval_cases k
    · apply hsquare; linarith only [hh,sq_nonneg (j 1 1),abs_nonneg (j 0 0),abs_nonneg (j 0 1),
        abs_nonneg (j 0 2),abs_nonneg (j 0 3),abs_nonneg (j 0 5)]
    · apply hsquare; linarith only [hh,sq_nonneg (j 1 0),abs_nonneg (j 0 0),abs_nonneg (j 0 1),
        abs_nonneg (j 0 2),abs_nonneg (j 0 3),abs_nonneg (j 0 5)]
    · change |vertexPlaneJet f x u n 1 2| ≤ _
      rw [hmix,abs_zero]; positivity
  refine ⟨?_,?_,?_⟩
  · intro k hk'
    rw [vertexPlaneJet_pure f x u v n]
    exact (hlow k hk').trans (mul_le_mul_of_nonneg_right hK' (sq_nonneg r))
  · intro k hk'
    rw [vertexPlaneJet_first]
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)+1)]
    have hk₁ : (k : ℝ)+1 ≤ 3 := by exact_mod_cast (show k+1 ≤ 3 by omega)
    have h₁ := mul_le_mul (mul_le_mul hk₁ hα (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3))
      ((hlow (k+1) (by omega)).trans (mul_le_mul_of_nonneg_left (sq_le hr.le hr₁) (by positivity)))
      (abs_nonneg _) (by positivity : 0 ≤ 3*M)
    have h₂ := mul_le_mul hβ (htrans k hk') (abs_nonneg _) hm.le
    change _+_ ≤ 8*M*(K+1)*r
    nlinarith only [h₁,h₂,mul_nonneg hm.le hr.le]
  · rw [vertexPlaneJet_pure f x u v n]
    have hf := H.fifth
    rw [abs_of_nonneg (sq_nonneg r)] at hf
    have hs : Real.sqrt (r^2+τ^2) ≤ 2*r := by
      apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
      nlinarith only [hsep,sq_nonneg r]
    have h := mul_le_mul_of_nonneg_left hs (mul_nonneg hk.le hτ.le)
    exact (hf.trans h).trans ((by ring : K*τ*(2*r)=(2*K)*τ*r).le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' hτ.le) hr.le))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
