import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticConicModes

/-! Uniform smallness at the balanced scale in the elliptic factor criterion. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_balanced_smallness {b D B K : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R τ β : ℝ}, 0 < R → R ≤ 1 → 0 < τ → 0 < β → β ≤ B →
      τ/β ≤ δ*R^4 →
      let A := Real.sqrt (K*(1+B^2)*τ/β)
      let M := (1+((b/2)^2+R^2)/(2*R^2))*(4*A)
      D*τ/R^4 ≤ 1/16 ∧
        D*τ+3*(2*b)^2*(5*(2*b)^2+2)*(D*τ/R^4)+9*(τ*R^4*β)+2*M^2 ≤ 1/2 ∧ M ≤ 1 := by
  let C := 4*((b/2)^2+2)
  let k := K*(1+B^2)
  let m := 3*(2*b)^2*(5*(2*b)^2+2)
  let N := (1+m)*(D*B)+9*B^2+2*C^2*k
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let δ := (32*(1+N))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hNδ : N*δ ≤ 1/32 := by
    change N*(32*(1+N))⁻¹ ≤ _
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨δ,hδ,?_⟩
  intro R τ β hR hR₁ hτ hβ hβB hsm A M
  have h₄ : 0 < R^4 := pow_pos hR 4
  have h₄₁ : R^4 ≤ 1 := pow_le_one₀ hR.le hR₁
  have h₂₁ : R^2 ≤ 1 := pow_le_one₀ hR.le hR₁
  have htR : τ ≤ δ*R^4*B :=
    ((div_le_iff₀ hβ).mp hsm).trans (mul_le_mul_of_nonneg_left hβB (by positivity))
  have htB : τ ≤ δ*B := htR.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ.le h₄₁) hB)
  have hratio : D*τ/R^4 ≤ (D*B)*δ := (div_le_iff₀ h₄).mpr
    ((mul_le_mul_of_nonneg_left htR hD).trans_eq (by ring))
  have hV : D*τ ≤ (D*B)*δ := (mul_le_mul_of_nonneg_left htB hD).trans_eq (by ring)
  have htrace : τ*R^4*β ≤ B^2*δ :=
    (mul_le_mul ((mul_le_of_le_one_right hτ.le h₄₁).trans htB) hβB hβ.le
      (by positivity)).trans_eq (by ring)
  have hAsq : A^2 ≤ k*δ*R^4 := by
    dsimp only [A]
    rw [Real.sq_sqrt (by positivity),show K*(1+B^2)*τ/β = k*(τ/β) by dsimp [k]; ring]
    exact (mul_le_mul_of_nonneg_left hsm hk).trans_eq (by ring)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hMa : M*R^2 ≤ C*A := by
    have H : M*R^2 = (4*R^2+2*((b/2)^2+R^2))*A := by
      dsimp only [M]; field_simp [hR.ne']; ring
    rw [H]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [h₂₁,sq_nonneg (b/2)]) hA
  have hM₂ : M^2 ≤ C^2*k*δ := by
    apply le_of_mul_le_mul_right (a := R^4) _ h₄
    calc M^2*R^4 = (M*R^2)^2 := by ring
         _ ≤ (C*A)^2 := pow_le_pow_left₀ (mul_nonneg hM (sq_nonneg _)) hMa 2
         _ ≤ (C^2*k*δ)*R^4 := by
           rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hAsq (sq_nonneg C)).trans_eq (by ring)
  have hNd : D*B ≤ N := by
    dsimp only [N]; nlinarith only [mul_nonneg hm (mul_nonneg hD hB),sq_nonneg B,mul_nonneg (sq_nonneg C) hk]
  have htotal : D*τ + m*(D*τ/R^4)+9*(τ*R^4*β)+2*M^2 ≤ N*δ := by
    dsimp only [N]
    linarith only [hV,mul_le_mul_of_nonneg_left hratio hm,htrace,hM₂]
  refine ⟨(hratio.trans ((mul_le_mul_of_nonneg_right hNd hδ.le).trans hNδ)).trans (by norm_num),
    htotal.trans (hNδ.trans (by norm_num)),?_⟩
  nlinarith only [htotal,hNδ,mul_nonneg hD hτ.le,mul_nonneg hm (div_nonneg (mul_nonneg hD hτ.le) h₄.le),
    mul_nonneg (mul_nonneg hτ.le h₄.le) hβ.le,sq_nonneg (M-1)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
