import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledVertexParent

/-! A signed sampled chart on its macro disk. Its inverse squared radius
and sixth-order Taylor budget have two powers of the same analytic ratio. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signed_vertex_parent {M t G Z C : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hG : 1 ≤ G) (hZ : 0 < Z) (hC : 0 < C) {X : ℝ} (hX : 0 ≤ X) :
    ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧
    ∀ {h d : ℕ} {a δ c B R H J Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ), 1+j+|b| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∃ T : TaylorParent 2, T.f = S.signedProfile hr hj A b ∧ 2*X ≤ T.L ∧
        T.K/(T.L : ℝ)^2 ≤ D*τ^2 ∧ 1/(T.L : ℝ)^2 ≤ D*τ^2 ∧
        (T.K+1)*(T.L : ℝ)^4 ≤ (a^4/(A*r^4))*(M+Z^2/(2*G/t)^4) := by
  let k := 2*G/t
  have hG₀ := zero_lt_one.trans_le hG
  have hk : 0 < k := by dsimp [k]; positivity
  let D := 1+M*k^6/C^2+(k*Z/C)^2
  let ε := C/(2*(X+1)*k*Z)
  have hD₁ : 0 ≤ M*k^6/C^2 := by positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨D,ε,hD,hε,?_⟩
  intro h d a δ c B R H J Q V ha hδ p U F P S r j A hr hj hA b hg hA' τ hτε
  let s := r/(a*j)
  have hs : 0 < s := div_pos hr (mul_pos ha hj)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hscale : C*s = τ*(Real.sqrt A*j^2) := by dsimp [τ,s]; field_simp
  have hsc := mul_le_mul_of_nonneg_left hA' hτ.le
  rw [← hscale] at hsc
  let L : NNReal := ⟨(k*s)⁻¹,(inv_pos.mpr (mul_pos hk hs)).le⟩
  have hL : 0 < (L : ℝ) := inv_pos.mpr (mul_pos hk hs)
  have hspan : r/(a*j)*(1+j+|b|)*(L : ℝ) < t := by
    calc _ ≤ s*G*(L : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hs.le) hL.le
         _ = t/2 := by change s*G*(2*G/t*s)⁻¹ = _; field_simp
         _ < t := by linarith
  let T := S.signedTaylorParent hr hj hA b hM L hL hspan
  refine ⟨T,rfl,?_,?_,?_,?_⟩
  · change 2*X ≤ (k*s)⁻¹
    rw [inv_eq_one_div,le_div_iff₀ (mul_pos hk hs)]
    have he := (le_div_iff₀ (by positivity : 0 < 2*(X+1)*k*Z)).mp hτε
    have hh := mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ 2*(X+1)*k)
    apply le_of_mul_le_mul_left (a := C) _ hC
    nlinarith only [he,hh,mul_nonneg (mul_nonneg hC.le hk.le) hs.le]
  · have he := signed_vertex_ratio (M := M) ha hr hj hA hk
    change a^4/(A*r^4)*M/(L : ℝ)^4/(L : ℝ)^2 ≤ _
    have hid : a^4/(A*r^4)*M/(L : ℝ)^4/(L : ℝ)^2 = M*k^6/C^2*τ^2 := by
      calc _ = a^4/(A*r^4)*M/(L : ℝ)^6 := by ring
           _ = M*k^6*((r/a)/(Real.sqrt A*j^3))^2 := by
             change a^4/(A*r^4)*M/((k*(r/(a*j)))⁻¹)^6 = _
             simpa only [mul_div_assoc] using he
           _ = _ := by dsimp only [τ]; field_simp
    rw [hid]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    dsimp only [D]; linarith only [sq_nonneg (k*Z/C)]
  · have hslope : k*s ≤ (k*Z/C)*τ := by
      apply le_of_mul_le_mul_left (a := C) _ hC
      calc _ = k*(C*s) := by ring
           _ ≤ k*(τ*Z) := mul_le_mul_of_nonneg_left hsc hk.le
           _ = _ := by field_simp
    change 1/((k*s)⁻¹)^2 ≤ _
    rw [inv_pow,one_div,inv_inv]
    exact (pow_le_pow_left₀ (mul_nonneg hk.le hs.le) hslope 2).trans ((mul_pow ..).le.trans
      (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith only [hD₁]) (sq_nonneg τ)))

  · let ν := a^4/(A*r^4)
    have hν : 0 < ν := by dsimp [ν]; positivity
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt A*j^2) hA' 2
    rw [mul_pow,Real.sq_sqrt hA.le,←pow_mul] at hh
    change A*j^4 ≤ Z^2 at hh
    have he : (L : ℝ)^4=(ν/k^4)*(A*j^4) := by
      change ((k*(r/(a*j)))⁻¹)^4=(a^4/(A*r^4)/k^4)*(A*j^4)
      field_simp
    change (ν*M/(L : ℝ)^4+1)*(L : ℝ)^4 ≤ ν*(M+Z^2/k^4)
    rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero _ hL.ne'),one_mul,he,mul_add]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
