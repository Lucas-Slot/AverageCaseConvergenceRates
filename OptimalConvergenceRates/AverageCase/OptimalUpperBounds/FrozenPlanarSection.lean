import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPlanarResidual

/-! The minimum along the hard directions is independent of the normalized
hard frame. Consequently stationary planar residuals from a common Taylor
fiber differ on a fixed real disk by a soft dilation and an exact affine tilt. -/

noncomputable section
open Set Metric Complex
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem hardBlockChange_reverse {h : ℕ} (N N' : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
    (w : Fin (1+h) → ℝ) : hardBlockChange N N' (hardBlockChange N' N w) = w := by
  simp [hardBlockChange]

private theorem uniform_section_radius {D J R t H : ℝ} (hD : 1 ≤ D) (hJ : 0 ≤ J)
    (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) :
    ∃ ε : ℝ, 0 < ε ∧ 2*ε < t ∧
      ∀ {σ x w : ℝ}, 0 ≤ σ → σ ≤ ε → 0 ≤ x → x ≤ 2*ε → 0 ≤ w → w ≤ J*(σ+x)^2 →
        D*w < H/2 ∧ max ε (D*w) < R ∧ D*max ε (D*w) < R ∧ 8*D*max ε (D*w) ≤ R := by
  let K := 1+9*D*J
  let ε := min 1 (min (t/4) (min (H/(4*K)) (R/(16*D*K))))
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hK : 1 ≤ K := by dsimp [K]; nlinarith only [mul_nonneg hD₀.le hJ]
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hε : 0 < ε := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have htε : ε ≤ t/4 := (min_le_right ..).trans (min_le_left ..)
  have heH : ε*(4*K) ≤ H := (le_div_iff₀ (by positivity)).mp
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)) : ε ≤ H/(4*K))
  have heR : ε*(16*D*K) ≤ R := (le_div_iff₀ (by positivity)).mp
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)) : ε ≤ R/(16*D*K))
  refine ⟨ε,hε,by linarith,?_⟩
  intro σ x w hσ hσε hx hxe hw hw'
  have h₁ : ε^2 ≤ ε := sq_le hε.le (min_le_left ..)
  have h₂ : (σ+x)^2 ≤ (3*ε)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h₃ : D*w ≤ K*ε := by
    have hh := mul_le_mul_of_nonneg_left (hw'.trans (mul_le_mul_of_nonneg_left h₂ hJ)) hD₀.le
    have hh' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 9*D*J by positivity)
    dsimp only [K]
    nlinarith only [hh,hh',hε.le]
  have h₄ : max ε (D*w) ≤ K*ε := max_le (le_mul_of_one_le_left hε.le hK) h₃
  have h₅ := mul_le_mul_of_nonneg_left h₄ hD₀.le
  have h₆ : max ε (D*w) ≤ D*max ε (D*w) := le_mul_of_one_le_left (le_max_of_le_left hε.le) hD
  refine ⟨by linarith only [heH,h₃,hH],?_,?_,?_⟩ <;> nlinarith only [heR,h₅,hR,h₆]

theorem frozen_planar_section (h : ℕ) {J R t H : ℝ} (hJ : 0 ≤ J) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
      (F G : Form ((3+h)+1) (2*d)) {P P' : StoppingInput (3+h)} {a b δ : ℝ}
      (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) {c B M Q V : ℝ}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
      a ≤ 2*b → b ≤ 2*a → P.r/a ≤ ε → P'.r/b ≤ ε →
      let m := 2/(δ^2*a^4)
      let m' := 2/(δ^2*b^4)
      let L (F : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd (softFlagEmbedding h))
        (projectiveTaylorBlock le_rfl p U F)
      (L G).2 = (L F).2 → ∀ x : Fin 2 → ℝ, ‖x‖ ≤ ε →
        (S'.b (realSlice ((a/b) • x))).re = m'/m*(S.b (realSlice x)).re +
          m'*(δ*a*∑ i, ((L G).1 i-(L F).1 i)*x i + spherePolyMin F.toMvPolynomial-spherePolyMin G.toMvPolynomial) := by
  let D := max 2 (Real.sqrt (16*(2*((1+h : ℕ) : ℝ)+1)))
  have hD : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left ..)
  have hD₀ := zero_le_one.trans hD
  obtain ⟨ε,hε,hεt,Hsize⟩ := uniform_section_radius hD hJ hR ht hH
  refine ⟨ε,hε,?_⟩
  intro d hd p U F G P P' a b δ ha hb hδ c B M Q V S S' hab hba hσ hσ' m m' L hL x hx
  let T := hardBlockChange S.N S'.N
  let T' := hardBlockChange S'.N S.N
  have hb₁ := frozen_hard_block_bound hd p U F G ha hb hδ hab S.N S'.N S.f S'.f S.analytic_objective
    S'.analytic_objective S.hessian_bound S'.hessian_bound S.physical_value S'.physical_value hL
  have hb₂ := frozen_hard_block_bound hd p U G F hb ha hδ hba S'.N S.N S'.f S.f S'.analytic_objective
    S.analytic_objective S'.hessian_bound S.hessian_bound S'.physical_value S.physical_value hL.symm
  have hT (w) : ‖T w‖ ≤ D*‖w‖ := (hb₁ w).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  have hT' (w) : ‖T' w‖ ≤ D*‖w‖ := (hb₂ w).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  have ha₂ : a/b ≤ 2 := (div_le_iff₀ hb).mpr hab
  have hval := frozen_block_values hd p U F G ha hb hδ hD₀ (ha₂.trans (le_max_left ..)) S.N S'.N hT
    S.f S'.f S.I S'.I S.physical_value S'.physical_value S.inverse S'.inverse hL
  let y := (a/b) • x
  have hxe : ‖x‖ ≤ 2*ε := by linarith
  have hye : ‖y‖ ≤ 2*ε := by
    rw [show ‖y‖ = a/b*‖x‖ by simp [y,norm_smul,abs_of_pos ha,abs_of_pos hb]]
    exact mul_le_mul ha₂ hx (norm_nonneg _) (by norm_num)
  have hxt := hxe.trans_lt hεt
  have hyt := hye.trans_lt hεt
  obtain ⟨w,hw,he⟩ := S.attained x hxt
  obtain ⟨v,hv,he'⟩ := S'.attained y hyt
  have hw' := Hsize (div_nonneg P.threshold_pos.le ha.le) hσ (norm_nonneg _) hxe (norm_nonneg _) hw
  have hv' := Hsize (div_nonneg P'.threshold_pos.le hb.le) hσ' (norm_nonneg _) hye (norm_nonneg _) hv
  have hforward (u : Fin (1+h) → ℝ) {v : ℝ} (hu : ‖u‖ ≤ D*v)
      (hs : max ε (D*v) < R ∧ D*max ε (D*v) < R ∧ 8*D*max ε (D*v) ≤ R) := by
    have H₀ := max_le_max hx hu
    exact hval x u (H₀.trans_lt hs.1) ((mul_le_mul_of_nonneg_left H₀ hD₀).trans_lt hs.2.1)
      ((mul_le_mul_of_nonneg_left H₀ (by positivity : 0 ≤ 8*D)).trans hs.2.2)
  have h₁ := hforward w (le_mul_of_one_le_left (norm_nonneg _) hD) hw'.2
  have h₂ := hforward (T' v) (hT' v) hv'.2
  have hrev : T (T' v) = v := hardBlockChange_reverse ..
  change flagPullback S'.f S'.I y (T (T' v)) = _ at h₂
  rw [hrev] at h₂
  have hmin₁ := S'.minimal y hyt (T w) ((hT w).trans_lt hw'.1)
  have hmin₂ := S.minimal x hxt (T' v) ((hT' v).trans_lt hv'.1)
  have hm : 0 ≤ m'/m := by dsimp [m,m']; positivity
  apply le_antisymm
  · rw [he]
    exact hmin₁.trans_eq h₁
  · rw [he',h₂]
    exact add_le_add (mul_le_mul_of_nonneg_left hmin₂ hm) le_rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
