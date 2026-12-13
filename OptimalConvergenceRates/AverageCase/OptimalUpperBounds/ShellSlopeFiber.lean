import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShellResidual
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenPlanarSection

/-! Shell-normalized planar residuals from any pair of physical witnesses
over a fixed complement have exactly the prescribed slope difference. -/

noncomputable section
open Set Metric Complex Finset
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem shell_slope_fiber (h : ℕ) {J R t H : ℝ} (hJ : 0 ≤ J) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) :
    ∃ γ : ℝ, 0 < γ ∧ γ < t ∧ γ ≤ 1 ∧
    ∀ {d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
      (F G : Form ((3+h)+1) (2*d)) {P P' : StoppingInput (3+h)} {l a b δ : ℝ}
      (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) {c B M Q V : ℝ}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
      l ≤ a → a ≤ 2*l → l ≤ b → b ≤ 2*l → P.r ≤ γ*l → P'.r ≤ γ*l →
      let m := 2/(δ^2*l^4)
      let α := m*(δ*l)*γ
      let L (F : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd (softFlagEmbedding h))
        (projectiveTaylorBlock le_rfl p U F)
      (L G).2 = (L F).2 → ∀ z : Fin 2 → ℝ, ‖z‖ ≤ 1 →
        (shellResidual b l γ S'.b (realSlice z)).re = (shellResidual a l γ S.b (realSlice z)).re +
          α*∑ i, ((L G).1 i-(L F).1 i)*z i + m*(spherePolyMin F.toMvPolynomial-spherePolyMin G.toMvPolynomial) := by
  obtain ⟨ε,hε,Hf⟩ := frozen_planar_section h hJ hR ht hH
  let γ := min 1 (min ε (t/2))
  have hγ : 0 < γ := lt_min zero_lt_one (lt_min hε (by positivity))
  have hγε : γ ≤ ε := (min_le_right ..).trans (min_le_left ..)
  have hγt : γ < t := lt_of_le_of_lt ((min_le_right ..).trans (min_le_right ..) : γ ≤ t/2) (by linarith)
  refine ⟨γ,hγ,hγt,min_le_left ..,?_⟩
  intro d hd p U F G P P' l a b δ hl ha hb hδ c B M Q V S S' hla hal hlb hbl hr hr' m α L hL z hz
  have H := Hf hd p U F G ha hb hδ S S'
    (hal.trans (by linarith)) (hbl.trans (by linarith))
    (((div_le_iff₀ ha).mpr (hr.trans (mul_le_mul_of_nonneg_left hla hγ.le))).trans hγε)
    (((div_le_iff₀ hb).mpr (hr'.trans (mul_le_mul_of_nonneg_left hlb hγ.le))).trans hγε) hL
  let k := γ*l/a
  have hk : 0 < k := by dsimp [k]; positivity
  have hke : k ≤ ε := ((div_le_iff₀ ha).mpr (mul_le_mul_of_nonneg_left hla hγ.le)).trans hγε
  have hx : ‖k • z‖ ≤ ε := by
    rw [norm_smul,Real.norm_of_nonneg hk.le]
    exact (mul_le_of_le_one_right hk.le hz).trans hke
  have he := H (k • z) hx
  have hscale : (a/b) • k • z = (γ*l/b) • z := by rw [smul_smul]; congr 1; dsimp [k]; field_simp
  rw [hscale] at he
  rw [shellResidual_real,shellResidual_real]
  have hsum : ∑ i, ((L G).1 i-(L F).1 i)*(k • z) i =
      k * ∑ i, ((L G).1 i-(L F).1 i)*z i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _*(k*z i) = _
    ring
  change _ = _ + _ * (δ*a*(∑ i, ((L G).1 i-(L F).1 i)*(k • z) i) + _ - _) at he
  rw [hsum] at he
  rw [he]
  dsimp only [α,m,k]
  field_simp
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
