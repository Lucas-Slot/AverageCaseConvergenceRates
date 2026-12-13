import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalSlotUnit

/-! A pure physical slot on the actual hard stationary graph differs
from its binary homogeneous model by a relative error linear in the
target scale, uniformly on any prescribed larger complex disk. -/

noncomputable section
open Set Metric Complex MvPolynomial
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def SampledPlanarResidual.stationaryImpulse {h d : ℕ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (G : Form ((3+h)+1) (2*d)) (x : Fin 2 → ℂ) : ℂ :=
  S.exactProjectiveValue G (x,S.G x)

theorem stationary_unit_estimate (h d j : ℕ) (hd : 1 ≤ d) (hj : j ≤ 2*d)
    {c δ R t J L Z : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hZ : 0 ≤ Z) :
    ∃ τ C : ℝ, 0 < τ ∧ 0 < C ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)},
      ‖frameParameters p U‖ ≤ L → ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {B H M Q V : ℝ}
        (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
        (A : MvPolynomial (Fin 2) ℝ) (hA : A.IsHomogeneous j),
        ∀ {scale : ℝ}, 0 < scale → P.r/a ≤ scale → scale ≤ τ → ∀ x : Fin 2 → ℂ, ‖x‖ ≤ Z*scale →
        let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
        let w := S.I (packFlagProduct h (x,S.G x))
        let G := (fullProjectiveJet p U).symm (pureSoftJet hj A hA)
        let q := ((δ*a : ℝ) : ℂ)^j*evalComplex x A
        AnalyticAt ℂ (S.stationaryImpulse G) x ∧ ‖S.stationaryImpulse G x-q‖ ≤ ‖q‖*(C*scale) := by
  obtain ⟨r,C₀,hr,hC₀,H⟩ := physical_slot_unit (c := c) (L := L) h d j hd hj hδ hR
  let Y := 1+Z+J*(1+Z)^2
  have hY : 0 < Y := by dsimp [Y]; positivity
  let τ := min 1 (min (t/(2*Y)) (r/Y))
  have hτ : 0 < τ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨τ,C₀*Y,hτ,by positivity,?_⟩
  intro p U hp a ha ha₁ F P B H₀ M Q V S A hA l hl hσ hlτ x hx E w G q
  have hl₁ := hlτ.trans (min_le_left .. : τ ≤ 1)
  have hyZ : Z ≤ Y := by dsimp only [Y]; nlinarith only [mul_nonneg hJ (sq_nonneg (1+Z))]
  have hxt : ‖x‖ < t := by
    have H₁ := (le_div_iff₀ (by positivity : 0 < 2*Y)).mp
      (hlτ.trans ((min_le_right ..).trans (min_le_left ..) : τ ≤ t/(2*Y)))
    linarith only [hx,mul_le_mul_of_nonneg_right hyZ hl.le,H₁,ht]
  have hG := S.graph_bound x (mem_ball_zero_iff.mpr hxt)
  have hs : 0 ≤ P.r/a := div_nonneg P.threshold_pos.le ha.le
  have hpow : (P.r/a+‖x‖)^2 ≤ (1+Z)^2*l := by
    calc _ ≤ ((1+Z)*l)^2 := pow_le_pow_left₀ (by positivity)
           (by linarith only [hx,hσ] : P.r/a+‖x‖ ≤ (1+Z)*l) 2
         _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (sq_le hl.le hl₁) (sq_nonneg _)
  have hv : ‖(x,S.G x)‖ ≤ Y*l := by
    rw [Prod.norm_def]
    refine max_le (hx.trans (mul_le_mul_of_nonneg_right hyZ hl.le)) ?_
    have hyl : J*(1+Z)^2 ≤ Y := by dsimp only [Y]; linarith
    exact hG.trans ((mul_le_mul_of_nonneg_left hpow hJ).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hyl hl.le))
  have hsmall := (le_div_iff₀ hY).mp (hlτ.trans ((min_le_right ..).trans (min_le_right ..) : τ ≤ r/Y))
  obtain ⟨hga,hunit⟩ := H hp ha ha₁ S (x,S.G x) (hv.trans (by linarith only [hsmall]))
  refine ⟨(hga G).comp (f := fun z ↦ (z,S.G z)) (analyticAt_id.prod
    (S.graph_analytic x (mem_ball_zero_iff.mpr hxt))),?_⟩
  exact (hunit A hA).trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hv hC₀.le).trans_eq
    (mul_assoc ..).symm) (norm_nonneg _))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
