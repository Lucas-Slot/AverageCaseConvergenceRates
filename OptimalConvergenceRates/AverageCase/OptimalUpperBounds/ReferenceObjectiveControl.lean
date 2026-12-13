import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFrameTransition
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PureHardPlane

/-! A uniform analytic bound in one reference hard frame for every stopped
form in the same pure binary Taylor fiber and the same dyadic shell. -/

noncomputable section
open Set Metric Complex
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def SampledPlanarResidual.referenceObjective {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (G : Form ((3+h)+1) (2*d))
    (v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) :=
  ((2/(δ^2*a^4) : ℝ) : ℂ)*(S.exactProjectiveValue G v-(spherePolyMin G.toMvPolynomial : ℂ))

theorem reference_objective_control (h d : ℕ) (hd : 1 ≤ d) {c δ R t M L : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hM : 0 ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {F G : Form ((3+h)+1) (2*d)} {P P' : StoppingInput (3+h)} {a b B H J Q V : ℝ}
        (ha : 0 < a) (hb : 0 < b), a ≤ 1 →
        ∀ (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
          (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
          a ≤ 2*b → b ≤ 2*a → G-F ∈ hardPlaneKernel p U →
          AnalyticOnNhd ℂ (S.referenceObjective G) (ball 0 r) ∧
            ∀ v ∈ ball 0 r, ‖S.referenceObjective G v‖ ≤ 16*M := by
  let D := max 2 (Real.sqrt (16*(2*((1+h : ℕ) : ℝ)+1)))
  have hD : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left ..)
  obtain ⟨r,hr,H⟩ := complex_frame_transition_value (c := c) (L := L) h d hd hδ hR ht hM hD
  refine ⟨r,hr,?_⟩
  intro p U hp F G P P' a b B H₀ J Q V ha hb ha₁ S S' hab hba hGF
  have hhard (w) := (S.hard_change_of_pure S' hab hGF w).trans (mul_le_mul_of_nonneg_right
    (le_max_right .. : _ ≤ D) (norm_nonneg w))
  let T := blockTransition (a/b) (hardBlockChange S.N S'.N)
  have he := H hp ha hb ha₁ S S' (((div_le_iff₀ hb).mpr hab).trans (le_max_left ..)) hhard
  have hsec := S'.hard_estimates hR ht hM
  let A := (b/a)^4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA' : A ≤ 16 := (pow_le_pow_left₀ (div_nonneg hb.le ha.le) ((div_le_iff₀ ha).mpr hba) 4).trans_eq (by norm_num)
  have heq (v) (hv : v ∈ ball 0 r) : S.referenceObjective G v = (A:ℂ)*S'.normalizedObjective (T v) := by
    rw [(he v hv).2]
    unfold SampledPlanarResidual.referenceObjective
    rw [←mul_assoc,←Complex.ofReal_mul]
    congr 2
    dsimp [A]
    field_simp
    <;> ring
  constructor
  · intro v hv
    have H' := (hsec.1 _ (mem_ball_zero_iff.mpr (he v hv).1)).comp (f := T) (T.analyticAt v)
    exact (analyticAt_const.mul H').congr (Filter.EventuallyEq.symm
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hv) (fun z hz ↦ heq z hz)))
  · intro v hv
    rw [heq v hv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hA]
    exact mul_le_mul hA' (hsec.2.1 _ (mem_ball_zero_iff.mpr (he v hv).1)) (norm_nonneg _) (by norm_num)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
