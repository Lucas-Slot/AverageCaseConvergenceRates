import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ComplexSoftVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPlanarResidual
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFrameBounds

/-! Uniform rational unit estimates off the hard stationary graph. They
hold on the full soft-hard product disk of a fixed sampled physical frame. -/

noncomputable section
open Set Metric Complex MvPolynomial
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def SampledPlanarResidual.exactProjectiveValue {h d : ℕ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (G : Form ((3+h)+1) (2*d)) (v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) : ℂ :=
  let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
  projectiveValue G (realSlice p + complexFrame (E.trans U) (S.I (packFlagProduct h v)))

theorem physical_slot_unit (h d j : ℕ) (hd : 1 ≤ d) (hj : j ≤ 2*d) {c δ R L : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)},
      ‖frameParameters p U‖ ≤ L → ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {B t H J M Q V : ℝ}
        (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
        (v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)), ‖v‖ ≤ r →
        (∀ G, AnalyticAt ℂ (S.exactProjectiveValue G) v) ∧
        ∀ (A : MvPolynomial (Fin 2) ℝ) (hA : A.IsHomogeneous j),
        let G := (fullProjectiveJet p U).symm (pureSoftJet hj A hA)
        let q := ((δ*a : ℝ) : ℂ)^j*evalComplex v.1 A
        ‖S.exactProjectiveValue G v-q‖ ≤ ‖q‖*(C*‖v‖) := by
  obtain ⟨r₀,C₀,hr₀,hC₀,hmult⟩ := complex_multiplier_bounds (3+h) d j hd hj L
  let D := max 1 (Real.sqrt ((3/4 : ℝ)*c))⁻¹
  let K := ((3+h : ℕ) : ℝ)*(δ*(4*D))
  have hD : 1 ≤ D := le_max_left ..
  have hD₀ := zero_lt_one.trans_le hD
  have hK : 0 < K := by dsimp [K]; positivity
  let r := min (R/2) (r₀/(8*K))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨r,C₀*(8*K),hr,by positivity,?_⟩
  intro p U hp a ha ha₁ F P B t H J M Q V S v hv
  let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
  let z := packFlagProduct h v
  let w := S.I z
  have hz : ‖z‖ = ‖v‖ := norm_packFlagProduct v
  have hzR : z ∈ ball 0 R := mem_ball_zero_iff.mpr (hz.trans_lt
    (lt_of_le_of_lt (hv.trans (min_le_left .. : r ≤ R/2)) (by linarith)))
  obtain ⟨hw,he,_⟩ := S.inverse z hzR
  have hE (i k) : |E (Pi.single k 1) i| ≤ δ*(4*D) := by
    have HH := coordinateFlagFrame_bound _ (sampledBlockFrame_bound ha hδ hD S.N S.hard_bound)
      (Pi.single k (1 : ℝ))
    rw [Pi.norm_single,norm_one,mul_one] at HH
    change ‖E (Pi.single k 1) i‖ ≤ _
    have hscale := mul_le_mul_of_nonneg_left ha₁ (show 0 ≤ δ*(4*D) by positivity)
    exact (norm_le_pi_norm _ _).trans (HH.trans (by linarith only [hscale]))
  have hEw : ‖complexFrame E w‖ ≤ (8*K)*‖v‖ := by
    apply (complexFrame_bound E hE (by positivity) w).trans
    change K*‖S.I z‖ ≤ _
    rw [hz] at hw
    linarith only [mul_le_mul_of_nonneg_left hw hK.le]
  have hry := (le_div_iff₀ (by positivity : 0 < 8*K)).mp (hv.trans (min_le_right .. : r ≤ r₀/(8*K)))
  obtain ⟨hκ,hden,hunit⟩ := hmult p U hp (complexFrame E w) (hEw.trans (by linarith only [hry]))
  constructor
  · intro G
    rw [evalComplex_rationalDenominator,←complexFrame_trans_apply] at hden
    have hden' : chartDenominator (realSlice p + complexFrame (E.trans U) w) ≠ 0 := by
      intro heq
      exact hden (by rw [heq,zero_pow (by omega : d ≠ 0)])
    let γ (u) := realSlice p + complexFrame (E.trans U) (S.I (packFlagProduct h u))
    have hi := (S.inverse_analytic z hzR).comp (f := packFlagProduct h) ((packFlagProduct h).analyticAt v)
    have hγ : AnalyticAt ℂ γ v := analyticAt_const.add
      (((complexFrame (E.trans U)).analyticAt w).comp (f := S.I ∘ packFlagProduct h) hi)
    have heq : projectiveValue G = fun u ↦ centeredChart G u + (spherePolyMin G.toMvPolynomial : ℂ) :=
      funext fun _ ↦ (sub_add_cancel ..).symm
    change AnalyticAt ℂ ((projectiveValue G) ∘ γ) v
    rw [heq]
    exact ((analyticAt_centeredChart G hden').add analyticAt_const).comp (f := γ) hγ
  · intro A hA G q
    have hh := complex_pure_soft_variation hj p U ha.ne' hδ.ne' S.N A hA v.1 v.2 w he hκ
    change ‖projectiveValue G _ - q‖ ≤ _
    rw [hh]
    change ‖q*_-q‖ ≤ _
    rw [←mul_sub_one,norm_mul]
    exact mul_le_mul_of_nonneg_left (hunit.trans ((mul_le_mul_of_nonneg_left hEw hC₀.le).trans_eq
      (mul_assoc ..).symm)) (norm_nonneg _)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
