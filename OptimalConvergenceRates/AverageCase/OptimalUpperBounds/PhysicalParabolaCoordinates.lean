import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPhysicalChartGerm
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveParabolaPolynomial
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RationalCurveCoefficient
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParabolaJetVariation

/-! Exact quartic and fifth on a parabola in the original Gaussian Taylor
coordinates. In degree four the extra term on the straight line is the
first coefficient discarded by truncating the numerator. -/

noncomputable section

open Set Metric Complex Polynomial Filter Finset
open scoped Topology
open OptimalConvergenceRates.AverageCase.Kostlan
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def projectiveJetDefect {n d : ℕ} (p : Fin n → ℝ) (U : ChartFrame n) (F : Form (n+1) (2*d)) :=
  let D := rationalDenominator d p U
  let J := fullProjectiveJet p U F
  (jetMul (D : MvPowerSeries _ ℝ) J).val-D*J.val

theorem projectiveJetDefect_low {n d : ℕ} (p : Fin n → ℝ) (U : ChartFrame n) (F : Form (n+1) (2*d))
    {e : Fin n →₀ ℕ} (he : e.degree ≤ 2*d) : (projectiveJetDefect p U F).coeff e=0 := by
  let D := rationalDenominator d p U
  let J := fullProjectiveJet p U F
  change (((((D : MvPowerSeries _ ℝ)*(J.val : MvPowerSeries _ ℝ)).truncTotal (2*d+1)) -D*J.val).coeff e)=0
  rw [MvPolynomial.coeff_sub,MvPowerSeries.coeff_truncTotal _ (Nat.lt_succ_of_le he),
    ←MvPolynomial.coe_mul,MvPolynomial.coeff_coe,sub_self]

theorem projectiveJetDefect_fifth_of_degree {n d : ℕ} (hd : 5 ≤ 2*d)
    (p : Fin n → ℝ) (U : ChartFrame n) (F : Form (n+1) (2*d)) (v : Fin n → ℂ) :
    (projectiveParabolaPolynomial v 0 (projectiveJetDefect p U F)).coeff 5=0 :=
  projective_curve_zero_coeff _ _ _ (fun _ he ↦ projectiveJetDefect_low p U F (he.trans hd))

theorem sampled_raw_parabola_coefficients {h d : ℕ} (hd : 4 ≤ 2*d)
    {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (ℓ w : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) :
    let T := physicalBlockMap ha.ne' hδ.ne' S.N
    let m : ℂ := ((2/(δ^2*a^4):ℝ):ℂ)
    let J₀ := (fullProjectiveJet p U F).val
    let D := rationalDenominator d p U
    let A := projectiveParabolaPolynomial (T ℓ) (T w)
    let A₀ := projectiveParabolaPolynomial (T ℓ) 0
    parabolaQuarticValue S.f 0 ℓ w=m*(A J₀).coeff 4 ∧
    parabolaFifthValue S.f 0 ℓ w=m*((A J₀).coeff 5+
      (A₀ (projectiveJetDefect p U F)).coeff 5/(A₀ D).coeff 0) := by
  intro T m J₀ D A A₀
  let μ : ℂ := (spherePolyMin F.toMvPolynomial : ℝ)
  let N := (jetMul (D : MvPowerSeries _ ℝ) (fullProjectiveJet p U F)).val
  let v (z : ℂ) := z • ℓ+z^2 • w
  have hv : AnalyticAt ℂ v 0 := (analyticAt_id.smul analyticAt_const).add ((analyticAt_id.pow 2).smul analyticAt_const)
  have hz : v 0=0 := by simp [v]
  obtain ⟨q,hq⟩ := (show AnalyticAt ℂ S.f (v 0) by rw [hz]; exact S.analytic_objective).comp hv
  have hq' : HasFPowerSeriesAt (fun z : ℂ ↦ S.f ((0 : (Fin 2 → ℂ) × (Fin (1+h) → ℂ))+(z • ℓ+z^2 • w))) q 0 := by
    simpa only [zero_add,Function.comp_def,v] using hq
  have hN (y : Fin (3+h) → ℂ) : chartNumerator F (realSlice p+complexFrame U y)=evalComplex y N := by
    have H := congrArg (evalComplex y) (fullProjectiveJet_numerator (d := d) p U (fullProjectiveJet p U F))
    rw [LinearEquiv.symm_apply_apply,evalComplex_affinePullback,evalComplex_chartNumerator] at H
    exact H
  have hsv : Tendsto v (𝓝 0) (𝓝 0) := by simpa only [hz] using hv.continuousAt.tendsto
  have hden' : chartDenominator (realSlice p) ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (chartDenominator_norm_lower (by simp [realSlice])))
  have hd0 (w' : Fin (3+h) → ℂ) : (projectiveParabolaPolynomial (T ℓ) w' D).eval 0=(chartDenominator (realSlice p))^d := by
    rw [projectiveParabolaPolynomial_eval,evalComplex_rationalDenominator]
    simp
  have hD : (A D).eval 0 ≠ 0 := (hd0 (T w)) ▸ pow_ne_zero _ hden'
  have hg : S.f ∘ v =ᶠ[𝓝 0] fun z ↦ (C m*(A N-C μ*A D)).eval z/(A D).eval z := by
    filter_upwards [hsv.eventually (sampled_physical_chart_germ S),
      (A D).continuous.continuousAt.eventually_ne hD] with z hval hDz
    change S.f (v z)=_
    rw [hval]
    change m*(projectiveValue F (realSlice p+complexFrame U (T (v z)))-μ)=_
    have hTv : T (v z)=z • T ℓ+z^2 • T w := by simp [v]
    rw [projectiveValue,hN,←evalComplex_rationalDenominator,hTv,
      ←projectiveParabolaPolynomial_eval (T ℓ) (T w) N z,
      ←projectiveParabolaPolynomial_eval (T ℓ) (T w) D z]
    simp only [eval_mul,eval_C,eval_sub]
    change m*((A N).eval z/(A D).eval z-μ)=_ 
    field_simp [hDz]
    <;> ring
  let Q₀ := C m*(A J₀-C μ)
  have he : C m*(A N-C μ*A D)-A D*Q₀=C m*A (projectiveJetDefect p U F) := by
    change _ = C m*A (N-D*J₀)
    rw [map_sub,map_mul]
    dsimp only [Q₀]
    ring
  obtain ⟨hl,hh⟩ := rational_curve_first_error _ (A D) Q₀ hD 5 (fun i hi ↦ by
    rw [he,coeff_C_mul,projective_curve_zero_coeff (T ℓ) (T w) _ (fun e he ↦
      projectiveJetDefect_low p U F (he.trans (by omega))),mul_zero]) hq hg
  have hline := projective_curve_leading_coeff (T ℓ) (T w) (k := 5) (projectiveJetDefect p U F)
    (fun e he ↦ projectiveJetDefect_low p U F (by omega))
  have hden : (A D).coeff 0=(A₀ D).coeff 0 := by
    simp only [coeff_zero_eq_eval_zero]; exact (hd0 (T w)).trans (hd0 0).symm
  constructor
  · rw [←show q.coeff 4=parabolaQuarticValue S.f 0 ℓ w from parabola_quartic_tensor S.analytic_objective hq',hl 4 (by decide)]
    simp [Q₀,coeff_C_mul]
  · rw [←show q.coeff 5=parabolaFifthValue S.f 0 ℓ w from parabola_fifth_tensor S.analytic_objective hq',
      hh,he,coeff_C_mul,hden]
    rw [coeff_C_mul,show (A (projectiveJetDefect p U F)).coeff 5=_ from hline]
    simp [Q₀,coeff_C_mul]
    ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
