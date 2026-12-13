import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PlanarFailureEvent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TerminalHeightMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularMean

/-! Reduction of the annular mean of the genuine hierarchy gap to the
planar superlevel integral. All severe paths together cost order thirty-two. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan OptimalConvergenceRates.AverageCase.OptimalBounds
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem annular_planar_reduction {k d : ℕ} (hd : 3 ≤ 2*d) :
    let n := 3+k
    ∃ (L : NNReal) (K c B D C J γ : ℝ) (s₀ A : ℕ), 0 < L ∧ L ≤ 1 ∧ 0 < K ∧ 0 < c ∧ c ≤ 1 ∧
      1 ≤ B ∧ 0 < D ∧ 0 < C ∧ 0 < J ∧ 0 < γ ∧ 1 ≤ A ∧
      ∀ {r R V : ℝ} {N s : ℕ}, 0 < r → r ≤ (L:ℝ)/2 → 0 < R → R ≤ c*r → B ≤ V → n+7 ≤ N →
        s₀ ≤ s → A*(2*d) ≤ s →
        let δ := (1/((n:ℝ)+1))*R/4
        let E := J*(8*(s:ℝ))^n*(4*Form.coefficientRadiusBound (n+1) (2*d)+D+
          3*((N:ℝ)*V+D))*Real.exp (-γ*s*δ)
        240*(A:ℝ) ≤ s*δ → ENNReal.ofReal (annularMeanGap (n+1) (2*d) s) ≤
          ENNReal.ofReal (E+C*r^32) +
            ∫⁻ t in Ioo (0:ℝ) (D*r^4), law (n+1) (2*d) (planarFailureEvent K c B r R t V N) := by
  intro n
  obtain ⟨L,K,c,B,D,hL,hL₁,hK,hc,hc₁,hB,hD,H⟩ := stationary_height_split (k := k) (d := d)
  obtain ⟨C,hC,hsev⟩ := severePivotEvent_measure (k := k) hd hK.le hc hB
  obtain ⟨A,J,γ,hA,hJ,hγ,hglue⟩ := gap_le_of_chart_heights (n := n) (by dsimp [n]; omega)
  obtain ⟨s₀,K₀,hrep⟩ := GapRegularity.exists_fixedDegreeRepair (n := n+1) (D := 2*d) (by dsimp [n]; omega)
  refine ⟨L,K,c,B,D,D*C,J,γ,s₀,A,hL,hL₁,hK,hc,hc₁,hB,hD,mul_pos hD hC,hJ,hγ,hA,?_⟩
  intro r R V N s hr hrL hR hRc hV hN hs hd' δ E hres
  let μ := law (n+1) (2*d)
  let S := radiusAnnulus (n+1) (2*d)
  let Y (G : Form (n+1) (2*d)) := sphereSOSError G.toMvPolynomial s
  let M := D*r^4
  let T (t : ℝ) := planarFailureEvent (n := n) (d := d) K c B r R t V N
  let Q := severePivotEvent (k := k) (d := d) K c B r
  let F := Form.coefficientRadiusBound (n+1) (2*d)
  have hF : 0 < F := Form.coefficientRadiusBound_pos ..
  have hV₀ : 0 ≤ V := (zero_le_one.trans hB).trans hV
  have hE : 0 ≤ E := by change 0 ≤ J*(8*(s:ℝ))^n*(4*F+D+3*((N:ℝ)*V+D))*_; positivity
  have hM : 0 ≤ M := mul_nonneg hD.le (pow_nonneg hr.le _)
  have hr₁ : r ≤ 1 := by have : (L:ℝ) ≤ 1 := hL₁; linarith
  have hMD : M ≤ D := mul_le_of_le_one_right hD.le (pow_le_one₀ hr.le hr₁)
  have hh (G : Form (n+1) (2*d)) (hG : G.bwNorm ≤ 2) {t : ℝ} (ht : 0 ≤ t) (htM : t ≤ M)
      (hf : chartHeightsBounded G R t V N) : Y G ≤ t+E := by
    have hcG := hglue G hR (hRc.trans (mul_le_one₀ hc₁ hr.le hr₁)) ht hV₀ hres hd' hf
    have hcoeff : G.coeffL1 ≤ 2*F := G.coeffL1_le_bwNorm_mul_coefficientRadiusBound.trans (mul_le_mul_of_nonneg_right hG hF.le)
    apply hcG.trans
    apply add_le_add le_rfl
    change J*(8*(s:ℝ))^n*_ * Real.exp (-γ*s*δ) ≤ J*(8*(s:ℝ))^n*(4*F+D+3*((N:ℝ)*V+D))*Real.exp (-γ*s*δ)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  obtain ⟨hdet,hsplit⟩ := H hr hrL hRc hV hN
  have hcap (G : Form (n+1) (2*d)) (hG : G ∈ S) : Y G ≤ E+M := by
    have hG' : G.bwNorm ≤ 2 := hG.2
    simpa only [add_comm E M] using hh G hG' hM le_rfl (hdet G hG')
  have hY : Measurable Y := (GapRegularity.continuous_sphereSOSError (by omega) hrep hs).measurable
  have hmean := terminal_height_mean μ (measurableSet_radiusAnnulus ..) Y hY hE hM hcap Q T (by
    intro t ht G hG
    have hG' : G.bwNorm ≤ 2 := hG.1.2
    apply hsplit t ht.le
    refine ⟨hG',fun hf ↦ ?_⟩
    have htM : t ≤ M := by linarith [hG.2,hcap G hG.1]
    linarith [hG.2,hh G hG' ht.le htM hf])
  have hi := GapRegularity.integrable_sphereSOSError_law (by omega) hrep hs
  have hn := GapRegularity.sphereSOSError_nonneg_of_repair (by omega) hrep hs
  change ENNReal.ofReal (∫ G in S, Y G ∂μ) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn)]
  apply hmean.trans
  apply add_le_add _ le_rfl
  rw [ENNReal.ofReal_add hE (by positivity)]
  apply add_le_add le_rfl
  calc ENNReal.ofReal M * μ Q ≤ ENNReal.ofReal M * ENNReal.ofReal (C*r^28) :=
          mul_le_mul_right (hsev hr hr₁) _
       _ = _ := by rw [← ENNReal.ofReal_mul hM]; congr 1; dsimp [M]; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
