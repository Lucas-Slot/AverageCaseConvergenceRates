import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedFlagSampling
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedShellFlagVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SeparatedShellFlagMean

/-! A joint height bound for sampled residuals controls the integral over every failed planar stop. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stopped_shell_height_mean (h d : ℕ) (hd : 2 ≤ d) {K c B : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) :
    ∃ Z C₀ v δ τ R t H J M Q V : ℝ, 0 ≤ Z ∧ 0 ≤ C₀ ∧ 0 < v ∧ ∃ hδ : 0 < δ,
      0 < τ ∧ 0 < R ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < M ∧ 0 < Q ∧ 0 ≤ V ∧
      ∀ {r l S R' V' Y : ℝ} {N : ℕ}, 0 < r → 0 < l → τ⁻¹ ≤ S →
      ∀ g : Form ((3+h)+1) (2*d) × PhysicalFlagSample h → ℝ≥0∞, Measurable g →
      (∀ {F : Form ((3+h)+1) (2*d)} {θ : PhysicalFlagSample h} {U : ChartFrame (3+h)}
        {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a},
        let z := physicalFlagParameters θ
        θ ∈ physicalFlagDomain h Z → ‖F‖ ≤ max Z (Z^2) → z = (frameParameters z.1 U).1 →
        ‖frameParameters z.1 U‖ ≤ max Z (Z^2) → P.r = r → l ≤ a → a ≤ 2*l →
        (∀ i : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) z.1 U F
          (derivativeSlotEmbedding (by omega) i)| ≤ C₀ * jetWidth r a (slotKind i)) →
        SampledPlanarResidual F z.1 U P a δ ha hδ c B R t H J M Q V →
        ∀ y ∈ Ioo (0:ℝ) Y, ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g (F,θ)) →
      let μ := law ((3+h)+1) (2*d)
      (∫⁻ y in Ioo (0:ℝ) Y, μ (separatedShellFailure K c B r R' y V' S (2*l) N)) ≤
        (((3+h)+1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (v * (r^(6+4*h)*l^h/l^3)))⁻¹ *
          ∫⁻ z, g z ∂μ.prod volume := by
  let F₀ := 2 * Form.coefficientRadiusBound ((3+h)+1) (2*d)
  have hF₀ : 0 ≤ F₀ := by
    dsimp [F₀]
    exact mul_nonneg (by norm_num) (Form.coefficientRadiusBound_pos _ _).le
  obtain ⟨Z,C₀,b,δ,τ,R,t,H,J,M,Q,V,hZ,hC₀,hb,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,hsample⟩ :=
    stopped_planar_flag_sampling h d hd hc hB hK hF₀ (X := 1) zero_le_one
  obtain ⟨v,hv,hvol⟩ := stopped_shell_flag_volume h hc hb
  refine ⟨Z,C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,?_⟩
  intro r l S R' V' Y N hr hl hS g hg Hcert μ
  have he : 0 < ENNReal.ofReal (v*(r^(6+4*h)*l^h/l^3)) := ENNReal.ofReal_pos.mpr (by positivity)
  apply separated_shell_flag_mean volume g hg he.ne' ENNReal.ofReal_ne_top
  intro y hy G hG
  obtain ⟨hG,j,p,P,T,hp,hf,hPK,hPr,path,hsep,ha,hfail⟩ := hG
  let F := permutedForm (pivotPermutation j) G
  have hF : ‖F‖ ≤ F₀ := form_norm_on_bw_ball _ (by simpa [F] using hG)
  have hla : l ≤ (T.L:ℝ) := by linarith only [ha.1]
  have hσ : P.r/(T.L:ℝ) ≤ τ := by
    rw [hPr,div_le_iff₀ (show 0 < (T.L:ℝ) from T.radius_pos)]
    have h := (mul_le_mul_of_nonneg_right hS hr.le).trans hsep.le
    rw [← div_eq_inv_mul] at h
    linarith only [(div_le_iff₀ hτ).mp h]
  obtain ⟨W,base,hdet,hin⟩ := hsample F p hF hp hf path hPK.le hσ
  refine ⟨j,?_⟩
  rw [← hPr]
  apply (hvol path hl hla ha.2).trans
  apply affine_sample_thickness W hdet base _ _ (measurableSet_le measurable_const
    (hg.comp (measurable_const.prodMk measurable_id)))
  intro u hu
  obtain ⟨hdom,hFn,U,hpar,hU,hbox,⟨res⟩⟩ := hin u hu
  exact Hcert hdom hFn hpar hU hPr hla ha.2 (hPr ▸ hbox) res y hy hfail

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
