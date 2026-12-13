import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MeasurableGrowthTest
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AffineSignedObservation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.UniformSignedObservation

/-! The measurable growth test on the affine frame agrees with the actual
stationary objective over the whole translated and rescaled real disk. -/

noncomputable section

open Set Metric MeasureTheory
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem affine_micro_growth_test (h d : ℕ) (r δ j A e sc hc L Y κ : ℝ) (x : Fin 2 → ℝ) :
    ∃ E : Set (MovingParameters (3+h) d), MeasurableSet E ∧
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)) (F : Form ((3+h)+1) (2*d)) (f : TiltPlane → ℝ),
      ContinuousOn f (tiltSamplingDisk Y) →
      EqOn (fun y ↦ microProfile (rawSignedProfile p U F r δ j A e sc hc) x L (WithLp.ofLp y))
        f (tiltSamplingDisk Y) →
      ((F,(frameParameters p U).1) ∈ E ↔ ¬HasQuadraticGrowth f (tiltSamplingDisk Y) κ 0) := by
  let obs (u : MovingParameters (3+h) d) (y : TiltPlane) :=
    microProfile (affineSignedProfile u r δ j A e sc hc) x L (WithLp.ofLp y)
  have hm (y : TiltPlane) : Measurable (fun u ↦ obs u y) := by
    have hu : Measurable (fun u : MovingParameters (3+h) d ↦ (u,x+L • WithLp.ofLp y)) :=
      measurable_id.prodMk measurable_const
    exact ((measurable_affineSignedProfile (h := h) (d := d) r δ j A e sc hc).comp hu).const_mul ((L^4)⁻¹)
  obtain ⟨E,hE,H⟩ := measurable_growth_failure_test (tiltSamplingDisk_compact Y) κ obs (fun y _ ↦ hm y)
  refine ⟨E,hE,?_⟩
  intro p U F f hf he
  apply H _ f hf
  dsimp only [obs]
  rw [affineSignedProfile_frame]
  exact he

theorem signed_micro_disk_observation (h : ℕ) {R t H J k : ℝ} (hR : 0 < R)
    (hJ : 0 ≤ J) (hk : 0 < k) (hkR : 16*k ≤ R) (hkt : k < t) (hkH : k < H/2) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d : ℕ} (hd : 4 ≤ 2*d)
      {a δ c B M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {l j A L X Y : ℝ} (hj : 0 < j) (hA : 0 < A) (hL : 0 < L)
      (hl : 0 < l) (hla : l ≤ a) (hal : a ≤ 2*l) (hY : 0 ≤ Y) (e : ℝ),
      P.r/l ≤ η → P.r/(l*j)*(1+j+|e|)*(X+5) ≤ η → ∀ x : Fin 2 → ℝ, ‖x‖+L*Y ≤ X →
      let f := realChartValue (S.signedProfile P.threshold_pos hj A e)
      let g := rawSignedProfile p U F P.r δ j A e (δ*l*R) (δ^2*l^4*k^2/2)
      let obj (y : TiltPlane) := microProfile f x L (WithLp.ofLp y)
      rawSignedObservation hd p U F P.r δ j A e (δ*l*R) (δ^2*l^4*k^2/2) L x =
        S.signedWellObservation hd hj A e L x 0 ∧
      ContinuousOn obj (tiltSamplingDisk Y) ∧
      EqOn (fun y ↦ microProfile g x L (WithLp.ofLp y)) obj (tiltSamplingDisk Y) := by
  obtain ⟨η,hη,Hpatch⟩ := signed_observation_cutoff_conditions h hJ hk hkt
  refine ⟨η,hη,?_⟩
  intro d hd a δ c B M Q V ha hδ p U F P S l j A L X Y hj hA hL hl hla hal hY e hσ hscale x hx f g obj
  have hp := Hpatch P.threshold_pos hl hla hj e hσ hscale
  have hin (y : Fin 2 → ℝ) (hy : ‖y‖ ≤ Y) : ‖x+L • y‖ ≤ X := by
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_of_nonneg hL.le]
    linarith only [mul_le_mul_of_nonneg_left hy hL.le,hx]
  have hrow := S.rawSignedObservation_eq hd hj hA hL hl hla hal hk.le hkR hR hkH e x 0 isOpen_ball
    (mem_ball_zero_iff.mpr (by linarith only [hin 0 (by simpa using hY)] : ‖x+L • 0‖ < X+1))
    (fun z hz ↦ hp z (by linarith only [mem_ball_zero_iff.mp hz]))
  refine ⟨by simpa only [smul_zero,add_zero] using hrow,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    let z := x+L • y
    have hz : ‖z‖ ≤ X := hin y (mem_closedBall_zero_iff.mp hy)
    have hρ := div_pos P.threshold_pos (mul_pos ha hj)
    let T := signedChartFrame hρ.ne' hj.ne' e
    have hw : complexFrame T (realSlice z) ∈ ball 0 t := by
      rw [complexFrame_real,mem_ball_zero_iff,norm_realSlice_eq]
      have he : T z = (P.r/(a*j)) • signedFifthDirection j e z := by ext i; fin_cases i <;> rfl
      rw [he]
      exact (hp z (by linarith only [hz])).2.1
    have hreg : AnalyticAt ℝ f z := analytic_realChartValue
      (analyticAt_const.mul ((S.analytic_section _ hw).comp ((complexFrame T).analyticAt _)))
    have hc : Continuous (fun w : TiltPlane ↦ x+L • WithLp.ofLp w) :=
      continuous_const.add ((PiLp.continuous_ofLp ..).const_smul L)
    have hu : ContinuousAt (fun w : TiltPlane ↦ f (x+L • WithLp.ofLp w)) (WithLp.toLp 2 y) :=
      hreg.continuousAt.comp (f := fun w : TiltPlane ↦ x+L • WithLp.ofLp w) hc.continuousAt
    exact (continuousAt_const.mul hu).continuousWithinAt
  · rintro _ ⟨y,hy,rfl⟩
    have hz := hin y (mem_closedBall_zero_iff.mp hy)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp (x+L • y) (by linarith only [hz])
    exact congrArg ((L^4)⁻¹ * ·) (S.rawSignedProfile_eq (by omega) hj hA hl hla hal hk.le hkR hR hkH e _ h₁ h₂ h₃ h₄)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
