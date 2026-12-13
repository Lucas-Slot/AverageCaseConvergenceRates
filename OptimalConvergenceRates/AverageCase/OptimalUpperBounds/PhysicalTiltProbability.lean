import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltGrowthCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltJetSlices

/-! A fixed projective Taylor box gains one power of the scale ratio when
its planar residual fails to have exact factors. Each section can have its
own base objective, disk center, and additive constants. -/

noncomputable section
open Set Metric Complex MeasureTheory
open scoped ENNReal ComplexOrder
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_tilt_window_probability {n d : ℕ} (B : ℝ) {M A T : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hT : 0 ≤ T) :
    ∃ D C V r₀ J : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < V ∧ 0 < r₀ ∧ 0 < J ∧
      ∀ {r ρ b : ℝ}, 0 < r → r ≤ r₀ → C*r ≤ 1 → 0 ≤ ρ → 0 ≤ b →
      ∀ (x : Fin n → ℝ) (U : ChartFrame n), ‖frameParameters x U‖ ≤ B →
      ∀ (I : Type) [Fintype I] (e : Fin 2 ⊕ I ≃ PoleJetIndex n (2*d) (2*d))
        (Y : Set (I → ℝ)), MeasurableSet Y → ∀ (E : Set (TiltPlane × (I → ℝ))), MeasurableSet E →
        (∀ z ∈ E, z.2 ∈ Y) →
        (∀ y ∈ Y, ∃ (P : TiltPlane → ℝ) (a₀ : TiltPlane), ContinuousOn P (tiltSamplingDisk D) ∧
          ∀ v, (v,y) ∈ E → ∃ a ∈ closedBall a₀ b, v=ρ • a ∧ ∃ f : (Fin 2 → ℂ) → ℂ,
            AnalyticOnNhd ℂ f (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M^2) ∧
            (∀ u : Fin 2 → ℝ, ‖u‖ ≤ 1 → 0 ≤ f (realSlice u)) ∧
            (∀ u : Fin 2 → ℝ, ‖u‖ ≤ r → (f (realSlice u)).re ≤ A*r^4) ∧
            (∃ t : ℝ, ∀ u : Fin 2 → ℝ, ‖u‖ ≤ D →
              (normalizedResidual f r (realSlice u)).re=tiltedObjective P a (WithLp.toLp 2 u)+t) ∧
            ¬ ∃ m ≤ 8, LocalSquareFactors f (r*T) 0 (r^4*V) m) →
        law (n+1) (2*d) ((fun G ↦ splitTiltJet e (projectiveTaylorBlock le_rfl x U G)) ⁻¹' E)
          ≤ ENNReal.ofReal (J*ρ^2*r*b)*volume Y := by
  obtain ⟨D,C,V,r₀,hD,hC,hV,h₀,H⟩ := tilt_growth_certificate hM hA hT
  obtain ⟨J,hJ,hjets⟩ := projective_tilt_windows (n := n) (d := d) B
  have hD₀ := zero_lt_one.trans_le hD
  refine ⟨D,C,V,r₀,J*(8*Real.pi*D*C),hD,hC,hV,h₀,by positivity,?_⟩
  intro r ρ b hr hrs hκ hρ hb x U hU I _ e Y hY E hE he hslice
  apply (hjets x U hU I e Y hY E hE he hb hρ (mul_pos hC hr) hκ
    (tiltSamplingDisk_compact D) (tiltSamplingDisk_nonempty hD₀.le) (tiltSamplingDisk_bound hD₀.le) ?_).trans_eq
  · rw [←mul_assoc,←ENNReal.ofReal_mul hJ.le]
    congr 2
    ring
  · intro y hy
    obtain ⟨P,a₀,hP,h⟩ := hslice y hy
    refine ⟨P,a₀,hP,?_⟩
    intro v hv
    obtain ⟨a,ha,hv',f,hf,hb',hn,hval,hre,hfail⟩ := h v hv
    exact ⟨a,ha,hv',fun hg ↦ hfail (H hr hrs le_rfl hκ hf hb' hn hval hre hg)⟩

theorem physical_tilt_probability {n d : ℕ} (B : ℝ) {M A T : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hT : 0 ≤ T) :
    ∃ D C V r₀ J : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < V ∧ 0 < r₀ ∧ 0 < J ∧
      ∀ {r ρ b : ℝ}, 0 < r → r ≤ r₀ → C*r ≤ 1 → 0 ≤ ρ → 0 ≤ b →
      ∀ (x : Fin n → ℝ) (U : ChartFrame n), ‖frameParameters x U‖ ≤ B →
      ∀ (I : Type) [Fintype I] (e : Fin 2 ⊕ I ≃ PoleJetIndex n (2*d) (2*d))
        (w : I → ℝ), (∀ j, 0 ≤ w j) → ∀ (E : Set (TiltPlane × (I → ℝ))), MeasurableSet E →
        (∀ z ∈ E, z.2 ∈ rectangularBox w) →
        (∀ y ∈ rectangularBox w, ∃ (P : TiltPlane → ℝ) (a₀ : TiltPlane), ContinuousOn P (tiltSamplingDisk D) ∧
          ∀ v, (v,y) ∈ E → ∃ a ∈ closedBall a₀ b, v=ρ • a ∧ ∃ f : (Fin 2 → ℂ) → ℂ,
            AnalyticOnNhd ℂ f (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M^2) ∧
            (∀ u : Fin 2 → ℝ, ‖u‖ ≤ 1 → 0 ≤ f (realSlice u)) ∧
            (∀ u : Fin 2 → ℝ, ‖u‖ ≤ r → (f (realSlice u)).re ≤ A*r^4) ∧
            (∃ t : ℝ, ∀ u : Fin 2 → ℝ, ‖u‖ ≤ D →
              (normalizedResidual f r (realSlice u)).re=tiltedObjective P a (WithLp.toLp 2 u)+t) ∧
            ¬ ∃ m ≤ 8, LocalSquareFactors f (r*T) 0 (r^4*V) m) →
        law (n+1) (2*d) ((fun G ↦ splitTiltJet e (projectiveTaylorBlock le_rfl x U G)) ⁻¹' E)
          ≤ ENNReal.ofReal (J*(∏ j, 2*w j)*ρ^2*r*b) := by
  obtain ⟨D,C,V,r₀,J,hD,hC,hV,h₀,hJ,H⟩ := physical_tilt_window_probability (n := n) (d := d) B hM hA hT
  refine ⟨D,C,V,r₀,J,hD,hC,hV,h₀,hJ,?_⟩
  intro r ρ b hr hrs hκ hρ hb x U hU I inst e w hw E hE he hslice
  apply (H hr hrs hκ hρ hb x U hU I e (rectangularBox w) measurableSet_Icc E hE he hslice).trans_eq
  rw [volume_rectangularBox w hw,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
