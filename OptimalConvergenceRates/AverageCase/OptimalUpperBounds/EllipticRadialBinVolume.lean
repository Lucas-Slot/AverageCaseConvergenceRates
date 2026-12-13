import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellPreShearVolume

/-! # Weighted volumes of the true elliptic Taylor windows

On positive radial bins the harmonic widths acquire the balanced annulus factor.
On the bin of radius comparable to the square root of the Taylor error the wider
cubic and slope windows already give the required power. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The cubic center equations may be measured in the quartic's normal frame or
in a fixed bounded frame chosen before the Gaussian sample. -/
inductive EllipticCubicFrame (D : ℝ)
  | normal
  | fixed (p : Fin 3 → ℝ) (bound : ‖p‖ ≤ D)

def EllipticCubicFrame.chart {D : ℝ} (frame : EllipticCubicFrame D) :
    (Fin 12 → ℝ) → Fin 12 → ℝ :=
  match frame with
  | .normal => ellipticNonlinearJetChart
  | .fixed p _ => fun w ↦ ellipticPreShearChart (p,w)

/-- The measured nonlinear window in raw monomial coordinates at a fixed center. -/
def ellipticRadialWindow {D : ℝ} (frame : EllipticCubicFrame D) (w₄ w₃ Δ w₂ a : ℝ) :
    Set (Fin 12 → ℝ) :=
  frame.chart '' (closedBall 0 D ∩ rectangularBox (ellipticNonlinearWidths D w₄ w₃ Δ w₂ a))

theorem measurableSet_ellipticRadialWindow {D : ℝ} (frame : EllipticCubicFrame D)
    (w₄ w₃ Δ w₂ a : ℝ) : MeasurableSet (ellipticRadialWindow frame w₄ w₃ Δ w₂ a) := by
  have hc : Continuous frame.chart := by
    cases frame with
    | normal => exact contDiff_ellipticNonlinearJetChart.continuous
    | fixed p _ =>
      exact contDiff_ellipticPreShearChart.continuous.comp (continuous_const.prodMk continuous_id)
  exact (((isCompact_closedBall _ _).inter_right isClosed_Icc).image hc).measurableSet

private theorem radial_window_volume {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (frame : EllipticCubicFrame D) (w₄ w₃ Δ w₂ a : ℝ),
      0 ≤ w₄ → 0 ≤ w₃ → 0 ≤ Δ → 0 ≤ w₂ → 0 ≤ a →
      volume (ellipticRadialWindow frame w₄ w₃ Δ w₂ a) ≤
        ENNReal.ofReal (C*w₄^2*w₃^2*Δ^2*w₂^2*a) := by
  obtain ⟨N,hN,Hn⟩ := elliptic_nonlinear_chart_volume D hD
  obtain ⟨F,_,Hf⟩ := elliptic_pre_shear_chart_volume D hD
  refine ⟨max N F,hN.trans_le (le_max_left ..),?_⟩
  intro frame w₄ w₃ Δ w₂ a hw₄ hw₃ hΔ hw₂ ha
  cases frame with
  | normal =>
    apply (Hn _ _ _ _ _ hw₄ hw₃ hΔ hw₂ ha).trans
    gcongr
    exact le_max_left ..
  | fixed p hp =>
    apply (Hf p hp _ _ _ _ _ hw₄ hw₃ hΔ hw₂ ha).trans
    gcongr
    exact le_max_right ..

/-- A common constant for both types of radial bin. The first factor in each bound
is the relative repair height, the second is the exceptional slope area up to (8π). -/
theorem elliptic_radial_bin_cost {D K : ℝ} (hD : 0 < D) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (frame : EllipticCubicFrame D) {τ ρ Δ : ℝ}, 0 < τ → 0 < ρ → 0 ≤ Δ →
      (∀ β : ℝ, 0 ≤ β → β ≤ 1 → β*ρ^4 ≤ τ →
        ENNReal.ofReal (K*ρ^5) * ENNReal.ofReal ((K*ρ)*(K*τ*ρ^3)*(K*τ*ρ^3)) *
          volume (ellipticRadialWindow frame (K*τ*β) (K*τ*ρ*β) (K*Δ)
            (K*τ*ρ^2*β) (K*ρ^2)) ≤ ENNReal.ofReal (Δ^2*(C*τ^13))) ∧
      (ρ ≤ 1 → ρ^2 ≤ K*τ →
        ENNReal.ofReal (K*ρ^5) * ENNReal.ofReal ((K*ρ)*(K*τ*ρ^3)*(K*τ*ρ^2)) *
          volume (ellipticRadialWindow frame (K*τ) (K*τ) (K*Δ)
            (K*τ*ρ^2) (K*ρ^2)) ≤ ENNReal.ofReal (Δ^2*(C*τ^13))) := by
  obtain ⟨J,hJ,H⟩ := radial_window_volume hD
  let L := J*K^13
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨L*(1+K^5),by positivity,?_⟩
  intro frame τ ρ Δ hτ hρ hΔ
  have hinc : L ≤ L*(1+K^5) := le_mul_of_one_le_right hL.le (by linarith only [pow_nonneg hK.le 5])
  constructor
  · intro β hβ hβ₁ hbal
    apply (mul_le_mul_of_nonneg_left (H frame (K*τ*β) (K*τ*ρ*β) (K*Δ) (K*τ*ρ^2*β) (K*ρ^2)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)) bot_le).trans
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc _ = Δ^2 * (L * (τ^8 * (β*(β*ρ^4)^5))) := by dsimp only [L]; ring
         _ ≤ Δ^2 * (L * (τ^8 * (1*τ^5))) := by gcongr
         _ = Δ^2*(L*τ^13) := by ring
         _ ≤ _ := by gcongr
  · intro hρ₁ hsmall
    apply (mul_le_mul_of_nonneg_left (H frame (K*τ) (K*τ) (K*Δ) (K*τ*ρ^2) (K*ρ^2)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)) bot_le).trans
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hc : L*K^5 ≤ L*(1+K^5) := mul_le_mul_of_nonneg_left (by linarith) hL.le
    calc _ = Δ^2*(L*(τ^8*ρ^17)) := by dsimp only [L]; ring
         _ ≤ Δ^2*(L*(τ^8*ρ^10)) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ₁ (by decide : 10 ≤ 17))
                  (pow_nonneg hτ.le _)) hL.le) (sq_nonneg _)
         _ = Δ^2*(L*(τ^8*(ρ^2)^5)) := by ring
         _ ≤ Δ^2*(L*(τ^8*(K*τ)^5)) := by gcongr
         _ = Δ^2*((L*K^5)*τ^13) := by ring
         _ ≤ _ := by gcongr

/-- Positive radial bins use the annulus factor. The smallest bin permits the full
cubic window and uses only the coarser slope estimate. -/
inductive EllipticRadialBin
  | positive
  | small

namespace EllipticRadialBin

def factor (τ ρ : ℝ) : ℝ := min 1 (τ/ρ^4)

def admissible (bin : EllipticRadialBin) (K τ ρ : ℝ) : Prop :=
  match bin with
  | .positive => True
  | .small => ρ ≤ 1 ∧ ρ^2 ≤ K*τ

def window (bin : EllipticRadialBin) {D : ℝ} (frame : EllipticCubicFrame D) (K τ ρ Δ : ℝ) :
    Set (Fin 12 → ℝ) :=
  match bin with
  | .positive => ellipticRadialWindow frame (K*τ*factor τ ρ) (K*τ*ρ*factor τ ρ) (K*Δ)
      (K*τ*ρ^2*factor τ ρ) (K*ρ^2)
  | .small => ellipticRadialWindow frame (K*τ) (K*τ) (K*Δ) (K*τ*ρ^2) (K*ρ^2)

def slopeRadius (bin : EllipticRadialBin) (K τ ρ : ℝ) : ℝ :=
  match bin with
  | .positive => K*τ*ρ^3
  | .small => K*τ*ρ^2

theorem measurableSet_window (bin : EllipticRadialBin) {D : ℝ} (frame : EllipticCubicFrame D)
    (K τ ρ Δ : ℝ) : MeasurableSet (bin.window frame K τ ρ Δ) := by
  cases bin <;> apply measurableSet_ellipticRadialWindow

theorem slopeRadius_nonneg (bin : EllipticRadialBin) {K τ ρ : ℝ}
    (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ) : 0 ≤ bin.slopeRadius K τ ρ := by
  cases bin <;> dsimp only [slopeRadius] <;> positivity

theorem window_cost {D K : ℝ} (hD : 0 < D) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (bin : EllipticRadialBin) (frame : EllipticCubicFrame D) {τ ρ Δ : ℝ},
      0 < τ → 0 < ρ →
      0 ≤ Δ → bin.admissible K τ ρ →
      ENNReal.ofReal (K*ρ^5) *
          ENNReal.ofReal ((K*ρ)*(K*τ*ρ^3)*bin.slopeRadius K τ ρ) *
          volume (bin.window frame K τ ρ Δ) ≤ ENNReal.ofReal (Δ^2*(C*τ^13)) := by
  obtain ⟨C,hC,H⟩ := elliptic_radial_bin_cost hD hK
  refine ⟨C,hC,?_⟩
  intro bin frame τ ρ Δ hτ hρ hΔ hadm
  cases bin with
  | small => exact (H frame hτ hρ hΔ).2 hadm.1 hadm.2
  | positive =>
    apply (H frame hτ hρ hΔ).1 (factor τ ρ)
    · exact le_min zero_le_one (by positivity)
    · exact min_le_left ..
    · exact (le_div_iff₀ (pow_pos hρ _)).mp (min_le_right ..)

end EllipticRadialBin
end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
