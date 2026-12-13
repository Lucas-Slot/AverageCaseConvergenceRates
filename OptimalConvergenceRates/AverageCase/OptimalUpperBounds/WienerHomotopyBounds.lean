import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerResolvent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerSubstitution
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerQuarticGradient

/-! Uniform drift and Lipschitz estimates for the reverse quartic deformation.
The parameter is measured in units of the quintic division norm. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev WienerPair := BidiskWiener × BidiskWiener
abbrev WienerFlowState := BidiskWiener × WienerPair

def lowGradient : BidiskWiener →L[ℝ] WienerPair := (wienerLowDerivative true).prod (wienerLowDerivative false)

theorem lowGradient_bound (D : BidiskWiener) : ‖lowGradient D‖ ≤ 4*‖D‖ :=
  max_le ((wienerLowDerivative true).le_opNorm D |>.trans (mul_le_mul_of_nonneg_right (wienerLowDerivative_norm _) (norm_nonneg _)))
    ((wienerLowDerivative false).le_opNorm D |>.trans (mul_le_mul_of_nonneg_right (wienerLowDerivative_norm _) (norm_nonneg _)))

def gradientAlong (C : ℝ) (P H : WienerPair) (t : ℝ) (D : BidiskWiener) : WienerPair :=
  P + C⁻¹ • lowGradient D + (1-t) • H

def dividedTail (U V : BidiskWiener →L[ℝ] BidiskWiener) (C : ℝ) (P H : WienerPair)
    (tail : BidiskWiener) (t : ℝ) (D : BidiskWiener) : BidiskWiener :=
  neumannResolvent (wienerGradientChange U V (gradientAlong C P H t D)) tail

def reverseWienerField (U V : BidiskWiener →L[ℝ] BidiskWiener) (C : ℝ) (P H : WienerPair)
    (tail : BidiskWiener) (t : ℝ) (X : WienerFlowState) : WienerFlowState :=
  let F := dividedTail U V C P H tail t X.1
  (C • F,wienerSubst (U F) X.2,wienerSubst (V F) X.2)

/-- The parameter and spatial field for a chosen solution of the division equation. -/
def wienerLiftField (U V : BidiskWiener →L[ℝ] BidiskWiener) (C : ℝ)
    (S : ℝ → BidiskWiener → BidiskWiener) (t : ℝ) (X : WienerFlowState) : WienerFlowState :=
  let F := S t X.1
  (C • F,wienerSubst (U F) X.2,wienerSubst (V F) X.2)

def WienerLiftEstimates (S : ℝ → BidiskWiener → BidiskWiener) (C : ℝ) (H : WienerPair)
    (tail : BidiskWiener) : Prop :=
  ∀ {t s : ℝ}, t ∈ Icc (0:ℝ) 1 → s ∈ Icc (0:ℝ) 1 →
    ∀ {D E : BidiskWiener}, ‖D‖ ≤ 1/256 → ‖E‖ ≤ 1/256 →
      ‖S t D‖ ≤ 2*‖tail‖ ∧
        ‖S t D-S s E‖ ≤ (4*(2*C)*‖tail‖)*(C⁻¹*4*‖D-E‖+|t-s| *‖H‖)

theorem gradientAlong_small {C : ℝ} (hC : 0 < C) (P H : WienerPair)
    (hPH : 8*C*(‖P‖+‖H‖) ≤ 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {D : BidiskWiener} (hD : ‖D‖ ≤ 1/256) :
    (2*C)*‖gradientAlong C P H t D‖ ≤ 1/2 := by
  have hb : ‖gradientAlong C P H t D‖ ≤ ‖P‖+C⁻¹*(4*‖D‖)+‖H‖ := by
    apply (norm_add_le ..).trans
    apply add_le_add
    · apply (norm_add_le ..).trans
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (lowGradient_bound _) (inv_nonneg.mpr hC.le)) _
    · rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
  apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
  rw [show 2*C*(‖P‖+C⁻¹*(4*‖D‖)+‖H‖)=2*C*(‖P‖+‖H‖)+8*‖D‖ by field_simp <;> ring]
  linarith

theorem gradientAlong_difference {C : ℝ} (hC : 0 < C) (P H : WienerPair) (t s : ℝ) (D E : BidiskWiener) :
    ‖gradientAlong C P H t D-gradientAlong C P H s E‖ ≤ C⁻¹*4*‖D-E‖+|t-s| *‖H‖ := by
  have he : gradientAlong C P H t D-gradientAlong C P H s E = C⁻¹ • lowGradient (D-E)+(s-t) • H := by
    simp only [gradientAlong,map_sub,smul_sub,sub_smul]
    abel
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hC.le),Real.norm_eq_abs,abs_sub_comm s t,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (lowGradient_bound _) (inv_nonneg.mpr hC.le)) le_rfl

theorem dividedTail_estimates (U V : BidiskWiener →L[ℝ] BidiskWiener) {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) (P H : WienerPair) (tail : BidiskWiener)
    (hPH : 8*C*(‖P‖+‖H‖) ≤ 1) {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    {D E : BidiskWiener} (hD : ‖D‖ ≤ 1/256) (hE : ‖E‖ ≤ 1/256) :
    let F := dividedTail U V C P H tail
    ‖F t D‖ ≤ 2*‖tail‖ ∧
    ‖F t D-F s E‖ ≤ (4*(2*C)*‖tail‖)*(C⁻¹*4*‖D-E‖+|t-s| *‖H‖) := by
  intro F
  let G (t : ℝ) (D : BidiskWiener) := wienerGradientChange U V (gradientAlong C P H t D)
  have hn {s D} (hs : s ∈ Icc (0:ℝ) 1) (hD : ‖D‖ ≤ 1/256) : ‖G s D‖ ≤ 1/2 :=
    (wienerGradientChange_norm U V hC.le hU hV _).trans (gradientAlong_small hC P H hPH hs hD)
  obtain ⟨_,_,hh⟩ := neumannResolvent_inverse _ (hn ht hD)
  refine ⟨((neumannResolvent (G t D)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _)),?_⟩
  let δ := C⁻¹*4*‖D-E‖+|t-s| *‖H‖
  have hd : ‖G t D-G s E‖ ≤ (2*C)*δ := by
    rw [show G t D-G s E = wienerGradientChange U V (gradientAlong C P H t D-gradientAlong C P H s E) from (wienerGradientChange_sub ..).symm]
    exact (wienerGradientChange_norm U V hC.le hU hV _).trans (mul_le_mul_of_nonneg_left
      (gradientAlong_difference hC P H t s D E) (by positivity))
  change ‖(neumannResolvent (G t D)-neumannResolvent (G s E)) tail‖ ≤ _
  apply ((neumannResolvent (G t D)-neumannResolvent (G s E)).le_opNorm _).trans
  calc _ ≤ (4*((2*C)*δ))*‖tail‖ := mul_le_mul_of_nonneg_right ((neumannResolvent_lipschitz _ _ (hn ht hD) (hn hs hE)).trans
             (mul_le_mul_of_nonneg_left hd (by norm_num))) (norm_nonneg _)
       _ = _ := by dsimp [δ]; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
