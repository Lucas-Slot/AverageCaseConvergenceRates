import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerAxisProjection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DirectionalWienerDivision

/-! A pure quintic column on either axis. Restricting its image to a second
axis pays only the norm of the restricted quadratic column. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def axisQuinticColumn (e : Bool) (p : BidiskWiener) (i : ℕ × ℕ) :=
  if onWienerAxis e i ∧ 5 ≤ i.1+i.2 then wienerShift (lineQuinticShift i) p else 0

def axisQuinticLift (e : Bool) (p : BidiskWiener) :=
  coefficientSeriesLift (axisQuinticColumn e p) ‖p‖ (fun i ↦ by
    unfold axisQuinticColumn
    split_ifs
    · exact wienerShift_le .. 
    · simp)

theorem axisQuinticLift_norm (e : Bool) (p : BidiskWiener) : ‖axisQuinticLift e p‖ ≤ ‖p‖ :=
  coefficientSeriesLift_norm _ (norm_nonneg _) _

theorem axisQuinticLift_restrict (e r : Bool) (p : BidiskWiener) :
    ‖(wienerAxis r).comp (axisQuinticLift e p)‖ ≤ ‖wienerAxis r p‖ := by
  let col (i : ℕ × ℕ) := wienerAxis r (axisQuinticColumn e p i)
  have hc (i : ℕ × ℕ) : ‖col i‖ ≤ ‖wienerAxis r p‖ := by
    unfold col axisQuinticColumn
    split_ifs
    · rw [wienerAxis_shift]
      split_ifs
      · exact wienerShift_le ..
      · simp
    · simp
  have he : (wienerAxis r).comp (axisQuinticLift e p)=coefficientSeriesLift col ‖wienerAxis r p‖ hc := by
    apply coefficientSeries_ext
    intro i
    simp [col,axisQuinticLift]
  rw [he]
  exact coefficientSeriesLift_norm _ (norm_nonneg _) _

def twoAxisLift (w : Fin 6 → BidiskWiener) (s : Bool → BidiskWiener) (a b : ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hw : ∀ i, ‖w i‖ ≤ D) :=
  lineMixedLift w hD hw+a • ((axisQuinticLift true (s true)).comp (wienerAxis true))+
    b • ((axisQuinticLift false (s false)).comp (wienerAxis false))

theorem twoAxisLift_bounds (w : Fin 6 → BidiskWiener) (s : Bool → BidiskWiener) {a b D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D) (hw : ∀ i, ‖w i‖ ≤ D) (F : BidiskWiener) :
    ‖twoAxisLift w s a b hD hw F‖ ≤ D*‖F‖+a*‖s true‖*‖wienerAxis true F‖+
      b*‖s false‖*‖wienerAxis false F‖ ∧
    ∀ r, ‖wienerAxis r (twoAxisLift w s a b hD hw F)‖ ≤
      D*‖F‖+a*‖wienerAxis r (s true)‖*‖wienerAxis true F‖+
        b*‖wienerAxis r (s false)‖*‖wienerAxis false F‖ := by
  let W := lineMixedLift w hD hw
  let G (e : Bool) := axisQuinticLift e (s e) (wienerAxis e F)
  have hW : ‖W F‖ ≤ D*‖F‖ := (W.le_opNorm F).trans (mul_le_mul_of_nonneg_right
    (coefficientSeriesLift_norm _ hD _) (norm_nonneg _))
  have hG (e : Bool) : ‖G e‖ ≤ ‖s e‖*‖wienerAxis e F‖ := ((axisQuinticLift e (s e)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (axisQuinticLift_norm ..) (norm_nonneg _))
  have H (X Y Z : BidiskWiener) :
      ‖X+a • Y+b • Z‖ ≤ ‖X‖+a*‖Y‖+b*‖Z‖ := by
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_of_nonneg hb]
    apply add_le_add _ le_rfl
    simpa only [norm_smul,Real.norm_of_nonneg ha] using norm_add_le X (a • Y)
  change ‖W F+a • G true+b • G false‖ ≤ _ ∧ ∀ r, ‖wienerAxis r (W F+a • G true+b • G false)‖ ≤ _
  constructor
  · have hh := H (W F) (G true) (G false)
    linarith only [hh,hW,mul_le_mul_of_nonneg_left (hG true) ha,mul_le_mul_of_nonneg_left (hG false) hb]
  · intro r
    simp only [map_add,map_smul]
    have h₀ := ((wienerAxis r).le_opNorm (W F)).trans ((mul_le_of_le_one_left (norm_nonneg _) (wienerAxis_norm r)).trans hW)
    have h₁ (e : Bool) : ‖wienerAxis r (G e)‖ ≤ ‖wienerAxis r (s e)‖*‖wienerAxis e F‖ :=
      (((wienerAxis r).comp (axisQuinticLift e (s e))).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (axisQuinticLift_restrict ..) (norm_nonneg _))
    have hh := H (wienerAxis r (W F)) (wienerAxis r (G true)) (wienerAxis r (G false))
    linarith only [hh,h₀,mul_le_mul_of_nonneg_left (h₁ true) ha,mul_le_mul_of_nonneg_left (h₁ false) hb]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
