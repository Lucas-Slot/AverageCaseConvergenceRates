import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexContactDivision

/-! The contact inverse runs in the coefficient norm with additional weight
on the vertical axis. Rescaling precisely those coefficients gives a bounded
Neumann inverse with constants independent of the vertex height. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexAxisScale (s : ℝ) : BidiskWiener →L[ℝ] BidiskWiener := 1 + (s-1) • wienerVertical

theorem vertexAxisScale_apply (s : ℝ) (f : BidiskWiener) :
    vertexAxisScale s f = f + (s-1) • wienerVertical f := rfl

theorem vertical_vertexAxisScale (s : ℝ) (f : BidiskWiener) :
    wienerVertical (vertexAxisScale s f) = s • wienerVertical f := by
  rw [vertexAxisScale_apply,map_add,map_smul,wienerVertical_retract,sub_smul,one_smul]
  abel

theorem vertexAxisScale_mul (s t : ℝ) (f : BidiskWiener) :
    vertexAxisScale s (vertexAxisScale t f) = vertexAxisScale (s*t) f := by
  rw [vertexAxisScale_apply,vertical_vertexAxisScale,vertexAxisScale_apply,vertexAxisScale_apply,
    smul_smul,add_assoc,← add_smul]
  congr 2
  ring

@[simp] theorem vertexAxisScale_one (f : BidiskWiener) : vertexAxisScale 1 f = f := by
  simp [vertexAxisScale_apply]

theorem vertexAxisScale_weight {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (f : BidiskWiener) :
    vertexWeight t (vertexAxisScale t f) ≤ 3*‖f‖ ∧ ‖vertexAxisScale t⁻¹ f‖ ≤ vertexWeight t f := by
  have hax : ‖wienerVertical f‖ ≤ ‖f‖ := (wienerVertical.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) wienerVertical_norm)
  have he (a : ℝ) : ‖vertexAxisScale a f‖ ≤ ‖f‖+|a-1| *‖wienerVertical f‖ := by
    simpa [vertexAxisScale_apply,norm_smul,Real.norm_eq_abs] using
      norm_add_le f ((a-1) • wienerVertical f)
  constructor
  · rw [vertexWeight,vertical_vertexAxisScale,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
      mul_div_cancel_left₀ _ ht.ne']
    have hh := he t
    rw [abs_of_nonpos (sub_nonpos.mpr ht')] at hh
    nlinarith only [hh,hax,mul_nonneg ht.le (norm_nonneg (wienerVertical f))]
  · have hh := he t⁻¹
    rw [abs_of_nonneg (sub_nonneg.mpr (one_le_inv₀ ht |>.mpr ht'))] at hh
    unfold vertexWeight
    rw [div_eq_inv_mul]
    linarith only [hh,norm_nonneg (wienerVertical f)]

/-- A canonical inverse of `1+E` for the weighted norm. -/
def vertexNeumann (t : ℝ) (E : BidiskWiener →L[ℝ] BidiskWiener) :
    BidiskWiener →L[ℝ] BidiskWiener :=
  (vertexAxisScale t).comp ((neumannResolvent
    ((vertexAxisScale t⁻¹).comp (E.comp (vertexAxisScale t)))).comp (vertexAxisScale t⁻¹))

theorem vertex_neumann_inverse {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (E : BidiskWiener →L[ℝ] BidiskWiener)
    (he : ∀ f, vertexWeight t (E f) ≤ vertexWeight t f/8) (f : BidiskWiener) :
    let g := vertexNeumann t E f
    g + E g = f ∧ vertexWeight t g ≤ 6*vertexWeight t f := by
  intro g
  let J := (vertexAxisScale t⁻¹).comp (E.comp (vertexAxisScale t))
  have hJ : ‖J‖ ≤ 1/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    have h₁ := (vertexAxisScale_weight ht ht' (E (vertexAxisScale t z))).2
    have h₂ := he (vertexAxisScale t z)
    have h₃ := (vertexAxisScale_weight ht ht' z).1
    change ‖vertexAxisScale t⁻¹ (E (vertexAxisScale t z))‖ ≤ _
    linarith only [h₁,h₂,h₃,norm_nonneg z]
  let z := neumannResolvent J (vertexAxisScale t⁻¹ f)
  obtain ⟨hi,_,hb⟩ := neumannResolvent_inverse J hJ
  have h₀ := congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L (vertexAxisScale t⁻¹ f)) hi
  change z+vertexAxisScale t⁻¹ (E (vertexAxisScale t z)) = vertexAxisScale t⁻¹ f at h₀
  have hinv (v : BidiskWiener) : vertexAxisScale t (vertexAxisScale t⁻¹ v) = v := by
    rw [vertexAxisScale_mul,mul_inv_cancel₀ ht.ne',vertexAxisScale_one]
  constructor
  · change vertexAxisScale t z + E (vertexAxisScale t z) = f
    simpa only [map_add,hinv] using congrArg (vertexAxisScale t) h₀
  · have hz := ((neumannResolvent J).le_opNorm (vertexAxisScale t⁻¹ f)).trans
      (mul_le_mul hb (vertexAxisScale_weight ht ht' f).2 (norm_nonneg _) (by norm_num))
    change ‖z‖ ≤ _ at hz
    change vertexWeight t (vertexAxisScale t z) ≤ _
    linarith only [(vertexAxisScale_weight ht ht' z).1,hz]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
