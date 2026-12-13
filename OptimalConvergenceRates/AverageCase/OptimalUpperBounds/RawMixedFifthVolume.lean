import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PackedFifthArea

/-! Lebesgue volume of the fifth test in the original two Taylor coordinates.
Rescaling just the cubic contributes the width of one stopping interval. -/

noncomputable section

open Set MeasureTheory Complex
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem rescale_first_box {a B : ℝ} (ha : 0 < a) (E : Set (ℝ × ℝ)) :
    let μ := (volume : Measure ℝ).restrict (Icc (-B) B)
    (((volume : Measure ℝ).restrict (Icc (a*(-B)) (a*B))).prod μ) E =
      ENNReal.ofReal a*(μ.prod μ) ((fun z : ℝ × ℝ ↦ (a*z.1,z.2)) ⁻¹' E) := by
  intro μ
  let m := (Homeomorph.mulLeft₀ a ha.ne').toMeasurableEquiv
  let b := Icc (a*(-B)) (a*B)
  have he : m ⁻¹' b=Icc (-B) B := by ext z; exact and_congr (mul_le_mul_iff_right₀ ha) (mul_le_mul_iff_right₀ ha)
  have hr : (volume : Measure ℝ).restrict b=ENNReal.ofReal a • μ.map m := by
    have hh := Real.smul_map_volume_mul_left ha.ne'
    rw [abs_of_pos ha] at hh
    calc _ = (ENNReal.ofReal a • (volume : Measure ℝ).map m).restrict b := congrArg (fun v : Measure ℝ ↦ v.restrict b) hh.symm
         _ = _ := by rw [Measure.restrict_smul,m.restrict_map,he]
  let e := m.prodCongr (MeasurableEquiv.refl ℝ)
  have hmap : (μ.map m).prod μ=(μ.prod μ).map e := by
    rw [show (⇑e : ℝ × ℝ → ℝ × ℝ)=Prod.map m id by funext z; rcases z with ⟨x,y⟩; rfl]
    simpa only [Measure.map_id] using Measure.map_prod_map μ μ m.measurable (measurable_id : Measurable (@id ℝ))
  rw [hr,Measure.prod_smul_left,hmap,Measure.smul_apply,e.map_apply]
  rfl

def rawFifthWindow {h : ℕ} (d : ℕ) (D J : MvPolynomial (Fin (3+h)) ℝ) (i : Fin 2)
    (j : Fin (1+h)) (u : Fin 2 → ℝ) (l B ε : ℝ) : Set (Fin 2 → ℝ) :=
  {z | |z 0| ≤ l*B ∧ |z 1| ≤ B ∧ |l*(mixedFifthSection d D J i j u (z 0) (z 1)).re| ≤ ε}

theorem mixed_fifth_continuous_pair {h : ℕ} (d : ℕ) (D J : MvPolynomial (Fin (3+h)) ℝ) (i : Fin 2)
    (j : Fin (1+h)) (u : Fin 2 → ℝ) : Continuous (fun z : ℝ × ℝ ↦ mixedFifthSection d D J i j u z.1 z.2) := by
  let g := packedFlagJet J
  let w := (realHardBend g (realHardTangent g u)).2 j
  let p := (realHardMatrix g).inverse (Pi.single j 1) j
  rw [show (fun z : ℝ × ℝ ↦ mixedFifthSection d D J i j u z.1 z.2)=
    (fun z ↦ mixedFifthSection d D J i j u z.1 0+((z.2*(u i)^3*(w-z.1*(u i)^2*p) : ℝ) : ℂ))
    from funext (fun z ↦ mixed_fifth_section_affine d D J i j u z.1 z.2)]
  apply ((mixed_fifth_section_continuous d D J i j u).comp continuous_fst).add
  fun_prop

theorem rawFifthWindow_measurable {h : ℕ} (d : ℕ) (D J : MvPolynomial (Fin (3+h)) ℝ) (i : Fin 2)
    (j : Fin (1+h)) (u : Fin 2 → ℝ) (l B ε : ℝ) : MeasurableSet (rawFifthWindow d D J i j u l B ε) := by
  have hpair : Continuous (fun z : Fin 2 → ℝ ↦ (z 0,z 1)) := by fun_prop
  have hc := (mixed_fifth_continuous_pair d D J i j u).comp hpair
  exact (measurableSet_le (continuous_apply (0 : Fin 2)).abs.measurable measurable_const).inter
    ((measurableSet_le (continuous_apply (1 : Fin 2)).abs.measurable measurable_const).inter
      (measurableSet_le (continuous_const.mul (continuous_re.comp hc)).abs.measurable measurable_const))

theorem raw_mixed_fifth_volume {h : ℕ} (d : ℕ) (D J : MvPolynomial (Fin (3+h)) ℝ) (i : Fin 2)
    (j : Fin (1+h)) (u : Fin 2 → ℝ) {l B H η ε : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hH : 0 < H) (hη : 0 < η) (hα : η ≤ |u i|) (hε : 0 < ε) (hsmall : H/η^5*ε ≤ 1) :
    let g := packedFlagJet J
    let e : Fin (1+h) → ℝ := Pi.single j 1
    (∀ z : Fin (1+h) → ℝ, z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) 0 (0,z) (0,z)) →
    fderiv ℝ (fderiv ℝ g) 0 (0,e) (0,e) ≤ H*l^2 →
    volume (rawFifthWindow d D J i j u l B ε) ≤
      ENNReal.ofReal l*ENNReal.ofReal ((2*max 1 B)*(H/η^5*ε)*(2*B+2*Real.log (H/η^5*ε)⁻¹)) := by
  intro g e hpos hdiag
  let E := {z : ℝ × ℝ | |l*(mixedFifthSection d D J i j u z.1 z.2).re| ≤ ε}
  let T := Icc (l*(-B)) (l*B) ×ˢ Icc (-B) B
  let m := @MeasurableEquiv.finTwoArrow ℝ _
  have he : rawFifthWindow d D J i j u l B ε=m ⁻¹' (E ∩ T) := by
    ext z
    change (|z 0| ≤ l*B ∧ |z 1| ≤ B ∧ _) ↔ _ ∧ (l*(-B) ≤ z 0 ∧ z 0 ≤ l*B) ∧ -B ≤ z 1 ∧ z 1 ≤ B
    rw [abs_le,abs_le,mul_neg]
    tauto
  have hm := (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv (E ∩ T)
  rw [he,hm]
  change ((volume : Measure ℝ).prod volume) (E ∩ T) ≤ _
  rw [← Measure.restrict_apply' (measurableSet_Icc.prod measurableSet_Icc : MeasurableSet T),←Measure.prod_restrict,
    rescale_first_box hl]
  exact mul_le_mul_of_nonneg_left (packed_mixed_fifth_area d D J i j u hl hB hH hη hα hε hsmall hpos hdiag) bot_le

theorem raw_mixed_fifth_log_bound {h : ℕ} (d : ℕ) (D J : MvPolynomial (Fin (3+h)) ℝ) (i : Fin 2)
    (j : Fin (1+h)) (u : Fin 2 → ℝ) {l B H η ε θ : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hH : 0 < H) (hη : 0 < η) (hα : η ≤ |u i|) (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hθ' : θ ≤ H/η^5*ε) :
    let g := packedFlagJet J
    let e : Fin (1+h) → ℝ := Pi.single j 1
    (∀ z : Fin (1+h) → ℝ, z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) 0 (0,z) (0,z)) →
    fderiv ℝ (fderiv ℝ g) 0 (0,e) (0,e) ≤ H*l^2 →
    volume (rawFifthWindow d D J i j u l B ε) ≤
      ENNReal.ofReal (l*(4*(max 1 B)^2)*(H/η^5*ε)*(1+Real.log θ⁻¹)) := by
  intro g e hpos hdiag
  let m := max 1 B
  let ρ := H/η^5*ε
  have hm : 1 ≤ m := le_max_left ..
  have hm' : B ≤ m := le_max_right ..
  have hm₀ := zero_lt_one.trans_le hm
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hlog : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ).mpr hθ₁)
  by_cases hs : ρ ≤ 1
  · have hb := raw_mixed_fifth_volume d D J i j u hl hB hH hη hα hε hs hpos hdiag
    rw [←ENNReal.ofReal_mul hl.le] at hb
    apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hh := Real.log_le_log (inv_pos.mpr hρ) (inv_anti₀ hθ hθ')
    have h₁ : 2*B+2*Real.log ρ⁻¹ ≤ 2*m*(1+Real.log θ⁻¹) := by
      linarith only [hm',hh,mul_le_mul_of_nonneg_right hm hlog]
    calc l*(2*m*ρ*(2*B+2*Real.log ρ⁻¹)) ≤ l*(2*m*ρ*(2*m*(1+Real.log θ⁻¹))) := by gcongr
         _ = _ := by ring
  · let w : Fin 2 → ℝ := ![l*B,B]
    have hw (i : Fin 2) : 0 ≤ w i := by fin_cases i <;> dsimp [w] <;> positivity
    have hsub : rawFifthWindow d D J i j u l B ε ⊆ rectangularBox w := by
      intro z hz
      have hh (i : Fin 2) : |z i| ≤ w i := by fin_cases i; exact hz.1; exact hz.2.1
      exact ⟨fun i ↦ (abs_le.mp (hh i)).1,fun i ↦ (abs_le.mp (hh i)).2⟩
    apply (measure_mono hsub).trans
    rw [volume_rectangularBox w hw,Fin.prod_univ_two]
    apply ENNReal.ofReal_le_ofReal
    change 2*(l*B)*(2*B) ≤ l*(4*m^2)*ρ*(1+Real.log θ⁻¹)
    calc _ = l*(4*B^2) := by ring
         _ ≤ l*(4*m^2) := by gcongr
         _ ≤ l*(4*m^2)*ρ := le_mul_of_one_le_right (by positivity) (le_of_not_ge hs)
         _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith only [hlog])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
